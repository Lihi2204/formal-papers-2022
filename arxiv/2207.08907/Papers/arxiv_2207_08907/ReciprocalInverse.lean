module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08907.Defs
import Papers.arxiv_2207_08907.CanonicalConnection
public import Papers.arxiv_2207_08907.ReciprocalCalculus
public import Papers.arxiv_2207_08907.ReciprocalTransformation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Inverse Reciprocal Transformation and Stefan-to-Evolution Composition

Formalization of the inverse reciprocal transformation (Theorem 3.2) and the Stefan-to-evolution
composition (Theorem 3.3) in Section 3 of Briozzo, Rogers, and Tarzia
(`arXiv:2207.08907`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08907.evolutionInvBoundaryS` and
  `Papers.arxiv_2207_08907.evolutionToBurgers`: inverse moving boundary
  `S(t) = ∫_{X0*(t)}^{X1*(t)} Ψ(σ, t) dσ` (`\eqref{ese}`) and coordinate `x*(y, t)`
  (`\eqref{trans}`).
* `Papers.arxiv_2207_08907.contDiffOn_evolutionToBurgers_of_on` and
  `Papers.arxiv_2207_08907.contDiffOn_burgersToEvolutionPsi_of_on`: local `C^2` regularity of
  `x*(y, t)` and `Ψ(x*, t)` on open neighborhoods of the closed moving domains.
* `Papers.arxiv_2207_08907.theorem_3_2_on` and `Papers.arxiv_2207_08907.theorem_3_2`:
  basepoint-`t0` (`t0 > 0`) inverse reciprocal transformation sending a `C^2` evolution solution
  `(Ψ, X0*, X1*)` with `Ψ > 0` on `[X0*(t), X1*(t)]` to a Burgers moving-boundary solution
  `(x*, S)`.
* `Papers.arxiv_2207_08907.theorem_3_2_basepoint_zero_impossible_on` and
  `Papers.arxiv_2207_08907.theorem_3_2_basepoint_zero_impossible`: impossibility of the literal
  basepoint-`0` `IsEvolutionSourceSolution` hypotheses of Theorem 3.2.
* `Papers.arxiv_2207_08907.stefanEvolutionAux`,
  `Papers.arxiv_2207_08907.IsStefanToEvolutionSolutionFrom`,
  `Papers.arxiv_2207_08907.theorem_3_3_on`, and `Papers.arxiv_2207_08907.theorem_3_3`
  (`\label{teoremaPsi}`, `\eqref{front}`): basepoint-`t0` (`t0 > 0`) composition of
  `stefan_to_burgers` with `theorem_3_1` sending a Stefan solution `(T, S)` directly to an
  evolution solution with parametric formula `\eqref{teoremaPsi}`.
* `Papers.arxiv_2207_08907.theorem_3_3_basepoint_zero_impossible_on`,
  `Papers.arxiv_2207_08907.theorem_3_3_basepoint_zero_impossible`,
  `Papers.arxiv_2207_08907.not_isEvolutionSourceSolution_of_stefan_on`, and
  `Papers.arxiv_2207_08907.not_isEvolutionSourceSolution_of_stefan`: impossibility of
  basepoint-`0` decay `x*(0, t) → 0` or `IsEvolutionSourceSolution` for regular `C^2` Stefan
  solutions.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2207_08907

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

/-! ### Inverse reciprocal transformation maps (`\eqref{trans}`, `\eqref{ese}`) -/

/-- Moving boundary `S(t) = ∫_{X0*(t)}^{X1*(t)} Ψ(σ, t) dσ` (`\eqref{ese}`) for `t > 0`. -/
def evolutionInvBoundaryS (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else reciprocalBoundaryS Ψ X0 X1 t

theorem evolutionInvBoundaryS_def (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) :
    evolutionInvBoundaryS Ψ X0 X1 t = if t ≤ 0 then 0 else reciprocalBoundaryS Ψ X0 X1 t := rfl

theorem evolutionInvBoundaryS_of_pos {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    evolutionInvBoundaryS Ψ X0 X1 t = reciprocalBoundaryS Ψ X0 X1 t :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

/-- Inverse reciprocal coordinate `x*(y, t)` (`\eqref{trans}`). -/
def evolutionToBurgers (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (y t : ℝ) : ℝ :=
  spatialInvOn (reciprocalCoordinate Ψ X0) X0 X1 y t

theorem evolutionToBurgers_def (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (y t : ℝ) :
    evolutionToBurgers Ψ X0 X1 y t = spatialInvOn (reciprocalCoordinate Ψ X0) X0 X1 y t := rfl

private lemma hasDerivAt_reciprocalCoordinate_space {Ψ : ℝ → ℝ → ℝ} {X0 : ℝ → ℝ} {t xStarVal : ℝ}
    (hΨ_cont : Continuous (fun z ↦ Ψ z t)) :
    HasDerivAt (fun z ↦ reciprocalCoordinate Ψ X0 z t) (Ψ xStarVal t) xStarVal :=
  intervalIntegral.integral_hasDerivAt_right (hΨ_cont.intervalIntegrable (X0 t) xStarVal)
    (hΨ_cont.stronglyMeasurableAtFilter volume (𝓝 xStarVal)) hΨ_cont.continuousAt

/-- Left-inverse property `evolutionToBurgers Ψ X0 X1 (reciprocalCoordinate Ψ X0 x* t) t = x*`. -/
theorem evolutionToBurgers_apply {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {t xStarVal : ℝ}
    (hΨ_cont : Continuous (fun z ↦ Ψ z t)) (hΨ_pos : ∀ w ∈ Icc (X0 t) (X1 t), 0 < Ψ w t)
    (hx : xStarVal ∈ Icc (X0 t) (X1 t)) :
    evolutionToBurgers Ψ X0 X1 (reciprocalCoordinate Ψ X0 xStarVal t) t = xStarVal := by
  simp only [evolutionToBurgers_def]
  exact spatialInvOn_left_inv (fun w hw ↦ by
    rw [(hasDerivAt_reciprocalCoordinate_space (X0 := X0) hΨ_cont).deriv]; exact hΨ_pos w hw) hx

/-! ### Local calculus and regularity helpers for Theorem 3.2 -/

private lemma contDiffAt_of_on {F : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {k : ℕ} {a b t : ℝ}
    (hU_open : IsOpen U) (hU_sub : ∀ x ∈ Icc a b, (x, t) ∈ U)
    (hF : ContDiffOn ℝ k (Function.uncurry F) U) :
    ∀ x ∈ Icc a b, ContDiffAt ℝ k (Function.uncurry F) (x, t) :=
  fun x hx ↦ (hF (x, t) (hU_sub x hx)).contDiffAt (hU_open.mem_nhds (hU_sub x hx))

private lemma exists_interval_slice_of_Icc {a b t : ℝ} {U : Set (ℝ × ℝ)}
    (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : ∀ x ∈ Icc a b, (x, t) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Ioo (a - r) (b + r) ⊆ (fun z : ℝ ↦ (z, t)) ⁻¹' U := by
  obtain ⟨r, hr_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    (hU_open.preimage (continuous_id.prodMk continuous_const)) hU_sub
  refine ⟨r, hr_pos, fun x hx ↦ hthick (Metric.mem_thickening_iff.mpr ?_)⟩
  rcases lt_or_ge x a with hxa | hxa
  · exact ⟨a, left_mem_Icc.mpr hab, by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]; linarith [hx.1]⟩
  · rcases lt_or_ge b x with hbx | hbx
    · exact ⟨b, right_mem_Icc.mpr hab, by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbx)]; linarith [hx.2]⟩
    · exact ⟨x, ⟨hxa, hbx⟩, by simpa using hr_pos⟩

private lemma integral_comp_mul_deriv_Icc {a b : ℝ} {f f' g : ℝ → ℝ} (hab : a ≤ b)
    (hf_deriv : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) (hf'_cont : ContinuousOn f' (Icc a b))
    (hf'_pos : ∀ y ∈ Icc a b, 0 < f' y) (hg_cont : ContinuousOn g (Icc (f a) (f b))) :
    ∫ σ in f a..f b, g σ = ∫ y in a..b, g (f y) * f' y := by
  have hmono : MonotoneOn f (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun y hy ↦ (hf_deriv y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      rw [(hf_deriv y (interior_subset hy)).deriv]; exact (hf'_pos y (interior_subset hy)).le)
  have hfab : f a ≤ f b := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  let clamp : ℝ → ℝ := fun σ ↦ max (f a) (min (f b) σ)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun y hy ↦ hf_deriv y (by rwa [uIcc_of_le hab] at hy)) (by rwa [uIcc_of_le hab])
    (hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun σ ↦ ⟨le_max_left _ _, max_le hfab (min_le_left _ _)⟩))
  have hl : ∫ σ in f a..f b, g (clamp σ) = ∫ σ in f a..f b, g σ :=
    intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [uIcc_of_le hfab] at hσ; dsimp only [clamp]; rw [min_eq_right hσ.2, max_eq_right hσ.1]
  have hr : ∫ y in a..b, g (clamp (f y)) * f' y = ∫ y in a..b, g (f y) * f' y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hab] at hy
      have hfy : f y ∈ Icc (f a) (f b) :=
        ⟨hmono (left_mem_Icc.mpr hab) hy hy.1, hmono hy (right_mem_Icc.mpr hab) hy.2⟩
      dsimp only [clamp]; rw [min_eq_right hfy.2, max_eq_right hfy.1]
  rw [← hl, ← hr]; exact hsub.symm

private lemma hasDerivAt_reciprocalCoordinate_space_of_on {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {t : ℝ} (hX : X0 t ≤ X1 t) (hU_open : IsOpen U)
    (hU_sub : ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 1 (Function.uncurry Ψ) U) :
    ∀ x ∈ Icc (X0 t) (X1 t), HasDerivAt (fun z ↦ reciprocalCoordinate Ψ X0 z t) (Ψ x t) x := by
  obtain ⟨r, _, hsub⟩ := exists_interval_slice_of_Icc hX hU_open hU_sub
  have hΨ_I : ContDiffOn ℝ 1 (fun z ↦ Ψ z t) (Ioo (X0 t - r) (X1 t + r)) :=
    hΨ_reg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ hsub hz)
  intro x hx
  have hx_I : x ∈ Ioo (X0 t - r) (X1 t + r) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hΨ_I.continuousOn.mono fun _ hz ↦ by
      rw [uIcc_of_le hx.1] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2, hx.2]⟩)
      |>.intervalIntegrable)
    (hΨ_I.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo x hx_I)
    (hΨ_I.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx_I))

private lemma evolutionToBurgers_apply_on {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {t xStarVal : ℝ} (hU_open : IsOpen U) (hU_sub : ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 1 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ w ∈ Icc (X0 t) (X1 t), 0 < Ψ w t) (hx : xStarVal ∈ Icc (X0 t) (X1 t)) :
    evolutionToBurgers Ψ X0 X1 (reciprocalCoordinate Ψ X0 xStarVal t) t = xStarVal := by
  have hd := hasDerivAt_reciprocalCoordinate_space_of_on (hx.1.trans hx.2) hU_open hU_sub hΨ_reg
  simp only [evolutionToBurgers_def]
  exact spatialInvOn_left_inv (fun w hw ↦ by rw [(hd w hw).deriv]; exact hΨ_pos w hw) hx

private lemma evolution_pde_on_Icc_of_at {δ : ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {t xStarVal : ℝ} (ht : 0 < t) (hX_lt : X0 t < X1 t)
    (hΨ_at : ∀ x ∈ Icc (X0 t) (X1 t), ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, t))
    (hΨ_pos : ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t)
    (hpde : ∀ x τ, 0 < τ → X0 τ < x → x < X1 τ →
      deriv (fun r ↦ Ψ x r) τ = deriv (fun z ↦ deriv (fun w ↦ Ψ w τ) z / Ψ z τ ^ 2) x + 2 * δ)
    (hx : xStarVal ∈ Icc (X0 t) (X1 t)) :
    deriv (fun τ ↦ Ψ xStarVal τ) t =
      deriv (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) xStarVal + 2 * δ := by
  have hev : ∀ z ∈ Icc (X0 t) (X1 t), deriv (fun w ↦ deriv (fun u ↦ Ψ u t) w / Ψ w t ^ 2) z =
      (deriv (fun u ↦ deriv (fun w ↦ Ψ w t) u) z * Ψ z t ^ 2 -
        deriv (fun w ↦ Ψ w t) z * (2 * Ψ z t * deriv (fun w ↦ Ψ w t) z)) / (Ψ z t ^ 2) ^ 2 :=
    fun z hz ↦ by
      have hd := (hasDerivAt_space_of_at ((hΨ_at z hz).of_le one_le_two)).pow 2
      simp only [Nat.add_one_sub_one, pow_one] at hd
      exact ((hasDerivAt_space_of_at (contDiffAt_partial_space (n := 1) (hΨ_at z hz))).div hd
        (pow_ne_zero 2 (hΨ_pos z hz).ne')).deriv
  have hrhs : ContinuousOn
      (fun z ↦ deriv (fun w ↦ deriv (fun u ↦ Ψ u t) w / Ψ w t ^ 2) z + 2 * δ)
      (Icc (X0 t) (X1 t)) := by
    refine ContinuousOn.congr (fun z hz ↦ ?_) (fun z hz ↦ by rw [hev z hz])
    have hz2 := hΨ_at z hz; have hΨx1 := contDiffAt_partial_space (n := 1) hz2
    have hc0 := continuousAt_space_of_at ((hz2.of_le one_le_two).of_le zero_le_one)
    have hc1 := continuousAt_space_of_at (hΨx1.of_le zero_le_one)
    have hc2 := continuousAt_space_of_at (contDiffAt_partial_space (n := 0) hΨx1)
    exact ((((hc2.mul (hc0.pow 2)).sub (hc1.mul ((continuousAt_const.mul hc0).mul hc1))).div
      ((hc0.pow 2).pow 2) (pow_ne_zero 2 (pow_ne_zero 2 (hΨ_pos z hz).ne'))).add
      continuousAt_const).continuousWithinAt
  rcases mem_closure_iff_seq_limit.mp (by rw [closure_Ioo hX_lt.ne]; exact hx) with
    ⟨seq, hseq_mem, hseq_tendsto⟩
  exact tendsto_nhds_unique
    ((continuousAt_partial_time_of_at ((hΨ_at xStarVal hx).of_le one_le_two)).tendsto.comp
      hseq_tendsto)
    (((hrhs xStarVal hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n)))).congr fun n ↦
      (hpde (seq n) t ht (hseq_mem n).1 (hseq_mem n).2).symm)

private def evolutionX0Integrand (δ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)

private lemma contDiffAt_evolutionX0Integrand_of_on (δ : ℝ) {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {k : ℕ} {τ : ℝ} (hk : k ≤ 1) (hτ : 0 < τ)
    (hX_lt : ∀ t, 0 < t → X0 t < X1 t) (hX0_cd : ContDiffAt ℝ k X0 τ) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t) :
    ContDiffAt ℝ k (evolutionX0Integrand δ Ψ X0) τ := by
  have hX0_mem : X0 τ ∈ Icc (X0 τ) (X1 τ) := left_mem_Icc.mpr (hX_lt τ hτ).le
  have hΨ_at2 : ContDiffAt ℝ 2 (Function.uncurry Ψ) (X0 τ, τ) :=
    (hΨ_reg (X0 τ, τ) (hU_sub τ hτ (X0 τ) hX0_mem)).contDiffAt
      (hU_open.mem_nhds (hU_sub τ hτ (X0 τ) hX0_mem))
  have hpair : ContDiffAt ℝ k (fun r ↦ (X0 r, r)) τ :=
    hX0_cd.prodMk (contDiffAt_id.of_le (by exact_mod_cast le_top))
  have hk1 : (k : WithTop ℕ∞) ≤ 1 := by exact_mod_cast hk
  have hΨk : ContDiffAt ℝ k (Function.uncurry Ψ ∘ fun r ↦ (X0 r, r)) τ :=
    ContDiffAt.comp (E := ℝ) (F := ℝ × ℝ) (G := ℝ) τ (hΨ_at2.of_le (hk1.trans one_le_two)) hpair
  have hΨxk : ContDiffAt ℝ k
      ((Function.uncurry fun w r ↦ deriv (fun z ↦ Ψ z r) w) ∘ fun r ↦ (X0 r, r)) τ :=
    ContDiffAt.comp (E := ℝ) (F := ℝ × ℝ) (G := ℝ) τ
      ((contDiffAt_partial_space (n := 1) hΨ_at2).of_le hk1) hpair
  have hne : Ψ (X0 τ) τ ≠ 0 := (hΨ_pos τ hτ (X0 τ) hX0_mem).ne'
  exact (hΨxk.div (hΨk.pow 3) (pow_ne_zero 3 hne)).add (contDiffAt_const.mul (hX0_cd.div hΨk hne))

private lemma continuousOn_evolutionX0Integrand_of_on (δ : ℝ) {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hX_lt : ∀ t, 0 < t → X0 t < X1 t)
    (hX0_diff : ∀ t, 0 < t → DifferentiableAt ℝ X0 t) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t) :
    ContinuousOn (evolutionX0Integrand δ Ψ X0) (Ioi (0 : ℝ)) :=
  fun τ hτ ↦ (contDiffAt_evolutionX0Integrand_of_on δ (Nat.zero_le 1) hτ hX_lt
    ((contDiffOn_zero.mpr fun r hr ↦ (hX0_diff r hr).continuousAt.continuousWithinAt :
      ContDiffOn ℝ 0 X0 (Ioi 0)) τ hτ |>.contDiffAt (isOpen_Ioi.mem_nhds hτ))
    hU_open hU_sub hΨ_reg hΨ_pos).continuousAt.continuousWithinAt

private lemma contDiffOn_X0_of_hasDerivAt_on {δ : ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hX_lt : ∀ t, 0 < t → X0 t < X1 t) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t)
    (hX0_hd : ∀ t, 0 < t → HasDerivAt X0 (-evolutionX0Integrand δ Ψ X0 t) t) :
    ContDiffOn ℝ 2 X0 (Ioi (0 : ℝ)) := by
  have hg_cont := continuousOn_evolutionX0Integrand_of_on δ hX_lt
    (fun t ht ↦ (hX0_hd t ht).differentiableAt) hU_open hU_sub hΨ_reg hΨ_pos
  have hX0_cd1 : ContDiffOn ℝ 1 X0 (Ioi (0 : ℝ)) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun t ht ↦ (hX0_hd t ht).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp),
      contDiffOn_zero.mpr (hg_cont.neg.congr fun t ht ↦ (hX0_hd t ht).deriv)⟩
  have hg_cd1 : ContDiffOn ℝ 1 (fun t ↦ -evolutionX0Integrand δ Ψ X0 t) (Ioi (0 : ℝ)) :=
    fun τ hτ ↦ (contDiffAt_evolutionX0Integrand_of_on δ le_rfl hτ hX_lt
      ((hX0_cd1 τ hτ).contDiffAt (isOpen_Ioi.mem_nhds hτ))
      hU_open hU_sub hΨ_reg hΨ_pos).neg.contDiffWithinAt
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun t ht ↦ (hX0_hd t ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), hg_cd1.congr fun t ht ↦ (hX0_hd t ht).deriv⟩

private lemma hasDerivAt_of_eq_sub_integral {f g : ℝ → ℝ} {t0 t : ℝ} (ht0 : 0 < t0) (ht : 0 < t)
    (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hf_eq : ∀ r, 0 < r → f r - f t0 = -∫ τ in t0..r, g τ) : HasDerivAt f (-g t) t := by
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hg_cont.mono fun τ (hτ : τ ∈ uIcc t0 t) ↦
      lt_of_lt_of_le (lt_min ht0 ht) hτ.1).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hg_cont.continuousAt (isOpen_Ioi.mem_nhds ht))
  refine (((hasDerivAt_const t (f t0)).sub hftc).congr_of_eventuallyEq ?_).congr_deriv (zero_sub _)
  filter_upwards [Ioi_mem_nhds ht] with r hr; dsimp only [Pi.sub_apply]; linarith [hf_eq r hr]

private lemma hasDerivAt_of_eq_neg_integral_zero {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hg_int : ∀ r, 0 < r → IntervalIntegrable g volume 0 r)
    (hf_eq : ∀ r, 0 < r → f r = -∫ τ in (0 : ℝ)..r, g τ) : HasDerivAt f (-g t) t := by
  have ha : 0 < t / 2 := half_pos ht
  refine hasDerivAt_of_eq_sub_integral ha ht hg_cont fun r hr ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int (t / 2) ha)
    (hg_cont.mono fun τ (hτ : τ ∈ uIcc (t / 2) r) ↦
      lt_of_lt_of_le (lt_min ha hr) hτ.1).intervalIntegrable
  rw [hf_eq r hr, hf_eq (t / 2) ha, ← hadj]; ring

private lemma integral_partial_time_psi_eq {δ : ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {t b : ℝ}
    (ht : 0 < t) (hX_lt : X0 t < X1 t)
    (hΨ_at : ∀ x ∈ Icc (X0 t) (X1 t), ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, t))
    (hΨ_pos : ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t)
    (hpde : ∀ x τ, 0 < τ → X0 τ < x → x < X1 τ →
      deriv (fun r ↦ Ψ x r) τ = deriv (fun z ↦ deriv (fun w ↦ Ψ w τ) z / Ψ z τ ^ 2) x + 2 * δ)
    (hb : b ∈ Icc (X0 t) (X1 t)) :
    ∫ σ in X0 t..b, deriv (fun r ↦ Ψ σ r) t =
      (deriv (fun u ↦ Ψ u t) b / Ψ b t ^ 2 + 2 * δ * b) -
        (deriv (fun u ↦ Ψ u t) (X0 t) / Ψ (X0 t) t ^ 2 + 2 * δ * X0 t) := by
  have hsub : uIcc (X0 t) b ⊆ Icc (X0 t) (X1 t) := by
    rw [uIcc_of_le hb.1]; exact Icc_subset_Icc_right hb.2
  have hftc : ∀ σ ∈ uIcc (X0 t) b,
      HasDerivAt (fun w ↦ deriv (fun u ↦ Ψ u t) w / Ψ w t ^ 2 + 2 * δ * w)
        (deriv (fun r ↦ Ψ σ r) t) σ := fun σ hσ ↦ by
    have hσ2 := hΨ_at σ (hsub hσ)
    have hd := ((hasDerivAt_space_of_at (contDiffAt_partial_space (n := 1) hσ2)).div
      ((hasDerivAt_space_of_at (hσ2.of_le one_le_two)).pow 2)
      (pow_ne_zero 2 (hΨ_pos σ (hsub hσ)).ne')).differentiableAt.hasDerivAt
    refine (hd.add (by simpa using (hasDerivAt_id σ).const_mul (2 * δ))).congr_deriv ?_
    change deriv (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) σ + 2 * δ =
      deriv (fun r ↦ Ψ σ r) t
    rw [← evolution_pde_on_Icc_of_at ht hX_lt hΨ_at hΨ_pos hpde (hsub hσ)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (ContinuousOn.intervalIntegrable fun σ hσ ↦ (continuousAt_partial_time_of_at
      ((hΨ_at σ (hsub hσ)).of_le one_le_two)).continuousWithinAt)

private lemma isOpen_setOf_contDiffAt {n : ℕ} {f : ℝ × ℝ → ℝ} :
    IsOpen {p : ℝ × ℝ | ContDiffAt ℝ n f p} := by
  rw [isOpen_iff_mem_nhds]; intro p (hp : ContDiffAt ℝ n f p)
  obtain ⟨u, hu_nhds, hu_cd⟩ := hp.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hu_nhds with ⟨v, hv_sub, hv_open, hp_v⟩
  exact mem_of_superset (hv_open.mem_nhds hp_v) fun q hq ↦
    ((hu_cd.mono hv_sub) q hq).contDiffAt (hv_open.mem_nhds hq)

private lemma contDiffAt_evolutionToBurgers_of_hasDerivAt_on {δ : ℝ} {Ψ : ℝ → ℝ → ℝ}
    {X0 X1 : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hX_lt : ∀ t, 0 < t → X0 t < X1 t)
    (hX0_hd : ∀ t, 0 < t → HasDerivAt X0 (-evolutionX0Integrand δ Ψ X0 t) t)
    (hX1_diff : ∀ t, 0 < t → DifferentiableAt ℝ X1 t)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t) :
    ∀ t, 0 < t → ∀ y ∈ Icc 0 (evolutionInvBoundaryS Ψ X0 X1 t),
      ContDiffAt ℝ 2 (Function.uncurry (evolutionToBurgers Ψ X0 X1)) (y, t) := by
  have hΨ_1 := hΨ_reg.of_le one_le_two
  have hΨ_at : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, t) :=
    fun t ht ↦ contDiffAt_of_on hU_open (hU_sub t ht) hΨ_reg
  have hrec_hd : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t),
      HasDerivAt (fun z ↦ reciprocalCoordinate Ψ X0 z t) (Ψ x t) x :=
    fun t ht ↦ hasDerivAt_reciprocalCoordinate_space_of_on (hX_lt t ht).le hU_open
      (hU_sub t ht) hΨ_1
  have hrec_pos : ∀ t, 0 < t → ∀ w ∈ Icc (X0 t) (X1 t),
      0 < deriv (fun z ↦ reciprocalCoordinate Ψ X0 z t) w :=
    fun t ht w hw ↦ by rw [(hrec_hd t ht w hw).deriv]; exact hΨ_pos t ht w hw
  have hX0_cd2 := contDiffOn_X0_of_hasDerivAt_on hX_lt hU_open hU_sub hΨ_reg hΨ_pos hX0_hd
  have hrec_cd2 : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t),
      ContDiffAt ℝ 2 (Function.uncurry (reciprocalCoordinate Ψ X0)) (x, t) :=
    fun t ht x hx ↦ contDiffAt_intervalIntegral_from_boundary (by norm_num)
      (fun u hu ↦ hΨ_at t ht u (by
        rw [uIcc_of_le hx.1] at hu; exact Icc_subset_Icc_right hx.2 hu))
      ((hX0_cd2 t ht).contDiffAt (isOpen_Ioi.mem_nhds ht))
  intro t ht y hy
  have hy' : y ∈ Icc (reciprocalCoordinate Ψ X0 (X0 t) t) (reciprocalCoordinate Ψ X0 (X1 t) t) := by
    rwa [reciprocalCoordinate_left, ← reciprocalBoundaryS_eq_reciprocalCoordinate,
      ← evolutionInvBoundaryS_of_pos ht]
  exact contDiffAt_spatialInvOn_2d_of_at_Icc (by norm_num) (hrec_cd2 t ht)
    (hX0_hd t ht).continuousAt (hX1_diff t ht).continuousAt
    (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact (hX_lt τ hτ).le)
    (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact hrec_pos τ hτ) hy'

/-- Local `C^2` regularity of `x*(y, t) = evolutionToBurgers Ψ X0 X1 y t` on an open
neighborhood `V` of `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}` when `(Ψ, X0*, X1*)` is a basepoint-`t0`
evolution solution with `Ψ ∈ C^2` and `Ψ > 0` on `[X0*(t), X1*(t)]`. -/
theorem contDiffOn_evolutionToBurgers_of_on {t0 δ q : ℝ} {L Tm C : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hEvol : IsEvolutionSourceSolutionFrom t0 δ q L Tm C Ψ X0 X1)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), (xStarVal, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (evolutionInvBoundaryS Ψ X0 X1 t), (y, t) ∈ V) ∧
      ContDiffOn ℝ 2 (Function.uncurry (evolutionToBurgers Ψ X0 X1)) V := by
  have hg_cont := continuousOn_evolutionX0Integrand_of_on δ hEvol.hX_lt hEvol.hX0_diff
    hU_open hU_sub hΨ_reg hΨ_pos
  have hX0_hd : ∀ t, 0 < t → HasDerivAt X0 (-evolutionX0Integrand δ Ψ X0 t) t :=
    fun t ht ↦ hasDerivAt_of_eq_sub_integral hEvol.ht0 ht hg_cont hEvol.hX0_int
  exact ⟨{p : ℝ × ℝ | ContDiffAt ℝ 2 (Function.uncurry (evolutionToBurgers Ψ X0 X1)) p},
    isOpen_setOf_contDiffAt,
    contDiffAt_evolutionToBurgers_of_hasDerivAt_on hEvol.hX_lt hX0_hd hEvol.hX1_diff
      hU_open hU_sub hΨ_reg hΨ_pos,
    fun _ hp ↦ hp.contDiffWithinAt⟩

private lemma burgers_of_evol_on {δ q : ℝ} {L Tm C : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hδ : 0 < δ) (hq : 0 < q) (hC0 : C 0 = 0)
    (hC_pos : ∀ t, 0 < t → 0 < C t) (hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t)
    (hX_lt : ∀ t, 0 < t → X0 t < X1 t)
    (hX0_hd : ∀ t, 0 < t → HasDerivAt X0 (-evolutionX0Integrand δ Ψ X0 t) t)
    (hX1_diff : ∀ t, 0 < t → DifferentiableAt ℝ X1 t) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), 0 < Ψ x t) (hL_ne : ∀ t, 0 < t → L t ≠ 0)
    (hpde : ∀ x t, 0 < t → X0 t < x → x < X1 t →
      deriv (fun τ ↦ Ψ x τ) t = deriv (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) x + 2 * δ)
    (hbc_i : ∀ t, 0 < t → 1 / Ψ (X1 t) t - δ * X1 t ^ 2 = -(L t / (δ * C t)) *
      (Ψ (X1 t) t * deriv X1 t + deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t))
    (hbc_iii : ∀ t, 0 < t → deriv C t = (L t - Tm t) *
      (Ψ (X1 t) t * deriv X1 t + deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t))
    (hX1_eq : ∀ t, 0 < t → X1 t = Tm t / (δ * C t))
    (hbc_zero_proof : ∀ t, 0 < t →
      (∀ τ, 0 < τ → HasDerivAt (fun r ↦ -δ * ∫ σ in (0 : ℝ)..evolutionInvBoundaryS Ψ X0 X1 r,
        evolutionToBurgers Ψ X0 X1 σ r) (evolutionSourceAux δ L Tm C Ψ X0 X1 τ) τ) →
      (∀ τ, 0 < τ → ∫ σ in (0 : ℝ)..evolutionInvBoundaryS Ψ X0 X1 τ,
        evolutionToBurgers Ψ X0 X1 σ τ = ∫ ξ in X0 τ..X1 τ, ξ * Ψ ξ τ) →
      deriv (fun z ↦ evolutionToBurgers Ψ X0 X1 z t) 0 = 1 / Ψ (X0 t) t →
      evolutionToBurgers Ψ X0 X1 0 t = X0 t →
      deriv (fun z ↦ evolutionToBurgers Ψ X0 X1 z t) 0 - δ * evolutionToBurgers Ψ X0 X1 0 t ^ 2 =
        -q * Real.exp (δ * ∫ σ in evolutionInvBoundaryS Ψ X0 X1 t..0,
          evolutionToBurgers Ψ X0 X1 σ t) / (δ * C t)) :
    IsBurgersMovingBoundarySolution δ q L Tm C
      (evolutionToBurgers Ψ X0 X1) (evolutionInvBoundaryS Ψ X0 X1) ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (evolutionInvBoundaryS Ψ X0 X1 t),
        ContDiffAt ℝ 2 (Function.uncurry (evolutionToBurgers Ψ X0 X1)) (y, t)) ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (evolutionInvBoundaryS Ψ X0 X1 t),
        0 < deriv (fun z ↦ evolutionToBurgers Ψ X0 X1 z t) y) ∧
      (∀ t, 0 < t → evolutionToBurgers Ψ X0 X1 0 t = X0 t) := by
  let xStar := evolutionToBurgers Ψ X0 X1; let S := evolutionInvBoundaryS Ψ X0 X1
  have hΨ_1 := hΨ_reg.of_le one_le_two
  have hΨ_at : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, t) :=
    fun t ht ↦ contDiffAt_of_on hU_open (hU_sub t ht) hΨ_reg
  have hΨ_at1 : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t), ContDiffAt ℝ 1 (Function.uncurry Ψ) (x, t) :=
    fun t ht x hx ↦ (hΨ_at t ht x hx).of_le one_le_two
  have hΨ0_ne : ∀ {t : ℝ}, 0 < t → Ψ (X0 t) t ≠ 0 :=
    fun ht ↦ (hΨ_pos _ ht _ (left_mem_Icc.mpr (hX_lt _ ht).le)).ne'
  have hΨ1_ne : ∀ {t : ℝ}, 0 < t → Ψ (X1 t) t ≠ 0 :=
    fun ht ↦ (hΨ_pos _ ht _ (right_mem_Icc.mpr (hX_lt _ ht).le)).ne'
  have hrec_hd : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t),
      HasDerivAt (fun z ↦ reciprocalCoordinate Ψ X0 z t) (Ψ x t) x :=
    fun t ht ↦ hasDerivAt_reciprocalCoordinate_space_of_on (hX_lt t ht).le hU_open
      (hU_sub t ht) hΨ_1
  have hrec_pos : ∀ t, 0 < t → ∀ w ∈ Icc (X0 t) (X1 t),
      0 < deriv (fun z ↦ reciprocalCoordinate Ψ X0 z t) w :=
    fun t ht w hw ↦ by rw [(hrec_hd t ht w hw).deriv]; exact hΨ_pos t ht w hw
  have hX0_cd2 := contDiffOn_X0_of_hasDerivAt_on hX_lt hU_open hU_sub hΨ_reg hΨ_pos hX0_hd
  have hrec_cd2 : ∀ t, 0 < t → ∀ x ∈ Icc (X0 t) (X1 t),
      ContDiffAt ℝ 2 (Function.uncurry (reciprocalCoordinate Ψ X0)) (x, t) :=
    fun t ht x hx ↦ contDiffAt_intervalIntegral_from_boundary (by norm_num)
      (fun u hu ↦ hΨ_at t ht u (by rw [uIcc_of_le hx.1] at hu; exact Icc_subset_Icc_right hx.2 hu))
      ((hX0_cd2 t ht).contDiffAt (isOpen_Ioi.mem_nhds ht))
  have hS_pos : ∀ t, 0 < t → 0 < S t := fun t ht ↦ by
    rw [show S t = evolutionInvBoundaryS Ψ X0 X1 t from rfl, evolutionInvBoundaryS_of_pos ht,
      reciprocalBoundaryS_def]
    exact intervalIntegral.integral_pos (hX_lt t ht)
      (fun z hz ↦ (hasDerivAt_space_of_at (hΨ_at1 t ht z hz)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hΨ_pos t ht x (Ioc_subset_Icc_self hx)).le)
      ⟨X0 t, left_mem_Icc.mpr (hX_lt t ht).le,
        hΨ_pos t ht (X0 t) (left_mem_Icc.mpr (hX_lt t ht).le)⟩
  have hS_deriv : ∀ t, 0 < t → HasDerivAt S
      (Ψ (X1 t) t * deriv X1 t + deriv (fun w ↦ Ψ w t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t) t :=
    fun t ht ↦ by
      have hXlt := hX_lt t ht
      have hint := hasDerivAt_integral_moving_bounds_of_at (g := Ψ) (a := X0) (b := X1)
        (fun σ hσ ↦ hΨ_at1 t ht σ (by rwa [uIcc_of_le hXlt.le] at hσ))
        (hX0_hd t ht) (hX1_diff t ht).hasDerivAt
      have hpt := integral_partial_time_psi_eq ht hXlt (hΨ_at t ht) (hΨ_pos t ht) hpde
        (right_mem_Icc.mpr hXlt.le)
      refine (hint.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht] with τ hτ
        exact evolutionInvBoundaryS_of_pos hτ)).congr_deriv ?_
      dsimp only [evolutionX0Integrand] at hpt ⊢
      rw [hpt]; field_simp [hΨ0_ne ht, hΨ1_ne ht]; ring
  have hy_rec_icc : ∀ {t y : ℝ}, 0 < t → y ∈ Icc 0 (S t) →
      y ∈ Icc (reciprocalCoordinate Ψ X0 (X0 t) t) (reciprocalCoordinate Ψ X0 (X1 t) t) :=
    fun {t y} ht hy ↦ by
      rwa [reciprocalCoordinate_left, ← reciprocalBoundaryS_eq_reciprocalCoordinate,
        ← evolutionInvBoundaryS_of_pos ht]
  have hx_cd2 : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 2 (Function.uncurry xStar) (y, t) :=
    contDiffAt_evolutionToBurgers_of_hasDerivAt_on hX_lt hX0_hd hX1_diff
      hU_open hU_sub hΨ_reg hΨ_pos
  have hx_y_hd : ∀ {t y : ℝ}, 0 < t → y ∈ Icc 0 (S t) →
      HasDerivAt (fun z ↦ xStar z t) (1 / Ψ (xStar y t) t) y := fun {t y} ht hy ↦ by
    obtain ⟨hx_mem, _⟩ :=
      spatialInvOn_mem_and_apply (hX_lt t ht).le (hrec_pos t ht) (hy_rec_icc ht hy)
    simpa only [xStar, evolutionToBurgers_def, (hrec_hd t ht _ hx_mem).deriv] using
      hasDerivAt_spatialInvOn_space_of_at (hX_lt t ht).le
        (fun x hx ↦ contDiffAt_space ((hrec_cd2 t ht x hx).of_le one_le_two))
        (hrec_pos t ht) (hy_rec_icc ht hy)
  have hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y :=
    fun t ht y hy ↦ by
      obtain ⟨hx_mem, _⟩ :=
        spatialInvOn_mem_and_apply (hX_lt t ht).le (hrec_pos t ht) (hy_rec_icc ht hy)
      rw [(hx_y_hd ht hy).deriv]
      exact one_div_pos.mpr (hΨ_pos t ht _ hx_mem)
  have hx_yy_hd : ∀ {t y : ℝ}, 0 < t → y ∈ Ioo 0 (S t) →
      HasDerivAt (fun z ↦ deriv (fun w ↦ xStar w t) z)
        (-deriv (fun w ↦ Ψ w t) (xStar y t) / Ψ (xStar y t) t ^ 3) y := fun {t y} ht hy ↦ by
    obtain ⟨hx_mem, _⟩ := spatialInvOn_mem_and_apply (hX_lt t ht).le (hrec_pos t ht)
      (hy_rec_icc ht (Ioo_subset_Icc_self hy))
    have hΨ_ne : ((fun z ↦ Ψ z t) ∘ fun z ↦ xStar z t) y ≠ 0 := (hΨ_pos t ht _ hx_mem).ne'
    have hev : (fun z ↦ deriv (fun w ↦ xStar w t) z) =ᶠ[𝓝 y]
        ((fun z ↦ Ψ z t) ∘ fun z ↦ xStar z t)⁻¹ := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      dsimp only [Pi.inv_apply, Function.comp_def]
      rw [(hx_y_hd ht (Ioo_subset_Icc_self hz)).deriv, one_div]
    refine ((((hasDerivAt_space_of_at (hΨ_at1 t ht (xStar y t) hx_mem)).comp y
      (hx_y_hd ht (Ioo_subset_Icc_self hy))).inv hΨ_ne).congr_of_eventuallyEq hev).congr_deriv ?_
    change -(deriv (fun w ↦ Ψ w t) (xStar y t) * (1 / Ψ (xStar y t) t)) / Ψ (xStar y t) t ^ 2 = _
    field_simp [hΨ_ne]
  have hx_t_diff : ∀ y t, InMovingDomain S y t → DifferentiableAt ℝ (fun τ ↦ xStar y τ) t :=
    fun y t hdom ↦ differentiableAt_time_of_at
      ((hx_cd2 t hdom.1 y (Ioo_subset_Icc_self hdom.2)).of_le one_le_two)
  have hburgers : ∀ y t, InMovingDomain S y t →
      deriv (fun τ ↦ xStar y τ) t = deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y -
        2 * δ * xStar y t * deriv (fun z ↦ xStar z t) y := fun y t hdom ↦ by
    have ht := hdom.1; have hXlt := hX_lt t ht
    obtain ⟨hx_mem, _⟩ := spatialInvOn_mem_and_apply hXlt.le (hrec_pos t ht)
      (hy_rec_icc ht (Ioo_subset_Icc_self hdom.2))
    change xStar y t ∈ Icc (X0 t) (X1 t) at hx_mem
    have hconst : (fun τ ↦ reciprocalCoordinate Ψ X0 (xStar y τ) τ) =ᶠ[𝓝 t] fun _ ↦ y := by
      filter_upwards [Ioi_mem_nhds ht,
        (hS_deriv t ht).continuousAt.eventually (Ioi_mem_nhds hdom.2.2)] with τ hτ hlt
      exact (spatialInvOn_mem_and_apply (hX_lt τ hτ).le (hrec_pos τ hτ)
        (hy_rec_icc hτ ⟨hdom.2.1.le, hlt.le⟩)).2
    have hd_rec_t : HasDerivAt (fun τ ↦ reciprocalCoordinate Ψ X0 (xStar y t) τ)
        (deriv (fun w ↦ Ψ w t) (xStar y t) / Ψ (xStar y t) t ^ 2 + 2 * δ * xStar y t) t := by
      have hint := hasDerivAt_integral_moving_bounds_of_at (g := Ψ) (a := X0)
        (b := fun _ ↦ xStar y t)
        (fun σ hσ ↦ hΨ_at1 t ht σ (by
          rw [uIcc_of_le hx_mem.1] at hσ; exact Icc_subset_Icc_right hx_mem.2 hσ))
        (hX0_hd t ht) (hasDerivAt_const t (xStar y t))
      have hpt := integral_partial_time_psi_eq ht hXlt (hΨ_at t ht) (hΨ_pos t ht) hpde hx_mem
      refine hint.congr_deriv ?_
      dsimp only [evolutionX0Integrand] at hpt ⊢; rw [hpt]; field_simp [hΨ0_ne ht]; ring
    have hd_comp := ((hasDerivAt_uncurry_comp_of_at ((hrec_cd2 t ht (xStar y t) hx_mem).of_le
      one_le_two) (hx_t_diff y t hdom).hasDerivAt).congr_of_eventuallyEq hconst.symm).deriv
    rw [deriv_const, (hrec_hd t ht (xStar y t) hx_mem).deriv, hd_rec_t.deriv] at hd_comp
    have hΨ_ne : Ψ (xStar y t) t ≠ 0 := (hΨ_pos t ht _ hx_mem).ne'
    have hxt_eq : deriv (fun τ ↦ xStar y τ) t =
        -(deriv (fun w ↦ Ψ w t) (xStar y t) / Ψ (xStar y t) t ^ 2 + 2 * δ * xStar y t) /
          Ψ (xStar y t) t := by rw [eq_div_iff hΨ_ne]; linarith
    rw [hxt_eq, (hx_yy_hd ht hdom.2).deriv, (hx_y_hd ht (Ioo_subset_Icc_self hdom.2)).deriv]
    field_simp [hΨ_ne]; ring
  have hx_zero_val : ∀ t, 0 < t → xStar 0 t = X0 t := fun t ht ↦ by
    rw [← reciprocalCoordinate_left (Ψ := Ψ) (X0 := X0) (t := t)]
    exact evolutionToBurgers_apply_on hU_open (hU_sub t ht) hΨ_1 (hΨ_pos t ht)
      (left_mem_Icc.mpr (hX_lt t ht).le)
  have hx_S_val : ∀ t, 0 < t → xStar (S t) t = X1 t := fun t ht ↦ by
    rw [show S t = evolutionInvBoundaryS Ψ X0 X1 t from rfl, evolutionInvBoundaryS_of_pos ht,
      reciprocalBoundaryS_eq_reciprocalCoordinate]
    exact evolutionToBurgers_apply_on hU_open (hU_sub t ht) hΨ_1 (hΨ_pos t ht)
      (right_mem_Icc.mpr (hX_lt t ht).le)
  have hbc_S_flux : ∀ t, 0 < t →
      deriv (fun z ↦ xStar z t) (S t) - δ * xStar (S t) t ^ 2 = -L t * deriv S t / (δ * C t) :=
    fun t ht ↦ by
      rw [(hx_y_hd ht (right_mem_Icc.mpr (hS_pos t ht).le)).deriv, hx_S_val t ht,
        (hS_deriv t ht).deriv, hbc_i t ht]
      field_simp [hδ.ne', (hC_pos t ht).ne', hΨ1_ne ht]
  have hbc_S_val : ∀ t, 0 < t → xStar (S t) t = Tm t / (δ * C t) :=
    fun t ht ↦ (hx_S_val t ht).trans (hX1_eq t ht)
  have hx_y_deriv_zero : ∀ t, 0 < t → deriv (fun z ↦ xStar z t) 0 = 1 / Ψ (X0 t) t :=
    fun t ht ↦ by rw [(hx_y_hd ht (left_mem_Icc.mpr (hS_pos t ht).le)).deriv, hx_zero_val t ht]
  have hcov : ∀ t, 0 < t → ∫ σ in (0 : ℝ)..S t, xStar σ t = ∫ ξ in X0 t..X1 t, ξ * Ψ ξ t :=
    fun t ht ↦ by
      have hsub := integral_comp_mul_deriv_Icc (hX_lt t ht).le (hrec_hd t ht)
        (fun ξ hξ ↦ (hasDerivAt_space_of_at (hΨ_at1 t ht ξ hξ)).continuousAt.continuousWithinAt)
        (hΨ_pos t ht)
        (by rw [reciprocalCoordinate_left, ← reciprocalBoundaryS_eq_reciprocalCoordinate,
              ← evolutionInvBoundaryS_of_pos ht]
            exact fun y hy ↦ (hx_y_hd ht hy).continuousAt.continuousWithinAt)
      rw [reciprocalCoordinate_left, ← reciprocalBoundaryS_eq_reciprocalCoordinate,
        ← evolutionInvBoundaryS_of_pos ht] at hsub
      rw [hsub]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (hX_lt t ht).le] at hξ; dsimp only [xStar]
      rw [evolutionToBurgers_apply_on hU_open (hU_sub t ht) hΨ_1 (hΨ_pos t ht) hξ, mul_comm]
  have hd_neg_delta : ∀ t, 0 < t →
      HasDerivAt (fun r ↦ -δ * ∫ σ in (0 : ℝ)..S r, xStar σ r)
        (evolutionSourceAux δ L Tm C Ψ X0 X1 t) t :=
    fun t ht ↦ hasDerivAt_neg_delta_integral_xStar_of_at ht hδ.ne' (hC_pos t ht).ne' (hL_ne t ht)
      (hΨ1_ne ht) (hx_cd2 t ht) (hS_pos t ht) (hS_deriv t ht).differentiableAt
      (fun y hy ↦ hburgers y t hy) (hbc_S_flux t ht) (hbc_S_val t ht) (hx_zero_val t ht).symm
      (hx_S_val t ht).symm (hx_y_deriv_zero t ht)
      (by rw [(hx_y_hd ht (right_mem_Icc.mpr (hS_pos t ht).le)).deriv, hx_S_val t ht])
  exact
    ⟨{ hδ := hδ, hq := hq, hC_pos := hC_pos, hC0 := hC0, hC_diff := hC_diff, hS_pos := hS_pos
       hS0 := by simp [evolutionInvBoundaryS_def]
       hS_diff := fun t ht ↦ (hS_deriv t ht).differentiableAt
       hx_y_diff := fun t ht y hy ↦ (hx_y_hd ht hy).differentiableAt
       hx_yy_diff := fun t ht y hy ↦ (hx_yy_hd ht hy).differentiableAt
       hx_t_diff := hx_t_diff, hburgers := hburgers
       hC_ode := fun t ht ↦ by rw [hbc_iii t ht, (hS_deriv t ht).deriv]
       hbc_S_flux := hbc_S_flux, hbc_S_val := hbc_S_val
       hbc_zero := fun t ht ↦ hbc_zero_proof t ht hd_neg_delta hcov (hx_y_deriv_zero t ht)
         (hx_zero_val t ht) },
      hx_cd2, hx_y_pos, hx_zero_val⟩

/-! ### Main Inverse Reciprocal Transformation Theorems (Theorem 3.2) -/

/-- Basepoint-`t0` (`t0 > 0`) Theorem 3.2 (`\eqref{C}`–`\eqref{ache}` ⟹ `\eqref{b4}`,
`\eqref{b6}`–`\eqref{b9}`) on an open neighborhood `U` of
`{(x*, t) | 0 < t ∧ X0*(t) ≤ x* ≤ X1*(t)}`: sends a `C^2` evolution solution `(Ψ, X0*, X1*)`
with `Ψ > 0` to a Burgers moving-boundary solution `(x*, S)` without requiring `t → 0⁺` decay or
integrability hypotheses. -/
theorem theorem_3_2_on {t0 δ q : ℝ} {L Tm C : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hEvol : IsEvolutionSourceSolutionFrom t0 δ q L Tm C Ψ X0 X1)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), (xStarVal, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t)
    (hL_ne : ∀ t, 0 < t → L t ≠ 0) (hC0 : C 0 = 0)
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C Ψ X0 X1) volume t0 t) :
    IsBurgersMovingBoundarySolution δ q L Tm C (evolutionToBurgers Ψ X0 X1)
      (evolutionInvBoundaryS Ψ X0 X1) := by
  have hg_cont := continuousOn_evolutionX0Integrand_of_on δ hEvol.hX_lt hEvol.hX0_diff
    hU_open hU_sub hΨ_reg hΨ_pos
  have hX0_hd : ∀ t, 0 < t → HasDerivAt X0 (-evolutionX0Integrand δ Ψ X0 t) t :=
    fun t ht ↦ hasDerivAt_of_eq_sub_integral hEvol.ht0 ht hg_cont hEvol.hX0_int
  refine (burgers_of_evol_on hEvol.hδ hEvol.hq hC0 hEvol.hC_pos hEvol.hC_diff hEvol.hX_lt
    hX0_hd hEvol.hX1_diff hU_open hU_sub hΨ_reg hΨ_pos hL_ne hEvol.hpde hEvol.hbc_i
    hEvol.hbc_iii hEvol.hX1_eq fun t ht hd_neg hcov hx_d0 hx_0 ↦ ?_).1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hd_neg τ (lt_of_lt_of_le (lt_min hEvol.ht0 ht) hτ.1)) (hH_integrable t ht)
  rw [hx_d0, hx_0, hEvol.hbc_ii t ht, intervalIntegral.integral_symm 0, ← hcov t0 hEvol.ht0, hftc]
  ring_nf

/-- Theorem 3.2 (`\eqref{C}`–`\eqref{ache}` ⟹ `\eqref{b4}`, `\eqref{b6}`–`\eqref{b9}`):
upper-half-plane basepoint-`t0` (`t0 > 0`) specialization of `theorem_3_2_on`. If `(Ψ, X0*, X1*)`
solves the basepoint-`t0` two-free-boundary nonlinear evolution problem with `Ψ ∈ C^2` and
`Ψ > 0` on `[X0*(t), X1*(t)]`, then `(x*, S)` defined by `\eqref{trans}` and `\eqref{ese}`
solves the Burgers moving-boundary problem. -/
theorem theorem_3_2 {t0 δ q : ℝ} {L Tm C : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    (hEvol : IsEvolutionSourceSolutionFrom t0 δ q L Tm C Ψ X0 X1)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) {p : ℝ × ℝ | 0 < p.2})
    (hΨ_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t)
    (hL_ne : ∀ t, 0 < t → L t ≠ 0) (hC0 : C 0 = 0)
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C Ψ X0 X1) volume t0 t) :
    IsBurgersMovingBoundarySolution δ q L Tm C (evolutionToBurgers Ψ X0 X1)
      (evolutionInvBoundaryS Ψ X0 X1) :=
  theorem_3_2_on hEvol (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hΨ_reg hΨ_pos hL_ne hC0 hH_integrable

/-- Impossibility of the literal basepoint-`0` `IsEvolutionSourceSolution` hypotheses of
Theorem 3.2 on an open neighborhood `U` of `{(x*, t) | 0 < t ∧ X0*(t) ≤ x* ≤ X1*(t)}`:
constructing the Burgers solution `(x*, S)` via `burgers_of_evol_on` forces `x*(0, t) = X0(t) → 0`
as `t → 0⁺`, contradicting `theorem_3_1_basepoint_zero_impossible_on`. -/
theorem theorem_3_2_basepoint_zero_impossible_on {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hEvol : IsEvolutionSourceSolution δ q L Tm C Ψ X0 X1) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), (xStarVal, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U)
    (hΨ_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t)
    (hL_ne : ∀ t, 0 < t → L t ≠ 0) (hC0 : C 0 = 0)
    (hX0_int_integrable : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 +
        2 * δ * (X0 τ / Ψ (X0 τ) τ)) volume 0 t)
    (hInt_x_tendsto : Tendsto
      (fun t ↦ ∫ σ in (0 : ℝ)..evolutionInvBoundaryS Ψ X0 X1 t, evolutionToBurgers Ψ X0 X1 σ t)
      (𝓝[>] 0) (𝓝 0))
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C Ψ X0 X1) volume 0 t) : False := by
  have hg_cont := continuousOn_evolutionX0Integrand_of_on δ hEvol.hX_lt hEvol.hX0_diff
    hU_open hU_sub hΨ_reg hΨ_pos
  have hX0_hd : ∀ t, 0 < t → HasDerivAt X0 (-evolutionX0Integrand δ Ψ X0 t) t :=
    fun t ht ↦ hasDerivAt_of_eq_neg_integral_zero ht hg_cont hX0_int_integrable hEvol.hX0_int
  obtain ⟨hBurgers, hx_cd2, hx_y_pos, hx_zero_val⟩ := burgers_of_evol_on hEvol.hδ hEvol.hq hC0
    hEvol.hC_pos hEvol.hC_diff hEvol.hX_lt hX0_hd hEvol.hX1_diff hU_open hU_sub hΨ_reg hΨ_pos
    hL_ne hEvol.hpde hEvol.hbc_i hEvol.hbc_iii hEvol.hX1_eq
    fun t ht hd_neg _ hx_d0 hx_0 ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
        (fun τ hτ ↦ hd_neg τ hτ.1) (hH_integrable t ht)
        (by simpa using hInt_x_tendsto.const_mul (-δ))
        ((hd_neg t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [sub_zero] at hftc
      rw [hx_d0, hx_0, hEvol.hbc_ii t ht, intervalIntegral.integral_symm 0, mul_neg, ← neg_mul,
        hftc]
  let V : Set (ℝ × ℝ) := {p : ℝ × ℝ | ContDiffAt ℝ 2 (Function.uncurry
    (evolutionToBurgers Ψ X0 X1)) p}
  have hV_reg : ContDiffOn ℝ 2 (Function.uncurry (evolutionToBurgers Ψ X0 X1)) V :=
    fun _ hp ↦ hp.contDiffWithinAt
  have hX0_tendsto : Tendsto (fun t ↦ evolutionToBurgers Ψ X0 X1 0 t) (𝓝[>] 0) (𝓝 0) := by
    let f : ℝ → ℝ := fun τ ↦
      deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)
    have hcont : ContinuousOn (fun t ↦ -∫ τ in (0 : ℝ)..t, f τ) (uIcc 0 1) :=
      (intervalIntegral.continuousOn_primitive_interval'
        (hX0_int_integrable 1 zero_lt_one) left_mem_uIcc).neg
    have hlim : Tendsto (fun t ↦ -∫ τ in (0 : ℝ)..t, f τ) (𝓝[>] 0) (𝓝 0) := by
      have htend := (hcont 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
          (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self)))
      simpa only [intervalIntegral.integral_same, neg_zero] using htend
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hx_zero_val t ht, hEvol.hX0_int t ht]
  exact theorem_3_1_basepoint_zero_impossible_on hBurgers isOpen_setOf_contDiffAt hx_cd2 hV_reg
    hx_y_pos hX0_tendsto

/-- Upper-half-plane specialization of `theorem_3_2_basepoint_zero_impossible_on`. -/
theorem theorem_3_2_basepoint_zero_impossible {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ}
    (hEvol : IsEvolutionSourceSolution δ q L Tm C Ψ X0 X1)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) {p : ℝ × ℝ | 0 < p.2})
    (hΨ_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t)
    (hL_ne : ∀ t, 0 < t → L t ≠ 0) (hC0 : C 0 = 0)
    (hX0_int_integrable : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 +
        2 * δ * (X0 τ / Ψ (X0 τ) τ)) volume 0 t)
    (hInt_x_tendsto : Tendsto
      (fun t ↦ ∫ σ in (0 : ℝ)..evolutionInvBoundaryS Ψ X0 X1 t, evolutionToBurgers Ψ X0 X1 σ t)
      (𝓝[>] 0) (𝓝 0))
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C Ψ X0 X1) volume 0 t) : False :=
  theorem_3_2_basepoint_zero_impossible_on hEvol (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hΨ_reg hΨ_pos hL_ne hC0 hX0_int_integrable hInt_x_tendsto hH_integrable

/-! ### Composition from Stefan problem to evolution equation (Theorem 3.3) -/

private lemma hasDerivAt_stefanToBurgers_space_of_pos_on {δ : ℝ} {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {U : Set (ℝ × ℝ)} {t w : ℝ} (hδ : 0 < δ) (hS_nonneg : 0 ≤ S t) (hU_open : IsOpen U)
    (hU_sub : ∀ u ∈ Icc 0 (S t), (u, t) ∈ U) (hT_1 : ContDiffOn ℝ 1 (Function.uncurry T) U)
    (hw : w ∈ Icc 0 (S t)) (hΦ_pos : 0 < hopfColePotential C T S w t)
    (hdenom_pos : 0 < deriv (fun z ↦ T z t) w * hopfColePotential C T S w t + T w t ^ 2) :
    HasDerivAt (fun z ↦ stefanToBurgers δ C T S z t)
      ((deriv (fun u ↦ T u t) w * (δ * hopfColePotential C T S w t) + δ * T w t ^ 2) /
        (δ * hopfColePotential C T S w t) ^ 2) w ∧
      0 < deriv (fun z ↦ stefanToBurgers δ C T S z t) w := by
  obtain ⟨r, _, hsub⟩ := exists_interval_slice_of_Icc hS_nonneg hU_open hU_sub
  have hT_I : ContDiffOn ℝ 1 (fun z ↦ T z t) (Ioo (0 - r) (S t + r)) :=
    hT_1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ hsub hz)
  have hw_I : w ∈ Ioo (0 - r) (S t + r) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hdT : HasDerivAt (fun z ↦ T z t) (deriv (fun z ↦ T z t) w) w :=
    ((hT_I.differentiableOn one_ne_zero w hw_I).differentiableAt
      (isOpen_Ioo.mem_nhds hw_I)).hasDerivAt
  have hdΦ := (hasDerivAt_hopfColePotential_space (C := C) (S := S)
    (hT_I.continuousOn.mono fun _ hz ↦ by
      rw [uIcc_of_ge hw.2] at hz; exact ⟨by linarith [hw.1, hz.1], by linarith [hz.2]⟩)
    (hT_I.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo w hw_I)
    (hT_I.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hw_I))).const_mul δ
  have hne : δ * hopfColePotential C T S w t ≠ 0 := mul_ne_zero hδ.ne' hΦ_pos.ne'
  have hd : HasDerivAt (fun z ↦ stefanToBurgers δ C T S z t)
      ((deriv (fun u ↦ T u t) w * (δ * hopfColePotential C T S w t) + δ * T w t ^ 2) /
        (δ * hopfColePotential C T S w t) ^ 2) w :=
    (hdT.div hdΦ hne).congr_deriv (by field_simp [hne]; ring)
  refine ⟨hd, ?_⟩
  rw [hd.deriv, show deriv (fun u ↦ T u t) w * (δ * hopfColePotential C T S w t) + δ * T w t ^ 2 =
    δ * (deriv (fun u ↦ T u t) w * hopfColePotential C T S w t + T w t ^ 2) by ring]
  exact div_pos (mul_pos hδ hdenom_pos) (sq_pos_of_ne_zero hne)

private lemma burgersToEvolutionPsi_stefanToBurgers_on {δ : ℝ} {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {U : Set (ℝ × ℝ)} {t y : ℝ} (hδ : 0 < δ) (hS_nonneg : 0 ≤ S t)
    (hU_open : IsOpen U) (hU_sub : ∀ u ∈ Icc 0 (S t), (u, t) ∈ U)
    (hT_1 : ContDiffOn ℝ 1 (Function.uncurry T) U)
    (hΦ_pos : ∀ w ∈ Icc 0 (S t), 0 < hopfColePotential C T S w t)
    (hdenom_pos : ∀ w ∈ Icc 0 (S t), 0 < deriv (fun z ↦ T z t) w * hopfColePotential C T S w t +
      T w t ^ 2) (hy : y ∈ Icc 0 (S t)) :
    burgersToEvolutionPsi (stefanToBurgers δ C T S) S (stefanToBurgers δ C T S y t) t =
      stefanToEvolutionPsi δ C T S y t := by
  have hd := fun w hw ↦ hasDerivAt_stefanToBurgers_space_of_pos_on hδ hS_nonneg hU_open hU_sub hT_1
    hw (hΦ_pos w hw) (hdenom_pos w hw)
  rw [burgersToEvolutionPsi_apply (fun w hw ↦ (hd w hw).2) hy, (hd y hy).1.deriv]
  simp only [stefanToEvolutionPsi_def]; field_simp [hδ.ne', (hΦ_pos y hy).ne',
    (hdenom_pos y hy).ne']

/-- Parametric representation `\eqref{teoremaPsi}` expressing `Ψ(x*(y, t), t)` directly in
terms of the Stefan temperature `T(y, t)` and heat-potential denominator. -/
theorem burgersToEvolutionPsi_stefanToBurgers {δ : ℝ} {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {t y : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hΦ_pos : ∀ w ∈ Icc 0 (S t), 0 < hopfColePotential C T S w t)
    (hdenom_pos : ∀ w ∈ Icc 0 (S t), 0 < deriv (fun z ↦ T z t) w * hopfColePotential C T S w t +
      T w t ^ 2) (hy : y ∈ Icc 0 (S t)) :
    burgersToEvolutionPsi (stefanToBurgers δ C T S) S (stefanToBurgers δ C T S y t) t =
      stefanToEvolutionPsi δ C T S y t :=
  burgersToEvolutionPsi_stefanToBurgers_on hδ (hy.1.trans hy.2)
    (isOpen_lt continuous_const continuous_snd) (fun _ _ ↦ ht) (hT_reg.of_le one_le_two)
    hΦ_pos hdenom_pos hy

/-- Local `C^2` regularity of `Ψ(x*, t) = 1 / x*_y(y(x*, t), t)` on an open neighborhood `V` of
`{(x*, t) | 0 < t ∧ X0*(t) ≤ x* ≤ X1*(t)}` when `S` is `C^3` on `(0, ∞)`, `x*` is `C^3` on an
open neighborhood `U` of `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}`, and `x*_y > 0` on `[0, S(t)]`. -/
theorem contDiffOn_burgersToEvolutionPsi_of_on {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hS_pos : ∀ t, 0 < t → 0 < S t) (hS_reg : ContDiffOn ℝ 3 S (Ioi (0 : ℝ))) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) U)
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      (∀ t, 0 < t → ∀ xStarVal ∈ Icc (burgersLeftBoundary xStar t) (burgersRightBoundary xStar S t),
        (xStarVal, t) ∈ V) ∧
      ContDiffOn ℝ 2 (Function.uncurry (burgersToEvolutionPsi xStar S)) V := by
  refine ⟨{p | ContDiffAt ℝ 2 (Function.uncurry (burgersToEvolutionPsi xStar S)) p},
    isOpen_setOf_contDiffAt, fun t ht xStarVal hx ↦ ?_, fun _ hp ↦ hp.contDiffWithinAt⟩
  rw [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht] at hx
  have hx_at := contDiffAt_of_on hU_open (hU_sub t ht) hx_reg
  have hinv_cd : ContDiffAt ℝ 2 (Function.uncurry (spatialInvOn xStar (fun _ ↦ 0) S))
      (xStarVal, t) :=
    contDiffAt_spatialInvOn_2d_of_at_Icc (by norm_num) (fun y hy ↦ (hx_at y hy).of_le (by norm_num))
      continuousAt_const ((hS_reg t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)).continuousAt
      (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact (hS_pos τ hτ).le)
      (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact hx_y_pos τ hτ) hx
  obtain ⟨hy₀_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S)
    (hS_pos t ht).le (hx_y_pos t ht) hx
  set y₀ := spatialInvOn xStar (fun _ ↦ 0) S xStarVal t
  have hxy_cd : ContDiffAt ℝ 2
      (Function.uncurry fun w r ↦ deriv (fun z ↦ xStar z r) w) (y₀, t) :=
    contDiffAt_partial_space (n := 2) (hx_at y₀ hy₀_mem)
  have hcomp : ContDiffAt ℝ 2
      ((Function.uncurry fun w r ↦ deriv (fun z ↦ xStar z r) w) ∘
        fun p : ℝ × ℝ ↦ (Function.uncurry (spatialInvOn xStar (fun _ ↦ 0) S) p, p.2))
      (xStarVal, t) :=
    hxy_cd.comp (xStarVal, t) (hinv_cd.prodMk contDiffAt_snd)
  exact (contDiffAt_const.div hcomp (by
    dsimp only [Function.comp_def, Function.uncurry_def]
    exact (hx_y_pos t ht y₀ hy₀_mem).ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma stefan_burgers_setup_on {k : ℕ} {δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {U : Set (ℝ × ℝ)} (hk : 2 ≤ k) (hStefan : IsStefanSolution q L Tm T S)
    (hδ : 0 < δ) (hU_open : IsOpen U) (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hT_reg : ContDiffOn ℝ k (Function.uncurry T) U) (hS_reg : ContDiffOn ℝ k S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ k (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2) :
    let C := stefanCumulativeC L Tm S; let xStar := stefanToBurgers δ C T S
    let U' : Set (ℝ × ℝ) := {p : ℝ × ℝ | ContDiffAt ℝ k (Function.uncurry xStar) p}
    IsOpen U' ∧ (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U') ∧
      ContDiffOn ℝ k (Function.uncurry xStar) U' ∧
      IsBurgersMovingBoundarySolution δ q L Tm C xStar S ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) := by
  intro C xStar U'
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk1
  have hk2' : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hk_ne : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hU'_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U' := fun t ht y hy ↦ by
    have hT_at := contDiffAt_of_on hU_open (hU_sub t ht) hT_reg
    have hint_at : ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ ∫ u in S p.2..p.1, T u p.2) (y, t) :=
      contDiffAt_intervalIntegral_from_boundary (k := k) hk1
        (fun u hu ↦ hT_at u (by rw [uIcc_of_ge hy.2] at hu; exact Icc_subset_Icc_left hy.1 hu))
        ((hS_reg t ht).contDiffAt (isOpen_Ioi.mem_nhds ht))
    have hΦ_at : ContDiffAt ℝ k (Function.uncurry (hopfColePotential C T S)) (y, t) :=
      (((hC_reg t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)).comp (y, t) contDiffAt_snd :
        ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ C p.2) (y, t)).sub hint_at
    exact (hT_at y hy).div (contDiffAt_const.mul hΦ_at) (mul_ne_zero hδ.ne' (hΦ_pos t ht y hy).ne')
  refine ⟨isOpen_setOf_contDiffAt, hU'_sub, fun _ hp ↦ hp.contDiffWithinAt,
    stefan_to_burgers_on hStefan hδ (stefanCumulativeC_zero L Tm S) hC_pos
      (fun t ht ↦ ((hC_reg t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt hk_ne)
      hC_ode hU_open hU_sub (hT_reg.of_le hk2') hΦ_pos,
    fun t ht y hy ↦ (hasDerivAt_stefanToBurgers_space_of_pos_on hδ (hStefan.hS_pos t ht).le
      hU_open (hU_sub t ht) (hT_reg.of_le hk1') hy (hΦ_pos t ht y hy)
      (hdenom_pos t ht y hy)).2⟩

/-- Auxiliary integrand `\eqref{ache}` for the Stefan-to-evolution composition. -/
abbrev stefanEvolutionAux (δ : ℝ) (L Tm : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) : ℝ → ℝ :=
  let C := stefanCumulativeC L Tm S
  let xStar := stefanToBurgers δ C T S
  evolutionSourceAux δ L Tm C (burgersToEvolutionPsi xStar S)
    (burgersLeftBoundary xStar) (burgersRightBoundary xStar S)

/-- Basepoint-`t0` (`t0 > 0`) conclusion of Theorem 3.3 (`\label{teoremaPsi}`, `\eqref{front}`):
`IsEvolutionSourceSolutionFrom t0` together with the parametric formula `\eqref{teoremaPsi}` and
free-boundary formulas for `X0*(t)` and `X1*(t)`. -/
abbrev IsStefanToEvolutionSolutionFrom (t0 δ q : ℝ) (L Tm : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (S : ℝ → ℝ) : Prop :=
  let C := stefanCumulativeC L Tm S; let xStar := stefanToBurgers δ C T S
  let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar; let X1 := burgersRightBoundary xStar S
  IsEvolutionSourceSolutionFrom t0 δ q L Tm C Ψ X0 X1 ∧
    (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), Ψ (xStar y t) t = stefanToEvolutionPsi δ C T S y t) ∧
    (∀ t, 0 < t → X0 t = T 0 t / (δ * (C t - ∫ u in S t..0, T u t))) ∧
    (∀ t, 0 < t → X1 t = Tm t / (δ * C t))

/-- Basepoint-`t0` (`t0 > 0`) Theorem 3.3 (`\label{teoremaPsi}`, `\eqref{front}`) on an open
neighborhood `U` of `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}`, without requiring global
nonvanishing `Φ(y, t) ≠ 0` outside `[0, S(t)]` or `t → 0⁺` decay/integrability hypotheses:
composing `stefan_to_burgers_on` with `theorem_3_1_on` sends a regular Stefan solution `(T, S)`
to a basepoint-`t0` evolution solution `(Ψ, X0*, X1*)` with parametric formula
`\eqref{teoremaPsi}`. -/
theorem theorem_3_3_on {t0 δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (ht0 : 0 < t0) (hStefan : IsStefanSolution q L Tm T S) (hδ : 0 < δ)
    (hU_open : IsOpen U) (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hT_reg : ContDiffOn ℝ 3 (Function.uncurry T) U) (hS_reg : ContDiffOn ℝ 3 S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ 3 (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hL_ne : ∀ t, 0 < t → L t ≠ 0) (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2)
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (stefanEvolutionAux δ L Tm T S) volume t0 t) :
    IsStefanToEvolutionSolutionFrom t0 δ q L Tm T S := by
  obtain ⟨hU'_open, hU'_sub, hx_reg, hBurgers, hx_y_pos⟩ := stefan_burgers_setup_on (k := 3)
    (by norm_num) hStefan hδ hU_open hU_sub hT_reg hS_reg hC_reg hC_pos hC_ode hΦ_pos hdenom_pos
  refine ⟨theorem_3_1_on ht0 hBurgers hU'_open hU'_sub hx_reg hx_y_pos hL_ne hH_integrable,
    fun t ht y hy ↦ burgersToEvolutionPsi_stefanToBurgers_on hδ (hStefan.hS_pos t ht).le
      hU_open (hU_sub t ht) (hT_reg.of_le (by norm_num)) (hΦ_pos t ht) (hdenom_pos t ht) hy,
    fun t ht ↦ by simp [burgersLeftBoundary_of_pos ht, stefanToBurgers_def, hopfColePotential_def],
    fun t ht ↦ by simp [burgersRightBoundary_of_pos ht, stefanToBurgers_self,
      hStefan.hStefan_temp t ht]⟩

/-- Theorem 3.3 (`\label{teoremaPsi}`, `\eqref{front}`): upper-half-plane basepoint-`t0`
(`t0 > 0`) specialization of `theorem_3_3_on`. Composing `stefan_to_burgers` with `theorem_3_1`
sends a regular Stefan solution `(T, S)` (`\eqref{b1}`) to a basepoint-`t0` solution
`(Ψ, X0*, X1*)` of `\eqref{C}`–`\eqref{ache}` with parametric formula `\eqref{teoremaPsi}` and
free boundaries `X0*(t) = T(0, t) / (δ (C(t) - ∫_{S(t)}^0 T(u, t) du))` and
`X1*(t) = Tm(t) / (δ C(t))`. -/
theorem theorem_3_3 {t0 δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (ht0 : 0 < t0) (hStefan : IsStefanSolution q L Tm T S) (hδ : 0 < δ)
    (hT_reg : ContDiffOn ℝ 3 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hS_reg : ContDiffOn ℝ 3 S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ 3 (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hL_ne : ∀ t, 0 < t → L t ≠ 0) (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2)
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (stefanEvolutionAux δ L Tm T S) volume t0 t) :
    IsStefanToEvolutionSolutionFrom t0 δ q L Tm T S :=
  theorem_3_3_on ht0 hStefan hδ (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hT_reg hS_reg hC_reg hL_ne hC_pos hC_ode hΦ_pos hdenom_pos
    hH_integrable

/-- Impossibility of `t → 0⁺` decay `stefanToBurgers δ C T S 0 t → 0` for any `C^2` regular
Stefan solution `(T, S)` with `C > 0`, `C' = (L - Tm) S'`, `Φ > 0`, and positive slope
denominator on `[0, S(t)]`, via `stefan_to_burgers_on` and
`theorem_3_1_basepoint_zero_impossible_on`. -/
theorem theorem_3_3_basepoint_zero_impossible_on {δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hStefan : IsStefanSolution q L Tm T S) (hδ : 0 < δ) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) U) (hS_reg : ContDiffOn ℝ 2 S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ 2 (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2)
    (hX0_tendsto : Tendsto (fun t ↦ stefanToBurgers δ (stefanCumulativeC L Tm S) T S 0 t)
      (𝓝[>] 0) (𝓝 0)) : False := by
  obtain ⟨hU'_open, hU'_sub, hx_reg, hBurgers, hx_y_pos⟩ := stefan_burgers_setup_on le_rfl
    hStefan hδ hU_open hU_sub hT_reg hS_reg hC_reg hC_pos hC_ode hΦ_pos hdenom_pos
  exact theorem_3_1_basepoint_zero_impossible_on hBurgers hU'_open hU'_sub hx_reg hx_y_pos
    hX0_tendsto

/-- Upper-half-plane specialization of `theorem_3_3_basepoint_zero_impossible_on`. -/
theorem theorem_3_3_basepoint_zero_impossible {δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ}
    (hStefan : IsStefanSolution q L Tm T S) (hδ : 0 < δ)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hS_reg : ContDiffOn ℝ 2 S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ 2 (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2)
    (hX0_tendsto : Tendsto (fun t ↦ stefanToBurgers δ (stefanCumulativeC L Tm S) T S 0 t)
      (𝓝[>] 0) (𝓝 0)) : False :=
  theorem_3_3_basepoint_zero_impossible_on hStefan hδ (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hT_reg hS_reg hC_reg hC_pos hC_ode hΦ_pos hdenom_pos hX0_tendsto

/-- No `C^2` regular Stefan solution `(T, S)` with `C > 0`, `C' = (L - Tm) S'`, `Φ > 0`, and
positive slope denominator on `[0, S(t)]` can produce a basepoint-`0` evolution solution
`IsEvolutionSourceSolution` under the Stefan-to-evolution composition, via `stefan_to_burgers_on`
and `not_isEvolutionSourceSolution_of_burgers_on`. -/
theorem not_isEvolutionSourceSolution_of_stefan_on {δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hStefan : IsStefanSolution q L Tm T S) (hδ : 0 < δ) (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) U) (hS_reg : ContDiffOn ℝ 2 S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ 2 (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2) :
    let C := stefanCumulativeC L Tm S
    let xStar := stefanToBurgers δ C T S
    ¬ IsEvolutionSourceSolution δ q L Tm C (burgersToEvolutionPsi xStar S)
      (burgersLeftBoundary xStar) (burgersRightBoundary xStar S) := by
  obtain ⟨hU'_open, hU'_sub, hx_reg, hBurgers, hx_y_pos⟩ := stefan_burgers_setup_on le_rfl
    hStefan hδ hU_open hU_sub hT_reg hS_reg hC_reg hC_pos hC_ode hΦ_pos hdenom_pos
  exact not_isEvolutionSourceSolution_of_burgers_on hBurgers hU'_open hU'_sub hx_reg hx_y_pos

/-- Upper-half-plane specialization of `not_isEvolutionSourceSolution_of_stefan_on`. -/
theorem not_isEvolutionSourceSolution_of_stefan {δ q : ℝ} {L Tm : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ}
    (hStefan : IsStefanSolution q L Tm T S) (hδ : 0 < δ)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hS_reg : ContDiffOn ℝ 2 S (Ioi (0 : ℝ)))
    (hC_reg : ContDiffOn ℝ 2 (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)))
    (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t)
    (hC_ode : ∀ t, 0 < t → deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t)
    (hΦ_pos : ∀ t, 0 < t →
      ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential (stefanCumulativeC L Tm S) T S y t)
    (hdenom_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < deriv (fun z ↦ T z t) y * hopfColePotential (stefanCumulativeC L Tm S) T S y t +
        T y t ^ 2) :
    let C := stefanCumulativeC L Tm S
    let xStar := stefanToBurgers δ C T S
    ¬ IsEvolutionSourceSolution δ q L Tm C (burgersToEvolutionPsi xStar S)
      (burgersLeftBoundary xStar) (burgersRightBoundary xStar S) :=
  not_isEvolutionSourceSolution_of_stefan_on hStefan hδ (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hT_reg hS_reg hC_reg hC_pos hC_ode hΦ_pos hdenom_pos

end Papers.arxiv_2207_08907
