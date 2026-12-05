module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and Alexander Kalloniatis,
"Modelling host population support for combat adversaries", arXiv:2208.14823 (v1),
https://arxiv.org/abs/2208.14823. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2208_14823.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Analysis of the Symmetric Reduced Supporter ODE System

This module formalizes the analytic theory of the two-dimensional symmetric reduced supporter
combat-influence ODE system:
$$
\dot{B} = -k_R^L \frac{g}{1 + g} B, \qquad
\dot{g} = g (G_0 - 2 g) B \left(1 - \frac{B}{k_R^C}\right),
$$
with parameters $k_R^L, k_R^C, G_0 > 0$ and initial conditions $B_0 > 0$, $0 < g_0 < G_0 / 2$.

## Main declarations

- `Papers.arxiv_2208_14823.IsSymmSupporterSolOn`, `Papers.arxiv_2208_14823.IsSymmSupporterSol`,
  `Papers.arxiv_2208_14823.isSymmSupporterSolOn_of_symm_diag`: trajectory predicates for the
  symmetric reduced supporter ODE system and exact reduction from the symmetric 5D Model I system.
- `Papers.arxiv_2208_14823.symmSupporterDomain`, `Papers.arxiv_2208_14823.symmSupporterField`,
  `Papers.arxiv_2208_14823.contDiffOn_symmSupporterField`: smooth 2D vector field on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2208_14823.antitoneOn_B_of_isSymmSupporterSolOn`,
  `Papers.arxiv_2208_14823.symmSupporter_invariantBox`,
  `Papers.arxiv_2208_14823.strictMonoOn_g_of_B_zero_le_kCR`:
  monotonicity and strict box invariance.
- `Papers.arxiv_2208_14823.supporterExpFactor`, `Papers.arxiv_2208_14823.supporterGOfB`,
  `Papers.arxiv_2208_14823.supporterInvariant`,
  `Papers.arxiv_2208_14823.symmSupporter_firstIntegral_eq`,
  `Papers.arxiv_2208_14823.symmSupporter_g_eq_supporterGOfB`: exact first integral and explicit
  phase-space inversion $g(B)$.
- `Papers.arxiv_2208_14823.supporterRho`, `Papers.arxiv_2208_14823.supporterCapThreshold`,
  `Papers.arxiv_2208_14823.supporterExpFactor_at_kCR_gt_inv_iff`,
  `Papers.arxiv_2208_14823.supporterExpFactor_at_kCR_gt_inv_iff_of_lt`: threshold scale and
  carrying-capacity equivalence.
- `Papers.arxiv_2208_14823.existsUnique_symmSupporterSol`,
  `Papers.arxiv_2208_14823.symmSupporter_extinction_of_B_zero_le_kCR`,
  `Papers.arxiv_2208_14823.symmSupporter_extinction_of_capThreshold_lt_kCR`,
  `Papers.arxiv_2208_14823.supporterDepletionFloor`,
  `Papers.arxiv_2208_14823.symmSupporter_depletion_of_kCR_le_capThreshold`,
  `Papers.arxiv_2208_14823.symmSupporter_tendsto_zero_iff_of_kCR_lt_B_zero`: global existence,
  uniqueness, and complete extinction/depletion dichotomy.
- `Papers.arxiv_2208_14823.supporterCapThreshold_eq_div`,
  `Papers.arxiv_2208_14823.abs_supporterCapThreshold_sub_leading_le`,
  `Papers.arxiv_2208_14823.supporterCapThreshold_binomial_approx_of_lt_one`,
  `Papers.arxiv_2208_14823.supporterCapThreshold_sub_leading_isBigO`:
  binomial expansion bounds and large-$k_R^L$ asymptotic $O(B_0^3 / (k_R^L)^2)$ estimate.

## Source correspondence

Anchored to `pre_review_version.tex`, Section 3.2
(, lines 386–455, arXiv:2208.14823v1):
- Eq. (9): `IsSymmSupporterSolOn`, `IsSymmSupporterSol`,
  `isSymmSupporterSolOn_of_symm_diag`, `symmSupporterField`, `contDiffOn_symmSupporterField`,
  `existsUnique_symmSupporterSol`.
- Sign & monotonicity bullets (lines 401–405): `symmSupporter_B_deriv_nonpos`,
  `antitoneOn_B_of_isSymmSupporterSolOn`, `strictMonoOn_g_of_B_zero_le_kCR`,
  `symmSupporter_extinction_of_B_zero_le_kCR`.
- Eq. (10): `supporterInvariant`, `hasDerivWithinAt_supporterInvariant_zero`,
  `symmSupporter_deriv_B_div_deriv_g`, `symmSupporter_deriv_B_div_deriv_g_of_nhds`,
  `symmSupporter_firstIntegral_eq`.
- Eq. (11): `supporterExpFactor`, `supporterGOfB`,
  `symmSupporter_g_eq_supporterGOfB`, `supporterExpFactor_min_at_kCR`.
- Eqs. (12)–(13): `supporterRho`, `supporterCapThreshold`,
  `supporterExpFactor_at_kCR_gt_inv_iff`, `supporterExpFactor_at_kCR_gt_inv_iff_of_lt`,
  `symmSupporter_extinction_of_capThreshold_lt_kCR`,
  `symmSupporter_depletion_of_kCR_le_capThreshold`,
  `symmSupporter_tendsto_zero_iff_of_kCR_lt_B_zero`, `symmSupporter_tendsto_zero_iff`.
- Figure 5: `exists_symmSupporter_fig5_extinction_witness`,
  `exists_symmSupporter_fig5_depletion_witness`.
- Eq. (14): `supporterCapThreshold_eq_div`,
  `abs_supporterCapThreshold_sub_leading_le`, `supporterCapThreshold_binomial_approx_of_lt_one`,
  `supporterCapThreshold_sub_leading_isBigO`, `symmSupporter_extinction_of_leading_le_kCR`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2208_14823

/-! ### 1. Symmetric Reduced Supporter ODE System and Smooth 2D Vector Field -/

section SystemDefinitions

/-- A pair `(B, g)` satisfies the symmetric reduced supporter ODE system on `S ⊆ ℝ`. -/
def IsSymmSupporterSolOn (kLR kCR G₀ : ℝ) (S : Set ℝ) (B g : ℝ → ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt B (-kLR * (g t / (1 + g t)) * B t) S t ∧
    HasDerivWithinAt g (g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)) S t

lemma isSymmSupporterSolOn_def (kLR kCR G₀ : ℝ) (S : Set ℝ) (B g : ℝ → ℝ) :
    IsSymmSupporterSolOn kLR kCR G₀ S B g =
      ∀ t ∈ S,
        HasDerivWithinAt B (-kLR * (g t / (1 + g t)) * B t) S t ∧
        HasDerivWithinAt g (g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)) S t := rfl

@[simp, grind =]
lemma isSymmSupporterSolOn_iff (kLR kCR G₀ : ℝ) (S : Set ℝ) (B g : ℝ → ℝ) :
    IsSymmSupporterSolOn kLR kCR G₀ S B g ↔
      ∀ t ∈ S,
        HasDerivWithinAt B (-kLR * (g t / (1 + g t)) * B t) S t ∧
        HasDerivWithinAt g (g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)) S t := Iff.rfl

/-- Restricting a solution to a subset preserves `IsSymmSupporterSolOn`. -/
lemma IsSymmSupporterSolOn.mono {kLR kCR G₀ : ℝ} {S₁ S₂ : Set ℝ} {B g : ℝ → ℝ}
    (h : IsSymmSupporterSolOn kLR kCR G₀ S₂ B g) (hsub : S₁ ⊆ S₂) :
    IsSymmSupporterSolOn kLR kCR G₀ S₁ B g :=
  fun t ht ↦ ⟨(h t (hsub ht)).1.mono hsub, (h t (hsub ht)).2.mono hsub⟩

/-- A global forward solution `(B, g)` of the symmetric reduced supporter ODE system on `[0, ∞)`. -/
def IsSymmSupporterSol (kLR kCR G₀ : ℝ) (B g : ℝ → ℝ) : Prop :=
  IsSymmSupporterSolOn kLR kCR G₀ (Ici 0) B g

lemma isSymmSupporterSol_def (kLR kCR G₀ : ℝ) (B g : ℝ → ℝ) :
    IsSymmSupporterSol kLR kCR G₀ B g = IsSymmSupporterSolOn kLR kCR G₀ (Ici 0) B g := rfl

@[simp, grind =]
lemma isSymmSupporterSol_iff (kLR kCR G₀ : ℝ) (B g : ℝ → ℝ) :
    IsSymmSupporterSol kLR kCR G₀ B g ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt B (-kLR * (g t / (1 + g t)) * B t) (Ici 0) t ∧
        HasDerivWithinAt g (g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)) (Ici 0) t := Iff.rfl

/-- Open half-plane `{(B, g) ∈ ℝ² | g > -1}` on which the vector field is smooth. -/
def symmSupporterDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 < x 1}

lemma symmSupporterDomain_def :
    symmSupporterDomain = {x : EuclideanSpace ℝ (Fin 2) | -1 < x 1} := rfl

@[simp, grind =]
lemma mem_symmSupporterDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ symmSupporterDomain ↔ -1 < x 1 := Iff.rfl

/-- `symmSupporterDomain = {(B, g) | g > -1}` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_symmSupporterDomain : IsOpen symmSupporterDomain :=
  isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

/-- Autonomous 2D vector field of the symmetric reduced supporter ODE system. -/
noncomputable def symmSupporterField (kLR kCR G₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2
    ![-kLR * (x 1 / (1 + x 1)) * x 0, x 1 * (G₀ - 2 * x 1) * x 0 * (1 - x 0 / kCR)]

lemma symmSupporterField_def (kLR kCR G₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmSupporterField kLR kCR G₀ x = WithLp.toLp 2
      ![-kLR * (x 1 / (1 + x 1)) * x 0, x 1 * (G₀ - 2 * x 1) * x 0 * (1 - x 0 / kCR)] := rfl

@[simp, grind =]
lemma symmSupporterField_apply_zero (kLR kCR G₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmSupporterField kLR kCR G₀ x 0 = -kLR * (x 1 / (1 + x 1)) * x 0 := rfl

@[simp, grind =]
lemma symmSupporterField_apply_one (kLR kCR G₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmSupporterField kLR kCR G₀ x 1 = x 1 * (G₀ - 2 * x 1) * x 0 * (1 - x 0 / kCR) := rfl

/-- The 2D vector field `symmSupporterField kLR kCR G₀` is `C^∞` on `symmSupporterDomain`. -/
theorem contDiffOn_symmSupporterField (kLR kCR G₀ : ℝ) :
    ContDiffOn ℝ ∞ (symmSupporterField kLR kCR G₀) symmSupporterDomain := by
  have hpi : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![-kLR * (x 1 / (1 + x 1)) * x 0,
        x 1 * (G₀ - 2 * x 1) * x 0 * (1 - x 0 / kCR)]) symmSupporterDomain := by
    rw [contDiffOn_pi]
    intro i
    have h0 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) symmSupporterDomain :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) symmSupporterDomain :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (contDiffOn_const.mul (h1.div (contDiffOn_const.add h1) fun x hx ↦ by
        have : -1 < x 1 := hx; linarith)).mul h0
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      exact ((h1.mul (contDiffOn_const.sub (contDiffOn_const.mul h1))).mul h0).mul
        (contDiffOn_const.sub (h0.div_const kCR))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- Equivalence between `IsSymmSupporterSolOn` and the 2D vector-field ODE on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymmSupporterSolOn_iff_hasDerivWithinAt_field (kLR kCR G₀ : ℝ) (S : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSymmSupporterSolOn kLR kCR G₀ S (fun t ↦ γ t 0) (fun t ↦ γ t 1) ↔
      ∀ t ∈ S, HasDerivWithinAt γ (symmSupporterField kLR kCR G₀ (γ t)) S t := by
  constructor
  · intro h t ht
    rcases h t ht with ⟨hB, hg⟩
    have hpi : HasDerivWithinAt (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ) (γ s))
        ![-kLR * (γ t 1 / (1 + γ t 1)) * γ t 0,
          γ t 1 * (G₀ - 2 * γ t 1) * γ t 0 * (1 - γ t 0 / kCR)] S t := by
      rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      · exact hB
      · exact hg
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi).congr
      (fun s _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply (γ s))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply (γ t))
  · intro h t ht
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht),
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)⟩

/-- Exact algebraic reduction of the symmetric 5D supporter rates (`B = R`, `g = γ`,
`g + γ + Γ = G₀`) in the sharp Heaviside regime (`Θ = 1`) to the 2D system . -/
theorem isSymmSupporterSolOn_of_symm_diag {kLR kCR G₀ : ℝ} {S : Set ℝ} {B R g γ Γ : ℝ → ℝ}
    (hBR : ∀ t ∈ S, B t = R t) (hgγ : ∀ t ∈ S, g t = γ t)
    (htot : ∀ t ∈ S, g t + γ t + Γ t = G₀)
    (hB : ∀ t ∈ S, HasDerivWithinAt B (-kLR * supportModulation (g t) (γ t) * R t) S t)
    (hg : ∀ t ∈ S, HasDerivWithinAt g (g t * Γ t * R t * (1 - R t / kCR)) S t) :
    IsSymmSupporterSolOn kLR kCR G₀ S B g := by
  intro t ht
  refine ⟨(hB t ht).congr_deriv ?_, (hg t ht).congr_deriv ?_⟩
  · rw [supportModulation_apply, hBR t ht, hgγ t ht]; ring
  · have hΓ : Γ t = G₀ - 2 * g t := by linarith [htot t ht, hgγ t ht]
    rw [hBR t ht, hΓ]

end SystemDefinitions

/-! ### 2. Sign Laws, Monotonicity, and Automatic Positive Invariance -/

section SignAndInvariance

/-- The right-hand side of the `B`-equation is nonpositive whenever `kLR, B, g ≥ 0`. -/
theorem symmSupporter_B_deriv_nonpos {kLR B g : ℝ} (hkLR : 0 ≤ kLR) (hB : 0 ≤ B) (hg : 0 ≤ g) :
    -kLR * (g / (1 + g)) * B ≤ 0 := by
  have : 0 ≤ kLR * (g / (1 + g)) * B :=
    mul_nonneg (mul_nonneg hkLR (div_nonneg hg (by linarith))) hB
  linarith

/-- The right-hand side of the `B`-equation is strictly negative whenever `kLR, B, g > 0`. -/
theorem symmSupporter_B_deriv_neg {kLR B g : ℝ} (hkLR : 0 < kLR) (hB : 0 < B) (hg : 0 < g) :
    -kLR * (g / (1 + g)) * B < 0 := by
  have : 0 < kLR * (g / (1 + g)) * B := mul_pos (mul_pos hkLR (div_pos hg (by linarith))) hB
  linarith

/-- The right-hand side of the `g`-equation is nonnegative for `0 < kCR`, `0 ≤ B ≤ kCR`,
`0 ≤ g ≤ G₀ / 2`. -/
theorem symmSupporter_g_deriv_nonneg {kCR G₀ B g : ℝ} (hkCR : 0 < kCR) (hB0 : 0 ≤ B)
    (hBk : B ≤ kCR) (hg0 : 0 ≤ g) (hgG : 2 * g ≤ G₀) :
    0 ≤ g * (G₀ - 2 * g) * B * (1 - B / kCR) :=
  mul_nonneg (mul_nonneg (mul_nonneg hg0 (sub_nonneg.mpr hgG)) hB0)
    (sub_nonneg.mpr ((div_le_one hkCR).mpr hBk))

/-- The right-hand side of the `g`-equation is strictly positive for `0 < kCR`, `0 < B < kCR`,
`0 < g < G₀ / 2`. -/
theorem symmSupporter_g_deriv_pos {kCR G₀ B g : ℝ} (hkCR : 0 < kCR) (hB0 : 0 < B) (hBk : B < kCR)
    (hg0 : 0 < g) (hgG : 2 * g < G₀) :
    0 < g * (G₀ - 2 * g) * B * (1 - B / kCR) :=
  mul_pos (mul_pos (mul_pos hg0 (sub_pos.mpr hgG)) hB0) (sub_pos.mpr ((div_lt_one hkCR).mpr hBk))

/-- Along any solution on a convex set `S` with `kLR ≥ 0` and `B, g ≥ 0`, `B` is antitone. -/
theorem antitoneOn_B_of_isSymmSupporterSolOn {kLR kCR G₀ : ℝ} {S : Set ℝ} {B g : ℝ → ℝ}
    (hS : Convex ℝ S) (hsol : IsSymmSupporterSolOn kLR kCR G₀ S B g) (hkLR : 0 ≤ kLR)
    (hnn : ∀ t ∈ S, 0 ≤ B t ∧ 0 ≤ g t) :
    AntitoneOn B S :=
  antitoneOn_of_hasDerivWithinAt_nonpos hS (fun t ht ↦ (hsol t ht).1.continuousWithinAt)
    (fun t ht ↦ (hsol t (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ symmSupporter_B_deriv_nonpos hkLR (hnn t (interior_subset ht)).1
      (hnn t (interior_subset ht)).2)

/-- Along any solution on a convex set `S` with `kLR > 0` and `B, g > 0`, `B` is strictly
decreasing. -/
theorem strictAntiOn_B_of_isSymmSupporterSolOn {kLR kCR G₀ : ℝ} {S : Set ℝ} {B g : ℝ → ℝ}
    (hS : Convex ℝ S) (hsol : IsSymmSupporterSolOn kLR kCR G₀ S B g) (hkLR : 0 < kLR)
    (hpos : ∀ t ∈ S, 0 < B t ∧ 0 < g t) :
    StrictAntiOn B S :=
  strictAntiOn_of_hasDerivWithinAt_neg hS (fun t ht ↦ (hsol t ht).1.continuousWithinAt)
    (fun t ht ↦ (hsol t (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ symmSupporter_B_deriv_neg hkLR (hpos t (interior_subset ht)).1
      (hpos t (interior_subset ht)).2)

/-- Multiplicative positivity barrier: `y 0 > 0` and `y' = c * y` on `[0, t]` imply `y t > 0`. -/
private lemma pos_of_hasDerivWithinAt_mul {y c : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn c (Icc 0 t))
    (hyd : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (c s * y s) (Icc 0 t) s) (hy0 : 0 < y 0) :
    0 < y t := by
  by_contra hnot
  have hyt : y t ≤ 0 := not_lt.mp hnot
  have hy_cont : ContinuousOn y (Icc 0 t) := fun s hs ↦ (hyd s hs).continuousWithinAt
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ 0}
  have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hyt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by
    have h0 : y 0 ≤ 0 := h ▸ hmem.2
    linarith)
  have hpos_before : ∀ s ∈ Ico 0 tstar, 0 < y s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle⟩)
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hc).bddBelow
  let M : ℝ := max (-m) 0
  have hcM : ∀ s ∈ Icc 0 t, 0 ≤ c s + M := fun s hs ↦ by
    have hms : m ≤ c s := hm ⟨s, hs, rfl⟩
    linarith [le_max_left (-m) 0]
  let w : ℝ → ℝ := fun s ↦ y s * Real.exp (M * s)
  have hsub : Icc 0 tstar ⊆ Icc 0 t := Icc_subset_Icc_right hmem.1.2
  have hw_mono : MonotoneOn w (Icc 0 tstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      ((hy_cont.mono hsub).mul (Continuous.continuousOn (by fun_prop)))
      (f' := fun s ↦ (c s + M) * y s * Real.exp (M * s)) ?_ ?_
    · intro s hs
      have hy_s := (hyd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)
      have hexp_s : HasDerivWithinAt (fun r ↦ Real.exp (M * r)) (M * Real.exp (M * s))
          (interior (Icc 0 tstar)) s :=
        (((hasDerivAt_id' s).const_mul M).exp.hasDerivWithinAt).congr_deriv (by ring)
      exact (hy_s.mul hexp_s).congr_deriv (by ring)
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonneg (mul_nonneg (hcM s (hsub (Ioo_subset_Icc_self hs)))
        (hpos_before s ⟨hs.1.le, hs.2⟩).le) (Real.exp_pos _).le
  have hle : w 0 ≤ w tstar := hw_mono ⟨le_rfl, hlt0.le⟩ ⟨hlt0.le, le_rfl⟩ hlt0.le
  have hw0 : 0 < w 0 := by simpa [w] using hy0
  have hwt : w tstar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmem.2 (Real.exp_pos _).le
  linarith

/-- Any solution on `[0, t]` starting in `(0, ∞) × (0, G₀ / 2)` stays in
`(0, B 0] × (0, G₀ / 2)`. -/
private lemma symmSupporter_invariantBox_Icc {kLR kCR G₀ t : ℝ} {B g : ℝ → ℝ} (ht : 0 ≤ t)
    (hsol : IsSymmSupporterSolOn kLR kCR G₀ (Icc 0 t) B g) (hkLR : 0 < kLR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    ∀ s ∈ Icc 0 t, 0 < B s ∧ B s ≤ B 0 ∧ 0 < g s ∧ g s < G₀ / 2 := by
  have hB_cont : ContinuousOn B (Icc 0 t) := fun s hs ↦ (hsol s hs).1.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 t) := fun s hs ↦ (hsol s hs).2.continuousWithinAt
  have hg_pos : ∀ s ∈ Icc 0 t, 0 < g s := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact pos_of_hasDerivWithinAt_mul hs.1 (c := fun r ↦ (G₀ - 2 * g r) * B r * (1 - B r / kCR))
      (((continuousOn_const.sub (continuousOn_const.mul (hg_cont.mono hsub))).mul
        (hB_cont.mono hsub)).mul (continuousOn_const.sub ((hB_cont.mono hsub).div_const kCR)))
      (fun r hr ↦ ((hsol r (hsub hr)).2.mono hsub).congr_deriv (by ring)) hg0
  have hB_pos : ∀ s ∈ Icc 0 t, 0 < B s := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact pos_of_hasDerivWithinAt_mul hs.1 (c := fun r ↦ -kLR * (g r / (1 + g r)))
      (continuousOn_const.mul ((hg_cont.mono hsub).div
        (continuousOn_const.add (hg_cont.mono hsub)) fun r hr ↦ by linarith [hg_pos r (hsub hr)]))
      (fun r hr ↦ (hsol r (hsub hr)).1.mono hsub) hB0
  have hg_lt : ∀ s ∈ Icc 0 t, g s < G₀ / 2 := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hpos := pos_of_hasDerivWithinAt_mul hs.1 (y := fun r ↦ G₀ - 2 * g r)
      (c := fun r ↦ -2 * g r * B r * (1 - B r / kCR))
      (((continuousOn_const.mul (hg_cont.mono hsub)).mul (hB_cont.mono hsub)).mul
        (continuousOn_const.sub ((hB_cont.mono hsub).div_const kCR)))
      (fun r hr ↦ (((hsol r (hsub hr)).2.mono hsub).const_mul 2 |>.const_sub G₀).congr_deriv
        (by ring)) (by linarith)
    linarith
  have hB_anti := antitoneOn_B_of_isSymmSupporterSolOn (convex_Icc 0 t) hsol hkLR.le
    (fun s hs ↦ ⟨(hB_pos s hs).le, (hg_pos s hs).le⟩)
  exact fun s hs ↦ ⟨hB_pos s hs, hB_anti ⟨le_rfl, ht⟩ hs hs.1, hg_pos s hs, hg_lt s hs⟩

/-- Automatic positive invariance on `[0, T)`: solutions starting at `0 < B 0`, `0 < g 0 < G₀ / 2`
with `0 < kLR` remain in `(0, B 0] × (0, G₀ / 2)` throughout `[0, T)`. -/
theorem symmSupporter_invariantBox_Ico {kLR kCR G₀ T : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSolOn kLR kCR G₀ (Ico 0 T) B g) (hkLR : 0 < kLR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    ∀ t ∈ Ico 0 T, 0 < B t ∧ B t ≤ B 0 ∧ 0 < g t ∧ g t < G₀ / 2 := fun t ht ↦
  symmSupporter_invariantBox_Icc ht.1 (hsol.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
    hkLR hB0 hg0 hg0G t ⟨ht.1, le_rfl⟩

/-- Automatic positive invariance and strict decrease of `B` on `[0, ∞)` for any global forward
solution starting at `0 < B 0`, `0 < g 0 < G₀ / 2` with `0 < kLR`. -/
theorem symmSupporter_invariantBox {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    (∀ t ∈ Ici (0 : ℝ), 0 < B t ∧ B t ≤ B 0 ∧ 0 < g t ∧ g t < G₀ / 2) ∧
      StrictAntiOn B (Ici 0) := by
  have hbox : ∀ t ∈ Ici (0 : ℝ), 0 < B t ∧ B t ≤ B 0 ∧ 0 < g t ∧ g t < G₀ / 2 := fun t ht ↦
    symmSupporter_invariantBox_Icc ht (hsol.mono Icc_subset_Ici_self) hkLR hB0 hg0 hg0G t
      ⟨ht, le_rfl⟩
  exact ⟨hbox, strictAntiOn_B_of_isSymmSupporterSolOn (convex_Ici 0) hsol hkLR
    (fun t ht ↦ ⟨(hbox t ht).1, (hbox t ht).2.2.1⟩)⟩

/-- When `B 0 ≤ kCR`, `g` has strictly positive derivative for all `t > 0` and is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_g_of_B_zero_le_kCR {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hB0k : B 0 ≤ kCR) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    StrictMonoOn g (Ici 0) := by
  obtain ⟨hbox, hB_anti⟩ := symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun t ht ↦ (hsol t ht).2.continuousWithinAt)
    (fun t ht ↦ (hsol t (interior_subset ht)).2.mono interior_subset) ?_
  intro t ht
  rw [interior_Ici] at ht
  have hb := hbox t ht.le
  exact symmSupporter_g_deriv_pos hkCR hb.1 ((hB_anti le_rfl ht.le ht).trans_le hB0k) hb.2.2.1
    (by linarith [hb.2.2.2])

end SignAndInvariance

/-! ### 3. Exact First Integral and Explicit Phase-Space Curve -/

section FirstIntegral

/-- Exponential phase-space factor
`h(B) = ((1 + g₀) / (G₀ - 2 * g₀)) * exp (((G₀ + 2) / (2 * kLR * kCR)) * q(B))`,
where `q(B) = (B - B₀) * (B + B₀ - 2 * kCR)`. -/
noncomputable def supporterExpFactor (kLR kCR G₀ B₀ g₀ B : ℝ) : ℝ :=
  ((1 + g₀) / (G₀ - 2 * g₀)) *
    Real.exp ((G₀ + 2) / (2 * kLR * kCR) * ((B - B₀) * (B + B₀ - 2 * kCR)))

lemma supporterExpFactor_def (kLR kCR G₀ B₀ g₀ B : ℝ) :
    supporterExpFactor kLR kCR G₀ B₀ g₀ B =
      ((1 + g₀) / (G₀ - 2 * g₀)) *
        Real.exp ((G₀ + 2) / (2 * kLR * kCR) * ((B - B₀) * (B + B₀ - 2 * kCR))) := rfl

/-- Explicit phase-space relation `g(B) = (G₀ * h(B) - 1) / (1 + 2 * h(B))`. -/
noncomputable def supporterGOfB (kLR kCR G₀ B₀ g₀ B : ℝ) : ℝ :=
  (G₀ * supporterExpFactor kLR kCR G₀ B₀ g₀ B - 1) /
    (1 + 2 * supporterExpFactor kLR kCR G₀ B₀ g₀ B)

lemma supporterGOfB_def (kLR kCR G₀ B₀ g₀ B : ℝ) :
    supporterGOfB kLR kCR G₀ B₀ g₀ B =
      (G₀ * supporterExpFactor kLR kCR G₀ B₀ g₀ B - 1) /
        (1 + 2 * supporterExpFactor kLR kCR G₀ B₀ g₀ B) := rfl

/-- Conserved first integral
`I(B, g) = (B^2 - 2 * kCR * B) - (2 * kLR * kCR / (G₀ + 2)) * log ((1 + g) / (G₀ - 2 * g))`. -/
noncomputable def supporterInvariant (kLR kCR G₀ B g : ℝ) : ℝ :=
  (B ^ 2 - 2 * kCR * B) - (2 * kLR * kCR / (G₀ + 2)) * Real.log ((1 + g) / (G₀ - 2 * g))

lemma supporterInvariant_def (kLR kCR G₀ B g : ℝ) :
    supporterInvariant kLR kCR G₀ B g =
      (B ^ 2 - 2 * kCR * B) -
        (2 * kLR * kCR / (G₀ + 2)) * Real.log ((1 + g) / (G₀ - 2 * g)) := rfl

/-- Positivity of `supporterExpFactor` whenever `-1 < g₀` and `2 * g₀ < G₀`. -/
theorem supporterExpFactor_pos {kLR kCR G₀ B₀ g₀ B : ℝ} (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀) :
    0 < supporterExpFactor kLR kCR G₀ B₀ g₀ B :=
  mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)

/-- Value of `supporterExpFactor` at the initial force size `B = B₀`. -/
@[simp, grind =]
theorem supporterExpFactor_at_initial (kLR kCR G₀ B₀ g₀ : ℝ) :
    supporterExpFactor kLR kCR G₀ B₀ g₀ B₀ = (1 + g₀) / (G₀ - 2 * g₀) := by
  simp [supporterExpFactor_def]

/-- Algebraic inversion of `h = (1 + g) / (G₀ - 2 * g)` to `g = (G₀ * h - 1) / (1 + 2 * h)`. -/
private lemma frac_inv_g {G₀ g : ℝ} (hG₀ : 0 < G₀) (hgG : 2 * g < G₀) :
    (G₀ * ((1 + g) / (G₀ - 2 * g)) - 1) / (1 + 2 * ((1 + g) / (G₀ - 2 * g))) = g := by
  have hden : G₀ - 2 * g ≠ 0 := by linarith
  have hden2 : 1 + 2 * ((1 + g) / (G₀ - 2 * g)) ≠ 0 := by
    have hEq : 1 + 2 * ((1 + g) / (G₀ - 2 * g)) = (G₀ + 2) / (G₀ - 2 * g) := by
      field_simp [hden]; ring
    rw [hEq]; exact div_ne_zero (by linarith) hden
  rw [div_eq_iff hden2]
  have hmul : (G₀ * ((1 + g) / (G₀ - 2 * g)) - 1) * (G₀ - 2 * g) =
      g * (1 + 2 * ((1 + g) / (G₀ - 2 * g))) * (G₀ - 2 * g) := by
    have h1 : (1 + g) / (G₀ - 2 * g) * (G₀ - 2 * g) = 1 + g := div_mul_cancel₀ _ hden
    calc (G₀ * ((1 + g) / (G₀ - 2 * g)) - 1) * (G₀ - 2 * g)
        = G₀ * ((1 + g) / (G₀ - 2 * g) * (G₀ - 2 * g)) - (G₀ - 2 * g) := by ring
      _ = G₀ * (1 + g) - (G₀ - 2 * g) := by rw [h1]
      _ = g * (G₀ - 2 * g) + 2 * g * (1 + g) := by ring
      _ = g * (G₀ - 2 * g) + 2 * g * ((1 + g) / (G₀ - 2 * g) * (G₀ - 2 * g)) := by rw [h1]
      _ = g * (1 + 2 * ((1 + g) / (G₀ - 2 * g))) * (G₀ - 2 * g) := by ring
  exact mul_right_cancel₀ hden hmul

/-- Value of `supporterGOfB` at the initial force size `B = B₀`. -/
theorem supporterGOfB_at_initial {kLR kCR G₀ B₀ g₀ : ℝ} (hG₀ : 0 < G₀) (hg₀G : 2 * g₀ < G₀) :
    supporterGOfB kLR kCR G₀ B₀ g₀ B₀ = g₀ := by
  rw [supporterGOfB_def, supporterExpFactor_at_initial]; exact frac_inv_g hG₀ hg₀G

/-- Upper bound `supporterGOfB < G₀ / 2` whenever `0 < G₀`, `-1 < g₀`, and `2 * g₀ < G₀`. -/
theorem supporterGOfB_lt_half {kLR kCR G₀ B₀ g₀ B : ℝ} (hG₀ : 0 < G₀) (hg₀ : -1 < g₀)
    (hg₀G : 2 * g₀ < G₀) :
    supporterGOfB kLR kCR G₀ B₀ g₀ B < G₀ / 2 := by
  have hh := supporterExpFactor_pos (kLR := kLR) (kCR := kCR) (B₀ := B₀) (B := B) hg₀ hg₀G
  rw [supporterGOfB_def, div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith

/-- Sign equivalence: `0 < supporterGOfB` if and only if `1 / G₀ < supporterExpFactor`. -/
theorem supporterGOfB_pos_iff {kLR kCR G₀ B₀ g₀ B : ℝ} (hG₀ : 0 < G₀) (hg₀ : -1 < g₀)
    (hg₀G : 2 * g₀ < G₀) :
    0 < supporterGOfB kLR kCR G₀ B₀ g₀ B ↔ 1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ B := by
  have hh := supporterExpFactor_pos (kLR := kLR) (kCR := kCR) (B₀ := B₀) (B := B) hg₀ hg₀G
  rw [supporterGOfB_def, div_pos_iff_of_pos_right (by linarith), sub_pos, div_lt_iff₀ hG₀]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `supporterGOfB` with respect to `supporterExpFactor`. -/
theorem supporterGOfB_le_of_expFactor_le {kLR kCR G₀ B₀ g₀ B₁ B₂ : ℝ} (hG₀ : 0 < G₀)
    (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀)
    (hle : supporterExpFactor kLR kCR G₀ B₀ g₀ B₁ ≤ supporterExpFactor kLR kCR G₀ B₀ g₀ B₂) :
    supporterGOfB kLR kCR G₀ B₀ g₀ B₁ ≤ supporterGOfB kLR kCR G₀ B₀ g₀ B₂ := by
  have hh1 := supporterExpFactor_pos (kLR := kLR) (kCR := kCR) (B₀ := B₀) (B := B₁) hg₀ hg₀G
  have hh2 := supporterExpFactor_pos (kLR := kLR) (kCR := kCR) (B₀ := B₀) (B := B₂) hg₀ hg₀G
  rw [supporterGOfB_def, supporterGOfB_def, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Continuity of `B ↦ supporterGOfB kLR kCR G₀ B₀ g₀ B` on `ℝ`. -/
theorem continuous_supporterGOfB {kLR kCR G₀ B₀ g₀ : ℝ} (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀) :
    Continuous (supporterGOfB kLR kCR G₀ B₀ g₀) := by
  have hexp : Continuous (supporterExpFactor kLR kCR G₀ B₀ g₀) := by
    unfold supporterExpFactor; fun_prop
  refine (continuous_const.mul hexp |>.sub continuous_const).div
    (continuous_const.add (continuous_const.mul hexp)) fun B ↦ ?_
  linarith [supporterExpFactor_pos (kLR := kLR) (kCR := kCR) (B₀ := B₀) (B := B) hg₀ hg₀G]

/-- Global minimum of `supporterExpFactor` at `B = kCR`, with strict inequality for `B ≠ kCR`. -/
theorem supporterExpFactor_min_at_kCR {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hG₀ : 0 < G₀) (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀) (B : ℝ) :
    supporterExpFactor kLR kCR G₀ B₀ g₀ kCR ≤ supporterExpFactor kLR kCR G₀ B₀ g₀ B ∧
      (B ≠ kCR → supporterExpFactor kLR kCR G₀ B₀ g₀ kCR <
        supporterExpFactor kLR kCR G₀ B₀ g₀ B) := by
  have hc_pos : 0 < (1 + g₀) / (G₀ - 2 * g₀) := div_pos (by linarith) (by linarith)
  have hα_pos : 0 < (G₀ + 2) / (2 * kLR * kCR) := by positivity
  have hquad : ∀ x : ℝ, (x - B₀) * (x + B₀ - 2 * kCR) = (x - kCR) ^ 2 - (B₀ - kCR) ^ 2 :=
    fun x ↦ by ring
  refine ⟨?_, fun hne ↦ ?_⟩
  · rw [supporterExpFactor_def, supporterExpFactor_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_pos.le
    rw [hquad kCR, hquad B, sub_self, zero_pow two_ne_zero]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (B - kCR)]) hα_pos.le
  · rw [supporterExpFactor_def, supporterExpFactor_def]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc_pos
    rw [hquad kCR, hquad B, sub_self, zero_pow two_ne_zero]
    exact mul_lt_mul_of_pos_left (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]) hα_pos

/-- Global minimum of `supporterGOfB` at `B = kCR`. -/
theorem supporterGOfB_min_at_kCR {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hG₀ : 0 < G₀) (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀) (B : ℝ) :
    supporterGOfB kLR kCR G₀ B₀ g₀ kCR ≤ supporterGOfB kLR kCR G₀ B₀ g₀ B :=
  supporterGOfB_le_of_expFactor_le hG₀ hg₀ hg₀G
    (supporterExpFactor_min_at_kCR hkLR hkCR hG₀ hg₀ hg₀G B).1

/-- `supporterExpFactor` is strictly decreasing on `(-∞, kCR]`. -/
theorem supporterExpFactor_strictAntiOn_Iic {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR)
    (hkCR : 0 < kCR) (hG₀ : 0 < G₀) (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀) :
    StrictAntiOn (supporterExpFactor kLR kCR G₀ B₀ g₀) (Iic kCR) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  have hc_pos : 0 < (1 + g₀) / (G₀ - 2 * g₀) := div_pos (by linarith) (by linarith)
  have hα_pos : 0 < (G₀ + 2) / (2 * kLR * kCR) := by positivity
  rw [supporterExpFactor_def, supporterExpFactor_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ?_ hα_pos)) hc_pos
  have hdiff : (B₂ - B₀) * (B₂ + B₀ - 2 * kCR) - (B₁ - B₀) * (B₁ + B₀ - 2 * kCR) =
      (B₂ - B₁) * (B₁ + B₂ - 2 * kCR) := by ring
  have h2 : B₁ + B₂ - 2 * kCR < 0 := by linarith [show B₁ ≤ kCR from hB₁, show B₂ ≤ kCR from hB₂]
  nlinarith

/-- `supporterExpFactor` is strictly increasing on `[kCR, ∞)`. -/
theorem supporterExpFactor_strictMonoOn_Ici {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR)
    (hkCR : 0 < kCR) (hG₀ : 0 < G₀) (hg₀ : -1 < g₀) (hg₀G : 2 * g₀ < G₀) :
    StrictMonoOn (supporterExpFactor kLR kCR G₀ B₀ g₀) (Ici kCR) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  have hc_pos : 0 < (1 + g₀) / (G₀ - 2 * g₀) := div_pos (by linarith) (by linarith)
  have hα_pos : 0 < (G₀ + 2) / (2 * kLR * kCR) := by positivity
  rw [supporterExpFactor_def, supporterExpFactor_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ?_ hα_pos)) hc_pos
  have hdiff : (B₂ - B₀) * (B₂ + B₀ - 2 * kCR) - (B₁ - B₀) * (B₁ + B₀ - 2 * kCR) =
      (B₂ - B₁) * (B₁ + B₂ - 2 * kCR) := by ring
  have h2 : 0 < B₁ + B₂ - 2 * kCR := by linarith [show kCR ≤ B₁ from hB₁, show kCR ≤ B₂ from hB₂]
  nlinarith

/-- The time-derivative of `supporterInvariant kLR kCR G₀ (B t) (g t)` vanishes identically along
any solution of the symmetric reduced supporter system with `0 < g t < G₀ / 2` (globally across
the turning point `B = kCR`). -/
theorem hasDerivWithinAt_supporterInvariant_zero {kLR kCR G₀ : ℝ} {S : Set ℝ} {B g : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ S) (hsol : IsSymmSupporterSolOn kLR kCR G₀ S B g)
    (hkCR : kCR ≠ 0) (hg_pos : 0 < g t) (hg_lt : g t < G₀ / 2) :
    HasDerivWithinAt (fun s ↦ supporterInvariant kLR kCR G₀ (B s) (g s)) 0 S t := by
  rcases hsol t ht with ⟨hB, hg⟩
  set B' : ℝ := -kLR * (g t / (1 + g t)) * B t
  set g' : ℝ := g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)
  have h1g : 1 + g t ≠ 0 := by linarith
  have hG2g : G₀ - 2 * g t ≠ 0 := by linarith
  have hG2 : G₀ + 2 ≠ 0 := by linarith
  have hsq : HasDerivWithinAt (fun s ↦ B s ^ 2) (2 * B t * B') S t :=
    ((hB.mul hB).congr_deriv (by ring)).congr (fun s _ ↦ sq (B s)) (sq (B t))
  have hpoly : HasDerivWithinAt (fun s ↦ B s ^ 2 - 2 * kCR * B s)
      (2 * B t * B' - 2 * kCR * B') S t := hsq.sub (hB.const_mul (2 * kCR))
  have hlog : HasDerivWithinAt (fun s ↦ Real.log ((1 + g s) / (G₀ - 2 * g s)))
      (((g' * (G₀ - 2 * g t) - (1 + g t) * (-(2 * g'))) / (G₀ - 2 * g t) ^ 2) /
        ((1 + g t) / (G₀ - 2 * g t))) S t :=
    ((hg.const_add 1).div ((hg.const_mul 2).const_sub G₀) hG2g).log (div_ne_zero h1g hG2g)
  refine (hpoly.sub (hlog.const_mul (2 * kLR * kCR / (G₀ + 2)))).congr_deriv ?_
  dsimp only [B', g']; field_simp [h1g, hG2g, hG2, hkCR]; ring

/-- Conservation of `supporterInvariant` along every global forward solution starting at
`0 < B 0`, `0 < g 0 < G₀ / 2`. -/
theorem supporterInvariant_const_of_isSymmSupporterSol {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) {t : ℝ} (ht : 0 ≤ t) :
    supporterInvariant kLR kCR G₀ (B t) (g t) = supporterInvariant kLR kCR G₀ (B 0) (g 0) := by
  have hbox := (symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G).1
  let F : ℝ → ℝ := fun s ↦ supporterInvariant kLR kCR G₀ (B s) (g s)
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt F 0 (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_supporterInvariant_zero hs hsol hkCR.ne' (hbox s hs).2.2.1
      (hbox s hs).2.2.2
  have hF_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs ↦ (hF_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hF_deriv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hF_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s hs ↦ (hF_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hF_deriv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  exact le_antisymm (hF_anti le_rfl ht ht) (hF_mono le_rfl ht ht)

/-- Differential quotient form of Eq. (10) on a set `S` with unique
derivatives at `t ∈ S`:
`derivWithin B S t / derivWithin g S t = -kLR / ((1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR))`. -/
theorem symmSupporter_deriv_B_div_deriv_g {kLR kCR G₀ : ℝ} {S : Set ℝ} {B g : ℝ → ℝ} {t : ℝ}
    (hsol : IsSymmSupporterSolOn kLR kCR G₀ S B g) (hs : UniqueDiffWithinAt ℝ S t) (ht : t ∈ S)
    (hkCR : kCR ≠ 0) (hB0 : B t ≠ 0) (hBk : B t ≠ kCR) (hg0 : g t ≠ 0) (h1g : 1 + g t ≠ 0)
    (hG2g : G₀ - 2 * g t ≠ 0) :
    derivWithin B S t / derivWithin g S t =
      -kLR / ((1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR)) := by
  have h1Bk : 1 - B t / kCR ≠ 0 := fun h ↦
    hBk (by simpa using (div_eq_iff hkCR).mp (sub_eq_zero.mp h).symm)
  have hdenL : g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg0 hG2g) hB0) h1Bk
  have hdenR : (1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1g hG2g) h1Bk
  rw [(hsol t ht).1.derivWithin hs, (hsol t ht).2.derivWithin hs, div_eq_div_iff hdenL hdenR]
  calc
    -kLR * (g t / (1 + g t)) * B t * ((1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR))
      = -kLR * (g t / (1 + g t) * (1 + g t)) * B t * (G₀ - 2 * g t) * (1 - B t / kCR) := by ring
    _ = -kLR * g t * B t * (G₀ - 2 * g t) * (1 - B t / kCR) := by rw [div_mul_cancel₀ _ h1g]
    _ = -kLR * (g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)) := by ring

/-- Differential quotient form of Eq. (10) when `S ∈ 𝓝 t`:
`deriv B t / deriv g t = -kLR / ((1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR))`. -/
theorem symmSupporter_deriv_B_div_deriv_g_of_nhds {kLR kCR G₀ : ℝ} {S : Set ℝ} {B g : ℝ → ℝ}
    {t : ℝ} (hsol : IsSymmSupporterSolOn kLR kCR G₀ S B g) (hs : S ∈ 𝓝 t) (hkCR : kCR ≠ 0)
    (hB0 : B t ≠ 0) (hBk : B t ≠ kCR) (hg0 : g t ≠ 0) (h1g : 1 + g t ≠ 0)
    (hG2g : G₀ - 2 * g t ≠ 0) :
    deriv B t / deriv g t = -kLR / ((1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR)) := by
  have h1Bk : 1 - B t / kCR ≠ 0 := fun h ↦
    hBk (by simpa using (div_eq_iff hkCR).mp (sub_eq_zero.mp h).symm)
  have hdenL : g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg0 hG2g) hB0) h1Bk
  have hdenR : (1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1g hG2g) h1Bk
  have ht : t ∈ S := mem_of_mem_nhds hs
  rw [(hsol t ht).1.hasDerivAt hs |>.deriv, (hsol t ht).2.hasDerivAt hs |>.deriv,
    div_eq_div_iff hdenL hdenR]
  calc
    -kLR * (g t / (1 + g t)) * B t * ((1 + g t) * (G₀ - 2 * g t) * (1 - B t / kCR))
      = -kLR * (g t / (1 + g t) * (1 + g t)) * B t * (G₀ - 2 * g t) * (1 - B t / kCR) := by ring
    _ = -kLR * g t * B t * (G₀ - 2 * g t) * (1 - B t / kCR) := by rw [div_mul_cancel₀ _ h1g]
    _ = -kLR * (g t * (G₀ - 2 * g t) * B t * (1 - B t / kCR)) := by ring

/-- Exact first-integral conservation identity along any global forward solution starting at
`0 < B 0`, `0 < g 0 < G₀ / 2`. -/
theorem symmSupporter_firstIntegral_eq {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) {t : ℝ} (ht : 0 ≤ t) :
    (B t - B 0) * (B t + B 0 - 2 * kCR) =
      (2 * kLR * kCR / (G₀ + 2)) *
        Real.log (((1 + g t) / (G₀ - 2 * g t)) * ((G₀ - 2 * g 0) / (1 + g 0))) := by
  have hbox := (symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G).1
  have hconst := supporterInvariant_const_of_isSymmSupporterSol hsol hkLR hkCR hB0 hg0 hg0G ht
  rw [supporterInvariant_def, supporterInvariant_def] at hconst
  have ha : 0 < (1 + g t) / (G₀ - 2 * g t) :=
    div_pos (by linarith [(hbox t ht).2.2.1]) (by linarith [(hbox t ht).2.2.2])
  have hb : 0 < (1 + g 0) / (G₀ - 2 * g 0) := div_pos (by linarith) (by linarith)
  have hlog_eq :
      Real.log ((1 + g t) / (G₀ - 2 * g t)) - Real.log ((1 + g 0) / (G₀ - 2 * g 0)) =
        Real.log (((1 + g t) / (G₀ - 2 * g t)) * ((G₀ - 2 * g 0) / (1 + g 0))) := by
    rw [← Real.log_div ha.ne' hb.ne', div_div_eq_mul_div, mul_div_assoc]
  have hquad : (B t - B 0) * (B t + B 0 - 2 * kCR) =
      (B t ^ 2 - 2 * kCR * B t) - (B 0 ^ 2 - 2 * kCR * B 0) := by ring
  rw [hquad, ← hlog_eq]; linarith

/-- Explicit phase-space inversion `g t = supporterGOfB kLR kCR G₀ (B 0) (g 0) (B t)` along any
global forward solution starting at `0 < B 0`, `0 < g 0 < G₀ / 2`. -/
theorem symmSupporter_g_eq_supporterGOfB {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) {t : ℝ} (ht : 0 ≤ t) :
    g t = supporterGOfB kLR kCR G₀ (B 0) (g 0) (B t) := by
  have hG₀ : 0 < G₀ := by linarith
  have hbox := (symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G).1
  have hfi := symmSupporter_firstIntegral_eq hsol hkLR hkCR hB0 hg0 hg0G ht
  have ha : 0 < (1 + g t) / (G₀ - 2 * g t) :=
    div_pos (by linarith [(hbox t ht).2.2.1]) (by linarith [(hbox t ht).2.2.2])
  have hb_inv : 0 < (G₀ - 2 * g 0) / (1 + g 0) := div_pos (by linarith) (by linarith)
  have hexp_arg : (G₀ + 2) / (2 * kLR * kCR) * ((B t - B 0) * (B t + B 0 - 2 * kCR)) =
      Real.log (((1 + g t) / (G₀ - 2 * g t)) * ((G₀ - 2 * g 0) / (1 + g 0))) := by
    rw [hfi]
    have hG2 : G₀ + 2 ≠ 0 := by linarith
    field_simp [hG2, hkLR.ne', hkCR.ne']
  have hh_eq : supporterExpFactor kLR kCR G₀ (B 0) (g 0) (B t) = (1 + g t) / (G₀ - 2 * g t) := by
    rw [supporterExpFactor_def, hexp_arg, Real.exp_log (mul_pos ha hb_inv)]
    have h1g0 : 1 + g 0 ≠ 0 := by linarith
    have hG2g0 : G₀ - 2 * g 0 ≠ 0 := by linarith
    calc (1 + g 0) / (G₀ - 2 * g 0) * ((1 + g t) / (G₀ - 2 * g t) * ((G₀ - 2 * g 0) / (1 + g 0)))
        = (1 + g t) / (G₀ - 2 * g t) *
            (((1 + g 0) / (G₀ - 2 * g 0)) * ((G₀ - 2 * g 0) / (1 + g 0))) := by ring
      _ = (1 + g t) / (G₀ - 2 * g t) * 1 := by rw [div_mul_div_cancel₀ hG2g0, div_self h1g0]
      _ = (1 + g t) / (G₀ - 2 * g t) := mul_one _
  rw [supporterGOfB_def, hh_eq]
  exact (frac_inv_g hG₀ (by linarith [(hbox t ht).2.2.2])).symm

end FirstIntegral

/-! ### 4. Threshold Scale `ρ(kLR)` and Carrying-Capacity Threshold Equivalence -/

section ThresholdEquivalence

/-- Threshold length scale `ρ(kLR) = (kLR / (G₀ + 2)) * log (G₀ * (1 + g₀) / (G₀ - 2 * g₀))`. -/
noncomputable def supporterRho (G₀ g₀ kLR : ℝ) : ℝ :=
  (kLR / (G₀ + 2)) * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀))

lemma supporterRho_def (G₀ g₀ kLR : ℝ) :
    supporterRho G₀ g₀ kLR = (kLR / (G₀ + 2)) * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) := rfl

/-- Lower carrying-capacity threshold `B₀ + ρ - √(ρ * (ρ + 2 * B₀))`. -/
noncomputable def supporterCapThreshold (G₀ B₀ g₀ kLR : ℝ) : ℝ :=
  let ρ := supporterRho G₀ g₀ kLR
  B₀ + ρ - Real.sqrt (ρ * (ρ + 2 * B₀))

lemma supporterCapThreshold_def (G₀ B₀ g₀ kLR : ℝ) :
    supporterCapThreshold G₀ B₀ g₀ kLR =
      B₀ + supporterRho G₀ g₀ kLR -
        Real.sqrt (supporterRho G₀ g₀ kLR * (supporterRho G₀ g₀ kLR + 2 * B₀)) := rfl

/-- Positivity of `supporterRho` when `0 < kLR`, `0 < g₀`, and `2 * g₀ < G₀`. -/
theorem supporterRho_pos {G₀ g₀ kLR : ℝ} (hkLR : 0 < kLR) (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    0 < supporterRho G₀ g₀ kLR := by
  have hG₀ : 0 < G₀ := by linarith
  have hden : 0 < G₀ - 2 * g₀ := by linarith
  have hgt1 : 1 < G₀ * (1 + g₀) / (G₀ - 2 * g₀) := by rw [one_lt_div hden]; nlinarith
  exact mul_pos (div_pos hkLR (by linarith)) (Real.log_pos hgt1)

/-- Strict positivity of `supporterCapThreshold` for `0 < B₀`, `0 < kLR`, `0 < g₀ < G₀ / 2`. -/
theorem supporterCapThreshold_pos {G₀ B₀ g₀ kLR : ℝ} (hkLR : 0 < kLR) (hB₀ : 0 < B₀)
    (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    0 < supporterCapThreshold G₀ B₀ g₀ kLR := by
  rw [supporterCapThreshold_def]
  set ρ := supporterRho G₀ g₀ kLR
  have hρ : 0 < ρ := supporterRho_pos hkLR hg₀ hg₀G
  have hlt : Real.sqrt (ρ * (ρ + 2 * B₀)) < B₀ + ρ := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

/-- Strict upper bound `supporterCapThreshold < B₀` for `0 < B₀`, `0 < kLR`, `0 < g₀ < G₀ / 2`. -/
theorem supporterCapThreshold_lt_B₀ {G₀ B₀ g₀ kLR : ℝ} (hkLR : 0 < kLR) (hB₀ : 0 < B₀)
    (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    supporterCapThreshold G₀ B₀ g₀ kLR < B₀ := by
  rw [supporterCapThreshold_def]
  set ρ := supporterRho G₀ g₀ kLR
  have hρ : 0 < ρ := supporterRho_pos hkLR hg₀ hg₀G
  have hlt : ρ < Real.sqrt (ρ * (ρ + 2 * B₀)) := by rw [Real.lt_sqrt hρ.le]; nlinarith
  linarith

/-- Quadratic characterization of `1 / G₀ < h(kCR)`: equivalent to
`(B₀ - kCR) ^ 2 < 2 * kCR * supporterRho G₀ g₀ kLR`. -/
theorem supporterExpFactor_at_kCR_gt_inv_iff_sq {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR)
    (hkCR : 0 < kCR) (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ kCR ↔
      (B₀ - kCR) ^ 2 < 2 * kCR * supporterRho G₀ g₀ kLR := by
  have hG₀ : 0 < G₀ := by linarith
  have hden : 0 < G₀ - 2 * g₀ := by linarith
  have hrat_pos : 0 < G₀ * (1 + g₀) / (G₀ - 2 * g₀) := by positivity
  have hquad : (kCR - B₀) * (kCR + B₀ - 2 * kCR) = -((B₀ - kCR) ^ 2) := by ring
  rw [supporterExpFactor_def, hquad, mul_neg, Real.exp_neg, supporterRho_def]
  set E : ℝ := Real.exp ((G₀ + 2) / (2 * kLR * kCR) * (B₀ - kCR) ^ 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have h1 : 1 / G₀ < (1 + g₀) / (G₀ - 2 * g₀) * E⁻¹ ↔ E < G₀ * (1 + g₀) / (G₀ - 2 * g₀) := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hG₀ hE_pos, one_mul, lt_div_iff₀ hden,
      div_mul_eq_mul_div, lt_div_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  rw [h1, ← Real.lt_log_iff_exp_lt hrat_pos]
  have hα : 0 < (G₀ + 2) / (2 * kLR * kCR) := by positivity
  have hG2 : G₀ + 2 ≠ 0 := by linarith
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left h (show 0 < 2 * kLR * kCR / (G₀ + 2) by positivity)
    have hlhs : 2 * kLR * kCR / (G₀ + 2) * ((G₀ + 2) / (2 * kLR * kCR) * (B₀ - kCR) ^ 2) =
        (B₀ - kCR) ^ 2 := by field_simp [hG2, hkLR.ne', hkCR.ne']
    have hrhs : 2 * kLR * kCR / (G₀ + 2) * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) =
        2 * kCR * (kLR / (G₀ + 2) * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀))) := by ring
    linarith
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hα
    have hrhs : (G₀ + 2) / (2 * kLR * kCR) *
        (2 * kCR * (kLR / (G₀ + 2) * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)))) =
        Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) := by field_simp [hG2, hkLR.ne', hkCR.ne']
    linarith

/-- Full two-sided carrying-capacity interval equivalent to `1 / G₀ < h(kCR)` for all `kCR > 0`. -/
theorem supporterExpFactor_at_kCR_gt_inv_iff {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR)
    (hkCR : 0 < kCR) (hB₀ : 0 ≤ B₀) (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ kCR ↔
      supporterCapThreshold G₀ B₀ g₀ kLR < kCR ∧
        kCR < B₀ + supporterRho G₀ g₀ kLR +
          Real.sqrt (supporterRho G₀ g₀ kLR * (supporterRho G₀ g₀ kLR + 2 * B₀)) := by
  rw [supporterExpFactor_at_kCR_gt_inv_iff_sq hkLR hkCR hg₀ hg₀G, supporterCapThreshold_def]
  set ρ := supporterRho G₀ g₀ kLR
  have hρ : 0 < ρ := supporterRho_pos hkLR hg₀ hg₀G
  set s := Real.sqrt (ρ * (ρ + 2 * B₀))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ρ * (ρ + 2 * B₀) := Real.sq_sqrt (by positivity)
  have hcomp : (B₀ - kCR) ^ 2 < 2 * kCR * ρ ↔ (kCR - (B₀ + ρ)) ^ 2 < s ^ 2 := by
    rw [hs_sq]; constructor <;> intro h <;> nlinarith
  rw [hcomp, sq_lt_sq, abs_of_pos hs_pos, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Carrying-capacity threshold equivalence in the regime `0 < kCR ≤ B₀`:
`1 / G₀ < h(kCR)` if and only if `supporterCapThreshold G₀ B₀ g₀ kLR < kCR`. -/
theorem supporterExpFactor_at_kCR_gt_inv_iff_of_lt {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR)
    (hkCR : 0 < kCR) (hB₀k : kCR ≤ B₀) (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ kCR ↔
      supporterCapThreshold G₀ B₀ g₀ kLR < kCR := by
  rw [supporterExpFactor_at_kCR_gt_inv_iff hkLR hkCR (hkCR.le.trans hB₀k) hg₀ hg₀G]
  have hρ : 0 < supporterRho G₀ g₀ kLR := supporterRho_pos hkLR hg₀ hg₀G
  have hsqrt : 0 ≤ Real.sqrt (supporterRho G₀ g₀ kLR * (supporterRho G₀ g₀ kLR + 2 * B₀)) :=
    Real.sqrt_nonneg _
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩

/-- When `B₀ ≤ kCR`, `supporterExpFactor` remains strictly above `1 / G₀` on `[0, B₀]`. -/
theorem supporterExpFactor_gt_inv_of_B₀_le_kCR {kLR kCR G₀ B₀ g₀ B : ℝ} (hkLR : 0 < kLR)
    (hkCR : 0 < kCR) (hB₀k : B₀ ≤ kCR) (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀)
    (hB : B ∈ Icc 0 B₀) :
    1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ B := by
  have hG₀ : 0 < G₀ := by linarith
  have hinit : 1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ B₀ := by
    rw [supporterExpFactor_at_initial, div_lt_div_iff₀ hG₀ (by linarith)]; nlinarith
  have hanti : AntitoneOn (supporterExpFactor kLR kCR G₀ B₀ g₀) (Iic kCR) :=
    (supporterExpFactor_strictAntiOn_Iic (B₀ := B₀) hkLR hkCR hG₀ (by linarith) hg₀G).antitoneOn
  exact hinit.trans_le (hanti (hB.2.trans hB₀k) hB₀k hB.2)

end ThresholdEquivalence

/-! ### 5. Global Existence, Extinction, and Green-Depletion Dichotomy -/

section GlobalExistenceAndAsymptotics

/-- The state rectangle `{(B, g) ∈ ℝ² | 0 ≤ B ≤ B₀ ∧ 0 ≤ g ≤ G₀ / 2}` is compact. -/
private lemma isCompact_symmSupporterBox (B₀ G₀ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ B₀ ∧ 0 ≤ x 1 ∧ x 1 ≤ G₀ / 2} := by
  let P : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then Icc 0 B₀ else Icc 0 (G₀ / 2)
  have hP : IsCompact P := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have himg : (EuclideanSpace.equiv (Fin 2) ℝ).symm '' P =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ B₀ ∧ 0 ≤ x 1 ∧ x 1 ≤ G₀ / 2} := by
    ext x; constructor
    · rintro ⟨f, hf, rfl⟩
      have h0 := hf 0 (mem_univ 0); have h1 := hf 1 (mem_univ 1)
      simp only [↓reduceIte, mem_Icc, one_ne_zero] at h0 h1
      exact ⟨h0.1, h0.2, h1.1, h1.2⟩
    · rintro ⟨h0l, h0u, h1l, h1u⟩
      refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ) x, fun i _ ↦ ?_,
        (EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply x⟩
      fin_cases i
      · exact ⟨h0l, h0u⟩
      · exact ⟨h1l, h1u⟩
  rw [← himg]; exact hP.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- **Global forward existence and uniqueness** for the symmetric reduced supporter ODE system on
`[0, ∞)`: for every `0 < kLR`, `0 < B₀`, and `0 < g₀ < G₀ / 2`, there exists a unique global
forward solution `(B, g)` on `[0, ∞)` with `B 0 = B₀` and `g 0 = g₀`, staying in
`(0, B₀] × (0, G₀ / 2)` for all `t ≥ 0`. -/
theorem existsUnique_symmSupporterSol {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR)
    (hB₀ : 0 < B₀) (hg₀ : 0 < g₀) (hg₀G : g₀ < G₀ / 2) :
    ∃ B g : ℝ → ℝ,
      B 0 = B₀ ∧ g 0 = g₀ ∧
      IsSymmSupporterSol kLR kCR G₀ B g ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < B t ∧ B t ≤ B₀ ∧ 0 < g t ∧ g t < G₀ / 2) ∧
      ∀ B' g' : ℝ → ℝ, B' 0 = B₀ → g' 0 = g₀ → IsSymmSupporterSol kLR kCR G₀ B' g' →
        EqOn B' B (Ici 0) ∧ EqOn g' g (Ici 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![B₀, g₀]
  have hx₀U : x₀ ∈ symmSupporterDomain := by change -1 < g₀; linarith
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 0 ∧ x 0 ≤ B₀ ∧ 0 ≤ x 1 ∧ x 1 ≤ G₀ / 2}
  have hv1 : ContDiffOn ℝ 1 (symmSupporterField kLR kCR G₀) symmSupporterDomain :=
    (contDiffOn_symmSupporterField kLR kCR G₀).of_le (by simp)
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ symmSupporterDomain ∧
        HasDerivWithinAt γ (symmSupporterField kLR kCR G₀ (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hsol_Ico : IsSymmSupporterSolOn kLR kCR G₀ (Ico 0 T) (fun s ↦ γ s 0) (fun s ↦ γ s 1) :=
      (isSymmSupporterSolOn_iff_hasDerivWithinAt_field kLR kCR G₀ (Ico 0 T) γ).mpr
        (fun s hs ↦ (hγ s hs).2.mono Ico_subset_Ici_self)
    have hγ0_0 : γ 0 0 = B₀ := by rw [hγ0]; rfl
    have hγ0_1 : γ 0 1 = g₀ := by rw [hγ0]; rfl
    have hb := symmSupporter_invariantBox_Ico hsol_Ico hkLR (hγ0_0 ▸ hB₀) (hγ0_1 ▸ hg₀)
      (hγ0_1 ▸ hg₀G) t ht
    exact ⟨hb.1.le, hγ0_0 ▸ hb.2.1, hb.2.2.1.le, hb.2.2.2.le⟩
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_symmSupporterDomain hv1 hx₀U
      (isCompact_symmSupporterBox B₀ G₀) (fun _ hx ↦ by change -1 < _; linarith [hx.2.2.1]) htrap
  let B : ℝ → ℝ := fun t ↦ γ t 0
  let g : ℝ → ℝ := fun t ↦ γ t 1
  have hB0_eq : B 0 = B₀ := by simp [B, hγ0, x₀]
  have hg0_eq : g 0 = g₀ := by simp [g, hγ0, x₀]
  have hsol : IsSymmSupporterSol kLR kCR G₀ B g :=
    (isSymmSupporterSolOn_iff_hasDerivWithinAt_field kLR kCR G₀ (Ici 0) γ).mpr
      (fun t ht ↦ (hγ t ht).2.2.hasDerivWithinAt)
  have hbox := (symmSupporter_invariantBox hsol hkLR (hB0_eq ▸ hB₀) (hg0_eq ▸ hg₀)
    (hg0_eq ▸ hg₀G)).1
  refine ⟨B, g, hB0_eq, hg0_eq, hsol, fun t ht ↦ by simpa [hB0_eq] using hbox t ht,
    fun B' g' hB'0 hg'0 hsol' ↦ ?_⟩
  let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![B' t, g' t]
  have hbox' := (symmSupporter_invariantBox hsol' hkLR (hB'0 ▸ hB₀) (hg'0 ▸ hg₀) (hg'0 ▸ hg₀G)).1
  have hδ0 : δ 0 = x₀ := by ext i; fin_cases i <;> simp [δ, x₀, hB'0, hg'0]
  have hδ_eq : EqOn δ γ (Ici 0) :=
    huniq δ hδ0 fun t ht ↦ ⟨by change -1 < g' t; linarith [(hbox' t ht).2.2.1],
      (isSymmSupporterSolOn_iff_hasDerivWithinAt_field kLR kCR G₀ (Ici 0) δ).mp hsol' t ht⟩
  exact ⟨fun t ht ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hδ_eq ht),
    fun t ht ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hδ_eq ht)⟩

/-- Exponential decay helper: a uniform positive lower bound `gmin ≤ g t` yields exponential decay
`B t ≤ B 0 * exp (-(kLR * (gmin / (1 + gmin))) * t)` and `B t → 0`. -/
private lemma exp_decay_B_of_g_lowerBound {kLR kCR G₀ gmin : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hB0 : 0 < B 0)
    (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) (hgmin : 0 < gmin) (hge : ∀ t ∈ Ici (0 : ℝ), gmin ≤ g t) :
    (∀ t ∈ Ici (0 : ℝ), B t ≤ B 0 * Real.exp (-(kLR * (gmin / (1 + gmin))) * t)) ∧
      Tendsto B atTop (𝓝 0) := by
  have hbox := (symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G).1
  set c : ℝ := kLR * (gmin / (1 + gmin))
  have hc_pos : 0 < c := mul_pos hkLR (div_pos hgmin (by linarith))
  have hB_exp : ∀ t ∈ Ici (0 : ℝ), B t ≤ B 0 * Real.exp (-c * t) := by
    let w : ℝ → ℝ := fun s ↦ B s * Real.exp (c * s)
    have hB_cont : ContinuousOn B (Ici 0) := fun s hs ↦ (hsol s hs).1.continuousWithinAt
    have hw_anti : AntitoneOn w (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (hB_cont.mul (Continuous.continuousOn (by fun_prop)))
        (f' := fun s ↦ (-kLR * (g s / (1 + g s)) * B s + c * B s) * Real.exp (c * s)) ?_ ?_
      · intro s hs
        have hBs := (hsol s (interior_subset hs)).1.mono interior_subset
        have hexp : HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s))
            (interior (Ici 0)) s :=
          (((hasDerivAt_id' s).const_mul c).exp.hasDerivWithinAt).congr_deriv (by ring)
        exact (hBs.mul hexp).congr_deriv (by ring)
      · intro s hs
        have hs0 : s ∈ Ici (0 : ℝ) := interior_subset hs
        have hfrac : gmin / (1 + gmin) ≤ g s / (1 + g s) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith [(hbox s hs0).2.2.1])]
          nlinarith [hge s hs0]
        have hcoeff : -kLR * (g s / (1 + g s)) + c ≤ 0 := by dsimp only [c]; nlinarith
        have h1 : -kLR * (g s / (1 + g s)) * B s + c * B s ≤ 0 := by
          have : -kLR * (g s / (1 + g s)) * B s + c * B s =
              (-kLR * (g s / (1 + g s)) + c) * B s := by ring
          rw [this]
          exact mul_nonpos_of_nonpos_of_nonneg hcoeff (hbox s hs0).1.le
        exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
    intro t ht
    have hle : w t ≤ B 0 := by simpa [w] using hw_anti le_rfl ht ht
    calc B t = w t * Real.exp (-c * t) := by
          dsimp only [w]
          rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ B 0 * Real.exp (-c * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine ⟨hB_exp, ?_⟩
  have htend_up : Tendsto (fun t : ℝ ↦ B 0 * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (B 0)
  exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbox t ht).1.le⟩)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ hB_exp t ht⟩) htend_up

/-- **Extinction regime (`B 0 ≤ kCR`)**: `g` increases monotonically from `g 0`, and `B` decays
exponentially to `0`. -/
theorem symmSupporter_extinction_of_B_zero_le_kCR {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hB0k : B 0 ≤ kCR) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    (∀ t ∈ Ici (0 : ℝ), 0 < B t ∧ B t ≤ B 0 * Real.exp (-(kLR * (g 0 / (1 + g 0))) * t)) ∧
      (∀ t ∈ Ici (0 : ℝ), g 0 ≤ g t ∧ g t < G₀ / 2) ∧
      Tendsto B atTop (𝓝 0) := by
  have hbox := (symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G).1
  have hg_ge : ∀ t ∈ Ici (0 : ℝ), g 0 ≤ g t := fun t ht ↦
    (strictMonoOn_g_of_B_zero_le_kCR hsol hkLR hkCR hB0 hB0k hg0 hg0G).monotoneOn le_rfl ht ht
  obtain ⟨hdec, htend⟩ := exp_decay_B_of_g_lowerBound hsol hkLR hB0 hg0 hg0G hg0 hg_ge
  exact ⟨fun t ht ↦ ⟨(hbox t ht).1, hdec t ht⟩,
    fun t ht ↦ ⟨hg_ge t ht, (hbox t ht).2.2.2⟩, htend⟩

/-- **Extinction regime above carrying capacity (`kCR < B 0` and `supporterCapThreshold < kCR`)**:
the minimum of `g(B)` at `B = kCR` stays strictly positive, forcing exponential decay `B t → 0`. -/
theorem symmSupporter_extinction_of_capThreshold_lt_kCR {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0k : kCR < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2)
    (hthr : supporterCapThreshold G₀ (B 0) (g 0) kLR < kCR) :
    let gmin := supporterGOfB kLR kCR G₀ (B 0) (g 0) kCR
    0 < gmin ∧
      (∀ t ∈ Ici (0 : ℝ), gmin ≤ g t ∧ g t < G₀ / 2) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < B t ∧ B t ≤ B 0 * Real.exp (-(kLR * (gmin / (1 + gmin))) * t)) ∧
      Tendsto B atTop (𝓝 0) := by
  intro gmin
  have hB0 : 0 < B 0 := hkCR.trans hB0k
  have hG₀ : 0 < G₀ := by linarith
  have hbox := (symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G).1
  have hgmin_pos : 0 < gmin := (supporterGOfB_pos_iff hG₀ (by linarith) (by linarith)).mpr
    ((supporterExpFactor_at_kCR_gt_inv_iff_of_lt hkLR hkCR hB0k.le hg0 (by linarith)).mpr hthr)
  have hge : ∀ t ∈ Ici (0 : ℝ), gmin ≤ g t := fun t ht ↦ by
    rw [symmSupporter_g_eq_supporterGOfB hsol hkLR hkCR hB0 hg0 hg0G ht]
    exact supporterGOfB_min_at_kCR hkLR hkCR hG₀ (by linarith) (by linarith) (B t)
  obtain ⟨hdec, htend⟩ := exp_decay_B_of_g_lowerBound hsol hkLR hB0 hg0 hg0G hgmin_pos hge
  exact ⟨hgmin_pos, fun t ht ↦ ⟨hge t ht, (hbox t ht).2.2.2⟩,
    fun t ht ↦ ⟨(hbox t ht).1, hdec t ht⟩, htend⟩

/-- Asymptotic survival floor `B_* = kCR + √((B₀ - kCR)^2 - 2 * kCR * ρ(kLR))` in the
Green-depletion regime `kCR < B₀` and `h(kCR) ≤ 1 / G₀`. -/
noncomputable def supporterDepletionFloor (kLR kCR G₀ B₀ g₀ : ℝ) : ℝ :=
  kCR + Real.sqrt ((B₀ - kCR) ^ 2 - 2 * kCR * supporterRho G₀ g₀ kLR)

lemma supporterDepletionFloor_def (kLR kCR G₀ B₀ g₀ : ℝ) :
    supporterDepletionFloor kLR kCR G₀ B₀ g₀ =
      kCR + Real.sqrt ((B₀ - kCR) ^ 2 - 2 * kCR * supporterRho G₀ g₀ kLR) := rfl

/-- In the Green-depletion regime (`kCR < B₀` and `kCR ≤ supporterCapThreshold`), the floor
`B_* = supporterDepletionFloor kLR kCR G₀ B₀ g₀` lies in `[kCR, B₀)` and satisfies
`h(B_*) = 1 / G₀` and `g(B_*) = 0`. -/
theorem supporterDepletionFloor_spec {kLR kCR G₀ B₀ g₀ : ℝ} (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB₀k : kCR < B₀) (hg₀ : 0 < g₀) (hg₀G : g₀ < G₀ / 2)
    (hthr : kCR ≤ supporterCapThreshold G₀ B₀ g₀ kLR) :
    let Bstar := supporterDepletionFloor kLR kCR G₀ B₀ g₀
    kCR ≤ Bstar ∧ Bstar < B₀ ∧
      supporterExpFactor kLR kCR G₀ B₀ g₀ Bstar = 1 / G₀ ∧
      supporterGOfB kLR kCR G₀ B₀ g₀ Bstar = 0 := by
  intro Bstar
  have hG₀ : 0 < G₀ := by linarith
  have hρ : 0 < supporterRho G₀ g₀ kLR := supporterRho_pos hkLR hg₀ (by linarith)
  have hrad_nn : 0 ≤ (B₀ - kCR) ^ 2 - 2 * kCR * supporterRho G₀ g₀ kLR := by
    have hnot : ¬ (1 / G₀ < supporterExpFactor kLR kCR G₀ B₀ g₀ kCR) := by
      rw [supporterExpFactor_at_kCR_gt_inv_iff_of_lt hkLR hkCR hB₀k.le hg₀ (by linarith)]; linarith
    rw [supporterExpFactor_at_kCR_gt_inv_iff_sq hkLR hkCR hg₀ (by linarith)] at hnot
    linarith [not_lt.mp hnot]
  have hk_le : kCR ≤ Bstar := by
    dsimp only [Bstar, supporterDepletionFloor]; linarith [Real.sqrt_nonneg ((B₀ - kCR) ^ 2 -
      2 * kCR * supporterRho G₀ g₀ kLR)]
  have hlt_B₀ : Bstar < B₀ := by
    have hsqrt_lt : Real.sqrt ((B₀ - kCR) ^ 2 - 2 * kCR * supporterRho G₀ g₀ kLR) < B₀ - kCR := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    dsimp only [Bstar, supporterDepletionFloor]; linarith
  have hh_eq : supporterExpFactor kLR kCR G₀ B₀ g₀ Bstar = 1 / G₀ := by
    have hquad : (Bstar - B₀) * (Bstar + B₀ - 2 * kCR) = -2 * kCR * supporterRho G₀ g₀ kLR := by
      have h1 : (Bstar - B₀) * (Bstar + B₀ - 2 * kCR) = (Bstar - kCR) ^ 2 - (B₀ - kCR) ^ 2 := by
        ring
      have h2 : Bstar - kCR = Real.sqrt ((B₀ - kCR) ^ 2 - 2 * kCR * supporterRho G₀ g₀ kLR) := by
        dsimp only [Bstar, supporterDepletionFloor]; ring
      rw [h1, h2, Real.sq_sqrt hrad_nn]; ring
    have hexp_arg : (G₀ + 2) / (2 * kLR * kCR) * ((Bstar - B₀) * (Bstar + B₀ - 2 * kCR)) =
        -Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) := by
      rw [hquad, supporterRho_def]; have hG2 : G₀ + 2 ≠ 0 := by linarith
      field_simp [hG2, hkLR.ne', hkCR.ne']
    have hrat_pos : 0 < G₀ * (1 + g₀) / (G₀ - 2 * g₀) :=
      div_pos (mul_pos hG₀ (by linarith)) (by linarith)
    rw [supporterExpFactor_def, hexp_arg, Real.exp_neg, Real.exp_log hrat_pos, inv_div]
    have h1g₀ : 1 + g₀ ≠ 0 := by linarith
    have hG2g₀ : G₀ - 2 * g₀ ≠ 0 := by linarith
    calc (1 + g₀) / (G₀ - 2 * g₀) * ((G₀ - 2 * g₀) / (G₀ * (1 + g₀)))
        = (1 + g₀) / (G₀ * (1 + g₀)) := div_mul_div_cancel₀ hG2g₀
      _ = 1 / G₀ := by rw [mul_comm G₀, div_mul_eq_div_div, div_self h1g₀]
  have hg_eq : supporterGOfB kLR kCR G₀ B₀ g₀ Bstar = 0 := by
    rw [supporterGOfB_def, hh_eq, mul_one_div_cancel hG₀.ne', sub_self, zero_div]
  exact ⟨hk_le, hlt_B₀, hh_eq, hg_eq⟩

/-- **Survival / Green-depletion regime (`kCR < B 0` and `kCR ≤ supporterCapThreshold`)**:
`B` stays strictly above the positive floor `B_* = supporterDepletionFloor kLR kCR G₀ (B 0) (g 0)`
for all `t ≥ 0`, converges to `B_* ≥ kCR > 0` (so `B` cannot tend to `0`), and `g t → 0`. -/
theorem symmSupporter_depletion_of_kCR_le_capThreshold {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0k : kCR < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2)
    (hthr : kCR ≤ supporterCapThreshold G₀ (B 0) (g 0) kLR) :
    let Bstar := supporterDepletionFloor kLR kCR G₀ (B 0) (g 0)
    kCR ≤ Bstar ∧
      (∀ t ∈ Ici (0 : ℝ), Bstar < B t) ∧
      Tendsto B atTop (𝓝 Bstar) ∧
      Tendsto g atTop (𝓝 0) ∧
      ¬ Tendsto B atTop (𝓝 0) := by
  intro Bstar
  have hB0 : 0 < B 0 := hkCR.trans hB0k
  have hG₀ : 0 < G₀ := by linarith
  obtain ⟨hbox, hB_anti⟩ := symmSupporter_invariantBox hsol hkLR hB0 hg0 hg0G
  obtain ⟨hk_le, hlt_B0, hh_star, hg_star⟩ :=
    supporterDepletionFloor_spec hkLR hkCR hB0k hg0 hg0G hthr
  have hB_gt : ∀ t ∈ Ici (0 : ℝ), Bstar < B t := by
    intro t ht; by_contra hle
    have hcont : ContinuousOn B (Icc 0 t) :=
      fun s hs ↦ (hsol s hs.1).1.continuousWithinAt.mono Icc_subset_Ici_self
    obtain ⟨t₁, ht₁, hBt₁⟩ := intermediate_value_Icc' ht hcont ⟨not_lt.mp hle, hlt_B0.le⟩
    have hgt₁ := symmSupporter_g_eq_supporterGOfB hsol hkLR hkCR hB0 hg0 hg0G ht₁.1
    rw [hBt₁, hg_star] at hgt₁; linarith [(hbox t₁ ht₁.1).2.2.1]
  let L : ℝ := sInf (B '' Ici 0)
  have hne : (B '' Ici (0 : ℝ)).Nonempty := ⟨B 0, 0, le_rfl, rfl⟩
  have hbdd : BddBelow (B '' Ici (0 : ℝ)) :=
    ⟨Bstar, by rintro _ ⟨s, hs, rfl⟩; exact (hB_gt s hs).le⟩
  have hBstar_le_L : Bstar ≤ L := le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact (hB_gt s hs).le)
  have hL_le : ∀ t ∈ Ici (0 : ℝ), L ≤ B t := fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩
  have htend_L : Tendsto B atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hBT⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have ht0 : 0 ≤ t := hT.trans ht
    exact ⟨by linarith [hL_le t ht0], by linarith [hB_anti.antitoneOn hT ht0 ht]⟩
  have hL_eq : L = Bstar := by
    rcases hBstar_le_L.eq_or_lt with hEq | hgt
    · exact hEq.symm
    · exfalso
      have hh_L : 1 / G₀ < supporterExpFactor kLR kCR G₀ (B 0) (g 0) L := by
        rw [← hh_star]
        exact supporterExpFactor_strictMonoOn_Ici hkLR hkCR hG₀ (by linarith) (by linarith)
          hk_le (hk_le.trans hgt.le) hgt
      have hgL_pos : 0 < supporterGOfB kLR kCR G₀ (B 0) (g 0) L :=
        (supporterGOfB_pos_iff hG₀ (by linarith) (by linarith)).mpr hh_L
      have hge_gL : ∀ t ∈ Ici (0 : ℝ), supporterGOfB kLR kCR G₀ (B 0) (g 0) L ≤ g t := fun t ht ↦ by
        rw [symmSupporter_g_eq_supporterGOfB hsol hkLR hkCR hB0 hg0 hg0G ht]
        exact supporterGOfB_le_of_expFactor_le hG₀ (by linarith) (by linarith)
          ((supporterExpFactor_strictMonoOn_Ici hkLR hkCR hG₀ (by linarith)
            (by linarith)).monotoneOn (hk_le.trans hgt.le) (hk_le.trans (hB_gt t ht).le)
            (hL_le t ht))
      have hL0 : L = 0 := tendsto_nhds_unique htend_L
        (exp_decay_B_of_g_lowerBound hsol hkLR hB0 hg0 hg0G hgL_pos hge_gL).2
      linarith
  have htend_B : Tendsto B atTop (𝓝 Bstar) := hL_eq ▸ htend_L
  have htend_g : Tendsto g atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t ↦ supporterGOfB kLR kCR G₀ (B 0) (g 0) (B t)) atTop (𝓝 0) := by
      have h1 := ((continuous_supporterGOfB (kLR := kLR) (kCR := kCR) (G₀ := G₀) (B₀ := B 0)
        (g₀ := g 0) (by linarith) (by linarith)).tendsto Bstar).comp htend_B
      rw [hg_star] at h1; exact h1
    exact hcomp.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦
      (symmSupporter_g_eq_supporterGOfB hsol hkLR hkCR hB0 hg0 hg0G ht).symm⟩)
  exact ⟨hk_le, hB_gt, htend_B, htend_g,
    fun h0 ↦ by have : Bstar = 0 := tendsto_nhds_unique htend_B h0; linarith⟩

/-- **Exact extinction dichotomy above carrying capacity (`kCR < B 0`)**:
`B t → 0` as `t → ∞` if and only if `supporterCapThreshold G₀ (B 0) (g 0) kLR < kCR`. -/
theorem symmSupporter_tendsto_zero_iff_of_kCR_lt_B_zero {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0k : kCR < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    Tendsto B atTop (𝓝 0) ↔ supporterCapThreshold G₀ (B 0) (g 0) kLR < kCR :=
  ⟨fun htend ↦ by
    by_contra hnot
    exact (symmSupporter_depletion_of_kCR_le_capThreshold hsol hkLR hkCR hB0k hg0 hg0G
      (not_lt.mp hnot)).2.2.2.2 htend,
   fun hthr ↦ (symmSupporter_extinction_of_capThreshold_lt_kCR hsol hkLR hkCR hB0k hg0 hg0G
      hthr).2.2.2⟩

/-- **Unconditional exact extinction dichotomy across all `kCR > 0`, `B 0 > 0`**:
`B t → 0` as `t → ∞` if and only if `supporterCapThreshold G₀ (B 0) (g 0) kLR < kCR`. -/
theorem symmSupporter_tendsto_zero_iff {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2) :
    Tendsto B atTop (𝓝 0) ↔ supporterCapThreshold G₀ (B 0) (g 0) kLR < kCR := by
  rcases le_or_gt (B 0) kCR with hle | hgt
  · exact ⟨fun _ ↦ (supporterCapThreshold_lt_B₀ hkLR hB0 hg0 (by linarith)).trans_le hle,
      fun _ ↦ (symmSupporter_extinction_of_B_zero_le_kCR hsol hkLR hkCR hB0 hle hg0 hg0G).2.2⟩
  · exact symmSupporter_tendsto_zero_iff_of_kCR_lt_B_zero hsol hkLR hkCR hgt hg0 hg0G

/-- Concrete intended-domain extinction witness at the benchmark initial conditions
`B₀ = 3/2`, `g₀ = 1`, `G₀ = 5` with `kLR = 10`, `kCR = 1` (`kCR < B₀` and above threshold). -/
theorem exists_symmSupporter_fig5_extinction_witness :
    ∃ B g : ℝ → ℝ, B 0 = 3 / 2 ∧ g 0 = 1 ∧ IsSymmSupporterSol 10 1 5 B g ∧
      Tendsto B atTop (𝓝 0) := by
  obtain ⟨B, g, hB0, hg0, hsol, -, -⟩ :=
    existsUnique_symmSupporterSol (kLR := 10) (kCR := 1) (G₀ := 5) (B₀ := 3 / 2) (g₀ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_gt : (1 : ℝ) < Real.log (10 / 3) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hrho_gt : (10 / 7 : ℝ) < supporterRho 5 1 10 := by
    rw [supporterRho_def]
    have harg : (5 : ℝ) * (1 + 1) / (5 - 2 * 1) = 10 / 3 := by norm_num
    rw [harg]; nlinarith
  have hthr : supporterCapThreshold 5 (3 / 2) 1 10 < 1 := by
    rw [← supporterExpFactor_at_kCR_gt_inv_iff_of_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
      supporterExpFactor_at_kCR_gt_inv_iff_sq (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]
    linarith
  exact ⟨B, g, hB0, hg0, hsol, (symmSupporter_extinction_of_capThreshold_lt_kCR hsol (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by simpa [hB0, hg0] using hthr)).2.2.2⟩

/-- Concrete intended-domain Green-depletion witness at the benchmark initial conditions
`B₀ = 3/2`, `g₀ = 1`, `G₀ = 5` with `kLR = 1`, `kCR = 1/10` (`kCR < B₀` and below threshold). -/
theorem exists_symmSupporter_fig5_depletion_witness :
    ∃ B g : ℝ → ℝ, B 0 = 3 / 2 ∧ g 0 = 1 ∧ IsSymmSupporterSol 1 (1 / 10) 5 B g ∧
      (∀ t ∈ Ici (0 : ℝ), (1 / 10 : ℝ) < B t) ∧ Tendsto g atTop (𝓝 0) ∧
      ¬ Tendsto B atTop (𝓝 0) := by
  obtain ⟨B, g, hB0, hg0, hsol, -, -⟩ :=
    existsUnique_symmSupporterSol (kLR := 1) (kCR := 1 / 10) (G₀ := 5) (B₀ := 3 / 2) (g₀ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_le : Real.log (10 / 3) ≤ 7 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 3 by norm_num)]
  have hrho_le : supporterRho 5 1 1 ≤ 1 / 3 := by
    rw [supporterRho_def]
    have harg : (5 : ℝ) * (1 + 1) / (5 - 2 * 1) = 10 / 3 := by norm_num
    rw [harg]; nlinarith
  have hthr : (1 / 10 : ℝ) ≤ supporterCapThreshold 5 (3 / 2) 1 1 := by
    by_contra hlt
    have hsq := (supporterExpFactor_at_kCR_gt_inv_iff_sq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mp
      ((supporterExpFactor_at_kCR_gt_inv_iff_of_lt (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).mpr (not_le.mp hlt))
    nlinarith
  have hdep := symmSupporter_depletion_of_kCR_le_capThreshold hsol (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by simpa [hB0, hg0] using hthr)
  exact ⟨B, g, hB0, hg0, hsol, fun t ht ↦ hdep.1.trans_lt (hdep.2.1 t ht),
    hdep.2.2.2.1, hdep.2.2.2.2⟩

end GlobalExistenceAndAsymptotics

/-! ### 6. Binomial Expansion Approximation of the Carrying-Capacity Threshold -/

section BinomialExpansion

/-- Exact rationalized form of the carrying-capacity threshold:
`B₀ + ρ - √(ρ * (ρ + 2 * B₀)) = B₀ ^ 2 / (B₀ + ρ + √(ρ * (ρ + 2 * B₀)))`. -/
theorem supporterCapThreshold_eq_div {G₀ B₀ g₀ kLR : ℝ} (hkLR : 0 < kLR) (hB₀ : 0 ≤ B₀)
    (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    let ρ := supporterRho G₀ g₀ kLR
    supporterCapThreshold G₀ B₀ g₀ kLR = B₀ ^ 2 / (B₀ + ρ + Real.sqrt (ρ * (ρ + 2 * B₀))) := by
  intro ρ
  have hρ : 0 < ρ := supporterRho_pos hkLR hg₀ hg₀G
  have hden : 0 < B₀ + ρ + Real.sqrt (ρ * (ρ + 2 * B₀)) := by
    linarith [Real.sqrt_nonneg (ρ * (ρ + 2 * B₀))]
  rw [supporterCapThreshold_def, eq_div_iff hden.ne']
  have hsq : (B₀ + ρ - Real.sqrt (ρ * (ρ + 2 * B₀))) * (B₀ + ρ + Real.sqrt (ρ * (ρ + 2 * B₀))) =
      (B₀ + ρ) ^ 2 - (Real.sqrt (ρ * (ρ + 2 * B₀))) ^ 2 := by ring
  rw [hsq, Real.sq_sqrt (by positivity)]; ring

/-- The exact threshold lies strictly below its leading-order approximation `B₀ ^ 2 / (2 * ρ)`. -/
theorem supporterCapThreshold_lt_leading {G₀ B₀ g₀ kLR : ℝ} (hkLR : 0 < kLR) (hB₀ : 0 < B₀)
    (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    supporterCapThreshold G₀ B₀ g₀ kLR < B₀ ^ 2 / (2 * supporterRho G₀ g₀ kLR) := by
  rw [supporterCapThreshold_eq_div hkLR hB₀.le hg₀ hg₀G]
  set ρ := supporterRho G₀ g₀ kLR
  have hρ : 0 < ρ := supporterRho_pos hkLR hg₀ hg₀G
  have hρ_lt_s : ρ < Real.sqrt (ρ * (ρ + 2 * B₀)) := by rw [Real.lt_sqrt hρ.le]; nlinarith
  exact div_lt_div_of_pos_left (sq_pos_of_pos hB₀) (by positivity) (by linarith)

/-- Quantitative remainder bound for the leading-order expansion of `supporterCapThreshold`:
`|supporterCapThreshold - B₀ ^ 2 / (2 * ρ)| ≤ B₀ ^ 3 / (2 * ρ ^ 2)`. -/
theorem abs_supporterCapThreshold_sub_leading_le {G₀ B₀ g₀ kLR : ℝ} (hkLR : 0 < kLR) (hB₀ : 0 < B₀)
    (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    |supporterCapThreshold G₀ B₀ g₀ kLR - B₀ ^ 2 / (2 * supporterRho G₀ g₀ kLR)| ≤
      B₀ ^ 3 / (2 * supporterRho G₀ g₀ kLR ^ 2) := by
  set ρ := supporterRho G₀ g₀ kLR
  have hρ : 0 < ρ := supporterRho_pos hkLR hg₀ hg₀G
  set s := Real.sqrt (ρ * (ρ + 2 * B₀))
  have hρ_lt_s : ρ < s := by rw [Real.lt_sqrt hρ.le]; nlinarith
  have hs_lt : s < ρ + B₀ := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hden_pos : 0 < B₀ + ρ + s := by linarith
  have hdiv : supporterCapThreshold G₀ B₀ g₀ kLR = B₀ ^ 2 / (B₀ + ρ + s) :=
    supporterCapThreshold_eq_div hkLR hB₀.le hg₀ hg₀G
  have hdiff_eq : B₀ ^ 2 / (2 * ρ) - supporterCapThreshold G₀ B₀ g₀ kLR =
      B₀ ^ 2 * (B₀ + s - ρ) / (2 * ρ * (B₀ + ρ + s)) := by
    rw [hdiv]; field_simp [hρ.ne', hden_pos.ne']; ring
  rw [abs_of_neg (sub_neg.mpr (supporterCapThreshold_lt_leading hkLR hB₀ hg₀ hg₀G)), neg_sub,
    hdiff_eq]
  have hnum_le : B₀ ^ 2 * (B₀ + s - ρ) ≤ B₀ ^ 2 * (2 * B₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg B₀)
  have hden_ge : 4 * ρ ^ 2 ≤ 2 * ρ * (B₀ + ρ + s) := by nlinarith
  calc B₀ ^ 2 * (B₀ + s - ρ) / (2 * ρ * (B₀ + ρ + s))
      ≤ B₀ ^ 2 * (2 * B₀) / (4 * ρ ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = B₀ ^ 3 / (2 * ρ ^ 2) := by field_simp [hρ.ne']; ring

/-- Explicit leading-order remainder bound in terms of `kLR` and
`log (G₀ * (1 + g₀) / (G₀ - 2 * g₀))` (covering the binomial-expansion regime
`|2 * B₀ / ρ(kLR)| < 1`). -/
theorem supporterCapThreshold_binomial_approx_of_lt_one {G₀ B₀ g₀ kLR : ℝ} (hkLR : 0 < kLR)
    (hB₀ : 0 < B₀) (hg₀ : 0 < g₀) (hg₀G : 2 * g₀ < G₀) :
    |supporterCapThreshold G₀ B₀ g₀ kLR -
        B₀ ^ 2 * (G₀ + 2) / (2 * kLR * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)))| ≤
      ((G₀ + 2) ^ 2 / (2 * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) ^ 2)) *
        (B₀ ^ 3 / kLR ^ 2) := by
  have hG₀ : 0 < G₀ := by linarith
  have hG2 : G₀ + 2 ≠ 0 := by linarith
  have hL : 0 < Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; nlinarith)
  have hlead : B₀ ^ 2 / (2 * supporterRho G₀ g₀ kLR) =
      B₀ ^ 2 * (G₀ + 2) / (2 * kLR * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀))) := by
    rw [supporterRho_def]; field_simp [hG2, hkLR.ne', hL.ne']
  have hrem : B₀ ^ 3 / (2 * supporterRho G₀ g₀ kLR ^ 2) =
      ((G₀ + 2) ^ 2 / (2 * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) ^ 2)) *
        (B₀ ^ 3 / kLR ^ 2) := by
    rw [supporterRho_def]; field_simp [hG2, hkLR.ne', hL.ne']
  rw [← hlead, ← hrem]
  exact abs_supporterCapThreshold_sub_leading_le hkLR hB₀ hg₀ hg₀G

/-- Asymptotic `O(B₀ ^ 3 / kLR ^ 2)` expansion of the carrying-capacity threshold as `kLR → ∞`. -/
theorem supporterCapThreshold_sub_leading_isBigO {G₀ B₀ g₀ : ℝ} (hB₀ : 0 < B₀) (hg₀ : 0 < g₀)
    (hg₀G : 2 * g₀ < G₀) :
    (fun kLR : ℝ ↦ supporterCapThreshold G₀ B₀ g₀ kLR -
        B₀ ^ 2 * (G₀ + 2) / (2 * kLR * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀))))
      =O[atTop] (fun kLR : ℝ ↦ B₀ ^ 3 / kLR ^ 2) := by
  refine Asymptotics.IsBigO.of_bound
    ((G₀ + 2) ^ 2 / (2 * Real.log (G₀ * (1 + g₀) / (G₀ - 2 * g₀)) ^ 2)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kLR hkLR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos hB₀ 3) (sq_pos_of_pos hkLR))]
  exact supporterCapThreshold_binomial_approx_of_lt_one hkLR hB₀ hg₀ hg₀G

/-- Leading-order carrying-capacity threshold sufficiency for supporter extinction: whenever the
leading-order approximation
`B 0 ^ 2 * (G₀ + 2) / (2 * kLR * log (G₀ * (1 + g 0) / (G₀ - 2 * g 0)))` is at most `kCR`,
the supporter force decays to `0` as `t → ∞`. -/
theorem symmSupporter_extinction_of_leading_le_kCR {kLR kCR G₀ : ℝ} {B g : ℝ → ℝ}
    (hsol : IsSymmSupporterSol kLR kCR G₀ B g) (hkLR : 0 < kLR) (hkCR : 0 < kCR)
    (hB0 : 0 < B 0) (hg0 : 0 < g 0) (hg0G : g 0 < G₀ / 2)
    (hlead :
      B 0 ^ 2 * (G₀ + 2) / (2 * kLR * Real.log (G₀ * (1 + g 0) / (G₀ - 2 * g 0))) ≤ kCR) :
    Tendsto B atTop (𝓝 0) := by
  have hG₀ : 0 < G₀ := by linarith
  have hG2 : G₀ + 2 ≠ 0 := by linarith
  have hL : 0 < Real.log (G₀ * (1 + g 0) / (G₀ - 2 * g 0)) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; nlinarith)
  have hlead_eq : B 0 ^ 2 / (2 * supporterRho G₀ (g 0) kLR) =
      B 0 ^ 2 * (G₀ + 2) / (2 * kLR * Real.log (G₀ * (1 + g 0) / (G₀ - 2 * g 0))) := by
    rw [supporterRho_def]; field_simp [hG2, hkLR.ne', hL.ne']
  have hthr : supporterCapThreshold G₀ (B 0) (g 0) kLR < kCR :=
    (supporterCapThreshold_lt_leading hkLR hB0 hg0 (by linarith)).trans_le (hlead_eq ▸ hlead)
  exact (symmSupporter_tendsto_zero_iff hsol hkLR hkCR hB0 hg0 hg0G).mpr hthr

end BinomialExpansion

end Papers.arxiv_2208_14823
