module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "On Carlier's inequality", arXiv:2206.14872 (v1), https://arxiv.org/abs/2206.14872.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.MonotoneOperator.BanachFitzpatrick
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Convex.Differentiability

/-!
# Carlier's Inequality, Minty Parametrization, and Operator Duality

Formalization under standard Lean axioms of Sections 1–4 of Heinz H. Bauschke, Shambhavi Singh,
and Xianfu Wang, *On Carlier's inequality* (`arXiv:2206.14872v1`). On a real Hilbert space $X$,
we formalize the Fenchel–Young gap $G_f(x, x^*)$, Fitzpatrick-function inequalities and Carlier's
four-point Fenchel–Young inequality with equality characterization, Minty parametrization
identities and inverse-resolvent scaling, the Carlier bound $C_{A,\gamma}(x, x^*)$ for maximally
monotone operators and convex subdifferentials, Carlier's sharpening of the Fenchel–Young
inequality together with its primal-dual subdifferential equality criterion, operator-inversion and
conjugate duality $C_{A,\gamma}(x, x^*) = C_{A^{-1},\gamma^{-1}}(x^*, x)$, and Bregman-divergence
summability consequences.

## Main declarations

- **Section 1 (Fenchel–Young gap)**:
  `fenchelYoungGap`, `fenchelYoungGap_def`, `fenchelYoungGap_apply`, `fenchelYoungGap_nonneg`,
  `fenchelYoungGap_eq_zero_iff`.
- **Section 2 (Fitzpatrick function and four-point inequalities)**:
  `fitzpatrick_eq_inner_sub_iInf`, `fitzpatrick_eq_iSup`, `inner_le_fitzpatrick`,
  `fitzpatrick_eq_inner_iff`, `inner_sub_le_fitzpatrick_add_sub`,
  `fitzpatrick_add_sub_eq_inner_iff`, `fitzpatrick_subdifferential_le_add_fenchelConjugate`,
  `inner_sub_le_fenchelYoungGap_add`, `fenchelYoungGap_add_eq_inner_iff`.
- **Section 3 (Minty parametrization and resolvent duality)**:
  `mem_iff_add_smul_mem_opAdd`, `mem_iff_eq_resolvent_add_smul`, `mem_opAdd_eq_resolvent_tfae`,
  `mintyPrimal`, `mintyPrimal_def`, `mintyPrimal_apply`, `mintyDual`, `mintyDual_def`,
  `mintyDual_apply`, `add_smul_eq_mintyPrimal_add_smul_mintyDual`,
  `mintyPrimal_mintyDual_mem_graph`, `mintyDual_mem`, `inner_mintyPrimal_sub_mintyDual`,
  `norm_sub_mintyPrimal_sq_add_norm_sub_mintyDual_sq`, `norm_withLp_sub_minty_sq`,
  `norm_sub_mintyPrimal_sub_sub_mintyDual_sq`, `mintyPrimal_eq_self_iff_mem`,
  `mintyDual_eq_self_iff_mem`, `inner_mintyPrimal_sub_mintyDual_eq_zero_iff_mem`, `minty_eq_tfae`,
  `resolvent_opInv_add_inv_smul_eq_mintyDual`, `sub_resolvent_opInv_eq`,
  `norm_sub_resolvent_opInv_sq_div_eq`.
- **Section 4 (Carlier bound, duality, and Bregman distances)**:
  `carlierBound`, `carlierBound_def`, `carlierBound_apply`, `carlierBound_nonneg`,
  `carlierBound_eq_inner_minty`, `carlierBound_eq_zero_iff`,
  `carlierBound_subdifferential_eq_proximalOp`, `carlierBound_le_fitzpatrick_sub_inner`,
  `forall_pos_carlierBound_le_fitzpatrick_sub_inner`,
  `carlierBound_subdifferential_le_fitzpatrick_sub_inner`,
  `fitzpatrick_subdifferential_sub_inner_le_fenchelYoungGap`,
  `carlierBound_subdifferential_le_fenchelYoungGap`, `proximalOp_sq_div_le_fenchelYoungGap`,
  `fenchelYoungGap_eq_carlierBound_subdifferential_iff`, `carlierBound_eq_opInv`,
  `opInv_subdifferential_eq`, `carlierBound_subdifferential_eq_fenchelConjugate`,
  `coe_erealBregmanDiv_eq_fenchelYoungGap_gradient`,
  `carlierBound_subdifferential_gradient_le_erealBregmanDiv`,
  `erealBregmanDiv_nonneg`,
  `tendsto_zero_and_summable_carlierBound_of_summable_erealBregmanDiv`,
  `exists_infiniteDimensional_carlierBound_and_bregman_witness`.

## Source correspondence

- `main.tex`, Section 1:
  - : `fenchelYoungGap`, `fenchelYoungGap_def`, `fenchelYoungGap_apply`,
    `fenchelYoungGap_nonneg`.
  - : `fenchelYoungGap_eq_zero_iff`.
  - : `proximalOp_sq_div_le_fenchelYoungGap`.
- `main.tex`, Section 2:
  - : `fitzpatrick_eq_inner_sub_iInf`, `fitzpatrick_eq_iSup`.
  - : `inner_le_fitzpatrick`, `fitzpatrick_eq_inner_iff`.
  - Proposition 2.1: `inner_sub_le_fitzpatrick_add_sub`,
    `fitzpatrick_add_sub_eq_inner_iff`.
  - Fact 2.2: `fitzpatrick_subdifferential_le_add_fenchelConjugate`.
  - Corollary 2.3:
    `inner_sub_le_fenchelYoungGap_add`, `fenchelYoungGap_add_eq_inner_iff`.
- `main.tex`, Section 3:
  - : `mem_iff_add_smul_mem_opAdd`, `mem_iff_eq_resolvent_add_smul`,
    `mem_opAdd_eq_resolvent_tfae`.
  - Lemma 3.1: `mintyPrimal` and `mintyDual`,
    `add_smul_eq_mintyPrimal_add_smul_mintyDual`,
    `mintyPrimal_mintyDual_mem_graph` and `mintyDual_mem`,
    `inner_mintyPrimal_sub_mintyDual`,
    `norm_withLp_sub_minty_sq` and `norm_sub_mintyPrimal_sq_add_norm_sub_mintyDual_sq`,
    `norm_sub_mintyPrimal_sub_sub_mintyDual_sq`,
    `minty_eq_tfae`, `mintyPrimal_eq_self_iff_mem`, `mintyDual_eq_self_iff_mem`, and
    `inner_mintyPrimal_sub_mintyDual_eq_zero_iff_mem`.
  - Lemma 3.2: `sub_resolvent_opInv_eq`,
    `norm_sub_resolvent_opInv_sq_div_eq`.
- `main.tex`, Section 4:
  - Definition 4.1: `carlierBound`, `carlierBound_def`,
    `carlierBound_apply`, `carlierBound_nonneg`, `carlierBound_eq_zero_iff`,
    `carlierBound_subdifferential_eq_proximalOp`.
  - Theorem 4.2: `carlierBound_le_fitzpatrick_sub_inner`,
    `forall_pos_carlierBound_le_fitzpatrick_sub_inner`.
  - Theorem 4.3:
    `carlierBound_subdifferential_le_fitzpatrick_sub_inner`,
    `fitzpatrick_subdifferential_sub_inner_le_fenchelYoungGap`,
    `carlierBound_subdifferential_le_fenchelYoungGap`, `proximalOp_sq_div_le_fenchelYoungGap`,
    `fenchelYoungGap_eq_carlierBound_subdifferential_iff`.
  - Remark 4.4: `nonneg_and_le_fitzpatrick_sub_inner_carlierBound`.
  - Theorem 4.5: `carlierBound_eq_opInv`, `opInv_subdifferential_eq`,
    `carlierBound_subdifferential_eq_fenchelConjugate`.
  - Remark 4.6: `coe_erealBregmanDiv_eq_fenchelYoungGap_gradient`,
    `carlierBound_subdifferential_gradient_le_erealBregmanDiv`, `erealBregmanDiv_nonneg`,
    `tendsto_zero_and_summable_carlierBound_of_summable_erealBregmanDiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_14872

/-! ### Private extended-real and inner-product helpers -/

private lemma ereal_sub_coe_nonneg {a : EReal} {r : ℝ} (h : (r : EReal) ≤ a) :
    (0 : EReal) ≤ a - (r : EReal) := by
  induction a with
  | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe r))
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_nonneg]
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp h)
  | top => simp

private lemma ereal_sub_coe_eq_zero_iff (a : EReal) (r : ℝ) :
    a - (r : EReal) = 0 ↔ a = (r : EReal) := by
  induction a with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff, sub_eq_zero]
  | top => simp

private lemma ereal_add_sub_sub_le {u v : EReal} {r₁ r₂ : ℝ} (c₁ c₂ : ℝ)
    (hu : (r₁ : EReal) ≤ u) (hv : (r₂ : EReal) ≤ v) :
    ((r₁ + r₂ - c₁ - c₂ : ℝ) : EReal) ≤ u + v - (c₁ : EReal) - (c₂ : EReal) := by
  have hsum : ((r₁ + r₂ : ℝ) : EReal) ≤ u + v := by
    rw [EReal.coe_add]
    exact add_le_add hu hv
  have hsub1 := EReal.sub_le_sub hsum (le_rfl : (c₁ : EReal) ≤ (c₁ : EReal))
  have hsub2 := EReal.sub_le_sub hsub1 (le_rfl : (c₂ : EReal) ≤ (c₂ : EReal))
  simpa only [← EReal.coe_sub] using hsub2

private lemma ereal_add_sub_sub_eq_iff {u v : EReal} {r₁ r₂ : ℝ} (c₁ c₂ : ℝ)
    (hu : (r₁ : EReal) ≤ u) (hv : (r₂ : EReal) ≤ v) :
    u + v - (c₁ : EReal) - (c₂ : EReal) = ((r₁ + r₂ - c₁ - c₂ : ℝ) : EReal) ↔
      u = (r₁ : EReal) ∧ v = (r₂ : EReal) := by
  induction u with
  | bot => exact absurd hu (not_le_of_gt (EReal.bot_lt_coe r₁))
  | top =>
    induction v with
    | bot => exact absurd hv (not_le_of_gt (EReal.bot_lt_coe r₂))
    | coe _ => simp [-EReal.coe_add, -EReal.coe_sub]
    | top => simp [-EReal.coe_add, -EReal.coe_sub]
  | coe a₁ =>
    induction v with
    | bot => exact absurd hv (not_le_of_gt (EReal.bot_lt_coe r₂))
    | top => simp [-EReal.coe_add, -EReal.coe_sub]
    | coe a₂ =>
      have ha₁ : r₁ ≤ a₁ := EReal.coe_le_coe_iff.mp hu
      have ha₂ : r₂ ≤ a₂ := EReal.coe_le_coe_iff.mp hv
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

private lemma inner_four_point_identity {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x y xStar yStar : X) :
    ⟪y - x, xStar - yStar⟫_ℝ = ⟪x, yStar⟫_ℝ + ⟪y, xStar⟫_ℝ - ⟪x, xStar⟫_ℝ - ⟪y, yStar⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  ring

/-! ### Section 1: The Fenchel–Young Gap -/

section FenchelYoungGap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Fenchel–Young gap $G_f(x, x^*) = f(x) + f^*(x^*) - \langle x, x^* \rangle$ of an
extended-real functional $f : X \to \overline{\mathbb{R}}$ on a real inner product space. -/
noncomputable def fenchelYoungGap (f : X → EReal) (x xStar : X) : EReal :=
  f x + TauCeti.fenchelConjugate (innerₗ X) f xStar - (⟪x, xStar⟫_ℝ : EReal)

/-- Definitional unfolding of `fenchelYoungGap`. -/
theorem fenchelYoungGap_def (f : X → EReal) (x xStar : X) :
    fenchelYoungGap f x xStar =
      f x + TauCeti.fenchelConjugate (innerₗ X) f xStar - (⟪x, xStar⟫_ℝ : EReal) :=
  rfl

/-- Evaluation formula for `fenchelYoungGap`. -/
@[simp, grind =]
theorem fenchelYoungGap_apply (f : X → EReal) (x xStar : X) :
    fenchelYoungGap f x xStar =
      f x + TauCeti.fenchelConjugate (innerₗ X) f xStar - (⟪x, xStar⟫_ℝ : EReal) :=
  rfl

/-- Classical Fenchel–Young inequality: for $f \in \Gamma_0(X)$, the Fenchel–Young gap
$G_f(x, x^*)$ is nonnegative for all $x, x^* \in X$. -/
theorem fenchelYoungGap_nonneg {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (x xStar : X) : (0 : EReal) ≤ fenchelYoungGap f x xStar := by
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hfy := TauCeti.le_add_fenchelConjugate (innerₗ X) (hf.ne_bot x)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ X) hz₀ xStar)
  rw [innerₗ_apply_apply] at hfy
  exact ereal_sub_coe_nonneg hfy

/-- Equality characterization in the Fenchel–Young inequality: $G_f(x, x^*) = 0$ if and only if
$x^* \in \partial f(x)$. -/
theorem fenchelYoungGap_eq_zero_iff (f : X → EReal) (x xStar : X) :
    fenchelYoungGap f x xStar = 0 ↔ xStar ∈ TauCeti.subdifferential (innerₗ X) f x := by
  rw [fenchelYoungGap_def, ereal_sub_coe_eq_zero_iff,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply]

private lemma fenchelYoungGap_ne_bot {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (x xStar : X) : fenchelYoungGap f x xStar ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (fenchelYoungGap_nonneg hf x xStar)

end FenchelYoungGap

/-! ### Section 2: The Fitzpatrick Function and Carlier's Four-Point Inequality -/

section FitzpatrickSection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Infimum representation of the Fitzpatrick function:
$F_A(x, x^*) = \langle x, x^* \rangle - \inf_{(a, a^*) \in \mathrm{gra}\, A}
\langle x - a, x^* - a^* \rangle$. -/
theorem fitzpatrick_eq_inner_sub_iInf (A : X → Set X) (x xStar : X) :
    MonotoneOperator.fitzpatrick A x xStar = (⟪x, xStar⟫_ℝ : EReal) -
      ⨅ p ∈ MonotoneOperator.graph A, ((⟪x - p.1, xStar - p.2⟫_ℝ : ℝ) : EReal) := by
  rw [MonotoneOperator.fitzpatrick_eq_sub_iInf, real_inner_comm x xStar]
  congr 1
  refine iInf_congr fun p ↦ iInf_congr fun _ ↦ congrArg Real.toEReal ?_
  rw [real_inner_comm (p.1 - x) (p.2 - xStar),
    show p.1 - x = -(x - p.1) by abel, show p.2 - xStar = -(xStar - p.2) by abel,
    inner_neg_left, inner_neg_right, neg_neg]

/-- Supremum representation of the Fitzpatrick function:
$F_A(x, x^*) = \sup_{(a, a^*) \in \mathrm{gra}\, A}
(\langle x, a^* \rangle + \langle a, x^* \rangle - \langle a, a^* \rangle)$. -/
theorem fitzpatrick_eq_iSup (A : X → Set X) (x xStar : X) :
    MonotoneOperator.fitzpatrick A x xStar =
      ⨆ p ∈ MonotoneOperator.graph A,
        ((⟪x, p.2⟫_ℝ + ⟪p.1, xStar⟫_ℝ - ⟪p.1, p.2⟫_ℝ : ℝ) : EReal) :=
  MonotoneOperator.fitzpatrick_def A x xStar

/-- Fitzpatrick lower bound: for maximally monotone $A$,
$\langle x, x^* \rangle \le F_A(x, x^*)$. -/
theorem inner_le_fitzpatrick {A : X → Set X} (hA : MonotoneOperator.IsMaximalMonotone A)
    (x xStar : X) : (⟪x, xStar⟫_ℝ : EReal) ≤ MonotoneOperator.fitzpatrick A x xStar :=
  hA.inner_le_fitzpatrick x xStar

/-- Fitzpatrick graph characterization: for maximally monotone $A$,
$F_A(x, x^*) = \langle x, x^* \rangle \iff x^* \in A x$. -/
theorem fitzpatrick_eq_inner_iff {A : X → Set X} (hA : MonotoneOperator.IsMaximalMonotone A)
    (x xStar : X) :
    MonotoneOperator.fitzpatrick A x xStar = (⟪x, xStar⟫_ℝ : EReal) ↔ xStar ∈ A x :=
  hA.fitzpatrick_eq_inner_iff

/-- Four-point Fitzpatrick inequality: for maximally monotone $A$ and $x, y, x^*, y^* \in X$,
$\langle y - x, x^* - y^* \rangle \le F_A(x, y^*) + F_A(y, x^*) - \langle x, x^* \rangle
- \langle y, y^* \rangle$. -/
theorem inner_sub_le_fitzpatrick_add_sub {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x y xStar yStar : X) :
    ((⟪y - x, xStar - yStar⟫_ℝ : ℝ) : EReal) ≤
      MonotoneOperator.fitzpatrick A x yStar + MonotoneOperator.fitzpatrick A y xStar -
        (⟪x, xStar⟫_ℝ : EReal) - (⟪y, yStar⟫_ℝ : EReal) := by
  rw [inner_four_point_identity]
  exact ereal_add_sub_sub_le ⟪x, xStar⟫_ℝ ⟪y, yStar⟫_ℝ
    (hA.inner_le_fitzpatrick x yStar) (hA.inner_le_fitzpatrick y xStar)

/-- Equality characterization in the four-point Fitzpatrick inequality: for maximally monotone $A$,
$F_A(x, y^*) + F_A(y, x^*) - \langle x, x^* \rangle - \langle y, y^* \rangle =
\langle y - x, x^* - y^* \rangle$ holds if and only if $y^* \in A x$ and $x^* \in A y$. -/
theorem fitzpatrick_add_sub_eq_inner_iff {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x y xStar yStar : X) :
    MonotoneOperator.fitzpatrick A x yStar + MonotoneOperator.fitzpatrick A y xStar -
        (⟪x, xStar⟫_ℝ : EReal) - (⟪y, yStar⟫_ℝ : EReal) =
      ((⟪y - x, xStar - yStar⟫_ℝ : ℝ) : EReal) ↔
      yStar ∈ A x ∧ xStar ∈ A y := by
  rw [inner_four_point_identity,
    ereal_add_sub_sub_eq_iff ⟪x, xStar⟫_ℝ ⟪y, yStar⟫_ℝ
      (hA.inner_le_fitzpatrick x yStar) (hA.inner_le_fitzpatrick y xStar),
    hA.fitzpatrick_eq_inner_iff, hA.fitzpatrick_eq_inner_iff]

/-- Fitzpatrick's subdifferential majorization: $F_{\partial f}(x, x^*) \le f(x) + f^*(x^*)$. -/
theorem fitzpatrick_subdifferential_le_add_fenchelConjugate (f : X → EReal) (x xStar : X) :
    MonotoneOperator.fitzpatrick (TauCeti.subdifferential (innerₗ X) f) x xStar ≤
      f x + TauCeti.fenchelConjugate (innerₗ X) f xStar :=
  MonotoneOperator.fitzpatrick_subdifferential_le f x xStar

private lemma fenchelYoungGap_add_rearrange {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (x y xStar yStar : X) :
    fenchelYoungGap f x xStar + fenchelYoungGap f y yStar =
      (f x + TauCeti.fenchelConjugate (innerₗ X) f yStar) +
        (f y + TauCeti.fenchelConjugate (innerₗ X) f xStar) -
        (⟪x, xStar⟫_ℝ : EReal) - (⟪y, yStar⟫_ℝ : EReal) := by
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hfx_bot : f x ≠ ⊥ := hf.ne_bot x
  have hfy_bot : f y ≠ ⊥ := hf.ne_bot y
  have hfxS_bot : TauCeti.fenchelConjugate (innerₗ X) f xStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hz₀ xStar
  have hfyS_bot : TauCeti.fenchelConjugate (innerₗ X) f yStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hz₀ yStar
  have hgap_x_bot : fenchelYoungGap f x xStar ≠ ⊥ := fenchelYoungGap_ne_bot hf x xStar
  have hgap_y_bot : fenchelYoungGap f y yStar ≠ ⊥ := fenchelYoungGap_ne_bot hf y yStar
  have hpair_xyS_bot : f x + TauCeti.fenchelConjugate (innerₗ X) f yStar ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hfx_bot, hfyS_bot⟩
  have hpair_yxS_bot : f y + TauCeti.fenchelConjugate (innerₗ X) f xStar ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hfy_bot, hfxS_bot⟩
  rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
  · have h1 : fenchelYoungGap f x xStar = ⊤ := by
      rw [fenchelYoungGap_def, hfx_top, EReal.top_add_of_ne_bot hfxS_bot, EReal.top_sub_coe]
    have h2 : f x + TauCeti.fenchelConjugate (innerₗ X) f yStar = ⊤ := by
      rw [hfx_top, EReal.top_add_of_ne_bot hfyS_bot]
    rw [h1, EReal.top_add_of_ne_bot hgap_y_bot, h2, EReal.top_add_of_ne_bot hpair_yxS_bot,
      EReal.top_sub_coe, EReal.top_sub_coe]
  rcases eq_or_ne (f y) ⊤ with hfy_top | hfy_top
  · have h1 : fenchelYoungGap f y yStar = ⊤ := by
      rw [fenchelYoungGap_def, hfy_top, EReal.top_add_of_ne_bot hfyS_bot, EReal.top_sub_coe]
    have h2 : f y + TauCeti.fenchelConjugate (innerₗ X) f xStar = ⊤ := by
      rw [hfy_top, EReal.top_add_of_ne_bot hfxS_bot]
    rw [h1, EReal.add_top_of_ne_bot hgap_x_bot, h2, EReal.add_top_of_ne_bot hpair_xyS_bot,
      EReal.top_sub_coe, EReal.top_sub_coe]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ X) f xStar) ⊤ with hfxS_top | hfxS_top
  · have h1 : fenchelYoungGap f x xStar = ⊤ := by
      rw [fenchelYoungGap_def, hfxS_top, EReal.add_top_of_ne_bot hfx_bot, EReal.top_sub_coe]
    have h2 : f y + TauCeti.fenchelConjugate (innerₗ X) f xStar = ⊤ := by
      rw [hfxS_top, EReal.add_top_of_ne_bot hfy_bot]
    rw [h1, EReal.top_add_of_ne_bot hgap_y_bot, h2, EReal.add_top_of_ne_bot hpair_xyS_bot,
      EReal.top_sub_coe, EReal.top_sub_coe]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ X) f yStar) ⊤ with hfyS_top | hfyS_top
  · have h1 : fenchelYoungGap f y yStar = ⊤ := by
      rw [fenchelYoungGap_def, hfyS_top, EReal.add_top_of_ne_bot hfy_bot, EReal.top_sub_coe]
    have h2 : f x + TauCeti.fenchelConjugate (innerₗ X) f yStar = ⊤ := by
      rw [hfyS_top, EReal.add_top_of_ne_bot hfx_bot]
    rw [h1, EReal.add_top_of_ne_bot hgap_x_bot, h2, EReal.top_add_of_ne_bot hpair_yxS_bot,
      EReal.top_sub_coe, EReal.top_sub_coe]
  rw [fenchelYoungGap_def, fenchelYoungGap_def,
    ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_toReal hfy_top hfy_bot,
    ← EReal.coe_toReal hfxS_top hfxS_bot, ← EReal.coe_toReal hfyS_top hfyS_bot]
  simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- Carlier's four-point Fenchel–Young inequality on a real Hilbert space: for $f \in \Gamma_0(X)$
and $x, y, x^*, y^* \in X$,
$\langle y - x, x^* - y^* \rangle \le G_f(x, x^*) + G_f(y, y^*)$. -/
theorem inner_sub_le_fenchelYoungGap_add [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x y xStar yStar : X) :
    ((⟪y - x, xStar - yStar⟫_ℝ : ℝ) : EReal) ≤
      fenchelYoungGap f x xStar + fenchelYoungGap f y yStar := by
  have hmax := MonotoneOperator.isMaximalMonotone_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous
  rw [fenchelYoungGap_add_rearrange hf]
  refine (inner_sub_le_fitzpatrick_add_sub hmax x y xStar yStar).trans ?_
  have hsum := add_le_add (fitzpatrick_subdifferential_le_add_fenchelConjugate f x yStar)
    (fitzpatrick_subdifferential_le_add_fenchelConjugate f y xStar)
  exact EReal.sub_le_sub (EReal.sub_le_sub hsum le_rfl) le_rfl

/-- Equality characterization in Carlier's four-point Fenchel–Young inequality on a real Hilbert
space: for $f \in \Gamma_0(X)$, $G_f(x, x^*) + G_f(y, y^*) = \langle y - x, x^* - y^* \rangle$
holds if and only if $y^* \in \partial f(x)$ and $x^* \in \partial f(y)$. -/
theorem fenchelYoungGap_add_eq_inner_iff [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x y xStar yStar : X) :
    fenchelYoungGap f x xStar + fenchelYoungGap f y yStar =
        ((⟪y - x, xStar - yStar⟫_ℝ : ℝ) : EReal) ↔
      yStar ∈ TauCeti.subdifferential (innerₗ X) f x ∧
        xStar ∈ TauCeti.subdifferential (innerₗ X) f y := by
  have hmax := MonotoneOperator.isMaximalMonotone_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous
  rw [fenchelYoungGap_add_rearrange hf]
  constructor
  · intro heq
    have hle1 := inner_sub_le_fitzpatrick_add_sub hmax x y xStar yStar
    have hsum := add_le_add (fitzpatrick_subdifferential_le_add_fenchelConjugate f x yStar)
      (fitzpatrick_subdifferential_le_add_fenchelConjugate f y xStar)
    have hle2 := EReal.sub_le_sub (EReal.sub_le_sub hsum (le_rfl : (⟪x, xStar⟫_ℝ : EReal) ≤ _))
      (le_rfl : (⟪y, yStar⟫_ℝ : EReal) ≤ _)
    have hfitz_eq := le_antisymm (hle2.trans_eq heq) hle1
    exact (fitzpatrick_add_sub_eq_inner_iff hmax x y xStar yStar).mp hfitz_eq
  · rintro ⟨hyS, hxS⟩
    have h1 := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ X)).mp hyS
    have h2 := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ X)).mp hxS
    rw [innerₗ_apply_apply] at h1 h2
    rw [h1, h2, inner_four_point_identity]
    simp only [← EReal.coe_add, ← EReal.coe_sub]

end FitzpatrickSection

/-! ### Section 3: Minty Parametrization and Resolvent Duality -/

section MintyParametrization

section OperatorInclusion

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Positive-step inclusion equivalence: for $\gamma > 0$,
$x^* \in A x \iff x + \gamma x^* \in (\mathrm{Id} + \gamma A)(x)$. -/
theorem mem_iff_add_smul_mem_opAdd {A : X → Set X} {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    xStar ∈ A x ↔
      x + γ • xStar ∈
        MonotoneOperator.opAdd (MonotoneOperator.ofFun id) (MonotoneOperator.opSmul γ A) x := by
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff, id_eq,
    MonotoneOperator.mem_opSmul_iff]
  constructor
  · intro hx
    exact ⟨x, rfl, γ • xStar, ⟨xStar, hx, rfl⟩, rfl⟩
  · rintro ⟨_, rfl, _, ⟨w, hw, rfl⟩, heq⟩
    have hsmul : γ • w = γ • xStar := add_left_cancel heq
    rwa [(smul_right_inj hγ.ne').mp hsmul] at hw

/-- Resolvent fixed-shift characterization: for maximally monotone $A$ on a real Hilbert space and
$\gamma > 0$, $x^* \in A x \iff x = J_{\gamma A}(x + \gamma x^*)$. -/
theorem mem_iff_eq_resolvent_add_smul [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    xStar ∈ A x ↔ x = MonotoneOperator.resolvent A γ (x + γ • xStar) := by
  rw [hA.eq_resolvent_iff_mem hγ, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']

/-- Three-way equivalence between graph membership, shifted operator-sum membership, and resolvent
evaluation for a maximally monotone operator on a real Hilbert space with $\gamma > 0$. -/
theorem mem_opAdd_eq_resolvent_tfae [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    List.TFAE [
      xStar ∈ A x,
      x + γ • xStar ∈
        MonotoneOperator.opAdd (MonotoneOperator.ofFun id) (MonotoneOperator.opSmul γ A) x,
      x = MonotoneOperator.resolvent A γ (x + γ • xStar)] := by
  tfae_have 1 ↔ 2 := mem_iff_add_smul_mem_opAdd hγ x xStar
  tfae_have 1 ↔ 3 := mem_iff_eq_resolvent_add_smul hA hγ x xStar
  tfae_finish

end OperatorInclusion

section MintyDefsAndIdentities

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Primal Minty component $a = J_{\gamma A}(x + \gamma x^*)$ associated with $(x, x^*)$ and step
size $\gamma$. -/
noncomputable def mintyPrimal (A : X → Set X) (γ : ℝ) (x xStar : X) : X :=
  MonotoneOperator.resolvent A γ (x + γ • xStar)

/-- Definitional unfolding of `mintyPrimal`. -/
theorem mintyPrimal_def (A : X → Set X) (γ : ℝ) (x xStar : X) :
    mintyPrimal A γ x xStar = MonotoneOperator.resolvent A γ (x + γ • xStar) :=
  rfl

/-- Evaluation formula for `mintyPrimal`. -/
@[simp, grind =]
theorem mintyPrimal_apply (A : X → Set X) (γ : ℝ) (x xStar : X) :
    mintyPrimal A γ x xStar = MonotoneOperator.resolvent A γ (x + γ • xStar) :=
  rfl

/-- Dual Minty component $a^* = \gamma^{-1}(x + \gamma x^* - J_{\gamma A}(x + \gamma x^*))$
associated with $(x, x^*)$ and step size $\gamma$. -/
noncomputable def mintyDual (A : X → Set X) (γ : ℝ) (x xStar : X) : X :=
  γ⁻¹ • (x + γ • xStar - MonotoneOperator.resolvent A γ (x + γ • xStar))

/-- Definitional unfolding of `mintyDual`. -/
theorem mintyDual_def (A : X → Set X) (γ : ℝ) (x xStar : X) :
    mintyDual A γ x xStar =
      γ⁻¹ • (x + γ • xStar - MonotoneOperator.resolvent A γ (x + γ • xStar)) :=
  rfl

/-- Evaluation formula for `mintyDual`. -/
@[simp, grind =]
theorem mintyDual_apply (A : X → Set X) (γ : ℝ) (x xStar : X) :
    mintyDual A γ x xStar =
      γ⁻¹ • (x + γ • xStar - MonotoneOperator.resolvent A γ (x + γ • xStar)) :=
  rfl

private lemma sub_mintyDual_eq (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    xStar - mintyDual A γ x xStar =
      -(γ⁻¹ • (x - MonotoneOperator.resolvent A γ (x + γ • xStar))) := by
  rw [mintyDual_def]
  have hsplit : x + γ • xStar - MonotoneOperator.resolvent A γ (x + γ • xStar) =
      γ • xStar + (x - MonotoneOperator.resolvent A γ (x + γ • xStar)) := by abel
  rw [hsplit, smul_add, inv_smul_smul₀ hγ.ne']
  abel

/-- Minty decomposition identity: for $\gamma > 0$,
$x + \gamma x^* = a + \gamma a^*$ where $a = \text{`mintyPrimal`}$ and
$a^* = \text{`mintyDual`}$. -/
theorem add_smul_eq_mintyPrimal_add_smul_mintyDual (A : X → Set X) {γ : ℝ} (hγ : 0 < γ)
    (x xStar : X) :
    x + γ • xStar = mintyPrimal A γ x xStar + γ • mintyDual A γ x xStar := by
  rw [mintyPrimal_def, mintyDual_def, smul_inv_smul₀ hγ.ne', add_sub_cancel]

/-- Minty graph inclusion: for maximally monotone $A$ on a real Hilbert space and $\gamma > 0$,
`mintyDual A γ x xStar ∈ A (mintyPrimal A γ x xStar)`. -/
theorem mintyDual_mem [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    mintyDual A γ x xStar ∈ A (mintyPrimal A γ x xStar) :=
  hA.sub_resolvent_mem hγ (x + γ • xStar)

/-- Bundled graph-membership form of `mintyDual_mem`:
`(mintyPrimal A γ x xStar, mintyDual A γ x xStar) ∈ MonotoneOperator.graph A`. -/
theorem mintyPrimal_mintyDual_mem_graph [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    (mintyPrimal A γ x xStar, mintyDual A γ x xStar) ∈ MonotoneOperator.graph A :=
  mintyDual_mem hA hγ x xStar

/-- Inner-product identity for the Minty pair when $\gamma > 0$:
$\langle a - x, x^* - a^* \rangle = \gamma^{-1} \|x - J_{\gamma A}(x + \gamma x^*)\|^2$. -/
theorem inner_mintyPrimal_sub_mintyDual (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    ⟪mintyPrimal A γ x xStar - x, xStar - mintyDual A γ x xStar⟫_ℝ =
      ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 / γ := by
  rw [sub_mintyDual_eq A hγ x xStar, mintyPrimal_def,
    show MonotoneOperator.resolvent A γ (x + γ • xStar) - x =
      -(x - MonotoneOperator.resolvent A γ (x + γ • xStar)) by abel,
    inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inv_mul_eq_div]

/-- Coordinatewise squared-norm identity for the Minty pair when $\gamma > 0$:
$\|x - a\|^2 + \|x^* - a^*\|^2 = (1 + \gamma^{-2}) \|x - J_{\gamma A}(x + \gamma x^*)\|^2$. -/
theorem norm_sub_mintyPrimal_sq_add_norm_sub_mintyDual_sq (A : X → Set X) {γ : ℝ} (hγ : 0 < γ)
    (x xStar : X) :
    ‖x - mintyPrimal A γ x xStar‖ ^ 2 + ‖xStar - mintyDual A γ x xStar‖ ^ 2 =
      (1 + 1 / γ ^ 2) * ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 := by
  rw [sub_mintyDual_eq A hγ x xStar, mintyPrimal_def, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hγ).le, mul_pow, inv_pow, one_div]
  ring

/-- Product-space $\ell^2$ squared-norm identity on `WithLp 2 (X × X)` for the Minty pair when
$\gamma > 0$:
$\|(x, x^*) - (a, a^*)\|_{\ell^2}^2 = (1 + \gamma^{-2}) \|x - J_{\gamma A}(x + \gamma x^*)\|^2$. -/
theorem norm_withLp_sub_minty_sq (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    ‖WithLp.toLp 2 (x, xStar) -
        WithLp.toLp 2 (mintyPrimal A γ x xStar, mintyDual A γ x xStar)‖ ^ 2 =
      (1 + 1 / γ ^ 2) * ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  exact norm_sub_mintyPrimal_sq_add_norm_sub_mintyDual_sq A hγ x xStar

/-- Difference squared-norm identity for the Minty pair when $\gamma > 0$:
$\|(x - a) - (x^* - a^*)\|^2 = (1 + \gamma^{-1})^2 \|x - J_{\gamma A}(x + \gamma x^*)\|^2$. -/
theorem norm_sub_mintyPrimal_sub_sub_mintyDual_sq (A : X → Set X) {γ : ℝ} (hγ : 0 < γ)
    (x xStar : X) :
    ‖(x - mintyPrimal A γ x xStar) - (xStar - mintyDual A γ x xStar)‖ ^ 2 =
      (1 + 1 / γ) ^ 2 * ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 := by
  set d : X := x - MonotoneOperator.resolvent A γ (x + γ • xStar)
  have hd : (x - mintyPrimal A γ x xStar) - (xStar - mintyDual A γ x xStar) =
      (1 + 1 / γ) • d := by
    rw [sub_mintyDual_eq A hγ x xStar, mintyPrimal_def, sub_neg_eq_add, add_smul, one_smul,
      one_div]
  rw [hd, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + 1 / γ), mul_pow]

/-- Primal Minty coincidence characterization: for maximally monotone $A$ on a real Hilbert space
and $\gamma > 0$, `mintyPrimal A γ x xStar = x` holds if and only if $x^* \in A x$. -/
theorem mintyPrimal_eq_self_iff_mem [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    mintyPrimal A γ x xStar = x ↔ xStar ∈ A x := by
  rw [mintyPrimal_def, eq_comm, ← mem_iff_eq_resolvent_add_smul hA hγ x xStar]

/-- Dual Minty coincidence characterization: for maximally monotone $A$ on a real Hilbert space
and $\gamma > 0$, `mintyDual A γ x xStar = xStar` holds if and only if $x^* \in A x$. -/
theorem mintyDual_eq_self_iff_mem [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    mintyDual A γ x xStar = xStar ↔ xStar ∈ A x := by
  have heq : mintyDual A γ x xStar = xStar ↔ xStar - mintyDual A γ x xStar = 0 :=
    ⟨fun h ↦ by rw [h, sub_self], fun h ↦ (sub_eq_zero.mp h).symm⟩
  rw [heq, sub_mintyDual_eq A hγ x xStar, neg_eq_zero, smul_eq_zero_iff_right (inv_ne_zero hγ.ne'),
    sub_eq_zero, ← mem_iff_eq_resolvent_add_smul hA hγ x xStar]

/-- Inner-product vanishing characterization for the Minty pair: for maximally monotone $A$ on a
real Hilbert space and $\gamma > 0$, $\langle a - x, x^* - a^* \rangle = 0 \iff x^* \in A x$. -/
theorem inner_mintyPrimal_sub_mintyDual_eq_zero_iff_mem [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    ⟪mintyPrimal A γ x xStar - x, xStar - mintyDual A γ x xStar⟫_ℝ = 0 ↔ xStar ∈ A x := by
  rw [inner_mintyPrimal_sub_mintyDual A hγ x xStar, div_eq_zero_iff, or_iff_left hγ.ne',
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, ← mem_iff_eq_resolvent_add_smul hA hγ x xStar]

/-- Four-way equivalence characterizing graph membership via the Minty parametrization for a
maximally monotone operator $A$ on a real Hilbert space and $\gamma > 0$. -/
theorem minty_eq_tfae [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    List.TFAE [
      xStar ∈ A x,
      mintyPrimal A γ x xStar = x,
      mintyDual A γ x xStar = xStar,
      ⟪mintyPrimal A γ x xStar - x, xStar - mintyDual A γ x xStar⟫_ℝ = 0] := by
  tfae_have 2 ↔ 1 := mintyPrimal_eq_self_iff_mem hA hγ x xStar
  tfae_have 3 ↔ 1 := mintyDual_eq_self_iff_mem hA hγ x xStar
  tfae_have 4 ↔ 1 := inner_mintyPrimal_sub_mintyDual_eq_zero_iff_mem hA hγ x xStar
  tfae_finish

/-- Moreau inverse-resolvent evaluation at $x^* + \gamma^{-1} x$: for maximally monotone $A$ on a
real Hilbert space and $\gamma > 0$,
$J_{\gamma^{-1} A^{-1}}(x^* + \gamma^{-1} x) = a^* = \text{`mintyDual A γ x xStar`}$. -/
theorem resolvent_opInv_add_inv_smul_eq_mintyDual [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    MonotoneOperator.resolvent (MonotoneOperator.opInv A) γ⁻¹ (xStar + γ⁻¹ • x) =
      mintyDual A γ x xStar := by
  symm
  rw [hA.opInv.eq_resolvent_iff (inv_pos.mpr hγ)]
  refine ⟨mintyPrimal A γ x xStar, mintyDual_mem hA hγ x xStar, ?_⟩
  rw [mintyDual_def, mintyPrimal_def, ← smul_add, sub_add_cancel, smul_add,
    inv_smul_smul₀ hγ.ne', add_comm]

/-- Inverse-resolvent residual identity: for maximally monotone $A$ on a real Hilbert space and
$\gamma > 0$,
$x^* - J_{\gamma^{-1} A^{-1}}(x^* + \gamma^{-1} x) =
-\gamma^{-1}(x - J_{\gamma A}(x + \gamma x^*))$. -/
theorem sub_resolvent_opInv_eq [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    xStar - MonotoneOperator.resolvent (MonotoneOperator.opInv A) γ⁻¹ (xStar + γ⁻¹ • x) =
      -(γ⁻¹ • (x - MonotoneOperator.resolvent A γ (x + γ • xStar))) := by
  rw [resolvent_opInv_add_inv_smul_eq_mintyDual hA hγ x xStar, sub_mintyDual_eq A hγ x xStar]

/-- Inverse-resolvent scaled squared-norm identity: for maximally monotone $A$ on a real Hilbert
space and $\gamma > 0$,
$\frac{\|x^* - J_{\gamma^{-1} A^{-1}}(x^* + \gamma^{-1} x)\|^2}{\gamma^{-1}} =
\frac{\|x - J_{\gamma A}(x + \gamma x^*)\|^2}{\gamma}$. -/
theorem norm_sub_resolvent_opInv_sq_div_eq [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    ‖xStar - MonotoneOperator.resolvent (MonotoneOperator.opInv A) γ⁻¹ (xStar + γ⁻¹ • x)‖ ^ 2 /
        γ⁻¹ =
      ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 / γ := by
  rw [sub_resolvent_opInv_eq hA hγ x xStar, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hγ).le, mul_pow]
  field_simp [hγ.ne']

end MintyDefsAndIdentities

end MintyParametrization

/-! ### Section 4: The Carlier Bound, Duality, and Bregman Distances -/

section CarlierBoundAndDuality

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Carlier bound $C_{A,\gamma}(x, x^*) = \gamma^{-1} \|x - J_{\gamma A}(x + \gamma x^*)\|^2$
associated with a set-valued operator $A : X \to \mathcal{P}(X)$ and step size $\gamma$. -/
noncomputable def carlierBound (A : X → Set X) (γ : ℝ) (x xStar : X) : ℝ :=
  ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 / γ

/-- Definitional unfolding of `carlierBound`. -/
theorem carlierBound_def (A : X → Set X) (γ : ℝ) (x xStar : X) :
    carlierBound A γ x xStar = ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 / γ :=
  rfl

/-- Evaluation formula for `carlierBound`. -/
@[simp, grind =]
theorem carlierBound_apply (A : X → Set X) (γ : ℝ) (x xStar : X) :
    carlierBound A γ x xStar = ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 / γ :=
  rfl

/-- For $\gamma > 0$, the Carlier bound $C_{A,\gamma}(x, x^*)$ is nonnegative. -/
theorem carlierBound_nonneg (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    0 ≤ carlierBound A γ x xStar :=
  div_nonneg (sq_nonneg _) hγ.le

/-- Expression of the Carlier bound via the Minty inner product when $\gamma > 0$:
$C_{A,\gamma}(x, x^*) = \langle a - x, x^* - a^* \rangle$. -/
theorem carlierBound_eq_inner_minty (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound A γ x xStar =
      ⟪mintyPrimal A γ x xStar - x, xStar - mintyDual A γ x xStar⟫_ℝ :=
  (inner_mintyPrimal_sub_mintyDual A hγ x xStar).symm

/-- Vanishing characterization of the Carlier bound: for maximally monotone $A$ on a real Hilbert
space and $\gamma > 0$, $C_{A,\gamma}(x, x^*) = 0 \iff x^* \in A x$. -/
theorem carlierBound_eq_zero_iff [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound A γ x xStar = 0 ↔ xStar ∈ A x := by
  rw [carlierBound_eq_inner_minty A hγ x xStar,
    inner_mintyPrimal_sub_mintyDual_eq_zero_iff_mem hA hγ x xStar]

/-- Subdifferential specialization of the Carlier bound via the proximal operator: for
$f \in \Gamma_0(X)$ on a real Hilbert space and $\gamma > 0$,
$C_{\partial f, \gamma}(x, x^*) = \gamma^{-1} \|x - \mathrm{prox}_{\gamma f}(x + \gamma x^*)\|^2$.
-/
theorem carlierBound_subdifferential_eq_proximalOp [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar =
      ‖x - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ (x + γ • xStar)‖ ^ 2 / γ := by
  rw [carlierBound_def, MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hγ]

/-- Carlier's operator inequality: for maximally monotone $A$ on a real Hilbert space and
$\gamma > 0$, $C_{A,\gamma}(x, x^*) \le F_A(x, x^*) - \langle x, x^* \rangle$. -/
theorem carlierBound_le_fitzpatrick_sub_inner [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    (carlierBound A γ x xStar : EReal) ≤
      MonotoneOperator.fitzpatrick A x xStar - (⟪x, xStar⟫_ℝ : EReal) := by
  set a : X := mintyPrimal A γ x xStar
  set aStar : X := mintyDual A γ x xStar
  have hle := MonotoneOperator.le_fitzpatrick (x := x) (u := xStar)
    (mintyDual_mem hA hγ x xStar)
  have hsub := EReal.sub_le_sub hle (le_rfl : (⟪x, xStar⟫_ℝ : EReal) ≤ (⟪x, xStar⟫_ℝ : EReal))
  rw [← EReal.coe_sub] at hsub
  have hid : ⟪x, aStar⟫_ℝ + ⟪a, xStar⟫_ℝ - ⟪a, aStar⟫_ℝ - ⟪x, xStar⟫_ℝ =
      ⟪a - x, xStar - aStar⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [carlierBound_eq_inner_minty A hγ x xStar, ← hid]
  exact hsub

/-- Universally quantified step-size form of `carlierBound_le_fitzpatrick_sub_inner`: for maximally
monotone $A$ on a real Hilbert space,
$\forall \gamma > 0,\; C_{A,\gamma}(x, x^*) \le F_A(x, x^*) - \langle x, x^* \rangle$. -/
theorem forall_pos_carlierBound_le_fitzpatrick_sub_inner [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x xStar : X) :
    ∀ γ : ℝ, 0 < γ →
      (carlierBound A γ x xStar : EReal) ≤
        MonotoneOperator.fitzpatrick A x xStar - (⟪x, xStar⟫_ℝ : EReal) :=
  fun _ hγ ↦ carlierBound_le_fitzpatrick_sub_inner hA hγ x xStar

/-- Two-sided sandwiching of the Carlier bound between $0$ and the Fitzpatrick gap
$F_A(x, x^*) - \langle x, x^* \rangle$ for maximally monotone $A$ and $\gamma > 0$. -/
theorem nonneg_and_le_fitzpatrick_sub_inner_carlierBound [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    (0 : EReal) ≤ (carlierBound A γ x xStar : EReal) ∧
      (carlierBound A γ x xStar : EReal) ≤
        MonotoneOperator.fitzpatrick A x xStar - (⟪x, xStar⟫_ℝ : EReal) :=
  ⟨EReal.coe_nonneg.mpr (carlierBound_nonneg A hγ x xStar),
    carlierBound_le_fitzpatrick_sub_inner hA hγ x xStar⟩

/-- Subdifferential Carlier-to-Fitzpatrick bound: for $f \in \Gamma_0(X)$ on a real Hilbert space
and $\gamma > 0$,
$C_{\partial f, \gamma}(x, x^*) \le F_{\partial f}(x, x^*) - \langle x, x^* \rangle$. -/
theorem carlierBound_subdifferential_le_fitzpatrick_sub_inner [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal) ≤
      MonotoneOperator.fitzpatrick (TauCeti.subdifferential (innerₗ X) f) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) :=
  carlierBound_le_fitzpatrick_sub_inner
    (MonotoneOperator.isMaximalMonotone_subdifferential
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous)
    hγ x xStar

/-- Fitzpatrick gap to Fenchel–Young gap bound: for any $f : X \to \overline{\mathbb{R}}$,
$F_{\partial f}(x, x^*) - \langle x, x^* \rangle \le G_f(x, x^*)$. -/
theorem fitzpatrick_subdifferential_sub_inner_le_fenchelYoungGap (f : X → EReal) (x xStar : X) :
    MonotoneOperator.fitzpatrick (TauCeti.subdifferential (innerₗ X) f) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) ≤
      fenchelYoungGap f x xStar :=
  EReal.sub_le_sub (fitzpatrick_subdifferential_le_add_fenchelConjugate f x xStar) le_rfl

/-- Carlier's sharpening of the Fenchel–Young inequality via `carlierBound`: for $f \in \Gamma_0(X)$
on a real Hilbert space and $\gamma > 0$,
$C_{\partial f, \gamma}(x, x^*) \le G_f(x, x^*)$. -/
theorem carlierBound_subdifferential_le_fenchelYoungGap [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal) ≤
      fenchelYoungGap f x xStar :=
  (carlierBound_subdifferential_le_fitzpatrick_sub_inner hf hγ x xStar).trans
    (fitzpatrick_subdifferential_sub_inner_le_fenchelYoungGap f x xStar)

/-- Carlier's inequality in explicit proximal-operator form: for $f \in \Gamma_0(X)$ on a real
Hilbert space and $\gamma > 0$,
$\gamma^{-1} \|x - \mathrm{prox}_{\gamma f}(x + \gamma x^*)\|^2 \le
f(x) + f^*(x^*) - \langle x, x^* \rangle$. -/
theorem proximalOp_sq_div_le_fenchelYoungGap [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    ((‖x - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ (x + γ • xStar)‖ ^ 2 / γ : ℝ) : EReal) ≤
      fenchelYoungGap f x xStar := by
  rw [← carlierBound_subdifferential_eq_proximalOp hf hγ x xStar]
  exact carlierBound_subdifferential_le_fenchelYoungGap hf hγ x xStar

/-- Equality characterization in Carlier's inequality: for $f \in \Gamma_0(X)$ on a real Hilbert
space and $\gamma > 0$, $G_f(x, x^*) = C_{\partial f, \gamma}(x, x^*)$ holds if and only if
$\mathrm{prox}_{\gamma f}(x + \gamma x^*) \in \partial f^*(x^*)$ and
$x + \gamma x^* - \mathrm{prox}_{\gamma f}(x + \gamma x^*) \in \gamma \partial f(x)$. -/
theorem fenchelYoungGap_eq_carlierBound_subdifferential_iff [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    fenchelYoungGap f x xStar =
        (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal) ↔
      VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ (x + γ • xStar) ∈
          TauCeti.subdifferential (innerₗ X) (TauCeti.fenchelConjugate (innerₗ X) f) xStar ∧
        x + γ • xStar - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ (x + γ • xStar) ∈
          MonotoneOperator.opSmul γ (TauCeti.subdifferential (innerₗ X) f) x := by
  let A : X → Set X := TauCeti.subdifferential (innerₗ X) f
  have hmax : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_subdifferential
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous
  set a : X := mintyPrimal A γ x xStar
  set aStar : X := mintyDual A γ x xStar
  have ha_mem : aStar ∈ A a := mintyDual_mem hmax hγ x xStar
  have hgap_a : fenchelYoungGap f a aStar = 0 :=
    (fenchelYoungGap_eq_zero_iff f a aStar).mpr ha_mem
  have hsum_eq : fenchelYoungGap f x xStar + fenchelYoungGap f a aStar =
      fenchelYoungGap f x xStar := by
    rw [hgap_a, add_zero]
  have ha_prox : a = VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ (x + γ • xStar) :=
    MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hγ (x + γ • xStar)
  have hopSmul : x + γ • xStar - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ (x + γ • xStar) ∈
      MonotoneOperator.opSmul γ A x ↔ aStar ∈ A x := by
    rw [← ha_prox, MonotoneOperator.mem_opSmul_iff]
    constructor
    · rintro ⟨u, hu, hgu⟩
      have hu_eq : aStar = u := by
        change γ⁻¹ • (x + γ • xStar - a) = u
        rw [← hgu, inv_smul_smul₀ hγ.ne']
      rwa [hu_eq]
    · intro haS
      exact ⟨aStar, haS, smul_inv_smul₀ hγ.ne' (x + γ • xStar - a)⟩
  rw [← hsum_eq, carlierBound_eq_inner_minty A hγ x xStar,
    fenchelYoungGap_add_eq_inner_iff hf x a xStar aStar, hopSmul, ← ha_prox,
    hf.mem_subdifferential_fenchelConjugate_iff]
  exact and_comm

/-- Duality of the Carlier bound under operator inversion: for maximally monotone $A$ on a real
Hilbert space and $\gamma > 0$,
$C_{A,\gamma}(x, x^*) = C_{A^{-1},\gamma^{-1}}(x^*, x)$. -/
theorem carlierBound_eq_opInv [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound A γ x xStar = carlierBound (MonotoneOperator.opInv A) γ⁻¹ xStar x :=
  (norm_sub_resolvent_opInv_sq_div_eq hA hγ x xStar).symm

/-- Subdifferential inversion reciprocity on a real Hilbert space: for $f \in \Gamma_0(X)$,
$(\partial f)^{-1} = \partial f^*$. -/
theorem opInv_subdifferential_eq [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ X) f) =
      TauCeti.subdifferential (innerₗ X) (TauCeti.fenchelConjugate (innerₗ X) f) := by
  funext y
  ext z
  exact hf.mem_subdifferential_fenchelConjugate_iff.symm

/-- Fenchel-conjugate duality for the Carlier bound: for $f \in \Gamma_0(X)$ on a real Hilbert
space and $\gamma > 0$,
$C_{\partial f, \gamma}(x, x^*) = C_{\partial f^*, \gamma^{-1}}(x^*, x)$. -/
theorem carlierBound_subdifferential_eq_fenchelConjugate [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar =
      carlierBound
        (TauCeti.subdifferential (innerₗ X) (TauCeti.fenchelConjugate (innerₗ X) f))
        γ⁻¹ xStar x := by
  rw [← opInv_subdifferential_eq hf]
  exact carlierBound_eq_opInv
    (MonotoneOperator.isMaximalMonotone_subdifferential
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous)
    hγ x xStar

/-- Bregman distance as a Fenchel–Young gap: for $f \in \Gamma_0(X)$ on a real Hilbert space,
$x \in \mathrm{dom}\,f$, and $y \in \mathrm{int}\,\mathrm{dom}\,f$ at which the real representative
of $f$ is Fréchet differentiable,
$D_f(x, y) = G_f(x, \nabla f(y))$. -/
theorem coe_erealBregmanDiv_eq_fenchelYoungGap_gradient [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x y : X} (hx : f x ≠ ⊤)
    (hy : y ∈ interior {z : X | f z ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) y) :
    (Optimization.erealBregmanDiv f x y : EReal) =
      fenchelYoungGap f x (gradient (fun z ↦ (f z).toReal) y) := by
  have hfy : f y ≠ ⊤ := interior_subset hy
  let g : X := gradient (fun z ↦ (f z).toReal) y
  have hg_mem : g ∈ TauCeti.subdifferential (innerₗ X) f y :=
    TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot hfy hdiff
  have hg_top : TauCeti.fenchelConjugate (innerₗ X) f g ≠ ⊤ :=
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ X) hg_mem
  have hg_bot : TauCeti.fenchelConjugate (innerₗ X) f g ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hfy g
  have hfy_eq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
    (innerₗ X) hg_mem
  rw [innerₗ_apply_apply] at hfy_eq
  rw [Optimization.erealBregmanDiv_eq_inner hdiff x, fenchelYoungGap_def,
    ← EReal.coe_toReal hx (hf.ne_bot x), ← EReal.coe_toReal hg_top hg_bot]
  simp only [EReal.toReal_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  change (f x).toReal - (f y).toReal - ⟪g, x - y⟫_ℝ =
    (f x).toReal + (TauCeti.fenchelConjugate (innerₗ X) f g).toReal - ⟪x, g⟫_ℝ
  have hinner : ⟪g, x - y⟫_ℝ = ⟪x, g⟫_ℝ - ⟪y, g⟫_ℝ := by
    rw [real_inner_comm (x - y) g, inner_sub_left]
  linarith

/-- Carlier lower bound on the Bregman distance: for $f \in \Gamma_0(X)$ on a real Hilbert space,
$x \in \mathrm{dom}\,f$, $y \in \mathrm{int}\,\mathrm{dom}\,f$ at which the real representative of
$f$ is Fréchet differentiable, and $\gamma > 0$,
$C_{\partial f, \gamma}(x, \nabla f(y)) \le D_f(x, y)$. -/
theorem carlierBound_subdifferential_gradient_le_erealBregmanDiv [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x y : X} (hx : f x ≠ ⊤)
    (hy : y ∈ interior {z : X | f z ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) y) {γ : ℝ} (hγ : 0 < γ) :
    carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x
        (gradient (fun z ↦ (f z).toReal) y) ≤
      Optimization.erealBregmanDiv f x y := by
  rw [← EReal.coe_le_coe_iff, coe_erealBregmanDiv_eq_fenchelYoungGap_gradient hf hx hy hdiff]
  exact carlierBound_subdifferential_le_fenchelYoungGap hf hγ x
    (gradient (fun z ↦ (f z).toReal) y)

/-- Nonnegativity of the extended-real Bregman divergence $D_f(x, y)$ for $f \in \Gamma_0(X)$ on a
real Hilbert space when $x \in \mathrm{dom}\,f$ and $f$ is Fréchet differentiable at
$y \in \mathrm{int}\,\mathrm{dom}\,f$. -/
theorem erealBregmanDiv_nonneg [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x y : X} (hx : f x ≠ ⊤)
    (hy : y ∈ interior {z : X | f z ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) y) :
    0 ≤ Optimization.erealBregmanDiv f x y :=
  (carlierBound_nonneg _ zero_lt_one x _).trans
    (carlierBound_subdifferential_gradient_le_erealBregmanDiv hf hx hy hdiff zero_lt_one)

/-- Algorithmic Bregman-summability consequence of Carlier's inequality: if $f \in \Gamma_0(X)$ on
a real Hilbert space, $x \in \mathrm{dom}\,f$, $(y_n)_{n \in \mathbb{N}}$ is a sequence in
$\mathrm{int}\,\mathrm{dom}\,f$ at each point of which $(f(\cdot))_{\mathbb{R}}$ is Fréchet
differentiable, $\gamma > 0$, and $\sum_{n=0}^\infty D_f(x, y_n) < \infty$, then
$D_f(x, y_n) \to 0$ as $n \to \infty$ and
$\sum_{n=0}^\infty C_{\partial f, \gamma}(x, \nabla f(y_n)) =
\sum_{n=0}^\infty \gamma^{-1} \|x - \mathrm{prox}_{\gamma f}(x + \gamma \nabla f(y_n))\|^2 <
\infty$. -/
theorem tendsto_zero_and_summable_carlierBound_of_summable_erealBregmanDiv [CompleteSpace X]
    {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f) {x : X} (hx : f x ≠ ⊤)
    {ySeq : ℕ → X} (hy : ∀ n, ySeq n ∈ interior {z : X | f z ≠ ⊤})
    (hdiff : ∀ n, DifferentiableAt ℝ (fun z ↦ (f z).toReal) (ySeq n))
    {γ : ℝ} (hγ : 0 < γ)
    (hsum : Summable (fun n ↦ Optimization.erealBregmanDiv f x (ySeq n))) :
    Tendsto (fun n ↦ Optimization.erealBregmanDiv f x (ySeq n)) atTop (𝓝 0) ∧
      Summable (fun n ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x
        (gradient (fun z ↦ (f z).toReal) (ySeq n))) ∧
      Summable (fun n ↦
        ‖x - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩
          (x + γ • gradient (fun z ↦ (f z).toReal) (ySeq n))‖ ^ 2 / γ) ∧
      (∑' n, carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x
          (gradient (fun z ↦ (f z).toReal) (ySeq n))) =
        ∑' n, ‖x - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩
          (x + γ • gradient (fun z ↦ (f z).toReal) (ySeq n))‖ ^ 2 / γ := by
  have hsum_carlier : Summable (fun n ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x
      (gradient (fun z ↦ (f z).toReal) (ySeq n))) :=
    Summable.of_nonneg_of_le
      (fun n ↦ carlierBound_nonneg _ hγ x _)
      (fun n ↦ carlierBound_subdifferential_gradient_le_erealBregmanDiv
        hf hx (hy n) (hdiff n) hγ)
      hsum
  have hprox_eq : (fun n ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x
        (gradient (fun z ↦ (f z).toReal) (ySeq n))) =
      fun n ↦ ‖x - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩
        (x + γ • gradient (fun z ↦ (f z).toReal) (ySeq n))‖ ^ 2 / γ :=
    funext fun n ↦ carlierBound_subdifferential_eq_proximalOp hf hγ x _
  exact ⟨hsum.tendsto_atTop_zero, hsum_carlier, hprox_eq ▸ hsum_carlier, congrArg tsum hprox_eq⟩

end CarlierBoundAndDuality

/-! ### Infinite-Dimensional Non-Vacuity Witness -/

section NonVacuity

/-- Genuine infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$ verifying that the
hypotheses of the Carlier bound, Fenchel–Young sharpening, conjugate duality, and Bregman
summability results are jointly inhabited with strictly positive gap off the subdifferential graph.
-/
theorem exists_infiniteDimensional_carlierBound_and_bregman_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal) (x xStar : lp (fun _ : ℕ ↦ ℝ) 2)
        (ySeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
        VariationalAnalysis.InGamma0 f ∧
        f x ≠ ⊤ ∧
        (∀ n, ySeq n ∈ interior {z : lp (fun _ : ℕ ↦ ℝ) 2 | f z ≠ ⊤}) ∧
        (∀ n, DifferentiableAt ℝ (fun z ↦ (f z).toReal) (ySeq n)) ∧
        Summable (fun n ↦ Optimization.erealBregmanDiv f x (ySeq n)) ∧
        0 < carlierBound (TauCeti.subdifferential (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2)) f) 1 x xStar ∧
        (carlierBound (TauCeti.subdifferential (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2)) f) 1 x xStar :
          EReal) < fenchelYoungGap f x xStar := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let f : H → EReal := VariationalAnalysis.halfNormSq
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (by norm_num), norm_one]
  let ySeq : ℕ → H := fun n ↦ ((1 / 2 : ℝ) ^ n) • e₀
  have hsub : TauCeti.subdifferential (innerₗ H) f = MonotoneOperator.ofFun id := by
    funext z
    rw [VariationalAnalysis.subdifferential_halfNormSq, MonotoneOperator.ofFun_def, id_eq]
  have hmax : MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) f) :=
    MonotoneOperator.isMaximalMonotone_subdifferential
      VariationalAnalysis.inGamma0_halfNormSq.isProperPotential
      VariationalAnalysis.inGamma0_halfNormSq.convex_epigraph
      VariationalAnalysis.inGamma0_halfNormSq.lowerSemicontinuous
  have hres : MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) f) 1
      ((0 : H) + (1 : ℝ) • e₀) = (1 / 2 : ℝ) • e₀ := by
    symm
    rw [hmax.eq_resolvent_iff zero_lt_one]
    refine ⟨(1 / 2 : ℝ) • e₀, ?_, ?_⟩
    · rw [hsub, MonotoneOperator.mem_ofFun_iff, id_eq]
    · rw [one_smul, zero_add, ← add_smul]
      norm_num
  have hc : carlierBound (TauCeti.subdifferential (innerₗ H) f) 1 0 e₀ = 1 / 4 := by
    rw [carlierBound_def, hres, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀_norm, mul_one]
    norm_num
  have hdiff_y : ∀ n, DifferentiableAt ℝ (fun z ↦ (f z).toReal) (ySeq n) := by
    intro n
    have hfun : (fun z : H ↦ (f z).toReal) = fun z : H ↦ (2 : ℝ)⁻¹ * ⟪z, z⟫_ℝ := by
      funext z
      rw [VariationalAnalysis.toReal_halfNormSq, real_inner_self_eq_norm_sq]
    rw [hfun]
    exact (differentiableAt_const _).mul
      (((hasFDerivAt_id (ySeq n)).inner ℝ (hasFDerivAt_id (ySeq n))).differentiableAt)
  refine ⟨MonotoneOperator.not_finiteDimensional_lp_two_nat, f, 0, e₀, ySeq,
    VariationalAnalysis.inGamma0_halfNormSq, VariationalAnalysis.halfNormSq_ne_top 0, ?_,
    hdiff_y, ?_, ?_, ?_⟩
  · intro n
    rw [eq_univ_of_forall (s := {z : H | f z ≠ ⊤}) VariationalAnalysis.halfNormSq_ne_top,
      interior_univ]
    exact mem_univ (ySeq n)
  · have hdiv : (fun n : ℕ ↦ Optimization.erealBregmanDiv f 0 (ySeq n)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
      funext n
      have hgrad : gradient (fun z ↦ (f z).toReal) (ySeq n) ∈
          TauCeti.subdifferential (innerₗ H) f (ySeq n) :=
        TauCeti.gradient_toReal_mem_subdifferential
          VariationalAnalysis.inGamma0_halfNormSq.convex_epigraph
          VariationalAnalysis.inGamma0_halfNormSq.ne_bot
          (VariationalAnalysis.halfNormSq_ne_top (ySeq n)) (hdiff_y n)
      rw [hsub, MonotoneOperator.mem_ofFun_iff, id_eq] at hgrad
      rw [Optimization.erealBregmanDiv_eq_inner (hdiff_y n) 0, hgrad,
        VariationalAnalysis.toReal_halfNormSq, VariationalAnalysis.toReal_halfNormSq,
        norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, zero_sub, inner_neg_right,
        real_inner_self_eq_norm_sq, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n), ← pow_mul,
        mul_comm n 2, pow_mul]
      ring
    rw [hdiv]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  · rw [hc]
    norm_num
  · rw [hc, fenchelYoungGap_def]
    dsimp only [f]
    rw [VariationalAnalysis.fenchelConjugate_halfNormSq,
      VariationalAnalysis.halfNormSq_zero, zero_add, inner_zero_left, EReal.coe_zero, sub_zero,
      VariationalAnalysis.halfNormSq_apply, he₀_norm, EReal.coe_lt_coe_iff]
    norm_num

end NonVacuity

end Papers.arxiv_2206_14872
