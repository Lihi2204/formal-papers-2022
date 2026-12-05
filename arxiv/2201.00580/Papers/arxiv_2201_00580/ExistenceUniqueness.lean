module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2201_00580.GradientLipschitz

import PaperLib.Analysis.Convex.ConjugateSmoothness

/-!
# Existence and Uniqueness of Quasi-Solutions

Formalizes Section 4 of `arXiv:2201.00580v1`: the exact gradient monotonicity identity
(Lemma `monlem`), convexity of `\mathcal{J}` and strong/strict convexity of the Tikhonov
functional `\mathcal{J}_\varepsilon`, existence of a quasi-solution on bounded closed convex
sets and on the admissible set `\mathcal{U}_{\mathrm{ad}}` via Tonelli's direct method in Hilbert
space (Zeidler Theorem 25.C), first-order variational optimality characterization, existence and
uniqueness of Tikhonov minimizers for `\varepsilon > 0` without boundedness, and the repaired
strict-convexity uniqueness criterion `\eqref{eq4.7}`.

## Main declarations

* `Papers.arxiv_2201_00580.inner_gradJ_add_sub_eq`,
  `Papers.arxiv_2201_00580.inner_gradJ_sub_eq`,
  `Papers.arxiv_2201_00580.inner_gradJEps_sub_eq`: Lemma `monlem` and its Tikhonov analogue.
* `Papers.arxiv_2201_00580.convexOn_costJ`, `Papers.arxiv_2201_00580.convexOn_costJEps`,
  `Papers.arxiv_2201_00580.strongConvexOn_costJEps`,
  `Papers.arxiv_2201_00580.strictConvexOn_costJEps`: convexity and strong/strict convexity.
* `Papers.arxiv_2201_00580.exists_isMinOn_costJ_of_isBounded`,
  `Papers.arxiv_2201_00580.exists_isMinOn_costJ`: existence of quasi-solutions (Zeidler 25.C).
* `Papers.arxiv_2201_00580.costJMinimizerSet`,
  `Papers.arxiv_2201_00580.isClosed_costJMinimizerSet`,
  `Papers.arxiv_2201_00580.convex_costJMinimizerSet`,
  `Papers.arxiv_2201_00580.nonempty_costJMinimizerSet_of_isBounded`,
  `Papers.arxiv_2201_00580.isBounded_costJMinimizerSet_of_isBounded`: structure of the
  quasi-solution set.
* `Papers.arxiv_2201_00580.isMinOn_costJ_iff_forall_inner_gradJ_nonneg`,
  `Papers.arxiv_2201_00580.isMinOn_costJEps_iff_forall_inner_gradJEps_nonneg`: first-order
  variational inequality characterizations.
* `Papers.arxiv_2201_00580.isNormCoerciveOn_costJEps`,
  `Papers.arxiv_2201_00580.existsUnique_isMinOn_costJEps`,
  `Papers.arxiv_2201_00580.existsUnique_isMinOn_costJEps_admissibleSet`: existence and
  uniqueness for the Tikhonov functional (`\varepsilon > 0`).
* `Papers.arxiv_2201_00580.strictConvexOn_costJ_of_injOn`,
  `Papers.arxiv_2201_00580.subsingleton_isMinOn_costJ_of_injOn`,
  `Papers.arxiv_2201_00580.existsUnique_isMinOn_costJ_of_isBounded_injOn`,
  `Papers.arxiv_2201_00580.existsUnique_isMinOn_costJ_of_subset_admissibleSet`: repaired
  uniqueness criterion `\eqref{eq4.7}`.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec4`, L477–L539):
  Lemma `monlem` (`\eqref{eq4.2}`–`\eqref{eq4.6}`), existence on `\mathcal{U}_{\mathrm{ad}}`
  (L533, Zeidler Theorem 25.C), and uniqueness criterion `\eqref{eq4.7}` (L534–L538).

## Formalization Notes

* In Lemma `monlem` (L482, L528), the paper has typos `\mathcal{F} + \delta \mathcal{F}` for
  `\mathcal{W} + \delta \mathcal{W}` and `(\delta y(T, l))^2 + (\delta y(T, l))^2` for
  `(\delta y(T, 0))^2 + (\delta y(T, l))^2`; the true identity is proved on all of
  `\mathbb{L}^2_T`.
* In `\eqref{eq4.7}` (L536), the uniqueness hypothesis writes
  `\|\delta Y(T, \cdot, \mathcal{W})\|^2_{\mathbb{L}^2} > 0` for `\mathcal{W} \in \mathcal{V}`
  without quantifying the nonzero increment `\delta \mathcal{W} = \mathcal{W}_1 - \mathcal{W}_2`;
  we state the sharp repaired criterion
  `\forall W_1, W_2 \in V, W_1 \ne W_2 \to 0 < \|\Psi_{\mathrm{lin}}(W_1 - W_2)\|^2`
  (equivalently, injectivity of `\Psi` on `V`).
-/

public section

noncomputable section

open Bornology Filter Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti PaperLib.Optimization.FirstOrder

/-! ### 1. Lemma `monlem`: Monotonicity identity for `gradJ` and `gradJEps` -/

/-- **Lemma `monlem` (`\eqref{eq4.2}`–`\eqref{eq4.6}`)**: exact monotonicity identity for
`\mathcal{J}'` on `\mathbb{L}^2_T`:
`⟪\mathcal{J}'(W + \delta W) - \mathcal{J}'(W), \delta W⟫_{\mathbb{L}^2_T} =
\|\delta Y(T, \cdot, \delta W)\|^2_{\mathbb{L}^2}`. -/
theorem inner_gradJ_add_sub_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W δW : L2TSpace T l) :
    ⟪gradJ hT hl Y₀ YTd (W + δW) - gradJ hT hl Y₀ YTd W, δW⟫_ℝ = ‖psiLin hT hl δW‖ ^ 2 := by
  have h1 := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd W δW
  have h2 := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd (W + δW) (-δW)
  rw [add_neg_cancel_right, inner_neg_right, map_neg, norm_neg] at h2
  rw [inner_sub_left, gradJ_eq_adjointControl, gradJ_eq_adjointControl]
  linarith

/-- Difference form of Lemma `monlem`:
`⟪\mathcal{J}'(W_1) - \mathcal{J}'(W_2), W_1 - W_2⟫_{\mathbb{L}^2_T} =
\|\Psi_{\mathrm{lin}}(W_1 - W_2)\|^2_{\mathbb{L}^2}`. -/
theorem inner_gradJ_sub_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₁ W₂ : L2TSpace T l) :
    ⟪gradJ hT hl Y₀ YTd W₁ - gradJ hT hl Y₀ YTd W₂, W₁ - W₂⟫_ℝ =
      ‖psiLin hT hl (W₁ - W₂)‖ ^ 2 := by
  simpa only [add_sub_cancel] using inner_gradJ_add_sub_eq hT hl Y₀ YTd W₂ (W₁ - W₂)

/-- Monotonicity identity for the Tikhonov gradient `\mathcal{J}_\varepsilon'`:
`⟪\mathcal{J}_\varepsilon'(W_1) - \mathcal{J}_\varepsilon'(W_2), W_1 - W_2⟫_{\mathbb{L}^2_T} =
\|\Psi_{\mathrm{lin}}(W_1 - W_2)\|^2_{\mathbb{L}^2} + \varepsilon \|W_1 - W_2\|^2`. -/
theorem inner_gradJEps_sub_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (ε : ℝ) (W₁ W₂ : L2TSpace T l) :
    ⟪gradJEps hT hl Y₀ YTd ε W₁ - gradJEps hT hl Y₀ YTd ε W₂, W₁ - W₂⟫_ℝ =
      ‖psiLin hT hl (W₁ - W₂)‖ ^ 2 + ε * ‖W₁ - W₂‖ ^ 2 := by
  have hdiff : gradJEps hT hl Y₀ YTd ε W₁ - gradJEps hT hl Y₀ YTd ε W₂ =
      (gradJ hT hl Y₀ YTd W₁ - gradJ hT hl Y₀ YTd W₂) + ε • (W₁ - W₂) := by
    simp only [gradJEps_def, smul_sub]
    abel
  rw [hdiff, inner_add_left, inner_gradJ_sub_eq, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-! ### 2. Convexity, strong convexity, and strict convexity -/

/-- Global convexity of the output-least-squares functional `\mathcal{J}` on `\mathbb{L}^2_T`,
deduced from Lemma `monlem` via gradient monotonicity. -/
theorem convexOn_costJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) :
    ConvexOn ℝ Set.univ (costJ T hl Y₀ YTd) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun W _ ↦ hasGradientAt_costJ hT hl Y₀ YTd W)]
  intro W₁ _ W₂ _
  rw [inner_gradJ_sub_eq]
  positivity

/-- Global convexity of the Tikhonov functional `\mathcal{J}_\varepsilon` for `0 ≤ ε`. -/
theorem convexOn_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (costJEps T hl Y₀ YTd ε) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun W _ ↦ hasGradientAt_costJEps hT hl Y₀ YTd ε W)]
  intro W₁ _ W₂ _
  rw [inner_gradJEps_sub_eq]
  positivity

/-- Global `ε`-strong convexity of the Tikhonov functional `\mathcal{J}_\varepsilon` on
`\mathbb{L}^2_T`. -/
theorem strongConvexOn_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (ε : ℝ) :
    StrongConvexOn Set.univ ε (costJEps T hl Y₀ YTd ε) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun W _ ↦ hasGradientAt_costJEps hT hl Y₀ YTd ε W)]
  intro W₁ _ W₂ _
  rw [inner_gradJEps_sub_eq]
  linarith [sq_nonneg ‖psiLin hT hl (W₂ - W₁)‖]

/-- Global strict convexity of the Tikhonov functional `\mathcal{J}_\varepsilon` for `0 < ε`. -/
theorem strictConvexOn_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (costJEps T hl Y₀ YTd ε) :=
  (strongConvexOn_costJEps hT hl Y₀ YTd ε).strictConvexOn hε

/-! ### 3. Existence of quasi-solutions (Zeidler Theorem 25.C) and minimizer-set structure -/

/-- **Existence of a quasi-solution** on any nonempty closed convex bounded subset
`V ⊆ \mathbb{L}^2_T`, proved via Tonelli's direct method in Hilbert space (Zeidler Theorem 25.C). -/
theorem exists_isMinOn_costJ_of_isBounded {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hV_bdd : IsBounded V) :
    ∃ Wstar ∈ V, IsMinOn (costJ T hl Y₀ YTd) V Wstar := by
  have hE := TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := L2TSpace T l)
  have hV_wclosed : IsWeakSeqClosed V := hV_closed.isWeakSeqClosed_of_convex hV_conv
  have hconv_V : ConvexOn ℝ V (costJ T hl Y₀ YTd) :=
    (convexOn_costJ hT hl Y₀ YTd).subset (subset_univ V) hV_conv
  have hlsc_V : LowerSemicontinuousOn (costJ T hl Y₀ YTd) V :=
    (continuous_costJ hT hl Y₀ YTd).lowerSemicontinuous.lowerSemicontinuousOn V
  have hwlsc : IsWeakSeqLowerSemicontinuousOn (fun W ↦ (costJ T hl Y₀ YTd W : EReal)) V :=
    hconv_V.isWeakSeqLowerSemicontinuousOn_coe hV_closed hlsc_V
  obtain ⟨Wstar, hWstar, hmin_ereal, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hE hV_ne hV_wclosed hwlsc
      (Or.inl hV_bdd)
  exact ⟨Wstar, hWstar, isMinOn_iff.mpr fun W hW ↦
    EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin_ereal W hW)⟩

/-- **Existence of a quasi-solution on `\mathcal{U}_{\mathrm{ad}}`** (Section 4, L533):
the output-least-squares problem `\eqref{neq2.5}`–`\eqref{neq2.6}` attains its minimum on
`admissibleSet T l Fmin Fmax Gmin Gmax` whenever `0 ≤ T`, `0 < l`, `Fmin ≤ Fmax`, and
`Gmin ≤ Gmax`. -/
theorem exists_isMinOn_costJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {Fmin Fmax Gmin Gmax : ℝ} (hF : Fmin ≤ Fmax) (hG : Gmin ≤ Gmax) :
    ∃ Wstar ∈ admissibleSet T l Fmin Fmax Gmin Gmax,
      IsMinOn (costJ T hl Y₀ YTd) (admissibleSet T l Fmin Fmax Gmin Gmax) Wstar :=
  exists_isMinOn_costJ_of_isBounded hT hl Y₀ YTd
    (nonempty_admissibleSet hF hG)
    (isClosed_admissibleSet T l Fmin Fmax Gmin Gmax)
    (convex_admissibleSet T l Fmin Fmax Gmin Gmax)
    (isBounded_admissibleSet hT hl.le)

/-- Set of constrained quasi-solutions (minimizers of `\mathcal{J}`) on a subset
`V ⊆ \mathbb{L}^2_T`. -/
def costJMinimizerSet (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) : Set (L2TSpace T l) :=
  {Wstar ∈ V | IsMinOn (costJ T hl Y₀ YTd) V Wstar}

theorem costJMinimizerSet_def (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) :
    costJMinimizerSet T hl Y₀ YTd V = {Wstar ∈ V | IsMinOn (costJ T hl Y₀ YTd) V Wstar} := by
  rw [costJMinimizerSet]

@[simp]
theorem mem_costJMinimizerSet_iff {T : ℝ} {l : ℝ} {hl : 0 < l} {Y₀ : HEn hl} {YTd : L2Space l}
    {V : Set (L2TSpace T l)} {Wstar : L2TSpace T l} :
    Wstar ∈ costJMinimizerSet T hl Y₀ YTd V ↔
      Wstar ∈ V ∧ IsMinOn (costJ T hl Y₀ YTd) V Wstar := by
  rw [costJMinimizerSet_def]
  rfl

theorem costJMinimizerSet_subset (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) :
    costJMinimizerSet T hl Y₀ YTd V ⊆ V :=
  fun _ hW ↦ (mem_costJMinimizerSet_iff.mp hW).1

/-- The minimizer set of `\mathcal{J}` on any closed set `V ⊆ \mathbb{L}^2_T` is closed. -/
theorem isClosed_costJMinimizerSet {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_closed : IsClosed V) :
    IsClosed (costJMinimizerSet T hl Y₀ YTd V) := by
  have heq : costJMinimizerSet T hl Y₀ YTd V =
      {W ∈ V | IsMinOn (fun W ↦ (costJ T hl Y₀ YTd W : EReal)) V W} := by
    ext W
    simp only [mem_costJMinimizerSet_iff, mem_ofPred_eq, isMinOn_iff, EReal.coe_le_coe_iff]
  rw [heq]
  have hlsc : LowerSemicontinuousOn (fun W ↦ (costJ T hl Y₀ YTd W : EReal)) V :=
    (continuous_coe_real_ereal.comp
      (continuous_costJ hT hl Y₀ YTd)).lowerSemicontinuous.lowerSemicontinuousOn V
  exact TauCeti.isClosed_setOf_isMinOn hV_closed hlsc

/-- The minimizer set of `\mathcal{J}` on any convex set `V ⊆ \mathbb{L}^2_T` is convex. -/
theorem convex_costJMinimizerSet {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_conv : Convex ℝ V) :
    Convex ℝ (costJMinimizerSet T hl Y₀ YTd V) := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [mem_costJMinimizerSet_iff] at hW₁ hW₂ ⊢
  refine ⟨hV_conv hW₁.1 hW₂.1 ha hb hab, isMinOn_iff.mpr fun W hW ↦ ?_⟩
  have hconv := (convexOn_costJ hT hl Y₀ YTd).2 (mem_univ W₁) (mem_univ W₂) ha hb hab
  have h1 : costJ T hl Y₀ YTd W₁ ≤ costJ T hl Y₀ YTd W := hW₁.2 hW
  have h2 : costJ T hl Y₀ YTd W₂ ≤ costJ T hl Y₀ YTd W := hW₂.2 hW
  simp only [smul_eq_mul] at hconv
  calc costJ T hl Y₀ YTd (a • W₁ + b • W₂)
      ≤ a * costJ T hl Y₀ YTd W₁ + b * costJ T hl Y₀ YTd W₂ := hconv
    _ ≤ a * costJ T hl Y₀ YTd W + b * costJ T hl Y₀ YTd W :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = costJ T hl Y₀ YTd W := by rw [← add_mul, hab, one_mul]

/-- The minimizer set of `\mathcal{J}` on any nonempty closed convex bounded set `V` is
nonempty. -/
theorem nonempty_costJMinimizerSet_of_isBounded {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hV_bdd : IsBounded V) :
    (costJMinimizerSet T hl Y₀ YTd V).Nonempty := by
  obtain ⟨Wstar, hWstar, hmin⟩ :=
    exists_isMinOn_costJ_of_isBounded hT hl Y₀ YTd hV_ne hV_closed hV_conv hV_bdd
  exact ⟨Wstar, mem_costJMinimizerSet_iff.mpr ⟨hWstar, hmin⟩⟩

/-- The minimizer set of `\mathcal{J}` on any bounded set `V` is bounded. -/
theorem isBounded_costJMinimizerSet_of_isBounded (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_bdd : IsBounded V) :
    IsBounded (costJMinimizerSet T hl Y₀ YTd V) :=
  hV_bdd.subset (costJMinimizerSet_subset T hl Y₀ YTd V)

/-- **First-order variational optimality characterization** for `\mathcal{J}` on a convex set
`V ⊆ \mathbb{L}^2_T`: `Wstar ∈ V` minimizes `\mathcal{J}` on `V` if and only if
`⟪\mathcal{J}'(Wstar), W - Wstar⟫_{\mathbb{L}^2_T} ≥ 0` for all `W ∈ V`. -/
theorem isMinOn_costJ_iff_forall_inner_gradJ_nonneg {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_conv : Convex ℝ V)
    {Wstar : L2TSpace T l} (hWstar : Wstar ∈ V) :
    IsMinOn (costJ T hl Y₀ YTd) V Wstar ↔
      ∀ W ∈ V, 0 ≤ ⟪gradJ hT hl Y₀ YTd Wstar, W - Wstar⟫_ℝ :=
  TauCeti.isMinOn_iff_forall_inner_grad_nonneg hV_conv (convexOn_costJ hT hl Y₀ YTd) hWstar
    (hasFDerivAt_costJ hT hl Y₀ YTd Wstar)

/-- **First-order variational optimality characterization** for the Tikhonov functional
`\mathcal{J}_\varepsilon` (`0 ≤ ε`) on a convex set `V ⊆ \mathbb{L}^2_T`. -/
theorem isMinOn_costJEps_iff_forall_inner_gradJEps_nonneg {T : ℝ} (hT : 0 ≤ T) {l : ℝ}
    (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) {ε : ℝ} (hε : 0 ≤ ε)
    {V : Set (L2TSpace T l)} (hV_conv : Convex ℝ V)
    {Wstar : L2TSpace T l} (hWstar : Wstar ∈ V) :
    IsMinOn (costJEps T hl Y₀ YTd ε) V Wstar ↔
      ∀ W ∈ V, 0 ≤ ⟪gradJEps hT hl Y₀ YTd ε Wstar, W - Wstar⟫_ℝ :=
  TauCeti.isMinOn_iff_forall_inner_grad_nonneg hV_conv (convexOn_costJEps hT hl Y₀ YTd hε) hWstar
    (hasFDerivAt_costJEps hT hl Y₀ YTd ε Wstar)

/-! ### 4. Existence and uniqueness for the Tikhonov functional `costJEps` (`0 < ε`) -/

/-- For `0 < ε`, the Tikhonov functional `\mathcal{J}_\varepsilon` is norm-coercive on any
subset `V ⊆ \mathbb{L}^2_T`. -/
theorem isNormCoerciveOn_costJEps (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    {ε : ℝ} (hε : 0 < ε) (V : Set (L2TSpace T l)) :
    IsNormCoerciveOn (fun W ↦ (costJEps T hl Y₀ YTd ε W : EReal)) V := by
  refine isNormCoerciveOn_of_rpow_norm_le (α := ε / 2) (β := 0) (p := 2) (half_pos hε)
    (by norm_num) fun W _ ↦ ?_
  rw [EReal.coe_le_coe_iff, sub_zero, Real.rpow_two, costJEps_def]
  linarith [costJ_nonneg T hl Y₀ YTd W]

/-- **Existence and uniqueness for the Tikhonov functional `\mathcal{J}_\varepsilon`** (`0 < ε`)
on ANY nonempty closed convex subset `V ⊆ \mathbb{L}^2_T` (no boundedness hypothesis needed). -/
theorem existsUnique_isMinOn_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {ε : ℝ} (hε : 0 < ε) {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) :
    ∃! Wstar : L2TSpace T l, Wstar ∈ V ∧ IsMinOn (costJEps T hl Y₀ YTd ε) V Wstar := by
  have hstrict_V : StrictConvexOn ℝ V (costJEps T hl Y₀ YTd ε) :=
    ⟨hV_conv, fun W₁ _ W₂ _ hne a b ha hb hab ↦
      (strictConvexOn_costJEps hT hl Y₀ YTd hε).2 (mem_univ W₁) (mem_univ W₂) hne ha hb hab⟩
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := L2TSpace T l))
    hV_ne hV_closed hstrict_V
    ((continuous_costJEps hT hl Y₀ YTd ε).lowerSemicontinuous.lowerSemicontinuousOn V)
    (Or.inr (isNormCoerciveOn_costJEps T hl Y₀ YTd hε V))

/-- Existence and uniqueness of the Tikhonov minimizer (`0 < ε`) on the admissible set
`\mathcal{U}_{\mathrm{ad}}`. -/
theorem existsUnique_isMinOn_costJEps_admissibleSet {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {ε : ℝ} (hε : 0 < ε)
    {Fmin Fmax Gmin Gmax : ℝ} (hF : Fmin ≤ Fmax) (hG : Gmin ≤ Gmax) :
    ∃! Wstar : L2TSpace T l, Wstar ∈ admissibleSet T l Fmin Fmax Gmin Gmax ∧
      IsMinOn (costJEps T hl Y₀ YTd ε) (admissibleSet T l Fmin Fmax Gmin Gmax) Wstar :=
  existsUnique_isMinOn_costJEps hT hl Y₀ YTd hε
    (nonempty_admissibleSet hF hG)
    (isClosed_admissibleSet T l Fmin Fmax Gmin Gmax)
    (convex_admissibleSet T l Fmin Fmax Gmin Gmax)

/-- Constrained quadratic growth around any Tikhonov minimizer `Wstar ∈ V`:
`(\varepsilon / 2) \|W - Wstar\|^2 \le \mathcal{J}_\varepsilon(W) -
\mathcal{J}_\varepsilon(Wstar)` for all `W ∈ V`. -/
theorem half_mul_norm_sub_sq_le_costJEps_sub {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    {V : Set (L2TSpace T l)} (hV_conv : Convex ℝ V) {Wstar : L2TSpace T l}
    (hWstar : Wstar ∈ V) (hmin : IsMinOn (costJEps T hl Y₀ YTd ε) V Wstar)
    {W : L2TSpace T l} (hW : W ∈ V) :
    ε / 2 * ‖W - Wstar‖ ^ 2 ≤ costJEps T hl Y₀ YTd ε W - costJEps T hl Y₀ YTd ε Wstar := by
  have hsc_V : StrongConvexOn V ε (costJEps T hl Y₀ YTd ε) :=
    ⟨hV_conv, fun W₁ _ W₂ _ a b ha hb hab ↦
      (strongConvexOn_costJEps hT hl Y₀ YTd ε).2 (mem_univ W₁) (mem_univ W₂) ha hb hab⟩
  exact hsc_V.half_mul_norm_sub_sq_le_of_isMinOn hWstar hmin hW

/-! ### 5. Repaired uniqueness criterion `\eqref{eq4.7}` (Section 4, L534–L538) -/

/-- The repaired positivity criterion `\eqref{eq4.7}` on `V` is equivalent to injectivity of
the affine input-output map `\Psi` on `V`. -/
theorem forall_norm_psiLin_sub_sq_pos_iff_injOn {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (V : Set (L2TSpace T l)) :
    (∀ W₁ ∈ V, ∀ W₂ ∈ V, W₁ ≠ W₂ → 0 < ‖psiLin hT hl (W₁ - W₂)‖ ^ 2) ↔
      Set.InjOn (psiFull T hl Y₀) V := by
  constructor
  · intro hpos W₁ hW₁ W₂ hW₂ heq
    by_contra hne
    have hzero : psiLin hT hl (W₁ - W₂) = 0 := by
      rw [← psiFull_sub_eq_psiLin hT hl Y₀ W₁ W₂, heq, sub_self]
    have hlt := hpos W₁ hW₁ W₂ hW₂ hne
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro hinj W₁ hW₁ W₂ hW₂ hne
    refine sq_pos_of_pos (norm_pos_iff.mpr fun hzero ↦ hne (hinj hW₁ hW₂ ?_))
    rw [← sub_eq_zero, psiFull_sub_eq_psiLin hT hl Y₀ W₁ W₂]
    exact hzero

/-- **Strict convexity of `\mathcal{J}` under repaired `\eqref{eq4.7}`**: if `V ⊆ \mathbb{L}^2_T`
is convex and `0 < ‖\Psi_{\mathrm{lin}}(W_1 - W_2)‖^2` for all distinct `W_1, W_2 ∈ V`, then
`\mathcal{J}` is strictly convex on `V`. -/
theorem strictConvexOn_costJ_of_injOn {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_conv : Convex ℝ V)
    (hinj : ∀ W₁ ∈ V, ∀ W₂ ∈ V, W₁ ≠ W₂ → 0 < ‖psiLin hT hl (W₁ - W₂)‖ ^ 2) :
    StrictConvexOn ℝ V (costJ T hl Y₀ YTd) := by
  rw [strictConvexOn_iff_inner_sub_pos_of_hasGradientAt hV_conv
    (fun W _ ↦ hasGradientAt_costJ hT hl Y₀ YTd W)]
  intro W₁ hW₁ W₂ hW₂ hne
  rw [inner_gradJ_sub_eq]
  exact hinj W₂ hW₂ W₁ hW₁ hne.symm

/-- **Uniqueness of quasi-solutions under repaired `\eqref{eq4.7}`**: on a convex set `V`
satisfying the repaired strict-monotonicity condition, `\mathcal{J}` has at most one minimizer
on `V`. -/
theorem subsingleton_isMinOn_costJ_of_injOn {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_conv : Convex ℝ V)
    (hinj : ∀ W₁ ∈ V, ∀ W₂ ∈ V, W₁ ≠ W₂ → 0 < ‖psiLin hT hl (W₁ - W₂)‖ ^ 2) :
    (costJMinimizerSet T hl Y₀ YTd V).Subsingleton := by
  intro W₁ hW₁ W₂ hW₂
  rw [mem_costJMinimizerSet_iff] at hW₁ hW₂
  exact (strictConvexOn_costJ_of_injOn hT hl Y₀ YTd hV_conv hinj).eq_of_isMinOn
    hW₁.2 hW₂.2 hW₁.1 hW₂.1

/-- **Existence and uniqueness of a quasi-solution** on any nonempty closed convex bounded subset
`V ⊆ \mathbb{L}^2_T` satisfying the repaired criterion `\eqref{eq4.7}`. -/
theorem existsUnique_isMinOn_costJ_of_isBounded_injOn {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hV_bdd : IsBounded V)
    (hinj : ∀ W₁ ∈ V, ∀ W₂ ∈ V, W₁ ≠ W₂ → 0 < ‖psiLin hT hl (W₁ - W₂)‖ ^ 2) :
    ∃! Wstar : L2TSpace T l, Wstar ∈ V ∧ IsMinOn (costJ T hl Y₀ YTd) V Wstar :=
  TauCeti.existsUnique_isMinOn_of_strictConvexOn
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := L2TSpace T l))
    hV_ne hV_closed
    (strictConvexOn_costJ_of_injOn hT hl Y₀ YTd hV_conv hinj)
    ((continuous_costJ hT hl Y₀ YTd).lowerSemicontinuous.lowerSemicontinuousOn V)
    (Or.inl hV_bdd)

/-- **Corollary on closed convex `V ⊆ \mathcal{U}_{\mathrm{ad}}`** (Section 4, L534–L538):
if `V ⊆ admissibleSet T l Fmin Fmax Gmin Gmax` is nonempty, closed, and convex and satisfies the
repaired uniqueness criterion `\eqref{eq4.7}`, then `\mathcal{J}` admits a unique quasi-solution
in `V`. -/
theorem existsUnique_isMinOn_costJ_of_subset_admissibleSet {T : ℝ} (hT : 0 ≤ T) {l : ℝ}
    (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) {Fmin Fmax Gmin Gmax : ℝ}
    {V : Set (L2TSpace T l)} (hV_sub : V ⊆ admissibleSet T l Fmin Fmax Gmin Gmax)
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hinj : ∀ W₁ ∈ V, ∀ W₂ ∈ V, W₁ ≠ W₂ → 0 < ‖psiLin hT hl (W₁ - W₂)‖ ^ 2) :
    ∃! Wstar : L2TSpace T l, Wstar ∈ V ∧ IsMinOn (costJ T hl Y₀ YTd) V Wstar :=
  existsUnique_isMinOn_costJ_of_isBounded_injOn hT hl Y₀ YTd hV_ne hV_closed hV_conv
    ((isBounded_admissibleSet hT hl.le).subset hV_sub) hinj

end Papers.arxiv_2201_00580

end
