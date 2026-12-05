module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Simons,
   "Touching multifunctions on a Hilbert space", arXiv:2203.00106 (2022-02-28),
   https://arxiv.org/abs/2203.00106. Original paper copyright (c) 2022 Stephen Simons,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00106.Nonlinear

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Hilbert Subspaces and Fixed-Point / Subdifferential Equivalences

Formalization of Section 3 (`\label{YX}`) of Stephen Simons,
*Touching multifunctions on a Hilbert space* (`arXiv:2203.00106`, `2022-02-28`,
`main.tex`), establishing the Hilbert-subspace fixed-point and
subdifferential-minimizer equivalences for bounded linear operators $S : X \to_L Y$ whose shifted
extension $S + \mathrm{Id}_X$ is an isometry, together with the isometry equivalence remark and a
non-degenerate intended-domain witness on $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2203_00106.subdifferential_fenchelConjugate_comp_unique_fixedPt_and_equiv`
- `Papers.arxiv_2203_00106.subdifferential_fenchelConjugate_comp_unique_fixedPt_and_min`
- `Papers.arxiv_2203_00106.isometry_add_id_iff_inner_add_half_norm_sq_eq_zero`
- `Papers.arxiv_2203_00106.exists_witness_hilbertSubspaces`

## Source correspondence

Anchored to `main.tex`, Section 3 (`\label{YX}`):
- Theorem 13 (`\label{BWTh4.10}`, including `\label{qlr}`, `(a)`, and `(b)`):
  `Papers.arxiv_2203_00106.subdifferential_fenchelConjugate_comp_unique_fixedPt_and_min`
  (and `subdifferential_fenchelConjugate_comp_unique_fixedPt_and_equiv` for the
  fixed point, `\label{qlr}`, and `(a)` without assuming $f \in \Gamma_0(X)$).
- Remark (`lines 395–397`):
  `Papers.arxiv_2203_00106.isometry_add_id_iff_inner_add_half_norm_sq_eq_zero`
  (extended to any submodule of a real inner product space).
- Non-degenerate intended-domain witness: `Papers.arxiv_2203_00106.exists_witness_hilbertSubspaces`.
-/

@[expose] public section

open Set MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00106

section HilbertSubspaces

private lemma eReal_add_eq_coe_neg_iff {a b : EReal} (hb_nb : b ≠ ⊥) (hb_nt : b ≠ ⊤) (r : ℝ) :
    b + a = ((-r : ℝ) : EReal) ↔ a + (r : EReal) + b = 0 := by
  induction a with
  | bot =>
    rw [EReal.add_bot, EReal.bot_add, EReal.bot_add]
    exact iff_of_false (EReal.bot_ne_coe _) EReal.bot_ne_zero
  | top =>
    rw [EReal.add_top_of_ne_bot hb_nb, EReal.top_add_coe, EReal.top_add_of_ne_bot hb_nb]
    exact iff_of_false (EReal.top_ne_coe _) EReal.top_ne_zero
  | coe s =>
    rw [← EReal.coe_toReal hb_nt hb_nb, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    constructor <;> intro h <;> linarith

/-- Subspace fixed-point theorem and sublevel-set equivalence without requiring $f \in \Gamma_0(X)$:
if $Y$ is a closed subspace of a real Hilbert space $X$, $S : X \to_L Y$ has bijective restriction
$S|_Y$ and satisfies $\langle x, S x \rangle + \frac{1}{2}\|S x\|^2 = 0$ for all $x \in X$, and
$f : X \to \overline{\mathbb{R}}$ satisfies $f^*|_Y \in \Gamma_0(Y)$, then
$\partial(f^*|_Y) \circ S|_Y$ admits a unique fixed point $e \in Y$,
$(S x : X) \in \partial f(x) \implies S x = S e$ for all $x \in X$, and for every $x \in X$ with
$f(x) \in \mathbb{R}$ and $f(x) \le (f^*|_Y)^*(e)$,
$(S x : X) \in \partial f(x) \iff f^*(S x) + \frac{1}{2}\|S x\|^2 + f(x) = 0 \iff S x = S e$. -/
theorem subdifferential_fenchelConjugate_comp_unique_fixedPt_and_equiv {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
    {S : X →L[ℝ] Y} (hS_bij : Function.Bijective (S.comp Y.subtypeL))
    (hS_eq : ∀ x : X, ⟪x, (S x : X)⟫_ℝ + (1 / 2 : ℝ) * ‖S x‖ ^ 2 = 0)
    {f : X → EReal}
    (hfY : VariationalAnalysis.InGamma0
      (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X))) :
    ∃ e : Y,
      (e ∈ TauCeti.subdifferential (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) (S (e : X)) ∧
        ∀ e' : Y,
          e' ∈ TauCeti.subdifferential (innerₗ Y)
            (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) (S (e' : X)) →
            e' = e) ∧
      (∀ x : X, (S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x → S x = S (e : X)) ∧
      (∀ x : X, f x ≠ ⊥ → f x ≠ ⊤ →
        f x ≤ TauCeti.fenchelConjugate (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) e →
        (((S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x ↔
            TauCeti.fenchelConjugate (innerₗ X) f (S x : X) +
              (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0) ∧
          (TauCeti.fenchelConjugate (innerₗ X) f (S x : X) +
              (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0 ↔
            S x = S (e : X)))) := by
  have : CompleteSpace Y := hY.completeSpace_coe
  let fStar : X → EReal := TauCeti.fenchelConjugate (innerₗ X) f
  let fStarY : Y → EReal := fun y ↦ fStar (y : X)
  let fStarYStar : Y → EReal := TauCeti.fenchelConjugate (innerₗ Y) fStarY
  have hM : IsMaximalMonotone (TauCeti.subdifferential (innerₗ Y) fStarY) :=
    isMaximalMonotone_subdifferential_of_inGamma0 hfY
  have hSY_le : ∀ y : Y, ⟪y, (S.comp Y.subtypeL) y⟫_ℝ + (1 / 2 : ℝ) * ‖(S.comp Y.subtypeL) y‖ ^ 2 ≤
      0 := fun y ↦ by
    change ⟪y, S (y : X)⟫_ℝ + (1 / 2 : ℝ) * ‖S (y : X)‖ ^ 2 ≤ 0
    rw [Submodule.coe_inner]
    exact (hS_eq (y : X)).le
  obtain ⟨e, he_mem, he_uniq⟩ :=
    existsUnique_fixedPt_comp_of_isMaximalMonotone hS_bij (by norm_num) hSY_le hM
  have hfSe_nt : fStar (S (e : X) : X) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) he_mem
  have hfYSe_nb : fStarYStar e ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hfSe_nt e
  have hfYSe_nt : fStarYStar e ≠ ⊤ :=
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ Y) he_mem
  have he_fy : (fStar (S (e : X) : X)).toReal + (fStarYStar e).toReal =
      ⟪(e : X), (S (e : X) : X)⟫_ℝ := by
    have h1 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
      (innerₗ Y) he_mem
    rw [innerₗ_apply_apply, Submodule.coe_inner, real_inner_comm] at h1
    exact h1
  have hqlr : ∀ x : X, (S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x → S x = S (e : X) := by
    intro x hx_sub
    have hfx_nt : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx_sub
    have hfSx_nt : fStar (S x : X) ≠ ⊤ :=
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ X) hx_sub
    have hx_fy : (f x).toReal + (fStar (S x : X)).toReal = ⟪x, (S x : X)⟫_ℝ := by
      have h1 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
        (innerₗ X) hx_sub
      rwa [innerₗ_apply_apply] at h1
    have hfy1 : ⟪x, (S (e : X) : X)⟫_ℝ ≤ (f x).toReal + (fStar (S (e : X) : X)).toReal := by
      have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ X) hfx_nt hfSe_nt
      rwa [innerₗ_apply_apply] at h1
    have hfy2 : ⟪(e : X), (S x : X)⟫_ℝ ≤ (fStar (S x : X)).toReal + (fStarYStar e).toReal := by
      have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Y)
        (f := fStarY) (x := S x) (y := e) hfSx_nt hfYSe_nt
      rwa [innerₗ_apply_apply, Submodule.coe_inner, real_inner_comm] at h1
    have hdiff_nonneg : 0 ≤ ⟪x - (e : X), (S x : X) - (S (e : X) : X)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      linarith
    have hS_sub : (S x : X) - (S (e : X) : X) = (S (x - (e : X)) : X) := by
      rw [map_sub, Submodule.coe_sub]
    have hS_diff_eq := hS_eq (x - (e : X))
    rw [← hS_sub] at hS_diff_eq
    have hnorm_le : ‖S x - S (e : X)‖ ^ 2 ≤ 0 := by
      have hnorm_eq : ‖S (x - (e : X))‖ = ‖S x - S (e : X)‖ := by rw [map_sub]
      rw [hnorm_eq] at hS_diff_eq
      linarith
    have hnorm_zero : ‖S x - S (e : X)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  refine ⟨e, ⟨he_mem, he_uniq⟩, hqlr, fun x hx_nb hx_nt hx_le ↦ ?_⟩
  have h12 :
      (S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x ↔
        fStar (S x : X) + (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0 := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply]
    have hinner : ⟪x, (S x : X)⟫_ℝ = -((1 / 2 : ℝ) * ‖S x‖ ^ 2) := by
      linarith [hS_eq x]
    rw [hinner]
    exact eReal_add_eq_coe_neg_iff hx_nb hx_nt ((1 / 2 : ℝ) * ‖S x‖ ^ 2)
  have h31 : S x = S (e : X) → (S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x := by
    intro hSe
    have hnorm_eq : ‖S x‖ = ‖S (e : X)‖ := by rw [hSe]
    have hfSx_eq : fStar (S x : X) = fStar (S (e : X) : X) := by rw [hSe]
    have hfSx_nt : fStar (S x : X) ≠ ⊤ := hfSx_eq ▸ hfSe_nt
    have hx_le_real : (f x).toReal ≤ (fStarYStar e).toReal :=
      EReal.toReal_le_toReal hx_le hx_nb hfYSe_nt
    have hfy_le : ⟪x, (S x : X)⟫_ℝ ≤ (f x).toReal + (fStar (S x : X)).toReal := by
      have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ X) hx_nt hfSx_nt
      rwa [innerₗ_apply_apply] at h1
    have hinner_ge : (f x).toReal + (fStar (S x : X)).toReal ≤ ⟪x, (S x : X)⟫_ℝ := by
      have h1 : ⟪x, (S x : X)⟫_ℝ = -((1 / 2 : ℝ) * ‖S x‖ ^ 2) := by linarith [hS_eq x]
      have h2 : ⟪(e : X), (S (e : X) : X)⟫_ℝ = -((1 / 2 : ℝ) * ‖S (e : X)‖ ^ 2) := by
        linarith [hS_eq (e : X)]
      rw [h1, hnorm_eq, ← h2, ← he_fy, ← hfSx_eq]
      linarith
    have hreal_eq : (f x).toReal + (fStar (S x : X)).toReal = ⟪x, (S x : X)⟫_ℝ :=
      le_antisymm hinner_ge hfy_le
    have hfSx_nb : fStar (S x : X) ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx_nt _
    dsimp only [fStar] at hfSx_nt hfSx_nb hreal_eq
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
      ← EReal.coe_toReal hx_nt hx_nb, ← EReal.coe_toReal hfSx_nt hfSx_nb, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    exact hreal_eq
  exact ⟨h12, h12.symm.trans ⟨hqlr x, h31⟩⟩

/-- **Subspace fixed-point and minimizer equivalences**: let $Y$ be a closed subspace of a real
Hilbert space $X$, let $S : X \to_L Y$ have bijective restriction $S|_Y$ and satisfy
$\langle x, S x \rangle + \frac{1}{2}\|S x\|^2 = 0$ for all $x \in X$, and let $f \in \Gamma_0(X)$
and $f^*|_Y \in \Gamma_0(Y)$. Then:
1. $\partial(f^*|_Y) \circ S|_Y$ has a unique fixed point $e \in Y$, and
   $(S x : X) \in \partial f(x) \implies S x = S e$ for all $x \in X$.
2. If $x \in X$, $f(x) \in \mathbb{R}$, and $f(x) \le (f^*|_Y)^*(e)$, then
   $(S x : X) \in \partial f(x) \iff f^*(S x) + \frac{1}{2}\|S x\|^2 + f(x) = 0 \iff S x = S e$.
3. If $x \in X$ attains $\min_X f$, then the three conditions in (2) are equivalent. -/
theorem subdifferential_fenchelConjugate_comp_unique_fixedPt_and_min {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
    {S : X →L[ℝ] Y} (hS_bij : Function.Bijective (S.comp Y.subtypeL))
    (hS_eq : ∀ x : X, ⟪x, (S x : X)⟫_ℝ + (1 / 2 : ℝ) * ‖S x‖ ^ 2 = 0)
    {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hfY : VariationalAnalysis.InGamma0
      (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X))) :
    ∃ e : Y,
      (e ∈ TauCeti.subdifferential (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) (S (e : X)) ∧
        ∀ e' : Y,
          e' ∈ TauCeti.subdifferential (innerₗ Y)
            (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) (S (e' : X)) →
            e' = e) ∧
      (∀ x : X, (S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x → S x = S (e : X)) ∧
      (∀ x : X, f x ≠ ⊥ → f x ≠ ⊤ →
        f x ≤ TauCeti.fenchelConjugate (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) e →
        (((S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x ↔
            TauCeti.fenchelConjugate (innerₗ X) f (S x : X) +
              (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0) ∧
          (TauCeti.fenchelConjugate (innerₗ X) f (S x : X) +
              (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0 ↔
            S x = S (e : X)))) ∧
      (∀ x : X, IsMinOn f Set.univ x →
        (((S x : X) ∈ TauCeti.subdifferential (innerₗ X) f x ↔
            TauCeti.fenchelConjugate (innerₗ X) f (S x : X) +
              (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0) ∧
          (TauCeti.fenchelConjugate (innerₗ X) f (S x : X) +
              (((1 / 2 : ℝ) * ‖S x‖ ^ 2 : ℝ) : EReal) + f x = 0 ↔
            S x = S (e : X)))) := by
  obtain ⟨e, he_uniq, hqlr, hpartA⟩ :=
    subdifferential_fenchelConjugate_comp_unique_fixedPt_and_equiv Y hY hS_bij hS_eq hfY
  refine ⟨e, he_uniq, hqlr, hpartA, fun x hmin ↦ ?_⟩
  have hx_nb : f x ≠ ⊥ := hf.ne_bot x
  have hx_nt : f x ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    exact ne_top_of_le_ne_top hx₀ (hmin (Set.mem_univ x₀))
  have hle_neg : TauCeti.fenchelConjugate (innerₗ X) f 0 ≤ -f x := by
    refine TauCeti.fenchelConjugate_le (innerₗ X) fun z ↦ ?_
    rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
    exact EReal.neg_le_neg_iff.mpr (hmin (Set.mem_univ z))
  have hfx_le_neg : f x ≤ -TauCeti.fenchelConjugate (innerₗ X) f 0 := by
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hle_neg
  have hneg_le_e :
      -TauCeti.fenchelConjugate (innerₗ X) f 0 ≤
        TauCeti.fenchelConjugate (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) e := by
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ Y)
      (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X)) (0 : Y) e
    simpa only [innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub,
      Submodule.coe_zero] using hfy
  exact hpartA x hx_nb hx_nt (hfx_le_neg.trans hneg_le_e)

/-- For a bounded linear operator $S : X \to_L Y$ into a submodule $Y \le X$ of a real inner
product space $X$, the identity $\langle x, S x \rangle + \frac{1}{2}\|S x\|^2 = 0$ for all
$x \in X$ holds if and only if $x \mapsto S x + x$ is an isometry of $X$. -/
theorem isometry_add_id_iff_inner_add_half_norm_sq_eq_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (Y : Submodule ℝ X) (S : X →L[ℝ] Y) :
    Isometry (fun x : X ↦ (S x : X) + x) ↔
      ∀ x : X, ⟪x, (S x : X)⟫_ℝ + (1 / 2 : ℝ) * ‖S x‖ ^ 2 = 0 := by
  constructor
  · intro hiso x
    have hdist : dist ((S x : X) + x) ((S 0 : X) + 0) = dist x 0 := hiso.dist_eq x 0
    simp only [map_zero, Submodule.coe_zero, zero_add, dist_zero_right] at hdist
    have hsq : ‖(S x : X) + x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hdist]
    rw [norm_add_sq_real, real_inner_comm] at hsq
    change ‖S x‖ ^ 2 + 2 * ⟪x, (S x : X)⟫_ℝ + ‖x‖ ^ 2 = ‖x‖ ^ 2 at hsq
    linarith
  · intro hS
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ((S x₁ : X) + x₁) - ((S x₂ : X) + x₂) = (S (x₁ - x₂) : X) + (x₁ - x₂) := by
      rw [map_sub, Submodule.coe_sub]
      abel
    have hsq : ‖((S x₁ : X) + x₁) - ((S x₂ : X) + x₂)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
      rw [hsub, norm_add_sq_real, real_inner_comm]
      change ‖S (x₁ - x₂)‖ ^ 2 + 2 * ⟪x₁ - x₂, (S (x₁ - x₂) : X)⟫_ℝ + ‖x₁ - x₂‖ ^ 2 =
        ‖x₁ - x₂‖ ^ 2
      linarith [hS (x₁ - x₂)]
    have hsqrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end HilbertSubspaces

section Witness

private def witnessSubspaceAux : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 1 = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
    linarith
  smul_mem' := fun c {a} ha ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢
    simp [ha]

private noncomputable def witnessReflectionSAux :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] witnessSubspaceAux :=
  ({ toFun := fun x ↦ ⟨WithLp.toLp 2 ![-2 * x 0, 0],
      show (WithLp.toLp 2 ![-2 * x 0, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
     map_add' := fun a b ↦ by
       ext i
       fin_cases i
       · simp; ring
       · simp
     map_smul' := fun r a ↦ by
       ext i
       fin_cases i
       · simp; ring
       · simp } : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] witnessSubspaceAux).toContinuousLinearMap

private lemma inner_fin2_aux (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin2_aux (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2_aux]
  ring

private lemma witness_reflection_props_aux :
    IsClosed (witnessSubspaceAux : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Function.Bijective (witnessReflectionSAux.comp witnessSubspaceAux.subtypeL) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x, (witnessReflectionSAux x : _)⟫_ℝ + (1 / 2 : ℝ) * ‖witnessReflectionSAux x‖ ^ 2 = 0) ∧
    Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦ (witnessReflectionSAux x : _) + x) := by
  have hY : IsClosed (witnessSubspaceAux : Set (EuclideanSpace ℝ (Fin 2))) :=
    isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const
  have hS_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((witnessReflectionSAux x : EuclideanSpace ℝ (Fin 2)) 0 = -2 * x 0) ∧
        ((witnessReflectionSAux x : EuclideanSpace ℝ (Fin 2)) 1 = 0) := fun x ↦ by
    change (-2 * x 0 = -2 * x 0) ∧ ((0 : ℝ) = 0)
    exact ⟨rfl, rfl⟩
  have hS_bij : Function.Bijective (witnessReflectionSAux.comp witnessSubspaceAux.subtypeL) := by
    constructor
    · intro y₁ y₂ heq
      have h0 : (y₁ : EuclideanSpace ℝ (Fin 2)) 0 = (y₂ : EuclideanSpace ℝ (Fin 2)) 0 := by
        have h := congrArg (fun z : witnessSubspaceAux ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) heq
        change ((witnessReflectionSAux (y₁ : EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2)) 0) =
          ((witnessReflectionSAux (y₂ : EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2)) 0) at h
        rw [(hS_eval _).1, (hS_eval _).1] at h
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact y₁.2.trans y₂.2.symm
    · intro z
      let y : witnessSubspaceAux :=
        ⟨WithLp.toLp 2 ![-(z : EuclideanSpace ℝ (Fin 2)) 0 / 2, 0],
          show (WithLp.toLp 2 ![-(z : EuclideanSpace ℝ (Fin 2)) 0 / 2, 0] :
            EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
      refine ⟨y, ?_⟩
      ext i
      fin_cases i
      · change (witnessReflectionSAux (y : EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2)) 0 = (z : EuclideanSpace ℝ (Fin 2)) 0
        rw [(hS_eval _).1]
        simp [y]
        ring
      · change (witnessReflectionSAux (y : EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2)) 1 = (z : EuclideanSpace ℝ (Fin 2)) 1
        rw [(hS_eval _).2]
        exact z.2.symm
  have hS_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x, (witnessReflectionSAux x : EuclideanSpace ℝ (Fin 2))⟫_ℝ +
        (1 / 2 : ℝ) * ‖witnessReflectionSAux x‖ ^ 2 = 0 := fun x ↦ by
    change ⟪x, (witnessReflectionSAux x : EuclideanSpace ℝ (Fin 2))⟫_ℝ +
      (1 / 2 : ℝ) * ‖(witnessReflectionSAux x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
    rw [inner_fin2_aux, norm_sq_fin2_aux, (hS_eval _).1, (hS_eval _).2]
    ring
  have hS_iso : Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦ (witnessReflectionSAux x : _) + x) :=
    (isometry_add_id_iff_inner_add_half_norm_sq_eq_zero witnessSubspaceAux
      witnessReflectionSAux).mpr hS_eq
  exact ⟨hY, hS_bij, hS_eq, hS_iso⟩

private lemma witness_quad_conj_aux :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ VariationalAnalysis.halfNormSq (x - c)
    let e₀ : witnessSubspaceAux :=
      ⟨WithLp.toLp 2 ![1 / 3, 0],
        show (WithLp.toLp 2 ![1 / 3, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
    (∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f y =
        ((⟪c, y⟫_ℝ + (2 : ℝ)⁻¹ * ‖y‖ ^ 2 : ℝ) : EReal)) ∧
    VariationalAnalysis.InGamma0
      (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) ∧
    e₀ ∈ TauCeti.subdifferential (innerₗ witnessSubspaceAux)
      (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _))
      (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2))) ∧
    TauCeti.fenchelConjugate (innerₗ witnessSubspaceAux)
      (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) e₀ =
      ((2 / 9 : ℝ) : EReal) := by
  intro c f e₀
  have : CompleteSpace witnessSubspaceAux :=
    (witness_reflection_props_aux.1).completeSpace_coe
  have hf_star : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f y =
        ((⟪c, y⟫_ℝ + (2 : ℝ)⁻¹ * ‖y‖ ^ 2 : ℝ) : EReal) := by
    intro y
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
    · rw [innerₗ_apply_apply, show f x = VariationalAnalysis.halfNormSq (x - c) from rfl,
        VariationalAnalysis.halfNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (2 : ℝ)⁻¹ * ‖(x - c) - y‖ ^ 2 := by positivity
      rw [norm_sub_sq_real, inner_sub_left] at hsq
      linarith
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y + c) y
      refine le_trans ?_ hsub
      rw [innerₗ_apply_apply, show f (y + c) = VariationalAnalysis.halfNormSq y by simp [f],
        VariationalAnalysis.halfNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        inner_add_left, real_inner_self_eq_norm_sq]
      linarith
  have hfY : VariationalAnalysis.InGamma0
      (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) := by
    let cY : witnessSubspaceAux :=
      ⟨WithLp.toLp 2 ![1, 0],
        show (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
    have hcY_eq : ∀ y : witnessSubspaceAux,
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _) =
          VariationalAnalysis.halfNormSq y + ((⟪y, cY⟫_ℝ + (0 : ℝ) : ℝ) : EReal) := by
      intro y
      rw [hf_star, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := y.2
      rw [Submodule.coe_inner, inner_fin2_aux, inner_fin2_aux]
      have hny : ‖y‖ ^ 2 = ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := rfl
      rw [hny, norm_sq_fin2_aux, hy1]
      have hc0 : c 0 = 1 := by simp [c]
      have hcY0 : (cY : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [cY]
      have hcY1 : (cY : EuclideanSpace ℝ (Fin 2)) 1 = 0 := cY.2
      rw [hc0, hcY0, hcY1]
      ring
    have hfun : (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) =
        fun y : witnessSubspaceAux ↦
          VariationalAnalysis.halfNormSq y + ((⟪y, cY⟫_ℝ + (0 : ℝ) : ℝ) : EReal) :=
      funext hcY_eq
    rw [hfun]
    exact VariationalAnalysis.inGamma0_halfNormSq.add_affine cY 0
  have he₀_mem : e₀ ∈ TauCeti.subdifferential (innerₗ witnessSubspaceAux)
      (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _))
      (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2))) := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨?_, ?_, fun y' ↦ ?_⟩
    · rw [hf_star]; exact EReal.coe_ne_bot _
    · rw [hf_star]; exact EReal.coe_ne_top _
    · rw [hf_star, hf_star, innerₗ_apply_apply, Submodule.coe_inner,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hS1 : (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      have hS0 : (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2)) 0 = -(2 / 3 : ℝ) := by
        change -2 * (1 / 3 : ℝ) = -(2 / 3 : ℝ); ring
      have hy'1 : (y' : EuclideanSpace ℝ (Fin 2)) 1 = 0 := y'.2
      have hns : ‖(witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (-(2 / 3 : ℝ)) ^ 2 := by
        rw [norm_sq_fin2_aux, hS0, hS1]; ring
      have hny' : ‖(y' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (y' : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := by
        rw [norm_sq_fin2_aux, hy'1]; ring
      rw [inner_fin2_aux, inner_fin2_aux, inner_fin2_aux, Submodule.coe_sub, PiLp.sub_apply,
        PiLp.sub_apply, hns, hny', hy'1, hS0, hS1]
      have he0 : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = (1 / 3 : ℝ) := by simp [e₀]
      have he1 : (e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := e₀.2
      have hc0 : c 0 = 1 := by simp [c]
      have hc1 : c 1 = 1 := by simp [c]
      rw [he0, he1, hc0, hc1]
      nlinarith [sq_nonneg ((y' : EuclideanSpace ℝ (Fin 2)) 0 + 2 / 3)]
  have hfStarYStar_e : TauCeti.fenchelConjugate (innerₗ witnessSubspaceAux)
      (fun y : witnessSubspaceAux ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) e₀ =
      ((2 / 9 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ witnessSubspaceAux) fun y ↦ ?_
      rw [hf_star, innerₗ_apply_apply, Submodule.coe_inner, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := y.2
      have hny : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (y : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := by
        rw [norm_sq_fin2_aux, hy1]; ring
      rw [inner_fin2_aux, inner_fin2_aux, hny, hy1]
      have he0 : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = (1 / 3 : ℝ) := by simp [e₀]
      have he1 : (e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := e₀.2
      have hc0 : c 0 = 1 := by simp [c]
      have hc1 : c 1 = 1 := by simp [c]
      rw [he0, he1, hc0, hc1]
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 2)) 0 + 2 / 3)]
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ witnessSubspaceAux)
        (fun y : witnessSubspaceAux ↦
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _))
        (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2))) e₀
      refine le_trans ?_ hsub
      rw [hf_star, innerₗ_apply_apply, Submodule.coe_inner, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, inner_fin2_aux, inner_fin2_aux, norm_sq_fin2_aux]
      have hS1 : (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      have hS0 : (witnessReflectionSAux (e₀ : EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2)) 0 = -(2 / 3 : ℝ) := by
        change -2 * (1 / 3 : ℝ) = -(2 / 3 : ℝ); ring
      have he0 : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = (1 / 3 : ℝ) := by simp [e₀]
      have he1 : (e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := e₀.2
      have hc0 : c 0 = 1 := by simp [c]
      have hc1 : c 1 = 1 := by simp [c]
      rw [hS0, hS1, he0, he1, hc0, hc1]
      norm_num
  exact ⟨hf_star, hfY, he₀_mem, hfStarYStar_e⟩

/-- Non-degenerate intended-domain witness on $X = \mathbb{R}^2$ with proper closed subspace
$Y = \{x \mid x_1 = 0\}$, nontrivial reflection-displacement $S(x_0, x_1) = (-2 x_0, 0)$ (so
$S + \mathrm{Id}_X$ is the reflection $(x_0, x_1) \mapsto (-x_0, x_1)$), and
$f(x) = \frac{1}{2}\|x - (1, 1)\|^2$. All hypotheses hold simultaneously, the unique fixed point is
$e = (1/3, 0) \ne 0$, equality holds at $x_1 = (1/3, 1)$ with $f(x_1) = (f^*|_Y)^*(e) = 2/9$, the
global minimizer $x_2 = (1, 1)$ violates $S x_2 = S e$, and $x_3 = (1/3, 2)$ satisfies
$S x_3 = S e$ while $(S x_3 : X) \notin \partial f(x_3)$ because $f(x_3) = 13/18 > 2/9$. -/
theorem exists_witness_hilbertSubspaces :
    ∃ (Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] Y) (f : EuclideanSpace ℝ (Fin 2) → EReal),
      IsClosed (Y : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Function.Bijective (S.comp Y.subtypeL) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, (S x : _)⟫_ℝ + (1 / 2 : ℝ) * ‖S x‖ ^ 2 = 0) ∧
      Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦ (S x : _) + x) ∧
      VariationalAnalysis.InGamma0 f ∧
      VariationalAnalysis.InGamma0
        (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) ∧
      ∃ e : Y, e ≠ 0 ∧
        e ∈ TauCeti.subdifferential (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _))
          (S (e : EuclideanSpace ℝ (Fin 2))) ∧
        let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1]
        let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
        let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2]
        (f x₁ = TauCeti.fenchelConjugate (innerₗ Y)
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) e ∧
          (S x₁ : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.subdifferential (innerₗ _) f x₁ ∧
          S x₁ = S (e : EuclideanSpace ℝ (Fin 2))) ∧
        (IsMinOn f Set.univ x₂ ∧ S x₂ ≠ S (e : EuclideanSpace ℝ (Fin 2))) ∧
        (S x₃ = S (e : EuclideanSpace ℝ (Fin 2)) ∧
          (S x₃ : EuclideanSpace ℝ (Fin 2)) ∉ TauCeti.subdifferential (innerₗ _) f x₃) := by
  let Y := witnessSubspaceAux
  let S := witnessReflectionSAux
  obtain ⟨hY, hS_bij, hS_eq, hS_iso⟩ := witness_reflection_props_aux
  have : CompleteSpace Y := hY.completeSpace_coe
  have hS_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((S x : EuclideanSpace ℝ (Fin 2)) 0 = -2 * x 0) ∧
        ((S x : EuclideanSpace ℝ (Fin 2)) 1 = 0) := fun x ↦ ⟨rfl, rfl⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ VariationalAnalysis.halfNormSq (x - c)
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_halfNormSq.comp_sub c
  let e₀ : Y := ⟨WithLp.toLp 2 ![1 / 3, 0],
    show (WithLp.toLp 2 ![1 / 3, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
  obtain ⟨-, hfY, he₀_mem, hfStarYStar_e⟩ := witness_quad_conj_aux
  obtain ⟨e, ⟨he_mem, he_uniq⟩, hqlr, hpartA, hpartB⟩ :=
    subdifferential_fenchelConjugate_comp_unique_fixedPt_and_min Y hY hS_bij hS_eq hf hfY
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : Y ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [e₀] at h0
  have he_eq : e = e₀ := (he_uniq e₀ he₀_mem).symm
  subst he_eq
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2]
  have hx₁_fx : f x₁ = ((2 / 9 : ℝ) : EReal) := by
    simp only [f, VariationalAnalysis.halfNormSq_apply, EReal.coe_eq_coe_iff, norm_sq_fin2_aux,
      PiLp.sub_apply, x₁, c]
    norm_num
  have hx₁_S : S x₁ = S (e₀ : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · change (S x₁ : EuclideanSpace ℝ (Fin 2)) 0 =
        (S (e₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 0
      rw [(hS_eval _).1, (hS_eval _).1]
      simp [x₁, e₀]
    · change (S x₁ : EuclideanSpace ℝ (Fin 2)) 1 =
        (S (e₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 1
      rw [(hS_eval _).2, (hS_eval _).2]
  have hx₁_sub : (S x₁ : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.subdifferential (innerₗ _) f x₁ := by
    have hle_e : f x₁ ≤ TauCeti.fenchelConjugate (innerₗ Y)
        (fun y : Y ↦
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) e₀ := by
      rw [hx₁_fx, hfStarYStar_e]
    have hnb : f x₁ ≠ ⊥ := hf.ne_bot x₁
    have hnt : f x₁ ≠ ⊤ := by rw [hx₁_fx]; exact EReal.coe_ne_top _
    exact ((hpartA x₁ hnb hnt hle_e).1.trans (hpartA x₁ hnb hnt hle_e).2).mpr hx₁_S
  have hx₂_min : IsMinOn f Set.univ x₂ := fun z _ ↦ by
    have hx₂_zero : f x₂ = 0 := by
      have hxc : x₂ - c = 0 := by
        ext i
        fin_cases i <;> simp [x₂, c]
      simp [f, hxc]
    rw [hx₂_zero]
    exact VariationalAnalysis.halfNormSq_nonneg _
  have hx₂_ne : S x₂ ≠ S (e₀ : EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
    have h0 := congrArg (fun z : Y ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    change (S x₂ : EuclideanSpace ℝ (Fin 2)) 0 =
      (S (e₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 0 at h0
    rw [(hS_eval _).1, (hS_eval _).1] at h0
    simp only [x₂, e₀] at h0
    norm_num at h0
  have hx₃_S : S x₃ = S (e₀ : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · change (S x₃ : EuclideanSpace ℝ (Fin 2)) 0 =
        (S (e₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 0
      rw [(hS_eval _).1, (hS_eval _).1]
      simp [x₃, e₀]
    · change (S x₃ : EuclideanSpace ℝ (Fin 2)) 1 =
        (S (e₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 1
      rw [(hS_eval _).2, (hS_eval _).2]
  have hx₃_not_sub :
      (S x₃ : EuclideanSpace ℝ (Fin 2)) ∉ TauCeti.subdifferential (innerₗ _) f x₃ := fun hsub ↦ by
    have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hsub x₂
    have hf_x₂ : f x₂ = 0 := by
      have hxc : x₂ - c = 0 := by
        ext i
        fin_cases i <;> simp [x₂, c]
      simp [f, hxc]
    have hf_x₃ : f x₃ = ((13 / 18 : ℝ) : EReal) := by
      simp only [f, VariationalAnalysis.halfNormSq_apply, EReal.coe_eq_coe_iff, norm_sq_fin2_aux,
        PiLp.sub_apply, x₃, c]
      norm_num
    have hinn : innerₗ (EuclideanSpace ℝ (Fin 2)) (x₂ - x₃) (S x₃ : EuclideanSpace ℝ (Fin 2)) =
        -(4 / 9 : ℝ) := by
      rw [innerₗ_apply_apply, inner_fin2_aux, PiLp.sub_apply, PiLp.sub_apply, (hS_eval _).1,
        (hS_eval _).2]
      simp [x₂, x₃]
      norm_num
    rw [hf_x₃, hf_x₂, hinn, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hineq
    norm_num at hineq
  exact ⟨Y, S, f, hY, hS_bij, hS_eq, hS_iso, hf, hfY, e₀, he₀_ne, he₀_mem,
    ⟨hx₁_fx.trans hfStarYStar_e.symm, hx₁_sub, hx₁_S⟩, ⟨hx₂_min, hx₂_ne⟩,
    ⟨hx₃_S, hx₃_not_sub⟩⟩

end Witness

end Papers.arxiv_2203_00106
