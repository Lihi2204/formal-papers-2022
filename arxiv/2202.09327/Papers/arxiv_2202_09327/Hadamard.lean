module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milen Ivanov, Nadia Zlateva, "Hadamard
   Inverse Function Theorem Proved by Variational Analysis", arXiv:2202.09327v1,
   https://arxiv.org/abs/2202.09327v1, DOI: https://doi.org/10.55630/serdica.2023.49.97-106.
===
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import «Papers».arxiv_2202_09327.Preliminaries
public import «Papers».arxiv_2202_09327.RightInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Hadamard's Global Inverse Function Theorem in Banach Spaces

This module completes the variational proof of Hadamard's global inverse function theorem: if
`f : X → X` is $C^1$ on a real Banach space `X` with everywhere invertible Fréchet derivative
satisfying the uniform operator norm bound `‖[f'(x)]⁻¹‖ ≤ M` for some `M > 0`, then `f` is a
global $C^1$ diffeomorphism of `X`.

## Main declarations

- `Papers.arxiv_2202_09327.surjective_of_uniformly_bounded_inv_fderiv`: global surjectivity
  deduced from the continuous right inverse on singleton compact sets.
- `Papers.arxiv_2202_09327.injective_of_uniformly_bounded_inv_fderiv`: global injectivity
  deduced from a pointed continuous right inverse on `f([0, a])` and local uniqueness.
- `Papers.arxiv_2202_09327.hadamard_inverse_function_theorem`: existence of a global $C^1$
  two-sided inverse `g : X → X` with `g (f x) = x` and `f (g x) = x` for all `x : X`.
- `Papers.arxiv_2202_09327.hadamardHomeomorph`: bundled `Homeomorph` `X ≃ₜ X` induced by `f`.

## Source correspondence

- `main.tex`, Section 1 (`\label{thm:hadamard}`, `\label{eq:2}`)
  and Section 4 (`\label{sec:proof}`):
  `hadamard_inverse_function_theorem`, `surjective_of_uniformly_bounded_inv_fderiv`, and
  `injective_of_uniformly_bounded_inv_fderiv`.
-/

public section

namespace Papers.arxiv_2202_09327

open Filter Metric Set Topology

section HadamardGlobalInverse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Surjectivity step of Hadamard's theorem: applying the compact right-inverse theorem to each
singleton `{y}` shows that `f` is surjective. -/
theorem surjective_of_uniformly_bounded_inv_fderiv {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) :
    Function.Surjective f := by
  intro y
  obtain ⟨g, _, hg⟩ := exists_continuous_rightInverse_on_compact hf hinv hM_pos hM
    (isCompact_singleton (x := y))
  exact ⟨g ⟨y, Set.mem_singleton y⟩, hg ⟨y, Set.mem_singleton y⟩⟩

private lemma eq_zero_of_apply_zero {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M)
    (hf0 : f 0 = 0) {a : X} (hfa : f a = 0) :
    a = 0 := by
  let γ : ℝ → X := fun t => t • a
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let K : Set X := (f ∘ γ) '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.image (hf.continuous.comp hγ_cont)
  have h0K : (0 : X) ∈ K := ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [γ, hf0]⟩
  obtain ⟨g, hg_cont, hg0, hg_rinv⟩ :=
    exists_continuous_rightInverse_on_compact_zero hf hinv hM_pos hM hf0 hK_comp h0K
  let γK : Set.Icc (0 : ℝ) 1 → K := fun t => ⟨f (γ t.1), ⟨t.1, t.2, rfl⟩⟩
  have hγK_cont : Continuous γK :=
    (hf.continuous.comp (hγ_cont.comp continuous_subtype_val)).subtype_mk _
  let I : Set ℝ := Subtype.val '' {t : Set.Icc (0 : ℝ) 1 | g (γK t) = γ t.1}
  have h0I : (0 : ℝ) ∈ I := by
    refine ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ?_, rfl⟩
    change g (γK ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) = γ 0
    have hγK0 : γK ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = ⟨0, h0K⟩ := by
      ext
      simp [γK, γ, hf0]
    rw [hγK0, hg0]
    simp [γ]
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hI_comp : IsCompact I :=
    (isClosed_eq (hg_cont.comp hγK_cont) (hγ_cont.comp continuous_subtype_val)).isCompact.image
      continuous_subtype_val
  have hI_sub : I ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    exact t.2
  let tbar : ℝ := sSup I
  have htbar_I : tbar ∈ I := hI_comp.sSup_mem ⟨0, h0I⟩
  rcases htbar_I with ⟨⟨tbar_val, htbar_mem⟩, htbar_eq, htbar_val_eq⟩
  change g (γK ⟨tbar_val, htbar_mem⟩) = γ tbar_val at htbar_eq
  have htbar_le_one : tbar_val ≤ 1 := htbar_mem.2
  have htbar_eq_one : tbar_val = 1 := by
    by_contra hne_one
    have htbar_lt_one : tbar_val < 1 := lt_of_le_of_ne htbar_le_one hne_one
    obtain ⟨ε, δ, g_loc, hε_pos, hδ_pos, _, hloc_uniq, _, _⟩ :=
      classical_inverse_function hf (hinv (γ tbar_val))
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨max 0 (min 1 t), Set.mem_Icc.mpr ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩
    have hclamp_cont : Continuous clamp :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    have hclamp_tbar : clamp tbar_val = ⟨tbar_val, htbar_mem⟩ := by
      ext
      simp [clamp, min_eq_right htbar_mem.2, max_eq_right htbar_mem.1]
    have h1_cont : ContinuousAt γ tbar_val := hγ_cont.continuousAt
    have h2_cont : ContinuousAt (f ∘ γ) tbar_val := (hf.continuous.comp hγ_cont).continuousAt
    have h3_cont : ContinuousAt (fun t => g (γK (clamp t))) tbar_val :=
      (hg_cont.comp (hγK_cont.comp hclamp_cont)).continuousAt
    obtain ⟨μ₁, hμ₁_pos, hμ₁⟩ := Metric.continuousAt_iff.mp h1_cont δ hδ_pos
    obtain ⟨μ₂, hμ₂_pos, hμ₂⟩ := Metric.continuousAt_iff.mp h2_cont ε hε_pos
    obtain ⟨μ₃, hμ₃_pos, hμ₃⟩ := Metric.continuousAt_iff.mp h3_cont δ hδ_pos
    let μ : ℝ := min (min μ₁ μ₂) (min μ₃ (1 - tbar_val))
    have hμ_pos : 0 < μ :=
      lt_min (lt_min hμ₁_pos hμ₂_pos) (lt_min hμ₃_pos (sub_pos.mpr htbar_lt_one))
    let t₁ : ℝ := tbar_val + μ / 2
    have ht₁_gt : tbar_val < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt_one : t₁ < 1 := by
      have hμ_le : μ ≤ 1 - tbar_val := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp [t₁]
      linarith
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htbar_mem.1 ht₁_gt.le, ht₁_lt_one.le⟩
    have hdist : dist t₁ tbar_val < μ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      dsimp [t₁]
      linarith
    have hγt₁_ball : γ t₁ ∈ Metric.ball (γ tbar_val) δ :=
      hμ₁ (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hfγt₁_ball : f (γ t₁) ∈ Metric.ball (f (γ tbar_val)) ε :=
      hμ₂ (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hclamp_t₁ : clamp t₁ = ⟨t₁, ht₁_mem⟩ := by
      ext
      simp [clamp, min_eq_right ht₁_mem.2, max_eq_right ht₁_mem.1]
    have hg_ball : g (γK ⟨t₁, ht₁_mem⟩) ∈ Metric.ball (γ tbar_val) δ := by
      have h3 := hμ₃ (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
      simpa [hclamp_tbar, htbar_eq, hclamp_t₁] using h3
    have h_eq1 : γ t₁ = g_loc (f (γ t₁)) :=
      hloc_uniq (f (γ t₁)) hfγt₁_ball (γ t₁) hγt₁_ball rfl
    have h_eq2 : g (γK ⟨t₁, ht₁_mem⟩) = g_loc (f (γ t₁)) :=
      hloc_uniq (f (γ t₁)) hfγt₁_ball (g (γK ⟨t₁, ht₁_mem⟩)) hg_ball (hg_rinv (γK ⟨t₁, ht₁_mem⟩))
    have ht₁_I : t₁ ∈ I := ⟨⟨t₁, ht₁_mem⟩, h_eq2.trans h_eq1.symm, rfl⟩
    have htbar_eq_val : tbar = tbar_val := htbar_val_eq.symm
    have ht₁_le : t₁ ≤ tbar_val := htbar_eq_val ▸ le_csSup hI_comp.bddAbove ht₁_I
    exact not_lt_of_ge ht₁_le ht₁_gt
  have h1I : g (γK ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) = γ 1 :=
    htbar_eq_one ▸ htbar_eq
  have hγK1 : γK ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = ⟨0, h0K⟩ := by
    ext
    simp [γK, γ, hfa]
  rw [hγK1, hg0] at h1I
  simpa [γ] using h1I.symm

/-- Injectivity step of Hadamard's theorem: reducing `f a = f b` via the shifted map
`x ↦ f (b - x) - f b` and applying `eq_zero_of_apply_zero` yields `a = b`. -/
theorem injective_of_uniformly_bounded_inv_fderiv {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) :
    Function.Injective f := by
  intro a b hab
  let ftilde : X → X := fun x => f (b - x) - f b
  have hftilde_diff : ContDiff ℝ 1 ftilde :=
    (contDiff_id.sub contDiff_const).comp (hf.comp (contDiff_const.sub contDiff_id))
  have hftilde_fderiv : ∀ x : X, fderiv ℝ ftilde x = -(fderiv ℝ f (b - x)) := by
    intro x
    have hd : HasFDerivAt ftilde
        ((fderiv ℝ f (b - x)).comp (-(ContinuousLinearMap.id ℝ X))) x := by
      have h1 : HasFDerivAt (fun z : X => b - z) (-(ContinuousLinearMap.id ℝ X)) x :=
        (hasFDerivAt_id x).const_sub b
      exact ((hf.differentiable one_ne_zero (b - x)).hasFDerivAt.comp x h1).sub_const (f b)
    rw [hd.fderiv]
    ext v
    simp
  have hftilde_inv : ∀ x : X, IsUnit (fderiv ℝ ftilde x) := by
    intro x
    rw [hftilde_fderiv x]
    rcases hinv (b - x) with ⟨u, hu⟩
    exact ⟨-u, by simp [hu]⟩
  have hftilde_bound : ∀ x : X, ‖Ring.inverse (fderiv ℝ ftilde x)‖ ≤ M := by
    intro x
    rw [hftilde_fderiv x]
    rcases hinv (b - x) with ⟨u, hu⟩
    have hneg : ((-u : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) = -(fderiv ℝ f (b - x)) := by simp [hu]
    rw [← hneg, Ring.inverse_unit, inv_neg, Units.val_neg, norm_neg, ← Ring.inverse_unit, hu]
    exact hM (b - x)
  have hftilde0 : ftilde 0 = 0 := by simp [ftilde]
  have hftilde_ba : ftilde (b - a) = 0 := by simp [ftilde, hab]
  have hba : b - a = 0 :=
    eq_zero_of_apply_zero hftilde_diff hftilde_inv hM_pos hftilde_bound hftilde0 hftilde_ba
  exact (sub_eq_zero.mp hba).symm

/-- Hadamard's global inverse function theorem in a Banach space: if `f : X → X` is $C^1$,
`f'(x)` is invertible for all `x ∈ X`, and `‖[f'(x)]⁻¹‖ ≤ M` for all `x ∈ X` for some `M > 0`,
then `f` admits a global $C^1$ two-sided inverse `g : X → X` with `fderiv ℝ g (f x) = [f'(x)]⁻¹`. -/
theorem hadamard_inverse_function_theorem {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) :
    ∃ g : X → X, ContDiff ℝ 1 g ∧
      (∀ x : X, g (f x) = x) ∧
      (∀ x : X, f (g x) = x) ∧
      (∀ x : X, fderiv ℝ g (f x) = Ring.inverse (fderiv ℝ f x)) := by
  have hinj : Function.Injective f :=
    injective_of_uniformly_bounded_inv_fderiv hf hinv hM_pos hM
  have hsurj : Function.Surjective f :=
    surjective_of_uniformly_bounded_inv_fderiv hf hinv hM_pos hM
  let g : X → X := Function.surjInv hsurj
  have hright : ∀ y : X, f (g y) = y := Function.surjInv_eq hsurj
  have hleft : ∀ x : X, g (f x) = x := fun x => hinj (hright (f x))
  have hg_contDiff : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro y₀
    obtain ⟨ε, _, g_loc, hε_pos, _, hloc_rinv, _, hloc_diff, _⟩ :=
      classical_inverse_function hf (hinv (g y₀))
    rw [hright y₀] at hloc_rinv hloc_diff
    have hev : g =ᶠ[𝓝 y₀] g_loc := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds y₀ hε_pos) fun y hy => ?_
      exact hinj ((hright y).trans (hloc_rinv y hy).2.symm)
    exact (hloc_diff y₀ (Metric.mem_ball_self hε_pos)).congr_of_eventuallyEq hev
  have hg_fderiv : ∀ x : X, fderiv ℝ g (f x) = Ring.inverse (fderiv ℝ f x) := by
    intro x
    obtain ⟨ε, _, g_loc, hε_pos, _, hloc_rinv, _, _, hloc_fderiv⟩ :=
      classical_inverse_function hf (hinv x)
    have hev : g =ᶠ[𝓝 (f x)] g_loc := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (f x) hε_pos) fun y hy => ?_
      exact hinj ((hright y).trans (hloc_rinv y hy).2.symm)
    rw [hev.fderiv_eq, hloc_fderiv]
  exact ⟨g, hg_contDiff, hleft, hright, hg_fderiv⟩

/-- Bundled global homeomorphism `X ≃ₜ X` associated to a map `f : X → X` satisfying Hadamard's
hypotheses, with both forward and inverse maps of class $C^1$. -/
noncomputable def hadamardHomeomorph {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) :
    X ≃ₜ X :=
  let g := Classical.choose (hadamard_inverse_function_theorem hf hinv hM_pos hM)
  have hg := Classical.choose_spec (hadamard_inverse_function_theorem hf hinv hM_pos hM)
  { toFun := f
    invFun := g
    left_inv := hg.2.1
    right_inv := hg.2.2.1
    continuous_toFun := hf.continuous
    continuous_invFun := hg.1.continuous }

end HadamardGlobalInverse

end Papers.arxiv_2202_09327
