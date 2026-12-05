module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, "Calculus rules for proximal
ε-subdifferentials and inexact proximity operators for weakly convex functions", arXiv:2211.14525v2
(2024-04-23), https://arxiv.org/abs/2211.14525. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Paraconvexity and Jourani's Globalization Theorem

Formalization of the first half of Section 2 of
Bednarczuk–Bruccola–Scrivanti–Tran, *Calculus rules for proximal $\varepsilon$-subdifferentials and
inexact proximity operators for weakly convex functions* (`arXiv:2211.14525v2`), covering
$\gamma$-paraconvexity, $\alpha(\cdot)$-paraconvexity, Rolewicz's equivalence, Jourani's local
and global $(\gamma, C)$-subdifferentials, the $1$-paraconvex example $f(x) = ||x| - 1|$, and
Jourani's globalization theorem for $\gamma > 1$.

## Main declarations

* `Papers.arxiv_2211_14525.IsGammaParaconvexWith`,
  `Papers.arxiv_2211_14525.IsGammaParaconvex`,
  `Papers.arxiv_2211_14525.IsAlphaParaconvex`,
  `Papers.arxiv_2211_14525.isGammaParaconvex_iff_isAlphaParaconvex_rpow`:
  $\gamma$-paraconvexity, $\alpha(\cdot)$-paraconvexity, and Rolewicz's equivalence.
* `Papers.arxiv_2211_14525.localGammaSubdifferential`,
  `Papers.arxiv_2211_14525.globalGammaSubdifferential`,
  `Papers.arxiv_2211_14525.localGammaSubdifferential_eq_global_of_isGammaParaconvexWith`,
  `Papers.arxiv_2211_14525.exists_localGammaSubdifferential_eq_global`:
  local and global $(\gamma, C)$-subdifferentials and Jourani's globalization theorem
  (`\gamma > 1`).
* `Papers.arxiv_2211_14525.exampleOneFun`,
  `Papers.arxiv_2211_14525.exampleOneFun_isGammaParaconvexWith`,
  `Papers.arxiv_2211_14525.exampleOneFun_isGammaParaconvex`,
  `Papers.arxiv_2211_14525.exampleOneFun_subdiff_ineq`,
  `Papers.arxiv_2211_14525.mem_localGammaSubdifferential_exampleOneFun_iff`,
  `Papers.arxiv_2211_14525.localGammaSubdifferential_exampleOneFun_eq_image`,
  `Papers.arxiv_2211_14525.localGammaSubdifferential_exampleOneFun_eq_global`:
  $1$-paraconvexity with $C = 2$ and local/global $(1, 2)$-subdifferential at $0$ for
  $f(x) = ||x| - 1|$.

## Source correspondence

*  (`eccarx.tex` lines 256–261):
  `IsGammaParaconvexWith`, `IsGammaParaconvex`, `IsAlphaParaconvex`,
  `isGammaParaconvex_iff_isAlphaParaconvex_rpow`.
*  (`eccarx.tex` lines 280–290): `localGammaSubdifferential`.
*  (`eccarx.tex` lines 292–298):
  `exampleOneFun`, `exampleOneFun_isGammaParaconvexWith`, `exampleOneFun_isGammaParaconvex`,
  `exampleOneFun_subdiff_ineq`, `mem_localGammaSubdifferential_exampleOneFun_iff`,
  `localGammaSubdifferential_exampleOneFun_eq_image`,
  `localGammaSubdifferential_exampleOneFun_eq_global`.
*  (`eccarx.tex` lines 303–313):
  `globalGammaSubdifferential`,
  `localGammaSubdifferential_eq_global_of_isGammaParaconvexWith`,
  `exists_localGammaSubdifferential_eq_global`.
*  (`eccarx.tex` lines 324–332):
  `globalGammaSubdifferential_two_zero_eq_subdifferential`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2211_14525

/-! ### Paraconvexity -/

section Paraconvexity

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function `f : X → EReal` is `(γ, C)`-paraconvex if `0 < γ`, `0 < C`, and for all
`x, y : X` and `λ ∈ [0, 1]`,
`f (λ x + (1 - λ) y) ≤ λ f x + (1 - λ) f y + C λ (1 - λ) ‖x - y‖ ^ γ`. -/
def IsGammaParaconvexWith (γ C : ℝ) (f : X → EReal) : Prop :=
  0 < γ ∧ 0 < C ∧ ∀ x y : X, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    f (lam • x + (1 - lam) • y) ≤
      (lam : EReal) * f x + ((1 - lam : ℝ) : EReal) * f y +
        ((C * lam * (1 - lam) * ‖x - y‖ ^ γ : ℝ) : EReal)

/-- Definitional unfolding of `IsGammaParaconvexWith`. -/
theorem isGammaParaconvexWith_def (γ C : ℝ) (f : X → EReal) :
    IsGammaParaconvexWith γ C f =
      (0 < γ ∧ 0 < C ∧ ∀ x y : X, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤
          (lam : EReal) * f x + ((1 - lam : ℝ) : EReal) * f y +
            ((C * lam * (1 - lam) * ‖x - y‖ ^ γ : ℝ) : EReal)) := rfl

/-- Characterization of `IsGammaParaconvexWith`. -/
@[simp, grind =]
theorem isGammaParaconvexWith_iff {γ C : ℝ} {f : X → EReal} :
    IsGammaParaconvexWith γ C f ↔
      0 < γ ∧ 0 < C ∧ ∀ x y : X, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤
          (lam : EReal) * f x + ((1 - lam : ℝ) : EReal) * f y +
            ((C * lam * (1 - lam) * ‖x - y‖ ^ γ : ℝ) : EReal) := Iff.rfl

/-- `f : X → EReal` is `γ`-paraconvex (`f : X → (-∞, +∞]`, `γ > 0`) if it never takes `⊥` and is
`(γ, C)`-paraconvex for some `C > 0`. -/
def IsGammaParaconvex (γ : ℝ) (f : X → EReal) : Prop :=
  (∀ z : X, f z ≠ ⊥) ∧ ∃ C : ℝ, IsGammaParaconvexWith γ C f

/-- Definitional unfolding of `IsGammaParaconvex`. -/
theorem isGammaParaconvex_def (γ : ℝ) (f : X → EReal) :
    IsGammaParaconvex γ f = ((∀ z : X, f z ≠ ⊥) ∧ ∃ C : ℝ, IsGammaParaconvexWith γ C f) := rfl

/-- Characterization of `IsGammaParaconvex`. -/
@[simp, grind =]
theorem isGammaParaconvex_iff {γ : ℝ} {f : X → EReal} :
    IsGammaParaconvex γ f ↔ (∀ z : X, f z ≠ ⊥) ∧ ∃ C : ℝ, IsGammaParaconvexWith γ C f := Iff.rfl

/-- `f : X → EReal` is `α(·)`-paraconvex in the sense of Rolewicz if `f` never takes `⊥`,
`α : [0, ∞) → [0, ∞)` is nondecreasing on `[0, ∞)` with `α t / t → 0` as `t ↓ 0`, and some
`C > 0` satisfies the `min {λ, 1 - λ} * α ‖x - y‖` convexity defect inequality. -/
def IsAlphaParaconvex (α : ℝ → ℝ) (f : X → EReal) : Prop :=
  (∀ z : X, f z ≠ ⊥) ∧
    MonotoneOn α (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ α t) ∧
    Tendsto (fun t : ℝ ↦ α t / t) (𝓝[>] 0) (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      f (lam • x + (1 - lam) • y) ≤
        (lam : EReal) * f x + ((1 - lam : ℝ) : EReal) * f y +
          ((C * min lam (1 - lam) * α ‖x - y‖ : ℝ) : EReal)

/-- Definitional unfolding of `IsAlphaParaconvex`. -/
theorem isAlphaParaconvex_def (α : ℝ → ℝ) (f : X → EReal) :
    IsAlphaParaconvex α f =
      ((∀ z : X, f z ≠ ⊥) ∧
        MonotoneOn α (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ α t) ∧
        Tendsto (fun t : ℝ ↦ α t / t) (𝓝[>] 0) (𝓝 0) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • x + (1 - lam) • y) ≤
            (lam : EReal) * f x + ((1 - lam : ℝ) : EReal) * f y +
              ((C * min lam (1 - lam) * α ‖x - y‖ : ℝ) : EReal)) := rfl

/-- Characterization of `IsAlphaParaconvex`. -/
@[simp, grind =]
theorem isAlphaParaconvex_iff {α : ℝ → ℝ} {f : X → EReal} :
    IsAlphaParaconvex α f ↔
      (∀ z : X, f z ≠ ⊥) ∧
        MonotoneOn α (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ α t) ∧
        Tendsto (fun t : ℝ ↦ α t / t) (𝓝[>] 0) (𝓝 0) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • x + (1 - lam) • y) ≤
            (lam : EReal) * f x + ((1 - lam : ℝ) : EReal) * f y +
              ((C * min lam (1 - lam) * α ‖x - y‖ : ℝ) : EReal) := Iff.rfl

private lemma half_min_le_mul_sub {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (1 / 2 : ℝ) * min lam (1 - lam) ≤ lam * (1 - lam) := by
  by_cases hhalf : lam ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    nlinarith
  · rw [min_eq_right (by linarith)]
    nlinarith

private lemma mul_sub_le_min {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * (1 - lam) ≤ min lam (1 - lam) :=
  le_min (mul_le_of_le_one_right h0 (by linarith)) (mul_le_of_le_one_left (by linarith) h1)

/-- Rolewicz equivalence (`\cite[Lemma 5]{rolewicz2001uniformly}`): for `γ > 1`, `γ`-paraconvexity
coincides with `α(·)`-paraconvexity for `α(t) = t ^ γ`. -/
theorem isGammaParaconvex_iff_isAlphaParaconvex_rpow {γ : ℝ} (hγ : 1 < γ) (f : X → EReal) :
    IsGammaParaconvex γ f ↔ IsAlphaParaconvex (fun t : ℝ ↦ t ^ γ) f := by
  have hγ0 : 0 ≤ γ := by linarith
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ γ) (Set.Ici 0) :=
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hγ0
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ γ := fun t ht ↦ Real.rpow_nonneg ht γ
  have htend : Tendsto (fun t : ℝ ↦ t ^ γ / t) (𝓝[>] 0) (𝓝 0) := by
    have heq : EqOn (fun t : ℝ ↦ t ^ γ / t) (fun t : ℝ ↦ t ^ (γ - 1)) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [Real.rpow_sub ht, Real.rpow_one]
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (γ - 1)) (Set.Ioi 0) 0 :=
      (Real.continuousAt_rpow_const 0 (γ - 1) (.inr (sub_pos.2 hγ).le)).continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (γ - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (γ - 1))) :=
      hcont.tendsto
    rw [Real.zero_rpow (sub_ne_zero.2 hγ.ne')] at hlim
    exact hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (heq ht).symm)
  constructor
  · rintro ⟨hbot, C, -, hC, hpara⟩
    refine ⟨hbot, hmono, hnn, htend, C, hC, fun x y lam hlam ↦ ?_⟩
    refine (hpara x y lam hlam).trans ?_
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
    have hmul : C * lam * (1 - lam) * ‖x - y‖ ^ γ = (C * (lam * (1 - lam))) * ‖x - y‖ ^ γ := by
      ring
    dsimp only
    rw [hmul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_sub_le_min hlam.1 hlam.2) hC.le)
      (Real.rpow_nonneg (norm_nonneg (x - y)) γ)
  · rintro ⟨hbot, -, -, -, C, hC, hpara⟩
    refine ⟨hbot, 2 * C, by linarith, by linarith, fun x y lam hlam ↦ ?_⟩
    refine (hpara x y lam hlam).trans ?_
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
    have h1 : C * min lam (1 - lam) * ‖x - y‖ ^ γ =
        (2 * C * ((1 / 2 : ℝ) * min lam (1 - lam))) * ‖x - y‖ ^ γ := by
      ring
    have h2 : 2 * C * lam * (1 - lam) * ‖x - y‖ ^ γ =
        (2 * C * (lam * (1 - lam))) * ‖x - y‖ ^ γ := by
      ring
    dsimp only at h1 ⊢
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (half_min_le_mul_sub hlam.1 hlam.2) (by linarith))
      (Real.rpow_nonneg (norm_nonneg _) γ)

end Paraconvexity

/-! ### Local and global `(γ, C)`-subdifferentials -/

section GammaSubdifferential

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Jourani's local `(γ, C)`-subdifferential `\partial^{Loc}_{(γ, C)} f(x₀)`: the set of `x* ∈
X*` such that `f x₀` is finite and
`f x₀ + ⟨x*, x - x₀⟩ - C ‖x - x₀‖ ^ γ ≤ f x` for all `x` in some neighborhood of `x₀`. -/
def localGammaSubdifferential (γ C : ℝ) (f : X → EReal) (x₀ : X) : Set (StrongDual ℝ X) :=
  {xStar : StrongDual ℝ X | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
    ∀ᶠ x in 𝓝 x₀, f x₀ + ((xStar (x - x₀) - C * ‖x - x₀‖ ^ γ : ℝ) : EReal) ≤ f x}

/-- Definitional unfolding of `localGammaSubdifferential`. -/
theorem localGammaSubdifferential_def (γ C : ℝ) (f : X → EReal) (x₀ : X) :
    localGammaSubdifferential γ C f x₀ =
      {xStar : StrongDual ℝ X | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ᶠ x in 𝓝 x₀, f x₀ + ((xStar (x - x₀) - C * ‖x - x₀‖ ^ γ : ℝ) : EReal) ≤ f x} := rfl

/-- Membership characterization of `localGammaSubdifferential`. -/
@[simp, grind =]
theorem mem_localGammaSubdifferential_iff {γ C : ℝ} {f : X → EReal} {x₀ : X}
    {xStar : StrongDual ℝ X} :
    xStar ∈ localGammaSubdifferential γ C f x₀ ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ᶠ x in 𝓝 x₀, f x₀ + ((xStar (x - x₀) - C * ‖x - x₀‖ ^ γ : ℝ) : EReal) ≤ f x := Iff.rfl

/-- Global `(γ, C)`-subdifferential `\partial_{(γ, C)} f(x₀)`:
the set of `x* ∈ X*` such that `f x₀` is finite and
`f x₀ + ⟨x*, x - x₀⟩ - C ‖x - x₀‖ ^ γ ≤ f x` for all `x : X`. -/
def globalGammaSubdifferential (γ C : ℝ) (f : X → EReal) (x₀ : X) : Set (StrongDual ℝ X) :=
  {xStar : StrongDual ℝ X | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
    ∀ x : X, f x₀ + ((xStar (x - x₀) - C * ‖x - x₀‖ ^ γ : ℝ) : EReal) ≤ f x}

/-- Definitional unfolding of `globalGammaSubdifferential`. -/
theorem globalGammaSubdifferential_def (γ C : ℝ) (f : X → EReal) (x₀ : X) :
    globalGammaSubdifferential γ C f x₀ =
      {xStar : StrongDual ℝ X | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ x : X, f x₀ + ((xStar (x - x₀) - C * ‖x - x₀‖ ^ γ : ℝ) : EReal) ≤ f x} := rfl

/-- Membership characterization of `globalGammaSubdifferential`. -/
@[simp, grind =]
theorem mem_globalGammaSubdifferential_iff {γ C : ℝ} {f : X → EReal} {x₀ : X}
    {xStar : StrongDual ℝ X} :
    xStar ∈ globalGammaSubdifferential γ C f x₀ ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ x : X, f x₀ + ((xStar (x - x₀) - C * ‖x - x₀‖ ^ γ : ℝ) : EReal) ≤ f x := Iff.rfl

/-- Every global `(γ, C)`-subgradient is a local `(γ, C)`-subgradient. -/
theorem globalGammaSubdifferential_subset_localGammaSubdifferential (γ C : ℝ) (f : X → EReal)
    (x₀ : X) : globalGammaSubdifferential γ C f x₀ ⊆ localGammaSubdifferential γ C f x₀ :=
  fun _ hx ↦ ⟨hx.1, hx.2.1, Eventually.of_forall hx.2.2⟩

/-- At `(γ, C) = (2, 0)`, `globalGammaSubdifferential 2 0 f x₀` equals the convex subdifferential
`TauCeti.subdifferential (topDualPairing ℝ X).flip f x₀`. -/
theorem globalGammaSubdifferential_two_zero_eq_subdifferential (f : X → EReal) (x₀ : X) :
    globalGammaSubdifferential 2 0 f x₀ =
      TauCeti.subdifferential (topDualPairing ℝ X).flip f x₀ := by
  ext xStar
  simp [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply]

/-- **Jourani's globalization theorem**, exact-constant form:
if `f` is `(γ, C)`-paraconvex with `γ > 1`, then
`\partial^{Loc}_{(γ, C)} f(x₀) = \partial_{(γ, C)} f(x₀)` with the exact same constant `C`. -/
theorem localGammaSubdifferential_eq_global_of_isGammaParaconvexWith
    {γ C : ℝ} (hγ : 1 < γ) {f : X → EReal} (hf : IsGammaParaconvexWith γ C f) (x₀ : X) :
    localGammaSubdifferential γ C f x₀ = globalGammaSubdifferential γ C f x₀ := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_)
    (globalGammaSubdifferential_subset_localGammaSubdifferential γ C f x₀)
  rcases hxStar with ⟨hx₀_bot, hx₀_top, hev⟩
  refine ⟨hx₀_bot, hx₀_top, fun x ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
  · rw [hfx_top]; exact le_top
  have hpath : Continuous (fun lam : ℝ ↦ lam • x + (1 - lam) • x₀) :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have htend0 : Tendsto (fun lam : ℝ ↦ lam • x + (1 - lam) • x₀) (𝓝[>] 0) (𝓝 x₀) := by
    have h0 : Tendsto (fun lam : ℝ ↦ lam • x + (1 - lam) • x₀) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) • x + ((1 : ℝ) - 0) • x₀)) :=
      (hpath.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, sub_zero, one_smul, zero_add] using h0
  have hev_lam : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
      f x₀ + ((xStar ((lam • x + (1 - lam) • x₀) - x₀) -
        C * ‖(lam • x + (1 - lam) • x₀) - x₀‖ ^ γ : ℝ) : EReal) ≤
        f (lam • x + (1 - lam) • x₀) :=
    htend0.eventually hev
  have hfx_bot : f x ≠ ⊥ := by
    intro hbot
    have hboth := hev_lam.and (Ioo_mem_nhdsGT zero_lt_one)
    obtain ⟨lam, hloc, hlam_pos, hlam_lt1⟩ := hboth.exists
    have hpara := hf.2.2 x x₀ lam ⟨hlam_pos.le, hlam_lt1.le⟩
    rw [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.2 hlam_pos), EReal.bot_add,
      EReal.bot_add] at hpara
    have hbot_le := hloc.trans hpara
    rw [le_bot_iff, ← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_add] at hbot_le
    exact EReal.coe_ne_bot _ hbot_le
  have hev_ineq : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
      xStar (x - x₀) - C * lam ^ (γ - 1) * ‖x - x₀‖ ^ γ ≤
        (f x).toReal - (f x₀).toReal + C * (1 - lam) * ‖x - x₀‖ ^ γ := by
    filter_upwards [hev_lam, Ioo_mem_nhdsGT zero_lt_one] with lam hloc ⟨hlam0, hlam1⟩
    have hpara := hf.2.2 x x₀ lam ⟨hlam0.le, hlam1.le⟩
    have hchain := hloc.trans hpara
    have hdiff : (lam • x + (1 - lam) • x₀) - x₀ = lam • (x - x₀) := by module
    rw [hdiff, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hlam0.le,
      Real.mul_rpow hlam0.le (norm_nonneg _)] at hchain
    rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hfx_top hfx_bot,
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hchain
    have hrpow : lam ^ γ = lam * lam ^ (γ - 1) := by
      have h1 : γ = 1 + (γ - 1) := by ring
      conv_lhs => rw [h1, Real.rpow_add hlam0, Real.rpow_one]
    rw [hrpow] at hchain
    have hmul : lam * (xStar (x - x₀) - C * lam ^ (γ - 1) * ‖x - x₀‖ ^ γ) ≤
        lam * ((f x).toReal - (f x₀).toReal + C * (1 - lam) * ‖x - x₀‖ ^ γ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hlam0
  have hlhs_tend : Tendsto (fun lam : ℝ ↦ xStar (x - x₀) - C * lam ^ (γ - 1) * ‖x - x₀‖ ^ γ)
      (𝓝[>] 0) (𝓝 (xStar (x - x₀))) := by
    have hrpow_tend : Tendsto (fun lam : ℝ ↦ lam ^ (γ - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun lam : ℝ ↦ lam ^ (γ - 1)) (Set.Ioi 0) 0 :=
        (Real.continuousAt_rpow_const 0 (γ - 1) (.inr (sub_pos.2 hγ).le)).continuousWithinAt
      simpa only [Real.zero_rpow (sub_ne_zero.2 hγ.ne')] using hc.tendsto
    simpa only [mul_zero, zero_mul, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul hrpow_tend).mul tendsto_const_nhds)
  have hrhs_tend : Tendsto
      (fun lam : ℝ ↦ (f x).toReal - (f x₀).toReal + C * (1 - lam) * ‖x - x₀‖ ^ γ)
      (𝓝[>] 0) (𝓝 ((f x).toReal - (f x₀).toReal + C * ‖x - x₀‖ ^ γ)) := by
    have hcont : Continuous
        (fun lam : ℝ ↦ (f x).toReal - (f x₀).toReal + C * (1 - lam) * ‖x - x₀‖ ^ γ) := by
      fun_prop
    simpa only [sub_zero, mul_one] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev_ineq
  rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hfx_top hfx_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Jourani's globalization theorem**: if `f` is `γ`-paraconvex
with `γ > 1`, then there exists `C > 0` such that
`\partial^{Loc}_{(γ, C)} f(x₀) = \partial_{(γ, C)} f(x₀)` for every `x₀ : X`. -/
theorem exists_localGammaSubdifferential_eq_global
    {γ : ℝ} (hγ : 1 < γ) {f : X → EReal} (hf : IsGammaParaconvex γ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₀ : X,
      localGammaSubdifferential γ C f x₀ = globalGammaSubdifferential γ C f x₀ :=
  let ⟨C, hC⟩ := hf.2
  ⟨C, hC.2.1, localGammaSubdifferential_eq_global_of_isGammaParaconvexWith hγ hC⟩

end GammaSubdifferential

/-! ### `1`-paraconvex example -/

section ExampleOne

/-- The `1`-paraconvex function `f(x) = ||x| - 1|` on `ℝ`. -/
def exampleOneFun (x : ℝ) : EReal := ((|(|x| - 1)| : ℝ) : EReal)

/-- Definitional unfolding of `exampleOneFun`. -/
theorem exampleOneFun_def : exampleOneFun = fun x : ℝ ↦ ((|(|x| - 1)| : ℝ) : EReal) := rfl

/-- Evaluation of `exampleOneFun`. -/
@[simp, grind =]
theorem exampleOneFun_apply (x : ℝ) : exampleOneFun x = ((|(|x| - 1)| : ℝ) : EReal) := rfl

/-- The function `f(x) = ||x| - 1|` is `(1, 2)`-paraconvex. -/
theorem exampleOneFun_isGammaParaconvexWith : IsGammaParaconvexWith 1 2 exampleOneFun := by
  refine ⟨by norm_num, by norm_num, fun x y lam hlam ↦ ?_⟩
  simp only [exampleOneFun_apply, smul_eq_mul, Real.norm_eq_abs, Real.rpow_one]
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  set z : ℝ := lam * x + (1 - lam) * y
  have h1 : |(|z| - 1)| - |(|x| - 1)| ≤ (1 - lam) * |x - y| := by
    calc |(|z| - 1)| - |(|x| - 1)|
        ≤ |(|z| - 1) - (|x| - 1)| := abs_sub_abs_le_abs_sub _ _
      _ = |(|z| - |x|)| := by ring_nf
      _ ≤ |z - x| := abs_abs_sub_abs_le_abs_sub z x
      _ = |(1 - lam) * (y - x)| := by congr 1; simp only [z]; ring
      _ = (1 - lam) * |x - y| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hlam.2), abs_sub_comm]
  have h2 : |(|z| - 1)| - |(|y| - 1)| ≤ lam * |x - y| := by
    calc |(|z| - 1)| - |(|y| - 1)|
        ≤ |(|z| - 1) - (|y| - 1)| := abs_sub_abs_le_abs_sub _ _
      _ = |(|z| - |y|)| := by ring_nf
      _ ≤ |z - y| := abs_abs_sub_abs_le_abs_sub z y
      _ = |lam * (x - y)| := by congr 1; simp only [z]; ring
      _ = lam * |x - y| := by rw [abs_mul, abs_of_nonneg hlam.1]
  have hm1 : lam * (|(|z| - 1)| - |(|x| - 1)|) ≤ lam * ((1 - lam) * |x - y|) :=
    mul_le_mul_of_nonneg_left h1 hlam.1
  have hm2 : (1 - lam) * (|(|z| - 1)| - |(|y| - 1)|) ≤ (1 - lam) * (lam * |x - y|) :=
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hlam.2)
  linarith

/-- The function `f(x) = ||x| - 1|` is `1`-paraconvex. -/
theorem exampleOneFun_isGammaParaconvex : IsGammaParaconvex 1 exampleOneFun :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 2, exampleOneFun_isGammaParaconvexWith⟩

/-- Global `(1, 2)`-subdifferential inequality at `x₀ = 0` for `f(x) = ||x| - 1|`: for every `x*
∈ [-1, 1]` and `x ∈ ℝ`,
`x* x ≤ ||x| - 1| - 1 + 2 |x|`. -/
theorem exampleOneFun_subdiff_ineq {xStar : ℝ} (hx : xStar ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    xStar * x ≤ |(|x| - 1)| - 1 + 2 * |x| := by
  have hmul : xStar * x ≤ |x| := by
    calc xStar * x ≤ |xStar * x| := le_abs_self _
      _ = |xStar| * |x| := abs_mul xStar x
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right (abs_le.2 hx) (abs_nonneg x)
      _ = |x| := one_mul _
  have habs : 1 - |x| ≤ |(|x| - 1)| := by
    simpa only [neg_sub] using neg_le_abs (|x| - 1)
  linarith

/-- Characterization of Jourani's local `(1, 2)`-subdifferential of `f(x) = ||x| - 1|` at `0`:
`x* ∈ \partial^{Loc}_{(1, 2)} f(0)` iff `x*(1) ∈ [-1, 1]`. -/
theorem mem_localGammaSubdifferential_exampleOneFun_iff {xStar : StrongDual ℝ ℝ} :
    xStar ∈ localGammaSubdifferential 1 2 exampleOneFun 0 ↔ xStar 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hlin : ∀ x : ℝ, xStar x = xStar 1 * x := fun x ↦ by
    simpa [mul_comm] using xStar.map_smul x (1 : ℝ)
  constructor
  · rintro ⟨-, -, hev⟩
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    set t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht_le1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hpos : xStar 1 ≤ 1 := by
      have h := hball (y := t) (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt)
      simp only [exampleOneFun_apply, abs_zero, zero_sub, abs_neg, abs_one, sub_zero,
        Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht_pos,
        abs_of_nonpos (sub_nonpos.2 ht_le1)] at h
      rw [hlin t, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      nlinarith
    have hneg : -1 ≤ xStar 1 := by
      have h := hball (y := -t) (by simpa [Real.dist_eq, abs_neg, abs_of_pos ht_pos] using ht_lt)
      simp only [exampleOneFun_apply, abs_zero, zero_sub, abs_neg, abs_one, sub_zero,
        Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht_pos,
        abs_of_nonpos (sub_nonpos.2 ht_le1)] at h
      rw [hlin (-t), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      nlinarith
    exact ⟨hneg, hpos⟩
  · intro hc
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Eventually.of_forall fun x ↦ ?_⟩
    simp only [exampleOneFun_apply, abs_zero, zero_sub, abs_neg, abs_one, sub_zero,
      Real.norm_eq_abs, Real.rpow_one]
    rw [hlin x, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [exampleOneFun_subdiff_ineq hc x]

/-- Image form of Jourani's local `(1, 2)`-subdifferential of `f(x) = ||x| - 1|` at `0`:
`\partial^{Loc}_{(1, 2)} f(0)` is the image of `[-1, 1]` under
`c ↦ c • id`. -/
theorem localGammaSubdifferential_exampleOneFun_eq_image :
    localGammaSubdifferential 1 2 exampleOneFun 0 =
      (fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc (-1) 1 := by
  ext xStar
  rw [mem_localGammaSubdifferential_exampleOneFun_iff]
  constructor
  · intro hx
    refine ⟨xStar 1, hx, ?_⟩
    ext
    simp
  · rintro ⟨c, hc, rfl⟩
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using hc

/-- For `f(x) = ||x| - 1|` at `x₀ = 0`, the local and global `(1, 2)`-subdifferentials coincide
even though `γ = 1`. -/
theorem localGammaSubdifferential_exampleOneFun_eq_global :
    localGammaSubdifferential 1 2 exampleOneFun 0 =
      globalGammaSubdifferential 1 2 exampleOneFun 0 := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_)
    (globalGammaSubdifferential_subset_localGammaSubdifferential 1 2 exampleOneFun 0)
  have hc : xStar 1 ∈ Set.Icc (-1 : ℝ) 1 :=
    mem_localGammaSubdifferential_exampleOneFun_iff.1 hxStar
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
  have hlin : xStar x = xStar 1 * x := by
    simpa [mul_comm] using xStar.map_smul x (1 : ℝ)
  simp only [exampleOneFun_apply, abs_zero, zero_sub, abs_neg, abs_one, sub_zero,
    Real.norm_eq_abs, Real.rpow_one]
  rw [hlin, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [exampleOneFun_subdiff_ineq hc x]

end ExampleOne

end Papers.arxiv_2211_14525

end

end
