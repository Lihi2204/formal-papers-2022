module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.StabilityDefs

/-!
# Compact, Variable-Scale, and Pointed Gromov–Hausdorff Topological Stability

This module formalizes the topological stability theorems and supporting variable-scale lemmas
from Section 4 of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for
non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo)
on canonical `Mathlib` and `PaperLib` metric carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».isTopologicallyGHStable_of_expansive_shadowing`: Arbieto–Morales
  compact Gromov–Hausdorff topological stability for two-sided expansive homeomorphisms with the
  two-sided shadowing property.
- `Papers.«arxiv-2204.06649».exists_ghApprox_semiconj_of_isTopologicallyGHStable`,
  `Papers.«arxiv-2204.06649».isTopologicallyStable_of_isCTopologicallyStable`,
  `Papers.«arxiv-2204.06649».isTopologicallyStable_of_expansive_shadowing`: compact `C^0` to
  `C^0`-Gromov–Hausdorff bridge and Walters' compact topological stability theorem.
- `Papers.«arxiv-2204.06649».exists_lipschitz_lt_sInf_ball_posContinuousMap`,
  `Papers.«arxiv-2204.06649».exists_lt_sInf_ball_posContinuousMap`: variable-scale `(1 / 3)`-
  Lipschitz infimum-convolution scale construction (`γ x < sInf (α '' ball x (γ x))`).
- `Papers.«arxiv-2204.06649».dist_lt_of_dist_lt_max_posContinuousMap`: symmetric ball-radius
  comparison criterion from `γ x < ε y` on `ball x (γ x)`.
- `Papers.«arxiv-2204.06649».exists_compact_closedBall_posContinuousMap`: existence of a strictly
  positive continuous compact-ball radius function on any locally compact metric space.
- `Papers.«arxiv-2204.06649».exists_pos_nat_le_dist_zpow_of_isCExpansiveWith`: finite-window
  orbit separation modulus for `𝒞(X)`-expansive homeomorphisms.
- `Papers.«arxiv-2204.06649».isCTopologicallyStable_of_isCExpansive_hasCShadowing`:
  Lee–Nguyen–Yang variable-scale `𝒞(X)`-topological stability on locally compact metric spaces.
- `Papers.«arxiv-2204.06649».isCTopologicallyGHStable_of_isCExpansive_hasCShadowing`,
  `Papers.«arxiv-2204.06649».isBoundedDiamPointedGHStable_of_expansive_shadowing`,
  `Papers.«arxiv-2204.06649».isBoundedDiamPointedGHStable_of_isCExpansive_hasCShadowing_compact`:
  repaired pointed Gromov–Hausdorff topological stability theorems on proper and compact metric
  spaces.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 4:
  Theorem 4.1 (L1108–1110), Lemma 4.1 (L1129–1133), Remark 4.1 (L1136–1139), Lemma 4.2
  (L1142–1145), Theorem 4.2 (L1148–1150), and Theorem 4.3 (L1164–1278).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric Dynamics
open scoped Topology ENNReal

universe u

/-! ### Semiconjugacy iteration and compact `C^0`-GH auxiliary lemmas -/

private theorem semiconj_zpow {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {h : Y → X} {g : Y ≃ₜ Y} {f : X ≃ₜ X} (hh : Function.Semiconj h g f) (n : ℤ) (q : Y) :
    h ((g ^ n) q) = (f ^ n) (h q) := by
  have hnat : ∀ m : ℕ, ∀ p : Y, h ((g ^ (m : ℤ)) p) = (f ^ (m : ℤ)) (h p) := by
    intro m
    induction m with
    | zero => intro p; simp
    | succ m ih =>
      intro p
      have hg : (g ^ ((m + 1 : ℕ) : ℤ)) p = g ((g ^ (m : ℤ)) p) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]
      have hf : (f ^ ((m + 1 : ℕ) : ℤ)) (h p) = f ((f ^ (m : ℤ)) (h p)) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]
      rw [hg, hh _, ih p, hf]
  cases n with
  | ofNat m => exact hnat m q
  | negSucc m =>
    apply (f ^ ((m + 1 : ℕ) : ℤ)).injective
    rw [← hnat (m + 1), ← Dynamics.homeomorph_zpow_add_apply,
      ← Dynamics.homeomorph_zpow_add_apply]
    have hz : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
    rw [hz, zpow_zero, zpow_zero]
    rfl

private theorem c0GHDist_set_nonempty_of_compact {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (f : X → X) (g : Y → Y) :
    {ε : ℝ | 0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
      IsGHApprox ε i ∧ IsGHApprox ε j ∧
      ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε ∧
      ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let DX := Metric.diam (univ : Set X)
  let DY := Metric.diam (univ : Set Y)
  have hDX_nn : 0 ≤ DX := Metric.diam_nonneg
  have hDY_nn : 0 ≤ DY := Metric.diam_nonneg
  let r := max DX DY + dist (f x₀) x₀ + dist (g y₀) y₀ + 1
  have hr_pos : 0 < r := by
    have : 0 ≤ max DX DY := le_max_of_le_left hDX_nn
    linarith [dist_nonneg (x := f x₀) (y := x₀), dist_nonneg (x := g y₀) (y := y₀)]
  refine ⟨r, hr_pos, fun _ ↦ y₀, fun _ ↦ x₀, ?_, ?_, ?_, ?_⟩
  · refine ⟨hr_pos, ?_, ?_⟩
    · refine (edistortionOn_le_of_forall (c := DX) fun x₁ _ x₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr ?_)
      · simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ x₁) (mem_univ x₂)
      · have : DX ≤ max DX DY := le_max_left DX DY
        linarith [dist_nonneg (x := f x₀) (y := x₀), dist_nonneg (x := g y₀) (y := y₀)]
    · ext y
      simp only [mem_univ, iff_true, epsTube_eq_biUnion_ball, mem_iUnion]
      refine ⟨y₀, ⟨x₀, rfl⟩, Metric.mem_ball.mpr ?_⟩
      have hy : dist y y₀ ≤ DY :=
        Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ y) (mem_univ y₀)
      have : DY ≤ max DX DY := le_max_right DX DY
      linarith [dist_nonneg (x := f x₀) (y := x₀), dist_nonneg (x := g y₀) (y := y₀)]
  · refine ⟨hr_pos, ?_, ?_⟩
    · refine (edistortionOn_le_of_forall (c := DY) fun y₁ _ y₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr ?_)
      · simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ y₁) (mem_univ y₂)
      · have : DY ≤ max DX DY := le_max_right DX DY
        linarith [dist_nonneg (x := f x₀) (y := x₀), dist_nonneg (x := g y₀) (y := y₀)]
    · ext x
      simp only [mem_univ, iff_true, epsTube_eq_biUnion_ball, mem_iUnion]
      refine ⟨x₀, ⟨y₀, rfl⟩, Metric.mem_ball.mpr ?_⟩
      have hx : dist x x₀ ≤ DX :=
        Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ x) (mem_univ x₀)
      have : DX ≤ max DX DY := le_max_left DX DY
      linarith [dist_nonneg (x := f x₀) (y := x₀), dist_nonneg (x := g y₀) (y := y₀)]
  · refine (ec0Dist_le_of_forall (c := dist (g y₀) y₀) fun _ ↦ le_rfl).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr ?_)
    have : 0 ≤ max DX DY := le_max_of_le_left hDX_nn
    linarith [dist_nonneg (x := f x₀) (y := x₀)]
  · refine (ec0Dist_le_of_forall (c := dist (f x₀) x₀) fun _ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr ?_)
    · exact (dist_comm x₀ (f x₀)).le
    · have : 0 ≤ max DX DY := le_max_of_le_left hDX_nn
      linarith [dist_nonneg (x := g y₀) (y := y₀)]

private theorem abs_dist_sub_dist_le {X : Type*} [PseudoMetricSpace X] (a b c d : X) :
    |dist a b - dist c d| ≤ dist a c + dist b d :=
  abs_le.mpr ⟨by linarith [dist_triangle4 c a b d, dist_comm c a],
    by linarith [dist_triangle4 a c d b, dist_comm b d]⟩

/-- On a metric space `X`, `ec0Dist f g < ENNReal.ofReal δ` (`0 < δ`) implies `c0GHDist f g < δ`
via the identity Gromov–Hausdorff approximations `i = id` and `j = id`. -/
theorem c0GHDist_lt_of_ec0Dist_lt {X : Type*} [MetricSpace X] {f g : X → X} {δ : ℝ}
    (hδ : 0 < δ) (hfg : ec0Dist f g < ENNReal.ofReal δ) : c0GHDist f g < δ := by
  have hfin : ec0Dist f g ≠ ⊤ := ne_top_of_lt hfg
  have htr : (ec0Dist f g).toReal < δ := ENNReal.toReal_lt_of_lt_ofReal hfg
  have hnn : 0 ≤ (ec0Dist f g).toReal := ENNReal.toReal_nonneg
  have hr_pos : 0 < ((ec0Dist f g).toReal + δ) / 2 := by linarith
  have hr_lt : ((ec0Dist f g).toReal + δ) / 2 < δ := by linarith
  have hpt : ∀ x : X, dist (f x) (g x) ≤ (ec0Dist f g).toReal :=
    dist_le_of_ec0Dist_le hnn (ENNReal.ofReal_toReal hfin).ge
  have hgf_r : ec0Dist g f < ENNReal.ofReal (((ec0Dist f g).toReal + δ) / 2) :=
    (ec0Dist_le_of_forall fun x ↦ dist_comm (g x) (f x) ▸ hpt x).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith))
  have hid : IsGHApprox (((ec0Dist f g).toReal + δ) / 2) (id : X → X) :=
    ⟨hr_pos, (edistortionOn_le_of_forall (c := 0) fun _ _ _ _ ↦ by simp).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr_pos), by
      ext x; simp only [mem_univ, iff_true, epsTube_eq_biUnion_ball, mem_iUnion]
      exact ⟨x, ⟨x, rfl⟩, Metric.mem_ball_self hr_pos⟩⟩
  rw [c0GHDist_def]
  exact csInf_lt_of_lt ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr_pos, id, id, hid, hid, hgf_r, hgf_r⟩ hr_lt

/-! ### Variable-scale Lemmas (Lemma 4.1, Remark 4.1, Compact-Ball Radius, Lemma 4.2) -/

/-- Variable-scale `(1 / 3)`-Lipschitz infimum-convolution construction: for any metric space `X`
and `α ∈ 𝒞(X)`, there exists a `(1 / 3)`-Lipschitz `γ ∈ 𝒞(X)` such that `2 * γ x ≤ α y` for every
`y ∈ ball x (γ x)`, and in particular `γ x < sInf (α '' ball x (γ x))`. -/
theorem exists_lipschitz_lt_sInf_ball_posContinuousMap {X : Type*} [MetricSpace X]
    (α : Dynamics.PositiveContinuousMap X) :
    ∃ γ : Dynamics.PositiveContinuousMap X,
      (∀ x₁ x₂ : X, |γ x₁ - γ x₂| ≤ (1 / 3) * dist x₁ x₂) ∧
      (∀ x : X, ∀ y ∈ Metric.ball x (γ x), 2 * γ x ≤ α y) ∧
      (∀ x : X, γ x < sInf (α '' Metric.ball x (γ x))) := by
  let s : X → ℝ := fun x ↦ ⨅ y : X, (α y + dist x y)
  have hs_bdd : ∀ x : X, BddBelow (range fun y : X ↦ α y + dist x y) := fun x ↦
    ⟨0, by rintro _ ⟨y, rfl⟩; exact add_nonneg (α.pos y).le dist_nonneg⟩
  have hs_pos : ∀ x : X, 0 < s x := fun x ↦ by
    have : Nonempty X := ⟨x⟩
    have hnhds : {y : X | α x / 2 < α y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const α.continuous).mem_nhds (half_lt_self (α.pos x))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    let c := min (α x / 2) r
    have hc_pos : 0 < c := lt_min (half_pos (α.pos x)) hr_pos
    refine hc_pos.trans_le (le_ciInf fun y ↦ ?_)
    by_cases hxy : dist x y < r
    · have hy : α x / 2 < α y := hr_ball (Metric.mem_ball.mpr (by rwa [dist_comm]))
      have : c ≤ α x / 2 := min_le_left _ _
      linarith [(dist_nonneg : 0 ≤ dist x y)]
    · have : c ≤ r := min_le_right _ _
      linarith [not_lt.mp hxy, (α.pos y).le]
  have hs_lip : ∀ x₁ x₂ : X, |s x₁ - s x₂| ≤ dist x₁ x₂ := fun x₁ x₂ ↦ by
    have : Nonempty X := ⟨x₁⟩
    have hle : ∀ a b : X, s a - s b ≤ dist a b := fun a b ↦ by
      have : s a - dist a b ≤ s b := le_ciInf fun y ↦ by
        have h1 : s a ≤ α y + dist a y := ciInf_le (hs_bdd a) y
        linarith [dist_triangle a b y]
      linarith
    exact abs_sub_le_iff.mpr ⟨hle x₁ x₂, dist_comm x₁ x₂ ▸ hle x₂ x₁⟩
  have hs_cont : Continuous s :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ by
      simpa [Real.dist_eq] using hs_lip x₁ x₂).continuous
  let γ : Dynamics.PositiveContinuousMap X :=
    ⟨⟨fun x ↦ (1 / 3) * s x, continuous_const.mul hs_cont⟩,
      fun x ↦ mul_pos (by norm_num) (hs_pos x)⟩
  have hball : ∀ x : X, ∀ y ∈ Metric.ball x (γ x), 2 * γ x ≤ α y := fun x y hy ↦ by
    have : Nonempty X := ⟨x⟩
    have hy' : dist x y < (1 / 3) * s x := by
      rw [Metric.mem_ball, dist_comm] at hy
      exact hy
    have hle : s x ≤ α y + dist x y := ciInf_le (hs_bdd x) y
    change 2 * ((1 / 3) * s x) ≤ α y
    linarith
  refine ⟨γ, fun x₁ x₂ ↦ ?_, hball, fun x ↦ ?_⟩
  · change |(1 / 3) * s x₁ - (1 / 3) * s x₂| ≤ (1 / 3) * dist x₁ x₂
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact mul_le_mul_of_nonneg_left (hs_lip x₁ x₂) (by norm_num)
  · have hne : (α '' Metric.ball x (γ x)).Nonempty :=
      ⟨α x, mem_image_of_mem α (Metric.mem_ball_self (γ.pos x))⟩
    have h2le : 2 * γ x ≤ sInf (α '' Metric.ball x (γ x)) := by
      refine le_csInf hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hball x y hy
    linarith [γ.pos x]

/-- For every `α ∈ 𝒞(X)`, there exists `γ ∈ 𝒞(X)` with `γ x < sInf (α '' ball x (γ x))` for all
`x : X`. -/
theorem exists_lt_sInf_ball_posContinuousMap {X : Type*} [MetricSpace X]
    (α : Dynamics.PositiveContinuousMap X) :
    ∃ γ : Dynamics.PositiveContinuousMap X, ∀ x : X, γ x < sInf (α '' Metric.ball x (γ x)) := by
  obtain ⟨γ, -, -, h⟩ := exists_lipschitz_lt_sInf_ball_posContinuousMap α
  exact ⟨γ, h⟩

/-- Pointwise consequence of `γ x < sInf (α '' ball x (γ x))`: for every `y ∈ ball x (γ x)`,
`γ x < α y`. -/
theorem lt_apply_of_lt_sInf_ball_posContinuousMap {X : Type*} [MetricSpace X]
    {α γ : Dynamics.PositiveContinuousMap X}
    (hγ : ∀ x : X, γ x < sInf (α '' Metric.ball x (γ x)))
    {x y : X} (hy : y ∈ Metric.ball x (γ x)) : γ x < α y := by
  refine (hγ x).trans_le (csInf_le ?_ (mem_image_of_mem α hy))
  exact ⟨0, by rintro _ ⟨z, -, rfl⟩; exact (α.pos z).le⟩

/-- Symmetric ball-radius comparison: if `γ x < ε y` for every `x : X` and `y ∈ ball x (γ x)`,
then `dist x y < max (γ x) (γ y)` implies `dist x y < ε x`. -/
theorem dist_lt_of_dist_lt_max_posContinuousMap {X : Type*} [MetricSpace X]
    {ε γ : Dynamics.PositiveContinuousMap X}
    (hγ : ∀ x : X, ∀ y ∈ Metric.ball x (γ x), γ x < ε y)
    {x y : X} (hxy : dist x y < max (γ x) (γ y)) : dist x y < ε x := by
  rcases lt_max_iff.mp hxy with hx | hy
  · exact hx.trans (hγ x x (Metric.mem_ball_self (γ.pos x)))
  · exact hy.trans (hγ y x (Metric.mem_ball.mpr hy))

/-- Every locally compact metric space `X` admits a positive continuous scale function
`αX ∈ 𝒞(X)` such that `closedBall x (αX x)` is compact for every `x : X`. -/
theorem exists_compact_closedBall_posContinuousMap (X : Type*) [MetricSpace X]
    [LocallyCompactSpace X] :
    ∃ αX : Dynamics.PositiveContinuousMap X, ∀ x : X, IsCompact (Metric.closedBall x (αX x)) := by
  let S : X → Set ℝ := fun x ↦ {r : ℝ | r ∈ Ioc (0 : ℝ) 2 ∧ IsCompact (Metric.closedBall x r)}
  have hS_bdd : ∀ x : X, BddAbove (S x) := fun x ↦ ⟨2, fun _ hr ↦ hr.1.2⟩
  have hS_ne : ∀ x : X, (S x).Nonempty := fun x ↦ by
    obtain ⟨r₀, hr₀_pos, hr₀_cpt⟩ := Metric.exists_isCompact_closedBall x
    refine ⟨min r₀ 2, ⟨lt_min hr₀_pos (by norm_num), min_le_right _ _⟩, ?_⟩
    exact hr₀_cpt.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall (min_le_left _ _))
  let R : X → ℝ := fun x ↦ sSup (S x)
  have hR_pos : ∀ x : X, 0 < R x := fun x ↦ by
    obtain ⟨r, hr⟩ := hS_ne x
    exact hr.1.1.trans_le (le_csSup (hS_bdd x) hr)
  have hR_lip : ∀ x₁ x₂ : X, |R x₁ - R x₂| ≤ dist x₁ x₂ := fun x₁ x₂ ↦ by
    have hle : ∀ a b : X, R a - R b ≤ dist a b := fun a b ↦ by
      have : R a ≤ R b + dist a b := csSup_le (hS_ne a) fun r hr ↦ by
        by_cases hab : dist a b < r
        · have hr' : r - dist a b ∈ S b := by
            refine ⟨⟨by linarith, by linarith [hr.1.2, (dist_nonneg : 0 ≤ dist a b)]⟩, ?_⟩
            refine hr.2.of_isClosed_subset Metric.isClosed_closedBall fun z hz ↦ ?_
            rw [Metric.mem_closedBall] at hz ⊢
            linarith [dist_triangle z b a, dist_comm a b]
          have := le_csSup (hS_bdd b) hr'
          linarith
        · linarith [not_lt.mp hab, hR_pos b]
      linarith
    exact abs_sub_le_iff.mpr ⟨hle x₁ x₂, dist_comm x₁ x₂ ▸ hle x₂ x₁⟩
  have hR_cont : Continuous R :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ by
      simpa [Real.dist_eq] using hR_lip x₁ x₂).continuous
  let αX : Dynamics.PositiveContinuousMap X :=
    ⟨⟨fun x ↦ (1 / 2) * R x, continuous_const.mul hR_cont⟩,
      fun x ↦ mul_pos (by norm_num) (hR_pos x)⟩
  refine ⟨αX, fun x ↦ ?_⟩
  have hlt : αX x < R x := by
    change (1 / 2) * R x < R x
    linarith [hR_pos x]
  obtain ⟨r, hrS, hαr⟩ := exists_lt_of_lt_csSup (hS_ne x) hlt
  exact hrS.2.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall hαr.le)

/-- Finite-window orbit separation modulus for a `𝒞(X)`-expansive homeomorphism `f` with scale
`e < αX`, where closed `αX`-balls are compact: for every `x₀ : X` and `lam ∈ 𝒞(X)`, there exists
`N > 0` such that `lam x₀ ≤ dist x₀ y` forces `e ((f ^ n) x₀) ≤ dist ((f ^ n) x₀) ((f ^ n) y)`
for some `|n| < N`. -/
theorem exists_pos_nat_le_dist_zpow_of_isCExpansiveWith {X : Type*} [MetricSpace X]
    {f : X ≃ₜ X} {e αX : Dynamics.PositiveContinuousMap X} (he : IsCExpansiveWith e f)
    (heα : ∀ x : X, e x < αX x) (hαX : ∀ x : X, IsCompact (Metric.closedBall x (αX x)))
    (x₀ : X) (lam : Dynamics.PositiveContinuousMap X) :
    ∃ N : ℕ, 0 < N ∧ ∀ y : X, lam x₀ ≤ dist x₀ y →
      ∃ n : ℤ, |n| < (N : ℤ) ∧ e ((f ^ n) x₀) ≤ dist ((f ^ n) x₀) ((f ^ n) y) := by
  by_contra! hcontra
  have hseq : ∀ k : ℕ, ∃ y : X, lam x₀ ≤ dist x₀ y ∧
      ∀ n : ℤ, |n| < ((k + 1 : ℕ) : ℤ) → dist ((f ^ n) x₀) ((f ^ n) y) < e ((f ^ n) x₀) :=
    fun k ↦ hcontra (k + 1) (Nat.succ_pos k)
  choose y hy_ge hy_lt using hseq
  have hy_mem : ∀ k : ℕ, y k ∈ Metric.closedBall x₀ (αX x₀) := fun k ↦ by
    have h0 : dist x₀ (y k) < e x₀ := by
      simpa using hy_lt k 0 (by simp)
    rw [Metric.mem_closedBall, dist_comm]
    exact (h0.trans (heα x₀)).le
  obtain ⟨z, -, φ, hφ_mono, hφ_tend⟩ := (hαX x₀).tendsto_subseq hy_mem
  have hz_dist : lam x₀ ≤ dist x₀ z := by
    refine ge_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hφ_tend)
      (Filter.Eventually.of_forall fun j ↦ hy_ge (φ j))
  have hz_all : ∀ n : ℤ, dist ((f ^ n) x₀) ((f ^ n) z) ≤ e ((f ^ n) x₀) := fun n ↦ by
    have hcont : Continuous fun w : X ↦ dist ((f ^ n) x₀) ((f ^ n) w) :=
      continuous_const.dist (f ^ n).continuous
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with j hj
    have h1 : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    have h2 : n.natAbs ≤ φ j := hj.trans (hφ_mono.id_le j)
    exact (hy_lt (φ j) n (by omega)).le
  have hxz : x₀ = z := he hz_all
  rw [hxz, dist_self] at hz_dist
  linarith [lam.pos z]

private theorem cTraces_unique {X : Type*} [MetricSpace X] {f : X ≃ₜ X}
    {e γ ε_bar : Dynamics.PositiveContinuousMap X} (he : IsCExpansiveWith e f)
    (hγ : ∀ z : X, ∀ w ∈ Metric.ball z (γ z), γ z < e w)
    (hε_bar : ∀ z : X, ε_bar z ≤ (1 / 4) * γ z) {ξ : ℤ → X} {p q : X}
    (hp : Dynamics.TopologicalShadows f.toEquiv ε_bar p ξ)
    (hq : Dynamics.TopologicalShadows f.toEquiv ε_bar q ξ) : p = q := by
  refine he fun n ↦ ?_
  have hlt : dist ((f ^ n) p) ((f ^ n) q) < max (γ ((f ^ n) p)) (γ ((f ^ n) q)) := by
    have hp_n := Dynamics.topologicalShadows_iff.mp hp n
    have hq_n := Dynamics.topologicalShadows_iff.mp hq n
    rw [homeomorph_toEquiv_zpow_apply] at hp_n hq_n
    have hb_p := hε_bar ((f ^ n) p)
    have hb_q := hε_bar ((f ^ n) q)
    have hm_p : γ ((f ^ n) p) ≤ max (γ ((f ^ n) p)) (γ ((f ^ n) q)) := le_max_left _ _
    have hm_q : γ ((f ^ n) q) ≤ max (γ ((f ^ n) p)) (γ ((f ^ n) q)) := le_max_right _ _
    have hm_pos : 0 < max (γ ((f ^ n) p)) (γ ((f ^ n) q)) :=
      (γ.pos ((f ^ n) p)).trans_le hm_p
    linarith [dist_triangle ((f ^ n) p) (ξ n) ((f ^ n) q), dist_comm (ξ n) ((f ^ n) q)]
  exact (dist_lt_of_dist_lt_max_posContinuousMap hγ hlt).le

private theorem exists_continuous_semiconj_cShadowing {X : Type u} [MetricSpace X]
    [LocallyCompactSpace X] {f : X ≃ₜ X} (hexp : IsCExpansive f)
    (hshad : Dynamics.HasTopologicalShadowing f.toEquiv)
    (ε_target : Dynamics.PositiveContinuousMap X) :
    ∃ δ : Dynamics.PositiveContinuousMap X,
      ∀ {Y : Type u} [MetricSpace Y] (δ₀ : ℝ), 0 < δ₀ →
        ∀ (g : Y ≃ₜ Y) (j : Y → X),
          (∀ q : Y, dist (f (j q)) (j (g q)) < δ (f (j q))) →
          (∀ q₁ q₂ : Y, dist q₁ q₂ < δ₀ → dist (j q₁) (j q₂) < dist q₁ q₂ + δ (j q₁)) →
            ∃ h : C(Y, X), Function.Semiconj h g f ∧
              ∀ q : Y, dist (h q) (j q) < (1 / 4) * ε_target (h q) := by
  obtain ⟨αX, hαX⟩ := exists_compact_closedBall_posContinuousMap X
  obtain ⟨e₀, he₀⟩ := isCExpansive_iff.mp hexp
  let e : Dynamics.PositiveContinuousMap X := (e₀.min αX).divConst 2 zero_lt_two
  have he : IsCExpansiveWith e f := fun z₁ z₂ hz ↦ he₀ fun n ↦ by
    have hle := hz n
    have hmin : min (e₀ ((f ^ n) z₁)) (αX ((f ^ n) z₁)) ≤ e₀ ((f ^ n) z₁) := min_le_left _ _
    rw [Dynamics.PositiveContinuousMap.divConst_apply,
      Dynamics.PositiveContinuousMap.min_apply] at hle
    linarith [e₀.pos ((f ^ n) z₁)]
  have heα : ∀ z : X, e z < αX z := fun z ↦ by
    have hmin : min (e₀ z) (αX z) ≤ αX z := min_le_right _ _
    rw [Dynamics.PositiveContinuousMap.divConst_apply,
      Dynamics.PositiveContinuousMap.min_apply]
    linarith [αX.pos z]
  obtain ⟨γ, hγ_lip, hγ_le, -⟩ := exists_lipschitz_lt_sInf_ball_posContinuousMap e
  have hγ : ∀ z : X, ∀ w ∈ Metric.ball z (γ z), γ z < e w := fun z w hw ↦ by
    linarith [hγ_le z w hw, γ.pos z]
  let ε_bar : Dynamics.PositiveContinuousMap X := (ε_target.min γ).divConst 4 (by norm_num)
  have hε_bar_γ : ∀ z : X, ε_bar z ≤ (1 / 4) * γ z := fun z ↦ by
    rw [Dynamics.PositiveContinuousMap.divConst_apply,
      Dynamics.PositiveContinuousMap.min_apply]
    linarith [min_le_right (ε_target z) (γ z)]
  have hε_bar_t : ∀ z : X, ε_bar z ≤ (1 / 4) * ε_target z := fun z ↦ by
    rw [Dynamics.PositiveContinuousMap.divConst_apply,
      Dynamics.PositiveContinuousMap.min_apply]
    linarith [min_le_left (ε_target z) (γ z)]
  obtain ⟨δ₁, hδ₁⟩ := Dynamics.hasTopologicalShadowing_iff.mp hshad ε_bar
  let δ : Dynamics.PositiveContinuousMap X := δ₁.min (γ.divConst 8 (by norm_num))
  refine ⟨δ, fun {Y} _ δ₀ hδ₀_pos g j hj_eqv hj_loc ↦ ?_⟩
  let ξ : Y → ℤ → X := fun q n ↦ j ((g ^ n) q)
  have hξ : ∀ q : Y, Dynamics.IsTopologicalPseudoOrbit f.toEquiv δ₁ (ξ q) := fun q ↦
    Dynamics.isTopologicalPseudoOrbit_iff.mpr fun n ↦ by
      have hstep : (g ^ (n + 1)) q = g ((g ^ n) q) := by
        rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]
      have hlt := hj_eqv ((g ^ n) q)
      have hmin : δ (f (j ((g ^ n) q))) ≤ δ₁ (f (j ((g ^ n) q))) := by
        rw [Dynamics.PositiveContinuousMap.min_apply]
        exact min_le_left _ _
      simp only [ξ, hstep]
      exact hlt.trans_le hmin
  let h_fun : Y → X := fun q ↦ Classical.choose (hδ₁ (ξ q) (hξ q))
  have hh_tr : ∀ q : Y, Dynamics.TopologicalShadows f.toEquiv ε_bar (h_fun q) (ξ q) :=
    fun q ↦ Classical.choose_spec (hδ₁ (ξ q) (hξ q))
  have hh_dist : ∀ (q : Y) (n : ℤ),
      dist ((f ^ n) (h_fun q)) (ξ q n) < ε_bar ((f ^ n) (h_fun q)) := fun q n ↦ by
    have h := Dynamics.topologicalShadows_iff.mp (hh_tr q) n
    rwa [homeomorph_toEquiv_zpow_apply] at h
  have hsemi : Function.Semiconj h_fun g f := fun q ↦
    cTraces_unique he hγ hε_bar_γ (hh_tr (g q))
      (Dynamics.topologicalShadows_iff.mpr fun n ↦ by
        rw [homeomorph_toEquiv_zpow_apply]
        have hf_step : (f ^ n) (f (h_fun q)) = (f ^ (n + 1)) (h_fun q) := by
          rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
        have hg_step : ξ (g q) n = ξ q (n + 1) := by
          simp only [ξ]; rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
        rw [hf_step, hg_step]; exact hh_dist q (n + 1))
  have hcont : Continuous h_fun := by
    rw [continuous_iff_continuousAt]
    intro q₀
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨N, -, hN⟩ := exists_pos_nat_le_dist_zpow_of_isCExpansiveWith he heα hαX
      (h_fun q₀) (Dynamics.PositiveContinuousMap.const (X := X) η hη)
    let I := Finset.Ioo (-(N : ℤ)) (N : ℤ)
    have hnhds : (⋂ n ∈ I, {q₁ : Y | dist ((g ^ n) q₀) ((g ^ n) q₁) <
        min δ₀ ((1 / 6) * γ (h_fun ((g ^ n) q₀)))}) ∈ 𝓝 q₀ :=
      (I.finite_toSet.isOpen_biInter fun n _ ↦
        isOpen_lt (continuous_const.dist (g ^ n).continuous) continuous_const).mem_nhds
        (mem_iInter₂.mpr fun n _ ↦ by
          simp only [mem_ofPred_eq, dist_self]
          exact lt_min hδ₀_pos (mul_pos (by norm_num) (γ.pos _)))
    obtain ⟨μ, hμ_pos, hμ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨μ, hμ_pos, fun {q₁} hq₁ ↦ ?_⟩
    rw [dist_comm]
    by_contra! hge
    obtain ⟨n, hn_abs, hn_ge⟩ := hN (h_fun q₁) (by
      simpa [Dynamics.PositiveContinuousMap.const_apply] using hge)
    have hgn_lt := (mem_iInter₂.mp (hμ_ball hq₁)) n (Finset.mem_Ioo.mpr (abs_lt.mp hn_abs))
    let u₀ := (g ^ n) q₀; let u₁ := (g ^ n) q₁
    let z₀ := (f ^ n) (h_fun q₀); let z₁ := (f ^ n) (h_fun q₁)
    have hz₀ : h_fun u₀ = z₀ := semiconj_zpow hsemi n q₀
    have htr₀ : dist z₀ (j u₀) < ε_bar z₀ := hh_dist q₀ n
    have htr₁ : dist z₁ (j u₁) < ε_bar z₁ := hh_dist q₁ n
    have hj_step : dist (j u₀) (j u₁) < dist u₀ u₁ + δ (j u₀) :=
      hj_loc u₀ u₁ (hgn_lt.trans_le (min_le_left _ _))
    have hδ_ju₀ : δ (j u₀) < (1 / 6) * γ z₀ := by
      have h1 : δ (j u₀) ≤ (1 / 8) * γ (j u₀) := by
        rw [Dynamics.PositiveContinuousMap.min_apply,
          Dynamics.PositiveContinuousMap.divConst_apply]
        linarith [min_le_right (δ₁ (j u₀)) (γ (j u₀) / 8)]
      have h2 : γ (j u₀) - γ z₀ ≤ (1 / 3) * dist (j u₀) z₀ := (abs_le.mp (hγ_lip (j u₀) z₀)).2
      have h3 : dist (j u₀) z₀ < (1 / 4) * γ z₀ :=
        dist_comm z₀ (j u₀) ▸ htr₀.trans_le (hε_bar_γ z₀)
      linarith [γ.pos z₀]
    have hu_γ : dist u₀ u₁ < (1 / 6) * γ z₀ := hz₀ ▸ hgn_lt.trans_le (min_le_right _ _)
    have hmax : dist z₀ z₁ < max (γ z₀) (γ z₁) := by
      have hm₀ : γ z₀ ≤ max (γ z₀) (γ z₁) := le_max_left _ _
      have hm₁ : γ z₁ ≤ max (γ z₀) (γ z₁) := le_max_right _ _
      have hm_pos : 0 < max (γ z₀) (γ z₁) := (γ.pos z₀).trans_le hm₀
      linarith [hε_bar_γ z₀, hε_bar_γ z₁, dist_triangle4 z₀ (j u₀) (j u₁) z₁, dist_comm z₁ (j u₁)]
    have hlt_e : dist z₀ z₁ < e z₀ := dist_lt_of_dist_lt_max_posContinuousMap hγ hmax
    change e z₀ ≤ dist z₀ z₁ at hn_ge
    linarith
  exact ⟨⟨h_fun, hcont⟩, hsemi, fun q ↦ by
    have h0 := hh_dist q 0
    simp only [ξ, zpow_zero, Homeomorph.one_apply] at h0
    exact h0.trans_le (hε_bar_t (h_fun q))⟩

/-- Lee–Nguyen–Yang topological stability theorem: on any locally compact metric space `X`, every
`𝒞(X)`-expansive homeomorphism with the `𝒞(X)`-shadowing property is `𝒞(X)`-topologically stable.
-/
theorem isCTopologicallyStable_of_isCExpansive_hasCShadowing {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {f : X ≃ₜ X} (hexp : IsCExpansive f)
    (hshad : Dynamics.HasTopologicalShadowing f.toEquiv) :
    IsCTopologicallyStable f := by
  rw [isCTopologicallyStable_iff]
  intro ε
  obtain ⟨δ, hδ⟩ := exists_continuous_semiconj_cShadowing hexp hshad ε
  refine ⟨δ, fun g hg ↦ ?_⟩
  obtain ⟨h, hsemi, hh⟩ := hδ 1 one_pos g id hg fun x₁ x₂ _ ↦ lt_add_of_pos_right _ (δ.pos x₁)
  exact ⟨h, hsemi, fun x ↦ (hh x).trans (by linarith [ε.pos (h x)])⟩

/-! ### Compact bridges and Theorem 4.1 (Arbieto–Morales & Walters) -/

/-- On a compact metric space, uniform two-sided shadowing implies variable-scale
`𝒞(X)`-shadowing. -/
theorem hasCShadowing_of_hasTwoSidedShadowing {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hf : Dynamics.HasTwoSidedShadowing f) :
    Dynamics.HasTopologicalShadowing f.toEquiv := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · rw [Dynamics.hasTopologicalShadowing_iff]
    intro _
    refine ⟨⟨⟨IsEmpty.elim hE, continuous_of_discreteTopology⟩, IsEmpty.elim hE⟩, fun ξ _ ↦
      False.elim (hE.false (ξ 0))⟩
  · rw [Dynamics.hasTopologicalShadowing_iff]
    intro ε
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty ε.continuous.continuousOn
    obtain ⟨δ₀, hδ₀_pos, hshad⟩ := Dynamics.hasTwoSidedShadowing_iff.mp hf (ε x₀) (ε.pos x₀)
    refine ⟨Dynamics.PositiveContinuousMap.const (X := X) δ₀ hδ₀_pos, fun ξ hξ ↦ ?_⟩
    obtain ⟨z, hz⟩ := hshad ξ (Dynamics.isTwoSidedPseudoOrbit_iff.mpr ⟨hδ₀_pos, fun n ↦ by
      have h := Dynamics.isTopologicalPseudoOrbit_iff.mp hξ n
      rwa [Dynamics.PositiveContinuousMap.const_apply] at h⟩)
    rw [Dynamics.twoSidedShadows_iff] at hz
    refine ⟨z, Dynamics.topologicalShadows_iff.mpr fun n ↦ ?_⟩
    rw [homeomorph_toEquiv_zpow_apply]
    exact (hz.2 n).trans_le (hx₀ (mem_univ ((f ^ n) z)))

/-- On a nonempty compact metric space, `𝒞(X)`-expansiveness implies uniform two-sided
expansiveness. -/
theorem IsCExpansive.isTwoSidedExpansive {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {f : X ≃ₜ X} (hf : IsCExpansive f) : Dynamics.IsTwoSidedExpansive f := by
  obtain ⟨e, he⟩ := isCExpansive_iff.mp hf
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty e.continuous.continuousOn
  rw [Dynamics.isTwoSidedExpansive_iff]
  refine ⟨e x₀ / 2, Dynamics.isTwoSidedExpansiveWith_iff.mpr ⟨half_pos (e.pos x₀), fun x y hxy ↦
    he fun n ↦ ?_⟩⟩
  have hmin : e x₀ ≤ e ((f ^ n) x) := hx₀ (mem_univ ((f ^ n) x))
  linarith [hxy n, e.pos x₀]

/-- On a compact metric space, `𝒞(X)`-topological stability implies Walters' uniform
`C^0`-topological stability. -/
theorem isTopologicallyStable_of_isCTopologicallyStable {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hf : IsCTopologicallyStable f) : IsTopologicallyStable f := by
  rw [isTopologicallyStable_iff]
  intro ε hε
  rcases isEmpty_or_nonempty X with hE | hNE
  · refine ⟨1, one_pos, fun g _ ↦ ⟨ContinuousMap.id X, ?_, fun x ↦ IsEmpty.elim hE x⟩⟩
    refine (ec0Dist_le_of_forall (c := 0) fun x ↦ IsEmpty.elim hE x).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hε
  · obtain ⟨δ, hδ⟩ := isCTopologicallyStable_iff.mp hf
      (Dynamics.PositiveContinuousMap.const (X := X) (ε / 2) (half_pos hε))
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty δ.continuous.continuousOn
    refine ⟨δ x₀, δ.pos x₀, fun g hfg ↦ ?_⟩
    have hpt : ∀ x : X, dist (f x) (g x) < δ (f x) := fun x ↦ by
      have hed : edist (f x) (g x) < ENNReal.ofReal (δ x₀) :=
        (le_iSup (fun z ↦ edist (f z) (g z)) x).trans_lt hfg
      rw [edist_dist] at hed
      exact ((ENNReal.ofReal_lt_ofReal_iff (δ.pos x₀)).mp hed).trans_le (hx₀ (mem_univ (f x)))
    obtain ⟨h, hsemi, hh⟩ := hδ g hpt
    refine ⟨h, ?_, hsemi⟩
    refine (ec0Dist_le_of_forall (c := ε / 2) fun x ↦ by
      have hx := hh x
      rw [Dynamics.PositiveContinuousMap.const_apply] at hx
      exact hx.le).trans_lt ?_
    exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε)

/-- Walters' topological stability theorem: on a compact metric space, every two-sided expansive
homeomorphism with the two-sided shadowing property is topologically stable. -/
theorem isTopologicallyStable_of_expansive_shadowing {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hexp : Dynamics.IsTwoSidedExpansive f)
    (hshad : Dynamics.HasTwoSidedShadowing f) : IsTopologicallyStable f :=
  isTopologicallyStable_of_isCTopologicallyStable
    (isCTopologicallyStable_of_isCExpansive_hasCShadowing
      (isCExpansive_of_isTwoSidedExpansive hexp) (hasCShadowing_of_hasTwoSidedShadowing hshad))

private theorem exists_continuous_semiconj_of_uniform_shadowing {X : Type u} [MetricSpace X]
    [ProperSpace X] {f : X ≃ₜ X} {e ε δ₁ : ℝ} (he : Dynamics.IsTwoSidedExpansiveWith e f)
    (hε : 0 < ε) (hδ₁_pos : 0 < δ₁)
    (hδ₁ : ∀ ξ : ℤ → X, Dynamics.IsTwoSidedPseudoOrbit f δ₁ ξ →
      ∃ z : X, Dynamics.TwoSidedShadows f (min ε e / 4) z ξ)
    {Y : Type u} [MetricSpace Y] (g : Y ≃ₜ Y) (j : Y → X)
    (hj_eqv : ∀ q : Y, dist (f (j q)) (j (g q)) < δ₁)
    (hj_lip : ∀ q₁ q₂ : Y, dist (j q₁) (j q₂) ≤ dist q₁ q₂ + e / 8) :
    ∃ h : C(Y, X), Function.Semiconj h g f ∧ ∀ q : Y, dist (h q) (j q) < min ε e / 4 := by
  have he_pos : 0 < e := (Dynamics.isTwoSidedExpansiveWith_iff.mp he).1
  have hε_bar_pos : 0 < min ε e / 4 := div_pos (lt_min hε he_pos) (by norm_num)
  have hmin_e : min ε e ≤ e := min_le_right _ _
  have huniq : ∀ {ξ : ℤ → X} {z₁ z₂ : X},
      Dynamics.TwoSidedShadows f (min ε e / 4) z₁ ξ →
      Dynamics.TwoSidedShadows f (min ε e / 4) z₂ ξ → z₁ = z₂ := by
    intro ξ z₁ z₂ hz₁ hz₂
    rw [Dynamics.twoSidedShadows_iff] at hz₁ hz₂
    refine (Dynamics.isTwoSidedExpansiveWith_iff.mp he).2 fun n ↦ ?_
    linarith [hz₁.2 n, hz₂.2 n, dist_triangle ((f ^ n) z₁) (ξ n) ((f ^ n) z₂),
      dist_comm (ξ n) ((f ^ n) z₂)]
  let ξ : Y → ℤ → X := fun q n ↦ j ((g ^ n) q)
  have hξ : ∀ q : Y, Dynamics.IsTwoSidedPseudoOrbit f δ₁ (ξ q) := fun q ↦
    Dynamics.isTwoSidedPseudoOrbit_iff.mpr ⟨hδ₁_pos, fun n ↦ by
      have hstep : (g ^ (n + 1)) q = g ((g ^ n) q) := by
        rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]
      simpa only [ξ, hstep] using hj_eqv ((g ^ n) q)⟩
  let h_fun : Y → X := fun q ↦ Classical.choose (hδ₁ (ξ q) (hξ q))
  have hh_sh : ∀ q : Y, Dynamics.TwoSidedShadows f (min ε e / 4) (h_fun q) (ξ q) :=
    fun q ↦ Classical.choose_spec (hδ₁ (ξ q) (hξ q))
  have hh_dist : ∀ (q : Y) (n : ℤ), dist ((f ^ n) (h_fun q)) (j ((g ^ n) q)) < min ε e / 4 :=
    fun q n ↦ (Dynamics.twoSidedShadows_iff.mp (hh_sh q)).2 n
  have hsemi : Function.Semiconj h_fun g f := fun q ↦
    huniq (hh_sh (g q)) (Dynamics.twoSidedShadows_iff.mpr ⟨hε_bar_pos, fun n ↦ by
      have hf_step : (f ^ n) (f (h_fun q)) = (f ^ (n + 1)) (h_fun q) := by
        rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
      have hg_step : ξ (g q) n = ξ q (n + 1) := by
        simp only [ξ]; rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
      rw [hf_step, hg_step]; exact hh_dist q (n + 1)⟩)
  have he_c : IsCExpansiveWith (Dynamics.PositiveContinuousMap.const (X := X) e he_pos) f :=
    fun z₁ z₂ hz ↦ (Dynamics.isTwoSidedExpansiveWith_iff.mp he).2 fun n ↦ by
      simpa [Dynamics.PositiveContinuousMap.const_apply] using hz n
  let αX : Dynamics.PositiveContinuousMap X :=
    Dynamics.PositiveContinuousMap.const (X := X) (e + 1) (by linarith)
  have heα : ∀ z : X, Dynamics.PositiveContinuousMap.const (X := X) e he_pos z < αX z :=
    fun _ ↦ by
      rw [Dynamics.PositiveContinuousMap.const_apply, Dynamics.PositiveContinuousMap.const_apply]
      linarith
  have hαX : ∀ z : X, IsCompact (Metric.closedBall z (αX z)) := fun z ↦ isCompact_closedBall z _
  have hcont : Continuous h_fun := by
    rw [continuous_iff_continuousAt]
    intro q₀
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨N, -, hN⟩ := exists_pos_nat_le_dist_zpow_of_isCExpansiveWith he_c heα hαX
      (h_fun q₀) (Dynamics.PositiveContinuousMap.const (X := X) η hη)
    let I := Finset.Ioo (-(N : ℤ)) (N : ℤ)
    have hnhds : (⋂ k ∈ I, {q : Y | dist ((g ^ k) q₀) ((g ^ k) q) < e / 4}) ∈ 𝓝 q₀ :=
      (I.finite_toSet.isOpen_biInter fun k _ ↦
        isOpen_lt (continuous_const.dist (g ^ k).continuous) continuous_const).mem_nhds
        (mem_iInter₂.mpr fun k _ ↦ by simp only [mem_ofPred_eq, dist_self]; linarith)
    obtain ⟨μ, hμ_pos, hμ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨μ, hμ_pos, fun {q} hq ↦ ?_⟩
    rw [dist_comm]
    by_contra! hge
    obtain ⟨k, hk_abs, hk_ge⟩ := hN (h_fun q) (by simpa using hge)
    have hgk : dist ((g ^ k) q₀) ((g ^ k) q) < e / 4 :=
      (mem_iInter₂.mp (hμ_ball hq)) k (Finset.mem_Ioo.mpr (abs_lt.mp hk_abs))
    have hjk := hj_lip ((g ^ k) q₀) ((g ^ k) q)
    have htri := dist_triangle4 ((f ^ k) (h_fun q₀)) (j ((g ^ k) q₀)) (j ((g ^ k) q))
      ((f ^ k) (h_fun q))
    have hk_ge' : e ≤ dist ((f ^ k) (h_fun q₀)) ((f ^ k) (h_fun q)) := by simpa using hk_ge
    linarith [hh_dist q₀ k, hh_dist q k, dist_comm ((f ^ k) (h_fun q)) (j ((g ^ k) q))]
  exact ⟨⟨h_fun, hcont⟩, hsemi, fun q ↦ hh_dist q 0⟩

/-- Arbieto–Morales compact Gromov–Hausdorff topological stability theorem: on a nonempty compact
metric space `X`, every two-sided expansive homeomorphism `f : X ≃ₜ X` with the two-sided
shadowing property is topologically `GH`-stable. -/
theorem isTopologicallyGHStable_of_expansive_shadowing {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X} (hexp : Dynamics.IsTwoSidedExpansive f)
    (hshad : Dynamics.HasTwoSidedShadowing f) : IsTopologicallyGHStable f := by
  rw [isTopologicallyGHStable_def]
  intro ε hε
  obtain ⟨e, he⟩ := Dynamics.isTwoSidedExpansive_iff.mp hexp
  have he_pos : 0 < e := (Dynamics.isTwoSidedExpansiveWith_iff.mp he).1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Dynamics.hasTwoSidedShadowing_iff.mp hshad (min ε e / 4)
    (div_pos (lt_min hε he_pos) (by norm_num))
  let δ := min (δ₁ / 2) (min (ε / 4) (e / 8))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₁_pos) (lt_min (div_pos hε (by norm_num)) (div_pos he_pos (by norm_num)))
  refine ⟨δ, hδ_pos, fun Y _ _ _ g hc0 ↦ ?_⟩
  rw [c0GHDist_def] at hc0
  obtain ⟨r, ⟨hr_pos, i, j, -, hj_gh, -, hjg⟩, hr_lt⟩ :=
    exists_lt_of_csInf_lt (c0GHDist_set_nonempty_of_compact f g) hc0
  rcases isGHApprox_iff.mp hj_gh with ⟨-, hj_dis, hj_cov⟩
  have hj_dist : ∀ q₁ q₂ : Y, |dist (j q₁) (j q₂) - dist q₁ q₂| ≤ r :=
    abs_dist_sub_le_of_edistortion_le hr_pos.le hj_dis.le
  have hjg_dist : ∀ q : Y, dist (j (g q)) (f (j q)) ≤ r :=
    dist_le_of_ec0Dist_le hr_pos.le hjg.le
  have hδ_δ₁ : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_e : δ ≤ e / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hmin_ε : min ε e ≤ ε := min_le_left _ _
  obtain ⟨h, hsemi, hh_close⟩ := exists_continuous_semiconj_of_uniform_shadowing he hε hδ₁_pos hδ₁
    g j (fun q ↦ by linarith [hjg_dist q, dist_comm (j (g q)) (f (j q))])
    (fun q₁ q₂ ↦ by linarith [(abs_le.mp (hj_dist q₁ q₂)).2])
  refine ⟨h, ⟨hε, ?_, ?_⟩, hsemi⟩
  · refine (edistortionOn_le_of_forall fun q₁ _ q₂ _ ↦
        (show |dist (h q₁) (h q₂) - dist q₁ q₂| ≤ 3 * ε / 4 from ?_)).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))
    have h1 := abs_dist_sub_dist_le (h q₁) (h q₂) (j q₁) (j q₂)
    have h2 := hj_dist q₁ q₂
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [hh_close q₁, hh_close q₂]
  · ext p
    simp only [mem_univ, iff_true, epsTube_eq_biUnion_ball, mem_iUnion]
    have hp_mem : p ∈ epsTube r (range j) := hj_cov ▸ mem_univ p
    rw [epsTube_eq_biUnion_ball] at hp_mem
    rcases mem_iUnion.mp hp_mem with ⟨_, hp_q⟩
    rcases mem_iUnion.mp hp_q with ⟨⟨q, rfl⟩, hp_ball⟩
    rw [Metric.mem_ball] at hp_ball
    refine ⟨h q, ⟨q, rfl⟩, Metric.mem_ball.mpr ?_⟩
    linarith [dist_triangle p (j q) (h q), dist_comm (h q) (j q), hh_close q]

/-- Specialization of compact `GH`-stability to perturbations `g : X ≃ₜ X` on the same compact
space `X`: if `IsTopologicallyGHStable f`, then every `g` within `δ` in `ec0Dist` admits a
continuous `ε`-GH-approximation semiconjugacy `h : C(X, X)`. -/
theorem exists_ghApprox_semiconj_of_isTopologicallyGHStable {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X} (hf : IsTopologicallyGHStable f) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X,
      ec0Dist (⇑f) (⇑g) < ENNReal.ofReal δ →
        ∃ h : C(X, X), IsGHApprox ε h ∧ Function.Semiconj h g f := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hf ε hε
  exact ⟨δ, hδ_pos, fun g hfg ↦ hδ X g (c0GHDist_lt_of_ec0Dist_lt hδ_pos hfg)⟩

/-! ### Theorem 4.3: Pointed Gromov–Hausdorff topological stability -/

private theorem isRelaxedPointedGHApprox_of_approx_close {Y X : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace X] {ε₀ δ₀ c : ℝ} {y : Y} {x : X} {j h : Y → X}
    (hε₀ : 0 < ε₀) (hδ₀_le : δ₀ ≤ ε₀ / 4) (hc_le : c ≤ ε₀ / 4)
    (hj : IsPointedGHApprox δ₀ y x j) (hhj : ∀ q : Y, dist (h q) (j q) < c) :
    IsRelaxedPointedGHApprox ε₀ y x h := by
  rcases isPointedGHApprox_iff.mp hj with ⟨hδ₀_pos, hjy, hj_dis, hj_cov⟩
  have hδ₀_lt_ε₀ : δ₀ < ε₀ := by linarith
  have hinv_le : 1 / ε₀ ≤ 1 / δ₀ := one_div_le_one_div_of_le hδ₀_pos hδ₀_lt_ε₀.le
  have hj_pair : ∀ {q₁ q₂ : Y}, q₁ ∈ Metric.ball y (1 / δ₀) → q₂ ∈ Metric.ball y (1 / δ₀) →
      |dist (j q₁) (j q₂) - dist q₁ q₂| ≤ δ₀ :=
    fun hq₁ hq₂ ↦ abs_dist_sub_le_of_edistortionOn_le hδ₀_pos.le hj_dis.le hq₁ hq₂
  refine ⟨hε₀, ?_, ?_, ?_⟩
  · rw [← hjy]
    linarith [hhj y]
  · refine (edistortionOn_le_of_forall fun q₁ hq₁ q₂ hq₂ ↦
        (show |dist (h q₁) (h q₂) - dist q₁ q₂| ≤ 3 * ε₀ / 4 from ?_)).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hε₀ |>.mpr (by linarith))
    have hq₁' : q₁ ∈ Metric.ball y (1 / δ₀) := Metric.ball_subset_ball hinv_le hq₁
    have hq₂' : q₂ ∈ Metric.ball y (1 / δ₀) := Metric.ball_subset_ball hinv_le hq₂
    have h1 := abs_dist_sub_dist_le (h q₁) (h q₂) (j q₁) (j q₂)
    have h2 := hj_pair hq₁' hq₂'
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [hhj q₁, hhj q₂]
  · intro p hp
    by_cases hrad : 1 / ε₀ - ε₀ ≤ 0
    · rw [Metric.ball_eq_empty.mpr hrad] at hp
      exact False.elim hp
    · push Not at hrad
      have hsub : 1 / ε₀ - ε₀ ≤ 1 / δ₀ - δ₀ := by linarith
      have hp' : p ∈ epsTube δ₀ (j '' Metric.ball y (1 / δ₀)) :=
        hj_cov (Metric.ball_subset_ball hsub hp)
      rw [epsTube_eq_biUnion_ball] at hp' ⊢
      rcases mem_iUnion.mp hp' with ⟨_, hp_q⟩
      rcases mem_iUnion.mp hp_q with ⟨⟨q, hq_ball, rfl⟩, hp_jq⟩
      rw [Metric.mem_ball] at hp hp_jq
      have hy_ball : y ∈ Metric.ball y (1 / δ₀) := Metric.mem_ball_self (one_div_pos.mpr hδ₀_pos)
      have hqy_dis := hj_pair hq_ball hy_ball
      rw [hjy] at hqy_dis
      have hqy_lt : dist q y < 1 / ε₀ := by
        have h1 : dist q y ≤ dist (j q) x + δ₀ := by linarith [(abs_le.mp hqy_dis).1]
        have h2 : dist (j q) x ≤ dist (j q) p + dist p x := dist_triangle (j q) p x
        linarith [dist_comm p (j q)]
      refine mem_iUnion.mpr ⟨h q, mem_iUnion.mpr ⟨⟨q, Metric.mem_ball.mpr hqy_lt, rfl⟩, ?_⟩⟩
      rw [Metric.mem_ball]
      linarith [dist_triangle p (j q) (h q), dist_comm (h q) (j q), hhj q]

/-- Variable-scale pointed Gromov–Hausdorff topological stability theorem: on any proper metric
space `(X, x)`, every `𝒞(X)`-expansive homeomorphism `f : X ≃ₜ X` with the `𝒞(X)`-shadowing
property satisfies `IsCTopologicallyGHStable x f`. -/
theorem isCTopologicallyGHStable_of_isCExpansive_hasCShadowing {X : Type u} [MetricSpace X]
    [ProperSpace X] (x : X) {f : X ≃ₜ X} (hexp : IsCExpansive f)
    (hshad : Dynamics.HasTopologicalShadowing f.toEquiv) :
    IsCTopologicallyGHStable x f := by
  intro ε ε₀ hε₀
  obtain ⟨δ, hδ⟩ := exists_continuous_semiconj_cShadowing hexp hshad
    (ε.min (Dynamics.PositiveContinuousMap.const (X := X) ε₀ hε₀))
  let δ₀ : ℝ := min (ε₀ / 4) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (div_pos hε₀ (by norm_num)) (by norm_num)
  refine ⟨δ, δ₀, hδ₀_pos, fun Y _ y g j hj_pgh hj_eqv hj_loc ↦ ?_⟩
  obtain ⟨h, hsemi, hh⟩ := hδ δ₀ hδ₀_pos g j hj_eqv hj_loc
  refine ⟨h, hsemi, fun q ↦ ?_,
    isRelaxedPointedGHApprox_of_approx_close hε₀ (min_le_left _ _) le_rfl hj_pgh fun q ↦ ?_⟩
  · have h1 : min (ε (h q)) ε₀ ≤ ε (h q) := min_le_left _ _
    have hq := hh q
    rw [Dynamics.PositiveContinuousMap.min_apply,
      Dynamics.PositiveContinuousMap.const_apply] at hq
    linarith [ε.pos (h q)]
  · have h1 : min (ε (h q)) ε₀ ≤ ε₀ := min_le_right _ _
    have hq := hh q
    rw [Dynamics.PositiveContinuousMap.min_apply,
      Dynamics.PositiveContinuousMap.const_apply] at hq
    linarith

/-- Bounded-diameter pointed Gromov–Hausdorff topological stability theorem: on any proper metric
space `(X, x)`, every two-sided expansive homeomorphism `f : X ≃ₜ X` with the two-sided shadowing
property satisfies `IsBoundedDiamPointedGHStable x f`. -/
theorem isBoundedDiamPointedGHStable_of_expansive_shadowing {X : Type u} [MetricSpace X]
    [ProperSpace X] (x : X) {f : X ≃ₜ X} (hexp : Dynamics.IsTwoSidedExpansive f)
    (hshad : Dynamics.HasTwoSidedShadowing f) : IsBoundedDiamPointedGHStable x f := by
  intro D hD ε hε
  obtain ⟨e, he⟩ := Dynamics.isTwoSidedExpansive_iff.mp hexp
  have he_pos : 0 < e := (Dynamics.isTwoSidedExpansiveWith_iff.mp he).1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Dynamics.hasTwoSidedShadowing_iff.mp hshad (min ε e / 4)
    (div_pos (lt_min hε he_pos) (by norm_num))
  have hD1_pos : 0 < D + 1 := by linarith
  let δ := min (δ₁ / 2) (min (ε / 4) (min (e / 8) (1 / (D + 1))))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₁_pos) (lt_min (div_pos hε (by norm_num))
      (lt_min (div_pos he_pos (by norm_num)) (one_div_pos.mpr hD1_pos)))
  refine ⟨δ, hδ_pos, fun Y _ y g hdiam hdist ↦ ?_⟩
  change (⨅ (η : ℝ) (_ : IsPointedC0GHAdmissible η x f y g), ENNReal.ofReal η) <
    ENNReal.ofReal δ at hdist
  rw [iInf_lt_iff] at hdist
  rcases hdist with ⟨η, hdist⟩
  rw [iInf_lt_iff] at hdist
  rcases hdist with ⟨hadm, hη_enn⟩
  have hη_lt : η < δ := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hη_enn
  rcases isPointedC0GHAdmissible_iff.mp hadm with ⟨hη_pos, i, j, -, hj_two, -, hjg_loc⟩
  have hj_pgh : IsPointedGHApprox η y x j := (isTwoPointedGHApprox_iff.mp hj_two).1
  have hD_lt_inv : D < 1 / η := by
    have hle : η < 1 / (D + 1) :=
      hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h1 : D + 1 < 1 / η := by
      simpa using one_div_lt_one_div_of_lt hη_pos hle
    linarith
  have hball_univ : ∀ q : Y, q ∈ Metric.ball y (1 / η) := fun q ↦
    Metric.mem_ball.mpr ((hdiam q y).trans_lt hD_lt_inv)
  have hj_dist : ∀ q₁ q₂ : Y, |dist (j q₁) (j q₂) - dist q₁ q₂| ≤ η := fun q₁ q₂ ↦
    abs_dist_sub_le_of_edistortionOn_le hη_pos.le (isPointedGHApprox_iff.mp hj_pgh).2.2.1.le
      (hball_univ q₁) (hball_univ q₂)
  have hjg_dist : ∀ q : Y, dist (j (g q)) (f (j q)) ≤ η := fun q ↦
    dist_le_of_elocalC0Dist_le hη_pos.le hjg_loc.le (hball_univ q)
  have hδ_δ₁ : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_e : δ ≤ e / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨h, hsemi, hh_close⟩ := exists_continuous_semiconj_of_uniform_shadowing he hε hδ₁_pos hδ₁
    g j (fun q ↦ by linarith [hjg_dist q, dist_comm (j (g q)) (f (j q))])
    (fun q₁ q₂ ↦ by linarith [(abs_le.mp (hj_dist q₁ q₂)).2])
  have hε_bar_ε : min ε e / 4 ≤ ε / 4 := by
    have : min ε e ≤ ε := min_le_left _ _
    linarith
  exact ⟨h, isRelaxedPointedGHApprox_of_approx_close hε (hη_lt.le.trans hδ_ε)
    hε_bar_ε hj_pgh hh_close, hsemi⟩

/-- Admissible-scale corollary of `IsBoundedDiamPointedGHStable`: an `ε`-approximating
semiconjugacy exists under `IsPointedC0GHAdmissible δ x f y g`. -/
theorem exists_semiconj_of_isBoundedDiamPointedGHStable_admissible {X : Type u} [MetricSpace X]
    {x : X} {f : X ≃ₜ X} (hf : IsBoundedDiamPointedGHStable x f) :
    ∀ D > 0, ∀ ε > 0, ∃ δ > 0,
      ∀ (Y : Type u) [MetricSpace Y] (y : Y) (g : Y ≃ₜ Y),
        (∀ q₁ q₂ : Y, dist q₁ q₂ ≤ D) →
        IsPointedC0GHAdmissible δ x f y g →
          ∃ h : C(Y, X), IsRelaxedPointedGHApprox ε y x h ∧ Function.Semiconj h g f := by
  intro D hD ε hε
  obtain ⟨δ₀, hδ₀, hstab⟩ := hf D hD ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀, fun Y _ y g hdiam hadm ↦ hstab Y y g hdiam ?_⟩
  refine (iInf₂_le (f := fun r (_ : IsPointedC0GHAdmissible r x f y g) ↦ ENNReal.ofReal r)
    (δ₀ / 2) hadm).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr (half_lt_self hδ₀)

/-- On a compact metric space `X`, `𝒞(X)`-expansiveness and the `𝒞(X)`-shadowing property imply
bounded-diameter pointed Gromov–Hausdorff topological stability at every basepoint `x : X`. -/
theorem isBoundedDiamPointedGHStable_of_isCExpansive_hasCShadowing_compact {X : Type u}
    [MetricSpace X] [CompactSpace X] (x : X) {f : X ≃ₜ X} (hexp : IsCExpansive f)
    (hshad : Dynamics.HasTopologicalShadowing f.toEquiv) : IsBoundedDiamPointedGHStable x f := by
  have : Nonempty X := ⟨x⟩
  exact isBoundedDiamPointedGHStable_of_expansive_shadowing x hexp.isTwoSidedExpansive
    (hasTwoSidedShadowing_of_hasTopologicalShadowing hshad)

end Papers.arxiv_2204_06649
