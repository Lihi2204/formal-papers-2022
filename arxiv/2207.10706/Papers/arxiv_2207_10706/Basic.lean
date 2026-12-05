module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Schwartz Space on Positive Reals

This module defines the Schwartz space $\mathcal{S}(\mathbb{R}_+)$ of smooth rapidly decreasing
functions on $(0, \infty)$ (extended by `0` on $(-\infty, 0]$), its separating family of
seminorms, its translation-invariant Fréchet metric, its locally convex topological vector space
structure, compactly supported elements in $(0, \infty)$, the dilation operators $D_x$, and a
concrete smooth compactly supported bump function on $[1, 3]$.

## Main declarations

* `Papers.arxiv_2207_10706.SchwartzPos`: smooth functions on `(0, ∞)` (vanishing on
  `(-∞, 0]`) such that `x ^ α * iteratedDeriv β f x` is bounded on `(0, ∞)` for all
  `α : ℤ` and `β : ℕ`.
* `Papers.arxiv_2207_10706.SchwartzPos.ofCompactSupportOnIoi`: constructor from a smooth
  function on `(0, ∞)` vanishing outside a compact interval `[a, b] ⊆ (0, ∞)`.
* `Papers.arxiv_2207_10706.seminorm`,
  `Papers.arxiv_2207_10706.schwartzSeminormFamily`: the countable family of Schwartz
  seminorms $p_{\alpha,\beta}(f) = \sup_{x > 0} |x^\alpha f^{(\beta)}(x)|$.
* `Papers.arxiv_2207_10706.schwartzWeight`, `Papers.arxiv_2207_10706.schwartzDist`,
  `Papers.arxiv_2207_10706.instMetricSpace`,
  `Papers.arxiv_2207_10706.instIsUniformAddGroup`: the translation-invariant Fréchet
  metric $d_{\mathcal{S}}$ on `SchwartzPos`.
* `Papers.arxiv_2207_10706.withSeminorms_schwartzSeminormFamily`,
  `Papers.arxiv_2207_10706.instContinuousSMul`,
  `Papers.arxiv_2207_10706.instLocallyConvexSpace`,
  `Papers.arxiv_2207_10706.tendsto_iff_forall_seminorm_tendsto`: identification of the
  metric topology with the locally convex topology induced by `schwartzSeminormFamily`.
* `Papers.arxiv_2207_10706.HasCompactPosSupport`,
  `Papers.arxiv_2207_10706.hasCompactPosSupport_iff_exists_Icc`: compact support in
  `(0, ∞)` and its characterization by bounded closed subintervals `[a, b]`.
* `Papers.arxiv_2207_10706.dilate`, `Papers.arxiv_2207_10706.dilatePos`,
  `Papers.arxiv_2207_10706.iteratedDeriv_dilate`,
  `Papers.arxiv_2207_10706.seminorm_dilate`: multiplicative dilation
  $D_x g(u) = g(u / x)$ for `0 < x`.
* `Papers.arxiv_2207_10706.smoothBumpOneThree`,
  `Papers.arxiv_2207_10706.instNontrivial`: smooth bump function supported in `[1, 3]`,
  witnessing nontriviality of `SchwartzPos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706v1`):

* Section 2 (Equation (1), lines 133–170):
  `Papers.arxiv_2207_10706.SchwartzPos`, `Papers.arxiv_2207_10706.seminorm`,
  `Papers.arxiv_2207_10706.schwartzSeminormFamily`,
  `Papers.arxiv_2207_10706.schwartzWeight`, `Papers.arxiv_2207_10706.schwartzDist`,
  `Papers.arxiv_2207_10706.instMetricSpace`,
  `Papers.arxiv_2207_10706.instIsUniformAddGroup`,
  `Papers.arxiv_2207_10706.withSeminorms_schwartzSeminormFamily`,
  `Papers.arxiv_2207_10706.instContinuousSMul`,
  `Papers.arxiv_2207_10706.instLocallyConvexSpace`,
  `Papers.arxiv_2207_10706.tendsto_iff_forall_seminorm_tendsto`.
* Section 2 (Theorem 7, lines 382–389):
  `Papers.arxiv_2207_10706.HasCompactPosSupport`,
  `Papers.arxiv_2207_10706.hasCompactPosSupport_iff_exists_Icc`,
  `Papers.arxiv_2207_10706.SchwartzPos.ofCompactSupportOnIoi`.
* Section 4 (Lemma 12, lines 671–684):
  `Papers.arxiv_2207_10706.dilate`, `Papers.arxiv_2207_10706.dilatePos`,
  `Papers.arxiv_2207_10706.iteratedDeriv_dilate`,
  `Papers.arxiv_2207_10706.seminorm_dilate`.
* Section 4 (Theorem 16, lines 951–958):
  `Papers.arxiv_2207_10706.smoothBumpOneThree`,
  `Papers.arxiv_2207_10706.smoothBumpOneThree_pos`,
  `Papers.arxiv_2207_10706.hasCompactPosSupport_smoothBumpOneThree`,
  `Papers.arxiv_2207_10706.instNontrivial`.
-/

public section

namespace Papers.arxiv_2207_10706

open Filter Set Topology
open scoped ContDiff NNReal Topology

/-- Smooth rapidly decreasing functions on `(0, ∞)`, extended canonically by `0` on `(-∞, 0]`. -/
structure SchwartzPos where
  /-- The underlying real-valued function on `ℝ`, extended by `0` on `(-∞, 0]`. -/
  toFun : ℝ → ℝ
  /-- Canonical extension by `0` on `(-∞, 0]`. -/
  eq_zero_of_nonpos' : ∀ ⦃x : ℝ⦄, x ≤ 0 → toFun x = 0
  /-- Infinite differentiability on `(0, ∞)`. -/
  smoothOn' : ContDiffOn ℝ (⊤ : ℕ∞) toFun (Set.Ioi 0)
  /-- Rapid decay of `x ^ α * iteratedDeriv β toFun x` on `(0, ∞)` for all `α : ℤ`, `β : ℕ`. -/
  decay' : ∀ (α : ℤ) (β : ℕ), ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β toFun x| ≤ C

namespace SchwartzPos

/-- Coercion from `SchwartzPos` to `ℝ → ℝ`. -/
instance instFunLike : FunLike SchwartzPos ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercing a `SchwartzPos` built by `SchwartzPos.mk` returns the underlying function. -/
@[simp] theorem coe_mk (f : ℝ → ℝ) (h₀ : ∀ ⦃x : ℝ⦄, x ≤ 0 → f x = 0)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0))
    (hd : ∀ (α : ℤ) (β : ℕ), ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β f x| ≤ C) :
    ⇑(SchwartzPos.mk f h₀ hs hd) = f :=
  rfl

/-- Every `f : SchwartzPos` vanishes on `(-∞, 0]`. -/
theorem eq_zero_of_nonpos (f : SchwartzPos) {x : ℝ} (hx : x ≤ 0) : f x = 0 :=
  f.eq_zero_of_nonpos' hx

/-- Every `f : SchwartzPos` vanishes at `0`. -/
@[simp]
theorem apply_zero (f : SchwartzPos) : f 0 = 0 :=
  f.eq_zero_of_nonpos le_rfl

/-- Two `SchwartzPos` functions agreeing on `(0, ∞)` are equal. -/
@[ext]
theorem ext_Ioi {f g : SchwartzPos} (h : ∀ x ∈ Set.Ioi (0 : ℝ), f x = g x) : f = g := by
  refine DFunLike.ext f g fun x ↦ ?_
  rcases le_or_gt x 0 with hx | hx
  · rw [f.eq_zero_of_nonpos hx, g.eq_zero_of_nonpos hx]
  · exact h x hx

/-- Every `f : SchwartzPos` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn (f : SchwartzPos) : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0) :=
  f.smoothOn'

/-- Every `f : SchwartzPos` is `C^∞` at every positive real number. -/
theorem contDiffAt (f : SchwartzPos) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
  f.smoothOn'.contDiffAt (isOpen_Ioi.mem_nhds hx)

/-- Every `f : SchwartzPos` is continuous on `(0, ∞)`. -/
theorem continuousOn (f : SchwartzPos) : ContinuousOn f (Set.Ioi 0) :=
  f.smoothOn'.continuousOn

/-- Every `f : SchwartzPos` is continuous at every positive real number. -/
theorem continuousAt (f : SchwartzPos) {x : ℝ} (hx : 0 < x) : ContinuousAt f x :=
  (f.contDiffAt hx).continuousAt

/-- Every `f : SchwartzPos` is differentiable at every positive real number. -/
theorem differentiableAt (f : SchwartzPos) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ f x :=
  (f.contDiffAt hx).differentiableAt (by simp)

/-- Every iterated derivative of `f : SchwartzPos` is continuous on `(0, ∞)`. -/
theorem continuousOn_iteratedDeriv (f : SchwartzPos) (β : ℕ) :
    ContinuousOn (iteratedDeriv β f) (Set.Ioi 0) := by
  refine (f.smoothOn'.continuousOn_iteratedDerivWithin (m := β) (WithTop.coe_le_coe.mpr le_top)
    (uniqueDiffOn_Ioi 0)).congr fun x hx ↦ ?_
  exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm

/-- Every iterated derivative of `f : SchwartzPos` is continuous at every positive real. -/
theorem continuousAt_iteratedDeriv (f : SchwartzPos) (β : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (iteratedDeriv β f) x :=
  (f.continuousOn_iteratedDeriv β).continuousAt (isOpen_Ioi.mem_nhds hx)

/-- At every `x > 0`, `iteratedDeriv β f` has derivative `iteratedDeriv (β + 1) f x`. -/
theorem hasDerivAt_iteratedDeriv (f : SchwartzPos) (β : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv β f) (iteratedDeriv (β + 1) f x) x := by
  have hdiffAtWithin : DifferentiableAt ℝ (iteratedDerivWithin β f (Set.Ioi 0)) x :=
    (f.smoothOn'.differentiableOn_iteratedDerivWithin (mod_cast ENat.natCast_lt_top β)
      (uniqueDiffOn_Ioi 0)).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hev : iteratedDerivWithin β f (Set.Ioi 0) =ᶠ[𝓝 x] iteratedDeriv β f := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact iteratedDerivWithin_of_isOpen isOpen_Ioi hy
  have hdiffAt : DifferentiableAt ℝ (iteratedDeriv β f) x :=
    hdiffAtWithin.congr_of_eventuallyEq hev.symm
  simpa only [← iteratedDeriv_succ] using hdiffAt.hasDerivAt

/-- Rapid decay bound with a real constant. -/
theorem decay_le (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β f x| ≤ C :=
  f.decay' α β

/-- Rapid decay bound with a strictly positive upper bound. -/
theorem decay_lt_pos (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ M > 0, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β f x| < M := by
  obtain ⟨C, hC⟩ := f.decay' α β
  refine ⟨max C 0 + 1, by positivity, fun x hx ↦ ?_⟩
  exact (hC x hx).trans_lt (lt_of_le_of_lt (le_max_left C 0) (lt_add_one _))

private theorem decay_of_compactSupportOnIoi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : ∀ x ∈ Set.Ioi (0 : ℝ), x ∉ Set.Icc a b → f x = 0)
    (α : ℤ) (β : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β f x| ≤ C := by
  let g : ℝ → ℝ := fun x ↦ |x ^ α * iteratedDeriv β f x|
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hcontDeriv : ContinuousOn (iteratedDeriv β f) (Set.Ioi 0) := by
    refine (hf.continuousOn_iteratedDerivWithin (m := β) (WithTop.coe_le_coe.mpr le_top)
      (uniqueDiffOn_Ioi 0)).congr fun x hx ↦ ?_
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm
  have hcontZpow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ioi 0) :=
    continuousOn_id.zpow₀ α fun x hx ↦ Or.inl (ne_of_gt hx)
  have hcont : ContinuousOn g (Set.Icc a b) :=
    ((hcontZpow.mul hcontDeriv).abs).mono hIcc_sub
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
  refine ⟨g x₀, fun x hx ↦ ?_⟩
  by_cases hmem : x ∈ Set.Icc a b
  · exact hx₀ hmem
  · have hopen : IsOpen (Set.Ioi (0 : ℝ) \ Set.Icc a b) := isOpen_Ioi.sdiff isClosed_Icc
    have hev : f =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hx, hmem⟩) fun y hy ↦ hsupp y hy.1 hy.2
    rw [hev.iteratedDeriv_eq β, iteratedDeriv_const_zero, mul_zero, abs_zero]
    exact abs_nonneg _

/-- Construct a `SchwartzPos` function from a function smooth on `(0, ∞)` and supported inside a
compact interval `[a, b] ⊆ (0, ∞)`, extending it by `0` on `(-∞, 0]`. -/
noncomputable def ofCompactSupportOnIoi (g : ℝ → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : ∀ x ∈ Set.Ioi (0 : ℝ), x ∉ Set.Icc a b → g x = 0) : SchwartzPos where
  toFun x := if 0 < x then g x else 0
  eq_zero_of_nonpos' _ hx := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
  smoothOn' := hg.congr fun x hx ↦ (ite_eq_left_iff (p := 0 < x)).mpr fun h ↦ absurd hx h
  decay' := by
    refine decay_of_compactSupportOnIoi
      (hg.congr fun x hx ↦ (ite_eq_left_iff (p := 0 < x)).mpr fun h ↦ absurd hx h) ha hab ?_
    intro x hx hnot
    exact (ite_eq_left_iff (p := 0 < x)).mpr (fun h ↦ absurd hx h) |>.trans (hsupp x hx hnot)

/-- Evaluation formula for `SchwartzPos.ofCompactSupportOnIoi` on all of `ℝ`. -/
theorem ofCompactSupportOnIoi_apply (g : ℝ → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : ∀ x ∈ Set.Ioi (0 : ℝ), x ∉ Set.Icc a b → g x = 0) (x : ℝ) :
    ofCompactSupportOnIoi g hg ha hab hsupp x = if 0 < x then g x else 0 := by rfl

/-- Evaluation of `SchwartzPos.ofCompactSupportOnIoi` at positive reals. -/
@[simp]
theorem ofCompactSupportOnIoi_apply_of_pos (g : ℝ → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : ∀ x ∈ Set.Ioi (0 : ℝ), x ∉ Set.Icc a b → g x = 0) {x : ℝ} (hx : 0 < x) :
    ofCompactSupportOnIoi g hg ha hab hsupp x = g x := by
  rw [ofCompactSupportOnIoi_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-! ### Vector space operations and iterated derivative linearity -/

/-- Zero element of `SchwartzPos`. -/
instance instZero : Zero SchwartzPos where
  zero :=
    { toFun := 0
      eq_zero_of_nonpos' := fun _ _ ↦ rfl
      smoothOn' := contDiffOn_const
      decay' := fun _ _ ↦ ⟨0, fun x _ ↦ by simp⟩ }

/-- `Inhabited` instance for `SchwartzPos`. -/
instance instInhabited : Inhabited SchwartzPos := ⟨0⟩

/-- Pointwise addition on `SchwartzPos`. -/
instance instAdd : Add SchwartzPos where
  add f g :=
    { toFun := f + g
      eq_zero_of_nonpos' := fun x hx ↦ by
        simp [f.eq_zero_of_nonpos hx, g.eq_zero_of_nonpos hx]
      smoothOn' := f.smoothOn'.add g.smoothOn'
      decay' := fun α β ↦ by
        obtain ⟨C₁, hC₁⟩ := f.decay_le α β
        obtain ⟨C₂, hC₂⟩ := g.decay_le α β
        refine ⟨C₁ + C₂, fun x hx ↦ ?_⟩
        rw [iteratedDeriv_add ((f.contDiffAt hx).of_le (mod_cast le_top))
          ((g.contDiffAt hx).of_le (mod_cast le_top)), mul_add]
        exact (abs_add_le _ _).trans (add_le_add (hC₁ x hx) (hC₂ x hx)) }

/-- Pointwise negation on `SchwartzPos`. -/
instance instNeg : Neg SchwartzPos where
  neg f :=
    { toFun := -f
      eq_zero_of_nonpos' := fun x hx ↦ by simp [f.eq_zero_of_nonpos hx]
      smoothOn' := f.smoothOn'.neg
      decay' := fun α β ↦ by
        obtain ⟨C, hC⟩ := f.decay_le α β
        exact ⟨C, fun x hx ↦ by simpa [iteratedDeriv_neg] using hC x hx⟩ }

/-- Pointwise subtraction on `SchwartzPos`. -/
instance instSub : Sub SchwartzPos where
  sub f g :=
    { toFun := f - g
      eq_zero_of_nonpos' := fun x hx ↦ by
        simp [f.eq_zero_of_nonpos hx, g.eq_zero_of_nonpos hx]
      smoothOn' := f.smoothOn'.sub g.smoothOn'
      decay' := fun α β ↦ by
        obtain ⟨C₁, hC₁⟩ := f.decay_le α β
        obtain ⟨C₂, hC₂⟩ := g.decay_le α β
        refine ⟨C₁ + C₂, fun x hx ↦ ?_⟩
        rw [iteratedDeriv_sub ((f.contDiffAt hx).of_le (mod_cast le_top))
          ((g.contDiffAt hx).of_le (mod_cast le_top)), mul_sub]
        exact (abs_sub_le _ 0 _).trans (by
          simpa [sub_zero, zero_sub, abs_neg] using add_le_add (hC₁ x hx) (hC₂ x hx)) }

/-- Pointwise scalar multiplication by `ℝ` on `SchwartzPos`. -/
instance instSMulReal : SMul ℝ SchwartzPos where
  smul c f :=
    { toFun := c • (f : ℝ → ℝ)
      eq_zero_of_nonpos' := fun x hx ↦ by simp [f.eq_zero_of_nonpos hx]
      smoothOn' := f.smoothOn'.const_smul c
      decay' := fun α β ↦ by
        obtain ⟨C, hC⟩ := f.decay_le α β
        refine ⟨|c| * C, fun x hx ↦ ?_⟩
        rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_left_comm, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg c) }

/-- Pointwise scalar multiplication by `ℕ` on `SchwartzPos`. -/
instance instSMulNat : SMul ℕ SchwartzPos where
  smul n f :=
    { toFun := n • (f : ℝ → ℝ)
      eq_zero_of_nonpos' := fun x hx ↦ by simp [f.eq_zero_of_nonpos hx]
      smoothOn' := by
        have heq : (fun y ↦ (n : ℝ) • f y) = n • (f : ℝ → ℝ) :=
          funext fun y ↦ Nat.cast_smul_eq_nsmul ℝ n (f y)
        exact heq ▸ f.smoothOn'.const_smul (n : ℝ)
      decay' := fun α β ↦ by
        obtain ⟨C, hC⟩ := f.decay_le α β
        refine ⟨(n : ℝ) * C, fun x hx ↦ ?_⟩
        have heq : n • (f : ℝ → ℝ) = (n : ℝ) • (f : ℝ → ℝ) :=
          funext fun y ↦ (Nat.cast_smul_eq_nsmul ℝ n (f y)).symm
        rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul, mul_left_comm, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left (hC x hx) (Nat.cast_nonneg n) }

/-- Pointwise scalar multiplication by `ℤ` on `SchwartzPos`. -/
instance instSMulInt : SMul ℤ SchwartzPos where
  smul n f :=
    { toFun := n • (f : ℝ → ℝ)
      eq_zero_of_nonpos' := fun x hx ↦ by simp [f.eq_zero_of_nonpos hx]
      smoothOn' := by
        have heq : (fun y ↦ (n : ℝ) • f y) = n • (f : ℝ → ℝ) :=
          funext fun y ↦ Int.cast_smul_eq_zsmul ℝ n (f y)
        exact heq ▸ f.smoothOn'.const_smul (n : ℝ)
      decay' := fun α β ↦ by
        obtain ⟨C, hC⟩ := f.decay_le α β
        refine ⟨|(n : ℝ)| * C, fun x hx ↦ ?_⟩
        have heq : n • (f : ℝ → ℝ) = (n : ℝ) • (f : ℝ → ℝ) :=
          funext fun y ↦ (Int.cast_smul_eq_zsmul ℝ n (f y)).symm
        rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul, mul_left_comm, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg (n : ℝ)) }

/-- Additive commutative group structure on `SchwartzPos`. -/
instance instAddCommGroup : AddCommGroup SchwartzPos :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `SchwartzPos`. -/
instance instModule : Module ℝ SchwartzPos :=
  Function.Injective.module ℝ
    ({ toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      SchwartzPos →+ (ℝ → ℝ))
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Pointwise evaluation of `0 : SchwartzPos`. -/
@[simp] theorem zero_apply (x : ℝ) : (0 : SchwartzPos) x = 0 := rfl

/-- Pointwise evaluation of addition in `SchwartzPos`. -/
@[simp] theorem add_apply (f g : SchwartzPos) (x : ℝ) : (f + g) x = f x + g x := rfl

/-- Pointwise evaluation of negation in `SchwartzPos`. -/
@[simp] theorem neg_apply (f : SchwartzPos) (x : ℝ) : (-f) x = -f x := rfl

/-- Pointwise evaluation of subtraction in `SchwartzPos`. -/
@[simp] theorem sub_apply (f g : SchwartzPos) (x : ℝ) : (f - g) x = f x - g x := rfl

/-- Pointwise evaluation of real scalar multiplication in `SchwartzPos`. -/
@[simp] theorem smul_apply (c : ℝ) (f : SchwartzPos) (x : ℝ) : (c • f) x = c * f x := rfl

/-- Pointwise evaluation of finite sums in `SchwartzPos`. -/
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SchwartzPos) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Additivity of `iteratedDeriv` on `Set.Ioi (0 : ℝ)` for elements of `SchwartzPos`. -/
theorem iteratedDeriv_add_apply (f g : SchwartzPos) (β : ℕ) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    iteratedDeriv β (f + g) x = iteratedDeriv β f x + iteratedDeriv β g x :=
  iteratedDeriv_add ((f.contDiffAt hx).of_le (mod_cast le_top))
    ((g.contDiffAt hx).of_le (mod_cast le_top))

/-- Negation equivariance of `iteratedDeriv` for elements of `SchwartzPos`. -/
theorem iteratedDeriv_neg_apply (f : SchwartzPos) (β : ℕ) (x : ℝ) :
    iteratedDeriv β (-f) x = -iteratedDeriv β f x :=
  iteratedDeriv_neg β f x

/-- Subtraction linearity of `iteratedDeriv` on `Set.Ioi (0 : ℝ)` for elements of `SchwartzPos`. -/
theorem iteratedDeriv_sub_apply (f g : SchwartzPos) (β : ℕ) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    iteratedDeriv β (f - g) x = iteratedDeriv β f x - iteratedDeriv β g x :=
  iteratedDeriv_sub ((f.contDiffAt hx).of_le (mod_cast le_top))
    ((g.contDiffAt hx).of_le (mod_cast le_top))

/-- Scalar multiplication equivariance of `iteratedDeriv` for elements of `SchwartzPos`. -/
theorem iteratedDeriv_smul_apply (c : ℝ) (f : SchwartzPos) (β : ℕ) (x : ℝ) :
    iteratedDeriv β (c • f) x = c * iteratedDeriv β f x :=
  iteratedDeriv_const_smul_field c (f : ℝ → ℝ)

end SchwartzPos

/-! ### Separating family of seminorms -/

private noncomputable def seminormAux (α : ℤ) (β : ℕ) (f : SchwartzPos) : ℝ :=
  sSup ((fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x|) '' Set.Ioi 0)

/-- The set of weighted derivative magnitudes defining `seminorm α β f` is nonempty. -/
theorem nonempty_seminormSet (α : ℤ) (β : ℕ) (f : SchwartzPos) :
    ((fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x|) '' Set.Ioi 0).Nonempty :=
  ⟨_, 1, zero_lt_one, rfl⟩

/-- The set of weighted derivative magnitudes defining `seminorm α β f` is bounded above. -/
theorem bddAbove_seminormSet (α : ℤ) (β : ℕ) (f : SchwartzPos) :
    BddAbove ((fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x|) '' Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := f.decay_le α β
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hC x hx

private theorem seminormAux_nonneg (α : ℤ) (β : ℕ) (f : SchwartzPos) :
    0 ≤ seminormAux α β f :=
  (abs_nonneg _).trans (le_csSup (bddAbove_seminormSet α β f) ⟨1, zero_lt_one, rfl⟩)

private theorem seminormAux_zero (α : ℤ) (β : ℕ) : seminormAux α β 0 = 0 := by
  refine le_antisymm (csSup_le (nonempty_seminormSet α β 0) ?_) (seminormAux_nonneg α β 0)
  rintro _ ⟨x, _, rfl⟩
  have h0 : (⇑(0 : SchwartzPos)) = (0 : ℝ → ℝ) := funext SchwartzPos.zero_apply
  simp [h0]

private theorem seminormAux_add_le (α : ℤ) (β : ℕ) (f g : SchwartzPos) :
    seminormAux α β (f + g) ≤ seminormAux α β f + seminormAux α β g := by
  refine csSup_le (nonempty_seminormSet α β (f + g)) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [SchwartzPos.iteratedDeriv_add_apply f g β hx, mul_add]
  have hf := le_csSup (bddAbove_seminormSet α β f) ⟨x, hx, rfl⟩
  have hg := le_csSup (bddAbove_seminormSet α β g) ⟨x, hx, rfl⟩
  exact (abs_add_le _ _).trans (add_le_add hf hg)

private theorem seminormAux_smul_le (α : ℤ) (β : ℕ) (c : ℝ) (f : SchwartzPos) :
    seminormAux α β (c • f) ≤ ‖c‖ * seminormAux α β f := by
  refine csSup_le (nonempty_seminormSet α β (c • f)) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [SchwartzPos.iteratedDeriv_smul_apply, mul_left_comm, abs_mul, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_seminormSet α β f) ⟨x, hx, rfl⟩) (norm_nonneg c)

/-- The `(α, β)`-th Schwartz seminorm `f ↦ sSup_{x > 0} |x ^ α * iteratedDeriv β f x|` on
`SchwartzPos`. -/
noncomputable def seminorm (α : ℤ) (β : ℕ) : Seminorm ℝ SchwartzPos :=
  Seminorm.ofSMulLE (seminormAux α β) (seminormAux_zero α β) (seminormAux_add_le α β)
    (seminormAux_smul_le α β)

/-- Unfolding formula for `Papers.arxiv_2207_10706.seminorm`. -/
theorem seminorm_def (α : ℤ) (β : ℕ) (f : SchwartzPos) :
    seminorm α β f = sSup ((fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x|) '' Set.Ioi 0) := by rfl

/-- Every weighted derivative magnitude on `(0, ∞)` is bounded by `seminorm α β f`. -/
theorem le_seminorm (α : ℤ) (β : ℕ) (f : SchwartzPos) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    |x ^ α * iteratedDeriv β f x| ≤ seminorm α β f := by
  rw [seminorm_def]
  exact le_csSup (bddAbove_seminormSet α β f) ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `seminorm α β f`. -/
theorem seminorm_le_iff (α : ℤ) (β : ℕ) (f : SchwartzPos) (C : ℝ) :
    seminorm α β f ≤ C ↔ ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β f x| ≤ C := by
  rw [seminorm_def, csSup_le_iff (bddAbove_seminormSet α β f) (nonempty_seminormSet α β f)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- Nonnegativity of `seminorm α β f`. -/
theorem seminorm_nonneg (α : ℤ) (β : ℕ) (f : SchwartzPos) : 0 ≤ seminorm α β f :=
  apply_nonneg (seminorm α β) f

/-- The family of seminorms `seminorm α β` separates points on `SchwartzPos`. -/
theorem seminorm_separating {f : SchwartzPos} (h : ∀ (α : ℤ) (β : ℕ), seminorm α β f = 0) :
    f = 0 := by
  ext x hx
  have hle : |f x| ≤ seminorm 0 0 f := by
    simpa only [zpow_zero, one_mul, iteratedDeriv_zero] using le_seminorm 0 0 f hx
  rw [h 0 0] at hle
  simpa only [abs_nonpos_iff, SchwartzPos.zero_apply] using hle

/-- The countable family of Schwartz seminorms indexed by `ℤ × ℕ`. -/
noncomputable def schwartzSeminormFamily : SeminormFamily ℝ SchwartzPos (ℤ × ℕ) :=
  fun k ↦ seminorm k.1 k.2

/-- Defining equation for `Papers.arxiv_2207_10706.schwartzSeminormFamily`. -/
theorem schwartzSeminormFamily_def : schwartzSeminormFamily = fun k ↦ seminorm k.1 k.2 := by rfl

/-- Evaluation of `schwartzSeminormFamily` at an index pair `k : ℤ × ℕ`. -/
@[simp]
theorem schwartzSeminormFamily_apply (k : ℤ × ℕ) :
    schwartzSeminormFamily k = seminorm k.1 k.2 := by rfl

/-! ### Translation-invariant Fréchet metric and locally convex topology -/

/-- Dyadic weight `2 ^ (-(|α| + β))` for the Fréchet metric on `SchwartzPos`. -/
noncomputable def schwartzWeight (k : ℤ × ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k.1.natAbs + k.2)

/-- Unfolding formula for `Papers.arxiv_2207_10706.schwartzWeight`. -/
theorem schwartzWeight_def (k : ℤ × ℕ) :
    schwartzWeight k = (2 : ℝ)⁻¹ ^ (k.1.natAbs + k.2) := by rfl

/-- Positivity of `schwartzWeight k`. -/
theorem schwartzWeight_pos (k : ℤ × ℕ) : 0 < schwartzWeight k := by
  rw [schwartzWeight_def]
  positivity

/-- The dyadic weights `schwartzWeight` are summable over `ℤ × ℕ`. -/
theorem summable_schwartzWeight : Summable schwartzWeight := by
  have hnat : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
    simpa [one_div] using summable_geometric_two
  have hint : Summable (fun α : ℤ ↦ (2 : ℝ)⁻¹ ^ α.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa [Int.natAbs_natCast, Int.natAbs_neg] using And.intro hnat hnat
  have hprod : Summable (fun k : ℤ × ℕ ↦ (2 : ℝ)⁻¹ ^ k.1.natAbs * (2 : ℝ)⁻¹ ^ k.2) :=
    hint.mul_of_nonneg hnat (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  convert hprod using 1
  ext k
  rw [schwartzWeight_def, pow_add]

/-- Translation-invariant Fréchet metric
`d(f, g) = ∑' k, 2^-(|α|+β) * p(f - g) / (1 + p(f - g))`. -/
noncomputable def schwartzDist (f g : SchwartzPos) : ℝ :=
  ∑' k : ℤ × ℕ,
    schwartzWeight k * (seminorm k.1 k.2 (f - g) / (1 + seminorm k.1 k.2 (f - g)))

/-- Unfolding formula for `Papers.arxiv_2207_10706.schwartzDist`. -/
theorem schwartzDist_def (f g : SchwartzPos) :
    schwartzDist f g = ∑' k : ℤ × ℕ,
      schwartzWeight k * (seminorm k.1 k.2 (f - g) / (1 + seminorm k.1 k.2 (f - g))) := by rfl

/-- Summability of the defining series of `schwartzDist f g`. -/
theorem summable_schwartzDistTerm (f g : SchwartzPos) :
    Summable (fun k : ℤ × ℕ ↦
      schwartzWeight k * (seminorm k.1 k.2 (f - g) / (1 + seminorm k.1 k.2 (f - g)))) := by
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg (schwartzWeight_pos k).le
      (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg k.1 k.2 (f - g)])))
    (fun k ↦ ?_) summable_schwartzWeight
  have hfrac : seminorm k.1 k.2 (f - g) / (1 + seminorm k.1 k.2 (f - g)) ≤ 1 :=
    (div_le_one (by linarith [seminorm_nonneg k.1 k.2 (f - g)])).mpr
      (by linarith [seminorm_nonneg k.1 k.2 (f - g)])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac (schwartzWeight_pos k).le

private theorem div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private theorem div_one_add_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) < b / (1 + b) ↔ a < b := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; constructor <;> intro h <;> nlinarith

private theorem div_one_add_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
    (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

/-- Self-distance vanishes for `schwartzDist`. -/
theorem schwartzDist_self (f : SchwartzPos) : schwartzDist f f = 0 := by simp [schwartzDist_def]

/-- Symmetry of `schwartzDist`. -/
theorem schwartzDist_comm (f g : SchwartzPos) : schwartzDist f g = schwartzDist g f := by
  simp only [schwartzDist_def]; congr 1 with k; rw [← neg_sub g f, map_neg_eq_map]

/-- Triangle inequality for `schwartzDist`. -/
theorem schwartzDist_triangle (f g h : SchwartzPos) :
    schwartzDist f h ≤ schwartzDist f g + schwartzDist g h := by
  rw [schwartzDist_def, schwartzDist_def, schwartzDist_def,
    ← (summable_schwartzDistTerm f g).tsum_add (summable_schwartzDistTerm g h)]
  refine (summable_schwartzDistTerm f h).tsum_le_tsum (fun k ↦ ?_)
    ((summable_schwartzDistTerm f g).add (summable_schwartzDistTerm g h))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (schwartzWeight_pos k).le
  have htri : seminorm k.1 k.2 (f - h) ≤ seminorm k.1 k.2 (f - g) + seminorm k.1 k.2 (g - h) := by
    simpa [sub_add_sub_cancel] using map_add_le_add (seminorm k.1 k.2) (f - g) (g - h)
  exact (div_one_add_mono (seminorm_nonneg k.1 k.2 (f - h)) htri).trans
    (div_one_add_add_le (seminorm_nonneg k.1 k.2 (f - g)) (seminorm_nonneg k.1 k.2 (g - h)))

/-- Zero `schwartzDist` implies equality. -/
theorem eq_of_schwartzDist_eq_zero {f g : SchwartzPos} (h : schwartzDist f g = 0) : f = g := by
  refine sub_eq_zero.mp (seminorm_separating fun α β ↦ ?_)
  have hnonneg : ∀ j : ℤ × ℕ, j ≠ (α, β) →
      0 ≤ schwartzWeight j * (seminorm j.1 j.2 (f - g) / (1 + seminorm j.1 j.2 (f - g))) :=
    fun j _ ↦ mul_nonneg (schwartzWeight_pos j).le
      (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg j.1 j.2 (f - g)]))
  have hle := (summable_schwartzDistTerm f g).le_tsum (α, β) hnonneg
  rw [← schwartzDist_def, h] at hle
  have hterm0 : schwartzWeight (α, β) *
      (seminorm α β (f - g) / (1 + seminorm α β (f - g))) = 0 :=
    le_antisymm hle (mul_nonneg (schwartzWeight_pos (α, β)).le
      (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg α β (f - g)])))
  rcases mul_eq_zero.mp hterm0 with hw0 | hdiv0
  · exact absurd hw0 (schwartzWeight_pos (α, β)).ne'
  · rcases div_eq_zero_iff.mp hdiv0 with h0 | hden0
    · exact h0
    · exact absurd hden0 (by linarith [seminorm_nonneg α β (f - g)])

/-- Translation invariance of `schwartzDist`. -/
theorem schwartzDist_add_right (f g h : SchwartzPos) :
    schwartzDist (f + h) (g + h) = schwartzDist f g := by
  simp only [schwartzDist_def, add_sub_add_right_eq_sub]

/-- Nonnegativity of `schwartzDist`. -/
theorem schwartzDist_nonneg (f g : SchwartzPos) : 0 ≤ schwartzDist f g := by
  rw [schwartzDist_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (schwartzWeight_pos k).le
    (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg k.1 k.2 (f - g)]))

/-- Metric space structure on `SchwartzPos` defined by `schwartzDist`. -/
noncomputable instance instMetricSpace : MetricSpace SchwartzPos where
  dist := schwartzDist
  dist_self := schwartzDist_self
  dist_comm := schwartzDist_comm
  dist_triangle := schwartzDist_triangle
  eq_of_dist_eq_zero := eq_of_schwartzDist_eq_zero

/-- The distance on `SchwartzPos` is definitionally `schwartzDist`. -/
theorem dist_eq (f g : SchwartzPos) : dist f g = schwartzDist f g := by rfl

/-- `SchwartzPos` is a uniform additive group under the translation-invariant Fréchet metric. -/
instance instIsUniformAddGroup : IsUniformAddGroup SchwartzPos := by
  refine ⟨Metric.uniformContinuous_iff.2 fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ ?_⟩⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  have hsub : dist (p.1 - p.2) (q.1 - q.2) = dist (p.1 - q.1) (p.2 - q.2) := by
    simp only [dist_eq, schwartzDist_def]; congr 1 with k
    rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel]
  have h3 : dist (p.1 - q.1) 0 = dist p.1 q.1 := by
    simpa only [dist_eq, zero_add, sub_add_cancel] using
      (schwartzDist_add_right (p.1 - q.1) 0 q.1).symm
  have h4 : dist 0 (p.2 - q.2) = dist p.2 q.2 := by
    rw [dist_comm]
    simpa only [dist_eq, zero_add, sub_add_cancel] using
      (schwartzDist_add_right (p.2 - q.2) 0 q.2).symm
  linarith [dist_triangle (p.1 - q.1) 0 (p.2 - q.2)]

/-- The metric topology on `SchwartzPos` coincides with the locally convex topology generated by
`schwartzSeminormFamily`. -/
theorem withSeminorms_schwartzSeminormFamily : WithSeminorms schwartzSeminormFamily := by
  refine schwartzSeminormFamily.withSeminorms_of_hasBasis ?_
  refine Metric.nhds_basis_ball.to_hasBasis (fun ε hε ↦ ?_) (fun U hU ↦ ?_)
  · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp summable_schwartzWeight.hasSum (ε / 2) (half_pos hε)
    have htail : ∑' k : ↥(K : Set (ℤ × ℕ))ᶜ, schwartzWeight k.1 < ε / 2 := by
      have hsum := summable_schwartzWeight.sum_add_tsum_compl (s := K)
      have hdistK := hK K le_rfl
      rw [Real.dist_eq, abs_lt] at hdistK; linarith
    let δ : ℝ := ε / (2 * ((K.card : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    refine ⟨(K.sup schwartzSeminormFamily).ball 0 δ,
      schwartzSeminormFamily.basisSets_mem K hδ, fun f hf ↦ ?_⟩
    change f ∈ (K.sup schwartzSeminormFamily).ball 0 δ at hf
    rw [Seminorm.mem_ball_zero] at hf
    rw [Metric.mem_ball, dist_eq, schwartzDist_def]
    simp only [sub_zero]
    have hdecomp := (summable_schwartzDistTerm f 0).sum_add_tsum_compl (s := K)
    simp only [sub_zero] at hdecomp
    rw [← hdecomp]
    have hhead : ∑ k ∈ K, schwartzWeight k *
        (seminorm k.1 k.2 f / (1 + seminorm k.1 k.2 f)) ≤ (K.card : ℝ) * δ := by
      calc
        ∑ k ∈ K, schwartzWeight k * (seminorm k.1 k.2 f / (1 + seminorm k.1 k.2 f))
            ≤ ∑ _k ∈ K, δ := Finset.sum_le_sum fun k hk ↦ by
          have hw1 : schwartzWeight k ≤ 1 := by
            rw [schwartzWeight_def]; exact pow_le_one₀ (by positivity) (by norm_num)
          have hpk : seminorm k.1 k.2 f < δ :=
            (Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily) hk) f).trans_lt hf
          have hfrac : seminorm k.1 k.2 f / (1 + seminorm k.1 k.2 f) ≤ δ :=
            ((div_le_iff₀ (by linarith [seminorm_nonneg k.1 k.2 f])).2
              (le_mul_of_one_le_right (seminorm_nonneg _ _ _)
                (by linarith [seminorm_nonneg k.1 k.2 f]))).trans hpk.le
          simpa only [one_mul] using mul_le_mul hw1 hfrac
            (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg k.1 k.2 f]))
            zero_le_one
        _ = (K.card : ℝ) * δ := by simp
    have hs_term :
        Summable (fun k : ↥(K : Set (ℤ × ℕ))ᶜ ↦
          schwartzWeight k.1 * (seminorm k.1.1 k.1.2 f / (1 + seminorm k.1.1 k.1.2 f))) := by
      have hs0 := (summable_schwartzDistTerm f 0).comp_injective
        (Subtype.val_injective : Function.Injective (Subtype.val : ↥(K : Set (ℤ × ℕ))ᶜ → ℤ × ℕ))
      simpa only [Function.comp_def, sub_zero] using hs0
    have htail_le :
        ∑' k : ↥(K : Set (ℤ × ℕ))ᶜ, schwartzWeight k.1 *
          (seminorm k.1.1 k.1.2 f / (1 + seminorm k.1.1 k.1.2 f)) ≤
        ∑' k : ↥(K : Set (ℤ × ℕ))ᶜ, schwartzWeight k.1 := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_term
        (summable_schwartzWeight.comp_injective Subtype.val_injective)
      have hfrac : seminorm k.1.1 k.1.2 f / (1 + seminorm k.1.1 k.1.2 f) ≤ 1 :=
        (div_le_one (by linarith [seminorm_nonneg k.1.1 k.1.2 f])).mpr
          (by linarith [seminorm_nonneg k.1.1 k.1.2 f])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac (schwartzWeight_pos k.1).le
    have hhead_lt : (K.card : ℝ) * δ < ε / 2 := by
      dsimp only [δ]; rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    linarith
  · obtain ⟨s, r, hr, rfl⟩ := schwartzSeminormFamily.basisSets_iff.mp hU
    by_cases hs : s.Nonempty
    · let m : ℝ := s.inf' hs (fun k ↦ schwartzWeight k * (r / (1 + r)))
      have hm : 0 < m := (Finset.lt_inf'_iff hs).mpr fun k _ ↦
        mul_pos (schwartzWeight_pos k) (div_pos hr (by linarith))
      refine ⟨m, hm, fun f hf ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq] at hf
      change f ∈ (s.sup schwartzSeminormFamily).ball 0 r
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
      have hterm_le : schwartzWeight k *
          (seminorm k.1 k.2 f / (1 + seminorm k.1 k.2 f)) ≤ schwartzDist f 0 := by
        rw [schwartzDist_def]
        have hsub0 : ∀ j : ℤ × ℕ, j ≠ k →
            0 ≤ schwartzWeight j *
              (seminorm j.1 j.2 (f - 0) / (1 + seminorm j.1 j.2 (f - 0))) :=
          fun j _ ↦ mul_nonneg (schwartzWeight_pos j).le
            (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg j.1 j.2 (f - 0)]))
        simpa only [sub_zero] using (summable_schwartzDistTerm f 0).le_tsum k hsub0
      have hmul_lt := hterm_le.trans_lt (hf.trans_le (Finset.inf'_le _ hk))
      exact (div_one_add_lt_iff (seminorm_nonneg k.1 k.2 f) hr.le).mp
        (lt_of_mul_lt_mul_left hmul_lt (schwartzWeight_pos k).le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨1, zero_lt_one, fun f _ ↦ by simp [Seminorm.bot_eq_zero, hr]⟩

/-- Scalar multiplication on `SchwartzPos` is jointly continuous. -/
instance instContinuousSMul : ContinuousSMul ℝ SchwartzPos :=
  withSeminorms_schwartzSeminormFamily.continuousSMul

/-- `SchwartzPos` is a locally convex topological vector space over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ SchwartzPos :=
  withSeminorms_schwartzSeminormFamily.toLocallyConvexSpace

/-- Filter convergence in `SchwartzPos` is equivalent to convergence in every Schwartz seminorm. -/
theorem tendsto_iff_forall_seminorm_tendsto {ι : Type*} {l : Filter ι}
    (u : ι → SchwartzPos) (f : SchwartzPos) :
    Tendsto u l (𝓝 f) ↔
      ∀ (α : ℤ) (β : ℕ), Tendsto (fun n ↦ seminorm α β (u n - f)) l (𝓝 0) := by
  rw [withSeminorms_schwartzSeminormFamily.tendsto_nhds u f]
  simp only [Prod.forall, Metric.tendsto_nhds, Real.dist_eq, sub_zero]
  refine forall₂_congr fun α β ↦ forall₂_congr fun ε hε ↦ ?_
  refine Filter.eventually_congr (Eventually.of_forall fun n ↦ ?_)
  rw [schwartzSeminormFamily_apply (α, β), abs_of_nonneg (seminorm_nonneg α β (u n - f))]

/-! ### Compactly supported Schwartz functions on `(0, ∞)` -/

/-- A `SchwartzPos` function has compact positive support if its restriction to `Set.Ioi (0 : ℝ)`
has compact support in `(0, ∞)`. -/
def HasCompactPosSupport (f : SchwartzPos) : Prop :=
  HasCompactSupport (fun x : Set.Ioi (0 : ℝ) ↦ f x.1)

/-- Unfolding characterization of `Papers.arxiv_2207_10706.HasCompactPosSupport`. -/
theorem hasCompactPosSupport_def (f : SchwartzPos) :
    HasCompactPosSupport f ↔ HasCompactSupport (fun x : Set.Ioi (0 : ℝ) ↦ f x.1) := by rfl

/-- `HasCompactPosSupport f` holds iff `f` vanishes outside some compact subinterval
`[a, b] ⊆ (0, ∞)`. -/
theorem hasCompactPosSupport_iff_exists_Icc (f : SchwartzPos) :
    HasCompactPosSupport f ↔ ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x, x ∉ Set.Icc a b → f x = 0 := by
  constructor
  · intro hf
    let g : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ f x.1
    let K : Set ℝ := Subtype.val '' tsupport g
    have hKcompact : IsCompact K := hf.isCompact.image continuous_subtype_val
    by_cases hKne : K.Nonempty
    · have hKsub : K ⊆ Set.Ioi (0 : ℝ) := by rintro _ ⟨x, _, rfl⟩; exact x.2
      refine ⟨sInf K, sSup K, hKsub (hKcompact.sInf_mem hKne),
        le_csSup hKcompact.bddAbove (hKcompact.sInf_mem hKne), fun x hx ↦ ?_⟩
      rcases le_or_gt x 0 with hx0 | hx0
      · exact f.eq_zero_of_nonpos hx0
      · exact image_eq_zero_of_notMem_tsupport (f := g) fun hmem ↦
          hx ⟨csInf_le hKcompact.bddBelow ⟨⟨x, hx0⟩, hmem, rfl⟩,
            le_csSup hKcompact.bddAbove ⟨⟨x, hx0⟩, hmem, rfl⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨1, 1, zero_lt_one, le_rfl, fun x _ ↦ ?_⟩
      rcases le_or_gt x 0 with hx0 | hx0
      · exact f.eq_zero_of_nonpos hx0
      · exact image_eq_zero_of_notMem_tsupport (f := g) fun hmem ↦
          (Set.eq_empty_iff_forall_notMem.mp hKne x) ⟨⟨x, hx0⟩, hmem, rfl⟩
  · rintro ⟨a, b, ha, _, hsupp⟩
    have hKcompact : IsCompact (Subtype.val ⁻¹' Set.Icc a b : Set (Set.Ioi (0 : ℝ))) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
        fun x hx ↦ ⟨⟨x, lt_of_lt_of_le ha hx.1⟩, rfl⟩
    refine HasCompactSupport.of_support_subset_isCompact hKcompact fun x hx ↦ ?_
    by_contra hxK
    exact hx (hsupp x.1 hxK)

/-- The zero function has compact positive support. -/
theorem hasCompactPosSupport_zero : HasCompactPosSupport 0 :=
  HasCompactSupport.zero

namespace HasCompactPosSupport

/-- Sum of two functions with compact positive support has compact positive support. -/
theorem add {f g : SchwartzPos} (hf : HasCompactPosSupport f) (hg : HasCompactPosSupport g) :
    HasCompactPosSupport (f + g) := by
  obtain ⟨a₁, b₁, ha₁, hab₁, hf'⟩ := (hasCompactPosSupport_iff_exists_Icc f).mp hf
  obtain ⟨a₂, b₂, ha₂, hab₂, hg'⟩ := (hasCompactPosSupport_iff_exists_Icc g).mp hg
  refine (hasCompactPosSupport_iff_exists_Icc (f + g)).mpr
    ⟨min a₁ a₂, max b₁ b₂, lt_min ha₁ ha₂, (min_le_left _ _).trans (hab₁.trans (le_max_left _ _)),
      fun x hx ↦ ?_⟩
  simp [hf' x fun h ↦ hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩,
    hg' x fun h ↦ hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]

/-- Negation preserves compact positive support. -/
theorem neg {f : SchwartzPos} (hf : HasCompactPosSupport f) : HasCompactPosSupport (-f) := by
  obtain ⟨a, b, ha, hab, hf'⟩ := (hasCompactPosSupport_iff_exists_Icc f).mp hf
  exact (hasCompactPosSupport_iff_exists_Icc (-f)).mpr
    ⟨a, b, ha, hab, fun x hx ↦ by simp [hf' x hx]⟩

/-- Difference of two functions with compact positive support has compact positive support. -/
theorem sub {f g : SchwartzPos} (hf : HasCompactPosSupport f) (hg : HasCompactPosSupport g) :
    HasCompactPosSupport (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves compact positive support. -/
theorem smul (c : ℝ) {f : SchwartzPos} (hf : HasCompactPosSupport f) :
    HasCompactPosSupport (c • f) := by
  obtain ⟨a, b, ha, hab, hf'⟩ := (hasCompactPosSupport_iff_exists_Icc f).mp hf
  exact (hasCompactPosSupport_iff_exists_Icc (c • f)).mpr
    ⟨a, b, ha, hab, fun x hx ↦ by simp [hf' x hx]⟩

end HasCompactPosSupport

/-- Every function constructed via `SchwartzPos.ofCompactSupportOnIoi` has compact positive
support. -/
theorem hasCompactPosSupport_ofCompactSupportOnIoi (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : ∀ x ∈ Set.Ioi (0 : ℝ), x ∉ Set.Icc a b → g x = 0) :
    HasCompactPosSupport (SchwartzPos.ofCompactSupportOnIoi g hg ha hab hsupp) := by
  refine (hasCompactPosSupport_iff_exists_Icc _).mpr ⟨a, b, ha, hab, fun x hx ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · exact (SchwartzPos.ofCompactSupportOnIoi g hg ha hab hsupp).eq_zero_of_nonpos hx0
  · rw [SchwartzPos.ofCompactSupportOnIoi_apply_of_pos g hg ha hab hsupp hx0]
    exact hsupp x hx0 hx

/-! ### Multiplicative dilation operator -/

private theorem iteratedDeriv_comp_div_const {x : ℝ} (hx : 0 < x) (g : SchwartzPos)
    (β : ℕ) {u : ℝ} (hu : u ∈ Set.Ioi (0 : ℝ)) :
    iteratedDeriv β (fun t ↦ g (t / x)) u = x ^ (-(β : ℤ)) * iteratedDeriv β g (u / x) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ x⁻¹ * t) (Set.Ioi 0) (Set.Ioi 0) :=
    fun t ht ↦ mul_pos (inv_pos.mpr hx) ht
  have hgβ : ContDiffOn ℝ (β : ℕ∞) g (Set.Ioi 0) :=
    g.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcomp : (fun t : ℝ ↦ g (t / x)) = fun t : ℝ ↦ g (x⁻¹ * t) := by
    ext t; rw [div_eq_inv_mul]
  have hsmooth : ContDiffAt ℝ (↑β) (fun t : ℝ ↦ g (x⁻¹ * t)) u :=
    ((g.contDiffAt (hmaps hu)).of_le (WithTop.coe_le_coe.mpr le_top)).comp u
      (contDiffAt_const.mul contDiffAt_id)
  have hw := iteratedDerivWithin_comp_const_smul hu (uniqueDiffOn_Ioi 0) hgβ x⁻¹ hmaps
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0) hsmooth hu,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
      ((g.contDiffAt (hmaps hu)).of_le (WithTop.coe_le_coe.mpr le_top)) (hmaps hu),
    smul_eq_mul, inv_pow, ← zpow_natCast, ← zpow_neg] at hw
  simpa only [hcomp, div_eq_inv_mul] using hw

private theorem dilate_weight_abs {x u : ℝ} (hx : 0 < x) (α : ℤ) (β : ℕ) (y : ℝ) :
    |u ^ α * (x ^ (-(β : ℤ)) * y)| = x ^ (α - (β : ℤ)) * |(u / x) ^ α * y| := by
  have hxpow_pos : 0 < x ^ (α - (β : ℤ)) := zpow_pos hx _
  have hpow : u ^ α * x ^ (-(β : ℤ)) = x ^ (α - (β : ℤ)) * (u / x) ^ α := by
    calc
      u ^ α * x ^ (-(β : ℤ)) = (x * (u / x)) ^ α * x ^ (-(β : ℤ)) := by
        rw [mul_div_cancel₀ u hx.ne']
      _ = (x ^ α * (u / x) ^ α) * x ^ (-(β : ℤ)) := by rw [mul_zpow]
      _ = (x ^ α * x ^ (-(β : ℤ))) * (u / x) ^ α := by ring
      _ = x ^ (α - (β : ℤ)) * (u / x) ^ α := by rw [← zpow_add₀ hx.ne', ← sub_eq_add_neg]
  rw [← mul_assoc, hpow, mul_assoc, abs_mul, abs_of_pos hxpow_pos]

/-- Multiplicative dilation `u ↦ g (u / x)` on `SchwartzPos` for `0 < x`. -/
noncomputable def dilate (x : ℝ) (hx : 0 < x) (g : SchwartzPos) : SchwartzPos where
  toFun u := g (u / x)
  eq_zero_of_nonpos' u hu := g.eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hx.le)
  smoothOn' := g.smoothOn'.comp (contDiffOn_id.div_const x) fun _ hu ↦ div_pos hu hx
  decay' α β := by
    obtain ⟨C, hC⟩ := g.decay_le α β
    refine ⟨x ^ (α - (β : ℤ)) * C, fun u hu ↦ ?_⟩
    rw [iteratedDeriv_comp_div_const hx g β hu, dilate_weight_abs hx]
    exact mul_le_mul_of_nonneg_left (hC (u / x) (div_pos hu hx)) (zpow_pos hx _).le

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.dilate`. -/
@[simp]
theorem dilate_apply (x : ℝ) (hx : 0 < x) (g : SchwartzPos) (u : ℝ) :
    dilate x hx g u = g (u / x) := by rfl

/-- Dilation by `1` is the identity on `SchwartzPos`. -/
@[simp] theorem dilate_one (g : SchwartzPos) : dilate 1 one_pos g = g := by ext u _; simp

/-- Composition law for multiplicative dilations: `D_x (D_y g) = D_{xy} g`. -/
theorem dilate_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (g : SchwartzPos) :
    dilate x hx (dilate y hy g) = dilate (x * y) (mul_pos hx hy) g := by ext u _; simp [div_div]

/-- Dilation preserves `0`. -/
@[simp] theorem dilate_zero (x : ℝ) (hx : 0 < x) : dilate x hx 0 = 0 := by ext u _; simp

/-- Dilation is additive. -/
@[simp]
theorem dilate_add (x : ℝ) (hx : 0 < x) (f g : SchwartzPos) :
    dilate x hx (f + g) = dilate x hx f + dilate x hx g := by ext u _; simp

/-- Dilation preserves negation. -/
@[simp]
theorem dilate_neg (x : ℝ) (hx : 0 < x) (f : SchwartzPos) :
    dilate x hx (-f) = -dilate x hx f := by ext u _; simp

/-- Dilation preserves subtraction. -/
@[simp]
theorem dilate_sub (x : ℝ) (hx : 0 < x) (f g : SchwartzPos) :
    dilate x hx (f - g) = dilate x hx f - dilate x hx g := by ext u _; simp

/-- Dilation is homogeneous under scalar multiplication. -/
@[simp]
theorem dilate_smul (x : ℝ) (hx : 0 < x) (c : ℝ) (f : SchwartzPos) :
    dilate x hx (c • f) = c • dilate x hx f := by ext u _; simp

/-- Dilation preserves compact positive support. -/
theorem HasCompactPosSupport.dilate {x : ℝ} (hx : 0 < x) {g : SchwartzPos}
    (hg : HasCompactPosSupport g) : HasCompactPosSupport (dilate x hx g) := by
  obtain ⟨a, b, ha, hab, hg'⟩ := (hasCompactPosSupport_iff_exists_Icc g).mp hg
  refine (hasCompactPosSupport_iff_exists_Icc _).mpr
    ⟨x * a, x * b, mul_pos hx ha, mul_le_mul_of_nonneg_left hab hx.le, fun u hu ↦ ?_⟩
  rw [dilate_apply]
  exact hg' (u / x) fun hmem ↦ hu ⟨(le_div_iff₀' hx).mp hmem.1, (div_le_iff₀' hx).mp hmem.2⟩

/-- Iterated derivative of a dilated Schwartz function on `(0, ∞)`. -/
theorem iteratedDeriv_dilate {x : ℝ} (hx : 0 < x) (g : SchwartzPos) (β : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioi (0 : ℝ)) :
    iteratedDeriv β (dilate x hx g) u = x ^ (-(β : ℤ)) * iteratedDeriv β g (u / x) := by
  rw [show (⇑(dilate x hx g)) = fun t : ℝ ↦ g (t / x) from funext (dilate_apply x hx g)]
  exact iteratedDeriv_comp_div_const hx g β hu

/-- Exact scaling law for `seminorm α β` under multiplicative dilation. -/
theorem seminorm_dilate (α : ℤ) (β : ℕ) {x : ℝ} (hx : 0 < x) (g : SchwartzPos) :
    seminorm α β (dilate x hx g) = x ^ (α - (β : ℤ)) * seminorm α β g := by
  have hxpow_pos : 0 < x ^ (α - (β : ℤ)) := zpow_pos hx _
  have hid (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      |u ^ α * iteratedDeriv β (dilate x hx g) u| =
        x ^ (α - (β : ℤ)) * |(u / x) ^ α * iteratedDeriv β g (u / x)| := by
    rw [iteratedDeriv_dilate hx g β hu, dilate_weight_abs hx]
  refine le_antisymm ?_ ?_
  · rw [seminorm_le_iff]
    intro u hu
    rw [hid u hu]
    exact mul_le_mul_of_nonneg_left (le_seminorm α β g (div_pos hu hx)) hxpow_pos.le
  · rw [mul_comm, ← le_div_iff₀ hxpow_pos, seminorm_le_iff]
    intro v hv
    rw [le_div_iff₀ hxpow_pos]
    have hvx : v * x ∈ Set.Ioi (0 : ℝ) := mul_pos hv hx
    have hstep := hid (v * x) hvx
    rw [mul_div_cancel_right₀ v hx.ne'] at hstep
    rw [mul_comm, ← hstep]
    exact le_seminorm α β (dilate x hx g) hvx

/-- Dilation operator indexed by the subtype `Set.Ioi (0 : ℝ)`. -/
noncomputable def dilatePos (x : Set.Ioi (0 : ℝ)) (g : SchwartzPos) : SchwartzPos :=
  dilate x.1 x.2 g

/-- Unfolding formula for `Papers.arxiv_2207_10706.dilatePos`. -/
theorem dilatePos_def (x : Set.Ioi (0 : ℝ)) (g : SchwartzPos) :
    dilatePos x g = dilate x.1 x.2 g := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.dilatePos`. -/
@[simp]
theorem dilatePos_apply (x : Set.Ioi (0 : ℝ)) (g : SchwartzPos) (u : ℝ) :
    dilatePos x g u = g (u / x.1) := by rfl

/-! ### Smooth bump function on `[1, 3]` and nontriviality -/

private theorem smoothBumpOneThree_zero_outside {x : ℝ} (hx : x ∉ Set.Ioo (1 : ℝ) 3) :
    expNegInvGlue ((3 - x) * (x - 1)) = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hle | hge
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Concrete smooth bump function `x ↦ exp (-1 / ((3 - x) * (x - 1)))` on `(1, 3)` and `0`
elsewhere, belonging to `SchwartzPos` and supported on `[1, 3]`. -/
noncomputable def smoothBumpOneThree : SchwartzPos where
  toFun x := expNegInvGlue ((3 - x) * (x - 1))
  eq_zero_of_nonpos' _ hx := smoothBumpOneThree_zero_outside fun h ↦ by linarith [h.1]
  smoothOn' :=
    (expNegInvGlue.contDiff.comp
      ((contDiff_const.sub contDiff_id).mul (contDiff_id.sub contDiff_const))).contDiffOn
  decay' :=
    SchwartzPos.decay_of_compactSupportOnIoi
      (expNegInvGlue.contDiff.comp
        ((contDiff_const.sub contDiff_id).mul (contDiff_id.sub contDiff_const))).contDiffOn
      zero_lt_one (by norm_num) fun _ _ hx ↦
        smoothBumpOneThree_zero_outside fun h ↦ hx ⟨h.1.le, h.2.le⟩

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.smoothBumpOneThree`. -/
@[simp]
theorem smoothBumpOneThree_apply (x : ℝ) :
    smoothBumpOneThree x = expNegInvGlue ((3 - x) * (x - 1)) := by rfl

/-- `smoothBumpOneThree` is everywhere nonnegative. -/
theorem smoothBumpOneThree_nonneg (x : ℝ) : 0 ≤ smoothBumpOneThree x := by
  rw [smoothBumpOneThree_apply]; exact expNegInvGlue.nonneg _

/-- `smoothBumpOneThree` vanishes outside the open interval `(1, 3)`. -/
theorem smoothBumpOneThree_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo (1 : ℝ) 3) :
    smoothBumpOneThree x = 0 := by
  rw [smoothBumpOneThree_apply]; exact smoothBumpOneThree_zero_outside hx

/-- `smoothBumpOneThree` is strictly positive on the open interval `(1, 3)`. -/
theorem smoothBumpOneThree_pos {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    0 < smoothBumpOneThree x := by
  rw [smoothBumpOneThree_apply]
  exact expNegInvGlue.pos_of_pos (mul_pos (by linarith [hx.2]) (by linarith [hx.1]))

/-- `smoothBumpOneThree` has compact positive support inside `[1, 3]`. -/
theorem hasCompactPosSupport_smoothBumpOneThree : HasCompactPosSupport smoothBumpOneThree :=
  (hasCompactPosSupport_iff_exists_Icc _).mpr ⟨1, 3, zero_lt_one, by norm_num, fun _ hx ↦
    smoothBumpOneThree_eq_zero_of_notMem_Ioo fun h ↦ hx ⟨h.1.le, h.2.le⟩⟩

/-- `SchwartzPos` is nontrivial, witnessed by `smoothBumpOneThree`. -/
instance instNontrivial : Nontrivial SchwartzPos := by
  refine ⟨⟨smoothBumpOneThree, 0, fun h ↦ ?_⟩⟩
  have hpos : 0 < smoothBumpOneThree 2 := smoothBumpOneThree_pos ⟨by norm_num, by norm_num⟩
  have h2 := DFunLike.congr_fun h 2
  rw [SchwartzPos.zero_apply] at h2
  linarith

end Papers.arxiv_2207_10706
