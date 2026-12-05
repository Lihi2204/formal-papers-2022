module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13306.QuadrilateralTrapping

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shared-Manifold Trapping Regions and Master Classification

Shared-eigenmanifold periodic trapping regions and degeneration theorems (`main.tex:767-798`,
Figs. 8-10), proved under standard Lean axioms. Main results: `flipY`,
`flipTimeRev`, `isCompact_segment_prod`, `interior_segment_prod_eq_empty`,
`mem_openSegment_of_isPeriodicSwitchedLinearLoop_sharedStable`,
`exists_isPeriodicSwitchedLinearLoop_parallelSharedStable`, `sharedUnstableStrip`,
`sharedUnstableTri`, `sharedStableTri`, and
`exists_isPeriodicSwitchedLinearLoop_of_isSharedManifoldConfig`.

## Source correspondence
* `main.tex` (`arXiv:2208.13306v2`, Section 6, lines 767-798:
  `\label{SUM}`, Fig. 8 `\label{shared}`, Fig. 9 `\label{unstable-manifold}`,
  Fig. 10 `\label{stable-manifold}`).

## Formalization Notes
* None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Metric Set Topology

/-! ### 1. Vertical Reflection and Time-Reversal Duality -/

/-- Vertical reflection `(x, y) ↦ (x, -y)` across the horizontal axis. -/
def flipY (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)
theorem flipY_def : flipY = fun z ↦ (z.1, -z.2) := by rfl
@[simp, grind =] theorem flipY_apply (z : ℝ × ℝ) : flipY z = (z.1, -z.2) := by rfl
theorem flipY_flipY (z : ℝ × ℝ) : flipY (flipY z) = z := Prod.ext rfl (neg_neg z.2)
theorem flipY_involutive : Function.Involutive flipY := flipY_flipY
theorem flipY_injective : Function.Injective flipY := flipY_involutive.injective

theorem image_flipY_eq_preimage (S : Set (ℝ × ℝ)) : flipY '' S = flipY ⁻¹' S :=
  Set.ext fun z ↦ ⟨by rintro ⟨w, hw, rfl⟩; simpa only [mem_preimage, flipY_flipY] using hw,
    fun hz ↦ ⟨flipY z, hz, flipY_flipY z⟩⟩
theorem saddleS_flipY (E : ℝ × ℝ) (m : ℝ) (z : ℝ × ℝ) :
    saddleS (flipY E) m (flipY z) = -saddleU E m z := by
  simp only [flipY_apply, saddleS_apply, saddleU_apply]; ring
theorem saddleU_flipY (E : ℝ × ℝ) (m : ℝ) (z : ℝ × ℝ) :
    saddleU (flipY E) m (flipY z) = -saddleS E m z := by
  simp only [flipY_apply, saddleS_apply, saddleU_apply]; ring
theorem mem_unstableManifold_flipY_iff {E : ℝ × ℝ} {m : ℝ} {z : ℝ × ℝ} :
    flipY z ∈ unstableManifold (flipY E) m ↔ z ∈ stableManifold E m := by
  simp only [mem_unstableManifold_iff_saddleS_eq_zero, mem_stableManifold_iff_saddleU_eq_zero,
    saddleS_flipY, neg_eq_zero]
theorem mem_stableManifold_flipY_iff {E : ℝ × ℝ} {m : ℝ} {z : ℝ × ℝ} :
    flipY z ∈ stableManifold (flipY E) m ↔ z ∈ unstableManifold E m := by
  simp only [mem_stableManifold_iff_saddleU_eq_zero, mem_unstableManifold_iff_saddleS_eq_zero,
    saddleU_flipY, neg_eq_zero]
theorem image_flipY_unstableManifold (E : ℝ × ℝ) (m : ℝ) :
    flipY '' unstableManifold E m = stableManifold (flipY E) m := by
  ext z; rw [image_flipY_eq_preimage, mem_preimage, ← mem_stableManifold_flipY_iff, flipY_flipY]
theorem image_flipY_stableManifold (E : ℝ × ℝ) (m : ℝ) :
    flipY '' stableManifold E m = unstableManifold (flipY E) m := by
  ext z; rw [image_flipY_eq_preimage, mem_preimage, ← mem_unstableManifold_flipY_iff, flipY_flipY]

/-- Time-reversed vertical reflection `t ↦ flipY (γ (τ₁ - t))` for switched saddle loops. -/
def flipTimeRev (τ₁ : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ := flipY (γ (τ₁ - t))
theorem flipTimeRev_def (τ₁ : ℝ) (γ : ℝ → ℝ × ℝ) :
    flipTimeRev τ₁ γ = fun t ↦ flipY (γ (τ₁ - t)) := by rfl
@[simp, grind =] theorem flipTimeRev_apply (τ₁ : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    flipTimeRev τ₁ γ t = flipY (γ (τ₁ - t)) := by rfl

private lemma continuous_flipY : Continuous flipY := by rw [flipY_def]; fun_prop
private lemma flipY_preimage_top (S : Set (ℝ × ℝ)) :
    interior (flipY ⁻¹' S) = flipY ⁻¹' interior S ∧ closure (flipY ⁻¹' S) = flipY ⁻¹' closure S ∧
      frontier (flipY ⁻¹' S) = flipY ⁻¹' frontier S :=
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    ⟨⟨flipY, flipY, flipY_flipY, flipY_flipY⟩, continuous_flipY, continuous_flipY⟩
  ⟨(h.preimage_interior S).symm, (h.preimage_closure S).symm, (h.preimage_frontier S).symm⟩
private lemma convex_preimage_flipY {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (flipY ⁻¹' S) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_preimage, show flipY (a • x + b • y) = a • flipY x + b • flipY y from Prod.ext rfl
    (by simp only [flipY_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)]
  exact hS hx hy ha hb hab

/-- Vertical reflection combined with time reversal `t ↦ flipY (γ (τ₁ - t))` preserves
`IsPeriodicSwitchedLinearLoop` while reflecting both saddle equilibria and `R`. -/
theorem isPeriodicSwitchedLinearLoop_flipTimeRev {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ}
    {α₂ β₂ : ℝ} {R : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ) :
    IsPeriodicSwitchedLinearLoop (flipY E₁) α₁ β₁ (flipY E₂) α₂ β₂ (flipY ⁻¹' R) τ₁ τ₂
      (flipTimeRev τ₁ γ) := by
  obtain ⟨hτ₁, hτ₂, hcont, hper, ⟨t₁, t₂, hne⟩, hR, hode⟩ :=
    isPeriodicSwitchedLinearLoop_iff.mp hγ
  have hd {E : ℝ × ℝ} {α β s : ℝ}
      (h : HasDerivAt γ (linearSaddleVec E α β (γ (τ₁ - s))) (τ₁ - s)) :
      HasDerivAt (flipTimeRev τ₁ γ) (linearSaddleVec (flipY E) α β (flipTimeRev τ₁ γ s)) s :=
    let hc := h.scomp s (by simpa using (hasDerivAt_id' s).const_sub τ₁)
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hc).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hc).neg).congr_deriv <|
      Prod.ext
        (by change ((-1 : ℝ) • linearSaddleVec E α β (γ (τ₁ - s))).1 = _
            simp only [linearSaddleVec_apply, flipTimeRev_apply, flipY_apply, Prod.smul_fst,
              smul_eq_mul]; ring)
        (by change -((-1 : ℝ) • linearSaddleVec E α β (γ (τ₁ - s))).2 = _
            simp only [linearSaddleVec_apply, flipTimeRev_apply, flipY_apply, Prod.smul_snd,
              smul_eq_mul]; ring)
  refine isPeriodicSwitchedLinearLoop_iff.mpr ⟨hτ₁, hτ₂,
    continuous_flipY.comp (hcont.comp (continuous_const.sub continuous_id)), fun t ↦ by
      simp only [flipTimeRev_apply]; rw [← hper (τ₁ - (t + (τ₁ + τ₂))),
        show τ₁ - (t + (τ₁ + τ₂)) + (τ₁ + τ₂) = τ₁ - t by ring],
    ⟨τ₁ - t₁, τ₁ - t₂, fun h ↦ hne
      (by simpa only [flipTimeRev_apply, sub_sub_cancel] using flipY_injective h)⟩,
    fun t ↦ by simpa only [mem_preimage, flipTimeRev_apply, flipY_flipY] using hR (τ₁ - t),
    fun k ↦ ⟨fun t ht ↦ hd ((hode (-k)).1 _ (by push_cast; constructor <;> linarith [ht.1, ht.2])),
      fun t ht ↦ hd ((hode (-k - 1)).2 _
        (by push_cast; constructor <;> linarith [ht.1, ht.2]))⟩⟩

/-! ### 2. Private Affine and Calculus Helpers -/

private lemma continuous_saddleS (E : ℝ × ℝ) (m : ℝ) : Continuous (saddleS E m) := by
  rw [saddleS_def]; fun_prop
private lemma continuous_saddleU (E : ℝ × ℝ) (m : ℝ) : Continuous (saddleU E m) := by
  rw [saddleU_def]; fun_prop
private lemma saddleS_aff (E : ℝ × ℝ) (m : ℝ) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    saddleS E m (a • x + b • y) = a * saddleS E m x + b * saddleS E m y := by
  simp only [saddleS_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (E.2 - m * E.1) * hab
private lemma saddleU_aff (E : ℝ × ℝ) (m : ℝ) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    saddleU E m (a • x + b • y) = a * saddleU E m x + b * saddleU E m y := by
  simp only [saddleU_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (E.2 + m * E.1) * hab

private lemma convex_mul_aff {L : ℝ × ℝ → ℝ}
    (haff : ∀ x y a b, a + b = 1 → L (a • x + b • y) = a * L x + b * L y) (c : ℝ) :
    Convex ℝ {z | c * L z ≤ 0} ∧ Convex ℝ {z | 0 ≤ c * L z} ∧
      Convex ℝ {z | c * L z < 0} ∧ Convex ℝ {z | 0 < c * L z} := by
  have hle (s : ℝ) : Convex ℝ {z | s * L z ≤ 0} ∧ Convex ℝ {z | s * L z < 0} :=
    ⟨fun x (hx : s * L x ≤ 0) y (hy : s * L y ≤ 0) a b ha hb hab ↦ by
      change s * L _ ≤ 0; rw [haff _ _ _ _ hab]; nlinarith,
     fun x (hx : s * L x < 0) y (hy : s * L y < 0) a b ha hb hab ↦ by
      change s * L _ < 0; rw [haff _ _ _ _ hab]; nlinarith [max_lt hx hy,
        le_max_left (s * L x) (s * L y), le_max_right (s * L x) (s * L y)]⟩
  have h2 := hle (-c); simp only [neg_mul, neg_nonpos, neg_lt_zero] at h2
  exact ⟨(hle c).1, h2.1, (hle c).2, h2.2⟩

private lemma interior_halfspaces_scaled (L : ℝ × ℝ → ℝ) {c : ℝ} (hc : Continuous L) (hc0 : c ≠ 0)
    (hsh : ∀ z (ε : ℝ), L (z.1, z.2 + ε) = L z + c * ε) :
    interior {z | L z ≤ 0} = {z | L z < 0} ∧ interior {z | 0 ≤ L z} = {z | 0 < L z} := by
  have step (M : ℝ × ℝ → ℝ) (d : ℝ) (hMc : Continuous M) (hd0 : d ≠ 0)
      (hM : ∀ z ε, M (z.1, z.2 + ε) = M z + d * ε) : interior {z | M z ≤ 0} = {z | M z < 0} :=
    Subset.antisymm (fun z hz ↦ by
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      have hle : M (z.1, z.2 + (r / 2) * (d / |d|)) ≤ 0 := hb <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨by rw [dist_self]; exact hr, ?_⟩
        simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_div, abs_abs,
          div_self (abs_ne_zero.mpr hd0), mul_one, abs_of_pos (half_pos hr)]; exact half_lt_self hr
      have hpos : 0 < d * ((r / 2) * (d / |d|)) := by
        rw [show d * ((r / 2) * (d / |d|)) = (r / 2) * (d ^ 2 / |d|) by ring]; positivity
      rw [hM] at hle; change M z < 0; linarith)
      (interior_maximal (fun _ (h : M _ < 0) ↦ h.le) (isOpen_lt hMc continuous_const))
  have h2 := step (-L) (-c) hc.neg (neg_ne_zero.mpr hc0) fun z ε ↦ by
    simp only [Pi.neg_apply, hsh]; ring
  simp only [Pi.neg_apply, neg_nonpos, neg_lt_zero] at h2; exact ⟨step L c hc hc0 hsh, h2⟩

private lemma eq_exp_mul_of_continuous_hasDerivAt {u : ℝ → ℝ} {r a b : ℝ} (hab : a ≤ b)
    (hc : Continuous u) (hd : ∀ t ∈ Ioo a b, HasDerivAt u (r * u t) t) :
    u b = Real.exp (r * (b - a)) * u a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Real.exp (-r * s) * u s)
      (fun _ ↦ 0) hlt ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul hc.continuousOn)
      fun s hs ↦ (((hasDerivAt_id s).const_mul (-r)).exp.mul (hd s hs)).congr_deriv (by ring)
    have h0 := sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_pos.mpr hlt).ne')
    rw [← one_mul (u b), ← Real.exp_zero, ← add_neg_cancel (r * b), Real.exp_add, mul_assoc,
      ← neg_mul, h0, ← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma saddle_exp_arc {E : ℝ × ℝ} {α β a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : Continuous γ)
    (hI : ∀ t ∈ Ioo a b, HasDerivAt γ (linearSaddleVec E α β (γ t)) t)
    {x : ℝ} (hx : x ∈ Icc a b) :
    saddleS E (eigSlope α β) (γ x) =
      Real.exp (-(Real.sqrt (α * β) * (x - a))) * saddleS E (eigSlope α β) (γ a) ∧
    saddleU E (eigSlope α β) (γ x) =
      Real.exp (Real.sqrt (α * β) * (x - a)) * saddleU E (eigSlope α β) (γ a) :=
  ⟨by rw [← neg_mul]; exact eq_exp_mul_of_continuous_hasDerivAt hx.1
        ((continuous_saddleS E _).comp hc)
        fun t ht ↦ hasDerivAt_saddleS_of_hasDerivAt hα hβ (hI t ⟨ht.1, ht.2.trans_le hx.2⟩),
   eq_exp_mul_of_continuous_hasDerivAt hx.1 ((continuous_saddleU E _).comp hc)
     fun t ht ↦ hasDerivAt_saddleU_of_hasDerivAt hα hβ (hI t ⟨ht.1, ht.2.trans_le hx.2⟩)⟩

private lemma closure_eq_of_convex_int {U K : Set (ℝ × ℝ)} (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (hint : interior K = U) (hne : U.Nonempty) : closure U = K := by
  rw [← hint, hKconv.closure_interior_eq_closure_of_nonempty_interior (hint ▸ hne), hKc.closure_eq]

private lemma frontier_eq_of_cl_int {U K : Set (ℝ × ℝ)} (hU : IsOpen U) (hK : IsClosed K)
    (hcl : closure U = K) (hint : interior K = U) : frontier U = frontier K := by
  rw [frontier, hcl, hU.interior_eq, frontier, hK.closure_eq, hint]

/-! ### 3. Parallel Shared Stable Manifold (Fig. 8(a)) -/

/-- The line segment `[E₁, E₂]` in `ℝ × ℝ` is compact. -/
theorem isCompact_segment_prod (E₁ E₂ : ℝ × ℝ) : IsCompact (segment ℝ E₁ E₂) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

/-- The line segment `[E₁, E₂]` in `ℝ × ℝ` has empty interior. -/
theorem interior_segment_prod_eq_empty (E₁ E₂ : ℝ × ℝ) : interior (segment ℝ E₁ E₂) = ∅ := by
  rcases eq_or_ne E₁ E₂ with rfl | hne
  · rw [segment_same]; exact interior_singleton E₁
  rw [eq_empty_iff_forall_notMem]; intro z hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let v : ℝ × ℝ := (E₂.2 - E₁.2, -(E₂.1 - E₁.1)); let δ := r / (2 * (‖v‖ + 1))
  have hvsq : 0 < v.1 ^ 2 + v.2 ^ 2 := by_contra fun _ ↦ hne <| Prod.ext
    (by nlinarith [sq_nonneg v.2]) (by nlinarith [sq_nonneg v.1])
  have hδ : 0 < δ := by positivity
  have hw : z + δ • v ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  have hL u (hu : u ∈ segment ℝ E₁ E₂) : v.1 * (u.1 - E₁.1) + v.2 * (u.2 - E₁.2) = 0 := by
    rw [segment_eq_image'] at hu; obtain ⟨θ, _, rfl⟩ := hu; simp only [v, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  linarith [hL z (hb (Metric.mem_ball_self hr)), hL _ (hb hw), mul_pos hδ hvsq, show
    v.1 * ((z + δ • v).1 - E₁.1) + v.2 * ((z + δ • v).2 - E₁.2) -
      (v.1 * (z.1 - E₁.1) + v.2 * (z.2 - E₁.2)) = δ * (v.1 ^ 2 + v.2 ^ 2) by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]

/-- **Parallel Shared Stable Manifold Segment Degeneration (Fig. 8(a))**: when `eigSlope α₁ β₁ =
eigSlope α₂ β₂` and `E₂ ∈ stableManifold E₁ m` (`E₁ ≠ E₂`), every periodic switched linear saddle
loop is trapped inside the open line segment `openSegment ℝ E₁ E₂`. -/
theorem mem_openSegment_of_isPeriodicSwitchedLinearLoop_sharedStable
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm : eigSlope α₁ β₁ = eigSlope α₂ β₂) (hE : E₁ ≠ E₂)
    (hstab : E₂ ∈ stableManifold E₁ (eigSlope α₁ β₁))
    (hγ : IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ Set.univ τ₁ τ₂ γ) (t : ℝ) :
    γ t ∈ openSegment ℝ E₁ E₂ := by
  set m := eigSlope α₁ β₁; have hm_pos := eigSlope_pos hα₁ hβ₁
  have hu0 : saddleU E₁ m E₂ = 0 := mem_stableManifold_iff_saddleU_eq_zero.mp hstab
  obtain ⟨hτ₁, hτ₂, hcont, hper, _, _, hode⟩ := isPeriodicSwitchedLinearLoop_iff.mp hγ
  let r₁ := Real.sqrt (α₁ * β₁); let r₂ := Real.sqrt (α₂ * β₂)
  have hr₁ := Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)
  have hr₂ := Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)
  have h1 {x : ℝ} (hx : x ∈ Icc 0 τ₁) := by
    simpa only [sub_zero] using saddle_exp_arc hα₁ hβ₁ hcont
      (by simpa only [Int.cast_zero, zero_mul, zero_add] using (hode 0).1) hx
  have h2 {x : ℝ} (hx : x ∈ Icc τ₁ (τ₁ + τ₂)) := saddle_exp_arc hα₂ hβ₂ hcont
    (by simpa only [Int.cast_zero, zero_mul, zero_add, one_mul] using (hode 0).2) hx
  have hu2 x (hx : x ∈ Icc τ₁ (τ₁ + τ₂)) :
      saddleU E₁ m (γ x) = Real.exp (r₂ * (x - τ₁)) * saddleU E₁ m (γ τ₁) := by
    have heq z : saddleU E₂ m z = saddleU E₁ m z := by simp only [saddleU_apply] at hu0 ⊢; linarith
    simpa only [← hm, heq] using (h2 hx).2
  have hu_zero : saddleU E₁ m (γ 0) = 0 := by
    have hP := hu2 (τ₁ + τ₂) ⟨le_add_of_nonneg_right hτ₂.le, le_rfl⟩
    rw [add_sub_cancel_left, (h1 ⟨hτ₁.le, le_rfl⟩).2, ← mul_assoc, ← Real.exp_add, show
      saddleU E₁ m (γ (τ₁ + τ₂)) = saddleU E₁ m (γ 0) by
        rw [← zero_add (τ₁ + τ₂), hper 0]] at hP
    nlinarith [Real.one_lt_exp_iff.mpr (add_pos (mul_pos hr₂ hτ₂) (mul_pos hr₁ hτ₁))]
  have hu_Icc x (hx : x ∈ Icc 0 (τ₁ + τ₂)) : saddleU E₁ m (γ x) = 0 := by
    rcases le_total x τ₁ with hx1 | hx2
    · rw [(h1 ⟨hx.1, hx1⟩).2, hu_zero, mul_zero]
    · rw [hu2 x ⟨hx2, hx.2⟩, (h1 ⟨hτ₁.le, le_rfl⟩).2, hu_zero, mul_zero, mul_zero]
  let s x := saddleS E₁ m (γ x); let s₀ := saddleS E₁ m E₂
  have hs₀ : s₀ ≠ 0 := fun hs ↦ hE (ext_of_saddleS_saddleU hm_pos.ne'
    (hs.trans (saddleS_self E₁ m).symm) (hu0.trans (saddleU_self E₁ m).symm)).symm
  have hs_eq2 x (hx : x ∈ Icc τ₁ (τ₁ + τ₂)) :
      s₀ - s x = Real.exp (-(r₂ * (x - τ₁))) * (s₀ - s τ₁) := by
    have h := (h2 hx).1; simp only [← hm, s, s₀, saddleS_apply] at h ⊢; dsimp only [r₂]; linarith
  have hprod {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
      a * b ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩
  have hexp_le (y : ℝ) (hy : y ≤ 0) : Real.exp y ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos y, Real.exp_le_one_iff.mpr hy⟩
  let e₁ := Real.exp (-(r₁ * τ₁)); let e₂ := Real.exp (-(r₂ * τ₂))
  have he₁ : e₁ ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  have he₂ : e₂ ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  have hs_τ₁ : s τ₁ = e₁ * s 0 := (h1 ⟨hτ₁.le, le_rfl⟩).1
  have hc0 : s 0 / s₀ ∈ Ioo (0 : ℝ) 1 := by
    have hP := hs_eq2 (τ₁ + τ₂) ⟨le_add_of_nonneg_right hτ₂.le, le_rfl⟩
    rw [add_sub_cancel_left, show s (τ₁ + τ₂) = s 0 by
      dsimp only [s]; rw [← zero_add (τ₁ + τ₂), hper 0], hs_τ₁] at hP
    have : (1 - e₁ * e₂) * (s 0 / s₀) = 1 - e₂ := by field_simp [hs₀]; linarith
    have : 0 < 1 - e₁ * e₂ := by nlinarith [he₁.1, he₁.2, he₂.1, he₂.2]
    exact ⟨by nlinarith [he₂.1, he₂.2], by nlinarith [he₁.1, he₁.2, he₂.1, he₂.2]⟩
  have hc_Icc x (hx : x ∈ Icc 0 (τ₁ + τ₂)) : s x / s₀ ∈ Ioo (0 : ℝ) 1 := by
    rcases le_total x τ₁ with hx1 | hx2
    · rw [show s x / s₀ = Real.exp (-(r₁ * x)) * (s 0 / s₀) by
        rw [show s x = Real.exp (-(r₁ * x)) * s 0 from (h1 ⟨hx.1, hx1⟩).1, mul_div_assoc]]
      exact hprod (hexp_le (-(r₁ * x)) (by nlinarith [hx.1])) hc0
    · have hcτ₁ := hprod ⟨he₁.1, he₁.2.le⟩ hc0
      have h1m := hprod (hexp_le (-(r₂ * (x - τ₁))) (by nlinarith [hx2]))
        ⟨sub_pos.mpr hcτ₁.2, by linarith [hcτ₁.1]⟩
      have h := hs_eq2 x ⟨hx2, hx.2⟩; rw [hs_τ₁] at h
      rw [show Real.exp (-(r₂ * (x - τ₁))) * (1 - e₁ * (s 0 / s₀)) = 1 - s x / s₀ by
        field_simp [hs₀]; linarith] at h1m
      exact ⟨by linarith [h1m.2], by linarith [h1m.1]⟩
  let t' := t - (⌊t / (τ₁ + τ₂)⌋ : ℝ) * (τ₁ + τ₂)
  have ht' := ODE.sub_floor_div_mul_mem_Ico (by linarith : 0 < τ₁ + τ₂) t
  have hgt' : γ t' = γ t := by
    simpa only [t', sub_add_cancel] using (hper.int_mul ⌊t / (τ₁ + τ₂)⌋ t').symm
  rw [openSegment_eq_image']
  refine ⟨s t / s₀, (show s t / s₀ = s t' / s₀ by dsimp only [s]; rw [hgt']) ▸
      hc_Icc t' ⟨ht'.1, ht'.2.le⟩, ext_of_saddleS_saddleU (E := E₁) hm_pos.ne'
    (by rw [saddleS_add_smul_sub, div_mul_cancel₀ _ hs₀]) ?_⟩
  rw [saddleU_add_smul_sub, hu0, mul_zero, ← hgt']; exact (hu_Icc t' ⟨ht'.1, ht'.2.le⟩).symm

/-- **Existence of Periodic Loop on the Shared Stable Segment (Fig. 8(a))**: when `eigSlope α₁ β₁
= eigSlope α₂ β₂` and `E₂ ∈ stableManifold E₁ m` (`E₁ ≠ E₂`), there exists a periodic switched
linear saddle loop inside `openSegment ℝ E₁ E₂`. -/
theorem exists_isPeriodicSwitchedLinearLoop_parallelSharedStable
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm : eigSlope α₁ β₁ = eigSlope α₂ β₂) (hE : E₁ ≠ E₂)
    (hstab : E₂ ∈ stableManifold E₁ (eigSlope α₁ β₁)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ (openSegment ℝ E₁ E₂) τ₁ τ₂ γ := by
  let r₁ := Real.sqrt (α₁ * β₁); let r₂ := Real.sqrt (α₂ * β₂)
  have hr₁ := Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁); have hr₂ := Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)
  let z₀ : ℝ × ℝ := E₁ + (2 / 3 : ℝ) • (E₂ - E₁)
  have hE1_st : E₁ ∈ stableManifold E₂ (eigSlope α₂ β₂) := by
    rw [mem_stableManifold_iff_saddleU_eq_zero, ← hm]
    have := mem_stableManifold_iff_saddleU_eq_zero.mp hstab
    simp only [saddleU_apply] at this ⊢; linarith
  have hflow {E B : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hB : B ∈ stableManifold E
      (eigSlope α β)) (t : ℝ) : linearSaddleFlow E α β t (E + (2 / 3 : ℝ) • (B - E)) =
        E + (Real.exp (-Real.sqrt (α * β) * t) * (2 / 3)) • (B - E) := by
    have hz : E + (2 / 3 : ℝ) • (B - E) ∈ stableManifold E (eigSlope α β) := by
      rw [mem_stableManifold_iff_saddleU_eq_zero, saddleU_add_smul_sub,
        mem_stableManifold_iff_saddleU_eq_zero.mp hB, mul_zero]
    rw [linearSaddleFlow_of_mem_stableManifold hα hβ hz t, add_sub_cancel_left, smul_smul]
  have hexp {r : ℝ} (hr : 0 < r) : Real.exp (-r * (Real.log 2 / r)) = 1 / 2 := by
    rw [show -r * (Real.log 2 / r) = -Real.log 2 by field_simp [hr.ne'],
      Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hf₁ : linearSaddleFlow E₁ α₁ β₁ (Real.log 2 / r₁) z₀ = E₂ + (2 / 3 : ℝ) • (E₁ - E₂) := by
    rw [hflow hα₁ hβ₁ hstab _, hexp hr₁]; ext <;> simp only [Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hseg {r τ : ℝ} (hr : 0 < r) (A B : ℝ × ℝ) (he : Real.exp (-r * τ) = 1 / 2)
      t (ht : t ∈ Icc 0 τ) : A + (Real.exp (-r * t) * (2 / 3)) • (B - A) ∈ openSegment ℝ A B := by
    rw [openSegment_eq_image']; have := he ▸ Real.exp_le_exp.mpr (by nlinarith [ht.2] : -r * τ ≤
      -r * t); have := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -r * t ≤ 0)
    exact ⟨Real.exp (-r * t) * (2 / 3), ⟨by linarith, by linarith⟩, rfl⟩
  have hfix : linearSaddleFlow E₂ α₂ β₂ (Real.log 2 / r₂)
      (linearSaddleFlow E₁ α₁ β₁ (Real.log 2 / r₁) z₀) = z₀ := by
    rw [hf₁, hflow hα₂ hβ₂ hE1_st _, hexp hr₂]; ext <;> simp only [z₀, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨Real.log 2 / r₁, Real.log 2 / r₂, switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ _ _ z₀,
    isPeriodicSwitchedLinearLoop_switchedLoopCurve hα₁ hβ₁ hα₂ hβ₂ (div_pos hlog hr₁)
      (div_pos hlog hr₂) (fun heq ↦ hE (sub_eq_zero.mp (by
        dsimp only [z₀] at heq; rw [add_eq_left, smul_eq_zero] at heq
        exact heq.resolve_left (by norm_num))).symm) hfix
      (fun t ht ↦ (hflow hα₁ hβ₁ hstab t).symm ▸ hseg hr₁ E₁ E₂ (hexp hr₁) t ht) (fun t ht ↦ by
        rw [hf₁, hflow hα₂ hβ₂ hE1_st t, openSegment_symm]; exact hseg hr₂ E₂ E₁ (hexp hr₂) t ht)⟩

/-! ### 4. Parallel Shared Unstable Manifold (Fig. 8(b)) -/

/-- Closed strip trapping region between parallel stable manifolds (`E₂ ∈ W^u(E₁)`, `m₁ = m₂`). -/
noncomputable def sharedUnstableStrip (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  if E₁.1 ≤ E₂.1 then {z | 0 ≤ saddleU E₁ m z ∧ saddleU E₂ m z ≤ 0}
  else {z | 0 ≤ saddleU E₂ m z ∧ saddleU E₁ m z ≤ 0}
theorem sharedUnstableStrip_def (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) : sharedUnstableStrip E₁ m E₂ =
    if E₁.1 ≤ E₂.1 then {z | 0 ≤ saddleU E₁ m z ∧ saddleU E₂ m z ≤ 0}
    else {z | 0 ≤ saddleU E₂ m z ∧ saddleU E₁ m z ≤ 0} := by rfl
@[simp, grind =] theorem mem_sharedUnstableStrip_iff {E₁ : ℝ × ℝ} {m : ℝ} {E₂ z : ℝ × ℝ} :
    z ∈ sharedUnstableStrip E₁ m E₂ ↔ if E₁.1 ≤ E₂.1 then
      0 ≤ saddleU E₁ m z ∧ saddleU E₂ m z ≤ 0 else 0 ≤ saddleU E₂ m z ∧ saddleU E₁ m z ≤ 0 := by
  rw [sharedUnstableStrip_def]; split_ifs <;> rfl

/-- Open strip trapping region between parallel stable manifolds (`E₂ ∈ W^u(E₁)`, `m₁ = m₂`). -/
noncomputable def sharedUnstableStripOpen (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  if E₁.1 ≤ E₂.1 then {z | 0 < saddleU E₁ m z ∧ saddleU E₂ m z < 0}
  else {z | 0 < saddleU E₂ m z ∧ saddleU E₁ m z < 0}
theorem sharedUnstableStripOpen_def (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) :
    sharedUnstableStripOpen E₁ m E₂ = if E₁.1 ≤ E₂.1 then {z | 0 < saddleU E₁ m z ∧
      saddleU E₂ m z < 0} else {z | 0 < saddleU E₂ m z ∧ saddleU E₁ m z < 0} := by rfl
@[simp, grind =] theorem mem_sharedUnstableStripOpen_iff {E₁ : ℝ × ℝ} {m : ℝ} {E₂ z : ℝ × ℝ} :
    z ∈ sharedUnstableStripOpen E₁ m E₂ ↔ if E₁.1 ≤ E₂.1 then
      0 < saddleU E₁ m z ∧ saddleU E₂ m z < 0 else 0 < saddleU E₂ m z ∧ saddleU E₁ m z < 0 := by
  rw [sharedUnstableStripOpen_def]; split_ifs <;> rfl

theorem sharedUnstableStrip_symm {E₁ : ℝ × ℝ} {m : ℝ} {E₂ : ℝ × ℝ} (h : E₁.1 ≠ E₂.1) :
    sharedUnstableStrip E₁ m E₂ = sharedUnstableStrip E₂ m E₁ := by
  rw [sharedUnstableStrip_def, sharedUnstableStrip_def]
  split_ifs <;> first | rfl | exact (h (by linarith)).elim
theorem sharedUnstableStripOpen_symm {E₁ : ℝ × ℝ} {m : ℝ} {E₂ : ℝ × ℝ} (h : E₁.1 ≠ E₂.1) :
    sharedUnstableStripOpen E₁ m E₂ = sharedUnstableStripOpen E₂ m E₁ := by
  rw [sharedUnstableStripOpen_def, sharedUnstableStripOpen_def]
  split_ifs <;> first | rfl | exact (h (by linarith)).elim
theorem isOpen_sharedUnstableStripOpen (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) :
    IsOpen (sharedUnstableStripOpen E₁ m E₂) := by
  rw [sharedUnstableStripOpen_def]; split_ifs <;> exact (isOpen_lt continuous_const
    (continuous_saddleU _ _)).inter (isOpen_lt (continuous_saddleU _ _) continuous_const)
theorem isClosed_sharedUnstableStrip (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) :
    IsClosed (sharedUnstableStrip E₁ m E₂) := by
  rw [sharedUnstableStrip_def]; split_ifs <;> exact (isClosed_le continuous_const
    (continuous_saddleU _ _)).inter (isClosed_le (continuous_saddleU _ _) continuous_const)
theorem convex_sharedUnstableStrip (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) :
    Convex ℝ (sharedUnstableStrip E₁ m E₂) := by
  have h E := by simpa only [one_mul] using convex_mul_aff (saddleU_aff E m) 1
  rw [sharedUnstableStrip_def]
  split_ifs <;> simp only [ofPred_and] <;> exact (h _).2.1.inter (h _).1
theorem convex_sharedUnstableStripOpen (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) :
    Convex ℝ (sharedUnstableStripOpen E₁ m E₂) := by
  have h E := by simpa only [one_mul] using convex_mul_aff (saddleU_aff E m) 1
  rw [sharedUnstableStripOpen_def]
  split_ifs <;> simp only [ofPred_and] <;> exact (h _).2.2.2.inter (h _).2.2.1
theorem interior_sharedUnstableStrip (E₁ : ℝ × ℝ) (m : ℝ) (E₂ : ℝ × ℝ) :
    interior (sharedUnstableStrip E₁ m E₂) = sharedUnstableStripOpen E₁ m E₂ := by
  have hU E := interior_halfspaces_scaled (saddleU E m) (continuous_saddleU E m) one_ne_zero
    fun z ε ↦ by simp only [saddleU_apply]; ring
  rw [sharedUnstableStrip_def, sharedUnstableStripOpen_def]
  split_ifs <;> simp only [ofPred_and, interior_inter, (hU _).1, (hU _).2]

private lemma fst_ne_of_mem_unstableManifold {E₁ E₂ : ℝ × ℝ} {m : ℝ} (hE : E₁ ≠ E₂)
    (hunst : E₂ ∈ unstableManifold E₁ m) : E₁.1 ≠ E₂.1 := fun heq ↦ hE <| by
  rw [mem_unstableManifold_iff, heq, sub_self, mul_zero, sub_eq_zero] at hunst
  exact Prod.ext heq hunst.symm

private lemma midpoint_mem_sharedUnstableStripOpen {E₁ E₂ : ℝ × ℝ} {m : ℝ} (hm : 0 < m)
    (hunst : E₂ ∈ unstableManifold E₁ m) (hlt : E₁.1 < E₂.1) :
    ((2⁻¹ : ℝ) • (E₁ + E₂)) ∈ sharedUnstableStripOpen E₁ m E₂ := by
  rw [mem_unstableManifold_iff] at hunst
  simp only [mem_sharedUnstableStripOpen_iff, hlt.le, ↓reduceIte, saddleU_apply, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; constructor <;> nlinarith

/-- Geometry of the parallel shared unstable strip: nonempty, convex, open, unbounded (along rays
parallel to the stable manifold), and with both `E₁` and `E₂` on its frontier. -/
theorem sharedUnstableStrip_geometry {E₁ : ℝ × ℝ} {m : ℝ} {E₂ : ℝ × ℝ} (hm : 0 < m)
    (hE : E₁ ≠ E₂) (hunst : E₂ ∈ unstableManifold E₁ m) :
    (sharedUnstableStripOpen E₁ m E₂).Nonempty ∧
      ¬ Bornology.IsBounded (sharedUnstableStripOpen E₁ m E₂) ∧
      closure (sharedUnstableStripOpen E₁ m E₂) = sharedUnstableStrip E₁ m E₂ ∧
      E₁ ∈ frontier (sharedUnstableStrip E₁ m E₂) ∧
      E₂ ∈ frontier (sharedUnstableStrip E₁ m E₂) := by
  have hne1 := fst_ne_of_mem_unstableManifold hE hunst
  wlog hlt : E₁.1 < E₂.1 generalizing E₁ E₂
  · rw [sharedUnstableStripOpen_symm hne1, sharedUnstableStrip_symm hne1]
    have h' : E₁ ∈ unstableManifold E₂ m := by
      simp only [mem_unstableManifold_iff] at hunst ⊢; linarith
    obtain ⟨a, b, c, d, e⟩ := this hE.symm h' hne1.symm (lt_of_le_of_ne (not_lt.mp hlt) hne1.symm)
    exact ⟨a, b, c, e, d⟩
  set z₀ : ℝ × ℝ := (2⁻¹ : ℝ) • (E₁ + E₂)
  have hz₀ := midpoint_mem_sharedUnstableStripOpen hm hunst hlt
  have hunb : ¬ Bornology.IsBounded (sharedUnstableStripOpen E₁ m E₂) := fun hb ↦ by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball z₀).mp hb; let t := max r 0 + 1
    have hc E : saddleU E m (z₀ + t • ((1 : ℝ), -m)) = saddleU E m z₀ := by
      simp only [saddleU_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    have hball := Metric.mem_ball.mp <| hr <| show z₀ + t • ((1 : ℝ), -m) ∈
        sharedUnstableStripOpen E₁ m E₂ by
      simpa only [mem_sharedUnstableStripOpen_iff, hlt.le, ↓reduceIte, hc] using hz₀
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hball; simp only [Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, mul_one, add_sub_cancel_left] at hball
    linarith [le_abs_self t, hball.1, le_max_left r 0]
  rw [mem_unstableManifold_iff] at hunst
  refine ⟨⟨z₀, hz₀⟩, hunb, closure_eq_of_convex_int (isClosed_sharedUnstableStrip _ _ _)
    (convex_sharedUnstableStrip _ _ _) (interior_sharedUnstableStrip _ _ _) ⟨z₀, hz₀⟩, ?_, ?_⟩
  all_goals
    rw [frontier, (isClosed_sharedUnstableStrip _ _ _).closure_eq, interior_sharedUnstableStrip]
    refine ⟨?_, by simp only [mem_sharedUnstableStripOpen_iff, hlt.le, ↓reduceIte,
      saddleU_self, lt_self_iff_false, false_and, and_false, not_false_eq_true]⟩
    simp only [mem_sharedUnstableStrip_iff, hlt.le, ↓reduceIte, saddleU_apply]
    constructor <;> nlinarith

/-- **Existence of Periodic Loop in the Parallel Shared Unstable Strip (Fig. 8(b))**: when
`eigSlope α₁ β₁ = eigSlope α₂ β₂` and `E₂ ∈ unstableManifold E₁ m` (`E₁ ≠ E₂`), there exists a
periodic switched linear saddle loop contained strictly inside `sharedUnstableStripOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_sharedUnstableStripOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm : eigSlope α₁ β₁ = eigSlope α₂ β₂) (hE : E₁ ≠ E₂)
    (hunst : E₂ ∈ unstableManifold E₁ (eigSlope α₁ β₁)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (sharedUnstableStripOpen E₁ (eigSlope α₁ β₁) E₂) τ₁ τ₂ γ := by
  have hne1 := fst_ne_of_mem_unstableManifold hE hunst
  wlog hlt : E₁.1 < E₂.1 generalizing E₁ α₁ β₁ E₂ α₂ β₂
  · rw [sharedUnstableStripOpen_symm hne1, hm]
    have hunst' : E₁ ∈ unstableManifold E₂ (eigSlope α₂ β₂) := by
      simp only [mem_unstableManifold_iff, ← hm] at hunst ⊢; linarith
    obtain ⟨τ₂, τ₁, γ, hγ⟩ := this hα₂ hβ₂ hα₁ hβ₁ hm.symm hE.symm hunst' hne1.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hne1.symm)
    exact ⟨τ₁, τ₂, _, hγ.symm⟩
  have hβ_eq : (1 / α₁) * β₁ = (1 / α₂) * β₂ := by
    rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, ← Real.sq_sqrt (div_pos hβ₁ hα₁).le,
      ← Real.sq_sqrt (div_pos hβ₂ hα₂).le, ← eigSlope_apply, ← eigSlope_apply, hm]
  have hz₀ := midpoint_mem_sharedUnstableStripOpen (eigSlope_pos hα₁ hβ₁) hunst hlt
  have hz₀_ne : (2⁻¹ : ℝ) • (E₁ + E₂) ≠ E₁ := fun heq ↦ hne1 <| by
    have := congrArg Prod.fst heq; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this
    linarith
  have hanti : (1 / α₁) • linearSaddleVec E₁ α₁ β₁ ((2⁻¹ : ℝ) • (E₁ + E₂)) +
      (1 / α₂) • linearSaddleVec E₂ α₂ β₂ ((2⁻¹ : ℝ) • (E₁ + E₂)) = 0 := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        linearSaddleVec_fst, linearSaddleVec_snd, Prod.fst_zero, Prod.snd_zero, ← mul_assoc]
    · field_simp [hα₁.ne', hα₂.ne']; ring
    · rw [hβ_eq]; ring
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_sharedUnstableStripOpen _ _ _) hz₀ hz₀_ne (by positivity) (by positivity) hanti

/-! ### 5. Unparallel Shared Unstable Triangle (Fig. 9(a)-(b)) -/

/-- Closed triangular trapping region when `E₂ ∈ W^u(E₁)` and `m₁ ≠ m₂`. -/
def sharedUnstableTri (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ (E₂.1 - E₁.1) * saddleU E₁ m₁ z ∧ 0 ≤ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₁ m₁ z ∧
    (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₂ m₂ z ≤ 0}
theorem sharedUnstableTri_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    sharedUnstableTri E₁ m₁ E₂ m₂ = {z | 0 ≤ (E₂.1 - E₁.1) * saddleU E₁ m₁ z ∧ 0 ≤
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₁ m₁ z ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₂ m₂ z ≤ 0} := by rfl
@[simp, grind =] theorem mem_sharedUnstableTri_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ sharedUnstableTri E₁ m₁ E₂ m₂ ↔ 0 ≤ (E₂.1 - E₁.1) * saddleU E₁ m₁ z ∧
      0 ≤ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₁ m₁ z ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₂ m₂ z ≤ 0 := by rfl

/-- Open triangular trapping region when `E₂ ∈ W^u(E₁)` and `m₁ ≠ m₂`. -/
def sharedUnstableTriOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < (E₂.1 - E₁.1) * saddleU E₁ m₁ z ∧ 0 < (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₁ m₁ z ∧
    (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₂ m₂ z < 0}
theorem sharedUnstableTriOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    sharedUnstableTriOpen E₁ m₁ E₂ m₂ = {z | 0 < (E₂.1 - E₁.1) * saddleU E₁ m₁ z ∧ 0 <
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₁ m₁ z ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₂ m₂ z < 0} := by rfl
@[simp, grind =] theorem mem_sharedUnstableTriOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ sharedUnstableTriOpen E₁ m₁ E₂ m₂ ↔ 0 < (E₂.1 - E₁.1) * saddleU E₁ m₁ z ∧
      0 < (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₁ m₁ z ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E₂ m₂ z < 0 := by rfl

theorem isOpen_sharedUnstableTriOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (sharedUnstableTriOpen E₁ m₁ E₂ m₂) :=
  (isOpen_lt continuous_const ((continuous_saddleU E₁ m₁).const_mul _)).inter
    ((isOpen_lt continuous_const ((continuous_saddleS E₁ m₁).const_mul _)).inter
      (isOpen_lt ((continuous_saddleS E₂ m₂).const_mul _) continuous_const))
theorem isClosed_sharedUnstableTri (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsClosed (sharedUnstableTri E₁ m₁ E₂ m₂) :=
  (isClosed_le continuous_const ((continuous_saddleU E₁ m₁).const_mul _)).inter
    ((isClosed_le continuous_const ((continuous_saddleS E₁ m₁).const_mul _)).inter
      (isClosed_le ((continuous_saddleS E₂ m₂).const_mul _) continuous_const))
theorem convex_sharedUnstableTri (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (sharedUnstableTri E₁ m₁ E₂ m₂) := by
  rw [sharedUnstableTri_def]; simp only [ofPred_and]
  exact (convex_mul_aff (saddleU_aff _ _) _).2.1.inter
    ((convex_mul_aff (saddleS_aff _ _) _).2.1.inter (convex_mul_aff (saddleS_aff _ _) _).1)
theorem convex_sharedUnstableTriOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (sharedUnstableTriOpen E₁ m₁ E₂ m₂) := by
  rw [sharedUnstableTriOpen_def]; simp only [ofPred_and]
  exact (convex_mul_aff (saddleU_aff _ _) _).2.2.2.inter
    ((convex_mul_aff (saddleS_aff _ _) _).2.2.2.inter (convex_mul_aff (saddleS_aff _ _) _).2.2.1)

theorem interior_sharedUnstableTri {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm : m₁ ≠ m₂) (hx : E₁.1 ≠ E₂.1) :
    interior (sharedUnstableTri E₁ m₁ E₂ m₂) = sharedUnstableTriOpen E₁ m₁ E₂ m₂ := by
  have hk : E₂.1 - E₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hmk : (m₁ - m₂) * (E₂.1 - E₁.1) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hm) hk
  have hU := interior_halfspaces_scaled (fun z ↦ (E₂.1 - E₁.1) * saddleU E₁ m₁ z)
    ((continuous_saddleU E₁ m₁).const_mul _) hk fun z ε ↦ by simp only [saddleU_apply]; ring
  have hS E m := interior_halfspaces_scaled (fun z ↦ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleS E m z)
    ((continuous_saddleS E m).const_mul _) hmk fun z ε ↦ by simp only [saddleS_apply]; ring
  rw [sharedUnstableTri_def, sharedUnstableTriOpen_def]
  simp only [ofPred_and, interior_inter, hU.2, (hS E₁ m₁).2, (hS E₂ m₂).1]

theorem isCompact_sharedUnstableTri {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ ≠ m₂) (hE : E₁ ≠ E₂)
    (hunst : E₂ ∈ unstableManifold E₁ m₁) : IsCompact (sharedUnstableTri E₁ m₁ E₂ m₂) := by
  let k := E₂.1 - E₁.1
  have hk : k ≠ 0 := sub_ne_zero.mpr (fst_ne_of_mem_unstableManifold hE hunst).symm
  have hmk : (m₁ - m₂) * k ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hm) hk
  rw [mem_unstableManifold_iff] at hunst
  let M : ℝ := max (2 * m₁ * |k|) (2 * m₁ * |m₁ - m₂| * |k| / (m₁ + m₂))
  refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := E₁.1 - M / m₁)
    (b := E₁.1 + M / m₁)).prod (isCompact_Icc (a := E₁.2 - M) (b := E₁.2 + M)))
    (isClosed_sharedUnstableTri _ _ _ _) fun z hz ↦ ?_
  obtain ⟨hA, hB, hC⟩ := mem_sharedUnstableTri_iff.mp hz
  have hid : 2 * m₁ * ((m₁ - m₂) * k * saddleS E₂ m₂ z) =
      (m₁ - m₂) ^ 2 * (k * saddleU E₁ m₁ z) + (m₁ + m₂) * ((m₁ - m₂) * k * saddleS E₁ m₁ z) -
        2 * m₁ * (m₁ - m₂) ^ 2 * k ^ 2 := by
    simp only [saddleS_apply, saddleU_apply]; linear_combination -2 * m₁ * (m₁ - m₂) * k * hunst
  have h2mC := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 * m₁ by positivity) hC
  have hu_abs : |saddleU E₁ m₁ z| ≤ M := by
    refine le_trans (le_of_mul_le_mul_left ?_ (abs_pos.mpr hk)) (le_max_left _ _)
    have : k * saddleU E₁ m₁ z ≤ 2 * m₁ * k ^ 2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hm), mul_nonneg (add_pos hm₁ hm₂).le hB]
    rw [← abs_mul, abs_of_nonneg hA, ← sq_abs k] at *; linarith
  have hs_abs : |saddleS E₁ m₁ z| ≤ M := by
    refine le_trans (le_of_mul_le_mul_left ?_ (abs_pos.mpr hmk)) (le_max_right _ _)
    have hB_le : (m₁ - m₂) * k * saddleS E₁ m₁ z ≤ 2 * m₁ * (m₁ - m₂) ^ 2 * k ^ 2 / (m₁ + m₂) :=
      (le_div_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith [sq_nonneg (m₁ - m₂)])
    rw [← abs_mul, abs_of_nonneg hB]
    exact hB_le.trans_eq (by rw [abs_mul, ← sq_abs (m₁ - m₂), ← sq_abs k]; ring)
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu_abs; obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hs_abs
  simp only [saddleU_apply, saddleS_apply] at hu_lo hu_hi hs_lo hs_hi
  exact ⟨⟨le_of_mul_le_mul_left (by nlinarith [div_mul_cancel₀ M hm₁.ne']) hm₁,
    le_of_mul_le_mul_left (by nlinarith [div_mul_cancel₀ M hm₁.ne']) hm₁⟩,
    ⟨by linarith, by linarith⟩⟩

private noncomputable def witnessS (m₁ m₂ : ℝ) : ℝ := (2 * m₁ + m₂) / (2 * (m₁ + m₂))
private noncomputable def witnessW (m₁ m₂ : ℝ) : ℝ :=
  witnessS m₁ m₂ * m₂ ^ 2 + (1 - witnessS m₁ m₂) * m₁ ^ 2
private noncomputable def sharedUnstableWitnessPt (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    ℝ × ℝ := (witnessS m₁ m₂ * E₁.1 + (1 - witnessS m₁ m₂) * E₂.1,
  (witnessS m₁ m₂ * m₂ ^ 2 * E₁.2 + (1 - witnessS m₁ m₂) * m₁ ^ 2 * E₂.2) / witnessW m₁ m₂)

private lemma witness_props {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < witnessS m₁ m₂ ∧ 0 < 1 - witnessS m₁ m₂ ∧ 0 < witnessW m₁ m₂ := by
  have hs : 0 < witnessS m₁ m₂ := show 0 < (2 * m₁ + m₂) / (2 * (m₁ + m₂)) by positivity
  have h1s : 0 < 1 - witnessS m₁ m₂ := (show 1 - witnessS m₁ m₂ = m₂ / (2 * (m₁ + m₂)) by
    dsimp only [witnessS]; rw [one_sub_div (by positivity)]; ring) ▸ by positivity
  exact ⟨hs, h1s, show 0 < witnessS m₁ m₂ * m₂ ^ 2 + (1 - witnessS m₁ m₂) * m₁ ^ 2 by positivity⟩

private lemma sharedUnstableWitnessPt_mem_open {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ ≠ m₂) (hE : E₁ ≠ E₂)
    (hunst : E₂ ∈ unstableManifold E₁ m₁) :
    sharedUnstableWitnessPt E₁ m₁ E₂ m₂ ∈ sharedUnstableTriOpen E₁ m₁ E₂ m₂ := by
  let k := E₂.1 - E₁.1; let z₀ := sharedUnstableWitnessPt E₁ m₁ E₂ m₂
  obtain ⟨hs, h1s, hW⟩ := witness_props hm₁ hm₂
  have hk_sq := sq_pos_of_ne_zero (sub_ne_zero.mpr (fst_ne_of_mem_unstableManifold hE hunst).symm)
  have hmk_sq := sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
  have hE2 : E₂.2 = E₁.2 + m₁ * (E₂.1 - E₁.1) := by
    have := mem_unstableManifold_iff.mp hunst; linarith
  rw [mem_sharedUnstableTriOpen_iff]; change 0 < k * _ ∧ 0 < (m₁ - m₂) * k * _ ∧ _ < 0
  rw [show k * saddleU E₁ m₁ z₀ = ((1 - witnessS m₁ m₂) * m₁ * (m₁ ^ 2 / witnessW m₁ m₂ + 1)) *
        k ^ 2 by rw [saddleU_apply]; dsimp only [z₀, sharedUnstableWitnessPt, k]; rw [hE2]
                 field_simp [hW.ne']; dsimp only [witnessW]; ring,
    show (m₁ - m₂) * k * saddleS E₁ m₁ z₀ = ((1 - witnessS m₁ m₂) * m₁ * witnessS m₁ m₂ *
        (m₁ + m₂) / witnessW m₁ m₂) * (m₁ - m₂) ^ 2 * k ^ 2 by
      rw [saddleS_apply]; dsimp only [z₀, sharedUnstableWitnessPt, k]; rw [hE2]
      field_simp [hW.ne']; dsimp only [witnessW]; ring,
    show (m₁ - m₂) * k * saddleS E₂ m₂ z₀ =
        -(witnessS m₁ m₂ * m₂ ^ 2 / (2 * witnessW m₁ m₂)) * (m₁ - m₂) ^ 2 * k ^ 2 by
      rw [saddleS_apply]; dsimp only [z₀, sharedUnstableWitnessPt, k]; rw [hE2]
      field_simp [hW.ne']; dsimp only [witnessW, witnessS]
      field_simp [(add_pos hm₁ hm₂).ne']; ring]
  exact ⟨by positivity, by positivity,
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hmk_sq) hk_sq⟩

/-- Geometry of the unparallel shared unstable triangle: nonempty, compact, convex, open interior,
`closure (sharedUnstableTriOpen ...) = sharedUnstableTri ...`, and `E₁, E₂ ∈ frontier`. -/
theorem sharedUnstableTri_geometry {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ ≠ m₂) (hE : E₁ ≠ E₂)
    (hunst : E₂ ∈ unstableManifold E₁ m₁) :
    (sharedUnstableTriOpen E₁ m₁ E₂ m₂).Nonempty ∧ IsCompact (sharedUnstableTri E₁ m₁ E₂ m₂) ∧
      closure (sharedUnstableTriOpen E₁ m₁ E₂ m₂) = sharedUnstableTri E₁ m₁ E₂ m₂ ∧
      E₁ ∈ frontier (sharedUnstableTri E₁ m₁ E₂ m₂) ∧
      E₂ ∈ frontier (sharedUnstableTri E₁ m₁ E₂ m₂) := by
  have hz₀ := sharedUnstableWitnessPt_mem_open hm₁ hm₂ hm hE hunst
  have hcomp := isCompact_sharedUnstableTri hm₁ hm₂ hm hE hunst
  have hint := interior_sharedUnstableTri (E₁ := E₁) (E₂ := E₂) hm
    (fst_ne_of_mem_unstableManifold hE hunst)
  have hs1 : saddleS E₁ m₁ E₂ = 0 := mem_unstableManifold_iff_saddleS_eq_zero.mp hunst
  rw [mem_unstableManifold_iff] at hunst
  refine ⟨⟨_, hz₀⟩, hcomp, closure_eq_of_convex_int hcomp.isClosed
    (convex_sharedUnstableTri _ _ _ _) hint ⟨_, hz₀⟩, ?_, ?_⟩
  all_goals
    rw [frontier, hcomp.isClosed.closure_eq, hint]
    refine ⟨?_, by simp only [mem_sharedUnstableTriOpen_iff, saddleU_self, saddleS_self,
      mul_zero, lt_self_iff_false, false_and, and_false, not_false_eq_true]⟩
    rw [mem_sharedUnstableTri_iff]
  · have hs2 : saddleS E₂ m₂ E₁ = -(m₁ - m₂) * (E₂.1 - E₁.1) := by
      simp only [saddleS_apply]; linarith
    rw [saddleU_self, saddleS_self, hs2]; simp only [mul_zero]
    exact ⟨le_rfl, le_rfl, by nlinarith [sq_nonneg ((m₁ - m₂) * (E₂.1 - E₁.1))]⟩
  · have hu1 : saddleU E₁ m₁ E₂ = 2 * m₁ * (E₂.1 - E₁.1) := by
      simp only [saddleU_apply]; linarith
    rw [hu1, hs1, saddleS_self]; simp only [mul_zero]
    exact ⟨by nlinarith [sq_nonneg (E₂.1 - E₁.1)], le_rfl, le_rfl⟩

/-- **Existence of Periodic Loop in the Unparallel Shared Unstable Triangle (Fig. 9(a)-(b))**:
when `m₁ ≠ m₂` (`mᵢ = eigSlope αᵢ βᵢ`) and `E₂ ∈ unstableManifold E₁ m₁` (`E₁ ≠ E₂`), there exists
a periodic switched linear saddle loop contained strictly inside `sharedUnstableTriOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_sharedUnstableTriOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm : eigSlope α₁ β₁ ≠ eigSlope α₂ β₂) (hE : E₁ ≠ E₂)
    (hunst : E₂ ∈ unstableManifold E₁ (eigSlope α₁ β₁)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (sharedUnstableTriOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  set m₁ := eigSlope α₁ β₁; set m₂ := eigSlope α₂ β₂
  have hm₁ := eigSlope_pos hα₁ hβ₁; have hm₂ := eigSlope_pos hα₂ hβ₂
  let z₀ := sharedUnstableWitnessPt E₁ m₁ E₂ m₂
  have hz₀ := sharedUnstableWitnessPt_mem_open hm₁ hm₂ hm hE hunst
  have hz₀_ne : z₀ ≠ E₁ := fun heq ↦ lt_irrefl (0 : ℝ) <| by
    have hmem : z₀ ∈ sharedUnstableTriOpen E₁ m₁ E₂ m₂ := hz₀
    rw [heq, mem_sharedUnstableTriOpen_iff, saddleU_self, mul_zero] at hmem; exact hmem.1
  obtain ⟨hs, h1s, hW⟩ := witness_props hm₁ hm₂; have hW' : witnessW m₁ m₂ ≠ 0 := hW.ne'
  have hm_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : β = α * eigSlope α β ^ 2 := by
    obtain ⟨h1, h2⟩ := eigSlope_identities hα hβ; linear_combination -h2 - eigSlope α β * h1
  have hanti : (witnessS m₁ m₂ * β₂) • linearSaddleVec E₁ α₁ β₁ z₀ +
      ((1 - witnessS m₁ m₂) * β₁) • linearSaddleVec E₂ α₂ β₂ z₀ = 0 := by
    refine Prod.ext ?_ ?_
    · rw [show β₁ = α₁ * m₁ ^ 2 from hm_sq hα₁ hβ₁, show β₂ = α₂ * m₂ ^ 2 from hm_sq hα₂ hβ₂]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, linearSaddleVec_fst, Prod.fst_zero,
        z₀, sharedUnstableWitnessPt]; field_simp [hW']; dsimp only [witnessW]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, linearSaddleVec_snd, Prod.snd_zero,
        z₀, sharedUnstableWitnessPt]; ring
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_sharedUnstableTriOpen _ _ _ _) hz₀ hz₀_ne (mul_pos hs hβ₂) (mul_pos h1s hβ₁) hanti

/-! ### 6. Unparallel Shared Stable Triangle (Fig. 10(a)-(b)) -/

/-- Closed triangular trapping region when `E₂ ∈ W^s(E₁)` and `m₁ ≠ m₂`. -/
def sharedStableTri (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | (E₂.1 - E₁.1) * saddleS E₁ m₁ z ≤ 0 ∧ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₁ m₁ z ≤ 0 ∧
    0 ≤ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₂ m₂ z}
theorem sharedStableTri_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    sharedStableTri E₁ m₁ E₂ m₂ = {z | (E₂.1 - E₁.1) * saddleS E₁ m₁ z ≤ 0 ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₁ m₁ z ≤ 0 ∧
      0 ≤ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₂ m₂ z} := by rfl
@[simp, grind =] theorem mem_sharedStableTri_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ sharedStableTri E₁ m₁ E₂ m₂ ↔ (E₂.1 - E₁.1) * saddleS E₁ m₁ z ≤ 0 ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₁ m₁ z ≤ 0 ∧
      0 ≤ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₂ m₂ z := by rfl

/-- Open triangular trapping region when `E₂ ∈ W^s(E₁)` and `m₁ ≠ m₂`. -/
def sharedStableTriOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | (E₂.1 - E₁.1) * saddleS E₁ m₁ z < 0 ∧ (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₁ m₁ z < 0 ∧
    0 < (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₂ m₂ z}
theorem sharedStableTriOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    sharedStableTriOpen E₁ m₁ E₂ m₂ = {z | (E₂.1 - E₁.1) * saddleS E₁ m₁ z < 0 ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₁ m₁ z < 0 ∧
      0 < (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₂ m₂ z} := by rfl
@[simp, grind =] theorem mem_sharedStableTriOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ sharedStableTriOpen E₁ m₁ E₂ m₂ ↔ (E₂.1 - E₁.1) * saddleS E₁ m₁ z < 0 ∧
      (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₁ m₁ z < 0 ∧
      0 < (m₁ - m₂) * (E₂.1 - E₁.1) * saddleU E₂ m₂ z := by rfl

theorem sharedStableTri_eq_preimage_flipY (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    sharedStableTri E₁ m₁ E₂ m₂ = flipY ⁻¹' sharedUnstableTri (flipY E₁) m₁ (flipY E₂) m₂ := by
  ext z; simp only [mem_sharedStableTri_iff, mem_preimage, mem_sharedUnstableTri_iff,
    saddleU_flipY, saddleS_flipY, mul_neg, neg_nonneg, neg_nonpos]; simp only [flipY_apply]
theorem sharedStableTriOpen_eq_preimage_flipY (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    sharedStableTriOpen E₁ m₁ E₂ m₂ =
      flipY ⁻¹' sharedUnstableTriOpen (flipY E₁) m₁ (flipY E₂) m₂ := by
  ext z; simp only [mem_sharedStableTriOpen_iff, mem_preimage, mem_sharedUnstableTriOpen_iff,
    saddleU_flipY, saddleS_flipY, mul_neg, neg_pos, neg_lt_zero]; simp only [flipY_apply]

theorem isOpen_sharedStableTriOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (sharedStableTriOpen E₁ m₁ E₂ m₂) :=
  sharedStableTriOpen_eq_preimage_flipY E₁ m₁ E₂ m₂ ▸
    (isOpen_sharedUnstableTriOpen _ _ _ _).preimage continuous_flipY
theorem isClosed_sharedStableTri (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsClosed (sharedStableTri E₁ m₁ E₂ m₂) :=
  sharedStableTri_eq_preimage_flipY E₁ m₁ E₂ m₂ ▸
    (isClosed_sharedUnstableTri _ _ _ _).preimage continuous_flipY
theorem convex_sharedStableTri (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (sharedStableTri E₁ m₁ E₂ m₂) :=
  sharedStableTri_eq_preimage_flipY E₁ m₁ E₂ m₂ ▸
    convex_preimage_flipY (convex_sharedUnstableTri _ _ _ _)
theorem convex_sharedStableTriOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (sharedStableTriOpen E₁ m₁ E₂ m₂) :=
  sharedStableTriOpen_eq_preimage_flipY E₁ m₁ E₂ m₂ ▸
    convex_preimage_flipY (convex_sharedUnstableTriOpen _ _ _ _)
theorem isCompact_sharedStableTri {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ ≠ m₂) (hE : E₁ ≠ E₂)
    (hstab : E₂ ∈ stableManifold E₁ m₁) : IsCompact (sharedStableTri E₁ m₁ E₂ m₂) := by
  rw [sharedStableTri_eq_preimage_flipY, ← image_flipY_eq_preimage]
  exact (isCompact_sharedUnstableTri hm₁ hm₂ hm (flipY_injective.ne hE)
    (mem_unstableManifold_flipY_iff.mpr hstab)).image continuous_flipY
theorem interior_sharedStableTri {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm : m₁ ≠ m₂) (hx : E₁.1 ≠ E₂.1) :
    interior (sharedStableTri E₁ m₁ E₂ m₂) = sharedStableTriOpen E₁ m₁ E₂ m₂ := by
  rw [sharedStableTri_eq_preimage_flipY, sharedStableTriOpen_eq_preimage_flipY,
    (flipY_preimage_top _).1, interior_sharedUnstableTri hm
      (by simpa only [flipY_apply] using hx)]

/-- Geometry of the unparallel shared stable triangle, deduced by `flipY` duality from
`sharedUnstableTri_geometry`. -/
theorem sharedStableTri_geometry {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ ≠ m₂) (hE : E₁ ≠ E₂)
    (hstab : E₂ ∈ stableManifold E₁ m₁) :
    (sharedStableTriOpen E₁ m₁ E₂ m₂).Nonempty ∧ IsCompact (sharedStableTri E₁ m₁ E₂ m₂) ∧
      closure (sharedStableTriOpen E₁ m₁ E₂ m₂) = sharedStableTri E₁ m₁ E₂ m₂ ∧
      E₁ ∈ frontier (sharedStableTri E₁ m₁ E₂ m₂) ∧
      E₂ ∈ frontier (sharedStableTri E₁ m₁ E₂ m₂) := by
  obtain ⟨⟨z, hz⟩, _, hcl, h1, h2⟩ := sharedUnstableTri_geometry hm₁ hm₂ hm
    (flipY_injective.ne hE) (mem_unstableManifold_flipY_iff.mpr hstab)
  refine ⟨⟨flipY z, ?_⟩, isCompact_sharedStableTri hm₁ hm₂ hm hE hstab, ?_⟩
  · rw [sharedStableTriOpen_eq_preimage_flipY]; simpa only [mem_preimage, flipY_flipY] using hz
  · rw [sharedStableTriOpen_eq_preimage_flipY, sharedStableTri_eq_preimage_flipY,
      (flipY_preimage_top _).2.1, (flipY_preimage_top _).2.2, hcl]
    exact ⟨rfl, h1, h2⟩

/-- **Existence of Periodic Loop in the Unparallel Shared Stable Triangle (Fig. 10(a)-(b))**:
deduced directly via `flipTimeRev` duality from the unparallel shared unstable triangle. -/
theorem exists_isPeriodicSwitchedLinearLoop_sharedStableTriOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm : eigSlope α₁ β₁ ≠ eigSlope α₂ β₂) (hE : E₁ ≠ E₂)
    (hstab : E₂ ∈ stableManifold E₁ (eigSlope α₁ β₁)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (sharedStableTriOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  obtain ⟨τ₁, τ₂, γ, hγ⟩ := exists_isPeriodicSwitchedLinearLoop_sharedUnstableTriOpen
    hα₁ hβ₁ hα₂ hβ₂ hm (flipY_injective.ne hE) (mem_unstableManifold_flipY_iff.mpr hstab)
  exact ⟨τ₁, τ₂, _, by simpa only [flipY_flipY, ← sharedStableTriOpen_eq_preimage_flipY] using
    isPeriodicSwitchedLinearLoop_flipTimeRev hγ⟩

/-! ### 7. Master Shared-Manifold Configuration Theorem -/

/-- Characterization of `IsSharedManifoldConfig` (for `0 ≤ m₁, m₂`) in terms of membership on
`unstableManifold` or `stableManifold`. -/
theorem isSharedManifoldConfig_iff_mem_manifolds {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) : IsSharedManifoldConfig E₁ m₁ E₂ m₂ ↔ E₁ ≠ E₂ ∧
      (E₂ ∈ unstableManifold E₁ m₁ ∨ E₂ ∈ stableManifold E₁ m₁ ∨
        E₁ ∈ unstableManifold E₂ m₂ ∨ E₁ ∈ stableManifold E₂ m₂) := by
  have heq (A B : ℝ × ℝ) {m : ℝ} (hm : 0 ≤ m) :
      |A.2 - B.2| = m * |A.1 - B.1| ↔ B ∈ unstableManifold A m ∨ B ∈ stableManifold A m := by
    rw [show m * |A.1 - B.1| = |m * (A.1 - B.1)| by rw [abs_mul, abs_of_nonneg hm], abs_eq_abs,
      mem_unstableManifold_iff, mem_stableManifold_iff]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  rw [isSharedManifoldConfig_iff, heq E₁ E₂ hm₁, abs_sub_comm E₁.2 E₂.2, abs_sub_comm E₁.1 E₂.1,
    heq E₂ E₁ hm₂, or_assoc]

private lemma exists_loop_unparallel_forward {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ}
    {α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm : eigSlope α₁ β₁ ≠ eigSlope α₂ β₂) (hE : E₁ ≠ E₂)
    (h : E₂ ∈ unstableManifold E₁ (eigSlope α₁ β₁) ∨ E₂ ∈ stableManifold E₁ (eigSlope α₁ β₁)) :
    ∃ R : Set (ℝ × ℝ), Convex ℝ R ∧
      (IsOpen R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R) ∧
      ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ := by
  have hm₁ := eigSlope_pos hα₁ hβ₁; have hm₂ := eigSlope_pos hα₂ hβ₂
  rcases h with h | h
  · obtain ⟨_, hcomp, hcl, h1, h2⟩ := sharedUnstableTri_geometry hm₁ hm₂ hm hE h
    have hfr := frontier_eq_of_cl_int (isOpen_sharedUnstableTriOpen _ _ _ _) hcomp.isClosed hcl
      (interior_sharedUnstableTri hm (fst_ne_of_mem_unstableManifold hE h))
    exact ⟨_, convex_sharedUnstableTriOpen _ _ _ _, ⟨isOpen_sharedUnstableTriOpen _ _ _ _,
      hcl ▸ hcomp, hfr ▸ h1, hfr ▸ h2⟩,
      exists_isPeriodicSwitchedLinearLoop_sharedUnstableTriOpen hα₁ hβ₁ hα₂ hβ₂ hm hE h⟩
  · obtain ⟨_, hcomp, hcl, h1, h2⟩ := sharedStableTri_geometry hm₁ hm₂ hm hE h
    have hne : E₁.1 ≠ E₂.1 := by
      simpa only [flipY_apply] using fst_ne_of_mem_unstableManifold
        (flipY_injective.ne hE) (mem_unstableManifold_flipY_iff.mpr h)
    have hfr := frontier_eq_of_cl_int (isOpen_sharedStableTriOpen _ _ _ _) hcomp.isClosed hcl
      (interior_sharedStableTri hm hne)
    exact ⟨_, convex_sharedStableTriOpen _ _ _ _, ⟨isOpen_sharedStableTriOpen _ _ _ _,
      hcl ▸ hcomp, hfr ▸ h1, hfr ▸ h2⟩,
      exists_isPeriodicSwitchedLinearLoop_sharedStableTriOpen hα₁ hβ₁ hα₂ hβ₂ hm hE h⟩

/-- **Master Shared-Manifold Trapping Theorem**: for any two distinct planar saddles satisfying
`IsSharedManifoldConfig` with `0 < αᵢ, βᵢ`, there exists a convex trapping region `R`—either the
degenerate open segment `[E₁, E₂]` (parallel shared stable), an unbounded open strip with `E₁, E₂`
on its frontier (parallel shared unstable), or a bounded open triangle with compact closure and
`E₁, E₂` on its frontier (unparallel shared unstable/stable)—supporting a periodic switched linear
saddle loop strictly inside `R`. -/
theorem exists_isPeriodicSwitchedLinearLoop_of_isSharedManifoldConfig
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hsm : IsSharedManifoldConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) :
    ∃ R : Set (ℝ × ℝ), Convex ℝ R ∧
      ((R = openSegment ℝ E₁ E₂ ∧ interior (closure R) = ∅ ∧ IsCompact (closure R)) ∨
       (IsOpen R ∧ ¬ Bornology.IsBounded R ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R) ∨
       (IsOpen R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R)) ∧
      ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ := by
  set m₁ := eigSlope α₁ β₁; set m₂ := eigSlope α₂ β₂
  obtain ⟨hE, hcases⟩ := (isSharedManifoldConfig_iff_mem_manifolds
    (eigSlope_pos hα₁ hβ₁).le (eigSlope_pos hα₂ hβ₂).le).mp hsm
  rcases eq_or_ne m₁ m₂ with hm | hm
  · have hunst : E₂ ∈ unstableManifold E₁ m₁ ∨ E₂ ∈ stableManifold E₁ m₁ := by
      rcases hcases with h | h | h | h <;> [left; right; left; right] <;>
        (simp only [mem_unstableManifold_iff, mem_stableManifold_iff] at h ⊢;
          try rw [show eigSlope α₂ β₂ = m₁ from hm.symm] at h) <;> linarith
    rcases hunst with h | h
    · obtain ⟨_, hunb, hcl, h1, h2⟩ := sharedUnstableStrip_geometry (eigSlope_pos hα₁ hβ₁) hE h
      have hfr := frontier_eq_of_cl_int (isOpen_sharedUnstableStripOpen _ _ _)
        (isClosed_sharedUnstableStrip _ _ _) hcl (interior_sharedUnstableStrip _ _ _)
      exact ⟨_, convex_sharedUnstableStripOpen _ _ _,
        Or.inr (Or.inl ⟨isOpen_sharedUnstableStripOpen _ _ _, hunb, hfr ▸ h1, hfr ▸ h2⟩),
        exists_isPeriodicSwitchedLinearLoop_sharedUnstableStripOpen hα₁ hβ₁ hα₂ hβ₂ hm hE h⟩
    · exact ⟨_, convex_openSegment E₁ E₂, Or.inl ⟨rfl,
        by rw [closure_openSegment]; exact interior_segment_prod_eq_empty E₁ E₂,
        by rw [closure_openSegment]; exact isCompact_segment_prod E₁ E₂⟩,
        exists_isPeriodicSwitchedLinearLoop_parallelSharedStable hα₁ hβ₁ hα₂ hβ₂ hm hE h⟩
  · rcases show (E₂ ∈ unstableManifold E₁ m₁ ∨ E₂ ∈ stableManifold E₁ m₁) ∨
        (E₁ ∈ unstableManifold E₂ m₂ ∨ E₁ ∈ stableManifold E₂ m₂) by tauto with h | h
    · obtain ⟨R, hconv, hgeom, hloop⟩ := exists_loop_unparallel_forward hα₁ hβ₁ hα₂ hβ₂ hm hE h
      exact ⟨R, hconv, Or.inr (Or.inr hgeom), hloop⟩
    · obtain ⟨R, hconv, ⟨ho, hc, h2, h1⟩, τ₂, τ₁, γ, hγ⟩ :=
        exists_loop_unparallel_forward hα₂ hβ₂ hα₁ hβ₁ hm.symm (Ne.symm hE) h
      exact ⟨R, hconv, Or.inr (Or.inr ⟨ho, hc, h1, h2⟩), ⟨τ₁, τ₂, _, hγ.symm⟩⟩

end Papers.arxiv_2208_13306
