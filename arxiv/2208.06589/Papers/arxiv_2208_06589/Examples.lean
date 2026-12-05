module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Musavvir Ali and Ehtesham Akhter, "$X$-convexity and Applications of Quasi-$X$-Convex Functions",
arXiv:2208.06589 (dated 2022-08-13), https://arxiv.org/abs/2208.06589.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4, with errata notes; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_06589.Defs

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Classical Bridges, Hierarchy Lemmas, Examples, and Counterexamples

Classical convexity bridges from Section 2, `g = id` equivalences and hierarchy implications from
Section 3, and formalizations of Examples 3.2, 3.4, 3.5, 3.7–3.10, Remark 3.5, and the
Section 3 counterexamples for Musavvir Ali and Ehtesham Akhter, *"$X$-convexity and Applications
of Quasi-$X$-Convex Functions"* (`arXiv:2208.06589`, dated 2022-08-13), in
`namespace Papers.arxiv_2208_06589` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06589

open Set
open scoped Convex

/-! ### Section 2: Classical convexity bridges -/

section ClassicalBridges

section LineAndSegment

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Membership in the affine line `line[ℝ, x₁, x₂]` equals `δ • x₁ + (1 - δ) • x₂` for `δ : ℝ`.
-/
theorem mem_line_iff_exists_combo {x₁ x₂ t : E} :
    t ∈ (line[ℝ, x₁, x₂] : Set E) ↔ ∃ δ : ℝ, t = δ • x₁ + (1 - δ) • x₂ := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_rev_eq]
  refine exists_congr fun δ ↦ ?_
  rw [AffineMap.lineMap_apply_module, add_comm, eq_comm]

/-- Membership in `segment ℝ x₁ x₂` equals `δ • x₁ + (1 - δ) • x₂` for `δ ∈ [0, 1]`. -/
theorem mem_segment_iff_exists_combo {x₁ x₂ t : E} :
    t ∈ segment ℝ x₁ x₂ ↔ ∃ δ ∈ Icc (0 : ℝ) 1, t = δ • x₁ + (1 - δ) • x₂ := by
  rw [segment_symm, segment_eq_image]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, h ▸ add_comm _ _⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, h ▸ add_comm _ _⟩⟩

end LineAndSegment

section ConvexAndQuasiconvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Parameterization of `StrictConvexOn ℝ M φ` via `δ ∈ (0, 1)`. -/
theorem strictConvexOn_iff_combo_lt {M : Set E} {φ : E → ℝ} :
    StrictConvexOn ℝ M φ ↔ Convex ℝ M ∧
      ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) < δ * φ r + (1 - δ) * φ t := by
  refine ⟨fun ⟨hM, hφ⟩ ↦ ⟨hM, fun r hr t ht hne δ hδ ↦ ?_⟩,
    fun ⟨hM, hφ⟩ ↦ ⟨hM, fun r hr t ht hne a b ha hb hab ↦ ?_⟩⟩
  · simpa only [smul_eq_mul] using hφ hr ht hne hδ.1 (sub_pos.mpr hδ.2) (add_sub_cancel δ 1)
  · obtain rfl : b = 1 - a := by linarith
    simpa only [smul_eq_mul] using hφ r hr t ht hne a ⟨ha, by linarith⟩

/-- Parameterization of `ConcaveOn ℝ M φ` via `δ ∈ [0, 1]`. -/
theorem concaveOn_iff_combo_ge {M : Set E} {φ : E → ℝ} :
    ConcaveOn ℝ M φ ↔ Convex ℝ M ∧
      ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        δ * φ r + (1 - δ) * φ t ≤ φ (δ • r + (1 - δ) • t) := by
  rw [← neg_convexOn_iff, convexOn_iff_combo_le]
  simp only [Pi.neg_apply, mul_neg, ← neg_add, neg_le_neg_iff]

/-- Parameterization of `StrictConcaveOn ℝ M φ` via `δ ∈ (0, 1)`. -/
theorem strictConcaveOn_iff_combo_gt {M : Set E} {φ : E → ℝ} :
    StrictConcaveOn ℝ M φ ↔ Convex ℝ M ∧
      ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        δ * φ r + (1 - δ) * φ t < φ (δ • r + (1 - δ) • t) := by
  rw [← neg_strictConvexOn_iff, strictConvexOn_iff_combo_lt]
  simp only [Pi.neg_apply, mul_neg, ← neg_add, neg_lt_neg_iff]

/-- Parameterization of `QuasiconvexOn ℝ M φ` via `δ ∈ [0, 1]`. -/
theorem quasiconvexOn_iff_combo_le_max {M : Set E} {φ : E → ℝ} :
    QuasiconvexOn ℝ M φ ↔ Convex ℝ M ∧
      ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1,
        φ (δ • r + (1 - δ) • t) ≤ max (φ r) (φ t) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨fun ⟨hM, hφ⟩ ↦ ⟨hM, fun r hr t ht δ hδ ↦
      hφ hr ht hδ.1 (sub_nonneg.mpr hδ.2) (add_sub_cancel δ 1)⟩,
    fun ⟨hM, hφ⟩ ↦ ⟨hM, fun r hr t ht a b ha hb hab ↦ ?_⟩⟩
  obtain rfl : b = 1 - a := by linarith
  exact hφ r hr t ht a ⟨ha, by linarith⟩

/-- Negation duality between `QuasiconcaveOn` and `QuasiconvexOn`. -/
theorem quasiconcaveOn_iff_neg_quasiconvexOn {M : Set E} {φ : E → ℝ} :
    QuasiconcaveOn ℝ M φ ↔ QuasiconvexOn ℝ M (-φ) := by
  simp only [QuasiconcaveOn, QuasiconvexOn, Pi.neg_apply]
  exact ⟨fun h η ↦ by simpa only [neg_le] using h (-η),
    fun h η ↦ by simpa only [neg_le_neg_iff] using h (-η)⟩

/-- Every strictly convex function is strictly quasi-convex. -/
theorem isStrictlyQuasiconvexOn_of_strictConvexOn {M : Set E} {φ : E → ℝ}
    (hφ : StrictConvexOn ℝ M φ) : IsStrictlyQuasiconvexOn M φ := by
  obtain ⟨hM, hstrict⟩ := strictConvexOn_iff_combo_lt.mp hφ
  refine isStrictlyQuasiconvexOn_iff.mpr ⟨hM, fun r hr t ht hne δ hδ ↦ ?_⟩
  have hlt := hstrict r hr t ht hne δ hδ
  have hle : δ * φ r + (1 - δ) * φ t ≤ max (φ r) (φ t) := by
    nlinarith [hδ.1, hδ.2, le_max_left (φ r) (φ t), le_max_right (φ r) (φ t)]
  exact hlt.trans_le hle

/-- Every convex function is semi-strictly quasi-convex. -/
theorem isSemistrictlyQuasiconvexOn_of_convexOn {M : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ M φ) : IsSemistrictlyQuasiconvexOn M φ := by
  obtain ⟨hM, hconv⟩ := convexOn_iff_combo_le.mp hφ
  refine isSemistrictlyQuasiconvexOn_iff.mpr ⟨hM, fun r hr t ht hne δ hδ ↦ ?_⟩
  have hle := hconv r hr t ht δ ⟨hδ.1.le, hδ.2.le⟩
  have hlt : δ * φ r + (1 - δ) * φ t < max (φ r) (φ t) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]; nlinarith [hδ.1]
    · rw [max_eq_left hgt.le]; nlinarith [hδ.2]
  exact hle.trans_lt hlt

end ConvexAndQuasiconvex

end ClassicalBridges

/-! ### Section 3: `g = id` equivalences and hierarchy implications -/

section Hierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On a nonempty set, `QuasiconvexOn ℝ M φ` coincides with `IsQuasiXConvexFunOn M id φ`. -/
theorem quasiconvexOn_iff_isQuasiXConvexFunOn_id {M : Set E} {φ : E → ℝ} (hne : M.Nonempty) :
    QuasiconvexOn ℝ M φ ↔ IsQuasiXConvexFunOn M id φ := by
  rw [quasiconvexOn_iff_combo_le_max, isQuasiXConvexFunOn_iff, isXConvexSet_id_iff hne]
  simp only [id_eq, xConvex_id_eq]

/-- On a nonempty set, `IsStrictlyQuasiconvexOn M φ` coincides with
`IsStrictlyQuasiXConvexFunOn M id φ`. -/
theorem isStrictlyQuasiconvexOn_iff_isStrictlyQuasiXConvexFunOn_id {M : Set E} {φ : E → ℝ}
    (hne : M.Nonempty) : IsStrictlyQuasiconvexOn M φ ↔ IsStrictlyQuasiXConvexFunOn M id φ := by
  rw [isStrictlyQuasiconvexOn_iff, isStrictlyQuasiXConvexFunOn_iff, isXConvexSet_id_iff hne]
  simp only [id_eq, xConvex_id_eq]

/-- On a nonempty set, `IsSemistrictlyQuasiconvexOn M φ` coincides with
`IsSemistrictlyQuasiXConvexFunOn M id φ`. -/
theorem isSemistrictlyQuasiconvexOn_iff_isSemistrictlyQuasiXConvexFunOn_id {M : Set E}
    {φ : E → ℝ} (hne : M.Nonempty) :
    IsSemistrictlyQuasiconvexOn M φ ↔ IsSemistrictlyQuasiXConvexFunOn M id φ := by
  rw [isSemistrictlyQuasiconvexOn_iff, isSemistrictlyQuasiXConvexFunOn_iff,
    isXConvexSet_id_iff hne]
  simp only [id_eq, xConvex_id_eq]

/-- Every $X$-convex function is quasi-$X$-convex with respect to the same map `g`. -/
theorem IsXConvexFunOn.isQuasiXConvexFunOn {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) : IsQuasiXConvexFunOn M g φ := by
  refine isQuasiXConvexFunOn_iff.mpr
    ⟨hφ.isXConvexSet, fun r hr t ht δ hδ ↦ (hφ.le hr ht hδ).trans ?_⟩
  nlinarith [hδ.1, hδ.2, le_max_left (φ r) (φ t), le_max_right (φ r) (φ t)]

/-- Every strictly $X$-convex function is strictly quasi-$X$-convex w.r.t. the same map `g`. -/
theorem IsStrictlyXConvexFunOn.isStrictlyQuasiXConvexFunOn {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyXConvexFunOn M g φ) : IsStrictlyQuasiXConvexFunOn M g φ := by
  refine isStrictlyQuasiXConvexFunOn_iff.mpr
    ⟨hφ.isXConvexSet, fun r hr t ht hne δ hδ ↦ (hφ.lt hr ht hne hδ).trans_le ?_⟩
  nlinarith [hδ.1, hδ.2, le_max_left (φ r) (φ t), le_max_right (φ r) (φ t)]

/-- Every $X$-convex function is semi-strictly quasi-$X$-convex w.r.t. the same map `g`. -/
theorem IsXConvexFunOn.isSemistrictlyQuasiXConvexFunOn {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsXConvexFunOn M g φ) : IsSemistrictlyQuasiXConvexFunOn M g φ := by
  refine isSemistrictlyQuasiXConvexFunOn_iff.mpr ⟨hφ.isXConvexSet, fun r hr t ht hne δ hδ ↦ ?_⟩
  have hle := hφ.le hr ht ⟨hδ.1.le, hδ.2.le⟩
  have hlt : δ * φ r + (1 - δ) * φ t < max (φ r) (φ t) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]; nlinarith [hδ.1]
    · rw [max_eq_left hgt.le]; nlinarith [hδ.2]
  exact hle.trans_lt hlt

end Hierarchy

/-! ### Section 3: Examples and Errata 1–5 counterexamples -/

section Errata1And2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Quantifier-reversed variant placing `∃ g` inside `∀ r, t, δ`. Included solely to show that
this ordering trivializes $X$-convexity on every nonempty set. -/
def IsLiteralInnerXConvexSet (M : Set E) : Prop :=
  M.Nonempty ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ∃ g : E → E, δ • (r - t) + g t ∈ M
theorem isLiteralInnerXConvexSet_def (M : Set E) : IsLiteralInnerXConvexSet M =
    (M.Nonempty ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ∃ g : E → E, δ • (r - t) + g t ∈ M) :=
  by rfl
@[simp, grind =] theorem isLiteralInnerXConvexSet_iff {M : Set E} : IsLiteralInnerXConvexSet M ↔
    M.Nonempty ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ∃ g : E → E, δ • (r - t) + g t ∈ M :=
  Iff.rfl

/-- Every nonempty set `M` trivially satisfies `IsLiteralInnerXConvexSet` via a constant map. -/
theorem forall_nonempty_isLiteralInnerXConvexSet {M : Set E} (hne : M.Nonempty) :
    IsLiteralInnerXConvexSet M := by
  refine isLiteralInnerXConvexSet_iff.mpr ⟨hne, fun r _ t _ δ _ ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := hne
  exact ⟨fun _ ↦ m₀ - δ • (r - t), by simpa only [add_sub_cancel] using hm₀⟩

/-- The two-point set `{0, 2} ⊆ ℝ` satisfies `IsLiteralInnerXConvexSet` yet is not $X$-convex for
any fixed map `g : ℝ → ℝ`. -/
theorem not_isXConvexSet_pair (g : ℝ → ℝ) : ¬ IsXConvexSet g ({0, 2} : Set ℝ) := by
  intro h
  have hm (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) : 2 * δ + g 0 = 0 ∨ 2 * δ + g 0 = 2 := by
    have mem := h.mem_xConvex (r := (2 : ℝ)) (t := (0 : ℝ)) (by simp) (by simp) hδ
    simpa [smul_eq_mul, mul_comm] using mem
  have h0 := hm 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hm (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := hm 1 ⟨zero_le_one, le_rfl⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- Quantifier-reversed function variant placing `∃ g` inside `∀ r, t, δ`. Included solely to
show that this ordering trivializes $X$-convexity for every real function on a nonempty set. -/
def IsLiteralInnerXConvexFunOn (M : Set E) (φ : E → ℝ) : Prop :=
  M.Nonempty ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ∃ g : E → E,
    δ • (r - t) + g t ∈ M ∧ φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t
theorem isLiteralInnerXConvexFunOn_def (M : Set E) (φ : E → ℝ) :
    IsLiteralInnerXConvexFunOn M φ =
      (M.Nonempty ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ∃ g : E → E,
        δ • (r - t) + g t ∈ M ∧ φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t) := by rfl
@[simp, grind =] theorem isLiteralInnerXConvexFunOn_iff {M : Set E} {φ : E → ℝ} :
    IsLiteralInnerXConvexFunOn M φ ↔
      M.Nonempty ∧ ∀ r ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ∃ g : E → E,
        δ • (r - t) + g t ∈ M ∧ φ (δ • (r - t) + g t) ≤ δ * φ r + (1 - δ) * φ t := Iff.rfl

/-- Every real-valued function on a nonempty set satisfies `IsLiteralInnerXConvexFunOn`. -/
theorem forall_nonempty_isLiteralInnerXConvexFunOn {M : Set E} (hne : M.Nonempty)
    (φ : E → ℝ) : IsLiteralInnerXConvexFunOn M φ := by
  refine isLiteralInnerXConvexFunOn_iff.mpr ⟨hne, fun r hr t ht δ hδ ↦ ?_⟩
  rcases le_total (φ r) (φ t) with hle | hle
  · refine ⟨fun _ ↦ r - δ • (r - t), by simpa only [add_sub_cancel] using hr, ?_⟩
    rw [add_sub_cancel]; nlinarith [hδ.1, hδ.2]
  · refine ⟨fun _ ↦ t - δ • (r - t), by simpa only [add_sub_cancel] using ht, ?_⟩
    rw [add_sub_cancel]; nlinarith [hδ.1, hδ.2]

/-- The concave parabola `x ↦ -x ^ 2` fails `IsXConvexFunOn univ g` for every fixed `g : ℝ → ℝ`.
-/
theorem not_isXConvexFunOn_neg_sq (g : ℝ → ℝ) :
    ¬ IsXConvexFunOn (univ : Set ℝ) g (fun x : ℝ ↦ -x ^ 2) := by
  intro h
  by_cases hg0 : g 0 = 0
  · have hhalf := h.le (r := 2) trivial (t := 0) trivial ⟨by norm_num, by norm_num⟩ (δ := 1 / 2)
    simp only [hg0, smul_eq_mul, sub_zero, add_zero] at hhalf; norm_num at hhalf
  · have hhalf := h.le (r := -2 * g 0) trivial (t := 0) trivial
      ⟨by norm_num, by norm_num⟩ (δ := 1 / 2)
    have hzero : (1 / 2 : ℝ) • (-2 * g 0 - 0) + g 0 = 0 := by norm_num; ring
    rw [hzero] at hhalf
    have hsq : 0 < (g 0) ^ 2 := sq_pos_of_ne_zero hg0
    nlinarith

/-- Strict inequality variant placing `δ * φ t + (1 - δ) * φ t` on the right-hand side.
Included solely to formalize the counterexamples for that misprinted form. -/
def IsLiteralStrictXConvexFunOn (M : Set E) (g : E → E) (φ : E → ℝ) : Prop :=
  IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
    φ (δ • (r - t) + g t) < δ * φ t + (1 - δ) * φ t
theorem isLiteralStrictXConvexFunOn_def (M : Set E) (g : E → E) (φ : E → ℝ) :
    IsLiteralStrictXConvexFunOn M g φ =
      (IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < δ * φ t + (1 - δ) * φ t) := by rfl
@[simp, grind =] theorem isLiteralStrictXConvexFunOn_iff {M : Set E} {g : E → E} {φ : E → ℝ} :
    IsLiteralStrictXConvexFunOn M g φ ↔
      IsXConvexSet g M ∧ ∀ r ∈ M, ∀ t ∈ M, r ≠ t → ∀ δ ∈ Ioo (0 : ℝ) 1,
        φ (δ • (r - t) + g t) < δ * φ t + (1 - δ) * φ t := Iff.rfl

/-- The identity map with `g(t) = t - 1` fails `IsLiteralStrictXConvexFunOn`. -/
theorem not_isLiteralStrictXConvexFunOn_example35 :
    ¬ IsLiteralStrictXConvexFunOn univ (fun t : ℝ ↦ t - 1) id := by
  intro h
  have hbad := (isLiteralStrictXConvexFunOn_iff.mp h).2 10 trivial 0 trivial (by norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [id_eq, smul_eq_mul] at hbad; norm_num at hbad

/-- The squaring function `x ↦ x ^ 2` with `g = id` fails `IsLiteralStrictXConvexFunOn`. -/
theorem not_isLiteralStrictXConvexFunOn_sq :
    ¬ IsLiteralStrictXConvexFunOn univ id (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have hbad := (isLiteralStrictXConvexFunOn_iff.mp h).2 1 trivial 0 trivial (by norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [id_eq, smul_eq_mul] at hbad; norm_num at hbad

end Errata1And2

section Section3Examples

/-- `[1, 2] ∪ [3, ∞)` is not convex. -/
theorem not_convex_example32Set : ¬ Convex ℝ example32Set := by
  intro h
  have h1 : (2 : ℝ) ∈ example32Set :=
    mem_example32Set_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  have h2 : (3 : ℝ) ∈ example32Set := mem_example32Set_iff.mpr (Or.inr (by norm_num))
  have hmid := (convex_iff_combo_mem.mp h) 2 h1 3 h2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [mem_example32Set_iff] at hmid
  rcases hmid with ⟨_, hle⟩ | hge <;> norm_num [smul_eq_mul] at *

/-- A constant function on `[1, 2] ∪ [3, ∞)` is not classically convex (nonconvex domain). -/
theorem not_convexOn_example34 (c : ℝ) : ¬ ConvexOn ℝ example32Set (fun _ : ℝ ↦ c) :=
  fun h ↦ not_convex_example32Set h.1

/-- A constant function on `[1, 2] ∪ [3, ∞)` is $X$-convex with respect to `t ↦ t + 3`. -/
theorem isXConvexFunOn_example34 (c : ℝ) :
    IsXConvexFunOn example32Set example32Map (fun _ : ℝ ↦ c) := by
  refine isXConvexFunOn_iff.mpr ⟨isXConvexSet_example32Set, fun r _ t _ δ _ ↦ ?_⟩
  linarith

/-- The identity `id` on `ℝ` is strictly $X$-convex with respect to `t ↦ t - α` whenever `α > 0`.
-/
theorem isStrictlyXConvexFunOn_example35 {α : ℝ} (hα : 0 < α) :
    IsStrictlyXConvexFunOn univ (fun t : ℝ ↦ t - α) id := by
  rw [isStrictlyXConvexFunOn_iff, isXConvexSet_iff, isXConvexClosedOn_iff]
  refine ⟨⟨⟨0, trivial⟩, fun _ _ _ _ _ _ ↦ trivial⟩, fun r _ t _ _ δ _ ↦ ?_⟩
  simp only [id_eq, smul_eq_mul]; linarith

private lemma combo_le_of_le {r t δ b : ℝ} (hr : r ≤ b) (ht : t ≤ b)
    (hδ : δ ∈ Icc (0 : ℝ) 1) : δ * r + (1 - δ) * t ≤ b := by nlinarith [hδ.1, hδ.2]

private lemma le_combo_of_le {r t δ a : ℝ} (hr : a ≤ r) (ht : a ≤ t)
    (hδ : δ ∈ Icc (0 : ℝ) 1) : a ≤ δ * r + (1 - δ) * t := by nlinarith [hδ.1, hδ.2]

private lemma isXConvexSet_Iic_union_Icc {a b c d : ℝ} (hb : b ≤ d) (hsub : d - a ≤ b) :
    IsXConvexSet (fun t ↦ t - a) (Iic b ∪ Icc c d) := by
  rw [isXConvexSet_iff, isXConvexClosedOn_iff]
  refine ⟨⟨b, Or.inl le_rfl⟩, fun r hr t ht δ hδ ↦ Or.inl ?_⟩
  simp only [mem_union, mem_Iic, mem_Icc] at hr ht ⊢
  have hlin := combo_le_of_le (b := d) (by rcases hr with h | ⟨_, h⟩ <;> linarith)
    (by rcases ht with h | ⟨_, h⟩ <;> linarith) hδ
  simp only [smul_eq_mul]; linarith

private lemma isXConvexSet_Icc_union_Ici {a b c d : ℝ} (hd : a ≤ d) (ha : d ≤ a + c)
    (hb : a ≤ b) : IsXConvexSet (fun t ↦ t + c) (Icc a b ∪ Ici d) := by
  rw [isXConvexSet_iff, isXConvexClosedOn_iff]
  refine ⟨⟨a, Or.inl ⟨le_rfl, hb⟩⟩, fun r hr t ht δ hδ ↦ Or.inr ?_⟩
  simp only [mem_union, mem_Icc, mem_Ici] at hr ht ⊢
  have hlin := le_combo_of_le (a := a) (by rcases hr with ⟨h, _⟩ | h <;> linarith)
    (by rcases ht with ⟨h, _⟩ | h <;> linarith) hδ
  simp only [smul_eq_mul]; linarith

private lemma floor_shift_le_max {r t δ c : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    (⌊δ * (r - t) + (t - c)⌋ : ℝ) ≤ max (⌊r⌋ : ℝ) (⌊t⌋ : ℝ) := by
  have hmax := combo_le_of_le (le_max_left r t) (le_max_right r t) hδ
  have hfloor : (⌊δ * (r - t) + (t - c)⌋ : ℝ) ≤ (⌊max r t⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono (by linarith)
  rcases le_total r t with hrt | htr
  · rw [max_eq_right hrt] at hfloor; exact le_max_of_le_right hfloor
  · rw [max_eq_left htr] at hfloor; exact le_max_of_le_left hfloor

/-- The disconnected domain `(-∞, -3] ∪ [-2, -1]`. -/
def example37Set : Set ℝ := Iic (-3) ∪ Icc (-2) (-1)
theorem example37Set_def : example37Set = Iic (-3) ∪ Icc (-2) (-1) := by rfl
@[simp, grind =] theorem mem_example37Set_iff {r : ℝ} :
    r ∈ example37Set ↔ r ≤ -3 ∨ -2 ≤ r ∧ r ≤ -1 := by simp [example37Set]

/-- The downward shift map `t ↦ t - 3`. -/
def example37Map : ℝ → ℝ := fun t ↦ t - 3
theorem example37Map_def : example37Map = fun t ↦ t - 3 := by rfl
@[simp, grind =] theorem example37Map_apply (t : ℝ) : example37Map t = t - 3 := by rfl

/-- The shifted floor function `r ↦ α + ⌊r⌋`. -/
noncomputable def example37Fun (α : ℝ) : ℝ → ℝ := fun r ↦ α + (⌊r⌋ : ℝ)
theorem example37Fun_def (α : ℝ) : example37Fun α = fun r ↦ α + (⌊r⌋ : ℝ) := by rfl
@[simp, grind =] theorem example37Fun_apply (α r : ℝ) : example37Fun α r = α + (⌊r⌋ : ℝ) := by rfl

/-- `r ↦ α + ⌊r⌋` is quasi-$X$-convex on `(-∞, -3] ∪ [-2, -1]` w.r.t. `t ↦ t - 3`. -/
theorem isQuasiXConvexFunOn_example37 (α : ℝ) :
    IsQuasiXConvexFunOn example37Set example37Map (example37Fun α) := by
  have hset : IsXConvexSet example37Map example37Set := by
    rw [example37Set_def, example37Map_def]
    exact isXConvexSet_Iic_union_Icc (by norm_num) (by norm_num)
  refine isQuasiXConvexFunOn_iff.mpr ⟨hset, fun r _ t _ δ hδ ↦ ?_⟩
  simp only [example37Fun_apply, example37Map_apply, smul_eq_mul, ← add_max]
  linarith [floor_shift_le_max (r := r) (t := t) hδ (by norm_num : (0 : ℝ) ≤ 3)]

/-- The disconnected domain `(-∞, -1/50] ∪ [-1/100, 0]`. -/
noncomputable def example38Set : Set ℝ := Iic (-1 / 50) ∪ Icc (-1 / 100) 0
theorem example38Set_def : example38Set = Iic (-1 / 50) ∪ Icc (-1 / 100) 0 := by rfl
@[simp, grind =] theorem mem_example38Set_iff {r : ℝ} :
    r ∈ example38Set ↔ r ≤ -1 / 50 ∨ -1 / 100 ≤ r ∧ r ≤ 0 := by simp [example38Set]

/-- The downward shift map `t ↦ t - 1/50`. -/
noncomputable def example38Map : ℝ → ℝ := fun t ↦ t - 1 / 50
theorem example38Map_def : example38Map = fun t ↦ t - 1 / 50 := by rfl
@[simp, grind =] theorem example38Map_apply (t : ℝ) : example38Map t = t - 1 / 50 := by rfl

/-- `r ↦ α + ⌊r⌋` is quasi-$X$-convex on `(-∞, -1/50] ∪ [-1/100, 0]` w.r.t. `t ↦ t - 1/50`. -/
theorem isQuasiXConvexFunOn_example38 (α : ℝ) :
    IsQuasiXConvexFunOn example38Set example38Map (example37Fun α) := by
  have hset : IsXConvexSet example38Map example38Set := by
    rw [example38Set_def, example38Map_def]
    exact isXConvexSet_Iic_union_Icc (by norm_num) (by norm_num)
  refine isQuasiXConvexFunOn_iff.mpr ⟨hset, fun r _ t _ δ hδ ↦ ?_⟩
  simp only [example37Fun_apply, example38Map_apply, smul_eq_mul, ← add_max]
  linarith [floor_shift_le_max (r := r) (t := t) hδ (by norm_num : (0 : ℝ) ≤ 1 / 50)]

/-- At `δ = 0.502, r = -1.5, t = -2.5`, the $X$-convexity inequality for `example37Fun α` w.r.t.
`example38Map` still holds (`-3 ≤ -2.498`), so that choice is not a valid counterexample. -/
theorem example38_paper_witness_fails (α : ℝ) :
    let δ : ℝ := 502 / 1000
    let r : ℝ := -3 / 2
    let t : ℝ := -5 / 2
    example37Fun α (δ * (r - t) + example38Map t) ≤
      δ * example37Fun α r + (1 - δ) * example37Fun α t := by
  intro δ r t
  have hf_r : ⌊r⌋ = -2 := by rw [Int.floor_eq_iff]; norm_num [r]
  have hf_t : ⌊t⌋ = -3 := by rw [Int.floor_eq_iff]; norm_num [t]
  have hf_z : ⌊δ * (r - t) + example38Map t⌋ = -3 := by
    rw [Int.floor_eq_iff, example38Map_apply]; norm_num [δ, r, t]
  simp only [example37Fun_apply, hf_r, hf_t, hf_z]; dsimp only [δ]; push_cast; linarith

/-- `r ↦ α + ⌊r⌋` is not $X$-convex on `example38Set` w.r.t. `example38Map`, witnessed by
`δ = 3/5, r = -3/2, t = -5/2`. -/
theorem not_isXConvexFunOn_example38 (α : ℝ) :
    ¬ IsXConvexFunOn example38Set example38Map (example37Fun α) := by
  intro h
  let δ : ℝ := 3 / 5
  let r : ℝ := -3 / 2
  let t : ℝ := -5 / 2
  have hr : r ∈ example38Set := mem_example38Set_iff.mpr (Or.inl (by norm_num [r]))
  have ht : t ∈ example38Set := mem_example38Set_iff.mpr (Or.inl (by norm_num [t]))
  have hle := h.le hr ht (⟨by norm_num, by norm_num⟩ : δ ∈ Icc 0 1)
  have hf_r : ⌊r⌋ = -2 := by rw [Int.floor_eq_iff]; norm_num [r]
  have hf_t : ⌊t⌋ = -3 := by rw [Int.floor_eq_iff]; norm_num [t]
  have hf_z : ⌊δ • (r - t) + example38Map t⌋ = -2 := by
    rw [Int.floor_eq_iff, example38Map_apply]; norm_num [δ, r, t, smul_eq_mul]
  simp only [example37Fun_apply, hf_r, hf_t, hf_z] at hle
  dsimp only [δ] at hle; push_cast at hle; linarith

/-- `x ↦ x ^ 3` on `ℝ` is strictly quasi-$X$-convex w.r.t. `id` yet not strictly $X$-convex,
showing that strict quasi-$X$-convexity does not imply strict $X$-convexity. -/
theorem exists_isStrictlyQuasiXConvexFunOn_not_isStrictlyXConvexFunOn :
    ∃ (M : Set ℝ) (g φ : ℝ → ℝ),
      IsStrictlyQuasiXConvexFunOn M g φ ∧ ¬ IsStrictlyXConvexFunOn M g φ := by
  refine ⟨univ, id, fun x : ℝ ↦ x ^ 3, ?_, ?_⟩
  · refine isStrictlyQuasiXConvexFunOn_iff.mpr
      ⟨isXConvexSet_id_of_convex convex_univ ⟨0, trivial⟩, fun r _ t _ hne δ hδ ↦ ?_⟩
    have hcube : StrictMono (fun x : ℝ ↦ x ^ 3) := Odd.strictMono_pow (by decide)
    simp only [id_eq, smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hrt | htr
    · exact (hcube (by nlinarith [hδ.1, hδ.2] : δ * (r - t) + t < t)).trans_le (le_max_right _ _)
    · exact (hcube (by nlinarith [hδ.1, hδ.2] : δ * (r - t) + t < r)).trans_le (le_max_left _ _)
  · intro h
    have hbad := h.lt (r := -2) trivial (t := 0) trivial (by norm_num)
      (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [id_eq, smul_eq_mul] at hbad; norm_num at hbad

/-- The disconnected domain `[-1, -1/2] ∪ [0, ∞)`. -/
noncomputable def example39Set : Set ℝ := Icc (-1) (-1 / 2) ∪ Ici 0
theorem example39Set_def : example39Set = Icc (-1) (-1 / 2) ∪ Ici 0 := by rfl
@[simp, grind =] theorem mem_example39Set_iff {r : ℝ} :
    r ∈ example39Set ↔ -1 ≤ r ∧ r ≤ -1 / 2 ∨ 0 ≤ r := by simp [example39Set]

/-- The unit shift map `t ↦ t + 1`. -/
def example39Map : ℝ → ℝ := fun t ↦ t + 1
theorem example39Map_def : example39Map = fun t ↦ t + 1 := by rfl
@[simp, grind =] theorem example39Map_apply (t : ℝ) : example39Map t = t + 1 := by rfl

/-- The spike function equal to `3` at `0` and `2` elsewhere. -/
noncomputable def example39Fun : ℝ → ℝ := fun r ↦ if r = 0 then 3 else 2
theorem example39Fun_def : example39Fun = fun r ↦ if r = 0 then 3 else 2 := by rfl
@[simp, grind =] theorem example39Fun_apply (r : ℝ) :
    example39Fun r = if r = 0 then 3 else 2 := by rfl

private lemma isXConvexSet_example39Set : IsXConvexSet example39Map example39Set := by
  rw [example39Set_def, example39Map_def]
  exact isXConvexSet_Icc_union_Ici (by norm_num) (by norm_num) (by norm_num)

/-- `example39Fun` is semi-strictly quasi-$X$-convex on `[-1, -1/2] ∪ [0, ∞)` w.r.t. `t ↦ t + 1`.
-/
theorem isSemistrictlyQuasiXConvexFunOn_example39 :
    IsSemistrictlyQuasiXConvexFunOn example39Set example39Map example39Fun := by
  refine isSemistrictlyQuasiXConvexFunOn_iff.mpr
    ⟨isXConvexSet_example39Set, fun r hr t ht hne δ hδ ↦ ?_⟩
  rw [mem_example39Set_iff] at hr ht
  have hr1 : -1 ≤ r := by rcases hr with ⟨hr1, _⟩ | hr0 <;> linarith
  have ht1 : -1 ≤ t := by rcases ht with ⟨ht1, _⟩ | ht0 <;> linarith
  have h0 : r = 0 ∨ t = 0 := by
    by_contra hnone; push Not at hnone; exact hne (by simp [hnone.1, hnone.2])
  have hmax : max (example39Fun r) (example39Fun t) = 3 := by
    rcases h0 with rfl | rfl
    · by_cases ht0 : t = 0 <;> simp [ht0]; norm_num
    · by_cases hr0 : r = 0 <;> simp [hr0]; norm_num
  have hpos : 0 < δ * (r - t) + example39Map t := by
    have hgt : -1 < δ * r + (1 - δ) * t := by rcases h0 with rfl | rfl <;> nlinarith [hδ.1, hδ.2]
    rw [example39Map_apply]; linarith
  simp only [smul_eq_mul]; rw [hmax, example39Fun_apply]
  split_ifs with hzero
  · exact absurd hzero hpos.ne'
  · norm_num

/-- `example39Fun` is not strictly quasi-$X$-convex on `example39Set` w.r.t. `t ↦ t + 1`. -/
theorem not_isStrictlyQuasiXConvexFunOn_example39 :
    ¬ IsStrictlyQuasiXConvexFunOn example39Set example39Map example39Fun := by
  intro h
  have hbad := h.lt (mem_example39Set_iff.mpr (Or.inr (by norm_num : (0 : ℝ) ≤ 1)))
    (mem_example39Set_iff.mpr (Or.inr (by norm_num : (0 : ℝ) ≤ 2))) (by norm_num)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
  simp only [example39Fun_apply, example39Map_apply, smul_eq_mul] at hbad
  split_ifs at hbad <;> norm_num at *

/-- `example39Fun` is not quasi-$X$-convex on `example39Set` w.r.t. `t ↦ t + 1`. -/
theorem not_isQuasiXConvexFunOn_example39 :
    ¬ IsQuasiXConvexFunOn example39Set example39Map example39Fun := by
  intro h
  have hm1 : (-1 : ℝ) ∈ example39Set :=
    mem_example39Set_iff.mpr (Or.inl ⟨le_rfl, by norm_num⟩)
  have hbad := h.le hm1 hm1 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  simp only [example39Fun_apply, example39Map_apply, smul_eq_mul] at hbad
  split_ifs at hbad <;> norm_num at *

/-- `example39Fun` is not $X$-convex on `example39Set` w.r.t. `t ↦ t + 1`. -/
theorem not_isXConvexFunOn_example39 : ¬ IsXConvexFunOn example39Set example39Map example39Fun :=
  fun h ↦ not_isQuasiXConvexFunOn_example39 h.isQuasiXConvexFunOn

/-- The disconnected domain `[0, 2] ∪ [5, ∞)`. -/
def example310Set : Set ℝ := Icc 0 2 ∪ Ici 5
theorem example310Set_def : example310Set = Icc 0 2 ∪ Ici 5 := by rfl
@[simp, grind =] theorem mem_example310Set_iff {r : ℝ} :
    r ∈ example310Set ↔ 0 ≤ r ∧ r ≤ 2 ∨ 5 ≤ r := by simp [example310Set]

/-- The translation map `t ↦ t + 5`. -/
def example310Map : ℝ → ℝ := fun t ↦ t + 5
theorem example310Map_def : example310Map = fun t ↦ t + 5 := by rfl
@[simp, grind =] theorem example310Map_apply (t : ℝ) : example310Map t = t + 5 := by rfl

/-- The spike function equal to `2` at `0` and `1` elsewhere. -/
noncomputable def example310Fun : ℝ → ℝ := fun r ↦ if r = 0 then 2 else 1
theorem example310Fun_def : example310Fun = fun r ↦ if r = 0 then 2 else 1 := by rfl
@[simp, grind =] theorem example310Fun_apply (r : ℝ) :
    example310Fun r = if r = 0 then 2 else 1 := by rfl

private lemma isXConvexSet_example310Set : IsXConvexSet example310Map example310Set := by
  rw [example310Set_def, example310Map_def]
  exact isXConvexSet_Icc_union_Ici (by norm_num) (by norm_num) (by norm_num)

/-- On `[0, 2] ∪ [5, ∞)`, `example310Fun` is actually $X$-convex w.r.t. `t ↦ t + 5` because
`δ(r - t) + t + 5 ≥ 5 > 0` everywhere on `[0, ∞)`. -/
theorem isXConvexFunOn_example310 :
    IsXConvexFunOn example310Set example310Map example310Fun := by
  refine isXConvexFunOn_iff.mpr ⟨isXConvexSet_example310Set, fun r hr t ht δ hδ ↦ ?_⟩
  rw [mem_example310Set_iff] at hr ht
  have hge5 : 5 ≤ δ * (r - t) + example310Map t := by
    have hlin := le_combo_of_le (a := 0) (by rcases hr with ⟨hr0, _⟩ | hr5 <;> linarith)
      (by rcases ht with ⟨ht0, _⟩ | ht5 <;> linarith) hδ
    rw [example310Map_apply]; linarith
  have hne0 : δ * (r - t) + example310Map t ≠ 0 := by linarith
  simp only [example310Fun_apply, smul_eq_mul]
  split_ifs with hzero <;> first | exact absurd hzero hne0 | nlinarith [hδ.1, hδ.2]

/-- `example310Fun` is semi-strictly quasi-$X$-convex on `example310Set` w.r.t. `t ↦ t + 5`. -/
theorem isSemistrictlyQuasiXConvexFunOn_example310 :
    IsSemistrictlyQuasiXConvexFunOn example310Set example310Map example310Fun :=
  isXConvexFunOn_example310.isSemistrictlyQuasiXConvexFunOn

/-- `example310Fun` is not strictly quasi-$X$-convex on `example310Set` w.r.t. `t ↦ t + 5`. -/
theorem not_isStrictlyQuasiXConvexFunOn_example310 :
    ¬ IsStrictlyQuasiXConvexFunOn example310Set example310Map example310Fun := by
  intro h
  have h1 : (1 : ℝ) ∈ example310Set :=
    mem_example310Set_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  have h2 : (2 : ℝ) ∈ example310Set :=
    mem_example310Set_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  have hbad := h.lt h1 h2 (by norm_num) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
  simp only [example310Fun_apply, example310Map_apply, smul_eq_mul] at hbad
  split_ifs at hbad <;> norm_num at *

/-- Function on `[0, ∞)` equal to `10` at `1` and `-x` elsewhere. -/
noncomputable def remark35CounterexFun : ℝ → ℝ := fun x ↦ if x = 1 then 10 else -x
theorem remark35CounterexFun_def : remark35CounterexFun = fun x ↦ if x = 1 then 10 else -x := by rfl
@[simp, grind =] theorem remark35CounterexFun_apply (x : ℝ) :
    remark35CounterexFun x = if x = 1 then 10 else -x := by rfl

/-- The unit shift map `t ↦ t + 1`. -/
def remark35CounterexMap : ℝ → ℝ := fun t ↦ t + 1
theorem remark35CounterexMap_def : remark35CounterexMap = fun t ↦ t + 1 := by rfl
@[simp, grind =] theorem remark35CounterexMap_apply (t : ℝ) :
    remark35CounterexMap t = t + 1 := by rfl

private lemma isXConvexSet_remark35 : IsXConvexSet remark35CounterexMap (Ici (0 : ℝ)) := by
  rw [isXConvexSet_iff, isXConvexClosedOn_iff]
  refine ⟨⟨0, le_rfl⟩, fun r hr t ht δ hδ ↦ ?_⟩
  have hlin := le_combo_of_le (mem_Ici.mp hr) (mem_Ici.mp ht) hδ
  simp only [remark35CounterexMap_apply, smul_eq_mul, mem_Ici]; linarith

/-- `remark35CounterexFun` is strictly quasi-$X$-convex on `[0, ∞)` w.r.t. `t ↦ t + 1`. -/
theorem isStrictlyQuasiXConvexFunOn_remark35Counterex :
    IsStrictlyQuasiXConvexFunOn (Ici (0 : ℝ)) remark35CounterexMap remark35CounterexFun := by
  refine isStrictlyQuasiXConvexFunOn_iff.mpr ⟨isXConvexSet_remark35, fun r hr t ht hne δ hδ ↦ ?_⟩
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hz_gt : 1 < δ * (r - t) + remark35CounterexMap t := by
    have hpos : 0 < δ * r + (1 - δ) * t := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [hδ.1, hδ.2]
    rw [remark35CounterexMap_apply]; linarith
  have hge_r : -r ≤ remark35CounterexFun r := by by_cases hr1 : r = 1 <;> simp [hr1]; linarith
  have hge_t : -t ≤ remark35CounterexFun t := by by_cases ht1 : t = 1 <;> simp [ht1]; linarith
  have hlt_neg : -(δ * (r - t) + remark35CounterexMap t) < max (-r) (-t) := by
    rw [lt_max_iff, remark35CounterexMap_apply]
    rcases le_total r t with hrt | htr <;> [left; right] <;> nlinarith [hδ.1, hδ.2]
  simp only [smul_eq_mul, remark35CounterexFun_apply, hz_gt.ne', ↓reduceIte]
  exact hlt_neg.trans_le (max_le_max hge_r hge_t)

/-- `remark35CounterexFun` fails quasi-$X$-convexity on `[0, ∞)` w.r.t. `t ↦ t + 1` at
`r = 0, t = 0, δ = 1/2`. -/
theorem not_isQuasiXConvexFunOn_remark35Counterex :
    ¬ IsQuasiXConvexFunOn (Ici (0 : ℝ)) remark35CounterexMap remark35CounterexFun := by
  intro h
  have hbad := h.le (le_rfl : (0 : ℝ) ∈ Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  simp only [remark35CounterexFun_apply, remark35CounterexMap_apply, smul_eq_mul] at hbad
  norm_num at hbad

/-- For fixed `g` with `g t ≠ t`, strict quasi-$X$-convexity need not imply quasi-$X$-convexity.
-/
theorem exists_isStrictlyQuasiXConvexFunOn_not_isQuasiXConvexFunOn :
    ∃ (M : Set ℝ) (g φ : ℝ → ℝ),
      IsStrictlyQuasiXConvexFunOn M g φ ∧ ¬ IsQuasiXConvexFunOn M g φ :=
  ⟨Ici 0, remark35CounterexMap, remark35CounterexFun,
    isStrictlyQuasiXConvexFunOn_remark35Counterex, not_isQuasiXConvexFunOn_remark35Counterex⟩

/-- Strict quasi-$X$-convexity implies quasi-$X$-convexity once the diagonal and endpoint values
satisfy `φ (g t) ≤ φ t` and `φ (r - t + g t) ≤ max (φ r) (φ t)` (automatically satisfied when
`g = id` on `M`). -/
theorem IsStrictlyQuasiXConvexFunOn.isQuasiXConvexFunOn_of_boundary {E : Type*}
    [AddCommGroup E] [Module ℝ E] {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyQuasiXConvexFunOn M g φ)
    (hg0 : ∀ t ∈ M, φ (g t) ≤ φ t)
    (hg1 : ∀ r ∈ M, ∀ t ∈ M, φ (r - t + g t) ≤ max (φ r) (φ t)) :
    IsQuasiXConvexFunOn M g φ := by
  refine isQuasiXConvexFunOn_iff.mpr ⟨hφ.isXConvexSet, fun r hr t ht δ hδ ↦ ?_⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simpa only [zero_smul, zero_add] using (hg0 t ht).trans (le_max_right (φ r) (φ t))
  rcases eq_or_lt_of_le hδ.2 with rfl | hδ1
  · simpa only [one_smul] using hg1 r hr t ht
  rcases eq_or_ne r t with rfl | hne
  · simpa only [sub_self, smul_zero, zero_add, max_self] using hg0 r hr
  exact (hφ.lt hr ht hne ⟨hδ0, hδ1⟩).le

/-- Constant `0` on `ℝ` is quasi-$X$-convex w.r.t. `id` yet not strictly quasi-$X$-convex. -/
theorem exists_isQuasiXConvexFunOn_not_isStrictlyQuasiXConvexFunOn :
    ∃ (M : Set ℝ) (g φ : ℝ → ℝ),
      IsQuasiXConvexFunOn M g φ ∧ ¬ IsStrictlyQuasiXConvexFunOn M g φ := by
  refine ⟨univ, id, fun _ ↦ 0, ?_, ?_⟩
  · exact (quasiconvexOn_iff_isQuasiXConvexFunOn_id ⟨0, trivial⟩).mp
      (convexOn_const (0 : ℝ) convex_univ).quasiconvexOn
  · intro h
    have hbad := h.lt trivial trivial (by norm_num : (0 : ℝ) ≠ 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    simp at hbad

end Section3Examples

end Papers.arxiv_2208_06589
