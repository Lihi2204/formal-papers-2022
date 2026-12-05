module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kula, "Intersections of vertical
   lines with non-vertical lines", arXiv:2207.06230 (v1), https://arxiv.org/abs/2207.06230.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Point–Line Duality Between the Plane and Non-Vertical Lines

Formalizes the point–line duality map
$$f(A, B) := \{(x, y) \in \mathbb{R}^2 \mid y + A x + B = 0\}$$
from Mateusz Kula, *"Intersections of vertical lines with non-vertical lines"*
(`arXiv:2207.06230v1`), and establishes its incidence symmetry, bijection onto non-vertical lines,
parallelism characterization, concurrency-to-collinearity duality, and vertical-line intersection
duality.

## Main declarations

- `Papers.«arxiv-2207.06230».PlaneLine`: canonical carrier `Configuration.AffinePlaneLine ℝ` of
  `1`-dimensional affine subspaces of `ℝ × ℝ`.
- `Papers.«arxiv-2207.06230».verticalLine`, `Papers.«arxiv-2207.06230».IsVertical`: vertical lines
  `{p : ℝ × ℝ | p.1 = c}` in the plane.
- `Papers.«arxiv-2207.06230».dualLine`, `Papers.«arxiv-2207.06230».dualLineEmb`: the point–line
  duality map `f(A, B) = {(x, y) ∈ ℝ² | y + A * x + B = 0}` into `PlaneLine` and its embedding.
- `Papers.«arxiv-2207.06230».dualLine_bijective_nonVertical`: `dualLine` is a bijection from
  `ℝ × ℝ` onto `{l : PlaneLine | ¬ IsVertical l}`.
- `Papers.«arxiv-2207.06230».mem_dualLine_symm`: incidence symmetry
  `(P, Q) ∈ f(A, B) ↔ (A, B) ∈ f(P, Q)`.
- `Papers.«arxiv-2207.06230».dualLine_parallel_iff`: `f(A₁, B₁)` and `f(A₂, B₂)` are parallel if
  and only if `A₁ = A₂`.
- `Papers.«arxiv-2207.06230».dualLine_map_not_concurrent_of_not_collinear`: if `Q` is not
  collinear, `Q.map dualLineEmb` is not concurrent (`⋂ l ∈ Q.map dualLineEmb, l = ∅`).
- `Papers.«arxiv-2207.06230».verticalLineInterEquiv`: bijection between the intersections of
  `verticalLine A` with `⋃ l ∈ Q.map dualLineEmb, l` and the lines of slope `-A` meeting `Q`.
- `Papers.«arxiv-2207.06230».mem_verticalLine_inter_biUnion_dualLine_iff`: pointwise duality
  characterization `p ∈ verticalLine A ∩ ⋃ l ∈ Q.map dualLineEmb, l` iff `dualLine p` is
  parallel to `dualLine (A, D₁)` and meets `Q`.
- `Papers.«arxiv-2207.06230».verticalLine_inter_biUnion_finite`,
  `Papers.«arxiv-2207.06230».verticalLine_inter_biUnion_ncard_le`,
  `Papers.«arxiv-2207.06230».verticalLine_inter_biUnion_pos`: finiteness and cardinality bounds
  `1 ≤ k ≤ F.card` for vertical-line intersections with finite non-vertical line families.

## Source correspondence

- `main.tex:66`: `dualLine` (`f(A,B) := {(x,y) ∈ ℝ² : y + Ax + B = 0}`).
- `main.tex:67-72` (Lemma): `mem_dualLine_symm`.
- `main.tex:75-77`: `dualLine_map_card_and_pairwise_nonparallel`,
  `dualLine_map_not_concurrent_of_not_collinear`.
- `main.tex:78-79` and `main.tex:99`: `mem_verticalLine_inter_biUnion_dualLine_iff`,
  `verticalLine_inter_biUnion_finite`, `verticalLine_inter_biUnion_ncard_le`,
  `verticalLine_inter_biUnion_pos`, `verticalLineInterEquiv`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_06230

/-- Canonical carrier for lines in the Euclidean plane `ℝ × ℝ`: `1`-dimensional affine subspaces. -/
abbrev PlaneLine : Type := Configuration.AffinePlaneLine ℝ

/-- Underlying affine subspace in `ℝ × ℝ` of a vertical line `{p : ℝ × ℝ | p.1 = c}`. -/
def verticalSubspace (c : ℝ) : AffineSubspace ℝ (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | p.1 = c}
  smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
    change r * (p₁.1 - p₂.1) + p₃.1 = c
    linear_combination r * hp₁ - r * hp₂ + hp₃

@[simp] lemma mem_verticalSubspace_iff {c : ℝ} {p : ℝ × ℝ} :
    p ∈ verticalSubspace c ↔ p.1 = c := Iff.rfl

private lemma direction_verticalSubspace (c : ℝ) :
    (verticalSubspace c).direction = Submodule.span ℝ {((0, 1) : ℝ × ℝ)} := by
  have hp₀ : ((c, 0) : ℝ × ℝ) ∈ verticalSubspace c := rfl
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp₀, Submodule.mem_span_singleton]
  refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨t • (0, 1) + (c, 0), by simp, by simp [ht]⟩⟩
  rintro ⟨p, hp, rfl⟩
  have hp' : p.1 = c := hp
  refine ⟨p.2, ?_⟩
  ext <;> simp [vsub_eq_sub, hp']

/-- The vertical line `{(x, y) ∈ ℝ² | x = c}` as a `PlaneLine`. -/
def verticalLine (c : ℝ) : PlaneLine :=
  ⟨verticalSubspace c, by
    rw [direction_verticalSubspace]
    exact finrank_span_singleton (by simp)⟩

@[simp] lemma coe_verticalLine (c : ℝ) : (verticalLine c : AffineSubspace ℝ (ℝ × ℝ)) =
    verticalSubspace c := rfl

lemma mem_verticalLine_iff {c : ℝ} {p : ℝ × ℝ} :
    p ∈ verticalLine c ↔ p.1 = c := Iff.rfl

/-- A line in `ℝ × ℝ` is *vertical* if it equals `{p | p.1 = c}` for some `c : ℝ`. -/
def IsVertical (l : PlaneLine) : Prop :=
  ∃ c : ℝ, l = verticalLine c

lemma isVertical_iff {l : PlaneLine} : IsVertical l ↔ ∃ c : ℝ, l = verticalLine c := Iff.rfl

@[simp] lemma isVertical_verticalLine (c : ℝ) : IsVertical (verticalLine c) := ⟨c, rfl⟩

lemma verticalLine_injective : Function.Injective verticalLine := by
  intro c₁ c₂ h
  have hm : ((c₁, 0) : ℝ × ℝ) ∈ verticalLine c₂ := h ▸ rfl
  exact hm

/-- Any two vertical lines are parallel. -/
theorem verticalLine_parallel (c₁ c₂ : ℝ) :
    AffineSubspace.Parallel (verticalLine c₁).1 (verticalLine c₂).1 := by
  refine ⟨(c₂ - c₁, 0), AffineSubspace.ext_of_direction_eq ?_
    ⟨(c₂, 0), rfl, ⟨(c₁, 0), rfl, by ext <;> simp⟩⟩⟩
  simp [AffineSubspace.map_direction, direction_verticalSubspace]

/-- Underlying affine subspace in `ℝ × ℝ` of the non-vertical line `y + A * x + B = 0`. -/
def dualSubspace (q : ℝ × ℝ) : AffineSubspace ℝ (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | p.2 + q.1 * p.1 + q.2 = 0}
  smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
    change (r * (p₁.2 - p₂.2) + p₃.2) + q.1 * (r * (p₁.1 - p₂.1) + p₃.1) + q.2 = 0
    linear_combination r * hp₁ - r * hp₂ + hp₃

@[simp] lemma mem_dualSubspace_iff {q p : ℝ × ℝ} :
    p ∈ dualSubspace q ↔ p.2 + q.1 * p.1 + q.2 = 0 := Iff.rfl

private lemma direction_dualSubspace (q : ℝ × ℝ) :
    (dualSubspace q).direction = Submodule.span ℝ {((1, -q.1) : ℝ × ℝ)} := by
  have hp₀ : ((0, -q.2) : ℝ × ℝ) ∈ dualSubspace q := by simp
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp₀, Submodule.mem_span_singleton]
  refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨t • (1, -q.1) + (0, -q.2), by simp; ring, by simp [ht]⟩⟩
  rintro ⟨p, hp, rfl⟩
  have hp' : p.2 + q.1 * p.1 + q.2 = 0 := hp
  refine ⟨p.1, ?_⟩
  ext
  · simp [vsub_eq_sub]
  · simp only [vsub_eq_sub, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_neg]
    linear_combination -hp'

/-- Point–line duality map `f(A, B) := {(x, y) ∈ ℝ² | y + A * x + B = 0}` into `PlaneLine`. -/
def dualLine (q : ℝ × ℝ) : PlaneLine :=
  ⟨dualSubspace q, by
    rw [direction_dualSubspace]
    exact finrank_span_singleton (by simp)⟩

@[simp] lemma coe_dualLine (q : ℝ × ℝ) : (dualLine q : AffineSubspace ℝ (ℝ × ℝ)) =
    dualSubspace q := rfl

lemma mem_dualLine_iff {q p : ℝ × ℝ} :
    p ∈ dualLine q ↔ p.2 + q.1 * p.1 + q.2 = 0 := Iff.rfl

/-- Incidence symmetry (`main.tex:67-69`): `(P, Q) ∈ f(A, B)` if and only if
`(A, B) ∈ f(P, Q)`. -/
theorem mem_dualLine_symm (p q : ℝ × ℝ) : p ∈ dualLine q ↔ q ∈ dualLine p := by
  simp only [mem_dualLine_iff]
  constructor <;> intro h <;> linear_combination h

/-- `dualLine` is injective. -/
theorem dualLine_injective : Function.Injective dualLine := by
  intro q₁ q₂ h
  have h₀ : ((0, -q₁.2) : ℝ × ℝ) ∈ dualLine q₂ := h ▸ (by simp)
  have h₁ : ((1, -q₁.1 - q₁.2) : ℝ × ℝ) ∈ dualLine q₂ := h ▸ (by simp; ring)
  simp only [mem_dualLine_iff, mul_zero, add_zero, mul_one] at h₀ h₁
  ext
  · linear_combination h₀ - h₁
  · linear_combination -h₀

/-- Bundled embedding of `dualLine` for `Finset.map`. -/
def dualLineEmb : (ℝ × ℝ) ↪ PlaneLine := ⟨dualLine, dualLine_injective⟩

@[simp] lemma dualLineEmb_apply (q : ℝ × ℝ) : dualLineEmb q = dualLine q := rfl

/-- No dual line `f(A, B)` is vertical. -/
theorem not_isVertical_dualLine (q : ℝ × ℝ) : ¬ IsVertical (dualLine q) := by
  rintro ⟨c, hc⟩
  have h₁ : ((c, -q.1 * c - q.2) : ℝ × ℝ) ∈ verticalLine c := hc ▸ (by simp; ring)
  have h₂ : ((c + 1, -q.1 * (c + 1) - q.2) : ℝ × ℝ) ∈ verticalLine c := hc ▸ (by simp; ring)
  simp only [mem_verticalLine_iff] at h₁ h₂
  linarith

/-- Every non-vertical line in `ℝ × ℝ` lies in the range of `dualLine`. -/
theorem exists_dualLine_of_not_isVertical {l : PlaneLine} (hl : ¬ IsVertical l) :
    ∃ q : ℝ × ℝ, dualLine q = l := by
  have hne_bot : l.1 ≠ ⊥ := fun hbot ↦ by
    have hd := l.2
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot l.1).mpr hne_bot
  obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp l.2
  have hdir : l.1.direction = Submodule.span ℝ {v} := by
    ext x
    rw [Submodule.mem_span_singleton]
    exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ l.1.direction.smul_mem c hv_mem⟩
  have hv1 : v.1 ≠ 0 := by
    intro hv1
    apply hl
    refine ⟨p₀.1, Subtype.ext (AffineSubspace.ext_of_direction_eq ?_ ⟨p₀, hp₀, rfl⟩)⟩
    rw [hdir, coe_verticalLine, direction_verticalSubspace]
    have hv2 : v.2 ≠ 0 := fun hv2 ↦ hv₀ (Subtype.ext (Prod.ext hv1 hv2))
    ext x
    simp only [Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t * v.2, by ext <;> simp [hv1]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t / v.2, ?_⟩
      ext
      · simp [hv1]
      · simp [div_mul_cancel₀ _ hv2]
  let A : ℝ := -v.2 / v.1
  let B : ℝ := -p₀.2 - A * p₀.1
  refine ⟨(A, B), Subtype.ext (AffineSubspace.ext_of_direction_eq ?_
    ⟨p₀, by simp [B], hp₀⟩)⟩
  rw [coe_dualLine, direction_dualSubspace, hdir]
  ext x
  simp only [Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / v.1, ?_⟩
    ext
    · simp [div_mul_cancel₀ _ hv1]
    · simp only [A, Prod.smul_snd, smul_eq_mul]
      field_simp [hv1]
  · rintro ⟨t, rfl⟩
    refine ⟨t * v.1, ?_⟩
    ext
    · simp
    · simp only [A, Prod.smul_snd, smul_eq_mul]
      field_simp [hv1]

/-- `dualLine` is a bijection between `ℝ × ℝ` and the subtype of non-vertical lines
(`main.tex:66`). -/
theorem dualLine_bijective_nonVertical :
    Function.Bijective (fun q : ℝ × ℝ ↦
      (⟨dualLine q, not_isVertical_dualLine q⟩ : {l : PlaneLine // ¬ IsVertical l})) := by
  refine ⟨fun q₁ q₂ h ↦ dualLine_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨l, hl⟩
  obtain ⟨q, rfl⟩ := exists_dualLine_of_not_isVertical hl
  exact ⟨q, rfl⟩

/-- Two dual lines `f(A₁, B₁)` and `f(A₂, B₂)` are parallel iff `A₁ = A₂`. -/
theorem dualLine_parallel_iff (q₁ q₂ : ℝ × ℝ) :
    AffineSubspace.Parallel (dualLine q₁).1 (dualLine q₂).1 ↔ q₁.1 = q₂.1 := by
  refine ⟨fun hpar ↦ ?_, fun hA ↦ ?_⟩
  · have hdir := hpar.direction_eq
    rw [coe_dualLine, coe_dualLine, direction_dualSubspace, direction_dualSubspace] at hdir
    have hmem : ((1, -q₁.1) : ℝ × ℝ) ∈ Submodule.span ℝ {((1, -q₂.1) : ℝ × ℝ)} := by
      rw [← hdir]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have ht1 : t = 1 := by simpa using congrArg Prod.fst ht
    have ht2 : -t * q₂.1 = -q₁.1 := by simpa using congrArg Prod.snd ht
    subst ht1
    linarith
  · refine ⟨(0, -q₂.2 + q₁.2), AffineSubspace.ext_of_direction_eq ?_
      ⟨(0, -q₂.2), by simp, ⟨(0, -q₁.2), by simp, by ext <;> simp⟩⟩⟩
    simp [AffineSubspace.map_direction, coe_dualLine, direction_dualSubspace, hA]

/-- Two lines `l₁, l₂ : PlaneLine` are parallel in the sense of `AffineSubspace.Parallel` iff
they are parallel in the sense of `Configuration.Parallel`. -/
theorem parallel_iff_configuration_parallel (l₁ l₂ : PlaneLine) :
    AffineSubspace.Parallel l₁.1 l₂.1 ↔ Configuration.Parallel (ℝ × ℝ) l₁ l₂ := by
  have hne : ∀ l : PlaneLine, l.1 ≠ ⊥ := fun l hbot ↦ by
    have hd := l.2
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
    exact zero_ne_one hd
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases heq : l₁ = l₂
    · exact Or.inl heq
    · right
      rintro p ⟨hp₁, hp₂⟩
      obtain ⟨v, hv⟩ := h
      apply heq (Subtype.ext (AffineSubspace.ext_of_direction_eq ?_ ⟨p, hp₁, hp₂⟩))
      simp [hv, AffineSubspace.map_direction]
  · rcases h with rfl | hdisj
    · exact AffineSubspace.Parallel.refl l₁.1
    · obtain ⟨p₁, hp₁⟩ := (AffineSubspace.nonempty_iff_ne_bot l₁.1).mpr (hne l₁)
      obtain ⟨p₂, hp₂⟩ := (AffineSubspace.nonempty_iff_ne_bot l₂.1).mpr (hne l₂)
      obtain ⟨⟨v₁, hv₁_mem⟩, hv₁₀, hv₁_span⟩ := finrank_eq_one_iff'.mp l₁.2
      obtain ⟨⟨v₂, hv₂_mem⟩, hv₂₀, hv₂_span⟩ := finrank_eq_one_iff'.mp l₂.2
      have hdir : l₁.1.direction = l₂.1.direction := by
        have hdet : v₁.1 * v₂.2 - v₁.2 * v₂.1 = 0 := by
          by_contra hdet
          let d : ℝ × ℝ := p₂ -ᵥ p₁
          let c₁ : ℝ := (d.1 * v₂.2 - d.2 * v₂.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1)
          let c₂ : ℝ := (v₁.1 * d.2 - v₁.2 * d.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1)
          have hdet' : v₂.2 * v₁.1 - v₂.1 * v₁.2 ≠ 0 := fun h ↦ hdet (by linear_combination h)
          have hv_eq : c₁ • v₁ + c₂ • v₂ = d := by
            ext <;> dsimp [c₁, c₂] <;> field_simp [hdet, hdet'] <;> ring
          have hp_l₁ : (c₁ • v₁) +ᵥ p₁ ∈ l₁ :=
            AffineSubspace.vadd_mem_of_mem_direction (l₁.1.direction.smul_mem c₁ hv₁_mem) hp₁
          have hp_l₂ : (c₁ • v₁) +ᵥ p₁ ∈ l₂ := by
            have heq_pt : (c₁ • v₁) +ᵥ p₁ = ((-c₂) • v₂) +ᵥ p₂ := by
              simp only [d, vsub_eq_sub, vadd_eq_add] at hv_eq ⊢
              ext
              · have := congrArg Prod.fst hv_eq; dsimp at this ⊢; linarith
              · have := congrArg Prod.snd hv_eq; dsimp at this ⊢; linarith
            rw [heq_pt]
            exact AffineSubspace.vadd_mem_of_mem_direction
              (l₂.1.direction.smul_mem (-c₂) hv₂_mem) hp₂
          exact hdisj ((c₁ • v₁) +ᵥ p₁) ⟨hp_l₁, hp_l₂⟩
        have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₁₀ (Subtype.ext h0)
        have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv₂₀ (Subtype.ext h0)
        have hs₁ : l₁.1.direction = Submodule.span ℝ {v₁} := by
          ext x; rw [Submodule.mem_span_singleton]
          exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv₁_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
            fun ⟨c, hc⟩ ↦ hc ▸ l₁.1.direction.smul_mem c hv₁_mem⟩
        have hs₂ : l₂.1.direction = Submodule.span ℝ {v₂} := by
          ext x; rw [Submodule.mem_span_singleton]
          exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv₂_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
            fun ⟨c, hc⟩ ↦ hc ▸ l₂.1.direction.smul_mem c hv₂_mem⟩
        rw [hs₁, hs₂]
        by_cases hv₁1 : v₁.1 = 0
        · have hv₁2 : v₁.2 ≠ 0 := fun h2 ↦ hv₁_ne (Prod.ext hv₁1 h2)
          have hv₂1 : v₂.1 = 0 := by
            have : v₁.2 * v₂.1 = 0 := by linear_combination -hdet + v₂.2 * hv₁1
            exact (mul_eq_zero.mp this).resolve_left hv₁2
          have hv₂2 : v₂.2 ≠ 0 := fun h2 ↦ hv₂_ne (Prod.ext hv₂1 h2)
          ext x; simp only [Submodule.mem_span_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨t, rfl⟩
            refine ⟨t * v₁.2 / v₂.2, ?_⟩
            ext <;> simp [hv₁1, hv₂1, div_mul_cancel₀ _ hv₂2]
          · rintro ⟨t, rfl⟩
            refine ⟨t * v₂.2 / v₁.2, ?_⟩
            ext <;> simp [hv₁1, hv₂1, div_mul_cancel₀ _ hv₁2]
        · have hv₂1 : v₂.1 ≠ 0 := fun h21 ↦ by
            have : v₁.1 * v₂.2 = 0 := by linear_combination hdet + v₁.2 * h21
            exact hv₂_ne (Prod.ext h21 ((mul_eq_zero.mp this).resolve_left hv₁1))
          ext x; simp only [Submodule.mem_span_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨t, rfl⟩
            refine ⟨t * v₁.1 / v₂.1, ?_⟩
            ext
            · simp [div_mul_cancel₀ _ hv₂1]
            · simp only [Prod.smul_snd, smul_eq_mul]
              field_simp [hv₂1]
              linear_combination t * hdet
          · rintro ⟨t, rfl⟩
            refine ⟨t * v₂.1 / v₁.1, ?_⟩
            ext
            · simp [div_mul_cancel₀ _ hv₁1]
            · simp only [Prod.smul_snd, smul_eq_mul]
              field_simp [hv₁1]
              linear_combination -t * hdet
      refine ⟨p₂ -ᵥ p₁, AffineSubspace.ext_of_direction_eq ?_
        ⟨p₂, hp₂, ⟨p₁, hp₁, vsub_vadd p₂ p₁⟩⟩⟩
      simp [AffineSubspace.map_direction, hdir]

/-- If no two points of `Q` lie on one vertical line, then `Q.map dualLineEmb` has cardinality
`Q.card` and consists of pairwise non-parallel non-vertical lines (`main.tex:75-77`, `99`). -/
theorem dualLine_map_card_and_pairwise_nonparallel {Q : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    (Q.map dualLineEmb).card = Q.card ∧
      (∀ l ∈ Q.map dualLineEmb, ¬ IsVertical l) ∧
      (∀ l₁ ∈ Q.map dualLineEmb, ∀ l₂ ∈ Q.map dualLineEmb,
        l₁ ≠ l₂ → ¬ AffineSubspace.Parallel l₁.1 l₂.1) := by
  refine ⟨Finset.card_map dualLineEmb, ?_, ?_⟩
  · intro l hl
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hl
    exact not_isVertical_dualLine q
  · intro l₁ hl₁ l₂ hl₂ hne hpar
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hl₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp hl₂
    rw [dualLineEmb_apply, dualLineEmb_apply, dualLine_parallel_iff] at hpar
    exact hne (congrArg dualLineEmb (hinj hq₁ hq₂ hpar))

/-- If `Q` is not collinear, then the dual line family `Q.map dualLineEmb` is not concurrent
(`main.tex:77`, `99`). -/
theorem dualLine_map_not_concurrent_of_not_collinear {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    ¬ ∃ p : ℝ × ℝ, ∀ l ∈ Q.map dualLineEmb, p ∈ l := by
  rintro ⟨p, hp⟩
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0, -p.2), (1, -p.1), fun q hq ↦ ?_⟩
  have hmem : p ∈ dualLine q := hp (dualLine q) (Finset.mem_map_of_mem dualLineEmb hq)
  rw [mem_dualLine_symm, mem_dualLine_iff] at hmem
  refine ⟨q.1, ?_⟩
  ext
  · simp
  · simp only [Prod.smul_snd, smul_eq_mul, mul_neg, vadd_eq_add, Prod.snd_add]
    linear_combination hmem

/-- Also express non-concurrency as empty intersection `⋂ l ∈ Q.map dualLineEmb, l = ∅`
(`main.tex:58`). -/
theorem dualLine_map_iInter_eq_empty {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    (⋂ l ∈ Q.map dualLineEmb, (l : Set (ℝ × ℝ))) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  apply dualLine_map_not_concurrent_of_not_collinear hnc
  refine ⟨p, fun l hl ↦ ?_⟩
  simp only [Set.mem_iInter] at hp
  exact hp l hl

/-- Bijection between the intersections of `verticalLine A` with `⋃ l ∈ Q.map dualLineEmb, l` and
the parameters `y : ℝ` for which `dualLine (A, y)` meets `Q` (`main.tex:78-79`, `99`). -/
def verticalLineInterEquiv (Q : Finset (ℝ × ℝ)) (A : ℝ) :
    {p : ℝ × ℝ // p ∈ (verticalLine A : Set (ℝ × ℝ)) ∩
      (⋃ l ∈ Q.map dualLineEmb, (l : Set (ℝ × ℝ)))} ≃
    {y : ℝ // ((dualLine (A, y) : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty} where
  toFun p :=
    ⟨p.1.2, by
      rcases p.2 with ⟨hpA, hpU⟩
      have hpA' : p.1.1 = A := hpA
      simp only [Set.mem_iUnion, exists_prop] at hpU
      obtain ⟨l, hl, hpl⟩ := hpU
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hl
      refine ⟨q, ?_, hq⟩
      have hsymm : q ∈ dualLine p.1 := (mem_dualLine_symm p.1 q).mp hpl
      have hp_eq : p.1 = (A, p.1.2) := Prod.ext hpA' rfl
      rwa [← hp_eq]⟩
  invFun y :=
    ⟨(A, y.1), by
      refine ⟨rfl, ?_⟩
      obtain ⟨q, hq_line, hqQ⟩ := y.2
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨dualLine q, Finset.mem_map_of_mem dualLineEmb hqQ, ?_⟩
      exact (mem_dualLine_symm (A, y.1) q).mpr hq_line⟩
  left_inv p := by
    ext
    · exact p.2.1.symm
    · rfl
  right_inv y := by
    ext
    rfl

/-- Pointwise vertical-line intersection duality (`main.tex:79`): `p` lies in
`verticalLine A ∩ ⋃ l ∈ Q.map dualLineEmb, l` iff `dualLine p` is parallel to
`dualLine (A, D₁)` and meets `Q`. -/
theorem mem_verticalLine_inter_biUnion_dualLine_iff (Q : Finset (ℝ × ℝ)) (A D₁ : ℝ)
    (p : ℝ × ℝ) :
    p ∈ (verticalLine A : Set (ℝ × ℝ)) ∩
      (⋃ l ∈ Q.map dualLineEmb, (l : Set (ℝ × ℝ))) ↔
      AffineSubspace.Parallel (dualLine p).1 (dualLine (A, D₁)).1 ∧
        ((dualLine p : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty := by
  rw [Set.mem_inter_iff, SetLike.mem_coe, mem_verticalLine_iff,
    ← dualLine_parallel_iff p (A, D₁)]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_iUnion, Finset.mem_map, dualLineEmb_apply, exists_prop,
    exists_exists_and_eq_and, SetLike.mem_coe, Set.Nonempty, Set.mem_inter_iff]
  exact exists_congr fun q ↦ ⟨fun ⟨hqQ, hpq⟩ ↦ ⟨(mem_dualLine_symm p q).mp hpq, hqQ⟩,
    fun ⟨hqp, hqQ⟩ ↦ ⟨hqQ, (mem_dualLine_symm p q).mpr hqp⟩⟩

private lemma exists_unique_inter_verticalLine {l : PlaneLine} (hl : ¬ IsVertical l) (A : ℝ) :
    ∃! p : ℝ × ℝ, p ∈ (verticalLine A : Set (ℝ × ℝ)) ∩ (l : Set (ℝ × ℝ)) := by
  obtain ⟨q, rfl⟩ := exists_dualLine_of_not_isVertical hl
  refine ⟨(A, -(q.1 * A + q.2)), ⟨rfl, ?_⟩, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
  · simp only [SetLike.mem_coe, mem_dualLine_iff]
    ring
  · have hp1' : p.1 = A := hp1
    have hp2' : p.2 + q.1 * p.1 + q.2 = 0 := hp2
    ext
    · exact hp1'
    · linear_combination hp2' - q.1 * hp1'

private lemma verticalLine_inter_biUnion_eq_image {F : Finset PlaneLine}
    (hnv : ∀ l ∈ F, ¬ IsVertical l) (A : ℝ) :
    ∃ φ : PlaneLine → ℝ × ℝ,
      ((verticalLine A : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))) =
        φ '' (F : Set PlaneLine) := by
  classical
  let φ : PlaneLine → ℝ × ℝ := fun l ↦
    if hl : ¬ IsVertical l then Classical.choose (exists_unique_inter_verticalLine hl A)
    else (0, 0)
  refine ⟨φ, ?_⟩
  ext p
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpA, l, hlF, hpl⟩
    have hl : ¬ IsVertical l := hnv l hlF
    have hspec := Classical.choose_spec (exists_unique_inter_verticalLine hl A)
    have hφ : φ l = Classical.choose (exists_unique_inter_verticalLine hl A) := dite_eq_left hl
    exact ⟨l, hlF, hφ ▸ (hspec.2 p ⟨hpA, hpl⟩).symm⟩
  · rintro ⟨l, hlF, rfl⟩
    have hl : ¬ IsVertical l := hnv l hlF
    have hspec := Classical.choose_spec (exists_unique_inter_verticalLine hl A)
    have hφ : φ l = Classical.choose (exists_unique_inter_verticalLine hl A) := dite_eq_left hl
    rw [hφ]
    exact ⟨hspec.1.1, l, hlF, hspec.1.2⟩

/-- A vertical line meets the union of any finite family `F` of non-vertical lines in finitely
many points (`main.tex:78`). -/
theorem verticalLine_inter_biUnion_finite {F : Finset PlaneLine}
    (hnv : ∀ l ∈ F, ¬ IsVertical l) (A : ℝ) :
    ((verticalLine A : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).Finite := by
  obtain ⟨φ, hφ⟩ := verticalLine_inter_biUnion_eq_image hnv A
  rw [hφ]
  exact F.finite_toSet.image φ

/-- A vertical line meets the union of a finite family `F` of non-vertical lines in at most
`F.card` points (`main.tex:78`, `k ≤ n`). -/
theorem verticalLine_inter_biUnion_ncard_le {F : Finset PlaneLine}
    (hnv : ∀ l ∈ F, ¬ IsVertical l) (A : ℝ) :
    ((verticalLine A : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ≤ F.card := by
  obtain ⟨φ, hφ⟩ := verticalLine_inter_biUnion_eq_image hnv A
  rw [hφ, ← Set.ncard_coe_finset F]
  exact Set.ncard_image_le F.finite_toSet

/-- A vertical line meets the union of a nonempty finite family `F` of non-vertical lines in at
least `1` point (`main.tex:78`, `1 ≤ k`). -/
theorem verticalLine_inter_biUnion_pos {F : Finset PlaneLine}
    (hnv : ∀ l ∈ F, ¬ IsVertical l) (hF : F.Nonempty) (A : ℝ) :
    1 ≤ ((verticalLine A : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard := by
  obtain ⟨φ, hφ⟩ := verticalLine_inter_biUnion_eq_image hnv A
  rw [hφ]
  exact Set.Nonempty.ncard_pos (F.finite_toSet.image φ) (Set.Nonempty.image φ hF)

end Papers.arxiv_2207_06230

end
