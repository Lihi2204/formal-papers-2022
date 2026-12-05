module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musavvir Ali, Ehtesham Akhter,
   "w-Invexity and Optimality Problem", arXiv:2208.10080 (2022-08-22),
   https://arxiv.org/abs/2208.10080. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2208_10080.Defs

/-!
# Properties, Characterizations, and Closure Rules for w-Invex Functions

Fundamental implications, geometric characterizations, minimizer-set structure, algebraic closure
laws, composition rules, and erratum witnesses for $w$-preinvex and $w$-prequasi-invex functions
over arbitrary real modules `E` (`[AddCommMonoid E] [Module ℝ E]`; in particular, every theorem
applies directly to `EuclideanSpace ℝ (Fin n)` via its `AddCommMonoid` and `Module ℝ`
instances):

1. **Implication & epigraph characterization**: every $w$-preinvex function is $w$-prequasi-invex;
   a function is $w$-preinvex on `X` iff its restricted epigraph `epigraphOn X h` is
   `(epiW w, epiEta η)`-invex, with `(epigraphOn X h).Nonempty ↔ X.Nonempty`.
2. **Sublevel-set characterizations**: every sublevel set `sublevelSet X h α` of a $w$-preinvex
   function is $w$-invex, and $w$-prequasi-invexity on `X` is equivalent to $w$-invexity of all
   sublevel sets `sublevelSet X h α` (equivalently together with `IsWInvex w η X`).
3. **Minimizer sets**: for a $w$-preinvex function with greatest lower bound `ν` (`IsGLB (h '' X) ν`
   or `sInf (h '' X)` under `X.Nonempty` and `BddBelow (h '' X)`), the optimal set
   `{z ∈ X | h z = ν}` is $w$-invex; under $w$-strict preinvexity, `{z ∈ X | h z = ν}` is a
   subsingleton (and unique when attained).
4. **Closure & composition**: closure of $w$-preinvexity under nonnegative/positive scalar
   multiplication, finite sums, positive linear combinations, and composition with monotone convex
   functions; closure of $w$-prequasi-invexity under composition with monotone functions.
5. **$w$-pre-pseudoinvexity implication & erratum witness**: every $w$-preinvex function satisfies
   the repaired predicate `IsWPrePseudoinvexOn`, whereas smooth affine $w$-preinvex functions on
   `ℝ` and `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) refute the literal basepoint form
   `IsWPrePseudoinvexLiteralOn`.

## Main declarations

* `Papers.arxiv_2208_10080.IsWPreinvexOn.isWPrequasiInvexOn`
* `Papers.arxiv_2208_10080.isWPreinvexOn_iff_isWInvex_epigraphOn`,
  `Papers.arxiv_2208_10080.epigraphOn_nonempty_iff`
* `Papers.arxiv_2208_10080.IsWPreinvexOn.isWInvex_sublevelSet`
* `Papers.arxiv_2208_10080.isWPrequasiInvexOn_iff_isWInvex_sublevelSet`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_iff_isWInvex_and_sublevelSet`
* `Papers.arxiv_2208_10080.IsWPreinvexOn.isWInvex_argminSet`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWInvex_argminSet_sInf`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.subsingleton_argminSet`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.existsUnique_argminSet`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.subsingleton_argminSet_sInf`
* `Papers.arxiv_2208_10080.IsWPreinvexOn.smul_nonneg`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.smul_pos`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.add`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_finset_sum`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_fin_sum`
* `Papers.arxiv_2208_10080.IsWPreinvexOn.comp_convexOn_monotoneOn`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.comp_convexOn_monotone`
* `Papers.arxiv_2208_10080.IsWPreinvexOn.isWPrePseudoinvexOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn_euclidean`
* `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.comp_monotoneOn`,
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.comp_monotone`

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.10080`):

* Section 3, Remark 3.3 (lines 118–120):
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWPrequasiInvexOn`.
* Section 3, Theorem 3.9 (lines 160–176):
  `Papers.arxiv_2208_10080.isWPreinvexOn_iff_isWInvex_epigraphOn`,
  `Papers.arxiv_2208_10080.epigraphOn_nonempty_iff`.
* Section 3, Theorem 3.10 (lines 177–188):
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWInvex_sublevelSet`.
* Section 3, Theorem 3.11 (lines 189–196):
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_iff_isWInvex_sublevelSet`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_iff_isWInvex_and_sublevelSet`.
* Section 3, Theorem 3.12 (lines 197–215):
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWInvex_argminSet`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWInvex_argminSet_sInf`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.subsingleton_argminSet`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.existsUnique_argminSet`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.subsingleton_argminSet_sInf`.
* Section 3, Theorem 3.15 (lines 235–240):
  `Papers.arxiv_2208_10080.IsWPreinvexOn.smul_nonneg`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.smul_pos`.
* Section 3, Theorem 3.16 (lines 241–248): `Papers.arxiv_2208_10080.IsWPreinvexOn.add`.
* Section 3, Theorem 3.17 (lines 250–253):
  `Papers.arxiv_2208_10080.isWPreinvexOn_finset_sum`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_fin_sum`.
* Section 3, Theorem 3.18 (lines 254–265):
  `Papers.arxiv_2208_10080.IsWPreinvexOn.comp_convexOn_monotoneOn`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.comp_convexOn_monotone`.
* Section 3, Theorem 3.20 (lines 269–280):
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWPrePseudoinvexOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn_euclidean`.
* Section 3, Theorem 3.23 (lines 292–303):
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.comp_monotoneOn`,
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.comp_monotone`.

## Formalization Notes

* In Section 3, Definition 3.19 states the $w$-pre-pseudoinvex inequality at
  `z₂ + δ • η z₁ (w z₂)` rather than `w z₂ + δ • η z₁ (w z₂)`, whereas the proof of Theorem 3.20
  uses `w z₂ + δ • η z₁ (w z₂)` (and chooses `b z₁ z₂ = h z₂ - h z₁`, which is positive when
  `h z₁ < h z₂` and is extended by `1` otherwise in `IsWPrePseudoinvexOn`).
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isWPrePseudoinvexOn` formalizes the repaired implication
  for `IsWPrePseudoinvexOn`, while
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn` and
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn_euclidean` show
  that the literal statement `IsWPrePseudoinvexLiteralOn` fails even for smooth affine `w`-preinvex
  functions on `ℝ` and `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`).
-/

@[expose] public section

open Set

namespace Papers.arxiv_2208_10080

/-! ### 1. Epigraph Nonemptiness -/

section EpigraphNonempty

/-- The restricted epigraph `epigraphOn X h` is nonempty if and only if the domain `X` is
nonempty. -/
theorem epigraphOn_nonempty_iff {E : Type*} {X : Set E} {h : E → ℝ} :
    (epigraphOn X h).Nonempty ↔ X.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, (mem_epigraphOn_iff.mp hp).1⟩
  · rintro ⟨z, hz⟩
    exact ⟨(z, h z), mem_epigraphOn_iff.mpr ⟨hz, le_rfl⟩⟩

end EpigraphNonempty

/-! ### 2. Implication, Epigraph, and Sublevel-Set Characterizations -/

section GeneralProperties

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
variable {w : E → E} {η : E → E → E} {X : Set E}

/-- Every `w`-preinvex function on `X` with respect to `η` is `w`-prequasi-invex on `X`. -/
theorem IsWPreinvexOn.isWPrequasiInvexOn {h : E → ℝ} (hh : IsWPreinvexOn w η X h) :
    IsWPrequasiInvexOn w η X h := by
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  refine (isWPrequasiInvexOn_iff w η X h).mpr ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
  have hbound := hle hz₁ hz₂ h0 h1
  have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr h1
  have hmax₁ : δ * h z₁ ≤ δ * max (h z₁) (h z₂) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) h0
  have hmax₂ : (1 - δ) * h z₂ ≤ (1 - δ) * max (h z₁) (h z₂) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h1m
  linarith

/-- A function `h : E → ℝ` is `w`-preinvex on `X` with respect to `η` if and only if its
restricted epigraph `epigraphOn X h` is `(epiW w, epiEta η)`-invex. -/
theorem isWPreinvexOn_iff_isWInvex_epigraphOn {h : E → ℝ} :
    IsWPreinvexOn w η X h ↔ IsWInvex (epiW w) (epiEta η) (epigraphOn X h) := by
  rw [isWPreinvexOn_iff, isWInvex_iff]
  constructor
  · rintro ⟨hX, hle⟩ q hq p hp δ h0 h1
    obtain ⟨hqX, hqh⟩ := mem_epigraphOn_iff.mp hq
    obtain ⟨hpX, hph⟩ := mem_epigraphOn_iff.mp hp
    rw [epiW_add_smul_epiEta, mem_epigraphOn_iff]
    refine ⟨(isWInvexAt_iff w η q.1 X).mp (hX hqX) hpX h0 h1, ?_⟩
    have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr h1
    have hmain := hle hpX hqX h0 h1
    have hp_mul : δ * h p.1 ≤ δ * p.2 := mul_le_mul_of_nonneg_left hph h0
    have hq_mul : (1 - δ) * h q.1 ≤ (1 - δ) * q.2 := mul_le_mul_of_nonneg_left hqh h1m
    linarith
  · intro hepi
    have hpt : ∀ {z₁ z₂ : E} {δ : ℝ}, z₁ ∈ X → z₂ ∈ X → 0 ≤ δ → δ ≤ 1 →
        (w z₂ + δ • η z₁ (w z₂), δ * h z₁ + (1 - δ) * h z₂) ∈ epigraphOn X h := by
      intro z₁ z₂ δ hz₁ hz₂ h0 h1
      have hq : (z₂, h z₂) ∈ epigraphOn X h := mem_epigraphOn_iff.mpr ⟨hz₂, le_rfl⟩
      have hp : (z₁, h z₁) ∈ epigraphOn X h := mem_epigraphOn_iff.mpr ⟨hz₁, le_rfl⟩
      have hmem := (isWInvexAt_iff (epiW w) (epiEta η) (z₂, h z₂) (epigraphOn X h)).mp
        (hepi hq) hp h0 h1
      rwa [epiW_add_smul_epiEta] at hmem
    refine ⟨(isWInvex_iff w η X).mpr fun z₂ hz₂ ↦
      (isWInvexAt_iff w η z₂ X).mpr fun z₁ hz₁ δ h0 h1 ↦
        (mem_epigraphOn_iff.mp (hpt hz₁ hz₂ h0 h1)).1,
      fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ (mem_epigraphOn_iff.mp (hpt hz₁ hz₂ h0 h1)).2⟩

/-- Every sublevel set `sublevelSet X h α` of a `w`-preinvex function on `X` is `w`-invex. -/
theorem IsWPreinvexOn.isWInvex_sublevelSet {h : E → ℝ} (hh : IsWPreinvexOn w η X h) (α : ℝ) :
    IsWInvex w η (sublevelSet X h α) := by
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  refine (isWInvex_iff w η (sublevelSet X h α)).mpr fun z₂ hz₂ ↦
    (isWInvexAt_iff w η z₂ (sublevelSet X h α)).mpr fun z₁ hz₁ δ h0 h1 ↦ ?_
  obtain ⟨hz₂X, hz₂h⟩ := mem_sublevelSet_iff.mp hz₂
  obtain ⟨hz₁X, hz₁h⟩ := mem_sublevelSet_iff.mp hz₁
  refine mem_sublevelSet_iff.mpr ⟨((isWInvex_iff w η X).mp hX hz₂X) hz₁X h0 h1, ?_⟩
  have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr h1
  have hmain := hle hz₁X hz₂X h0 h1
  have hmul₁ : δ * h z₁ ≤ δ * α := mul_le_mul_of_nonneg_left hz₁h h0
  have hmul₂ : (1 - δ) * h z₂ ≤ (1 - δ) * α := mul_le_mul_of_nonneg_left hz₂h h1m
  linarith

/-- A function `h : E → ℝ` is `w`-prequasi-invex on `X` with respect to `η` if and only if every
sublevel set `sublevelSet X h α` is `w`-invex. -/
theorem isWPrequasiInvexOn_iff_isWInvex_sublevelSet {h : E → ℝ} :
    IsWPrequasiInvexOn w η X h ↔ ∀ α : ℝ, IsWInvex w η (sublevelSet X h α) := by
  rw [isWPrequasiInvexOn_iff]
  constructor
  · rintro ⟨hX, hle⟩ α
    refine (isWInvex_iff w η (sublevelSet X h α)).mpr fun z₂ hz₂ ↦
      (isWInvexAt_iff w η z₂ (sublevelSet X h α)).mpr fun z₁ hz₁ δ h0 h1 ↦ ?_
    obtain ⟨hz₂X, hz₂h⟩ := mem_sublevelSet_iff.mp hz₂
    obtain ⟨hz₁X, hz₁h⟩ := mem_sublevelSet_iff.mp hz₁
    refine mem_sublevelSet_iff.mpr ⟨((isWInvex_iff w η X).mp hX hz₂X) hz₁X h0 h1, ?_⟩
    exact (hle hz₁X hz₂X h0 h1).trans (max_le hz₁h hz₂h)
  · intro hsub
    have hX : IsWInvex w η X := by
      refine (isWInvex_iff w η X).mpr fun z₂ hz₂ ↦
        (isWInvexAt_iff w η z₂ X).mpr fun z₁ hz₁ δ h0 h1 ↦ ?_
      have hmem := (isWInvexAt_iff w η z₂ (sublevelSet X h (max (h z₁) (h z₂)))).mp
        ((isWInvex_iff w η _).mp (hsub (max (h z₁) (h z₂)))
          (mem_sublevelSet_iff.mpr ⟨hz₂, le_max_right _ _⟩))
        (mem_sublevelSet_iff.mpr ⟨hz₁, le_max_left _ _⟩) h0 h1
      exact (mem_sublevelSet_iff.mp hmem).1
    refine ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
    have hmem := (isWInvexAt_iff w η z₂ (sublevelSet X h (max (h z₁) (h z₂)))).mp
      ((isWInvex_iff w η _).mp (hsub (max (h z₁) (h z₂)))
        (mem_sublevelSet_iff.mpr ⟨hz₂, le_max_right _ _⟩))
      (mem_sublevelSet_iff.mpr ⟨hz₁, le_max_left _ _⟩) h0 h1
    exact (mem_sublevelSet_iff.mp hmem).2

/-- A function `h : E → ℝ` is `w`-prequasi-invex on `X` with respect to `η` if and only if `X` is
`w`-invex and every sublevel set `sublevelSet X h α` is `w`-invex. -/
theorem isWPrequasiInvexOn_iff_isWInvex_and_sublevelSet {h : E → ℝ} :
    IsWPrequasiInvexOn w η X h ↔ IsWInvex w η X ∧ ∀ α : ℝ, IsWInvex w η (sublevelSet X h α) :=
  ⟨fun hh ↦ ⟨hh.isWInvex, isWPrequasiInvexOn_iff_isWInvex_sublevelSet.mp hh⟩,
    fun hh ↦ isWPrequasiInvexOn_iff_isWInvex_sublevelSet.mpr hh.2⟩

/-! ### 3. Minimizer Sets -/

/-- If `h` is `w`-preinvex on `X` and `ν` is a greatest lower bound of `h '' X`, then the
minimizer set `{z ∈ X | h z = ν}` is `w`-invex. -/
theorem IsWPreinvexOn.isWInvex_argminSet {h : E → ℝ} {ν : ℝ}
    (hh : IsWPreinvexOn w η X h) (hν : IsGLB (h '' X) ν) :
    IsWInvex w η {z ∈ X | h z = ν} := by
  have heq : {z ∈ X | h z = ν} = sublevelSet X h ν := by
    ext z
    rw [mem_sublevelSet_iff]
    refine ⟨fun hz ↦ ⟨hz.1, hz.2.le⟩, fun hz ↦ ⟨hz.1, le_antisymm hz.2 ?_⟩⟩
    exact hν.1 ⟨z, hz.1, rfl⟩
  rw [heq]
  exact hh.isWInvex_sublevelSet ν

/-- If `h` is `w`-preinvex on a nonempty set `X` and `h '' X` is bounded below, then the `sInf`
minimizer set `{z ∈ X | h z = sInf (h '' X)}` is `w`-invex. -/
theorem IsWPreinvexOn.isWInvex_argminSet_sInf {h : E → ℝ}
    (hh : IsWPreinvexOn w η X h) (hX : X.Nonempty) (hbdd : BddBelow (h '' X)) :
    IsWInvex w η {z ∈ X | h z = sInf (h '' X)} :=
  hh.isWInvex_argminSet (isGLB_csInf (hX.image h) hbdd)

/-- If `h` is `w`-strictly preinvex on `X` and `ν` is a greatest lower bound of `h '' X`, then
the minimizer set `{z ∈ X | h z = ν}` has at most one element. -/
theorem IsWStrictPreinvexOn.subsingleton_argminSet {h : E → ℝ} {ν : ℝ}
    (hh : IsWStrictPreinvexOn w η X h) (hν : IsGLB (h '' X) ν) :
    {z ∈ X | h z = ν}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  obtain ⟨hX, hlt⟩ := (isWStrictPreinvexOn_iff w η X h).mp hh
  have hmem : w z₂ + (1 / 2 : ℝ) • η z₁ (w z₂) ∈ X :=
    (isWInvexAt_iff w η z₂ X).mp ((isWInvex_iff w η X).mp hX hz₂.1) hz₁.1
      (by norm_num) (by norm_num)
  have hstrict := hlt hz₁.1 hz₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hge : ν ≤ h (w z₂ + (1 / 2 : ℝ) • η z₁ (w z₂)) := hν.1 ⟨_, hmem, rfl⟩
  rw [hz₁.2, hz₂.2] at hstrict
  linarith

/-- If `h` is `w`-strictly preinvex on `X`, `ν` is a greatest lower bound of `h '' X`, and `ν` is
attained on `X`, then `{z ∈ X | h z = ν}` has a unique element. -/
theorem IsWStrictPreinvexOn.existsUnique_argminSet {h : E → ℝ} {ν : ℝ}
    (hh : IsWStrictPreinvexOn w η X h) (hν : IsGLB (h '' X) ν) (hatt : ∃ z ∈ X, h z = ν) :
    ∃! z, z ∈ {z ∈ X | h z = ν} := by
  obtain ⟨z, hz, heq⟩ := hatt
  exact ⟨z, ⟨hz, heq⟩, fun z' hz' ↦ hh.subsingleton_argminSet hν hz' ⟨hz, heq⟩⟩

/-- If `h` is `w`-strictly preinvex on a nonempty set `X` and `h '' X` is bounded below, then
the `sInf` minimizer set `{z ∈ X | h z = sInf (h '' X)}` has at most one element. -/
theorem IsWStrictPreinvexOn.subsingleton_argminSet_sInf {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h) (hX : X.Nonempty) (hbdd : BddBelow (h '' X)) :
    {z ∈ X | h z = sInf (h '' X)}.Subsingleton :=
  hh.subsingleton_argminSet (isGLB_csInf (hX.image h) hbdd)

/-! ### 4. Scaling, Sums, Positive Linear Combinations, and Composition -/

/-- Nonnegative scalar multiplication preserves `w`-preinvexity on `X`. -/
theorem IsWPreinvexOn.smul_nonneg {h : E → ℝ} {k : ℝ} (hh : IsWPreinvexOn w η X h)
    (hk : 0 ≤ k) : IsWPreinvexOn w η X (fun z ↦ k * h z) := by
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  refine (isWPreinvexOn_iff w η X (fun z ↦ k * h z)).mpr ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hle hz₁ hz₂ h0 h1) hk
  linarith

/-- Positive scalar multiplication preserves `w`-preinvexity on `X`. -/
theorem IsWPreinvexOn.smul_pos {h : E → ℝ} {k : ℝ} (hh : IsWPreinvexOn w η X h)
    (hk : 0 < k) : IsWPreinvexOn w η X (fun z ↦ k * h z) :=
  hh.smul_nonneg hk.le

/-- The pointwise sum of two `w`-preinvex functions on `X` is `w`-preinvex on `X`. -/
theorem IsWPreinvexOn.add {h₁ h₂ : E → ℝ} (hh₁ : IsWPreinvexOn w η X h₁)
    (hh₂ : IsWPreinvexOn w η X h₂) : IsWPreinvexOn w η X (h₁ + h₂) := by
  obtain ⟨hX, hle₁⟩ := (isWPreinvexOn_iff w η X h₁).mp hh₁
  obtain ⟨_, hle₂⟩ := (isWPreinvexOn_iff w η X h₂).mp hh₂
  refine (isWPreinvexOn_iff w η X (h₁ + h₂)).mpr ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
  have hsum := add_le_add (hle₁ hz₁ hz₂ h0 h1) (hle₂ hz₁ hz₂ h0 h1)
  change h₁ (w z₂ + δ • η z₁ (w z₂)) + h₂ (w z₂ + δ • η z₁ (w z₂)) ≤
    δ * (h₁ z₁ + h₂ z₁) + (1 - δ) * (h₁ z₂ + h₂ z₂)
  linarith

/-- Any nonnegative finite linear combination of `w`-preinvex functions on a `w`-invex set `X` is
`w`-preinvex on `X`. -/
theorem isWPreinvexOn_finset_sum {ι : Type*} {s : Finset ι} {h : ι → E → ℝ} {k : ι → ℝ}
    (hX : IsWInvex w η X) (hh : ∀ i ∈ s, IsWPreinvexOn w η X (h i)) (hk : ∀ i ∈ s, 0 ≤ k i) :
    IsWPreinvexOn w η X (fun z ↦ ∑ i ∈ s, k i * h i z) := by
  refine (isWPreinvexOn_iff w η X (fun z ↦ ∑ i ∈ s, k i * h i z)).mpr
    ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
  calc
    ∑ i ∈ s, k i * h i (w z₂ + δ • η z₁ (w z₂))
      ≤ ∑ i ∈ s, k i * (δ * h i z₁ + (1 - δ) * h i z₂) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (((isWPreinvexOn_iff w η X (h i)).mp (hh i hi)).2 hz₁ hz₂ h0 h1) (hk i hi)
    _ = δ * (∑ i ∈ s, k i * h i z₁) + (1 - δ) * (∑ i ∈ s, k i * h i z₂) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Any positive linear combination of a nonempty finite family (`m ≠ 0`) of `w`-preinvex
functions on `X` is `w`-preinvex on `X`. -/
theorem isWPreinvexOn_fin_sum {m : ℕ} [NeZero m] {h : Fin m → E → ℝ} {k : Fin m → ℝ}
    (hh : ∀ i, IsWPreinvexOn w η X (h i)) (hk : ∀ i, 0 < k i) :
    IsWPreinvexOn w η X (fun z ↦ ∑ i : Fin m, k i * h i z) :=
  isWPreinvexOn_finset_sum (hh 0).isWInvex (fun i _ ↦ hh i) (fun i _ ↦ (hk i).le)

/-- Composing a `w`-preinvex function `h` mapping `X` into `t` with a monotone convex function `φ`
on `t` yields a `w`-preinvex function on `X`. -/
theorem IsWPreinvexOn.comp_convexOn_monotoneOn {h : E → ℝ} {t : Set ℝ} {φ : ℝ → ℝ}
    (hh : IsWPreinvexOn w η X h) (hφ : ConvexOn ℝ t φ) (hφm : MonotoneOn φ t)
    (hht : MapsTo h X t) : IsWPreinvexOn w η X (φ ∘ h) := by
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  refine (isWPreinvexOn_iff w η X (φ ∘ h)).mpr ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
  have hzmem : w z₂ + δ • η z₁ (w z₂) ∈ X :=
    (isWInvexAt_iff w η z₂ X).mp ((isWInvex_iff w η X).mp hX hz₂) hz₁ h0 h1
  have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr h1
  have hcomb_mem : δ * h z₁ + (1 - δ) * h z₂ ∈ t := by
    simpa only [smul_eq_mul] using hφ.1 (hht hz₁) (hht hz₂) h0 h1m (add_sub_cancel δ 1)
  have hmono : φ (h (w z₂ + δ • η z₁ (w z₂))) ≤ φ (δ * h z₁ + (1 - δ) * h z₂) :=
    hφm (hht hzmem) hcomb_mem (hle hz₁ hz₂ h0 h1)
  have hconv : φ (δ * h z₁ + (1 - δ) * h z₂) ≤ δ * φ (h z₁) + (1 - δ) * φ (h z₂) := by
    simpa only [smul_eq_mul] using hφ.2 (hht hz₁) (hht hz₂) h0 h1m (add_sub_cancel δ 1)
  exact hmono.trans hconv

/-- Composing a `w`-preinvex function `h` on `X` with a globally monotone convex function `φ` yields
a `w`-preinvex function on `X`. -/
theorem IsWPreinvexOn.comp_convexOn_monotone {h : E → ℝ} {φ : ℝ → ℝ}
    (hh : IsWPreinvexOn w η X h) (hφ : ConvexOn ℝ Set.univ φ) (hφm : Monotone φ) :
    IsWPreinvexOn w η X (φ ∘ h) :=
  hh.comp_convexOn_monotoneOn hφ (hφm.monotoneOn Set.univ) (mapsTo_univ h X)

/-- Composing a `w`-prequasi-invex function `h` mapping `X` into `t` with a monotone function `φ` on
`t` yields a `w`-prequasi-invex function on `X`. -/
theorem IsWPrequasiInvexOn.comp_monotoneOn {h : E → ℝ} {t : Set ℝ} {φ : ℝ → ℝ}
    (hh : IsWPrequasiInvexOn w η X h) (hφ : MonotoneOn φ t) (hht : MapsTo h X t) :
    IsWPrequasiInvexOn w η X (φ ∘ h) := by
  obtain ⟨hX, hle⟩ := (isWPrequasiInvexOn_iff w η X h).mp hh
  refine (isWPrequasiInvexOn_iff w η X (φ ∘ h)).mpr ⟨hX, fun z₁ hz₁ z₂ hz₂ δ h0 h1 ↦ ?_⟩
  have hzmem : w z₂ + δ • η z₁ (w z₂) ∈ X :=
    (isWInvexAt_iff w η z₂ X).mp ((isWInvex_iff w η X).mp hX hz₂) hz₁ h0 h1
  have hmain := hle hz₁ hz₂ h0 h1
  rcases le_total (h z₁) (h z₂) with h₁₂ | h₂₁
  · rw [max_eq_right h₁₂] at hmain
    exact (hφ (hht hzmem) (hht hz₂) hmain).trans (le_max_right _ _)
  · rw [max_eq_left h₂₁] at hmain
    exact (hφ (hht hzmem) (hht hz₁) hmain).trans (le_max_left _ _)

/-- Composing a `w`-prequasi-invex function `h` on `X` with a globally monotone function `φ` yields
a `w`-prequasi-invex function on `X`. -/
theorem IsWPrequasiInvexOn.comp_monotone {h : E → ℝ} {φ : ℝ → ℝ}
    (hh : IsWPrequasiInvexOn w η X h) (hφ : Monotone φ) :
    IsWPrequasiInvexOn w η X (φ ∘ h) :=
  hh.comp_monotoneOn (hφ.monotoneOn Set.univ) (mapsTo_univ h X)

/-! ### 5. w-Pre-Pseudoinvexity and Literal Basepoint Counterexamples -/

/-- Every `w`-preinvex function on `X` with respect to `η` is `w`-pre-pseudoinvex on `X` (in the
repaired basepoint form evaluating `h` at `w z₂ + δ • η z₁ (w z₂)`). -/
theorem IsWPreinvexOn.isWPrePseudoinvexOn {h : E → ℝ} (hh : IsWPreinvexOn w η X h) :
    IsWPrePseudoinvexOn w η X h := by
  classical
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  let b : E → E → ℝ := fun z₁ z₂ ↦ if h z₁ < h z₂ then h z₂ - h z₁ else 1
  refine (isWPrePseudoinvexOn_iff w η X h).mpr ⟨hX, b, fun z₁ _ z₂ _ ↦ ?_, ?_⟩
  · dsimp only [b]
    split_ifs with hlt
    · exact sub_pos.mpr hlt
    · exact zero_lt_one
  · intro z₁ hz₁ z₂ hz₂ hlt δ h0 h1
    have hb : b z₁ z₂ = h z₂ - h z₁ := by simp only [b, hlt, ↓reduceIte]
    have hmain := hle hz₁ hz₂ h0.le h1.le
    have hpos : 0 < δ ^ 2 * (h z₂ - h z₁) := mul_pos (sq_pos_of_pos h0) (sub_pos.mpr hlt)
    rw [hb]
    linarith

end GeneralProperties

section LiteralErratumWitnesses

/-- Counterexample on `ℝ` showing that `w`-preinvexity does not imply the literal basepoint form
`IsWPrePseudoinvexLiteralOn` (even for `h z = z`, `w z = z - 7`, and `η z₁ z₂ = z₁ - z₂ - 6` on
`Set.univ`). -/
theorem exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ¬ IsWPrePseudoinvexLiteralOn w η Set.univ h := by
  let w : ℝ → ℝ := fun z ↦ z - 7
  let η : ℝ → ℝ → ℝ := fun z₁ z₂ ↦ z₁ - z₂ - 6
  let h : ℝ → ℝ := fun z ↦ z
  refine ⟨w, η, h, ?_, ?_⟩
  · refine (isWPreinvexOn_iff w η Set.univ h).mpr ⟨isWInvex_univ w η, fun z₁ _ z₂ _ δ _ h1 ↦ ?_⟩
    simp only [h, w, η, smul_eq_mul]
    linarith
  · intro hlit
    obtain ⟨_, b, hbpos, hb⟩ := (isWPrePseudoinvexLiteralOn_iff w η Set.univ h).mp hlit
    have hlt : h (0 : ℝ) < h (1 / 2 : ℝ) := by norm_num [h]
    have hstep := hb (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ)) hlt
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hb0 : 0 < b (0 : ℝ) (1 / 2 : ℝ) := hbpos 0 (mem_univ 0) (1 / 2) (mem_univ (1 / 2))
    simp only [h, w, η, smul_eq_mul] at hstep
    linarith

/-- Counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that `w`-preinvexity does
not imply the literal basepoint form `IsWPrePseudoinvexLiteralOn`. -/
theorem exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn_euclidean (n : ℕ) [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ¬ IsWPrePseudoinvexLiteralOn w η Set.univ h := by
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - (7 : ℝ) • e₀
  let η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z₁ z₂ ↦ z₁ - z₂ - (6 : ℝ) • e₀
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ z 0
  have he0 : e₀ 0 = 1 := rfl
  refine ⟨w, η, h, ?_, ?_⟩
  · refine (isWPreinvexOn_iff w η Set.univ h).mpr ⟨isWInvex_univ w η, fun z₁ _ z₂ _ δ _ h1 ↦ ?_⟩
    simp only [h, w, η, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0]
    linarith
  · intro hlit
    obtain ⟨_, b, hbpos, hb⟩ := (isWPrePseudoinvexLiteralOn_iff w η Set.univ h).mp hlit
    let z₁ : EuclideanSpace ℝ (Fin n) := 0
    let z₂ : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • e₀
    have hz1 : h z₁ = 0 := by simp only [h, z₁, PiLp.zero_apply]
    have hz2 : h z₂ = 1 / 2 := by simp only [h, z₂, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
    have hlt : h z₁ < h z₂ := by linarith
    have hstep := hb (mem_univ z₁) (mem_univ z₂) hlt
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hb0 : 0 < b z₁ z₂ := hbpos z₁ (mem_univ z₁) z₂ (mem_univ z₂)
    simp only [h, w, η, z₁, z₂, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, he0] at hstep
    linarith

end LiteralErratumWitnesses

end Papers.arxiv_2208_10080
