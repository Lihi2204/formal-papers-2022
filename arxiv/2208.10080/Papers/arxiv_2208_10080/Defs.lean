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

public import PaperLib.Analysis.Convex.Preinvex
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Generalized Preinvexity and w-Invexity Definitions

Core definitions, algebraic API, set constructions, and exact convexity and invexity bridges
for generalized preinvex and $w$-invex functions over general real modules `E` (`[AddCommMonoid E]`
`[Module ℝ E]`, specialized to `[AddCommGroup E]` for `(· - ·)` convexity bridges):

1. **Generalized preinvexity**: `Papers.arxiv_2208_10080.IsPrequasiInvexOn`,
   `Papers.arxiv_2208_10080.IsStrictPrequasiInvexOn`, and
   `Papers.arxiv_2208_10080.IsSemistrictPrequasiInvexOn`
   (building on `IsInvex` and `IsPreinvexOn` from `PaperLib.Analysis.Convex.Preinvex`).
2. **$w$-invex sets and functions**: `Papers.arxiv_2208_10080.IsWInvexAt`,
   `Papers.arxiv_2208_10080.IsWInvex`, `Papers.arxiv_2208_10080.IsWPreinvexOn`,
   `Papers.arxiv_2208_10080.IsWStrictPreinvexOn`, `Papers.arxiv_2208_10080.IsWPrequasiInvexOn`,
   `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn`,
   `Papers.arxiv_2208_10080.IsWSemistrictPrequasiInvexOn`,
   `Papers.arxiv_2208_10080.IsWPrePseudoinvexOn`, and
   `Papers.arxiv_2208_10080.IsWPrePseudoinvexLiteralOn`.
3. **Set constructions**: `Papers.arxiv_2208_10080.epigraphOn`, `Papers.arxiv_2208_10080.epiW`,
   `Papers.arxiv_2208_10080.epiEta`, `Papers.arxiv_2208_10080.sublevelSet`, and
   `Papers.arxiv_2208_10080.ineqFeasibleSet`.
4. **API and bridges**: definitional unfoldings, `@[simp, grind =]` characterizations,
   domain-extraction, congruence, subset monotonicity, intersection closure of `IsWInvex`, exact
   `w = id` equivalences with invexity and generalized preinvexity, and exact `w = id`,
   `η = (· - ·)` equivalences with Mathlib's `Convex`, `ConvexOn`, and `QuasiconvexOn`.

## Main declarations

* `Papers.arxiv_2208_10080.IsPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsStrictPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsSemistrictPrequasiInvexOn`.
* `Papers.arxiv_2208_10080.IsWInvexAt`, `Papers.arxiv_2208_10080.IsWInvex`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn`, `Papers.arxiv_2208_10080.IsWStrictPreinvexOn`,
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsWSemistrictPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsWPrePseudoinvexOn`,
  `Papers.arxiv_2208_10080.IsWPrePseudoinvexLiteralOn`.
* `Papers.arxiv_2208_10080.epigraphOn`, `Papers.arxiv_2208_10080.epiW`,
  `Papers.arxiv_2208_10080.epiEta`, `Papers.arxiv_2208_10080.sublevelSet`,
  `Papers.arxiv_2208_10080.ineqFeasibleSet`, `Papers.arxiv_2208_10080.epiW_add_smul_epiEta`.
* `Papers.arxiv_2208_10080.isWInvex_id_iff_isInvex`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_id_iff_isPreinvexOn`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_id_iff_isPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.isWStrictPrequasiInvexOn_id_iff`,
  `Papers.arxiv_2208_10080.isWSemistrictPrequasiInvexOn_id_iff`,
  `Papers.arxiv_2208_10080.isWInvex_id_of_isInvex`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_id_of_isPreinvexOn`.
* `Papers.arxiv_2208_10080.isPrequasiInvexOn_sub_iff_quasiconvexOn`,
  `Papers.arxiv_2208_10080.isWInvex_id_sub_iff_convex`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_id_sub_iff_convexOn`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_id_sub_iff_quasiconvexOn`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.10080`):

* Section 2, Definitions 2.1–2.2: reused from `PaperLib.Analysis.Convex.Preinvex` (`IsInvex`,
  `IsPreinvexOn`).
* Section 2, Definition 2.3: `Papers.arxiv_2208_10080.IsPrequasiInvexOn`.
* Section 2, Definition 2.4: `Papers.arxiv_2208_10080.IsStrictPrequasiInvexOn`.
* Section 2, Definition 2.5: `Papers.arxiv_2208_10080.IsSemistrictPrequasiInvexOn`.
* Section 3, Definition 3.1: `Papers.arxiv_2208_10080.IsWInvexAt`,
  `Papers.arxiv_2208_10080.IsWInvex`.
* Section 3, Remark 3.1: `Papers.arxiv_2208_10080.isWInvex_id_of_isInvex`,
  `Papers.arxiv_2208_10080.isWInvex_id_iff_isInvex`.
* Section 3, Definition 3.3(i)–(v): `Papers.arxiv_2208_10080.IsWPreinvexOn`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn`, `Papers.arxiv_2208_10080.IsWPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn`,
  `Papers.arxiv_2208_10080.IsWSemistrictPrequasiInvexOn`.
* Section 3, Definition 3.19: `Papers.arxiv_2208_10080.IsWPrePseudoinvexOn` (repaired basepoint
  form matching the proofs of Theorems 3.20 and 3.21) and
  `Papers.arxiv_2208_10080.IsWPrePseudoinvexLiteralOn` (literal basepoint form as written in
  Definition 3.19).
* Section 3, Theorems 3.9–3.12 (supporting set constructions):
  `Papers.arxiv_2208_10080.epigraphOn`, `Papers.arxiv_2208_10080.epiW`,
  `Papers.arxiv_2208_10080.epiEta`, `Papers.arxiv_2208_10080.sublevelSet`.
* Section 4, Problem (4.1) (supporting feasible-set construction):
  `Papers.arxiv_2208_10080.ineqFeasibleSet`.

## Formalization Notes

* In Section 3, Definition 3.19 states the $w$-pre-pseudoinvex inequality at
  `z₂ + δ • η z₁ (w z₂)` instead of `w z₂ + δ • η z₁ (w z₂)` (and similarly in the first
  displayed inequality of the proof of Theorem 3.21), whereas the proofs of Theorems 3.20 and 3.21
  evaluate `h` at `w z₂ + δ • η z₁ (w z₂)` (which lies in `X` by `w`-invexity of `X`). Both the
  repaired predicate (`Papers.arxiv_2208_10080.IsWPrePseudoinvexOn`) and the literal predicate
  (`Papers.arxiv_2208_10080.IsWPrePseudoinvexLiteralOn`) are defined here.
* In Section 3, Theorem 3.9 omits the domain constraint `z ∈ X` when displaying `epi(h)`, which
  `Papers.arxiv_2208_10080.epigraphOn` makes explicit; similarly, Definitions 2.3–2.5, 3.1, 3.3,
  and 3.19 state `X ≠ ∅` as ambient context, while the predicates follow Mathlib's `Convex` /
  `QuasiconvexOn` / `IsInvex` convention and Theorems supply `[Nonempty]` or `X.Nonempty` where
  required.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2208_10080

/-! ### 1. Epigraph, Sublevel, and Inequality-Feasible Set Constructions -/

section SetConstructions

variable {E : Type*}

/-- The restricted epigraph `{(z, α) | z ∈ X ∧ h z ≤ α}` of `h : E → ℝ` on `X : Set E`. -/
def epigraphOn (X : Set E) (h : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ X ∧ h p.1 ≤ p.2}

/-- Definitional unfolding of `epigraphOn`. -/
theorem epigraphOn_def (X : Set E) (h : E → ℝ) :
    epigraphOn X h = {p | p.1 ∈ X ∧ h p.1 ≤ p.2} :=
  rfl

/-- Membership characterization for `epigraphOn`. -/
@[simp, grind =]
theorem mem_epigraphOn_iff {X : Set E} {h : E → ℝ} {p : E × ℝ} :
    p ∈ epigraphOn X h ↔ p.1 ∈ X ∧ h p.1 ≤ p.2 :=
  Iff.rfl

/-- The lifted map `p ↦ (w p.1, p.2)` on `E × ℝ` induced by `w : E → E`. -/
def epiW (w : E → E) : E × ℝ → E × ℝ :=
  fun p ↦ (w p.1, p.2)

/-- Definitional unfolding of `epiW`. -/
theorem epiW_def (w : E → E) : epiW w = fun p ↦ (w p.1, p.2) :=
  rfl

/-- Evaluation formula for `epiW`. -/
@[simp, grind =]
theorem epiW_apply (w : E → E) (p : E × ℝ) : epiW w p = (w p.1, p.2) :=
  rfl

/-- Lifting the identity map on `E` yields the identity map on `E × ℝ`. -/
theorem epiW_id : epiW (id : E → E) = id := by
  ext p <;> rfl

/-- The lifted bifunction `(p, q) ↦ (η p.1 q.1, p.2 - q.2)` on `E × ℝ` induced by
`η : E → E → E`. -/
def epiEta (η : E → E → E) : (E × ℝ) → (E × ℝ) → E × ℝ :=
  fun p q ↦ (η p.1 q.1, p.2 - q.2)

/-- Definitional unfolding of `epiEta`. -/
theorem epiEta_def (η : E → E → E) :
    epiEta η = fun p q ↦ (η p.1 q.1, p.2 - q.2) :=
  rfl

/-- Evaluation formula for `epiEta`. -/
@[simp, grind =]
theorem epiEta_apply (η : E → E → E) (p q : E × ℝ) :
    epiEta η p q = (η p.1 q.1, p.2 - q.2) :=
  rfl

/-- The `α`-sublevel set `{z ∈ X | h z ≤ α}` of `h : E → ℝ` on `X : Set E`. -/
def sublevelSet (X : Set E) (h : E → ℝ) (α : ℝ) : Set E :=
  {z ∈ X | h z ≤ α}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def (X : Set E) (h : E → ℝ) (α : ℝ) :
    sublevelSet X h α = {z ∈ X | h z ≤ α} :=
  rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {X : Set E} {h : E → ℝ} {α : ℝ} {z : E} :
    z ∈ sublevelSet X h α ↔ z ∈ X ∧ h z ≤ α :=
  Iff.rfl

/-- The inequality-constrained feasible set `{z | ∀ i, g i z ≤ 0}` for `g : ι → E → ℝ`. -/
def ineqFeasibleSet {ι : Type*} (g : ι → E → ℝ) : Set E :=
  {z | ∀ i, g i z ≤ 0}

/-- Definitional unfolding of `ineqFeasibleSet`. -/
theorem ineqFeasibleSet_def {ι : Type*} (g : ι → E → ℝ) :
    ineqFeasibleSet g = {z | ∀ i, g i z ≤ 0} :=
  rfl

/-- Membership characterization for `ineqFeasibleSet`. -/
@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {ι : Type*} {g : ι → E → ℝ} {z : E} :
    z ∈ ineqFeasibleSet g ↔ ∀ i, g i z ≤ 0 :=
  Iff.rfl

end SetConstructions

/-! ### 2. Generalized Preinvexity -/

section GeneralizedPreinvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `h : E → ℝ` is prequasi-invex on `X` with respect to `η` if `X` is `η`-invex and
`h (z₂ + δ • η z₁ z₂) ≤ max (h z₁) (h z₂)` for all `z₁, z₂ ∈ X` and `δ ∈ [0, 1]`. -/
def IsPrequasiInvexOn (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsInvex ℝ η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
      h (z₂ + δ • η z₁ z₂) ≤ max (h z₁) (h z₂)

/-- Definitional unfolding of `IsPrequasiInvexOn`. -/
theorem isPrequasiInvexOn_def (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsPrequasiInvexOn η X h =
      (IsInvex ℝ η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
          h (z₂ + δ • η z₁ z₂) ≤ max (h z₁) (h z₂)) :=
  rfl

/-- Logical characterization of `IsPrequasiInvexOn`. -/
@[simp, grind =]
theorem isPrequasiInvexOn_iff (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsPrequasiInvexOn η X h ↔
      IsInvex ℝ η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
          h (z₂ + δ • η z₁ z₂) ≤ max (h z₁) (h z₂) :=
  Iff.rfl

/-- Every prequasi-invex function on `X` has an invex domain `X`. -/
theorem IsPrequasiInvexOn.isInvex {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsPrequasiInvexOn η X h) : IsInvex ℝ η X :=
  hh.1

/-- Congruence of prequasi-invexity for functions agreeing on `X`. -/
theorem IsPrequasiInvexOn.congr {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsPrequasiInvexOn η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsPrequasiInvexOn η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0 h1
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ h0 h1⟩

/-- Restricting a prequasi-invex function to an invex subset preserves prequasi-invexity. -/
theorem IsPrequasiInvexOn.mono_set {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsPrequasiInvexOn η X h) (hYX : Y ⊆ X) (hY : IsInvex ℝ η Y) :
    IsPrequasiInvexOn η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) h0 h1⟩

/-- A function `h : E → ℝ` is strictly prequasi-invex on `X` with respect to `η` if `X` is
`η`-invex and `h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂)` for all distinct `z₁, z₂ ∈ X` and
`δ ∈ (0, 1)`. -/
def IsStrictPrequasiInvexOn (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsInvex ℝ η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂)

/-- Definitional unfolding of `IsStrictPrequasiInvexOn`. -/
theorem isStrictPrequasiInvexOn_def (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsStrictPrequasiInvexOn η X h =
      (IsInvex ℝ η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂)) :=
  rfl

/-- Logical characterization of `IsStrictPrequasiInvexOn`. -/
@[simp, grind =]
theorem isStrictPrequasiInvexOn_iff (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsStrictPrequasiInvexOn η X h ↔
      IsInvex ℝ η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂) :=
  Iff.rfl

/-- Every strictly prequasi-invex function on `X` has an invex domain `X`. -/
theorem IsStrictPrequasiInvexOn.isInvex {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsStrictPrequasiInvexOn η X h) : IsInvex ℝ η X :=
  hh.1

/-- Congruence of strict prequasi-invexity for functions agreeing on `X`. -/
theorem IsStrictPrequasiInvexOn.congr {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsStrictPrequasiInvexOn η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsStrictPrequasiInvexOn η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0.le h1.le
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ hne h0 h1⟩

/-- Restricting a strictly prequasi-invex function to an invex subset preserves strict
prequasi-invexity. -/
theorem IsStrictPrequasiInvexOn.mono_set {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsStrictPrequasiInvexOn η X h) (hYX : Y ⊆ X) (hY : IsInvex ℝ η Y) :
    IsStrictPrequasiInvexOn η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) hne h0 h1⟩

/-- A function `h : E → ℝ` is semistrictly prequasi-invex on `X` with respect to `η` if `X` is
`η`-invex and `h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂)` whenever `z₁, z₂ ∈ X`, `h z₁ ≠ h z₂`,
and `δ ∈ (0, 1)`. -/
def IsSemistrictPrequasiInvexOn (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsInvex ℝ η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ ≠ h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂)

/-- Definitional unfolding of `IsSemistrictPrequasiInvexOn`. -/
theorem isSemistrictPrequasiInvexOn_def (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsSemistrictPrequasiInvexOn η X h =
      (IsInvex ℝ η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ ≠ h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂)) :=
  rfl

/-- Logical characterization of `IsSemistrictPrequasiInvexOn`. -/
@[simp, grind =]
theorem isSemistrictPrequasiInvexOn_iff (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsSemistrictPrequasiInvexOn η X h ↔
      IsInvex ℝ η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ ≠ h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (z₂ + δ • η z₁ z₂) < max (h z₁) (h z₂) :=
  Iff.rfl

/-- Every semistrictly prequasi-invex function on `X` has an invex domain `X`. -/
theorem IsSemistrictPrequasiInvexOn.isInvex {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsSemistrictPrequasiInvexOn η X h) : IsInvex ℝ η X :=
  hh.1

/-- Congruence of semistrict prequasi-invexity for functions agreeing on `X`. -/
theorem IsSemistrictPrequasiInvexOn.congr {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsSemistrictPrequasiInvexOn η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsSemistrictPrequasiInvexOn η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0.le h1.le
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ (by rwa [h₁₂ hz₁, h₁₂ hz₂]) h0 h1⟩

/-- Restricting a semistrictly prequasi-invex function to an invex subset preserves semistrict
prequasi-invexity. -/
theorem IsSemistrictPrequasiInvexOn.mono_set {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsSemistrictPrequasiInvexOn η X h) (hYX : Y ⊆ X) (hY : IsInvex ℝ η Y) :
    IsSemistrictPrequasiInvexOn η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) hne h0 h1⟩

end GeneralizedPreinvexity

/-! ### 3. w-Invex Sets -/

section WInvexSets

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A set `X : Set E` is `(w, η)`-invex at `z₂` if `w z₂ + δ • η z₁ (w z₂) ∈ X` for every
`z₁ ∈ X` and `δ ∈ [0, 1]`. -/
def IsWInvexAt (w : E → E) (η : E → E → E) (z₂ : E) (X : Set E) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 → w z₂ + δ • η z₁ (w z₂) ∈ X

/-- Definitional unfolding of `IsWInvexAt`. -/
theorem isWInvexAt_def (w : E → E) (η : E → E → E) (z₂ : E) (X : Set E) :
    IsWInvexAt w η z₂ X =
      (∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 → w z₂ + δ • η z₁ (w z₂) ∈ X) :=
  rfl

/-- Logical characterization of `IsWInvexAt`. -/
@[simp, grind =]
theorem isWInvexAt_iff (w : E → E) (η : E → E → E) (z₂ : E) (X : Set E) :
    IsWInvexAt w η z₂ X ↔
      ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 → w z₂ + δ • η z₁ (w z₂) ∈ X :=
  Iff.rfl

/-- A set `X : Set E` is `w`-invex with respect to `w` and `η` if it is `(w, η)`-invex at every
`z₂ ∈ X`. -/
def IsWInvex (w : E → E) (η : E → E → E) (X : Set E) : Prop :=
  ∀ ⦃z₂⦄, z₂ ∈ X → IsWInvexAt w η z₂ X

/-- Definitional unfolding of `IsWInvex`. -/
theorem isWInvex_def (w : E → E) (η : E → E → E) (X : Set E) :
    IsWInvex w η X = (∀ ⦃z₂⦄, z₂ ∈ X → IsWInvexAt w η z₂ X) :=
  rfl

/-- Logical characterization of `IsWInvex`. -/
@[simp, grind =]
theorem isWInvex_iff (w : E → E) (η : E → E → E) (X : Set E) :
    IsWInvex w η X ↔ ∀ ⦃z₂⦄, z₂ ∈ X → IsWInvexAt w η z₂ X :=
  Iff.rfl

/-- Extract `(w, η)`-invexity at a point `z₂ ∈ X` from `IsWInvex w η X`. -/
theorem IsWInvex.isWInvexAt {w : E → E} {η : E → E → E} {X : Set E} {z₂ : E}
    (hX : IsWInvex w η X) (hz₂ : z₂ ∈ X) : IsWInvexAt w η z₂ X :=
  hX hz₂

/-- The empty set is `w`-invex for any `w` and `η`. -/
theorem isWInvex_empty (w : E → E) (η : E → E → E) : IsWInvex w η (∅ : Set E) :=
  fun _ hz₂ ↦ hz₂.elim

/-- The universal set is `w`-invex for any `w` and `η`. -/
theorem isWInvex_univ (w : E → E) (η : E → E → E) : IsWInvex w η (Set.univ : Set E) :=
  fun _ _ _ _ _ _ _ ↦ trivial

/-- The intersection of two `w`-invex sets is `w`-invex. -/
theorem isWInvex_inter {w : E → E} {η : E → E → E} {X Y : Set E}
    (hX : IsWInvex w η X) (hY : IsWInvex w η Y) : IsWInvex w η (X ∩ Y) :=
  fun _ hz₂ _ hz₁ _ h0 h1 ↦ ⟨hX hz₂.1 hz₁.1 h0 h1, hY hz₂.2 hz₁.2 h0 h1⟩

/-- Any arbitrary intersection of `w`-invex sets is `w`-invex. -/
theorem isWInvex_sInter {w : E → E} {η : E → E → E} {S : Set (Set E)}
    (hS : ∀ X ∈ S, IsWInvex w η X) : IsWInvex w η (⋂₀ S) :=
  fun _ hz₂ _ hz₁ _ h0 h1 X hX ↦ hS X hX (hz₂ X hX) (hz₁ X hX) h0 h1

/-- Any indexed intersection of `w`-invex sets is `w`-invex. -/
theorem isWInvex_iInter {ι : Sort*} {w : E → E} {η : E → E → E} {X : ι → Set E}
    (hX : ∀ i, IsWInvex w η (X i)) : IsWInvex w η (⋂ i, X i) :=
  sInter_range X ▸ isWInvex_sInter (forall_mem_range.mpr hX)

/-- Coordinate expansion of `epiW w q + δ • epiEta η p (epiW w q)` in `E × ℝ`. -/
theorem epiW_add_smul_epiEta (w : E → E) (η : E → E → E) (p q : E × ℝ) (δ : ℝ) :
    epiW w q + δ • epiEta η p (epiW w q) =
      (w q.1 + δ • η p.1 (w q.1), δ * p.2 + (1 - δ) * q.2) := by
  apply Prod.ext
  · simp
  · simp
    ring

end WInvexSets

/-! ### 4. w-Preinvex and Related Function Classes -/

section WPreinvexFunctions

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `h : E → ℝ` is `w`-preinvex on `X` with respect to `η` if `X` is `w`-invex and
`h (w z₂ + δ • η z₁ (w z₂)) ≤ δ * h z₁ + (1 - δ) * h z₂` for all `z₁, z₂ ∈ X` and `δ ∈ [0, 1]`. -/
def IsWPreinvexOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsWInvex w η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
      h (w z₂ + δ • η z₁ (w z₂)) ≤ δ * h z₁ + (1 - δ) * h z₂

/-- Definitional unfolding of `IsWPreinvexOn`. -/
theorem isWPreinvexOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPreinvexOn w η X h =
      (IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
          h (w z₂ + δ • η z₁ (w z₂)) ≤ δ * h z₁ + (1 - δ) * h z₂) :=
  rfl

/-- Logical characterization of `IsWPreinvexOn`. -/
@[simp, grind =]
theorem isWPreinvexOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPreinvexOn w η X h ↔
      IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
          h (w z₂ + δ • η z₁ (w z₂)) ≤ δ * h z₁ + (1 - δ) * h z₂ :=
  Iff.rfl

/-- Every `w`-preinvex function on `X` has a `w`-invex domain `X`. -/
theorem IsWPreinvexOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWPreinvexOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Congruence of `w`-preinvexity for functions agreeing on `X`. -/
theorem IsWPreinvexOn.congr {w : E → E} {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsWPreinvexOn w η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsWPreinvexOn w η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0 h1
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ h0 h1⟩

/-- Restricting a `w`-preinvex function to a `w`-invex subset preserves `w`-preinvexity. -/
theorem IsWPreinvexOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsWPreinvexOn w η X h) (hYX : Y ⊆ X) (hY : IsWInvex w η Y) :
    IsWPreinvexOn w η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) h0 h1⟩

/-- A function `h : E → ℝ` is `w`-strictly preinvex on `X` with respect to `η` if `X` is `w`-invex
and `h (w z₂ + δ • η z₁ (w z₂)) < δ * h z₁ + (1 - δ) * h z₂` for all distinct `z₁, z₂ ∈ X` and
`δ ∈ (0, 1)`. -/
def IsWStrictPreinvexOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsWInvex w η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      h (w z₂ + δ • η z₁ (w z₂)) < δ * h z₁ + (1 - δ) * h z₂

/-- Definitional unfolding of `IsWStrictPreinvexOn`. -/
theorem isWStrictPreinvexOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWStrictPreinvexOn w η X h =
      (IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (w z₂ + δ • η z₁ (w z₂)) < δ * h z₁ + (1 - δ) * h z₂) :=
  rfl

/-- Logical characterization of `IsWStrictPreinvexOn`. -/
@[simp, grind =]
theorem isWStrictPreinvexOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWStrictPreinvexOn w η X h ↔
      IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (w z₂ + δ • η z₁ (w z₂)) < δ * h z₁ + (1 - δ) * h z₂ :=
  Iff.rfl

/-- Every `w`-strictly preinvex function on `X` has a `w`-invex domain `X`. -/
theorem IsWStrictPreinvexOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Congruence of `w`-strict preinvexity for functions agreeing on `X`. -/
theorem IsWStrictPreinvexOn.congr {w : E → E} {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsWStrictPreinvexOn w η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0.le h1.le
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ hne h0 h1⟩

/-- Restricting a `w`-strictly preinvex function to a `w`-invex subset preserves `w`-strict
preinvexity. -/
theorem IsWStrictPreinvexOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h) (hYX : Y ⊆ X) (hY : IsWInvex w η Y) :
    IsWStrictPreinvexOn w η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) hne h0 h1⟩

/-- A function `h : E → ℝ` is `w`-prequasi-invex on `X` with respect to `η` if `X` is `w`-invex
and `h (w z₂ + δ • η z₁ (w z₂)) ≤ max (h z₁) (h z₂)` for all `z₁, z₂ ∈ X` and `δ ∈ [0, 1]`. -/
def IsWPrequasiInvexOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsWInvex w η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
      h (w z₂ + δ • η z₁ (w z₂)) ≤ max (h z₁) (h z₂)

/-- Definitional unfolding of `IsWPrequasiInvexOn`. -/
theorem isWPrequasiInvexOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPrequasiInvexOn w η X h =
      (IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
          h (w z₂ + δ • η z₁ (w z₂)) ≤ max (h z₁) (h z₂)) :=
  rfl

/-- Logical characterization of `IsWPrequasiInvexOn`. -/
@[simp, grind =]
theorem isWPrequasiInvexOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPrequasiInvexOn w η X h ↔
      IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
          h (w z₂ + δ • η z₁ (w z₂)) ≤ max (h z₁) (h z₂) :=
  Iff.rfl

/-- Every `w`-prequasi-invex function on `X` has a `w`-invex domain `X`. -/
theorem IsWPrequasiInvexOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWPrequasiInvexOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Congruence of `w`-prequasi-invexity for functions agreeing on `X`. -/
theorem IsWPrequasiInvexOn.congr {w : E → E} {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsWPrequasiInvexOn w η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsWPrequasiInvexOn w η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0 h1
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ h0 h1⟩

/-- Restricting a `w`-prequasi-invex function to a `w`-invex subset preserves `w`-prequasi-invexity.
-/
theorem IsWPrequasiInvexOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsWPrequasiInvexOn w η X h) (hYX : Y ⊆ X) (hY : IsWInvex w η Y) :
    IsWPrequasiInvexOn w η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) h0 h1⟩

/-- A function `h : E → ℝ` is `w`-strictly prequasi-invex on `X` with respect to `η` if `X` is
`w`-invex and `h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂)` for all distinct `z₁, z₂ ∈ X` and
`δ ∈ (0, 1)`. -/
def IsWStrictPrequasiInvexOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsWInvex w η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂)

/-- Definitional unfolding of `IsWStrictPrequasiInvexOn`. -/
theorem isWStrictPrequasiInvexOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWStrictPrequasiInvexOn w η X h =
      (IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂)) :=
  rfl

/-- Logical characterization of `IsWStrictPrequasiInvexOn`. -/
@[simp, grind =]
theorem isWStrictPrequasiInvexOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWStrictPrequasiInvexOn w η X h ↔
      IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂) :=
  Iff.rfl

/-- Every `w`-strictly prequasi-invex function on `X` has a `w`-invex domain `X`. -/
theorem IsWStrictPrequasiInvexOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWStrictPrequasiInvexOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Congruence of `w`-strict prequasi-invexity for functions agreeing on `X`. -/
theorem IsWStrictPrequasiInvexOn.congr {w : E → E} {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsWStrictPrequasiInvexOn w η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsWStrictPrequasiInvexOn w η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0.le h1.le
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ hne h0 h1⟩

/-- Restricting a `w`-strictly prequasi-invex function to a `w`-invex subset preserves `w`-strict
prequasi-invexity. -/
theorem IsWStrictPrequasiInvexOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsWStrictPrequasiInvexOn w η X h) (hYX : Y ⊆ X) (hY : IsWInvex w η Y) :
    IsWStrictPrequasiInvexOn w η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) hne h0 h1⟩

/-- A function `h : E → ℝ` is `w`-semistrictly prequasi-invex on `X` with respect to `η` if `X` is
`w`-invex and `h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂)` whenever `z₁, z₂ ∈ X`,
`h z₁ ≠ h z₂`, and `δ ∈ (0, 1)`. -/
def IsWSemistrictPrequasiInvexOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    Prop :=
  IsWInvex w η X ∧
    ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ ≠ h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂)

/-- Definitional unfolding of `IsWSemistrictPrequasiInvexOn`. -/
theorem isWSemistrictPrequasiInvexOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWSemistrictPrequasiInvexOn w η X h =
      (IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ ≠ h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂)) :=
  rfl

/-- Logical characterization of `IsWSemistrictPrequasiInvexOn`. -/
@[simp, grind =]
theorem isWSemistrictPrequasiInvexOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWSemistrictPrequasiInvexOn w η X h ↔
      IsWInvex w η X ∧
        ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ ≠ h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
          h (w z₂ + δ • η z₁ (w z₂)) < max (h z₁) (h z₂) :=
  Iff.rfl

/-- Every `w`-semistrictly prequasi-invex function on `X` has a `w`-invex domain `X`. -/
theorem IsWSemistrictPrequasiInvexOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E}
    {h : E → ℝ} (hh : IsWSemistrictPrequasiInvexOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Congruence of `w`-semistrict prequasi-invexity for functions agreeing on `X`. -/
theorem IsWSemistrictPrequasiInvexOn.congr {w : E → E} {η : E → E → E} {X : Set E}
    {h₁ h₂ : E → ℝ} (hh : IsWSemistrictPrequasiInvexOn w η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsWSemistrictPrequasiInvexOn w η X h₂ :=
  ⟨hh.1, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ by
    have hmem := hh.1 hz₂ hz₁ h0.le h1.le
    rw [← h₁₂ hmem, ← h₁₂ hz₁, ← h₁₂ hz₂]
    exact hh.2 hz₁ hz₂ (by rwa [h₁₂ hz₁, h₁₂ hz₂]) h0 h1⟩

/-- Restricting a `w`-semistrictly prequasi-invex function to a `w`-invex subset preserves
`w`-semistrict prequasi-invexity. -/
theorem IsWSemistrictPrequasiInvexOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E}
    {h : E → ℝ} (hh : IsWSemistrictPrequasiInvexOn w η X h) (hYX : Y ⊆ X)
    (hY : IsWInvex w η Y) : IsWSemistrictPrequasiInvexOn w η Y h :=
  ⟨hY, fun _ hz₁ _ hz₂ hne _ h0 h1 ↦ hh.2 (hYX hz₁) (hYX hz₂) hne h0 h1⟩

/-- A function `h : E → ℝ` is `w`-pre-pseudoinvex on `X` with respect to `η` if `X` is `w`-invex
and there exists `b : E → E → ℝ`, strictly positive on `X × X`, such that `h z₁ < h z₂` implies
`h (w z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂` for all `z₁, z₂ ∈ X` and
`δ ∈ (0, 1)`. -/
def IsWPrePseudoinvexOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsWInvex w η X ∧
    ∃ b : E → E → ℝ, (∀ z₁ ∈ X, ∀ z₂ ∈ X, 0 < b z₁ z₂) ∧
      ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ < h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
        h (w z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂

/-- Definitional unfolding of `IsWPrePseudoinvexOn`. -/
theorem isWPrePseudoinvexOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPrePseudoinvexOn w η X h =
      (IsWInvex w η X ∧
        ∃ b : E → E → ℝ, (∀ z₁ ∈ X, ∀ z₂ ∈ X, 0 < b z₁ z₂) ∧
          ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ < h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
            h (w z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂) :=
  rfl

/-- Logical characterization of `IsWPrePseudoinvexOn`. -/
@[simp, grind =]
theorem isWPrePseudoinvexOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPrePseudoinvexOn w η X h ↔
      IsWInvex w η X ∧
        ∃ b : E → E → ℝ, (∀ z₁ ∈ X, ∀ z₂ ∈ X, 0 < b z₁ z₂) ∧
          ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ < h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
            h (w z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂ :=
  Iff.rfl

/-- Every `w`-pre-pseudoinvex function on `X` has a `w`-invex domain `X`. -/
theorem IsWPrePseudoinvexOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWPrePseudoinvexOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Congruence of `w`-pre-pseudoinvexity for functions agreeing on `X`. -/
theorem IsWPrePseudoinvexOn.congr {w : E → E} {η : E → E → E} {X : Set E} {h₁ h₂ : E → ℝ}
    (hh : IsWPrePseudoinvexOn w η X h₁) (h₁₂ : EqOn h₁ h₂ X) :
    IsWPrePseudoinvexOn w η X h₂ := by
  obtain ⟨hX, b, hbpos, hb⟩ := hh
  refine ⟨hX, b, hbpos, fun _ hz₁ _ hz₂ hlt _ h0 h1 ↦ ?_⟩
  have hmem := hX hz₂ hz₁ h0.le h1.le
  rw [← h₁₂ hmem, ← h₁₂ hz₂]
  exact hb hz₁ hz₂ (by rwa [h₁₂ hz₁, h₁₂ hz₂]) h0 h1

/-- Restricting a `w`-pre-pseudoinvex function to a `w`-invex subset preserves
`w`-pre-pseudoinvexity. -/
theorem IsWPrePseudoinvexOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E} {h : E → ℝ}
    (hh : IsWPrePseudoinvexOn w η X h) (hYX : Y ⊆ X) (hY : IsWInvex w η Y) :
    IsWPrePseudoinvexOn w η Y h := by
  obtain ⟨_, b, hbpos, hb⟩ := hh
  exact ⟨hY, b, fun z₁ hz₁ z₂ hz₂ ↦ hbpos z₁ (hYX hz₁) z₂ (hYX hz₂),
    fun _ hz₁ _ hz₂ hlt _ h0 h1 ↦ hb (hYX hz₁) (hYX hz₂) hlt h0 h1⟩

/-- The literal variant of `w`-pre-pseudoinvexity on `X` evaluating `h` at `z₂ + δ • η z₁ (w z₂)`
rather than `w z₂ + δ • η z₁ (w z₂)`, with `IsWInvex w η X` still assumed on `X`. -/
def IsWPrePseudoinvexLiteralOn (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) : Prop :=
  IsWInvex w η X ∧
    ∃ b : E → E → ℝ, (∀ z₁ ∈ X, ∀ z₂ ∈ X, 0 < b z₁ z₂) ∧
      ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ < h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
        h (z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂

/-- Definitional unfolding of `IsWPrePseudoinvexLiteralOn`. -/
theorem isWPrePseudoinvexLiteralOn_def (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPrePseudoinvexLiteralOn w η X h =
      (IsWInvex w η X ∧
        ∃ b : E → E → ℝ, (∀ z₁ ∈ X, ∀ z₂ ∈ X, 0 < b z₁ z₂) ∧
          ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ < h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
            h (z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂) :=
  rfl

/-- Logical characterization of `IsWPrePseudoinvexLiteralOn`. -/
@[simp, grind =]
theorem isWPrePseudoinvexLiteralOn_iff (w : E → E) (η : E → E → E) (X : Set E) (h : E → ℝ) :
    IsWPrePseudoinvexLiteralOn w η X h ↔
      IsWInvex w η X ∧
        ∃ b : E → E → ℝ, (∀ z₁ ∈ X, ∀ z₂ ∈ X, 0 < b z₁ z₂) ∧
          ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → h z₁ < h z₂ → ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
            h (z₂ + δ • η z₁ (w z₂)) ≤ h z₂ + δ * (δ - 1) * b z₁ z₂ :=
  Iff.rfl

/-- Every function satisfying `IsWPrePseudoinvexLiteralOn` on `X` has a `w`-invex domain `X`. -/
theorem IsWPrePseudoinvexLiteralOn.isWInvex {w : E → E} {η : E → E → E} {X : Set E}
    {h : E → ℝ} (hh : IsWPrePseudoinvexLiteralOn w η X h) : IsWInvex w η X :=
  hh.1

/-- Restricting a function satisfying `IsWPrePseudoinvexLiteralOn` to a `w`-invex subset preserves
the property. -/
theorem IsWPrePseudoinvexLiteralOn.mono_set {w : E → E} {η : E → E → E} {X Y : Set E}
    {h : E → ℝ} (hh : IsWPrePseudoinvexLiteralOn w η X h) (hYX : Y ⊆ X)
    (hY : IsWInvex w η Y) : IsWPrePseudoinvexLiteralOn w η Y h := by
  obtain ⟨_, b, hbpos, hb⟩ := hh
  exact ⟨hY, b, fun z₁ hz₁ z₂ hz₂ ↦ hbpos z₁ (hYX hz₁) z₂ (hYX hz₂),
    fun _ hz₁ _ hz₂ hlt _ h0 h1 ↦ hb (hYX hz₁) (hYX hz₂) hlt h0 h1⟩

end WPreinvexFunctions

/-! ### 5. Exact w = id Bridges -/

section IdBridges

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Pointwise `(id, η)`-invexity at `z₂` coincides with `η`-invexity at `z₂`. -/
theorem isWInvexAt_id_iff_isInvexAt {η : E → E → E} {z₂ : E} {X : Set E} :
    IsWInvexAt id η z₂ X ↔ IsInvexAt ℝ η z₂ X := by
  rw [isWInvexAt_iff, isInvexAt_iff]
  rfl

/-- `id`-invexity of `X` with respect to `η` coincides with `η`-invexity of `X`. -/
theorem isWInvex_id_iff_isInvex {η : E → E → E} {X : Set E} :
    IsWInvex id η X ↔ IsInvex ℝ η X := by
  simp only [isWInvex_iff, isInvex_iff, isWInvexAt_id_iff_isInvexAt]

/-- Every `η`-invex set `X` is `id`-invex with respect to `η`. -/
theorem isWInvex_id_of_isInvex {η : E → E → E} {X : Set E} (hX : IsInvex ℝ η X) :
    IsWInvex id η X :=
  isWInvex_id_iff_isInvex.mpr hX

/-- `id`-preinvexity on `X` with respect to `η` coincides with `η`-preinvexity on `X`. -/
theorem isWPreinvexOn_id_iff_isPreinvexOn {η : E → E → E} {X : Set E} {h : E → ℝ} :
    IsWPreinvexOn id η X h ↔ IsPreinvexOn ℝ η X h := by
  rw [isWPreinvexOn_iff, isPreinvexOn_iff_Icc, isWInvex_id_iff_isInvex]
  refine and_congr_right fun _ ↦ ⟨fun hh z₂ hz₂ z₁ hz₁ δ hδ ↦ ?_,
    fun hh z₁ hz₁ z₂ hz₂ δ hδ0 hδ1 ↦ ?_⟩
  · exact (hh hz₁ hz₂ hδ.1 hδ.2).trans_eq (by rw [smul_eq_mul, smul_eq_mul, add_comm])
  · exact (hh hz₂ hz₁ ⟨hδ0, hδ1⟩).trans_eq (by rw [smul_eq_mul, smul_eq_mul, add_comm])

/-- Every `η`-preinvex function `h` on `X` is `id`-preinvex on `X` with respect to `η`. -/
theorem isWPreinvexOn_id_of_isPreinvexOn {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsPreinvexOn ℝ η X h) : IsWPreinvexOn id η X h :=
  isWPreinvexOn_id_iff_isPreinvexOn.mpr hh

/-- `id`-prequasi-invexity on `X` with respect to `η` coincides with `η`-prequasi-invexity on `X`.
-/
theorem isWPrequasiInvexOn_id_iff_isPrequasiInvexOn {η : E → E → E} {X : Set E} {h : E → ℝ} :
    IsWPrequasiInvexOn id η X h ↔ IsPrequasiInvexOn η X h := by
  rw [isWPrequasiInvexOn_iff, isPrequasiInvexOn_iff, isWInvex_id_iff_isInvex]
  rfl

/-- Every `η`-prequasi-invex function on `X` is `id`-prequasi-invex on `X`. -/
theorem IsPrequasiInvexOn.isWPrequasiInvexOn_id {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsPrequasiInvexOn η X h) : IsWPrequasiInvexOn id η X h :=
  isWPrequasiInvexOn_id_iff_isPrequasiInvexOn.mpr hh

/-- `id`-strict prequasi-invexity on `X` with respect to `η` coincides with strict
`η`-prequasi-invexity on `X`. -/
theorem isWStrictPrequasiInvexOn_id_iff {η : E → E → E} {X : Set E} {h : E → ℝ} :
    IsWStrictPrequasiInvexOn id η X h ↔ IsStrictPrequasiInvexOn η X h := by
  rw [isWStrictPrequasiInvexOn_iff, isStrictPrequasiInvexOn_iff, isWInvex_id_iff_isInvex]
  rfl

/-- Every strictly `η`-prequasi-invex function on `X` is `id`-strictly prequasi-invex on `X`. -/
theorem IsStrictPrequasiInvexOn.isWStrictPrequasiInvexOn_id {η : E → E → E} {X : Set E}
    {h : E → ℝ} (hh : IsStrictPrequasiInvexOn η X h) : IsWStrictPrequasiInvexOn id η X h :=
  isWStrictPrequasiInvexOn_id_iff.mpr hh

/-- `id`-semistrict prequasi-invexity on `X` with respect to `η` coincides with semistrict
`η`-prequasi-invexity on `X`. -/
theorem isWSemistrictPrequasiInvexOn_id_iff {η : E → E → E} {X : Set E} {h : E → ℝ} :
    IsWSemistrictPrequasiInvexOn id η X h ↔ IsSemistrictPrequasiInvexOn η X h := by
  rw [isWSemistrictPrequasiInvexOn_iff, isSemistrictPrequasiInvexOn_iff,
    isWInvex_id_iff_isInvex]
  rfl

/-- Every semistrictly `η`-prequasi-invex function on `X` is `id`-semistrictly prequasi-invex on
`X`. -/
theorem IsSemistrictPrequasiInvexOn.isWSemistrictPrequasiInvexOn_id {η : E → E → E} {X : Set E}
    {h : E → ℝ} (hh : IsSemistrictPrequasiInvexOn η X h) :
    IsWSemistrictPrequasiInvexOn id η X h :=
  isWSemistrictPrequasiInvexOn_id_iff.mpr hh

end IdBridges

/-! ### 6. Exact Bridges to Mathlib Convexity and Quasiconvexity -/

section MathlibBridges

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma add_smul_sub_eq_combo (δ : ℝ) (z₂ z₁ : E) :
    z₂ + δ • (z₁ - z₂) = (1 - δ) • z₂ + δ • z₁ := by
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- Prequasi-invexity with respect to the difference bifunction `(z₁, z₂) ↦ z₁ - z₂` is
equivalent to `QuasiconvexOn`. -/
theorem isPrequasiInvexOn_sub_iff_quasiconvexOn {X : Set E} {h : E → ℝ} :
    IsPrequasiInvexOn (· - ·) X h ↔ QuasiconvexOn ℝ X h := by
  rw [isPrequasiInvexOn_iff, quasiconvexOn_iff_le_max, isInvex_sub_iff_convex]
  refine and_congr_right fun _ ↦ ⟨fun hh z₂ hz₂ z₁ hz₁ a b ha hb hab ↦ ?_,
    fun hh z₁ hz₁ z₂ hz₂ δ hδ0 hδ1 ↦ ?_⟩
  · have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha_eq, ← add_smul_sub_eq_combo, max_comm]
    exact hh hz₁ hz₂ hb hb1
  · rw [add_smul_sub_eq_combo, max_comm]
    exact hh hz₂ hz₁ (sub_nonneg.mpr hδ1) hδ0 (sub_add_cancel 1 δ)

/-- `id`-invexity with respect to `(z₁, z₂) ↦ z₁ - z₂` is equivalent to real convexity. -/
theorem isWInvex_id_sub_iff_convex {X : Set E} :
    IsWInvex id (· - ·) X ↔ Convex ℝ X := by
  rw [isWInvex_id_iff_isInvex, isInvex_sub_iff_convex]

/-- `id`-preinvexity with respect to `(z₁, z₂) ↦ z₁ - z₂` is equivalent to `ConvexOn`. -/
theorem isWPreinvexOn_id_sub_iff_convexOn {X : Set E} {h : E → ℝ} :
    IsWPreinvexOn id (· - ·) X h ↔ ConvexOn ℝ X h := by
  rw [isWPreinvexOn_id_iff_isPreinvexOn, isPreinvexOn_sub_iff_convexOn]

/-- `id`-prequasi-invexity with respect to `(z₁, z₂) ↦ z₁ - z₂` is equivalent to
`QuasiconvexOn`. -/
theorem isWPrequasiInvexOn_id_sub_iff_quasiconvexOn {X : Set E} {h : E → ℝ} :
    IsWPrequasiInvexOn id (· - ·) X h ↔ QuasiconvexOn ℝ X h := by
  rw [isWPrequasiInvexOn_id_iff_isPrequasiInvexOn, isPrequasiInvexOn_sub_iff_quasiconvexOn]

end MathlibBridges

end Papers.arxiv_2208_10080
