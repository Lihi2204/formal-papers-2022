module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini,
"Categorification of Negative Information using Enrichment",
arXiv:2207.13589 (EPTCS 380, 2023, pp. 22-40, doi:10.4204/EPTCS.380.2),
https://arxiv.org/abs/2207.13589.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_13589.Berg

/-!
# Lower-Bound Nategories and Optimality on `Berg`

This module formalizes the three lower-bound nategory structures on $\mathbf{Berg}_{h,\sigma}$
(extended non-negative reals `ℝ≥0∞`, extended reals `WithTop ℝ`, and extended integers
`WithTop ℤ`), the norphism characterization of path optimality, and flat-plane counterexamples
for the integer rounding variants.

## Main declarations

- `Papers.arxiv_2207_13589.Berg.bergNonnegNategory`,
  `Papers.arxiv_2207_13589.Berg.isExact_bergNonnegNategory`,
  `Papers.arxiv_2207_13589.Berg.isActionCompatible_bergNonnegNategory`: extended non-negative
  real lower bounds `ℝ≥0∞` (proving that `bergNonnegNategory` is both exact and
  action-compatible).
- `Papers.arxiv_2207_13589.Berg.bergRealNategory`,
  `Papers.arxiv_2207_13589.Berg.isExact_bergRealNategory`,
  `Papers.arxiv_2207_13589.Berg.isActionCompatible_bergRealNategory`: extended real lower bounds
  `WithTop ℝ`.
- `Papers.arxiv_2207_13589.Berg.bergIntNategory`,
  `Papers.arxiv_2207_13589.Berg.not_isExact_bergIntNategory_flat`,
  `Papers.arxiv_2207_13589.Berg.not_ncompLeft_comp_bergIntNategory_flat`,
  `Papers.arxiv_2207_13589.Berg.not_isActionCompatible_bergIntNategory_flat`,
  `Papers.arxiv_2207_13589.Berg.ceil_violates_incompat_ncompLeft`,
  `Papers.arxiv_2207_13589.Berg.ceil_violates_incompat_ncompRight`,
  `Papers.arxiv_2207_13589.Berg.round_violates_incompat_ncompLeft`,
  `Papers.arxiv_2207_13589.Berg.round_violates_incompat_ncompRight`: extended integer lower
  bounds `WithTop ℤ`, with concrete counterexamples on the flat plane showing failure of
  exactness, failure of `covar`/`contravar` action compatibility, and failure of equivariance for
  `ceil` and `round`.
- `Papers.arxiv_2207_13589.Berg.IsValidLowerBound`,
  `Papers.arxiv_2207_13589.Berg.IsOptimalPath`,
  `Papers.arxiv_2207_13589.Berg.isOptimalPath_iff_isValidLowerBound_length`,
  `Papers.arxiv_2207_13589.Berg.isOptimalPath_iff_forall_incompat_eq_false`: optimality
  characterization via lower-bound norphisms.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `50-berg-ex.tex`: , ,
  , , , .
- `90-enrichment-gc.tex`: lines 479–488 counterexample to  and
   for .

## Formalization Notes

- In `50-berg-ex.tex` (`arXiv:2207.13589`, lines 195–201), the text claims that the
  `ℝ≥0 ∪ {+∞}` nategory `bergNonnegNategory` is not exact when `n < length(a)`. Because
  `0 ≤ length(b)` for every path `b`, both `{b : length(b) < max (n - length(a)) 0}` and
  `{b : length(b) + length(a) < n}` are empty when `n ≤ length(a)`, so `bergNonnegNategory` is in
  fact exact (`isExact_bergNonnegNategory`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589.Berg

open CategoryTheory
open scoped ENNReal

section Nategories

private lemma ennreal_add_lt_of_lt_sub {a b c : ℝ≥0∞} (h : a < c - b) : a + b < c := by
  by_cases hbc : b ≤ c
  · exact lt_tsub_iff_right.mp h
  · rw [tsub_eq_zero_of_le (lt_of_not_ge hbc).le] at h
    exact absurd h not_lt_zero

/-- Extended non-negative real lower-bound nategory on $\mathbf{Berg}_{h,\sigma}$ with
`Nom _ _ = ℝ≥0∞`, incompatibility `length(f) < n`, and truncated subtraction composition rules
`n - length(f)`. -/
noncomputable def bergNonnegNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    Nategory (Berg h σL σU) where
  Nom _ _ := ℝ≥0∞
  incompat {a b} (n : ℝ≥0∞) (f : a ⟶ b) :=
    @decide (ENNReal.ofReal f.length < n) (Classical.propDecidable _)
  ncompLeft {a b c} (f : a ⟶ b) (n : ℝ≥0∞) := n - ENNReal.ofReal f.length
  ncompRight {a b c} (n : ℝ≥0∞) (g : b ⟶ c) := n - ENNReal.ofReal g.length
  incompat_ncompLeft {a b c} (f : a ⟶ b) (g : b ⟶ c) (n : ℝ≥0∞) hn := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hn ⊢
    rw [length_comp, ENNReal.ofReal_add f.length_nonneg g.length_nonneg, add_comm]
    exact ennreal_add_lt_of_lt_sub hn
  incompat_ncompRight {a b c} (f : a ⟶ b) (g : b ⟶ c) (n : ℝ≥0∞) hn := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hn ⊢
    rw [length_comp, ENNReal.ofReal_add f.length_nonneg g.length_nonneg]
    exact ennreal_add_lt_of_lt_sub hn

@[simp]
theorem bergNonnegNategory_Nom (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) (a b : Berg h σL σU) :
    (bergNonnegNategory h σL σU).Nom a b = ℝ≥0∞ := rfl

@[simp]
theorem bergNonnegNategory_incompat_eq_true (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b : Berg h σL σU} (n : ℝ≥0∞) (f : a ⟶ b) :
    (bergNonnegNategory h σL σU).incompat n f = true ↔ ENNReal.ofReal f.length < n :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp]
theorem bergNonnegNategory_ncompLeft (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (f : a ⟶ b) (n : ℝ≥0∞) :
    (bergNonnegNategory h σL σU).ncompLeft (c := c) f n = n - ENNReal.ofReal f.length := rfl

@[simp]
theorem bergNonnegNategory_ncompRight (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (n : ℝ≥0∞) (g : b ⟶ c) :
    (bergNonnegNategory h σL σU).ncompRight (a := a) n g = n - ENNReal.ofReal g.length := rfl

/-- The `ℝ≥0∞` nategory `bergNonnegNategory` is in fact exact: because `0 ≤ length(g)` for every
morphism `g`, both `length(g) < max (n - length(f)) 0` and `length(f) + length(g) < n` are false
whenever `n ≤ length(f)`. -/
theorem isExact_bergNonnegNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    (bergNonnegNategory h σL σU).IsExact := by
  refine ⟨fun f g (n : ℝ≥0∞) ↦ ?_, fun f g (n : ℝ≥0∞) ↦ ?_⟩
  · rw [bergNonnegNategory_incompat_eq_true, bergNonnegNategory_ncompLeft,
      bergNonnegNategory_incompat_eq_true, length_comp,
      ENNReal.ofReal_add f.length_nonneg g.length_nonneg]
    constructor
    · intro hlt
      rw [add_comm]
      exact ennreal_add_lt_of_lt_sub hlt
    · intro hlt
      by_cases hle : ENNReal.ofReal f.length ≤ n
      · rw [add_comm] at hlt
        exact lt_tsub_iff_right.mpr hlt
      · exact absurd hlt (not_lt_of_ge ((lt_of_not_ge hle).le.trans le_self_add))
  · rw [bergNonnegNategory_incompat_eq_true, bergNonnegNategory_ncompRight,
      bergNonnegNategory_incompat_eq_true, length_comp,
      ENNReal.ofReal_add f.length_nonneg g.length_nonneg]
    refine ⟨ennreal_add_lt_of_lt_sub, fun hlt ↦ ?_⟩
    by_cases hle : ENNReal.ofReal g.length ≤ n
    · exact lt_tsub_iff_right.mpr hlt
    · exact absurd hlt (not_lt_of_ge ((lt_of_not_ge hle).le.trans le_add_self))

/-- Direct check of the `n ≤ length(f)` regime for `bergNonnegNategory`: both the incompatibility
set of `ncompLeft f n` and the preimage under `precomp f` are empty (and hence equal). -/
theorem incompatSet_bergNonnegNategory_eq_empty_of_le (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (f : a ⟶ b) (n : ℝ≥0∞) (hn : n ≤ ENNReal.ofReal f.length) :
    (bergNonnegNategory h σL σU).incompatSet
        ((bergNonnegNategory h σL σU).ncompLeft (c := c) f n) = ∅ ∧
      Nategory.precomp f ⁻¹' ((bergNonnegNategory h σL σU).incompatSet (b := c) n) = ∅ := by
  have h1 : (bergNonnegNategory h σL σU).incompatSet
      ((bergNonnegNategory h σL σU).ncompLeft (c := c) f n) = ∅ := by
    ext g
    rw [Nategory.mem_incompatSet_iff, bergNonnegNategory_ncompLeft, tsub_eq_zero_of_le hn,
      bergNonnegNategory_incompat_eq_true]
    simp
  have h2 := ((Nategory.isExact_iff_incompatSet_eq _).mp (isExact_bergNonnegNategory h σL σU)).1
    (c := c) f n
  exact ⟨h1, h2.symm.trans h1⟩

/-- `bergNonnegNategory` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_bergNonnegNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    (bergNonnegNategory h σL σU).IsActionCompatible where
  ncompLeft_id {a _} (n : ℝ≥0∞) := by
    rw [bergNonnegNategory_ncompLeft, length_id]; simp
  ncompRight_id {_ b} (n : ℝ≥0∞) := by
    rw [bergNonnegNategory_ncompRight, length_id]; simp
  ncompLeft_comp f g (n : ℝ≥0∞) := by
    rw [bergNonnegNategory_ncompLeft, bergNonnegNategory_ncompLeft, bergNonnegNategory_ncompLeft,
      length_comp, ENNReal.ofReal_add f.length_nonneg g.length_nonneg, tsub_add_eq_tsub_tsub]
  ncompRight_comp g k (n : ℝ≥0∞) := by
    rw [bergNonnegNategory_ncompRight, bergNonnegNategory_ncompRight, bergNonnegNategory_ncompRight,
      length_comp, ENNReal.ofReal_add g.length_nonneg k.length_nonneg, tsub_add_eq_tsub_tsub_swap]
  ncompLeft_ncompRight_comm f k (n : ℝ≥0∞) := by
    rw [bergNonnegNategory_ncompLeft, bergNonnegNategory_ncompRight,
      bergNonnegNategory_ncompRight, bergNonnegNategory_ncompLeft, tsub_right_comm]

private lemma withTopRealSub_lt_iff {n : WithTop ℝ} {x r : ℝ} :
    (x : WithTop ℝ) < (match n with | ⊤ => ⊤ | (y : ℝ) => ((y - r : ℝ) : WithTop ℝ)) ↔
      ((x + r : ℝ) : WithTop ℝ) < n := by
  cases n with
  | top => simp
  | coe y => exact WithTop.coe_lt_coe.trans (lt_sub_iff_add_lt.trans WithTop.coe_lt_coe.symm)

/-- Extended real lower-bound nategory on $\mathbf{Berg}_{h,\sigma}$ with `Nom _ _ = WithTop ℝ`,
incompatibility `length(f) < n`, and untruncated subtraction `n - length(f)`. -/
noncomputable def bergRealNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    Nategory (Berg h σL σU) where
  Nom _ _ := WithTop ℝ
  incompat {a b} (n : WithTop ℝ) (f : a ⟶ b) :=
    @decide ((f.length : WithTop ℝ) < n) (Classical.propDecidable _)
  ncompLeft {a b c} (f : a ⟶ b) (n : WithTop ℝ) :=
    match n with | ⊤ => ⊤ | (x : ℝ) => ((x - f.length : ℝ) : WithTop ℝ)
  ncompRight {a b c} (n : WithTop ℝ) (g : b ⟶ c) :=
    match n with | ⊤ => ⊤ | (x : ℝ) => ((x - g.length : ℝ) : WithTop ℝ)
  incompat_ncompLeft {a b c} (f : a ⟶ b) (g : b ⟶ c) (n : WithTop ℝ) hn := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hn ⊢
    rw [length_comp, add_comm]
    exact withTopRealSub_lt_iff.mp hn
  incompat_ncompRight {a b c} (f : a ⟶ b) (g : b ⟶ c) (n : WithTop ℝ) hn := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hn ⊢
    rw [length_comp]
    exact withTopRealSub_lt_iff.mp hn

@[simp]
theorem bergRealNategory_Nom (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) (a b : Berg h σL σU) :
    (bergRealNategory h σL σU).Nom a b = WithTop ℝ := rfl

@[simp]
theorem bergRealNategory_incompat_eq_true (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b : Berg h σL σU} (n : WithTop ℝ) (f : a ⟶ b) :
    (bergRealNategory h σL σU).incompat n f = true ↔ (f.length : WithTop ℝ) < n :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp]
theorem bergRealNategory_ncompLeft_top (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (f : a ⟶ b) :
    (bergRealNategory h σL σU).ncompLeft (c := c) f (⊤ : WithTop ℝ) = (⊤ : WithTop ℝ) := rfl

@[simp]
theorem bergRealNategory_ncompLeft_coe (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (f : a ⟶ b) (r : ℝ) :
    (bergRealNategory h σL σU).ncompLeft (c := c) f (r : WithTop ℝ) =
      ((r - f.length : ℝ) : WithTop ℝ) := rfl

@[simp]
theorem bergRealNategory_ncompRight_top (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (g : b ⟶ c) :
    (bergRealNategory h σL σU).ncompRight (a := a) (⊤ : WithTop ℝ) g = (⊤ : WithTop ℝ) := rfl

@[simp]
theorem bergRealNategory_ncompRight_coe (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (r : ℝ) (g : b ⟶ c) :
    (bergRealNategory h σL σU).ncompRight (a := a) (r : WithTop ℝ) g =
      ((r - g.length : ℝ) : WithTop ℝ) := rfl

/-- The extended real nategory `bergRealNategory` is exact. -/
theorem isExact_bergRealNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    (bergRealNategory h σL σU).IsExact where
  incompat_ncompLeft_iff f g (n : WithTop ℝ) := by
    cases n with
    | top =>
        rw [bergRealNategory_ncompLeft_top, bergRealNategory_incompat_eq_true,
          bergRealNategory_incompat_eq_true]
        simp [WithTop.coe_lt_top]
    | coe r =>
        rw [bergRealNategory_ncompLeft_coe, bergRealNategory_incompat_eq_true,
          bergRealNategory_incompat_eq_true, length_comp, add_comm f.length]
        exact withTopRealSub_lt_iff (n := (r : WithTop ℝ)) (x := g.length) (r := f.length)
  incompat_ncompRight_iff f g (n : WithTop ℝ) := by
    cases n with
    | top =>
        rw [bergRealNategory_ncompRight_top, bergRealNategory_incompat_eq_true,
          bergRealNategory_incompat_eq_true]
        simp [WithTop.coe_lt_top]
    | coe r =>
        rw [bergRealNategory_ncompRight_coe, bergRealNategory_incompat_eq_true,
          bergRealNategory_incompat_eq_true, length_comp]
        exact withTopRealSub_lt_iff (n := (r : WithTop ℝ)) (x := f.length) (r := g.length)

/-- `bergRealNategory` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_bergRealNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    (bergRealNategory h σL σU).IsActionCompatible where
  ncompLeft_id {a _} (n : WithTop ℝ) := by
    cases n with
    | top => rfl
    | coe r => rw [bergRealNategory_ncompLeft_coe, length_id, sub_zero]
  ncompRight_id {_ b} (n : WithTop ℝ) := by
    cases n with
    | top => rfl
    | coe r => rw [bergRealNategory_ncompRight_coe, length_id, sub_zero]
  ncompLeft_comp f g (n : WithTop ℝ) := by
    cases n with
    | top => rfl
    | coe r =>
        rw [bergRealNategory_ncompLeft_coe, bergRealNategory_ncompLeft_coe,
          bergRealNategory_ncompLeft_coe, length_comp, sub_sub]
  ncompRight_comp g k (n : WithTop ℝ) := by
    cases n with
    | top => rfl
    | coe r =>
        rw [bergRealNategory_ncompRight_coe, bergRealNategory_ncompRight_coe,
          bergRealNategory_ncompRight_coe, length_comp, add_comm g.length k.length, sub_sub]
  ncompLeft_ncompRight_comm f k (n : WithTop ℝ) := by
    cases n with
    | top => rfl
    | coe r =>
        rw [bergRealNategory_ncompRight_coe, bergRealNategory_ncompLeft_coe,
          bergRealNategory_ncompLeft_coe, bergRealNategory_ncompRight_coe, sub_right_comm]

/-- Extended integer lower-bound nategory on $\mathbf{Berg}_{h,\sigma}$ with `Nom _ _ = WithTop ℤ`,
incompatibility `length(f) < n`, and floored subtraction composition `⌊n - length(f)⌋`. -/
noncomputable def bergIntNategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    Nategory (Berg h σL σU) where
  Nom _ _ := WithTop ℤ
  incompat {a b} (n : WithTop ℤ) (f : a ⟶ b) :=
    match n with
    | ⊤ => true
    | (k : ℤ) => @decide (f.length < (k : ℝ)) (Classical.propDecidable _)
  ncompLeft {a b c} (f : a ⟶ b) (n : WithTop ℤ) :=
    match n with | ⊤ => ⊤ | (k : ℤ) => (⌊(k : ℝ) - f.length⌋ : WithTop ℤ)
  ncompRight {a b c} (n : WithTop ℤ) (g : b ⟶ c) :=
    match n with | ⊤ => ⊤ | (k : ℤ) => (⌊(k : ℝ) - g.length⌋ : WithTop ℤ)
  incompat_ncompLeft {a b c} (f : a ⟶ b) (g : b ⟶ c) (n : WithTop ℤ) hn := by
    cases n with
    | top => rfl
    | coe k =>
        rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hn ⊢
        have hfl := Int.floor_le ((k : ℝ) - f.length)
        rw [length_comp]
        linarith
  incompat_ncompRight {a b c} (f : a ⟶ b) (g : b ⟶ c) (n : WithTop ℤ) hn := by
    cases n with
    | top => rfl
    | coe k =>
        rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hn ⊢
        have hfl := Int.floor_le ((k : ℝ) - g.length)
        rw [length_comp]
        linarith

@[simp]
theorem bergIntNategory_Nom (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) (a b : Berg h σL σU) :
    (bergIntNategory h σL σU).Nom a b = WithTop ℤ := rfl

@[simp]
theorem bergIntNategory_incompat_top (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b : Berg h σL σU} (f : a ⟶ b) :
    (bergIntNategory h σL σU).incompat (⊤ : WithTop ℤ) f = true := rfl

@[simp]
theorem bergIntNategory_incompat_coe_eq_true (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b : Berg h σL σU} (k : ℤ) (f : a ⟶ b) :
    (bergIntNategory h σL σU).incompat (k : WithTop ℤ) f = true ↔ f.length < (k : ℝ) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp]
theorem bergIntNategory_ncompLeft_top (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (f : a ⟶ b) :
    (bergIntNategory h σL σU).ncompLeft (c := c) f (⊤ : WithTop ℤ) = (⊤ : WithTop ℤ) := rfl

@[simp]
theorem bergIntNategory_ncompLeft_coe (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (f : a ⟶ b) (k : ℤ) :
    (bergIntNategory h σL σU).ncompLeft (c := c) f (k : WithTop ℤ) =
      (⌊(k : ℝ) - f.length⌋ : WithTop ℤ) := rfl

@[simp]
theorem bergIntNategory_ncompRight_top (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (g : b ⟶ c) :
    (bergIntNategory h σL σU).ncompRight (a := a) (⊤ : WithTop ℤ) g = (⊤ : WithTop ℤ) := rfl

@[simp]
theorem bergIntNategory_ncompRight_coe (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ)
    {a b c : Berg h σL σU} (k : ℤ) (g : b ⟶ c) :
    (bergIntNategory h σL σU).ncompRight (a := a) (k : WithTop ℤ) g =
      (⌊(k : ℝ) - g.length⌋ : WithTop ℤ) := rfl

end Nategories

section Optimality

/-- A norphism `N : ℝ≥0∞` is a valid lower bound from `a` to `b` when every morphism `f : a ⟶ b`
has length at least `N`. -/
def IsValidLowerBound {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (N : ℝ≥0∞) (a b : Berg h σL σU) : Prop :=
  ∀ f : a ⟶ b, N ≤ ENNReal.ofReal f.length

theorem isValidLowerBound_def {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (N : ℝ≥0∞) (a b : Berg h σL σU) :
    IsValidLowerBound N a b ↔ ∀ f : a ⟶ b, N ≤ ENNReal.ofReal f.length := Iff.rfl

theorem isValidLowerBound_iff_forall_incompat_eq_false {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (N : ℝ≥0∞) (a b : Berg h σL σU) :
    IsValidLowerBound N a b ↔
      ∀ f : a ⟶ b, (bergNonnegNategory h σL σU).incompat N f = false :=
  forall_congr' fun _ ↦ by
    rw [← Bool.not_eq_true, bergNonnegNategory_incompat_eq_true, not_lt]

/-- A morphism `f : a ⟶ b` in $\mathbf{Berg}_{h,\sigma}$ is optimal when it minimizes arc length
among all morphisms from `a` to `b`. -/
def IsOptimalPath {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU} (f : a ⟶ b) : Prop :=
  ∀ g : a ⟶ b, f.length ≤ g.length

theorem isOptimalPath_def {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (f : a ⟶ b) : IsOptimalPath f ↔ ∀ g : a ⟶ b, f.length ≤ g.length := Iff.rfl

/-- A path `f : a ⟶ b` is optimal if and only if `ENNReal.ofReal f.length` is a valid lower bound
(compatible with every morphism `a ⟶ b`). -/
theorem isOptimalPath_iff_isValidLowerBound_length {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    {a b : Berg h σL σU} (f : a ⟶ b) :
    IsOptimalPath f ↔ IsValidLowerBound (ENNReal.ofReal f.length) a b :=
  forall_congr' fun g ↦ (ENNReal.ofReal_le_ofReal_iff g.length_nonneg).symm

theorem isOptimalPath_iff_forall_incompat_eq_false {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    {a b : Berg h σL σU} (f : a ⟶ b) :
    IsOptimalPath f ↔
      ∀ g : a ⟶ b, (bergNonnegNategory h σL σU).incompat (ENNReal.ofReal f.length) g = false :=
  (isOptimalPath_iff_isValidLowerBound_length f).trans
    (isValidLowerBound_iff_forall_incompat_eq_false _ a b)

end Optimality

section Counterexamples

/-- The extended integer nategory `bergIntNategory` is not exact on the flat mountain `h = 0`
with `σ = [-1, 1]`. -/
theorem not_isExact_bergIntNategory_flat :
    ¬ (bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).IsExact := by
  intro hex
  let f := flatXHom (x₀ := 0) (τ := 1 / 2) (by norm_num)
  let g := flatXHom (x₀ := 0 + 1 / 2) (τ := 5 / 4) (by norm_num)
  have hf : f.length = 1 / 2 := flatXHom_length (x₀ := 0) (τ := 1 / 2) (by norm_num)
  have hg : g.length = 5 / 4 := flatXHom_length (x₀ := 0 + 1 / 2) (τ := 5 / 4) (by norm_num)
  have hiff := hex.incompat_ncompLeft_iff f g ((2 : ℤ) : WithTop ℤ)
  have hrhs : (bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).incompat
      ((2 : ℤ) : WithTop ℤ) (f ≫ g) = true := by
    rw [bergIntNategory_incompat_coe_eq_true, length_comp, hf, hg]; norm_num
  have hlhs := hiff.mpr hrhs
  rw [bergIntNategory_ncompLeft_coe] at hlhs
  have hfl : ⌊((2 : ℤ) : ℝ) - f.length⌋ = 1 := by rw [hf, Int.floor_eq_iff]; norm_num
  rw [hfl, bergIntNategory_incompat_coe_eq_true, hg] at hlhs
  norm_num at hlhs

/-- The extended integer nategory `bergIntNategory` violates left composition covariance (`covar`)
on the flat mountain `h = 0` with `σ = [-1, 1]`, using paths of length `1.5` and `q = 10`
(`7 ≠ 6`). -/
theorem not_ncompLeft_comp_bergIntNategory_flat :
    ¬ ∀ {a b c d : Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1}
        (f : a ⟶ b) (g : b ⟶ c) (n : (bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).Nom a d),
      (bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).ncompLeft (f ≫ g) n =
        (bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).ncompLeft g
          ((bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).ncompLeft f n) := by
  intro hcov
  let fb := flatXHom (x₀ := 0) (τ := 3 / 2) (by norm_num)
  let fc := flatXHom (x₀ := 0 + 3 / 2) (τ := 3 / 2) (by norm_num)
  have hfb : fb.length = 3 / 2 := flatXHom_length (x₀ := 0) (τ := 3 / 2) (by norm_num)
  have hfc : fc.length = 3 / 2 := flatXHom_length (x₀ := 0 + 3 / 2) (τ := 3 / 2) (by norm_num)
  have heq := hcov (d := ⟨flatObj 0⟩) fb fc ((10 : ℤ) : WithTop ℤ)
  rw [bergIntNategory_ncompLeft_coe, bergIntNategory_ncompLeft_coe,
    bergIntNategory_ncompLeft_coe, length_comp] at heq
  have hlhs : ⌊((10 : ℤ) : ℝ) - (fb.length + fc.length)⌋ = 7 := by rw [hfb, hfc]; norm_num
  have h1 : ⌊((10 : ℤ) : ℝ) - fb.length⌋ = 8 := by rw [hfb, Int.floor_eq_iff]; norm_num
  have hrhs : ⌊((⌊((10 : ℤ) : ℝ) - fb.length⌋ : ℤ) : ℝ) - fc.length⌋ = 6 := by
    rw [h1, hfc, Int.floor_eq_iff]; norm_num
  rw [hlhs, hrhs] at heq
  simp at heq

/-- The extended integer nategory `bergIntNategory` fails action compatibility (`compat-comp2`) on
the flat mountain `h = 0` with `σ = [-1, 1]`, using paths of length `1.5` and `q = 10`
(`ncompRight 10 (b ≫ c) = 7 ≠ 6 = ncompRight (ncompRight 10 c) b`). -/
theorem not_isActionCompatible_bergIntNategory_flat :
    ¬ (bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1).IsActionCompatible := by
  intro hac
  let fb := flatXHom (x₀ := 0) (τ := 3 / 2) (by norm_num)
  let fc := flatXHom (x₀ := 0 + 3 / 2) (τ := 3 / 2) (by norm_num)
  have hfb : fb.length = 3 / 2 := flatXHom_length (x₀ := 0) (τ := 3 / 2) (by norm_num)
  have hfc : fc.length = 3 / 2 := flatXHom_length (x₀ := 0 + 3 / 2) (τ := 3 / 2) (by norm_num)
  have heq := hac.ncompRight_comp (a := ⟨flatObj 0⟩) fb fc ((10 : ℤ) : WithTop ℤ)
  rw [bergIntNategory_ncompRight_coe, bergIntNategory_ncompRight_coe,
    bergIntNategory_ncompRight_coe, length_comp] at heq
  have hlhs : ⌊((10 : ℤ) : ℝ) - (fb.length + fc.length)⌋ = 7 := by rw [hfb, hfc]; norm_num
  have h1 : ⌊((10 : ℤ) : ℝ) - fc.length⌋ = 8 := by rw [hfc, Int.floor_eq_iff]; norm_num
  have hrhs : ⌊((⌊((10 : ℤ) : ℝ) - fc.length⌋ : ℤ) : ℝ) - fb.length⌋ = 6 := by
    rw [h1, hfb, Int.floor_eq_iff]; norm_num
  rw [hlhs, hrhs] at heq
  simp at heq

/-- Replacing `⌊k - length(f)⌋` by `⌈k - length(f)⌉` in `bergIntNategory` violates left
equivariance (`cond1`) on the flat mountain `h = 0`, `σ = [-1, 1]`. -/
theorem ceil_violates_incompat_ncompLeft :
    ∃ (a b c : Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1) (f : a ⟶ b) (g : b ⟶ c) (k : ℤ),
      g.length < (⌈(k : ℝ) - f.length⌉ : ℝ) ∧ ¬ (f ≫ g).length < (k : ℝ) := by
  let f := flatXHom (x₀ := 0) (τ := 1 / 2) (by norm_num)
  let g := flatXHom (x₀ := 0 + 1 / 2) (τ := 3 / 2) (by norm_num)
  have hf : f.length = 1 / 2 := flatXHom_length (x₀ := 0) (τ := 1 / 2) (by norm_num)
  have hg : g.length = 3 / 2 := flatXHom_length (x₀ := 0 + 1 / 2) (τ := 3 / 2) (by norm_num)
  refine ⟨_, _, _, f, g, 2, ?_, ?_⟩
  · have hceil : ⌈((2 : ℤ) : ℝ) - f.length⌉ = 2 := by rw [hf, Int.ceil_eq_iff]; norm_num
    rw [hceil, hg]; norm_num
  · rw [length_comp, hf, hg]; norm_num

/-- Replacing `⌊k - length(g)⌋` by `⌈k - length(g)⌉` in `bergIntNategory` violates right
equivariance (`cond2`) on the flat mountain `h = 0`, `σ = [-1, 1]`. -/
theorem ceil_violates_incompat_ncompRight :
    ∃ (a b c : Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1) (f : a ⟶ b) (g : b ⟶ c) (k : ℤ),
      f.length < (⌈(k : ℝ) - g.length⌉ : ℝ) ∧ ¬ (f ≫ g).length < (k : ℝ) := by
  let f := flatXHom (x₀ := 0) (τ := 3 / 2) (by norm_num)
  let g := flatXHom (x₀ := 0 + 3 / 2) (τ := 1 / 2) (by norm_num)
  have hf : f.length = 3 / 2 := flatXHom_length (x₀ := 0) (τ := 3 / 2) (by norm_num)
  have hg : g.length = 1 / 2 := flatXHom_length (x₀ := 0 + 3 / 2) (τ := 1 / 2) (by norm_num)
  refine ⟨_, _, _, f, g, 2, ?_, ?_⟩
  · have hceil : ⌈((2 : ℤ) : ℝ) - g.length⌉ = 2 := by rw [hg, Int.ceil_eq_iff]; norm_num
    rw [hceil, hf]; norm_num
  · rw [length_comp, hf, hg]; norm_num

/-- Replacing `⌊k - length(f)⌋` by `round (k - length(f))` in `bergIntNategory` violates left
equivariance (`cond1`) on the flat mountain `h = 0`, `σ = [-1, 1]`. -/
theorem round_violates_incompat_ncompLeft :
    ∃ (a b c : Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1) (f : a ⟶ b) (g : b ⟶ c) (k : ℤ),
      g.length < (round ((k : ℝ) - f.length) : ℝ) ∧ ¬ (f ≫ g).length < (k : ℝ) := by
  let f := flatXHom (x₀ := 0) (τ := 1 / 4) (by norm_num)
  let g := flatXHom (x₀ := 0 + 1 / 4) (τ := 7 / 4) (by norm_num)
  have hf : f.length = 1 / 4 := flatXHom_length (x₀ := 0) (τ := 1 / 4) (by norm_num)
  have hg : g.length = 7 / 4 := flatXHom_length (x₀ := 0 + 1 / 4) (τ := 7 / 4) (by norm_num)
  refine ⟨_, _, _, f, g, 2, ?_, ?_⟩
  · have hround : round (((2 : ℤ) : ℝ) - f.length) = 2 := by rw [hf, round_eq_iff]; norm_num
    rw [hround, hg]; norm_num
  · rw [length_comp, hf, hg]; norm_num

/-- Replacing `⌊k - length(g)⌋` by `round (k - length(g))` in `bergIntNategory` violates right
equivariance (`cond2`) on the flat mountain `h = 0`, `σ = [-1, 1]`. -/
theorem round_violates_incompat_ncompRight :
    ∃ (a b c : Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1) (f : a ⟶ b) (g : b ⟶ c) (k : ℤ),
      f.length < (round ((k : ℝ) - g.length) : ℝ) ∧ ¬ (f ≫ g).length < (k : ℝ) := by
  let f := flatXHom (x₀ := 0) (τ := 7 / 4) (by norm_num)
  let g := flatXHom (x₀ := 0 + 7 / 4) (τ := 1 / 4) (by norm_num)
  have hf : f.length = 7 / 4 := flatXHom_length (x₀ := 0) (τ := 7 / 4) (by norm_num)
  have hg : g.length = 1 / 4 := flatXHom_length (x₀ := 0 + 7 / 4) (τ := 1 / 4) (by norm_num)
  refine ⟨_, _, _, f, g, 2, ?_, ?_⟩
  · have hround : round (((2 : ℤ) : ℝ) - g.length) = 2 := by rw [hg, round_eq_iff]; norm_num
    rw [hround, hf]; norm_num
  · rw [length_comp, hf, hg]; norm_num

end Counterexamples

end Papers.arxiv_2207_13589.Berg
