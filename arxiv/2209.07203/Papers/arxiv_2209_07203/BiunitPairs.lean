module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Rybołowicz and Carlos
   Zapata-Carratalá, "Biunit pairs in semiheaps and associated semigroups", arXiv:2209.07203
   (2022-09-15), https://arxiv.org/abs/2209.07203. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_07203.Switches

import Mathlib.Algebra.BigOperators.Fin

/-!
# Biunit Pairs, Concrete Witnesses, Algebraic Properties, and Warp Invariance

Formalization of Sections 1–5 of the biunit-pair development in Section 3 (`\label{sec:main}`) of
B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and associated semigroups*,
`arXiv:2209.07203v1` (2022-09-15), inside `namespace Papers.«arxiv-2209.07203»`. Shift subgroups,
anti-morphisms, and biunit-pair subsemiheaps live in `BiunitPairShifts.lean`.

## Main declarations

- **Biunit pairs**: `Papers.«arxiv-2209.07203».IsLeftBiunitPair`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair`, `Papers.«arxiv-2209.07203».IsBiunitPair`,
  self-pair reduction to biunits (`Papers.«arxiv-2209.07203».isBiunitPair_self_iff`), abelian
  coincidences, and morphism/equivalence/reversal/product transfer lemmas.
- **Concrete biunit-pair witnesses**: `Papers.«arxiv-2209.07203».intOddSubsemiheap`,
  `Papers.«arxiv-2209.07203».intOddSubsemiheap_neg`,
  `Papers.«arxiv-2209.07203».intOddSubsemiheap_not_isBiunit`,
  `Papers.«arxiv-2209.07203».intOddSubsemiheap_isBiunitPair_neg`,
  `Papers.«arxiv-2209.07203».CubicMatrix.fishTernar`,
  `Papers.«arxiv-2209.07203».CubicMatrix.fishSemiheap`,
  `Papers.«arxiv-2209.07203».CubicMatrix.eyeI`, `Papers.«arxiv-2209.07203».CubicMatrix.iota`,
  `Papers.«arxiv-2209.07203».CubicMatrix.isRightBiunitPair_eyeI_iota`,
  `Papers.«arxiv-2209.07203».CubicMatrix.isRightBiunitPair_iota_eyeI`,
  `Papers.«arxiv-2209.07203».CubicMatrix.not_isLeftBiunitPair_eyeI_iota`, and
  `Papers.«arxiv-2209.07203».CubicMatrix.erratum_fishTernar_not_semiheap`.
- **Properties of biunit pairs**: symmetry (`Papers.«arxiv-2209.07203».IsLeftBiunitPair.symm`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.symm`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.symm`), uniqueness of partners
  (`Papers.«arxiv-2209.07203».IsBiunitPair.eq_of_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.eq_of_right`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.existsUnique_of_exists`), and interaction with
  one-sided biunits (`Papers.«arxiv-2209.07203».IsLeftBiunitPair.isLeftBiunit_of_isRightBiunit`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.isRightBiunit_of_isLeftBiunit`,
  `Papers.«arxiv-2209.07203».IsLeftBiunitPair.eq_of_isRightBiunit`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.eq_of_isLeftBiunit`).
- **Warp invariance**: `Papers.«arxiv-2209.07203».IsBiunitPair.twist`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.twist_symm`,
  `Papers.«arxiv-2209.07203».WarpStep.exists_isBiunitPair`,
  `Papers.«arxiv-2209.07203».WarpEquiv.exists_isBiunitPair`,
  `Papers.«arxiv-2209.07203».intZeroSemiheap`,
  `Papers.«arxiv-2209.07203».not_warpEquiv_subAddHeap_zeroSemiheap`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, `\label{sec:main}`,
lines 865–960):
- `\label{def:bp}`: `Papers.«arxiv-2209.07203».IsLeftBiunitPair`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair`, `Papers.«arxiv-2209.07203».IsBiunitPair`, and API.
- `\label{exm:biunitpairsodd}`: `Papers.«arxiv-2209.07203».intOddSubsemiheap`,
  `Papers.«arxiv-2209.07203».intOddSubsemiheap_neg`,
  `Papers.«arxiv-2209.07203».intOddSubsemiheap_not_isBiunit`,
  `Papers.«arxiv-2209.07203».intOddSubsemiheap_isBiunitPair_neg`.
- `\label{exm:biunitpairsfish}`: `Papers.«arxiv-2209.07203».CubicMatrix.fishTernar`,
  `Papers.«arxiv-2209.07203».CubicMatrix.fishSemiheap`,
  `Papers.«arxiv-2209.07203».CubicMatrix.eyeI`, `Papers.«arxiv-2209.07203».CubicMatrix.iota`,
  `Papers.«arxiv-2209.07203».CubicMatrix.isRightBiunitPair_eyeI_iota`,
  `Papers.«arxiv-2209.07203».CubicMatrix.isRightBiunitPair_iota_eyeI`,
  `Papers.«arxiv-2209.07203».CubicMatrix.not_isLeftBiunitPair_eyeI_iota`,
  `Papers.«arxiv-2209.07203».CubicMatrix.erratum_fishTernar_not_semiheap`.
- `\label{lem:biunit:prop}` (`\label{bi:eq1}`–`\label{bi:eq3}`):
  `Papers.«arxiv-2209.07203».IsLeftBiunitPair.symm`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.symm`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.symm`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.eq_of_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.eq_of_right`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.existsUnique_of_exists`,
  `Papers.«arxiv-2209.07203».IsLeftBiunitPair.isLeftBiunit_of_isRightBiunit`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.isRightBiunit_of_isLeftBiunit`,
  `Papers.«arxiv-2209.07203».IsLeftBiunitPair.eq_of_isRightBiunit`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.eq_of_isLeftBiunit`.
- `\label{lem:biunit-pre}` and `H(ℤ)` vs. `H(ℤ₀)`:
  `Papers.«arxiv-2209.07203».IsBiunitPair.twist`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.twist_symm`,
  `Papers.«arxiv-2209.07203».WarpStep.exists_isBiunitPair`,
  `Papers.«arxiv-2209.07203».WarpEquiv.exists_isBiunitPair`,
  `Papers.«arxiv-2209.07203».intZeroSemiheap`,
  `Papers.«arxiv-2209.07203».not_warpEquiv_subAddHeap_zeroSemiheap`.
-/

public section

namespace Papers.arxiv_2209_07203

/-! ### Section 1: Left, Right, and Two-Sided Biunit Pairs -/

section BiunitPairDefs

variable {S T : Type*} [Ternar S] [Ternar T]

/-- A pair `(a, b) : S × S` is a *left biunit pair* if `⁅a, b, x⁆ = x` for all `x : S`. -/
@[expose]
def IsLeftBiunitPair (a b : S) : Prop := ∀ x : S, Ternar.br a b x = x

/-- Definitional unfolding of `IsLeftBiunitPair`. -/
theorem isLeftBiunitPair_def (a b : S) :
    IsLeftBiunitPair a b ↔ ∀ x : S, Ternar.br a b x = x := Iff.rfl

/-- Characterization of `IsLeftBiunitPair`. -/
@[grind =]
theorem isLeftBiunitPair_iff {a b : S} :
    IsLeftBiunitPair a b ↔ ∀ x : S, Ternar.br a b x = x := Iff.rfl

/-- Evaluation of a left biunit pair on the right argument. -/
theorem IsLeftBiunitPair.br_left {a b : S} (h : IsLeftBiunitPair a b) (x : S) :
    Ternar.br a b x = x := h x

/-- A pair `(a, b) : S × S` is a *right biunit pair* if `⁅x, a, b⁆ = x` for all `x : S`. -/
@[expose]
def IsRightBiunitPair (a b : S) : Prop := ∀ x : S, Ternar.br x a b = x

/-- Definitional unfolding of `IsRightBiunitPair`. -/
theorem isRightBiunitPair_def (a b : S) :
    IsRightBiunitPair a b ↔ ∀ x : S, Ternar.br x a b = x := Iff.rfl

/-- Characterization of `IsRightBiunitPair`. -/
@[grind =]
theorem isRightBiunitPair_iff {a b : S} :
    IsRightBiunitPair a b ↔ ∀ x : S, Ternar.br x a b = x := Iff.rfl

/-- Evaluation of a right biunit pair on the left argument. -/
theorem IsRightBiunitPair.br_right {a b : S} (h : IsRightBiunitPair a b) (x : S) :
    Ternar.br x a b = x := h x

/-- A pair `(a, b) : S × S` is a (two-sided) *biunit pair* if it is both a left biunit pair and
a right biunit pair. -/
@[expose]
def IsBiunitPair (a b : S) : Prop := IsLeftBiunitPair a b ∧ IsRightBiunitPair a b

/-- Definitional unfolding of `IsBiunitPair`. -/
theorem isBiunitPair_def (a b : S) :
    IsBiunitPair a b ↔ IsLeftBiunitPair a b ∧ IsRightBiunitPair a b := Iff.rfl

/-- Characterization of `IsBiunitPair`. -/
@[grind =]
theorem isBiunitPair_iff {a b : S} :
    IsBiunitPair a b ↔ (∀ x : S, Ternar.br a b x = x) ∧ (∀ x : S, Ternar.br x a b = x) :=
  Iff.rfl

/-- Left cancellation of a two-sided biunit pair. -/
theorem IsBiunitPair.br_left {a b : S} (h : IsBiunitPair a b) (x : S) : Ternar.br a b x = x :=
  h.1 x

/-- Right cancellation of a two-sided biunit pair. -/
theorem IsBiunitPair.br_right {a b : S} (h : IsBiunitPair a b) (x : S) : Ternar.br x a b = x :=
  h.2 x

@[simp]
theorem isLeftBiunitPair_self_iff (a : S) :
    IsLeftBiunitPair a a ↔ Semiheap.IsLeftBiunit a := Iff.rfl

@[simp]
theorem isRightBiunitPair_self_iff (a : S) :
    IsRightBiunitPair a a ↔ Semiheap.IsRightBiunit a := Iff.rfl

@[simp]
theorem isBiunitPair_self_iff (a : S) :
    IsBiunitPair a a ↔ Semiheap.IsBiunit a := Iff.rfl

/-- In an abelian ternar, `(a, b)` is a left biunit pair iff `(b, a)` is a right biunit pair. -/
theorem isLeftBiunitPair_iff_isRightBiunitPair_swap [Semiheap.IsAbelian S] (a b : S) :
    IsLeftBiunitPair a b ↔ IsRightBiunitPair b a :=
  ⟨fun h x ↦ by rw [Semiheap.IsAbelian.br_comm, h x],
   fun h x ↦ by rw [Semiheap.IsAbelian.br_comm, h x]⟩

/-- Surjective `TernarHom`s preserve left biunit pairs. -/
theorem IsLeftBiunitPair.map_of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    {a b : S} (h : IsLeftBiunitPair a b) : IsLeftBiunitPair (f a) (f b) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y; rw [← f.map_br, h x]

/-- Surjective `TernarHom`s preserve right biunit pairs. -/
theorem IsRightBiunitPair.map_of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    {a b : S} (h : IsRightBiunitPair a b) : IsRightBiunitPair (f a) (f b) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y; rw [← f.map_br, h x]

/-- Surjective `TernarHom`s preserve two-sided biunit pairs. -/
theorem IsBiunitPair.map_of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    {a b : S} (h : IsBiunitPair a b) : IsBiunitPair (f a) (f b) :=
  ⟨h.1.map_of_surjective hf, h.2.map_of_surjective hf⟩

/-- Injective `TernarHom`s reflect left biunit pairs. -/
theorem IsLeftBiunitPair.of_map_injective {f : TernarHom S T} (hf : Function.Injective f)
    {a b : S} (h : IsLeftBiunitPair (f a) (f b)) : IsLeftBiunitPair a b := fun x ↦
  hf <| by rw [f.map_br, h (f x)]

/-- Injective `TernarHom`s reflect right biunit pairs. -/
theorem IsRightBiunitPair.of_map_injective {f : TernarHom S T} (hf : Function.Injective f)
    {a b : S} (h : IsRightBiunitPair (f a) (f b)) : IsRightBiunitPair a b := fun x ↦
  hf <| by rw [f.map_br, h (f x)]

/-- Injective `TernarHom`s reflect two-sided biunit pairs. -/
theorem IsBiunitPair.of_map_injective {f : TernarHom S T} (hf : Function.Injective f)
    {a b : S} (h : IsBiunitPair (f a) (f b)) : IsBiunitPair a b :=
  ⟨IsLeftBiunitPair.of_map_injective hf h.1, IsRightBiunitPair.of_map_injective hf h.2⟩

@[simp]
theorem isLeftBiunitPair_map_iff (φ : TernarEquiv S T) (a b : S) :
    IsLeftBiunitPair (φ a) (φ b) ↔ IsLeftBiunitPair a b :=
  ⟨IsLeftBiunitPair.of_map_injective (f := φ.toTernarHom) φ.injective,
   fun h ↦ h.map_of_surjective (f := φ.toTernarHom) φ.surjective⟩

@[simp]
theorem isRightBiunitPair_map_iff (φ : TernarEquiv S T) (a b : S) :
    IsRightBiunitPair (φ a) (φ b) ↔ IsRightBiunitPair a b :=
  ⟨IsRightBiunitPair.of_map_injective (f := φ.toTernarHom) φ.injective,
   fun h ↦ h.map_of_surjective (f := φ.toTernarHom) φ.surjective⟩

@[simp]
theorem isBiunitPair_map_iff (φ : TernarEquiv S T) (a b : S) :
    IsBiunitPair (φ a) (φ b) ↔ IsBiunitPair a b :=
  ⟨IsBiunitPair.of_map_injective (f := φ.toTernarHom) φ.injective,
   fun h ↦ h.map_of_surjective (f := φ.toTernarHom) φ.surjective⟩

@[simp]
theorem isLeftBiunitPair_rev_mk_iff (a b : S) :
    IsLeftBiunitPair (Ternar.Rev.mk a) (Ternar.Rev.mk b) ↔ IsRightBiunitPair b a :=
  ⟨fun h x ↦ by simpa using congrArg Ternar.Rev.unrev (h (Ternar.Rev.mk x)),
   fun h ⟨x⟩ ↦ congrArg Ternar.Rev.mk (h x)⟩

@[simp]
theorem isRightBiunitPair_rev_mk_iff (a b : S) :
    IsRightBiunitPair (Ternar.Rev.mk a) (Ternar.Rev.mk b) ↔ IsLeftBiunitPair b a :=
  ⟨fun h x ↦ by simpa using congrArg Ternar.Rev.unrev (h (Ternar.Rev.mk x)),
   fun h ⟨x⟩ ↦ congrArg Ternar.Rev.mk (h x)⟩

@[simp]
theorem isBiunitPair_rev_mk_iff (a b : S) :
    IsBiunitPair (Ternar.Rev.mk a) (Ternar.Rev.mk b) ↔ IsBiunitPair b a := by
  simp only [isBiunitPair_def, isLeftBiunitPair_rev_mk_iff, isRightBiunitPair_rev_mk_iff, and_comm]

@[simp]
theorem isLeftBiunitPair_prod_iff (p q : S × T) :
    IsLeftBiunitPair p q ↔ IsLeftBiunitPair p.1 q.1 ∧ IsLeftBiunitPair p.2 q.2 :=
  ⟨fun h ↦ ⟨fun x ↦ congrArg Prod.fst (h (x, q.2)), fun y ↦ congrArg Prod.snd (h (p.1, y))⟩,
   fun ⟨h₁, h₂⟩ x ↦ Prod.ext (h₁ x.1) (h₂ x.2)⟩

@[simp]
theorem isRightBiunitPair_prod_iff (p q : S × T) :
    IsRightBiunitPair p q ↔ IsRightBiunitPair p.1 q.1 ∧ IsRightBiunitPair p.2 q.2 :=
  ⟨fun h ↦ ⟨fun x ↦ congrArg Prod.fst (h (x, q.2)), fun y ↦ congrArg Prod.snd (h (p.1, y))⟩,
   fun ⟨h₁, h₂⟩ x ↦ Prod.ext (h₁ x.1) (h₂ x.2)⟩

@[simp]
theorem isBiunitPair_prod_iff (p q : S × T) :
    IsBiunitPair p q ↔ IsBiunitPair p.1 q.1 ∧ IsBiunitPair p.2 q.2 := by
  simp only [isBiunitPair_def, isLeftBiunitPair_prod_iff, isRightBiunitPair_prod_iff]
  tauto

end BiunitPairDefs

/-! ### Section 2: Odd Integers Subsemiheap Witness -/

section LocalOddSubsemiheap

attribute [local instance] Int.addSemiheap

/-- Subsemiheap of `Int.addSemiheap` consisting of all odd integers `{2k + 1 | k : ℤ}`. -/
@[expose]
def intOddSubsemiheap : Subsemiheap ℤ where
  carrier := { n : ℤ | Odd n }
  br_mem' := by
    rintro a b c ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ ⟨k₃, rfl⟩
    refine ⟨k₁ + k₂ + k₃ + 1, ?_⟩
    rw [Int.addSemiheap_br]; omega

@[simp, grind =]
theorem mem_intOddSubsemiheap_iff {n : ℤ} : n ∈ intOddSubsemiheap ↔ Odd n := Iff.rfl

/-- Characterization of membership in `intOddSubsemiheap` via `2 * k + 1`. -/
theorem mem_intOddSubsemiheap_iff_exists {n : ℤ} :
    n ∈ intOddSubsemiheap ↔ ∃ k : ℤ, n = 2 * k + 1 := Iff.rfl

/-- Evaluation of the ternary bracket on `intOddSubsemiheap` as integer addition. -/
theorem intOddSubsemiheap_br (a b c : intOddSubsemiheap) :
    ((Ternar.br a b c : intOddSubsemiheap) : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := rfl

/-- `intOddSubsemiheap` is an abelian semiheap. -/
theorem intOddSubsemiheap_isAbelian : Semiheap.IsAbelian intOddSubsemiheap :=
  Semiheap.IsAbelian.of_injective (f := Subsemiheap.subtype intOddSubsemiheap) Subtype.val_injective
    (h := Int.isAbelian_addSemiheap)

/-- Negation on `intOddSubsemiheap`, sending `a` to `-a`. -/
@[expose]
def intOddSubsemiheap_neg (a : intOddSubsemiheap) : intOddSubsemiheap :=
  ⟨-(a : ℤ), by
    obtain ⟨k, hk⟩ := (mem_intOddSubsemiheap_iff_exists).1 a.2
    exact ⟨-k - 1, by omega⟩⟩

@[simp, grind =]
theorem coe_intOddSubsemiheap_neg (a : intOddSubsemiheap) :
    ((intOddSubsemiheap_neg a : intOddSubsemiheap) : ℤ) = -(a : ℤ) := rfl

/-- No odd integer is a left biunit in `intOddSubsemiheap`. -/
theorem intOddSubsemiheap_not_isLeftBiunit (a : intOddSubsemiheap) :
    ¬ Semiheap.IsLeftBiunit a := by
  intro ha
  have h1 := congrArg Subtype.val (ha a)
  rw [intOddSubsemiheap_br] at h1
  obtain ⟨k, hk⟩ := (mem_intOddSubsemiheap_iff_exists).1 a.2; omega

/-- No odd integer is a right biunit in `intOddSubsemiheap`. -/
theorem intOddSubsemiheap_not_isRightBiunit (a : intOddSubsemiheap) :
    ¬ Semiheap.IsRightBiunit a := by
  intro ha
  have h1 := congrArg Subtype.val (ha a)
  rw [intOddSubsemiheap_br] at h1
  obtain ⟨k, hk⟩ := (mem_intOddSubsemiheap_iff_exists).1 a.2; omega

/-- No odd integer is a biunit in `intOddSubsemiheap`. -/
theorem intOddSubsemiheap_not_isBiunit (a : intOddSubsemiheap) : ¬ Semiheap.IsBiunit a :=
  fun ha ↦ intOddSubsemiheap_not_isLeftBiunit a ha.1

/-- For every `a : intOddSubsemiheap`, `(a, -a)` is a two-sided biunit pair. -/
theorem intOddSubsemiheap_isBiunitPair_neg (a : intOddSubsemiheap) :
    IsBiunitPair a (intOddSubsemiheap_neg a) := by
  refine ⟨fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · rw [intOddSubsemiheap_br, coe_intOddSubsemiheap_neg]; omega
  · rw [intOddSubsemiheap_br, coe_intOddSubsemiheap_neg]; omega

/-- `intOddSubsemiheap` is nontrivial (`1 ≠ 3`). -/
theorem intOddSubsemiheap_nontrivial : Nontrivial intOddSubsemiheap :=
  ⟨⟨⟨1, ⟨0, rfl⟩⟩, ⟨3, ⟨1, rfl⟩⟩, by decide⟩⟩

end LocalOddSubsemiheap

/-! ### Section 3: Cubic Matrices and Semiring Discrepancy -/

namespace CubicMatrix

private lemma sum_pull_3 {R : Type*} [AddCommMonoid R] {N : ℕ}
    (f : Fin N → Fin N → Fin N → R) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_pull_4 {R : Type*} [AddCommMonoid R] {N : ℕ}
    (f : Fin N → Fin N → Fin N → Fin N → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d :=
  (Finset.sum_congr rfl fun a _ ↦ sum_pull_3 (f a)).trans Finset.sum_comm

private lemma sum_swap_3_blocks {R : Type*} [AddCommMonoid R] {N : ℕ}
    (f : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g) =
      ∑ d, ∑ e, ∑ g, ∑ a, ∑ b, ∑ c, f a b c d e g := by
  rw [sum_pull_4]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [sum_pull_4]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact sum_pull_4 (fun a b c g ↦ f a b c d e g)

private lemma sum_swap_5_outer {R : Type*} [AddCommMonoid R] {N : ℕ}
    (f : Fin N → Fin N → Fin N → Fin N → Fin N → R) :
    (∑ q₁, ∑ r₁, ∑ p₂, ∑ q₂, ∑ r₂, f q₁ r₁ p₂ q₂ r₂) =
      ∑ q₂, ∑ r₂, ∑ p₂, ∑ q₁, ∑ r₁, f q₁ r₁ p₂ q₂ r₂ := by
  rw [sum_pull_3]
  have h1 : ∀ p₂ : Fin N,
      (∑ q₁, ∑ r₁, ∑ q₂, ∑ r₂, f q₁ r₁ p₂ q₂ r₂) =
        ∑ q₂, ∑ r₂, ∑ q₁, ∑ r₁, f q₁ r₁ p₂ q₂ r₂ := fun p₂ ↦ by
    rw [sum_pull_3]
    refine Finset.sum_congr rfl fun q₂ _ ↦ sum_pull_3 (fun q₁ r₁ r₂ ↦ f q₁ r₁ p₂ q₂ r₂)
  simp_rw [h1]
  exact (sum_pull_3 (fun q₂ r₂ p₂ ↦ ∑ q₁, ∑ r₁, f q₁ r₁ p₂ q₂ r₂)).symm

/-- Ternary fish-product bracket on `N × N × N` cubic matrices over a semiring `R`:
`[a, b, c]_{ijk} = ∑_{p, q, r} a_{ijp} * b_{qrp} * c_{qrk}`. -/
@[expose, instance_reducible]
def fishTernar (N : ℕ) (R : Type*) [Semiring R] :
    Ternar (Fin N → Fin N → Fin N → R) where
  br a b c i j k := ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, a i j p * b q r p * c q r k

/-- Evaluation of the ternary bracket on `CubicMatrix.fishTernar`. -/
theorem fishTernar_br (N : ℕ) (R : Type*) [Semiring R]
    (a b c : Fin N → Fin N → Fin N → R) (i j k : Fin N) :
    (fishTernar N R).br a b c i j k =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, a i j p * b q r p * c q r k := rfl

/-- Over any commutative semiring `R`, the cubic-matrix fish bracket forms a `Semiheap`. -/
@[expose, instance_reducible]
def fishSemiheap (N : ℕ) (R : Type*) [CommSemiring R] :
    Semiheap (Fin N → Fin N → Fin N → R) where
  toTernar := fishTernar N R
  br_assoc_left a b c d e := by
    funext i j k
    simp only [fishTernar_br, Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap_3_blocks]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    symm
    rw [sum_swap_5_outer]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
      Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
      Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [mul_left_comm, mul_comm]
  br_assoc_right a b c d e := by
    funext i j k
    simp only [fishTernar_br, Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap_3_blocks]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
      Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [mul_assoc]

/-- Evaluation of the ternary bracket on `CubicMatrix.fishSemiheap`. -/
theorem fishSemiheap_br (N : ℕ) (R : Type*) [CommSemiring R]
    (a b c : Fin N → Fin N → Fin N → R) (i j k : Fin N) :
    (fishSemiheap N R).br a b c i j k =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, a i j p * b q r p * c q r k := rfl

/-- Special cubic matrix `I_{ijk} = δ_{ijk}` generalizing the identity matrix. -/
@[expose]
def eyeI (N : ℕ) (R : Type*) [Semiring R] : Fin N → Fin N → Fin N → R :=
  fun i j k ↦ if i = j ∧ j = k then 1 else 0

/-- Evaluation of `CubicMatrix.eyeI`. -/
theorem eyeI_apply (N : ℕ) (R : Type*) [Semiring R] (i j k : Fin N) :
    eyeI N R i j k = if i = j ∧ j = k then 1 else 0 := rfl

/-- Special cubic matrix `ι_{ijk} = δ_{ik}` paired with `CubicMatrix.eyeI`. -/
@[expose]
def iota (N : ℕ) (R : Type*) [Semiring R] : Fin N → Fin N → Fin N → R :=
  fun i _ k ↦ if i = k then 1 else 0

/-- Evaluation of `CubicMatrix.iota`. -/
theorem iota_apply (N : ℕ) (R : Type*) [Semiring R] (i j k : Fin N) :
    iota N R i j k = if i = k then 1 else 0 := rfl

section LocalFish

attribute [local instance] fishSemiheap

/-- In `CubicMatrix.fishSemiheap N R` over a commutative semiring `R`, `(eyeI, iota)` is a right
biunit pair (`[a, eyeI, iota] = a`). -/
theorem isRightBiunitPair_eyeI_iota (N : ℕ) (R : Type*) [CommSemiring R] :
    IsRightBiunitPair (eyeI N R) (iota N R) := by
  intro a; funext i j k; rw [fishSemiheap_br]
  have hp : ∀ p : Fin N,
      (∑ q : Fin N, ∑ r : Fin N, a i j p * eyeI N R q r p * iota N R q r k) =
        if p = k then a i j p else 0 := by
    intro p
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p]
      · simp [eyeI_apply, iota_apply]
      · intro r _ hrp; simp [eyeI_apply, hrp]
      · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))
    · intro q _ hqp
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : ¬ (q = r ∧ r = p) := fun ⟨hqr, hrp⟩ ↦ hqp (hqr.trans hrp)
      simp [eyeI_apply, hne]
    · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))
  simp_rw [hp]; simp

/-- In `CubicMatrix.fishSemiheap N R` over a commutative semiring `R`, `(iota, eyeI)` is a right
biunit pair (`[a, iota, eyeI] = a`). -/
theorem isRightBiunitPair_iota_eyeI (N : ℕ) (R : Type*) [CommSemiring R] :
    IsRightBiunitPair (iota N R) (eyeI N R) := by
  intro a; funext i j k; rw [fishSemiheap_br]
  have hp : ∀ p : Fin N,
      (∑ q : Fin N, ∑ r : Fin N, a i j p * iota N R q r p * eyeI N R q r k) =
        if k = p then a i j p else 0 := by
    intro p
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [eyeI_apply, iota_apply]
      · intro r _ hrk; simp [eyeI_apply, Ne.symm hrk]
      · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
    · intro q _ hqk
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : ¬ (q = r ∧ r = k) := fun ⟨hqr, hrk⟩ ↦ hqk (hqr.trans hrk)
      simp [eyeI_apply, hne]
    · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
  simp_rw [hp]; simp

/-- For `N ≥ 2` and nontrivial commutative semiring `R`, `(eyeI, iota)` is not a left biunit
pair in `CubicMatrix.fishSemiheap N R`. -/
theorem not_isLeftBiunitPair_eyeI_iota {N : ℕ} (hN : 2 ≤ N) (R : Type*) [CommSemiring R]
    [Nontrivial R] : ¬ IsLeftBiunitPair (eyeI N R) (iota N R) := by
  intro hl
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by have hval : (0 : ℕ) = 1 := congrArg Fin.val heq; omega
  have hval := congrArg (fun M : Fin N → Fin N → Fin N → R ↦ M i₀ i₁ i₀) (hl (iota N R))
  rw [fishSemiheap_br] at hval
  have hzero : (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
      eyeI N R i₀ i₁ p * iota N R q r p * iota N R q r i₀) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
      Finset.sum_eq_zero fun r _ ↦ by simp [eyeI_apply, hne]
  rw [hzero, iota_apply] at hval
  simp only [↓reduceIte] at hval
  exact zero_ne_one hval

end LocalFish

private def matE00 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def matE01 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Counterexample showing `CubicMatrix.fishTernar` fails left skew-associativity over general
noncommutative semirings even at `N = 1`, witnessed by `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem erratum_fishTernar_not_semiheap :
    ¬ ∃ s : Semiheap (Fin 1 → Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℤ),
      s.toTernar = fishTernar 1 (Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨s, hs⟩
  let constM : Matrix (Fin 2) (Fin 2) ℤ →
      (Fin 1 → Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℤ) := fun X _ _ _ ↦ X
  have hbr : ∀ a b c : Fin 1 → Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℤ,
      @Ternar.br _ s.toTernar a b c 0 0 0 = a 0 0 0 * b 0 0 0 * c 0 0 0 := by
    intro a b c; rw [hs, fishTernar_br]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hassoc := congrArg (fun M : Fin 1 → Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0 0)
    (s.br_assoc_left (constM 1) (constM matE00) (constM matE01) (constM 1) (constM 1))
  change @Ternar.br _ s.toTernar
      (@Ternar.br _ s.toTernar (constM 1) (constM matE00) (constM matE01))
      (constM 1) (constM 1) 0 0 0 =
    @Ternar.br _ s.toTernar (constM 1)
      (@Ternar.br _ s.toTernar (constM 1) (constM matE01) (constM matE00))
      (constM 1) 0 0 0 at hassoc
  simp only [hbr, constM, one_mul, mul_one] at hassoc
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hassoc
  simp only [matE00, matE01, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
    at h01
  exact absurd h01 (by decide)

end CubicMatrix

/-! ### Section 4: Fundamental Properties of Biunit Pairs -/

section BiunitPairProps

variable {S : Type*} [Semiheap S]

/-- If `(a, b)` is a left biunit pair in a semiheap `S`, then `(b, a)` is also a left biunit
pair. -/
theorem IsLeftBiunitPair.symm {a b : S} (h : IsLeftBiunitPair a b) : IsLeftBiunitPair b a := by
  intro x
  calc Ternar.br b a x
    _ = Ternar.br (Ternar.br a b b) a x := by rw [h b]
    _ = Ternar.br a (Ternar.br a b b) x := Semiheap.br_assoc_left a b b a x
    _ = Ternar.br a b x := by rw [h b]
    _ = x := h x

/-- Symmetry of `IsLeftBiunitPair` in a semiheap. -/
theorem isLeftBiunitPair_comm (a b : S) : IsLeftBiunitPair a b ↔ IsLeftBiunitPair b a :=
  ⟨IsLeftBiunitPair.symm, IsLeftBiunitPair.symm⟩

/-- If `(a, b)` is a right biunit pair in a semiheap `S`, then `(b, a)` is also a right biunit
pair. -/
theorem IsRightBiunitPair.symm {a b : S} (h : IsRightBiunitPair a b) : IsRightBiunitPair b a := by
  intro x
  calc Ternar.br x b a
    _ = Ternar.br x b (Ternar.br a a b) := by rw [h a]
    _ = Ternar.br x (Ternar.br a a b) b := (Semiheap.br_assoc_mid_right x b a a b).symm
    _ = Ternar.br x a b := by rw [h a]
    _ = x := h x

/-- Symmetry of `IsRightBiunitPair` in a semiheap. -/
theorem isRightBiunitPair_comm (a b : S) : IsRightBiunitPair a b ↔ IsRightBiunitPair b a :=
  ⟨IsRightBiunitPair.symm, IsRightBiunitPair.symm⟩

/-- If `(a, b)` is a biunit pair in a semiheap `S`, then `(b, a)` is also a biunit pair. -/
theorem IsBiunitPair.symm {a b : S} (h : IsBiunitPair a b) : IsBiunitPair b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- Symmetry of `IsBiunitPair` in a semiheap. -/
theorem isBiunitPair_comm (a b : S) : IsBiunitPair a b ↔ IsBiunitPair b a :=
  ⟨IsBiunitPair.symm, IsBiunitPair.symm⟩

/-- In an abelian semiheap, left biunit pairs coincide with right biunit pairs. -/
theorem isLeftBiunitPair_iff_isRightBiunitPair [Semiheap.IsAbelian S] (a b : S) :
    IsLeftBiunitPair a b ↔ IsRightBiunitPair a b :=
  (isLeftBiunitPair_iff_isRightBiunitPair_swap a b).trans (isRightBiunitPair_comm b a)

/-- In an abelian semiheap, two-sided biunit pairs coincide with left biunit pairs. -/
theorem isBiunitPair_iff_isLeftBiunitPair [Semiheap.IsAbelian S] (a b : S) :
    IsBiunitPair a b ↔ IsLeftBiunitPair a b :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (isLeftBiunitPair_iff_isRightBiunitPair a b).1 h⟩⟩

/-- In an abelian semiheap, two-sided biunit pairs coincide with right biunit pairs. -/
theorem isBiunitPair_iff_isRightBiunitPair [Semiheap.IsAbelian S] (a b : S) :
    IsBiunitPair a b ↔ IsRightBiunitPair a b :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(isLeftBiunitPair_iff_isRightBiunitPair a b).2 h, h⟩⟩

/-- Uniqueness of the partner in a biunit pair: if both `(a, b)` and `(a, b')` are biunit pairs,
then `b = b'`. -/
theorem IsBiunitPair.eq_of_left {a b b' : S} (hb : IsBiunitPair a b) (hb' : IsBiunitPair a b') :
    b = b' := by
  calc b
    _ = Ternar.br a b b := (hb.1 b).symm
    _ = Ternar.br a (Ternar.br a b' b) b := by rw [hb'.1 b]
    _ = Ternar.br (Ternar.br a b b') a b := (Semiheap.br_assoc_left a b b' a b).symm
    _ = Ternar.br b' a b := by rw [hb.1 b']
    _ = b' := hb.2 b'

/-- Symmetric uniqueness of the partner in a biunit pair: if both `(a, b)` and `(a', b)` are
biunit pairs, then `a = a'`. -/
theorem IsBiunitPair.eq_of_right {a a' b : S} (ha : IsBiunitPair a b) (ha' : IsBiunitPair a' b) :
    a = a' :=
  ha.symm.eq_of_left ha'.symm

/-- If `a : S` belongs to some biunit pair `(a, b)`, then `b` is uniquely determined. -/
theorem IsBiunitPair.existsUnique_of_exists {a : S} (h : ∃ b : S, IsBiunitPair a b) :
    ∃! b : S, IsBiunitPair a b := by
  obtain ⟨b, hb⟩ := h; exact ⟨b, hb, fun b' hb' ↦ (hb.eq_of_left hb').symm⟩

/-- If `(a, b)` is a left biunit pair and `b` is a right biunit, then `a` is a left biunit. -/
theorem IsLeftBiunitPair.isLeftBiunit_of_isRightBiunit {a b : S} (hab : IsLeftBiunitPair a b)
    (hb : Semiheap.IsRightBiunit b) : Semiheap.IsLeftBiunit a := by
  intro x
  have hba : IsLeftBiunitPair b a := hab.symm
  calc Ternar.br a a x
    _ = Ternar.br a (Ternar.br a b b) x := by rw [hb a]
    _ = Ternar.br a b (Ternar.br b a x) := Semiheap.br_assoc_mid_right a b b a x
    _ = Ternar.br a b x := by rw [hba x]
    _ = x := hab x

/-- If `(a, b)` is a right biunit pair and `b` is a left biunit, then `a` is a right biunit. -/
theorem IsRightBiunitPair.isRightBiunit_of_isLeftBiunit {a b : S} (hab : IsRightBiunitPair a b)
    (hb : Semiheap.IsLeftBiunit b) : Semiheap.IsRightBiunit a := by
  intro x
  have hba : IsRightBiunitPair b a := hab.symm
  calc Ternar.br x a a
    _ = Ternar.br x (Ternar.br b b a) a := by rw [hb a]
    _ = Ternar.br (Ternar.br x a b) b a := (Semiheap.br_assoc_left x a b b a).symm
    _ = Ternar.br x b a := by rw [hab x]
    _ = x := hba x

/-- If `(a, b)` is a left biunit pair and `b` is a right biunit, then `a = b`. -/
theorem IsLeftBiunitPair.eq_of_isRightBiunit {a b : S} (hab : IsLeftBiunitPair a b)
    (hb : Semiheap.IsRightBiunit b) : a = b :=
  (hb a).symm.trans (hab b)

/-- If `(a, b)` is a right biunit pair and `b` is a left biunit, then `a = b`. -/
theorem IsRightBiunitPair.eq_of_isLeftBiunit {a b : S} (hab : IsRightBiunitPair a b)
    (hb : Semiheap.IsLeftBiunit b) : a = b :=
  (hb a).symm.trans (hab.symm b)

end BiunitPairProps

/-! ### Section 5: Warp Invariance of Biunit Pairs and `H(ℤ)` vs. `H(ℤ₀)` -/

section WarpInvariance

/-- If `(a, b)` is a biunit pair in a semiheap `S` and `φ : S ≃ S` is a bijective warp with
`φ c = b`, then `(a, c)` is a biunit pair in the `φ`-twisted semiheap `S_φ`. -/
theorem IsBiunitPair.twist {S : Type*} [Semiheap S] {φ : S ≃ S} (hφ : IsWarp (φ : S → S))
    {a b c : S} (hab : IsBiunitPair a b) (hc : φ c = b) :
    @IsBiunitPair S hφ.toSemiheap.toTernar a c := by
  refine ⟨fun x ↦ ?_, fun x ↦ φ.injective ?_⟩
  · rw [hφ.toSemiheap_br, hc]; exact hab.1 x
  · rw [hφ.toSemiheap_br, hφ x a c, hc]; exact hab.2 (φ x)

/-- If `(a, b)` is a biunit pair in a semiheap `S` and `φ : S ≃ S` is a bijective warp, then
`(a, φ⁻¹ b)` is a biunit pair in `S_φ`. -/
theorem IsBiunitPair.twist_symm {S : Type*} [Semiheap S] {φ : S ≃ S} (hφ : IsWarp (φ : S → S))
    {a b : S} (hab : IsBiunitPair a b) :
    @IsBiunitPair S hφ.toSemiheap.toTernar a (φ.symm b) :=
  hab.twist hφ (φ.apply_symm_apply b)

/-- Existence of a biunit pair is preserved across a single `WarpStep`. -/
theorem WarpStep.exists_isBiunitPair {S : Type*} {s₁ s₂ : Semiheap S} (h : WarpStep s₁ s₂) :
    (∃ a b : S, @IsBiunitPair S s₁.toTernar a b) →
      ∃ a b : S, @IsBiunitPair S s₂.toTernar a b := by
  rintro ⟨a, b, hab⟩
  rcases h with ⟨φ, hφ, rfl⟩
  exact ⟨a, φ.symm b, @IsBiunitPair.twist_symm S s₁ φ hφ a b hab⟩

/-- Existence of a biunit pair is preserved under warp equivalence (`WarpEquiv`). -/
theorem WarpEquiv.exists_isBiunitPair {S : Type*} {s₁ s₂ : Semiheap S} (h : WarpEquiv s₁ s₂) :
    (∃ a b : S, @IsBiunitPair S s₁.toTernar a b) →
      ∃ a b : S, @IsBiunitPair S s₂.toTernar a b := by
  intro hex
  induction h with
  | refl => exact hex
  | @tail b c _ hbc ih => exact hbc.exists_isBiunitPair ih

end WarpInvariance

/-- Trivial zero semiheap structure `H(ℤ₀)` on `ℤ` given by `⁅a, b, c⁆ = 0`. -/
@[expose, instance_reducible]
def intZeroSemiheap : Semiheap ℤ where
  br _ _ _ := 0
  br_assoc_left _ _ _ _ _ := rfl
  br_assoc_right _ _ _ _ _ := rfl

/-- Evaluation of the ternary bracket on `intZeroSemiheap`. -/
theorem intZeroSemiheap_br (a b c : ℤ) :
    @Ternar.br ℤ intZeroSemiheap.toTernar a b c = 0 := rfl

/-- Every `(a, a)` is a biunit pair in `Int.subAddHeap`. -/
theorem int_subAddHeap_isBiunitPair (a : ℤ) :
    @IsBiunitPair ℤ Int.subAddHeap.toTernar a a :=
  (@Heap.isBiunit ℤ Int.subAddHeap a)

/-- `intZeroSemiheap` admits no left (or two-sided) biunit pair. -/
theorem intZeroSemiheap_no_biunitPair (a b : ℤ) :
    ¬ @IsBiunitPair ℤ intZeroSemiheap.toTernar a b := by
  intro hab; have h1 := hab.1 1; rw [intZeroSemiheap_br] at h1; omega

/-- The heap `Int.subAddHeap` (`H(ℤ)`) and the zero semiheap `intZeroSemiheap` (`H(ℤ₀)`) are
not warp equivalent. -/
theorem not_warpEquiv_subAddHeap_zeroSemiheap :
    ¬ WarpEquiv Int.subAddHeap.toSemiheap intZeroSemiheap := by
  intro hw
  obtain ⟨a, b, hab⟩ := hw.exists_isBiunitPair ⟨0, 0, int_subAddHeap_isBiunitPair 0⟩
  exact intZeroSemiheap_no_biunitPair a b hab

end Papers.arxiv_2209_07203
