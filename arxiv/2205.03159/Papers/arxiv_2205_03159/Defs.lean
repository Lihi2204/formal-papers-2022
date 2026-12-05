module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C Paulson, "Wetzel: Formalisation
   of an Undecidable Problem Linked to the Continuum Hypothesis", arXiv:2205.03159,
   https://arxiv.org/abs/2205.03159, DOI: https://doi.org/10.1007/978-3-031-16681-5_6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Cardinality

/-!
# Core Definitions for Wetzel's Problem and the Continuum Hypothesis

This module defines Wetzel's property `P₀` (`IsWetzel`, `main.tex:56-57, 226-230`), establishes
equivalent cardinality formulations of the Continuum Hypothesis `𝔠 = ℵ₁` (`main.tex:64-67,
235, 290, 346, 546`) directly on `Mathlib`'s canonical `Cardinal.continuum` and `Cardinal.aleph 1`,
and provides non-degenerate witnesses for `IsWetzel`.

## Main definitions

* `Papers.arxiv_2205_03159.IsWetzel`: A set `F : Set (ℂ → ℂ)` of everywhere-analytic complex
  functions such that `{f z | f ∈ F}` is countable for every `z : ℂ`.

## Main results

* `isWetzel_iff_differentiable`: Equivalence between entire analyticity and global complex
  differentiability in `IsWetzel`.
* `continuum_eq_aleph_one_iff_two_pow`, `continuum_eq_aleph_one_iff_mk_real`,
  `continuum_eq_aleph_one_iff_mk_complex`, `continuum_eq_aleph_one_iff_no_intermediate`,
  `continuum_ne_aleph_one_iff`: Equivalent formulations of the Continuum Hypothesis `𝔠 = ℵ₁` from
  Section 1 (`main.tex:64-67`) and Sections 3–4 (`main.tex:235, 290, 346, 546`).
* `isWetzel_monomials`, `infinite_monomials`, `not_isWetzel_consts`: Non-degenerate positive and
  negative witnesses for `IsWetzel`.
-/

public section

namespace Papers.arxiv_2205_03159

open scoped Cardinal

/-- Wetzel's property `P₀` (`main.tex:56-57, 228-229`): `F` is a family of entire analytic
functions `ℂ → ℂ` such that for every `z : ℂ`, the set of values `{f z | f ∈ F}` is countable. -/
@[expose] def IsWetzel (F : Set (ℂ → ℂ)) : Prop :=
  (∀ f ∈ F, AnalyticOnNhd ℂ f Set.univ) ∧ ∀ z : ℂ, ((fun f : ℂ → ℂ ↦ f z) '' F).Countable

/-- Expansion of `IsWetzel` into its two defining conditions. -/
theorem isWetzel_iff {F : Set (ℂ → ℂ)} :
    IsWetzel F ↔
      (∀ f ∈ F, AnalyticOnNhd ℂ f Set.univ) ∧ ∀ z : ℂ, ((fun f : ℂ → ℂ ↦ f z) '' F).Countable :=
  Iff.rfl

/-- Every function in a Wetzel family is analytic on all of `ℂ`. -/
theorem IsWetzel.analyticOnNhd {F : Set (ℂ → ℂ)} (hF : IsWetzel F) {f : ℂ → ℂ} (hf : f ∈ F) :
    AnalyticOnNhd ℂ f Set.univ :=
  hF.1 f hf

/-- Every function in a Wetzel family is globally complex differentiable. -/
theorem IsWetzel.differentiable {F : Set (ℂ → ℂ)} (hF : IsWetzel F) {f : ℂ → ℂ} (hf : f ∈ F) :
    Differentiable ℂ f :=
  differentiableOn_univ.mp (hF.1 f hf).differentiableOn

/-- For every `z : ℂ`, a Wetzel family takes only countably many values at `z`. -/
theorem IsWetzel.countable_eval {F : Set (ℂ → ℂ)} (hF : IsWetzel F) (z : ℂ) :
    ((fun f : ℂ → ℂ ↦ f z) '' F).Countable :=
  hF.2 z

/-- Subfamilies of a Wetzel family are Wetzel families. -/
theorem IsWetzel.mono {F G : Set (ℂ → ℂ)} (hF : IsWetzel F) (hGF : G ⊆ F) : IsWetzel G :=
  ⟨fun f hf ↦ hF.1 f (hGF hf), fun z ↦ (hF.2 z).mono (Set.image_mono hGF)⟩

/-- The empty family satisfies Wetzel's property. -/
@[simp]
theorem isWetzel_empty : IsWetzel ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ ↦ by simp⟩

/-- Any countable family of entire analytic functions satisfies Wetzel's property. -/
theorem isWetzel_of_countable {F : Set (ℂ → ℂ)} (hF : F.Countable)
    (hA : ∀ f ∈ F, AnalyticOnNhd ℂ f Set.univ) : IsWetzel F :=
  ⟨hA, fun z ↦ hF.image (fun f : ℂ → ℂ ↦ f z)⟩

/-- Equivalent formulation of `IsWetzel` using global complex differentiability `Differentiable ℂ`
in place of `AnalyticOnNhd ℂ · Set.univ`. -/
theorem isWetzel_iff_differentiable {F : Set (ℂ → ℂ)} :
    IsWetzel F ↔
      (∀ f ∈ F, Differentiable ℂ f) ∧ ∀ z : ℂ, ((fun f : ℂ → ℂ ↦ f z) '' F).Countable := by
  refine and_congr_left' (forall₂_congr fun f _ ↦ ?_)
  rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_univ, differentiableOn_univ]

/-- Symbolic form `2 ^ ℵ₀ = ℵ₁` of the Continuum Hypothesis `𝔠 = ℵ₁` (`main.tex:65`). -/
theorem continuum_eq_aleph_one_iff_two_pow :
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ↔ (2 : Cardinal.{0}) ^ ℵ₀ = ℵ₁ := by
  rw [Cardinal.two_power_aleph0]

/-- Real-line cardinality form `#ℝ = ℵ₁` of the Continuum Hypothesis (`main.tex:64-67`). -/
theorem continuum_eq_aleph_one_iff_mk_real :
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ↔ Cardinal.mk ℝ = ℵ₁ := by
  rw [Cardinal.mk_real]

/-- Complex-plane cardinality form `#ℂ = ℵ₁` of the Continuum Hypothesis (`main.tex:290`). -/
theorem continuum_eq_aleph_one_iff_mk_complex :
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ↔ Cardinal.mk ℂ = ℵ₁ := by
  rw [Cardinal.mk_complex]

/-- Universe invariance of `𝔠 = ℵ₁` across arbitrary universe levels `u`. -/
theorem continuum_eq_aleph_one_iff_universe.{u} :
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ↔
      (Cardinal.continuum.{u} = Cardinal.aleph.{u} 1) := by
  have h := @Cardinal.lift_inj.{0, u} Cardinal.continuum.{0} (Cardinal.aleph.{0} 1)
  rw [Cardinal.lift_continuum, Cardinal.lift_aleph, Ordinal.lift_one] at h
  exact h.symm

/-- No-intermediate-cardinal formulation of the Continuum Hypothesis (`main.tex:64, 67`):
`𝔠 = ℵ₁` holds iff there is no cardinality strictly between `ℵ₀` and `𝔠`. -/
theorem continuum_eq_aleph_one_iff_no_intermediate :
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ↔
      ¬ ∃ c : Cardinal.{0}, ℵ₀ < c ∧ c < 𝔠 := by
  constructor
  · rintro hCH ⟨c, h0c, hc⟩
    have h1c : ℵ₁ ≤ c := Cardinal.aleph_one_le_iff.mpr h0c
    exact not_lt_of_ge (hCH ▸ h1c) hc
  · intro hno
    apply le_antisymm _ Cardinal.aleph_one_le_continuum
    by_contra hlt
    exact hno ⟨ℵ₁, Cardinal.aleph0_lt_aleph_one, not_le.mp hlt⟩

/-- Equivalence between `𝔠 ≠ ℵ₁` and the strict inequality `ℵ₁ < 𝔠` used in Section 3
(`main.tex:235`). -/
theorem continuum_ne_aleph_one_iff :
    (Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 1) ↔ (ℵ₁ : Cardinal.{0}) < 𝔠 := by
  constructor
  · intro hne
    exact lt_of_le_of_ne Cardinal.aleph_one_le_continuum (Ne.symm hne)
  · intro hlt hEq
    exact hlt.ne hEq.symm

/-! ### Non-degenerate witnesses for `IsWetzel` -/

/-- The family of complex monomials `{z ↦ z ^ n | n : ℕ}` satisfies Wetzel's property. -/
theorem isWetzel_monomials :
    IsWetzel (Set.range fun n : ℕ ↦ fun z : ℂ ↦ z ^ n) := by
  refine isWetzel_of_countable (Set.countable_range _) ?_
  rintro _ ⟨n, rfl⟩
  rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_univ, differentiableOn_univ]
  exact differentiable_id.pow n

/-- The monomial family `{z ↦ z ^ n | n : ℕ}` is infinite (non-degenerate witness). -/
theorem infinite_monomials :
    (Set.range fun n : ℕ ↦ fun z : ℂ ↦ z ^ n).Infinite := by
  refine Set.infinite_range_of_injective fun m n hEq ↦ ?_
  have h2 : (2 : ℂ) ^ m = (2 : ℂ) ^ n := congrFun hEq (2 : ℂ)
  have hnat : ((2 ^ m : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by simpa using h2
  have hpow : 2 ^ m = 2 ^ n := Nat.cast_injective hnat
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow

/-- The family of all complex constant functions does not satisfy Wetzel's property (sharpness
witness showing the pointwise countability condition is nontrivial even for entire functions). -/
theorem not_isWetzel_consts :
    ¬ IsWetzel (Set.range fun c : ℂ ↦ fun _ : ℂ ↦ c) := by
  intro hW
  have hcount : ((fun f : ℂ → ℂ ↦ f 0) '' Set.range fun c : ℂ ↦ fun _ : ℂ ↦ c).Countable :=
    hW.countable_eval 0
  have huniv : ((fun f : ℂ → ℂ ↦ f 0) '' Set.range fun c : ℂ ↦ fun _ : ℂ ↦ c) = Set.univ := by
    ext c
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨c, rfl⟩
  rw [huniv] at hcount
  exact not_countable_complex hcount

end Papers.arxiv_2205_03159

end
