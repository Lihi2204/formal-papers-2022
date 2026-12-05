module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14964.Extension

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Data.EReal.Operations

/-!
# Section 5: `S`-Integrals, Riesz Decomposition, and Daniell Extension

This module formalizes Section 5 (`S-Integral`) of Adriaan de Clercq, *The Daniell Integral:
Integration without measure* (`arXiv:2211.14964v1`), under standard Lean axioms:

* The nonnegative subcone `T₀⁺` (`nonnegSubcone`), `S`-integrals (`IsSIntegral`), and the
  inclusion of `I`-integrals into `S`-integrals (`IsIIntegral.isSIntegral`).
* The positive variation `P : T₀⁺ → ℝ` (`posVarSet`, `posVarCone`), its boundedness and
  nonnegativity, and the positive part functional `S⁺ : T₀ → ℝ` (`posPartFunctional`), together
  with additivity (`posVarCone_add`), positive homogeneity (`posVarCone_smul`), difference
  invariance (`posPartFunctional_eq_sub_of_nonneg`), linearity (`posPartFunctional_add`,
  `posPartFunctional_smul`), decreasing order continuity (`posPartFunctional_tendsto_zero_of_dec`),
  and the `I`-integral theorem for `S⁺` (`isIIntegral_posPartFunctional`).
* The Riesz decomposition `S = S⁺ - S⁻` and modulus `|S| = S⁺ + S⁻` (`negPartFunctional`,
  `modFunctional`, `riesz_decomp_sub`, `isIIntegral_negPartFunctional`,
  `isIIntegral_modFunctional`).
* Additivity of monotone extensions on `T₁` (`seqIntegral_modFunctional_eq_add`), sharp upper
  integral additivity and `{⊤, ⊥}` counterexample (`upperIntegral_add_le_modFunctional`,
  `upperIntegral_erealAdd_le_modFunctional`, `upperIntegral_modFunctional_eq_top_of_eq_top`,
  `upperIntegral_modFunctional_eq_add`, `exists_counterexample_lemma_modlemma`), coincidence of
  integrable classes `ℒ₊ ∩ ℒ₋ = ℒ` (`mem_integrableClass_modFunctional_iff`,
  `daniellIntegral_modFunctional_eq_add`, `integrableClass_posPart_inter_negPart_eq`), and the
  Daniell extension `𝒮 : ℒ → ℝ` of an `S`-integral (`extendedSIntegral`,
  `extendedSIntegral_of_mem`, `isSIntegral_extendedSIntegral`).

## Main declarations

* `Papers.«arxiv-2211.14964».nonnegSubcone`, `Papers.«arxiv-2211.14964».IsSIntegral`,
  `Papers.«arxiv-2211.14964».IsIIntegral.isSIntegral`
* `Papers.«arxiv-2211.14964».posVarSet`, `Papers.«arxiv-2211.14964».posVarCone`,
  `Papers.«arxiv-2211.14964».posPartFunctional`,
  `Papers.«arxiv-2211.14964».isIIntegral_posPartFunctional`
* `Papers.«arxiv-2211.14964».negPartFunctional`, `Papers.«arxiv-2211.14964».modFunctional`,
  `Papers.«arxiv-2211.14964».isIIntegral_negPartFunctional`,
  `Papers.«arxiv-2211.14964».isIIntegral_modFunctional`
* `Papers.«arxiv-2211.14964».seqIntegral_modFunctional_eq_add`,
  `Papers.«arxiv-2211.14964».upperIntegral_modFunctional_eq_add`,
  `Papers.«arxiv-2211.14964».exists_counterexample_lemma_modlemma`
* `Papers.«arxiv-2211.14964».mem_integrableClass_modFunctional_iff`,
  `Papers.«arxiv-2211.14964».integrableClass_posPart_inter_negPart_eq`,
  `Papers.«arxiv-2211.14964».extendedSIntegral`,
  `Papers.«arxiv-2211.14964».isSIntegral_extendedSIntegral`

## Source correspondence & errata

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 2382–2874):
  `\label{section:Sintegral}`, `\label{def:S-integral}`, `\label{def:pos_int}`,
  `\label{lemma:pos_additive}`, `\label{lemma:Slinear}`, `\label{remark:Spos_D3}`,
  `\label{def:riesz_decomp}`, `\label{prop:riesz_decomp}`, `\label{lemma:modlemma}`.
* Errata (`README.md#formalization-notes`): in `\label{lemma:modlemma}`, the upper-integral
  identity `\overline{I}_1(x) = \overline{I}_+(x) + \overline{I}_-(x)` requires excluding the
  ambiguous `{⊤, ⊥}` case on the right-hand side (`upperIntegral_modFunctional_eq_add`,
  `exists_counterexample_lemma_modlemma`), while `\overline{I}_+(x) + \overline{I}_-(x) ≤
  \overline{I}_1(x)` and `ℒ₊ ∩ ℒ₋ = ℒ` hold unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Set
open scoped Topology

/-! ### Private extended-real helpers -/

private theorem ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot =>
    induction a with
    | bot => exact le_rfl
    | coe s => linarith [EReal.coe_le_coe_iff.mp (h (s - 1) (EReal.bot_lt_coe _))]
    | top => exact absurd (h 0 (EReal.bot_lt_coe 0)) (not_le_of_gt (EReal.coe_lt_top 0))
  | coe s =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact absurd (h (s + 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.coe_lt_top _))
    | coe t =>
      refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      exact EReal.coe_le_coe_iff.mp (h (s + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

private theorem exists_lt_coe_add_eq {u₁ u₂ : EReal} {r : ℝ}
    (hamb : ¬((u₁ = ⊤ ∧ u₂ = ⊥) ∨ (u₁ = ⊥ ∧ u₂ = ⊤))) (hlt : u₁ + u₂ < (r : EReal)) :
    ∃ r₁ r₂ : ℝ, u₁ < (r₁ : EReal) ∧ u₂ < (r₂ : EReal) ∧ r₁ + r₂ = r := by
  induction u₁ <;> induction u₂
  · exact ⟨0, r, EReal.bot_lt_coe 0, EReal.bot_lt_coe r, zero_add r⟩
  · rename_i s₂; exact ⟨r - (s₂ + 1), s₂ + 1, EReal.bot_lt_coe _,
      EReal.coe_lt_coe_iff.mpr (by linarith), by ring⟩
  · exact absurd (.inr ⟨rfl, rfl⟩) hamb
  · rename_i s₁; exact ⟨s₁ + 1, r - (s₁ + 1), EReal.coe_lt_coe_iff.mpr (by linarith),
      EReal.bot_lt_coe _, by ring⟩
  · rename_i s₁ s₂
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
    exact ⟨s₁ + (r - (s₁ + s₂)) / 2, r - (s₁ + (r - (s₁ + s₂)) / 2),
      EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith), by ring⟩
  · simp at hlt
  · exact absurd (.inl ⟨rfl, rfl⟩) hamb
  · simp at hlt
  · simp at hlt

private theorem geom_half_sum_le (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) ≤ ε := by
  have heq : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), ε / 2 ^ (k + 1)) + ε / 2 ^ (m + 1) = ε := by
    intro m; induction m with
    | zero => rw [Finset.sum_range_one]; ring
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h2 : ε / 2 ^ (m + 1 + 1) + ε / 2 ^ (m + 1 + 1) = ε / 2 ^ (m + 1) := by
        rw [pow_succ]; ring
      linarith
  have hpos : 0 ≤ ε / 2 ^ (n + 1) := by positivity
  linarith [heq n]

private theorem fnAdd_nonneg {X : Type*} {x y : X → EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ fnAdd x y := by
  simpa using fnAdd_mono hx hy

/-! ### Nonnegative cone `T₀⁺` and `S`-integrals -/

/-- The nonnegative subcone `T₀⁺ = {x ∈ T₀ | 0 ≤ x}` of a class `T₀` of extended-real functions. -/
def nonnegSubcone {X : Type*} (T₀ : Set (X → EReal)) : Set (X → EReal) :=
  {x ∈ T₀ | 0 ≤ x}

theorem nonnegSubcone_def {X : Type*} (T₀ : Set (X → EReal)) :
    nonnegSubcone T₀ = {x ∈ T₀ | 0 ≤ x} := by rfl

@[simp, grind =] theorem mem_nonnegSubcone_iff {X : Type*} {T₀ : Set (X → EReal)}
    {x : X → EReal} :
    x ∈ nonnegSubcone T₀ ↔ x ∈ T₀ ∧ 0 ≤ x := by rfl

private abbrev mkNonneg {X : Type*} {T₀ : Set (X → EReal)}
    (x : X → EReal) (hx : x ∈ T₀) (h0 : 0 ≤ x) : nonnegSubcone T₀ :=
  ⟨x, mem_nonnegSubcone_iff.mpr ⟨hx, h0⟩⟩

/-- Closure of `T₀⁺` under pointwise addition `fnAdd`. -/
theorem nonnegSubcone_add_mem {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {x y : X → EReal}
    (hx : x ∈ nonnegSubcone T₀) (hy : y ∈ nonnegSubcone T₀) :
    fnAdd x y ∈ nonnegSubcone T₀ :=
  mem_nonnegSubcone_iff.mpr
    ⟨hT₀.add_mem (mem_nonnegSubcone_iff.mp hx).1 (mem_nonnegSubcone_iff.mp hy).1,
      fnAdd_nonneg (mem_nonnegSubcone_iff.mp hx).2 (mem_nonnegSubcone_iff.mp hy).2⟩

/-- Closure of `T₀⁺` under nonnegative scalar multiplication `fnSMul`. -/
theorem nonnegSubcone_smul_mem {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {c : ℝ} (hc : 0 ≤ c) {x : X → EReal}
    (hx : x ∈ nonnegSubcone T₀) :
    fnSMul c x ∈ nonnegSubcone T₀ :=
  mem_nonnegSubcone_iff.mpr
    ⟨hT₀.smul_mem c (mem_nonnegSubcone_iff.mp hx).1,
      fnSMul_nonneg_of_nonneg hc (mem_nonnegSubcone_iff.mp hx).2⟩

/-- An *`S`-integral* on `T₀` is a real-valued functional `S : T₀ → ℝ` satisfying linearity (S1),
decreasing order continuity at zero (S2), and domination `|S(x)| ≤ M(|x|)` by a monotone functional
`M : T₀⁺ → ℝ` (S3). -/
structure IsSIntegral {X : Type*} (T₀ : Set (X → EReal)) (S : T₀ → ℝ) : Prop where
  /-- (S1) Linearity under real linear combinations in `T₀`. -/
  map_linComb : ∀ (α β : ℝ) (x y : T₀)
    (h : fnAdd (fnSMul α x.1) (fnSMul β y.1) ∈ T₀),
    S ⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ = α * S x + β * S y
  /-- (S2) Order continuity at zero for decreasing sequences `(x_n) ↘ 0` in `T₀`. -/
  tendsto_zero_of_dec : ∀ (u : ℕ → T₀),
    TendstoDec (fun n ↦ (u n).1) 0 → Tendsto (fun n ↦ S (u n)) atTop (𝓝 0)
  /-- (S3) Domination `|S(x)| ≤ M(|x|)` by a monotone functional `M : T₀⁺ → ℝ`. -/
  exists_dom : ∃ M : nonnegSubcone T₀ → ℝ,
    (∀ φ ψ : nonnegSubcone T₀, φ.1 ≤ ψ.1 → M φ ≤ M ψ) ∧
      ∀ (x : T₀) (habs : fnAbs x.1 ∈ T₀),
        |S x| ≤ M ⟨fnAbs x.1, mem_nonnegSubcone_iff.mpr ⟨habs, fnAbs_nonneg x.1⟩⟩

namespace IsSIntegral

variable {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}

/-- An `S`-integral maps `0` to `0`. -/
theorem map_zero (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) :
    S ⟨0, hT₀.zero_mem⟩ = 0 := by
  have h := hS.map_linComb 0 0 ⟨0, hT₀.zero_mem⟩ ⟨0, hT₀.zero_mem⟩ (by simpa using hT₀.zero_mem)
  have heq : (⟨fnAdd (fnSMul 0 (0 : X → EReal)) (fnSMul 0 0),
      by simpa using hT₀.zero_mem⟩ : T₀) = ⟨0, hT₀.zero_mem⟩ := by ext t; simp
  rw [heq] at h; linarith

/-- Additivity of an `S`-integral on `T₀`. -/
theorem map_add (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) (x y : T₀) :
    S ⟨fnAdd x.1 y.1, hT₀.add_mem x.2 y.2⟩ = S x + S y := by
  have h := hS.map_linComb 1 1 x y (by simpa using hT₀.add_mem x.2 y.2)
  have heq : (⟨fnAdd (fnSMul 1 x.1) (fnSMul 1 y.1),
      by simpa using hT₀.add_mem x.2 y.2⟩ : T₀) = ⟨fnAdd x.1 y.1, hT₀.add_mem x.2 y.2⟩ := by
    ext t; simp
  rw [heq] at h; linarith

/-- Real scalar homogeneity of an `S`-integral on `T₀`. -/
theorem map_smul (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) (c : ℝ) (x : T₀) :
    S ⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ = c * S x := by
  have h := hS.map_linComb c 0 x ⟨0, hT₀.zero_mem⟩ (by simpa using hT₀.smul_mem c x.2)
  have heq : (⟨fnAdd (fnSMul c x.1) (fnSMul 0 0),
      by simpa using hT₀.smul_mem c x.2⟩ : T₀) = ⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ := by
    ext t; simp
  rw [heq] at h; linarith

/-- Negation invariance `S(-x) = -S(x)` of an `S`-integral on `T₀`. -/
theorem map_neg (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) (x : T₀) :
    S ⟨-x.1, hT₀.neg_mem x.2⟩ = -S x := by
  have h := hS.map_smul hT₀ (-1) x
  have heq : (⟨fnSMul (-1) x.1, hT₀.smul_mem (-1) x.2⟩ : T₀) = ⟨-x.1, hT₀.neg_mem x.2⟩ := by
    ext t; simp
  rw [heq] at h; linarith

/-- Subtraction preservation `S(x - y) = S(x) - S(y)` of an `S`-integral on `T₀`. -/
theorem map_sub (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) (x y : T₀) :
    S ⟨fnSub x.1 y.1, hT₀.sub_mem x.2 y.2⟩ = S x - S y := by
  have h := hS.map_linComb 1 (-1) x y (by
    simpa [fnSub_eq_fnAdd_neg, neg_one_fnSMul] using hT₀.sub_mem x.2 y.2)
  have heq : (⟨fnAdd (fnSMul 1 x.1) (fnSMul (-1) y.1),
      by simpa [fnSub_eq_fnAdd_neg, neg_one_fnSMul] using hT₀.sub_mem x.2 y.2⟩ : T₀) =
      ⟨fnSub x.1 y.1, hT₀.sub_mem x.2 y.2⟩ := by
    ext t; simp [erealSub_def]
  rw [heq] at h; linarith

end IsSIntegral

/-- Every `I`-integral on an extended vector lattice `T₀` is an `S`-integral, witnessed in (S3)
by restricting `I` to `T₀⁺`. -/
theorem IsIIntegral.isSIntegral {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) :
    IsSIntegral T₀ I where
  map_linComb := hI.map_linComb
  tendsto_zero_of_dec := hI.tendsto_zero_of_dec
  exists_dom := by
    refine ⟨fun φ ↦ I ⟨φ.1, (mem_nonnegSubcone_iff.mp φ.2).1⟩,
      fun φ ψ hφψ ↦ hI.mono hT₀ hφψ, fun x habs ↦ ?_⟩
    simpa using hI.abs_le hT₀ x

/-! ### Positive variation `P` and positive part functional `S⁺` -/

/-- The set `{S(φ) | φ ∈ T₀, 0 ≤ φ ≤ x}` used to define the positive variation `P(x)`. -/
def posVarSet {X : Type*} {T₀ : Set (X → EReal)} (S : T₀ → ℝ) (x : X → EReal) : Set ℝ :=
  {r : ℝ | ∃ φ : T₀, 0 ≤ φ.1 ∧ φ.1 ≤ x ∧ r = S φ}

theorem posVarSet_def {X : Type*} {T₀ : Set (X → EReal)} (S : T₀ → ℝ) (x : X → EReal) :
    posVarSet S x = {r : ℝ | ∃ φ : T₀, 0 ≤ φ.1 ∧ φ.1 ≤ x ∧ r = S φ} := by rfl

@[simp, grind =] theorem mem_posVarSet_iff {X : Type*} {T₀ : Set (X → EReal)}
    {S : T₀ → ℝ} {x : X → EReal} {r : ℝ} :
    r ∈ posVarSet S x ↔ ∃ φ : T₀, 0 ≤ φ.1 ∧ φ.1 ≤ x ∧ r = S φ := by rfl

/-- The positive variation `P(x) = \sup \{ S(φ) : φ ∈ T₀, 0 ≤ φ ≤ x \}` for `x ∈ T₀⁺`. -/
def posVarCone {X : Type*} {T₀ : Set (X → EReal)} (S : T₀ → ℝ) (x : nonnegSubcone T₀) : ℝ :=
  sSup (posVarSet S x.1)

theorem posVarCone_def {X : Type*} {T₀ : Set (X → EReal)} (S : T₀ → ℝ)
    (x : nonnegSubcone T₀) :
    posVarCone S x = sSup (posVarSet S x.1) := by rfl

section PosVarBasic

variable {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}

/-- `0 = S(0)` belongs to `posVarSet S x` for every `x ∈ T₀⁺`. -/
theorem zero_mem_posVarSet (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x : nonnegSubcone T₀) :
    (0 : ℝ) ∈ posVarSet S x.1 :=
  ⟨⟨0, hT₀.zero_mem⟩, le_rfl, (mem_nonnegSubcone_iff.mp x.2).2, (hS.map_zero hT₀).symm⟩

/-- `posVarSet S x` is nonempty for every `x ∈ T₀⁺`. -/
theorem posVarSet_nonempty (hT₀ : IsExtendedVectorLattice T₀) (x : nonnegSubcone T₀) :
    (posVarSet S x.1).Nonempty :=
  ⟨S ⟨0, hT₀.zero_mem⟩, ⟨0, hT₀.zero_mem⟩, le_rfl, (mem_nonnegSubcone_iff.mp x.2).2, rfl⟩

/-- `posVarSet S x` is bounded above by `M(x)` for every `x ∈ T₀⁺` when `S` is an `S`-integral. -/
theorem bddAbove_posVarSet (hS : IsSIntegral T₀ S) (x : nonnegSubcone T₀) :
    BddAbove (posVarSet S x.1) := by
  obtain ⟨M, hM_mono, hM_dom⟩ := hS.exists_dom
  refine ⟨M x, ?_⟩
  rintro _ ⟨φ, hφ0, hφx, rfl⟩
  have habs_eq : fnAbs φ.1 = φ.1 := fnAbs_of_nonneg hφ0
  have habs_mem : fnAbs φ.1 ∈ T₀ := habs_eq.symm ▸ φ.2
  have hsub : mkNonneg (fnAbs φ.1) habs_mem (fnAbs_nonneg φ.1) = mkNonneg φ.1 φ.2 hφ0 :=
    Subtype.ext habs_eq
  calc S φ ≤ |S φ| := le_abs_self (S φ)
    _ ≤ M (mkNonneg (fnAbs φ.1) habs_mem (fnAbs_nonneg φ.1)) := hM_dom φ habs_mem
    _ ≤ M x := by rw [hsub]; exact hM_mono _ x hφx

/-- Every `φ ∈ T₀` with `0 ≤ φ ≤ x` satisfies `S(φ) ≤ P(x)`. -/
theorem le_posVarCone (hS : IsSIntegral T₀ S) (x : nonnegSubcone T₀)
    {φ : T₀} (hφ0 : 0 ≤ φ.1) (hφx : φ.1 ≤ x.1) :
    S φ ≤ posVarCone S x :=
  le_csSup (bddAbove_posVarSet hS x) ⟨φ, hφ0, hφx, rfl⟩

private theorem posVarCone_le_iff (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x : nonnegSubcone T₀) {c : ℝ} :
    posVarCone S x ≤ c ↔ ∀ φ : T₀, 0 ≤ φ.1 → φ.1 ≤ x.1 → S φ ≤ c := by
  rw [posVarCone_def, csSup_le_iff (bddAbove_posVarSet hS x) (posVarSet_nonempty hT₀ x)]
  exact ⟨fun h φ hφ0 hφx ↦ h (S φ) ⟨φ, hφ0, hφx, rfl⟩,
    by rintro h _ ⟨φ, hφ0, hφx, rfl⟩; exact h φ hφ0 hφx⟩

/-- Nonnegativity `0 ≤ P(x)` on `T₀⁺`. -/
theorem posVarCone_nonneg (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x : nonnegSubcone T₀) :
    0 ≤ posVarCone S x :=
  le_csSup (bddAbove_posVarSet hS x) (zero_mem_posVarSet hT₀ hS x)

/-- Monotonicity of `P` on `T₀⁺`. -/
theorem posVarCone_mono (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    {x y : nonnegSubcone T₀} (hxy : x.1 ≤ y.1) :
    posVarCone S x ≤ posVarCone S y :=
  (posVarCone_le_iff hT₀ hS x).mpr fun _ hφ0 hφx ↦ le_posVarCone hS y hφ0 (hφx.trans hxy)

/-- `P(0) = 0`. -/
@[simp] theorem posVarCone_zero (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) :
    posVarCone S ⟨0, mem_nonnegSubcone_iff.mpr ⟨hT₀.zero_mem, le_rfl⟩⟩ = 0 := by
  refine le_antisymm ((posVarCone_le_iff hT₀ hS _).mpr fun φ hφ0 hφx ↦ ?_)
    (posVarCone_nonneg hT₀ hS _)
  rw [(Subtype.ext (le_antisymm hφx hφ0) : φ = ⟨0, hT₀.zero_mem⟩), hS.map_zero hT₀]

end PosVarBasic

/-- The positive part functional `S⁺(x) = P(x ⊔ 0) - P((-x) ⊔ 0)` on `T₀`. -/
def posPartFunctional {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) : ℝ :=
  posVarCone S ⟨x.1 ⊔ 0, mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem x.2 hT₀.zero_mem, le_sup_right⟩⟩ -
    posVarCone S
      ⟨(-x.1) ⊔ 0,
        mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem (hT₀.neg_mem x.2) hT₀.zero_mem, le_sup_right⟩⟩

theorem posPartFunctional_def {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) :
    posPartFunctional hT₀ S x =
      posVarCone S
          ⟨x.1 ⊔ 0, mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem x.2 hT₀.zero_mem, le_sup_right⟩⟩ -
        posVarCone S
          ⟨(-x.1) ⊔ 0,
            mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem (hT₀.neg_mem x.2) hT₀.zero_mem, le_sup_right⟩⟩ :=
  by rfl

/-- `S⁺` coincides with `P` on `T₀⁺`. -/
theorem posPartFunctional_eq_posVarCone {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x : T₀) (hx : 0 ≤ x.1) :
    posPartFunctional hT₀ S x =
      posVarCone S ⟨x.1, mem_nonnegSubcone_iff.mpr ⟨x.2, hx⟩⟩ := by
  rw [posPartFunctional_def]
  have hpos : (⟨x.1 ⊔ 0,
      mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem x.2 hT₀.zero_mem, le_sup_right⟩⟩ :
      nonnegSubcone T₀) = ⟨x.1, mem_nonnegSubcone_iff.mpr ⟨x.2, hx⟩⟩ :=
    Subtype.ext (sup_eq_left.mpr hx)
  have hneg_le : -x.1 ≤ 0 := fun t ↦ by simpa using EReal.neg_le_neg_iff.mpr (hx t)
  have hneg : (⟨(-x.1) ⊔ 0,
      mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem (hT₀.neg_mem x.2) hT₀.zero_mem, le_sup_right⟩⟩ :
      nonnegSubcone T₀) = ⟨0, mem_nonnegSubcone_iff.mpr ⟨hT₀.zero_mem, le_rfl⟩⟩ :=
    Subtype.ext (sup_eq_right.mpr hneg_le)
  rw [hpos, hneg, posVarCone_zero hT₀ hS, sub_zero]

/-! ### Additivity, homogeneity, linearity, and `I`-integral structure of `S⁺` -/

section PosPartIIntegral

variable {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}

private theorem ereal_decomp_nonneg_le_add {a x₁ x₂ : EReal}
    (ha0 : 0 ≤ a) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hle : a ≤ erealAdd x₁ x₂) :
    erealSub a x₁ ⊔ 0 ≤ x₂ ∧ a = erealAdd (a ⊓ x₁) (erealSub a x₁ ⊔ 0) := by
  have ha_nb : a ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ ha0)
  have hx₁_nb : x₁ ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ hx₁)
  have hx₂_nb : x₂ ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ hx₂)
  refine ⟨sup_le ?_ hx₂, ?_⟩
  · induction a with
    | bot => exact absurd rfl ha_nb
    | coe r =>
      induction x₁ with
      | bot => exact absurd rfl hx₁_nb
      | top => simp [erealSub_def]
      | coe s₁ =>
        induction x₂ with
        | bot => exact absurd rfl hx₂_nb
        | top => exact le_top
        | coe s₂ =>
          rw [erealAdd_coe_coe, EReal.coe_le_coe_iff] at hle
          rw [erealSub_coe_coe, EReal.coe_le_coe_iff]; linarith
    | top =>
      induction x₁ with
      | bot => exact absurd rfl hx₁_nb
      | top => simpa using hx₂
      | coe s₁ =>
        induction x₂ with
        | bot => exact absurd rfl hx₂_nb
        | top => exact le_top
        | coe s₂ =>
          rw [erealAdd_coe_coe] at hle
          exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  · induction a with
    | bot => exact absurd rfl ha_nb
    | coe r =>
      induction x₁ with
      | bot => exact absurd rfl hx₁_nb
      | top =>
        have hbot : erealSub (r : EReal) ⊤ = ⊥ := by simp [erealSub_def]
        rw [inf_top_eq, hbot, bot_sup_eq, erealAdd_zero]
      | coe s₁ =>
        rw [← ereal_coe_min, erealSub_coe_coe, ← EReal.coe_zero, ← ereal_coe_max, erealAdd_coe_coe]
        congr 1
        rcases le_total r s₁ with h | h
        · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    | top =>
      induction x₁ with
      | bot => exact absurd rfl hx₁_nb
      | top => simp
      | coe s₁ =>
        have htop : erealSub ⊤ (s₁ : EReal) = ⊤ := by
          simp [erealSub_def, ← EReal.coe_neg, EReal.coe_ne_bot]
        rw [top_inf_eq, htop, top_sup_eq, erealAdd_coe_left, EReal.coe_add_top]

/-- Additivity `P(x₁ + x₂) = P(x₁) + P(x₂)` of the positive variation on `T₀⁺`. -/
theorem posVarCone_add (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x₁ x₂ : nonnegSubcone T₀) :
    posVarCone S ⟨fnAdd x₁.1 x₂.1, nonnegSubcone_add_mem hT₀ x₁.2 x₂.2⟩ =
      posVarCone S x₁ + posVarCone S x₂ := by
  obtain ⟨hx₁m, hx₁0⟩ := mem_nonnegSubcone_iff.mp x₁.2
  obtain ⟨hx₂m, hx₂0⟩ := mem_nonnegSubcone_iff.mp x₂.2
  let x₁₂ : nonnegSubcone T₀ := ⟨fnAdd x₁.1 x₂.1, nonnegSubcone_add_mem hT₀ x₁.2 x₂.2⟩
  refine le_antisymm ?_ ?_
  · refine (posVarCone_le_iff hT₀ hS x₁₂).mpr fun φ hφ0 hφx ↦ ?_
    let ψ₁ : T₀ := ⟨φ.1 ⊓ x₁.1, hT₀.inf_mem φ.2 hx₁m⟩
    let ψ₂ : T₀ := ⟨fnSub φ.1 x₁.1 ⊔ 0, hT₀.sup_mem (hT₀.sub_mem φ.2 hx₁m) hT₀.zero_mem⟩
    have hpt := fun t ↦ ereal_decomp_nonneg_le_add (hφ0 t) (hx₁0 t) (hx₂0 t)
      (by simpa [x₁₂] using hφx t)
    have hφ_eq : φ = ⟨fnAdd ψ₁.1 ψ₂.1, hT₀.add_mem ψ₁.2 ψ₂.2⟩ :=
      Subtype.ext (funext fun t ↦ by
        simp only [ψ₁, ψ₂, fnAdd_apply, Pi.inf_apply, Pi.sup_apply, fnSub_apply, Pi.zero_apply]
        exact (hpt t).2)
    rw [hφ_eq, hS.map_add hT₀ ψ₁ ψ₂]
    exact add_le_add (le_posVarCone hS x₁ (le_inf hφ0 hx₁0) inf_le_right)
      (le_posVarCone hS x₂ (fun _ ↦ le_sup_right) (fun t ↦ by
        simp only [ψ₂, Pi.sup_apply, fnSub_apply, Pi.zero_apply]
        exact (hpt t).1))
  · suffices posVarCone S x₁ ≤ posVarCone S x₁₂ - posVarCone S x₂ by linarith
    refine (posVarCone_le_iff hT₀ hS x₁).mpr fun φ₁ hφ₁0 hφ₁x ↦ ?_
    suffices posVarCone S x₂ ≤ posVarCone S x₁₂ - S φ₁ by linarith
    refine (posVarCone_le_iff hT₀ hS x₂).mpr fun φ₂ hφ₂0 hφ₂x ↦ ?_
    have hle := le_posVarCone hS x₁₂ (φ := ⟨fnAdd φ₁.1 φ₂.1, hT₀.add_mem φ₁.2 φ₂.2⟩)
      (fnAdd_nonneg hφ₁0 hφ₂0) (fnAdd_mono hφ₁x hφ₂x)
    rw [hS.map_add hT₀ φ₁ φ₂] at hle; linarith

/-- Nonnegative scalar homogeneity `P(c x) = c P(x)` on `T₀⁺` for `0 ≤ c`. -/
theorem posVarCone_smul (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    {c : ℝ} (hc : 0 ≤ c) (x : nonnegSubcone T₀) :
    posVarCone S ⟨fnSMul c x.1, nonnegSubcone_smul_mem hT₀ hc x.2⟩ =
      c * posVarCone S x := by
  have hmul_le : ∀ {d : ℝ} (hd : 0 < d) (y : nonnegSubcone T₀),
      d * posVarCone S y ≤
        posVarCone S ⟨fnSMul d y.1, nonnegSubcone_smul_mem hT₀ hd.le y.2⟩ := by
    intro d hd y
    let dy : nonnegSubcone T₀ := ⟨fnSMul d y.1, nonnegSubcone_smul_mem hT₀ hd.le y.2⟩
    have hinv : 0 < d⁻¹ := inv_pos.mpr hd
    suffices posVarCone S y ≤ d⁻¹ * posVarCone S dy by
      have h := mul_le_mul_of_nonneg_left this hd.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at h
    refine (posVarCone_le_iff hT₀ hS y).mpr fun φ hφ0 hφy ↦ ?_
    have hle := le_posVarCone hS dy (φ := ⟨fnSMul d φ.1, hT₀.smul_mem d φ.2⟩)
      (fnSMul_nonneg_of_nonneg hd.le hφ0) (fnSMul_mono_of_nonneg hd.le hφy)
    rw [hS.map_smul hT₀ d φ] at hle
    have h := mul_le_mul_of_nonneg_left hle hinv.le
    rwa [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at h
  rcases hc.eq_or_lt with rfl | hpos
  · have hsub : (⟨fnSMul 0 x.1, nonnegSubcone_smul_mem hT₀ le_rfl x.2⟩ : nonnegSubcone T₀) =
        mkNonneg 0 hT₀.zero_mem le_rfl := by ext t; simp
    rw [hsub, posVarCone_zero hT₀ hS, zero_mul]
  · let cx : nonnegSubcone T₀ := ⟨fnSMul c x.1, nonnegSubcone_smul_mem hT₀ hc x.2⟩
    refine le_antisymm ?_ (hmul_le hpos x)
    have hinv := hmul_le (inv_pos.mpr hpos) cx
    have hsub : (⟨fnSMul c⁻¹ cx.1,
        nonnegSubcone_smul_mem hT₀ (inv_pos.mpr hpos).le cx.2⟩ : nonnegSubcone T₀) = x :=
      Subtype.ext (by dsimp only [cx]; rw [fnSMul_smul, inv_mul_cancel₀ hpos.ne', one_fnSMul])
    rw [hsub] at hinv
    have h := mul_le_mul_of_nonneg_left hinv hc
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h

private theorem ereal_nonneg_diff_cross_eq {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    erealAdd a (-(erealSub a b) ⊔ 0) = erealAdd (erealSub a b ⊔ 0) b := by
  have ha_nb : a ≠ ⊥ := fun h ↦ not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ ha)
  have hb_nb : b ≠ ⊥ := fun h ↦ not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hb)
  induction a with
  | bot => exact absurd rfl ha_nb
  | coe r =>
    induction b with
    | bot => exact absurd rfl hb_nb
    | coe s =>
      simp only [erealSub_coe_coe, ← EReal.coe_neg, ← EReal.coe_zero, ← ereal_coe_max,
        erealAdd_coe_coe]
      congr 1
      rcases le_total r s with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    | top =>
      have hbot : erealSub (r : EReal) ⊤ = ⊥ := by simp [erealSub_def]
      rw [hbot]; simp
  | top =>
    induction b with
    | bot => exact absurd rfl hb_nb
    | coe s =>
      have htop : erealSub ⊤ (s : EReal) = ⊤ := by
        simp [erealSub_def, ← EReal.coe_neg, EReal.coe_ne_bot]
      rw [htop]; simp
    | top => simp

/-- Decomposition invariance of `S⁺`: if `x = φ - ψ` with `φ, ψ ∈ T₀⁺`, then
`S⁺(x) = P(φ) - P(ψ)`. -/
theorem posPartFunctional_eq_sub_of_nonneg (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) (x : T₀) (φ ψ : nonnegSubcone T₀)
    (hx : x.1 = fnSub φ.1 ψ.1) :
    posPartFunctional hT₀ S x = posVarCone S φ - posVarCone S ψ := by
  let xp : nonnegSubcone T₀ := mkNonneg (x.1 ⊔ 0) (hT₀.sup_mem x.2 hT₀.zero_mem) le_sup_right
  let xn : nonnegSubcone T₀ :=
    mkNonneg ((-x.1) ⊔ 0) (hT₀.sup_mem (hT₀.neg_mem x.2) hT₀.zero_mem) le_sup_right
  have hcross : fnAdd φ.1 xn.1 = fnAdd xp.1 ψ.1 := by
    ext t
    simp only [xp, xn, hx, fnAdd_apply, Pi.sup_apply, Pi.neg_apply, fnSub_apply, Pi.zero_apply]
    exact ereal_nonneg_diff_cross_eq ((mem_nonnegSubcone_iff.mp φ.2).2 t)
      ((mem_nonnegSubcone_iff.mp ψ.2).2 t)
  let lhs : nonnegSubcone T₀ := ⟨fnAdd φ.1 xn.1, nonnegSubcone_add_mem hT₀ φ.2 xn.2⟩
  let rhs : nonnegSubcone T₀ := ⟨fnAdd xp.1 ψ.1, nonnegSubcone_add_mem hT₀ xp.2 ψ.2⟩
  have hlr : posVarCone S lhs = posVarCone S rhs := congrArg (posVarCone S) (Subtype.ext hcross)
  have h1 := posVarCone_add hT₀ hS φ xn
  have h2 := posVarCone_add hT₀ hS xp ψ
  rw [posPartFunctional_def]
  change posVarCone S xp - posVarCone S xn = posVarCone S φ - posVarCone S ψ
  linarith

private theorem coe_sup_zero (r : ℝ) : (r : EReal) ⊔ 0 = ((max r 0 : ℝ) : EReal) := by
  rw [← EReal.coe_zero, ← ereal_coe_max]

private theorem erealAdd_eq_erealSub_pos_neg (a b : EReal) :
    erealAdd a b = erealSub (erealAdd (a ⊔ 0) (b ⊔ 0)) (erealAdd ((-a) ⊔ 0) ((-b) ⊔ 0)) := by
  induction a <;> induction b
  · simp
  · simp [← EReal.coe_neg, coe_sup_zero, erealSub_def]
  · simp
  · simp [← EReal.coe_neg, coe_sup_zero, erealSub_def]
  · rename_i r s
    simp only [← EReal.coe_neg, coe_sup_zero, erealAdd_coe_coe, erealSub_coe_coe]
    congr 1
    have hr : max r 0 - max (-r) 0 = r := by
      rcases le_total r 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hs : max s 0 - max (-s) 0 = s := by
      rcases le_total s 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    linarith
  · simp [← EReal.coe_neg, coe_sup_zero, erealSub_def]
  · simp
  · simp [← EReal.coe_neg, coe_sup_zero, erealSub_def]
  · simp

/-- Additivity `S⁺(x₁ + x₂) = S⁺(x₁) + S⁺(x₂)` of `S⁺` on `T₀`. -/
theorem posPartFunctional_add (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x₁ x₂ : T₀) :
    posPartFunctional hT₀ S ⟨fnAdd x₁.1 x₂.1, hT₀.add_mem x₁.2 x₂.2⟩ =
      posPartFunctional hT₀ S x₁ + posPartFunctional hT₀ S x₂ := by
  let p₁ : nonnegSubcone T₀ := mkNonneg (x₁.1 ⊔ 0) (hT₀.sup_mem x₁.2 hT₀.zero_mem) le_sup_right
  let p₂ : nonnegSubcone T₀ := mkNonneg (x₂.1 ⊔ 0) (hT₀.sup_mem x₂.2 hT₀.zero_mem) le_sup_right
  let n₁ : nonnegSubcone T₀ :=
    mkNonneg ((-x₁.1) ⊔ 0) (hT₀.sup_mem (hT₀.neg_mem x₁.2) hT₀.zero_mem) le_sup_right
  let n₂ : nonnegSubcone T₀ :=
    mkNonneg ((-x₂.1) ⊔ 0) (hT₀.sup_mem (hT₀.neg_mem x₂.2) hT₀.zero_mem) le_sup_right
  let φ : nonnegSubcone T₀ := ⟨fnAdd p₁.1 p₂.1, nonnegSubcone_add_mem hT₀ p₁.2 p₂.2⟩
  let ψ : nonnegSubcone T₀ := ⟨fnAdd n₁.1 n₂.1, nonnegSubcone_add_mem hT₀ n₁.2 n₂.2⟩
  have hdecomp : fnAdd x₁.1 x₂.1 = fnSub φ.1 ψ.1 := by
    ext t
    simp only [φ, ψ, p₁, p₂, n₁, n₂, fnAdd_apply, fnSub_apply, Pi.sup_apply, Pi.neg_apply,
      Pi.zero_apply]
    exact erealAdd_eq_erealSub_pos_neg (x₁.1 t) (x₂.1 t)
  rw [posPartFunctional_eq_sub_of_nonneg hT₀ hS ⟨fnAdd x₁.1 x₂.1, hT₀.add_mem x₁.2 x₂.2⟩
    φ ψ hdecomp, posVarCone_add hT₀ hS p₁ p₂, posVarCone_add hT₀ hS n₁ n₂,
    posPartFunctional_def hT₀ S x₁, posPartFunctional_def hT₀ S x₂]
  change (posVarCone S p₁ + posVarCone S p₂) - (posVarCone S n₁ + posVarCone S n₂) =
    (posVarCone S p₁ - posVarCone S n₁) + (posVarCone S p₂ - posVarCone S n₂)
  ring

private theorem fnSMul_sup_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : X → EReal) :
    fnSMul c z ⊔ 0 = fnSMul c (z ⊔ 0) := by
  ext t
  simp only [Pi.sup_apply, fnSMul_apply, Pi.zero_apply]
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · rcases le_total (z t) 0 with h | h
    · rw [sup_eq_right.mpr h, mul_zero,
        sup_eq_right.mpr ((mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc)).trans_eq
          (mul_zero _))]
    · rw [sup_eq_left.mpr h,
        sup_eq_left.mpr ((mul_zero (c : EReal)).symm.trans_le
          (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc)))]

private theorem posPartFunctional_neg_raw (hT₀ : IsExtendedVectorLattice T₀) (x : T₀) :
    posPartFunctional hT₀ S ⟨-x.1, hT₀.neg_mem x.2⟩ = -posPartFunctional hT₀ S x := by
  rw [posPartFunctional_def, posPartFunctional_def]
  have heq : (⟨(- -x.1) ⊔ 0,
      mem_nonnegSubcone_iff.mpr
        ⟨hT₀.sup_mem (hT₀.neg_mem (hT₀.neg_mem x.2)) hT₀.zero_mem, le_sup_right⟩⟩ :
      nonnegSubcone T₀) =
      ⟨x.1 ⊔ 0, mem_nonnegSubcone_iff.mpr ⟨hT₀.sup_mem x.2 hT₀.zero_mem, le_sup_right⟩⟩ :=
    Subtype.ext (by simp)
  rw [heq]; ring

private theorem posPartFunctional_smul_of_nonneg (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) {c : ℝ} (hc : 0 ≤ c) (x : T₀) :
    posPartFunctional hT₀ S ⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ =
      c * posPartFunctional hT₀ S x := by
  let xp : nonnegSubcone T₀ := mkNonneg (x.1 ⊔ 0) (hT₀.sup_mem x.2 hT₀.zero_mem) le_sup_right
  let xn : nonnegSubcone T₀ :=
    mkNonneg ((-x.1) ⊔ 0) (hT₀.sup_mem (hT₀.neg_mem x.2) hT₀.zero_mem) le_sup_right
  let cxp : nonnegSubcone T₀ :=
    mkNonneg (fnSMul c x.1 ⊔ 0) (hT₀.sup_mem (hT₀.smul_mem c x.2) hT₀.zero_mem) le_sup_right
  let cxn : nonnegSubcone T₀ :=
    mkNonneg (-(fnSMul c x.1) ⊔ 0)
      (hT₀.sup_mem (hT₀.neg_mem (hT₀.smul_mem c x.2)) hT₀.zero_mem) le_sup_right
  have hp_eq : cxp = ⟨fnSMul c xp.1, nonnegSubcone_smul_mem hT₀ hc xp.2⟩ :=
    Subtype.ext (fnSMul_sup_zero_of_nonneg hc x.1)
  have hn_eq : cxn = ⟨fnSMul c xn.1, nonnegSubcone_smul_mem hT₀ hc xn.2⟩ :=
    Subtype.ext (by
      change (-(fnSMul c x.1)) ⊔ 0 = fnSMul c xn.1
      rw [neg_fnSMul, ← fnSMul_neg]; exact fnSMul_sup_zero_of_nonneg hc (-x.1))
  have h1 : posVarCone S cxp = c * posVarCone S xp := by
    rw [hp_eq]; exact posVarCone_smul hT₀ hS hc xp
  have h2 : posVarCone S cxn = c * posVarCone S xn := by
    rw [hn_eq]; exact posVarCone_smul hT₀ hS hc xn
  rw [posPartFunctional_def, posPartFunctional_def]
  change posVarCone S cxp - posVarCone S cxn = c * (posVarCone S xp - posVarCone S xn)
  rw [h1, h2]; ring

/-- Real scalar homogeneity `S⁺(c x) = c S⁺(x)` of `S⁺` on `T₀`. -/
theorem posPartFunctional_smul (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (c : ℝ) (x : T₀) :
    posPartFunctional hT₀ S ⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ =
      c * posPartFunctional hT₀ S x := by
  rcases le_or_gt 0 c with hc | hc
  · exact posPartFunctional_smul_of_nonneg hT₀ hS hc x
  · have hnc : 0 ≤ -c := by linarith
    let mcx : T₀ := ⟨fnSMul (-c) x.1, hT₀.smul_mem (-c) x.2⟩
    have heq : (⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ : T₀) = ⟨-mcx.1, hT₀.neg_mem mcx.2⟩ :=
      Subtype.ext (by dsimp only [mcx]; rw [neg_fnSMul, neg_neg])
    rw [heq, posPartFunctional_neg_raw hT₀ mcx, posPartFunctional_smul_of_nonneg hT₀ hS hnc x]
    ring

/-- Linearity of `S⁺` on `T₀`. -/
theorem posPartFunctional_linComb (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (α β : ℝ) (x y : T₀) (h : fnAdd (fnSMul α x.1) (fnSMul β y.1) ∈ T₀) :
    posPartFunctional hT₀ S ⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ =
      α * posPartFunctional hT₀ S x + β * posPartFunctional hT₀ S y := by
  let ax : T₀ := ⟨fnSMul α x.1, hT₀.smul_mem α x.2⟩
  let by_ : T₀ := ⟨fnSMul β y.1, hT₀.smul_mem β y.2⟩
  have heq : (⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ : T₀) =
      ⟨fnAdd ax.1 by_.1, hT₀.add_mem ax.2 by_.2⟩ := rfl
  rw [heq, posPartFunctional_add hT₀ hS ax by_, posPartFunctional_smul hT₀ hS α x,
    posPartFunctional_smul hT₀ hS β y]

/-- Nonnegativity `0 ≤ S⁺(x)` for `x ∈ T₀` with `0 ≤ x`. -/
theorem posPartFunctional_nonneg (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x : T₀) (hx : 0 ≤ x.1) :
    0 ≤ posPartFunctional hT₀ S x := by
  rw [posPartFunctional_eq_posVarCone hT₀ hS x hx]
  exact posVarCone_nonneg hT₀ hS _

/-- Domination `S(x) ≤ S⁺(x)` on nonnegative elements `x ∈ T₀`. -/
theorem le_posPartFunctional_of_nonneg (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S)
    (x : T₀) (hx : 0 ≤ x.1) :
    S x ≤ posPartFunctional hT₀ S x := by
  rw [posPartFunctional_eq_posVarCone hT₀ hS x hx]
  exact le_posVarCone hS _ hx le_rfl

/-- Decreasing order continuity of `S⁺` at zero: if `(x_n) ↘ 0` in `T₀`, then
`lim_{n → ∞} S⁺(x_n) = 0`. -/
theorem posPartFunctional_tendsto_zero_of_dec (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) (u : ℕ → T₀) (hu : TendstoDec (fun n ↦ (u n).1) 0) :
    Tendsto (fun n ↦ posPartFunctional hT₀ S (u n)) atTop (𝓝 0) := by
  let uc : ℕ → nonnegSubcone T₀ := fun n ↦ mkNonneg (u n).1 (u n).2 (hu.limit_le n)
  have huc_eq : ∀ n, posPartFunctional hT₀ S (u n) = posVarCone S (uc n) :=
    fun n ↦ posPartFunctional_eq_posVarCone hT₀ hS (u n) (hu.limit_le n)
  have ha_anti : Antitone fun n ↦ posVarCone S (uc n) :=
    fun m n hmn ↦ posVarCone_mono hT₀ hS (hu.1 hmn)
  have ha_bdd : BddBelow (range fun n ↦ posVarCone S (uc n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact posVarCone_nonneg hT₀ hS (uc n)⟩
  set L : ℝ := ⨅ n, posVarCone S (uc n)
  have hL_tendsto : Tendsto (fun n ↦ posVarCone S (uc n)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf ha_anti ha_bdd
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hL_tendsto (Eventually.of_forall fun n ↦ posVarCone_nonneg hT₀ hS (uc n))
  have hL_le : ∀ ε : ℝ, 0 < ε → L ≤ ε := by
    intro ε hε
    have hex_φ : ∀ n : ℕ, ∃ φ : T₀, 0 ≤ φ.1 ∧ φ.1 ≤ (u n).1 ∧
        posVarCone S (uc n) ≤ S φ + ε / 2 ^ (n + 1) := by
      intro n
      have hlt : posVarCone S (uc n) - ε / 2 ^ (n + 1) < sSup (posVarSet S (uc n).1) := by
        rw [← posVarCone_def]; linarith [show (0 : ℝ) < ε / 2 ^ (n + 1) by positivity]
      obtain ⟨_, ⟨φ, hφ0, hφu, rfl⟩, _⟩ :=
        (lt_csSup_iff (bddAbove_posVarSet hS (uc n)) (posVarSet_nonempty hT₀ (uc n))).mp hlt
      exact ⟨φ, hφ0, hφu, by linarith⟩
    choose φ hφ0 hφu hPφ using hex_φ
    let ψ : ℕ → T₀ := Nat.rec (φ 0) fun n prev ↦
      ⟨prev.1 ⊓ (φ (n + 1)).1, hT₀.inf_mem prev.2 (φ (n + 1)).2⟩
    have hψ_anti : Antitone fun n ↦ (ψ n).1 := antitone_nat_of_succ_le fun _ ↦ inf_le_left
    have hψ0 : ∀ n, 0 ≤ (ψ n).1 := fun n ↦ by
      induction n with
      | zero => exact hφ0 0
      | succ n ih => exact le_inf ih (hφ0 (n + 1))
    have hψu : ∀ n, (ψ n).1 ≤ (u n).1 := fun n ↦ by
      cases n with
      | zero => exact hφu 0
      | succ n => exact inf_le_right.trans (hφu (n + 1))
    have hPψ : ∀ n, posVarCone S (uc n) ≤
        S (ψ n) + ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) := by
      intro n; induction n with
      | zero => simpa [ψ] using hPφ 0
      | succ n ih =>
        let sup_n : T₀ := ⟨(ψ n).1 ⊔ (φ (n + 1)).1, hT₀.sup_mem (ψ n).2 (φ (n + 1)).2⟩
        have hS_sup : S sup_n ≤ posVarCone S (uc n) :=
          le_posVarCone hS (uc n) ((hψ0 n).trans le_sup_left)
            (sup_le (hψu n) ((hφu (n + 1)).trans (hu.1 (Nat.le_succ n))))
        have hmod : S sup_n + S (ψ (n + 1)) = S (ψ n) + S (φ (n + 1)) := by
          rw [← hS.map_add hT₀ sup_n (ψ (n + 1)), ← hS.map_add hT₀ (ψ n) (φ (n + 1))]
          exact congrArg S (Subtype.ext (fnAdd_sup_inf (ψ n).1 (φ (n + 1)).1))
        rw [Finset.sum_range_succ _ (n + 1)]
        linarith [hPφ (n + 1)]
    have hψ_dec : TendstoDec (fun n ↦ (ψ n).1) 0 :=
      ⟨hψ_anti, fun t ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (hu.2 t) (fun n ↦ hψ0 n t) (fun n ↦ hψu n t)⟩
    have hSψ_lim : Tendsto (fun n ↦ S (ψ n) + ε) atTop (𝓝 ε) := by
      simpa using (hS.tendsto_zero_of_dec ψ hψ_dec).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hL_tendsto hSψ_lim (Eventually.of_forall fun n ↦
      (hPψ n).trans (by linarith [geom_half_sum_le ε hε.le n]))
  have hL0 : L = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hL_le ε hε]) hL_nonneg
  simpa [huc_eq, hL0] using hL_tendsto

/-- The positive part functional `S⁺` of any `S`-integral on `T₀` is an `I`-integral on `T₀`. -/
theorem isIIntegral_posPartFunctional (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) :
    IsIIntegral T₀ (posPartFunctional hT₀ S) where
  map_linComb := posPartFunctional_linComb hT₀ hS
  tendsto_zero_of_dec := posPartFunctional_tendsto_zero_of_dec hT₀ hS
  nonneg := posPartFunctional_nonneg hT₀ hS

end PosPartIIntegral

/-! ### Riesz decomposition `S⁻` and modulus `|S|` -/

/-- The negative part functional `S⁻(x) = S⁺(x) - S(x)` on `T₀`. -/
def negPartFunctional {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) : ℝ :=
  posPartFunctional hT₀ S x - S x

theorem negPartFunctional_def {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) :
    negPartFunctional hT₀ S x = posPartFunctional hT₀ S x - S x := by rfl

/-- The modulus functional `|S|(x) = S⁺(x) + S⁻(x)` on `T₀`. -/
def modFunctional {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) : ℝ :=
  posPartFunctional hT₀ S x + negPartFunctional hT₀ S x

theorem modFunctional_def {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) :
    modFunctional hT₀ S x = posPartFunctional hT₀ S x + negPartFunctional hT₀ S x := by rfl

/-- Equivalent formula `|S|(x) = 2 S⁺(x) - S(x)` on `T₀`. -/
theorem modFunctional_eq_two_mul_sub {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) :
    modFunctional hT₀ S x = 2 * posPartFunctional hT₀ S x - S x := by
  rw [modFunctional_def, negPartFunctional_def]; ring

/-- Riesz decomposition `S(x) = S⁺(x) - S⁻(x)` on `T₀`. -/
theorem riesz_decomp_sub {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ) (x : T₀) :
    S x = posPartFunctional hT₀ S x - negPartFunctional hT₀ S x := by
  rw [negPartFunctional_def]; ring

/-- The negative part functional `S⁻` of an `S`-integral on `T₀` is an `I`-integral on `T₀`. -/
theorem isIIntegral_negPartFunctional {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) :
    IsIIntegral T₀ (negPartFunctional hT₀ S) where
  map_linComb := fun α β x y h ↦ by
    simp only [negPartFunctional_def, posPartFunctional_linComb hT₀ hS α β x y h,
      hS.map_linComb α β x y h]
    ring
  tendsto_zero_of_dec := fun u hu ↦ by
    simpa [negPartFunctional_def] using
      (posPartFunctional_tendsto_zero_of_dec hT₀ hS u hu).sub (hS.tendsto_zero_of_dec u hu)
  nonneg := fun x hx ↦ sub_nonneg.mpr (le_posPartFunctional_of_nonneg hT₀ hS x hx)

/-- The modulus functional `|S|` of an `S`-integral on `T₀` is an `I`-integral on `T₀`. -/
theorem isIIntegral_modFunctional {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hS : IsSIntegral T₀ S) :
    IsIIntegral T₀ (modFunctional hT₀ S) where
  map_linComb := fun α β x y h ↦ by
    have hI_neg := isIIntegral_negPartFunctional hT₀ hS
    simp only [modFunctional_def, posPartFunctional_linComb hT₀ hS α β x y h,
      hI_neg.map_linComb α β x y h]
    ring
  tendsto_zero_of_dec := fun u hu ↦ by
    have hI_neg := isIIntegral_negPartFunctional hT₀ hS
    simpa [modFunctional_def] using
      (posPartFunctional_tendsto_zero_of_dec hT₀ hS u hu).add (hI_neg.tendsto_zero_of_dec u hu)
  nonneg := fun x hx ↦
    add_nonneg (posPartFunctional_nonneg hT₀ hS x hx)
      ((isIIntegral_negPartFunctional hT₀ hS).nonneg x hx)

/-! ### Monotone extensions, upper integrals, integrable classes, and `𝒮` -/

section ExtendedSIntegral

variable {X : Type*} {T₀ : Set (X → EReal)} {S : T₀ → ℝ}

/-- On `T₁`, the extended modulus functional satisfies `I₁(φ) = I₊(φ) + I₋(φ)` unconditionally. -/
theorem seqIntegral_modFunctional_eq_add (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) (φ : seqIncClass T₀) :
    seqIntegral (modFunctional hT₀ S) φ =
      seqIntegral (posPartFunctional hT₀ S) φ + seqIntegral (negPartFunctional hT₀ S) φ := by
  let u := (mem_seqIncClass_iff.mp φ.2).choose
  have hu : TendstoInc (fun n ↦ (u n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
  have hlim₁ := tendsto_seqIntegral hT₀ (isIIntegral_modFunctional hT₀ hS) φ u hu
  have hlim_pos := tendsto_seqIntegral hT₀ (isIIntegral_posPartFunctional hT₀ hS) φ u hu
  have hlim_neg := tendsto_seqIntegral hT₀ (isIIntegral_negPartFunctional hT₀ hS) φ u hu
  have hsum : (fun n ↦ (modFunctional hT₀ S (u n) : EReal)) =
      fun n ↦ (posPartFunctional hT₀ S (u n) : EReal) +
        (negPartFunctional hT₀ S (u n) : EReal) := by
    ext n; rw [modFunctional_def, EReal.coe_add]
  rw [hsum] at hlim₁
  exact tendsto_nhds_unique hlim₁
    (tendsto_ereal_add hlim_pos hlim_neg (.inr (seqIntegral_ne_bot _ φ))
      (.inl (seqIntegral_ne_bot _ φ)))

/-- Unconditional superadditivity `\overline{I}_+(x) + \overline{I}_-(x) ≤ \overline{I}_1(x)` under
`+` on all of `X → EReal`. -/
theorem upperIntegral_add_le_modFunctional (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) (x : X → EReal) :
    upperIntegral (posPartFunctional hT₀ S) x + upperIntegral (negPartFunctional hT₀ S) x ≤
      upperIntegral (modFunctional hT₀ S) x :=
  le_upperIntegral_iff.mpr fun φ hφ ↦
    (add_le_add (upperIntegral_le_seqIntegral _ φ hφ)
      (upperIntegral_le_seqIntegral _ φ hφ)).trans_eq
      (seqIntegral_modFunctional_eq_add hT₀ hS φ).symm

/-- If either `\overline{I}_+(x) = ⊤` or `\overline{I}_-(x) = ⊤`, then `\overline{I}_1(x) = ⊤`. -/
theorem upperIntegral_modFunctional_eq_top_of_eq_top (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) {x : X → EReal}
    (htop : upperIntegral (posPartFunctional hT₀ S) x = ⊤ ∨
      upperIntegral (negPartFunctional hT₀ S) x = ⊤) :
    upperIntegral (modFunctional hT₀ S) x = ⊤ := by
  rw [eq_top_iff]
  refine le_upperIntegral_iff.mpr fun φ hφ ↦ ?_
  rw [seqIntegral_modFunctional_eq_add hT₀ hS φ]
  rcases htop with h_pos | h_neg
  · have hφ_pos : seqIntegral (posPartFunctional hT₀ S) φ = ⊤ :=
      top_le_iff.mp (h_pos ▸ upperIntegral_le_seqIntegral _ φ hφ)
    rw [hφ_pos, EReal.top_add_of_ne_bot (seqIntegral_ne_bot _ φ)]
  · have hφ_neg : seqIntegral (negPartFunctional hT₀ S) φ = ⊤ :=
      top_le_iff.mp (h_neg ▸ upperIntegral_le_seqIntegral _ φ hφ)
    rw [hφ_neg, add_comm, EReal.top_add_of_ne_bot (seqIntegral_ne_bot _ φ)]

/-- Unconditional superadditivity `\overline{I}_+(x) + \overline{I}_-(x) ≤ \overline{I}_1(x)` under
`erealAdd` on all of `X → EReal`. -/
theorem upperIntegral_erealAdd_le_modFunctional (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) (x : X → EReal) :
    erealAdd (upperIntegral (posPartFunctional hT₀ S) x)
        (upperIntegral (negPartFunctional hT₀ S) x) ≤
      upperIntegral (modFunctional hT₀ S) x := by
  by_cases hamb :
      (upperIntegral (posPartFunctional hT₀ S) x = ⊤ ∧
        upperIntegral (negPartFunctional hT₀ S) x = ⊥) ∨
      (upperIntegral (posPartFunctional hT₀ S) x = ⊥ ∧
        upperIntegral (negPartFunctional hT₀ S) x = ⊤)
  · have htop : upperIntegral (modFunctional hT₀ S) x = ⊤ := by
      rcases hamb with ⟨h_pos, _⟩ | ⟨_, h_neg⟩
      · exact upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inl h_pos)
      · exact upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inr h_neg)
    exact htop ▸ le_top
  · rw [erealAdd_eq_add_of_not_ambig hamb]
    exact upperIntegral_add_le_modFunctional hT₀ hS x

/-- Outside the `{⊤, ⊥}` ambiguity for `(\overline{I}_+(x), \overline{I}_-(x))`, the upper integral
of `|S|` satisfies `\overline{I}_1(x) = \overline{I}_+(x) + \overline{I}_-(x)`. -/
theorem upperIntegral_modFunctional_eq_add (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) {x : X → EReal}
    (hamb : ¬((upperIntegral (posPartFunctional hT₀ S) x = ⊤ ∧
        upperIntegral (negPartFunctional hT₀ S) x = ⊥) ∨
      (upperIntegral (posPartFunctional hT₀ S) x = ⊥ ∧
        upperIntegral (negPartFunctional hT₀ S) x = ⊤))) :
    upperIntegral (modFunctional hT₀ S) x =
      upperIntegral (posPartFunctional hT₀ S) x + upperIntegral (negPartFunctional hT₀ S) x := by
  refine le_antisymm (ereal_le_of_forall_lt_coe fun r hr ↦ ?_)
    (upperIntegral_add_le_modFunctional hT₀ hS x)
  obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := exists_lt_coe_add_eq hamb hr
  rw [upperIntegral_def, sInf_lt_iff] at hr₁ hr₂
  obtain ⟨_, ⟨φ₁, hφ₁, rfl⟩, hI₁⟩ := hr₁
  obtain ⟨_, ⟨φ₂, hφ₂, rfl⟩, hI₂⟩ := hr₂
  let ψ : seqIncClass T₀ := ⟨φ₁.1 ⊓ φ₂.1, seqIncClass_inf_mem hT₀ φ₁.2 φ₂.2⟩
  have hle_pos := seqIntegral_mono hT₀ (isIIntegral_posPartFunctional hT₀ hS)
    (x := ψ) (y := φ₁) inf_le_left
  have hle_neg := seqIntegral_mono hT₀ (isIIntegral_negPartFunctional hT₀ hS)
    (x := ψ) (y := φ₂) inf_le_right
  calc upperIntegral (modFunctional hT₀ S) x
      ≤ seqIntegral (modFunctional hT₀ S) ψ :=
          upperIntegral_le_seqIntegral _ ψ (le_inf hφ₁ hφ₂)
    _ = seqIntegral (posPartFunctional hT₀ S) ψ + seqIntegral (negPartFunctional hT₀ S) ψ :=
          seqIntegral_modFunctional_eq_add hT₀ hS ψ
    _ ≤ ((r₁ + r₂ : ℝ) : EReal) :=
          (add_le_add (hle_pos.trans hI₁.le) (hle_neg.trans hI₂.le)).trans_eq
            (EReal.coe_add r₁ r₂).symm

private def finSuppSeqSet : Set (ℕ → EReal) :=
  realToERealFn '' {f : ℕ → ℝ | ∃ N : ℕ, ∀ n ≥ N, f n = 0}

private theorem isExtendedVectorLattice_finSuppSeqSet :
    IsExtendedVectorLattice finSuppSeqSet := by
  refine isExtendedVectorLattice_image_realToERealFn ⟨0, fun _ _ ↦ rfl⟩ ?_ ?_ ?_ ?_
  · rintro f g ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩
  · rintro c f ⟨N, hN⟩; exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
  · rintro f g ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩
  · rintro f g ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩

private def finSuppIdxSum (idx : ℕ → ℕ) (x : finSuppSeqSet) : ℝ :=
  ∑' k : ℕ, (x.1 (idx k)).toReal

private theorem finSuppIdxSum_eq_sum {idx : ℕ → ℕ} (hidx : ∀ k, k ≤ idx k)
    (x : finSuppSeqSet) (N : ℕ) (hN : ∀ n ≥ N, (x.1 n).toReal = 0) :
    finSuppIdxSum idx x = ∑ k ∈ Finset.range N, (x.1 (idx k)).toReal :=
  tsum_eq_sum fun k hk ↦ hN (idx k)
    ((le_of_not_gt fun hlt ↦ hk (Finset.mem_range.mpr hlt)).trans (hidx k))

private theorem isIIntegral_finSuppIdxSum {idx : ℕ → ℕ} (hidx : ∀ k, k ≤ idx k) :
    IsIIntegral finSuppSeqSet (finSuppIdxSum idx) := by
  have hJ_f : ∀ f : ℕ → ℝ, ∀ N : ℕ, (∀ n ≥ N, f n = 0) →
      ∀ hf : realToERealFn f ∈ finSuppSeqSet,
        finSuppIdxSum idx ⟨realToERealFn f, hf⟩ = ∑ k ∈ Finset.range N, f (idx k) := by
    intro f N hN hf
    rw [finSuppIdxSum_eq_sum hidx ⟨realToERealFn f, hf⟩ N (fun n hn ↦ by simp [hN n hn])]; simp
  refine ⟨fun α β x y hxy ↦ ?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨_, f, ⟨N₁, hN₁⟩, rfl⟩ := x; obtain ⟨_, g, ⟨N₂, hN₂⟩, rfl⟩ := y
    let N := max N₁ N₂
    have hfN : ∀ n ≥ N, f n = 0 := fun n hn ↦ hN₁ n ((le_max_left _ _).trans hn)
    have hgN : ∀ n ≥ N, g n = 0 := fun n hn ↦ hN₂ n ((le_max_right _ _).trans hn)
    have hfg : fnAdd (fnSMul α (realToERealFn f)) (fnSMul β (realToERealFn g)) =
        realToERealFn (α • f + β • g) := by
      rw [realToERealFn_smul, realToERealFn_smul, realToERealFn_add]
    have hxy' : realToERealFn (α • f + β • g) ∈ finSuppSeqSet := hfg ▸ hxy
    rw [(Subtype.ext hfg : (⟨_, hxy⟩ : finSuppSeqSet) = ⟨_, hxy'⟩),
      hJ_f _ N (fun n hn ↦ by simp [hfN n hn, hgN n hn]) hxy',
      hJ_f f N hfN ⟨f, ⟨N₁, hN₁⟩, rfl⟩, hJ_f g N hgN ⟨g, ⟨N₂, hN₂⟩, rfl⟩]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  · obtain ⟨f₀, ⟨N, hN⟩, hf₀⟩ := (u 0).2
    have hu_supp : ∀ m n, n ≥ N → ((u m).1 n).toReal = 0 := by
      intro m n hn; obtain ⟨f, _, hf⟩ := (u m).2
      have h0le : 0 ≤ f n := EReal.coe_le_coe_iff.mp (by simpa [← hf] using hu.limit_le m n)
      have h := hu.1 (Nat.zero_le m) n; dsimp only at h; rw [← hf, ← hf₀] at h
      have hfn : f n = 0 := le_antisymm ((by simpa using h : f n ≤ f₀ n).trans_eq (hN n hn)) h0le
      simpa [← hf] using hfn
    rw [show (fun m ↦ finSuppIdxSum idx (u m)) =
        fun m ↦ ∑ k ∈ Finset.range N, ((u m).1 (idx k)).toReal from
      funext fun m ↦ finSuppIdxSum_eq_sum hidx (u m) N (hu_supp m)]
    have hsum_tendsto : ∀ r : ℕ,
        Tendsto (fun m ↦ ∑ k ∈ Finset.range r, ((u m).1 (idx k)).toReal) atTop (𝓝 0) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        simp_rw [Finset.sum_range_succ]
        have hcoe : (fun m ↦ (((u m).1 (idx r)).toReal : EReal)) = fun m ↦ (u m).1 (idx r) := by
          ext m; obtain ⟨f, _, hf⟩ := (u m).2; simp [← hf]
        simpa using ih.add (EReal.tendsto_coe.mp (hcoe ▸ hu.2 (idx r)))
    exact hsum_tendsto N
  · obtain ⟨_, f, ⟨N, hN⟩, rfl⟩ := x
    rw [hJ_f f N hN ⟨f, ⟨N, hN⟩, rfl⟩]
    exact Finset.sum_nonneg fun k _ ↦ EReal.coe_le_coe_iff.mp (by simpa using hx (idx k))

private theorem finSupp_evenSubOdd_parts :
    let hT₀ := isExtendedVectorLattice_finSuppSeqSet
    let Ieven := finSuppIdxSum (fun k ↦ 2 * k)
    let Iodd := finSuppIdxSum (fun k ↦ 2 * k + 1)
    let S : finSuppSeqSet → ℝ := fun y ↦ Ieven y - Iodd y
    IsSIntegral finSuppSeqSet S ∧
      posPartFunctional hT₀ S = Ieven ∧
      negPartFunctional hT₀ S = Iodd := by
  intro hT₀ Ieven Iodd S
  have hidx_e : ∀ k, k ≤ 2 * k := fun _ ↦ by omega
  have hidx_o : ∀ k, k ≤ 2 * k + 1 := fun _ ↦ by omega
  have hIeven : IsIIntegral finSuppSeqSet Ieven := isIIntegral_finSuppIdxSum hidx_e
  have hIodd : IsIIntegral finSuppSeqSet Iodd := isIIntegral_finSuppIdxSum hidx_o
  have hS : IsSIntegral finSuppSeqSet S := by
    refine ⟨fun α β y z h ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · simp only [S, hIeven.map_linComb α β y z h, hIodd.map_linComb α β y z h]; ring
    · simpa [S] using (hIeven.tendsto_zero_of_dec u hu).sub (hIodd.tendsto_zero_of_dec u hu)
    · refine ⟨fun φ ↦ Ieven ⟨φ.1, (mem_nonnegSubcone_iff.mp φ.2).1⟩ +
          Iodd ⟨φ.1, (mem_nonnegSubcone_iff.mp φ.2).1⟩,
        fun φ ψ hφψ ↦ add_le_add (hIeven.mono hT₀ hφψ) (hIodd.mono hT₀ hφψ),
        fun y habs ↦ ?_⟩
      have he : |Ieven y| ≤ Ieven ⟨fnAbs y.1, habs⟩ := by simpa using hIeven.abs_le hT₀ y
      have ho : |Iodd y| ≤ Iodd ⟨fnAbs y.1, habs⟩ := by simpa using hIodd.abs_le hT₀ y
      exact (abs_sub _ _).trans (add_le_add he ho)
  have hP_eq : ∀ y : nonnegSubcone finSuppSeqSet,
      posVarCone S y = Ieven ⟨y.1, (mem_nonnegSubcone_iff.mp y.2).1⟩ := by
    intro y
    obtain ⟨hym, hy0⟩ := mem_nonnegSubcone_iff.mp y.2
    refine le_antisymm ((posVarCone_le_iff hT₀ hS y).mpr fun φ hφ0 hφy ↦ ?_) ?_
    · linarith [hIeven.mono hT₀ (x := φ) (y := ⟨y.1, hym⟩) hφy, hIodd.nonneg φ hφ0]
    · have hym' : y.1 ∈ finSuppSeqSet := hym
      obtain ⟨f, ⟨N, hN⟩, hf⟩ := hym
      have hf0 : ∀ n, 0 ≤ f n := fun n ↦
        EReal.coe_le_coe_iff.mp (by simpa [← hf] using hy0 n)
      let fe : ℕ → ℝ := fun n ↦ if n % 2 = 0 then f n else 0
      have hfe_mem : realToERealFn fe ∈ finSuppSeqSet :=
        ⟨fe, ⟨N, fun n hn ↦ by dsimp [fe]; split_ifs <;> simp [hN n hn]⟩, rfl⟩
      have hfe0 : 0 ≤ realToERealFn fe := by
        rw [← realToERealFn_zero, realToERealFn_le_iff]
        intro n; dsimp [fe]; split_ifs <;> [exact hf0 n; exact le_rfl]
      have hfey : realToERealFn fe ≤ y.1 := by
        rw [← hf, realToERealFn_le_iff]
        intro n; dsimp [fe]; split_ifs <;> [exact le_rfl; exact hf0 n]
      let φe : finSuppSeqSet := ⟨realToERealFn fe, hfe_mem⟩
      have hsupp_fe : ∀ n ≥ N, (φe.1 n).toReal = 0 := fun n hn ↦ by
        change (realToERealFn fe n).toReal = 0
        rw [realToERealFn_apply, EReal.toReal_coe]
        dsimp [fe]; split_ifs <;> simp [hN n hn]
      have hsupp_y : ∀ n ≥ N, (y.1 n).toReal = 0 := fun n hn ↦ by simp [← hf, hN n hn]
      have hSφe : S φe = Ieven ⟨y.1, hym'⟩ := by
        dsimp only [S, Ieven, Iodd]
        rw [finSuppIdxSum_eq_sum hidx_e φe N hsupp_fe,
          finSuppIdxSum_eq_sum hidx_o φe N hsupp_fe,
          finSuppIdxSum_eq_sum hidx_e ⟨y.1, hym'⟩ N hsupp_y]
        have he_eq : ∑ k ∈ Finset.range N, (φe.1 (2 * k)).toReal =
            ∑ k ∈ Finset.range N, (y.1 (2 * k)).toReal :=
          Finset.sum_congr rfl fun k _ ↦ by simp [φe, fe, ← hf]
        have ho_eq : ∑ k ∈ Finset.range N, (φe.1 (2 * k + 1)).toReal = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [φe, fe]
        rw [he_eq, ho_eq, sub_zero]
      exact hSφe ▸ le_posVarCone hS y hfe0 hfey
  have hSpos_eq : posPartFunctional hT₀ S = Ieven := by
    ext y
    rw [posPartFunctional_def, hP_eq, hP_eq, ← hIeven.map_sub hT₀]
    congr 1; ext n; obtain ⟨f, _, hf⟩ := y.2
    simp only [← hf, realToERealFn_apply, Pi.sup_apply, Pi.zero_apply, Pi.neg_apply,
      fnSub_apply, coe_sup_zero, ← EReal.coe_neg, erealSub_coe_coe]
    congr 1
    rcases le_total (f n) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  refine ⟨hS, hSpos_eq, ?_⟩
  ext y; simp [negPartFunctional_def, hSpos_eq, S]

/-- Counterexample on finitely supported real sequences on `ℕ` showing that
`\overline{I}_1(x) = \overline{I}_+(x) + \overline{I}_-(x)` fails under both `+` and `erealAdd`
when `{\overline{I}_+(x), \overline{I}_-(x)} = {⊤, ⊥}`: for
`S(f) = ∑_k f(2k) - ∑_k f(2k+1)` and `x(2k) = 1`, `x(2k+1) = -1`, one has
`\overline{I}_+(x) = ⊤`, `\overline{I}_-(x) = ⊥`, and `\overline{I}_1(x) = ⊤`. -/
theorem exists_counterexample_lemma_modlemma :
    ∃ (T₀ : Set (ℕ → EReal)) (hT₀ : IsExtendedVectorLattice T₀) (S : T₀ → ℝ),
      IsSIntegral T₀ S ∧
      ∃ x : ℕ → EReal,
        upperIntegral (posPartFunctional hT₀ S) x = ⊤ ∧
        upperIntegral (negPartFunctional hT₀ S) x = ⊥ ∧
        upperIntegral (modFunctional hT₀ S) x = ⊤ ∧
        upperIntegral (modFunctional hT₀ S) x ≠
          upperIntegral (posPartFunctional hT₀ S) x +
            upperIntegral (negPartFunctional hT₀ S) x ∧
        upperIntegral (modFunctional hT₀ S) x ≠
          erealAdd (upperIntegral (posPartFunctional hT₀ S) x)
            (upperIntegral (negPartFunctional hT₀ S) x) := by
  let hT₀ := isExtendedVectorLattice_finSuppSeqSet
  let Ieven := finSuppIdxSum (fun k ↦ 2 * k)
  let Iodd := finSuppIdxSum (fun k ↦ 2 * k + 1)
  let S : finSuppSeqSet → ℝ := fun y ↦ Ieven y - Iodd y
  have hidx_e : ∀ k, k ≤ 2 * k := fun _ ↦ by omega
  have hidx_o : ∀ k, k ≤ 2 * k + 1 := fun _ ↦ by omega
  have hIeven : IsIIntegral finSuppSeqSet Ieven := isIIntegral_finSuppIdxSum hidx_e
  have hIodd : IsIIntegral finSuppSeqSet Iodd := isIIntegral_finSuppIdxSum hidx_o
  obtain ⟨hS, hSpos_eq, hSneg_eq⟩ := finSupp_evenSubOdd_parts
  let x : ℕ → EReal := realToERealFn (fun n ↦ if n % 2 = 0 then 1 else -1)
  have hUpos : upperIntegral (posPartFunctional hT₀ S) x = ⊤ := by
    rw [hSpos_eq, eq_top_iff]
    refine le_upperIntegral_iff.mpr fun φ hφ ↦ ?_
    by_contra hntop
    have htop' : seqIntegral Ieven φ ≠ ⊤ := fun h ↦ hntop (h ▸ le_rfl)
    set s := (seqIntegral Ieven φ).toReal
    have hs : (s : EReal) = seqIntegral Ieven φ := EReal.coe_toReal htop' (seqIntegral_ne_bot _ φ)
    let v := (mem_seqIncClass_iff.mp φ.2).choose
    have hv : TendstoInc (fun m ↦ (v m).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
    obtain ⟨f₀, ⟨N₀, hN₀⟩, hf₀⟩ := (v 0).2
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * s)
    let M := max M₀ N₀
    have hev_all : ∀ K : ℕ, ∀ᶠ m in atTop,
        ∀ k ∈ Finset.range K, (1 / 2 : ℝ) < ((v m).1 (2 * k)).toReal := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
        have hgt : ((1 / 2 : ℝ) : EReal) < φ.1 (2 * K) :=
          (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 / 2 : ℝ) < 1)).trans_le
            (by simpa [x] using hφ (2 * K))
        have hevK : ∀ᶠ m in atTop, (1 / 2 : ℝ) < ((v m).1 (2 * K)).toReal := by
          filter_upwards [(tendsto_order.mp (hv.2 (2 * K))).1 _ hgt] with m hm
          obtain ⟨fm, _, hfm⟩ := (v m).2
          rw [← hfm, realToERealFn_apply, EReal.coe_lt_coe_iff] at hm
          simpa [← hfm] using hm
        filter_upwards [ih, hevK] with m hm₁ hm₂ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
        · exact hm₁ k (Finset.mem_range.mpr hlt)
        · exact hm₂
    obtain ⟨m, hm⟩ := (hev_all M).exists
    obtain ⟨fm, ⟨Nm, hNm⟩, hfm⟩ := (v m).2
    let R := max M Nm
    have hsum_ge : (M : ℝ) / 2 ≤ Ieven (v m) := by
      dsimp only [Ieven]
      rw [finSuppIdxSum_eq_sum hidx_e (v m) R
        (fun n hn ↦ by simp [← hfm, hNm n ((le_max_right M Nm).trans hn)])]
      have hle_R : ∑ k ∈ Finset.range M, ((v m).1 (2 * k)).toReal ≤
          ∑ k ∈ Finset.range R, ((v m).1 (2 * k)).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left M Nm))
          fun k _ hkM ↦ by
            have hk_ge : N₀ ≤ 2 * k := by
              have : M ≤ k := le_of_not_gt fun hlt ↦ hkM (Finset.mem_range.mpr hlt)
              have : N₀ ≤ M := le_max_right M₀ N₀
              omega
            have hv0_le := hv.1 (Nat.zero_le m) (2 * k)
            dsimp only at hv0_le
            rw [← hf₀, ← hfm, realToERealFn_apply, realToERealFn_apply, hN₀ (2 * k) hk_ge,
              EReal.coe_le_coe_iff] at hv0_le
            simpa [← hfm] using hv0_le
      have hle_M : ∑ _k ∈ Finset.range M, (1 / 2 : ℝ) ≤
          ∑ k ∈ Finset.range M, ((v m).1 (2 * k)).toReal :=
        Finset.sum_le_sum fun k hk ↦ (hm k hk).le
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_M
      linarith
    have hIm_le : (Ieven (v m) : EReal) ≤ seqIntegral Ieven φ := by
      rw [seqIntegral_eq_iSup hT₀ hIeven φ v hv]
      exact le_iSup (fun j ↦ (Ieven (v j) : EReal)) m
    rw [← hs, EReal.coe_le_coe_iff] at hIm_le
    linarith [show (M₀ : ℝ) ≤ (M : ℝ) from Nat.cast_le.mpr (le_max_left M₀ N₀)]
  have hUneg : upperIntegral (negPartFunctional hT₀ S) x = ⊥ := by
    rw [hSneg_eq, eq_bot_iff]
    refine ereal_le_of_forall_lt_coe fun r _ ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (-r)
    let uf : ℕ → ℕ → ℝ := fun m n ↦
      if n % 2 = 0 then (if n / 2 ≤ m then 1 else 0)
      else (if n / 2 < M then -1 else 0)
    have huf_supp : ∀ m n, n ≥ max (2 * m + 2) (2 * M) → uf m n = 0 := by
      intro m n hn
      have h1 : ¬(n / 2 ≤ m) := by have := le_max_left (2 * m + 2) (2 * M); omega
      have h2 : ¬(n / 2 < M) := by have := le_max_right (2 * m + 2) (2 * M); omega
      dsimp [uf]; split_ifs <;> simp_all
    let u : ℕ → finSuppSeqSet := fun m ↦ ⟨realToERealFn (uf m), ⟨uf m, ⟨_, huf_supp m⟩, rfl⟩⟩
    let φf : ℕ → EReal := realToERealFn (fun n ↦
      if n % 2 = 0 then 1 else (if n / 2 < M then -1 else 0))
    have hu_inc : TendstoInc (fun m ↦ (u m).1) φf := by
      refine ⟨fun m₁ m₂ hm n ↦ realToERealFn_le_iff.mpr (fun j ↦ ?_) n, fun n ↦ ?_⟩
      · dsimp [uf]
        split_ifs with he h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hm) h2
        · norm_num
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl
      · by_cases he : n % 2 = 0
        · refine tendsto_atTop_of_eventually_const (i₀ := n / 2) fun m hm ↦ ?_
          simp [u, uf, φf, he, hm]
        · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ by simp [u, uf, φf, he]
    let φ : seqIncClass finSuppSeqSet := ⟨φf, mem_seqIncClass_iff.mpr ⟨u, hu_inc⟩⟩
    have hx_le_φ : x ≤ φ.1 := realToERealFn_le_iff.mpr fun n ↦ by dsimp; split_ifs <;> norm_num
    have hIu : ∀ m, Iodd (u m) = -(M : ℝ) := by
      intro m
      let R := max (2 * m + 2) (2 * M)
      have hMR : M ≤ R := by have := le_max_right (2 * m + 2) (2 * M); omega
      dsimp only [Iodd]
      rw [finSuppIdxSum_eq_sum hidx_o (u m) R (fun n hn ↦ by simp [u, huf_supp m n hn])]
      have hterm : ∀ k, ((u m).1 (2 * k + 1)).toReal = if k < M then -1 else 0 := fun k ↦ by
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [u, uf, hdiv]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.range_mono hMR)
        (fun k _ hkM ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hkM),
        Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_range.mp hk) h)]
      simp
    have hIφ : seqIntegral Iodd φ = ((-(M : ℝ) : ℝ) : EReal) := by
      rw [seqIntegral_eq_iSup hT₀ hIodd φ u hu_inc]
      simp_rw [hIu, ciSup_const]
    exact (upperIntegral_le_seqIntegral Iodd φ hx_le_φ).trans
      (hIφ.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)))
  have hUmod : upperIntegral (modFunctional hT₀ S) x = ⊤ :=
    upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inl hUpos)
  refine ⟨finSuppSeqSet, hT₀, S, hS, x, hUpos, hUneg, hUmod, ?_, ?_⟩
  · rw [hUmod, hUpos, hUneg]; decide
  · rw [hUmod, hUpos, hUneg, erealAdd_top_bot]; decide

/-- An extended-real function `x` is both `S⁺`-integrable and `S⁻`-integrable if and only if `x`
is `|S|`-integrable. -/
theorem mem_integrableClass_modFunctional_iff (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) {x : X → EReal} :
    x ∈ integrableClass (posPartFunctional hT₀ S) ∧
        x ∈ integrableClass (negPartFunctional hT₀ S) ↔
      x ∈ integrableClass (modFunctional hT₀ S) := by
  have hI_pos := isIIntegral_posPartFunctional hT₀ hS
  have hI_neg := isIIntegral_negPartFunctional hT₀ hS
  refine ⟨fun ⟨hx_pos, hx_neg⟩ ↦ ?_, fun hx ↦ ?_⟩
  · set r_pos := daniellIntegral (posPartFunctional hT₀ S) ⟨x, hx_pos⟩
    set r_neg := daniellIntegral (negPartFunctional hT₀ S) ⟨x, hx_neg⟩
    have hU_pos : upperIntegral (posPartFunctional hT₀ S) x = (r_pos : EReal) :=
      (coe_daniellIntegral_eq_upperIntegral _ ⟨x, hx_pos⟩).symm
    have hU_neg : upperIntegral (negPartFunctional hT₀ S) x = (r_neg : EReal) :=
      (coe_daniellIntegral_eq_upperIntegral _ ⟨x, hx_neg⟩).symm
    have hUn_pos : upperIntegral (posPartFunctional hT₀ S) (-x) = ((-r_pos : ℝ) : EReal) := by
      rw [← neg_lowerIntegral, (coe_daniellIntegral_eq_lowerIntegral _ ⟨x, hx_pos⟩).symm,
        EReal.coe_neg]
    have hUn_neg : upperIntegral (negPartFunctional hT₀ S) (-x) = ((-r_neg : ℝ) : EReal) := by
      rw [← neg_lowerIntegral, (coe_daniellIntegral_eq_lowerIntegral _ ⟨x, hx_neg⟩).symm,
        EReal.coe_neg]
    have hU₁ : upperIntegral (modFunctional hT₀ S) x = ((r_pos + r_neg : ℝ) : EReal) := by
      rw [upperIntegral_modFunctional_eq_add hT₀ hS
        (by rw [hU_pos, hU_neg]; simp [EReal.coe_ne_top, EReal.coe_ne_bot]),
        hU_pos, hU_neg, EReal.coe_add]
    have hL₁ : lowerIntegral (modFunctional hT₀ S) x = ((r_pos + r_neg : ℝ) : EReal) := by
      rw [lowerIntegral_def, upperIntegral_modFunctional_eq_add hT₀ hS
        (by rw [hUn_pos, hUn_neg]; simp [EReal.coe_ne_top, EReal.coe_ne_bot]),
        hUn_pos, hUn_neg, ← EReal.coe_add, ← EReal.coe_neg]
      congr 1; ring
    exact mem_integrableClass_iff.mpr
      ⟨hL₁.trans hU₁.symm, hU₁ ▸ EReal.coe_ne_bot _, hU₁ ▸ EReal.coe_ne_top _⟩
  · obtain ⟨hLU₁, hb₁, ht₁⟩ := mem_integrableClass_iff.mp hx
    have hnt₁_neg : upperIntegral (modFunctional hT₀ S) (-x) ≠ ⊤ := by
      rw [← neg_lowerIntegral, hLU₁]; exact mt EReal.neg_eq_top_iff.mp hb₁
    have hU_pos_nt : upperIntegral (posPartFunctional hT₀ S) x ≠ ⊤ :=
      fun h ↦ ht₁ (upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inl h))
    have hU_neg_nt : upperIntegral (negPartFunctional hT₀ S) x ≠ ⊤ :=
      fun h ↦ ht₁ (upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inr h))
    have hUn_pos_nt : upperIntegral (posPartFunctional hT₀ S) (-x) ≠ ⊤ :=
      fun h ↦ hnt₁_neg (upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inl h))
    have hUn_neg_nt : upperIntegral (negPartFunctional hT₀ S) (-x) ≠ ⊤ :=
      fun h ↦ hnt₁_neg (upperIntegral_modFunctional_eq_top_of_eq_top hT₀ hS (.inr h))
    have hL_pos_nb : lowerIntegral (posPartFunctional hT₀ S) x ≠ ⊥ := by
      rw [lowerIntegral_def]; exact mt EReal.neg_eq_bot_iff.mp hUn_pos_nt
    have hL_neg_nb : lowerIntegral (negPartFunctional hT₀ S) x ≠ ⊥ := by
      rw [lowerIntegral_def]; exact mt EReal.neg_eq_bot_iff.mp hUn_neg_nt
    have hLU_pos := lowerIntegral_le_upperIntegral hT₀ hI_pos x
    have hLU_neg := lowerIntegral_le_upperIntegral hT₀ hI_neg x
    have hU_pos_nb : upperIntegral (posPartFunctional hT₀ S) x ≠ ⊥ :=
      fun hb ↦ hL_pos_nb (le_bot_iff.mp (hLU_pos.trans_eq hb))
    have hU_neg_nb : upperIntegral (negPartFunctional hT₀ S) x ≠ ⊥ :=
      fun hb ↦ hL_neg_nb (le_bot_iff.mp (hLU_neg.trans_eq hb))
    have hL_pos_nt : lowerIntegral (posPartFunctional hT₀ S) x ≠ ⊤ :=
      fun ht ↦ hU_pos_nt (top_le_iff.mp (ht ▸ hLU_pos))
    have hL_neg_nt : lowerIntegral (negPartFunctional hT₀ S) x ≠ ⊤ :=
      fun ht ↦ hU_neg_nt (top_le_iff.mp (ht ▸ hLU_neg))
    have hUn_pos_nb : upperIntegral (posPartFunctional hT₀ S) (-x) ≠ ⊥ := by
      rw [← neg_lowerIntegral]; exact mt EReal.neg_eq_bot_iff.mp hL_pos_nt
    have hUn_neg_nb : upperIntegral (negPartFunctional hT₀ S) (-x) ≠ ⊥ := by
      rw [← neg_lowerIntegral]; exact mt EReal.neg_eq_bot_iff.mp hL_neg_nt
    let u_pos : ℝ := (upperIntegral (posPartFunctional hT₀ S) x).toReal
    let u_neg : ℝ := (upperIntegral (negPartFunctional hT₀ S) x).toReal
    let l_pos : ℝ := (lowerIntegral (posPartFunctional hT₀ S) x).toReal
    let l_neg : ℝ := (lowerIntegral (negPartFunctional hT₀ S) x).toReal
    have hcU_pos : (u_pos : EReal) = upperIntegral (posPartFunctional hT₀ S) x :=
      EReal.coe_toReal hU_pos_nt hU_pos_nb
    have hcU_neg : (u_neg : EReal) = upperIntegral (negPartFunctional hT₀ S) x :=
      EReal.coe_toReal hU_neg_nt hU_neg_nb
    have hcL_pos : (l_pos : EReal) = lowerIntegral (posPartFunctional hT₀ S) x :=
      EReal.coe_toReal hL_pos_nt hL_pos_nb
    have hcL_neg : (l_neg : EReal) = lowerIntegral (negPartFunctional hT₀ S) x :=
      EReal.coe_toReal hL_neg_nt hL_neg_nb
    have hle_pos : l_pos ≤ u_pos := EReal.coe_le_coe_iff.mp (hcL_pos.symm ▸ hcU_pos.symm ▸ hLU_pos)
    have hle_neg : l_neg ≤ u_neg := EReal.coe_le_coe_iff.mp (hcL_neg.symm ▸ hcU_neg.symm ▸ hLU_neg)
    have hU₁_eq : upperIntegral (modFunctional hT₀ S) x = ((u_pos + u_neg : ℝ) : EReal) := by
      rw [upperIntegral_modFunctional_eq_add hT₀ hS
        (by simp [hU_pos_nt, hU_pos_nb, hU_neg_nt, hU_neg_nb]),
        ← hcU_pos, ← hcU_neg, EReal.coe_add]
    have hL₁_eq : lowerIntegral (modFunctional hT₀ S) x = ((l_pos + l_neg : ℝ) : EReal) := by
      rw [lowerIntegral_def, upperIntegral_modFunctional_eq_add hT₀ hS
        (by simp [hUn_pos_nt, hUn_pos_nb, hUn_neg_nt, hUn_neg_nb]),
        ← neg_lowerIntegral, ← neg_lowerIntegral, ← hcL_pos, ← hcL_neg,
        ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg]
      congr 1; ring
    have hsum_eq : l_pos + l_neg = u_pos + u_neg :=
      EReal.coe_eq_coe_iff.mp (hL₁_eq.symm.trans (hLU₁.trans hU₁_eq))
    have heq_pos : l_pos = u_pos := by linarith
    have heq_neg : l_neg = u_neg := by linarith
    exact ⟨mem_integrableClass_iff.mpr
        ⟨by rw [← hcL_pos, ← hcU_pos, heq_pos], hU_pos_nb, hU_pos_nt⟩,
      mem_integrableClass_iff.mpr
        ⟨by rw [← hcL_neg, ← hcU_neg, heq_neg], hU_neg_nb, hU_neg_nt⟩⟩

/-- Additivity `|𝒮|(x) = 𝒮₊(x) + 𝒮₋(x)` of the induced Daniell integrals on `ℒ_{|S|}`. -/
theorem daniellIntegral_modFunctional_eq_add (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) {x : X → EReal}
    (hx : x ∈ integrableClass (modFunctional hT₀ S))
    (hx_pos : x ∈ integrableClass (posPartFunctional hT₀ S))
    (hx_neg : x ∈ integrableClass (negPartFunctional hT₀ S)) :
    daniellIntegral (modFunctional hT₀ S) ⟨x, hx⟩ =
      daniellIntegral (posPartFunctional hT₀ S) ⟨x, hx_pos⟩ +
        daniellIntegral (negPartFunctional hT₀ S) ⟨x, hx_neg⟩ := by
  obtain ⟨_, hb_pos, ht_pos⟩ := mem_integrableClass_iff.mp hx_pos
  have hU_pos : upperIntegral (posPartFunctional hT₀ S) x =
      (daniellIntegral (posPartFunctional hT₀ S) ⟨x, hx_pos⟩ : EReal) :=
    (coe_daniellIntegral_eq_upperIntegral (posPartFunctional hT₀ S) ⟨x, hx_pos⟩).symm
  have hU_neg : upperIntegral (negPartFunctional hT₀ S) x =
      (daniellIntegral (negPartFunctional hT₀ S) ⟨x, hx_neg⟩ : EReal) :=
    (coe_daniellIntegral_eq_upperIntegral (negPartFunctional hT₀ S) ⟨x, hx_neg⟩).symm
  have hU₁ : upperIntegral (modFunctional hT₀ S) x =
      (daniellIntegral (modFunctional hT₀ S) ⟨x, hx⟩ : EReal) :=
    (coe_daniellIntegral_eq_upperIntegral (modFunctional hT₀ S) ⟨x, hx⟩).symm
  have heq := upperIntegral_modFunctional_eq_add hT₀ hS (x := x) (by simp [hb_pos, ht_pos])
  rw [hU₁, hU_pos, hU_neg, ← EReal.coe_add] at heq
  exact EReal.coe_eq_coe_iff.mp heq

/-- Coincidence of integrable classes `ℒ₊ ∩ ℒ₋ = ℒ`. -/
theorem integrableClass_posPart_inter_negPart_eq (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) :
    integrableClass (posPartFunctional hT₀ S) ∩
        integrableClass (negPartFunctional hT₀ S) =
      integrableClass (modFunctional hT₀ S) := by
  ext x
  exact mem_integrableClass_modFunctional_iff hT₀ hS

/-- The Daniell extension `𝒮 : ℒ_{|S|} → ℝ` of an `S`-integral `S`, defined by
`𝒮(x) = 𝒮₊(x) - 𝒮₋(x)`. -/
def extendedSIntegral {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {S : T₀ → ℝ} (hS : IsSIntegral T₀ S)
    (x : integrableClass (modFunctional hT₀ S)) : ℝ :=
  daniellIntegral (posPartFunctional hT₀ S)
      ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).1⟩ -
    daniellIntegral (negPartFunctional hT₀ S)
      ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).2⟩

theorem extendedSIntegral_def {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {S : T₀ → ℝ} (hS : IsSIntegral T₀ S)
    (x : integrableClass (modFunctional hT₀ S)) :
    extendedSIntegral hT₀ hS x =
      daniellIntegral (posPartFunctional hT₀ S)
          ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).1⟩ -
        daniellIntegral (negPartFunctional hT₀ S)
          ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).2⟩ := by rfl

/-- The extended functional `𝒮` agrees with `S` on `T₀ ⊆ ℒ_{|S|}`. -/
@[simp] theorem extendedSIntegral_of_mem (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) (x : T₀)
    (hx : x.1 ∈ integrableClass (modFunctional hT₀ S)) :
    extendedSIntegral hT₀ hS ⟨x.1, hx⟩ = S x := by
  have hI_pos := isIIntegral_posPartFunctional hT₀ hS
  have hI_neg := isIIntegral_negPartFunctional hT₀ hS
  rw [extendedSIntegral_def]
  have heq_pos : (⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr hx).1⟩ :
      integrableClass (posPartFunctional hT₀ S)) =
      ⟨x.1, subset_integrableClass hT₀ hI_pos x.2⟩ := rfl
  have heq_neg : (⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr hx).2⟩ :
      integrableClass (negPartFunctional hT₀ S)) =
      ⟨x.1, subset_integrableClass hT₀ hI_neg x.2⟩ := rfl
  rw [heq_pos, heq_neg, daniellIntegral_of_mem hT₀ hI_pos x, daniellIntegral_of_mem hT₀ hI_neg x,
    ← riesz_decomp_sub hT₀ S x]

/-- The extended functional `𝒮 : ℒ_{|S|} → ℝ` is an `S`-integral on `ℒ_{|S|}`, with `|𝒮|`
serving as the monotone dominating functional in (S3). -/
theorem isSIntegral_extendedSIntegral (hT₀ : IsExtendedVectorLattice T₀)
    (hS : IsSIntegral T₀ S) :
    IsSIntegral (integrableClass (modFunctional hT₀ S)) (extendedSIntegral hT₀ hS) where
  map_linComb := fun α β x y h ↦ by
    have hI_pos := isIIntegral_posPartFunctional hT₀ hS
    have hI_neg := isIIntegral_negPartFunctional hT₀ hS
    let x_pos : integrableClass (posPartFunctional hT₀ S) :=
      ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).1⟩
    let y_pos : integrableClass (posPartFunctional hT₀ S) :=
      ⟨y.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr y.2).1⟩
    let x_neg : integrableClass (negPartFunctional hT₀ S) :=
      ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).2⟩
    let y_neg : integrableClass (negPartFunctional hT₀ S) :=
      ⟨y.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr y.2).2⟩
    have h_pos := ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr h).1
    have h_neg := ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr h).2
    simp only [extendedSIntegral_def]
    rw [daniellIntegral_linComb hT₀ hI_pos α β x_pos y_pos h_pos,
      daniellIntegral_linComb hT₀ hI_neg α β x_neg y_neg h_neg]
    ring
  tendsto_zero_of_dec := fun u hu ↦ by
    have hJ_pos := isIIntegral_daniellIntegral hT₀ (isIIntegral_posPartFunctional hT₀ hS)
    have hJ_neg := isIIntegral_daniellIntegral hT₀ (isIIntegral_negPartFunctional hT₀ hS)
    let u_pos : ℕ → integrableClass (posPartFunctional hT₀ S) :=
      fun n ↦ ⟨(u n).1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr (u n).2).1⟩
    let u_neg : ℕ → integrableClass (negPartFunctional hT₀ S) :=
      fun n ↦ ⟨(u n).1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr (u n).2).2⟩
    simpa [extendedSIntegral_def] using
      (hJ_pos.tendsto_zero_of_dec u_pos hu).sub (hJ_neg.tendsto_zero_of_dec u_neg hu)
  exists_dom := by
    have hI_pos := isIIntegral_posPartFunctional hT₀ hS
    have hI_neg := isIIntegral_negPartFunctional hT₀ hS
    refine ⟨fun φ ↦ daniellIntegral (modFunctional hT₀ S)
        ⟨φ.1, (mem_nonnegSubcone_iff.mp φ.2).1⟩,
      fun φ ψ hφψ ↦ daniellIntegral_mono hφψ, fun x habs ↦ ?_⟩
    let x_pos : integrableClass (posPartFunctional hT₀ S) :=
      ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).1⟩
    let x_neg : integrableClass (negPartFunctional hT₀ S) :=
      ⟨x.1, ((mem_integrableClass_modFunctional_iff hT₀ hS).mpr x.2).2⟩
    have habs_pos := integrableClass_abs_mem hT₀ hI_pos x_pos.2
    have habs_neg := integrableClass_abs_mem hT₀ hI_neg x_neg.2
    calc |extendedSIntegral hT₀ hS x|
        = |daniellIntegral (posPartFunctional hT₀ S) x_pos -
            daniellIntegral (negPartFunctional hT₀ S) x_neg| := rfl
      _ ≤ |daniellIntegral (posPartFunctional hT₀ S) x_pos| +
            |daniellIntegral (negPartFunctional hT₀ S) x_neg| := abs_sub _ _
      _ ≤ daniellIntegral (posPartFunctional hT₀ S) ⟨fnAbs x.1, habs_pos⟩ +
            daniellIntegral (negPartFunctional hT₀ S) ⟨fnAbs x.1, habs_neg⟩ :=
          add_le_add (daniellIntegral_abs_le hT₀ hI_pos x_pos)
            (daniellIntegral_abs_le hT₀ hI_neg x_neg)
      _ = daniellIntegral (modFunctional hT₀ S) ⟨fnAbs x.1, habs⟩ :=
          (daniellIntegral_modFunctional_eq_add hT₀ hS habs habs_pos habs_neg).symm

end ExtendedSIntegral

end Papers.arxiv_2211_14964
