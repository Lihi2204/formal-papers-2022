module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10394.AbstractEntropy

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Abstract Generators and Expansiveness

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Section 3.1: positive and two-sided generators, positive expansiveness
and expansiveness, permanence properties under cofinal upper connections, conjugations, products,
and powers, entropy computation via generators and generator systems, and positively expansive
cofinal morphisms. All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Definitions: `IsPosGenerator`, `IsPosExpansive`, `IsGenerator`, `IsExpansive`,
  `IsPosGeneratorSystem`, `IsGeneratorSystem`, with `_def`/`_iff`, monotonicity, cofinality, and
  inverse-symmetry APIs.
- Zero-entropy morphism adapters: `.toZeroEntropy` conversions to constant zero entropy functions.
- Permanence properties: `isPosGenerator_of_cofinal_upperConnection`,
  `isPosExpansive_of_cofinal_upperConnection`, `isPosGenerator_iff_of_conjugation`,
  `isPosExpansive_iff_of_conjugate`, `isPosGenerator_of_prod_iff`, `isPosExpansive_of_prod_iff`,
  `isPosGenerator_of_iterate`, `isPosExpansive_of_iterate`, `isPosGenerator_iterate_dynCover`,
  `isPosExpansive_iterate_of_isLowerMap`, `isPosExpansive_iterate_iff`,
  `isGenerator_iff_of_conjugation`, `isExpansive_iff_of_conjugate`, `isGenerator_of_prod_iff`,
  `isExpansive_of_prod_iff`, `isExpansive_pow_iff`, `isExpansive_zpow_iff`, and the zero-exponent
  counterexample `exists_isExpansive_not_isExpansive_zpow_zero`.
- Expansiveness and entropy: `dynCover_dynCover_equiv`, `relEntropy_dynCover_eq`,
  `relEntropy_zpow_apply_eq`, `relEntropy_zDynCover_eq`,
  `abstractEntropy_eq_relEntropy_of_isPosGenerator`, `abstractEntropy_lt_top_of_isPosExpansive`,
  `abstractEntropy_eq_relEntropy_of_isGenerator`, `abstractEntropy_lt_top_of_isExpansive`,
  `abstractEntropy_eq_iSup_of_isPosGeneratorSystem`,
  `abstractEntropy_eq_iSup_of_isGeneratorSystem`.
- Positively expansive cofinal morphisms:
  `exists_antitone_cofinal_orbit_of_isPosExpansive_cofinal`,
  `abstractEntropy_eq_zero_of_isPosExpansive_cofinal_of_isFiniteEntropy`, and the infinite-entropy
  counterexample `exists_isPosExpansive_cofinal_lowerMorphism_entropy_top`.

## Source correspondence

Corresponds to `main.tex`:
, the unlabelled Proposition on permanence properties of expansiveness,
, , , ,
, and its unlabelled Corollary.

## Formalization Notes

1. Two-sided power assertion of the unlabelled Proposition in : the
   parenthetical "$n \in \mathbb{Z}$" omits $n \ne 0$. When $n = 0$, $e^0 = \mathrm{id}$ can fail
   to be expansive even when $e$ is an expansive entropy automorphism of a finite unital meet
   entropy space (`exists_isExpansive_not_isExpansive_zpow_zero`); the equivalence holds for all
   nonzero $n \in \mathbb{Z}$ (`isExpansive_zpow_iff`).
2. Unlabelled Corollary to : the conclusion $h(\lambda) = 0$ requires
   finiteness of the entropy function $h$ (`IsFiniteEntropy h`). On a non-finite unital meet
   entropy space, a positively expansive cofinal lower morphism can satisfy $h(\lambda) = \infty$
   (`exists_isPosExpansive_cofinal_lowerMorphism_entropy_top`).
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Generators and Expansiveness Definitions -/

section GeneratorDefs

variable {C : Type*} [LE C] [CoverMeet C]

/-- A cover `α` is a positive generator (positive expansivity cover) for `lam` iff every cover is
refined by some forward dynamical cover `dynCover lam α 0 m`. -/
def IsPosGenerator (lam : C → C) (α : C) : Prop :=
  ∀ β : C, ∃ m : ℕ, dynCover lam α 0 m ≤ β

/-- A map `lam` is positively expansive iff it admits a positive generator. -/
def IsPosExpansive (lam : C → C) : Prop := ∃ α : C, IsPosGenerator lam α

/-- A cover `α` is a two-sided generator (expansivity cover) for a bijection `e` iff every cover
is refined by some symmetric bilateral dynamical cover `zDynCover e α (-m) m`. -/
def IsGenerator (e : Equiv.Perm C) (α : C) : Prop :=
  ∀ β : C, ∃ m : ℕ, zDynCover e α (-(m : ℤ)) (m : ℤ) ≤ β

/-- A bijection `e` is expansive iff it admits a two-sided generator. -/
def IsExpansive (e : Equiv.Perm C) : Prop := ∃ α : C, IsGenerator e α

/-- Definitional unfolding of `IsPosGenerator`. -/
theorem isPosGenerator_def (lam : C → C) (α : C) :
    IsPosGenerator lam α = ∀ β : C, ∃ m : ℕ, dynCover lam α 0 m ≤ β := by rfl
/-- Characterization of `IsPosGenerator`. -/
@[simp, grind =] theorem isPosGenerator_iff {lam : C → C} {α : C} :
    IsPosGenerator lam α ↔ ∀ β : C, ∃ m : ℕ, dynCover lam α 0 m ≤ β := Iff.rfl
/-- Definitional unfolding of `IsPosExpansive`. -/
theorem isPosExpansive_def (lam : C → C) :
    IsPosExpansive lam = ∃ α : C, IsPosGenerator lam α := by rfl
/-- Characterization of `IsPosExpansive`. -/
theorem isPosExpansive_iff {lam : C → C} :
    IsPosExpansive lam ↔ ∃ α : C, IsPosGenerator lam α := Iff.rfl
/-- Definitional unfolding of `IsGenerator`. -/
theorem isGenerator_def (e : Equiv.Perm C) (α : C) :
    IsGenerator e α = ∀ β : C, ∃ m : ℕ, zDynCover e α (-(m : ℤ)) (m : ℤ) ≤ β := by rfl
/-- Characterization of `IsGenerator`. -/
@[simp, grind =] theorem isGenerator_iff {e : Equiv.Perm C} {α : C} :
    IsGenerator e α ↔ ∀ β : C, ∃ m : ℕ, zDynCover e α (-(m : ℤ)) (m : ℤ) ≤ β := Iff.rfl
/-- Definitional unfolding of `IsExpansive`. -/
theorem isExpansive_def (e : Equiv.Perm C) :
    IsExpansive e = ∃ α : C, IsGenerator e α := by rfl
/-- Characterization of `IsExpansive`. -/
theorem isExpansive_iff {e : Equiv.Perm C} :
    IsExpansive e ↔ ∃ α : C, IsGenerator e α := Iff.rfl

/-- A positive generator witnesses positive expansiveness. -/
theorem IsPosGenerator.isPosExpansive {lam : C → C} {α : C} (h : IsPosGenerator lam α) :
    IsPosExpansive lam := ⟨α, h⟩
/-- A two-sided generator witnesses expansiveness. -/
theorem IsGenerator.isExpansive {e : Equiv.Perm C} {α : C} (h : IsGenerator e α) :
    IsExpansive e := ⟨α, h⟩

/-- Positive generators are characterized by cofinality of their forward dynamical covers. -/
theorem isPosGenerator_iff_isCofinalSet_dynCover {lam : C → C} {α : C} :
    IsPosGenerator lam α ↔ IsCofinalSet (Set.range fun m : ℕ ↦ dynCover lam α 0 m) :=
  ⟨fun h β ↦ let ⟨m, hm⟩ := h β; ⟨dynCover lam α 0 m, ⟨m, rfl⟩, hm⟩,
   fun h β ↦ let ⟨_, ⟨m, rfl⟩, hm⟩ := h β; ⟨m, hm⟩⟩
/-- The forward dynamical covers of a positive generator form a cofinal set. -/
theorem IsPosGenerator.isCofinalSet_dynCover {lam : C → C} {α : C} (h : IsPosGenerator lam α) :
    IsCofinalSet (Set.range fun m : ℕ ↦ dynCover lam α 0 m) :=
  isPosGenerator_iff_isCofinalSet_dynCover.mp h
/-- Two-sided generators are characterized by cofinality of their bilateral dynamical covers. -/
theorem isGenerator_iff_isCofinalSet_zDynCover {e : Equiv.Perm C} {α : C} :
    IsGenerator e α ↔
      IsCofinalSet (Set.range fun m : ℕ ↦ zDynCover e α (-(m : ℤ)) (m : ℤ)) :=
  ⟨fun h β ↦ let ⟨m, hm⟩ := h β; ⟨zDynCover e α (-(m : ℤ)) (m : ℤ), ⟨m, rfl⟩, hm⟩,
   fun h β ↦ let ⟨_, ⟨m, rfl⟩, hm⟩ := h β; ⟨m, hm⟩⟩
/-- The bilateral dynamical covers of a two-sided generator form a cofinal set. -/
theorem IsGenerator.isCofinalSet_zDynCover {e : Equiv.Perm C} {α : C} (h : IsGenerator e α) :
    IsCofinalSet (Set.range fun m : ℕ ↦ zDynCover e α (-(m : ℤ)) (m : ℤ)) :=
  isGenerator_iff_isCofinalSet_zDynCover.mp h

end GeneratorDefs

section GeneratorBasicProps

variable {C : Type*} [Preorder C] [CoverMeet C]

omit [CoverMeet C] in
/-- Integer powers of a bi-monotone permutation are monotone. -/
theorem IsBiMonotone.zpow_monotone {e : Equiv.Perm C} (he : IsBiMonotone e) (k : ℤ) :
    Monotone ⇑(e ^ k) := by
  cases k with
  | ofNat n => change Monotone ⇑(e ^ n); rw [Equiv.Perm.coe_pow]; exact he.1.iterate n
  | negSucc n =>
    have hcoe : (⇑(e ^ Int.negSucc n) : C → C) = (⇑e.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hcoe]; exact he.2.iterate (n + 1)

/-- Monotonicity of `zDynCover` in the cover argument for bi-monotone permutations. -/
theorem zDynCover_mono [IsCoverSpace C] {e : Equiv.Perm C} (he : IsBiMonotone e)
    {α β : C} (hab : α ≤ β) (n m : ℤ) : zDynCover e α n m ≤ zDynCover e β n m := by
  rw [zDynCover_def, zDynCover_def]
  exact iterMeet_mono (Nat.zero_le _) fun k _ _ ↦ he.zpow_monotone (n + (k : ℤ)) hab

/-- Cover-equivalence congruence of `zDynCover` for bi-monotone permutations. -/
theorem zDynCover_coverEquiv [IsCoverSpace C] {e : Equiv.Perm C} (he : IsBiMonotone e)
    {α β : C} (hab : α ≈ᶜ β) (n m : ℤ) : zDynCover e α n m ≈ᶜ zDynCover e β n m :=
  ⟨zDynCover_mono he hab.1 n m, zDynCover_mono he hab.2 n m⟩

/-- Any refinement of a positive generator for a monotone map is a positive generator. -/
theorem IsPosGenerator.of_le [IsCoverSpace C] {lam : C → C} (hlam : Monotone lam)
    {α' α : C} (hle : α' ≤ α) (h : IsPosGenerator lam α) : IsPosGenerator lam α' :=
  fun β ↦ let ⟨m, hm⟩ := h β; ⟨m, (dynCover_mono hlam hle 0 m).trans hm⟩
/-- Cover-equivalent covers share the positive-generator property for monotone maps. -/
theorem isPosGenerator_iff_of_coverEquiv [IsCoverSpace C] {lam : C → C} (hlam : Monotone lam)
    {α β : C} (hab : α ≈ᶜ β) : IsPosGenerator lam α ↔ IsPosGenerator lam β :=
  ⟨fun h ↦ h.of_le hlam hab.2, fun h ↦ h.of_le hlam hab.1⟩
/-- Any refinement of a two-sided generator for a bi-monotone bijection is a generator. -/
theorem IsGenerator.of_le [IsCoverSpace C] {e : Equiv.Perm C} (he : IsBiMonotone e)
    {α' α : C} (hle : α' ≤ α) (h : IsGenerator e α) : IsGenerator e α' :=
  fun β ↦ let ⟨m, hm⟩ := h β; ⟨m, (zDynCover_mono he hle _ _).trans hm⟩
/-- Cover-equivalent covers share the two-sided generator property for bi-monotone bijections. -/
theorem isGenerator_iff_of_coverEquiv [IsCoverSpace C] {e : Equiv.Perm C} (he : IsBiMonotone e)
    {α β : C} (hab : α ≈ᶜ β) : IsGenerator e α ↔ IsGenerator e β :=
  ⟨fun h ↦ h.of_le he hab.2, fun h ↦ h.of_le he hab.1⟩

/-- Every positive generator for a bijection is also a two-sided generator. -/
theorem IsPosGenerator.toIsGenerator [IsCoverSpace C] {e : Equiv.Perm C} {α : C}
    (h : IsPosGenerator e α) : IsGenerator e α := fun β ↦ by
  obtain ⟨m, hm⟩ := h β
  have h0 : zDynCover e α (0 : ℤ) (m : ℤ) = dynCover e α 0 m := by
    simpa only [Nat.cast_zero] using zDynCover_natCast e α (Nat.zero_le m)
  exact ⟨m, (zDynCover_le_zDynCover e α (n' := -(m : ℤ)) (n := (0 : ℤ))
    (m := (m : ℤ)) (m' := (m : ℤ)) (by omega) le_rfl (by omega)).trans (h0.trans_le hm)⟩
/-- Every positively expansive bijection is expansive. -/
theorem IsPosExpansive.toIsExpansive [IsCoverSpace C] {e : Equiv.Perm C}
    (h : IsPosExpansive e) : IsExpansive e := let ⟨α, hα⟩ := h; ⟨α, hα.toIsGenerator⟩

/-- On a commutative cover space, `e` and `e.symm` have the same two-sided generators. -/
theorem isGenerator_symm_iff [IsCoverSpace C] [IsCommCoverSpace C]
    {e : Equiv.Perm C} {α : C} : IsGenerator e.symm α ↔ IsGenerator e α :=
  ⟨fun h β ↦ let ⟨m, hm⟩ := h β; ⟨m, (zDynCover_inv_equiv e α m).1.trans hm⟩,
   fun h β ↦ let ⟨m, hm⟩ := h β; ⟨m, (zDynCover_inv_equiv e α m).2.trans hm⟩⟩
/-- On a commutative cover space, `e` and `e⁻¹` have the same two-sided generators. -/
theorem isGenerator_inv_iff [IsCoverSpace C] [IsCommCoverSpace C]
    {e : Equiv.Perm C} {α : C} : IsGenerator e⁻¹ α ↔ IsGenerator e α := isGenerator_symm_iff
/-- On a commutative cover space, `e.symm` is expansive iff `e` is expansive. -/
theorem isExpansive_symm_iff [IsCoverSpace C] [IsCommCoverSpace C] {e : Equiv.Perm C} :
    IsExpansive e.symm ↔ IsExpansive e := exists_congr fun _ ↦ isGenerator_symm_iff
/-- On a commutative cover space, `e⁻¹` is expansive iff `e` is expansive. -/
theorem isExpansive_inv_iff [IsCoverSpace C] [IsCommCoverSpace C] {e : Equiv.Perm C} :
    IsExpansive e⁻¹ ↔ IsExpansive e := isExpansive_symm_iff

end GeneratorBasicProps

/-! ### Zero-Entropy Cover-Space Morphism Adapters -/

section ZeroEntropyAdapters

variable {C₁ C₂ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]
  {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}

/-- Forget entropy bounds on a lower map. -/
theorem IsLowerMap.toZeroEntropy {f : C₁ → C₂} (hf : IsLowerMap h₁ h₂ f) :
    IsLowerMap (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, hf.2.1, fun _ ↦ le_rfl⟩
/-- Forget entropy bounds on an upper map. -/
theorem IsUpperMap.toZeroEntropy {f : C₁ → C₂} (hf : IsUpperMap h₁ h₂ f) :
    IsUpperMap (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, hf.2.1, fun _ ↦ le_rfl⟩
/-- Forget entropy bounds on a lower morphism. -/
theorem IsLowerMorphism.toZeroEntropy {f : C₁ → C₂} (hf : IsLowerMorphism h₁ h₂ f) :
    IsLowerMorphism (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, hf.2.1, fun _ ↦ le_rfl⟩
/-- Forget entropy bounds on an upper morphism. -/
theorem IsUpperMorphism.toZeroEntropy {f : C₁ → C₂} (hf : IsUpperMorphism h₁ h₂ f) :
    IsUpperMorphism (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, hf.2.1, fun _ ↦ le_rfl⟩
/-- Forget entropy preservation on a homomorphism. -/
theorem IsEntropyHom.toZeroEntropy {f : C₁ → C₂} (hf : IsEntropyHom h₁ h₂ f) :
    IsEntropyHom (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, hf.2.1, fun _ ↦ rfl⟩
/-- Forget entropy preservation on an isomorphism. -/
theorem IsEntropyIso.toZeroEntropy {e : C₁ ≃ C₂} (he : IsEntropyIso h₁ h₂ e) :
    IsEntropyIso (fun _ ↦ 0) (fun _ ↦ 0) e := ⟨he.1.toZeroEntropy, he.2.toZeroEntropy⟩
/-- Every entropy isomorphism is bi-monotone. -/
theorem IsEntropyIso.toIsBiMonotone {e : C₁ ≃ C₂} (he : IsEntropyIso h₁ h₂ e) :
    IsBiMonotone e := ⟨he.1.1, he.2.1⟩
/-- Forget entropy bounds on a lower connection. -/
theorem IsLowerConnection.toZeroEntropy {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsLowerConnection h₁ h₂ lam₁ lam₂ μ) :
    IsLowerConnection (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ μ := ⟨hμ.1.toZeroEntropy, hμ.2⟩
/-- Forget entropy bounds on an upper connection. -/
theorem IsUpperConnection.toZeroEntropy {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsUpperConnection h₁ h₂ lam₁ lam₂ μ) :
    IsUpperConnection (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ μ := ⟨hμ.1.toZeroEntropy, hμ.2⟩
/-- Forget entropy bounds on a connection. -/
theorem IsConnection.toZeroEntropy {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsConnection h₁ h₂ lam₁ lam₂ μ) :
    IsConnection (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ μ := ⟨hμ.1.toZeroEntropy, hμ.2⟩
/-- Forget entropy bounds on a conjugation. -/
theorem IsConjugation.toZeroEntropy {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {e : C₁ ≃ C₂}
    (he : IsConjugation h₁ h₂ lam₁ lam₂ e) :
    IsConjugation (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ e := ⟨he.1.toZeroEntropy, he.2⟩
/-- Forget entropy bounds on conjugacy. -/
theorem AreConjugate.toZeroEntropy {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (h : AreConjugate h₁ h₂ lam₁ lam₂) :
    AreConjugate (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ := let ⟨e, he⟩ := h; ⟨e, he.toZeroEntropy⟩
/-- Every cover morphism is a lower map for constant zero entropy functions. -/
theorem IsCoverMorphism.toIsLowerMap_zero {f : C₁ → C₂} (hf : IsCoverMorphism f) :
    IsLowerMap (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, fun α β ↦ (hf.2 α β).1, fun _ ↦ le_rfl⟩
/-- Every cover morphism is an upper map for constant zero entropy functions. -/
theorem IsCoverMorphism.toIsUpperMap_zero {f : C₁ → C₂} (hf : IsCoverMorphism f) :
    IsUpperMap (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, fun α β ↦ (hf.2 α β).2, fun _ ↦ le_rfl⟩
/-- Every cover morphism is an entropy homomorphism for constant zero entropy functions. -/
theorem IsCoverMorphism.toIsEntropyHom_zero {f : C₁ → C₂} (hf : IsCoverMorphism f) :
    IsEntropyHom (fun _ ↦ 0) (fun _ ↦ 0) f := ⟨hf.1, hf.2, fun _ ↦ rfl⟩

end ZeroEntropyAdapters

/-! ### Basic Permanence Properties of Expansiveness -/

section PermanenceProperties

section ConnectionsAndConjugations

variable {C₁ C₂ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]

/-- Cofinal upper connections push positive generators forward. -/
theorem isPosGenerator_of_cofinal_upperConnection [IsCoverSpace C₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂} {α₁ : C₁}
    (hα₁ : IsPosGenerator lam₁ α₁) (hcof : IsCofinalMap μ)
    (hμ : IsUpperConnection (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    IsPosGenerator lam₂ (μ α₁) := fun β₂ ↦ by
  obtain ⟨β₁, hβ₁⟩ := hcof β₂; obtain ⟨m, hm⟩ := hα₁ β₁
  exact ⟨m, (hμ.dynCover_le_map hlam₂ α₁ (Nat.zero_le m)).trans ((hμ.1.1 hm).trans hβ₁)⟩

/-- Cofinal upper connections preserve positive expansiveness. -/
theorem isPosExpansive_of_cofinal_upperConnection [IsCoverSpace C₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (h₁ : IsPosExpansive lam₁) (hcof : IsCofinalMap μ)
    (hμ : IsUpperConnection (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    IsPosExpansive lam₂ :=
  let ⟨α₁, hα₁⟩ := h₁; ⟨μ α₁, isPosGenerator_of_cofinal_upperConnection hα₁ hcof hμ hlam₂⟩

/-- Conjugations preserve and reflect positive generators for monotone maps. -/
theorem isPosGenerator_iff_of_conjugation [IsCoverSpace C₁] [IsCoverSpace C₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {φ : C₁ ≃ C₂}
    (hlam₁ : Monotone lam₁) (hlam₂ : Monotone lam₂)
    (hφ : IsConjugation (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂ φ) (α₁ : C₁) :
    IsPosGenerator lam₁ α₁ ↔ IsPosGenerator lam₂ (φ α₁) := by
  refine ⟨fun h ↦ isPosGenerator_of_cofinal_upperConnection h
      (isCofinalMap_of_surjective φ.surjective)
      (isConnection_iff_lower_and_upper.mp ⟨hφ.1.1, hφ.2⟩).2 hlam₂, fun h ↦ ?_⟩
  have hsymm := hφ.symm
  simpa only [Equiv.symm_apply_apply] using isPosGenerator_of_cofinal_upperConnection h
    (isCofinalMap_of_surjective φ.symm.surjective)
    (isConnection_iff_lower_and_upper.mp ⟨hsymm.1.1, hsymm.2⟩).2 hlam₁

/-- Conjugate monotone maps have equivalent positive expansiveness. -/
theorem isPosExpansive_iff_of_conjugate [IsCoverSpace C₁] [IsCoverSpace C₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (hlam₁ : Monotone lam₁) (hlam₂ : Monotone lam₂)
    (hconj : AreConjugate (fun _ ↦ 0) (fun _ ↦ 0) lam₁ lam₂) :
    IsPosExpansive lam₁ ↔ IsPosExpansive lam₂ := by
  obtain ⟨φ, hφ⟩ := hconj
  refine ⟨fun ⟨α₁, hα₁⟩ ↦ ⟨φ α₁, (isPosGenerator_iff_of_conjugation hlam₁ hlam₂ hφ α₁).mp hα₁⟩,
    fun ⟨α₂, hα₂⟩ ↦ ⟨φ.symm α₂, (isPosGenerator_iff_of_conjugation hlam₁ hlam₂ hφ _).mpr ?_⟩⟩
  simpa only [Equiv.apply_symm_apply] using hα₂

/-- A conjugation between bijections is also a conjugation between their inverses when the target
inverse is monotone. -/
theorem IsConjugation.symm_perm {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂} {φ : C₁ ≃ C₂}
    (hφ : IsConjugation h₁ h₂ e₁ e₂ φ) (he₂ : Monotone e₂.symm) :
    IsConjugation h₁ h₂ e₁.symm e₂.symm φ := by
  refine ⟨hφ.1, fun α ↦ ?_⟩
  have hrel := hφ.2 (e₁.symm α); rw [Equiv.apply_symm_apply] at hrel
  exact ⟨by simpa only [Equiv.symm_apply_apply] using he₂ hrel.2,
    by simpa only [Equiv.symm_apply_apply] using he₂ hrel.1⟩

private lemma IsConjugation.zpow_equiv {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂} {φ : C₁ ≃ C₂}
    (hφ : IsConjugation h₁ h₂ e₁ e₂ φ) (he₂ : IsBiMonotone e₂) (k : ℤ) (α : C₁) :
    φ ((e₁ ^ k) α) ≈ᶜ (e₂ ^ k) (φ α) := by
  cases k with
  | ofNat n =>
    change φ ((e₁ ^ n) α) ≈ᶜ (e₂ ^ n) (φ α)
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact (IsConnection.iterate ⟨hφ.1.1, hφ.2⟩ he₂.1 n).2 α
  | negSucc n =>
    have hc₁ : (⇑(e₁ ^ Int.negSucc n) : C₁ → C₁) = (⇑e₁.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    have hc₂ : (⇑(e₂ ^ Int.negSucc n) : C₂ → C₂) = (⇑e₂.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hc₁, hc₂]
    have hinv := hφ.symm_perm he₂.2
    exact (IsConnection.iterate ⟨hinv.1.1, hinv.2⟩ he₂.2 (n + 1)).2 α

/-- A conjugation maps bilateral dynamical covers to equivalent bilateral dynamical covers. -/
theorem IsConjugation.map_zDynCover_equiv [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂} {φ : C₁ ≃ C₂}
    (hφ : IsConjugation h₁ h₂ e₁ e₂ φ) (he₂ : IsBiMonotone e₂) (α : C₁) (n m : ℤ) :
    φ (zDynCover e₁ α n m) ≈ᶜ zDynCover e₂ (φ α) n m := by
  rw [zDynCover_def, zDynCover_def]
  refine (hφ.1.1.toIsCoverMorphism.map_iterMeet
    (fun k : ℕ ↦ (e₁ ^ (n + (k : ℤ))) α) (Nat.zero_le _)).trans ?_
  exact ⟨iterMeet_mono (Nat.zero_le _) fun k _ _ ↦ (hφ.zpow_equiv he₂ (n + (k : ℤ)) α).1,
    iterMeet_mono (Nat.zero_le _) fun k _ _ ↦ (hφ.zpow_equiv he₂ (n + (k : ℤ)) α).2⟩

/-- Conjugations preserve and reflect two-sided generators for bi-monotone bijections. -/
theorem isGenerator_iff_of_conjugation [IsCoverSpace C₁] [IsCoverSpace C₂]
    {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂} {φ : C₁ ≃ C₂}
    (he₁ : IsBiMonotone e₁) (he₂ : IsBiMonotone e₂)
    (hφ : IsConjugation (fun _ ↦ 0) (fun _ ↦ 0) e₁ e₂ φ) (α₁ : C₁) :
    IsGenerator e₁ α₁ ↔ IsGenerator e₂ (φ α₁) := by
  refine ⟨fun h β₂ ↦ ?_, fun h β₁ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (φ.symm β₂)
    refine ⟨m, (hφ.map_zDynCover_equiv he₂ α₁ (-(m : ℤ)) (m : ℤ)).2.trans ?_⟩
    simpa only [Equiv.apply_symm_apply] using hφ.1.1.1 hm
  · obtain ⟨m, hm⟩ := h (φ β₁); have hsymm := hφ.symm
    exact ⟨m, by simpa only [Equiv.symm_apply_apply] using
      (hsymm.map_zDynCover_equiv he₁ (φ α₁) (-(m : ℤ)) (m : ℤ)).2.trans (hsymm.1.1.1 hm)⟩

/-- Conjugate bi-monotone bijections have equivalent expansiveness. -/
theorem isExpansive_iff_of_conjugate [IsCoverSpace C₁] [IsCoverSpace C₂]
    {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂}
    (he₁ : IsBiMonotone e₁) (he₂ : IsBiMonotone e₂)
    (hconj : AreConjugate (fun _ ↦ 0) (fun _ ↦ 0) e₁ e₂) :
    IsExpansive e₁ ↔ IsExpansive e₂ := by
  obtain ⟨φ, hφ⟩ := hconj
  refine ⟨fun ⟨α₁, hα₁⟩ ↦ ⟨φ α₁, (isGenerator_iff_of_conjugation he₁ he₂ hφ α₁).mp hα₁⟩,
    fun ⟨α₂, hα₂⟩ ↦ ⟨φ.symm α₂, (isGenerator_iff_of_conjugation he₁ he₂ hφ _).mpr ?_⟩⟩
  simpa only [Equiv.apply_symm_apply] using hα₂

end ConnectionsAndConjugations

section Products

variable {P C₁ C₂ : Type*}

private lemma prod_iterMeet_eq [CoverMeet P] [CoverMeet C₁] [CoverMeet C₂]
    (φ : P ≃ C₁ × C₂)
    (h_meet : ∀ p q : P, φ (p ⊓ᶜ q) = ((φ p).1 ⊓ᶜ (φ q).1, (φ p).2 ⊓ᶜ (φ q).2))
    (g : ℕ → P) (n m : ℕ) :
    φ (iterMeet g n m) =
      (iterMeet (fun k ↦ (φ (g k)).1) n m, iterMeet (fun k ↦ (φ (g k)).2) n m) := by
  by_cases hnm : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right g (by omega), h_meet,
        ih (Nat.le_add_right n d), iterMeet_succ_right _ (by omega),
        iterMeet_succ_right _ (by omega)]
  · rw [iterMeet_of_le g (le_of_not_ge hnm), iterMeet_of_le _ (le_of_not_ge hnm),
      iterMeet_of_le _ (le_of_not_ge hnm)]

private lemma prod_iterate_eq {f : P → P} {f₁ : C₁ → C₁} {f₂ : C₂ → C₂} (φ : P ≃ C₁ × C₂)
    (h_map : ∀ p : P, φ (f p) = (f₁ (φ p).1, f₂ (φ p).2)) :
    ∀ (k : ℕ) (p : P), φ (f^[k] p) = (f₁^[k] (φ p).1, f₂^[k] (φ p).2)
  | 0, _ => rfl
  | k + 1, p => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      h_map, prod_iterate_eq φ h_map k p]

private lemma prod_zpow_eq {e : Equiv.Perm P} {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂}
    (φ : P ≃ C₁ × C₂) (h_map : ∀ p : P, φ (e p) = (e₁ (φ p).1, e₂ (φ p).2)) (k : ℤ) (p : P) :
    φ ((e ^ k) p) = ((e₁ ^ k) (φ p).1, (e₂ ^ k) (φ p).2) := by
  have h_symm (q : P) : φ (e.symm q) = (e₁.symm (φ q).1, e₂.symm (φ q).2) := by
    have h1 := h_map (e.symm q); rw [Equiv.apply_symm_apply] at h1
    exact Prod.ext (e₁.symm_apply_eq.mpr (congrArg Prod.fst h1)).symm
      (e₂.symm_apply_eq.mpr (congrArg Prod.snd h1)).symm
  cases k with
  | ofNat n =>
    change φ ((e ^ n) p) = ((e₁ ^ n) (φ p).1, (e₂ ^ n) (φ p).2)
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact prod_iterate_eq φ h_map n p
  | negSucc n =>
    have hc : (⇑(e ^ Int.negSucc n) : P → P) = (⇑e.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    have hc₁ : (⇑(e₁ ^ Int.negSucc n) : C₁ → C₁) = (⇑e₁.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    have hc₂ : (⇑(e₂ ^ Int.negSucc n) : C₂ → C₂) = (⇑e₂.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hc, hc₁, hc₂]; exact prod_iterate_eq φ h_symm (n + 1) p

variable [LE P] [CoverMeet P] [Preorder C₁] [CoverMeet C₁] [IsCoverSpace C₁]
  [Preorder C₂] [CoverMeet C₂] [IsCoverSpace C₂]

/-- A cover in a binary product/coproduct cover space is a positive generator iff both coordinates
are positive generators. -/
theorem isPosGenerator_of_prod_iff {lam : P → P} {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (φ : P ≃ C₁ × C₂)
    (h_le : ∀ p q : P, p ≤ q ↔ (φ p).1 ≤ (φ q).1 ∧ (φ p).2 ≤ (φ q).2)
    (h_meet : ∀ p q : P, φ (p ⊓ᶜ q) = ((φ p).1 ⊓ᶜ (φ q).1, (φ p).2 ⊓ᶜ (φ q).2))
    (h_map : ∀ p : P, φ (lam p) = (lam₁ (φ p).1, lam₂ (φ p).2)) (p : P) :
    IsPosGenerator lam p ↔ IsPosGenerator lam₁ (φ p).1 ∧ IsPosGenerator lam₂ (φ p).2 := by
  have hdyn (m : ℕ) :
      φ (dynCover lam p 0 m) = (dynCover lam₁ (φ p).1 0 m, dynCover lam₂ (φ p).2 0 m) := by
    rw [dynCover_def, dynCover_def, dynCover_def, prod_iterMeet_eq φ h_meet]
    simp only [prod_iterate_eq φ h_map]
  refine ⟨fun hp ↦ ⟨fun β₁ ↦ ?_, fun β₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ q ↦ ?_⟩
  · obtain ⟨β₂⟩ := IsCoverSpace.nonempty (C := C₂)
    obtain ⟨m, hm⟩ := hp (φ.symm (β₁, β₂))
    have hc := (h_le _ _).mp hm; rw [hdyn m, Equiv.apply_symm_apply] at hc; exact ⟨m, hc.1⟩
  · obtain ⟨β₁⟩ := IsCoverSpace.nonempty (C := C₁)
    obtain ⟨m, hm⟩ := hp (φ.symm (β₁, β₂))
    have hc := (h_le _ _).mp hm; rw [hdyn m, Equiv.apply_symm_apply] at hc; exact ⟨m, hc.2⟩
  · obtain ⟨m₁, hm₁⟩ := h₁ (φ q).1; obtain ⟨m₂, hm₂⟩ := h₂ (φ q).2
    refine ⟨max m₁ m₂, (h_le _ _).mpr ?_⟩; rw [hdyn (max m₁ m₂)]
    exact ⟨(dynCover_le_dynCover lam₁ _ le_rfl (le_max_left m₁ m₂) (Nat.zero_le m₁)).trans hm₁,
      (dynCover_le_dynCover lam₂ _ le_rfl (le_max_right m₁ m₂) (Nat.zero_le m₂)).trans hm₂⟩

/-- A componentwise map on a binary product/coproduct cover space is positively expansive iff both
factors are positively expansive. -/
theorem isPosExpansive_of_prod_iff {lam : P → P} {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (φ : P ≃ C₁ × C₂)
    (h_le : ∀ p q : P, p ≤ q ↔ (φ p).1 ≤ (φ q).1 ∧ (φ p).2 ≤ (φ q).2)
    (h_meet : ∀ p q : P, φ (p ⊓ᶜ q) = ((φ p).1 ⊓ᶜ (φ q).1, (φ p).2 ⊓ᶜ (φ q).2))
    (h_map : ∀ p : P, φ (lam p) = (lam₁ (φ p).1, lam₂ (φ p).2)) :
    IsPosExpansive lam ↔ IsPosExpansive lam₁ ∧ IsPosExpansive lam₂ := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨⟨α₁, h₁⟩, ⟨α₂, h₂⟩⟩ ↦ ?_⟩
  · have ⟨h₁, h₂⟩ := (isPosGenerator_of_prod_iff φ h_le h_meet h_map p).mp hp
    exact ⟨⟨(φ p).1, h₁⟩, ⟨(φ p).2, h₂⟩⟩
  · refine ⟨φ.symm (α₁, α₂), (isPosGenerator_of_prod_iff φ h_le h_meet h_map _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using And.intro h₁ h₂

/-- A cover in a binary product/coproduct cover space is a two-sided generator iff both
coordinates are two-sided generators. -/
theorem isGenerator_of_prod_iff {e : Equiv.Perm P} {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂}
    (φ : P ≃ C₁ × C₂)
    (h_le : ∀ p q : P, p ≤ q ↔ (φ p).1 ≤ (φ q).1 ∧ (φ p).2 ≤ (φ q).2)
    (h_meet : ∀ p q : P, φ (p ⊓ᶜ q) = ((φ p).1 ⊓ᶜ (φ q).1, (φ p).2 ⊓ᶜ (φ q).2))
    (h_map : ∀ p : P, φ (e p) = (e₁ (φ p).1, e₂ (φ p).2)) (p : P) :
    IsGenerator e p ↔ IsGenerator e₁ (φ p).1 ∧ IsGenerator e₂ (φ p).2 := by
  have hzdyn (m : ℕ) :
      φ (zDynCover e p (-(m : ℤ)) (m : ℤ)) =
        (zDynCover e₁ (φ p).1 (-(m : ℤ)) (m : ℤ), zDynCover e₂ (φ p).2 (-(m : ℤ)) (m : ℤ)) := by
    rw [zDynCover_def, zDynCover_def, zDynCover_def, prod_iterMeet_eq φ h_meet]
    simp only [prod_zpow_eq φ h_map]
  refine ⟨fun hp ↦ ⟨fun β₁ ↦ ?_, fun β₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ q ↦ ?_⟩
  · obtain ⟨β₂⟩ := IsCoverSpace.nonempty (C := C₂)
    obtain ⟨m, hm⟩ := hp (φ.symm (β₁, β₂))
    have hc := (h_le _ _).mp hm; rw [hzdyn m, Equiv.apply_symm_apply] at hc; exact ⟨m, hc.1⟩
  · obtain ⟨β₁⟩ := IsCoverSpace.nonempty (C := C₁)
    obtain ⟨m, hm⟩ := hp (φ.symm (β₁, β₂))
    have hc := (h_le _ _).mp hm; rw [hzdyn m, Equiv.apply_symm_apply] at hc; exact ⟨m, hc.2⟩
  · obtain ⟨m₁, hm₁⟩ := h₁ (φ q).1; obtain ⟨m₂, hm₂⟩ := h₂ (φ q).2
    let m : ℕ := max m₁ m₂
    refine ⟨m, (h_le _ _).mpr ?_⟩; rw [hzdyn m]
    have hm₁_le : (m₁ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr (le_max_left m₁ m₂)
    have hm₂_le : (m₂ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr (le_max_right m₁ m₂)
    exact ⟨(zDynCover_le_zDynCover e₁ (φ p).1 (by omega) hm₁_le (by omega)).trans hm₁,
      (zDynCover_le_zDynCover e₂ (φ p).2 (by omega) hm₂_le (by omega)).trans hm₂⟩

/-- A componentwise bijection on a binary product/coproduct cover space is expansive iff both
factors are expansive. -/
theorem isExpansive_of_prod_iff {e : Equiv.Perm P} {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂}
    (φ : P ≃ C₁ × C₂)
    (h_le : ∀ p q : P, p ≤ q ↔ (φ p).1 ≤ (φ q).1 ∧ (φ p).2 ≤ (φ q).2)
    (h_meet : ∀ p q : P, φ (p ⊓ᶜ q) = ((φ p).1 ⊓ᶜ (φ q).1, (φ p).2 ⊓ᶜ (φ q).2))
    (h_map : ∀ p : P, φ (e p) = (e₁ (φ p).1, e₂ (φ p).2)) :
    IsExpansive e ↔ IsExpansive e₁ ∧ IsExpansive e₂ := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨⟨α₁, h₁⟩, ⟨α₂, h₂⟩⟩ ↦ ?_⟩
  · have ⟨h₁, h₂⟩ := (isGenerator_of_prod_iff φ h_le h_meet h_map p).mp hp
    exact ⟨⟨(φ p).1, h₁⟩, ⟨(φ p).2, h₂⟩⟩
  · refine ⟨φ.symm (α₁, α₂), (isGenerator_of_prod_iff φ h_le h_meet h_map _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using And.intro h₁ h₂

end Products

section Powers

variable {C : Type*} [Preorder C] [CoverMeet C]

private lemma iterMeet_dynCover_blocks_aux [IsCoverSpace C] (lam : C → C) (α : C)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    iterMeet (fun j ↦ dynCover lam α (n * j) (n * j + n - 1)) 0 k =
      dynCover lam α 0 (n * (k + 1) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterMeet_succ_right _ (Nat.zero_le k), ih]
    have hpos : 1 ≤ n * (k + 1) := Nat.mul_pos hn (Nat.succ_pos k)
    have hmul : n * (k + 2) = n * (k + 1) + n := by ring
    have hsplit := dynCover_split lam α (n := 0) (k := n * (k + 1) - 1)
      (m := n * (k + 2) - 1) (Nat.zero_le _) (by omega)
    rw [show n * (k + 1) - 1 + 1 = n * (k + 1) by omega] at hsplit
    rw [show n * (k + 1) + n - 1 = n * (k + 2) - 1 by omega]; exact hsplit.symm

private lemma dynCover_iterate_dynCover_le [IsCoverSpace C] {lam : C → C}
    (hlam : IsLowerMap (fun _ ↦ 0) (fun _ ↦ 0) lam) (α : C) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dynCover (lam^[n]) (dynCover lam α 0 (n - 1)) 0 k ≤ dynCover lam α 0 (n * (k + 1) - 1) := by
  rw [dynCover_iter_eq, ← iterMeet_dynCover_blocks_aux lam α hn k]
  refine iterMeet_mono (Nat.zero_le k) fun j _ _ ↦ ?_
  have hshift : dynCover lam (lam^[n * j] α) 0 (n - 1) =
      dynCover lam α (n * j) (n * j + n - 1) := by
    rw [dynCover_shift, zero_add, show n - 1 + n * j = n * j + n - 1 by omega]
  rw [← hshift]; exact hlam.iterate_dynCover_le α (n * j) (Nat.zero_le (n - 1))

/-- Any positive generator for `lam^[n]` (`0 < n`) is also a positive generator for `lam`. -/
theorem isPosGenerator_of_iterate [IsCoverSpace C] {lam : C → C} {α : C} {n : ℕ}
    (hn : 0 < n) (h : IsPosGenerator (lam^[n]) α) : IsPosGenerator lam α := fun β ↦ by
  obtain ⟨k, hk⟩ := h β; refine ⟨n * k, ?_⟩; rw [dynCover_def]
  have hstrict : StrictMono (fun j : ℕ ↦ n * j) := fun a b hab ↦ by nlinarith
  have hcomp := iterMeet_comp_le_of_strictMono (fun j ↦ lam^[j] α) hstrict
    (n' := 0) (n := 0) (m := k) (m' := n * k) (Nat.zero_le k) (by simp) le_rfl
  exact hcomp.trans ((dynCover_iter_eq lam α n 0 k).symm.trans_le hk)

/-- Positive expansiveness of `lam^[n]` (`0 < n`) implies positive expansiveness of `lam`. -/
theorem isPosExpansive_of_iterate [IsCoverSpace C] {lam : C → C} {n : ℕ}
    (hn : 0 < n) (h : IsPosExpansive (lam^[n])) : IsPosExpansive lam :=
  let ⟨α, hα⟩ := h; ⟨α, isPosGenerator_of_iterate hn hα⟩

/-- For a lower map `lam` and `0 < n`, `dynCover lam α 0 (n - 1)` is a positive generator for
`lam^[n]` whenever `α` is a positive generator for `lam`. -/
theorem isPosGenerator_iterate_dynCover [IsCoverSpace C] {lam : C → C}
    (hlam : IsLowerMap (fun _ ↦ 0) (fun _ ↦ 0) lam) {α : C} {n : ℕ}
    (hn : 0 < n) (h : IsPosGenerator lam α) :
    IsPosGenerator (lam^[n]) (dynCover lam α 0 (n - 1)) := fun β ↦ by
  obtain ⟨m, hm⟩ := h β
  have hle : m + 1 ≤ n * (m + 1) := Nat.le_mul_of_pos_left (m + 1) hn
  exact ⟨m, (dynCover_iterate_dynCover_le hlam α hn m).trans
    ((dynCover_le_dynCover lam α le_rfl (by omega) (Nat.zero_le m)).trans hm)⟩

/-- For a lower map `lam` and `0 < n`, positive expansiveness of `lam` implies positive
expansiveness of `lam^[n]`. -/
theorem isPosExpansive_iterate_of_isLowerMap [IsCoverSpace C] {lam : C → C}
    (hlam : IsLowerMap (fun _ ↦ 0) (fun _ ↦ 0) lam) {n : ℕ}
    (hn : 0 < n) (h : IsPosExpansive lam) : IsPosExpansive (lam^[n]) :=
  let ⟨α, hα⟩ := h; ⟨dynCover lam α 0 (n - 1), isPosGenerator_iterate_dynCover hlam hn hα⟩

/-- For a lower map `lam` and `0 < n`, `lam^[n]` is positively expansive iff `lam` is. -/
theorem isPosExpansive_iterate_iff [IsCoverSpace C] {lam : C → C}
    (hlam : IsLowerMap (fun _ ↦ 0) (fun _ ↦ 0) lam) {n : ℕ} (hn : 0 < n) :
    IsPosExpansive (lam^[n]) ↔ IsPosExpansive lam :=
  ⟨isPosExpansive_of_iterate hn, isPosExpansive_iterate_of_isLowerMap hlam hn⟩

/-- Any two-sided generator for `e ^ k` (`0 < k`) is also a two-sided generator for `e`. -/
theorem isGenerator_of_pow [IsCoverSpace C] {e : Equiv.Perm C} {α : C} {k : ℕ}
    (hk : 0 < k) (h : IsGenerator (e ^ k) α) : IsGenerator e α := fun β ↦ by
  obtain ⟨m, hm⟩ := h β; refine ⟨k * m, ?_⟩; rw [zDynCover_def]
  have hstrict : StrictMono (fun j : ℕ ↦ k * j) := fun a b hab ↦ by nlinarith
  have hcomp := iterMeet_comp_le_of_strictMono
    (fun i : ℕ ↦ (e ^ (-((k * m : ℕ) : ℤ) + (i : ℤ))) α) hstrict
    (n' := 0) (n := 0) (m := 2 * m) (m' := (((k * m : ℕ) : ℤ) - -((k * m : ℕ) : ℤ)).toNat)
    (Nat.zero_le _) (by simp)
    (by
      rw [show (((k * m : ℕ) : ℤ) - -((k * m : ℕ) : ℤ)).toNat = 2 * (k * m) by omega]
      exact le_of_eq (by ring))
  refine hcomp.trans (le_trans (le_of_eq ?_) hm)
  rw [zDynCover_def, show ((m : ℤ) - -(m : ℤ)).toNat = 2 * m by omega]
  congr 1; funext j; simp only [Function.comp_apply, ← zpow_natCast e k, ← zpow_mul]
  congr 2; push_cast; ring

/-- Expansiveness of `e ^ k` (`0 < k`) implies expansiveness of `e`. -/
theorem isExpansive_of_pow [IsCoverSpace C] {e : Equiv.Perm C} {k : ℕ}
    (hk : 0 < k) (h : IsExpansive (e ^ k)) : IsExpansive e :=
  let ⟨α, hα⟩ := h; ⟨α, isGenerator_of_pow hk hα⟩

/-- For a cover isomorphism `e` and `0 < k`, `dynCover e α 0 (k - 1)` is a two-sided generator for
`e ^ k` whenever `α` is a two-sided generator for `e`. -/
theorem isGenerator_pow_dynCover [IsCoverSpace C] {e : Equiv.Perm C}
    (he : IsEntropyIso (fun _ ↦ 0) (fun _ ↦ 0) e) {α : C} {k : ℕ}
    (hk : 0 < k) (h : IsGenerator e α) :
    IsGenerator (e ^ k) (dynCover e α 0 (k - 1)) := fun β ↦ by
  obtain ⟨m, hm⟩ := h β; let N : ℕ := k * m; refine ⟨m, ?_⟩
  have hpowIso : IsEntropyIso (fun _ ↦ 0) (fun _ ↦ 0) (e ^ k) := by
    simpa only [zpow_natCast] using he.zpow (k : ℤ)
  have h1 : zDynCover (e ^ k) (dynCover e α 0 (k - 1)) (-(m : ℤ)) (m : ℤ) ≤
      ((e ^ k) ^ (-(m : ℤ))) (dynCover ⇑(e ^ k) (dynCover e α 0 (k - 1)) 0 (2 * m)) :=
    (zDynCover_symm_shift hpowIso.2.toIsCoverMorphism _ m).1
  have hzpow_eq : (e ^ k) ^ (-(m : ℤ)) = e ^ (-(N : ℤ)) := by
    rw [← zpow_natCast e k, ← zpow_mul]; congr 1; simp [N]
  have hkm : 2 * N + 1 ≤ k * (2 * m + 1) := by dsimp [N]; nlinarith
  have hblock : dynCover ⇑(e ^ k) (dynCover e α 0 (k - 1)) 0 (2 * m) ≤
      dynCover e α 0 (2 * N) := by
    rw [Equiv.Perm.coe_pow]
    exact (dynCover_iterate_dynCover_le he.1.toIsLowerMorphism.toIsLowerMap α hk (2 * m)).trans
      (dynCover_le_dynCover e α le_rfl (by omega) (Nat.zero_le (2 * N)))
  have hmono : Monotone ⇑(e ^ (-(N : ℤ))) := (he.zpow (-(N : ℤ))).1.1
  have h2 : (e ^ (-(N : ℤ))) (dynCover e α 0 (2 * N)) ≤ zDynCover e α (-(N : ℤ)) (N : ℤ) :=
    (zDynCover_symm_shift he.2.toIsCoverMorphism α N).2
  have hmN : m ≤ N := Nat.le_mul_of_pos_left m hk
  have h3 : zDynCover e α (-(N : ℤ)) (N : ℤ) ≤ zDynCover e α (-(m : ℤ)) (m : ℤ) :=
    zDynCover_le_zDynCover e α (by omega) (by omega) (by omega)
  rw [hzpow_eq] at h1
  exact h1.trans ((hmono hblock).trans (h2.trans (h3.trans hm)))

/-- For a cover isomorphism `e` and `0 < k`, `e ^ k` is expansive iff `e` is. -/
theorem isExpansive_pow_iff [IsCoverSpace C] {e : Equiv.Perm C}
    (he : IsEntropyIso (fun _ ↦ 0) (fun _ ↦ 0) e) {k : ℕ} (hk : 0 < k) :
    IsExpansive (e ^ k) ↔ IsExpansive e :=
  ⟨isExpansive_of_pow hk, fun ⟨_, hα⟩ ↦ ⟨_, isGenerator_pow_dynCover he hk hα⟩⟩

/-- For an isomorphism `e` of a commutative cover space and any nonzero integer `n`, `e ^ n` is
expansive iff `e` is. -/
theorem isExpansive_zpow_iff [IsCoverSpace C] [IsCommCoverSpace C] {e : Equiv.Perm C}
    (he : IsEntropyIso (fun _ ↦ 0) (fun _ ↦ 0) e) {n : ℤ} (hn : n ≠ 0) :
    IsExpansive (e ^ n) ↔ IsExpansive e := by
  cases n with
  | ofNat k =>
    change IsExpansive (e ^ k) ↔ IsExpansive e
    exact isExpansive_pow_iff he (Nat.pos_of_ne_zero (by simpa using hn))
  | negSucc k =>
    rw [zpow_negSucc, isExpansive_inv_iff]; exact isExpansive_pow_iff he (Nat.succ_pos k)

/-- Counterexample at `n = 0` for the two-sided power claim: on `(Finset ℤ)ᵒᵈ` with union as meet
and cardinality entropy, the unit translation `e` is an expansive entropy automorphism of a
nontrivial finite unital meet entropy space, whereas `e ^ (0 : ℤ) = 1` is not expansive. -/
theorem exists_isExpansive_not_isExpansive_zpow_zero :
    ∃ (C : Type) (_ : PartialOrder C) (_ : CoverMeet C) (_ : CoverOne C)
      (_ : IsCoverSpace C) (_ : IsMeetCoverSpace C) (_ : IsUnitalCoverSpace C)
      (h : C → ℝ≥0∞) (_ : IsEntropyFn h) (e : Equiv.Perm C),
      Nontrivial C ∧ IsFiniteEntropy h ∧ h 𝟙ᶜ = 0 ∧ IsEntropyIso h h e ∧
      IsExpansive e ∧ ¬ IsExpansive (e ^ (0 : ℤ)) := by
  let C := (Finset ℤ)ᵒᵈ
  let _instP : PartialOrder C := inferInstance
  let _instM : CoverMeet C :=
    ⟨fun a b ↦ OrderDual.toDual (OrderDual.ofDual a ∪ OrderDual.ofDual b)⟩
  let _instO : CoverOne C := ⟨OrderDual.toDual ∅⟩
  have _instCS : IsCoverSpace C :=
    ⟨⟨OrderDual.toDual ∅⟩, fun _ _ _ ↦ congrArg OrderDual.toDual (Finset.union_assoc _ _ _),
     fun _ _ ↦ Finset.subset_union_left, fun _ _ ↦ Finset.subset_union_right,
     fun ha hb ↦ Finset.union_subset_union ha hb⟩
  have _instMeet : IsMeetCoverSpace C := ⟨fun ha hb ↦ Finset.union_subset ha hb⟩
  have _instU : IsUnitalCoverSpace C :=
    ⟨fun _ ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (Finset.empty_union _)),
     fun _ ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (Finset.union_empty _))⟩
  let h : C → ℝ≥0∞ := fun a ↦ ((OrderDual.ofDual a).card : ℝ≥0∞)
  have _instH : IsEntropyFn h :=
    ⟨fun hab ↦ Nat.cast_le.mpr (Finset.card_le_card hab), fun a b ↦ by
      change (((OrderDual.ofDual a ∪ OrderDual.ofDual b).card : ℕ) : ℝ≥0∞) ≤
        ((OrderDual.ofDual a).card : ℝ≥0∞) + ((OrderDual.ofDual b).card : ℝ≥0∞)
      exact_mod_cast Finset.card_union_le (OrderDual.ofDual a) (OrderDual.ofDual b)⟩
  let σ : Equiv.Perm ℤ := Equiv.addRight (1 : ℤ)
  let e : Equiv.Perm C :=
    { toFun := fun a ↦ OrderDual.toDual ((OrderDual.ofDual a).map σ.toEmbedding)
      invFun := fun a ↦ OrderDual.toDual ((OrderDual.ofDual a).map σ.symm.toEmbedding)
      left_inv := fun a ↦ by
        change OrderDual.toDual
          (((OrderDual.ofDual a).map σ.toEmbedding).map σ.symm.toEmbedding) = a
        rw [Finset.map_map, show σ.toEmbedding.trans σ.symm.toEmbedding =
          Function.Embedding.refl _ by ext x; simp [σ], Finset.map_refl]; rfl
      right_inv := fun a ↦ by
        change OrderDual.toDual
          (((OrderDual.ofDual a).map σ.symm.toEmbedding).map σ.toEmbedding) = a
        rw [Finset.map_map, show σ.symm.toEmbedding.trans σ.toEmbedding =
          Function.Embedding.refl _ by ext x; simp [σ], Finset.map_refl]; rfl }
  have heIso : IsEntropyIso h h e :=
    ⟨⟨fun _ _ hab ↦ Finset.map_subset_map.mpr hab, fun a b ↦
      (congrArg OrderDual.toDual (Finset.map_union (OrderDual.ofDual a) (OrderDual.ofDual b)) :
        e (a ⊓ᶜ b) = e a ⊓ᶜ e b) ▸ coverEquiv_rfl, fun _ ↦ by simp [h, e]⟩,
     ⟨fun _ _ hab ↦ Finset.map_subset_map.mpr hab, fun a b ↦
      (congrArg OrderDual.toDual (Finset.map_union (OrderDual.ofDual a) (OrderDual.ofDual b)) :
        e.symm (a ⊓ᶜ b) = e.symm a ⊓ᶜ e.symm b) ▸ coverEquiv_rfl, fun _ ↦ by simp [h, e]⟩⟩
  let α : C := OrderDual.toDual ({(0 : ℤ)} : Finset ℤ)
  have hzpow_mem : ∀ k : ℤ, k ∈ OrderDual.ofDual ((e ^ k) α) := fun k ↦ by
    have hpos : ∀ n : ℕ, (n : ℤ) ∈ OrderDual.ofDual ((⇑e)^[n] α) := fun n ↦ by
      induction n with
      | zero => exact Finset.mem_singleton_self 0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact Finset.mem_map.mpr ⟨(n : ℤ), ih, by simp [σ, Nat.cast_add]⟩
    have hneg : ∀ n : ℕ, -((n : ℤ)) ∈ OrderDual.ofDual ((⇑e.symm)^[n] α) := fun n ↦ by
      induction n with
      | zero => exact Finset.mem_singleton_self 0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact Finset.mem_map.mpr ⟨-(n : ℤ), ih, by simp [σ, Nat.cast_add]; ring⟩
    cases k with
    | ofNat n =>
      change (n : ℤ) ∈ OrderDual.ofDual ((e ^ n) α); rw [Equiv.Perm.coe_pow]; exact hpos n
    | negSucc n =>
      have hcoe : (⇑(e ^ Int.negSucc n) : C → C) = (⇑e.symm)^[n + 1] := by
        rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
      rw [hcoe, Int.negSucc_eq]; simpa only [Nat.cast_add, Nat.cast_one] using hneg (n + 1)
  have hexp : IsExpansive e := by
    refine ⟨α, fun β ↦ ?_⟩
    let m : ℕ := (OrderDual.ofDual β).sup Int.natAbs
    refine ⟨m, fun x hx ↦ ?_⟩
    have hle_m : x.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) hx
    exact zDynCover_le_of_mem e α (by omega) (by omega) (hzpow_mem x)
  have hnot : ¬ IsExpansive (e ^ (0 : ℤ)) := by
    rintro ⟨γ, hγ⟩
    let M : ℕ := (OrderDual.ofDual γ).sup Int.natAbs
    let k : ℤ := (M : ℤ) + 1
    obtain ⟨m, hm⟩ := hγ (OrderDual.toDual ({k} : Finset ℤ))
    have hle_z : γ ≤ zDynCover (e ^ (0 : ℤ)) γ (-(m : ℤ)) (m : ℤ) := by
      rw [zDynCover_def]
      exact (IsMeetCoverSpace.le_iterMeet_iff (Nat.zero_le _)).mpr fun _ _ _ ↦ by
        rw [zpow_zero, one_zpow]; exact le_rfl
    have hkmem : k ∈ OrderDual.ofDual γ := (hle_z.trans hm) (Finset.mem_singleton_self k)
    have hle_sup : k.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hkmem
    omega
  refine ⟨C, _instP, _instM, _instO, _instCS, _instMeet, _instU, h, _instH, e,
    ⟨OrderDual.toDual ∅, OrderDual.toDual {0}, by decide⟩, fun _ ↦ ENNReal.natCast_lt_top _,
    by change (((∅ : Finset ℤ).card : ℕ) : ℝ≥0∞) = 0; simp, heIso, hexp, hnot⟩

end Powers

end PermanenceProperties

/-! ### Expansiveness, Generator Systems, and Entropy -/

section GeneratorSystems

variable {C : Type*} [LE C] [CoverMeet C]

/-- Positive generator system `A` for `lam`: every cover is refined by
`dynCover lam α 0 m` for some `α ∈ A` and `m : ℕ`. -/
def IsPosGeneratorSystem (lam : C → C) (A : Set C) : Prop :=
  ∀ β : C, ∃ α ∈ A, ∃ m : ℕ, dynCover lam α 0 m ≤ β

/-- Two-sided generator system `A` for a bijection `e`: every cover is
refined by `zDynCover e α (-m) m` for some `α ∈ A` and `m : ℕ`. -/
def IsGeneratorSystem (e : Equiv.Perm C) (A : Set C) : Prop :=
  ∀ β : C, ∃ α ∈ A, ∃ m : ℕ, zDynCover e α (-(m : ℤ)) (m : ℤ) ≤ β

/-- Definitional unfolding of `IsPosGeneratorSystem`. -/
theorem isPosGeneratorSystem_def (lam : C → C) (A : Set C) :
    IsPosGeneratorSystem lam A = ∀ β : C, ∃ α ∈ A, ∃ m : ℕ, dynCover lam α 0 m ≤ β := by rfl
/-- Characterization of `IsPosGeneratorSystem`. -/
@[simp, grind =] theorem isPosGeneratorSystem_iff {lam : C → C} {A : Set C} :
    IsPosGeneratorSystem lam A ↔ ∀ β : C, ∃ α ∈ A, ∃ m : ℕ, dynCover lam α 0 m ≤ β := Iff.rfl
/-- Definitional unfolding of `IsGeneratorSystem`. -/
theorem isGeneratorSystem_def (e : Equiv.Perm C) (A : Set C) :
    IsGeneratorSystem e A =
      ∀ β : C, ∃ α ∈ A, ∃ m : ℕ, zDynCover e α (-(m : ℤ)) (m : ℤ) ≤ β := by rfl
/-- Characterization of `IsGeneratorSystem`. -/
@[simp, grind =] theorem isGeneratorSystem_iff {e : Equiv.Perm C} {A : Set C} :
    IsGeneratorSystem e A ↔
      ∀ β : C, ∃ α ∈ A, ∃ m : ℕ, zDynCover e α (-(m : ℤ)) (m : ℤ) ≤ β := Iff.rfl
/-- A singleton `{α}` is a positive generator system iff `α` is a positive generator. -/
theorem isPosGeneratorSystem_singleton_iff {lam : C → C} {α : C} :
    IsPosGeneratorSystem lam {α} ↔ IsPosGenerator lam α := by simp
/-- A singleton `{α}` is a two-sided generator system iff `α` is a two-sided generator. -/
theorem isGeneratorSystem_singleton_iff {e : Equiv.Perm C} {α : C} :
    IsGeneratorSystem e {α} ↔ IsGenerator e α := by simp
/-- Supersets of a positive generator system are positive generator systems. -/
theorem IsPosGeneratorSystem.mono {lam : C → C} {A B : Set C} (hAB : A ⊆ B)
    (hA : IsPosGeneratorSystem lam A) : IsPosGeneratorSystem lam B :=
  fun β ↦ let ⟨α, hαA, m, hm⟩ := hA β; ⟨α, hAB hαA, m, hm⟩
/-- Supersets of a two-sided generator system are two-sided generator systems. -/
theorem IsGeneratorSystem.mono {e : Equiv.Perm C} {A B : Set C} (hAB : A ⊆ B)
    (hA : IsGeneratorSystem e A) : IsGeneratorSystem e B :=
  fun β ↦ let ⟨α, hαA, m, hm⟩ := hA β; ⟨α, hAB hαA, m, hm⟩
/-- Every cofinal set is a positive generator system for any map. -/
theorem IsCofinalSet.toIsPosGeneratorSystem {A : Set C} (hA : IsCofinalSet A) (lam : C → C) :
    IsPosGeneratorSystem lam A :=
  fun β ↦ let ⟨α, hαA, hαβ⟩ := hA β; ⟨α, hαA, 0, by simpa using hαβ⟩
/-- Every cofinal set is a two-sided generator system for any bijection. -/
theorem IsCofinalSet.toIsGeneratorSystem {A : Set C} (hA : IsCofinalSet A) (e : Equiv.Perm C) :
    IsGeneratorSystem e A :=
  fun β ↦ let ⟨α, hαA, hαβ⟩ := hA β; ⟨α, hαA, 0, by simpa using hαβ⟩

end GeneratorSystems

section ExpansivenessAndEntropy

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- Every positive generator system for a bijection is also a two-sided generator system. -/
theorem IsPosGeneratorSystem.toIsGeneratorSystem [IsCoverSpace C] {e : Equiv.Perm C}
    {A : Set C} (hA : IsPosGeneratorSystem e A) : IsGeneratorSystem e A := fun β ↦ by
  obtain ⟨α, hαA, m, hm⟩ := hA β
  have h0 : zDynCover e α (0 : ℤ) (m : ℤ) = dynCover e α 0 m := by
    simpa only [Nat.cast_zero] using zDynCover_natCast e α (Nat.zero_le m)
  exact ⟨α, hαA, m, (zDynCover_le_zDynCover e α (n' := -(m : ℤ)) (n := (0 : ℤ))
    (m := (m : ℤ)) (m' := (m : ℤ)) (by omega) le_rfl (by omega)).trans (h0.trans_le hm)⟩

/-- For a cover morphism `lam`, `lam^[k]` shifts a dynamical cover's index window by `k`. -/
theorem IsCoverMorphism.iterate_dynCover_equiv [IsCoverSpace C] {lam : C → C}
    (hlam : IsCoverMorphism lam) (α : C) (k : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    lam^[k] (dynCover lam α n m) ≈ᶜ dynCover lam α (n + k) (m + k) := by
  rw [dynCover_def, dynCover_def, ← iterMeet_shift]
  have hfun : (lam^[k] ∘ fun j ↦ lam^[j] α) = fun j ↦ lam^[j + k] α := by
    funext j; simp only [Function.comp_apply, ← Function.iterate_add_apply, add_comm k j]
  simpa only [hfun] using (hlam.iterate k).map_iterMeet (fun j ↦ lam^[j] α) hnm

/-- Cancelling repeated factors in a meet cover space: the `k`-step dynamical cover of
`dynCover lam α 0 m` is equivalent to `dynCover lam α 0 (m + k)`. -/
theorem dynCover_dynCover_equiv [IsCoverSpace C] [IsMeetCoverSpace C] {lam : C → C}
    (hlam : IsCoverMorphism lam) (α : C) (m k : ℕ) :
    dynCover lam (dynCover lam α 0 m) 0 k ≈ᶜ dynCover lam α 0 (m + k) := by
  constructor
  · rw [dynCover_def lam α 0 (m + k)]
    refine (IsMeetCoverSpace.le_iterMeet_iff (Nat.zero_le (m + k))).mpr fun r _ hr ↦ ?_
    by_cases hrm : r ≤ m
    · exact (dynCover_le_of_mem lam (dynCover lam α 0 m) le_rfl (Nat.zero_le k)).trans
        (dynCover_le_of_mem lam α (Nat.zero_le r) hrm)
    · let j : ℕ := r - m
      exact (dynCover_le_of_mem lam (dynCover lam α 0 m) (Nat.zero_le j) (by omega)).trans
        (((hlam.iterate_dynCover_equiv α j (Nat.zero_le m)).1).trans (by
          rw [zero_add, show m + j = r by omega]
          exact dynCover_le_of_mem lam α (by omega) le_rfl))
  · rw [dynCover_def lam (dynCover lam α 0 m) 0 k]
    refine (IsMeetCoverSpace.le_iterMeet_iff (Nat.zero_le k)).mpr fun j _ hjk ↦ ?_
    exact (dynCover_le_dynCover lam α (n := j) (m := m + j) (Nat.zero_le j)
      (by omega) (by omega)).trans
      (by simpa only [zero_add] using (hlam.iterate_dynCover_equiv α j (Nat.zero_le m)).2)

/-- Forward dynamical covers have the same relative entropy as their base cover on a meet entropy
space. -/
theorem relEntropy_dynCover_eq [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C} (hlam : IsCoverMorphism lam)
    (α : C) (m : ℕ) : relEntropy h lam (dynCover lam α 0 m) = relEntropy h lam α := by
  rw [relEntropy_def, relEntropy_def]
  have hcon : (fun n : ℕ ↦ h (dynCover lam (dynCover lam α 0 m) 0 (n - 1)) / (n : ℝ≥0∞))
      =ᶠ[Filter.atTop] fun n : ℕ ↦ h (dynCover lam α 0 (m + n - 1)) / (n : ℝ≥0∞) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      rw [IsEntropyFn.eq_of_coverEquiv (h := h) (dynCover_dynCover_equiv hlam α m (n - 1)),
        show m + (n - 1) = m + n - 1 by omega]⟩
  rw [Filter.limsup_congr hcon]
  exact limsup_div_nat_add (fun k ↦ h (dynCover lam α 0 (k - 1))) m

/-- Relative entropy of an entropy automorphism is invariant under applying any integer power to
the cover. -/
theorem relEntropy_zpow_apply_eq [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {e : Equiv.Perm C} (he : IsEntropyIso h h e) (α : C) (k : ℤ) :
    relEntropy h e ((e ^ k) α) = relEntropy h e α := by
  have hconn : IsConnection h h e e ⇑(e ^ k) := by
    refine ⟨(he.zpow k).1, fun γ ↦ ?_⟩
    have hcomm : (e ^ k) (e γ) = e ((e ^ k) γ) := by
      change (e ^ k * e) γ = (e * e ^ k) γ; rw [Commute.zpow_left rfl k]
    rw [hcomm]
  exact (relEntropy_eq_of_isConnection hconn he.1.1 α).symm

/-- Symmetric bilateral dynamical covers of an entropy automorphism have the same relative entropy
as their base cover on a meet entropy space. -/
theorem relEntropy_zDynCover_eq [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {e : Equiv.Perm C} (he : IsEntropyIso h h e)
    (α : C) (m : ℕ) :
    relEntropy h e (zDynCover e α (-(m : ℤ)) (m : ℤ)) = relEntropy h e α := by
  rw [relEntropy_eq_of_coverEquiv he.1.1 (zDynCover_symm_shift he.2.toIsCoverMorphism α m),
    relEntropy_zpow_apply_eq he (dynCover e α 0 (2 * m)) (-(m : ℤ)),
    relEntropy_dynCover_eq he.1.toIsCoverMorphism α (2 * m)]

/-- Abstract entropy of a positively expansive morphism equals its relative entropy with respect
to any positive generator. -/
theorem abstractEntropy_eq_relEntropy_of_isPosGenerator [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C} {α : C}
    (hlam : IsCoverMorphism lam) (hα : IsPosGenerator lam α) :
    abstractEntropy h lam = relEntropy h lam α := by
  rw [abstractEntropy_eq_iSup_cofinal hlam.1 hα.isCofinalSet_dynCover]
  refine le_antisymm (iSup₂_le fun _ ⟨m, hm⟩ ↦ hm ▸ (relEntropy_dynCover_eq hlam α m).le)
    (le_biSup (relEntropy h lam) ⟨0, dynCover_zero_zero lam α⟩)

/-- A positively expansive lower morphism on a finite meet entropy space has finite abstract
entropy. -/
theorem abstractEntropy_lt_top_of_isPosExpansive [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C}
    (hfin : IsFiniteEntropy h) (hlam : IsLowerMorphism h h lam) (hexp : IsPosExpansive lam) :
    abstractEntropy h lam < ⊤ := by
  obtain ⟨α, hα⟩ := hexp
  rw [abstractEntropy_eq_relEntropy_of_isPosGenerator hlam.toIsCoverMorphism hα]
  exact relEntropy_lt_top_of_isFiniteEntropy hlam.toIsLowerMap hfin α

/-- Abstract entropy of an expansive entropy automorphism equals its relative entropy with respect
to any two-sided generator. -/
theorem abstractEntropy_eq_relEntropy_of_isGenerator [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {e : Equiv.Perm C} {α : C}
    (he : IsEntropyIso h h e) (hα : IsGenerator e α) :
    abstractEntropy h e = relEntropy h e α := by
  rw [abstractEntropy_eq_iSup_cofinal he.1.1 hα.isCofinalSet_zDynCover]
  refine le_antisymm (iSup₂_le fun _ ⟨m, hm⟩ ↦ hm ▸ (relEntropy_zDynCover_eq he α m).le)
    (le_biSup (relEntropy h e) ⟨0, by simp⟩)

/-- An expansive entropy automorphism on a finite meet entropy space has finite abstract entropy. -/
theorem abstractEntropy_lt_top_of_isExpansive [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {e : Equiv.Perm C}
    (hfin : IsFiniteEntropy h) (he : IsEntropyIso h h e) (hexp : IsExpansive e) :
    abstractEntropy h e < ⊤ := by
  obtain ⟨α, hα⟩ := hexp
  rw [abstractEntropy_eq_relEntropy_of_isGenerator he hα]
  exact relEntropy_lt_top_of_isFiniteEntropy he.1.toIsLowerMorphism.toIsLowerMap hfin α

/-- Abstract entropy of a morphism equals the supremum of relative entropies over any positive
generator system. -/
theorem abstractEntropy_eq_iSup_of_isPosGeneratorSystem [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C} {A : Set C}
    (hlam : IsCoverMorphism lam) (hA : IsPosGeneratorSystem lam A) :
    abstractEntropy h lam = ⨆ α ∈ A, relEntropy h lam α := by
  refine le_antisymm ?_ (iSup₂_le fun α _ ↦ relEntropy_le_abstractEntropy h lam α)
  rw [abstractEntropy_def]; refine iSup_le fun β ↦ ?_
  obtain ⟨α, hαA, m, hm⟩ := hA β
  calc relEntropy h lam β
      ≤ relEntropy h lam (dynCover lam α 0 m) := relEntropy_anti hlam.1 hm
    _ = relEntropy h lam α := relEntropy_dynCover_eq hlam α m
    _ ≤ ⨆ γ ∈ A, relEntropy h lam γ := le_biSup (relEntropy h lam) hαA

/-- Abstract entropy of an entropy automorphism equals the supremum of relative entropies over any
two-sided generator system. -/
theorem abstractEntropy_eq_iSup_of_isGeneratorSystem [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {e : Equiv.Perm C} {A : Set C}
    (he : IsEntropyIso h h e) (hA : IsGeneratorSystem e A) :
    abstractEntropy h e = ⨆ α ∈ A, relEntropy h e α := by
  refine le_antisymm ?_ (iSup₂_le fun α _ ↦ relEntropy_le_abstractEntropy h e α)
  rw [abstractEntropy_def]; refine iSup_le fun β ↦ ?_
  obtain ⟨α, hαA, m, hm⟩ := hA β
  calc relEntropy h e β
      ≤ relEntropy h e (zDynCover e α (-(m : ℤ)) (m : ℤ)) := relEntropy_anti he.1.1 hm
    _ = relEntropy h e α := relEntropy_zDynCover_eq he α m
    _ ≤ ⨆ γ ∈ A, relEntropy h e γ := le_biSup (relEntropy h e) hαA

end ExpansivenessAndEntropy

/-! ### Positively Expansive Cofinal Morphisms -/

section PosExpansiveCofinal

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- A positively expansive cofinal morphism on a meet cover space admits a cover whose forward
orbit is antitone and cofinal. -/
theorem exists_antitone_cofinal_orbit_of_isPosExpansive_cofinal [IsCoverSpace C]
    [IsMeetCoverSpace C] {lam : C → C} (hlam : IsCoverMorphism lam)
    (hexp : IsPosExpansive lam) (hcof : IsCofinalMap lam) :
    ∃ β : C, (∀ n : ℕ, lam^[n + 1] β ≤ lam^[n] β) ∧ (∀ γ : C, ∃ n : ℕ, lam^[n] β ≤ γ) := by
  obtain ⟨α, hα⟩ := hexp; obtain ⟨γ₀, hγ₀⟩ := hcof α; obtain ⟨m₀, hm₀⟩ := hα γ₀
  let β : C := dynCover lam α 0 m₀
  have hlamβ_le : lam β ≤ α := (hlam.1 hm₀).trans hγ₀
  have hlamβ_equiv : lam β ≈ᶜ dynCover lam α 1 (m₀ + 1) := by
    simpa only [β, Function.iterate_one, zero_add] using
      hlam.iterate_dynCover_equiv α 1 (Nat.zero_le m₀)
  have hbase : dynCover lam α 0 (m₀ + 1) ≈ᶜ dynCover lam α 1 (m₀ + 1) := by
    rw [dynCover_succ_left lam α (Nat.zero_le m₀), Function.iterate_zero_apply]
    exact IsMeetCoverSpace.meet_cancel_left_of_le (hlamβ_equiv.2.trans hlamβ_le)
  have hstep (k : ℕ) :
      dynCover lam α k (m₀ + 1 + k) ≈ᶜ dynCover lam α (k + 1) (m₀ + 1 + k) := by
    have hL := hlam.iterate_dynCover_equiv α k (Nat.zero_le (m₀ + 1))
    have hR := hlam.iterate_dynCover_equiv α k (Nat.succ_le_succ (Nat.zero_le m₀))
    have hmap : lam^[k] (dynCover lam α 0 (m₀ + 1)) ≈ᶜ lam^[k] (dynCover lam α 1 (m₀ + 1)) :=
      ⟨(hlam.1.iterate k) hbase.1, (hlam.1.iterate k) hbase.2⟩
    rw [zero_add] at hL; rw [add_comm 1 k] at hR
    exact hL.symm.trans (hmap.trans hR)
  have hcancel : ∀ n : ℕ, dynCover lam α 0 (n + m₀) ≈ᶜ dynCover lam α n (n + m₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + m₀ = (n + m₀) + 1 by omega,
        dynCover_succ_right lam α (Nat.zero_le (n + m₀))]
      refine (IsCoverSpace.coverEquiv_meet ih coverEquiv_rfl).trans ?_
      rw [← dynCover_succ_right lam α (by omega), show (n + m₀) + 1 = m₀ + 1 + n by omega]
      exact hstep n
  have horbit (n : ℕ) : lam^[n] β ≈ᶜ dynCover lam α 0 (n + m₀) := by
    have hshift := hlam.iterate_dynCover_equiv α n (Nat.zero_le m₀)
    rw [zero_add, add_comm m₀ n] at hshift
    exact hshift.trans (hcancel n).symm
  refine ⟨β, fun n ↦ ?_, fun γ ↦ ?_⟩
  · exact (horbit (n + 1)).1.trans
      ((dynCover_le_dynCover lam α le_rfl (by omega) (Nat.zero_le _)).trans (horbit n).2)
  · obtain ⟨n, hn⟩ := hα γ
    exact ⟨n, (horbit n).1.trans
      ((dynCover_le_dynCover lam α le_rfl (Nat.le_add_right n m₀) (Nat.zero_le n)).trans hn)⟩

/-- A positively expansive cofinal lower morphism on a finite meet entropy space has zero abstract
entropy (repaired unlabelled Corollary to ). -/
theorem abstractEntropy_eq_zero_of_isPosExpansive_cofinal_of_isFiniteEntropy
    [IsCoverSpace C] [IsMeetCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    (hfin : IsFiniteEntropy h) {lam : C → C} (hlam : IsLowerMorphism h h lam)
    (hexp : IsPosExpansive lam) (hcof : IsCofinalMap lam) :
    abstractEntropy h lam = 0 := by
  obtain ⟨β, hanti, hcofβ⟩ :=
    exists_antitone_cofinal_orbit_of_isPosExpansive_cofinal hlam.toIsCoverMorphism hexp hcof
  have horbit_anti : Antitone (fun n : ℕ ↦ lam^[n] β) := antitone_nat_of_succ_le hanti
  have hent_const : ∀ n : ℕ, h (lam^[n] β) = h β := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact le_antisymm (by rw [Function.iterate_succ_apply', ← ih]; exact hlam.2.2 _)
        (by rw [← ih]; exact IsEntropyFn.anti (hanti n))
  have hdyn_equiv (n : ℕ) : dynCover lam β 0 n ≈ᶜ lam^[n] β := by
    refine ⟨dynCover_le_of_mem lam β (Nat.zero_le n) le_rfl, ?_⟩; rw [dynCover_def]
    exact (IsMeetCoverSpace.le_iterMeet_iff (Nat.zero_le n)).mpr fun k _ hkn ↦ horbit_anti hkn
  have hrelβ : relEntropy h lam β = 0 := by
    rw [relEntropy_def]
    have htend : Filter.Tendsto (fun n : ℕ ↦ h β / (n : ℝ≥0∞)) Filter.atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (hfin β).ne)
    refine (htend.congr fun n ↦ ?_).limsup_eq
    rw [IsEntropyFn.eq_of_coverEquiv (h := h) (hdyn_equiv (n - 1)), hent_const (n - 1)]
  have hrel_orb (n : ℕ) : relEntropy h lam (lam^[n] β) = 0 :=
    le_antisymm ((relEntropy_iterate_apply_le hlam.toIsLowerMap β n).trans_eq hrelβ) bot_le
  have hScof : IsCofinalSet (Set.range fun n : ℕ ↦ lam^[n] β) := fun γ ↦
    let ⟨n, hn⟩ := hcofβ γ; ⟨lam^[n] β, ⟨n, rfl⟩, hn⟩
  rw [abstractEntropy_eq_iSup_cofinal hlam.1 hScof]
  exact le_antisymm (iSup₂_le fun _ ⟨n, hn⟩ ↦ hn ▸ (hrel_orb n).le) bot_le

/-- Counterexample showing that finiteness of `h` cannot be omitted from the unlabelled Corollary
to : on `Bool` (`false < true = 𝟙ᶜ`) with unital entropy `h true = 0`,
`h false = ⊤`, the identity map is a positively expansive cofinal lower morphism with
`abstractEntropy h id = ⊤`. -/
theorem exists_isPosExpansive_cofinal_lowerMorphism_entropy_top :
    ∃ (C : Type) (_ : PartialOrder C) (_ : CoverMeet C) (_ : CoverOne C)
      (_ : IsCoverSpace C) (_ : IsMeetCoverSpace C) (_ : IsUnitalCoverSpace C)
      (h : C → ℝ≥0∞) (_ : IsEntropyFn h) (lam : C → C),
      Nontrivial C ∧ h 𝟙ᶜ = 0 ∧ IsLowerMorphism h h lam ∧
      IsPosExpansive lam ∧ IsCofinalMap lam ∧ abstractEntropy h lam = ⊤ := by
  let _instP : PartialOrder Bool := inferInstance
  let _instM : CoverMeet Bool := ⟨fun a b ↦ a && b⟩
  let _instO : CoverOne Bool := ⟨true⟩
  have _instCS : IsCoverSpace Bool :=
    ⟨⟨true⟩, fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl,
     fun a b ↦ by cases a <;> cases b <;> decide,
     fun a b ↦ by cases a <;> cases b <;> decide,
     fun {a a' b b'} ha hb ↦ by
       change (a && b) ≤ (a' && b')
       cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all⟩
  have _instMeet : IsMeetCoverSpace Bool :=
    ⟨fun {c a b} hca hcb ↦ by
      change c ≤ (a && b); cases c <;> cases a <;> cases b <;> simp_all⟩
  have _instU : IsUnitalCoverSpace Bool :=
    ⟨fun a ↦ by cases a <;> exact coverEquiv_rfl, fun a ↦ by cases a <;> exact coverEquiv_rfl⟩
  let h : Bool → ℝ≥0∞ := fun b ↦ if b then 0 else ⊤
  have _instH : IsEntropyFn h :=
    ⟨fun {a b} hab ↦ by cases a <;> cases b <;> first | exact absurd hab (by decide) | simp [h],
     fun a b ↦ by change h (a && b) ≤ h a + h b; cases a <;> cases b <;> simp [h]⟩
  have hexp : IsPosExpansive (id : Bool → Bool) :=
    ⟨false, fun β ↦ ⟨0, by simp [Bool.false_le]⟩⟩
  have htop : abstractEntropy h id = ⊤ :=
    top_unique ((relEntropy_eq_top_of_eq_top id (α := false) (by simp [h])).ge.trans
      (relEntropy_le_abstractEntropy h id false))
  exact ⟨Bool, _instP, _instM, _instO, _instCS, _instMeet, _instU, h, _instH, id,
    inferInstance, by simp [h], isLowerMorphism_id h, hexp, isCofinalMap_id, htop⟩

end PosExpansiveCofinal

end Papers.arxiv_2203_10394
