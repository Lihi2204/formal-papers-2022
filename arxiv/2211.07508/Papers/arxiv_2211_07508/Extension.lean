module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07508.Preliminaries
public import Mathlib.Data.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Extending Field Homomorphisms (`arXiv:2211.07508v2`, Section 2)

Formalizes the homomorphism-extension theorem (`\label{extend}`) and the accompanying
finite-extension remark from Section 2 (*Preliminaries*) of Martin Brandenburg, *A simple proof of
the fundamental theorem of Galois theory* (`arXiv:2211.07508v2`, `proof-galois-theorem.tex`),
together with supplementary results on extending homomorphisms into non-algebraically-closed
codomains.

## Main declarations

- `Papers.«arxiv-2211.07508».exists_ringHom_extension_of_isAlgClosed`,
  `Papers.«arxiv-2211.07508».exists_algHom_extension_of_isAlgClosed`: extension of field
  homomorphisms from an algebraic extension into an algebraically closed field via Zorn's lemma on
  partial extension pairs.
- `Papers.«arxiv-2211.07508».exists_ringHom_extension_of_finiteDimensional`: Zorn-free proof for
  finite extensions `L / K` via strong induction on `[L : K]`.
- `Papers.«arxiv-2211.07508».X_cube_sub_two_irreducible_rat`,
  `Papers.«arxiv-2211.07508».splittingField_X_cube_sub_two_no_real_algHom`: supplementary
  counterexample on `L = SplittingField (X ^ 3 - C 2)` over `ℚ` and `M = ℝ` showing that having
  minimal polynomials with a root in `M` for each element of a multi-element generating set does not
  suffice to extend `K → M` to `L → M`.
- `Papers.«arxiv-2211.07508».exists_algHom_of_adjoin_roots_in_codomain_splits`,
  `Papers.«arxiv-2211.07508».exists_ringHom_extension_of_adjoin_splits`,
  `Papers.«arxiv-2211.07508».exists_algHom_of_adjoinSimple_hasRoot`,
  `Papers.«arxiv-2211.07508».exists_ringHom_extension_of_adjoinSimple_hasRoot`: supplementary
  sufficient conditions for extending homomorphisms into non-algebraically-closed codomains.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - `\label{extend}`: `exists_ringHom_extension_of_isAlgClosed`,
    `exists_algHom_extension_of_isAlgClosed`.
  - Remark following `\label{extend}` (finite extensions via degree induction):
    `exists_ringHom_extension_of_finiteDimensional`.
  - Supplementary results (not in `proof-galois-theorem.tex`):
    `X_cube_sub_two_irreducible_rat`, `splittingField_X_cube_sub_two_no_real_algHom`,
    `exists_algHom_of_adjoin_roots_in_codomain_splits`,
    `exists_ringHom_extension_of_adjoin_splits`, `exists_algHom_of_adjoinSimple_hasRoot`,
    `exists_ringHom_extension_of_adjoinSimple_hasRoot`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial Module
open scoped IntermediateField

section Extend

/-- Partial extension pairs `(E, τ)` of a base homomorphism `σ : K →+* M` to an intermediate
field `E` of `L / K`, partially ordered by `E ⊆ E'` and `τ'|_E = τ`. -/
private structure ExtPair (K L M : Type*) [Field K] [Field L] [Field M] [Algebra K L]
    (σ : K →+* M) where
  carrier : IntermediateField K L
  toRingHom : carrier →+* M
  commutes : toRingHom.comp (algebraMap K carrier) = σ

private def extPairLE {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    {σ : K →+* M} (p₁ p₂ : ExtPair K L M σ) : Prop :=
  ∃ h : p₁.carrier ≤ p₂.carrier,
    ∀ x : p₁.carrier, p₂.toRingHom (IntermediateField.inclusion h x) = p₁.toRingHom x

/-- For an algebraic extension `L / K` and an algebraically closed field `M`, every field
homomorphism `σ : K →+* M` extends to a field homomorphism `τ : L →+* M` satisfying
`τ.comp (algebraMap K L) = σ`, constructed directly via Zorn's lemma on partial extension pairs
`(E, τ)`. -/
theorem exists_ringHom_extension_of_isAlgClosed {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed M] (σ : K →+* M) :
    ∃ τ : L →+* M, τ.comp (algebraMap K L) = σ := by
  let _ : Algebra K M := σ.toAlgebra
  let toAlgHom : ExtPair K L M σ → IntermediateField.Lifts K L M := fun p ↦
    ⟨p.carrier, { p.toRingHom with commutes' := fun c ↦ RingHom.ext_iff.mp p.commutes c }⟩
  let _ : Preorder (ExtPair K L M σ) :=
    { le := extPairLE
      le_refl := fun p ↦ ⟨le_rfl, fun x ↦ by simp⟩
      le_trans := fun p₁ p₂ p₃ ⟨h₁₂, h₁₂'⟩ ⟨h₂₃, h₂₃'⟩ ↦
        ⟨h₁₂.trans h₂₃, fun x ↦ by
          rw [← IntermediateField.inclusion_inclusion h₁₂ h₂₃, h₂₃', h₁₂']⟩ }
  have hchain : ∀ c : Set (ExtPair K L M σ), IsChain (· ≤ ·) c →
      ∃ ub : ExtPair K L M σ, ∀ p ∈ c, p ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let c' : Set (IntermediateField.Lifts K L M) := toAlgHom '' c
      have hc' : IsChain (· ≤ ·) c' := by
        rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _
        rcases hc.total hp₁ hp₂ with h | h
        · exact Or.inl h
        · exact Or.inr h
      let ub' := IntermediateField.Lifts.union c' hc'
      refine ⟨⟨ub'.carrier, ub'.emb.toRingHom, RingHom.ext fun k ↦ ub'.emb.commutes k⟩,
        fun p hp ↦ ?_⟩
      exact IntermediateField.Lifts.le_union c' hc' ⟨p, hp, rfl⟩
    · refine ⟨⟨⊥, σ.comp (IntermediateField.botEquiv K L).toRingHom, RingHom.ext fun k ↦ by
        change σ (IntermediateField.botEquiv K L (algebraMap K _ k)) = σ k
        rw [IntermediateField.botEquiv_def]⟩, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  let base : ExtPair K L M σ :=
    ⟨⊥, σ.comp (IntermediateField.botEquiv K L).toRingHom, RingHom.ext fun k ↦ by
      change σ (IntermediateField.botEquiv K L (algebraMap K _ k)) = σ k
      rw [IntermediateField.botEquiv_def]⟩
  obtain ⟨m, -, hm_max⟩ := zorn_le_nonempty_Ici₀ base
    (fun c _ hc _ _ ↦ hchain c hc) base le_rfl
  have hm_top : m.carrier = ⊤ := by
    by_contra hne_top
    obtain ⟨a, -, ha_not⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
    let _ : Algebra m.carrier M := m.toRingHom.toAlgebra
    have ha_int_K : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    have ha_int : IsIntegral m.carrier a := ha_int_K.tower_top
    have ha_alg : IsAlgebraic m.carrier a := ha_int.isAlgebraic
    have hsplit : ((minpoly m.carrier a).map (algebraMap m.carrier M)).Splits :=
      IsAlgClosed.splits _
    have hdeg_pos : 0 < ((minpoly m.carrier a).map (algebraMap m.carrier M)).degree := by
      rw [Polynomial.degree_map]
      exact minpoly.degree_pos ha_int
    obtain ⟨r, hr⟩ := hsplit.exists_eval_eq_zero hdeg_pos.ne'
    have hr_aeval : aeval r (minpoly m.carrier a) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hr
    let φ := (simpleAlgHomEquivRootSet (M := M) ha_alg).symm ⟨r, hr_aeval⟩
    let E' : IntermediateField K L := m.carrier⟮a⟯.restrictScalars K
    have hm_le_E' : m.carrier ≤ E' := fun x hx ↦
      IntermediateField.algebraMap_mem m.carrier⟮a⟯ ⟨x, hx⟩
    let τ' : E' →+* M := φ.toRingHom
    have hcomm' : τ'.comp (algebraMap K E') = σ := by
      ext k
      change φ (algebraMap m.carrier m.carrier⟮a⟯ (algebraMap K m.carrier k)) = σ k
      rw [AlgHom.commutes]
      exact RingHom.ext_iff.mp m.commutes k
    let p' : ExtPair K L M σ := ⟨E', τ', hcomm'⟩
    have hm_le_p' : m ≤ p' := ⟨hm_le_E', fun x ↦ by
      change φ (algebraMap m.carrier m.carrier⟮a⟯ x) = m.toRingHom x
      rw [AlgHom.commutes]
      rfl⟩
    have hp'_le_m : p' ≤ m := hm_max hm_le_p'
    exact ha_not (hp'_le_m.1 (IntermediateField.mem_adjoin_simple_self m.carrier a))
  let e : L ≃ₐ[K] m.carrier :=
    ((IntermediateField.equivOfEq hm_top).trans IntermediateField.topEquiv).symm
  refine ⟨m.toRingHom.comp e.toRingHom, RingHom.ext fun k ↦ ?_⟩
  have hek : e (algebraMap K L k) = algebraMap K m.carrier k := e.commutes k
  change m.toRingHom (e (algebraMap K L k)) = σ k
  rw [hek]
  exact RingHom.ext_iff.mp m.commutes k

/-- Every `K`-algebra homomorphism from an intermediate field `E` of an algebraic extension
`L / K` into an algebraically closed extension `M / K` extends to `L →ₐ[K] M`. -/
theorem exists_algHom_extension_of_isAlgClosed {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra.IsAlgebraic K L] [IsAlgClosed M]
    {E : IntermediateField K L} (f : E →ₐ[K] M) :
    ∃ τ : L →ₐ[K] M, τ.comp E.val = f := by
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K) E
  obtain ⟨τ, hτ⟩ := exists_ringHom_extension_of_isAlgClosed (L := L) (K := E) f.toRingHom
  refine ⟨{ toRingHom := τ, commutes' := fun k ↦ ?_ }, AlgHom.ext fun x ↦ RingHom.ext_iff.mp hτ x⟩
  have h1 : τ (algebraMap E L (algebraMap K E k)) = f (algebraMap K E k) :=
    RingHom.ext_iff.mp hτ (algebraMap K E k)
  change τ (algebraMap K L k) = algebraMap K M k
  rw [IsScalarTower.algebraMap_apply K E L, h1, f.commutes]

private lemma exists_ringHom_extension_intermediateField_of_finiteDimensional
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [IsAlgClosed M] :
    ∀ n : ℕ, ∀ E : IntermediateField K L, [FiniteDimensional E L] →
      Module.finrank E L = n → ∀ (σ : E →+* M),
      ∃ τ : L →+* M, τ.comp (algebraMap E L) = σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ hn σ
    have hpos : 0 < n := hn ▸ Module.finrank_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | hn1
    · have htop : (⊥ : IntermediateField E L) = ⊤ :=
        IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr hn
      have hbij : Function.Bijective (algebraMap E L) := by
        refine ⟨(algebraMap E L).injective, fun x ↦ ?_⟩
        exact IntermediateField.mem_bot.mp (htop ▸ IntermediateField.mem_top)
      let e := AlgEquiv.ofBijective (Algebra.ofId E L) hbij
      refine ⟨σ.comp e.symm.toRingHom, RingHom.ext fun k ↦ ?_⟩
      change σ (e.symm (algebraMap E L k)) = σ k
      have hk : algebraMap E L k = e k := rfl
      rw [hk, AlgEquiv.symm_apply_apply]
    · have hnot_bot : (⊥ : IntermediateField E L) ≠ ⊤ := by
        intro heq
        have h1 := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp heq
        omega
      obtain ⟨a, -, ha_not⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hnot_bot)
      have ha_int : IsIntegral E a := Algebra.IsIntegral.isIntegral a
      have ha_alg : IsAlgebraic E a := ha_int.isAlgebraic
      let _ : Algebra E M := σ.toAlgebra
      have hsplit : ((minpoly E a).map (algebraMap E M)).Splits := IsAlgClosed.splits _
      have hdeg_pos : 0 < ((minpoly E a).map (algebraMap E M)).degree := by
        rw [Polynomial.degree_map]
        exact minpoly.degree_pos ha_int
      obtain ⟨r, hr⟩ := hsplit.exists_eval_eq_zero hdeg_pos.ne'
      have hr_aeval : aeval r (minpoly E a) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hr
      let φ : E⟮a⟯ →ₐ[E] M := (simpleAlgHomEquivRootSet (M := M) ha_alg).symm ⟨r, hr_aeval⟩
      have hEa_gt : 1 < Module.finrank E E⟮a⟯ := by
        have hpos_Ea : 0 < Module.finrank E E⟮a⟯ := Module.finrank_pos
        have hne1 : Module.finrank E E⟮a⟯ ≠ 1 := fun h1 ↦
          ha_not ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
            IntermediateField.mem_adjoin_simple_self E a)
        omega
      let E' : IntermediateField K L := E⟮a⟯.restrictScalars K
      have _ : FiniteDimensional E' L := by
        change FiniteDimensional E⟮a⟯ L
        exact Module.Finite.of_restrictScalars_finite E E⟮a⟯ L
      let m := Module.finrank E' L
      have hm_lt : m < n := by
        have hm_pos : 0 < m := Module.finrank_pos
        have hmul : Module.finrank E E⟮a⟯ * m = n := hn ▸ Module.finrank_mul_finrank E E⟮a⟯ L
        nlinarith
      obtain ⟨τ, hτ⟩ := ih m hm_lt E' rfl φ.toRingHom
      refine ⟨τ, RingHom.ext fun k ↦ ?_⟩
      have hk_eq : algebraMap E L k = algebraMap E⟮a⟯ L (algebraMap E E⟮a⟯ k) := rfl
      rw [RingHom.comp_apply, hk_eq]
      have hτ_k : τ (algebraMap E' L (algebraMap E E⟮a⟯ k)) = φ (algebraMap E E⟮a⟯ k) :=
        RingHom.ext_iff.mp hτ (algebraMap E E⟮a⟯ k)
      change τ (algebraMap E' L (algebraMap E E⟮a⟯ k)) = σ k
      rw [hτ_k]
      exact φ.commutes k

/-- When `L / K` is a finite field extension, extending `σ : K →+* M` into an algebraically closed
field `M` follows by strong induction on `[L : K]` without invoking Zorn's lemma. -/
theorem exists_ringHom_extension_of_finiteDimensional {K L M : Type*} [Field K] [Field L]
    [Field M] [Algebra K L] [FiniteDimensional K L] [IsAlgClosed M] (σ : K →+* M) :
    ∃ τ : L →+* M, τ.comp (algebraMap K L) = σ := by
  have _ : FiniteDimensional (⊥ : IntermediateField K L) L :=
    Module.Finite.of_restrictScalars_finite K (⊥ : IntermediateField K L) L
  let σ₀ : (⊥ : IntermediateField K L) →+* M :=
    σ.comp (IntermediateField.botEquiv K L).toRingHom
  obtain ⟨τ, hτ⟩ := exists_ringHom_extension_intermediateField_of_finiteDimensional
    (Module.finrank (⊥ : IntermediateField K L) L) (⊥ : IntermediateField K L) rfl σ₀
  refine ⟨τ, RingHom.ext fun k ↦ ?_⟩
  have h := RingHom.ext_iff.mp hτ (algebraMap K (⊥ : IntermediateField K L) k)
  simpa [σ₀, IntermediateField.botEquiv_def] using h

end Extend

section CodomainWeakening

/-- Over `ℚ`, the polynomial `X ^ 3 - C 2` is irreducible by Eisenstein's criterion at `2` and
Gauss's lemma. -/
theorem X_cube_sub_two_irreducible_rat : Irreducible (X ^ 3 - C (2 : ℚ)) := by
  let P : ℤ[X] := X ^ 3 - C 2
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hP_deg : P.degree = (3 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_X_pow]
    rfl
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hI_prime : I.IsPrime := by
    rw [Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr (by decide)
  have hP_irred : Irreducible P := by
    refine Polynomial.irreducible_of_eisenstein_criterion hI_prime ?_ ?_ ?_ ?_ hP_monic.isPrimitive
    · rw [hP_monic.leadingCoeff]
      intro h1
      rw [Ideal.mem_span_singleton] at h1
      omega
    · intro k hk
      rw [hP_deg] at hk
      have hkn : k < 3 := WithBot.coe_lt_coe.mp hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [P, I]
      · have h1 : (X ^ 3 : ℤ[X]).coeff k = 0 := by simp [hkn.ne]
        have h2 : (C (2 : ℤ)).coeff k = 0 := by rw [coeff_C]; simp [hk0]
        dsimp [P]
        rw [h1, h2, sub_zero]
        exact I.zero_mem
    · rw [hP_deg]
      decide
    · have h0 : P.coeff 0 = -2 := by simp [P, coeff_X_pow]
      rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      omega
  have hmap : P.map (algebraMap ℤ ℚ) = X ^ 3 - C (2 : ℚ) := by
    dsimp [P]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hP_monic.isPrimitive).mp hP_irred

/-- Counterexample showing that having a generating set `S` whose elements each have a minimal
polynomial admitting a root in `M` does not suffice to extend `K → M` to `L → M`: for
`L = SplittingField (X ^ 3 - C 2)` over `ℚ` and `M = ℝ`, the set `S` of roots of `X ^ 3 - C 2` in
`L` generates `L / ℚ` and every `a ∈ S` has minimal polynomial `X ^ 3 - C 2` admitting the real
root `2 ^ (1 / 3)`, yet both `L →ₐ[ℚ] ℝ` and `L →+* ℝ` are empty. -/
theorem splittingField_X_cube_sub_two_no_real_algHom :
    let p : ℚ[X] := X ^ 3 - C 2
    let L := p.SplittingField
    let S : Set L := p.rootSet L
    IntermediateField.adjoin ℚ S = ⊤ ∧
      (∀ a ∈ S, ∃ m : ℝ, Polynomial.aeval m (minpoly ℚ a) = 0) ∧
      IsEmpty (L →ₐ[ℚ] ℝ) ∧
      IsEmpty (L →+* ℝ) := by
  let p : ℚ[X] := X ^ 3 - C 2
  let L := p.SplittingField
  let S : Set L := p.rootSet L
  have hp_irred : Irreducible p := X_cube_sub_two_irreducible_rat
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hp_ne : p ≠ 0 := hp_irred.ne_zero
  have hp_deg : p.natDegree = 3 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hp_sep : p.Separable := hp_irred.separable
  have hadj_top : IntermediateField.adjoin ℚ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sub : x ∈ (⊤ : Subalgebra ℚ L) := Algebra.mem_top
    rw [← Polynomial.SplittingField.adjoin_rootSet p] at hx_sub
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ S hx_sub
  have hreal_root : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) - 2 = 0 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hgen_has_root : ∀ a ∈ S, ∃ m : ℝ, Polynomial.aeval m (minpoly ℚ a) = 0 := by
    intro a ha
    have ha_root : aeval a p = 0 := (Polynomial.mem_rootSet_of_ne hp_ne).mp ha
    have hmp : minpoly ℚ a = p :=
      (minpoly.eq_of_irreducible_of_monic hp_irred ha_root hp_monic).symm
    refine ⟨(2 : ℝ) ^ ((1 : ℝ) / 3), ?_⟩
    rw [hmp]
    simpa [p, Polynomial.aeval_def] using hreal_root
  have hempty : IsEmpty (L →ₐ[ℚ] ℝ) := by
    refine ⟨fun φ ↦ ?_⟩
    have hsplit_L : (p.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits p
    have hcard_S : Fintype.card (p.rootSet L) = 3 := by
      classical
      rw [Polynomial.card_rootSet_eq_natDegree hp_sep hsplit_L, hp_deg]
    have htwo : 1 < Fintype.card (p.rootSet L) := by omega
    obtain ⟨r₁, r₂, hne⟩ := Fintype.exists_pair_of_one_lt_card htwo
    have hne_L : (r₁ : L) ≠ r₂ := fun h ↦ hne (Subtype.ext h)
    have hr₁ : (r₁ : L) ^ 3 = 2 := by
      have h := (Polynomial.mem_rootSet_of_ne hp_ne).mp r₁.2
      simpa [p, sub_eq_zero] using h
    have hr₂ : (r₂ : L) ^ 3 = 2 := by
      have h := (Polynomial.mem_rootSet_of_ne hp_ne).mp r₂.2
      simpa [p, sub_eq_zero] using h
    have hφ₁ : (φ r₁) ^ 3 = 2 := by
      have h := congrArg φ hr₁
      simpa [map_pow, map_ofNat] using h
    have hφ₂ : (φ r₂) ^ 3 = 2 := by
      have h := congrArg φ hr₂
      simpa [map_pow, map_ofNat] using h
    have hdiff_real : (φ r₁ - φ r₂) * ((φ r₁) ^ 2 + φ r₁ * φ r₂ + (φ r₂) ^ 2) = 0 := by
      have hcube : (φ r₁) ^ 3 - (φ r₂) ^ 3 = 0 := by rw [hφ₁, hφ₂, sub_self]
      linarith [show (φ r₁ - φ r₂) * ((φ r₁) ^ 2 + φ r₁ * φ r₂ + (φ r₂) ^ 2) =
        (φ r₁) ^ 3 - (φ r₂) ^ 3 by ring]
    have hφ₂_ne : φ r₂ ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by decide)] at hφ₂
      norm_num at hφ₂
    have hquad_pos : 0 < (φ r₁) ^ 2 + φ r₁ * φ r₂ + (φ r₂) ^ 2 := by
      have hid : (φ r₁) ^ 2 + φ r₁ * φ r₂ + (φ r₂) ^ 2 =
          (φ r₁ + φ r₂ / 2) ^ 2 + 3 / 4 * (φ r₂) ^ 2 := by ring
      rw [hid]
      have hsq1 : 0 ≤ (φ r₁ + φ r₂ / 2) ^ 2 := sq_nonneg _
      have hsq2 : 0 < 3 / 4 * (φ r₂) ^ 2 := by positivity
      linarith
    have heq_real : φ r₁ = φ r₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff_real).resolve_right hquad_pos.ne')
    exact hne_L (φ.injective heq_real)
  have hempty_ring : IsEmpty (L →+* ℝ) :=
    ⟨fun φ ↦ hempty.false { φ with commutes' := fun q ↦ by simp }⟩
  exact ⟨hadj_top, hgen_has_root, hempty, hempty_ring⟩

/-- Sharp splitting-polynomials condition for non-algebraically-closed codomains: if `L / K` is
generated by a set `S` whose elements are algebraic over `K` with minimal polynomials splitting
completely over `M`, then `L →ₐ[K] M` is nonempty. -/
theorem exists_algHom_of_adjoin_roots_in_codomain_splits {K L M : Type*} [Field K] [Field L]
    [Field M] [Algebra K L] [Algebra K M] {S : Set L} (hS : IntermediateField.adjoin K S = ⊤)
    (hsplit : ∀ a ∈ S, IsIntegral K a ∧ ((minpoly K a).map (algebraMap K M)).Splits) :
    Nonempty (L →ₐ[K] M) :=
  IntermediateField.nonempty_algHom_of_adjoin_splits hsplit hS

/-- Ring-homomorphism form of the splitting-polynomials extension theorem: if `L / K` is generated
by a set `S` of algebraic elements whose minimal polynomials split over `M` under `σ : K →+* M`,
then `σ` extends to a field homomorphism `τ : L →+* M`. -/
theorem exists_ringHom_extension_of_adjoin_splits {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] (σ : K →+* M) {S : Set L} (hS : IntermediateField.adjoin K S = ⊤)
    (hsplit : ∀ a ∈ S, IsIntegral K a ∧ ((minpoly K a).map σ).Splits) :
    ∃ τ : L →+* M, τ.comp (algebraMap K L) = σ := by
  let _ : Algebra K M := σ.toAlgebra
  obtain ⟨φ⟩ := exists_algHom_of_adjoin_roots_in_codomain_splits (M := M) hS hsplit
  exact ⟨φ.toRingHom, RingHom.ext fun k ↦ φ.commutes k⟩

/-- Single-generator condition for non-algebraically-closed codomains: if `L = K⟮a⟯` with `a`
algebraic over `K` and `minpoly K a` admits at least one root in `M`, then `L →ₐ[K] M` is
nonempty. -/
theorem exists_algHom_of_adjoinSimple_hasRoot {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] {a : L} (ha : IsAlgebraic K a) (hgen : K⟮a⟯ = ⊤)
    (hroot : ∃ m : M, aeval m (minpoly K a) = 0) :
    Nonempty (L →ₐ[K] M) := by
  obtain ⟨m, hm⟩ := hroot
  let φ : K⟮a⟯ →ₐ[K] M := (simpleAlgHomEquivRootSet (M := M) ha).symm ⟨m, hm⟩
  let e : L ≃ₐ[K] K⟮a⟯ :=
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv).symm
  exact ⟨φ.comp e.toAlgHom⟩

/-- Ring-homomorphism form of the single-generator extension theorem: if `L = K⟮a⟯` with `a`
algebraic over `K` and `(minpoly K a).map σ` admits a root in `M`, then `σ : K →+* M` extends to
`τ : L →+* M`. -/
theorem exists_ringHom_extension_of_adjoinSimple_hasRoot {K L M : Type*} [Field K] [Field L]
    [Field M] [Algebra K L] (σ : K →+* M) {a : L} (ha : IsAlgebraic K a) (hgen : K⟮a⟯ = ⊤)
    (hroot : ∃ m : M, ((minpoly K a).map σ).eval m = 0) :
    ∃ τ : L →+* M, τ.comp (algebraMap K L) = σ := by
  let _ : Algebra K M := σ.toAlgebra
  obtain ⟨m, hm⟩ := hroot
  have hm_aeval : aeval m (minpoly K a) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hm
  obtain ⟨φ⟩ := exists_algHom_of_adjoinSimple_hasRoot (M := M) ha hgen ⟨m, hm_aeval⟩
  exact ⟨φ.toRingHom, RingHom.ext fun k ↦ φ.commutes k⟩

end CodomainWeakening

end Papers.arxiv_2211_07508
