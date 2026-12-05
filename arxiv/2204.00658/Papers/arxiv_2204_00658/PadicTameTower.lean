module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.PadicComparison
public import TauCeti.NumberTheory.LocalField.WildInertia

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Maximality, Non-Uniqueness, and Cofinality of the Tame Tower $K_{p,n}$

This module formalizes root-choice independence, divisibility monotonicity, inclusion-maximality
(and $p = 3, n = 1$ non-uniqueness), and cofinality of $\{K_{p,n}\}_{n \ge 1}$ in the maximal
tamely ramified extension of $\mathbb{Q}_p$, from Appendix A.3 of Xavier Caruso, Agnès David, and
Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658`).

Builds on `Papers.arxiv_2204_00658.PadicComparison`; see also
`Papers.arxiv_2204_00658.PadicGaloisGroup` for the Galois group computations and $p \to 1$ limit.

## Main declarations

- `Kpn_eq_of_pow_eq`, `Kpn_le_of_dvd`: independence of $(p^n - 1)$-th root choice and
  divisibility monotonicity $m \mid n \implies K_{p,m} \le K_{p,n}$.
- `finrank_dvd_pow_sub_one_of_totallyRamified_tame_galois`,
  `Kpn_maximal_totallyRamified_tame_galois`, `padic_maximal_tame_not_unique_p3_n1`:
  inclusion-maximality of $K_{p,n}$ among totally and tamely ramified Galois extensions of
  $\mathbb{Q}_{p^n}$ and non-uniqueness counterexample at $p = 3, n = 1$.
- `Kpn_le_maximalTameExtension`, `iSup_Kpn_eq_maximalTameExtension`,
  `Kpn_cofinal_in_maximalTameExtension`, `Kpn_cofinal_of_isTamelyRamified`:
  cofinality of $\{K_{p,n}\}_{n \ge 1}$ in the maximal tamely ramified extension of $\mathbb{Q}_p$.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`), Appendix A.3
  (lines 1457--1461).

## Formalization notes

Clarifies that $K_{p,n}$ is inclusion-maximal (rather than unique maximal) among totally and tamely
ramified Galois extensions of $\mathbb{Q}_{p^n}$ (lines 1458--1459, counterexample at
$p = 3, n = 1$); see `Papers/arxiv_2204_00658/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_00658

open scoped Papers.arxiv_2204_00658
open Polynomial IntermediateField ValuativeRel

/-! ### Helper lemmas -/

private lemma pow_sub_one_pos (p n : ℕ) [Fact p.Prime] [NeZero n] : 0 < p ^ n - 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : 2 ≤ p ^ n := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hn)
  omega

private lemma mem_Kpn_self (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    α ∈ Kpn p n α := by
  rw [Kpn_def]
  exact (le_sup_right : IntermediateField.adjoin ℚ_[p] {α} ≤ _)
    (IntermediateField.subset_adjoin ℚ_[p] {α} rfl)

private lemma finiteDimensional_of_le_Kpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]} {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (hE : E ≤ Kpn p n α) : FiniteDimensional ℚ_[p] E := by
  have _ : FiniteDimensional ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
  exact Module.Finite.of_injective
    (IntermediateField.inclusion hE).toLinearMap (IntermediateField.inclusion hE).injective

private lemma mem_Qpn_of_pow_eq_one (p n : ℕ) [Fact p.Prime] [NeZero n]
    {x : AlgebraicClosure ℚ_[p]} (hx : x ^ (p ^ n - 1) = 1) : x ∈ Qpn p n := by
  rw [Qpn_def, TauCeti.unramifiedExtension_eq_adjoin_setOf_pow_eq_one (NeZero.ne n)]
  apply IntermediateField.subset_adjoin
  simpa [Padic.natCard_residueField] using hx

private lemma padicTameRoot_ne_zero (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) : α ≠ 0 := by
  intro h0
  have hp0 : algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p = 0 := by
    rw [← hα, h0, zero_pow (pow_sub_one_pos p n).ne']
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective (by simpa using hp0))

private lemma adjoin_eq_top_of_eq_sup_adjoin {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E F : IntermediateField K Ω} [Algebra E F] [IsScalarTower K E F]
    (hAlg : ∀ x : E, (algebraMap E F x : Ω) = (x : Ω))
    {β : Ω} (hβmem : β ∈ F) (hF : F = E ⊔ IntermediateField.adjoin K {β}) :
    (E⟮(⟨β, hβmem⟩ : F)⟯ : IntermediateField E F) = ⊤ := by
  let M : IntermediateField E F := E⟮(⟨β, hβmem⟩ : F)⟯
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := K)]
  apply IntermediateField.lift_injective F
  rw [IntermediateField.lift_top]
  refine le_antisymm (IntermediateField.lift_le _) (hF.le.trans (sup_le ?_ ?_))
  · exact fun z hz ↦
      ⟨algebraMap E F ⟨z, hz⟩, M.algebraMap_mem ⟨z, hz⟩, hAlg ⟨z, hz⟩⟩
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨⟨β, hβmem⟩, IntermediateField.subset_adjoin E _ (Set.mem_singleton _), rfl⟩

section LocalFieldSetup

private noncomputable local instance instValRelIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    ValuativeRel E :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private noncomputable local instance instTopIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    TopologicalSpace E :=
  TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private local instance instLocalFieldIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    IsNonarchimedeanLocalField E :=
  TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private local instance instValExtIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    ValuativeExtension ℚ_[p] E :=
  TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private lemma isUnramified_Qpn_of_instances {p n : ℕ} [Fact p.Prime]
    (hV : ValuativeRel (Qpn p n)) (hT : TopologicalSpace (Qpn p n))
    (hLF : IsNonarchimedeanLocalField (Qpn p n)) (hVE : ValuativeExtension ℚ_[p] (Qpn p n)) :
    TauCeti.IsUnramified ℚ_[p] (Qpn p n) := by
  have aux : ∀ E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      E = TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n →
      ∀ (hV' : ValuativeRel E) (hT' : TopologicalSpace E)
        (hLF' : IsNonarchimedeanLocalField E) (hVE' : ValuativeExtension ℚ_[p] E),
        TauCeti.IsUnramified ℚ_[p] E := by
    rintro E rfl hV' hT' hLF' hVE'
    exact @TauCeti.isUnramified_unramifiedExtension ℚ_[p] _ _ _ _ (AlgebraicClosure ℚ_[p])
      _ _ _ n hV' hT' hLF' hVE'
  exact aux (Qpn p n) (Qpn_def p n) hV hT hLF hVE

private local instance instIsUnramifiedQpn (p n : ℕ) [Fact p.Prime] :
    TauCeti.IsUnramified ℚ_[p] (Qpn p n) :=
  isUnramified_Qpn_of_instances (instValRelIntField p _) (instTopIntField p _)
    (instLocalFieldIntField p _) (instValExtIntField p _)

private lemma eisenstein_pure_radical_props
    {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    {π : 𝒪[K]} (hπ : Irreducible π) {d : ℕ} (hd : 0 < d)
    {ξ : L} (hξ : ξ ^ d = algebraMap K L (π : K)) (hgen : K⟮ξ⟯ = ⊤) :
    TauCeti.IsTotallyRamified K L ∧ TauCeti.ramificationIndex K L = d ∧
      TauCeti.inertiaDegree K L = 1 ∧ Module.finrank K L = d := by
  have hval : valuation L ξ ≤ 1 := by
    have hpow : (valuation L ξ) ^ d ≤ 1 := by
      rw [← map_pow, hξ]
      exact (Valuation.mem_integer_iff (valuation L) _).1 (algebraMap 𝒪[K] 𝒪[L] π).2
    exact (pow_le_one_iff_of_nonneg zero_le hd.ne').1 hpow
  let ξO : 𝒪[L] := ⟨ξ, (Valuation.mem_integer_iff (valuation L) ξ).2 hval⟩
  let f : 𝒪[K][X] := X ^ d - C π
  have hf : f.IsEisensteinAt 𝓂[K] := TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible hπ hd
  have hroot : (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot ξO := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact Subtype.ext (by simpa [ξO] using hξ)
  have htot := TauCeti.isTotallyRamified_of_eisenstein_adjoin_eq_top hf hroot hgen
  have hram : TauCeti.ramificationIndex K L = d := by
    have h := TauCeti.ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top f hf ξO hroot hgen
    rwa [show f.natDegree = d from Polynomial.natDegree_X_pow_sub_C π] at h
  have hiner := TauCeti.inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top f hf ξO hroot hgen
  exact ⟨htot, hram, hiner, by rw [← TauCeti.ramificationIndex_mul_inertiaDegree K L, hram, hiner,
    mul_one]⟩

private lemma ringChar_residueField_Qpn (p n : ℕ) [Fact p.Prime] :
    ringChar 𝓀[Qpn p n] = p := by
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpne' : (p : Qpn p n) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← TauCeti.natCastValuation_ne_zero_iff_ringChar_eq (Qpn p n) (Fact.out : p.Prime) hpne']
  have hval := TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) (L := Qpn p n) p hpne
  rw [Padic.natCastValuation_self, mul_one] at hval
  have hrpos := TauCeti.ramificationIndex_pos (K := ℚ_[p]) (L := Qpn p n)
  omega

private lemma ringChar_residueField_padic (p : ℕ) [Fact p.Prime] :
    ringChar 𝓀[ℚ_[p]] = p := by
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← TauCeti.natCastValuation_ne_zero_iff_ringChar_eq ℚ_[p] (Fact.out : p.Prime) hpne,
    Padic.natCastValuation_self]
  exact one_ne_zero

end LocalFieldSetup

private lemma intermediateField_eq_of_le_of_finrank_le {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {E F : IntermediateField K Ω} [FiniteDimensional K F]
    (hEF : E ≤ F) (hfin : Module.finrank K F ≤ Module.finrank K E) : F = E := by
  have hsub : E.toSubmodule = F.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (fun _ hx ↦ hEF hx) hfin
  exact (IntermediateField.ext fun x ↦ by
    change x ∈ E.toSubmodule ↔ x ∈ F.toSubmodule; rw [hsub]).symm

/-! ### 1. Root-choice independence and divisibility monotonicity -/

/-- $K_{p,n}$ does not depend on the choice of $(p^n - 1)$-th root of $p$. -/
theorem Kpn_eq_of_pow_eq (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α β : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (hβ : β ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Kpn p n α = Kpn p n β := by
  have hle : ∀ {x y : AlgebraicClosure ℚ_[p]},
      x ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p →
      y ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p →
      Kpn p n x ≤ Kpn p n y := fun {x y} hx hy ↦ by
    have hy0 := padicTameRoot_ne_zero p n hy
    have hpow : (x / y) ^ (p ^ n - 1) = 1 := by
      rw [div_pow, hx, hy, div_self (hy ▸ pow_ne_zero _ hy0)]
    rw [Kpn_def]
    refine sup_le (Qpn_le_Kpn p n y) ?_
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, ← div_mul_cancel₀ x hy0]
    exact mul_mem (Qpn_le_Kpn p n y (mem_Qpn_of_pow_eq_one p n hpow)) (mem_Kpn_self p n y)
  exact le_antisymm (hle hα hβ) (hle hβ hα)

/-- If $m \mid n$ (with $m, n > 0$), then $K_{p,m} \le K_{p,n}$ for any choices of roots. -/
theorem Kpn_le_of_dvd (p : ℕ) [Fact p.Prime] {m n : ℕ} [NeZero m] [NeZero n]
    (hdvd : m ∣ n) {α β : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ m - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (hβ : β ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Kpn p m α ≤ Kpn p n β := by
  have hQ : Qpn p m ≤ Qpn p n := by
    rw [Qpn_def, Qpn_def]
    exact TauCeti.unramifiedExtension_le_of_dvd (NeZero.ne n) hdvd
  obtain ⟨q, hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one (x := p) hdvd
  have hβ0 := padicTameRoot_ne_zero p n hβ
  have hβq : (β ^ q) ^ (p ^ m - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p := by
    rw [← pow_mul, mul_comm, ← hq, hβ]
  have hpow : (α / β ^ q) ^ (p ^ m - 1) = 1 := by
    rw [div_pow, hα, hβq, div_self (hβq ▸ pow_ne_zero _ (pow_ne_zero q hβ0))]
  rw [Kpn_def]
  refine sup_le (hQ.trans (Qpn_le_Kpn p n β)) ?_
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff,
    ← div_mul_cancel₀ α (pow_ne_zero q hβ0)]
  exact mul_mem ((hQ.trans (Qpn_le_Kpn p n β)) (mem_Qpn_of_pow_eq_one p m hpow))
    (pow_mem (mem_Kpn_self p n β) q)

/-! ### 2. Inclusion-maximality and $p = 3, n = 1$ non-uniqueness -/

/-- Any finite totally and tamely ramified Galois extension $L/\mathbb{Q}_{p^n}$ has relative
degree dividing $p^n - 1$. -/
theorem finrank_dvd_pow_sub_one_of_totallyRamified_tame_galois (p n : ℕ) [Fact p.Prime] [NeZero n]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] L]
    (hQL : Qpn p n ≤ L) :
    let _ : Algebra (Qpn p n) L := (IntermediateField.inclusion hQL).toAlgebra
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) L
    IsGalois (Qpn p n) L → TauCeti.IsTotallyRamified (Qpn p n) L →
      TauCeti.IsTamelyRamified (Qpn p n) L → Module.finrank (Qpn p n) L ∣ p ^ n - 1 := by
  intro _ hV hT hLF _ _ _ hgal htot htame
  have _ : IsScalarTower ℚ_[p] (Qpn p n) L := .of_algebraMap_eq fun _ ↦ rfl
  have hVE : ValuativeExtension ℚ_[p] (Qpn p n) :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
  have _ : ValuativeExtension ℚ_[p] L :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have _ : ValuativeExtension (Qpn p n) L := (IntermediateField.inclusion hQL).valuativeExtension
  have _ : TauCeti.IsUnramified ℚ_[p] (Qpn p n) :=
    isUnramified_Qpn_of_instances hV hT hLF hVE
  have hdvd := TauCeti.IsTotallyRamified.finrank_dvd_card_residueField_sub_one htot htame
  have hcard : Nat.card 𝓀[Qpn p n] = p ^ n := by
    rw [TauCeti.natCard_residueField (K := ℚ_[p]) (L := Qpn p n), Padic.natCard_residueField,
      TauCeti.IsUnramified.inertiaDegree_eq_finrank, finrank_Qpn p n]
  rwa [hcard] at hdvd

/-- Inclusion-maximality of $K_{p,n}$: any finite totally and tamely ramified Galois extension
$L/\mathbb{Q}_{p^n}$ containing $K_{p,n}$ equals $K_{p,n}$. -/
theorem Kpn_maximal_totallyRamified_tame_galois (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] L]
    (hKL : Kpn p n α ≤ L) :
    let hQL : Qpn p n ≤ L := (Qpn_le_Kpn p n α).trans hKL
    let _ : Algebra (Qpn p n) L := (IntermediateField.inclusion hQL).toAlgebra
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) L
    IsGalois (Qpn p n) L → TauCeti.IsTotallyRamified (Qpn p n) L →
      TauCeti.IsTamelyRamified (Qpn p n) L → L = Kpn p n α := by
  intro hQL _ _ _ _ _ _ _ hgal htot htame
  have _ : IsScalarTower ℚ_[p] (Qpn p n) L := .of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional (Qpn p n) L := Module.Finite.of_restrictScalars_finite ℚ_[p] _ _
  have hleQ : Module.finrank (Qpn p n) L ≤ p ^ n - 1 := Nat.le_of_dvd (pow_sub_one_pos p n)
    (finrank_dvd_pow_sub_one_of_totallyRamified_tame_galois p n L hQL hgal htot htame)
  refine intermediateField_eq_of_le_of_finrank_le hKL ?_
  rw [← Module.finrank_mul_finrank ℚ_[p] (Qpn p n) L, finrank_Qpn p n, finrank_Kpn p n hα]
  exact Nat.mul_le_mul_left n hleQ

/-- Non-uniqueness counterexample at $p = 3, n = 1$: both $K_{3,1} = \mathbb{Q}_3(\sqrt{3})$ and
$L = \mathbb{Q}_3(\sqrt{-3})$ are totally and tamely ramified Galois extensions of
$\mathbb{Q}_{3^1} = \mathbb{Q}_3$ of maximal degree $2$, yet $K_{3,1} \ne L$. -/
theorem padic_maximal_tame_not_unique_p3_n1 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ α₁ α₂ : AlgebraicClosure ℚ_[3],
      α₁ ^ 2 = algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) 3 ∧
      α₂ ^ 2 = algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) (-3) ∧
      let L : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]) :=
        Qpn 3 1 ⊔ IntermediateField.adjoin ℚ_[3] {α₂}
      ∃ (_ : Module.Finite ℚ_[3] (Kpn 3 1 α₁)) (_ : Module.Finite ℚ_[3] L),
        let _ : Algebra (Qpn 3 1) L := (IntermediateField.inclusion le_sup_left).toAlgebra
        let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3])
          (Qpn 3 1)
        let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3]) (Qpn 3 1)
        let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
          (AlgebraicClosure ℚ_[3]) (Qpn 3 1)
        let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3])
          (Kpn 3 1 α₁)
        let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3])
          (Kpn 3 1 α₁)
        let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
          (AlgebraicClosure ℚ_[3]) (Kpn 3 1 α₁)
        let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3]) L
        let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3]) L
        let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
          (AlgebraicClosure ℚ_[3]) L
        IsGalois (Qpn 3 1) (Kpn 3 1 α₁) ∧ TauCeti.IsTotallyRamified (Qpn 3 1) (Kpn 3 1 α₁) ∧
        TauCeti.IsTamelyRamified (Qpn 3 1) (Kpn 3 1 α₁) ∧
        Module.finrank (Qpn 3 1) (Kpn 3 1 α₁) = 2 ∧
        IsGalois (Qpn 3 1) L ∧ TauCeti.IsTotallyRamified (Qpn 3 1) L ∧
        TauCeti.IsTamelyRamified (Qpn 3 1) L ∧ Module.finrank (Qpn 3 1) L = 2 ∧
        Kpn 3 1 α₁ ≠ L := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨α₁, hα₁⟩ := exists_padicTameRoot 3 1
  have hα₁sq : α₁ ^ 2 = algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) 3 := by simpa using hα₁
  let f : (AlgebraicClosure ℚ_[3])[X] :=
    X ^ 2 - C (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) (-3))
  obtain ⟨α₂, hα₂root⟩ := IsAlgClosed.exists_root f
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; decide)
  have hα₂sq : α₂ ^ 2 = algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) (-3) := by
    rwa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hα₂root
  let L : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]) :=
    Qpn 3 1 ⊔ IntermediateField.adjoin ℚ_[3] {α₂}
  have hQ1 : Qpn 3 1 = ⊥ :=
    intermediateField_eq_of_le_of_finrank_le bot_le
      (by rw [finrank_Qpn 3 1, IntermediateField.finrank_bot])
  have hLfin : Module.Finite ℚ_[3] L := by
    rw [show L = IntermediateField.adjoin ℚ_[3] {α₂} by simp [L, hQ1]]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α₂)
  have hKfin : Module.Finite ℚ_[3] (Kpn 3 1 α₁) := Kpn_finiteDimensional 3 1 α₁
  let _ : Algebra (Qpn 3 1) L := (IntermediateField.inclusion le_sup_left).toAlgebra
  have _ : IsScalarTower ℚ_[3] (Qpn 3 1) L := .of_algebraMap_eq fun _ ↦ rfl
  let hV : ValuativeRel (Qpn 3 1) :=
    TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3]) (Qpn 3 1)
  let hT : TopologicalSpace (Qpn 3 1) :=
    TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3]) (Qpn 3 1)
  let hLF : IsNonarchimedeanLocalField (Qpn 3 1) :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
      (AlgebraicClosure ℚ_[3]) (Qpn 3 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3]) (Kpn 3 1 α₁)
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3]) (Kpn 3 1 α₁)
  let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
    (AlgebraicClosure ℚ_[3]) (Kpn 3 1 α₁)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3]) L
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3]) L
  let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
    (AlgebraicClosure ℚ_[3]) L
  have hVE : ValuativeExtension ℚ_[3] (Qpn 3 1) :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[3] (AlgebraicClosure ℚ_[3]) (Qpn 3 1)
  have _ : ValuativeExtension ℚ_[3] (Kpn 3 1 α₁) :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[3] (AlgebraicClosure ℚ_[3]) (Kpn 3 1 α₁)
  have _ : ValuativeExtension ℚ_[3] L :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[3] (AlgebraicClosure ℚ_[3]) L
  have _ : ValuativeExtension (Qpn 3 1) (Kpn 3 1 α₁) :=
    (IntermediateField.inclusion (Qpn_le_Kpn 3 1 α₁)).valuativeExtension
  have _ : ValuativeExtension (Qpn 3 1) L :=
    (IntermediateField.inclusion (le_sup_left : Qpn 3 1 ≤ L)).valuativeExtension
  have _ : TauCeti.IsUnramified ℚ_[3] (Qpn 3 1) :=
    isUnramified_Qpn_of_instances hV hT hLF hVE
  have hα₂mem : α₂ ∈ L :=
    (le_sup_right : IntermediateField.adjoin ℚ_[3] {α₂} ≤ L)
      (IntermediateField.subset_adjoin ℚ_[3] {α₂} rfl)
  have hLgal : IsGalois (Qpn 3 1) L := by
    have hnorm : Normal ℚ_[3] L := by
      rw [IntermediateField.normal_iff_forall_map_le]
      intro σ
      rw [IntermediateField.map_le_iff_le_comap]
      refine sup_le ?_ ?_
      · rw [← IntermediateField.map_le_iff_le_comap]
        exact (IntermediateField.normal_iff_forall_map_le.mp
          (instIsGaloisQpn 3 1).to_normal σ).trans le_sup_left
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        change σ α₂ ∈ L
        have hsq : (σ α₂) ^ 2 = α₂ ^ 2 := by rw [← map_pow, hα₂sq, AlgHom.commutes]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;>
          [exact h.symm ▸ hα₂mem; exact h.symm ▸ neg_mem hα₂mem]
    have _ : IsGalois ℚ_[3] L := ⟨⟩
    exact IsGalois.tower_top_of_isGalois ℚ_[3] (Qpn 3 1) L
  have hπneg3 : Irreducible (algebraMap 𝒪[ℚ_[3]] 𝒪[Qpn 3 1] (((-1 : ℤ) : 𝒪[ℚ_[3]]) * 3)) :=
    TauCeti.IsUnramified.irreducible_algebraMap
      (TauCeti.Padic.irreducible_intCast_mul_natCast_self (p := 3) (m := -1) (by decide))
  have hξL : (⟨α₂, hα₂mem⟩ : L) ^ 2 =
      algebraMap (Qpn 3 1) L
        ((algebraMap 𝒪[ℚ_[3]] 𝒪[Qpn 3 1] (((-1 : ℤ) : 𝒪[ℚ_[3]]) * 3) : 𝒪[Qpn 3 1]) : Qpn 3 1) :=
    Subtype.ext <| by
      rw [IntermediateField.coe_pow, hα₂sq]
      simp [← IsScalarTower.algebraMap_apply]; norm_cast
  obtain ⟨hLtot, hLram, _, hLfinrank⟩ := eisenstein_pure_radical_props hπneg3 (by norm_num : 0 < 2)
    hξL (adjoin_eq_top_of_eq_sup_adjoin (fun _ ↦ rfl) hα₂mem rfl)
  have hLtame : TauCeti.IsTamelyRamified (Qpn 3 1) L := by
    rw [TauCeti.isTamelyRamified_iff, ringChar_residueField_Qpn 3 1, hLram]; decide
  have _ : IsGalois ℚ_[3] (Kpn 3 1 α₁) := Kpn_isGalois 3 1 hα₁
  have hKtot := Kpn_isTotallyRamified_over_Qpn 3 1 hα₁
  have hne : Kpn 3 1 α₁ ≠ L := by
    intro heq
    have hα₁0 := padicTameRoot_ne_zero 3 1 hα₁
    let w : AlgebraicClosure ℚ_[3] := α₂ / α₁
    have hwsq : w ^ 2 = -1 := by
      rw [div_pow, hα₂sq, hα₁sq, map_neg, neg_div, div_self (hα₁sq ▸ pow_ne_zero 2 hα₁0)]
    let E : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]) := ℚ_[3]⟮w⟯
    have hEK : E ≤ Kpn 3 1 α₁ := IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (div_mem (heq ▸ hα₂mem) (mem_Kpn_self 3 1 α₁)))
    have _ : Module.Finite ℚ_[3] E := finiteDimensional_of_le_Kpn 3 1 hEK
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3]) E
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[3] (AlgebraicClosure ℚ_[3]) E
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[3]
      (AlgebraicClosure ℚ_[3]) E
    have _ : ValuativeExtension ℚ_[3] E :=
      TauCeti.finiteIntermediateField_valuativeExtension ℚ_[3] (AlgebraicClosure ℚ_[3]) E
    let _ : Algebra E (Kpn 3 1 α₁) := (IntermediateField.inclusion hEK).toAlgebra
    have _ : IsScalarTower ℚ_[3] E (Kpn 3 1 α₁) := .of_algebraMap_eq fun _ ↦ rfl
    have _ : ValuativeExtension E (Kpn 3 1 α₁) :=
      (IntermediateField.inclusion hEK).valuativeExtension
    have hEunr : TauCeti.IsUnramified ℚ_[3] E := by
      rw [← IntermediateField.le_maximalUnramifiedExtension_iff, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      exact TauCeti.mem_maximalUnramifiedExtension_of_pow_eq_one
        (by rw [ringChar_residueField_padic 3]; exact (by decide : ¬ (3 ∣ 4)))
        (by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hwsq]; norm_num)
    have hKiner : TauCeti.inertiaDegree ℚ_[3] (Kpn 3 1 α₁) = 1 := by
      rw [TauCeti.inertiaDegree_tower (K := ℚ_[3]) (L := Qpn 3 1) (Kpn 3 1 α₁),
        TauCeti.IsUnramified.inertiaDegree_eq_finrank, finrank_Qpn 3 1,
        TauCeti.IsTotallyRamified.inertiaDegree_eq_one hKtot, mul_one]
    have hEiner : TauCeti.inertiaDegree ℚ_[3] E = 1 :=
      Nat.eq_one_of_mul_eq_one_right
        ((TauCeti.inertiaDegree_tower (K := ℚ_[3]) (L := E) (Kpn 3 1 α₁)).symm.trans hKiner)
    have hEbot : E = ⊥ := intermediateField_eq_of_le_of_finrank_le bot_le (by
      rw [← TauCeti.IsUnramified.inertiaDegree_eq_finrank, hEiner, IntermediateField.finrank_bot])
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp
      (show w ∈ (⊥ : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3])) from
        hEbot ▸ IntermediateField.subset_adjoin ℚ_[3] {w} rfl)
    have hsq : r * r = -1 := (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])).injective
      (by rw [map_mul, hr, ← sq, hwsq, map_neg, map_one])
    exact Padic.not_isSquare_neg_one_of_mod_four_ne_one (p := 3) (by decide) ⟨r, hsq.symm⟩
  exact ⟨α₁, α₂, hα₁sq, hα₂sq, hKfin, hLfin,
    IsGalois.tower_top_of_isGalois ℚ_[3] (Qpn 3 1) (Kpn 3 1 α₁), hKtot,
    Kpn_isTamelyRamified_over_Qpn 3 1 hα₁, by simpa using finrank_Qpn_Kpn 3 1 hα₁,
    hLgal, hLtot, hLtame, hLfinrank, hne⟩

/-! ### 3. Cofinality in the maximal tamely ramified extension of $\mathbb{Q}_p$ -/

/-- $K_{p,n}$ is contained in the maximal tamely ramified extension of $\mathbb{Q}_p$. -/
theorem Kpn_le_maximalTameExtension (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Kpn p n α ≤ TauCeti.maximalTameExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
  rw [Kpn_def]
  refine sup_le ?_ ?_
  · rw [Qpn_def]
    exact (TauCeti.unramifiedExtension_le_maximalUnramifiedExtension
      (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) n).trans
      (TauCeti.maximalUnramifiedExtension_le_maximalTameExtension
        (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]))
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hndvd : ¬ ringChar 𝓀[ℚ_[p]] ∣ p ^ n - 1 := by
      rw [ringChar_residueField_padic p]
      intro hdvd
      have hpn : p ∣ p ^ n := dvd_pow_self p (NeZero.ne n)
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
      exact (Fact.out : p.Prime).not_dvd_one
        ((by omega : p ^ n - (p ^ n - 1) = 1) ▸ Nat.dvd_sub hpn hdvd)
    exact TauCeti.mem_maximalTameExtension_of_pow_eq hndvd (Units.mk0 (p : ℚ_[p]) hpne) hα

/-- The directed union $\bigcup_{n \ge 1} K_{p,n}$ equals the maximal tamely ramified extension
of $\mathbb{Q}_p$. -/
theorem iSup_Kpn_eq_maximalTameExtension (p : ℕ) [Fact p.Prime]
    (α : ℕ+ → AlgebraicClosure ℚ_[p])
    (hα : ∀ n : ℕ+, (α n) ^ (p ^ (n : ℕ) - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    (⨆ n : ℕ+, Kpn p (n : ℕ) (α n)) =
      TauCeti.maximalTameExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
  refine le_antisymm (iSup_le fun n ↦ Kpn_le_maximalTameExtension p (n : ℕ) (hα n)) ?_
  rw [TauCeti.maximalTameExtension_eq_sup_adjoin
    (TauCeti.Padic.isUniformizer_natCast_self (p := p))]
  refine sup_le ?_ ?_
  · rw [TauCeti.maximalUnramifiedExtension_le_iff]
    intro f
    rcases eq_or_ne f 0 with rfl | hf
    · rw [TauCeti.unramifiedExtension_zero]; exact bot_le
    · rw [← Qpn_def p f]
      exact (Qpn_le_Kpn p f (α ⟨f, Nat.pos_of_ne_zero hf⟩)).trans
        (le_iSup (fun m : ℕ+ ↦ Kpn p (m : ℕ) (α m)) ⟨f, Nat.pos_of_ne_zero hf⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨m, hm, hxm⟩
    rw [ringChar_residueField_padic p] at hm
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (h0 ▸ dvd_zero p)
    have hcop : Nat.Coprime p m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm
    let n : ℕ+ := ⟨m.totient, Nat.totient_pos.mpr hmpos⟩
    obtain ⟨q, hq⟩ : m ∣ p ^ (n : ℕ) - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).1
        (Nat.ModEq.pow_totient hcop).symm
    have hα0 := padicTameRoot_ne_zero p (n : ℕ) (hα n)
    have hαq : (α n ^ q) ^ m = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p := by
      rw [← pow_mul, mul_comm, ← hq, hα n]
    have hpow : (x / α n ^ q) ^ (p ^ (n : ℕ) - 1) = 1 := by
      rw [hq, pow_mul, div_pow, hxm, hαq]
      change (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p /
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) ^ q = 1
      rw [div_self (hαq ▸ pow_ne_zero _ (pow_ne_zero q hα0)), one_pow]
    have hxmem : x ∈ Kpn p (n : ℕ) (α n) := by
      rw [← div_mul_cancel₀ x (pow_ne_zero q hα0)]
      exact mul_mem (Qpn_le_Kpn p (n : ℕ) (α n) (mem_Qpn_of_pow_eq_one p (n : ℕ) hpow))
        (pow_mem (mem_Kpn_self p (n : ℕ) (α n)) q)
    exact le_iSup (fun k : ℕ+ ↦ Kpn p (k : ℕ) (α k)) n hxmem

/-- Cofinality of $\{K_{p,n}\}_{n \ge 1}$: every finite subextension of the maximal tamely
ramified extension of $\mathbb{Q}_p$ is contained in $K_{p,n}$ for some $n \ge 1$. -/
theorem Kpn_cofinal_in_maximalTameExtension (p : ℕ) [Fact p.Prime]
    (α : ℕ+ → AlgebraicClosure ℚ_[p])
    (hα : ∀ n : ℕ+, (α n) ^ (p ^ (n : ℕ) - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] L]
    (hL : L ≤ TauCeti.maximalTameExtension ℚ_[p] (AlgebraicClosure ℚ_[p])) :
    ∃ n : ℕ+, L ≤ Kpn p (n : ℕ) (α n) := by
  have hdir : Directed (· ≤ ·) (fun n : ℕ+ ↦ Kpn p (n : ℕ) (α n)) := fun m n ↦
    ⟨m * n,
      Kpn_le_of_dvd p (dvd_mul_right (m : ℕ) (n : ℕ)) (hα m) (hα (m * n)),
      Kpn_le_of_dvd p (dvd_mul_left (n : ℕ) (m : ℕ)) (hα n) (hα (m * n))⟩
  have hmem : ∀ x ∈ L, ∃ n : ℕ+, x ∈ Kpn p (n : ℕ) (α n) := fun x hx ↦ by
    have hx' : x ∈ (⨆ n : ℕ+, Kpn p (n : ℕ) (α n) :
        IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) :=
      (iSup_Kpn_eq_maximalTameExtension p α hα).symm ▸ hL hx
    exact Set.mem_iUnion.mp (IntermediateField.coe_iSup_of_directed hdir ▸ hx')
  let b := Module.finBasis ℚ_[p] L
  choose f hf using fun i ↦ hmem (b i : AlgebraicClosure ℚ_[p]) (b i).2
  let N : ℕ+ := ⟨∏ i, (f i : ℕ), Finset.prod_pos fun i _ ↦ (f i).pos⟩
  refine ⟨N, fun x hx ↦ ?_⟩
  have hxsum : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : AlgebraicClosure ℚ_[p]) :=
    (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm).trans (IntermediateField.coe_sum L _)
  rw [hxsum]
  refine sum_mem fun i _ ↦ SMulMemClass.smul_mem _ ?_
  have hdvd : (f i : ℕ) ∣ (N : ℕ) :=
    Finset.dvd_prod_of_mem (fun j ↦ (f j : ℕ)) (Finset.mem_univ i)
  exact Kpn_le_of_dvd p hdvd (hα (f i)) (hα N) (hf i)

/-- Every finite tamely ramified extension $L/\mathbb{Q}_p$ inside $\overline{\mathbb{Q}}_p$ is
contained in $K_{p,n}$ for some $n \ge 1$. -/
theorem Kpn_cofinal_of_isTamelyRamified (p : ℕ) [Fact p.Prime]
    (α : ℕ+ → AlgebraicClosure ℚ_[p])
    (hα : ∀ n : ℕ+, (α n) ^ (p ^ (n : ℕ) - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] L] :
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) L
    TauCeti.IsTamelyRamified ℚ_[p] L → ∃ n : ℕ+, L ≤ Kpn p (n : ℕ) (α n) := by
  intro _ _ _ htame
  have _ : ValuativeExtension ℚ_[p] L :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  exact Kpn_cofinal_in_maximalTameExtension p α hα L
    ((TauCeti.le_maximalTameExtension_iff (K := ℚ_[p]) (L := L)).mpr htame)

end Papers.arxiv_2204_00658
