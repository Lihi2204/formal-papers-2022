module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.GeneralizedGabidulin
public import Papers.arxiv_2201_08242.AppendixRank
public import Papers.arxiv_2201_08242.AppendixSystem

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Lower Bound for Eight-Dimensional Generalized Gabidulin Codes in $M_4(\mathbb{F}_q)$

This module formalizes Section 4.1 of `arXiv:2201.08242`, proving that
every generalized Gabidulin code $\mathcal{G}_{s,2} \subset M_{4 \times 4}(\mathbb{F}_q)$
($\gcd(s, 4) = 1$) has tensor rank at least `11` and hence is not minimum tensor rank (`IsMTR`),
under standard Lean axioms:

1. Endomorphism-level characterization of `RankMetric.codeTensorRank` for generalized Gabidulin
   codes in terms of spanning families of `RankMetric.traceRankOneEnd` maps.
2. Step 1 (`stepOneTraceEnd`, `stepOne_mem_classification`, `stepOne_linear_combination_vanish`):
   explicit necessary conditions for a rank-one trace endomorphism to lie in
   $\mathcal{G}_{1,2} \sqcup \langle T_1, T_2 \rangle_{\mathbb{F}_q}$ and vanishing of
   $\mathbb{F}_q$-linear combinations determined by kernel vectors of `frobSystemMatrix`.
3. Step 2 and Theorem 4.1 (`codeTensorRank_gabidulin_four_two_ge_eleven`,
   `not_isMTR_gabidulin_four_two`): ruling out tensor rank `10` by Steinitz exchange onto a
   two-dimensional complement, `thm_o_sistemone`, `thm_ranghi_rank_lt_ten`, and Galois kernel
   descent (`exists_rat_ker_of_frobSystemMatrix_rank_lt`).

## Main declarations

* `Papers.arxiv_2201_08242.codeTensorRank_gabidulin_le_iff_exists_traceRankOneEnd_span`:
  endomorphism-level rank-one spanning characterization of `codeTensorRank (genGabidulinCode ...)`.
* `Papers.arxiv_2201_08242.stepOneTraceEnd`: the parameterized four-term linearized
  endomorphism arising in Step 1.
* `Papers.arxiv_2201_08242.stepOne_mem_classification`: classification of rank-one trace
  endomorphisms in $\mathcal{G}_{1,2} \sqcup \langle T_1, T_2 \rangle_{\mathbb{F}_q}$.
* `Papers.arxiv_2201_08242.stepOne_linear_combination_vanish`: linear dependence of
  `stepOneTraceEnd` and `T₁, T₂` from a right kernel vector of `frobSystemMatrix`.
* `Papers.arxiv_2201_08242.codeTensorRank_gabidulin_four_two_ge_eleven`,
  `Papers.arxiv_2201_08242.not_isMTR_gabidulin_four_two`: Theorem 4.1.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  * Section 4.1 (`main.tex:236`): `codeTensorRank_gabidulin_le_iff_exists_traceRankOneEnd_span`
  * Step 1 (`main.tex:247–343`): `stepOneTraceEnd`, `stepOne_mem_classification`
  * Step 2 (`main.tex:345–389`): `stepOne_linear_combination_vanish`
  * Theorem  (`main.tex:232–234, 389–391`):
    `codeTensorRank_gabidulin_four_two_ge_eleven`, `not_isMTR_gabidulin_four_two`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_08242

open scoped Matrix

/-! ### 1. Endomorphism-Level Rank-One Spanning Characterization -/

section EndomorphismSpan

/-- A generalized Gabidulin code `RankMetric.genGabidulinCode F E b s k` has tensor rank at most `R`
if and only if `RankMetric.genGabidulinEndSubmodule F E s k` is contained in the `F`-span of `R`
nonzero rank-one trace endomorphisms `RankMetric.traceRankOneEnd F E (α r) (β r)`. -/
theorem codeTensorRank_gabidulin_le_iff_exists_traceRankOneEnd_span
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Module.Basis ι F E) {s k R : ℕ} :
    RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s k) ≤ R ↔
      ∃ α β : Fin R → E, (∀ r, α r ≠ 0 ∧ β r ≠ 0) ∧
        RankMetric.genGabidulinEndSubmodule F E s k ≤
          Submodule.span F (Set.range fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r)) := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  let e : (E →ₗ[F] E) ≃ₗ[F] Matrix ι ι F := LinearMap.toMatrix b b
  rw [RankMetric.codeTensorRank_le_iff_exists_rank_one_span]
  constructor
  · rintro ⟨A, hArank, hC⟩
    have hex : ∀ r : Fin R, ∃ α β : E,
        α ≠ 0 ∧ β ≠ 0 ∧ e.symm (A r) = RankMetric.traceRankOneEnd F E α β := fun r ↦
      RankMetric.exists_traceRankOneEnd_of_rank_toMatrix_eq_one b
        (by simpa [e] using hArank r)
    choose α β hα hβ hAeq using hex
    refine ⟨α, β, fun r ↦ ⟨hα r, hβ r⟩, fun f hf ↦ ?_⟩
    have hef : e f ∈ Submodule.span F (Set.range A) :=
      hC (RankMetric.mem_genGabidulinCode_iff.mpr ⟨f, hf, rfl⟩)
    have hrange : Set.range A =
        e.toLinearMap '' Set.range (fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r)) := by
      ext M
      simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨_, ⟨r, rfl⟩, by rw [← hAeq r, LinearEquiv.apply_symm_apply]⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        exact ⟨r, by rw [← hAeq r, LinearEquiv.apply_symm_apply]⟩
    rw [hrange, ← Submodule.map_span] at hef
    rcases Submodule.mem_map.mp hef with ⟨g, hg, hge⟩
    exact (e.injective hge) ▸ hg
  · rintro ⟨α, β, hne, hsub⟩
    refine ⟨fun r ↦ e (RankMetric.traceRankOneEnd F E (α r) (β r)), fun r ↦ ?_, ?_⟩
    · exact (RankMetric.rank_toMatrix_traceRankOneEnd_eq_one b (α r) (β r)).mpr (hne r)
    · have hrange : Set.range (fun r ↦ e (RankMetric.traceRankOneEnd F E (α r) (β r))) =
          e.toLinearMap '' Set.range (fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r)) := by
        ext M; simp
      rw [RankMetric.genGabidulinCode_def, hrange, ← Submodule.map_span]
      exact Submodule.map_mono hsub

end EndomorphismSpan

/-! ### 2. Frobenius Helpers and Step 1 Parameterization -/

section StepOne

private lemma frob_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma frobPow_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgHom F E) ^ m) x = x ^ (Fintype.card F ^ m) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

private lemma add_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a b : E) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_add, frob_apply, frob_apply]

private lemma algebraMap_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) :
    (algebraMap F E c) ^ Fintype.card F = algebraMap F E c := by
  rw [← map_pow, FiniteField.pow_card]

private lemma algebraMap_pow_card_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) (k : ℕ) :
    (algebraMap F E c) ^ (Fintype.card F ^ k) = algebraMap F E c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, algebraMap_pow_card]

private lemma pow_card_pow_four {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (x : E) :
    x ^ (Fintype.card F ^ 4) = x := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_card_inj (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {a b : E} (hab : a ^ Fintype.card F = b ^ Fintype.card F) : a = b := by
  apply (FiniteField.frobeniusAlgHom F E).injective
  change FiniteField.frobeniusAlgHom F E a = FiniteField.frobeniusAlgHom F E b
  rwa [frob_apply, frob_apply]

private lemma mem_frob1 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 1 ↔ x ^ Fintype.card F = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, pow_one]

/-- The parameterized endomorphism arising in Step 1 (`main.tex:341`), whose Frobenius
coefficients are `α₂ * β₂ * D ^ (q^2 + q + 1) / N ^ (q + 1)`,
`α₂ * β₂ ^ q * D ^ (q^2 + q) / N ^ q`, `α₂ * β₂ ^ (q^2) * D ^ (q^2)`, and
`α₂ * β₂ ^ (q^3) * N ^ (q^2)` where `D = stepOneD F (β₁ / β₂) (α₁ / α₂) lam` and
`N = stepOneN F (β₁ / β₂) (α₁ / α₂) lam`. -/
def stepOneTraceEnd (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) (lam : F) : E →ₗ[F] E :=
  let q := Fintype.card F
  let D := stepOneD F (β₁ / β₂) (α₁ / α₂) lam
  let N := stepOneN F (β₁ / β₂) (α₁ / α₂) lam
  { toFun := fun x ↦
      (α₂ * β₂ * D ^ (q ^ 2 + q + 1) / N ^ (q + 1)) * x +
      (α₂ * β₂ ^ q * D ^ (q ^ 2 + q) / N ^ q) * x ^ q +
      (α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2)) * x ^ (q ^ 2) +
      (α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)) * x ^ (q ^ 3)
    map_add' := fun x y ↦ by
      have h1 : (x + y) ^ q = x ^ q + y ^ q := add_pow_card F x y
      have h2 : (x + y) ^ (q ^ 2) = x ^ (q ^ 2) + y ^ (q ^ 2) := by
        rw [← frobPow_apply, map_add, frobPow_apply, frobPow_apply]
      have h3 : (x + y) ^ (q ^ 3) = x ^ (q ^ 3) + y ^ (q ^ 3) := by
        rw [← frobPow_apply, map_add, frobPow_apply, frobPow_apply]
      rw [h1, h2, h3]; ring
    map_smul' := fun r x ↦ by
      have h1 : (r • x) ^ q = r • x ^ q := by
        rw [← frob_apply (F := F), map_smul, frob_apply]
      have h2 : (r • x) ^ (q ^ 2) = r • x ^ (q ^ 2) := by
        rw [← frobPow_apply (F := F) 2, map_smul, frobPow_apply]
      have h3 : (r • x) ^ (q ^ 3) = r • x ^ (q ^ 3) := by
        rw [← frobPow_apply (F := F) 3, map_smul, frobPow_apply]
      simp only [RingHom.id_apply]
      rw [h1, h2, h3]
      simp only [Algebra.smul_def]
      ring }

theorem stepOneTraceEnd_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (α₁ α₂ β₁ β₂ : E) (lam : F) :
    ⇑(stepOneTraceEnd F α₁ α₂ β₁ β₂ lam) = fun x ↦
      let q := Fintype.card F
      let D := stepOneD F (β₁ / β₂) (α₁ / α₂) lam
      let N := stepOneN F (β₁ / β₂) (α₁ / α₂) lam
      (α₂ * β₂ * D ^ (q ^ 2 + q + 1) / N ^ (q + 1)) * x +
      (α₂ * β₂ ^ q * D ^ (q ^ 2 + q) / N ^ q) * x ^ q +
      (α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2)) * x ^ (q ^ 2) +
      (α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)) * x ^ (q ^ 3) := by rfl

@[simp, grind =]
theorem stepOneTraceEnd_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (α₁ α₂ β₁ β₂ : E) (lam : F) (x : E) :
    stepOneTraceEnd F α₁ α₂ β₁ β₂ lam x =
      let q := Fintype.card F
      let D := stepOneD F (β₁ / β₂) (α₁ / α₂) lam
      let N := stepOneN F (β₁ / β₂) (α₁ / α₂) lam
      (α₂ * β₂ * D ^ (q ^ 2 + q + 1) / N ^ (q + 1)) * x +
      (α₂ * β₂ ^ q * D ^ (q ^ 2 + q) / N ^ q) * x ^ q +
      (α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2)) * x ^ (q ^ 2) +
      (α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)) * x ^ (q ^ 3) := by rfl

private lemma stepOneTraceEnd_eq_frobCoeffEval {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) (α₁ α₂ β₁ β₂ : E) (lam : F) :
    stepOneTraceEnd F α₁ α₂ β₁ β₂ lam =
      RankMetric.frobCoeffEval F E fun i ↦
        let q := Fintype.card F
        let D := stepOneD F (β₁ / β₂) (α₁ / α₂) lam
        let N := stepOneN F (β₁ / β₂) (α₁ / α₂) lam
        ![α₂ * β₂ * D ^ (q ^ 2 + q + 1) / N ^ (q + 1),
          α₂ * β₂ ^ q * D ^ (q ^ 2 + q) / N ^ q,
          α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2),
          α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)] (finCongr hdim i) := by
  ext x
  rw [stepOneTraceEnd_apply, RankMetric.frobCoeffEval_apply]
  have hsum : ∀ f : Fin (Module.finrank F E) → E,
      ∑ i : Fin (Module.finrank F E), f i =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f
    rw [← Equiv.sum_comp (finCongr hdim).symm f, Fin.sum_univ_four]
    simp only [finCongr_symm, finCongr_apply]
    rfl
  rw [hsum]
  simp [finCongr_apply, pow_zero, pow_one, add_assoc]

private lemma frobCoeffEquiv_symm_stepOneTraceEnd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hdim : Module.finrank F E = 4) (α₁ α₂ β₁ β₂ : E)
    (lam : F) (i : Fin (Module.finrank F E)) :
    (RankMetric.frobCoeffEquiv F E).symm (stepOneTraceEnd F α₁ α₂ β₁ β₂ lam) i =
      let q := Fintype.card F
      let D := stepOneD F (β₁ / β₂) (α₁ / α₂) lam
      let N := stepOneN F (β₁ / β₂) (α₁ / α₂) lam
      ![α₂ * β₂ * D ^ (q ^ 2 + q + 1) / N ^ (q + 1),
        α₂ * β₂ ^ q * D ^ (q ^ 2 + q) / N ^ q,
        α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2),
        α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)] (finCongr hdim i) := by
  rw [stepOneTraceEnd_eq_frobCoeffEval hdim, ← RankMetric.frobCoeffEquiv_apply,
    LinearEquiv.symm_apply_apply]

private lemma stepOneD_pow_card_sq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (c₁ c₂ : F) (hc₂ : c₂ ≠ 0) :
    algebraMap F E c₂ * α₂ * β₂ ^ (Fintype.card F ^ 2) *
        stepOneD F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) ^ (Fintype.card F ^ 2) =
      algebraMap F E c₁ * α₁ * β₁ ^ (Fintype.card F ^ 2) +
        algebraMap F E c₂ * α₂ * β₂ ^ (Fintype.card F ^ 2) := by
  set q := Fintype.card F
  have hD : stepOneD F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) ^ (q ^ 2) =
      algebraMap F E (c₁ / c₂) * (α₁ / α₂) * (β₁ / β₂) ^ (q ^ 2) + 1 := by
    rw [stepOneD_apply, ← frobPow_apply (F := F) 2, map_add, map_one, map_mul, map_mul,
      frobPow_apply, frobPow_apply, frobPow_apply, algebraMap_pow_card_pow _ 2,
      ← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring, pow_card_pow_four hdim]
  rw [hD, div_pow, map_div₀]
  have hc2E : algebraMap F E c₂ ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc₂
  have hβ2q2 : β₂ ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hβ₂
  field_simp

private lemma stepOneN_pow_card_sq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (c₁ c₂ : F) (hc₂ : c₂ ≠ 0) :
    algebraMap F E c₂ * α₂ * β₂ ^ (Fintype.card F ^ 3) *
        stepOneN F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) ^ (Fintype.card F ^ 2) =
      algebraMap F E c₁ * α₁ * β₁ ^ (Fintype.card F ^ 3) +
        algebraMap F E c₂ * α₂ * β₂ ^ (Fintype.card F ^ 3) := by
  set q := Fintype.card F
  have hN : stepOneN F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) ^ (q ^ 2) =
      algebraMap F E (c₁ / c₂) * (α₁ / α₂) * (β₁ / β₂) ^ (q ^ 3) + 1 := by
    rw [stepOneN_apply, ← frobPow_apply (F := F) 2, map_add, map_one, map_mul, map_mul,
      frobPow_apply, frobPow_apply, frobPow_apply, algebraMap_pow_card_pow _ 2,
      ← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring, pow_card_pow_four hdim,
      ← pow_mul, show q * q ^ 2 = q ^ 3 by ring]
  rw [hN, div_pow, map_div₀]
  have hc2E : algebraMap F E c₂ ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc₂
  have hβ2q3 : β₂ ^ (q ^ 3) ≠ 0 := pow_ne_zero _ hβ₂
  field_simp

private lemma traceRankOneEnd_eq_smul_of_frob_eq {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {α β α₃ β₃ : E} (hα : α ≠ 0) (hβ : β ≠ 0) (hα₃ : α₃ ≠ 0) (hβ₃ : β₃ ≠ 0)
    {c : F} (hc : c ≠ 0)
    (heq2 : algebraMap F E c * α * β ^ (Fintype.card F ^ 2) = α₃ * β₃ ^ (Fintype.card F ^ 2))
    (heq3 : algebraMap F E c * α * β ^ (Fintype.card F ^ 3) = α₃ * β₃ ^ (Fintype.card F ^ 3)) :
    RankMetric.traceRankOneEnd F E α₃ β₃ = c • RankMetric.traceRankOneEnd F E α β := by
  set q := Fintype.card F
  have hpow32 : (β₃ / β) ^ (q ^ 3) = (β₃ / β) ^ (q ^ 2) := by
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hβ) (pow_ne_zero _ hβ)]
    have hcE : algebraMap F E c ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc
    apply mul_left_cancel₀ (mul_ne_zero hα₃ (mul_ne_zero hcE hα))
    calc
      (α₃ * (algebraMap F E c * α)) * (β₃ ^ (q ^ 3) * β ^ (q ^ 2))
          = (α₃ * β₃ ^ (q ^ 3)) * (algebraMap F E c * α * β ^ (q ^ 2)) := by ring
      _ = (algebraMap F E c * α * β ^ (q ^ 3)) * (α₃ * β₃ ^ (q ^ 2)) := by rw [heq3, heq2]
      _ = (α₃ * (algebraMap F E c * α)) * (β₃ ^ (q ^ 2) * β ^ (q ^ 3)) := by ring
  have hpowq : (β₃ / β) ^ q = β₃ / β := by
    rw [show q ^ 3 = q ^ 2 * q by ring, pow_mul, show q ^ 2 = q * q by ring, pow_mul] at hpow32
    exact pow_card_inj F (pow_card_inj F hpow32)
  have hmem : β₃ / β ∈ IntermediateField.frobeniusPow F E 1 := mem_frob1.mpr hpowq
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
  rcases hmem with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h0 ↦ div_ne_zero hβ₃ hβ (by rw [← hr, h0, map_zero])
  have hβ₃_eq : β₃ = r • β := by
    rw [Algebra.smul_def, hr, div_mul_cancel₀ _ hβ]
  have hα₃_eq : α₃ = (c * r⁻¹) • α := by
    have hrE : algebraMap F E r ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hr0
    have hβ20 : β ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hβ
    rw [hβ₃_eq, Algebra.smul_def, mul_pow, algebraMap_pow_card_pow _ 2] at heq2
    have hmul : α₃ * algebraMap F E r = algebraMap F E c * α :=
      mul_right_cancel₀ hβ20 (by linear_combination -heq2)
    rw [Algebra.smul_def, map_mul, map_inv₀]
    apply mul_right_cancel₀ hrE
    rw [hmul]
    field_simp
  rw [hα₃_eq, hβ₃_eq, RankMetric.traceRankOneEnd_smul_left,
    RankMetric.traceRankOneEnd_smul_right, smul_smul]
  congr 1
  field_simp

/-- Step 1 classification (`main.tex:247–343`): if a nonzero rank-one trace endomorphism
`traceRankOneEnd F E α₃ β₃` lies in `genGabidulinEndSubmodule F E 1 2 ⊔ span {T₁, T₂}` over a
degree-four extension `[E : F] = 4`, then either it lies in `span {T₁, T₂}`, or there exist
`c₁, c₂ : F` with `c₁ * c₂ ≠ 0` satisfying non-vanishing of `stepOneN` and `stepOneD`, the
homogeneous degree-four norm equation `numDenLHS = numDenRHS`, the explicit formula
`traceRankOneEnd F E α₃ β₃ = c₂ • stepOneTraceEnd F α₁ α₂ β₁ β₂ (c₁ / c₂)`, and the power
identity for `β₃ ^ (q - 1)`. -/
theorem stepOne_mem_classification {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {α₁ α₂ β₁ β₂ α₃ β₃ : E}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hα₃ : α₃ ≠ 0) (hβ₃ : β₃ ≠ 0)
    (hmem : RankMetric.traceRankOneEnd F E α₃ β₃ ∈
      RankMetric.genGabidulinEndSubmodule F E 1 2 ⊔
        Submodule.span F
          {RankMetric.traceRankOneEnd F E α₁ β₁, RankMetric.traceRankOneEnd F E α₂ β₂}) :
    RankMetric.traceRankOneEnd F E α₃ β₃ ∈
      Submodule.span F
        {RankMetric.traceRankOneEnd F E α₁ β₁, RankMetric.traceRankOneEnd F E α₂ β₂} ∨
    ∃ c₁ c₂ : F, c₁ * c₂ ≠ 0 ∧
      stepOneN F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) ≠ 0 ∧
      stepOneD F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) ≠ 0 ∧
      numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ = numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ ∧
      RankMetric.traceRankOneEnd F E α₃ β₃ = c₂ • stepOneTraceEnd F α₁ α₂ β₁ β₂ (c₁ / c₂) ∧
      β₃ ^ (Fintype.card F - 1) = β₂ ^ (Fintype.card F - 1) *
        (stepOneN F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂) /
          stepOneD F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂)) := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  rcases Submodule.mem_sup.mp hmem with ⟨g, hg, h, hh, hsum⟩
  rcases Submodule.mem_span_pair.mp hh with ⟨c₁, c₂, rfl⟩
  set q := Fintype.card F
  have hg_zero : ∀ i : Fin (Module.finrank F E), i.val = 2 ∨ i.val = 3 →
      (RankMetric.frobCoeffEquiv F E).symm g i = 0 := by
    intro i hi
    refine (RankMetric.mem_genGabidulinEndSubmodule_iff_frobCoeff
      (by omega) (by rw [hdim]; decide)).mp hg i fun j hmod ↦ ?_
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi2 | hi3 <;> rcases hj with hj0 | hj1 <;>
      (conv at hmod => lhs; rw [hdim]) <;> omega
  have heq_coeff : ∀ i : Fin (Module.finrank F E), i.val = 2 ∨ i.val = 3 →
      algebraMap F E c₁ * α₁ * β₁ ^ (q ^ i.val) + algebraMap F E c₂ * α₂ * β₂ ^ (q ^ i.val) =
        α₃ * β₃ ^ (q ^ i.val) := by
    intro i hi
    have hcon := congrArg (fun f ↦ (RankMetric.frobCoeffEquiv F E).symm f i) hsum
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      RankMetric.frobCoeffEquiv_symm_traceRankOneEnd, hg_zero i hi, zero_add] at hcon
    simpa only [Algebra.smul_def, mul_assoc] using hcon
  have heq2 : algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 2) + algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 2) =
      α₃ * β₃ ^ (q ^ 2) := by
    simpa using heq_coeff ⟨2, by omega⟩ (Or.inl rfl)
  have heq3 : algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 3) + algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 3) =
      α₃ * β₃ ^ (q ^ 3) := by
    simpa using heq_coeff ⟨3, by omega⟩ (Or.inr rfl)
  by_cases hc1 : c₁ = 0
  · subst hc1
    have hc2 : c₂ ≠ 0 := fun hc20 ↦ mul_ne_zero hα₃ (pow_ne_zero _ hβ₃)
      (by simpa [hc20] using heq2.symm)
    left
    have hT := traceRankOneEnd_eq_smul_of_frob_eq hα₂ hβ₂ hα₃ hβ₃ hc2
      (by simpa using heq2) (by simpa using heq3)
    rw [hT]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · by_cases hc2 : c₂ = 0
    · subst hc2
      left
      have hT := traceRankOneEnd_eq_smul_of_frob_eq hα₁ hβ₁ hα₃ hβ₃ hc1
        (by simpa using heq2) (by simpa using heq3)
      rw [hT]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · right
      refine ⟨c₁, c₂, mul_ne_zero hc1 hc2, ?_⟩
      set D := stepOneD F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂)
      set N := stepOneN F (β₁ / β₂) (α₁ / α₂) (c₁ / c₂)
      have hD_pow : algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2) = α₃ * β₃ ^ (q ^ 2) :=
        (stepOneD_pow_card_sq hdim hα₂ hβ₂ c₁ c₂ hc2).trans heq2
      have hN_pow : algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2) = α₃ * β₃ ^ (q ^ 3) :=
        (stepOneN_pow_card_sq hdim hα₂ hβ₂ c₁ c₂ hc2).trans heq3
      have hDq2_ne : D ^ (q ^ 2) ≠ 0 := fun h0 ↦ mul_ne_zero hα₃ (pow_ne_zero _ hβ₃)
        (by rw [← hD_pow, h0, mul_zero])
      have hNq2_ne : N ^ (q ^ 2) ≠ 0 := fun h0 ↦ mul_ne_zero hα₃ (pow_ne_zero _ hβ₃)
        (by rw [← hN_pow, h0, mul_zero])
      have hD_ne : D ≠ 0 := fun h0 ↦
        hDq2_ne (by rw [h0, zero_pow (pow_ne_zero 2 Fintype.card_pos.ne')])
      have hN_ne : N ≠ 0 := fun h0 ↦
        hNq2_ne (by rw [h0, zero_pow (pow_ne_zero 2 Fintype.card_pos.ne')])
      have hq1 : 1 ≤ q := Fintype.card_pos
      have hpow_pred : ∀ x : E, x ≠ 0 → x ^ (q - 1) = x ^ q / x := fun x hx ↦
        eq_div_of_mul_eq hx (by rw [← pow_succ, Nat.sub_add_cancel hq1])
      have hβ₃_pow : β₃ ^ (q - 1) = β₂ ^ (q - 1) * (N / D) := by
        rw [hpow_pred β₃ hβ₃, hpow_pred β₂ hβ₂]
        have hsq : ((β₃ ^ q / β₃)) ^ (q ^ 2) = ((β₂ ^ q / β₂) * (N / D)) ^ (q ^ 2) := by
          rw [div_pow, mul_pow, div_pow, div_pow, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring]
          have hc2E : algebraMap F E c₂ ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc2
          have hβ32 : β₃ ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hβ₃
          have hβ22 : β₂ ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hβ₂
          field_simp
          apply mul_left_cancel₀ (mul_ne_zero hα₃ (mul_ne_zero hc2E hα₂))
          calc
            (α₃ * (algebraMap F E c₂ * α₂)) * (β₃ ^ (q ^ 3) * β₂ ^ (q ^ 2) * D ^ (q ^ 2))
                = (α₃ * β₃ ^ (q ^ 3)) *
                    (algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2)) := by ring
            _ = (algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)) *
                    (α₃ * β₃ ^ (q ^ 2)) := by rw [hN_pow, hD_pow]
            _ = (α₃ * (algebraMap F E c₂ * α₂)) *
                    (β₃ ^ (q ^ 2) * (β₂ ^ q) ^ (q ^ 2) * N ^ (q ^ 2)) := by
                  rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring]; ring
        simp only [sq, pow_mul] at hsq
        exact pow_card_inj F (pow_card_inj F hsq)
      have hND_eq : numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ = numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ := by
        have hstep := fun {u v : E} (h : u = v) ↦ congrArg (· ^ q) h
        have hc1q : (algebraMap F E c₁) ^ q = algebraMap F E c₁ := algebraMap_pow_card c₁
        have hc2q : (algebraMap F E c₂) ^ q = algebraMap F E c₂ := algebraMap_pow_card c₂
        have hf1 : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := add_pow_card F
        have h4 : ∀ x : E, x ^ (q ^ 4) = x := pow_card_pow_four hdim
        have h3_0 : algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 2) +
            algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 2) = α₃ * β₃ ^ (q ^ 2) := heq2
        have h3_1 : algebraMap F E c₁ * α₁ ^ q * β₁ ^ (q ^ 3) +
            algebraMap F E c₂ * α₂ ^ q * β₂ ^ (q ^ 3) = α₃ ^ q * β₃ ^ (q ^ 3) := by
          have h := hstep h3_0
          simp only [hf1, mul_pow, hc1q, hc2q, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring] at h
          exact h
        have h3_2 : algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ +
            algebraMap F E c₂ * α₂ ^ (q ^ 2) * β₂ = α₃ ^ (q ^ 2) * β₃ := by
          have h := hstep h3_1
          simp only [hf1, mul_pow, hc1q, hc2q, ← pow_mul, ← sq,
            show q ^ 3 * q = q ^ 4 by ring, h4] at h
          exact h
        have h3_3 : algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ q +
            algebraMap F E c₂ * α₂ ^ (q ^ 3) * β₂ ^ q = α₃ ^ (q ^ 3) * β₃ ^ q := by
          have h := hstep h3_2
          simp only [hf1, mul_pow, hc1q, hc2q, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring] at h
          exact h
        have h4_0 : algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 3) +
            algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 3) = α₃ * β₃ ^ (q ^ 3) := heq3
        have h4_1 : algebraMap F E c₁ * α₁ ^ q * β₁ +
            algebraMap F E c₂ * α₂ ^ q * β₂ = α₃ ^ q * β₃ := by
          have h := hstep h4_0
          simp only [hf1, mul_pow, hc1q, hc2q, ← pow_mul,
            show q ^ 3 * q = q ^ 4 by ring, h4] at h
          exact h
        have h4_2 : algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ ^ q +
            algebraMap F E c₂ * α₂ ^ (q ^ 2) * β₂ ^ q = α₃ ^ (q ^ 2) * β₃ ^ q := by
          have h := hstep h4_1
          simp only [hf1, mul_pow, hc1q, hc2q, ← pow_mul, ← sq] at h
          exact h
        have h4_3 : algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ (q ^ 2) +
            algebraMap F E c₂ * α₂ ^ (q ^ 3) * β₂ ^ (q ^ 2) = α₃ ^ (q ^ 3) * β₃ ^ (q ^ 2) := by
          have h := hstep h4_2
          simp only [hf1, mul_pow, hc1q, hc2q, ← pow_mul, ← sq,
            show q ^ 2 * q = q ^ 3 by ring] at h
          exact h
        rw [numDenLHS_apply, numDenRHS_apply]
        dsimp only
        rw [h4_2, h4_3, h4_0, h4_1, h3_2, h3_3, h3_0, h3_1]
        ring
      have hstep_end :
          RankMetric.traceRankOneEnd F E α₃ β₃ = c₂ • stepOneTraceEnd F α₁ α₂ β₁ β₂ (c₁ / c₂) := by
        apply (RankMetric.frobCoeffEquiv F E).symm.injective
        ext i
        rw [RankMetric.frobCoeffEquiv_symm_traceRankOneEnd, map_smul, Pi.smul_apply,
          frobCoeffEquiv_symm_stepOneTraceEnd hdim, Algebra.smul_def]
        have hi_lt : i.val < 4 := hdim ▸ i.isLt
        have h0_eq : α₃ * β₃ =
            algebraMap F E c₂ * (α₂ * β₂ * D ^ (q ^ 2 + q + 1) / N ^ (q + 1)) := by
          have hq2_1 : q ^ 2 = 1 + (q - 1) * (q + 1) := by
            have h1 := Nat.sq_sub_sq q 1
            have hle : 1 ≤ q ^ 2 := one_le_pow₀ hq1
            rw [one_pow, mul_comm] at h1
            rw [← h1, Nat.add_sub_cancel' hle]
          have hβ3_q2 : β₃ ^ (q ^ 2) = β₃ * (β₃ ^ (q - 1)) ^ (q + 1) := by
            conv_lhs => rw [hq2_1, pow_add, pow_one, pow_mul]
          have hβ2_q2 : β₂ ^ (q ^ 2) = β₂ * (β₂ ^ (q - 1)) ^ (q + 1) := by
            conv_lhs => rw [hq2_1, pow_add, pow_one, pow_mul]
          rw [hβ3_q2, hβ2_q2, hβ₃_pow, mul_pow, div_pow] at hD_pow
          have hpow_ne : (β₂ ^ (q - 1)) ^ (q + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hβ₂)
          have hcancel : α₃ * β₃ * (N ^ (q + 1) / D ^ (q + 1)) =
              algebraMap F E c₂ * α₂ * β₂ * D ^ (q ^ 2) := by
            apply mul_right_cancel₀ hpow_ne
            linear_combination (norm := ring) -hD_pow
          field_simp at hcancel
          rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
          field_simp
          linear_combination hcancel
        have h1_eq : α₃ * β₃ ^ q =
            algebraMap F E c₂ * (α₂ * β₂ ^ q * D ^ (q ^ 2 + q) / N ^ q) := by
          have hβ3q : β₃ ^ q = β₃ * β₃ ^ (q - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_add, pow_one, mul_comm]
          have hβ2q : β₂ ^ q = β₂ * β₂ ^ (q - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_add, pow_one, mul_comm]
          rw [hβ3q, ← mul_assoc, h0_eq, hβ₃_pow, hβ2q,
            show q ^ 2 + q + 1 = (q ^ 2 + q) + 1 by ring, pow_add, pow_one, pow_succ]
          field_simp
          ring
        have h2_eq : α₃ * β₃ ^ (q ^ 2) =
            algebraMap F E c₂ * (α₂ * β₂ ^ (q ^ 2) * D ^ (q ^ 2)) := by
          linear_combination -hD_pow
        have h3_eq : α₃ * β₃ ^ (q ^ 3) =
            algebraMap F E c₂ * (α₂ * β₂ ^ (q ^ 3) * N ^ (q ^ 2)) := by
          linear_combination -hN_pow
        have hi0123 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
        rcases hi0123 with hi | hi | hi | hi
        · have hc : finCongr hdim i = 0 := Fin.ext hi
          rw [hi, hc, pow_zero, pow_one]; exact h0_eq
        · have hc : finCongr hdim i = 1 := Fin.ext hi
          rw [hi, hc, pow_one]; exact h1_eq
        · have hc : finCongr hdim i = 2 := Fin.ext hi
          rw [hi, hc]; exact h2_eq
        · have hc : finCongr hdim i = 3 := Fin.ext hi
          rw [hi, hc]; exact h3_eq
      exact ⟨hN_ne, hD_ne, hND_eq, hstep_end, hβ₃_pow⟩

/-- Step 2 linear-combination descent (`main.tex:351–389`): any vector `μ : Fin 10 → F` in the
right kernel of `frobSystemMatrix F (β₁ / β₂) (α₁ / α₂) lam` annihilates the corresponding
`F`-linear combination of `stepOneTraceEnd` at `lam j` (`j : Fin 8`) and the two generators
`traceRankOneEnd F E α₁ β₁`, `traceRankOneEnd F E α₂ β₂`. -/
theorem stepOne_linear_combination_vanish {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {α₁ α₂ β₁ β₂ : E}
    (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) {lam : Fin 8 → F} {μ : Fin 10 → F}
    (hker : frobSystemMatrix F (β₁ / β₂) (α₁ / α₂) lam *ᵥ (fun j ↦ algebraMap F E (μ j)) = 0) :
    (∑ j : Fin 8, μ (Fin.castLE (by decide) j) • stepOneTraceEnd F α₁ α₂ β₁ β₂ (lam j)) +
      μ 8 • RankMetric.traceRankOneEnd F E α₁ β₁ +
      μ 9 • RankMetric.traceRankOneEnd F E α₂ β₂ = 0 := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  apply (RankMetric.frobCoeffEquiv F E).symm.injective
  ext i
  rw [map_zero, Pi.zero_apply, map_add, map_add, map_sum]
  simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply,
    frobCoeffEquiv_symm_stepOneTraceEnd hdim, RankMetric.frobCoeffEquiv_symm_traceRankOneEnd]
  simp only [Algebra.smul_def]
  set q := Fintype.card F
  set Y := β₁ / β₂
  set Z := α₁ / α₂
  have hrow0 : (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j))) +
      algebraMap F E (μ 9) = 0 := by
    simpa [frobSystemMatrix_mulVec_zero] using congrFun hker 0
  have hrow1 : (∑ j : Fin 8,
      algebraMap F E (lam j) * algebraMap F E (μ (Fin.castLE (by decide) j))) +
      algebraMap F E (μ 8) = 0 := by
    simpa [frobSystemMatrix_mulVec_one] using congrFun hker 1
  have hrow2 : (∑ j : Fin 8,
      (stepOneD F Y Z (lam j) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam j) ^ (q + 1)) *
        algebraMap F E (μ (Fin.castLE (by decide) j))) +
      Y * Z * algebraMap F E (μ 8) + algebraMap F E (μ 9) = 0 := by
    simpa [frobSystemMatrix_mulVec_two] using congrFun hker 2
  have hrow6 : (∑ j : Fin 8,
      (stepOneD F Y Z (lam j) ^ (q ^ 2 + q) / stepOneN F Y Z (lam j) ^ q) *
        algebraMap F E (μ (Fin.castLE (by decide) j))) +
      Y ^ q * Z * algebraMap F E (μ 8) + algebraMap F E (μ 9) = 0 := by
    simpa [frobSystemMatrix_mulVec_six] using congrFun hker 6
  have hα₁_eq : α₁ = Z * α₂ := (div_mul_cancel₀ α₁ hα₂).symm
  have hβ₁_eq : β₁ = Y * β₂ := (div_mul_cancel₀ β₁ hβ₂).symm
  have hi_lt : i.val < 4 := hdim ▸ i.isLt
  have hi0123 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi0123 with hi | hi | hi | hi
  · have hc : finCongr hdim i = 0 := Fin.ext hi
    rw [hi, hc, pow_zero]
    simp only [pow_one, Matrix.cons_val_zero]
    calc
      (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j)) *
          (α₂ * β₂ * stepOneD F Y Z (lam j) ^ (q ^ 2 + q + 1) /
            stepOneN F Y Z (lam j) ^ (q + 1))) +
          algebraMap F E (μ 8) * (α₁ * β₁) + algebraMap F E (μ 9) * (α₂ * β₂)
          = (α₂ * β₂) * ((∑ j : Fin 8,
              (stepOneD F Y Z (lam j) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam j) ^ (q + 1)) *
                algebraMap F E (μ (Fin.castLE (by decide) j))) +
              Y * Z * algebraMap F E (μ 8) + algebraMap F E (μ 9)) := by
            rw [hα₁_eq, hβ₁_eq]
            simp only [mul_add, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)) (by ring)
      _ = 0 := by rw [hrow2, mul_zero]
  · have hc : finCongr hdim i = 1 := Fin.ext hi
    rw [hi, hc, pow_one]
    calc
      (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j)) *
          (α₂ * β₂ ^ q * stepOneD F Y Z (lam j) ^ (q ^ 2 + q) / stepOneN F Y Z (lam j) ^ q)) +
          algebraMap F E (μ 8) * (α₁ * β₁ ^ q) + algebraMap F E (μ 9) * (α₂ * β₂ ^ q)
          = (α₂ * β₂ ^ q) * ((∑ j : Fin 8,
              (stepOneD F Y Z (lam j) ^ (q ^ 2 + q) / stepOneN F Y Z (lam j) ^ q) *
                algebraMap F E (μ (Fin.castLE (by decide) j))) +
              Y ^ q * Z * algebraMap F E (μ 8) + algebraMap F E (μ 9)) := by
            rw [hα₁_eq, hβ₁_eq, mul_pow]
            simp only [mul_add, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)) (by ring)
      _ = 0 := by rw [hrow6, mul_zero]
  · have hc : finCongr hdim i = 2 := Fin.ext hi
    rw [hi, hc]
    have hD2 : ∀ j : Fin 8,
        stepOneD F Y Z (lam j) ^ (q ^ 2) =
          algebraMap F E (lam j) * Z * Y ^ (q ^ 2) + 1 := fun j ↦ by
      rw [stepOneD_apply, ← frobPow_apply (F := F) 2, map_add, map_one, map_mul, map_mul,
        frobPow_apply, frobPow_apply, frobPow_apply, algebraMap_pow_card_pow _ 2,
        ← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring, pow_card_pow_four hdim]
    calc
      (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j)) *
          (α₂ * β₂ ^ (q ^ 2) * stepOneD F Y Z (lam j) ^ (q ^ 2))) +
          algebraMap F E (μ 8) * (α₁ * β₁ ^ (q ^ 2)) +
          algebraMap F E (μ 9) * (α₂ * β₂ ^ (q ^ 2))
          = (α₂ * β₂ ^ (q ^ 2)) *
              (((∑ j : Fin 8, algebraMap F E (lam j) *
                  algebraMap F E (μ (Fin.castLE (by decide) j))) +
                  algebraMap F E (μ 8)) * (Z * Y ^ (q ^ 2)) +
                ((∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j))) +
                  algebraMap F E (μ 9))) := by
            have hsum_eq :
                (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j)) *
                  (α₂ * β₂ ^ (q ^ 2) * stepOneD F Y Z (lam j) ^ (q ^ 2))) =
                (α₂ * β₂ ^ (q ^ 2)) *
                  ((∑ j : Fin 8, algebraMap F E (lam j) *
                      algebraMap F E (μ (Fin.castLE (by decide) j))) * (Z * Y ^ (q ^ 2)) +
                    ∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j))) := by
              simp_rw [hD2]
              rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_eq, hα₁_eq, hβ₁_eq, mul_pow]
            ring
      _ = 0 := by rw [hrow1, hrow0, zero_mul, add_zero, mul_zero]
  · have hc : finCongr hdim i = 3 := Fin.ext hi
    rw [hi, hc]
    have hN2 : ∀ j : Fin 8,
        stepOneN F Y Z (lam j) ^ (q ^ 2) =
          algebraMap F E (lam j) * Z * Y ^ (q ^ 3) + 1 := fun j ↦ by
      rw [stepOneN_apply, ← frobPow_apply (F := F) 2, map_add, map_one, map_mul, map_mul,
        frobPow_apply, frobPow_apply, frobPow_apply, algebraMap_pow_card_pow _ 2,
        ← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring, pow_card_pow_four hdim,
        ← pow_mul, show q * q ^ 2 = q ^ 3 by ring]
    calc
      (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j)) *
          (α₂ * β₂ ^ (q ^ 3) * stepOneN F Y Z (lam j) ^ (q ^ 2))) +
          algebraMap F E (μ 8) * (α₁ * β₁ ^ (q ^ 3)) +
          algebraMap F E (μ 9) * (α₂ * β₂ ^ (q ^ 3))
          = (α₂ * β₂ ^ (q ^ 3)) *
              (((∑ j : Fin 8, algebraMap F E (lam j) *
                  algebraMap F E (μ (Fin.castLE (by decide) j))) +
                  algebraMap F E (μ 8)) * (Z * Y ^ (q ^ 3)) +
                ((∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j))) +
                  algebraMap F E (μ 9))) := by
            have hsum_eq :
                (∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j)) *
                  (α₂ * β₂ ^ (q ^ 3) * stepOneN F Y Z (lam j) ^ (q ^ 2))) =
                (α₂ * β₂ ^ (q ^ 3)) *
                  ((∑ j : Fin 8, algebraMap F E (lam j) *
                      algebraMap F E (μ (Fin.castLE (by decide) j))) * (Z * Y ^ (q ^ 3)) +
                    ∑ j : Fin 8, algebraMap F E (μ (Fin.castLE (by decide) j))) := by
              simp_rw [hN2]
              rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_eq, hα₁_eq, hβ₁_eq, mul_pow]
            ring
      _ = 0 := by rw [hrow1, hrow0, zero_mul, add_zero, mul_zero]

end StepOne

/-! ### 3. Step 2 and Theorem 4.1 -/

section MainLowerBound

private lemma linearIndependent_of_kruskal {F E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Module.Basis ι F E)
    (hkruskal : 10 ≤ RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b 1 2))
    {α β : Fin 10 → E} (hne : ∀ r, α r ≠ 0 ∧ β r ≠ 0)
    (hsub : RankMetric.genGabidulinEndSubmodule F E 1 2 ≤
      Submodule.span F (Set.range fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r))) :
    LinearIndependent F (fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r)) := by
  classical
  let T : Fin 10 → (E →ₗ[F] E) := fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r)
  by_contra hnot
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨c, hcsum, r₀, hcr₀⟩
  let idx : Fin 9 → Fin 10 := r₀.succAbove
  have hT_r0 : T r₀ = ∑ i : Fin 9, (-(c r₀)⁻¹ * c (idx i)) • T (idx i) := by
    have hsplit : ∑ r : Fin 10, c r • T r =
        c r₀ • T r₀ + ∑ i : Fin 9, c (idx i) • T (idx i) :=
      Fin.sum_univ_succAbove (fun r ↦ c r • T r) r₀
    rw [hsplit] at hcsum
    have hneg : T r₀ = -(c r₀)⁻¹ • ∑ i : Fin 9, c (idx i) • T (idx i) := by
      have := congrArg ((c r₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcsum)
      simpa [smul_smul, inv_mul_cancel₀ hcr₀] using this
    rw [hneg, neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    simp_rw [← neg_smul, smul_smul]
  change RankMetric.genGabidulinEndSubmodule F E 1 2 ≤ Submodule.span F (Set.range T) at hsub
  have hsub9 : RankMetric.genGabidulinEndSubmodule F E 1 2 ≤
      Submodule.span F (Set.range fun i : Fin 9 ↦ T (idx i)) := by
    refine hsub.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨r, rfl⟩
    by_cases hrr0 : r = r₀
    · rw [hrr0, hT_r0]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hrr0
      exact Submodule.subset_span ⟨i, by simp [idx, hi]⟩
  have hle9 : RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b 1 2) ≤ 9 :=
    (codeTensorRank_gabidulin_le_iff_exists_traceRankOneEnd_span b).mpr
      ⟨α ∘ idx, β ∘ idx, fun i ↦ hne (idx i), hsub9⟩
  omega

private lemma exists_pair_complement_span {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] {G : Submodule F V} {T : Fin 10 → V}
    (hli : LinearIndependent F T) (hG_le : G ≤ Submodule.span F (Set.range T))
    (hG_dim : Module.finrank F G = 8) :
    ∃ i₈ i₉ : Fin 10, i₈ ≠ i₉ ∧
      ∀ r : Fin 10, T r ∈ G ⊔ Submodule.span F {T i₈, T i₉} := by
  let U := Submodule.span F (Set.range T)
  have hfinU : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range T)
  have hdimU : Module.finrank F U = 10 := by
    simpa [U] using finrank_span_eq_card hli
  let G' : Submodule F U := G.comap U.subtype
  have hG'_map : G'.map U.subtype = G := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hG_le]
  have hG'_dim : Module.finrank F G' = 8 := by
    have h := LinearMap.finrank_range_of_inj (f := U.subtype.comp G'.subtype)
      (U.injective_subtype.comp G'.injective_subtype)
    have hrng : LinearMap.range (U.subtype.comp G'.subtype) = G := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hG'_map]
    exact h.symm.trans (by rw [hrng, hG_dim])
  have hQ_dim : Module.finrank F (U ⧸ G') = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank G'
    omega
  let qT : Fin 10 → (U ⧸ G') := fun r ↦ G'.mkQ ⟨T r, Submodule.subset_span ⟨r, rfl⟩⟩
  have hspan_qT : Submodule.span F (Set.range qT) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨⟨x, hx⟩, rfl⟩ := G'.mkQ_surjective q
    have hx' : x ∈ Submodule.span F (Set.range T) := hx
    rcases (Submodule.mem_span_range_iff_exists_fun F).mp hx' with ⟨c, hcx⟩
    have hux : (⟨x, hx⟩ : U) =
        ∑ r : Fin 10, c r • ⟨T r, Submodule.subset_span ⟨r, rfl⟩⟩ :=
      Subtype.ext (by simp [hcx])
    rw [hux, map_sum]
    exact Submodule.sum_mem _ fun r _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hi8 : ∃ i₈ : Fin 10, qT i₈ ≠ 0 := by
    by_contra! hall
    have hbot : Submodule.span F (Set.range qT) = ⊥ :=
      Submodule.span_eq_bot.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ hall r
    have hdim_bot := congrArg (fun S : Submodule F (U ⧸ G') ↦ Module.finrank F S)
      (hspan_qT.symm.trans hbot)
    rw [finrank_top, finrank_bot, hQ_dim] at hdim_bot
    omega
  rcases hi8 with ⟨i₈, hi8⟩
  have hi9 : ∃ i₉ : Fin 10, qT i₉ ∉ F ∙ qT i₈ := by
    by_contra! hall
    have hle : (⊤ : Submodule F (U ⧸ G')) ≤ F ∙ qT i₈ := by
      rw [← hspan_qT, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact hall r
    have hdim_le := Submodule.finrank_mono hle
    rw [finrank_top, hQ_dim, finrank_span_singleton hi8] at hdim_le
    omega
  rcases hi9 with ⟨i₉, hi9⟩
  have hne : i₈ ≠ i₉ := fun h ↦ hi9 (h ▸ Submodule.mem_span_singleton_self _)
  have hli2 : LinearIndependent F ![qT i₈, qT i₉] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have ha' : a 0 • qT i₈ + a 1 • qT i₉ = 0 := by
      simpa [Fin.sum_univ_two] using ha
    have ha1 : a 1 = 0 := by
      by_contra h1
      have hmem : qT i₉ ∈ F ∙ qT i₈ := Submodule.mem_span_singleton.mpr
        ⟨-(a 1)⁻¹ * a 0, by
          have := congrArg ((a 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right ha')
          simpa [smul_smul, inv_mul_cancel₀ h1, neg_mul] using this.symm⟩
      exact hi9 hmem
    have ha0 : a 0 = 0 := by
      rw [ha1, zero_smul, add_zero] at ha'
      exact (smul_eq_zero.mp ha').resolve_right hi8
    fin_cases j <;> assumption
  have hspan2 : Submodule.span F {qT i₈, qT i₉} = ⊤ := by
    have hset : ({qT i₈, qT i₉} : Set (U ⧸ G')) = Set.range ![qT i₈, qT i₉] := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    apply Submodule.eq_top_of_finrank_eq
    rw [hset, finrank_span_eq_card hli2, Fintype.card_fin, hQ_dim]
  refine ⟨i₈, i₉, hne, fun r ↦ ?_⟩
  have hmem : qT r ∈ Submodule.span F {qT i₈, qT i₉} := hspan2 ▸ Submodule.mem_top
  rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
  have hdiff : G'.mkQ (⟨T r, Submodule.subset_span ⟨r, rfl⟩⟩ -
      (a • ⟨T i₈, Submodule.subset_span ⟨i₈, rfl⟩⟩ +
        b • ⟨T i₉, Submodule.subset_span ⟨i₉, rfl⟩⟩)) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul]; exact sub_eq_zero.mpr hab.symm
  have hmemG' := (Submodule.Quotient.mk_eq_zero G').mp hdiff
  have hmemG : T r - (a • T i₈ + b • T i₉) ∈ G := hmemG'
  have hadd : T r = (T r - (a • T i₈ + b • T i₉)) + (a • T i₈ + b • T i₉) := by abel
  rw [hadd]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hmemG)
    (Submodule.mem_sup_right (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))))

private lemma not_both_mem_frob1_of_li_pair {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] {α₁ α₂ β₁ β₂ : E}
    (hli : LinearIndependent F
      ![RankMetric.traceRankOneEnd F E α₁ β₁, RankMetric.traceRankOneEnd F E α₂ β₂]) :
    ¬ (β₁ / β₂ ∈ IntermediateField.frobeniusPow F E 1 ∧
      α₁ / α₂ ∈ IntermediateField.frobeniusPow F E 1) := by
  rintro ⟨hβ, hα⟩
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hβ hα
  rcases hβ with ⟨r, hr⟩
  rcases hα with ⟨s, hs⟩
  have hα₂ : α₂ ≠ 0 := by
    intro h0
    have hz := hli.ne_zero 1
    simp [h0] at hz
  have hβ₂ : β₂ ≠ 0 := by
    intro h0
    have hz := hli.ne_zero 1
    simp [h0] at hz
  have hβ₁ : β₁ = r • β₂ := by rw [Algebra.smul_def, hr, div_mul_cancel₀ _ hβ₂]
  have hα₁ : α₁ = s • α₂ := by rw [Algebra.smul_def, hs, div_mul_cancel₀ _ hα₂]
  have hcomb : (1 : F) • ![RankMetric.traceRankOneEnd F E α₁ β₁,
      RankMetric.traceRankOneEnd F E α₂ β₂] 0 +
      (-(r * s)) • ![RankMetric.traceRankOneEnd F E α₁ β₁,
        RankMetric.traceRankOneEnd F E α₂ β₂] 1 = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hα₁, hβ₁,
      RankMetric.traceRankOneEnd_smul_left, RankMetric.traceRankOneEnd_smul_right,
      smul_smul, neg_smul]
    rw [one_mul, add_neg_cancel]
  have h0 := Fintype.linearIndependent_iff.mp hli
    (![1, -(r * s)]) (by simpa [Fin.sum_univ_two] using hcomb) 0
  simp at h0

private lemma codeTensorRank_gabidulin_four_one_two_ge_eleven {F E ι : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F E) :
    11 ≤ RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b 1 2) := by
  classical
  have _ : Nonempty ι :=
    Fintype.card_pos_iff.mp (by rw [← Module.finrank_eq_card_basis b, hdim]; omega)
  have hkruskal : 10 ≤ RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b 1 2) := by
    have h := RankMetric.kruskal_codeTensorRank_genGabidulinCode b (s := 1) (k := 2)
      (by decide) (by omega) (by rw [hdim]; decide)
    omega
  by_contra! hlt
  have hle10 : RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b 1 2) ≤ 10 := by omega
  obtain ⟨α, β, hne, hsub⟩ :=
    (codeTensorRank_gabidulin_le_iff_exists_traceRankOneEnd_span b).mp hle10
  let T : Fin 10 → (E →ₗ[F] E) := fun r ↦ RankMetric.traceRankOneEnd F E (α r) (β r)
  have hli : LinearIndependent F T := linearIndependent_of_kruskal b hkruskal hne hsub
  have hG_dim : Module.finrank F (RankMetric.genGabidulinEndSubmodule F E 1 2) = 8 := by
    have h := RankMetric.finrank_genGabidulinEndSubmodule (F := F) (E := E) (s := 1) (k := 2)
      (by omega) (by rw [hdim]; decide)
    omega
  obtain ⟨i₈, i₉, hne89, hmem_all⟩ := exists_pair_complement_span hli hsub hG_dim
  let α₁ := α i₈; let α₂ := α i₉; let β₁ := β i₈; let β₂ := β i₉
  have hα₁ : α₁ ≠ 0 := (hne i₈).1; have hβ₁ : β₁ ≠ 0 := (hne i₈).2
  have hα₂ : α₂ ≠ 0 := (hne i₉).1; have hβ₂ : β₂ ≠ 0 := (hne i₉).2
  have hli_pair : LinearIndependent F ![T i₈, T i₉] := by
    have hinj : Function.Injective ![i₈, i₉] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hne89 | exact absurd hab.symm hne89
    convert hli.comp ![i₈, i₉] hinj
    ext x; fin_cases x <;> rfl
  have hnotboth : ¬ (β₁ / β₂ ∈ IntermediateField.frobeniusPow F E 1 ∧
      α₁ / α₂ ∈ IntermediateField.frobeniusPow F E 1) :=
    not_both_mem_frob1_of_li_pair hli_pair
  let s : Finset (Fin 10) := (Finset.univ.erase i₈).erase i₉
  have hs_card : s.card = 8 := by
    have hi8 : i₈ ∈ (Finset.univ : Finset (Fin 10)) := Finset.mem_univ i₈
    have hi9 : i₉ ∈ Finset.univ.erase i₈ := Finset.mem_erase.mpr ⟨hne89.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hi9, Finset.card_erase_of_mem hi8, Finset.card_fin]
  let e₈ : Fin 8 ≃ s := (Finset.equivFinOfCardEq hs_card).symm
  let idx : Fin 8 → Fin 10 := fun j ↦ (e₈ j).1
  have hidx_inj : Function.Injective idx := fun j₁ j₂ hij ↦
    e₈.injective (Subtype.ext hij)
  have hidx_ne8 : ∀ j : Fin 8, idx j ≠ i₈ := fun j ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (e₈ j).2).2).1
  have hidx_ne9 : ∀ j : Fin 8, idx j ≠ i₉ := fun j ↦
    (Finset.mem_erase.mp (e₈ j).2).1
  have hnot_span : ∀ j : Fin 8,
      T (idx j) ∉ Submodule.span F {T i₈, T i₉} := by
    intro j hm
    rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
    let c : Fin 10 → F := fun r ↦
      if r = idx j then 1 else if r = i₈ then -a else if r = i₉ then -b else 0
    have hcsum : ∑ r : Fin 10, c r • T r = 0 := by
      have hne1 := hidx_ne8 j
      have hne2 := hidx_ne9 j
      have hc1 : c (idx j) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hc2 : c i₈ = -a := by simp [c, hne1.symm]
      have hc3 : c i₉ = -b := by simp [c, hne2.symm, hne89.symm]
      have hzero : ∀ r : Fin 10, r ≠ idx j → r ≠ i₈ → r ≠ i₉ → c r = 0 := by
        intro r h1 h2 h3; simp [c, h1, h2, h3]
      have hfin : ∑ r : Fin 10, c r • T r =
          c (idx j) • T (idx j) + c i₈ • T i₈ + c i₉ • T i₉ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (idx j))]
        have hi8_mem : i₈ ∈ Finset.univ.erase (idx j) :=
          Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi8_mem]
        have hi9_mem : i₉ ∈ (Finset.univ.erase (idx j)).erase i₈ :=
          Finset.mem_erase.mpr ⟨hne89.symm, Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hi9_mem]
        have hsum0 : ∑ r ∈ ((Finset.univ.erase (idx j)).erase i₈).erase i₉, c r • T r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have h3 := (Finset.mem_erase.mp hr).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          rw [hzero r h1 h2 h3, zero_smul]
        rw [hsum0, add_zero]; abel
      rw [hfin, hc1, hc2, hc3, one_smul, neg_smul, neg_smul, ← hab]
      abel
    have h1 := Fintype.linearIndependent_iff.mp hli c hcsum (idx j)
    simp [c] at h1
  have hstep : ∀ j : Fin 8, ∃ c₁ c₂ : F, c₁ * c₂ ≠ 0 ∧
      numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ = numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ ∧
      T (idx j) = c₂ • stepOneTraceEnd F α₁ α₂ β₁ β₂ (c₁ / c₂) := by
    intro j
    rcases stepOne_mem_classification hdim hα₁ hα₂ hβ₁ hβ₂ (hne (idx j)).1 (hne (idx j)).2
        (hmem_all (idx j)) with hsp | ⟨c₁, c₂, hmul, _, _, hnd, hT, _⟩
    · exact absurd hsp (hnot_span j)
    · exact ⟨c₁, c₂, hmul, hnd, hT⟩
  choose c₁ c₂ hc_mul hnd hT_eq using hstep
  have hc1_ne : ∀ j : Fin 8, c₁ j ≠ 0 := fun j ↦ left_ne_zero_of_mul (hc_mul j)
  have hc2_ne : ∀ j : Fin 8, c₂ j ≠ 0 := fun j ↦ right_ne_zero_of_mul (hc_mul j)
  let lam : Fin 8 → F := fun j ↦ c₁ j / c₂ j
  have hlam_ne : ∀ j : Fin 8, lam j ≠ 0 := fun j ↦ div_ne_zero (hc1_ne j) (hc2_ne j)
  have hlam_inj : Function.Injective lam := by
    intro j₁ j₂ hlam
    by_contra hjne
    have heq_end : (c₂ j₁)⁻¹ • T (idx j₁) = (c₂ j₂)⁻¹ • T (idx j₂) := by
      rw [hT_eq j₁, hT_eq j₂, smul_smul, smul_smul, inv_mul_cancel₀ (hc2_ne j₁),
        inv_mul_cancel₀ (hc2_ne j₂), one_smul, one_smul]
      exact congrArg (stepOneTraceEnd F α₁ α₂ β₁ β₂) hlam
    let c : Fin 10 → F := fun r ↦
      if r = idx j₁ then (c₂ j₁)⁻¹ else if r = idx j₂ then -(c₂ j₂)⁻¹ else 0
    have hidx_ne : idx j₁ ≠ idx j₂ := fun h ↦ hjne (hidx_inj h)
    have hcsum : ∑ r : Fin 10, c r • T r = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (idx j₁))]
      have hj2_mem : idx j₂ ∈ Finset.univ.erase (idx j₁) :=
        Finset.mem_erase.mpr ⟨hidx_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hj2_mem]
      have hsum0 : ∑ r ∈ (Finset.univ.erase (idx j₁)).erase (idx j₂), c r • T r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have h2 := (Finset.mem_erase.mp hr).1
          have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [c, h1, h2]
      rw [hsum0, add_zero]
      simp [c, hidx_ne.symm, neg_smul, heq_end]
    have h0 := Fintype.linearIndependent_iff.mp hli c hcsum (idx j₁)
    simp [c, inv_ne_zero (hc2_ne j₁)] at h0
  have hsol : IsSistemoneSolution F (β₁ / β₂) (α₁ / α₂) := by
    by_contra hnot_sol
    let S := Finset.univ.filter (fun l : F ↦
      l ≠ 0 ∧ numDenLHS F α₁ α₂ β₁ β₂ l 1 = numDenRHS F α₁ α₂ β₁ β₂ l 1)
    have hcard_le : S.card ≤ 2 := card_numDen_ratio_solutions_le_two F hα₂ hβ₂ hnot_sol
    have himg : Finset.image lam Finset.univ ⊆ S := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_ne j, ?_⟩
      have hL := numDenLHS_mul F α₁ α₂ β₁ β₂ (c₂ j) (lam j) 1
      have hR := numDenRHS_mul F α₁ α₂ β₁ β₂ (c₂ j) (lam j) 1
      rw [mul_div_cancel₀ _ (hc2_ne j), mul_one] at hL hR
      exact mul_left_cancel₀ (pow_ne_zero 4 ((map_ne_zero (algebraMap F E)).mpr (hc2_ne j)))
        (by rw [← hL, ← hR, hnd j])
    have hcard8 : 8 ≤ S.card := by
      have hle := Finset.card_le_card himg
      rwa [Finset.card_image_of_injective _ hlam_inj, Finset.card_fin] at hle
    omega
  have hbranch := (thm_o_sistemone hdim (β₁ / β₂) (α₁ / α₂)).mp hsol
  rw [sistemoneC1_iff, sistemoneC2_iff, sistemoneC3_iff] at hbranch
  have hrank_lt : (frobSystemMatrix F (β₁ / β₂) (α₁ / α₂) lam).rank < 10 :=
    thm_ranghi_rank_lt_ten hdim hlam_inj hlam_ne hnotboth hbranch
  obtain ⟨μ, hμ_ne, hμ_ker⟩ := exists_rat_ker_of_frobSystemMatrix_rank_lt hdim hrank_lt
  have hvanish := stepOne_linear_combination_vanish hdim hα₂ hβ₂ hμ_ker
  have hstep_sub : ∀ j : Fin 8,
      stepOneTraceEnd F α₁ α₂ β₁ β₂ (lam j) = (c₂ j)⁻¹ • T (idx j) := fun j ↦ by
    rw [hT_eq j, smul_smul, inv_mul_cancel₀ (hc2_ne j), one_smul]
  simp_rw [hstep_sub, smul_smul] at hvanish
  let ν : Fin 10 → F := fun r ↦
    if r = i₈ then μ 8 else if r = i₉ then μ 9 else
      ∑ j : Fin 8, if idx j = r then μ (Fin.castLE (by decide) j) * (c₂ j)⁻¹ else 0
  have hν_sum : ∑ r : Fin 10, ν r • T r = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₈)]
    have hi9_mem : i₉ ∈ Finset.univ.erase i₈ :=
      Finset.mem_erase.mpr ⟨hne89.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi9_mem]
    have hν8 : ν i₈ = μ 8 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hν9 : ν i₉ = μ 9 := by simp [ν, hne89.symm]
    have hs_sum : ∑ r ∈ s, ν r • T r =
        ∑ j : Fin 8, (μ (Fin.castLE (by decide) j) * (c₂ j)⁻¹) • T (idx j) := by
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e₈ (fun x : s ↦ ν x.1 • T x.1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ν (idx j) • T (idx j) = _
      have hνj : ν (idx j) = μ (Fin.castLE (by decide) j) * (c₂ j)⁻¹ := by
        simp only [ν, hidx_ne8 j, ↓reduceIte, hidx_ne9 j]
        rw [Finset.sum_eq_single j (fun j' _ hne' ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (hidx_inj h) hne') (fun h ↦ absurd (Finset.mem_univ j) h),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hνj]
    change ν i₈ • T i₈ + (ν i₉ • T i₉ + ∑ r ∈ s, ν r • T r) = 0
    rw [hν8, hν9, hs_sum]
    linear_combination (norm := abel) hvanish
  have hν0 : ∀ r : Fin 10, ν r = 0 := Fintype.linearIndependent_iff.mp hli ν hν_sum
  have hμ_zero : μ = 0 := by
    ext r
    by_cases hr : r.val < 8
    · let j : Fin 8 := ⟨r.val, hr⟩
      have hj_eq : r = Fin.castLE (by decide) j := Fin.ext rfl
      have hνj := hν0 (idx j)
      simp only [ν, hidx_ne8 j, ↓reduceIte, hidx_ne9 j] at hνj
      rw [Finset.sum_eq_single j (fun j' _ hne' ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (hidx_inj h) hne') (fun h ↦ absurd (Finset.mem_univ j) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hνj
      rw [hj_eq]
      exact (mul_eq_zero.mp hνj).resolve_right (inv_ne_zero (hc2_ne j))
    · have hr89 : r = 8 ∨ r = 9 := by omega
      rcases hr89 with rfl | rfl
      · simpa [ν] using hν0 i₈
      · simpa [ν, hne89.symm] using hν0 i₉
  exact hμ_ne hμ_zero

/-- **Theorem 4.1 (, `main.tex:232–234`)**: for every finite base field `F`,
degree-four extension `E / F`, `F`-basis `b` of `E`, and `s : ℕ` coprime to `4`, the
generalized Gabidulin code `RankMetric.genGabidulinCode F E b s 2` has tensor rank at least `11`. -/
theorem codeTensorRank_gabidulin_four_two_ge_eleven {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    11 ≤ RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s 2) := by
  have hmod : s % 4 = 1 ∨ s % 4 = 3 := by
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    have hnot0 : s % 4 ≠ 0 := fun h0 ↦ by
      have hdvd : 4 ∣ Nat.gcd s 4 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      rw [hs.gcd_eq_one] at hdvd; omega
    have hnot2 : s % 4 ≠ 2 := fun h2 ↦ by
      have h2s : 2 ∣ s := by omega
      have hdvd : 2 ∣ Nat.gcd s 4 := Nat.dvd_gcd h2s (by decide)
      rw [hs.gcd_eq_one] at hdvd; omega
    omega
  rcases hmod with h1 | h3
  · rw [← RankMetric.genGabidulinCode_mod_eq s 2, hdim, h1]
    exact codeTensorRank_gabidulin_four_one_two_ge_eleven hdim b
  · rw [RankMetric.codeTensorRank_genGabidulinCode_sub b s 2, hdim, h3]
    exact codeTensorRank_gabidulin_four_one_two_ge_eleven hdim b

/-- **Theorem 4.1 (, `main.tex:232–234`)**: for every finite base field `F`,
degree-four extension `E / F`, `F`-basis `b` of `E`, and `s : ℕ` coprime to `4`, the
generalized Gabidulin code `RankMetric.genGabidulinCode F E b s 2` is not minimum tensor rank
(`RankMetric.IsMTR`). -/
theorem not_isMTR_gabidulin_four_two {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    ¬ RankMetric.IsMTR (RankMetric.genGabidulinCode F E b s 2) := by
  intro hmtr
  have heq := (RankMetric.isMTR_iff.mp hmtr).2
  have hfin : Module.finrank F (RankMetric.genGabidulinCode F E b s 2) = 8 := by
    rw [RankMetric.finrank_genGabidulinCode (hdim ▸ (by decide : 2 ≤ 4)) (hdim ▸ hs), hdim]
  have hd : RankMetric.minRankDist
      (RankMetric.genGabidulinCode F E b s 2 : Set (Matrix ι ι F)) = 3 := by
    rw [RankMetric.minRankDist_genGabidulinCode b (by decide : 1 ≤ 2)
      (hdim ▸ (by decide : 2 ≤ 4)) (hdim ▸ hs), hdim]
  have hge := codeTensorRank_gabidulin_four_two_ge_eleven hdim b hs
  omega

end MainLowerBound

end Papers.arxiv_2201_08242
