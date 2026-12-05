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

public import Papers.arxiv_2201_08242.LargeFieldRankCore
public import Papers.arxiv_2201_08242.LowerBound

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Exact Tensor Rank `11` for $q \ge 5$ (Section 4.2, Theorem 4.2)

This module formalizes Section 4.2 of `arXiv:2201.08242`, proving Theorem 4.2: for every finite
base field $F$ of cardinality $q \ge 5$, every degree-four
extension $E / F$, every $F$-basis `b` of $E$, and every $s$ coprime to $4$, the generalized
Gabidulin code $\mathcal{G}_{s,2}(b)$ has exact tensor rank `11`, under standard Lean axioms.

The proof constructs an explicit `11`-element linearly independent family of rank-one trace
endomorphisms spanning $\mathcal{G}_{1,2}$ inside the `11`-dimensional space
$\mathcal{G}_{1,2} \sqcup \langle F_0, F_1, F_2 \rangle_F$, verifies linear independence via
`eq_zero_of_sistquasi`, concludes `codeTensorRank ≤ 11`, and combines this with the lower bound
`11 ≤ codeTensorRank` from `LowerBound.lean`.

## Main declarations

* `Papers.arxiv_2201_08242.exists_eleven_rankOne_span_gabidulin_four_one_two`: existence of `11`
  $F$-linearly independent nonzero rank-one trace endomorphisms whose $F$-span contains
  `RankMetric.genGabidulinEndSubmodule F E 1 2` when `5 ≤ Fintype.card F` and
  `Module.finrank F E = 4`.
* `Papers.arxiv_2201_08242.codeTensorRank_gabidulin_four_two_eq_eleven`: Theorem 4.2, proving
  `RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s 2) = 11`
  whenever `Module.finrank F E = 4`, `5 ≤ Fintype.card F`, and `Nat.Coprime s 4`.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  * Section 4.2 (, `main.tex:403–476`):
    `exists_eleven_rankOne_span_gabidulin_four_one_two`
  * Theorem 4.2 (, `main.tex:399–401`):
    `codeTensorRank_gabidulin_four_two_eq_eleven`

## Formalization Notes

* Section 4.2 (`main.tex:413–414`): the displayed equations for $\alpha_i$ and $\alpha_i^{\prime}$
  omit the factors $1/\beta_i$ and $1/\beta_i^{\prime}$ respectively, whereas `(eq:condbeta3q-12)`
  (`main.tex:335`) and `(eq:sistquasi)` (`main.tex:429`) require
  $\alpha_i \beta_i = c_i \alpha_0 \beta_0 D(\lambda_i)^{q^2+q+1} / N(\lambda_i)^{q+1}$ (and
  analogously for $\alpha_i^{\prime}\beta_i^{\prime}$). Here we define
  $\alpha_i = D(\lambda_i)^{q^2+q+1} / (N(\lambda_i)^{q+1}\beta_i)$
  (with $\alpha_0=\beta_0=c_i=1$) so that the rank-one trace endomorphisms match
  `stepOneTraceEnd` and `(eq:sistquasi)`.
-/

public section

namespace Papers.arxiv_2201_08242

/-! ### 1. Frobenius Helpers and Realization of Step 1 Endomorphisms -/

section Realization

private lemma frob_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma frobPow_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgHom F E) ^ m) x = x ^ (Fintype.card F ^ m) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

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

private lemma mem_frobeniusPow_two_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 2 ↔ x ^ (Fintype.card F ^ 2) = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]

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

private lemma pow_card_injective (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] :
    Function.Injective (fun x : E ↦ x ^ Fintype.card F) := by
  intro a b hab
  apply (FiniteField.frobeniusAlgHom F E).injective
  change FiniteField.frobeniusAlgHom F E a = FiniteField.frobeniusAlgHom F E b
  rwa [frob_apply, frob_apply]

private lemma frob_not_mem_frobeniusPow_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {Z : E} (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2) :
    Z ^ Fintype.card F ∉ IntermediateField.frobeniusPow F E 2 := by
  intro hmem
  rw [mem_frobeniusPow_two_iff] at hmem hZ2
  apply hZ2
  apply pow_card_injective F
  simpa [← pow_mul, mul_comm] using hmem

private lemma frob_pow_norm_sq_add_one {F E : Type*} [Fintype F] [Monoid E] {Z : E}
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1) :
    (Z ^ Fintype.card F) ^ (Fintype.card F ^ 2 + 1) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hZnorm, one_pow]

private lemma stepOneTraceEnd_unit_eq_frobCoeffEval {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) (l : F) :
    stepOneTraceEnd F Z 1 Y 1 l =
      RankMetric.frobCoeffEval F E fun i ↦
        let q := Fintype.card F
        let D := stepOneD F Y Z l
        let N := stepOneN F Y Z l
        ![D ^ (q ^ 2 + q + 1) / N ^ (q + 1),
          D ^ (q ^ 2 + q) / N ^ q,
          D ^ (q ^ 2),
          N ^ (q ^ 2)] (finCongr hdim i) := by
  ext x
  rw [stepOneTraceEnd_apply, RankMetric.frobCoeffEval_apply]
  have hsum : ∀ f : Fin (Module.finrank F E) → E,
      ∑ i : Fin (Module.finrank F E), f i =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f
    rw [← Equiv.sum_comp (finCongr hdim).symm f, Fin.sum_univ_four]
    rfl
  rw [hsum]
  simp [finCongr_apply, pow_zero, pow_one, add_assoc]

private lemma frobCoeffEquiv_symm_stepOneTraceEnd_unit {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (hdim : Module.finrank F E = 4) (Y Z : E)
    (l : F) (i : Fin (Module.finrank F E)) :
    (RankMetric.frobCoeffEquiv F E).symm (stepOneTraceEnd F Z 1 Y 1 l) i =
      let q := Fintype.card F
      let D := stepOneD F Y Z l
      let N := stepOneN F Y Z l
      ![D ^ (q ^ 2 + q + 1) / N ^ (q + 1),
        D ^ (q ^ 2 + q) / N ^ q,
        D ^ (q ^ 2),
        N ^ (q ^ 2)] (finCongr hdim i) := by
  rw [stepOneTraceEnd_unit_eq_frobCoeffEval hdim, ← RankMetric.frobCoeffEquiv_apply,
    LinearEquiv.symm_apply_apply]

private lemma exists_traceRankOneEnd_eq_stepOneTraceEnd {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (l : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    ∃ α β : E, α ≠ 0 ∧ β ≠ 0 ∧
      RankMetric.traceRankOneEnd F E α β = stepOneTraceEnd F Z 1 Y 1 l := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  have hR3 : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F) :=
    ⟨1, by simpa using hY⟩
  have hN0 : stepOneN F Y Z l ≠ 0 := stepOneN_ne_zero_of_R3 hdim l hZ2 hR3
  have hD0 : stepOneD F Y Z l ≠ 0 := stepOneD_ne_zero_of_R3 hdim l hZ2 hR3
  have hnorm : Algebra.norm F (stepOneN F Y Z l / stepOneD F Y Z l) = 1 :=
    norm_stepOneN_div_stepOneD_eq_one hdim l hZ2 hZnorm hY
  obtain ⟨β, hβ_pow⟩ :=
    (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one (K := F) (L := E) _).mp hnorm
  rw [Nat.card_eq_fintype_card] at hβ_pow
  set q := Fintype.card F with hq_def
  set D := stepOneD F Y Z l with hD_def
  set N := stepOneN F Y Z l with hN_def
  let α : E := D ^ (q ^ 2 + q + 1) / (N ^ (q + 1) * (β : E))
  have hα0 : α ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hD0) (mul_ne_zero (pow_ne_zero _ hN0) β.ne_zero)
  refine ⟨α, (β : E), hα0, β.ne_zero, ?_⟩
  apply (RankMetric.frobCoeffEquiv F E).symm.injective
  ext i
  rw [RankMetric.frobCoeffEquiv_symm_traceRankOneEnd,
    frobCoeffEquiv_symm_stepOneTraceEnd_unit hdim]
  rw [← hq_def, ← hD_def, ← hN_def]
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hαβ : α * (β : E) = D ^ (q ^ 2 + q + 1) / N ^ (q + 1) := by
    dsimp only [α]
    field_simp [β.ne_zero, pow_ne_zero (q + 1) hN0]
  have hi_lt : i.val < 4 := hdim ▸ i.isLt
  have hi0123 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi0123 with hi | hi | hi | hi
  · have hc : finCongr hdim i = 0 := Fin.ext hi
    rw [hi, hc, pow_zero, pow_one, hαβ]
    rfl
  · have hc : finCongr hdim i = 1 := Fin.ext hi
    have hβq : (β : E) ^ q = (β : E) * (β : E) ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_add, pow_one, mul_comm]
    have hD_pow : D ^ (q ^ 2 + q + 1) = D ^ (q ^ 2 + q) * D := by rw [pow_add, pow_one]
    have hN_pow : N ^ (q + 1) = N ^ q * N := by rw [pow_add, pow_one]
    rw [hi, hc, pow_one, hβq, ← mul_assoc, hαβ, hβ_pow, hD_pow, hN_pow]
    change (D ^ (q ^ 2 + q) * D / (N ^ q * N)) * (N / D) = D ^ (q ^ 2 + q) / N ^ q
    field_simp [hD0, pow_ne_zero q hN0]
  · have hc : finCongr hdim i = 2 := Fin.ext hi
    have hq2_1 : q ^ 2 = 1 + (q - 1) * (q + 1) := by zify [hq1]; ring
    have hβq2 : (β : E) ^ (q ^ 2) = (β : E) * ((β : E) ^ (q - 1)) ^ (q + 1) := by
      conv_lhs => rw [hq2_1, pow_add, pow_one, pow_mul]
    have hD_pow : D ^ (q ^ 2 + q + 1) = D ^ (q ^ 2) * D ^ (q + 1) := by
      rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
    rw [hi, hc, hβq2, ← mul_assoc, hαβ, hβ_pow, div_pow, hD_pow]
    change (D ^ (q ^ 2) * D ^ (q + 1) / N ^ (q + 1)) * (N ^ (q + 1) / D ^ (q + 1)) = D ^ (q ^ 2)
    field_simp [pow_ne_zero (q + 1) hD0, pow_ne_zero (q + 1) hN0]
  · have hc : finCongr hdim i = 3 := Fin.ext hi
    have hq3_1 : q ^ 3 = 1 + (q - 1) * (q ^ 2 + q + 1) := by zify [hq1]; ring
    have hβq3 : (β : E) ^ (q ^ 3) = (β : E) * ((β : E) ^ (q - 1)) ^ (q ^ 2 + q + 1) := by
      conv_lhs => rw [hq3_1, pow_add, pow_one, pow_mul]
    have hN_pow : N ^ (q ^ 2 + q + 1) = N ^ (q ^ 2) * N ^ (q + 1) := by
      rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
    rw [hi, hc, hβq3, ← mul_assoc, hαβ, hβ_pow, div_pow, hN_pow]
    change (D ^ (q ^ 2 + q + 1) / N ^ (q + 1)) *
        (N ^ (q ^ 2) * N ^ (q + 1) / D ^ (q ^ 2 + q + 1)) = N ^ (q ^ 2)
    field_simp [pow_ne_zero (q ^ 2 + q + 1) hD0, pow_ne_zero (q + 1) hN0,
      pow_ne_zero (q ^ 2) hN0]

private lemma stepOneTraceEnd_sub_mem_genGabidulinEndSubmodule {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) (l : F) :
    stepOneTraceEnd F Z 1 Y 1 l -
      (l • RankMetric.traceRankOneEnd F E Z Y + RankMetric.traceRankOneEnd F E 1 1) ∈
      RankMetric.genGabidulinEndSubmodule F E 1 2 := by
  have _ : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  rw [RankMetric.mem_genGabidulinEndSubmodule_iff_frobCoeff (by omega) (by rw [hdim]; decide)]
  intro i hi
  have hi_lt : i.val < 4 := hdim ▸ i.isLt
  have hi23 : i.val = 2 ∨ i.val = 3 := by
    have h0 := hi ⟨0, by decide⟩
    have h1 := hi ⟨1, by decide⟩
    simp only [one_mul, hdim] at h0 h1
    omega
  rw [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    frobCoeffEquiv_symm_stepOneTraceEnd_unit hdim, RankMetric.frobCoeffEquiv_symm_traceRankOneEnd,
    RankMetric.frobCoeffEquiv_symm_traceRankOneEnd, Algebra.smul_def, one_pow, mul_one]
  set q := Fintype.card F
  rcases hi23 with h2 | h3
  · have hc : finCongr hdim i = 2 := Fin.ext h2
    have hD2 : stepOneD F Y Z l ^ (q ^ 2) = algebraMap F E l * Z * Y ^ (q ^ 2) + 1 := by
      rw [stepOneD_apply, ← frobPow_apply (F := F) 2, map_add, map_one, map_mul, map_mul,
        frobPow_apply, frobPow_apply, frobPow_apply, algebraMap_pow_card_pow _ 2,
        ← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring, pow_card_pow_four hdim]
    rw [h2, hc]
    change stepOneD F Y Z l ^ (q ^ 2) - (algebraMap F E l * (Z * Y ^ (q ^ 2)) + 1) = 0
    rw [hD2]
    ring
  · have hc : finCongr hdim i = 3 := Fin.ext h3
    have hN2 : stepOneN F Y Z l ^ (q ^ 2) = algebraMap F E l * Z * Y ^ (q ^ 3) + 1 := by
      rw [stepOneN_apply, ← frobPow_apply (F := F) 2, map_add, map_one, map_mul, map_mul,
        frobPow_apply, frobPow_apply, frobPow_apply, algebraMap_pow_card_pow _ 2,
        ← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring, pow_card_pow_four hdim,
        ← pow_mul, show q * q ^ 2 = q ^ 3 by ring]
    rw [h3, hc]
    change stepOneN F Y Z l ^ (q ^ 2) - (algebraMap F E l * (Z * Y ^ (q ^ 3)) + 1) = 0
    rw [hN2]
    ring

private lemma sum_fin_eleven {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ r : Fin 11, f r =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
    (f 9 + f 10))))))))) = _
  simp only [add_assoc]

end Realization

/-! ### 2. Eleven-Element Rank-One Basis and Exact Tensor Rank for `q ≥ 5` -/

section MainTheorem

/-- **Section 4.2 (, `main.tex:403–476`)**: when `q = Fintype.card F ≥ 5` and
`Module.finrank F E = 4`, there exist `11` nonzero pairs `(α r, β r)` whose rank-one trace
endomorphisms `RankMetric.traceRankOneEnd F E (α r) (β r)` are `F`-linearly independent and span
a subspace containing `RankMetric.genGabidulinEndSubmodule F E 1 2`. -/
theorem exists_eleven_rankOne_span_gabidulin_four_one_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) (hq5 : 5 ≤ Fintype.card F) :
    ∃ α β : Fin 11 → E,
      (∀ r : Fin 11, α r ≠ 0 ∧ β r ≠ 0) ∧
      LinearIndependent F (fun r : Fin 11 ↦ RankMetric.traceRankOneEnd F E (α r) (β r)) ∧
      RankMetric.genGabidulinEndSubmodule F E 1 2 ≤
        Submodule.span F
          (Set.range fun r : Fin 11 ↦ RankMetric.traceRankOneEnd F E (α r) (β r)) := by
  classical
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨lam, hlam_inj, hlam_ne⟩ := exists_four_distinct_units_of_card_ge_five hq5
  obtain ⟨Z, hZ2, hZnorm, hZgood⟩ := exists_norm_sq_add_one_good_of_card_ge_five hdim hq5
  set q := Fintype.card F
  have hZ0 : Z ≠ 0 := (not_mem_frobeniusPow_two_orbit hdim hZ2).1
  let Y : E := 1 / Z ^ (q ^ 2 + q)
  let Z' : E := Z ^ q
  let Y' : E := 1 / Z' ^ (q ^ 2 + q)
  have hZ'2 : Z' ∉ IntermediateField.frobeniusPow F E 2 := frob_not_mem_frobeniusPow_two hZ2
  have hZ'norm : Z' ^ (q ^ 2 + 1) = 1 := frob_pow_norm_sq_add_one hZnorm
  have hZ'0 : Z' ≠ 0 := pow_ne_zero q hZ0
  have hY0 : Y ≠ 0 := one_div_ne_zero (pow_ne_zero _ hZ0)
  have hY'0 : Y' ≠ 0 := one_div_ne_zero (pow_ne_zero _ hZ'0)
  have hT : ∀ i : Fin 4, ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧
      RankMetric.traceRankOneEnd F E a b = stepOneTraceEnd F Z 1 Y 1 (lam i) :=
    fun i ↦ exists_traceRankOneEnd_eq_stepOneTraceEnd hdim (lam i) hZ2 hZnorm rfl
  have hT' : ∀ i : Fin 4, ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧
      RankMetric.traceRankOneEnd F E a b = stepOneTraceEnd F Z' 1 Y' 1 (lam i) :=
    fun i ↦ exists_traceRankOneEnd_eq_stepOneTraceEnd hdim (lam i) hZ'2 hZ'norm rfl
  choose α₁ β₁ hα₁0 hβ₁0 hT_eq using hT
  choose α₂ β₂ hα₂0 hβ₂0 hT'_eq using hT'
  let αVec : Fin 11 → E := ![Z, Z', 1, α₁ 0, α₁ 1, α₁ 2, α₁ 3, α₂ 0, α₂ 1, α₂ 2, α₂ 3]
  let βVec : Fin 11 → E := ![Y, Y', 1, β₁ 0, β₁ 1, β₁ 2, β₁ 3, β₂ 0, β₂ 1, β₂ 2, β₂ 3]
  let T : Fin 11 → (E →ₗ[F] E) := fun r ↦ RankMetric.traceRankOneEnd F E (αVec r) (βVec r)
  have hne : ∀ r : Fin 11, αVec r ≠ 0 ∧ βVec r ≠ 0 := by
    intro r
    fin_cases r
    · exact ⟨hZ0, hY0⟩
    · exact ⟨hZ'0, hY'0⟩
    · exact ⟨one_ne_zero, one_ne_zero⟩
    · exact ⟨hα₁0 0, hβ₁0 0⟩
    · exact ⟨hα₁0 1, hβ₁0 1⟩
    · exact ⟨hα₁0 2, hβ₁0 2⟩
    · exact ⟨hα₁0 3, hβ₁0 3⟩
    · exact ⟨hα₂0 0, hβ₂0 0⟩
    · exact ⟨hα₂0 1, hβ₂0 1⟩
    · exact ⟨hα₂0 2, hβ₂0 2⟩
    · exact ⟨hα₂0 3, hβ₂0 3⟩
  let F₀ : E →ₗ[F] E := RankMetric.traceRankOneEnd F E 1 1
  let F₁ : E →ₗ[F] E := RankMetric.traceRankOneEnd F E Z Y
  let F₂ : E →ₗ[F] E := RankMetric.traceRankOneEnd F E Z' Y'
  let G : Submodule F (E →ₗ[F] E) := RankMetric.genGabidulinEndSubmodule F E 1 2
  let S : Submodule F (E →ₗ[F] E) := Submodule.span F ({F₀, F₁, F₂} : Set (E →ₗ[F] E))
  let V : Submodule F (E →ₗ[F] E) := G ⊔ S
  have hF0_mem : F₀ ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  have hF1_mem : F₁ ∈ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hF2_mem : F₂ ∈ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hTi_mem : ∀ i : Fin 4, RankMetric.traceRankOneEnd F E (α₁ i) (β₁ i) ∈ V := by
    intro i
    have hsub : stepOneTraceEnd F Z 1 Y 1 (lam i) - (lam i • F₁ + F₀) ∈ G :=
      stepOneTraceEnd_sub_mem_genGabidulinEndSubmodule hdim Y Z (lam i)
    have hlin : lam i • F₁ + F₀ ∈ S :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hF1_mem) hF0_mem
    have hsum : (stepOneTraceEnd F Z 1 Y 1 (lam i) - (lam i • F₁ + F₀)) +
        (lam i • F₁ + F₀) = RankMetric.traceRankOneEnd F E (α₁ i) (β₁ i) := by
      rw [hT_eq i]; abel
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right hlin)
  have hT'i_mem : ∀ i : Fin 4, RankMetric.traceRankOneEnd F E (α₂ i) (β₂ i) ∈ V := by
    intro i
    have hsub : stepOneTraceEnd F Z' 1 Y' 1 (lam i) - (lam i • F₂ + F₀) ∈ G :=
      stepOneTraceEnd_sub_mem_genGabidulinEndSubmodule hdim Y' Z' (lam i)
    have hlin : lam i • F₂ + F₀ ∈ S :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hF2_mem) hF0_mem
    have hsum : (stepOneTraceEnd F Z' 1 Y' 1 (lam i) - (lam i • F₂ + F₀)) +
        (lam i • F₂ + F₀) = RankMetric.traceRankOneEnd F E (α₂ i) (β₂ i) := by
      rw [hT'_eq i]; abel
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right hlin)
  have hT_mem : ∀ r : Fin 11, T r ∈ V := by
    intro r
    fin_cases r
    · exact Submodule.mem_sup_right hF1_mem
    · exact Submodule.mem_sup_right hF2_mem
    · exact Submodule.mem_sup_right hF0_mem
    · exact hTi_mem 0
    · exact hTi_mem 1
    · exact hTi_mem 2
    · exact hTi_mem 3
    · exact hT'i_mem 0
    · exact hT'i_mem 1
    · exact hT'i_mem 2
    · exact hT'i_mem 3
  have hli : LinearIndependent F T := by
    rw [Fintype.linearIndependent_iff]
    intro c hcsum
    let μ : F := c 0
    let μ' : F := c 1
    let μ0 : F := c 2
    let μ1 : Fin 4 → F := ![c 3, c 4, c 5, c 6]
    let μ1' : Fin 4 → F := ![c 7, c 8, c 9, c 10]
    have hcomb : μ • F₁ + μ' • F₂ + μ0 • F₀ +
        ∑ i : Fin 4, (μ1 i • stepOneTraceEnd F Z 1 Y 1 (lam i) +
          μ1' i • stepOneTraceEnd F Z' 1 Y' 1 (lam i)) = 0 := by
      rw [← hcsum, sum_fin_eleven, Fin.sum_univ_four]
      change μ • F₁ + μ' • F₂ + μ0 • F₀ +
          ((c 3 • stepOneTraceEnd F Z 1 Y 1 (lam 0) +
              c 7 • stepOneTraceEnd F Z' 1 Y' 1 (lam 0)) +
           (c 4 • stepOneTraceEnd F Z 1 Y 1 (lam 1) +
              c 8 • stepOneTraceEnd F Z' 1 Y' 1 (lam 1)) +
           (c 5 • stepOneTraceEnd F Z 1 Y 1 (lam 2) +
              c 9 • stepOneTraceEnd F Z' 1 Y' 1 (lam 2)) +
           (c 6 • stepOneTraceEnd F Z 1 Y 1 (lam 3) +
              c 10 • stepOneTraceEnd F Z' 1 Y' 1 (lam 3))) =
        c 0 • F₁ + c 1 • F₂ + c 2 • F₀ +
          c 3 • RankMetric.traceRankOneEnd F E (α₁ 0) (β₁ 0) +
          c 4 • RankMetric.traceRankOneEnd F E (α₁ 1) (β₁ 1) +
          c 5 • RankMetric.traceRankOneEnd F E (α₁ 2) (β₁ 2) +
          c 6 • RankMetric.traceRankOneEnd F E (α₁ 3) (β₁ 3) +
          c 7 • RankMetric.traceRankOneEnd F E (α₂ 0) (β₂ 0) +
          c 8 • RankMetric.traceRankOneEnd F E (α₂ 1) (β₂ 1) +
          c 9 • RankMetric.traceRankOneEnd F E (α₂ 2) (β₂ 2) +
          c 10 • RankMetric.traceRankOneEnd F E (α₂ 3) (β₂ 3)
      rw [hT_eq 0, hT_eq 1, hT_eq 2, hT_eq 3, hT'_eq 0, hT'_eq 1, hT'_eq 2, hT'_eq 3]
      abel
    have hcoeff (k : Fin (Module.finrank F E)) :=
      congrArg (fun f ↦ (RankMetric.frobCoeffEquiv F E).symm f k) hcomb
    simp only [map_add, map_sum, map_smul, map_zero, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, F₀, F₁, F₂, RankMetric.frobCoeffEquiv_symm_traceRankOneEnd,
      frobCoeffEquiv_symm_stepOneTraceEnd_unit hdim] at hcoeff
    simp only [Algebra.smul_def, one_pow, mul_one] at hcoeff
    have h0 := hcoeff ⟨0, by omega⟩
    have hc0 : finCongr hdim ⟨0, by omega⟩ = 0 := Fin.ext rfl
    simp only [hc0, pow_zero, pow_one] at h0
    change algebraMap F E μ * (Z * Y) + algebraMap F E μ' * (Z' * Y') + algebraMap F E μ0 +
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) *
            (stepOneD F Y Z (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam i) ^ (q + 1)) +
          algebraMap F E (μ1' i) *
            (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q + 1) /
              stepOneN F Y' Z' (lam i) ^ (q + 1))) = 0 at h0
    have heq1 : algebraMap F E μ * (Y * Z) + algebraMap F E μ' * (Y' * Z') + algebraMap F E μ0 +
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) *
            (stepOneD F Y Z (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam i) ^ (q + 1)) +
          algebraMap F E (μ1' i) *
            (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q + 1) /
              stepOneN F Y' Z' (lam i) ^ (q + 1))) = 0 := by
      simpa only [mul_comm Z Y, mul_comm Z' Y'] using h0
    have h1 := hcoeff ⟨1, by omega⟩
    have hc1 : finCongr hdim ⟨1, by omega⟩ = 1 := Fin.ext rfl
    simp only [hc1, pow_one] at h1
    change algebraMap F E μ * (Z * Y ^ q) + algebraMap F E μ' * (Z' * Y' ^ q) +
        algebraMap F E μ0 +
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) *
            (stepOneD F Y Z (lam i) ^ (q ^ 2 + q) / stepOneN F Y Z (lam i) ^ q) +
          algebraMap F E (μ1' i) *
            (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q) / stepOneN F Y' Z' (lam i) ^ q)) = 0 at h1
    have heq2 : algebraMap F E μ * (Y ^ q * Z) + algebraMap F E μ' * (Y' ^ q * Z') +
        algebraMap F E μ0 +
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) *
            (stepOneD F Y Z (lam i) ^ (q ^ 2 + q) / stepOneN F Y Z (lam i) ^ q) +
          algebraMap F E (μ1' i) *
            (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q) / stepOneN F Y' Z' (lam i) ^ q)) = 0 := by
      simpa only [mul_comm Z (Y ^ q), mul_comm Z' (Y' ^ q)] using h1
    have h2 := hcoeff ⟨2, by omega⟩
    have hc2 : finCongr hdim ⟨2, by omega⟩ = 2 := Fin.ext rfl
    simp only [hc2] at h2
    change algebraMap F E μ * (Z * Y ^ (q ^ 2)) + algebraMap F E μ' * (Z' * Y' ^ (q ^ 2)) +
        algebraMap F E μ0 +
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) * stepOneD F Y Z (lam i) ^ (q ^ 2) +
          algebraMap F E (μ1' i) * stepOneD F Y' Z' (lam i) ^ (q ^ 2)) = 0 at h2
    have heq3 : algebraMap F E μ * (Y ^ (q ^ 2) * Z) + algebraMap F E μ' * (Y' ^ (q ^ 2) * Z') +
        algebraMap F E μ0 +
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) * stepOneD F Y Z (lam i) ^ (q ^ 2) +
          algebraMap F E (μ1' i) * stepOneD F Y' Z' (lam i) ^ (q ^ 2)) = 0 := by
      simpa only [mul_comm Z (Y ^ (q ^ 2)), mul_comm Z' (Y' ^ (q ^ 2))] using h2
    obtain ⟨hμ, hμ', hμ0, hμ1, hμ1'⟩ :=
      eq_zero_of_sistquasi hdim hZ2 hZnorm hZgood rfl rfl rfl hlam_inj hlam_ne heq1 heq2 heq3
    intro r
    fin_cases r
    · exact hμ
    · exact hμ'
    · exact hμ0
    · exact congrFun hμ1 0
    · exact congrFun hμ1 1
    · exact congrFun hμ1 2
    · exact congrFun hμ1 3
    · exact congrFun hμ1' 0
    · exact congrFun hμ1' 1
    · exact congrFun hμ1' 2
    · exact congrFun hμ1' 3
  let U : Submodule F (E →ₗ[F] E) := Submodule.span F (Set.range T)
  have hUV : U ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hT_mem)
  have hU_dim : Module.finrank F U = 11 := by
    simpa [U] using finrank_span_eq_card hli
  have hG_dim : Module.finrank F G = 8 := by
    dsimp only [G]
    rw [RankMetric.finrank_genGabidulinEndSubmodule (F := F) (E := E) (s := 1) (k := 2)
      (by omega) (by rw [hdim]; decide), hdim]
  have hS_dim : Module.finrank F S ≤ 3 :=
    (finrank_span_le_card ({F₀, F₁, F₂} : Set (E →ₗ[F] E))).trans
      (by simpa using Finset.card_le_three)
  have hV_dim_le : Module.finrank F V ≤ 11 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq G S
    change Module.finrank F V + Module.finrank F ↥(G ⊓ S) =
      Module.finrank F G + Module.finrank F S at hadd
    omega
  have hV_dim_ge : 11 ≤ Module.finrank F V := hU_dim ▸ Submodule.finrank_mono hUV
  have hUV_eq : U = V := Submodule.eq_of_le_of_finrank_eq hUV (by omega)
  have hGU : G ≤ U := hUV_eq ▸ le_sup_left
  exact ⟨αVec, βVec, hne, hli, hGU⟩

/-- **Theorem 4.2 (, `main.tex:399–401`)**: for every finite base field `F` of
cardinality `q ≥ 5`, degree-four extension `E / F`, `F`-basis `b` of `E`, and `s : ℕ` coprime to
`4`, the generalized Gabidulin code `RankMetric.genGabidulinCode F E b s 2` has exact tensor rank
`11`. -/
theorem codeTensorRank_gabidulin_four_two_eq_eleven {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) (hq5 : 5 ≤ Fintype.card F)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s 2) = 11 := by
  have _ : Nonempty ι :=
    Fintype.card_pos_iff.mp (by rw [← Module.finrank_eq_card_basis b, hdim]; omega)
  have hge : 11 ≤ RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s 2) :=
    codeTensorRank_gabidulin_four_two_ge_eleven hdim b hs
  have hle1 : RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b 1 2) ≤ 11 := by
    obtain ⟨α, β, hne, _, hsub⟩ := exists_eleven_rankOne_span_gabidulin_four_one_two hdim hq5
    exact (codeTensorRank_gabidulin_le_iff_exists_traceRankOneEnd_span b).mpr ⟨α, β, hne, hsub⟩
  have hle : RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s 2) ≤ 11 := by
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
      exact hle1
    · rw [RankMetric.codeTensorRank_genGabidulinCode_sub b s 2, hdim, h3]
      exact hle1
  exact le_antisymm hle hge

end MainTheorem

end Papers.arxiv_2201_08242
