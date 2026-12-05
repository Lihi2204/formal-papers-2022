module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayad, Boualem Benseba, Mohamed
   Madi, "Stability of binomials over finite fields", arXiv:2212.10518 (v1),
   https://arxiv.org/abs/2212.10518v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.DynamicalStability
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Finite Field Power Maps, Relative Norms, and Linear Conjugation of Iterates

This module formalizes all preliminary results of Section 2 (together with the Section 1 dynamical
stability interface via `Polynomial.IsDynamicallyStable`) of Mohamed Ayad, Boualem Benseba, and
Mohamed Madi, *"Stability of binomials over finite fields"* (`arXiv:2212.10518v1`), under standard
Lean axioms:

1. **Prime-power descent under coprime degree congruence**: in a finite field extension $F / K$
   with prime $l \mid |K| - 1$ and $[F : K] \bmod l = 1$ (valid in arbitrary characteristic,
   including $\mathrm{char}(K) = 2$), an element of $K^\times$ (or of $K$) is an $l$-th power in
   $K^\times$ (resp. $K$) if and only if its image in $F^\times$ (resp. $F$) is an $l$-th power.
2. **Euler's criterion for squares and squareness of $-1$ in finite field extensions**: in odd
   characteristic, a nonzero element $\alpha \in F$ is a square if and only if
   $\alpha^{(|F| - 1) / 2} = 1$ (equivalently $\alpha^{(|K|^{[F : K]} - 1) / 2} = 1$), and
   $-1 \in F$ is a square if and only if $[F : K]$ is even, or $[F : K]$ is odd and
   $|K| \equiv 1 \pmod 4$.
3. **Relative norms, multiplicative generators, $l$-th power endomorphisms, and norm $l$-th power
   descent**: surjectivity of `Algebra.norm K` on $F$ and $F^\times$; the Frobenius norm-exponent
   formula $\iota_{K \to F}(N_{F / K}(x)) = x^{(|K|^{[F : K]} - 1) / (|K| - 1)}$; generation of
   $K^\times$ by $\eta = N_{F / K}(\xi) = \xi^{(|F| - 1) / (|K| - 1)}$ for any generator $\xi$ of
   $F^\times$; sharp characterizations of bijectivity, kernel, and quotient-to-range isomorphism of
   $x \mapsto x^l$ on $F^\times$; the norm $l$-th power descent equivalence
   $a \in (F^\times)^l \leftrightarrow N_{F / K}(a) \in (K^\times)^l$ (and on all of $F$) whenever
   $l \mid |K| - 1$; and counterexamples on `GaloisField 2 2` and `GaloisField 3 2` illustrating
   the statement discrepancies in Section 2, Lemma 2.3(3).
4. **Linear scaling conjugation invariance**: for any field $K$, nonzero scalar $u \in K^\times$,
   and $f \in K[X]$, the linearly conjugated polynomial $g(X) = u^{-1} f(u X)$ satisfies
   $g^{[n]}(X) = u^{-1} f^{[n]}(u X)$ and preserves `Polynomial.irredFactorCount`, irreducibility of
   every iterate, and `Polynomial.IsDynamicallyStable`.

## Main declarations

* `Papers.arxiv_2212_10518.exists_units_pow_eq_iff_of_finrank_mod_eq_one`,
  `Papers.arxiv_2212_10518.exists_pow_eq_iff_of_finrank_mod_eq_one`: prime-power descent along a
  finite field extension $F / K$ with $[F : K] \bmod l = 1$.
* `Papers.arxiv_2212_10518.isSquare_iff_pow_natCard_sub_one_div_two`,
  `Papers.arxiv_2212_10518.isSquare_iff_pow_natCard_pow_finrank_sub_one_div_two`,
  `Papers.arxiv_2212_10518.isSquare_neg_one_iff_even_finrank_or_odd_and_mod_four`: Euler's
  criterion for squares and characterization of $-1 \in F^2$ in odd characteristic.
* `Papers.arxiv_2212_10518.norm_surjective_and_unitsMap_norm_surjective`,
  `Papers.arxiv_2212_10518.algebraMap_norm_eq_pow_natCard_pow_finrank`,
  `Papers.arxiv_2212_10518.algebraMap_coe_unitsMap_norm_eq_pow`,
  `Papers.arxiv_2212_10518.mem_zpowers_unitsMap_norm`,
  `Papers.arxiv_2212_10518.zpowers_unitsMap_norm_eq_top`,
  `Papers.arxiv_2212_10518.orderOf_unitsMap_norm_of_zpowers_eq_top`,
  `Papers.arxiv_2212_10518.zpowers_unitsMap_norm_eq_top_of_orderOf_eq`,
  `Papers.arxiv_2212_10518.orderOf_unitsMap_norm_of_orderOf_eq`,
  `Papers.arxiv_2212_10518.zpowers_eq_top_of_algebraMap_eq_pow_finrank`: surjectivity of the
  relative norm and multiplicative generator descent.
* `Papers.arxiv_2212_10518.bijective_powMonoidHom_units_iff`,
  `Papers.arxiv_2212_10518.exists_units_pow_eq_of_not_dvd_natCard_sub_one`,
  `Papers.arxiv_2212_10518.exists_pow_eq_of_not_dvd_natCard_sub_one`,
  `Papers.arxiv_2212_10518.coe_ker_powMonoidHom_units`,
  `Papers.arxiv_2212_10518.nonempty_quotient_ker_powMonoidHom_mulEquiv_range`,
  `Papers.arxiv_2212_10518.natCard_quotient_ker_powMonoidHom_eq_div`,
  `Papers.arxiv_2212_10518.exists_units_pow_eq_iff_norm_of_dvd`,
  `Papers.arxiv_2212_10518.exists_pow_eq_iff_norm_of_dvd`: sharp characterizations of the $l$-th
  power endomorphism on $F^\times$ and norm $l$-th power descent under $l \mid |K| - 1$.
* `Papers.arxiv_2212_10518.not_injective_powMonoidHom_three_galoisField_two_two`,
  `Papers.arxiv_2212_10518.exists_not_cube_and_norm_cube_galoisField_two_two`,
  `Papers.arxiv_2212_10518.exists_pow_five_notMem_range_algebraMap_galoisField_three_two`,
  `Papers.arxiv_2212_10518.natCard_quotient_ker_two_ne_range_galoisField_three_two`:
  counterexamples on `GaloisField 2 2` and `GaloisField 3 2` for the $\delta > 1$ discrepancies in
  Lemma 2.3(3).
* `Papers.arxiv_2212_10518.irredFactorCount_polyIterate_C_inv_mul_comp_C_mul_X`,
  `Papers.arxiv_2212_10518.irreducible_polyIterate_C_inv_mul_comp_C_mul_X_iff`,
  `Papers.arxiv_2212_10518.isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff`: linear conjugation
  invariance of iterate factor counts, iterate irreducibility, and dynamical stability.

## Source correspondence

* `main.tex` (`arXiv:2212.10518v1`):
  - Section 1, Odoni stability definition (lines 75--76): `Polynomial.IsDynamicallyStable`
    (`PaperLib.Dynamics.Polynomial.DynamicalStability`).
  - Section 2, Lemma 2.1 (lines 139--160):
    `Papers.arxiv_2212_10518.exists_units_pow_eq_iff_of_finrank_mod_eq_one`,
    `Papers.arxiv_2212_10518.exists_pow_eq_iff_of_finrank_mod_eq_one`.
  - Section 2, Lemma 2.2 (lines 162--202):
    `Papers.arxiv_2212_10518.isSquare_iff_pow_natCard_sub_one_div_two`,
    `Papers.arxiv_2212_10518.isSquare_iff_pow_natCard_pow_finrank_sub_one_div_two`,
    `Papers.arxiv_2212_10518.isSquare_neg_one_iff_even_finrank_or_odd_and_mod_four`.
  - Section 2, Lemma 2.3 (lines 203--249):
    `Papers.arxiv_2212_10518.norm_surjective_and_unitsMap_norm_surjective`,
    `Papers.arxiv_2212_10518.algebraMap_norm_eq_pow_natCard_pow_finrank`,
    `Papers.arxiv_2212_10518.algebraMap_coe_unitsMap_norm_eq_pow`,
    `Papers.arxiv_2212_10518.mem_zpowers_unitsMap_norm`,
    `Papers.arxiv_2212_10518.zpowers_unitsMap_norm_eq_top`,
    `Papers.arxiv_2212_10518.orderOf_unitsMap_norm_of_zpowers_eq_top`,
    `Papers.arxiv_2212_10518.zpowers_unitsMap_norm_eq_top_of_orderOf_eq`,
    `Papers.arxiv_2212_10518.orderOf_unitsMap_norm_of_orderOf_eq`,
    `Papers.arxiv_2212_10518.zpowers_eq_top_of_algebraMap_eq_pow_finrank`,
    `Papers.arxiv_2212_10518.bijective_powMonoidHom_units_iff`,
    `Papers.arxiv_2212_10518.exists_units_pow_eq_of_not_dvd_natCard_sub_one`,
    `Papers.arxiv_2212_10518.exists_pow_eq_of_not_dvd_natCard_sub_one`,
    `Papers.arxiv_2212_10518.coe_ker_powMonoidHom_units`,
    `Papers.arxiv_2212_10518.nonempty_quotient_ker_powMonoidHom_mulEquiv_range`,
    `Papers.arxiv_2212_10518.natCard_quotient_ker_powMonoidHom_eq_div`,
    `Papers.arxiv_2212_10518.exists_units_pow_eq_iff_norm_of_dvd`,
    `Papers.arxiv_2212_10518.exists_pow_eq_iff_norm_of_dvd`,
    `Papers.arxiv_2212_10518.not_injective_powMonoidHom_three_galoisField_two_two`,
    `Papers.arxiv_2212_10518.exists_not_cube_and_norm_cube_galoisField_two_two`,
    `Papers.arxiv_2212_10518.exists_pow_five_notMem_range_algebraMap_galoisField_three_two`,
    `Papers.arxiv_2212_10518.natCard_quotient_ker_two_ne_range_galoisField_three_two`.
  - Section 2, Lemma 2.4 (lines 250--255):
    `Papers.arxiv_2212_10518.irredFactorCount_polyIterate_C_inv_mul_comp_C_mul_X`,
    `Papers.arxiv_2212_10518.irreducible_polyIterate_C_inv_mul_comp_C_mul_X_iff`,
    `Papers.arxiv_2212_10518.isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff`.

## Formalization Notes

* **Section 2, Lemma 2.3(3) (`main.tex` lines 214--219, `arXiv:2212.10518v1`)**: for
  $K = \mathbb{F}_q$, $F = \mathbb{F}_{q^\delta}$ ($\delta \ge 1$), and prime $l$:
  1. For $\delta > 1$, the $l$-th power map $\Phi_l(x) = x^l$ on $F^\times$ has codomain $F^\times$
     rather than $K^\times$ (`exists_pow_five_notMem_range_algebraMap_galoisField_three_two` at
     $K = \mathbb{F}_3$, $F = \mathbb{F}_9$, $l = 5$).
  2. $\Phi_l : F^\times \to F^\times$ is bijective if and only if $l \nmid q^\delta - 1$
     (`bijective_powMonoidHom_units_iff`), whereas $l \nmid q - 1$ only guarantees bijectivity on
     $K^\times$ (`not_injective_powMonoidHom_three_galoisField_two_two` at $K = \mathbb{F}_2$,
     $F = \mathbb{F}_4$, $l = 3$).
  3. When $l \mid q - 1$, $F^\times / \ker(\Phi_l)$ is isomorphic to $(F^\times)^l$ of order
     $(q^\delta - 1) / l$ (`nonempty_quotient_ker_powMonoidHom_mulEquiv_range`), which differs from
     $(K^\times)^l$ of order $(q - 1) / l$ whenever $\delta > 1$
     (`natCard_quotient_ker_two_ne_range_galoisField_three_two` at
     $K = \mathbb{F}_3$, $F = \mathbb{F}_9$, $l = 2$).
  4. The equivalence $a \in (F^\times)^l \leftrightarrow N_{F / K}(a) \in (K^\times)^l$ requires the
     divisibility hypothesis $l \mid q - 1$ from the preceding sentence
     (`exists_not_cube_and_norm_cube_galoisField_two_two` at $K = \mathbb{F}_2$,
     $F = \mathbb{F}_4$, $l = 3$); under $l \mid |K| - 1$, it holds unconditionally for all
     $\delta \ge 1$ (`exists_units_pow_eq_iff_norm_of_dvd`, `exists_pow_eq_iff_norm_of_dvd`).
-/

public section

namespace Papers.arxiv_2212_10518

open Polynomial

/-! ### 1. Arithmetic and Characteristic Helpers -/

section Helpers

private lemma div_mul_div_eq_div {A B l : ℕ} (hlB : l ∣ B) (hBA : B ∣ A) (hB : 0 < B) :
    (A / B) * (B / l) = A / l := by
  rcases hlB with ⟨m, rfl⟩
  rcases hBA with ⟨r, rfl⟩
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hB
  have h1 : l * m * r / (l * m) = r := Nat.mul_div_right r hB
  have h2 : l * m / l = m := Nat.mul_div_right m hl_pos
  have h3 : l * m * r = l * (r * m) := by ring
  rw [h1, h2, h3, Nat.mul_div_right (r * m) hl_pos]

private lemma ringChar_eq_of_algebra {K F : Type*} [Field K] [Field F] [Algebra K F] :
    ringChar F = ringChar K := by
  have hcharK : CharP K (ringChar K) := ringChar.of_eq rfl
  have hcharF : CharP F (ringChar K) :=
    (RingHom.charP_iff (algebraMap K F) (algebraMap K F).injective (ringChar K)).mp hcharK
  exact CharP.eq F (ringChar.of_eq rfl) hcharF

private lemma mul_geom_sum {q : ℕ} (hq : 1 ≤ q) (δ : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range δ, q ^ i = q ^ δ - 1 := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ', Nat.sub_mul, one_mul]
    have h1 : 1 ≤ q ^ δ := Nat.one_le_pow δ q hq
    have hle : q ^ δ ≤ q * q ^ δ := Nat.le_mul_of_pos_left _ hq
    omega

private lemma geom_sum_mod_eq_finrank_mod {q δ l : ℕ} (hq : 1 ≤ q) (hlq : l ∣ q - 1) :
    (∑ i ∈ Finset.range δ, q ^ i) % l = δ % l := by
  have hmod : q ≡ 1 [MOD l] := by
    rcases hlq with ⟨k, hk⟩
    have hq_eq : q = l * k + 1 := by omega
    rw [hq_eq, Nat.ModEq, Nat.mul_add_mod_self_left]
  induction δ with
  | zero => simp
  | succ δ ih =>
    have hpow_mod : q ^ δ ≡ 1 [MOD l] := by
      simpa only [one_pow] using hmod.pow δ
    have hpow : q ^ δ % l = 1 % l := by
      rwa [Nat.ModEq] at hpow_mod
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow, ← Nat.add_mod]

end Helpers

/-! ### 2. Prime-Power Descent Under Degree Congruence -/

section Lemma21

variable {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]

/-- In a field extension $F / K$ with $F$ finite, if $l$ is a prime dividing $|K| - 1$ and
$[F : K] \bmod l = 1$, then a unit $\alpha \in K^\times$ is an $l$-th power in $K^\times$ if and
only if its image in $F^\times$ is an $l$-th power in $F^\times$. -/
theorem exists_units_pow_eq_iff_of_finrank_mod_eq_one
    {l : ℕ} (hl : l.Prime) (hlq : l ∣ Nat.card K - 1) (hδ : Module.finrank K F % l = 1)
    (α : Kˣ) :
    (∃ x : Kˣ, x ^ l = α) ↔ ∃ y : Fˣ, y ^ l = Units.map (algebraMap K F).toMonoidHom α := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  set S := ∑ i ∈ Finset.range (Module.finrank K F), Nat.card K ^ i
  have hq_gt : 1 < Nat.card K := Finite.one_lt_card
  have hcardF : Nat.card F = Nat.card K ^ Module.finrank K F :=
    Module.natCard_eq_pow_finrank (K := K) (V := F)
  have hgeom : (Nat.card K - 1) * S = Nat.card K ^ Module.finrank K F - 1 :=
    mul_geom_sum (Nat.le_of_lt hq_gt) (Module.finrank K F)
  have hdvd_card : Nat.card K - 1 ∣ Nat.card F - 1 := by
    rw [hcardF, ← hgeom]
    exact dvd_mul_right (Nat.card K - 1) S
  have hlF : l ∣ Nat.card F - 1 := dvd_trans hlq hdvd_card
  have hK_pow : (∃ x : Kˣ, x ^ l = α) ↔ α ^ ((Nat.card K - 1) / l) = 1 := by
    simpa only [MonoidHom.mem_range, powMonoidHom_apply, Nat.card_units, Nat.gcd_eq_right hlq] using
      IsCyclic.mem_range_powMonoidHom_iff l α
  let β : Fˣ := Units.map (algebraMap K F).toMonoidHom α
  have hF_pow : (∃ y : Fˣ, y ^ l = β) ↔ β ^ ((Nat.card F - 1) / l) = 1 := by
    simpa only [MonoidHom.mem_range, powMonoidHom_apply, Nat.card_units, Nat.gcd_eq_right hlF] using
      IsCyclic.mem_range_powMonoidHom_iff l β
  have hdiv_S : (Nat.card F - 1) / l = ((Nat.card K - 1) / l) * S := by
    rcases hlq with ⟨m, hm⟩
    have hl_pos : 0 < l := hl.pos
    rw [hcardF, ← hgeom, hm, mul_assoc, Nat.mul_div_right _ hl_pos, Nat.mul_div_right _ hl_pos]
  have hβ_eq : β ^ ((Nat.card F - 1) / l) = 1 ↔ (α ^ ((Nat.card K - 1) / l)) ^ S = 1 := by
    rw [hdiv_S, pow_mul, ← map_pow, ← map_pow]
    simp only [Units.ext_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Units.val_one, map_eq_one_iff (algebraMap K F) (algebraMap K F).injective]
  rw [hK_pow, hF_pow, hβ_eq]
  refine ⟨fun h ↦ by rw [h, one_pow], fun hS ↦ ?_⟩
  set z : Kˣ := α ^ ((Nat.card K - 1) / l)
  have hzl : z ^ l = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hlq, ← Nat.card_units]
    exact pow_card_eq_one'
  have hS_mod : S % l = 1 := (geom_sum_mod_eq_finrank_mod (Nat.le_of_lt hq_gt) hlq).trans hδ
  have hnot_dvd : ¬ l ∣ S := by
    intro hdvd
    have h0 : S % l = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hcop : l.Coprime S := hl.coprime_iff_not_dvd.mpr hnot_dvd
  have hord_l : orderOf z ∣ l := orderOf_dvd_of_pow_eq_one hzl
  have hord_S : orderOf z ∣ S := orderOf_dvd_of_pow_eq_one hS
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_l hord_S))

/-- Field-element form of prime-power descent under degree congruence: in a field extension $F / K$
with $F$ finite, if $l$ is a prime dividing $|K| - 1$ and $[F : K] \bmod l = 1$, then any
$\alpha \in K$ is an $l$-th power in $K$ if and only if $\mathrm{algebraMap}\,K\,F\,\alpha$ is an
$l$-th power in $F$. -/
theorem exists_pow_eq_iff_of_finrank_mod_eq_one
    {l : ℕ} (hl : l.Prime) (hlq : l ∣ Nat.card K - 1) (hδ : Module.finrank K F % l = 1)
    (α : K) :
    (∃ x : K, x ^ l = α) ↔ ∃ y : F, y ^ l = algebraMap K F α := by
  by_cases hα : α = 0
  · subst hα
    rw [map_zero]
    exact ⟨fun _ ↦ ⟨0, zero_pow hl.ne_zero⟩, fun _ ↦ ⟨0, zero_pow hl.ne_zero⟩⟩
  · have hFα : algebraMap K F α ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hα
    have hu := exists_units_pow_eq_iff_of_finrank_mod_eq_one (F := F) hl hlq hδ (Units.mk0 α hα)
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨algebraMap K F x, by rw [← map_pow, hx]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hFα (by rw [← hy, zero_pow hl.ne_zero])
    have hyu : ∃ u : Fˣ, u ^ l = Units.map (algebraMap K F).toMonoidHom (Units.mk0 α hα) :=
      ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩
    rcases hu.mpr hyu with ⟨x, hx⟩
    exact ⟨x, by simpa using congrArg Units.val hx⟩

end Lemma21

/-! ### 3. Euler's Criterion for Squares and Squareness of `-1` -/

section Lemma22

/-- In a finite field $F$ of characteristic different from $2$, a nonzero element $\alpha \in F$ is
a square if and only if $\alpha^{(|F| - 1) / 2} = 1$. -/
theorem isSquare_iff_pow_natCard_sub_one_div_two {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {α : F} (hα : α ≠ 0) :
    IsSquare α ↔ α ^ ((Nat.card F - 1) / 2) = 1 := by
  let _ := Fintype.ofFinite F
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hdiv : (Nat.card F - 1) / 2 = Fintype.card F / 2 := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [hdiv]
  exact FiniteField.isSquare_iff hF hα

/-- In a field extension $F / K$ with $F$ finite and $\mathrm{char}(K) \neq 2$, a nonzero element
$\alpha \in F$ is a square in $F$ if and only if
$\alpha^{(|K|^{[F : K]} - 1) / 2} = 1$. -/
theorem isSquare_iff_pow_natCard_pow_finrank_sub_one_div_two
    {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]
    (hK : ringChar K ≠ 2) {α : F} (hα : α ≠ 0) :
    IsSquare α ↔ α ^ ((Nat.card K ^ Module.finrank K F - 1) / 2) = 1 := by
  have hF : ringChar F ≠ 2 := by
    rwa [ringChar_eq_of_algebra (K := K) (F := F)]
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := F)]
  exact isSquare_iff_pow_natCard_sub_one_div_two hF hα

private lemma odd_pow_mod_four {q : ℕ} (hq : q % 2 = 1) (k : ℕ) :
    (Even k → q ^ k % 4 = 1) ∧ (Odd k → q ^ k % 4 = q % 4) := by
  have hsq : ∀ m : ℕ, m % 2 = 1 → (m * m) % 4 = 1 := by
    intro m hm
    have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hm4 with h1 | h3 <;> rw [Nat.mul_mod]
    · rw [h1]
    · rw [h3]
  have hpow_odd : ∀ r : ℕ, q ^ r % 2 = 1 := by
    intro r
    rw [← Nat.odd_iff] at hq ⊢
    exact hq.pow
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl⟩
    have hmul : q ^ (r + r) = q ^ r * q ^ r := pow_add q r r
    rw [hmul]
    exact hsq (q ^ r) (hpow_odd r)
  · rintro ⟨r, rfl⟩
    have hmul : q ^ (2 * r + 1) = (q ^ r * q ^ r) * q := by
      rw [pow_add, pow_one, two_mul, pow_add]
    rw [hmul, Nat.mul_mod, hsq (q ^ r) (hpow_odd r), one_mul, Nat.mod_mod]

/-- In a field extension $F / K$ with $F$ finite and $\mathrm{char}(K) \neq 2$, $-1 \in F$ is a
square in $F$ if and only if $[F : K]$ is even, or $[F : K]$ is odd and
$|K| \equiv 1 \pmod 4$. -/
theorem isSquare_neg_one_iff_even_finrank_or_odd_and_mod_four
    {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]
    (hK : ringChar K ≠ 2) :
    IsSquare (-1 : F) ↔
      Even (Module.finrank K F) ∨ (Odd (Module.finrank K F) ∧ Nat.card K % 4 = 1) := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  have hF : ringChar F ≠ 2 := by
    rwa [ringChar_eq_of_algebra (K := K) (F := F)]
  have hq_odd : Nat.card K % 2 = 1 := by
    let _ := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two hK
  have hF_odd : Nat.card F % 2 = 1 := by
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two hF
  have hcardF : Nat.card F = Nat.card K ^ Module.finrank K F :=
    Module.natCard_eq_pow_finrank (K := K) (V := F)
  have hneg_ne_one : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hF
  have hsq_iff : IsSquare (-1 : F) ↔ Nat.card F % 4 = 1 := by
    rw [isSquare_iff_pow_natCard_sub_one_div_two hF (neg_ne_zero.mpr one_ne_zero)]
    have hev : (-1 : F) ^ ((Nat.card F - 1) / 2) = 1 ↔ Even ((Nat.card F - 1) / 2) := by
      rcases Nat.even_or_odd ((Nat.card F - 1) / 2) with hm | hm
      · exact ⟨fun _ ↦ hm, fun _ ↦ hm.neg_one_pow⟩
      · have hnot : ¬ Even ((Nat.card F - 1) / 2) := Nat.not_even_iff_odd.mpr hm
        rw [hm.neg_one_pow]
        exact ⟨fun h ↦ absurd h hneg_ne_one, fun h ↦ absurd h hnot⟩
    rw [hev, Nat.even_iff]
    omega
  rw [hsq_iff, hcardF]
  obtain ⟨heven, hodd⟩ := odd_pow_mod_four hq_odd (Module.finrank K F)
  rcases Nat.even_or_odd (Module.finrank K F) with hk | hk
  · have hnot_odd : ¬ Odd (Module.finrank K F) := Nat.not_odd_iff_even.mpr hk
    rw [heven hk]
    simp [hk, hnot_odd]
  · have hnot_even : ¬ Even (Module.finrank K F) := Nat.not_even_iff_odd.mpr hk
    rw [hodd hk]
    simp [hk, hnot_even]

end Lemma22

/-! ### 4. Relative Norms, Generators, and Power Endomorphisms -/

section Lemma23NormAndGenerators

variable {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]

/-- In any field extension $F / K$ with $F$ finite, the relative norm `Algebra.norm K : F → K` is
surjective on $F$, and the induced unit map `Units.map (Algebra.norm K) : Fˣ →* Kˣ` is surjective
on multiplicative groups. -/
theorem norm_surjective_and_unitsMap_norm_surjective :
    Function.Surjective (Algebra.norm K : F → K) ∧
      Function.Surjective (Units.map (Algebra.norm K : F →* K)) :=
  ⟨FiniteField.norm_surjective K F, FiniteField.unitsMap_norm_surjective K F⟩

/-- Frobenius norm-exponent formula in degree-power form: for any extension $F / K$ with $F$ finite
and any $x \in F$,
$\mathrm{algebraMap}\,K\,F\,(\mathrm{Algebra.norm}\,K\,x) =
x^{(|K|^{[F : K]} - 1) / (|K| - 1)}$. -/
theorem algebraMap_norm_eq_pow_natCard_pow_finrank (x : F) :
    algebraMap K F (Algebra.norm K x) =
      x ^ ((Nat.card K ^ Module.finrank K F - 1) / (Nat.card K - 1)) := by
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := F)]
  exact FiniteField.algebraMap_norm_eq_pow

/-- Unit-coercion norm-exponent identity: for any unit $\xi \in F^\times$, the image in $F$ of
$\eta = \mathrm{Units.map}\,(\mathrm{Algebra.norm}\,K)\,\xi \in K^\times$ equals
$\xi^{(|F| - 1) / (|K| - 1)}$. -/
theorem algebraMap_coe_unitsMap_norm_eq_pow (ξ : Fˣ) :
    algebraMap K F ((Units.map (Algebra.norm K : F →* K) ξ : Kˣ) : K) =
      (ξ : F) ^ ((Nat.card F - 1) / (Nat.card K - 1)) :=
  FiniteField.algebraMap_norm_eq_pow

/-- If $\xi \in F^\times$ generates $F^\times$, then $\eta = N_{F / K}(\xi) \in K^\times$ generates
every element of $K^\times$. -/
theorem mem_zpowers_unitsMap_norm {ξ : Fˣ}
    (hξ : ∀ x : Fˣ, x ∈ Subgroup.zpowers ξ) (y : Kˣ) :
    y ∈ Subgroup.zpowers (Units.map (Algebra.norm K : F →* K) ξ) := by
  obtain ⟨x, rfl⟩ := FiniteField.unitsMap_norm_surjective K F y
  rcases Subgroup.mem_zpowers_iff.mp (hξ x) with ⟨k, rfl⟩
  exact ⟨k, (map_zpow (Units.map (Algebra.norm K : F →* K)) ξ k).symm⟩

/-- If $\xi \in F^\times$ generates $F^\times$, then the cyclic subgroup generated by
$N_{F / K}(\xi) \in K^\times$ is the entire multiplicative group $K^\times$. -/
theorem zpowers_unitsMap_norm_eq_top {ξ : Fˣ}
    (hξ : ∀ x : Fˣ, x ∈ Subgroup.zpowers ξ) :
    Subgroup.zpowers (Units.map (Algebra.norm K : F →* K) ξ) = ⊤ := by
  ext y
  simp only [Subgroup.mem_top, iff_true]
  exact mem_zpowers_unitsMap_norm hξ y

/-- If $\xi \in F^\times$ generates $F^\times$, then $N_{F / K}(\xi) \in K^\times$ has exact
multiplicative order $|K| - 1$. -/
theorem orderOf_unitsMap_norm_of_zpowers_eq_top {ξ : Fˣ}
    (hξ : ∀ x : Fˣ, x ∈ Subgroup.zpowers ξ) :
    orderOf (Units.map (Algebra.norm K : F →* K) ξ) = Nat.card K - 1 := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  rw [orderOf_eq_card_of_forall_mem_zpowers (mem_zpowers_unitsMap_norm hξ), Nat.card_units]

/-- If $\xi \in F^\times$ has multiplicative order $|F| - 1$, then $N_{F / K}(\xi) \in K^\times$
generates $K^\times$. -/
theorem zpowers_unitsMap_norm_eq_top_of_orderOf_eq {ξ : Fˣ}
    (hξ : orderOf ξ = Nat.card F - 1) :
    Subgroup.zpowers (Units.map (Algebra.norm K : F →* K) ξ) = ⊤ := by
  have htop : Subgroup.zpowers ξ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hξ, Nat.card_units]
  exact zpowers_unitsMap_norm_eq_top fun x ↦ htop ▸ Subgroup.mem_top x

/-- If $\xi \in F^\times$ has multiplicative order $|F| - 1$, then $N_{F / K}(\xi) \in K^\times$
has multiplicative order $|K| - 1$. -/
theorem orderOf_unitsMap_norm_of_orderOf_eq {ξ : Fˣ}
    (hξ : orderOf ξ = Nat.card F - 1) :
    orderOf (Units.map (Algebra.norm K : F →* K) ξ) = Nat.card K - 1 := by
  have htop := zpowers_unitsMap_norm_eq_top_of_orderOf_eq (K := K) hξ
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  rw [orderOf_eq_card_of_forall_mem_zpowers fun y ↦ htop ▸ Subgroup.mem_top y, Nat.card_units]

/-- If $\xi \in F^\times$ generates $F^\times$ and $\eta \in K^\times$ satisfies
$\iota_{K \to F}(\eta) = \xi^{(|K|^{[F : K]} - 1) / (|K| - 1)}$, then $\eta$ generates $K^\times$
and has multiplicative order $|K| - 1$. -/
theorem zpowers_eq_top_of_algebraMap_eq_pow_finrank {ξ : Fˣ}
    (hξ : ∀ x : Fˣ, x ∈ Subgroup.zpowers ξ) {η : Kˣ}
    (hη : algebraMap K F (η : K) =
      (ξ : F) ^ ((Nat.card K ^ Module.finrank K F - 1) / (Nat.card K - 1))) :
    Subgroup.zpowers η = ⊤ ∧ orderOf η = Nat.card K - 1 := by
  have hη_eq : η = Units.map (Algebra.norm K : F →* K) ξ := by
    ext
    apply (algebraMap K F).injective
    rw [hη, ← Module.natCard_eq_pow_finrank (K := K) (V := F)]
    exact (algebraMap_coe_unitsMap_norm_eq_pow ξ).symm
  rw [hη_eq]
  exact ⟨zpowers_unitsMap_norm_eq_top hξ, orderOf_unitsMap_norm_of_zpowers_eq_top hξ⟩

end Lemma23NormAndGenerators

section Lemma23Repairs

/-- Sharp bijectivity criterion for the $l$-th power endomorphism on the unit group of a finite
field $F$: for a prime $l$, `powMonoidHom l : Fˣ →* Fˣ` is bijective if and only if
$l \nmid |F| - 1$. -/
theorem bijective_powMonoidHom_units_iff {F : Type*} [Field F] [Finite F]
    {l : ℕ} (hl : l.Prime) :
    Function.Bijective (powMonoidHom l : Fˣ →* Fˣ) ↔ ¬ l ∣ Nat.card F - 1 := by
  rw [← Finite.injective_iff_bijective, ← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one,
    IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one,
    hl.coprime_iff_not_dvd]

/-- When $l$ is a prime not dividing $|F| - 1$, every unit $a \in F^\times$ is an $l$-th power in
$F^\times$. -/
theorem exists_units_pow_eq_of_not_dvd_natCard_sub_one {F : Type*} [Field F] [Finite F]
    {l : ℕ} (hl : l.Prime) (hlF : ¬ l ∣ Nat.card F - 1) (a : Fˣ) :
    ∃ x : Fˣ, x ^ l = a :=
  ((bijective_powMonoidHom_units_iff hl).mpr hlF).surjective a

/-- When $l$ is a prime not dividing $|F| - 1$, every element $a \in F$ is an $l$-th power in
$F$. -/
theorem exists_pow_eq_of_not_dvd_natCard_sub_one {F : Type*} [Field F] [Finite F]
    {l : ℕ} (hl : l.Prime) (hlF : ¬ l ∣ Nat.card F - 1) (a : F) :
    ∃ x : F, x ^ l = a := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨0, zero_pow hl.ne_zero⟩
  · obtain ⟨x, hx⟩ := exists_units_pow_eq_of_not_dvd_natCard_sub_one hl hlF (Units.mk0 a ha)
    exact ⟨x, by simpa using congrArg Units.val hx⟩

/-- Over any field $F$ and any $l \in \mathbb{N}$, the kernel of `powMonoidHom l : Fˣ →* Fˣ`
has underlying set $\{x \in F^\times \mid x^l = 1\}$. -/
theorem coe_ker_powMonoidHom_units {F : Type*} [Field F] (l : ℕ) :
    ((powMonoidHom l : Fˣ →* Fˣ).ker : Set Fˣ) = {x : Fˣ | x ^ l = 1} := by
  ext x
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_ofPred_eq]

/-- Over any field $F$ and any $l \in \mathbb{N}$, the quotient $F^\times / \ker(\Phi_l)$ is
multiplicatively isomorphic to $(F^\times)^l = (\mathrm{powMonoidHom}\,l).\mathrm{range}$. -/
theorem nonempty_quotient_ker_powMonoidHom_mulEquiv_range {F : Type*} [Field F] (l : ℕ) :
    Nonempty (Fˣ ⧸ (powMonoidHom l : Fˣ →* Fˣ).ker ≃* (powMonoidHom l : Fˣ →* Fˣ).range) :=
  ⟨QuotientGroup.quotientKerEquivRange (powMonoidHom l : Fˣ →* Fˣ)⟩

/-- Over a finite field $F$, whenever $l \mid |F| - 1$, both
$F^\times / \ker(\mathrm{powMonoidHom}\,l)$ and $(\mathrm{powMonoidHom}\,l).\mathrm{range}$
have cardinality $(|F| - 1) / l$. -/
theorem natCard_quotient_ker_powMonoidHom_eq_div {F : Type*} [Field F] [Finite F]
    {l : ℕ} (hlF : l ∣ Nat.card F - 1) :
    Nat.card (Fˣ ⧸ (powMonoidHom l : Fˣ →* Fˣ).ker) = (Nat.card F - 1) / l ∧
      Nat.card (powMonoidHom l : Fˣ →* Fˣ).range = (Nat.card F - 1) / l := by
  have hrange : Nat.card (powMonoidHom l : Fˣ →* Fˣ).range = (Nat.card F - 1) / l := by
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.gcd_eq_right hlF]
  refine ⟨?_, hrange⟩
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom l : Fˣ →* Fˣ)).toEquiv,
    hrange]

/-- Norm $l$-th power descent on units: in a field extension $F / K$ with $F$ finite, whenever
$l \mid |K| - 1$, a unit $a \in F^\times$ is an $l$-th power in $F^\times$ if and only if its
relative norm $N_{F / K}(a)$ is an $l$-th power in $K^\times$. -/
theorem exists_units_pow_eq_iff_norm_of_dvd
    {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]
    {l : ℕ} (hlq : l ∣ Nat.card K - 1) (a : Fˣ) :
    (∃ x : Fˣ, x ^ l = a) ↔ ∃ y : Kˣ, y ^ l = Units.map (Algebra.norm K : F →* K) a := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  have hq_pos : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hdvd_card : Nat.card K - 1 ∣ Nat.card F - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := F)]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 (Module.finrank K F)
  have hlF : l ∣ Nat.card F - 1 := dvd_trans hlq hdvd_card
  have hF_iff : (∃ x : Fˣ, x ^ l = a) ↔ (a : F) ^ ((Nat.card F - 1) / l) = 1 := by
    have hc := IsCyclic.mem_range_powMonoidHom_iff l a
    simpa only [MonoidHom.mem_range, powMonoidHom_apply, Nat.card_units, Nat.gcd_eq_right hlF,
      Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] using hc
  let na : Kˣ := Units.map (Algebra.norm K : F →* K) a
  have hK_iff : (∃ y : Kˣ, y ^ l = na) ↔ (Algebra.norm K (a : F)) ^ ((Nat.card K - 1) / l) = 1 := by
    have hc := IsCyclic.mem_range_powMonoidHom_iff l na
    simpa only [na, MonoidHom.mem_range, powMonoidHom_apply, Nat.card_units, Nat.gcd_eq_right hlq,
      Units.ext_iff, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_one] using hc
  rw [hF_iff, hK_iff, ← map_eq_one_iff (algebraMap K F) (algebraMap K F).injective, map_pow,
    FiniteField.algebraMap_norm_eq_pow, ← pow_mul, div_mul_div_eq_div hlq hdvd_card hq_pos]

/-- Norm $l$-th power descent on field elements: in a field extension $F / K$ with $F$ finite,
whenever $l \mid |K| - 1$, an element $a \in F$ (including $a = 0$) is an $l$-th power in $F$ if and
only if its relative norm $\mathrm{Algebra.norm}\,K\,a$ is an $l$-th power in $K$. -/
theorem exists_pow_eq_iff_norm_of_dvd
    {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]
    {l : ℕ} (hlq : l ∣ Nat.card K - 1) (a : F) :
    (∃ x : F, x ^ l = a) ↔ ∃ y : K, y ^ l = Algebra.norm K a := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  have hq_pos : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hq_pos.ne' (Nat.eq_zero_of_zero_dvd hlq)
  by_cases ha : a = 0
  · subst ha
    rw [Algebra.norm_zero]
    exact ⟨fun _ ↦ ⟨0, zero_pow hl0⟩, fun _ ↦ ⟨0, zero_pow hl0⟩⟩
  · have hna : Algebra.norm K a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
    have hu := exists_units_pow_eq_iff_norm_of_dvd (K := K) (F := F) hlq (Units.mk0 a ha)
    constructor
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact ha (by rw [← hx, zero_pow hl0])
      rcases hu.mp ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩ with ⟨y, hy⟩
      exact ⟨y, by simpa using congrArg Units.val hy⟩
    · rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact hna (by rw [← hy, zero_pow hl0])
      have hyu : ∃ v : Kˣ, v ^ l = Units.map (Algebra.norm K : F →* K) (Units.mk0 a ha) :=
        ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩
      rcases hu.mpr hyu with ⟨x, hx⟩
      exact ⟨x, by simpa using congrArg Units.val hx⟩

end Lemma23Repairs

section Lemma23Counterexamples

/-- On $K = \mathbb{F}_2$ (`ZMod 2`) and $F = \mathbb{F}_4$ (`GaloisField 2 2`) at the prime
$l = 3$, $3 \nmid |K| - 1$, yet the cubing homomorphism `powMonoidHom 3` on $F^\times$ is neither
injective nor surjective because $3 \mid |F| - 1 = 3$. -/
theorem not_injective_powMonoidHom_three_galoisField_two_two :
    Nat.Prime 3 ∧ ¬ 3 ∣ Nat.card (ZMod 2) - 1 ∧
      ¬ Function.Injective (powMonoidHom 3 : (GaloisField 2 2)ˣ →* (GaloisField 2 2)ˣ) ∧
      ¬ Function.Surjective (powMonoidHom 3 : (GaloisField 2 2)ˣ →* (GaloisField 2 2)ˣ) := by
  have hcardK : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hcardF : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have hnot_bij : ¬ Function.Bijective
      (powMonoidHom 3 : (GaloisField 2 2)ˣ →* (GaloisField 2 2)ˣ) := by
    rw [bijective_powMonoidHom_units_iff Nat.prime_three, hcardF]
    decide
  refine ⟨Nat.prime_three, ?_, ?_, ?_⟩
  · rw [hcardK]
    decide
  · rwa [Finite.injective_iff_bijective]
  · rwa [Finite.surjective_iff_bijective]

/-- On $K = \mathbb{F}_2$ (`ZMod 2`) and $F = \mathbb{F}_4$ (`GaloisField 2 2`) at the prime
$l = 3$ ($3 \nmid |K| - 1$), there exists a unit $\omega \in F^\times$ that is not a cube in
$F^\times$, even though its relative norm $N_{F / K}(\omega) = 1$ is a cube in $K^\times$. -/
theorem exists_not_cube_and_norm_cube_galoisField_two_two :
    ∃ ω : (GaloisField 2 2)ˣ,
      (¬ ∃ x : (GaloisField 2 2)ˣ, x ^ 3 = ω) ∧
        ∃ y : (ZMod 2)ˣ,
          y ^ 3 = Units.map (Algebra.norm (ZMod 2) : GaloisField 2 2 →* ZMod 2) ω := by
  obtain ⟨_, hnot_dvd, _, hnot_surj⟩ := not_injective_powMonoidHom_three_galoisField_two_two
  obtain ⟨ω, hω⟩ := not_forall.mp hnot_surj
  refine ⟨ω, hω, ?_⟩
  exact exists_units_pow_eq_of_not_dvd_natCard_sub_one Nat.prime_three hnot_dvd _

/-- On $K = \mathbb{F}_3$ (`ZMod 3`) and $F = \mathbb{F}_9$ (`GaloisField 3 2`) at the prime
$l = 5$, $5 \nmid |K| - 1$, and there exists a unit $x \in F^\times$ whose $5$-th power does not lie
in the image of $K$ inside $F$. -/
theorem exists_pow_five_notMem_range_algebraMap_galoisField_three_two :
    Nat.Prime 5 ∧ ¬ 5 ∣ Nat.card (ZMod 3) - 1 ∧
      ∃ x : (GaloisField 3 2)ˣ,
        ((x ^ 5 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ∉
          Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) := by
  have hp5 : Nat.Prime 5 := by decide
  have hcardK : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hcardF : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 two_ne_zero
  refine ⟨hp5, by rw [hcardK]; decide, ?_⟩
  by_contra! hall
  have hnot_dvdF : ¬ 5 ∣ Nat.card (GaloisField 3 2) - 1 := by
    rw [hcardF]
    decide
  have hsurj_alg : Function.Surjective (algebraMap (ZMod 3) (GaloisField 3 2)) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      exact ⟨0, map_zero _⟩
    · obtain ⟨x, hx⟩ := exists_units_pow_eq_of_not_dvd_natCard_sub_one hp5 hnot_dvdF
        (Units.mk0 y hy)
      have hx' : ((x ^ 5 : (GaloisField 3 2)ˣ) : GaloisField 3 2) = y := by
        simpa using congrArg Units.val hx
      rw [← hx']
      exact hall x
  have hbij : Function.Bijective (algebraMap (ZMod 3) (GaloisField 3 2)) :=
    ⟨(algebraMap (ZMod 3) (GaloisField 3 2)).injective, hsurj_alg⟩
  have heq : Nat.card (ZMod 3) = Nat.card (GaloisField 3 2) := Nat.card_eq_of_bijective _ hbij
  omega

/-- On $K = \mathbb{F}_3$ (`ZMod 3`) and $F = \mathbb{F}_9$ (`GaloisField 3 2`) at the prime
$l = 2$, $2 \mid |K| - 1$, yet the quotient $F^\times / \ker(\mathrm{powMonoidHom}\,2)$ (of order
$4$) and $(K^\times)^2$ (of order $1$) have different cardinalities and are therefore not
isomorphic. -/
theorem natCard_quotient_ker_two_ne_range_galoisField_three_two :
    Nat.Prime 2 ∧ 2 ∣ Nat.card (ZMod 3) - 1 ∧
      Nat.card ((GaloisField 3 2)ˣ ⧸
          (powMonoidHom 2 : (GaloisField 3 2)ˣ →* (GaloisField 3 2)ˣ).ker) ≠
        Nat.card (powMonoidHom 2 : (ZMod 3)ˣ →* (ZMod 3)ˣ).range := by
  have hcardK : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hcardF : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 two_ne_zero
  have hdvdK : 2 ∣ Nat.card (ZMod 3) - 1 := by
    rw [hcardK]
  have hdvdF : 2 ∣ Nat.card (GaloisField 3 2) - 1 := by
    rw [hcardF]
    decide
  have hquotF := (natCard_quotient_ker_powMonoidHom_eq_div hdvdF).1
  have hrangeK := (natCard_quotient_ker_powMonoidHom_eq_div hdvdK).2
  refine ⟨Nat.prime_two, hdvdK, ?_⟩
  rw [hquotF, hrangeK, hcardF, hcardK]
  decide

end Lemma23Counterexamples

/-! ### 5. Linear Scaling Conjugation of Iterates -/

section LinearScaling

variable {K : Type*} [Field K]

/-- Over a field $K$, for any $f \in K[X]$, nonzero $u \in K^\times$, and $n \in \mathbb{N}$, the
$n$-th iterate of $g(X) = u^{-1} f(u X)$ has the same number of irreducible factors (counted with
multiplicity) as $f^{[n]}$. -/
theorem irredFactorCount_polyIterate_C_inv_mul_comp_C_mul_X (f : K[X]) {u : K} (hu : u ≠ 0)
    (n : ℕ) :
    ((C u⁻¹ * f.comp (C u * X)).polyIterate n).irredFactorCount =
      (f.polyIterate n).irredFactorCount := by
  rw [Polynomial.polyIterate_C_inv_mul_comp_C_mul_X f hu n, irredFactorCount_C_mul (inv_ne_zero hu)]
  have h0 : C u * X = C u * X + C (0 : K) := by simp
  rw [h0, irredFactorCount_comp_C_mul_X_add_C hu 0]

/-- Over a field $K$, for any $f \in K[X]$, nonzero $u \in K^\times$, and $n \in \mathbb{N}$, the
$n$-th iterate of $g(X) = u^{-1} f(u X)$ is irreducible if and only if $f^{[n]}$ is irreducible. -/
theorem irreducible_polyIterate_C_inv_mul_comp_C_mul_X_iff (f : K[X]) {u : K} (hu : u ≠ 0)
    (n : ℕ) :
    Irreducible ((C u⁻¹ * f.comp (C u * X)).polyIterate n) ↔ Irreducible (f.polyIterate n) := by
  rw [Polynomial.polyIterate_C_inv_mul_comp_C_mul_X f hu n,
    Polynomial.irreducible_C_inv_mul_comp_C_mul_X_iff hu]

/-- Over a field $K$, for any $f \in K[X]$ and nonzero $u \in K^\times$, the linearly conjugated
polynomial $g(X) = u^{-1} f(u X)$ is dynamically stable if and only if $f$ is dynamically
stable. -/
theorem isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff (f : K[X]) {u : K} (hu : u ≠ 0) :
    (C u⁻¹ * f.comp (C u * X)).IsDynamicallyStable ↔ f.IsDynamicallyStable :=
  Polynomial.isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff f hu

end LinearScaling

end Papers.arxiv_2212_10518
