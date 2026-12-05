module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.SemilinearActions

import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 2 Power-Sum and Quadratic Coefficient Criteria (`lem3`, `lem2`, `lem1` parts 1--2)

Formalization of the slope power-sum invariant (`lem3`), repaired finite-field unit power-sum
lemma (`lem2`), and the first two coefficient invariants (`lem1`, Equations `eq:a_0_b_0` and
`eq:k_1_n-1`) from Section 2 (`main.tex` lines 201--227) of Wei Tang and Yue Zhou,
*Equivalence and automorphism groups of two families of maximum scattered linear sets*
(`arXiv:2212.13037`). The cubic coefficient invariant (`eq:k_2_n-1`) and bundled `lem1` live in
`Papers.arxiv_2212_13037.CoeffTripleInvariant`.

## Main declarations

* `Papers.arxiv_2212_13037.sum_slope_pow_eq_of_qLinearSet_eq` (`lem3`):
  if `L_f = L_g`, then `∑ x : Eˣ, (g x / x) ^ d = ∑ x : Eˣ, (f x / x) ^ d` for all `d : ℕ`.
* `Papers.arxiv_2212_13037.sum_units_pow_eq` and `Papers.arxiv_2212_13037.sum_units_zpow_eq`
  (`lem2`, repaired): finite-field unit power sums vanish iff `Nat.card E - 1 ∤ d` and equal
  `-1` when `Nat.card E - 1 ∣ d`.
* `Papers.arxiv_2212_13037.coeff_zero_eq_of_qLinearSet_eq` (`lem1` part 1): `a₀ = b₀`.
* `Papers.arxiv_2212_13037.coeff_mul_frobenius_eq_of_qLinearSet_eq` (`lem1` part 2):
  `a_k * a_{n-k}^{q^k} = b_k * b_{n-k}^{q^k}` for `1 ≤ k < n`.

## Formalization Notes

* `lem2` (`main.tex` lines 207--216): stated `q - 1 ∣ d` instead of `q^n - 1 ∣ d`
  (`Nat.card E - 1`). Repaired in `sum_units_pow_eq` and `sum_units_zpow_eq`; counterexample in
  `ErrataWitnesses.lean`.

## Source correspondence

* `main.tex` lines 201--227: Lemmas `lem3`, `lem2`, and `lem1` (Equations `eq:a_0_b_0`,
  `eq:k_1_n-1`).
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

section UnitPowerSums

/-- Repaired `lem2` (`main.tex` line 207, repaired from `q - 1 ∣ d` to `q^n - 1 ∣ d`):
for a finite field `E` and `d : ℕ`,
`∑ x : Eˣ, (x : E) ^ d = if Nat.card E - 1 ∣ d then -1 else 0`. -/
theorem sum_units_pow_eq (E : Type*) [Field E] [Finite E] [Fintype Eˣ] (d : ℕ) :
    ∑ x : Eˣ, (x : E) ^ d = if Nat.card E - 1 ∣ d then (-1 : E) else 0 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card]
  convert FiniteField.sum_pow_units E d

/-- Repaired `lem2` (`ℤ`-exponent form): for `d : ℤ`,
`∑ x : Eˣ, ((x ^ d : Eˣ) : E) = if ((Nat.card E - 1 : ℕ) : ℤ) ∣ d then -1 else 0`. -/
theorem sum_units_zpow_eq (E : Type*) [Field E] [Finite E] [Fintype Eˣ] (d : ℤ) :
    ∑ x : Eˣ, ((x ^ d : Eˣ) : E) =
      if ((Nat.card E - 1 : ℕ) : ℤ) ∣ d then (-1 : E) else 0 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hord : ∀ x : Eˣ, x ^ (Nat.card E - 1 : ℕ) = 1 := fun x ↦ by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one (x : E) x.ne_zero
  have hcard_pos : 0 < Nat.card E - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  let m : ℕ := Nat.card E - 1
  let r : ℕ := (d % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hcard_pos
  have hr_mod : (r : ℤ) = d % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d hm_pos.ne')
  have hr_lt : r < m := by
    rw [← Int.ofNat_lt, hr_mod]
    exact Int.emod_lt_of_pos d hm_pos
  have hd_eq : d = (m : ℤ) * (d / (m : ℤ)) + (r : ℤ) := by
    rw [hr_mod]
    exact (Int.mul_ediv_add_emod d (m : ℤ)).symm
  have hpow : ∀ x : Eˣ, ((x ^ d : Eˣ) : E) = (x : E) ^ r := fun x ↦ by
    have hz : x ^ d = x ^ r := by
      conv_lhs => rw [hd_eq]
      rw [zpow_add, zpow_mul, zpow_natCast, hord x, one_zpow, one_mul, zpow_natCast]
    rw [hz, Units.val_pow_eq_pow_val]
  simp_rw [hpow]
  rw [sum_units_pow_eq E r]
  have hdvd : (m ∣ r) ↔ ((m : ℤ) ∣ d) := by
    rw [Int.dvd_iff_emod_eq_zero, ← hr_mod, Nat.cast_eq_zero]
    constructor
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · simpa using hk
      · exfalso
        have : m * (k + 1) ≥ m := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
        omega
    · intro hr0
      rw [hr0]
      exact dvd_zero m
  by_cases hm : m ∣ r
  · rw [ite_eq_left hm, ite_eq_left (hdvd.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hdvd.mpr hm)]

end UnitPowerSums

section PowerSums

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma fiber_sum_const_slope (h : E →ₗ[F] E) (b : E) (d : ℕ)
    [Fintype Eˣ] [DecidablePred fun x : Eˣ ↦ h x / (x : E) = b]
    [Decidable (b ∈ slopeSet h)] :
    Fintype.card {x : Eˣ // h x / (x : E) = b} • b ^ d =
      if b ∈ slopeSet h then -(b ^ d) else 0 := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hb : b ∈ slopeSet h
  · rw [ite_eq_left hb]
    let K := LinearMap.ker (h - b • (LinearMap.id : E →ₗ[F] E))
    let _ := Fintype.ofFinite K
    have heqv :
        {x : Eˣ // h x / (x : E) = b} ≃ {x : K // x.1 ≠ 0} :=
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨⟨x, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              smul_eq_mul, sub_eq_zero, ← hx, div_mul_cancel₀ _ x.ne_zero]⟩, x.ne_zero⟩
        invFun := fun ⟨⟨x, hx⟩, hx0⟩ ↦
          ⟨Units.mk0 x hx0, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              smul_eq_mul, sub_eq_zero] at hx
            rw [Units.val_mk0, hx, mul_div_cancel_right₀ _ hx0]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Units.ext rfl)
        right_inv := fun ⟨⟨x, _⟩, _⟩ ↦ rfl }
    have hcard : Fintype.card {x : Eˣ // h x / (x : E) = b} =
        Nat.card F ^ Module.finrank F K - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr heqv]
      have h1 : Nat.card {x : K // x.1 ≠ 0} + 1 = Nat.card K := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hsub_eq : {x : K // x.1 ≠ 0} ≃ {x : K // x ≠ 0} :=
          Equiv.subtypeEquivRight fun x ↦
            ⟨fun hn h0 ↦ hn (congrArg Subtype.val h0), fun hn h0 ↦ hn (Subtype.ext h0)⟩
        rw [Fintype.card_congr hsub_eq, Fintype.card_subtype_compl,
          show Fintype.card {x : K // x = 0} = 1 from Fintype.card_unique]
        exact Nat.sub_add_cancel Fintype.card_pos
      rw [Module.natCard_eq_pow_finrank (K := F) (V := K)] at h1
      omega
    obtain ⟨x₀, hx₀0, hx₀b⟩ := hb
    have hK_pos : 0 < Module.finrank F K := by
      have _ : Module.Finite F K := Module.Finite.of_finite
      rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
      intro hbot
      have hmem : x₀ ∈ K := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          smul_eq_mul, sub_eq_zero, ← hx₀b, div_mul_cancel₀ _ hx₀0]
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx₀0 hmem
    have hF0 : (Nat.card F : E) = 0 := by
      rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap F E),
        FiniteField.cast_card_eq_zero, map_zero]
    rw [hcard, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_pow _ _ Finite.card_pos), Nat.cast_pow,
      hF0, zero_pow hK_pos.ne', Nat.cast_one, zero_sub, neg_one_mul]
  · rw [ite_eq_right hb]
    have hempty : IsEmpty {x : Eˣ // h x / (x : E) = b} :=
      ⟨fun ⟨x, hx⟩ ↦ hb ⟨x, x.ne_zero, hx⟩⟩
    rw [Fintype.card_eq_zero, zero_smul]

/-- `lem3` (`main.tex` line 201): if $L_f = L_g$, then
$\sum_{x \in E^*} (g(x)/x)^d = \sum_{x \in E^*} (f(x)/x)^d$ for every $d : \mathbb{N}$. -/
theorem sum_slope_pow_eq_of_qLinearSet_eq {f g : E →ₗ[F] E} [Fintype Eˣ]
    (hL : qLinearSet E f = qLinearSet E g) (d : ℕ) :
    ∑ x : Eˣ, (g x / (x : E)) ^ d = ∑ x : Eˣ, (f x / (x : E)) ^ d := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hs : slopeSet f = slopeSet g := (qLinearSet_eq_iff_slopeSet_eq f g).mp hL
  have hsum : ∀ (h : E →ₗ[F] E),
      ∑ x : Eˣ, (h x / (x : E)) ^ d =
        ∑ b : E, if b ∈ slopeSet h then -(b ^ d) else 0 := by
    intro h
    calc
      ∑ x : Eˣ, (h x / (x : E)) ^ d
        = ∑ b : E, ∑ x ∈ Finset.univ.filter (fun x : Eˣ ↦ h x / (x : E) = b),
            (h x / (x : E)) ^ d := by
            rw [← Finset.sum_fiberwise Finset.univ (fun x : Eˣ ↦ h x / (x : E))
              (fun x ↦ (h x / (x : E)) ^ d)]
      _ = ∑ b : E, Fintype.card {x : Eˣ // h x / (x : E) = b} • b ^ d := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
              Finset.sum_const, Fintype.card_subtype]
      _ = ∑ b : E, if b ∈ slopeSet h then -(b ^ d) else 0 :=
            Finset.sum_congr rfl fun b _ ↦ fiber_sum_const_slope h b d
  rw [hsum g, hsum f, hs]

end PowerSums

section DivisibilityHelpers

private lemma two_pow_sum_eq_iff {q a b c d : ℕ} (hq : 1 < q) :
    q ^ a + q ^ b = q ^ c + q ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · suffices h : ∀ a' b' c' d' : ℕ, a' ≤ b' → c' ≤ d' → q ^ a' + q ^ b' = q ^ c' + q ^ d' →
        a' = c' ∧ b' = d' by
      intro heq
      rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
      · exact Or.inl (h a b c d hab hcd heq)
      · have hres := h a b d c hab hdc (by omega)
        exact Or.inr ⟨hres.1, hres.2⟩
      · have hres := h b a c d hba hcd (by omega)
        exact Or.inr ⟨hres.2, hres.1⟩
      · have hres := h b a d c hba hdc (by omega)
        exact Or.inl ⟨hres.2, hres.1⟩
    intro a' b' c' d' hab hcd heq
    have hbd : b' = d' := by
      have aux : ∀ x y z w : ℕ, x ≤ y → z ≤ w → y < w → q ^ x + q ^ y ≠ q ^ z + q ^ w := by
        intro x y z w hxy _ hyw hbad
        have h1 : q ^ x ≤ q ^ y := Nat.pow_le_pow_right hq.le hxy
        have h2 : 2 * q ^ y ≤ q * q ^ y := Nat.mul_le_mul_right _ hq
        have h3 : q * q ^ y = q ^ (y + 1) := by rw [pow_succ']
        have h4 : q ^ (y + 1) ≤ q ^ w := Nat.pow_le_pow_right hq.le hyw
        have h5 : 1 ≤ q ^ z := Nat.one_le_pow z q (by omega)
        omega
      rcases lt_trichotomy b' d' with hlt | heqb | hgt
      · exact (aux a' b' c' d' hab hcd hlt heq).elim
      · exact heqb
      · exact (aux c' d' a' b' hcd hab hgt heq.symm).elim
    subst hbd
    have hac : a' = c' := by
      rcases lt_trichotomy a' c' with hlt | heqac | hgt
      · have : q ^ a' < q ^ c' := Nat.pow_lt_pow_right hq hlt
        omega
      · exact heqac
      · have : q ^ c' < q ^ a' := Nat.pow_lt_pow_right hq hgt
        omega
    exact ⟨hac, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma two_pow_sum_sub_dvd_iff {q n i j c d : ℕ} (hq : 1 < q)
    (hi : i < n) (hj : j < n) (hc : c < n) (hd : d < n) :
    ((q ^ n - 1 : ℕ) : ℤ) ∣ ((q ^ i + q ^ j : ℕ) : ℤ) - ((q ^ c + q ^ d : ℕ) : ℤ) ↔
      (i = c ∧ j = d) ∨ (i = d ∧ j = c) := by
  have h1 : ∀ k, 1 ≤ q ^ k := fun k ↦ Nat.one_le_pow k q (by omega)
  have hle_n : ∀ u v : ℕ, u < n → v < n → 2 ≤ q ^ u + q ^ v ∧ q ^ u + q ^ v ≤ q ^ n := by
    intro u v hu hv
    have hu1 : q ^ u ≤ q ^ (n - 1) := Nat.pow_le_pow_right hq.le (Nat.le_pred_of_lt hu)
    have hv1 : q ^ v ≤ q ^ (n - 1) := Nat.pow_le_pow_right hq.le (Nat.le_pred_of_lt hv)
    have h2 : 2 * q ^ (n - 1) ≤ q * q ^ (n - 1) := Nat.mul_le_mul_right _ hq
    have hmul : q * q ^ (n - 1) = q ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have := h1 u; have := h1 v
    exact ⟨by omega, by omega⟩
  obtain ⟨h2ab, habn⟩ := hle_n i j hi hj
  obtain ⟨h2cd, hcdn⟩ := hle_n c d hc hd
  constructor
  · intro hdvd
    have hzero : ((q ^ i + q ^ j : ℕ) : ℤ) - ((q ^ c + q ^ d : ℕ) : ℤ) = 0 := by
      rcases hdvd with ⟨m, hm⟩
      have hqn_gt : 2 ≤ q ^ n :=
        (Nat.le_self_pow (by omega : n ≠ 0) q).trans' hq
      rcases lt_trichotomy m 0 with hm_neg | rfl | hm_gt
      · exfalso
        have hm1 : m ≤ -1 := by omega
        have hmul : ((q ^ n - 1 : ℕ) : ℤ) * m ≤ ((q ^ n - 1 : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left hm1 (by omega)
        omega
      · rw [mul_zero] at hm; exact hm
      · exfalso
        have hm1 : (1 : ℤ) ≤ m := by omega
        have hmul : ((q ^ n - 1 : ℕ) : ℤ) * 1 ≤ ((q ^ n - 1 : ℕ) : ℤ) * m :=
          mul_le_mul_of_nonneg_left hm1 (by omega)
        omega
    have hnat : q ^ i + q ^ j = q ^ c + q ^ d := by omega
    exact (two_pow_sum_eq_iff hq).mp hnat
  · intro h
    have hnat : q ^ i + q ^ j = q ^ c + q ^ d := (two_pow_sum_eq_iff hq).mpr h
    rw [hnat, sub_self]
    exact dvd_zero _

end DivisibilityHelpers

section QuadraticCoefficients

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma unit_zpow_qpow_sub {q : ℕ} (x : Eˣ) (i j k n : ℕ) (hn : Module.finrank F E = n)
    (hq : q = Nat.card F) :
    ((x : E) ^ (q ^ i) / (x : E)) * ((x : E) ^ (q ^ j) / (x : E)) ^ (q ^ k) =
      (((x ^ (((q ^ i + q ^ ((j + k) % n) : ℕ) : ℤ) - ((1 + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) := by
  have hjk : x ^ (q ^ (j + k)) = x ^ (q ^ ((j + k) % n)) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    subst hq hn
    exact pow_natCard_pow_mod (F := F) (j + k) (x : E)
  have hu : ((x : E) ^ (q ^ i) / (x : E)) = ((x ^ (q ^ i) * x⁻¹ : Eˣ) : E) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, div_eq_mul_inv]
  have hv : ((x : E) ^ (q ^ j) / (x : E)) ^ (q ^ k) =
      (((x ^ (q ^ ((j + k) % n)) * (x ^ (q ^ k))⁻¹ : Eˣ) : E)) := by
    rw [div_pow, div_eq_mul_inv, ← pow_mul, ← pow_add]
    have hpow : ((x : E) ^ (q ^ (j + k))) = (x : E) ^ (q ^ ((j + k) % n)) := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hjk
    rw [hpow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  rw [hu, hv, ← Units.val_mul]
  congr 1
  rw [zpow_sub, zpow_natCast, zpow_natCast, pow_add, pow_add, pow_one]
  group

/-- First coefficient invariant (`lem1` part 1, `main.tex` line 222):
if `qLinearSet E f = qLinearSet E g`, then `qCoeffs F f 0 = qCoeffs F g 0`. -/
theorem coeff_zero_eq_of_qLinearSet_eq {f g : E →ₗ[F] E}
    (hL : qLinearSet E f = qLinearSet E g) :
    qCoeffs F f ⟨0, Module.finrank_pos⟩ = qCoeffs F g ⟨0, Module.finrank_pos⟩ := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  set n := Module.finrank F E
  set q := Nat.card F
  have hsum := sum_slope_pow_eq_of_qLinearSet_eq hL 1
  simp only [pow_one] at hsum
  have heval : ∀ (h : E →ₗ[F] E),
      ∑ x : Eˣ, h x / (x : E) = -qCoeffs F h ⟨0, Module.finrank_pos⟩ := by
    intro h
    have hf : ∀ x : Eˣ, h x / (x : E) =
        ∑ i : Fin n, qCoeffs F h i * (x : E) ^ (q ^ i.1 - 1) := by
      intro x
      have hx : h x = ∑ i : Fin n, qCoeffs F h i * (x : E) ^ (q ^ i.1) := by
        have hfx := DFunLike.congr_fun (qPolyEval_qCoeffs F h) (x : E)
        rw [qPolyEval_apply] at hfx
        exact hfx.symm
      rw [hx, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : 1 ≤ q ^ i.1 := Nat.one_le_pow i.1 q Finite.card_pos
      rw [mul_div_assoc]
      congr 1
      rw [div_eq_iff x.ne_zero, ← pow_succ, Nat.sub_add_cancel hpos]
    simp_rw [hf]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin n,
        ∑ x : Eˣ, qCoeffs F h i * (x : E) ^ (q ^ i.1 - 1) =
          if i = ⟨0, Module.finrank_pos⟩ then -qCoeffs F h ⟨0, Module.finrank_pos⟩ else 0 := by
      intro i
      rw [← Finset.mul_sum, sum_units_pow_eq E (q ^ i.1 - 1)]
      have hcardE : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, Module.finrank_pos⟩ := Fin.ext hi
        subst hi0
        simp [pow_zero]
      · have hi_ne : i ≠ ⟨0, Module.finrank_pos⟩ := fun h0 ↦ hi (congrArg Fin.val h0)
        rw [ite_eq_right hi_ne]
        have hq : 1 < q := Finite.one_lt_card
        have hlt : q ^ i.1 - 1 < q ^ n - 1 := by
          have hpow : q ^ i.1 < q ^ n := Nat.pow_lt_pow_right hq i.2
          have hpos : 1 ≤ q ^ i.1 := Nat.one_le_pow i.1 q (by omega)
          omega
        have hpos_i : 0 < q ^ i.1 - 1 := by
          have : q ^ 1 ≤ q ^ i.1 := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hi)
          rw [pow_one] at this
          omega
        have hndvd : ¬ (Nat.card E - 1 ∣ q ^ i.1 - 1) := by
          rw [hcardE]
          exact Nat.not_dvd_of_pos_of_lt hpos_i hlt
        rw [ite_eq_right hndvd, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have heqf := heval f
  have heqg := heval g
  rw [heqf, heqg] at hsum
  exact (neg_inj.mp hsum).symm

/-- Second coefficient invariant (`lem1` part 2, `main.tex` line 226):
if `qLinearSet E f = qLinearSet E g`, then for every `k` with `1 ≤ k < Module.finrank F E`,
`qCoeffs F f ⟨k, hkn⟩ * (qCoeffs F f ⟨n - k, _⟩) ^ (q ^ k) =`
`qCoeffs F g ⟨k, hkn⟩ * (qCoeffs F g ⟨n - k, _⟩) ^ (q ^ k)`. -/
theorem coeff_mul_frobenius_eq_of_qLinearSet_eq {f g : E →ₗ[F] E}
    (hL : qLinearSet E f = qLinearSet E g) {k : ℕ} (hk0 : 0 < k)
    (hkn : k < Module.finrank F E) :
    let n := Module.finrank F E
    let q := Nat.card F
    qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  set n := Module.finrank F E
  set q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hsum := sum_slope_pow_eq_of_qLinearSet_eq hL (q ^ k + 1)
  have h0 : qCoeffs F f ⟨0, Module.finrank_pos⟩ = qCoeffs F g ⟨0, Module.finrank_pos⟩ :=
    coeff_zero_eq_of_qLinearSet_eq hL
  have heval : ∀ (h : E →ₗ[F] E),
      ∑ x : Eˣ, (h x / (x : E)) ^ (q ^ k + 1) =
        -(qCoeffs F h ⟨0, Module.finrank_pos⟩ *
            qCoeffs F h ⟨0, Module.finrank_pos⟩ ^ (q ^ k) +
          qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h ⟨n - k, by omega⟩ ^ (q ^ k)) := by
    intro h
    have hpow_sum : ∀ (u : Fin n → E),
        (∑ j : Fin n, u j) ^ (q ^ k) = ∑ j : Fin n, u j ^ (q ^ k) := by
      intro u
      rw [← Projectivization.qFrob_pow_apply F E k, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Projectivization.qFrob_pow_apply]
    have hterm : ∀ x : Eˣ, (h x / (x : E)) ^ (q ^ k + 1) =
        ∑ i : Fin n, ∑ j : Fin n,
          (qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) *
            (((x ^ (((q ^ i.1 + q ^ ((j.1 + k) % n) : ℕ) : ℤ) -
              ((1 + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) := by
      intro x
      have hx : h x / (x : E) =
          ∑ i : Fin n, qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E)) := by
        have hfx : h x = ∑ i : Fin n, qCoeffs F h i * (x : E) ^ (q ^ i.1) := by
          have hqfx := DFunLike.congr_fun (qPolyEval_qCoeffs F h) (x : E)
          rw [qPolyEval_apply] at hqfx
          exact hqfx.symm
        rw [hfx, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
      rw [pow_add, pow_one, mul_comm, hx, hpow_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hu := unit_zpow_qpow_sub (F := F) x i.1 j.1 k n rfl rfl
      rw [mul_pow]
      calc
        qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E)) *
            (qCoeffs F h j ^ (q ^ k) * ((x : E) ^ (q ^ j.1) / (x : E)) ^ (q ^ k))
          = (qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) *
              (((x : E) ^ (q ^ i.1) / (x : E)) *
                ((x : E) ^ (q ^ j.1) / (x : E)) ^ (q ^ k)) := by ring
        _ = (qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) *
              (((x ^ (((q ^ i.1 + q ^ ((j.1 + k) % n) : ℕ) : ℤ) -
                ((1 + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) := by rw [hu]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Eˣ))]
    have hinner : ∀ i j : Fin n,
        ∑ x : Eˣ, (qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) *
            (((x ^ (((q ^ i.1 + q ^ ((j.1 + k) % n) : ℕ) : ℤ) -
              ((1 + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) =
          if (i.1 = 0 ∧ (j.1 + k) % n = k) ∨ (i.1 = k ∧ (j.1 + k) % n = 0) then
            -(qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) else 0 := by
      intro i j
      rw [← Finset.mul_sum, sum_units_zpow_eq E]
      have hcardE : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
      rw [hcardE]
      have hdvd := two_pow_sum_sub_dvd_iff hq i.2 (Nat.mod_lt (j.1 + k) Module.finrank_pos)
        Module.finrank_pos hkn
      rw [pow_zero] at hdvd
      by_cases h1 : ((q ^ n - 1 : ℕ) : ℤ) ∣
          ((q ^ i.1 + q ^ ((j.1 + k) % n) : ℕ) : ℤ) - ((1 + q ^ k : ℕ) : ℤ)
      · rw [ite_eq_left h1, ite_eq_left (hdvd.mp h1)]; ring
      · rw [ite_eq_right h1, ite_eq_right (mt hdvd.mpr h1)]; ring
    have hclean : ∀ i j : Fin n,
        ((i.1 = 0 ∧ (j.1 + k) % n = k) ∨ (i.1 = k ∧ (j.1 + k) % n = 0)) ↔
          ((i = ⟨0, Module.finrank_pos⟩ ∧ j = ⟨0, Module.finrank_pos⟩) ∨
            (i = ⟨k, hkn⟩ ∧ j = ⟨n - k, by omega⟩)) := by
      intro i j
      have hj0 : (j.1 + k) % n = k ↔ j.1 = 0 := by
        constructor
        · intro hmod
          by_cases hlt : j.1 + k < n
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have hlt2 : j.1 + k - n < n := by omega
            have hmod2 : (j.1 + k) % n = j.1 + k - n := by
              rw [Nat.mod_eq_sub_mod (by omega : n ≤ j.1 + k), Nat.mod_eq_of_lt hlt2]
            rw [hmod2] at hmod
            omega
        · intro hjz
          rw [hjz, zero_add, Nat.mod_eq_of_lt hkn]
      have hjnk : (j.1 + k) % n = 0 ↔ j.1 = n - k := by
        constructor
        · intro hmod
          have hdvd := Nat.dvd_of_mod_eq_zero hmod
          rcases hdvd with ⟨t, ht⟩
          have ht1 : t = 1 := by
            rcases t with _ | t
            · omega
            · rcases t with _ | t
              · rfl
              · have hle : 2 * n ≤ n * (t + 1 + 1) := by
                  have := Nat.mul_le_mul_left n (by omega : 2 ≤ t + 1 + 1)
                  omega
                omega
          rw [ht1, mul_one] at ht
          omega
        · intro hjv
          rw [hjv, Nat.sub_add_cancel hkn.le, Nat.mod_self]
      rw [hj0, hjnk]
      simp only [Fin.ext_iff]
    simp_rw [hinner]
    have hne0k : (⟨0, Module.finrank_pos⟩ : Fin n) ≠ ⟨k, hkn⟩ := by
      intro heq
      exact hk0.ne (congrArg Fin.val heq)
    have hrow0 :
        (∑ j : Fin n, if (⟨0, Module.finrank_pos⟩ = (⟨0, Module.finrank_pos⟩ : Fin n) ∧
              j = ⟨0, Module.finrank_pos⟩) ∨
            (⟨0, Module.finrank_pos⟩ = (⟨k, hkn⟩ : Fin n) ∧ j = ⟨n - k, by omega⟩)
          then -(qCoeffs F h ⟨0, Module.finrank_pos⟩ * qCoeffs F h j ^ (q ^ k)) else 0) =
          -(qCoeffs F h ⟨0, Module.finrank_pos⟩ *
            qCoeffs F h ⟨0, Module.finrank_pos⟩ ^ (q ^ k)) := by
      rw [Finset.sum_eq_single ⟨0, Module.finrank_pos⟩]
      · simp
      · intro j _ hj0
        simp [hj0, hne0k]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have hrowk :
        (∑ j : Fin n, if (⟨k, hkn⟩ = (⟨0, Module.finrank_pos⟩ : Fin n) ∧
              j = ⟨0, Module.finrank_pos⟩) ∨
            (⟨k, hkn⟩ = (⟨k, hkn⟩ : Fin n) ∧ j = ⟨n - k, by omega⟩)
          then -(qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h j ^ (q ^ k)) else 0) =
          -(qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h ⟨n - k, by omega⟩ ^ (q ^ k)) := by
      rw [Finset.sum_eq_single ⟨n - k, by omega⟩]
      · simp
      · intro j _ hjnk
        simp [hjnk, hne0k.symm]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    calc
      ∑ i : Fin n, ∑ j : Fin n,
          (if (i.1 = 0 ∧ (j.1 + k) % n = k) ∨ (i.1 = k ∧ (j.1 + k) % n = 0) then
            -(qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) else 0)
        = ∑ i : Fin n, ∑ j : Fin n,
            (if (i = ⟨0, Module.finrank_pos⟩ ∧ j = ⟨0, Module.finrank_pos⟩) ∨
                (i = ⟨k, hkn⟩ ∧ j = ⟨n - k, by omega⟩) then
              -(qCoeffs F h i * qCoeffs F h j ^ (q ^ k)) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [hclean i j]
      _ = (∑ j : Fin n, if (⟨0, Module.finrank_pos⟩ = (⟨0, Module.finrank_pos⟩ : Fin n) ∧
              j = ⟨0, Module.finrank_pos⟩) ∨
            (⟨0, Module.finrank_pos⟩ = (⟨k, hkn⟩ : Fin n) ∧ j = ⟨n - k, by omega⟩)
          then -(qCoeffs F h ⟨0, Module.finrank_pos⟩ * qCoeffs F h j ^ (q ^ k)) else 0) +
          (∑ j : Fin n, if (⟨k, hkn⟩ = (⟨0, Module.finrank_pos⟩ : Fin n) ∧
              j = ⟨0, Module.finrank_pos⟩) ∨
            (⟨k, hkn⟩ = (⟨k, hkn⟩ : Fin n) ∧ j = ⟨n - k, by omega⟩)
          then -(qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h j ^ (q ^ k)) else 0) := by
          rw [Finset.sum_eq_add (⟨0, Module.finrank_pos⟩ : Fin n) ⟨k, hkn⟩ hne0k]
          · intro i _ ⟨hi0, hik⟩
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [hi0, hik]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
      _ = -(qCoeffs F h ⟨0, Module.finrank_pos⟩ *
            qCoeffs F h ⟨0, Module.finrank_pos⟩ ^ (q ^ k) +
          qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h ⟨n - k, by omega⟩ ^ (q ^ k)) := by
          rw [hrow0, hrowk, neg_add]
  have heqf := heval f
  have heqg := heval g
  rw [heqf, heqg] at hsum
  have hsum' := neg_inj.mp hsum
  rw [h0] at hsum'
  exact (add_left_cancel hsum').symm

end QuadraticCoefficients

end Papers.arxiv_2212_13037
