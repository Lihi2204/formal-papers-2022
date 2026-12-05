module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An alternative proof for the
   irreducibility of the p-th cyclotomic polynomial", arXiv:2210.15467 (v1),
   https://arxiv.org/abs/2210.15467. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15467.KroneckerLemma
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducibility and Minimal Polynomial of the $p$-th Cyclotomic Polynomial

This module formalizes Theorem (Gauss) and its proof from Tom Moshaiov's note
*An alternative proof for the irreducibility of the $p$-th cyclotomic polynomial*
(`arXiv:2210.15467v1`), deducing irreducibility of $\Phi_p(t) = 1 + t + \dots + t^{p-1}$
over $\mathbb{Z}[t]$ and $\mathbb{Q}[t]$ directly from Kronecker's Lemma and Gauss's Lemma,
identifying $\Phi_p$ as the minimal polynomial of $e^{2\pi i / p}$ over $\mathbb{Q}$, and
establishing the equivalence with $\mathbb{Q}$-linear relations among $1, \zeta, \dots,
\zeta^{p-1}$.

## Main declarations

- `Papers.arxiv_2210_15467.isRoot_cyclotomic_prime_complex_iff`: complex roots of
  `Polynomial.cyclotomic p ℂ` are precisely the primitive `p`-th roots of unity.
- `Papers.arxiv_2210_15467.not_exists_nonconst_mul_eq_cyclotomic_int`: `Polynomial.cyclotomic p ℤ`
  cannot factor into two non-constant integer polynomials.
- `Papers.arxiv_2210_15467.irreducible_cyclotomic_prime_int`: irreducibility of
  `Polynomial.cyclotomic p ℤ`.
- `Papers.arxiv_2210_15467.irreducible_cyclotomic_prime_rat`: irreducibility of
  `Polynomial.cyclotomic p ℚ` via Gauss's lemma.
- `Papers.arxiv_2210_15467.minpoly_exp_two_pi_I_div_prime`:
  `minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / p)) = Polynomial.cyclotomic p ℚ`.
- `Papers.arxiv_2210_15467.rat_linear_relation_exp_two_pi_I_div_prime`:
  if `∑ j, (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / p) = 0` for `a : Fin p → ℚ`,
  then `∀ i j, a i = a j`.
- `Papers.arxiv_2210_15467.gauss_theorem_equiv`: equivalence between the minimal-polynomial
  statement and the rational linear-relation statement.

## Source correspondence

- `main.tex` (`arXiv:2210.15467v1`):
  - Theorem (Gauss) (lines 75–78): `minpoly_exp_two_pi_I_div_prime`,
    `minpoly_exp_two_pi_I_div_prime_eq_geomSum`,
    `rat_linear_relation_exp_two_pi_I_div_prime`, `gauss_theorem_equiv`.
  - Proof of theorem (lines 122–130): `isRoot_cyclotomic_prime_complex_iff`,
    `not_exists_nonconst_mul_eq_cyclotomic_int`, `irreducible_cyclotomic_prime_int`,
    `irreducible_cyclotomic_prime_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15467

open scoped BigOperators Polynomial

/-! ### Complex roots and irreducibility of $\Phi_p$ via Kronecker's Lemma -/

private lemma geomSum_eq_cyclotomic_prime (R : Type*) [Ring R] {p : ℕ} (hp : p.Prime) :
    (∑ j ∈ Finset.range p, (Polynomial.X : R[X]) ^ j) = Polynomial.cyclotomic p R := by
  have : Fact p.Prime := ⟨hp⟩
  exact (Polynomial.cyclotomic_prime R p).symm

private lemma geomSum_lt_degree_X_pow (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (∑ i ∈ Finset.range m, (Polynomial.X : R[X]) ^ i).degree <
      ((Polynomial.X : R[X]) ^ m).degree := by
  by_cases hm : m = 0
  · subst hm
    simp
  · refine lt_of_le_of_lt
      (Polynomial.degree_sum_le (Finset.range m) (fun i ↦ (Polynomial.X : R[X]) ^ i)) ?_
    rw [Polynomial.degree_X_pow]
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr hi

private lemma geomSum_monic (R : Type*) [CommRing R] [Nontrivial R] {p : ℕ} (hp : 0 < p) :
    (∑ j ∈ Finset.range p, (Polynomial.X : R[X]) ^ j).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Finset.sum_range_succ, add_comm]
  exact (Polynomial.monic_X_pow m).add_of_left (geomSum_lt_degree_X_pow R m)

private lemma geomSum_natDegree (R : Type*) [CommRing R] [Nontrivial R] {p : ℕ} (hp : 0 < p) :
    (∑ j ∈ Finset.range p, (Polynomial.X : R[X]) ^ j).natDegree = p - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Finset.sum_range_succ, add_comm, Nat.succ_sub_one,
    Polynomial.natDegree_add_eq_left_of_degree_lt (geomSum_lt_degree_X_pow R m),
    Polynomial.natDegree_X_pow]

/-- The complex roots of `Polynomial.cyclotomic p ℂ` for prime `p` are precisely the primitive
`p`-th roots of unity. -/
theorem isRoot_cyclotomic_prime_complex_iff {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (Polynomial.cyclotomic p ℂ).IsRoot z ↔ IsPrimitiveRoot z p := by
  rw [← geomSum_eq_cyclotomic_prime ℂ hp, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · intro hz
    have hz_ne1 : z ≠ 1 := by
      rintro rfl
      simp [hp.ne_zero] at hz
    have hz_pow : z ^ p = 1 := by
      have hmul : (∑ j ∈ Finset.range p, z ^ j) * (z - 1) = z ^ p - 1 := geom_sum_mul z p
      rw [hz, zero_mul] at hmul
      exact sub_eq_zero.mp hmul.symm
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hz_pow, fun l hl ↦ ?_⟩
    have hord_dvd : orderOf z ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hz_pow
    have hord_ne1 : orderOf z ≠ 1 := by
      intro h1
      rw [orderOf_eq_one_iff] at h1
      exact hz_ne1 h1
    have hord_eq : orderOf z = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    rw [← hord_eq]
    exact orderOf_dvd_iff_pow_eq_one.mpr hl
  · intro hprim
    have hz_ne1 : z ≠ 1 := fun h ↦ hp.ne_one (hprim.unique (h ▸ IsPrimitiveRoot.one))
    have hmul : (∑ j ∈ Finset.range p, z ^ j) * (z - 1) = z ^ p - 1 := geom_sum_mul z p
    rw [hprim.pow_eq_one, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne1)

/-- `Polynomial.cyclotomic p ℤ` cannot be factored into two non-constant integer polynomials. -/
theorem not_exists_nonconst_mul_eq_cyclotomic_int {p : ℕ} (hp : p.Prime) :
    ¬ ∃ f g : ℤ[X], 0 < f.natDegree ∧ 0 < g.natDegree ∧ f * g = Polynomial.cyclotomic p ℤ := by
  rintro ⟨f, g, hf_deg, hg_deg, hfg⟩
  have hdiv_of_nonconst : ∀ h : ℤ[X], 0 < h.natDegree → h ∣ Polynomial.cyclotomic p ℤ →
      (p : ℤ) ∣ h.eval 1 := by
    intro h hh_deg hh_dvd
    let hC : ℂ[X] := h.map (Int.castRingHom ℂ)
    have hhC_natDeg : hC.natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective h
    have hhC_ne0 : hC ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hhC_natDeg
      omega
    have hhC_deg : 0 < hC.degree := by
      rw [Polynomial.degree_eq_natDegree hhC_ne0, hhC_natDeg]
      exact WithBot.coe_pos.mpr hh_deg
    obtain ⟨ζ, hζ_root⟩ := Complex.exists_root hhC_deg
    have haeval_h : Polynomial.aeval ζ h = 0 := by
      simpa [hC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hζ_root
    have haeval_cyc : Polynomial.aeval ζ (Polynomial.cyclotomic p ℤ) = 0 := by
      obtain ⟨q, hq⟩ := hh_dvd
      rw [hq, map_mul, haeval_h, zero_mul]
    have hroot_cyc : (Polynomial.cyclotomic p ℂ).IsRoot ζ := by
      rw [Polynomial.IsRoot.def]
      have hmap : Polynomial.cyclotomic p ℂ =
          (Polynomial.cyclotomic p ℤ).map (Int.castRingHom ℂ) := by
        rw [← geomSum_eq_cyclotomic_prime ℂ hp, ← geomSum_eq_cyclotomic_prime ℤ hp]
        simp [Polynomial.map_sum]
      rw [hmap, ← Polynomial.eval₂_eq_eval_map]
      exact haeval_cyc
    have hprim : IsPrimitiveRoot ζ p := (isRoot_cyclotomic_prime_complex_iff hp ζ).mp hroot_cyc
    exact kronecker_lemma_poly hp h hprim haeval_h
  have hpf : (p : ℤ) ∣ f.eval 1 := hdiv_of_nonconst f hf_deg ⟨g, hfg.symm⟩
  have hpg : (p : ℤ) ∣ g.eval 1 := hdiv_of_nonconst g hg_deg ⟨f, by rw [mul_comm, hfg]⟩
  have heval1 : (Polynomial.cyclotomic p ℤ).eval 1 = p := by
    rw [← geomSum_eq_cyclotomic_prime ℤ hp, Polynomial.eval_finsetSum]
    simp
  have hp2_dvd : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) := by
    have hmul_dvd := mul_dvd_mul hpf hpg
    rwa [← Polynomial.eval_mul, hfg, heval1] at hmul_dvd
  have hle : (p : ℤ) * (p : ℤ) ≤ (p : ℤ) := Int.le_of_dvd (by exact_mod_cast hp.pos) hp2_dvd
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

/-- Irreducibility of `Polynomial.cyclotomic p ℤ` for prime `p`, deduced from Kronecker's Lemma. -/
theorem irreducible_cyclotomic_prime_int {p : ℕ} (hp : p.Prime) :
    Irreducible (Polynomial.cyclotomic p ℤ) := by
  have hmonic : (Polynomial.cyclotomic p ℤ).Monic := by
    rw [← geomSum_eq_cyclotomic_prime ℤ hp]
    exact geomSum_monic ℤ hp.pos
  have hdeg : (Polynomial.cyclotomic p ℤ).natDegree = p - 1 := by
    rw [← geomSum_eq_cyclotomic_prime ℤ hp]
    exact geomSum_natDegree ℤ hp.pos
  refine ⟨?_, ?_⟩
  · intro hunit
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hp2 := hp.two_le
    omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hfg
      exact hmonic.ne_zero hfg
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hfg
      exact hmonic.ne_zero hfg
    have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg]
      exact hmonic.leadingCoeff
    have hunit_of_deg0 : ∀ h : ℤ[X], h.natDegree = 0 → IsUnit h.leadingCoeff → IsUnit h := by
      intro h hh_deg hh_lead
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg]
      simpa [Polynomial.leadingCoeff, hh_deg] using hh_lead.map Polynomial.C
    by_cases hf0 : f.natDegree = 0
    · exact Or.inl (hunit_of_deg0 f hf0 (isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlead⟩))
    · by_cases hg0 : g.natDegree = 0
      · exact Or.inr (hunit_of_deg0 g hg0
          (isUnit_iff_exists_inv.mpr ⟨f.leadingCoeff, by rw [mul_comm]; exact hlead⟩))
      · exfalso
        exact not_exists_nonconst_mul_eq_cyclotomic_int hp
          ⟨f, g, Nat.pos_of_ne_zero hf0, Nat.pos_of_ne_zero hg0, hfg.symm⟩

/-- Irreducibility of `Polynomial.cyclotomic p ℚ` for prime `p`, deduced by Gauss's Lemma. -/
theorem irreducible_cyclotomic_prime_rat {p : ℕ} (hp : p.Prime) :
    Irreducible (Polynomial.cyclotomic p ℚ) := by
  have hmonic : (Polynomial.cyclotomic p ℤ).Monic := by
    rw [← geomSum_eq_cyclotomic_prime ℤ hp]
    exact geomSum_monic ℤ hp.pos
  have hmap : (Polynomial.cyclotomic p ℤ).map (Int.castRingHom ℚ) = Polynomial.cyclotomic p ℚ := by
    rw [← geomSum_eq_cyclotomic_prime ℤ hp, ← geomSum_eq_cyclotomic_prime ℚ hp]
    simp [Polynomial.map_sum]
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hmonic.isPrimitive).mp (irreducible_cyclotomic_prime_int hp)

/-! ### Minimal polynomial of $e^{2\pi i / p}$ and equivalent rational relation -/

/-- **Theorem (Gauss)**: for any prime `p`, `Polynomial.cyclotomic p ℚ` is the minimal
polynomial of `Complex.exp (2 * Real.pi * Complex.I / p)` over `ℚ`. -/
theorem minpoly_exp_two_pi_I_div_prime {p : ℕ} (hp : p.Prime) :
    minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / p)) = Polynomial.cyclotomic p ℚ := by
  symm
  have hmonic : (Polynomial.cyclotomic p ℚ).Monic := by
    rw [← geomSum_eq_cyclotomic_prime ℚ hp]
    exact geomSum_monic ℚ hp.pos
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  have haeval : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / p))
      (Polynomial.cyclotomic p ℚ) = 0 := by
    have hmap : Polynomial.cyclotomic p ℂ =
        (Polynomial.cyclotomic p ℚ).map (algebraMap ℚ ℂ) := by
      rw [← geomSum_eq_cyclotomic_prime ℂ hp, ← geomSum_eq_cyclotomic_prime ℚ hp]
      simp [Polynomial.map_sum]
    have hroot : (Polynomial.cyclotomic p ℂ).IsRoot
        (Complex.exp (2 * Real.pi * Complex.I / p)) :=
      (isRoot_cyclotomic_prime_complex_iff hp _).mpr hprim
    rw [Polynomial.IsRoot.def, hmap, ← Polynomial.eval₂_eq_eval_map] at hroot
    exact hroot
  exact minpoly.eq_of_irreducible_of_monic
    (irreducible_cyclotomic_prime_rat hp) haeval hmonic

/-- Geometric-sum phrasing of Theorem (Gauss): `minpoly ℚ (exp (2π i / p)) = ∑ j < p, X ^ j`. -/
theorem minpoly_exp_two_pi_I_div_prime_eq_geomSum {p : ℕ} (hp : p.Prime) :
    minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / p)) =
      ∑ j ∈ Finset.range p, (Polynomial.X : ℚ[X]) ^ j := by
  rw [minpoly_exp_two_pi_I_div_prime hp, geomSum_eq_cyclotomic_prime ℚ hp]

/-- Equivalence between the minimal-polynomial form and the rational linear-relation form of
Theorem (Gauss). -/
theorem gauss_theorem_equiv {p : ℕ} (hp : p.Prime) :
    (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / p)) =
        ∑ j ∈ Finset.range p, (Polynomial.X : ℚ[X]) ^ j) ↔
      (∀ a : Fin p → ℚ,
        (∑ j : Fin p,
          (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) = 0) →
        ∀ i j : Fin p, a i = a j) := by
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  let Φ : ℚ[X] := ∑ j ∈ Finset.range p, (Polynomial.X : ℚ[X]) ^ j
  have hΦ_monic : Φ.Monic := geomSum_monic ℚ hp.pos
  have hΦ_deg : Φ.natDegree = p - 1 := geomSum_natDegree ℚ hp.pos
  have hΦ_ne0 : Φ ≠ 0 := hΦ_monic.ne_zero
  have hprim : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hΦ_aeval : Polynomial.aeval ζ₀ Φ = 0 := by
    have hroot : (Polynomial.cyclotomic p ℂ).IsRoot ζ₀ :=
      (isRoot_cyclotomic_prime_complex_iff hp ζ₀).mpr hprim
    have hmap : Polynomial.cyclotomic p ℂ = Φ.map (algebraMap ℚ ℂ) := by
      rw [← geomSum_eq_cyclotomic_prime ℂ hp]
      simp [Φ, Polynomial.map_sum]
    rw [Polynomial.IsRoot.def, hmap, ← Polynomial.eval₂_eq_eval_map] at hroot
    exact hroot
  constructor
  · intro hmin a hsum
    let g : ℚ[X] := ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
    have hg_coeff : ∀ k : Fin p, g.coeff (k : ℕ) = a k := by
      intro k
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
        simp [hne]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hg_deg : g.natDegree < p := by
      by_cases hg0 : g = 0
      · simpa [hg0] using hp.pos
      · refine (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : m ≠ (j : ℕ) := by omega
        simp [hne]
    have hg_aeval : Polynomial.aeval ζ₀ g = 0 := by
      simp only [g, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        eq_ratCast]
      have hpow : ∀ j : Fin p, ζ₀ ^ (j : ℕ) =
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) := by
        intro j
        simp only [ζ₀, ← Complex.exp_nat_mul]
        congr 1
        ring
      simp_rw [hpow]
      exact hsum
    have hΦ_dvd_g : Φ ∣ g := by
      change (∑ j ∈ Finset.range p, (Polynomial.X : ℚ[X]) ^ j) ∣ g
      rw [← hmin]
      exact minpoly.dvd ℚ ζ₀ hg_aeval
    obtain ⟨q, hq⟩ := hΦ_dvd_g
    have hg_eq : ∃ c : ℚ, g = Polynomial.C c * Φ := by
      by_cases hg0 : g = 0
      · exact ⟨0, by simp [hg0]⟩
      · have hq0 : q ≠ 0 := fun h ↦ hg0 (by simp [hq, h])
        have hdeg_add : g.natDegree = Φ.natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hΦ_ne0 hq0]
        have hq_deg0 : q.natDegree = 0 := by
          have hp2 := hp.two_le
          omega
        refine ⟨q.coeff 0, ?_⟩
        rw [hq, mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
    obtain ⟨c, hc⟩ := hg_eq
    have hcoeff_c : ∀ k : Fin p, a k = c := by
      intro k
      rw [← hg_coeff k, hc, Polynomial.coeff_C_mul]
      have hΦ_coeff : Φ.coeff (k : ℕ) = 1 := by
        simp only [Φ, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (k : ℕ)]
        · simp
        · intro m _ hm
          simp [Ne.symm hm]
        · intro hk
          exact absurd (Finset.mem_range.mpr k.2) hk
      rw [hΦ_coeff, mul_one]
    intro i j
    rw [hcoeff_c i, hcoeff_c j]
  · intro hlin
    let m : ℚ[X] := minpoly ℚ ζ₀
    have hm_dvd : m ∣ Φ := minpoly.dvd ℚ ζ₀ hΦ_aeval
    have hm_ne0 : m ≠ 0 := fun h0 ↦ hΦ_ne0 (zero_dvd_iff.mp (h0 ▸ hm_dvd))
    have hm_deg_le : m.natDegree ≤ p - 1 := by
      rw [← hΦ_deg]
      exact Polynomial.natDegree_le_of_dvd hm_dvd hΦ_ne0
    have hm_deg_lt : m.natDegree < p := lt_of_le_of_lt hm_deg_le (Nat.sub_lt hp.pos Nat.zero_lt_one)
    have hm_repr : m = ∑ j : Fin p, Polynomial.C (m.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      ext k
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k < p
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hj
          have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hk_mem
          exact absurd (Finset.mem_univ _) hk_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hm_deg_lt (not_lt.mp hk))]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : k ≠ (j : ℕ) := by omega
        simp [hne]
    have hm_aeval : Polynomial.aeval ζ₀ m = 0 := minpoly.aeval ℚ ζ₀
    have hm_sum0 :
        ∑ j : Fin p,
          ((m.coeff (j : ℕ) : ℚ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) =
          0 := by
      have hm_ev := hm_aeval
      nth_rw 1 [hm_repr] at hm_ev
      simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        eq_ratCast] at hm_ev
      have hpow : ∀ j : Fin p, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) =
          ζ₀ ^ (j : ℕ) := by
        intro j
        simp only [ζ₀, ← Complex.exp_nat_mul]
        congr 1
        ring
      simpa [hpow] using hm_ev
    have hconst := hlin (fun j ↦ m.coeff (j : ℕ)) hm_sum0
    let c : ℚ := m.coeff 0
    have hm_cΦ : m = Polynomial.C c * Φ := by
      rw [hm_repr]
      have hc_eq : ∀ j : Fin p, m.coeff (j : ℕ) = c := fun j ↦ hconst j ⟨0, hp.pos⟩
      simp_rw [hc_eq, ← Finset.mul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun k ↦ (Polynomial.X : ℚ[X]) ^ k) p
    have hm_monic : m.Monic := minpoly.monic ⟨Φ, hΦ_monic, hΦ_aeval⟩
    have hc1 : c = 1 := by
      have hlead := hm_monic.leadingCoeff
      rw [hm_cΦ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hΦ_monic.leadingCoeff, mul_one] at hlead
      exact hlead
    change m = Φ
    rw [hm_cΦ, hc1, map_one, one_mul]

/-- **Theorem (Gauss), rational linear-relation form**: for prime `p`, if
`∑ j, (a j : ℂ) * Complex.exp (2π i j / p) = 0` with `a : Fin p → ℚ`, then
`a 0 = a 1 = ... = a (p - 1)`. -/
theorem rat_linear_relation_exp_two_pi_I_div_prime {p : ℕ} (hp : p.Prime) (a : Fin p → ℚ)
    (hsum : ∑ j : Fin p,
      (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) = 0) :
    ∀ i j : Fin p, a i = a j :=
  (gauss_theorem_equiv hp).mp (minpoly_exp_two_pi_I_div_prime_eq_geomSum hp) a hsum

/-! ### Non-vacuity witnesses on concrete primes -/

/-- Concrete verification at `p = 2`: `(Matrix.rowCirculant a).det ≡ a 0 ^ 2 + a 1 ^ 2 (mod 2)`
and `minpoly ℚ (-1) = X + 1`. -/
theorem witness_prime_two :
    (∀ a : Fin 2 → ℤ, (2 : ℤ) ∣ (Matrix.rowCirculant a).det - ∑ j : Fin 2, a j ^ 2) ∧
      minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / 2)) = Polynomial.cyclotomic 2 ℚ :=
  ⟨fun a ↦ circulant_det_mod_prime_int Nat.prime_two a,
    minpoly_exp_two_pi_I_div_prime Nat.prime_two⟩

/-- Concrete verification at `p = 3`: `Φ_3 = 1 + t + t^2` is irreducible over `ℤ` and `ℚ` and
equals `minpoly ℚ (exp (2π i / 3))`, and Kronecker's lemma holds at `p = 3`. -/
theorem witness_prime_three :
    Irreducible (Polynomial.cyclotomic 3 ℤ) ∧
      Irreducible (Polynomial.cyclotomic 3 ℚ) ∧
      minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / 3)) = Polynomial.cyclotomic 3 ℚ ∧
      (∀ (f : ℤ[X]) (ζ : ℂ), IsPrimitiveRoot ζ 3 → Polynomial.aeval ζ f = 0 →
        (3 : ℤ) ∣ f.eval 1) :=
  ⟨irreducible_cyclotomic_prime_int Nat.prime_three,
    irreducible_cyclotomic_prime_rat Nat.prime_three,
    minpoly_exp_two_pi_I_div_prime Nat.prime_three,
    fun f _ hζ hr ↦ kronecker_lemma_poly Nat.prime_three f hζ hr⟩

/-- Concrete verification at `p = 5`: `minpoly ℚ (exp (2π i / 5)) = 1 + X + X^2 + X^3 + X^4`
and rational linear relations force constant coefficients. -/
theorem witness_prime_five :
    minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / 5)) =
        ∑ j ∈ Finset.range 5, (Polynomial.X : ℚ[X]) ^ j ∧
      (∀ a : Fin 5 → ℚ,
        (∑ j : Fin 5,
          (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 5) = 0) →
        ∀ i j : Fin 5, a i = a j) :=
  ⟨minpoly_exp_two_pi_I_div_prime_eq_geomSum (by decide),
    rat_linear_relation_exp_two_pi_I_div_prime (by decide)⟩

end Papers.arxiv_2210_15467
