module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13497.Isotopy

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# GCD Identities and Additive Hilbert 90 over Finite Fields (`Lemma lem:gcd`)

Formalization of `Lemma \label{lem:gcd}` and the finite-field additive Hilbert 90 / relative trace
kernel-range characterization used in the proof of `Theorem \label{bluher}` (Section 5) of Faruk
Göloğlu and Lukas Kölsch, *Counting the number of non-isotopic
Taniguchi semifields* (`arXiv:2207.13497`).

## Main declarations

- `gcd_prime_pow_sub_one_prime_pow_sub_one`, `gcd_prime_pow_add_one_prime_pow_sub_one`:
  `Lemma lem:gcd`.
- `frobSubLin`, `frobAddLin`, `relTraceLin`: linearized Frobenius operators and relative trace on
  $\mathbb{F}_{p^m}$.
- `card_ker_frobSubLin`, `range_frobSubLin_eq_ker_relTraceLin`, `card_fiber_relTraceLin`:
  kernel and image cardinalities of $x \mapsto x^{p^k} - x$ and the relative trace.

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Lemma `\label{lem:gcd}`: `gcd_prime_pow_sub_one_prime_pow_sub_one`,
    `gcd_prime_pow_add_one_prime_pow_sub_one`.
  - Section 5: finite-field additive linearized polynomial preliminaries
    for `Theorem \label{bluher}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section GcdIdentities

/-- First part of `Lemma lem:gcd`: `gcd(p^k - 1, p^m - 1) = p^gcd(k, m) - 1`. -/
theorem gcd_prime_pow_sub_one_prime_pow_sub_one (p k m : ℕ) :
    Nat.gcd (p ^ k - 1) (p ^ m - 1) = p ^ Nat.gcd k m - 1 :=
  Nat.pow_sub_one_gcd_pow_sub_one p k m

/-- Second part of `Lemma lem:gcd`:
`gcd(p^k + 1, p^m - 1)` equals `1` if `m / gcd(k, m)` is odd and `p = 2`,
`2` if `m / gcd(k, m)` is odd and `p > 2`, and `p ^ gcd(k, m) + 1` if `m / gcd(k, m)` is even. -/
theorem gcd_prime_pow_add_one_prime_pow_sub_one {p : ℕ} [Fact (Nat.Prime p)] (k m : ℕ) :
    Nat.gcd (p ^ k + 1) (p ^ m - 1) =
      if Even (m / Nat.gcd k m) then p ^ Nat.gcd k m + 1
      else if p = 2 then 1
      else 2 := by
  rw [Nat.gcd_comm, Nat.gcd_pow_sub_one_pow_add_one (Fact.out : Nat.Prime p).pos, Nat.gcd_comm m k]
  simp only [(Fact.out : Nat.Prime p).even_iff]

end GcdIdentities

section AdditiveHilbert90

/-- `ZMod p`-linear map `x ↦ x ^ (p ^ k) - x` on a field `F` of characteristic `p`. -/
def frobSubLin (p k : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [CharP F p]
    [Algebra (ZMod p) F] : F →ₗ[ZMod p] F :=
  frobEnd p F k - LinearMap.id

@[simp, grind =] theorem frobSubLin_apply (p k : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [CharP F p] [Algebra (ZMod p) F] (x : F) :
    frobSubLin p k F x = x ^ (p ^ k) - x := rfl

/-- `ZMod p`-linear map `x ↦ x ^ (p ^ k) + x` on a field `F` of characteristic `p`. -/
def frobAddLin (p k : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [CharP F p]
    [Algebra (ZMod p) F] : F →ₗ[ZMod p] F :=
  frobEnd p F k + LinearMap.id

@[simp, grind =] theorem frobAddLin_apply (p k : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [CharP F p] [Algebra (ZMod p) F] (x : F) :
    frobAddLin p k F x = x ^ (p ^ k) + x := rfl

/-- Relative trace `x ↦ ∑ j ∈ range l, x ^ (p ^ (d * j))` on a field `F` of characteristic `p`. -/
def relTraceLin (p d l : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [CharP F p]
    [Algebra (ZMod p) F] : F →ₗ[ZMod p] F :=
  ∑ j ∈ Finset.range l, frobEnd p F (d * j)

@[simp, grind =] theorem relTraceLin_apply (p d l : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [CharP F p] [Algebra (ZMod p) F] (x : F) :
    relTraceLin p d l F x = ∑ j ∈ Finset.range l, x ^ (p ^ (d * j)) := by
  simp [relTraceLin]

/-- Cardinality of `ker (x ↦ x ^ (p ^ k) - x)` in `F` (`|F| = p ^ m`) is `p ^ gcd(k, m)`. -/
theorem card_ker_frobSubLin {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) (k : ℕ) :
    Nat.card ↥(LinearMap.ker (frobSubLin p k F)) = p ^ Nat.gcd k m := by
  classical
  have hq_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
  have hd_ge1 : 1 ≤ p ^ Nat.gcd k m :=
    Nat.one_le_pow (Nat.gcd k m) p (Fact.out : Nat.Prime p).pos
  let K := (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker
  let eqv : Unit ⊕ ↥K ≃ ↥(LinearMap.ker (frobSubLin p k F)) :=
    { toFun := fun o ↦ match o with
        | Sum.inl () => ⟨0, by simp⟩
        | Sum.inr u => ⟨(u.1 : F), by
            rw [LinearMap.mem_ker, frobSubLin_apply, sub_eq_zero]
            have h1 : (u.1 : F) ^ (p ^ k - 1) = 1 := congrArg Units.val u.2
            rw [← Nat.sub_add_cancel hq_ge1, pow_add, pow_one, h1, one_mul]⟩
      invFun := fun x ↦ if hx : (x : F) = 0 then Sum.inl () else
        Sum.inr ⟨Units.mk0 (x : F) hx, by
          ext
          simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
          have h1 : (x : F) ^ (p ^ k) = (x : F) := sub_eq_zero.mp x.2
          apply mul_right_cancel₀ hx
          rw [(pow_succ (x : F) (p ^ k - 1)).symm, Nat.sub_add_cancel hq_ge1, one_mul, h1]⟩
      left_inv := fun o ↦ by
        rcases o with ⟨⟩ | u
        · simp
        · simp
      right_inv := fun x ↦ by
        by_cases hx : (x : F) = 0
        · exact Subtype.ext (by simp [hx])
        · exact Subtype.ext (by simp [hx]) }
  rw [← Nat.card_congr eqv, Nat.card_sum, Nat.card_unique, card_powMonoidHom_units_ker, hcard,
    Nat.gcd_comm (p ^ m - 1), gcd_prime_pow_sub_one_prime_pow_sub_one, add_comm,
    Nat.sub_add_cancel hd_ge1]

/-- Additive Hilbert 90 over finite fields: for `d = gcd(k, m)` and `l = m / d`,
`range (x ↦ x ^ (p ^ k) - x) = ker (relTrace d l)`, and `relTrace d l` maps onto
`ker (x ↦ x ^ (p ^ d) - x)` with fibers of cardinality `p ^ (m - d)`. -/
theorem range_frobSubLin_eq_ker_relTraceLin {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m) (k : ℕ) (hk : 0 < k) :
    LinearMap.range (frobSubLin p k F) =
      LinearMap.ker (relTraceLin p (Nat.gcd k m) (m / Nat.gcd k m) F) := by
  classical
  let d := Nat.gcd k m
  let l := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
  have hl_pos : 0 < l := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right k m)) hd_pos
  have hdl : d * l = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_left k m
  have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by
    rw [← hcard]; exact FiniteField.pow_card z
  have hle : LinearMap.range (frobSubLin p k F) ≤ LinearMap.ker (relTraceLin p d l F) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, relTraceLin_apply, frobSubLin_apply]
    have hcomp : ∀ r : ℕ, relTraceLin p d l F (x ^ (p ^ (d * r)) - x) = 0 := by
      intro r
      induction r with
      | zero =>
        simp only [relTraceLin_apply, mul_zero, pow_zero, pow_one, sub_self]
        exact Finset.sum_eq_zero fun j _ ↦
          zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
      | succ r ih =>
        have hstep : relTraceLin p d l F (x ^ (p ^ (d * (r + 1))) - x ^ (p ^ (d * r))) = 0 := by
          rw [relTraceLin_apply]
          simp only [sub_pow_char_pow, ← pow_mul, ← pow_add]
          have h1 : ∑ j ∈ Finset.range l,
              (x ^ (p ^ (d * (r + 1) + d * j)) - x ^ (p ^ (d * r + d * j))) =
              ∑ j ∈ Finset.range l,
                (x ^ (p ^ (d * (r + (j + 1)))) - x ^ (p ^ (d * (r + j)))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show d * (r + 1) + d * j = d * (r + (j + 1)) by ring,
              show d * r + d * j = d * (r + j) by ring]
          rw [h1, Finset.sum_range_sub (fun j ↦ x ^ (p ^ (d * (r + j)))) l]
          have hexp : d * (r + l) = m + d * r := by rw [mul_add, hdl]; ring
          rw [hexp, pow_add, pow_mul, hpow_m]
          simp
        have hsplit : x ^ (p ^ (d * (r + 1))) - x =
            (x ^ (p ^ (d * (r + 1))) - x ^ (p ^ (d * r))) + (x ^ (p ^ (d * r)) - x) := by ring
        rw [hsplit, map_add, hstep, ih, add_zero]
    rw [← relTraceLin_apply]
    convert hcomp k' using 2
    rw [hk']
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hrk := LinearMap.finrank_range_add_finrank_ker (frobSubLin p k F)
  have hker_card : Nat.card ↥(LinearMap.ker (frobSubLin p k F)) = p ^ d :=
    card_ker_frobSubLin F hcard k
  have hF_card : Nat.card F = p ^ m := by rw [Nat.card_eq_fintype_card, hcard]
  have hZ_card : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hfin_ker : Module.finrank (ZMod p) (LinearMap.ker (frobSubLin p k F)) = d := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (frobSubLin p k F))
    rw [hZ_card, hker_card] at hc
    exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
  have hfin_F : Module.finrank (ZMod p) F = m := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [hZ_card, hF_card] at hc
    exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
  rw [hfin_ker, hfin_F] at hrk
  have hfin_rng : Module.finrank (ZMod p) (LinearMap.range (frobSubLin p k F)) = m - d := by omega
  have hfin_ker_tr : Module.finrank (ZMod p) (LinearMap.ker (relTraceLin p d l F)) ≤ m - d := by
    have hc_le : Nat.card ↥(LinearMap.ker (relTraceLin p d l F)) ≤ p ^ (m - d) := by
      let P : Polynomial F := ∑ j ∈ Finset.range l, Polynomial.X ^ (p ^ (d * j))
      have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial F) (n : ℕ),
          (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
        intro s f n
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial F) (x : F),
          (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := by
        intro s f x
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hP_ne : P ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun q : Polynomial F ↦ q.coeff (p ^ (d * (l - 1)))) h0
        dsimp [P] at hcoeff
        rw [hcoeff_sum] at hcoeff
        simp only [Polynomial.coeff_X_pow] at hcoeff
        rw [Finset.sum_eq_single (l - 1)] at hcoeff
        · simp at hcoeff
        · intro j _ hne
          have hneq_pow : p ^ (d * j) ≠ p ^ (d * (l - 1)) := fun h ↦
            hne (Nat.eq_of_mul_eq_mul_left hd_pos
              (Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le h))
          simp [hneq_pow.symm]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      have hdeg : P.natDegree ≤ p ^ (m - d) := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
        have hlt : j < l := Finset.mem_range.mp hj
        have hexp : d * j ≤ m - d := by
          have h1 : d * (j + 1) ≤ d * l := Nat.mul_le_mul_left d (by omega)
          rw [mul_add, mul_one, hdl] at h1
          omega
        exact le_trans (Polynomial.natDegree_X_pow_le _)
          (Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hexp)
      have hroots : ∀ x : LinearMap.ker (relTraceLin p d l F), (x : F) ∈ P.roots := by
        intro x
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        have hx := x.2
        rw [LinearMap.mem_ker, relTraceLin_apply] at hx
        dsimp [P]
        rw [heval_sum]
        simpa using hx
      let fs : Finset F :=
        Finset.univ.filter (fun x : F ↦ x ∈ LinearMap.ker (relTraceLin p d l F))
      have heqv : ↥(LinearMap.ker (relTraceLin p d l F)) ≃ ↥fs :=
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hsub : fs ⊆ P.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset]
        exact hroots ⟨x, (Finset.mem_filter.mp hx).2⟩
      calc
        Nat.card ↥(LinearMap.ker (relTraceLin p d l F))
          = Nat.card ↥fs := Nat.card_congr heqv
        _ = fs.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ p ^ (m - d) := hdeg
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := LinearMap.ker (relTraceLin p d l F))
    rw [hZ_card] at hc
    rw [hc] at hc_le
    exact (Nat.pow_le_pow_iff_right (Fact.out : Nat.Prime p).two_le).mp hc_le
  have hle_rk := Submodule.finrank_mono hle
  change Module.finrank (ZMod p) (LinearMap.range (frobSubLin p k F)) =
    Module.finrank (ZMod p) (LinearMap.ker (relTraceLin p d l F))
  omega

/-- Number of elements `x : F` (`|F| = p ^ m`) with `relTraceLin p d l F x = c` is `p ^ (m - d)`
whenever `c ∈ LinearMap.ker (frobSubLin p d F)`. -/
theorem card_fiber_relTraceLin {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (k : ℕ) (hk : 0 < k) (c : F)
    (hc : c ∈ LinearMap.ker (frobSubLin p (Nat.gcd k m) F)) :
    (Finset.univ.filter (fun x : F ↦
      relTraceLin p (Nat.gcd k m) (m / Nat.gcd k m) F x = c)).card = p ^ (m - Nat.gcd k m) := by
  let d := Nat.gcd k m
  let l := m / d
  have hZ_card : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hker_tr_card : Nat.card ↥(LinearMap.ker (relTraceLin p d l F)) = p ^ (m - d) := by
    rw [← range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk]
    have hrk := LinearMap.finrank_range_add_finrank_ker (frobSubLin p k F)
    have hker_card : Nat.card ↥(LinearMap.ker (frobSubLin p k F)) = p ^ d :=
      card_ker_frobSubLin F hcard k
    have hfin_ker : Module.finrank (ZMod p) (LinearMap.ker (frobSubLin p k F)) = d := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p)
        (V := LinearMap.ker (frobSubLin p k F))
      rw [hZ_card, hker_card] at hc
      exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
    have hfin_F : Module.finrank (ZMod p) F = m := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
      rw [hZ_card, Nat.card_eq_fintype_card, hcard] at hc
      exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
    rw [hfin_ker, hfin_F] at hrk
    have hfin_rng : Module.finrank (ZMod p) (LinearMap.range (frobSubLin p k F)) = m - d := by
      omega
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := LinearMap.range (frobSubLin p k F))
    rw [hZ_card, hfin_rng] at hc
    exact hc
  have hle_ker_d : LinearMap.range (relTraceLin p d l F) ≤ LinearMap.ker (frobSubLin p d F) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, frobSubLin_apply, relTraceLin_apply]
    have hdl : d * l = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
    have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by
      rw [← hcard]; exact FiniteField.pow_card z
    simp only [sum_pow_char_pow, ← pow_mul, ← pow_add]
    have h1 : ∑ j ∈ Finset.range l, x ^ (p ^ (d * j + d)) =
        ∑ j ∈ Finset.range l, x ^ (p ^ (d * (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_add, mul_one]
    rw [h1, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ x ^ (p ^ (d * j))) l, hdl, hpow_m,
      mul_zero, pow_zero, pow_one, sub_self]
    simp
  have hrng_eq : LinearMap.range (relTraceLin p d l F) = LinearMap.ker (frobSubLin p d F) := by
    refine Submodule.eq_of_le_of_finrank_eq hle_ker_d ?_
    have hrk := LinearMap.finrank_range_add_finrank_ker (relTraceLin p d l F)
    have hfin_ker : Module.finrank (ZMod p) (LinearMap.ker (relTraceLin p d l F)) = m - d := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p)
        (V := LinearMap.ker (relTraceLin p d l F))
      rw [hZ_card, hker_tr_card] at hc
      exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
    have hfin_F : Module.finrank (ZMod p) F = m := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
      rw [hZ_card, Nat.card_eq_fintype_card, hcard] at hc
      exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
    have hker_d_card : Nat.card ↥(LinearMap.ker (frobSubLin p d F)) = p ^ d := by
      rw [card_ker_frobSubLin F hcard d, Nat.gcd_eq_left (Nat.gcd_dvd_right k m)]
    have hfin_ker_d : Module.finrank (ZMod p) (LinearMap.ker (frobSubLin p d F)) = d := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p)
        (V := LinearMap.ker (frobSubLin p d F))
      rw [hZ_card, hker_d_card] at hc
      exact Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hc.symm
    have hd_le_m : d ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right k m)
    rw [hfin_ker, hfin_F] at hrk
    rw [hfin_ker_d]
    omega
  rw [← hrng_eq] at hc
  rcases hc with ⟨x₀, rfl⟩
  let eqv : ↥(LinearMap.ker (relTraceLin p d l F)) ≃
      {x : F // relTraceLin p d l F x = relTraceLin p d l F x₀} :=
    { toFun := fun z ↦ ⟨x₀ + z.1, by
        rw [map_add, LinearMap.mem_ker.mp z.2, add_zero]⟩
      invFun := fun y ↦ ⟨y.1 - x₀, by
        rw [LinearMap.mem_ker, map_sub, y.2, sub_self]⟩
      left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left x₀ z.1)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel x₀ y.1) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv, hker_tr_card]

end AdditiveHilbert90

end Papers.arxiv_2207_13497
