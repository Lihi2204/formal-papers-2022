module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernanda D. de Melo Hernández, Cesar A.
   Hernández Melo, Horacio Tapia-Recillas, "About quadratic residues in a class of rings",
   arXiv:2207.04002 (v1), https://arxiv.org/abs/2207.04002v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04002.BasicFacts
public import PaperLib.RingTheory.Nilpotent.IdealChain

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Main Lifting Theorems for CNC Ideal Chains

This module formalizes Section 3 ("Main results") of Fernanda D. de Melo Hernández, César A.
Hernández Melo, and Horacio Tapia-Recillas, *About quadratic residues in a class of rings*
(`arXiv:2207.04002v1`), working over the canonical `PaperLib` carriers
`Ideal.nilpotencyClass`, `Ideal.relNilpotencyClass`, `Ideal.relChar`, `Ideal.IsNilChain`,
`Ideal.IsCNCChain`, `Ideal.chainCharProd`, `Ring.quadResUnits`, and `Ring.sqSolutions` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04002.potencia_part1`,
  `Papers.arxiv_2207_04002.potencia_part1_of_pow_eq_bot`,
  `Papers.arxiv_2207_04002.potenciaMap`,
  `Papers.arxiv_2207_04002.potenciaMap_mk`,
  `Papers.arxiv_2207_04002.potenciaMap_mul`,
  `Papers.arxiv_2207_04002.potencia_part3`,
  `Papers.arxiv_2207_04002.potencia_part3_isSquare`:
  prime-power binomial congruences, the multiplicative Frobenius-type power lift map
  `R ⧸ N →* R`, and square lifting.
* `Papers.arxiv_2207_04002.cnc_nilpotency_quotient_iff`,
  `Papers.arxiv_2207_04002.cnc_nilpotencyClass_quotient_eq`,
  `Papers.arxiv_2207_04002.cnc_char_quotient_iff`:
  quotient-ideal restatements of the nilpotency and characteristic conditions of
  `Ideal.IsCNCChain`.
* `Papers.arxiv_2207_04002.stepLiftHom`,
  `Papers.arxiv_2207_04002.stepLiftHom_def`,
  `Papers.arxiv_2207_04002.stepLiftHom_mk`,
  `Papers.arxiv_2207_04002.chainPrefixCharProd`,
  `Papers.arxiv_2207_04002.chainPrefixCharProd_def`,
  `Papers.arxiv_2207_04002.prefixLiftHom`,
  `Papers.arxiv_2207_04002.prefixLiftHom_mk`,
  `Papers.arxiv_2207_04002.chainLiftHom`,
  `Papers.arxiv_2207_04002.chainLiftHom_mk`,
  `Papers.arxiv_2207_04002.idemGeral`,
  `Papers.arxiv_2207_04002.idemGeral_isSquare`,
  `Papers.arxiv_2207_04002.idemGeral_remark_step`,
  `Papers.arxiv_2207_04002.idemGeral_remark_comp`:
  step-by-step multiplicative quotient homomorphisms, global square lifting along a CNC ideal
  chain, and the Remark (`obs`).
* `Papers.arxiv_2207_04002.idemGeralSeg_part1`,
  `Papers.arxiv_2207_04002.idemGeralSeg_part2`,
  `Papers.arxiv_2207_04002.idemGeralSeg_part3`,
  `Papers.arxiv_2207_04002.idemGeralSeg_part4_quotient`,
  `Papers.arxiv_2207_04002.idemGeralSeg_part4`:
  lifting of invertible quadratic residues, cardinality formulas, solution-count preservation,
  and constant-fiber unit-count identities along a nil ideal chain.
* `Papers.arxiv_2207_04002.potencia_nondegenerate_witness`,
  `Papers.arxiv_2207_04002.idemGeral_and_seg_nondegenerate_witness`:
  unconditional non-degenerate joint-hypothesis witnesses for `\label{potencia}` on `ZMod 27`
  and for `\label{IdemGeral}` and `\label{IdemGeralSeg}` on `ZMod 125`.

## Source correspondence

* `main.tex` (`arXiv:2207.04002v1`), Section 3 ("Main results",
  lines 323–517):
  * Proposition `\label{potencia}`.
  * Definition `\label{PosLiftIde}` and items
    `a.`, `b.`.
  * Theorem `\label{IdemGeral}` and following Remark (`obs`).
  * Theorem `\label{IdemGeralSeg}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04002

/-! ### Prime-Power Binomial Congruence and Multiplicative Power Lift Map -/

section PowerLift

variable {R : Type*} [CommRing R]

private lemma add_pow_prime_eq_of_pow_eq_bot {N : Ideal R} {t p : ℕ} (hN : N ^ t = ⊥)
    (hp : p.Prime) (htp : t ≤ p) {n : R} (hn : n ∈ N) (a : R) :
    ∃ r : R, (a + n) ^ p = a ^ p + (p : R) * n * r := by
  let f : ℕ → R := fun j ↦
    if j + 1 < t then n ^ j * a ^ (p - (j + 1)) * ((p.choose (j + 1) / p : ℕ) : R) else 0
  refine ⟨∑ j ∈ Finset.range p, f j, ?_⟩
  rw [add_comm a n, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  rw [add_comm _ (a ^ p), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j < p := Finset.mem_range.mp hj
  dsimp only [f]
  split_ifs with hjt
  · have hdvd : p ∣ p.choose (j + 1) :=
      Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero j) (by omega)
    have hchoose : (p.choose (j + 1) : R) = (p : R) * ((p.choose (j + 1) / p : ℕ) : R) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
      rw [Nat.cast_mul]
    rw [pow_succ' n j, hchoose]
    ring
  · have hmem : n ^ (j + 1) ∈ (⊥ : Ideal R) := by
      rw [← hN]
      exact Ideal.pow_le_pow_right (by omega : t ≤ j + 1) (Ideal.pow_mem_pow hn (j + 1))
    rw [Ideal.mem_bot.mp hmem, zero_mul, zero_mul, mul_zero]

private lemma add_pow_list_prod_sub_eq {N : Ideal R} {t : ℕ} (hN : N ^ t = ⊥) :
    ∀ l : List ℕ, (∀ p ∈ l, p.Prime ∧ t ≤ p) →
      ∀ {n : R}, n ∈ N → ∀ a : R,
        ∃ z ∈ N, (a + n) ^ l.prod = a ^ l.prod + l.prod • z
  | [], _, n, hn, a => by
    refine ⟨n, hn, ?_⟩
    simp
  | p :: l, hl, n, hn, a => by
    obtain ⟨hp, htp⟩ := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q.Prime ∧ t ≤ q := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    obtain ⟨z', hz', ih⟩ := add_pow_list_prod_sub_eq hN l hl' hn a
    set m := l.prod
    have hmz' : m • z' ∈ N := N.nsmul_mem hz' m
    obtain ⟨r, hr⟩ := add_pow_prime_eq_of_pow_eq_bot hN hp htp hmz' (a ^ m)
    refine ⟨z' * r, N.mul_mem_right r hz', ?_⟩
    rw [List.prod_cons, mul_comm p m, pow_mul, ih, hr, ← pow_mul, mul_comm m p]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring

private lemma pow_eq_of_sub_mem_of_pow_eq_bot {N : Ideal R} {t s : ℕ}
    (hN : N ^ t = ⊥) (hs : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) {x y : R} (hxy : x - y ∈ N) :
    x ^ s = y ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · have hl : ∀ p ∈ Nat.primeFactorsList s, p.Prime ∧ t ≤ p := fun p hmem ↦
      ⟨Nat.prime_of_mem_primeFactorsList hmem,
        hp p (Nat.prime_of_mem_primeFactorsList hmem) (Nat.dvd_of_mem_primeFactorsList hmem)⟩
    obtain ⟨z, hz, heq⟩ := add_pow_list_prod_sub_eq hN (Nat.primeFactorsList s) hl hxy y
    rw [Nat.prod_primeFactorsList hs_pos.ne', add_sub_cancel, hs z hz, add_zero] at heq
    exact heq

private def powLiftHomOfPowEqBot (N : Ideal R) {t s : ℕ}
    (hN : N ^ t = ⊥) (hs : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) :
    (R ⧸ N) →* R where
  toFun x := Quotient.liftOn' x (fun r : R ↦ r ^ s) fun _ _ hab ↦
    pow_eq_of_sub_mem_of_pow_eq_bot hN hs hp ((Submodule.Quotient.eq N).mp (Quotient.sound hab))
  map_one' := one_pow s
  map_mul' x y :=
    Quotient.inductionOn₂' x y fun a b ↦ mul_pow a b s

/-- Prime-power binomial congruence modulo a nilpotent ideal `N` with `N ^ t = ⊥` and `2 ≤ t`:
for every prime `p ≥ t`, `n ∈ N`, and `a : R`, there exists `r : R` such that
`(a + n) ^ p = a ^ p + (p : R) * n * r`. -/
theorem potencia_part1_of_pow_eq_bot {N : Ideal R} {t : ℕ} (hN : N ^ t = ⊥) (ht : 2 ≤ t)
    {p : ℕ} (hp : p.Prime) (htp : t ≤ p) {n : R} (hn : n ∈ N) (a : R) :
    ∃ r : R, (a + n) ^ p = a ^ p + (p : R) * n * r := by
  have h1t : 1 < t := Nat.lt_of_lt_of_le Nat.one_lt_two ht
  let g : ℕ → R := fun j ↦
    n ^ (j - 1) * a ^ (p - j) * ((p.choose j / p : ℕ) : R)
  refine ⟨a ^ (p - 1) + ∑ j ∈ Finset.Ico 2 t, g j, ?_⟩
  rw [add_comm a n, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  have hsplit :
      Finset.Ico 1 (p + 1) = Finset.Ico 1 t ∪ Finset.Ico t (p + 1) :=
    (Finset.Ico_union_Ico_eq_Ico h1t.le (Nat.le_succ_of_le htp)).symm
  have hdisj : Disjoint (Finset.Ico 1 t) (Finset.Ico t (p + 1)) :=
    Finset.Ico_disjoint_Ico_consecutive 1 t (p + 1)
  have htail :
      ∑ j ∈ Finset.Ico t (p + 1), n ^ j * a ^ (p - j) * (p.choose j : R) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjt : t ≤ j := (Finset.mem_Ico.mp hj).1
    have hmem : n ^ j ∈ (⊥ : Ideal R) := by
      rw [← hN]
      exact Ideal.pow_le_pow_right hjt (Ideal.pow_mem_pow hn j)
    rw [Ideal.mem_bot.mp hmem, zero_mul, zero_mul]
  rw [hsplit, Finset.sum_union hdisj, htail, add_zero, Finset.sum_eq_sum_Ico_succ_bot h1t]
  simp only [pow_one, Nat.choose_one_right]
  have hmid :
      ∑ j ∈ Finset.Ico 2 t, n ^ j * a ^ (p - j) * (p.choose j : R) =
        (p : R) * n * ∑ j ∈ Finset.Ico 2 t, g j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hj_pos : 0 < j := by omega
    have hjp : j < p := by omega
    have hdvd : p ∣ p.choose j :=
      Nat.Prime.dvd_choose_self hp hj_pos.ne' hjp
    have hchoose : (p.choose j : R) = (p : R) * ((p.choose j / p : ℕ) : R) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
      rw [Nat.cast_mul]
    have hpow : n ^ j = n * n ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), pow_succ']
    dsimp only [g]
    rw [hpow, hchoose]
    ring
  rw [hmid]
  ring

/-- Prime-power binomial congruence modulo a nilpotent ideal `N` of nilpotency index `t ≥ 2`:
for every prime `p ≥ t`, `n ∈ N`, and `a : R`, there exists `r : R` such that
`(a + n) ^ p = a ^ p + (p : R) * n * r`. -/
theorem potencia_part1 {N : Ideal R} {t : ℕ} (hN : N.nilpotencyClass = t)
    (hN_nil : IsNilpotent N) (ht : 2 ≤ t) {p : ℕ} (hp : p.Prime) (htp : t ≤ p)
    {n : R} (hn : n ∈ N) (a : R) :
    ∃ r : R, (a + n) ^ p = a ^ p + (p : R) * n * r :=
  potencia_part1_of_pow_eq_bot (hN ▸ Ideal.pow_nilpotencyClass hN_nil) ht hp htp hn a

/-- The multiplicative Frobenius-type power lift map `R ⧸ N →* R` sending
`Ideal.Quotient.mk N x ↦ x ^ s` when `N` is nilpotent of nilpotency index `t`,
`∀ x ∈ N, s • x = 0`, and every prime factor `p` of `s` satisfies `t ≤ p` (strictly
generalizing the paper's assumptions `2 ≤ t` and `1 < s`). -/
def potenciaMap (N : Ideal R) {t s : ℕ} (hN : N.nilpotencyClass = t)
    (hN_nil : IsNilpotent N) (hsN : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) :
    (R ⧸ N) →* R :=
  powLiftHomOfPowEqBot N (hN ▸ Ideal.pow_nilpotencyClass hN_nil) hsN hp

/-- Evaluation of `potenciaMap` on a residue class `Ideal.Quotient.mk N x`. -/
@[simp]
theorem potenciaMap_mk (N : Ideal R) {t s : ℕ} (hN : N.nilpotencyClass = t)
    (hN_nil : IsNilpotent N) (hsN : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) (x : R) :
    potenciaMap N hN hN_nil hsN hp (Ideal.Quotient.mk N x) = x ^ s := by
  rfl

/-- Multiplicativity of `potenciaMap` on quotient classes. -/
theorem potenciaMap_mul (N : Ideal R) {t s : ℕ} (hN : N.nilpotencyClass = t)
    (hN_nil : IsNilpotent N) (hsN : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) (u v : R ⧸ N) :
    potenciaMap N hN hN_nil hsN hp (u * v) =
      potenciaMap N hN hN_nil hsN hp u * potenciaMap N hN hN_nil hsN hp v :=
  map_mul _ u v

/-- Square lifting modulo a nilpotent ideal `N` of nilpotency index `t`: if
`(Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a`, then `(g ^ s) ^ 2 = a ^ s` in `R`. -/
theorem potencia_part3 (N : Ideal R) {t s : ℕ} (hN : N.nilpotencyClass = t)
    (hN_nil : IsNilpotent N) (hsN : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) {g a : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a) :
    (g ^ s) ^ 2 = a ^ s := by
  have h := congrArg (potenciaMap N hN hN_nil hsN hp) hga
  simpa only [map_pow, potenciaMap_mk, ← pow_mul, mul_comm 2 s] using h

/-- If `Ideal.Quotient.mk N a` is a square in `R ⧸ N`, then `a ^ s` is a square in `R` under the
hypotheses of `potenciaMap`. -/
theorem potencia_part3_isSquare (N : Ideal R) {t s : ℕ} (hN : N.nilpotencyClass = t)
    (hN_nil : IsNilpotent N) (hsN : ∀ x ∈ N, s • x = 0)
    (hp : ∀ p, p.Prime → p ∣ s → t ≤ p) {a : R}
    (ha : IsSquare (Ideal.Quotient.mk N a)) :
    IsSquare (a ^ s) := by
  obtain ⟨q, hq⟩ := ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← sq] at hq
  exact ⟨g ^ s, by rw [← sq, potencia_part3 N hN hN_nil hsN hp hq.symm]⟩

end PowerLift

/-! ### The CNC-Condition and Quotient Restatements -/

section CNCCondition

/-- Quotient characterization of the nilpotency condition (item a):
`(N_i.map (Ideal.Quotient.mk N_{i+1})) ^ t = ⊥` in `R ⧸ N_{i+1}` if and only if
`N_i ^ t ≤ N_{i+1}`. -/
theorem cnc_nilpotency_quotient_iff {R : Type*} [CommRing R] {k : ℕ}
    (N : Fin k → Ideal R) (i : Fin (k - 1)) (t : ℕ) :
    (N ⟨i.1, by omega⟩ ^ t ≤ N ⟨i.1 + 1, by omega⟩) ↔
      ((N ⟨i.1, by omega⟩).map (Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩))) ^ t = ⊥ :=
  (Ideal.pow_map_quotient_eq_bot_iff _ _ t).symm

/-- Equality of nilpotency indices: the nilpotency class of the quotient ideal
`N_i.map (Ideal.Quotient.mk N_{i+1})` in `R ⧸ N_{i+1}` equals the relative nilpotency index
`Ideal.relNilpotencyClass N_i N_{i+1}` whenever `¬ N_i ≤ N_{i+1}`. -/
theorem cnc_nilpotencyClass_quotient_eq {R : Type*} [CommRing R] {k : ℕ}
    (N : Fin k → Ideal R) (i : Fin (k - 1))
    (hne : ¬ N ⟨i.1, by omega⟩ ≤ N ⟨i.1 + 1, by omega⟩) :
    ((N ⟨i.1, by omega⟩).map (Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩))).nilpotencyClass =
      Ideal.relNilpotencyClass (N ⟨i.1, by omega⟩) (N ⟨i.1 + 1, by omega⟩) := by
  rw [Ideal.nilpotencyClass_def, Ideal.relNilpotencyClass_def]
  refine congrArg sInf (Set.ext fun t ↦ ?_)
  simp only [Set.mem_ofPred_eq, Ideal.pow_map_quotient_eq_bot_iff]
  constructor
  · intro hpow
    have h2 : 2 ≤ t := by
      by_contra ht
      rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
      · rw [pow_zero, Ideal.one_eq_top] at hpow
        exact hne (le_top.trans hpow)
      · rw [pow_one] at hpow
        exact hne hpow
    exact ⟨h2, hpow⟩
  · exact And.right

/-- Quotient characterization of the characteristic condition (item b):
`∀ x ∈ N_i, s • x ∈ N_{i+1}` if and only if
`∀ y ∈ N_i.map (Ideal.Quotient.mk N_{i+1}), s • y = 0` in `R ⧸ N_{i+1}`. -/
theorem cnc_char_quotient_iff {R : Type*} [Ring R] {k : ℕ} (N : Fin k → Ideal R)
    [∀ j, (N j).IsTwoSided] (i : Fin (k - 1)) (s : ℕ) :
    (∀ x ∈ N ⟨i.1, by omega⟩, s • x ∈ N ⟨i.1 + 1, by omega⟩) ↔
      ∀ y : R ⧸ N ⟨i.1 + 1, by omega⟩,
        y ∈ (N ⟨i.1, by omega⟩).map (Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩)) → s • y = 0 :=
  (Ideal.nsmul_map_quotient_eq_zero_iff _ _ s).symm

end CNCCondition

/-! ### Global CNC Lifting (`IdemGeral`) and Stepwise Quotient Chain (Remark) -/

section IdemGeral

variable {R : Type*} [CommRing R]

/-- Step-by-step multiplicative lift homomorphism
`(R ⧸ N ⟨i.1, _⟩) →* (R ⧸ N ⟨i.1 + 1, _⟩)` sending `x + N_i ↦ x ^ s_i + N_{i + 1}` with
`s_i = Ideal.relChar N_i N_{i + 1}` along a CNC ideal chain `N`. -/
noncomputable def stepLiftHom {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N)
    (i : Fin (k - 1)) :
    (R ⧸ N ⟨i.1, by omega⟩) →* (R ⧸ N ⟨i.1 + 1, by omega⟩) :=
  (powLiftHomOfPowEqBot
      ((N ⟨i.1, by omega⟩).map (Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩)))
      (t := Ideal.relNilpotencyClass (N ⟨i.1, by omega⟩) (N ⟨i.1 + 1, by omega⟩))
      (s := Ideal.relChar (N ⟨i.1, by omega⟩) (N ⟨i.1 + 1, by omega⟩))
      ((Ideal.pow_map_quotient_eq_bot_iff _ _ _).mpr
        (Ideal.pow_relNilpotencyClass_le
          ((Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).2.2.2 i)))
      (fun y hy ↦
        (Ideal.nsmul_map_quotient_eq_zero_iff _ _ _).mpr
          (Ideal.relChar_smul_mem ⟨((Ideal.isCNCChain_iff.mp hN).2 i).choose,
            ((Ideal.isCNCChain_iff.mp hN).2 i).choose_spec.1,
            ((Ideal.isCNCChain_iff.mp hN).2 i).choose_spec.2.1⟩) y hy)
      (fun p hp hdvd ↦
        Ideal.relNilpotencyClass_le_of_dvd_relChar
          ((Ideal.isCNCChain_iff.mp hN).2 i).choose_spec.2.1
          ((Ideal.isCNCChain_iff.mp hN).2 i).choose_spec.2.2 hp hdvd)).comp
    (DoubleQuot.quotQuotEquivQuotOfLE
      ((Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).2.2.1 i)).symm.toMonoidHom

/-- Definitional characterization of `stepLiftHom` via quotient representatives. -/
theorem stepLiftHom_def {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N)
    (i : Fin (k - 1)) :
    ∀ x : R,
      stepLiftHom hN i (Ideal.Quotient.mk (N ⟨i.1, by omega⟩) x) =
        Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩)
          (x ^ Ideal.relChar (N ⟨i.1, by omega⟩) (N ⟨i.1 + 1, by omega⟩)) := by
  intro x
  unfold stepLiftHom
  rw [MonoidHom.comp_apply]
  have hmk :
      (DoubleQuot.quotQuotEquivQuotOfLE
          ((Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).2.2.1 i)).symm.toMonoidHom
          (Ideal.Quotient.mk (N ⟨i.1, by omega⟩) x) =
        DoubleQuot.quotQuotMk (N ⟨i.1 + 1, by omega⟩) (N ⟨i.1, by omega⟩) x :=
    DoubleQuot.quotQuotEquivQuotOfLE_symm_mk x _
  rw [hmk]
  change (Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩) x) ^
      Ideal.relChar (N ⟨i.1, by omega⟩) (N ⟨i.1 + 1, by omega⟩) = _
  rw [map_pow]

/-- Evaluation of `stepLiftHom` on a residue class `Ideal.Quotient.mk (N ⟨i.1, _⟩) x`. -/
@[simp]
theorem stepLiftHom_mk {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N)
    (i : Fin (k - 1)) (x : R) :
    stepLiftHom hN i (Ideal.Quotient.mk (N ⟨i.1, by omega⟩) x) =
      Ideal.Quotient.mk (N ⟨i.1 + 1, by omega⟩)
        (x ^ Ideal.relChar (N ⟨i.1, by omega⟩) (N ⟨i.1 + 1, by omega⟩)) :=
  stepLiftHom_def hN i x

/-- Prefix product `∏ j : Fin (k - 1) with j.1 < m.1, relChar N_j N_{j+1}` for the intermediate
steps of `IdemGeral` and the following Remark. -/
noncomputable def chainPrefixCharProd {k : ℕ} (N : Fin k → Ideal R) (m : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 < m.1),
    Ideal.relChar (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)

/-- Definitional expansion of `chainPrefixCharProd`. -/
theorem chainPrefixCharProd_def {k : ℕ} (N : Fin k → Ideal R) (m : Fin k) :
    chainPrefixCharProd N m =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 < m.1),
        Ideal.relChar (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
  rfl

private lemma chainPrefixCharProd_zero {k : ℕ} (N : Fin k → Ideal R) (hk : 0 < k) :
    chainPrefixCharProd N ⟨0, hk⟩ = 1 := by
  simp [chainPrefixCharProd]

private lemma chainPrefixCharProd_succ {k : ℕ} (N : Fin k → Ideal R) {m : ℕ} (hm : m < k - 1) :
    chainPrefixCharProd N ⟨m + 1, by omega⟩ =
      chainPrefixCharProd N ⟨m, by omega⟩ *
        Ideal.relChar (N ⟨m, by omega⟩) (N ⟨m + 1, by omega⟩) := by
  let jm : Fin (k - 1) := ⟨m, hm⟩
  have hfilt :
      Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 < m + 1) =
        insert jm (Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 < m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
    omega
  have hnot : jm ∉ Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 < m) := by
    simp [jm]
  rw [chainPrefixCharProd_def, hfilt, Finset.prod_insert hnot, mul_comm]
  rfl

private lemma chainPrefixCharProd_last {k : ℕ} (N : Fin k → Ideal R) (hk : 0 < k) :
    chainPrefixCharProd N ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = Ideal.chainCharProd N := by
  have hfilt : Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 < k - 1) = Finset.univ := by
    ext j
    simp
  rw [chainPrefixCharProd_def, hfilt, Ideal.chainCharProd_def]

/-- Prefix composition of the intermediate step homomorphisms `stepLiftHom hN j` from
`R ⧸ N ⟨0, _⟩` to `R ⧸ N ⟨m, _⟩`. -/
noncomputable def prefixLiftHom {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N) :
    ∀ m : ℕ, ∀ hm : m < k,
      (R ⧸ N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) →* (R ⧸ N ⟨m, hm⟩)
  | 0, _ => MonoidHom.id _
  | m + 1, hm1 =>
    (stepLiftHom hN ⟨m, by omega⟩).comp (prefixLiftHom hN m (by omega))

/-- Evaluation of `prefixLiftHom` on a residue class `Ideal.Quotient.mk (N ⟨0, _⟩) x`. -/
@[simp]
theorem prefixLiftHom_mk {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N) (x : R) :
    ∀ m : ℕ, ∀ hm : m < k,
      prefixLiftHom hN m hm
          (Ideal.Quotient.mk
            (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
              (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) x) =
        Ideal.Quotient.mk (N ⟨m, hm⟩) (x ^ chainPrefixCharProd N ⟨m, hm⟩)
  | 0, hm => by
    change Ideal.Quotient.mk (N ⟨0, hm⟩) x =
      Ideal.Quotient.mk (N ⟨0, hm⟩) (x ^ chainPrefixCharProd N ⟨0, hm⟩)
    rw [chainPrefixCharProd_zero, pow_one]
  | m + 1, hm1 => by
    have hm : m < k := by omega
    have hm_pred : m < k - 1 := by omega
    change stepLiftHom hN ⟨m, hm_pred⟩
        (prefixLiftHom hN m hm
          (Ideal.Quotient.mk
            (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
              (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) x)) =
      Ideal.Quotient.mk (N ⟨m + 1, hm1⟩) (x ^ chainPrefixCharProd N ⟨m + 1, hm1⟩)
    rw [prefixLiftHom_mk hN x m hm, stepLiftHom_mk, ← pow_mul, chainPrefixCharProd_succ N hm_pred]

/-- Composed multiplicative lift homomorphism along the entire CNC chain `N : Fin k → Ideal R`
from `R ⧸ N ⟨0, _⟩` to `R`, obtained by composing the intermediate maps `stepLiftHom hN i` and
identifying `R ⧸ N ⟨k - 1, _⟩ ≃+* R` via `N ⟨k - 1, _⟩ = ⊥`. -/
noncomputable def chainLiftHom {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N) :
    (R ⧸ N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
      (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) →* R :=
  ((Ideal.quotEquivOfEq (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).2.1.2).trans
      (RingEquiv.quotientBot R)).toMonoidHom.comp
    (prefixLiftHom hN (k - 1)
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two
        (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1) Nat.zero_lt_one))

/-- Evaluation of the composed step lift `chainLiftHom hN` on a quotient residue class
`Ideal.Quotient.mk (N ⟨0, _⟩) x`: it equals `x ^ Ideal.chainCharProd N` in `R`. -/
@[simp]
theorem chainLiftHom_mk {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N) (x : R) :
    chainLiftHom hN
        (Ideal.Quotient.mk
          (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
            (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) x) =
      x ^ Ideal.chainCharProd N := by
  have hk_pos : 0 < k :=
    Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1
  have hk : k - 1 < k := Nat.sub_lt hk_pos Nat.zero_lt_one
  change
    ((Ideal.quotEquivOfEq (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).2.1.2).trans
        (RingEquiv.quotientBot R))
        (prefixLiftHom hN (k - 1) hk (Ideal.Quotient.mk (N ⟨0, hk_pos⟩) x)) =
      x ^ Ideal.chainCharProd N
  rw [prefixLiftHom_mk hN x (k - 1) hk, chainPrefixCharProd_last N hk_pos]
  rfl

/-- **Global square lifting along a CNC ideal chain**: if `N : Fin k → Ideal R` satisfies
`Ideal.IsCNCChain N` and `(Ideal.Quotient.mk (N ⟨0, _⟩) g) ^ 2 = Ideal.Quotient.mk (N ⟨0, _⟩) a`,
then `(g ^ Ideal.chainCharProd N) ^ 2 = a ^ Ideal.chainCharProd N` in `R`. -/
theorem idemGeral {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N) {g a : R}
    (hga : (Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) g) ^ 2 =
      Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) a) :
    (g ^ Ideal.chainCharProd N) ^ 2 = a ^ Ideal.chainCharProd N := by
  have h := congrArg (chainLiftHom hN) hga
  simpa only [map_pow, chainLiftHom_mk] using h

/-- If `Ideal.Quotient.mk (N ⟨0, _⟩) a` is a square in `R ⧸ N ⟨0, _⟩` along a CNC ideal chain
`N`, then `a ^ Ideal.chainCharProd N` is a square in `R`. -/
theorem idemGeral_isSquare {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N) {a : R}
    (ha : IsSquare (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
        (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) a)) :
    IsSquare (a ^ Ideal.chainCharProd N) := by
  obtain ⟨q, hq⟩ := ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← sq] at hq
  exact ⟨g ^ Ideal.chainCharProd N, by rw [← sq, idemGeral hN hq.symm]⟩

/-- **Remark after `IdemGeral`**: at every intermediate index `m : Fin k` along the CNC chain `N`,
`a ^ chainPrefixCharProd N m + N m` is a square in `R ⧸ N m` witnessed by
`g ^ chainPrefixCharProd N m + N m`. -/
theorem idemGeral_remark_step {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N)
    {g a : R}
    (hga : (Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) g) ^ 2 =
      Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) a)
    (m : Fin k) :
    (Ideal.Quotient.mk (N m) (g ^ chainPrefixCharProd N m)) ^ 2 =
      Ideal.Quotient.mk (N m) (a ^ chainPrefixCharProd N m) ∧
      IsSquare (Ideal.Quotient.mk (N m) (a ^ chainPrefixCharProd N m)) := by
  have hm :
      (Ideal.Quotient.mk (N m) (g ^ chainPrefixCharProd N m)) ^ 2 =
        Ideal.Quotient.mk (N m) (a ^ chainPrefixCharProd N m) := by
    have h := congrArg (prefixLiftHom hN m.1 m.isLt) hga
    simp only [map_pow, prefixLiftHom_mk] at h
    have hfin : (⟨m.1, m.isLt⟩ : Fin k) = m := Fin.ext rfl
    rwa [hfin] at h
  exact ⟨hm, ⟨Ideal.Quotient.mk (N m) (g ^ chainPrefixCharProd N m), by rw [← sq, hm]⟩⟩

/-- Applying the composed step-by-step lift `chainLiftHom hN` to a square equation
`(Ideal.Quotient.mk (N ⟨0, _⟩) g) ^ 2 = Ideal.Quotient.mk (N ⟨0, _⟩) a` recovers
`(g ^ Ideal.chainCharProd N) ^ 2 = a ^ Ideal.chainCharProd N` and
`IsSquare (a ^ chainCharProd N)`. -/
theorem idemGeral_remark_comp {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsCNCChain N)
    {g a : R}
    (hga : (Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) g) ^ 2 =
      Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (Ideal.isNilChain_iff.mp (Ideal.isCNCChain_iff.mp hN).1).1⟩) a) :
    (g ^ Ideal.chainCharProd N) ^ 2 = a ^ Ideal.chainCharProd N ∧
      IsSquare (a ^ Ideal.chainCharProd N) :=
  ⟨idemGeral hN hga, ⟨g ^ Ideal.chainCharProd N, by rw [← sq, idemGeral hN hga]⟩⟩

end IdemGeral

/-! ### Invertible Quadratic Residues and Cardinality Lifting Along Nil Chains (`IdemGeralSeg`) -/

section IdemGeralSeg

variable {R : Type*} [CommRing R]

private lemma isUnit_mk_step_two {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsNilChain N)
    (h2 : IsUnit (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) (2 : R)))
    (i : Fin k) :
    IsUnit (Ideal.Quotient.mk (N i) (2 : R)) := by
  have h2R : IsUnit (2 : R) :=
    (hN.isNil_apply ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
      (Ideal.isNilChain_iff.mp hN).1⟩).isUnit_quotient_mk_iff.mp h2
  exact (Ideal.Quotient.mk (N i)).isUnit_map h2R

private lemma doubleQuot_isNil {I J : Ideal R} {t : ℕ} (hpow : J ^ t ≤ I) :
    (J.map (Ideal.Quotient.mk I)).IsNil := by
  refine Ideal.IsNil.of_isNilpotent ⟨t, ?_⟩
  rw [Ideal.zero_eq_bot, Ideal.pow_map_quotient_eq_bot_iff]
  exact hpow

private lemma doubleQuot_isUnit_two {I J : Ideal R} (hIJ : I ≤ J)
    (h2J : IsUnit (Ideal.Quotient.mk J (2 : R))) :
    IsUnit (Ideal.Quotient.mk (J.map (Ideal.Quotient.mk I)) (2 : R ⧸ I)) := by
  let e : (R ⧸ I) ⧸ (J.map (Ideal.Quotient.mk I)) ≃+* R ⧸ J :=
    DoubleQuot.quotQuotEquivQuotOfLE hIJ
  have h2' : IsUnit (e.symm (Ideal.Quotient.mk J 2)) := h2J.map e.symm.toRingHom
  have heq : e.symm (Ideal.Quotient.mk J 2) =
      Ideal.Quotient.mk (J.map (Ideal.Quotient.mk I)) (2 : R ⧸ I) := by
    change (DoubleQuot.quotQuotEquivQuotOfLE hIJ).symm (Ideal.Quotient.mk J 2) =
      Ideal.Quotient.mk (J.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I 2)
    rw [DoubleQuot.quotQuotEquivQuotOfLE_symm_mk]
    rfl
  rwa [heq] at h2'

/-- **Invertible quadratic-residue lifting along a nil chain**: if `N : Fin k → Ideal R` satisfies
`Ideal.IsNilChain N` and `IsUnit (Ideal.Quotient.mk (N ⟨0, _⟩) 2)`, then
`Ideal.Quotient.mk (N ⟨0, _⟩) a ∈ Ring.quadResUnits (R ⧸ N ⟨0, _⟩)` if and only if every element
`b` in the coset of `a` modulo `N ⟨0, _⟩` lies in `Ring.quadResUnits R`. -/
theorem idemGeralSeg_part1 {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsNilChain N)
    (h2 : IsUnit (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) (2 : R)))
    {a : R} :
    Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) a ∈
        Ring.quadResUnits
          (R ⧸ N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) ↔
      ∀ b : R,
        Ideal.Quotient.mk
            (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) b =
          Ideal.Quotient.mk
            (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) a →
        b ∈ Ring.quadResUnits R := by
  let i₀ : Fin k := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩
  refine ⟨fun ha b hb ↦ ?_, fun h ↦ (coroe_part1 (hN.isNil_apply i₀) h2).mpr h⟩
  have hstep : ∀ m : ℕ, ∀ hm : m < k,
      Ideal.Quotient.mk (N ⟨m, hm⟩) b ∈ Ring.quadResUnits (R ⧸ N ⟨m, hm⟩) := by
    intro m hm
    induction m with
    | zero =>
      change Ideal.Quotient.mk (N i₀) b ∈ Ring.quadResUnits (R ⧸ N i₀)
      rwa [hb]
    | succ m ih =>
      have hm_lt : m < k := by omega
      have hm_pred : m < k - 1 := by omega
      have ih' := ih hm_lt
      have hle : N ⟨m + 1, hm⟩ ≤ N ⟨m, hm_lt⟩ := (Ideal.isNilChain_iff.mp hN).2.2.1 ⟨m, hm_pred⟩
      obtain ⟨t, _, hpow⟩ := (Ideal.isNilChain_iff.mp hN).2.2.2 ⟨m, hm_pred⟩
      let M : Ideal (R ⧸ N ⟨m + 1, hm⟩) := (N ⟨m, hm_lt⟩).map (Ideal.Quotient.mk (N ⟨m + 1, hm⟩))
      let e : (R ⧸ N ⟨m + 1, hm⟩) ⧸ M ≃+* R ⧸ N ⟨m, hm_lt⟩ := DoubleQuot.quotQuotEquivQuotOfLE hle
      have hM_nil : M.IsNil := doubleQuot_isNil hpow
      have h2M : IsUnit (Ideal.Quotient.mk M (2 : R ⧸ N ⟨m + 1, hm⟩)) :=
        doubleQuot_isUnit_two hle (isUnit_mk_step_two hN h2 ⟨m, hm_lt⟩)
      have hbm : Ideal.Quotient.mk M (Ideal.Quotient.mk (N ⟨m + 1, hm⟩) b) ∈
          Ring.quadResUnits ((R ⧸ N ⟨m + 1, hm⟩) ⧸ M) := by
        rw [← RingEquiv.map_quadResUnits_iff e]
        exact ih'
      exact (coroe_part1_iff hM_nil h2M).mpr hbm
  obtain ⟨hk_pos, hbot⟩ := (Ideal.isNilChain_iff.mp hN).2.1
  have hlast := hstep (k - 1) (Nat.sub_lt hk_pos Nat.zero_lt_one)
  let eLast : (R ⧸ N ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩) ≃+* R :=
    (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot R)
  have heLast : eLast (Ideal.Quotient.mk (N ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩) b) = b :=
    rfl
  rw [← heLast, RingEquiv.map_quadResUnits_iff eLast]
  exact hlast

/-- **Quadratic-residue cardinality formula along a nil chain**: if `N : Fin k → Ideal R`
satisfies `Ideal.IsNilChain N` and `IsUnit (Ideal.Quotient.mk (N ⟨0, _⟩) 2)`, then
`Nat.card (Ring.quadResUnits R) =`
`Nat.card (N ⟨0, _⟩) * Nat.card (Ring.quadResUnits (R ⧸ N ⟨0, _⟩))`. -/
theorem idemGeralSeg_part2 {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsNilChain N)
    (h2 : IsUnit (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) (2 : R))) :
    Nat.card (Ring.quadResUnits R) =
      Nat.card (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) *
        Nat.card (Ring.quadResUnits
          (R ⧸ N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩)) :=
  coroe_part2 (hN.isNil_apply ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
    (Ideal.isNilChain_iff.mp hN).1⟩) h2

/-- **Preservation of square-root counts along a nil chain**: if `N : Fin k → Ideal R` satisfies
`Ideal.IsNilChain N`, `IsUnit (Ideal.Quotient.mk (N ⟨0, _⟩) 2)`, and
`Ideal.Quotient.mk (N ⟨0, _⟩) a ∈ Ring.quadResUnits (R ⧸ N ⟨0, _⟩)`, then for every `i : Fin k`,
`Nat.card (Ring.sqSolutions R a) =`
`Nat.card (Ring.sqSolutions (R ⧸ N i) (Ideal.Quotient.mk (N i) a))`. -/
theorem idemGeralSeg_part3 {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsNilChain N)
    (h2 : IsUnit (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) (2 : R)))
    {a : R}
    (ha : Ideal.Quotient.mk
        (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) a ∈
      Ring.quadResUnits
        (R ⧸ N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩)) :
    ∀ i : Fin k,
      Nat.card (Ring.sqSolutions R a) =
        Nat.card (Ring.sqSolutions (R ⧸ N i) (Ideal.Quotient.mk (N i) a)) := by
  intro i
  have haR : a ∈ Ring.quadResUnits R := (idemGeralSeg_part1 hN h2).mp ha a rfl
  have h2i : IsUnit (Ideal.Quotient.mk (N i) (2 : R)) := isUnit_mk_step_two hN h2 i
  have hai : Ideal.Quotient.mk (N i) a ∈ Ring.quadResUnits (R ⧸ N i) :=
    (coroe_part1_iff (hN.isNil_apply i) h2i).mp haR
  exact coroe_part3 (hN.isNil_apply i) h2i hai a rfl

private lemma doubleQuot_step_card_units [Finite R] {I J : Ideal R} (hIJ : I ≤ J) {t : ℕ}
    (hpow : J ^ t ≤ I) (h2J : IsUnit (Ideal.Quotient.mk J (2 : R))) {α : ℕ}
    (hαJ : ∀ c ∈ Ring.quadResUnits (R ⧸ J), Nat.card (Ring.sqSolutions (R ⧸ J) c) = α) :
    Nat.card (R ⧸ I)ˣ = α * Nat.card (Ring.quadResUnits (R ⧸ I)) := by
  have : Finite (R ⧸ I) := Quotient.finite _
  let M : Ideal (R ⧸ I) := J.map (Ideal.Quotient.mk I)
  let e : (R ⧸ I) ⧸ M ≃+* R ⧸ J := DoubleQuot.quotQuotEquivQuotOfLE hIJ
  have hM_nil : M.IsNil := doubleQuot_isNil hpow
  have h2M : IsUnit (Ideal.Quotient.mk M (2 : R ⧸ I)) := doubleQuot_isUnit_two hIJ h2J
  have hαM : ∀ c ∈ Ring.quadResUnits ((R ⧸ I) ⧸ M),
      Nat.card (Ring.sqSolutions ((R ⧸ I) ⧸ M) c) = α := by
    intro c hc
    rw [RingEquiv.card_sqSolutions_eq e c]
    exact hαJ (e c) ((RingEquiv.map_quadResUnits_iff e).mpr hc)
  exact (coroe_part5_c_mul hM_nil h2M hαM).symm

/-- **Stepwise unit-group cardinality formula along a nil chain**: over a finite commutative ring
`R` with `Ideal.IsNilChain N` and `IsUnit (Ideal.Quotient.mk (N ⟨0, _⟩) 2)`, if for every
`i : Fin (k - 1)` each invertible quadratic residue in `R ⧸ N ⟨i.1, _⟩` has `α i` square roots,
then
`Nat.card (R ⧸ N ⟨i.1 + 1, _⟩)ˣ = α i * Nat.card (Ring.quadResUnits (R ⧸ N ⟨i.1 + 1, _⟩))`. -/
theorem idemGeralSeg_part4_quotient [Finite R] {k : ℕ} {N : Fin k → Ideal R}
    (hN : Ideal.IsNilChain N)
    (h2 : IsUnit (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) (2 : R)))
    (α : Fin (k - 1) → ℕ)
    (hα : ∀ i : Fin (k - 1),
      ∀ c ∈ Ring.quadResUnits (R ⧸ N ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩),
        Nat.card (Ring.sqSolutions (R ⧸ N ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) c) = α i) :
    ∀ i : Fin (k - 1),
      Nat.card (R ⧸ N ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)ˣ =
        α i * Nat.card (Ring.quadResUnits (R ⧸ N ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by
  intro i
  obtain ⟨t, _, hpow⟩ := (Ideal.isNilChain_iff.mp hN).2.2.2 i
  exact doubleQuot_step_card_units
    ((Ideal.isNilChain_iff.mp hN).2.2.1 i) hpow
    (isUnit_mk_step_two hN h2 ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) (hα i)

/-- **Global unit-group cardinality formula along a nil chain**: under the hypotheses of
`idemGeralSeg_part4_quotient`, `Nat.card Rˣ = α ⟨k - 2, _⟩ * Nat.card (Ring.quadResUnits R)`. -/
theorem idemGeralSeg_part4 [Finite R] {k : ℕ} {N : Fin k → Ideal R} (hN : Ideal.IsNilChain N)
    (h2 : IsUnit (Ideal.Quotient.mk
      (N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Ideal.isNilChain_iff.mp hN).1⟩) (2 : R)))
    (α : Fin (k - 1) → ℕ)
    (hα : ∀ i : Fin (k - 1),
      ∀ c ∈ Ring.quadResUnits (R ⧸ N ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩),
        Nat.card (Ring.sqSolutions (R ⧸ N ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) c) = α i) :
    Nat.card Rˣ =
      α ⟨k - 2, Nat.sub_lt (Nat.sub_pos_of_lt (Ideal.isNilChain_iff.mp hN).1) Nat.zero_lt_one⟩ *
        Nat.card (Ring.quadResUnits R) := by
  have hk2 : 2 ≤ k := (Ideal.isNilChain_iff.mp hN).1
  obtain ⟨hk_pos, hbot⟩ := (Ideal.isNilChain_iff.mp hN).2.1
  let j : Fin (k - 1) := ⟨k - 2, Nat.sub_lt (Nat.sub_pos_of_lt hk2) Nat.zero_lt_one⟩
  have hquot := idemGeralSeg_part4_quotient hN h2 α hα j
  have hidx : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin k) =
      ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp [j]; omega)
  rw [hidx] at hquot
  let e : (R ⧸ N ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩) ≃+* R :=
    (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot R)
  have hU : Nat.card (R ⧸ N ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩)ˣ = Nat.card Rˣ :=
    Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv
  have hQ : Nat.card (Ring.quadResUnits (R ⧸ N ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩)) =
      Nat.card (Ring.quadResUnits R) :=
    Nat.card_congr (RingEquiv.quadResUnitsEquiv e)
  rwa [hU, hQ] at hquot

end IdemGeralSeg

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NondegenerateWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `\label{potencia}` on
`ZMod 27` with `N = Ideal.span {(3 : ZMod 27)}`, nilpotency index `t = 3`, exponent
`s = 9`, prime `p = 3`, `g = 2`, and `a = 4`. -/
theorem potencia_nondegenerate_witness :
    let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
    Nontrivial (ZMod 27) ∧
    N ≠ ⊥ ∧
    N ^ 2 ≠ ⊥ ∧
    IsNilpotent N ∧
    N.nilpotencyClass = 3 ∧
    2 ≤ 3 ∧
    1 < 9 ∧
    (∀ x ∈ N, (9 : ℕ) • x = 0) ∧
    (∀ q : ℕ, q.Prime → q ∣ 9 → 3 ≤ q) ∧
    (Ideal.Quotient.mk N (2 : ZMod 27)) ^ 2 = Ideal.Quotient.mk N (4 : ZMod 27) ∧
    ((2 : ZMod 27) ^ 9) ^ 2 = (4 : ZMod 27) ^ 9 ∧
    IsSquare ((4 : ZMod 27) ^ 9) := by
  dsimp only
  let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
  have hnt : Nontrivial (ZMod 27) := ⟨⟨0, 1, by decide⟩⟩
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have h3 : (3 : ZMod 27) ∈ N := Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at h3
    exact (by decide : (3 : ZMod 27) ≠ 0) h3
  have hN2 : N ^ 2 ≠ ⊥ := Ideal.span_three_zmod_27_sq_ne_bot
  have hN3 : N ^ 3 = ⊥ := by
    rw [Ideal.span_singleton_pow, (by decide : (3 : ZMod 27) ^ 3 = 0),
      Ideal.span_singleton_eq_bot.mpr rfl]
  have hnilp : IsNilpotent N := ⟨3, hN3⟩
  have hnil : N.nilpotencyClass = 3 := by
    rw [Ideal.nilpotencyClass_span_singleton]
    exact ZMod.nilpotencyClass_natCast_pow (b := 3) (m := 3) (by decide) (by decide)
  have h9 : ∀ x ∈ N, (9 : ℕ) • x = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hx
    rw [← hk, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm (9 : ZMod 27) k, mul_assoc,
      (by decide : (9 : ZMod 27) * 3 = 0), mul_zero]
  have hprime : ∀ q : ℕ, q.Prime → q ∣ 9 → 3 ≤ q := by
    intro q hq hdvd
    have hdvd3 : q ∣ 3 := hq.dvd_of_dvd_pow (by simpa using hdvd : q ∣ 3 ^ 2)
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hdvd3]
  have hga : (Ideal.Quotient.mk N (2 : ZMod 27)) ^ 2 = Ideal.Quotient.mk N (4 : ZMod 27) := by
    rw [← map_pow, (by decide : (2 : ZMod 27) ^ 2 = 4)]
  have hlift : ((2 : ZMod 27) ^ 9) ^ 2 = (4 : ZMod 27) ^ 9 :=
    potencia_part3 N hnil hnilp h9 hprime hga
  have hsq : IsSquare ((4 : ZMod 27) ^ 9) :=
    potencia_part3_isSquare N hnil hnilp h9 hprime ⟨Ideal.Quotient.mk N 2, by rw [← sq, hga]⟩
  exact ⟨hnt, hN_ne_bot, hN2, hnilp, hnil, by decide, by decide, h9, hprime, hga, hlift, hsq⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `\label{IdemGeral}` and
`\label{IdemGeralSeg}` on `ZMod 125` with 3-step chain
`C = (Ideal.span {(5 : ZMod 125)}).powChain 3`, `Ideal.chainCharProd C = 25`, and constant
quotient square-root fiber size `2`. -/
theorem idemGeral_and_seg_nondegenerate_witness :
    let N : Ideal (ZMod 125) := Ideal.span {(5 : ZMod 125)}
    let C : Fin 3 → Ideal (ZMod 125) := N.powChain 3
    Nontrivial (ZMod 125) ∧
    C ⟨0, by decide⟩ ≠ ⊥ ∧
    C ⟨1, by decide⟩ ≠ ⊥ ∧
    Ideal.IsCNCChain C ∧
    Ideal.chainCharProd C = 25 ∧
    ((2 : ZMod 125) ^ Ideal.chainCharProd C) ^ 2 = (4 : ZMod 125) ^ Ideal.chainCharProd C ∧
    IsUnit (Ideal.Quotient.mk (C ⟨0, by decide⟩) (2 : ZMod 125)) ∧
    (∀ i : Fin 2,
      ∀ c ∈ Ring.quadResUnits (ZMod 125 ⧸ C ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩),
      Nat.card (Ring.sqSolutions (ZMod 125 ⧸ C ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) c) = 2) ∧
    Nat.card (Ring.quadResUnits (ZMod 125)) = 50 ∧
    Nat.card (ZMod 125)ˣ = 100 := by
  dsimp only
  let N : Ideal (ZMod 125) := Ideal.span {(5 : ZMod 125)}
  let C : Fin 3 → Ideal (ZMod 125) := N.powChain 3
  obtain ⟨hnt, -, hcnc, hprod⟩ := Ideal.zmod_125_cnc_chain_witness
  have hC0 : C ⟨0, by decide⟩ ≠ ⊥ := by
    intro hbot
    have h5 : (5 : ZMod 125) ∈ C ⟨0, by decide⟩ := by
      dsimp only [C]
      rw [Ideal.powChain_apply, Submodule.pow_one]
      exact Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at h5
    exact (by decide : (5 : ZMod 125) ≠ 0) h5
  have hC1 : C ⟨1, by decide⟩ ≠ ⊥ := by
    intro hbot
    have h25 : (25 : ZMod 125) ∈ C ⟨1, by decide⟩ := by
      dsimp only [C]
      rw [Ideal.powChain_apply, Ideal.span_singleton_pow, (by decide : (5 : ZMod 125) ^ 2 = 25)]
      exact Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at h25
    exact (by decide : (25 : ZMod 125) ≠ 0) h25
  have hga : (Ideal.Quotient.mk (C ⟨0, Nat.zero_lt_succ 2⟩) (2 : ZMod 125)) ^ 2 =
      Ideal.Quotient.mk (C ⟨0, Nat.zero_lt_succ 2⟩) (4 : ZMod 125) := by
    rw [← map_pow, (by decide : (2 : ZMod 125) ^ 2 = 4)]
  have hlift : ((2 : ZMod 125) ^ Ideal.chainCharProd C) ^ 2 =
      (4 : ZMod 125) ^ Ideal.chainCharProd C :=
    idemGeral hcnc hga
  have h2 : IsUnit (Ideal.Quotient.mk (C ⟨0, by decide⟩) (2 : ZMod 125)) :=
    (isUnit_iff_exists_inv.mpr ⟨63, by decide⟩).map (Ideal.Quotient.mk (C ⟨0, by decide⟩))
  have hsq1 : Nat.card (Ring.sqSolutions (ZMod 125) 1) = 2 := by
    rw [Nat.subtype_card ((Finset.univ : Finset (ZMod 125)).filter (fun x ↦ x ^ 2 = 1)) (by simp)]
    decide
  have hα : ∀ i : Fin 2,
      ∀ c ∈ Ring.quadResUnits (ZMod 125 ⧸ C ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩),
      Nat.card (Ring.sqSolutions (ZMod 125 ⧸ C ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) c) = 2 := by
    intro i c hc
    rw [Ring.card_sqSolutions_eq_one_of_mem_quadResUnits hc]
    have h1 : Ideal.Quotient.mk (C ⟨0, Nat.zero_lt_succ 2⟩) (1 : ZMod 125) ∈
        Ring.quadResUnits (ZMod 125 ⧸ C ⟨0, Nat.zero_lt_succ 2⟩) := by
      rw [map_one]
      exact Ring.one_mem_quadResUnits
    have hcard := idemGeralSeg_part3 (Ideal.isCNCChain_iff.mp hcnc).1 h2 h1
      ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    rw [map_one] at hcard
    rw [← hcard, hsq1]
  have hU : Nat.card (ZMod 125)ˣ = 100 := by
    let e : (ZMod 125)ˣ ≃ {x : ZMod 125 // Nat.Coprime x.val 125} :=
      { toFun := fun u ↦ ⟨u, (ZMod.isUnit_iff_coprime (u : ZMod 125).val 125).mp (by
          rw [ZMod.natCast_zmod_val]; exact u.isUnit)⟩
        invFun := fun x ↦ (by
          rw [← ZMod.natCast_zmod_val x.1]
          exact (ZMod.isUnit_iff_coprime x.1.val 125).mpr x.2 : IsUnit x.1).unit
        left_inv := fun u ↦ Units.ext rfl
        right_inv := fun x ↦ Subtype.ext rfl }
    rw [Nat.card_congr e,
      Nat.subtype_card (Finset.univ.filter (fun x : ZMod 125 ↦ Nat.Coprime x.val 125)) (by simp)]
    decide
  have hQR : Nat.card (Ring.quadResUnits (ZMod 125)) = 50 := by
    have hmul := idemGeralSeg_part4 (Ideal.isCNCChain_iff.mp hcnc).1 h2 (fun _ ↦ 2) hα
    rw [hU] at hmul
    omega
  exact ⟨hnt, hC0, hC1, hcnc, hprod, hlift, h2, hα, hQR, hU⟩

end NondegenerateWitnesses

end Papers.arxiv_2207_04002
