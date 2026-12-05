module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2202_04982.Preliminaries

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Case, Repetition, and Random Restrictions (`arXiv:2202.04982`, Sections 3.1–3.2)

Formalizes Section 3.1 and the amplification and random-restriction tools of Section 3.2 of
Srikanth Srinivasan, *"A Robust Version of Hegedűs's Lemma, with Applications"*
(`arXiv:2202.04982`, TheoretiCS 2 (2023)), solely under standard Lean axioms:

* `nonzeroLayer` (`NZ_m(P)`), `layerNonzeroProb` (`ψ_m(P)`), and `negateInputsPoly`.
* `fact_int_set` (`fac:int-set`), `lemma_technical_binom` (`lem:technical-binom`, with sharp
  sign `s - r` and counterexample `not_lemma_technical_binom_literal`), and `theorem_nie_wang`
  (`thm:NW`).
* `claim_q1` (`clm:Q1`), `claim_q2` (`clm:Q2`), `lemma_special_case` (`lem:Dij`), and
  `lemma_special_case_upper` (`rem:negation`).
* `lemma_repetition` (`lem:repetition`), simultaneous Markov selection, and uniform
  block-repetition plus padding restrictions `blockPermRestrict`.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
  PaperLib.Probability
open scoped BigOperators

/-! ### Layer non-vanishing sets, probabilities, and input negation -/

/-- The subset `NZ_m(P) ⊆ {0, 1}^n_m` of weight-`m` Boolean inputs at which `P` does not vanish
(`main.tex:570`). -/
@[expose]
noncomputable def nonzeroLayer {R : Type*} [CommRing R] {n : ℕ} (m : ℕ)
    (P : MvPolynomial (Fin n) R) : Finset (BitString n) := by
  classical
  exact (weightLayer n m).filter (fun a ↦ evalBitString P a ≠ 0)

/-- The non-vanishing density `ψ_m(P) = Pr_{a ~ {0, 1}^n_m}[P(a) ≠ 0] = |NZ_m(P)| / C(n, m)`
(`main.tex:570`). -/
@[expose]
noncomputable def layerNonzeroProb {R : Type*} [CommRing R] {n : ℕ} (m : ℕ)
    (P : MvPolynomial (Fin n) R) : ℝ :=
  (#(nonzeroLayer m P) : ℝ) / (n.choose m : ℝ)

/-- For every `m`, `0 ≤ ψ_m(P)`. -/
theorem layerNonzeroProb_nonneg {R : Type*} [CommRing R] {n : ℕ} (m : ℕ)
    (P : MvPolynomial (Fin n) R) : 0 ≤ layerNonzeroProb m P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `m ≤ n`, `ψ_m(P) ≤ 1`. -/
theorem layerNonzeroProb_le_one {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (Fin n) R) : layerNonzeroProb m P ≤ 1 := by
  classical
  unfold layerNonzeroProb nonzeroLayer
  have hpos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [div_le_one hpos, ← card_weightLayer n m]
  exact_mod_cast card_filter_le (weightLayer n m) (fun a ↦ evalBitString P a ≠ 0)

theorem card_nonzeroLayer_eq {R : Type*} [CommRing R] [DecidableEq R] {n m : ℕ}
    (P : MvPolynomial (Fin n) R) :
    #(nonzeroLayer m P) = #((weightLayer n m).filter (fun a ↦ evalBitString P a ≠ 0)) := by
  unfold nonzeroLayer
  congr 1; ext a; simp

theorem layerNonzeroProb_eq_card_div {R : Type*} [CommRing R] [DecidableEq R] {n m : ℕ}
    (P : MvPolynomial (Fin n) R) :
    layerNonzeroProb m P =
      (#((weightLayer n m).filter (fun a ↦ evalBitString P a ≠ 0)) : ℝ) / (n.choose m : ℝ) := by
  rw [layerNonzeroProb, card_nonzeroLayer_eq]

theorem layerNonzeroProb_eq_sum {R : Type*} [CommRing R] [DecidableEq R] {n m : ℕ}
    (P : MvPolynomial (Fin n) R) :
    layerNonzeroProb m P =
      (∑ a ∈ weightLayer n m, if evalBitString P a ≠ 0 then (1 : ℝ) else 0) /
        (n.choose m : ℝ) := by
  rw [layerNonzeroProb_eq_card_div]; congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem one_sub_layerNonzeroProb_eq_sum {R : Type*} [CommRing R] [DecidableEq R] {n m : ℕ}
    (hm : m ≤ n) (P : MvPolynomial (Fin n) R) :
    1 - layerNonzeroProb m P =
      (∑ a ∈ weightLayer n m, if evalBitString P a = 0 then (1 : ℝ) else 0) /
        (n.choose m : ℝ) := by
  have hch : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [layerNonzeroProb_eq_card_div, one_sub_div (ne_of_gt hch)]
  congr 1
  have hp' := card_filter_add_card_filter_not (s := weightLayer n m)
    (fun a ↦ evalBitString P a ≠ 0)
  have hpr : ((#((weightLayer n m).filter (fun a ↦ evalBitString P a ≠ 0)) : ℝ)) +
      ((#((weightLayer n m).filter (fun a ↦ evalBitString P a = 0)) : ℝ)) =
      (n.choose m : ℝ) := by
    rw [← card_weightLayer n m, ← Nat.cast_add]; congr 1; simpa only [not_not] using hp'
  have hsc : (∑ a ∈ weightLayer n m, if evalBitString P a = 0 then (1 : ℝ) else 0) =
      (#((weightLayer n m).filter (fun a ↦ evalBitString P a = 0)) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  linarith

theorem layerNonzeroProb_eq_zero_of_forall {R : Type*} [CommRing R] {n m : ℕ}
    {P : MvPolynomial (Fin n) R} (h : ∀ a ∈ weightLayer n m, evalBitString P a = 0) :
    layerNonzeroProb m P = 0 := by
  classical
  have hemp : nonzeroLayer m P = ∅ := by
    ext a; simp only [nonzeroLayer, mem_filter, notMem_empty, iff_false, not_and, not_not]
    exact h a
  simp [layerNonzeroProb, hemp]

theorem layerNonzeroProb_eq_one_of_forall {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n)
    {P : MvPolynomial (Fin n) R} (h : ∀ a ∈ weightLayer n m, evalBitString P a ≠ 0) :
    layerNonzeroProb m P = 1 := by
  classical
  have hall : nonzeroLayer m P = weightLayer n m := by
    ext a; simp only [nonzeroLayer, mem_filter, and_iff_left_iff_imp]; exact h a
  have hch : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [layerNonzeroProb, hall, card_weightLayer, div_self (ne_of_gt hch)]

/-- Coordinatewise Boolean complement `¬a = (1 - a₁, …, 1 - aₙ)`. -/
def bitComplement {n : ℕ} (a : BitString n) : BitString n :=
  fun i ↦ !a i

@[simp]
theorem bitComplement_bitComplement {n : ℕ} (a : BitString n) :
    bitComplement (bitComplement a) = a := by
  funext i; simp [bitComplement]

theorem weight_bitComplement {n : ℕ} (a : BitString n) :
    weight (bitComplement a) = n - weight a := by
  have hpart : #(univ.filter (fun i : Fin n ↦ (!a i) = true)) +
      #(univ.filter (fun i : Fin n ↦ a i = true)) = n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i ↦ a i = true)
    have hcomp : univ.filter (fun i : Fin n ↦ (!a i) = true) =
        univ.filter (fun i : Fin n ↦ ¬(a i = true)) := by
      ext i; cases a i <;> simp
    rw [hcomp, add_comm, h, card_univ, Fintype.card_fin]
  change #(univ.filter (fun i : Fin n ↦ (!a i) = true)) =
    n - #(univ.filter (fun i : Fin n ↦ a i = true))
  omega

/-- Input-negated polynomial `P(1 - x₁, …, 1 - xₙ)` (`rem:negation`, `main.tex:419–422`). -/
noncomputable def negateInputsPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  bind₁ (fun i : Fin n ↦ 1 - X i) P

/-- Degree bound for `MvPolynomial.bind₁` under uniform coordinate degree bound `b`. -/
theorem totalDegree_bind₁_le_mul {R ι κ : Type*} [CommRing R]
    (g : ι → MvPolynomial κ R) (P : MvPolynomial ι R) {b : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ b) :
    (bind₁ g P).totalDegree ≤ b * P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd ↦ ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ d.support, ((g i) ^ d i).totalDegree
      ≤ ∑ i ∈ d.support, d i * (g i).totalDegree :=
        sum_le_sum fun i _ ↦ totalDegree_pow (g i) (d i)
    _ ≤ ∑ i ∈ d.support, d i * b :=
        sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (d i) (hg i)
    _ = (∑ i ∈ d.support, d i) * b := (sum_mul _ _ _).symm
    _ = b * d.sum (fun _ e ↦ e) := by rw [mul_comm]; rfl
    _ ≤ b * P.totalDegree := Nat.mul_le_mul_left b
        (Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hd)

theorem totalDegree_negateInputsPoly_le {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) :
    (negateInputsPoly P).totalDegree ≤ P.totalDegree := by
  have h1 : ∀ i : Fin n, ((1 : MvPolynomial (Fin n) R) - X i).totalDegree ≤ 1 := by
    intro i
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · rw [totalDegree_neg]; exact MvPolynomial.totalDegree_X_le i
  rw [negateInputsPoly]
  simpa using totalDegree_bind₁_le_mul (fun i : Fin n ↦ (1 : MvPolynomial (Fin n) R) - X i) P h1

@[simp]
theorem evalBitString_negateInputsPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (a : BitString n) :
    evalBitString (negateInputsPoly P) a = evalBitString P (bitComplement a) := by
  rw [negateInputsPoly, evalBitString_bind₁]
  exact congrArg (fun f ↦ MvPolynomial.eval f P)
    (funext fun i ↦ by cases h : a i <;> simp [bitComplement, bitPoint, h])

theorem layerNonzeroProb_negateInputsPoly {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (Fin n) R) :
    layerNonzeroProb m (negateInputsPoly P) = layerNonzeroProb (n - m) P := by
  classical
  unfold layerNonzeroProb nonzeroLayer
  rw [Nat.choose_symm hm]
  congr 1; congr 1
  refine card_bij (fun a _ ↦ bitComplement a) ?_ ?_ ?_
  · intro a ha
    rw [mem_filter, mem_weightLayer] at ha ⊢
    refine ⟨?_, by simpa using ha.2⟩
    rw [weight_bitComplement, ha.1]
  · intro a₁ _ a₂ _ h
    have := congrArg bitComplement h
    simpa using this
  · intro b hb
    rw [mem_filter, mem_weightLayer] at hb
    refine ⟨bitComplement b, ?_, bitComplement_bitComplement b⟩
    rw [mem_filter, mem_weightLayer, weight_bitComplement, hb.1, Nat.sub_sub_self hm,
      evalBitString_negateInputsPoly, bitComplement_bitComplement]
    exact ⟨rfl, hb.2⟩

/-- Any polynomial with `ψ_{m₁}(P) < 1` and `0 < ψ_{m₂}(P)` has positive total degree. -/
theorem one_le_totalDegree_of_layerNonzeroProb {R : Type*} [CommRing R] {n m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ n) {P : MvPolynomial (Fin n) R}
    (h₁ : layerNonzeroProb m₁ P < 1) (h₂ : 0 < layerNonzeroProb m₂ P) :
    1 ≤ P.totalDegree := by
  classical
  by_contra hdeg
  have hdeg0 : P.totalDegree = 0 := by omega
  set c := P.coeff 0
  have hPeq : P = C c := totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have ha₂ : (nonzeroLayer m₂ P).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    simp [layerNonzeroProb, hemp] at h₂
  obtain ⟨b, hb⟩ := ha₂
  have hc : c ≠ 0 := by
    rw [nonzeroLayer, mem_filter] at hb; rw [hPeq, evalBitString_C] at hb; exact hb.2
  have hall : nonzeroLayer m₁ P = weightLayer n m₁ := by
    ext a; rw [nonzeroLayer, mem_filter, hPeq, evalBitString_C]; simp [hc]
  have hprob1 : layerNonzeroProb m₁ P = 1 := by
    have hpos : (0 : ℝ) < (n.choose m₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm₁)
    rw [layerNonzeroProb, hall, card_weightLayer, div_self (ne_of_gt hpos)]
  linarith

/-! ### Section 3.1: Technical preliminaries and the special case (`lem:Dij`) -/

/-- **Fact 3.3 (`fac:int-set`, `main.tex:427–430`)**: a nonzero multilinear polynomial
`R ∈ F[x₁, …, xₙ]` of degree at most `d` cannot vanish at all points of any Hamming ball of
radius `d` in `{0, 1}^n`. -/
theorem fact_int_set {F : Type*} [Field F] {n d : ℕ}
    {R : MvPolynomial (Fin n) F} (hml : R ∈ restrictDegree (Fin n) F 1)
    (hdeg : R.totalDegree ≤ d) (hR : R ≠ 0) (c : BitString n) :
    ∃ x : BitString n, BooleanCube.hammingDist x c ≤ d ∧ evalBitString R x ≠ 0 :=
  PaperLib.BooleanCube.multilinear_not_vanish_on_hammingBall hml hdeg hR c

/-- **Lemma 3.4 (`lem:technical-binom`, `main.tex:432–438`, sharp repaired form)**: for any
non-negative integers `n, r, s` with `r ≤ s ≤ n / 4`,
`exp (-8 s (s - r) / n) ≤ C(n, ⌊n / 2⌋ - s) / C(n, ⌊n / 2⌋ - r) ≤ exp (-2 r (s - r) / n)`.
The source displays `r - s` in place of `s - r`; see `not_lemma_technical_binom_literal` and
`README.md` (`## Formalization Notes`). -/
theorem lemma_technical_binom {n r s : ℕ} (hrs : r ≤ s) (hsn : 4 * s ≤ n) :
    Real.exp (-8 * (s : ℝ) * ((s : ℝ) - r) / n) ≤
      (n.choose (n / 2 - s) : ℝ) / (n.choose (n / 2 - r) : ℝ) ∧
    (n.choose (n / 2 - s) : ℝ) / (n.choose (n / 2 - r) : ℝ) ≤
      Real.exp (-2 * (r : ℝ) * ((s : ℝ) - r) / n) :=
  PaperLib.BooleanCube.choose_half_sub_ratio_bounds hrs hsn

/-- Counterexample to the literal sign `r - s` in `Lemma 3.4` (`lem:technical-binom`,
`main.tex:432–438`): for `n = 8, r = 1, s = 2` (satisfying `0 ≤ r ≤ s ≤ n / 4`),
`exp (-8 s (r - s) / n) = exp 2 > 1 > 1 / 2 = C(8, 2) / C(8, 3)`. -/
theorem not_lemma_technical_binom_literal :
    ∃ n r s : ℕ, r ≤ s ∧ (s : ℝ) ≤ (n : ℝ) / 4 ∧
      ¬ (Real.exp (-8 * (s : ℝ) * ((r : ℝ) - s) / n) ≤
          (n.choose (n / 2 - s) : ℝ) / (n.choose (n / 2 - r) : ℝ)) := by
  refine ⟨8, 1, 2, by omega, by norm_num, not_le.mpr ?_⟩
  have hratio : ((8 : ℕ).choose (8 / 2 - 2) : ℝ) / ((8 : ℕ).choose (8 / 2 - 1) : ℝ) = 1 / 2 := by
    norm_num [Nat.choose]
  have hexp : (-8 * ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - (2 : ℕ)) / (8 : ℕ)) = 2 := by norm_num
  rw [hratio, hexp]
  have h1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- **Theorem 3.5 (`thm:NW`, `main.tex:461–468`, Nie–Wang degree-closure bound)**: for any field
`F`, any `E ⊆ {0, 1}^n`, and any `D ≤ n`, `|cl_D(E)| / 2^n ≤ |E| / ∑_{j = 0}^D C(n, j)`. -/
theorem theorem_nie_wang (F : Type*) [Field F] {n D : ℕ} (_hD : D ≤ n)
    (E : Finset (BitString n)) :
    (#(degreeClosure F D E) : ℝ) / (2 : ℝ) ^ n ≤
      (#E : ℝ) / (∑ j ∈ range (D + 1), (n.choose j : ℝ)) :=
  PaperLib.BooleanCube.card_degreeClosure_div_le F D E

/-- **Claim 3.6 (`clm:Q1`, `main.tex:511–514`)**: over a field `F` of prime characteristic `p`,
if `t = p^a` is a power of `p`, then for every `n` and `m` there exists `Q₁ ∈ F[x₁, …, xₙ]` of
degree at most `t` such that `Q₁(x) ≠ 0 ↔ |x| ≡ m (mod t)` for all `x ∈ {0, 1}^n`. -/
theorem claim_q1 {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n m t a : ℕ} (ht : t = p ^ a) :
    ∃ Q₁ : MvPolynomial (Fin n) F,
      Q₁.totalDegree ≤ t ∧
      ∀ x : BitString n, evalBitString Q₁ x ≠ 0 ↔ weight x % t = m % t := by
  subst ht
  refine ⟨modPrimePowIndicatorPoly F n (p ^ a) m,
    (totalDegree_modPrimePowIndicatorPoly_le F n (p ^ a) m).trans (Nat.sub_le _ _), fun x ↦ ?_⟩
  rw [evalBitString_modPrimePowIndicatorPoly F hp m x]
  split_ifs with h <;> simp [h]

/-- Binomial ball lower bound used in `claim_q2`: `N_D > e^{-ℓ} (√n / 3) C(n, ⌊n/2⌋ - t)`. -/
private lemma claim_q2_ball_lower {n t : ℕ} {ℓ : ℝ} (hn_gt : 20000 < n) (ht_gt : 1400 < t)
    (ht_lt_n : 14 * t < n) (ht_sq : (t : ℝ) ^ 2 = (n : ℝ) * ℓ)
    (ht_ge_sqrtn : 10 * Real.sqrt (n : ℝ) ≤ (t : ℝ)) :
    Real.exp (-ℓ) * (Real.sqrt (n : ℝ) / 3) * (n.choose (n / 2 - t) : ℝ) <
      ∑ j ∈ range (n / 2 - t - (t + 24) / 25 + 1), (n.choose j : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m := n / 2; set t₁ := (t + 24) / 25; set D := m - t - t₁
  set cmt := (n.choose (m - t) : ℝ)
  have hcmt_pos : 0 < cmt := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsub : Icc (m - t - 2 * t₁) D ⊆ range (D + 1) := fun j hj ↦
    mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
  have hND_step1 : (t₁ : ℝ) * (n.choose (m - t - 2 * t₁) : ℝ) ≤
      ∑ j ∈ range (D + 1), (n.choose j : ℝ) :=
    calc (t₁ : ℝ) * (n.choose (m - t - 2 * t₁) : ℝ)
        ≤ (#(Icc (m - t - 2 * t₁) D) : ℝ) * (n.choose (m - t - 2 * t₁) : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show t₁ ≤ _ by rw [Nat.card_Icc]; omega))
            (Nat.cast_nonneg _)
      _ = ∑ _j ∈ Icc (m - t - 2 * t₁) D, (n.choose (m - t - 2 * t₁) : ℝ) := by simp
      _ ≤ ∑ j ∈ Icc (m - t - 2 * t₁) D, (n.choose j : ℝ) := sum_le_sum fun j hj ↦ by
          exact_mod_cast Cslib.choose_le_choose_of_le_of_le_half (mem_Icc.mp hj).1
            (by have := (mem_Icc.mp hj).2; omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  have hbinom_lo : Real.exp (-ℓ) * cmt ≤ (n.choose (m - t - 2 * t₁) : ℝ) := by
    have hrat := (lemma_technical_binom (n := n) (r := t) (s := t + 2 * t₁) (by omega)
      (by omega)).1
    rw [show m - (t + 2 * t₁) = m - t - 2 * t₁ by omega, le_div_iff₀ hcmt_pos] at hrat
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hcmt_pos.le).trans hrat
    rw [le_div_iff₀ hn_pos]
    have ht₁_r : 25 * (t₁ : ℝ) ≤ (t : ℝ) + 24 := by exact_mod_cast Nat.mul_div_le (t + 24) 25
    have ht_r : (1400 : ℝ) < (t : ℝ) := by exact_mod_cast ht_gt
    have h2t₁ : 2 * (t₁ : ℝ) ≤ 11 * (t : ℝ) / 125 := by linarith only [ht₁_r, ht_r]
    have hs_r : ((t + 2 * t₁ : ℕ) : ℝ) ≤ 136 * (t : ℝ) / 125 := by push_cast; linarith only [h2t₁]
    rw [show ((t + 2 * t₁ : ℕ) : ℝ) - (t : ℝ) = 2 * (t₁ : ℝ) by push_cast; ring]
    have hprod : 8 * ((t + 2 * t₁ : ℕ) : ℝ) * (2 * (t₁ : ℝ)) ≤ (t : ℝ) ^ 2 :=
      calc 8 * ((t + 2 * t₁ : ℕ) : ℝ) * (2 * (t₁ : ℝ))
          ≤ 8 * (136 * (t : ℝ) / 125) * (11 * (t : ℝ) / 125) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_r (by norm_num)) h2t₁
              (by positivity) (by positivity)
        _ ≤ (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (t : ℝ)]
    linarith only [hprod, ht_sq]
  have ht₁_gt : Real.sqrt (n : ℝ) / 3 < (t₁ : ℝ) := by
    have ht₁_ge : (t : ℝ) ≤ 25 * (t₁ : ℝ) := by exact_mod_cast (show t ≤ 25 * t₁ by omega)
    linarith [Real.sqrt_pos.mpr hn_pos]
  calc Real.exp (-ℓ) * (Real.sqrt (n : ℝ) / 3) * cmt
      = (Real.sqrt (n : ℝ) / 3) * (Real.exp (-ℓ) * cmt) := by ring
    _ < (t₁ : ℝ) * (Real.exp (-ℓ) * cmt) := mul_lt_mul_of_pos_right ht₁_gt (by positivity)
    _ ≤ (t₁ : ℝ) * (n.choose (m - t - 2 * t₁) : ℝ) :=
        mul_le_mul_of_nonneg_left hbinom_lo (Nat.cast_nonneg _)
    _ ≤ _ := hND_step1

/-- Parameter bounds common to `claim_q2`, `lemma_special_case`, and `lemma_special_case_upper`. -/
private lemma special_case_param_bounds {n t : ℕ} {ε ℓ : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ ε) (hε_hi : ε ≤ Real.exp (-200))
    (ht_eq : (t : ℝ) = Real.sqrt ((n : ℝ) * ℓ))
    (hℓ_lo : 100 ≤ ℓ) (hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε)) :
    0 < ε ∧ Real.log ε ≤ -200 ∧ 20000 < n ∧ ℓ < (n : ℝ) / 200 ∧
      (t : ℝ) ^ 2 = (n : ℝ) * ℓ ∧ 1400 < t ∧ 14 * t < n := by
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    simpa using Real.log_lt_log (by norm_num) h2e
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have h2pow_eq : (2 : ℝ) ^ (-(n : ℝ) / 100) = Real.exp (-(n : ℝ) / 100 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hlogε_ge : -(n : ℝ) / 100 * Real.log 2 ≤ Real.log ε := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    rwa [h2pow_eq, Real.log_exp] at this
  have hlogε_le : Real.log ε ≤ -200 := by simpa using Real.log_le_log hε_pos hε_hi
  have hn_gt : 20000 < n := by
    have hn_r : (20000 : ℝ) < (n : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (200 : ℝ) ≤ (n : ℝ) / 100 * Real.log 2 := by linarith
      nlinarith
    exact_mod_cast hn_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2ℓ_le : 2 * ℓ ≤ -Real.log ε := by
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  have hℓ_lt_n : ℓ < (n : ℝ) / 200 := by
    have : 2 * ℓ < (n : ℝ) / 100 := by nlinarith
    linarith
  have ht_sq : (t : ℝ) ^ 2 = (n : ℝ) * ℓ := by rw [ht_eq, Real.sq_sqrt (by positivity)]
  have ht_gt : 1400 < t := by
    have htr : (1400 : ℝ) < (t : ℝ) := by
      have hn_r : (20000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
      have hsq : (1400 : ℝ) ^ 2 < (t : ℝ) ^ 2 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
    exact_mod_cast htr
  have ht_lt_n : 14 * t < n := by
    have htr : 14 * (t : ℝ) < (n : ℝ) := by
      have hsq : (14 * (t : ℝ)) ^ 2 < (n : ℝ) ^ 2 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
    exact_mod_cast htr
  exact ⟨hε_pos, hlogε_le, hn_gt, hℓ_lt_n, ht_sq, ht_gt, ht_lt_n⟩

/-- **Claim 3.7 (`clm:Q2`, `main.tex:516–519`)**: under the hypotheses of Lemma 3.1 (`lem:Dij`),
with `m = ⌊n / 2⌋` and `t₁ = ⌈t / 25⌉`, there exists `Q₂ ∈ F[x₁, …, xₙ]` of degree at most
`m - t - t₁` vanishing on `E₀ = {a ∈ {0, 1}^n_{m - t} | P(a) ≠ 0}` and on all `a ∈ {0, 1}^n`
with `|a| < m - t` and `|a| ≡ m (mod t)`, and not vanishing at some
`a' ∈ {0, 1}^n_m` with `P(a') ≠ 0`. -/
theorem claim_q2 {F : Type*} [Field F] {n t : ℕ} {ε ℓ : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ ε) (hε_hi : ε ≤ Real.exp (-200))
    (ht_eq : (t : ℝ) = Real.sqrt ((n : ℝ) * ℓ))
    (hℓ_lo : 100 ≤ ℓ) (hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε))
    {P : MvPolynomial (Fin n) F}
    (hP_lo : layerNonzeroProb (n / 2 - t) P ≤ ε)
    (hP_hi : Real.exp (-ℓ / 2) ≤ layerNonzeroProb (n / 2) P) :
    let m := n / 2
    let t₁ := (t + 24) / 25
    ∃ Q₂ : MvPolynomial (Fin n) F,
      Q₂.totalDegree ≤ m - t - t₁ ∧
      (∀ a ∈ nonzeroLayer (m - t) P, evalBitString Q₂ a = 0) ∧
      (∀ a : BitString n, weight a < m - t → weight a % t = m % t → evalBitString Q₂ a = 0) ∧
      (∃ a' ∈ nonzeroLayer m P, evalBitString Q₂ a' ≠ 0) := by
  classical
  obtain ⟨hε_pos, hlogε_le, hn_gt, hℓ_lt_n, ht_sq, ht_gt, ht_lt_n⟩ :=
    special_case_param_bounds hε_lo hε_hi ht_eq hℓ_lo hℓ_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hℓ_pos : 0 < ℓ := by linarith
  have h2ℓ_le : 2 * ℓ ≤ -Real.log ε := by
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  have hε_le_2ℓ : ε ≤ Real.exp (-2 * ℓ) := by
    rw [← Real.exp_log hε_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have ht_ge_sqrtn : 10 * Real.sqrt (n : ℝ) ≤ (t : ℝ) := by
    rw [ht_eq, Real.sqrt_mul (by positivity)]
    have h10 : (10 : ℝ) ≤ Real.sqrt ℓ := by
      rw [show (10 : ℝ) = Real.sqrt 100 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      exact Real.sqrt_le_sqrt hℓ_lo
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have ht_gt_ℓ : 14 * ℓ < (t : ℝ) := by
    have hsq : (14 * ℓ) ^ 2 < (t : ℝ) ^ 2 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
  set m := n / 2
  set t₁ := (t + 24) / 25
  set D := m - t - t₁
  have hs_bound : 4 * (t + 2 * t₁) ≤ n := by omega
  have hmt_le_n : m - t ≤ n := by omega
  have hm_le_n : m ≤ n := Nat.div_le_self n 2
  set cm := (n.choose m : ℝ)
  set cmt := (n.choose (m - t) : ℝ)
  have hcm_pos : 0 < cm := Nat.cast_pos.mpr (Nat.choose_pos hm_le_n)
  have hcmt_pos : 0 < cmt := Nat.cast_pos.mpr (Nat.choose_pos hmt_le_n)
  set E₀ := nonzeroLayer (m - t) P
  set Elow : Finset (BitString n) :=
    univ.filter (fun a : BitString n ↦ weight a < m - t ∧ weight a % t = m % t)
  set E := E₀ ∪ Elow
  set E₁' := nonzeroLayer m P
  -- Step 1: Upper bound `#E ≤ 3 * exp (-2 * ℓ) * cmt`
  have hE₀_le : (#E₀ : ℝ) ≤ ε * cmt := (div_le_iff₀ hcmt_pos).mp hP_lo
  have hElow_le : (#Elow : ℝ) ≤ 2 * Real.exp (-2 * ℓ) * cmt := by
    set J : Finset ℕ := (range (m - t)).filter (fun j ↦ j % t = m % t)
    have hElow_eq : Elow = J.biUnion (fun j ↦ weightLayer n j) := by
      ext a
      simp only [Elow, J, mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_weightLayer]
      exact ⟨fun h ↦ ⟨weight a, h, rfl⟩, fun ⟨j, hj, hja⟩ ↦ hja ▸ hj⟩
    have hElow_card : (#Elow : ℝ) = ∑ j ∈ J, (n.choose j : ℝ) := by
      have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j ↦ weightLayer n j) := by
        intro j₁ _ j₂ _ hne
        refine disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
        rw [mem_weightLayer] at ha₁ ha₂
        omega
      rw [hElow_eq, card_biUnion hdisj, Nat.cast_sum]
      exact sum_congr rfl fun j _ ↦ by rw [card_weightLayer]
    rw [hElow_card]
    set J₁ := J.filter (fun j ↦ 4 * (m - j) ≤ n)
    set J₂ := J.filter (fun j ↦ ¬ (4 * (m - j) ≤ n))
    have hsplit : ∑ j ∈ J, (n.choose j : ℝ) =
        (∑ j ∈ J₁, (n.choose j : ℝ)) + (∑ j ∈ J₂, (n.choose j : ℝ)) :=
      (sum_filter_add_sum_filter_not J (fun j ↦ 4 * (m - j) ≤ n) _).symm
    rw [hsplit]
    -- Sub-sum 1: `j ∈ J₁` satisfies `m - j = (k + 1) * t` with `1 ≤ k` and `4 * (m - j) ≤ n`
    set r₀ := Real.exp (-2 * ℓ)
    have hr₀_pos : 0 < r₀ := Real.exp_pos _
    have hr₀_lt : r₀ ≤ 1 / 3 := by
      have h1 : r₀ ≤ Real.exp (-200) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (3 : ℝ) ≤ Real.exp 200 := by
        linarith [Real.add_one_le_exp (200 : ℝ)]
      have h3 : Real.exp (-200) ≤ 1 / 3 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      exact h1.trans h3
    have hJ₁_le : ∑ j ∈ J₁, (n.choose j : ℝ) ≤ (3 / 2) * r₀ * cmt := by
      set K := m / t
      have hinj : ∀ j ∈ J₁, ∃ k ∈ range K, m - j = (k + 2) * t := by
        intro j hj
        have hjJ := (mem_filter.mp hj).1
        rw [mem_filter, mem_range] at hjJ
        obtain ⟨hjlt, hjmod⟩ := hjJ
        have hdvd : t ∣ m - j := by
          have hm_eq : m = j + (m - j) := by omega
          have h1 : (j + (m - j)) % t = j % t := by rw [← hm_eq, hjmod]
          exact Nat.dvd_of_mod_eq_zero (by
            have h2 : m - j = t * ((m - j) / t) + (m - j) % t := (Nat.div_add_mod _ _).symm
            have h3 : (j + (m - j) % t) % t = j % t := by
              have := h1
              rwa [h2, ← add_assoc, add_comm j, add_assoc, Nat.mul_add_mod] at this
            have hlt : (m - j) % t < t := Nat.mod_lt _ (by omega)
            have hjt : j % t < t := Nat.mod_lt _ (by omega)
            by_cases hsum : j % t + (m - j) % t < t
            · have h4 : (j + (m - j) % t) % t = j % t + (m - j) % t := by
                rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt hsum]
              omega
            · set d := j % t + (m - j) % t - t
              have h4 : (j + (m - j) % t) % t = d := by
                have hlt3 : d < t := by omega
                have hsub : j % t + (m - j) % t = t + d := by omega
                rw [Nat.add_mod, Nat.mod_mod, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt3]
              omega)
        obtain ⟨q, hq⟩ := hdvd
        rw [mul_comm] at hq
        have hq2 : 2 ≤ q := by
          rcases q with _ | _ | q
          · simp at hq; omega
          · simp at hq; omega
          · omega
        have hqle : q ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        refine ⟨q - 2, mem_range.mpr (by omega), ?_⟩
        rw [show q - 2 + 2 = q by omega, hq]
      have hterm : ∀ j ∈ J₁, (n.choose j : ℝ) ≤ r₀ ^ ((m - j) / t - 1) * cmt := by
        intro j hj
        have hj4 : 4 * (m - j) ≤ n := (mem_filter.mp hj).2
        have hjlt : j < m - t := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
        obtain ⟨k, _, hs_eq⟩ := hinj j hj
        set s := m - j
        have hrs : t ≤ s := by rw [hs_eq]; nlinarith
        have hrat := (lemma_technical_binom (n := n) hrs hj4).2
        have hmj : m - s = j := by omega
        rw [hmj, div_le_iff₀ hcmt_pos] at hrat
        refine hrat.trans (mul_le_mul_of_nonneg_right ?_ hcmt_pos.le)
        have hdiv : s / t - 1 = k + 1 := by
          rw [hs_eq, Nat.mul_div_cancel _ (by omega)]; omega
        rw [hdiv, show r₀ ^ (k + 1) = Real.exp (-2 * ℓ * ((k : ℝ) + 1)) by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
        refine Real.exp_le_exp.mpr ?_
        have hsr : (s : ℝ) - (t : ℝ) = ((k : ℝ) + 1) * (t : ℝ) := by
          have : (s : ℝ) = ((k : ℝ) + 2) * (t : ℝ) := by exact_mod_cast hs_eq
          linarith
        have hexp_eq : -2 * (t : ℝ) * ((s : ℝ) - t) / n = -2 * ℓ * ((k : ℝ) + 1) := by
          rw [hsr, show -2 * (t : ℝ) * (((k : ℝ) + 1) * (t : ℝ)) =
            -2 * ((k : ℝ) + 1) * (t : ℝ) ^ 2 by ring, ht_sq]
          field_simp
        linarith
      calc
        ∑ j ∈ J₁, (n.choose j : ℝ)
          ≤ ∑ j ∈ J₁, r₀ ^ ((m - j) / t - 1) * cmt := sum_le_sum hterm
        _ = (∑ j ∈ J₁, r₀ ^ ((m - j) / t - 1)) * cmt := (sum_mul _ _ _).symm
        _ ≤ (∑ k ∈ range K, r₀ ^ (k + 1)) * cmt := by
            refine mul_le_mul_of_nonneg_right ?_ hcmt_pos.le
            have hsub : J₁.image (fun j ↦ (m - j) / t - 2) ⊆ range K := by
              intro k hk
              obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
              obtain ⟨k', hk', hmj⟩ := hinj j hj
              rwa [hmj, Nat.mul_div_cancel _ (by omega), show k' + 2 - 2 = k' by omega]
            have hinj_map : Set.InjOn (fun j ↦ (m - j) / t - 2) (J₁ : Set ℕ) := by
              intro j₁ hj₁ j₂ hj₂ heq
              have hlt₁ : j₁ < m - t :=
                mem_range.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hj₁)).1).1
              have hlt₂ : j₂ < m - t :=
                mem_range.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hj₂)).1).1
              obtain ⟨k₁, _, h₁⟩ := hinj j₁ hj₁
              obtain ⟨k₂, _, h₂⟩ := hinj j₂ hj₂
              have hm₁ : (m - j₁) / t - 2 = k₁ := by
                rw [h₁, Nat.mul_div_cancel _ (by omega)]; omega
              have hm₂ : (m - j₂) / t - 2 = k₂ := by
                rw [h₂, Nat.mul_div_cancel _ (by omega)]; omega
              dsimp only at heq
              rw [hm₁, hm₂] at heq; subst heq; omega
            calc
              ∑ j ∈ J₁, r₀ ^ ((m - j) / t - 1)
                = ∑ j ∈ J₁, r₀ ^ (((m - j) / t - 2) + 1) := sum_congr rfl fun j hj ↦ by
                    obtain ⟨k, _, hmj⟩ := hinj j hj
                    rw [hmj, Nat.mul_div_cancel _ (by omega)]; congr 1
              _ = ∑ k ∈ J₁.image (fun j ↦ (m - j) / t - 2), r₀ ^ (k + 1) :=
                    (sum_image (f := fun k ↦ r₀ ^ (k + 1)) hinj_map).symm
              _ ≤ ∑ k ∈ range K, r₀ ^ (k + 1) :=
                    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr₀_pos.le _
        _ ≤ ((3 / 2) * r₀) * cmt := by
            refine mul_le_mul_of_nonneg_right ?_ hcmt_pos.le
            have hgeom : (∑ k ∈ range K, r₀ ^ k) * (1 - r₀) = 1 - r₀ ^ K := by
              have h0 := geom_sum_mul r₀ K; linarith only [h0]
            have hsum_le : ∑ k ∈ range K, r₀ ^ k ≤ 3 / 2 := by
              have hpow_nn : 0 ≤ r₀ ^ K := pow_nonneg hr₀_pos.le K
              have h1 : (∑ k ∈ range K, r₀ ^ k) * (1 - r₀) ≤ 1 := by
                linarith only [hgeom, hpow_nn]
              have h2 : (2 / 3 : ℝ) ≤ 1 - r₀ := by linarith only [hr₀_lt]
              have hnn : 0 ≤ ∑ k ∈ range K, r₀ ^ k :=
                sum_nonneg fun k _ ↦ pow_nonneg hr₀_pos.le k
              have h3 : (∑ k ∈ range K, r₀ ^ k) * (2 / 3) ≤
                  (∑ k ∈ range K, r₀ ^ k) * (1 - r₀) :=
                mul_le_mul_of_nonneg_left h2 hnn
              linarith only [h1, h3]
            calc
              ∑ k ∈ range K, r₀ ^ (k + 1) = r₀ * ∑ k ∈ range K, r₀ ^ k := by
                rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
              _ ≤ r₀ * (3 / 2) := mul_le_mul_of_nonneg_left hsum_le hr₀_pos.le
              _ = (3 / 2) * r₀ := mul_comm _ _
        _ = (3 / 2) * r₀ * cmt := by ring
    -- Sub-sum 2: `j ∈ J₂` has `4 * (m - j) > n`, so `j ≤ m - ⌊n / 4⌋`
    have hJ₂_le : ∑ j ∈ J₂, (n.choose j : ℝ) ≤ (1 / 2) * r₀ * cmt := by
      set s₀ := n / 4
      have hts₀ : t ≤ s₀ := by omega
      have hs₀4 : 4 * s₀ ≤ n := Nat.mul_div_le n 4
      have hcs₀ : (n.choose (m - s₀) : ℝ) ≤
          Real.exp (-2 * (t : ℝ) * ((s₀ : ℝ) - t) / n) * cmt :=
        (div_le_iff₀ hcmt_pos).mp (lemma_technical_binom (n := n) hts₀ hs₀4).2
      have hterm₂ : ∀ j ∈ J₂, (n.choose j : ℝ) ≤ (n.choose (m - s₀) : ℝ) := by
        intro j hj
        have hj4 : ¬ (4 * (m - j) ≤ n) := (mem_filter.mp hj).2
        have hj_le : j ≤ m - s₀ := by omega
        exact_mod_cast Cslib.choose_le_choose_of_le_of_le_half hj_le (by omega)
      have hcard₂ : (#J₂ : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : #J₂ ≤ m := by
          refine (card_le_card ((filter_subset _ J).trans (filter_subset _ _))).trans ?_
          rw [card_range]; omega
        have h2 : (m : ℝ) ≤ (n : ℝ) / 2 := by
          have hm2 : 2 * m ≤ n := Nat.mul_div_le n 2
          have hm2r : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm2
          linarith only [hm2r]
        exact (show (#J₂ : ℝ) ≤ (m : ℝ) from by exact_mod_cast h1).trans h2
      have hexp_bound : ((n : ℝ) / 2) * Real.exp (-2 * (t : ℝ) * ((s₀ : ℝ) - t) / n) ≤
          (1 / 2) * r₀ := by
        have hs₀_sub : (n : ℝ) / 6 ≤ (s₀ : ℝ) - (t : ℝ) := by
          have hs₀_ge : n ≤ 4 * s₀ + 3 := by dsimp only [s₀]; omega
          have hs₀_r : (n : ℝ) ≤ 4 * (s₀ : ℝ) + 3 := by exact_mod_cast hs₀_ge
          have ht_r : 14 * (t : ℝ) < (n : ℝ) := by exact_mod_cast ht_lt_n
          have hn_r : (20000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
          linarith only [hs₀_r, ht_r, hn_r]
        have hexp_le : -2 * (t : ℝ) * ((s₀ : ℝ) - t) / n ≤ -(t : ℝ) / 7 - 2 * ℓ := by
          have h1 : (t : ℝ) / 3 ≤ 2 * (t : ℝ) * ((s₀ : ℝ) - t) / n := by
            rw [le_div_iff₀ hn_pos]
            have hmul := mul_le_mul_of_nonneg_left hs₀_sub
              (show (0 : ℝ) ≤ 2 * (t : ℝ) by positivity)
            linarith only [hmul]
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          have hneg : -2 * (t : ℝ) * ((s₀ : ℝ) - t) / n =
              -(2 * (t : ℝ) * ((s₀ : ℝ) - t) / n) := by ring
          linarith only [h1, hneg, ht_gt_ℓ, ht0]
        have hn_lt_exp : (n : ℝ) ≤ Real.exp ((t : ℝ) / 7) := by
          have hsn : Real.sqrt (n : ℝ) ≤ (t : ℝ) / 7 := by
            have hnn := Real.sqrt_nonneg (n : ℝ)
            linarith only [ht_ge_sqrtn, hnn]
          refine le_trans ?_ (Real.exp_le_exp.mpr hsn)
          have hpow := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg (n : ℝ)) 5
          have h4 : (Real.sqrt (n : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) ≤
              ∑ i ∈ range 5, (Real.sqrt (n : ℝ)) ^ i / (i.factorial : ℝ) :=
            single_le_sum (f := fun i : ℕ ↦ (Real.sqrt (n : ℝ)) ^ i / (i.factorial : ℝ))
              (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))
          have hsq4 : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
            rw [show (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 by ring,
              Real.sq_sqrt hn_pos.le]
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hsq4, hfac] at h4
          have hn_r : (24 : ℝ) ≤ (n : ℝ) := by
            have h0 : (20000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
            linarith only [h0]
          have h24 : 24 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hn_r hn_pos.le
          linarith only [hpow, h4, h24]
        calc
          ((n : ℝ) / 2) * Real.exp (-2 * (t : ℝ) * ((s₀ : ℝ) - t) / n)
            ≤ ((n : ℝ) / 2) * Real.exp (-(t : ℝ) / 7 - 2 * ℓ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
          _ = (1 / 2) * ((n : ℝ) * Real.exp (-(t : ℝ) / 7)) * r₀ := by
              dsimp only [r₀]
              rw [show -(t : ℝ) / 7 - 2 * ℓ = (-(t : ℝ) / 7) + (-2 * ℓ) by ring, Real.exp_add]
              ring
          _ ≤ (1 / 2) * 1 * r₀ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
                hr₀_pos.le
              rw [show -(t : ℝ) / 7 = -((t : ℝ) / 7) by ring, Real.exp_neg]
              exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hn_lt_exp)
          _ = (1 / 2) * r₀ := by ring
      calc
        ∑ j ∈ J₂, (n.choose j : ℝ)
          ≤ ∑ _j ∈ J₂, (n.choose (m - s₀) : ℝ) := sum_le_sum hterm₂
        _ = (#J₂ : ℝ) * (n.choose (m - s₀) : ℝ) := by simp
        _ ≤ ((n : ℝ) / 2) * (Real.exp (-2 * (t : ℝ) * ((s₀ : ℝ) - t) / n) * cmt) :=
            mul_le_mul hcard₂ hcs₀ (Nat.cast_nonneg _) (by positivity)
        _ = (((n : ℝ) / 2) * Real.exp (-2 * (t : ℝ) * ((s₀ : ℝ) - t) / n)) * cmt := by ring
        _ ≤ ((1 / 2) * r₀) * cmt := mul_le_mul_of_nonneg_right hexp_bound hcmt_pos.le
        _ = (1 / 2) * r₀ * cmt := by ring
    linarith only [hElow_card, hsplit, hJ₁_le, hJ₂_le]
  have hE_le : (#E : ℝ) ≤ 3 * Real.exp (-2 * ℓ) * cmt := by
    have hcard : (#E : ℝ) ≤ (#E₀ : ℝ) + (#Elow : ℝ) := by exact_mod_cast card_union_le E₀ Elow
    have hε2 : ε ≤ Real.exp (-2 * ℓ) := by
      rw [← Real.exp_log hε_pos]; exact Real.exp_le_exp.mpr (by linarith only [h2ℓ_le])
    have hεc : ε * cmt ≤ Real.exp (-2 * ℓ) * cmt := mul_le_mul_of_nonneg_right hε2 hcmt_pos.le
    linarith only [hcard, hE₀_le, hElow_le, hεc]
  -- Step 2: Lower bound `N_D > exp (-ℓ) * (√n / 3) * cmt`
  set ND : ℝ := ∑ j ∈ range (D + 1), (n.choose j : ℝ)
  have hND_gt : Real.exp (-ℓ) * (Real.sqrt (n : ℝ) / 3) * cmt < ND :=
    claim_q2_ball_lower hn_gt ht_gt ht_lt_n ht_sq ht_ge_sqrtn
  -- Step 3: Nie-Wang + central binomial lower bound gives `#(degreeClosure F D E) < #E₁'`
  have hND_pos : 0 < ND := lt_trans (by positivity) hND_gt
  have hNW := theorem_nie_wang F (show D ≤ n by omega) E
  have hcl_lt : (#(degreeClosure F D E) : ℝ) < (#E₁' : ℝ) := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcl_le : (#(degreeClosure F D E) : ℝ) ≤ ((#E : ℝ) / ND) * (2 : ℝ) ^ n :=
      (div_le_iff₀ h2n_pos).mp hNW
    have hrat_lt : (#E : ℝ) / ND < 9 * Real.exp (-ℓ) / Real.sqrt (n : ℝ) := by
      rw [div_lt_iff₀ hND_pos]
      have h1 : 9 * Real.exp (-ℓ) / Real.sqrt (n : ℝ) *
          (Real.exp (-ℓ) * (Real.sqrt (n : ℝ) / 3) * cmt) =
          3 * Real.exp (-2 * ℓ) * cmt := by
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
        calc 9 * Real.exp (-ℓ) / Real.sqrt (n : ℝ) *
              (Real.exp (-ℓ) * (Real.sqrt (n : ℝ) / 3) * cmt)
            = 3 * (Real.exp (-ℓ) * Real.exp (-ℓ)) *
                (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) * cmt := by ring
          _ = 3 * Real.exp (-2 * ℓ) * cmt := by rw [← Real.exp_add, div_self hsn_ne]; ring_nf
      calc
        (#E : ℝ) ≤ 3 * Real.exp (-2 * ℓ) * cmt := hE_le
        _ = (9 * Real.exp (-ℓ) / Real.sqrt (n : ℝ)) *
              (Real.exp (-ℓ) * (Real.sqrt (n : ℝ) / 3) * cmt) := h1.symm
        _ < (9 * Real.exp (-ℓ) / Real.sqrt (n : ℝ)) * ND :=
            mul_lt_mul_of_pos_left hND_gt (by positivity)
    have h9_le : 9 * Real.exp (-ℓ) ≤ (1 / 2) * Real.exp (-ℓ / 2) := by
      have h18 : (18 : ℝ) ≤ Real.exp (ℓ / 2) := by
        have h0 := Real.add_one_le_exp (ℓ / 2); linarith only [h0, hℓ_lo]
      have heq : Real.exp (-ℓ) = Real.exp (-ℓ / 2) * (Real.exp (ℓ / 2))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
      rw [heq]
      have hinv : (Real.exp (ℓ / 2))⁻¹ ≤ 1 / 18 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h18
      have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg (-ℓ / 2))
      linarith only [hmul]
    have hstirling : (2 : ℝ) ^ n / (2 * Real.sqrt (n : ℝ)) ≤ cm :=
      PaperLib.BooleanCube.choose_half_ge_two_pow_div (by omega)
    have hE₁'_ge : Real.exp (-ℓ / 2) * cm ≤ (#E₁' : ℝ) :=
      (le_div_iff₀ hcm_pos).mp hP_hi
    calc
      (#(degreeClosure F D E) : ℝ)
        ≤ ((#E : ℝ) / ND) * (2 : ℝ) ^ n := hcl_le
      _ < (9 * Real.exp (-ℓ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ n :=
          mul_lt_mul_of_pos_right hrat_lt h2n_pos
      _ = (9 * Real.exp (-ℓ)) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) := by ring
      _ ≤ ((1 / 2) * Real.exp (-ℓ / 2)) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h9_le (by positivity)
      _ = Real.exp (-ℓ / 2) * ((2 : ℝ) ^ n / (2 * Real.sqrt (n : ℝ))) := by ring
      _ ≤ Real.exp (-ℓ / 2) * cm := mul_le_mul_of_nonneg_left hstirling (by positivity)
      _ ≤ (#E₁' : ℝ) := hE₁'_ge
  have hcard_lt : #(degreeClosure F D E) < #E₁' := by exact_mod_cast hcl_lt
  have hnot_sub : ¬ (E₁' ⊆ degreeClosure F D E) := fun hsub ↦
    not_lt_of_ge (card_le_card hsub) hcard_lt
  obtain ⟨a', ha'₁, ha'₂⟩ := not_subset.mp hnot_sub
  obtain ⟨Q₂, _, hQ₂deg, hQ₂van, hQ₂nz⟩ := exists_poly_of_notMem_degreeClosure ha'₂
  refine ⟨Q₂, hQ₂deg, fun a ha ↦ hQ₂van a (mem_union_left _ ha),
    fun a hlt hmod ↦ hQ₂van a (mem_union_right _ (mem_filter.mpr ⟨mem_univ a, hlt, hmod⟩)),
    a', ha'₁, hQ₂nz⟩

/-- **Lemma 3.1 (`lem:Dij`, `main.tex:407–417`, special case of the main lemma)**: over a field
`F` of prime characteristic `p`, for any `n : ℕ`, `ε ∈ [2^{-n / 100}, e^{-200}]`, integer
`t = p^a` equal to `√(n ℓ)` for some `ℓ ∈ [100, (1 / 2) ln (1 / ε)]`, and polynomial
`P ∈ F[x₁, …, xₙ]` with `Pr_{a ~ {0, 1}^n_{⌊n/2⌋ - t}}[P(a) ≠ 0] ≤ ε` and
`Pr_{a ~ {0, 1}^n_{⌊n/2⌋}}[P(a) ≠ 0] ≥ e^{-ℓ / 2}`, we have `deg(P) ≥ t / 25` (indeed
`deg(P) ≥ ⌈t / 25⌉`). -/
theorem lemma_special_case {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n t a : ℕ} {ε ℓ : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ ε) (hε_hi : ε ≤ Real.exp (-200))
    (ht_pow : t = p ^ a) (ht_eq : (t : ℝ) = Real.sqrt ((n : ℝ) * ℓ))
    (hℓ_lo : 100 ≤ ℓ) (hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε))
    {P : MvPolynomial (Fin n) F}
    (hP_lo : layerNonzeroProb (n / 2 - t) P ≤ ε)
    (hP_hi : Real.exp (-ℓ / 2) ≤ layerNonzeroProb (n / 2) P) :
    (t : ℝ) / 25 ≤ (P.totalDegree : ℝ) := by
  classical
  set m := n / 2
  set t₁ := (t + 24) / 25
  obtain ⟨Q₁, hQ₁deg, hQ₁iff⟩ := claim_q1 (F := F) hp (n := n) (m := m) ht_pow
  obtain ⟨Q₂, hQ₂deg, hQ₂E₀, hQ₂low, a', ha'mem, hQ₂a'⟩ :=
    claim_q2 hε_lo hε_hi ht_eq hℓ_lo hℓ_hi hP_lo hP_hi
  have ht_pos : 0 < t := ht_pow ▸ pow_pos hp.pos a
  set R := multilinearize (P * Q₁ * Q₂)
  have hR_ml : R ∈ restrictDegree (Fin n) F 1 := multilinearize_mem_restrictDegree _
  have hR_eval : ∀ x : BitString n,
      evalBitString R x = evalBitString P x * evalBitString Q₁ x * evalBitString Q₂ x := by
    intro x
    simp [R, evalBitString_multilinearize, mul_assoc]
  rw [nonzeroLayer, mem_filter] at ha'mem
  have ha'_wt : weight a' = m := mem_weightLayer.mp ha'mem.1
  have ha'_P : evalBitString P a' ≠ 0 := ha'mem.2
  have ha'_Q₁ : evalBitString Q₁ a' ≠ 0 := (hQ₁iff a').mpr (by rw [ha'_wt])
  have hR_a' : evalBitString R a' ≠ 0 := by
    rw [hR_eval]
    exact mul_ne_zero (mul_ne_zero ha'_P ha'_Q₁) hQ₂a'
  have hR_ne : R ≠ 0 := by
    intro h0; simp [h0] at hR_a'
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have hmt_eq : m - t = 0 := by omega
    have hlo0 : layerNonzeroProb 0 P ≤ ε := by simpa [hmt_eq] using hP_lo
    have hhi0 : Real.exp (-ℓ / 2) ≤ layerNonzeroProb 0 P := by simpa [hm_eq] using hP_hi
    have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hε_lt : ε < Real.exp (-ℓ / 2) := by
      rw [← Real.exp_log hε_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hR_van : ∀ x : BitString n, weight x < m → evalBitString R x = 0 := by
    intro x hx
    rw [hR_eval]
    by_cases hmod : weight x % t = m % t
    · by_cases hlt : weight x < m - t
      · simp [hQ₂low x hlt hmod]
      · have hwt : weight x = m - t := by
          by_contra hne
          set d := m - weight x
          have hd : d < t := by omega
          have h1 : (weight x + d) % t = weight x % t := by
            rw [show weight x + d = m by omega, hmod]
          have hw := Nat.mod_lt (weight x) ht_pos
          by_cases hs : weight x % t + d < t
          · rw [Nat.add_mod, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hs] at h1; omega
          · set d₂ := weight x % t + d - t
            have hlt3 : d₂ < t := by omega
            have hsub : weight x % t + d = t + d₂ := by omega
            rw [Nat.add_mod, Nat.mod_eq_of_lt hd, hsub, Nat.add_mod_left,
              Nat.mod_eq_of_lt hlt3] at h1
            omega
        by_cases hPx : evalBitString P x = 0
        · simp [hPx]
        · have hxE₀ : x ∈ nonzeroLayer (m - t) P := by
            rw [nonzeroLayer]; exact mem_filter.mpr ⟨mem_weightLayer.mpr hwt, hPx⟩
          simp [hQ₂E₀ x hxE₀]
    · have hQ₁0 : evalBitString Q₁ x = 0 := by
        by_contra hne; exact hmod ((hQ₁iff x).mp hne)
      simp [hQ₁0]
  have hm_le_R : m ≤ R.totalDegree := by
    by_contra hlt
    have hd : R.totalDegree ≤ m - 1 := by omega
    obtain ⟨x, hdist, hRx⟩ := fact_int_set hR_ml hd hR_ne (fun _ ↦ false)
    rw [hammingDist_false_eq_weight] at hdist
    exact hRx (hR_van x (by omega))
  have hR_deg_le : R.totalDegree ≤ P.totalDegree + Q₁.totalDegree + Q₂.totalDegree := by
    refine (totalDegree_multilinearize_le _).trans ?_
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_mul _ _) _)
  have ht₁_le_m : t + t₁ ≤ m := by
    by_contra hgt
    have hD0 : m - t - t₁ = 0 := by omega
    have hQ₂0 : Q₂.totalDegree = 0 := by omega
    have hQ₂C : Q₂ = C (Q₂.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hQ₂0
    have hc : Q₂.coeff 0 ≠ 0 := by rw [hQ₂C, evalBitString_C] at hQ₂a'; exact hQ₂a'
    have h0 : ∀ a ∈ nonzeroLayer (m - t) P, False := fun a ha ↦ by
      have := hQ₂E₀ a ha; rw [hQ₂C, evalBitString_C] at this; exact hc this
    have hlow : ∀ a : BitString n, weight a < m - t → weight a % t = m % t → False :=
      fun a h₁ h₂ ↦ by have := hQ₂low a h₁ h₂; rw [hQ₂C, evalBitString_C] at this; exact hc this
    have h14n : 14 * t < n :=
      (special_case_param_bounds hε_lo hε_hi ht_eq hℓ_lo hℓ_hi).2.2.2.2.2.2
    have h2t : 2 * t < m := by dsimp only [m]; omega
    have hmod_lt : m % t < t := Nat.mod_lt m ht_pos
    set x₀ := canonicalWeightVec n (m % t)
    have hx₀_wt : weight x₀ = m % t := weight_canonicalWeightVec (by omega)
    exact hlow x₀ (by rw [hx₀_wt]; omega) (by rw [hx₀_wt, Nat.mod_mod])
  have ht₁_le_P : t₁ ≤ P.totalDegree := by omega
  have ht_le_t₁ : (t : ℝ) / 25 ≤ (t₁ : ℝ) := by
    have : t ≤ 25 * t₁ := by omega
    have : (t : ℝ) ≤ 25 * (t₁ : ℝ) := by exact_mod_cast this
    linarith
  exact ht_le_t₁.trans (by exact_mod_cast ht₁_le_P)

/-- **Remark 3.2 (`rem:negation`, `main.tex:419–422`)**: by replacing each `xᵢ` with `1 - xᵢ`,
Lemma 3.1 also holds when `⌊n / 2⌋ - t` and `⌊n / 2⌋` are replaced by `⌈n / 2⌉ + t` and `⌈n / 2⌉`
respectively. -/
theorem lemma_special_case_upper {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n t a : ℕ} {ε ℓ : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ ε) (hε_hi : ε ≤ Real.exp (-200))
    (ht_pow : t = p ^ a) (ht_eq : (t : ℝ) = Real.sqrt ((n : ℝ) * ℓ))
    (hℓ_lo : 100 ≤ ℓ) (hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε))
    {P : MvPolynomial (Fin n) F}
    (hP_lo : layerNonzeroProb ((n + 1) / 2 + t) P ≤ ε)
    (hP_hi : Real.exp (-ℓ / 2) ≤ layerNonzeroProb ((n + 1) / 2) P) :
    (t : ℝ) / 25 ≤ (P.totalDegree : ℝ) := by
  have ht_le : t ≤ n / 2 := by
    have : 14 * t < n :=
      (special_case_param_bounds hε_lo hε_hi ht_eq hℓ_lo hℓ_hi).2.2.2.2.2.2
    omega
  set Q := negateInputsPoly P
  have hQ_lo : layerNonzeroProb (n / 2 - t) Q ≤ ε := by
    rw [layerNonzeroProb_negateInputsPoly (by omega),
      show n - (n / 2 - t) = (n + 1) / 2 + t by omega]
    exact hP_lo
  have hQ_hi : Real.exp (-ℓ / 2) ≤ layerNonzeroProb (n / 2) Q := by
    rw [layerNonzeroProb_negateInputsPoly (Nat.div_le_self n 2),
      show n - n / 2 = (n + 1) / 2 by omega]
    exact hP_hi
  have hQ_deg := lemma_special_case hp hε_lo hε_hi ht_pow ht_eq hℓ_lo hℓ_hi hQ_lo hQ_hi
  exact hQ_deg.trans (by exact_mod_cast totalDegree_negateInputsPoly_le P)

/-! ### Section 3.2: Permutation averaging, repetition lemma, and general case (`lem:main`) -/

private lemma exists_perm_comp_eq {n M : ℕ} {b₁ b₂ : BitString n}
    (hb₁ : weight b₁ = M) (hb₂ : weight b₂ = M) :
    ∃ τ : Equiv.Perm (Fin n), b₁ ∘ τ = b₂ := by
  classical
  let S₁ : Set (Fin n) := {i | b₁ i = true}
  let S₂ : Set (Fin n) := {i | b₂ i = true}
  have hcard₁ : Fintype.card S₁ = M := by
    have : Fintype.card S₁ = #(univ.filter (fun i : Fin n ↦ b₁ i = true)) :=
      Fintype.card_ofFinset _ fun _ ↦ by simp [S₁]
    exact this.trans hb₁
  have hcard₂ : Fintype.card S₂ = M := by
    have : Fintype.card S₂ = #(univ.filter (fun i : Fin n ↦ b₂ i = true)) :=
      Fintype.card_ofFinset _ fun _ ↦ by simp [S₂]
    exact this.trans hb₂
  have hcard₁c : Fintype.card (S₁ᶜ : Set (Fin n)) = n - M := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hcard₁]
  have hcard₂c : Fintype.card (S₂ᶜ : Set (Fin n)) = n - M := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hcard₂]
  let eT : S₂ ≃ S₁ := Fintype.equivOfCardEq (hcard₂.trans hcard₁.symm)
  let eF : (S₂ᶜ : Set (Fin n)) ≃ (S₁ᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq (hcard₂c.trans hcard₁c.symm)
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl S₂).symm.trans ((Equiv.sumCongr eT eF).trans (Equiv.Set.sumCompl S₁))
  refine ⟨τ, ?_⟩
  funext i
  by_cases hi : b₂ i = true
  · have hi₂ : i ∈ S₂ := hi
    have hτ : τ i = (eT ⟨i, hi₂⟩ : Fin n) := by simp [τ, Equiv.Set.sumCompl_symm_apply_of_mem hi₂]
    have h₁ : b₁ (τ i) = true := by rw [hτ]; exact (eT ⟨i, hi₂⟩).2
    simp [h₁, hi]
  · have hi₂ : i ∈ S₂ᶜ := hi
    have hτ : τ i = (eF ⟨i, hi₂⟩ : Fin n) := by
      simp [τ, Equiv.Set.sumCompl_symm_apply_of_notMem hi₂]
    have h₁ : b₁ (τ i) ≠ true := by rw [hτ]; exact (eF ⟨i, hi₂⟩).2
    cases hb₁i : b₁ (τ i) <;> cases hb₂i : b₂ i <;> simp_all

private lemma avg_perm_eq_avg_weightLayer {n M : ℕ} {z : BitString n} (hz : weight z = M)
    (g : BitString n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), g (z ∘ σ)) / (n.factorial : ℝ) =
      (∑ b ∈ weightLayer n M, g b) / (n.choose M : ℝ) := by
  classical
  have hM : M ≤ n := by
    rw [← hz]; simpa [weight] using card_filter_le (univ : Finset (Fin n)) (fun i ↦ z i = true)
  set fib : BitString n → Finset (Equiv.Perm (Fin n)) :=
    fun b ↦ univ.filter (fun σ ↦ z ∘ σ = b)
  have hfib_eq : ∀ b ∈ weightLayer n M, #(fib b) = #(fib z) := by
    intro b hb
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq hz (mem_weightLayer.mp hb)
    refine card_bij (fun σ _ ↦ τ.symm.trans σ) ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      funext i
      have h1 := congrFun hσ.2 (τ.symm i)
      have h2 := congrFun hτ (τ.symm i)
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
      exact h1.trans h2.symm
    · intro σ₁ _ σ₂ _ h
      exact Equiv.ext fun i ↦ by simpa using Equiv.congr_fun h (τ i)
    · intro σ hσ
      refine ⟨τ.trans σ, ?_, by ext i; simp⟩
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      funext i
      have h1 := congrFun hσ.2 (τ i)
      have h2 := congrFun hτ i
      simp only [Function.comp_apply, Equiv.trans_apply] at h1 h2 ⊢
      exact h1.trans h2
  have hpart : ∀ g' : BitString n → ℝ,
      ∑ σ : Equiv.Perm (Fin n), g' (z ∘ σ) = (#(fib z) : ℝ) * ∑ b ∈ weightLayer n M, g' b := by
    intro g'
    have hmem : ∀ σ : Equiv.Perm (Fin n), z ∘ σ ∈ weightLayer n M := fun σ ↦
      mem_weightLayer.mpr ((weight_comp_equiv z σ).trans hz)
    rw [← sum_fiberwise_of_maps_to (fun σ _ ↦ hmem σ) (fun σ ↦ g' (z ∘ σ))]
    have hcongr : ∀ b ∈ weightLayer n M,
        ∑ σ ∈ fib b, g' (z ∘ σ) = (#(fib z) : ℝ) * g' b := by
      intro b hb
      calc
        ∑ σ ∈ fib b, g' (z ∘ σ) = ∑ σ ∈ fib b, g' b :=
          sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.mp hσ).2]
        _ = (#(fib b) : ℝ) * g' b := by simp
        _ = (#(fib z) : ℝ) * g' b := by rw [hfib_eq b hb]
    rw [sum_congr rfl hcongr, ← mul_sum]
  have hfac : (n.factorial : ℝ) = (#(fib z) : ℝ) * (n.choose M : ℝ) := by
    have h1 := hpart (fun _ ↦ (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
      card_weightLayer] at h1
    exact h1
  have hch_pos : (0 : ℝ) < (n.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfib_ne : (#(fib z) : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hfac; linarith
  rw [hpart g, hfac, mul_div_mul_left _ _ hfib_ne]

/-- **Lemma 3.8 (`lem:repetition`, `main.tex:572–575`, polynomial repetition lemma)**: for any
field `F` (more generally any domain `F`), any polynomial `Q ∈ F[x₁, …, xₙ]`, and any `r ≥ 1`,
there exists a probabilistic polynomial `Q^{(r)}` of degree at most `r · deg(Q)` such that for
every `m ∈ [0, n]`, `E[ψ_m(Q^{(r)})] = ψ_m(Q)^r` (and in fact `Pr[Q^{(r)}(a) ≠ 0] = ψ_m(Q)^r` for
every `a ∈ {0, 1}^n_m`). -/
theorem lemma_repetition {F : Type*} [Field F] {n : ℕ}
    (Q : MvPolynomial (Fin n) F) {r : ℕ} (_hr : 1 ≤ r) :
    ∃ Qr : ProbPoly F n,
      Qr.degree ≤ r * Q.totalDegree ∧
      (∀ m ≤ n, ∀ a ∈ weightLayer n m,
        Qr.prob (fun R ↦ evalBitString R a ≠ 0) = layerNonzeroProb m Q ^ r) ∧
      (∀ m ≤ n, Qr.expect (layerNonzeroProb m) = layerNonzeroProb m Q ^ r) := by
  classical
  let Ω := Fin r → Equiv.Perm (Fin n)
  let polyFn : Ω → MvPolynomial (Fin n) F := fun σs ↦ ∏ j : Fin r, rename (σs j) Q
  let Qr := ProbPoly.ofUniform polyFn
  have hdeg : Qr.degree ≤ r * Q.totalDegree := by
    refine ProbPoly.degree_ofUniform_le polyFn fun σs ↦ ?_
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ j : Fin r, (rename (σs j) Q).totalDegree
        ≤ ∑ _j : Fin r, Q.totalDegree := sum_le_sum fun j _ ↦ totalDegree_rename_le _ _
      _ = r * Q.totalDegree := by simp
  have hsingle : ∀ m ≤ n, ∀ a ∈ weightLayer n m,
      (∑ σ : Equiv.Perm (Fin n),
          (if evalBitString Q (a ∘ σ) ≠ 0 then (1 : ℝ) else 0)) / (n.factorial : ℝ) =
        layerNonzeroProb m Q := by
    intro m _ a ha
    rw [avg_perm_eq_avg_weightLayer (mem_weightLayer.mp ha)
      (fun b ↦ if evalBitString Q b ≠ 0 then (1 : ℝ) else 0)]
    unfold layerNonzeroProb nonzeroLayer; congr 1; rw [← sum_filter]; simp
  have hpoint : ∀ m ≤ n, ∀ a ∈ weightLayer n m,
      Qr.prob (fun R ↦ evalBitString R a ≠ 0) = layerNonzeroProb m Q ^ r := by
    intro m hm a ha
    rw [ProbPoly.prob_ofUniform]
    have hcard : (Fintype.card Ω : ℝ) = (n.factorial : ℝ) ^ r := by
      simp [Ω, Fintype.card_perm]
    have hnum : (#(univ.filter (fun σs : Ω ↦ evalBitString (polyFn σs) a ≠ 0)) : ℝ) =
        (∑ σ : Equiv.Perm (Fin n),
          (if evalBitString Q (a ∘ σ) ≠ 0 then (1 : ℝ) else 0)) ^ r := by
      have hprod : ∀ σs : Ω,
          (if evalBitString (polyFn σs) a ≠ 0 then (1 : ℝ) else 0) =
            ∏ j : Fin r, (if evalBitString Q (a ∘ σs j) ≠ 0 then (1 : ℝ) else 0) := by
        intro σs
        simp only [polyFn, evalBitString_prod, evalBitString_rename]
        by_cases hall : ∀ j : Fin r, evalBitString Q (a ∘ σs j) ≠ 0
        · have hne : (∏ j : Fin r, evalBitString Q (a ∘ σs j)) ≠ 0 :=
            prod_ne_zero_iff.mpr fun j _ ↦ hall j
          rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
          exact (prod_eq_one fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hall j)).elim).symm
        · push Not at hall
          obtain ⟨j₀, hj₀⟩ := hall
          have h0 : (∏ j : Fin r, evalBitString Q (a ∘ σs j)) = 0 :=
            prod_eq_zero (mem_univ j₀) hj₀
          simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
          exact (prod_eq_zero (mem_univ j₀)
            (by simp only [hj₀, not_true_eq_false, ↓reduceIte])).symm
      calc
        (#(univ.filter (fun σs : Ω ↦ evalBitString (polyFn σs) a ≠ 0)) : ℝ)
          = ∑ σs : Ω, (if evalBitString (polyFn σs) a ≠ 0 then (1 : ℝ) else 0) := by
              rw [← sum_filter]; simp
        _ = ∑ σs : Ω, ∏ j : Fin r, (if evalBitString Q (a ∘ σs j) ≠ 0 then (1 : ℝ) else 0) :=
              sum_congr rfl fun σs _ ↦ hprod σs
        _ = ∏ _j : Fin r, ∑ σ : Equiv.Perm (Fin n),
              (if evalBitString Q (a ∘ σ) ≠ 0 then (1 : ℝ) else 0) :=
              (Fintype.prod_sum (fun (_ : Fin r) (σ : Equiv.Perm (Fin n)) ↦
                if evalBitString Q (a ∘ σ) ≠ 0 then (1 : ℝ) else 0)).symm
        _ = (∑ σ : Equiv.Perm (Fin n),
              (if evalBitString Q (a ∘ σ) ≠ 0 then (1 : ℝ) else 0)) ^ r := by simp
    rw [hnum, hcard, ← div_pow, hsingle m hm a ha]
  have havg : ∀ m ≤ n, Qr.expect (layerNonzeroProb m) = layerNonzeroProb m Q ^ r := by
    intro m hm
    have hch : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
    have hlin : ∀ R : MvPolynomial (Fin n) F,
        layerNonzeroProb m R =
          ∑ a ∈ weightLayer n m,
            (1 / (n.choose m : ℝ)) * (if evalBitString R a ≠ 0 then (1 : ℝ) else 0) := by
      intro R; unfold layerNonzeroProb nonzeroLayer
      rw [← mul_sum, one_div_mul_eq_div]; congr 1; rw [← sum_filter]; simp
    calc
      Qr.expect (layerNonzeroProb m)
        = Qr.expect (fun R ↦ ∑ a ∈ weightLayer n m,
            (1 / (n.choose m : ℝ)) * (if evalBitString R a ≠ 0 then (1 : ℝ) else 0)) := by
            simp_rw [← hlin]
      _ = (∑ a ∈ weightLayer n m, Qr.prob (fun R ↦ evalBitString R a ≠ 0)) / (n.choose m : ℝ) := by
            rw [ProbPoly.expect_sum, Finset.sum_div]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [ProbPoly.prob_eq_expect]
            change (∑ R ∈ Qr.dist.support, Qr.dist R * _) =
              (∑ R ∈ Qr.dist.support, Qr.dist R * (if evalBitString R a ≠ 0 then 1 else 0)) /
                (n.choose m : ℝ)
            rw [Finset.sum_div]
            exact sum_congr rfl fun R _ ↦ by ring
      _ = (∑ _a ∈ weightLayer n m, layerNonzeroProb m Q ^ r) / (n.choose m : ℝ) := by
            congr 1; exact sum_congr rfl fun a ha ↦ hpoint m hm a ha
      _ = layerNonzeroProb m Q ^ r := by
            rw [sum_const, card_weightLayer, nsmul_eq_mul,
              mul_div_cancel_left₀ _ (ne_of_gt hch)]
  exact ⟨Qr, hdeg, hpoint, havg⟩

/-- Simultaneous Markov selection for a general weighted `ProbPoly`: if `E[u] ≤ ε₀` and
`E[v] ≥ ε₁ > 0` with `u ≥ 0` and `0 ≤ v ≤ 1`, some support polynomial satisfies
`u R ≤ 2 ε₀ / ε₁` and `v R ≥ ε₁ / 2`. -/
theorem exists_probPoly_le_ge_ratio {R : Type*} [CommRing R] {n : ℕ} (P : ProbPoly R n)
    {u v : MvPolynomial (Fin n) R → ℝ} {ε₀ ε₁ : ℝ}
    (hu : ∀ Q, 0 ≤ u Q) (hv1 : ∀ Q, v Q ≤ 1)
    (hu_avg : P.expect u ≤ ε₀) (hv_avg : ε₁ ≤ P.expect v) (hε₁ : 0 < ε₁) :
    ∃ Q : MvPolynomial (Fin n) R, Q.totalDegree ≤ P.degree ∧
      u Q ≤ 2 * ε₀ / ε₁ ∧ ε₁ / 2 ≤ v Q := by
  classical
  have hε₀ : 0 ≤ ε₀ := (P.expect_nonneg fun Q _ ↦ hu Q).trans hu_avg
  by_cases h0 : ε₀ = 0
  · subst h0
    have hu0 : ∀ Q ∈ P.dist.support, u Q = 0 := by
      intro Q hQ
      by_contra hne
      have hpos : 0 < P.dist Q * u Q :=
        mul_pos (P.weight_pos_of_mem_support hQ) (lt_of_le_of_ne (hu Q) (Ne.symm hne))
      have hle : P.dist Q * u Q ≤ P.expect u :=
        single_le_sum (fun Q' _ ↦ mul_nonneg (P.weight_nonneg Q') (hu Q')) hQ
      linarith
    have hex : ∃ Q ∈ P.dist.support, ε₁ / 2 ≤ v Q := by
      by_contra hnone; push Not at hnone
      have hlt : P.expect v ≤ ε₁ / 2 :=
        (P.expect_mono fun Q hQ ↦ (hnone Q hQ).le).trans (by rw [P.expect_const])
      linarith
    obtain ⟨Q, hQ, hvQ⟩ := hex
    exact ⟨Q, P.totalDegree_le_degree hQ, by simp [hu0 Q hQ], hvQ⟩
  · have hε₀_pos : 0 < ε₀ := lt_of_le_of_ne hε₀ (Ne.symm h0)
    by_contra hnone; push Not at hnone
    have hA : P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) < ε₁ / 2 := by
      by_cases hemp : P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) = 0
      · rw [hemp]; positivity
      · have hpos := lt_of_le_of_ne (P.prob_nonneg _) (Ne.symm hemp)
        have hlt : (2 * ε₀ / ε₁) * P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) < P.expect u := by
          rw [ProbPoly.prob_eq_expect]
          set S := P.dist.support.filter (fun Q ↦ 2 * ε₀ / ε₁ < u Q)
          have hSne : S.Nonempty := by
            by_contra he; rw [not_nonempty_iff_eq_empty] at he
            have : P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) = 0 := by
              rw [ProbPoly.prob_eq_expect]
              exact sum_eq_zero fun Q hQ ↦ by
                have : ¬(2 * ε₀ / ε₁ < u Q) := fun h ↦ by
                  have : Q ∈ S := mem_filter.mpr ⟨hQ, h⟩; simp [he] at this
                simp [this]
            linarith
          calc
            (2 * ε₀ / ε₁) * P.expect (fun Q ↦ if 2 * ε₀ / ε₁ < u Q then 1 else 0)
              = ∑ Q ∈ S, P.dist Q * (2 * ε₀ / ε₁) := by
                change (2 * ε₀ / ε₁) *
                    (∑ Q ∈ P.dist.support, P.dist Q * (if 2 * ε₀ / ε₁ < u Q then 1 else 0)) = _
                rw [mul_sum, sum_filter]
                exact sum_congr rfl fun Q _ ↦ by split_ifs <;> ring
            _ < ∑ Q ∈ S, P.dist Q * u Q := sum_lt_sum_of_nonempty hSne fun Q hQ ↦
                mul_lt_mul_of_pos_left (mem_filter.mp hQ).2
                  (P.weight_pos_of_mem_support (mem_filter.mp hQ).1)
            _ ≤ P.expect u := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun Q _ _ ↦ mul_nonneg (P.weight_nonneg Q) (hu Q)
        have h1 : (2 * ε₀ / ε₁) * P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) < ε₀ := hlt.trans_le hu_avg
        have h2 := (div_lt_iff₀ hε₁).mp (show 2 * ε₀ * P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) / ε₁ < ε₀
          by simpa [div_mul_eq_mul_div] using h1)
        nlinarith
    have hv_le : P.expect v ≤ P.prob (fun Q ↦ 2 * ε₀ / ε₁ < u Q) + ε₁ / 2 := by
      have hpt : ∀ Q ∈ P.dist.support,
          v Q ≤ (if 2 * ε₀ / ε₁ < u Q then (1 : ℝ) else 0) + ε₁ / 2 := by
        intro Q hQ; split_ifs with h
        · linarith [hv1 Q]
        · linarith [hnone Q (P.totalDegree_le_degree hQ) (not_lt.mp h)]
      exact (P.expect_mono hpt).trans (by rw [P.expect_add, P.expect_const, ← P.prob_eq_expect])
    linarith

/-- Simultaneous Markov selection for a general weighted `ProbPoly`: if `E[u] ≤ ε₀` and
`E[w] ≤ ζ₁` with `u, w ≥ 0`, some support polynomial has `u Q ≤ 2 ε₀` and `w Q ≤ (5 / 2) ζ₁`. -/
theorem exists_probPoly_le_two {R : Type*} [CommRing R] {n : ℕ} (P : ProbPoly R n)
    {u w : MvPolynomial (Fin n) R → ℝ} {ε₀ ζ₁ : ℝ}
    (hu : ∀ Q, 0 ≤ u Q) (hw : ∀ Q, 0 ≤ w Q)
    (hu_avg : P.expect u ≤ ε₀) (hw_avg : P.expect w ≤ ζ₁) :
    ∃ Q : MvPolynomial (Fin n) R, Q.totalDegree ≤ P.degree ∧
      u Q ≤ 2 * ε₀ ∧ w Q ≤ (5 / 2) * ζ₁ := by
  classical
  have hε₀ : 0 ≤ ε₀ := (P.expect_nonneg fun Q _ ↦ hu Q).trans hu_avg
  have hζ₁ : 0 ≤ ζ₁ := (P.expect_nonneg fun Q _ ↦ hw Q).trans hw_avg
  have htail : ∀ (g : MvPolynomial (Fin n) R → ℝ) (c a : ℝ),
      (∀ Q, 0 ≤ g Q) → P.expect g ≤ a → 0 ≤ a → 0 < c →
      P.prob (fun Q ↦ c * a < g Q) ≤ 1 / c := fun g c a hg hga ha hc_pos ↦ by
    by_cases ha0 : a = 0
    · subst ha0
      have hg0 : ∀ Q ∈ P.dist.support, ¬(c * 0 < g Q) := fun Q hQ hlt ↦ by
        rw [mul_zero] at hlt
        have hle : P.dist Q * g Q ≤ P.expect g :=
          single_le_sum (fun Q' _ ↦ mul_nonneg (P.weight_nonneg Q') (hg Q')) hQ
        linarith [mul_pos (P.weight_pos_of_mem_support hQ) hlt]
      have h0 : P.prob (fun Q ↦ c * 0 < g Q) ≤ 0 :=
        (P.prob_mono fun Q hQ hlt ↦ hg0 Q hQ hlt).trans_eq (by rw [ProbPoly.prob_eq_expect]; simp)
      exact h0.trans (by positivity)
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact (P.prob_mono fun _ _ hQ ↦ hQ.le).trans
        ((P.markov_prob_ge_le (fun Q _ ↦ hg Q) (by positivity)).trans
          ((div_le_div_of_nonneg_right hga (by positivity)).trans_eq (by field_simp)))
  have h1 := htail u 2 ε₀ hu hu_avg hε₀ (by norm_num)
  have h2 : P.prob (fun Q ↦ (5 / 2) * ζ₁ < w Q) < 1 / 2 :=
    lt_of_le_of_lt (htail w (5 / 2) ζ₁ hw hw_avg hζ₁ (by norm_num)) (by norm_num)
  by_contra hnone; push Not at hnone
  have h1_le : (1 : ℝ) ≤ P.prob (fun Q ↦ 2 * ε₀ < u Q) + P.prob (fun Q ↦ (5 / 2) * ζ₁ < w Q) := by
    have hall : P.prob (fun Q ↦ 2 * ε₀ < u Q ∨ (5 / 2) * ζ₁ < w Q) = 1 := by
      rw [ProbPoly.prob_eq_expect]
      calc P.expect (fun Q ↦ if 2 * ε₀ < u Q ∨ (5 / 2) * ζ₁ < w Q then (1 : ℝ) else 0)
          = P.expect (fun _ ↦ (1 : ℝ)) := sum_congr rfl fun Q hQ ↦ by
            have hor : 2 * ε₀ < u Q ∨ (5 / 2) * ζ₁ < w Q := by
              by_cases h : 2 * ε₀ < u Q
              · exact Or.inl h
              · exact Or.inr (hnone Q (P.totalDegree_le_degree hQ) (not_lt.mp h))
            simp only [hor, ↓reduceIte]
        _ = 1 := P.expect_const 1
    rw [← hall]; exact P.prob_or_le _ _
  linarith

/-! #### Markov simultaneous fixing lemmas and uniform coordinate restrictions -/

/-- Simultaneous Markov selection achieving `u ω ≤ 2 ε₀ / ε₁` and `v ω ≥ ε₁ / 2`. -/
theorem exists_of_avg_le_ge_ratio {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {u v : Ω → ℝ} {ε₀ ε₁ : ℝ}
    (hu : ∀ ω, 0 ≤ u ω) (_hv0 : ∀ ω, 0 ≤ v ω) (hv1 : ∀ ω, v ω ≤ 1)
    (hu_avg : (∑ ω : Ω, u ω) / (Fintype.card Ω : ℝ) ≤ ε₀)
    (hv_avg : ε₁ ≤ (∑ ω : Ω, v ω) / (Fintype.card Ω : ℝ))
    (hε₁ : 0 < ε₁) :
    ∃ ω : Ω, u ω ≤ 2 * ε₀ / ε₁ ∧ ε₁ / 2 ≤ v ω := by
  classical
  by_contra hnone
  push Not at hnone
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hε₀ : 0 ≤ ε₀ := le_trans (div_nonneg (sum_nonneg fun ω _ ↦ hu ω) hN.le) hu_avg
  set A := univ.filter (fun ω : Ω ↦ 2 * ε₀ / ε₁ < u ω)
  set B := univ.filter (fun ω : Ω ↦ ¬ (2 * ε₀ / ε₁ < u ω))
  have hA_lt : (#A : ℝ) < (ε₁ / 2) * (Fintype.card Ω : ℝ) := by
    by_cases hA0 : #A = 0
    · rw [hA0, Nat.cast_zero]; positivity
    · have hAne : A.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hA0)
      have hsumA : (2 * ε₀ / ε₁) * (#A : ℝ) < ∑ ω ∈ A, u ω := by
        have := sum_lt_sum_of_nonempty hAne (fun ω hω ↦ (mem_filter.mp hω).2)
        rw [mul_comm]; simpa using this
      have hsum_all : ∑ ω ∈ A, u ω ≤ ε₀ * (Fintype.card Ω : ℝ) :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ ↦ hu ω).trans
          ((div_le_iff₀ hN).mp hu_avg)
      have hmul : (2 * ε₀ / ε₁) * (#A : ℝ) < ε₀ * (Fintype.card Ω : ℝ) := hsumA.trans_le hsum_all
      have hε₀_pos : 0 < ε₀ := by
        by_contra hle
        have h0 : ε₀ = 0 := le_antisymm (not_lt.mp hle) hε₀
        simp [h0] at hmul
      have h1 : 2 * (#A : ℝ) < ε₁ * (Fintype.card Ω : ℝ) := by
        have := (div_lt_iff₀ hε₁).mp (show 2 * ε₀ * (#A : ℝ) / ε₁ < ε₀ * (Fintype.card Ω : ℝ) by
          simpa [div_mul_eq_mul_div] using hmul)
        nlinarith
      linarith
  have hB_v : ∀ ω ∈ B, v ω ≤ ε₁ / 2 := fun ω hω ↦
    (hnone ω (not_lt.mp (mem_filter.mp hω).2)).le
  have hsum_v : ∑ ω : Ω, v ω < ε₁ * (Fintype.card Ω : ℝ) := by
    rw [← sum_filter_add_sum_filter_not univ (fun ω : Ω ↦ 2 * ε₀ / ε₁ < u ω) v]
    have hvA : ∑ ω ∈ A, v ω ≤ (#A : ℝ) := by
      simpa using sum_le_sum (fun ω (_ : ω ∈ A) ↦ hv1 ω)
    have hvB : ∑ ω ∈ B, v ω ≤ (ε₁ / 2) * (#B : ℝ) := by
      calc
        ∑ ω ∈ B, v ω ≤ ∑ _ω ∈ B, (ε₁ / 2) := sum_le_sum hB_v
        _ = (ε₁ / 2) * (#B : ℝ) := by simp [mul_comm]
    have hB_le : (#B : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast (card_filter_le (univ : Finset Ω) _).trans (by simp)
    nlinarith
  linarith [(le_div_iff₀ hN).mp hv_avg]

/-- Simultaneous Markov selection achieving `u ω ≤ 2 ε₀` and `w ω ≤ (5 / 2) ζ₁`. -/
theorem exists_of_avg_le_two {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {u w : Ω → ℝ} {ε₀ ζ₁ : ℝ}
    (hu : ∀ ω, 0 ≤ u ω) (hw : ∀ ω, 0 ≤ w ω)
    (hu_avg : (∑ ω : Ω, u ω) / (Fintype.card Ω : ℝ) ≤ ε₀)
    (hw_avg : (∑ ω : Ω, w ω) / (Fintype.card Ω : ℝ) ≤ ζ₁) :
    ∃ ω : Ω, u ω ≤ 2 * ε₀ ∧ w ω ≤ (5 / 2) * ζ₁ := by
  classical
  by_contra hnone
  push Not at hnone
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hε₀ : 0 ≤ ε₀ := le_trans (div_nonneg (sum_nonneg fun ω _ ↦ hu ω) hN.le) hu_avg
  have hζ₁ : 0 ≤ ζ₁ := le_trans (div_nonneg (sum_nonneg fun ω _ ↦ hw ω) hN.le) hw_avg
  set A := univ.filter (fun ω : Ω ↦ 2 * ε₀ < u ω)
  set B := univ.filter (fun ω : Ω ↦ (5 / 2) * ζ₁ < w ω)
  have hA_le : (#A : ℝ) ≤ (1 / 2) * (Fintype.card Ω : ℝ) := by
    by_cases hA0 : #A = 0
    · rw [hA0, Nat.cast_zero]; positivity
    · have hsum : 2 * ε₀ * (#A : ℝ) < ε₀ * (Fintype.card Ω : ℝ) := by
        calc
          2 * ε₀ * (#A : ℝ) = ∑ _ω ∈ A, 2 * ε₀ := by simp [mul_comm]
          _ < ∑ ω ∈ A, u ω := sum_lt_sum_of_nonempty (card_pos.mp (Nat.pos_of_ne_zero hA0))
                fun ω hω ↦ (mem_filter.mp hω).2
          _ ≤ ε₀ * (Fintype.card Ω : ℝ) :=
                (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ ↦ hu ω).trans
                  ((div_le_iff₀ hN).mp hu_avg)
      have hε₀_pos : 0 < ε₀ := by
        by_contra hle
        have h0 : ε₀ = 0 := le_antisymm (not_lt.mp hle) hε₀
        simp [h0] at hsum
      nlinarith
  have hB_lt : (#B : ℝ) < (1 / 2) * (Fintype.card Ω : ℝ) := by
    by_cases hB0 : #B = 0
    · rw [hB0, Nat.cast_zero]; positivity
    · have hsum : (5 / 2) * ζ₁ * (#B : ℝ) < ζ₁ * (Fintype.card Ω : ℝ) := by
        calc
          (5 / 2) * ζ₁ * (#B : ℝ) = ∑ _ω ∈ B, (5 / 2) * ζ₁ := by simp [mul_comm]
          _ < ∑ ω ∈ B, w ω := sum_lt_sum_of_nonempty (card_pos.mp (Nat.pos_of_ne_zero hB0))
                fun ω hω ↦ (mem_filter.mp hω).2
          _ ≤ ζ₁ * (Fintype.card Ω : ℝ) :=
                (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun ω _ _ ↦ hw ω).trans
                  ((div_le_iff₀ hN).mp hw_avg)
      have hζ₁_pos : 0 < ζ₁ := by
        by_contra hle
        have h0 : ζ₁ = 0 := le_antisymm (not_lt.mp hle) hζ₁
        simp [h0] at hsum
      nlinarith
  have hcov : (univ : Finset Ω) ⊆ A ∪ B := by
    intro ω _
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : 2 * ε₀ < u ω
    · exact Or.inl ⟨mem_univ ω, h⟩
    · exact Or.inr ⟨mem_univ ω, hnone ω (not_lt.mp h)⟩
  have hcard : (Fintype.card Ω : ℝ) ≤ (#A : ℝ) + (#B : ℝ) := by
    have := (card_le_card hcov).trans (card_union_le A B)
    rw [card_univ] at this
    exact_mod_cast this
  linarith

/-- Generalized block-repetition plus padding restriction: repeats each of `n'` variables `s`
times, appends `r` ones and `n - (s * n' + r)` zeros, and permutes all `n` inputs by `σ`. For
`s = 1`, this is the uniform random restriction `P_{S, y}` fixing `n - n'` coordinates to weight
`r`; for general `s ≥ 1`, this is the reduction used in Lemma 3.11 (`lem:main-extension`). -/
noncomputable def blockPermRestrict {R : Type*} [CommRing R] {n n' s r : ℕ}
    (hs : 1 ≤ s) (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n') R :=
  bind₁ (fun i : Fin n ↦
    let j := (σ i : ℕ)
    if hj : j < s * n' then
      X ⟨j / s, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])⟩
    else if j < s * n' + r then 1 else 0) P

private def blockPadVec (n r : ℕ) {n' s : ℕ} (hs : 1 ≤ s) (a : BitString n') : BitString n :=
  fun i ↦
    let j := (i : ℕ)
    if hj : j < s * n' then
      a ⟨j / s, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])⟩
    else decide (j < s * n' + r)

/-- Block-repetition plus padding restriction never increases total degree. -/
theorem totalDegree_blockPermRestrict_le {R : Type*} [CommRing R] {n n' s r : ℕ}
    (hs : 1 ≤ s) (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) R) :
    (blockPermRestrict (n' := n') (r := r) hs σ P).totalDegree ≤ P.totalDegree := by
  have h := totalDegree_bind₁_le_mul (b := 1) (fun i : Fin n ↦
    let j := (σ i : ℕ)
    if hj : j < s * n' then
      (X ⟨j / s, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])⟩ :
        MvPolynomial (Fin n') R)
    else if j < s * n' + r then 1 else 0) P fun i ↦ by
      dsimp only; split_ifs
      · exact MvPolynomial.totalDegree_X_le _
      · simp
      · simp
  simpa [blockPermRestrict] using h

private lemma evalBitString_blockPermRestrict {R : Type*} [CommRing R] {n n' s r : ℕ}
    (hs : 1 ≤ s) (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) R) (a : BitString n') :
    evalBitString (blockPermRestrict (n' := n') (r := r) hs σ P) a =
      evalBitString P (blockPadVec n r hs a ∘ σ) := by
  rw [blockPermRestrict, evalBitString_bind₁]
  exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ by
    dsimp only [Function.comp_apply]
    split_ifs with h₁ h₂
    · simp [blockPadVec, h₁, bitPoint]
    · simp [blockPadVec, h₁, h₂, bitPoint, bitVal]
    · simp [blockPadVec, h₁, h₂, bitPoint, bitVal])

private lemma weight_blockPadVec {n n' s r : ℕ} (hs : 1 ≤ s) (hlen : s * n' + r ≤ n)
    (a : BitString n') :
    weight (blockPadVec n r hs a) = s * weight a + r := by
  classical
  set A₁ := (univ : Finset (Fin n)).filter
    (fun i : Fin n ↦ (i : ℕ) < s * n' ∧ blockPadVec n r hs a i = true)
  set A₂ := (univ : Finset (Fin n)).filter
    (fun i : Fin n ↦ ¬ ((i : ℕ) < s * n') ∧ blockPadVec n r hs a i = true)
  have hunion : univ.filter (fun i : Fin n ↦ blockPadVec n r hs a i = true) = A₁ ∪ A₂ := by
    ext i; simp only [A₁, A₂, mem_filter, mem_univ, true_and, mem_union]; tauto
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i h₁ h₂ ↦
    (mem_filter.mp h₂).2.1 (mem_filter.mp h₁).2.1
  change #(univ.filter (fun i : Fin n ↦ blockPadVec n r hs a i = true)) = s * weight a + r
  rw [hunion, card_union_of_disjoint hdisj]
  have hA₂ : #A₂ = r := by
    have heq : A₂ = (Ico (s * n') (s * n' + r)).attach.image
        (fun x ↦ ⟨x.1, lt_of_lt_of_le (mem_Ico.mp x.2).2 hlen⟩) := by
      ext i
      rw [mem_filter, mem_image]
      simp only [mem_univ, true_and, mem_attach, Subtype.exists, mem_Ico, blockPadVec]
      constructor
      · rintro ⟨hnot, hb⟩
        simp only [hnot, ↓reduceDIte, decide_eq_true_iff] at hb
        exact ⟨i.1, ⟨Nat.le_of_not_lt hnot, hb⟩, Fin.ext rfl⟩
      · rintro ⟨m, ⟨hm₁, hm₂⟩, rfl⟩
        have hnot : ¬ (m < s * n') := not_lt.mpr hm₁
        exact ⟨hnot, by simp [hnot, hm₂]⟩
    rw [heq, card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
      card_attach, Nat.card_Ico, add_tsub_cancel_left]
  have hA₁ : #A₁ = s * weight a := by
    by_cases hn'0 : n' = 0
    · subst hn'0
      have hA₁0 : A₁ = ∅ := by ext i; simp [A₁]
      rw [hA₁0, card_empty, show weight a = 0 by simp [weight], mul_zero]
    set S := (univ : Finset (Fin n')).filter (fun u ↦ a u = true)
    have hbij : #A₁ = #(S ×ˢ range s) := by
      refine card_nbij (fun i : Fin n ↦
          if hlt : (i : ℕ) < s * n' then
            (⟨(i : ℕ) / s, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])⟩,
             (i : ℕ) % s)
          else (⟨0, Nat.pos_of_ne_zero hn'0⟩, 0)) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hlt, hb⟩ := (mem_filter.mp (mem_coe.mp hi)).2
        simp only [hlt, ↓reduceDIte]
        simp only [blockPadVec, hlt, ↓reduceDIte] at hb
        exact mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb⟩,
          mem_range.mpr (Nat.mod_lt _ (by omega))⟩)
      · intro i₁ hi₁ i₂ hi₂ h
        have hlt₁ := (mem_filter.mp (mem_coe.mp hi₁)).2.1
        have hlt₂ := (mem_filter.mp (mem_coe.mp hi₂)).2.1
        simp only [hlt₁, hlt₂, ↓reduceDIte, Prod.mk.injEq] at h
        have h₁ : (i₁ : ℕ) / s = (i₂ : ℕ) / s := congrArg Fin.val h.1
        apply Fin.ext
        rw [← Nat.div_add_mod (i₁ : ℕ) s, ← Nat.div_add_mod (i₂ : ℕ) s, h₁, h.2]
      · rintro ⟨u, t⟩ hut
        have hut' := mem_coe.mp hut
        rw [mem_product, mem_filter, mem_range] at hut'
        have hlt_sn : s * (u : ℕ) + t < s * n' := by
          have : (u : ℕ) + 1 ≤ n' := u.2
          nlinarith
        have hdiv : (s * (u : ℕ) + t) / s = (u : ℕ) := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hut'.2, add_zero]
        refine ⟨⟨s * (u : ℕ) + t, lt_of_lt_of_le hlt_sn (by omega)⟩, ?_, ?_⟩
        · refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlt_sn, ?_⟩)
          simp only [blockPadVec, hlt_sn, ↓reduceDIte]
          convert hut'.1.2
        · have hmod : (s * (u : ℕ) + t) % s = t := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hut'.2]
          simp only [hlt_sn, ↓reduceDIte, Prod.mk.injEq]
          exact ⟨Fin.ext hdiv, hmod⟩
    rw [hbij, card_product, card_range, mul_comm]; rfl
  rw [hA₁, hA₂]

/-- Expectation of `ψ_w` under uniform block-repetition plus padding restriction. -/
theorem avg_layerNonzeroProb_blockPermRestrict {R : Type*} [CommRing R] {n n' s r w : ℕ}
    (hs : 1 ≤ s) (hlen : s * n' + r ≤ n) (hw : w ≤ n') (P : MvPolynomial (Fin n) R) :
    (∑ σ : Equiv.Perm (Fin n),
        layerNonzeroProb w (blockPermRestrict (n' := n') (r := r) hs σ P)) /
      (n.factorial : ℝ) = layerNonzeroProb (s * w + r) P := by
  classical
  have hch_pos : (0 : ℝ) < (n'.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hpoint : ∀ a ∈ weightLayer n' w,
      (∑ σ : Equiv.Perm (Fin n),
          (if evalBitString (blockPermRestrict (n' := n') (r := r) hs σ P) a ≠ 0
            then (1 : ℝ) else 0)) / (n.factorial : ℝ) = layerNonzeroProb (s * w + r) P := by
    intro a ha
    have hwt : weight (blockPadVec n r hs a) = s * w + r := by
      rw [weight_blockPadVec hs hlen a, mem_weightLayer.mp ha]
    simp only [evalBitString_blockPermRestrict]
    rw [avg_perm_eq_avg_weightLayer hwt (fun b ↦ if evalBitString P b ≠ 0 then (1 : ℝ) else 0)]
    unfold layerNonzeroProb nonzeroLayer; congr 1; rw [← sum_filter]; simp
  calc
    (∑ σ : Equiv.Perm (Fin n),
        layerNonzeroProb w (blockPermRestrict (n' := n') (r := r) hs σ P)) / (n.factorial : ℝ)
      = (∑ σ : Equiv.Perm (Fin n), ∑ a ∈ weightLayer n' w,
          (if evalBitString (blockPermRestrict (n' := n') (r := r) hs σ P) a ≠ 0
            then (1 : ℝ) else 0)) / ((n'.choose w : ℝ) * (n.factorial : ℝ)) := by
          unfold layerNonzeroProb nonzeroLayer
          rw [← Finset.sum_div, div_div]; congr 1
          exact sum_congr rfl fun σ _ ↦ by rw [← sum_filter]; simp
    _ = (∑ a ∈ weightLayer n' w, (∑ σ : Equiv.Perm (Fin n),
          (if evalBitString (blockPermRestrict (n' := n') (r := r) hs σ P) a ≠ 0
            then (1 : ℝ) else 0)) / (n.factorial : ℝ)) / (n'.choose w : ℝ) := by
          rw [sum_comm, mul_comm (n'.choose w : ℝ), ← div_div, Finset.sum_div]
    _ = (∑ _a ∈ weightLayer n' w, layerNonzeroProb (s * w + r) P) / (n'.choose w : ℝ) := by
          congr 1; exact sum_congr rfl hpoint
    _ = layerNonzeroProb (s * w + r) P := by
          rw [sum_const, card_weightLayer, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hch_pos)]

end Papers.arxiv_2202_04982
