module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.GenFunIneqMod

import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Generating Functions for Small Part Differences (Lemma `le:gfd`)

This module formalizes Lemma `le:gfd` (`gf:dif`, `main.tex:581-594`) of Lin--Xiong--Yan
(`arXiv:2204.02879`) under standard Lean axioms:

- `difBivSeries`, `difBivSeries_mul_denom`, `difBivSeries_eq`: bivariate series for
  $\mathrm{dif}_d(\lambda)$ proved via block-difference encodings `blocksToWord` and
  `seqDif_blocksToWord_cons`.
- `difPeriSeries`, `difPeriSeries_mul_denom`, `difPeriSeries_eq` (`gf:dif`): univariate perimeter
  series for $\mathrm{dif}_d(\lambda)$ obtained via `evalXY 1`.

## Source correspondence

Corresponds to Section 3.1 (`main.tex:581-594`, Lemma `le:gfd`) of `arXiv:2204.02879`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

private noncomputable def pair01 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

private theorem pair01_apply_zero (a b : ℕ) : pair01 a b 0 = a := by simp [pair01]
private theorem pair01_apply_one (a b : ℕ) : pair01 a b 1 = b := by simp [pair01]

private theorem pair01_eq_iff (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    e = pair01 a b ↔ e 0 = a ∧ e 1 = b :=
  ⟨fun h ↦ by simp [h, pair01],
    fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [pair01, h0, h1]⟩

private theorem ps_eq_mul_invOfUnit {R : Type*} [CommRing R] (a : PowerSeries R)
    {b c : PowerSeries R} (u : Rˣ) (hab : b * a = c)
    (ha : PowerSeries.constantCoeff a = u) : b = c * PowerSeries.invOfUnit a u := by
  calc b = b * (a * PowerSeries.invOfUnit a u) := by
          rw [PowerSeries.mul_invOfUnit a u ha, mul_one]
    _ = c * PowerSeries.invOfUnit a u := by rw [← mul_assoc, hab]

private theorem mvps_eq_mul_invOfUnit {R : Type*} [CommRing R]
    (a : MvPowerSeries (Fin 2) R) {b c : MvPowerSeries (Fin 2) R} (u : Rˣ)
    (hab : b * a = c) (ha : MvPowerSeries.constantCoeff a = u) :
    b = c * MvPowerSeries.invOfUnit a u := by
  calc b = b * (a * MvPowerSeries.invOfUnit a u) := by
          rw [MvPowerSeries.mul_invOfUnit a u ha, mul_one]
    _ = c * MvPowerSeries.invOfUnit a u := by rw [← mul_assoc, hab]

private theorem coeff_mul_X1 {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (G * MvPowerSeries.X 1) =
      if e 1 = 0 then 0 else MvPowerSeries.coeff (pair01 (e 0) (e 1 - 1)) G := by
  rw [show (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.monomial (Finsupp.single 1 1) 1 by rw [← MvPowerSeries.X_pow_eq, pow_one],
    MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases he : e 1 = 0
  · simp [he, show ¬ Finsupp.single 1 1 ≤ e from fun h ↦ by
      have := Finsupp.single_le_iff.mp h; omega]
  · rw [show e - Finsupp.single 1 1 = pair01 (e 0) (e 1 - 1) from
      (pair01_eq_iff (e 0) (e 1 - 1) _).mpr (by simp)]
    simp [he, Finsupp.single_le_iff.mpr (by omega : 1 ≤ e 1)]

private theorem coeff_X0_mul {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 * G) =
      if e 0 = 0 then 0 else MvPowerSeries.coeff (pair01 (e 0 - 1) (e 1)) G := by
  rw [show (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.monomial (Finsupp.single 0 1) 1 by rw [← MvPowerSeries.X_pow_eq, pow_one],
    MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases he : e 0 = 0
  · simp [he, show ¬ Finsupp.single 0 1 ≤ e from fun h ↦ by
      have := Finsupp.single_le_iff.mp h; omega]
  · rw [show e - Finsupp.single 0 1 = pair01 (e 0 - 1) (e 1) from
      (pair01_eq_iff (e 0 - 1) (e 1) _).mpr (by simp)]
    simp [he, Finsupp.single_le_iff.mpr (by omega : 1 ≤ e 0)]

/-- Bivariate generating series $\sum_{\lambda \in \mathcal{P}} t^{\mathrm{dif}_d(\lambda)}
x^{\ell(\lambda)} y^{\lambda_1}$ over nonempty integer partitions. -/
def difBivSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) : MvPowerSeries (Fin 2) R :=
  fun e ↦ if e 0 = 0 ∨ e 1 = 0 then 0 else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
    (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1), t ^ difCount d lam.2

theorem difBivSeries_def (d : ℕ) {R : Type*} [CommSemiring R] (t : R) :
    difBivSeries d t = (fun e : Fin 2 →₀ ℕ ↦
      if e 0 = 0 ∨ e 1 = 0 then 0 else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
        (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1),
        t ^ difCount d lam.2 : MvPowerSeries (Fin 2) R) := by rfl

@[simp]
theorem coeff_difBivSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (difBivSeries d t) =
      if e 0 = 0 ∨ e 1 = 0 then 0
      else ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
        (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1), t ^ difCount d lam.2 := by
  rfl

theorem coeff_difBivSeries_pair (d : ℕ) {R : Type*} [CommSemiring R] (t : R) (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) (difBivSeries d t) =
      if a = 0 ∨ b = 0 then 0
      else ∑ lam ∈ (H (a + b - 1)).filter
        (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = b), t ^ difCount d lam.2 := by simp

/-- Univariate perimeter generating series $\sum_{\lambda \in \mathcal{P}}
t^{\mathrm{dif}_d(\lambda)} x^{\Gamma(\lambda)}$ for nonempty partitions. -/
def difPeriSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, t ^ difCount d lam.2

theorem difPeriSeries_def (d : ℕ) {R : Type*} [CommSemiring R] (t : R) :
    difPeriSeries d t = PowerSeries.mk (fun n ↦
      if n = 0 then 0 else ∑ lam ∈ H n, t ^ difCount d lam.2) := by rfl

@[simp]
theorem coeff_difPeriSeries (d : ℕ) {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    PowerSeries.coeff n (difPeriSeries d t) =
      if n = 0 then 0 else ∑ lam ∈ H n, t ^ difCount d lam.2 := by
  rw [difPeriSeries_def, PowerSeries.coeff_mk]

private def blocksOfWord {n : ℕ} (w : LambdaSeq n) : ℕ × List ℕ :=
  match wordToInc 0 w.1 with
  | [] => (0, [])
  | a :: as => (a - 1, diffsOfInc a as)

private theorem blocksOfWord_spec {n : ℕ} (w : LambdaSeq n) :
    (blocksOfWord w).1 + 1 + (blocksOfWord w).2.sum + (blocksOfWord w).2.length = n ∧
      blocksToWord (((blocksOfWord w).1 + 1) :: (blocksOfWord w).2) = w.1 := by
  rcases hA : wordToInc 0 w.1 with _ | ⟨a, as⟩
  · exact absurd hA (wordToInc_ne_nil_of_getLast? 0 w.2.2.2)
  · have ha : 0 < a :=
      pos_of_mem_wordToParts w.2.2.1 (by rw [wordToParts_def, List.mem_reverse, hA]; simp)
    have hrec : blocksToWord (a :: diffsOfInc a as) = w.1 := by
      rw [show a :: diffsOfInc a as = diffsOfInc 0 (a :: as) by simp,
        ← incToWord_eq_blocksToWord, ← hA]
      exact incToWord_wordToInc 0 w.1 (Or.inr w.2.2.2)
    have hlen : (blocksToWord (a :: diffsOfInc a as)).length = n + 1 := by rw [hrec]; exact w.2.1
    simp only [length_blocksToWord, List.sum_cons, List.length_cons] at hlen
    simp only [blocksOfWord, hA, show a - 1 + 1 = a from by omega]
    exact ⟨by omega, hrec⟩

private theorem blocksOfWord_blocksToWord {n a₀ : ℕ} {ks : List ℕ}
    (hp : a₀ + 1 + ks.sum + ks.length = n) :
    blocksOfWord (⟨blocksToWord ((a₀ + 1) :: ks),
      ⟨by simp; omega, head?_blocksToWord_cons (by omega) ks,
        getLast?_blocksToWord_cons _ _⟩⟩ : LambdaSeq n) = (a₀, ks) := by
  dsimp only [blocksOfWord]
  rw [wordToInc_blocksToWord, incOfDiffs_cons]; dsimp only; rw [diffsOfInc_incOfDiffs]; simp

private def listsLenSum : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | m + 1, s => (Finset.range (s + 1)).biUnion fun k ↦ (listsLenSum m (s - k)).image (k :: ·)

private theorem mem_listsLenSum {m s : ℕ} {ks : List ℕ} :
    ks ∈ listsLenSum m s ↔ ks.length = m ∧ ks.sum = s := by
  induction m generalizing s ks with
  | zero => cases s <;> cases ks <;> simp [listsLenSum]
  | succ m ih =>
    simp only [listsLenSum, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    refine ⟨by rintro ⟨k, _, ks', ⟨hlen, hsum⟩, rfl⟩; exact ⟨by simp [hlen], by simp [hsum]; omega⟩,
      fun ⟨hlen, hsum⟩ ↦ ?_⟩
    rcases ks with _ | ⟨k, ks'⟩
    · simp at hlen
    · simp only [List.length_cons, List.sum_cons] at hlen hsum
      exact ⟨k, by omega, ks', ⟨by omega, by omega⟩, rfl⟩

private theorem coeff_difBivSeries_sum_lists {d : ℕ} {R : Type*} [CommSemiring R] (t : R)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    MvPowerSeries.coeff (pair01 a b) (difBivSeries d t) =
      ∑ s ∈ Finset.range b, ∑ ks ∈ listsLenSum (a - 1) s,
        t ^ (ks.filter (fun k ↦ decide (k < d))).length := by
  cases b with
  | zero => simp [pair01]
  | succ b' =>
    rw [pair01, coeff_difBivSeries_pair, ite_eq_right_iff.mpr (by omega)]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (b' + 1)) : Set ℕ) (listsLenSum (a - 1)) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_listsLenSum.mp h1).2.symm.trans (mem_listsLenSum.mp h2).2)
    rw [← Finset.sum_biUnion hdisj]
    have hn : 1 ≤ a + (b' + 1) - 1 := by omega
    let toKs : SizedPartition → List ℕ := fun lam ↦
      if hmem : lam ∈ H (a + (b' + 1) - 1) then
        (blocksOfWord (equivLambdaSeq (a + (b' + 1) - 1) ⟨lam, hmem⟩)).2
      else []
    refine Finset.sum_bij (fun lam _ ↦ toKs lam) ?_ ?_ ?_ ?_
    · intro lam hlam; have hfilt := Finset.mem_filter.mp hlam
      set w := equivLambdaSeq (a + (b' + 1) - 1) ⟨lam, hfilt.1⟩
      have hspec := blocksOfWord_spec w
      have hcard : lam.2.parts.card = (blocksOfWord w).2.length + 1 := by
        rw [card_parts_eq_seqLen ⟨lam, hfilt.1⟩, seqLen_def, ← hspec.2, count_true_blocksToWord,
          List.length_cons]
      have hlen : (toKs lam).length = a - 1 := by
        simp only [toKs, hfilt.1, ↓reduceDIte]; change (blocksOfWord w).2.length = _
        have := hcard.symm.trans hfilt.2.1; omega
      have hs : (toKs lam).sum < b' + 1 := by
        simp only [toKs, hfilt.1, ↓reduceDIte]
        have h1 := hspec.1; have := hcard.symm.trans hfilt.2.1
        change (blocksOfWord w).2.sum < b' + 1; omega
      rw [Finset.mem_biUnion]
      exact ⟨(toKs lam).sum, Finset.mem_range.mpr hs, mem_listsLenSum.mpr ⟨hlen, rfl⟩⟩
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      have hf1 := Finset.mem_filter.mp hlam₁; have hf2 := Finset.mem_filter.mp hlam₂
      set w₁ := equivLambdaSeq (a + (b' + 1) - 1) ⟨lam₁, hf1.1⟩
      set w₂ := equivLambdaSeq (a + (b' + 1) - 1) ⟨lam₂, hf2.1⟩
      have hs1 := blocksOfWord_spec w₁; have hs2 := blocksOfWord_spec w₂
      simp only [toKs, hf1.1, hf2.1, ↓reduceDIte] at heq
      have hks : (blocksOfWord w₁).2 = (blocksOfWord w₂).2 := heq
      have ha0 : (blocksOfWord w₁).1 = (blocksOfWord w₂).1 := by
        have hp1 := hs1.1; have hp2 := hs2.1; rw [hks] at hp1; omega
      have hw_eq : w₁ = w₂ := Subtype.ext (by rw [← hs1.2, ← hs2.2, ha0, hks])
      exact congrArg Subtype.val ((equivLambdaSeq (a + (b' + 1) - 1)).injective hw_eq)
    · intro ks hks; rw [Finset.mem_biUnion] at hks; rcases hks with ⟨s, hs, hks'⟩
      rw [Finset.mem_range] at hs; obtain ⟨hlen, hsum⟩ := mem_listsLenSum.mp hks'
      have hp : (b' - s) + 1 + ks.sum + ks.length = a + (b' + 1) - 1 := by omega
      let w : LambdaSeq (a + (b' + 1) - 1) := ⟨blocksToWord ((b' - s + 1) :: ks),
        ⟨by simp; omega, head?_blocksToWord_cons (by omega) ks, getLast?_blocksToWord_cons _ _⟩⟩
      let lamSub := (equivLambdaSeq (a + (b' + 1) - 1)).symm w
      have hw1 : ((equivLambdaSeq (a + (b' + 1) - 1)) lamSub).1 =
          blocksToWord ((b' - s + 1) :: ks) := by rw [Equiv.apply_symm_apply]
      have hcard : lamSub.1.2.parts.card = a := by
        have h1 := card_parts_eq_seqLen lamSub
        rw [seqLen_def, hw1, count_true_blocksToWord, List.length_cons, hlen] at h1; omega
      have hper : perimeter lamSub.1.2 = a + (b' + 1) - 1 := (mem_H_iff hn).mp lamSub.2
      have hmax : lamSub.1.2.largestPart = b' + 1 := by rw [perimeter_def, hcard] at hper; omega
      refine ⟨lamSub.1, Finset.mem_filter.mpr ⟨lamSub.2, hcard, hmax⟩, ?_⟩
      simp only [toKs, lamSub.2, ↓reduceDIte]
      rw [show equivLambdaSeq (a + (b' + 1) - 1) ⟨lamSub.1, lamSub.2⟩ = w from
        Equiv.apply_symm_apply _ w]
      exact congrArg Prod.snd (blocksOfWord_blocksToWord hp)
    · intro lam hlam; have hfilt := Finset.mem_filter.mp hlam
      set w := equivLambdaSeq (a + (b' + 1) - 1) ⟨lam, hfilt.1⟩
      have hdif : difCount d lam.2 =
          ((blocksOfWord w).2.filter (fun k ↦ decide (k < d))).length := by
        rw [difCount_eq_seqDif d ⟨lam, hfilt.1⟩, ← (blocksOfWord_spec w).2]
        exact seqDif_blocksToWord_cons d (Nat.succ_pos _) (blocksOfWord w).2
      simp only [toKs, hfilt.1, ↓reduceDIte, hdif]; rfl

/-- **Lemma `le:gfd` (`main.tex:586`), cleared-denominator form**: valid for `1 ≤ d` over any
commutative ring `R`. -/
theorem difBivSeries_mul_denom {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    difBivSeries d t * (1 - y - MvPowerSeries.C t * x * (1 - y ^ d) - x * y ^ d) = x * y := by
  intro x y
  let D := difBivSeries d t; let B := D * (1 - y)
  let W : MvPowerSeries (Fin 2) R := fun e ↦ if e 0 = 0 then (if e 1 < d then t else 1) else 0
  have hB_eq : ∀ {a : ℕ}, 1 ≤ a → ∀ b : ℕ,
      MvPowerSeries.coeff (pair01 a (b + 1)) B =
        ∑ ks ∈ listsLenSum (a - 1) b, t ^ (ks.filter (fun k ↦ decide (k < d))).length := by
    intro a ha b
    change MvPowerSeries.coeff (pair01 a (b + 1)) (D * (1 - MvPowerSeries.X 1)) = _
    rw [mul_sub, mul_one, map_sub, coeff_mul_X1, pair01_apply_one, pair01_apply_zero,
      ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel,
      coeff_difBivSeries_sum_lists t ha (b + 1), coeff_difBivSeries_sum_lists t ha b,
      Finset.sum_range_succ, add_sub_cancel_left]
  have hW_id : (1 - y) * W = MvPowerSeries.C t * (1 - y ^ d) + y ^ d := by
    ext e; dsimp only [y]
    rw [sub_mul, one_mul, map_sub, mul_comm (MvPowerSeries.X 1) W, coeff_mul_X1, map_add,
      MvPowerSeries.coeff_C_mul, map_sub, MvPowerSeries.coeff_one]
    have hy_d : MvPowerSeries.coeff e ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ d) =
        if e 0 = 0 ∧ e 1 = d then 1 else 0 := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      simp [show e = Finsupp.single 1 d ↔ e 0 = 0 ∧ e 1 = d from
        ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩]
    have he0_eq : (e = 0) ↔ (e 0 = 0 ∧ e 1 = 0) :=
      ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
    rw [hy_d]; simp only [he0_eq]
    by_cases he0 : e 0 = 0
    · change (if e 0 = 0 then (if e 1 < d then t else 1) else 0) -
          (if e 1 = 0 then 0 else if pair01 (e 0) (e 1 - 1) 0 = 0 then
            (if pair01 (e 0) (e 1 - 1) 1 < d then t else 1) else 0) = _
      simp only [he0, ↓reduceIte, pair01_apply_zero, pair01_apply_one, true_and]
      rcases he1 : e 1 with _ | k
      · simp [show 0 < d by omega, show (0 : ℕ) ≠ d by omega]
      · rcases lt_trichotomy (k + 1) d with hlt | heq | hgt
        · simp [hlt, show k < d by omega, show k + 1 ≠ d by omega]
        · rw [heq]; simp [show d - 1 < d by omega, show d ≠ 0 by omega]; ring
        · simp [show ¬ k + 1 < d by omega, show ¬ k < d by omega, show k + 1 ≠ d by omega]
    · change (if e 0 = 0 then (if e 1 < d then t else 1) else 0) -
          (if e 1 = 0 then 0 else if pair01 (e 0) (e 1 - 1) 0 = 0 then
            (if pair01 (e 0) (e 1 - 1) 1 < d then t else 1) else 0) = _
      simp [he0, pair01_apply_zero]
  have hstep : B * (1 - x * W) = x * y := by
    ext e; dsimp only [x, y]
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm B (MvPowerSeries.X 0), mul_assoc,
      coeff_X0_mul]
    have hxy :
        MvPowerSeries.coeff e ((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) =
        if e 0 = 1 ∧ e 1 = 1 then 1 else 0 := by
      rw [coeff_X0_mul]; by_cases he0 : e 0 = 0
      · simp [he0]
      · rw [ite_eq_right_iff.mpr (by omega), MvPowerSeries.coeff_X]
        have heq : pair01 (e 0 - 1) (e 1) = Finsupp.single 1 1 ↔ e 0 = 1 ∧ e 1 = 1 := by
          rw [eq_comm, pair01_eq_iff]; simp; omega
        simp [heq]
    rw [hxy]
    have hB0 : ∀ a₁ : ℕ, MvPowerSeries.coeff (pair01 a₁ 0) B = 0 := fun a₁ ↦ by
      change MvPowerSeries.coeff (pair01 a₁ 0) (D * (1 - MvPowerSeries.X 1)) = 0
      rw [mul_sub, mul_one, map_sub, coeff_mul_X1, pair01_apply_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_zero]
      simp [pair01, D]
    have hmul_W : ∀ a₁ b₁ : ℕ, MvPowerSeries.coeff (pair01 a₁ b₁) (B * W) =
        ∑ yp ∈ Finset.antidiagonal b₁,
          MvPowerSeries.coeff (pair01 a₁ yp.1) B * MvPowerSeries.coeff (pair01 0 yp.2) W :=
      fun a₁ b₁ ↦ by
        rw [MvPowerSeries.coeff_mul]; symm
        refine Finset.sum_bij_ne_zero (fun yp _ _ ↦ (pair01 a₁ yp.1, pair01 0 yp.2)) ?_ ?_ ?_ ?_
        · intro yp hyp _; rw [Finset.mem_antidiagonal] at hyp ⊢
          ext i; fin_cases i <;> simp [pair01_apply_zero, pair01_apply_one, hyp]
        · intro _ _ _ _ _ _ heq
          exact Prod.ext (by simpa [pair01_apply_one] using congrArg (fun p ↦ p.1 1) heq)
            (by simpa [pair01_apply_one] using congrArg (fun p ↦ p.2 1) heq)
        · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
          by_cases hp2 : p.2 0 = 0
          · have hp1 : p.1 0 = a₁ := by
              have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hp
              simp only [Finsupp.coe_add, Pi.add_apply, pair01_apply_zero, hp2, add_zero] at h0
              exact h0
            have h1 : p.1 1 + p.2 1 = b₁ := by
              simpa [pair01_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hp
            have hp1' : pair01 a₁ (p.1 1) = p.1 :=
              ((pair01_eq_iff a₁ (p.1 1) p.1).mpr ⟨hp1, rfl⟩).symm
            have hp2' : pair01 0 (p.2 1) = p.2 :=
              ((pair01_eq_iff 0 (p.2 1) p.2).mpr ⟨hp2, rfl⟩).symm
            exact ⟨(p.1 1, p.2 1), Finset.mem_antidiagonal.mpr h1,
              by simpa [hp1', hp2'] using hne, Prod.ext hp1' hp2'⟩
          · exfalso; apply hne
            have hW0 : MvPowerSeries.coeff p.2 W = 0 := by change W p.2 = 0; simp [W, hp2]
            rw [hW0, mul_zero]
        · intro _ _ _; rfl
    rcases he0 : e 0 with _ | m
    · have hBe : MvPowerSeries.coeff e B = 0 := by
        change MvPowerSeries.coeff e (D * (1 - MvPowerSeries.X 1)) = 0
        rw [mul_sub, mul_one, map_sub, coeff_mul_X1]
        have h1 : MvPowerSeries.coeff e D = 0 := by simp [D, he0]
        have h2 : ∀ k, MvPowerSeries.coeff (pair01 0 k) D = 0 := fun k ↦ by simp [D, pair01]
        rw [h1, he0]; split_ifs <;> simp [h2]
      simp [hBe]
    · rcases he1 : e 1 with _ | b
      · have hm_eq : e = pair01 (m + 1) 0 := (pair01_eq_iff (m + 1) 0 e).mpr ⟨he0, he1⟩
        rw [ite_eq_right_iff.mpr (by omega), hm_eq, hB0, hmul_W, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, hB0, zero_mul, sub_self]; simp
      · have hm_eq : e = pair01 (m + 1) (b + 1) :=
          (pair01_eq_iff (m + 1) (b + 1) e).mpr ⟨he0, he1⟩
        rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, hm_eq]
        cases m with
        | zero =>
          have h0 : MvPowerSeries.coeff (pair01 0 (b + 1)) (B * W) = 0 := by
            rw [hmul_W]; refine Finset.sum_eq_zero fun yp _ ↦ ?_
            have hD0 : ∀ k, MvPowerSeries.coeff (pair01 0 k) B = 0 := fun k ↦ by
              change MvPowerSeries.coeff (pair01 0 k) (D * (1 - MvPowerSeries.X 1)) = 0
              rw [mul_sub, mul_one, map_sub, coeff_mul_X1]; simp [D, pair01]
            rw [hD0, zero_mul]
          rw [h0, sub_zero, hB_eq le_rfl b, Nat.sub_self]
          cases b <;> simp [listsLenSum]
        | succ m =>
          have hrec : MvPowerSeries.coeff (pair01 (m + 2) (b + 1)) B =
              ∑ k ∈ Finset.range (b + 1), (if k < d then t else 1) *
                MvPowerSeries.coeff (pair01 (m + 1) (b + 1 - k)) B := by
            rw [hB_eq (by omega) b, show m + 2 - 1 = m + 1 by omega, listsLenSum]
            have hdisj : Set.PairwiseDisjoint (↑(Finset.range (b + 1)) : Set ℕ)
                fun k ↦ (listsLenSum m (b - k)).image (k :: ·) :=
              fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
                rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                exact hne (List.cons.inj heq).1.symm
            rw [Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' := Finset.mem_range.mp hk
            rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
              show b + 1 - k = (b - k) + 1 by omega, hB_eq (by omega) (b - k), Nat.add_sub_cancel,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun ks' _ ↦ ?_
            rw [List.filter_cons]; by_cases hkd : k < d <;> simp [hkd, pow_add, mul_comm]
          rw [hrec, hmul_W, ← Finset.Nat.sum_antidiagonal_swap]
          simp_rw [Prod.fst_swap, Prod.snd_swap]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k a₁ ↦ MvPowerSeries.coeff (pair01 (m + 1) a₁) B *
              MvPowerSeries.coeff (pair01 0 k) W)]
          conv_lhs => arg 2; rw [Finset.sum_range_succ, Nat.sub_self, hB0, zero_mul, add_zero]
          have hcongr :
              ∑ k ∈ Finset.range (b + 1), MvPowerSeries.coeff (pair01 (m + 1) (b + 1 - k)) B *
                  MvPowerSeries.coeff (pair01 0 k) W =
                ∑ k ∈ Finset.range (b + 1), (if k < d then t else 1) *
                  MvPowerSeries.coeff (pair01 (m + 1) (b + 1 - k)) B :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [mul_comm]; congr 1
          rw [hcongr, sub_self]; simp
  calc difBivSeries d t * (1 - y - MvPowerSeries.C t * x * (1 - y ^ d) - x * y ^ d)
      = difBivSeries d t * ((1 - y) - x * ((1 - y) * W)) := by rw [hW_id]; ring
    _ = B * (1 - x * W) := by dsimp [B, D]; ring
    _ = x * y := hstep

/-- **Lemma `le:gfd` (`main.tex:586`), `invOfUnit` form**: valid for `1 ≤ d` over any commutative
ring `R`. -/
theorem difBivSeries_eq {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    difBivSeries d t =
      (x * y) *
        MvPowerSeries.invOfUnit (1 - y - MvPowerSeries.C t * x * (1 - y ^ d) - x * y ^ d) 1 := by
  intro x y
  exact mvps_eq_mul_invOfUnit (1 - y - MvPowerSeries.C t * x * (1 - y ^ d) - x * y ^ d) 1
    (difBivSeries_mul_denom hd t) (by simp [x, y])

/-- **Lemma `le:gfd` (`gf:dif`, `main.tex:590`), cleared-denominator form**: valid for `1 ≤ d`
over any commutative ring `R`. -/
theorem difPeriSeries_mul_denom {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    difPeriSeries d t *
        (1 - PowerSeries.X - PowerSeries.C t * PowerSeries.X * (1 - PowerSeries.X ^ d) -
          PowerSeries.X ^ (d + 1)) =
      PowerSeries.X := by
  have hG : evalXY (1 : R) (difBivSeries d t) = PowerSeries.X * difPeriSeries d t := by
    have hdb : difBivSeries d t = partBivSeries (difCount d) t := by
      ext e; rw [coeff_difBivSeries, coeff_partBivSeries]
    rw [hdb, evalXY_partBivSeries (difCount d) t 1]
    congr 1; ext n; simp
  have hid := congrArg (evalXY (1 : R)) (difBivSeries_mul_denom hd t)
  simp only [map_mul, map_sub, map_one, map_pow, evalXY_X0, evalXY_X1, evalXY_C, hG,
    map_one, one_mul] at hid
  rw [show PowerSeries.X * PowerSeries.X ^ d = PowerSeries.X ^ (d + 1) from by ring, mul_assoc]
    at hid
  exact PowerSeries.X_mul_cancel hid

/-- **Lemma `le:gfd` (`gf:dif`, `main.tex:590`), `invOfUnit` form**: valid for `1 ≤ d` over any
commutative ring `R`. -/
theorem difPeriSeries_eq {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R] (t : R) :
    difPeriSeries d t =
      PowerSeries.X *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.C t * PowerSeries.X * (1 - PowerSeries.X ^ d) -
            PowerSeries.X ^ (d + 1)) 1 :=
  ps_eq_mul_invOfUnit _ 1 (difPeriSeries_mul_denom hd t) (by simp)

end Papers.arxiv_2204_02879
