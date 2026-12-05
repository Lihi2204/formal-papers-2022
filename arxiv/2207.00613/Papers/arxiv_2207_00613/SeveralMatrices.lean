module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v3,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00613.MultiDefs
public import Papers.arxiv_2207_00613.WordsAndPaths
public import Papers.arxiv_2207_00613.MatrixEstimates

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Multi-Generator Concentration and Almost-Sure Convergence for Several Matrices

Formalization of Section 5 ("The case of several matrices.") of Michael Anshelevich and
Austin Pritchett, *Product of exponentials concentrates around the exponential of the sum*
(`arXiv:2207.00613v3`, `Revision3-arXiv.tex`, lines 567–678).

## Main declarations

* `Papers.«arxiv-2207.00613».card_balancedWord`: cardinality of `BalancedWord N n`.
* `Papers.«arxiv-2207.00613».wordABC`, `wordACB`, `wordBCA`, `wordABC_eq_stdWord`,
  `rho1Multi_wordACB_wordBCA`, `swapDist_wordACB_wordBCA`, `rho1Multi_wordABC_wordBCA`,
  `swapDist_wordABC_wordBCA`, `rho1Multi_eq_and_swapDist_ne_example`: `N = 3` counterexample.
* `Papers.«arxiv-2207.00613».exists_swapSteps`, `swapDist_le_sum_abs_prefixCount`,
  `swapDist_le_sq_mul_rho1Multi`, `swapDist_le_half_sq_mul_rhoInftyMulti`: swap-distance bounds.
* `Papers.«arxiv-2207.00613».prefixCount_stdWord`,
  `half_rhoInftyMulti_stdWord_le_tauStat_add_inv`: `stdWord N n` prefix count and `tauStat` bound.
* `Papers.«arxiv-2207.00613».shiftedMultinomial`, `card_rhoInftyMulti_stdWord_ge_le`,
  `shiftedMultinomial_div_card_balancedWord`,
  `tendsto_proportion_rhoInftyMulti_stdWord_ge_zero_of_tendsto`,
  `tendsto_proportion_rhoInftyMulti_stdWord_ge_zero`,
  `erratum_prop_multi_tail_without_tendsto_atTop`: multinomial reflection bound, tail, erratum.
* `Papers.«arxiv-2207.00613».norm_wordExpProdMulti_sub_le_rhoInftyMulti`,
  `norm_wordExpProdMulti_sub_exp_sum_le`, `ae_tendsto_wordExpProdMulti`,
  `ae_tendsto_matrix_wordExpProdMulti`, `ae_tendsto_seminorm_matrix_wordExpProdMulti`:
  Lipschitz estimate and almost-sure convergence in normed algebras and arbitrary matrix norms.

## Formalization notes

In `Revision3-arXiv.tex:650-652`, part (b) states only `p(n) = o(n^{1/6})` while invoking the
two-matrix Stirling corollary (`Revision3-arXiv.tex:312`), which also requires `p(n) → ∞` (and
writes `\mathcal{W}_n` for `\mathcal{W}_n^{(N)}`). `erratum_prop_multi_tail_without_tendsto_atTop`
verifies that for `N = 2` and `p(n) = 1 / √n = o(n^{1/6})`, the proportion tends to `1` not `0`.
-/

public section

namespace Papers.arxiv_2207_00613

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Nat

/-! ### Basic multi-generator API helpers -/

@[simp]
theorem rhoInftyMulti_self {N n : ℕ} (w : BalancedWord N n) : rhoInftyMulti w w = 0 := by
  rw [rhoInftyMulti_def]; simp

theorem rhoInftyMulti_nonneg {N n : ℕ} (w v : BalancedWord N n) : 0 ≤ rhoInftyMulti w v := by
  rw [rhoInftyMulti_def]; positivity

@[simp]
theorem rho1Multi_self {N n : ℕ} (w : BalancedWord N n) : rho1Multi w w = 0 := by
  rw [rho1Multi_def]; simp

theorem rho1Multi_nonneg {N n : ℕ} (w v : BalancedWord N n) : 0 ≤ rho1Multi w v := by
  rw [rho1Multi_def]; exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
theorem swapSteps_zero_iff {N n : ℕ} {w v : BalancedWord N n} : SwapSteps 0 w v ↔ w = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .zero w⟩

private lemma swapSteps_succ_iff {N n k : ℕ} {w v : BalancedWord N n} :
    SwapSteps (k + 1) w v ↔ ∃ u, AdjSwap w u ∧ SwapSteps k u v :=
  ⟨fun h ↦ match h with | .succ hab h' => ⟨_, hab, h'⟩, fun ⟨_, hab, h'⟩ ↦ .succ hab h'⟩

private lemma prefixCount_le {N n : ℕ} (w : BalancedWord N n) (k : Fin N) (j : ℕ) :
    prefixCount w k j ≤ n :=
  le_trans (by rw [prefixCount_def]; exact card_le_card fun i hi ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩) (w.card_letter k).le

private lemma natCast_toNat_abs_sub (a b : ℕ) :
    ((|(a : ℤ) - (b : ℤ)|).toNat : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using
    congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (abs_nonneg ((a : ℤ) - (b : ℤ))))

private lemma balancedWord_eq_iff_forall_prefixCount {N n : ℕ} {w v : BalancedWord N n} :
    w = v ↔ ∀ j ∈ Finset.Icc 1 (N * n), ∀ k : Fin N, prefixCount w k j = prefixCount v k j := by
  refine ⟨by rintro rfl _ _ _; rfl, fun h ↦ ?_⟩
  ext ⟨i, hi⟩
  have hi1 := h (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (w.letter ⟨i, hi⟩)
  have hi0 : prefixCount w (w.letter ⟨i, hi⟩) i = prefixCount v (w.letter ⟨i, hi⟩) i := by
    rcases i with _ | m <;> [simp; exact h (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) _]
  rw [prefixCount_succ w _ hi, prefixCount_succ v _ hi, hi0] at hi1
  by_cases heq : v.letter ⟨i, hi⟩ = w.letter ⟨i, hi⟩
  · exact congrArg Fin.val heq.symm
  · simp only [heq, ↓reduceIte] at hi1; omega

private lemma rhoInftyMulti_ge_two_div_of_ne {N n : ℕ} (hn : 0 < n)
    {w v : BalancedWord N n} (hne : w ≠ v) : 2 / (n : ℝ) ≤ rhoInftyMulti w v := by
  obtain ⟨j, hj, k, hjk⟩ : ∃ j ∈ Finset.Icc 1 (N * n), ∃ k : Fin N,
      prefixCount w k j ≠ prefixCount v k j := by
    by_contra hall; push Not at hall; exact hne (balancedWord_eq_iff_forall_prefixCount.mpr hall)
  let f : ℕ × Fin N → ℕ :=
    fun p ↦ (|(prefixCount w p.2 p.1 : ℤ) - (prefixCount v p.2 p.1 : ℤ)|).toNat
  have h1 : 1 ≤ f (j, k) := Int.ofNat_le.mp <| by
    dsimp [f]; rw [Int.toNat_of_nonneg (abs_nonneg _)]
    exact abs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_injective.ne hjk))
  have hle : 1 ≤ (Finset.Icc 1 (N * n) ×ˢ (Finset.univ : Finset (Fin N))).sup f :=
    le_trans h1 (Finset.le_sup (f := f) (s := Finset.Icc 1 (N * n) ×ˢ Finset.univ)
      (mem_product.mpr ⟨hj, mem_univ k⟩))
  rw [rhoInftyMulti_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc 2 / (n : ℝ) = (2 / (n : ℝ)) * ((1 : ℕ) : ℝ) := by simp
    _ ≤ (2 / (n : ℝ)) * _ := by gcongr

/-! ### Cardinality of `BalancedWord N n` (`Revision3-arXiv.tex:571-583, 665`) -/

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (hst : s = t) (j : Fin k) :
    (s.orderIsoOfFin hs j).1 = (t.orderIsoOfFin ht j).1 := by subst hst; rfl

private lemma card_fixedCountWord :
    ∀ (N m : ℕ) (c : Fin N → ℕ), ∑ k : Fin N, c k = m →
      Fintype.card {f : Fin m → Fin N //
        ∀ k : Fin N, (Finset.univ.filter fun i : Fin m ↦ f i = k).card = c k} =
        Nat.multinomial Finset.univ c
  | 0, m, c, hm => by
    have hm0 : m = 0 := by simpa using hm.symm
    subst hm0; rw [Finset.univ_eq_empty, Nat.multinomial_empty, Fintype.card_eq_one_iff]
    exact ⟨⟨fun i ↦ i.elim0, fun k ↦ k.elim0⟩, fun f ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
  | N + 1, m, c, hm => by
    let m' : ℕ := ∑ k : Fin N, c k.castSucc
    have hm' : m' + c (Fin.last N) = m := by simpa [m', Fin.sum_univ_castSucc] using hm
    let P := (Finset.univ : Finset (Fin m)).powersetCard (c (Fin.last N))
    let T := {g : Fin m' → Fin N //
      ∀ k : Fin N, (Finset.univ.filter fun j : Fin m' ↦ g j = k).card = c k.castSucc}
    let W := {f : Fin m → Fin (N + 1) //
      ∀ k : Fin (N + 1), (Finset.univ.filter fun i : Fin m ↦ f i = k).card = c k}
    have hcomp_card (S : P) : S.1ᶜ.card = m' := by
      rw [Finset.card_compl, Fintype.card_fin, (mem_powersetCard.mp S.2).2]; omega
    let ord (S : P) : Fin m' ≃o ↥(S.1ᶜ) := S.1ᶜ.orderIsoOfFin (hcomp_card S)
    let build (S : P) (g : T) (i : Fin m) : Fin (N + 1) :=
      if hi : i ∈ S.1 then Fin.last N else (g.1 ((ord S).symm ⟨i, mem_compl.mpr hi⟩)).castSucc
    have build_last (S : P) (g : T) :
        (Finset.univ.filter fun i : Fin m ↦ build S g i = Fin.last N) = S.1 := by
      ext i; simp only [mem_filter, mem_univ, true_and, build]
      by_cases hi : i ∈ S.1 <;> simp [hi, (Fin.castSucc_lt_last _).ne]
    have hcard_bij (S : P) (f : Fin m → Fin (N + 1)) (g : Fin m' → Fin N)
        (hS : ∀ i ∈ S.1, f i = Fin.last N)
        (hord : ∀ j : Fin m', f (ord S j).1 = (g j).castSucc) (k : Fin N) :
        (Finset.univ.filter fun j : Fin m' ↦ g j = k).card =
          (Finset.univ.filter fun i : Fin m ↦ f i = k.castSucc).card := by
      refine Finset.card_bij (fun j _ ↦ (ord S j).1)
        (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, (hord j).trans (congrArg Fin.castSucc
          (mem_filter.mp hj).2)⟩) (fun _ _ _ _ h ↦ (ord S).injective (Subtype.ext h)) fun i hi ↦ ?_
      rw [mem_filter] at hi
      have hnot : i ∉ S.1 := fun hiS ↦ (Fin.castSucc_lt_last k).ne (hi.2.symm.trans (hS i hiS))
      have hsub := congrArg Subtype.val ((ord S).apply_symm_apply ⟨i, mem_compl.mpr hnot⟩)
      exact ⟨(ord S).symm ⟨i, mem_compl.mpr hnot⟩, mem_filter.mpr ⟨mem_univ _,
        Fin.castSucc_injective N (by rw [← hord, hsub, hi.2])⟩, hsub⟩
    let e : W ≃ P × T :=
      { toFun f :=
          let S : P := ⟨Finset.univ.filter fun i : Fin m ↦ f.1 i = Fin.last N,
            mem_powersetCard.mpr ⟨subset_univ _, f.2 (Fin.last N)⟩⟩
          let g : Fin m' → Fin N := fun j ↦
            ⟨(f.1 (ord S j).1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (f.1 _).isLt)
              fun hv ↦ (mem_compl.mp (ord S j).2)
                (mem_filter.mpr ⟨mem_univ _, Fin.ext (hv.trans (Fin.val_last N).symm)⟩)⟩
          ⟨S, ⟨g, fun k ↦ by rw [hcard_bij S f.1 g (fun _ hi ↦ (mem_filter.mp hi).2)
            (fun _ ↦ Fin.ext rfl) k, f.2 k.castSucc]⟩⟩
        invFun p := ⟨build p.1 p.2, Fin.lastCases
          (by rw [build_last]; exact (mem_powersetCard.mp p.1.2).2) (fun r ↦ by
            rw [← hcard_bij p.1 (build p.1 p.2) p.2.1 (fun i hi ↦ by simp [build, hi])
              (fun j ↦ by simp [build, mem_compl.mp (ord p.1 j).2]) r, p.2.2 r])⟩
        left_inv f := by
          ext i; dsimp [build]
          by_cases hm : i ∈ Finset.univ.filter fun x : Fin m ↦ f.1 x = Fin.last N
          · simp [hm, (mem_filter.mp hm).2]
          · simp only [hm, ↓reduceDIte]
            exact congrArg (fun x ↦ (f.1 x).val) (congrArg Subtype.val
              ((ord _).apply_symm_apply ⟨i, mem_compl.mpr hm⟩))
        right_inv p := by
          rcases p with ⟨S, g⟩
          let S' : P := ⟨Finset.univ.filter fun i ↦ build S g i = Fin.last N,
            mem_powersetCard.mpr
              ⟨subset_univ _, (build_last S g).symm ▸ (mem_powersetCard.mp S.2).2⟩⟩
          have hS : S' = S := Subtype.ext (build_last S g)
          refine Prod.ext hS (Subtype.ext (funext fun j ↦ Fin.ext ?_))
          have hval := orderIsoOfFin_val_congr (hcomp_card S') (hcomp_card S)
            (congrArg (fun x : P ↦ x.1ᶜ) hS) j
          dsimp [ord] at hval ⊢; rw [hval]; change (build S g (ord S j).1).val = (g.1 j).val
          simp [build, mem_compl.mp (ord S j).2] }
    have hmult : Nat.multinomial Finset.univ c = m.choose (c (Fin.last N)) *
        Nat.multinomial Finset.univ (fun k : Fin N ↦ c k.castSucc) := by
      have h1 := Nat.multinomial_spec Finset.univ c; rw [hm, Fin.prod_univ_castSucc] at h1
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : c (Fin.last N) ≤ m)
      rw [show m - c (Fin.last N) = m' by omega] at hch
      apply Nat.mul_left_cancel (mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
        (Nat.factorial_pos _))
      rw [h1, ← hch, ← Nat.multinomial_spec Finset.univ (fun k : Fin N ↦ c k.castSucc)]; ring
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin,
      card_fixedCountWord N m' (fun k : Fin N ↦ c k.castSucc) rfl, hmult]

/-- The cardinality of `BalancedWord N n` (`\mathcal{W}_n^{(N)}`) equals
`Nat.multinomial Finset.univ (fun _ : Fin N ↦ n)`. -/
theorem card_balancedWord (N n : ℕ) :
    Fintype.card (BalancedWord N n) = Nat.multinomial Finset.univ (fun _ : Fin N ↦ n) := by
  rw [Fintype.card_congr (balancedWordSubtypeEquiv N n)]
  exact card_fixedCountWord N (N * n) (fun _ : Fin N ↦ n) (by simp)

/-! ### Counterexample for `N = 3`: `rho1Multi` vs `swapDist` (`Revision3-arXiv.tex:586-595`) -/

/-- The word `ABC` in `BalancedWord 3 1` (`0, 1, 2`). -/
def wordABC : BalancedWord 3 1 := ⟨![0, 1, 2], fun k ↦ by fin_cases k <;> decide⟩

/-- The word `ACB` in `BalancedWord 3 1` (`0, 2, 1`). -/
def wordACB : BalancedWord 3 1 := ⟨![0, 2, 1], fun k ↦ by fin_cases k <;> decide⟩

/-- The word `BCA` in `BalancedWord 3 1` (`1, 2, 0`). -/
def wordBCA : BalancedWord 3 1 := ⟨![1, 2, 0], fun k ↦ by fin_cases k <;> decide⟩

theorem wordABC_eq_stdWord : wordABC = stdWord 3 1 := by
  ext i; fin_cases i <;> (rw [stdWord_letter (by omega)]; decide)

private lemma rho1Multi_int_sum_eq {w v : BalancedWord 3 1} (hval :
    (∑ j ∈ Finset.Icc 1 3, ∑ k : Fin 3,
      |(prefixCount w k j : ℤ) - (prefixCount v k j : ℤ)|) = 4) : 9 * rho1Multi w v = 4 := by
  rw [rho1Multi_def]
  have hreal : (∑ j ∈ Finset.Icc 1 (3 * 1), ∑ k : Fin 3,
      |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)|) = 4 := by
    simpa only [mul_one] using (by exact_mod_cast hval : (∑ j ∈ Finset.Icc 1 3, ∑ k : Fin 3,
      |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)|) = 4)
  rw [hreal]; norm_num

private lemma swapSteps_succ_3_1 {k : ℕ} {w v : BalancedWord 3 1} (h : SwapSteps (k + 1) w v) :
    SwapSteps k (swapAt w 0 (by omega)) v ∨ SwapSteps k (swapAt w 1 (by omega)) v := by
  rcases swapSteps_succ_iff.mp h with ⟨u, hwu, hu⟩; rw [adjSwap_iff] at hwu
  rcases hwu with ⟨i, hi, rfl⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact Or.inl hu; exact Or.inr hu]

private lemma absurd_swapSteps_zero {w v : BalancedWord 3 1} (h : SwapSteps 0 w v)
    (hne : (w.letter 0, w.letter 1) ≠ (v.letter 0, v.letter 1)) : False :=
  hne (congrArg (fun x : BalancedWord 3 1 ↦ (x.letter 0, x.letter 1)) (swapSteps_zero_iff.mp h))

/-- Unnormalized `ℓ¹` sum between `ACB` and `BCA` equals `2 + 2 + 0 = 4`. -/
theorem rho1Multi_wordACB_wordBCA : 9 * rho1Multi wordACB wordBCA = 4 :=
  rho1Multi_int_sum_eq (by simp only [prefixCount_def]; decide)

/-- Minimal swap distance between `ACB` and `BCA` is `3`. -/
theorem swapDist_wordACB_wordBCA : swapDist wordACB wordBCA = 3 := by
  have h3 : SwapSteps 3 wordACB wordBCA :=
    .succ (adjSwap_iff.mpr ⟨1, by omega, rfl⟩) (.succ (adjSwap_iff.mpr ⟨0, by omega, rfl⟩)
      (.succ (adjSwap_iff.mpr ⟨1, by omega, rfl⟩) (by
        rw [show swapAt (swapAt (swapAt wordACB 1 (by omega)) 0 (by omega)) 1 (by omega) =
            wordBCA by ext i; simp only [swapAt_letter]; fin_cases i <;> decide]
        exact .zero wordBCA)))
  refine le_antisymm (swapDist_le_of_swapSteps h3) (Nat.le_of_not_lt fun hlt ↦ ?_)
  have hmem := swapSteps_swapDist_of_exists ⟨3, h3⟩
  rcases (by omega : swapDist wordACB wordBCA = 0 ∨ swapDist wordACB wordBCA = 1 ∨
      swapDist wordACB wordBCA = 2) with hd | hd | hd <;> rw [hd] at hmem
  · exact absurd_swapSteps_zero hmem (by decide)
  · rcases swapSteps_succ_3_1 hmem with h | h <;>
      exact absurd_swapSteps_zero h (by simp only [swapAt_letter]; decide)
  · rcases swapSteps_succ_3_1 hmem with h | h <;> rcases swapSteps_succ_3_1 h with h | h <;>
      exact absurd_swapSteps_zero h (by simp only [swapAt_letter]; decide)

/-- Unnormalized `ℓ¹` sum between `ABC` and `BCA` equals `2 + 1 + 1 = 4`. -/
theorem rho1Multi_wordABC_wordBCA : 9 * rho1Multi wordABC wordBCA = 4 :=
  rho1Multi_int_sum_eq (by simp only [prefixCount_def]; decide)

/-- Minimal swap distance between `ABC` and `BCA` is `2`. -/
theorem swapDist_wordABC_wordBCA : swapDist wordABC wordBCA = 2 := by
  have h2 : SwapSteps 2 wordABC wordBCA :=
    .succ (adjSwap_iff.mpr ⟨0, by omega, rfl⟩) (.succ (adjSwap_iff.mpr ⟨1, by omega, rfl⟩) (by
      rw [show swapAt (swapAt wordABC 0 (by omega)) 1 (by omega) = wordBCA by
        ext i; simp only [swapAt_letter]; fin_cases i <;> decide]
      exact .zero wordBCA))
  refine le_antisymm (swapDist_le_of_swapSteps h2) (Nat.le_of_not_lt fun hlt ↦ ?_)
  have hmem := swapSteps_swapDist_of_exists ⟨2, h2⟩
  rcases (by omega : swapDist wordABC wordBCA = 0 ∨ swapDist wordABC wordBCA = 1) with hd | hd <;>
    rw [hd] at hmem
  · exact absurd_swapSteps_zero hmem (by decide)
  · rcases swapSteps_succ_3_1 hmem with h | h <;>
      exact absurd_swapSteps_zero h (by simp only [swapAt_letter]; decide)

/-- For `N = 3`, `rho1Multi` and `swapDist` do not determine each other. -/
theorem rho1Multi_eq_and_swapDist_ne_example :
    rho1Multi wordACB wordBCA = rho1Multi wordABC wordBCA ∧
      swapDist wordACB wordBCA ≠ swapDist wordABC wordBCA := by
  refine ⟨by linarith [rho1Multi_wordACB_wordBCA, rho1Multi_wordABC_wordBCA], ?_⟩
  rw [swapDist_wordACB_wordBCA, swapDist_wordABC_wordBCA]; omega

/-! ### Permutation inversion bound and `swapDist ≤ (1 / 2) N^2 n^2 rhoInftyMulti` -/

private noncomputable def posEquiv {N n : ℕ} (w : BalancedWord N n) : Fin N × Fin n ≃ Fin (N * n) :=
  Equiv.ofBijective (fun p ↦ posLetter w p.1 p.2) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h ↦ by
      have hk : k₁ = k₂ := by simpa [letter_posLetter] using congrArg w.letter h
      subst hk; exact Prod.ext rfl ((posLetter w k₁).injective h), by simp [Fintype.card_prod]⟩

private lemma letter_comp_posEquiv {N n : ℕ} (w v : BalancedWord N n) :
    v.letter = w.letter ∘ ((posEquiv v).symm.trans (posEquiv w)) := by
  funext i; obtain ⟨⟨k, r⟩, rfl⟩ := (posEquiv v).surjective i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (letter_posLetter v k r).trans (letter_posLetter w k r).symm

private def invSet {m : ℕ} (σ : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private def invCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ := (invSet σ).card

private lemma perm_eq_one_of_invCount_eq_zero {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (h0 : invCount σ = 0) : σ = 1 := by
  have hmono : ∀ a b : Fin m, a < b → σ a < σ b := fun a b hab ↦ by
    have hnot : (a, b) ∉ invSet σ := by rw [invCount, Finset.card_eq_zero] at h0; simp [h0]
    simp only [invSet, mem_filter, mem_univ, true_and, not_and, not_lt] at hnot
    exact lt_of_le_of_ne (hnot hab) fun heq ↦ hab.ne (σ.injective heq.symm).symm
  have hle : ∀ (i : ℕ) (hi : i < m), i ≤ (σ ⟨i, hi⟩).val := fun i ↦ by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih => intro hr; exact Nat.succ_le_of_lt (lt_of_le_of_lt
        (ih (Nat.lt_of_succ_lt hr)) (hmono _ _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))))
  have hsub : ∑ a : Fin m, ((σ a).val - (a.val : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun x : Fin m ↦ (x.val : ℤ)), sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ by
    have ha := hle a.val a.isLt; simp only [Fin.eta] at ha; omega] at hsub
  ext a; simp only [Equiv.Perm.one_apply]; have h0 := hsub a (mem_univ a); omega

private lemma exists_adj_inv_of_invCount_pos {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hpos : 0 < invCount σ) :
    ∃ (i : ℕ) (hi : i + 1 < m), σ ⟨i + 1, hi⟩ < σ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  by_contra hall; push Not at hall
  have hstep : ∀ (d x : ℕ) (hx : x + d < m), σ ⟨x, by omega⟩ ≤ σ ⟨x + d, hx⟩ := fun d ↦ by
    induction d with
    | zero => intro x hx; simp
    | succ r ih => intro x hx; exact le_trans (ih x (by omega)) (hall (x + r) hx)
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos; rw [invSet, mem_filter] at hab
  have hb : b.val < m := b.isLt; have hab_lt : a.val < b.val := hab.2.1
  have hle := hstep (b.val - a.val) a.val (by omega)
  rw [show (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b from Fin.ext (by dsimp; omega)] at hle
  exact (not_le_of_gt hab.2.2) hle

private lemma invCount_mul_swap_adj {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : ℕ) (hi : i + 1 < m)
    (hinv : σ ⟨i + 1, hi⟩ < σ ⟨i, Nat.lt_of_succ_lt hi⟩) :
    invCount (σ * Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) + 1 = invCount σ := by
  let i₀ : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩; let i₁ : Fin m := ⟨i + 1, hi⟩
  let τ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  have hmem : (i₀, i₁) ∈ invSet σ :=
    mem_filter.mpr ⟨mem_univ _, Fin.mk_lt_mk.mpr (Nat.lt_succ_self i), hinv⟩
  have hswap_lt : ∀ {a b : Fin m}, a < b → (a, b) ≠ (i₀, i₁) → τ a < τ b := fun {a b} hab hne ↦ by
    change a.val < b.val at hab; change (τ a).val < (τ b).val
    have hab_ne : ¬ (a = i₀ ∧ b = i₁) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    rw [Equiv.swap_apply_def i₀ i₁ a, Equiv.swap_apply_def i₀ i₁ b]
    split_ifs with ha0 ha1 hb0 hb1 <;> simp_all [Fin.ext_iff, i₀, i₁] <;> omega
  have hbij : invCount (σ * τ) = ((invSet σ).erase (i₀, i₁)).card := by
    refine Finset.card_bij (fun p _ ↦ (τ p.1, τ p.2)) ?_
      (fun _ _ _ _ h ↦ Prod.ext (τ.injective (congrArg Prod.fst h))
        (τ.injective (congrArg Prod.snd h))) ?_
    · rintro ⟨a, b⟩ hp; rw [invSet, mem_filter] at hp
      have hne : (a, b) ≠ (i₀, i₁) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hinv (by simpa [Equiv.Perm.mul_apply, τ] using hp.2.2)
      rw [mem_erase, invSet, mem_filter]
      refine ⟨fun heq ↦ ?_, mem_univ _, hswap_lt hp.2.1 hne,
        by simpa [Equiv.Perm.mul_apply] using hp.2.2⟩
      have ha' : a = i₁ := by simpa [τ] using congrArg τ (congrArg Prod.fst heq)
      have hb' : b = i₀ := by simpa [τ] using congrArg τ (congrArg Prod.snd heq)
      subst ha' hb'; have hlt' : i + 1 < i := hp.2.1; omega
    · rintro ⟨x, y⟩ hxy; rw [mem_erase, invSet, mem_filter] at hxy
      exact ⟨(τ x, τ y), mem_filter.mpr ⟨mem_univ _, hswap_lt hxy.2.2.1 hxy.1,
        by simpa [Equiv.Perm.mul_apply, τ] using hxy.2.2.2⟩, by simp [τ]⟩
  change invCount (σ * τ) + 1 = invCount σ
  rw [hbij, Finset.card_erase_of_mem hmem, invCount]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨(i₀, i₁), hmem⟩)

private lemma swapSteps_of_letter_comp {N n : ℕ} :
    ∀ (k : ℕ) (w v : BalancedWord N n) (σ : Equiv.Perm (Fin (N * n))),
      invCount σ = k → v.letter = w.letter ∘ σ → SwapSteps k v w
  | 0, w, v, σ, h0, hcomp => by
    have heq : v = w := by
      ext i; simpa [perm_eq_one_of_invCount_eq_zero h0] using congrArg Fin.val (congrFun hcomp i)
    subst heq; exact .zero v
  | k + 1, w, v, σ, hk, hcomp => by
    obtain ⟨i, hi, hinv⟩ := exists_adj_inv_of_invCount_pos (by omega : 0 < invCount σ)
    let τ : Equiv.Perm (Fin (N * n)) := Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
    have hcomp' : (swapAt v i hi).letter = w.letter ∘ (σ * τ) := by
      ext m; simp [swapAt_letter, τ, hcomp, Function.comp_apply]
    exact .succ (adjSwap_iff.mpr ⟨i, hi, rfl⟩) (swapSteps_of_letter_comp k w (swapAt v i hi)
      (σ * τ) (Nat.succ_inj.mp ((invCount_mul_swap_adj σ i hi hinv).trans hk)) hcomp')

private lemma invCount_le_sum_abs_sub {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    invCount σ ≤ ∑ a : Fin m, (|(σ a : ℤ) - (a : ℤ)|).toNat := by
  let S₁ := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ p.2 ≤ σ p.1
  let S₂ := Finset.univ.filter fun p : Fin m × Fin m ↦ σ p.2 < σ p.1 ∧ σ p.1 < p.2
  have hsub : invSet σ ⊆ S₁ ∪ S₂ := fun ⟨a, b⟩ hab ↦ by
    rw [invSet, mem_filter] at hab; rcases le_or_gt b (σ a) with hle | hgt
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hab.2.1, hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hab.2.2, hgt⟩)
  have hS₁ :
      S₁.card = ∑ a : Fin m, (Finset.univ.filter fun b : Fin m ↦ a < b ∧ b ≤ σ a).card := by
    simp only [S₁, Finset.card_filter, Fintype.sum_prod_type]
  have hS₂ :
      S₂.card = ∑ b : Fin m, (Finset.univ.filter fun a : Fin m ↦ σ b < σ a ∧ σ a < b).card := by
    simp only [S₂, Finset.card_filter, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have h1 (a : Fin m) :
      (Finset.univ.filter fun b : Fin m ↦ a < b ∧ b ≤ σ a).card ≤ (σ a).val - a.val :=
    le_trans (Finset.card_le_card_of_injOn Fin.val (fun b hb ↦ mem_coe.mpr
      (mem_Ioc.mpr ⟨(mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩))
      fun _ _ _ _ h ↦ Fin.ext h) (by simp [Nat.card_Ioc])
  have h2 (b : Fin m) :
      (Finset.univ.filter fun a : Fin m ↦ σ b < σ a ∧ σ a < b).card ≤ b.val - (σ b).val :=
    le_trans (Finset.card_le_card_of_injOn (fun a ↦ (σ a).val) (fun a ha ↦ mem_coe.mpr
      (mem_Ioc.mpr ⟨(mem_filter.mp ha).2.1, (mem_filter.mp ha).2.2.le⟩))
      fun _ _ _ _ h ↦ σ.injective (Fin.ext h)) (by simp [Nat.card_Ioc])
  have hsum_term (c : Fin m) :
      ((σ c).val - c.val) + (c.val - (σ c).val) = (|(σ c : ℤ) - (c : ℤ)|).toNat := by
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Int.toNat_of_nonneg (abs_nonneg _)]
    rcases le_total c.val (σ c).val with h | h
    · rw [Int.ofNat_sub h, Nat.sub_eq_zero_of_le h,
        abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))]; omega
    · rw [Nat.sub_eq_zero_of_le h, Int.ofNat_sub h,
        abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h))]; omega
  calc invCount σ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    _ = ∑ c : Fin m, ((Finset.univ.filter fun b : Fin m ↦ c < b ∧ b ≤ σ c).card +
          (Finset.univ.filter fun a : Fin m ↦ σ c < σ a ∧ σ a < c).card) := by
        rw [hS₁, hS₂, Finset.sum_add_distrib]
    _ ≤ ∑ c : Fin m, (((σ c).val - c.val) + (c.val - (σ c).val)) :=
        Finset.sum_le_sum fun c _ ↦ add_le_add (h1 c) (h2 c)
    _ = ∑ c : Fin m, (|(σ c : ℤ) - (c : ℤ)|).toNat :=
        Finset.sum_congr rfl fun c _ ↦ hsum_term c

private lemma sum_Ico_indicator_lt_sub_int {L R a b : ℕ}
    (hLa : L ≤ a) (haR : a ≤ R) (hLb : L ≤ b) (hbR : b ≤ R) :
    (∑ m ∈ Finset.Ico L R,
      |(if m < a then (1 : ℤ) else 0) - (if m < b then (1 : ℤ) else 0)|) = |(a : ℤ) - (b : ℤ)| := by
  have haux (x y : ℕ) (hLx : L ≤ x) (hyR : y ≤ R) (hxy : x ≤ y) :
      (∑ m ∈ Finset.Ico L R, |(if m < x then (1 : ℤ) else 0) - (if m < y then (1 : ℤ) else 0)|) =
        (y - x : ℕ) := by
    have hterm (m : ℕ) : |(if m < x then (1 : ℤ) else 0) - (if m < y then (1 : ℤ) else 0)| =
        if x ≤ m ∧ m < y then 1 else 0 := by
      by_cases h1 : m < x <;> by_cases h2 : m < y <;> simp [h1, h2]; omega
    simp_rw [hterm, Finset.sum_boole]
    rw [show ((Finset.Ico L R).filter fun m ↦ x ≤ m ∧ m < y) = Finset.Ico x y by
      ext m; simp only [mem_filter, mem_Ico]; omega, Nat.card_Ico]
  rcases le_total a b with hab | hba
  · rw [haux a b hLa hbR hab, abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr hab))]; omega
  · simp_rw [abs_sub_comm (if _ < a then (1 : ℤ) else 0)]
    rw [haux b a hLb haR hba, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hba))]; omega

private lemma posLetter_lt_iff_lt_prefixCount {N n : ℕ} (w : BalancedWord N n) (k : Fin N)
    (r : Fin n) (j : ℕ) : (posLetter w k r).val < j ↔ r.val < prefixCount w k j := by
  have himg : (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k) =
      (Finset.univ.filter fun s : Fin n ↦ (posLetter w k s).val < j).map
        (posLetter w k).toEmbedding := by
    ext i; simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ⟨hlt, hik⟩ ↦
        let ⟨s, hs⟩ := (mem_range_posLetter_iff w k i).mpr hik; ⟨s, hs ▸ hlt, hs⟩,
      fun ⟨s, hlt, hs⟩ ↦ hs ▸ ⟨hlt, letter_posLetter w k s⟩⟩
  rw [prefixCount_def, himg, card_map]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ by_contra fun hge ↦ ?_⟩
  · have hle := card_le_card (s := Finset.Iic r) fun s hs ↦ mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_lt (Fin.val_le_of_le ((posLetter w k).monotone (mem_Iic.mp hs))) hlt⟩
    rw [Fin.card_Iic] at hle; omega
  · have hle := card_le_card (s := Finset.univ.filter fun s : Fin n ↦ (posLetter w k s).val < j)
      (t := Finset.Iio r) fun s hs ↦ mem_Iio.mpr (by_contra fun hrs ↦ by
        have := (posLetter w k).monotone (not_lt.mp hrs); have := (mem_filter.mp hs).2; omega)
    rw [Fin.card_Iio] at hle; omega

private lemma sum_abs_posLetter_eq_sum_abs_prefixCount {N n : ℕ} (w v : BalancedWord N n)
    (k : Fin N) :
    (∑ r : Fin n, |((posLetter w k r : ℕ) : ℤ) - ((posLetter v k r : ℕ) : ℤ)|) =
      ∑ j ∈ Finset.Icc 1 (N * n), |(prefixCount w k j : ℤ) - (prefixCount v k j : ℤ)| := by
  let g (r : Fin n) (j : ℕ) : ℤ :=
    |(if (posLetter w k r).val < j then (1 : ℤ) else 0) -
      (if (posLetter v k r).val < j then (1 : ℤ) else 0)|
  have hlhs : (∑ r : Fin n, ∑ j ∈ Finset.Icc 1 (N * n), g r j) =
      ∑ r : Fin n, |((posLetter w k r : ℕ) : ℤ) - ((posLetter v k r : ℕ) : ℤ)| := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [show ∀ j : ℕ, g r j = |(if j < (posLetter w k r).val + 1 then (1 : ℤ) else 0) -
        (if j < (posLetter v k r).val + 1 then (1 : ℤ) else 0)| from fun j ↦ by
      dsimp [g]; simp only [Nat.lt_succ_iff, ← not_lt]; split_ifs <;> norm_num]
    rw [show Finset.Icc 1 (N * n) = Finset.Ico 1 (N * n + 1) by
        ext (x : ℕ); simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_indicator_lt_sub_int (by omega) (by omega : _ + 1 ≤ N * n + 1)
        (by omega) (by omega : _ + 1 ≤ N * n + 1)]
    push_cast; congr 1; ring
  have hrhs : (∑ j ∈ Finset.Icc 1 (N * n), ∑ r : Fin n, g r j) =
      ∑ j ∈ Finset.Icc 1 (N * n), |(prefixCount w k j : ℤ) - (prefixCount v k j : ℤ)| :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (∑ r : Fin n, g r j) = ∑ m ∈ Finset.Ico 0 n,
          |(if m < prefixCount w k j then (1 : ℤ) else 0) -
            (if m < prefixCount v k j then (1 : ℤ) else 0)| by
          rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun r _ ↦ by
            dsimp [g]; simp_rw [posLetter_lt_iff_lt_prefixCount],
        sum_Ico_indicator_lt_sub_int (Nat.zero_le _) (prefixCount_le w k j)
          (Nat.zero_le _) (prefixCount_le v k j)]
  rw [← hlhs, Finset.sum_comm, hrhs]

/-- Every pair of words `w, v : BalancedWord N n` is connected by a finite sequence of neighboring
letter swaps. -/
theorem exists_swapSteps {N n : ℕ} (w v : BalancedWord N n) : ∃ k, SwapSteps k w v :=
  ⟨invCount ((posEquiv v).symm.trans (posEquiv w)),
    (swapSteps_of_letter_comp _ w v _ rfl (letter_comp_posEquiv w v)).symm⟩

/-- Spearman-footrule bound: `swapDist w v` is at most the `ℓ¹` prefix-count sum
`∑ j ∈ Finset.Icc 1 (N * n), ∑ k : Fin N, |prefixCount w k j - prefixCount v k j|`. -/
theorem swapDist_le_sum_abs_prefixCount {N n : ℕ} (w v : BalancedWord N n) :
    (swapDist w v : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 (N * n), ∑ k : Fin N,
        |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)| := by
  let π : Equiv.Perm (Fin (N * n)) := (posEquiv v).symm.trans (posEquiv w)
  have hreal : (swapDist w v : ℝ) ≤ ∑ c : Fin (N * n), |(π c : ℝ) - (c : ℝ)| := by
    have hnat : swapDist w v ≤ ∑ c : Fin (N * n), (|(π c : ℤ) - (c : ℤ)|).toNat :=
      le_trans (swapDist_le_of_swapSteps
        (swapSteps_of_letter_comp _ w v π rfl (letter_comp_posEquiv w v)).symm)
        (invCount_le_sum_abs_sub π)
    exact (Nat.cast_le.mpr hnat).trans_eq (by
      push_cast; exact Finset.sum_congr rfl fun c _ ↦ natCast_toNat_abs_sub _ _)
  have hequiv : (∑ c : Fin (N * n), |(π c : ℝ) - (c : ℝ)|) =
      ∑ k : Fin N, ∑ r : Fin n, |((posLetter w k r : ℕ) : ℝ) - ((posLetter v k r : ℕ) : ℝ)| := by
    rw [← Equiv.sum_comp (posEquiv v), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [π]; rw [Equiv.symm_apply_apply]; rfl
  have hk (k : Fin N) :
      (∑ r : Fin n, |((posLetter w k r : ℕ) : ℝ) - ((posLetter v k r : ℕ) : ℝ)|) =
        ∑ j ∈ Finset.Icc 1 (N * n), |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)| := by
    simpa only [Int.cast_sum, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast (R := ℝ)) (sum_abs_posLetter_eq_sum_abs_prefixCount w v k)
  rw [hequiv, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_comm] at hreal; exact hreal

/-- Comparison `swapDist w v ≤ N ^ 2 * n ^ 2 * rho1Multi w v`. -/
theorem swapDist_le_sq_mul_rho1Multi {N n : ℕ} (w v : BalancedWord N n) :
    (swapDist w v : ℝ) ≤ (N : ℝ) ^ 2 * (n : ℝ) ^ 2 * rho1Multi w v := by
  by_cases hNn : N * n = 0
  · have heq : w = v := by ext i; exact absurd i.isLt (by omega)
    subst heq; simp
  · rcases Nat.mul_ne_zero_iff.mp hNn with ⟨hN, hn⟩
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); positivity
    rw [rho1Multi_def, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
    exact swapDist_le_sum_abs_prefixCount w v

private lemma abs_prefixCount_sub_le_half_mul_rhoInftyMulti {N n : ℕ} (w v : BalancedWord N n)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (N * n)) (k : Fin N) :
    |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)| ≤ ((n : ℝ) / 2) * rhoInftyMulti w v := by
  by_cases hn : n = 0
  · subst hn; simp only [Nat.mul_zero, mem_Icc] at hj; omega
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let f : ℕ × Fin N → ℕ :=
      fun p ↦ (|(prefixCount w p.2 p.1 : ℤ) - (prefixCount v p.2 p.1 : ℤ)|).toNat
    have hsup := Finset.le_sup (f := f) (s := Finset.Icc 1 (N * n) ×ˢ Finset.univ)
      (b := (j, k)) (mem_product.mpr ⟨hj, mem_univ k⟩)
    rw [← natCast_toNat_abs_sub, rhoInftyMulti_def]
    calc (f (j, k) : ℝ) = ((n : ℝ) / 2) * ((2 / (n : ℝ)) * (f (j, k) : ℝ)) := by
          field_simp [hnpos.ne']
      _ ≤ ((n : ℝ) / 2) * ((2 / (n : ℝ)) * _) := by gcongr

/-- **Proposition (`Revision3-arXiv.tex:600-602`)**: for all `N, n : ℕ` and
`w, v : BalancedWord N n`, `swapDist w v ≤ (1 / 2) * N ^ 2 * n ^ 2 * rhoInftyMulti w v`. -/
theorem swapDist_le_half_sq_mul_rhoInftyMulti {N n : ℕ} (w v : BalancedWord N n) :
    (swapDist w v : ℝ) ≤ (1 / 2) * (N : ℝ) ^ 2 * (n : ℝ) ^ 2 * rhoInftyMulti w v := by
  calc (swapDist w v : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (N * n), ∑ k : Fin N,
          |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)| := swapDist_le_sum_abs_prefixCount w v
    _ ≤ ∑ _j ∈ Finset.Icc 1 (N * n), ∑ _k : Fin N, (((n : ℝ) / 2) * rhoInftyMulti w v) :=
      Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k _ ↦
        abs_prefixCount_sub_le_half_mul_rhoInftyMulti w v hj k
    _ = (1 / 2) * (N : ℝ) ^ 2 * (n : ℝ) ^ 2 * rhoInftyMulti w v := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring

/-! ### Prefix counts of `stdWord N n` and `tauStat` comparison (`Revision3-arXiv.tex:623-641`) -/

/-- Exact prefix count of letter `k : Fin N` in the standard word `stdWord N n`:
`prefixCount (stdWord N n) k j = (j + N - 1 - k.val) / N` for `0 < N` and `j ≤ N * n`. -/
theorem prefixCount_stdWord {N n j : ℕ} (hN : 0 < N) (hj : j ≤ N * n) (k : Fin N) :
    prefixCount (stdWord N n) k j = (j + N - 1 - k.val) / N := by
  have hdiv (x q : ℕ) (hx : x < N) : (x + N * q) / N = q := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hx, zero_add]
  induction j with
  | zero => rw [prefixCount_zero, zero_add]; exact (Nat.div_eq_of_lt (by omega)).symm
  | succ m ih =>
    have hm : m < N * n := Nat.lt_of_succ_le hj
    rw [prefixCount_succ (stdWord N n) k hm, ih (Nat.le_of_lt hm), stdWord_letter hN]
    have hsplit : m = N * (m / N) + m % N := (Nat.div_add_mod m N).symm
    have hmod_lt : m % N < N := Nat.mod_lt m hN; have hk_lt : k.val < N := k.isLt
    rcases lt_trichotomy (m % N) k.val with hlt | heq | hgt
    · simp only [show (⟨m % N, hmod_lt⟩ : Fin N) ≠ k from fun h ↦ hlt.ne (congrArg Fin.val h),
        ↓reduceIte, add_zero]
      rw [show m + 1 + N - 1 - k.val = (m % N + N - k.val) + N * (m / N) by omega,
        show m + N - 1 - k.val = (m % N + N - 1 - k.val) + N * (m / N) by omega,
        hdiv _ _ (by omega), hdiv _ _ (by omega)]
    · simp only [show (⟨m % N, hmod_lt⟩ : Fin N) = k from Fin.ext heq, ↓reduceIte]
      rw [show m + 1 + N - 1 - k.val = 0 + N * (m / N + 1) by rw [Nat.mul_add_one]; omega,
        show m + N - 1 - k.val = (N - 1) + N * (m / N) by omega, hdiv _ _ hN, hdiv _ _ (by omega)]
    · simp only [show (⟨m % N, hmod_lt⟩ : Fin N) ≠ k from fun h ↦ hgt.ne' (congrArg Fin.val h),
        ↓reduceIte, add_zero]
      rw [show m + 1 + N - 1 - k.val = (m % N - k.val) + N * (m / N + 1) by
          rw [Nat.mul_add_one]; omega,
        show m + N - 1 - k.val = (m % N - 1 - k.val) + N * (m / N + 1) by
          rw [Nat.mul_add_one]; omega, hdiv _ _ (by omega), hdiv _ _ (by omega)]

/-- **Lemma (`Revision3-arXiv.tex:623-628`)**: for all `N, n : ℕ` and `w : BalancedWord N n`,
`(1 / 2) * rhoInftyMulti w (stdWord N n) ≤ tauStat w + 1 / n`. -/
theorem half_rhoInftyMulti_stdWord_le_tauStat_add_inv {N n : ℕ} (w : BalancedWord N n) :
    (1 / 2) * rhoInftyMulti w (stdWord N n) ≤ tauStat w + 1 / (n : ℝ) := by
  by_cases hNn : n = 0 ∨ N = 0
  · rcases hNn with rfl | rfl <;> simp [rhoInftyMulti_def, tauStat_def]
  · rw [not_or] at hNn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hNn.1; have hN_pos : 0 < N := Nat.pos_of_ne_zero hNn.2
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let S_grid := Finset.Icc 1 (N * n) ×ˢ (Finset.univ : Finset (Fin N))
    let f_sup : ℕ × (Fin N × Fin N) → ℕ := fun q ↦
      (|(prefixCount w q.2.1 q.1 : ℤ) - (prefixCount w q.2.2 q.1 : ℤ)|).toNat
    have hpt (p : ℕ × Fin N) (hp : p ∈ S_grid) :
        (((|(prefixCount w p.2 p.1 : ℤ) - (prefixCount (stdWord N n) p.2 p.1 : ℤ)|).toNat :
          ℕ) : ℝ) ≤ (n : ℝ) * tauStat w + 1 := by
      have hp' := mem_product.mp hp; have hj_le : p.1 ≤ N * n := (mem_Icc.mp hp'.1).2
      rw [natCast_toNat_abs_sub]
      have hsum_j : (∑ ℓ : Fin N, (prefixCount w ℓ p.1 : ℝ)) = (p.1 : ℝ) := by
        exact_mod_cast sum_prefixCount w hj_le
      have hdiff_avg :
          |(prefixCount w p.2 p.1 : ℝ) - (p.1 : ℝ) / (N : ℝ)| ≤ (n : ℝ) * tauStat w := by
        rw [show (prefixCount w p.2 p.1 : ℝ) - (p.1 : ℝ) / (N : ℝ) = (1 / (N : ℝ)) *
            ∑ ℓ : Fin N, ((prefixCount w p.2 p.1 : ℝ) - (prefixCount w ℓ p.1 : ℝ)) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hsum_j, mul_sub]; field_simp [hNpos.ne'],
          abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        refine (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) * tauStat w) fun ℓ _ ↦ ?_)
          (by positivity)).trans ?_
        · rw [tauStat_def, ← mul_assoc, mul_one_div_cancel hnpos.ne', one_mul]
          have hle : (f_sup (p.1, p.2, ℓ) : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.le_sup (f := f_sup)
            (s := Finset.Icc 1 (N * n) ×ˢ (Finset.univ ×ˢ Finset.univ))
            (mem_product.mpr ⟨hp'.1, mem_product.mpr ⟨mem_univ p.2, mem_univ ℓ⟩⟩))
          dsimp [f_sup] at hle; rwa [natCast_toNat_abs_sub] at hle
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul]
      have hstd_approx :
          |(prefixCount (stdWord N n) p.2 p.1 : ℝ) - (p.1 : ℝ) / (N : ℝ)| ≤ 1 := by
        rw [prefixCount_stdWord hN_pos hj_le p.2]
        set q : ℕ := (p.1 + N - 1 - p.2.val) / N; have hk_lt : p.2.val < N := p.2.isLt
        have hq1 : q * N ≤ p.1 + N - 1 - p.2.val := Nat.div_mul_le_self _ N
        have hq2 : p.1 + N - 1 - p.2.val < q * N + N := by
          simpa [Nat.add_one_mul] using Nat.lt_div_mul_add hN_pos
        have hp_le : (p.1 : ℝ) ≤ (q : ℝ) * N + N := by exact_mod_cast (by omega : p.1 ≤ q * N + N)
        have hq_le : (q : ℝ) * N ≤ (p.1 : ℝ) + N := by exact_mod_cast (by omega : q * N ≤ p.1 + N)
        rw [show (q : ℝ) - (p.1 : ℝ) / (N : ℝ) = ((q : ℝ) * N - p.1) / N by field_simp [hNpos.ne'],
          abs_div, abs_of_pos hNpos, div_le_one hNpos, abs_le]
        constructor <;> linarith
      have htri := abs_sub_le (prefixCount w p.2 p.1 : ℝ) ((p.1 : ℝ) / N)
        (prefixCount (stdWord N n) p.2 p.1 : ℝ)
      rw [abs_sub_comm ((p.1 : ℝ) / N)] at htri; linarith
    let g_sup : ℕ × Fin N → ℕ := fun p ↦
      (|(prefixCount w p.2 p.1 : ℤ) - (prefixCount (stdWord N n) p.2 p.1 : ℤ)|).toNat
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup S_grid
      ⟨(1, ⟨0, hN_pos⟩), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, by nlinarith⟩, mem_univ _⟩⟩ g_sup
    have hsup_le : ((S_grid.sup g_sup : ℕ) : ℝ) ≤ (n : ℝ) * tauStat w + 1 := hpeq ▸ hpt p hp
    rw [rhoInftyMulti_def, ← mul_assoc, show (1 / 2 : ℝ) * (2 / (n : ℝ)) = 1 / (n : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans_eq (by
      rw [mul_add, ← mul_assoc, one_div_mul_cancel hnpos.ne', one_mul, mul_one])

/-! ### Multinomial reflection bound, tail convergence, and erratum (`644-668`) -/

/-- Shifted-pair multinomial weight `\binom{N n}{n - M, n + M, n, \ldots, n}`. -/
def shiftedMultinomial (N n M : ℕ) : ℕ :=
  Nat.multinomial Finset.univ
    (fun k : Fin N ↦ if k.val = 0 then n - M else if k.val = 1 then n + M else n)

theorem shiftedMultinomial_def (N n M : ℕ) :
    shiftedMultinomial N n M = Nat.multinomial Finset.univ
      (fun k : Fin N ↦ if k.val = 0 then n - M else if k.val = 1 then n + M else n) := by rfl

private lemma shiftedMultinomial_zero (N n : ℕ) :
    shiftedMultinomial N n 0 = Fintype.card (BalancedWord N n) := by
  rw [shiftedMultinomial_def, card_balancedWord]
  exact Nat.multinomial_congr fun k _ ↦ by split_ifs <;> simp

private lemma card_fin_erase_two {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = N - 2 := by
  rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]; omega

private lemma sum_fin_erase_two {N : ℕ} {i j : Fin N} (hij : i ≠ j) (f : Fin N → ℕ) :
    ∑ k : Fin N, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), add_assoc]; congr 1
  exact (Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)).symm

private lemma prod_fin_erase_two {N : ℕ} {i j : Fin N} (hij : i ≠ j) (f : Fin N → ℕ) :
    ∏ k : Fin N, f k = f i * f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), mul_assoc]; congr 1
  exact (Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)).symm

private def reflectPair {N n : ℕ} (w : BalancedWord N n) (j₀ : ℕ) (k ℓ : Fin N)
    (i : Fin (N * n)) : Fin N :=
  if i.val < j₀ then w.letter i else Equiv.swap k ℓ (w.letter i)

private def rawPrefixCount {N n : ℕ} (f : Fin (N * n) → Fin N) (a : Fin N) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ f i = a).card

private lemma rawPrefixCount_reflectPair {N n : ℕ} (w : BalancedWord N n) {j₀ j : ℕ}
    (hj : j ≤ j₀) (k ℓ a : Fin N) :
    rawPrefixCount (reflectPair w j₀ k ℓ) a j = prefixCount w a j := by
  rw [rawPrefixCount, prefixCount_def]; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]; dsimp [reflectPair]
  by_cases h : i.val < j <;> simp [h, fun h' ↦ lt_of_lt_of_le h' hj]

private lemma card_reflectPair_endpoint {N n : ℕ} (w : BalancedWord N n) (j₀ : ℕ) {x y : Fin N} :
    (Finset.univ.filter fun i : Fin (N * n) ↦
      (if i.val < j₀ then w.letter i else Equiv.swap x y (w.letter i)) = x).card =
      prefixCount w x j₀ + (n - prefixCount w y j₀) := by
  have hdisj (P Q : Fin (N * n) → Prop) [DecidablePred P] [DecidablePred Q] :
      Disjoint (Finset.univ.filter fun i ↦ i.val < j₀ ∧ P i)
        (Finset.univ.filter fun i ↦ ¬ i.val < j₀ ∧ Q i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hsplit := congrArg Finset.card (show
      (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j₀ ∧ w.letter i = y) ∪
        (Finset.univ.filter fun i : Fin (N * n) ↦ ¬ i.val < j₀ ∧ w.letter i = y) =
        Finset.univ.filter fun i : Fin (N * n) ↦ w.letter i = y by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h : i.val < j₀ <;> simp [h])
  rw [Finset.card_union_of_disjoint (hdisj _ _), ← prefixCount_def, w.card_letter y] at hsplit
  have hpart : (Finset.univ.filter fun i : Fin (N * n) ↦
      (if i.val < j₀ then w.letter i else Equiv.swap x y (w.letter i)) = x) =
      (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j₀ ∧ w.letter i = x) ∪
        (Finset.univ.filter fun i : Fin (N * n) ↦ ¬ i.val < j₀ ∧ w.letter i = y) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases h : i.val < j₀
    · simp [h]
    · simp only [h, ↓reduceIte, false_and, false_or, not_false_eq_true, true_and]
      rw [← (Equiv.swap x y).apply_eq_iff_eq (x := w.letter i) (y := y), Equiv.swap_apply_right]
  rw [hpart, Finset.card_union_of_disjoint (hdisj _ _), ← prefixCount_def]; omega

private lemma card_reflectPair_eq {N n : ℕ} (w : BalancedWord N n) (j₀ : ℕ) {k ℓ : Fin N}
    (hne : k ≠ ℓ) (a : Fin N) :
    (Finset.univ.filter fun i : Fin (N * n) ↦ reflectPair w j₀ k ℓ i = a).card =
      if a = k then prefixCount w k j₀ + (n - prefixCount w ℓ j₀)
      else if a = ℓ then prefixCount w ℓ j₀ + (n - prefixCount w k j₀) else n := by
  by_cases hak : a = k
  · subst hak; simp only [↓reduceIte]; exact card_reflectPair_endpoint w j₀
  · by_cases haℓ : a = ℓ
    · subst haℓ; simp only [hak, ↓reduceIte]
      simpa only [reflectPair, Equiv.swap_comm k a] using
        card_reflectPair_endpoint w j₀ (x := a) (y := k)
    · have hflt : (Finset.univ.filter fun i : Fin (N * n) ↦ reflectPair w j₀ k ℓ i = a) =
          Finset.univ.filter fun i : Fin (N * n) ↦ w.letter i = a := by
        ext i; simp only [mem_filter, mem_univ, true_and]; dsimp [reflectPair]
        by_cases h : i.val < j₀ <;> simp only [h, ↓reduceIte]
        rw [← (Equiv.swap k ℓ).apply_eq_iff_eq (x := w.letter i) (y := a),
          Equiv.swap_apply_of_ne_of_ne hak haℓ]
      rw [hflt, w.card_letter a]; simp [hak, haℓ]

private lemma card_pairCounts_eq_shiftedMultinomial {N n M : ℕ} (hN : 2 ≤ N) (hMn : M ≤ n)
    {k ℓ : Fin N} (hne : k ≠ ℓ) :
    Fintype.card {f : Fin (N * n) → Fin N // ∀ a : Fin N,
        (Finset.univ.filter fun i : Fin (N * n) ↦ f i = a).card =
          if a = k then n + M else if a = ℓ then n - M else n} = shiftedMultinomial N n M := by
  let c : Fin N → ℕ := fun a ↦ if a = k then n + M else if a = ℓ then n - M else n
  have hcon_c : ∀ a ∈ (Finset.univ.erase k).erase ℓ, c a = n := fun a ha ↦ by
    rw [mem_erase, mem_erase] at ha; simp [c, ha.1, ha.2.1]
  have hsum_c : ∑ a : Fin N, c a = N * n := by
    rw [sum_fin_erase_two hne c, Finset.sum_congr rfl hcon_c, Finset.sum_const,
      card_fin_erase_two hN hne, smul_eq_mul]; simp only [c, ↓reduceIte, hne.symm]
    rw [show n + M + (n - M) = 2 * n by omega, ← Nat.add_mul, Nat.add_sub_of_le hN]
  rw [card_fixedCountWord N (N * n) c hsum_c, shiftedMultinomial_def]
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  let σ₁ : Equiv.Perm (Fin N) := Equiv.swap i0 ℓ
  let σ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ i1) k * σ₁
  have hσ₁_i1_ne : σ₁ i1 ≠ ℓ := fun h ↦ h01 (by simpa [σ₁] using (congrArg σ₁.symm h).symm)
  have hσ0 : σ i0 = ℓ := by
    change Equiv.swap (σ₁ i1) k (σ₁ i0) = ℓ; dsimp [σ₁]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hσ₁_i1_ne.symm hne.symm]
  have hσ1 : σ i1 = k := Equiv.swap_apply_left _ _
  have hcomp : (fun r : Fin N ↦ c (σ r)) =
      (fun r : Fin N ↦ if r.val = 0 then n - M else if r.val = 1 then n + M else n) := by
    funext r; by_cases hr0 : r = i0
    · subst hr0; simp [c, hσ0, hne.symm, i0]
    · by_cases hr1 : r = i1
      · subst hr1; simp [c, hσ1, i1]
      · have h1 : σ r ≠ k := fun h ↦ hr1 (σ.injective (h.trans hσ1.symm))
        have h0 : σ r ≠ ℓ := fun h ↦ hr0 (σ.injective (h.trans hσ0.symm))
        simp [c, h1, h0, show r.val ≠ 0 from fun h ↦ hr0 (Fin.ext h),
          show r.val ≠ 1 from fun h ↦ hr1 (Fin.ext h)]
  rw [← hcomp]; simp only [Nat.multinomial, Equiv.sum_comp σ c, Equiv.prod_comp σ (fun a ↦ (c a)!)]

private lemma lt_j0_contra {N n M : ℕ} {w₁ w₂ : BalancedWord N n} {j₁ j₂ : ℕ} {k ℓ a b : Fin N}
    (hlt : j₁ < j₂) (hmin : ∀ j < j₂, ∀ u v : Fin N,
      ((prefixCount w₂ u j : ℤ) - (prefixCount w₂ v j : ℤ)).natAbs < M)
    (heq : (prefixCount w₁ a j₁ : ℤ) - (prefixCount w₁ b j₁ : ℤ) = M)
    (hφ : reflectPair w₁ j₁ k ℓ = reflectPair w₂ j₂ k ℓ) : False := by
  have hpa := (rawPrefixCount_reflectPair w₁ le_rfl k ℓ a).symm.trans
    ((congrArg (fun f ↦ rawPrefixCount f a j₁) hφ).trans
      (rawPrefixCount_reflectPair w₂ hlt.le k ℓ a))
  have hpb := (rawPrefixCount_reflectPair w₁ le_rfl k ℓ b).symm.trans
    ((congrArg (fun f ↦ rawPrefixCount f b j₁) hφ).trans
      (rawPrefixCount_reflectPair w₂ hlt.le k ℓ b))
  have := hmin j₁ hlt a b; omega

/-- **Proposition part (a) (`Revision3-arXiv.tex:649`)**: for `2 ≤ N` and `M ≤ n`, the number of
words `w : BalancedWord N n` with `rhoInftyMulti w (stdWord N n) ≥ (2 * M + 2) / n` is at most
`2 * N ^ 2 * shiftedMultinomial N n M`. -/
theorem card_rhoInftyMulti_stdWord_ge_le {N n M : ℕ} (hN : 2 ≤ N) (hMn : M ≤ n) :
    #{w : BalancedWord N n | (2 * (M : ℝ) + 2) / (n : ℝ) ≤ rhoInftyMulti w (stdWord N n)} ≤
      2 * N ^ 2 * shiftedMultinomial N n M := by
  rcases eq_or_ne M 0 with rfl | hM0
  · calc #{w : BalancedWord N n | (2 * ((0 : ℕ) : ℝ) + 2) / (n : ℝ) ≤
          rhoInftyMulti w (stdWord N n)} ≤ Fintype.card (BalancedWord N n) := Finset.card_le_univ _
      _ = shiftedMultinomial N n 0 := (shiftedMultinomial_zero N n).symm
      _ ≤ 2 * N ^ 2 * shiftedMultinomial N n 0 := Nat.le_mul_of_pos_left _ (by positivity)
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0; have hn_pos : 0 < n := lt_of_lt_of_le hM1 hMn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos; have hN_pos : 0 < N := by omega
    classical
    let S := Finset.univ.filter fun w : BalancedWord N n ↦
      (2 * (M : ℝ) + 2) / (n : ℝ) ≤ rhoInftyMulti w (stdWord N n)
    let P (w : BalancedWord N n) (j : ℕ) : Prop :=
      j ≤ N * n ∧ ∃ k ℓ : Fin N, M ≤ ((prefixCount w k j : ℤ) - (prefixCount w ℓ j : ℤ)).natAbs
    have hex_P : ∀ w ∈ S, ∃ j, P w j := fun w hw ↦ by
      have htau_ge : (M : ℝ) / (n : ℝ) ≤ tauStat w := by
        linarith [half_rhoInftyMulti_stdWord_le_tauStat_add_inv w, (mem_filter.mp hw).2,
          show (1 / 2 : ℝ) * ((2 * (M : ℝ) + 2) / (n : ℝ)) = (M : ℝ) / n + 1 / n by ring]
      rw [tauStat_def] at htau_ge
      have hmul := mul_le_mul_of_nonneg_left htau_ge hnpos.le
      rw [mul_div_cancel₀ _ hnpos.ne', ← mul_assoc, mul_one_div_cancel hnpos.ne', one_mul] at hmul
      let f_sup : ℕ × (Fin N × Fin N) → ℕ := fun p ↦
        (|(prefixCount w p.2.1 p.1 : ℤ) - (prefixCount w p.2.2 p.1 : ℤ)|).toNat
      obtain ⟨⟨j, k, ℓ⟩, hmem, hsup⟩ := Finset.exists_mem_eq_sup
        (Finset.Icc 1 (N * n) ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))))
        ⟨(1, ⟨0, hN_pos⟩, ⟨0, hN_pos⟩), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, by nlinarith⟩,
          mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩ f_sup
      have hle : M ≤ f_sup (j, k, ℓ) := hsup ▸ Nat.cast_le.mp hmul; dsimp [f_sup] at hle
      exact ⟨j, (mem_Icc.mp (mem_product.mp hmem).1).2, k, ℓ, Int.ofNat_le.mp (by
        rw [← Int.abs_eq_natAbs, ← Int.toNat_of_nonneg (abs_nonneg _)]; exact Int.ofNat_le.mpr hle)⟩
    let j₀ (w : BalancedWord N n) : ℕ := if h : ∃ j, P w j then Nat.find h else 0
    have hj₀_props : ∀ w ∈ S, j₀ w ≤ N * n ∧ 0 < j₀ w ∧
        (∀ j < j₀ w, ∀ a b : Fin N,
          ((prefixCount w a j : ℤ) - (prefixCount w b j : ℤ)).natAbs < M) ∧
        (∃ k ℓ : Fin N, k ≠ ℓ ∧
          (prefixCount w k (j₀ w) : ℤ) - (prefixCount w ℓ (j₀ w) : ℤ) = M) := fun w hw ↦ by
      have hex := hex_P w hw; have hdef : j₀ w = Nat.find hex := by simp [j₀, hex]
      have hspec : P w (j₀ w) := hdef ▸ Nat.find_spec hex
      have hmin : ∀ j < j₀ w, ∀ a b : Fin N,
          ((prefixCount w a j : ℤ) - (prefixCount w b j : ℤ)).natAbs < M := fun j hj a b ↦
        by_contra fun hge ↦
          Nat.find_min hex (hdef ▸ hj) ⟨le_trans hj.le hspec.1, a, b, not_lt.mp hge⟩
      have hj₀_pos : 0 < j₀ w := by_contra fun h0 ↦ by
        have hz : j₀ w = 0 := by omega
        rcases hspec.2 with ⟨k, ℓ, hM⟩; rw [hz, prefixCount_zero, prefixCount_zero] at hM; omega
      rcases hspec.2 with ⟨k, ℓ, hM⟩
      have hne : k ≠ ℓ := by rintro rfl; simp at hM; omega
      have hprev := hmin (j₀ w - 1) (by omega) k ℓ; have hj_lt : j₀ w - 1 < N * n := by omega
      have hk_s := prefixCount_succ w k hj_lt; have hℓ_s := prefixCount_succ w ℓ hj_lt
      rw [show j₀ w - 1 + 1 = j₀ w by omega] at hk_s hℓ_s
      have heq_M : ((prefixCount w k (j₀ w) : ℤ) - (prefixCount w ℓ (j₀ w) : ℤ)).natAbs = M := by
        by_cases hk_hit : w.letter ⟨j₀ w - 1, hj_lt⟩ = k <;>
          by_cases hℓ_hit : w.letter ⟨j₀ w - 1, hj_lt⟩ = ℓ <;>
          simp only [hk_hit, hℓ_hit, hne, hne.symm, ↓reduceIte] at hk_s hℓ_s <;> omega
      refine ⟨hspec.1, hj₀_pos, hmin, ?_⟩
      rcases Int.natAbs_eq ((prefixCount w k (j₀ w) : ℤ) - (prefixCount w ℓ (j₀ w) : ℤ)) with
        h | h <;> [exact ⟨k, ℓ, hne, by omega⟩; exact ⟨ℓ, k, hne.symm, by omega⟩]
    let S_pair (p : Fin N × Fin N) := S.filter fun w ↦
      p.1 ≠ p.2 ∧ (prefixCount w p.1 (j₀ w) : ℤ) - (prefixCount w p.2 (j₀ w) : ℤ) = M
    have hcov : S ⊆ Finset.univ.biUnion S_pair := fun w hw ↦ by
      obtain ⟨_, _, _, k, ℓ, hne, heq⟩ := hj₀_props w hw
      exact mem_biUnion.mpr ⟨(k, ℓ), mem_univ _, mem_filter.mpr ⟨hw, hne, heq⟩⟩
    have hpair_le : ∀ p : Fin N × Fin N, (S_pair p).card ≤ shiftedMultinomial N n M := by
      rintro ⟨k, ℓ⟩; by_cases hne : k = ℓ
      · dsimp [S_pair]; rw [Finset.filter_eq_empty_iff.mpr fun w _ h ↦ h.1 hne, card_empty]; omega
      · let psi : S_pair (k, ℓ) → {f : Fin (N * n) → Fin N // ∀ a : Fin N,
            (Finset.univ.filter fun i ↦ f i = a).card =
              if a = k then n + M else if a = ℓ then n - M else n} := fun w ↦
          ⟨reflectPair w.1 (j₀ w.1) k ℓ, fun a ↦ by
            rw [card_reflectPair_eq w.1 (j₀ w.1) hne a]
            have heq := (mem_filter.mp w.2).2.2; dsimp at heq
            have := prefixCount_le w.1 k (j₀ w.1); have := prefixCount_le w.1 ℓ (j₀ w.1)
            split_ifs <;> omega⟩
        have hinj : Function.Injective psi := fun w₁ w₂ hpsi ↦ by
          have hpsi' : reflectPair w₁.1 (j₀ w₁.1) k ℓ = reflectPair w₂.1 (j₀ w₂.1) k ℓ :=
            congrArg Subtype.val hpsi
          obtain ⟨_, _, hmin₁, _, _, _, heq₁⟩ := hj₀_props w₁.1 (mem_filter.mp w₁.2).1
          obtain ⟨_, _, hmin₂, _, _, _, heq₂⟩ := hj₀_props w₂.1 (mem_filter.mp w₂.2).1
          have hj_eq : j₀ w₁.1 = j₀ w₂.1 := (lt_trichotomy (j₀ w₁.1) (j₀ w₂.1)).elim
            (fun hlt ↦ False.elim (lt_j0_contra hlt hmin₂ heq₁ hpsi'))
            (·.elim id fun hgt ↦ False.elim (lt_j0_contra hgt hmin₁ heq₂ hpsi'.symm))
          refine Subtype.ext (BalancedWord.ext (funext fun i ↦ ?_))
          have hi := congrFun hpsi' i; rw [hj_eq] at hi
          by_cases hlt : i.val < j₀ w₂.1 <;> simp only [reflectPair, hlt, ↓reduceIte] at hi
          · exact hi
          · exact (Equiv.swap k ℓ).injective hi
        rw [← Fintype.card_coe (S_pair (k, ℓ))]
        exact (Fintype.card_le_of_injective psi hinj).trans
          (card_pairCounts_eq_shiftedMultinomial hN hMn hne).le
    calc S.card ≤ (Finset.univ.biUnion S_pair).card := Finset.card_le_card hcov
      _ ≤ ∑ p : Fin N × Fin N, (S_pair p).card := Finset.card_biUnion_le
      _ ≤ 2 * N ^ 2 * shiftedMultinomial N n M :=
          (Finset.sum_le_sum fun p _ ↦ hpair_le p).trans (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, ← sq]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num))

/-- Multinomial ratio identity (`Revision3-arXiv.tex:665`): for `2 ≤ N` and `M ≤ n`,
`shiftedMultinomial N n M / Fintype.card (BalancedWord N n) =
  (2 * n).choose (n - M) / (2 * n).choose n`. -/
theorem shiftedMultinomial_div_card_balancedWord {N n M : ℕ} (hN : 2 ≤ N) (hMn : M ≤ n) :
    (shiftedMultinomial N n M : ℝ) / (Fintype.card (BalancedWord N n) : ℝ) =
      ((2 * n).choose (n - M) : ℝ) / ((2 * n).choose n : ℝ) := by
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  let rest : Finset (Fin N) := (Finset.univ.erase i0).erase i1
  let f : Fin N → ℕ := fun k ↦ if k.val = 0 then n - M else if k.val = 1 then n + M else n
  have hcon_f : ∀ k ∈ rest, f k = n := fun k hk ↦ by
    rw [mem_erase, mem_erase] at hk
    have h0 : k.val ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
    have h1 : k.val ≠ 1 := fun h ↦ hk.1 (Fin.ext h)
    simp [f, h0, h1]
  have hsum_f : ∑ k : Fin N, f k = N * n := by
    rw [sum_fin_erase_two h01 f, Finset.sum_congr rfl hcon_f, Finset.sum_const,
      card_fin_erase_two hN h01, smul_eq_mul]
    simp only [f, i0, i1, ↓reduceIte, Nat.one_ne_zero]
    rw [show n - M + (n + M) = 2 * n by omega, ← Nat.add_mul, Nat.add_sub_of_le hN]
  have hprod_f : ∏ k : Fin N, (f k)! = (n - M)! * (n + M)! * ∏ _k ∈ rest, n ! := by
    rw [prod_fin_erase_two h01 (fun k ↦ (f k)!),
      Finset.prod_congr rfl fun k hk ↦ congrArg Nat.factorial (hcon_f k hk)]; simp [f, i0, i1]
  have hmult_f :
      (n - M)! * (n + M)! * (∏ _k ∈ rest, n !) * shiftedMultinomial N n M = (N * n)! := by
    have h := Nat.multinomial_spec Finset.univ f
    rwa [hsum_f, hprod_f, ← shiftedMultinomial_def] at h
  have hmult_g :
      n ! * n ! * (∏ _k ∈ rest, n !) * Fintype.card (BalancedWord N n) = (N * n)! := by
    have h := Nat.multinomial_spec Finset.univ (fun _ : Fin N ↦ n)
    rwa [show ∑ _k : Fin N, n = N * n by simp, prod_fin_erase_two h01 (fun _ ↦ n !),
      ← card_balancedWord] at h
  have hch_M : (2 * n).choose (n - M) * (n - M)! * (n + M)! = (2 * n)! := by
    simpa [show 2 * n - (n - M) = n + M by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n - M ≤ 2 * n by omega)
  have hch_n : (2 * n).choose n * n ! * n ! = (2 * n)! := by
    simpa [show 2 * n - n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hnat_eq : shiftedMultinomial N n M * (2 * n).choose n =
      (2 * n).choose (n - M) * Fintype.card (BalancedWord N n) := by
    apply Nat.mul_right_cancel (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)))
    rw [show shiftedMultinomial N n M * (2 * n).choose n *
        ((n - M)! * (n + M)! * (n ! * n ! * ∏ _k ∈ rest, n !)) =
        ((n - M)! * (n + M)! * (∏ _k ∈ rest, n !) * shiftedMultinomial N n M) *
          ((2 * n).choose n * n ! * n !) by ring, hmult_f, hch_n, ← hmult_g, ← hch_M]; ring
  have hcard_pos : (0 : ℝ) < Fintype.card (BalancedWord N n) :=
    card_balancedWord N n ▸ Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hcb_pos : (0 : ℝ) < (2 * n).choose n :=
    Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n)
  rw [div_eq_div_iff hcard_pos.ne' hcb_pos.ne']; exact_mod_cast hnat_eq

private lemma rhoInftyMulti_le_two {N n : ℕ} (w v : BalancedWord N n) : rhoInftyMulti w v ≤ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [rhoInftyMulti_def]
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); rw [rhoInftyMulti_def]
    have hsup : (Finset.Icc 1 (N * n) ×ˢ (Finset.univ : Finset (Fin N))).sup (fun p ↦
        (|(prefixCount w p.2 p.1 : ℤ) - (prefixCount v p.2 p.1 : ℤ)|).toNat) ≤ n :=
      Finset.sup_le fun p _ ↦ Int.ofNat_le.mp <| by
        have hw := prefixCount_le w p.2 p.1; have hv := prefixCount_le v p.2 p.1
        rw [Int.toNat_of_nonneg (abs_nonneg _), abs_le]; constructor <;> omega
    calc (2 / (n : ℝ)) * _ ≤ (2 / (n : ℝ)) * (n : ℝ) := by gcongr
      _ = 2 := by field_simp [hnpos.ne']

private lemma proportion_rhoInftyMulti_le_exp_of_le {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx8 : 8 ≤ x) (hx_le : Real.sqrt n * x / 2 ≤ n) :
    (#{w : BalancedWord N n | x / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} : ℝ) /
        (Fintype.card (BalancedWord N n) : ℝ) ≤ 2 * (N : ℝ) ^ 2 * Real.exp (-(x ^ 2) / 32) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  let M : ℕ := ⌊Real.sqrt n * x / 2⌋₊ - 1
  have hfl_ge4 : 4 ≤ ⌊Real.sqrt n * x / 2⌋₊ := Nat.le_floor (by nlinarith)
  have hMn : M ≤ n := le_trans (Nat.sub_le _ 1) (Nat.floor_le_of_le hx_le)
  have hM_cast : (M : ℝ) = (⌊Real.sqrt n * x / 2⌋₊ : ℝ) - 1 := by
    dsimp [M]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hM_add_le : (2 * (M : ℝ) + 2) / (n : ℝ) ≤ x / Real.sqrt n := by
    have := Nat.floor_le (by positivity : 0 ≤ Real.sqrt n * x / 2)
    rw [div_le_div_iff₀ hnpos hsqrt_pos]; nlinarith [Real.mul_self_sqrt hnpos.le]
  have hquad : x ^ 2 / 32 ≤ (M : ℝ) ^ 2 / ((n : ℝ) + 1 / 2) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hM_ge : Real.sqrt n * x / 4 ≤ (M : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt n * x / 2); nlinarith
    have hM2 : (n : ℝ) * x ^ 2 / 16 ≤ (M : ℝ) ^ 2 := by
      rw [show (n : ℝ) * x ^ 2 / 16 = (Real.sqrt n * x / 4) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt hnpos.le]; ring]; gcongr
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hsub : #{w : BalancedWord N n | x / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} ≤
      #{w : BalancedWord N n | (2 * (M : ℝ) + 2) / (n : ℝ) ≤ rhoInftyMulti w (stdWord N n)} :=
    Finset.card_le_card fun w hw ↦ by rw [mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hM_add_le hw.2⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (BalancedWord N n) := by
    rw [card_balancedWord]; exact Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  calc (#{w : BalancedWord N n | x / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} : ℝ) /
        (Fintype.card (BalancedWord N n) : ℝ)
      ≤ ((2 * N ^ 2 * shiftedMultinomial N n M : ℕ) : ℝ) /
          (Fintype.card (BalancedWord N n) : ℝ) := by
        gcongr; exact_mod_cast le_trans hsub (card_rhoInftyMulti_stdWord_ge_le hN hMn)
    _ = 2 * (N : ℝ) ^ 2 * (((2 * n).choose (n - M) : ℝ) / ((2 * n).choose n : ℝ)) := by
        rw [← shiftedMultinomial_div_card_balancedWord hN hMn]; push_cast; ring
    _ ≤ 2 * (N : ℝ) ^ 2 * Real.exp (-((M : ℝ) ^ 2) / ((n : ℝ) + 1 / 2)) := by
        gcongr; exact choose_two_mul_sub_div_centralBinom_le_exp hMn
    _ ≤ 2 * (N : ℝ) ^ 2 * Real.exp (-(x ^ 2) / 32) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by rw [neg_div, neg_div, neg_le_neg_iff]; exact hquad)) (by positivity)

private lemma rhoInftyMulti_stdWord_eq_zero_of_lt_two {N n : ℕ} (hN : N < 2)
    (w : BalancedWord N n) : rhoInftyMulti w (stdWord N n) = 0 := by
  rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
  · rw [rhoInftyMulti_def]; simp
  · have heq : w = stdWord 1 n := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (w.letter i) ((stdWord 1 n).letter i))
    rw [heq, rhoInftyMulti_self]

private lemma filter_rhoInftyMulti_eq_empty_of_lt_two {N n : ℕ} (hN : N < 2) (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    #{w : BalancedWord N n | x / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} = 0 := by
  have hpos : 0 < x / Real.sqrt n := div_pos hx (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ ↦ by
    rw [rhoInftyMulti_stdWord_eq_zero_of_lt_two hN]; linarith)

private lemma tendsto_two_mul_sq_exp_neg_div (N : ℕ) {p : ℕ → ℝ}
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ 2 * (N : ℝ) ^ 2 * Real.exp (-(p n ^ 2) / 32))
      Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun n : ℕ ↦ -(p n ^ 2) / 32) Filter.atTop Filter.atBot :=
    tendsto_atTop_atBot.mpr fun b ↦ (tendsto_atTop_atTop.mp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_top) (-32 * b)).imp
      fun _ hm x hx ↦ by have h := hm x hx; dsimp at h; linarith
  simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (2 * (N : ℝ) ^ 2)

/-- Unconditional version of Proposition part (b) (`Revision3-arXiv.tex:650-652`): for ALL `N : ℕ`
and any sequence `p : ℕ → ℝ` with `p n → ∞` (without requiring `p =o(n^{1/6})`), the proportion of
words `w : BalancedWord N n` with `rhoInftyMulti w (stdWord N n) ≥ p n / √n` tends to `0`. -/
theorem tendsto_proportion_rhoInftyMulti_stdWord_ge_zero_of_tendsto (N : ℕ) {p : ℕ → ℝ}
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (#{w : BalancedWord N n | p n / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} :
        ℝ) / (Fintype.card (BalancedWord N n) : ℝ)) Filter.atTop (𝓝 0) := by
  by_cases hN : N < 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hp_top.eventually_ge_atTop 1] with n hn hp1
    simp [filter_rhoInftyMulti_eq_empty_of_lt_two hN hn (by linarith)]
  · have hN2 : 2 ≤ N := not_lt.mp hN
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_two_mul_sq_exp_neg_div N hp_top)
    filter_upwards [Filter.eventually_ge_atTop 1, hp_top.eventually_ge_atTop 8] with n hn hp8
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases hle2 : p n / Real.sqrt n ≤ 2
    · exact proportion_rhoInftyMulti_le_exp_of_le hN2 hn (by linarith) hp8
        (by have := (div_le_iff₀ (Real.sqrt_pos.mpr hnpos)).mp hle2
            nlinarith [Real.mul_self_sqrt hnpos.le])
    · have hemp : #{w : BalancedWord N n | p n / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ ↦ by
          have := rhoInftyMulti_le_two w (stdWord N n); linarith)
      simp only [hemp, Nat.cast_zero, zero_div]; positivity

/-- **Proposition part (b) (`Revision3-arXiv.tex:650-652`)**: for all `N : ℕ`, if `p` is positive
with `p n → ∞` and `p n = o(n ^ (1 / 6))`, then the proportion of words `w : BalancedWord N n` with
`rhoInftyMulti w (stdWord N n) ≥ p n / √n` tends to `0`. -/
theorem tendsto_proportion_rhoInftyMulti_stdWord_ge_zero (N : ℕ) {p : ℕ → ℝ}
    (hp_pos : ∀ n, 0 < p n) (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hp_littleO : p =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (#{w : BalancedWord N n | p n / Real.sqrt n ≤ rhoInftyMulti w (stdWord N n)} :
        ℝ) / (Fintype.card (BalancedWord N n) : ℝ)) Filter.atTop (𝓝 0) := by
  by_cases hN : N < 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [filter_rhoInftyMulti_eq_empty_of_lt_two hN hn (hp_pos n)]
  · have hN2 : 2 ≤ N := not_lt.mp hN
    have hp_lt1 : ∀ᶠ n in Filter.atTop, p n / (n : ℝ) ^ ((1 : ℝ) / 6) < 1 :=
      hp_littleO.tendsto_div_nhds_zero.eventually (gt_mem_nhds zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_two_mul_sq_exp_neg_div N hp_top)
    filter_upwards [Filter.eventually_ge_atTop 1, hp_top.eventually_ge_atTop 8, hp_lt1] with
        n hn hp8 hlt1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp_lt : p n < (n : ℝ) ^ ((1 : ℝ) / 6) :=
      (div_lt_one (Real.rpow_pos_of_pos hnpos _)).mp hlt1
    have hrpow : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ n := by
      rw [← Real.rpow_add hnpos]
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
        (by norm_num : (1 : ℝ) / 2 + 1 / 6 ≤ 1)
    have hx_le : Real.sqrt n * p n / 2 ≤ n := by
      rw [Real.sqrt_eq_rpow]
      have hpos12 : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _; nlinarith
    exact proportion_rhoInftyMulti_le_exp_of_le hN2 hn (hp_pos n).le hp8 hx_le

private lemma two_pow_le_choose_two_mul : ∀ n : ℕ, 2 ^ n ≤ (2 * n).choose n
  | 0 => by simp
  | m + 1 => by
    have hcb := Nat.succ_mul_centralBinom_succ m
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_left 2 (two_pow_le_choose_two_mul m))
      (Nat.le_of_mul_le_mul_left (by rw [hcb]; nlinarith) (Nat.succ_pos m))

private lemma card_balancedWord_two (n : ℕ) :
    Fintype.card (BalancedWord 2 n) = (2 * n).choose n := by
  rw [card_balancedWord, show (fun _ : Fin 2 ↦ n) = ![n, n] from by ext i; fin_cases i <;> rfl,
    Nat.multinomial_univ_two, ← two_mul, Nat.choose_eq_factorial_div_factorial (by omega),
    show 2 * n - n = n by omega]

/-- **Erratum counterexample for `Revision3-arXiv.tex:650-652`**: omitting `p(n) → ∞` in
Proposition part (b) fails for `N = 2` and `p n = 1 / √n` (with `p 0 = 1`), since `0 < p n` and
`p =o(n ^ (1 / 6))`, yet the proportion of words with `rhoInftyMulti w (stdWord 2 n) ≥ p n / √n`
converges to `1` rather than `0`. -/
theorem erratum_prop_multi_tail_without_tendsto_atTop :
    let p : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 1 / Real.sqrt n
    (∀ n, 0 < p n) ∧ (p =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (#{w : BalancedWord 2 n | p n / Real.sqrt n ≤
          rhoInftyMulti w (stdWord 2 n)} : ℝ) / (Fintype.card (BalancedWord 2 n) : ℝ))
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ (#{w : BalancedWord 2 n | p n / Real.sqrt n ≤
          rhoInftyMulti w (stdWord 2 n)} : ℝ) / (Fintype.card (BalancedWord 2 n) : ℝ))
        Filter.atTop (nhds 0) := by
  intro p
  have hp_pos : ∀ n, 0 < p n := fun n ↦ by
    dsimp [p]; split_ifs with hn
    · exact one_pos
    · exact div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hp_littleO : p =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hnz : n ≠ 0 := by omega
      simp only [p, hnz, ↓reduceIte, one_div, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hnpos.le, ← Real.rpow_sub hnpos]; norm_num
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have ht_one : Filter.Tendsto
      (fun n : ℕ ↦ (#{w : BalancedWord 2 n | p n / Real.sqrt n ≤
        rhoInftyMulti w (stdWord 2 n)} : ℝ) / (Fintype.card (BalancedWord 2 n) : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv_card : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Fintype.card (BalancedWord 2 n) : ℝ))
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
        rw [one_div]; refine inv_anti₀ (by positivity) ?_; rw [card_balancedWord_two]
        simpa using (Nat.cast_le (α := ℝ)).mpr (two_pow_le_choose_two_mul n))
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    refine (by simpa using tendsto_const_nhds.sub hinv_card : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (1 : ℝ) / (Fintype.card (BalancedWord 2 n) : ℝ))
      Filter.atTop (nhds 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfilt : (Finset.univ.filter fun w : BalancedWord 2 n ↦
        p n / Real.sqrt n ≤ rhoInftyMulti w (stdWord 2 n)) = Finset.univ.erase (stdWord 2 n) := by
      have hval : p n / Real.sqrt n = 1 / (n : ℝ) := by
        simp only [p, show n ≠ 0 by omega, ↓reduceIte, div_div, Real.mul_self_sqrt hnpos.le]
      ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true, hval]
      refine ⟨fun hle heq ↦ ?_, fun hne ↦ le_trans (by gcongr; norm_num)
        (rhoInftyMulti_ge_two_div_of_ne hn hne)⟩
      subst heq; rw [rhoInftyMulti_self] at hle; linarith [div_pos one_pos hnpos]
    have hcard_ge : 1 ≤ Fintype.card (BalancedWord 2 n) :=
      card_balancedWord_two n ▸ le_trans Nat.one_le_two_pow (two_pow_le_choose_two_mul n)
    have hcard_pos : (Fintype.card (BalancedWord 2 n) : ℝ) ≠ 0 := by exact_mod_cast (by omega)
    rw [hfilt, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Nat.cast_sub hcard_ge,
      Nat.cast_one]; field_simp [hcard_pos]
  exact ⟨hp_pos, hp_littleO, ht_one, fun h0 ↦ absurd (tendsto_nhds_unique ht_one h0) one_ne_zero⟩

/-! ### Multi-generator Lipschitz estimate and almost-sure convergence (`671-677`) -/

section AlmostSure

private lemma norm_wordExpProdMulti_sub_le_of_swapSteps {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {N n k : ℕ} (A : Fin N → 𝔸)
    {w v : BalancedWord N n} (h : SwapSteps k w v) :
    let S : ℝ := ∑ k : Fin N, ‖A k‖
    ‖wordExpProdMulti A w - wordExpProdMulti A v‖ ≤
      (k : ℝ) * ((2 * S ^ 2 * Real.exp S) / (n : ℝ) ^ 2) := by
  intro S; induction h with
  | zero => simp
  | @succ m a b c hab _ ih =>
    rw [adjSwap_iff] at hab; rcases hab with ⟨i, hi, rfl⟩
    refine (norm_sub_le_norm_sub_add_norm_sub _ (wordExpProdMulti A (swapAt a i hi)) _).trans
      ((add_le_add (norm_wordExpProdMulti_swapAt_le A a i hi) ih).trans_eq ?_)
    push_cast; ring

/-- Lipschitz continuity of `wordExpProdMulti A` with respect to `rhoInftyMulti` (with constant
`N ^ 2 * (∑ k, ‖A k‖) ^ 2 * exp (∑ k, ‖A k‖)` independent of `n`). -/
theorem norm_wordExpProdMulti_sub_le_rhoInftyMulti {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {N n : ℕ} (A : Fin N → 𝔸) (w v : BalancedWord N n) :
    let S : ℝ := ∑ k : Fin N, ‖A k‖
    ‖wordExpProdMulti A w - wordExpProdMulti A v‖ ≤
      (N : ℝ) ^ 2 * S ^ 2 * Real.exp S * rhoInftyMulti w v := by
  intro S; by_cases hn : n = 0
  · subst hn; have heq : w = v := by ext i; exact absurd i.isLt (by simp)
    subst heq; simp only [sub_self, norm_zero, rhoInftyMulti_self, mul_zero, le_rfl]
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine (norm_wordExpProdMulti_sub_le_of_swapSteps A
      (swapSteps_swapDist_of_exists (exists_swapSteps w v))).trans ?_
    refine (mul_le_mul_of_nonneg_right (swapDist_le_half_sq_mul_rhoInftyMulti w v)
      (by positivity)).trans_eq ?_
    dsimp [S]; field_simp [hnpos.ne']

/-- Quantitative triangle estimate around `NormedSpace.exp (∑ k, A k)` for `0 < n`. -/
theorem norm_wordExpProdMulti_sub_exp_sum_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {N n : ℕ} (hn : 0 < n) (A : Fin N → 𝔸)
    (w : BalancedWord N n) :
    let S : ℝ := ∑ k : Fin N, ‖A k‖
    ‖wordExpProdMulti A w - NormedSpace.exp (∑ k : Fin N, A k)‖ ≤
      (N : ℝ) ^ 2 * S ^ 2 * Real.exp S * rhoInftyMulti w (stdWord N n) +
        (S ^ 2 * Real.exp S) / (n : ℝ) := by
  intro S
  exact (norm_sub_le_norm_sub_add_norm_sub _ (wordExpProdMulti A (stdWord N n)) _).trans
    (add_le_add (norm_wordExpProdMulti_sub_le_rhoInftyMulti A w (stdWord N n))
      (norm_lieTrotterMulti_sub_exp_sum_le hn A))

/-- **Corollary (`Revision3-arXiv.tex:671-677`)**: in any complete real normed algebra, a.s. with
respect to `productWordMeasure N`, `wordExpProdMulti A (w n) → exp (∑ k, A k)` as `n → ∞`. -/
theorem ae_tendsto_wordExpProdMulti {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {N : ℕ} (A : Fin N → 𝔸) :
    ∀ᵐ w ∂productWordMeasure N,
      Filter.Tendsto (fun n : ℕ ↦ wordExpProdMulti A (w n)) Filter.atTop
        (nhds (NormedSpace.exp (∑ k : Fin N, A k))) := by
  let p : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else Real.sqrt (64 * Real.log n)
  let bad (n : ℕ) : Finset (BalancedWord N n) :=
    Finset.univ.filter fun u : BalancedWord N n ↦ p n / Real.sqrt n ≤ rhoInftyMulti u (stdWord N n)
  let E (n : ℕ) : Set (WordSeq N) := {w : WordSeq N | w n ∈ (bad n : Set (BalancedWord N n))}
  let q (n : ℕ) : ℝ := ((bad n).card : ℝ) / (Fintype.card (BalancedWord N n) : ℝ)
  have hmeas_E (n : ℕ) : (productWordMeasure N) (E n) = ENNReal.ofReal (q n) := by
    have hcard_pos : (0 : ℝ) < Fintype.card (BalancedWord N n) := by
      rw [card_balancedWord]; exact Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
    rw [show E n = (fun w : WordSeq N ↦ w n) ⁻¹' (bad n : Set (BalancedWord N n)) from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (MeasurableSet.of_discrete),
      productWordMeasure_def, Measure.infinitePi_map_eval, uniformWordMeasure_def, uniformOn_univ,
      Measure.count_apply_finset]
    dsimp [q]
    rw [ENNReal.ofReal_div_of_pos hcard_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hp_top : Filter.Tendsto p Filter.atTop Filter.atTop := by
    refine (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 64))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp only [Function.comp_def, p, show ¬ (n ≤ 1) by omega, ↓reduceIte]
  have hq_summ : Summable q := by
    by_cases hN : N < 2
    · have hq0 : ∀ n : ℕ, q (n + 1) = 0 := fun n ↦ by
        have hp_pos : 0 < p (n + 1) := by
          dsimp [p]; split_ifs with hn
          · norm_num
          · exact Real.sqrt_pos.mpr (mul_pos (by norm_num)
              (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))))
        have h0 := filter_rhoInftyMulti_eq_empty_of_lt_two hN (Nat.succ_pos n) hp_pos
        dsimp [q, bad]; rw [h0]; simp
      exact (summable_nat_add_iff 1).mp (by simp only [hq0]; exact summable_zero)
    · have hN2 : 2 ≤ N := not_lt.mp hN
      have hev_bound : ∀ᶠ n in Filter.atTop, q n ≤ 2 * (N : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop 2, hp_top.eventually_ge_atTop 8] with n hn hp8
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hexp_eq : Real.exp (-(p n ^ 2) / 32) = ((n : ℝ) ^ 2)⁻¹ := by
          have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          rw [show p n = Real.sqrt (64 * Real.log n) by simp [p, show ¬ (n ≤ 1) by omega],
            Real.sq_sqrt (mul_nonneg (by norm_num) hlog_nn),
            show -(64 * Real.log n) / 32 = (-2 : ℝ) * Real.log n by ring, ← Real.log_rpow hnpos,
            Real.exp_log (Real.rpow_pos_of_pos hnpos _), Real.rpow_neg hnpos.le]; norm_cast
        rw [← hexp_eq]
        by_cases hle2 : p n / Real.sqrt n ≤ 2
        · exact proportion_rhoInftyMulti_le_exp_of_le hN2 (by omega) (by linarith) hp8
            (by have := (div_le_iff₀ (Real.sqrt_pos.mpr hnpos)).mp hle2
                nlinarith [Real.mul_self_sqrt hnpos.le])
        · have hemp : bad n = ∅ := Finset.filter_eq_empty_iff.mpr fun u _ ↦ by
            have := rhoInftyMulti_le_two u (stdWord N n); linarith
          simp only [q, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_bound
      exact (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun m ↦ hK (m + K) (by omega))
        (((summable_nat_add_iff K).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _))
  have htsum_ne_top : (∑' n : ℕ, (productWordMeasure N) (E n)) ≠ ⊤ := by
    simp_rw [hmeas_E]; exact hq_summ.tsum_ofReal_ne_top
  have hp_div_zero : Filter.Tendsto (fun n : ℕ ↦ p n / Real.sqrt n) Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
    have h8 :
        Filter.Tendsto (fun n : ℕ ↦ 8 * Real.sqrt (Real.log n / n)) Filter.atTop (nhds 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hlog_div).const_mul 8
    refine h8.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [show p n = Real.sqrt (64 * Real.log n) by simp [p, show ¬ (n ≤ 1) by omega],
      ← Real.sqrt_div (mul_nonneg (by norm_num) hlog_nn), mul_div_assoc,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine (MeasureTheory.ae_eventually_notMem htsum_ne_top).mono fun w hw ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let S : ℝ := ∑ k : Fin N, ‖A k‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using (hp_div_zero.const_mul ((N : ℝ) ^ 2 * S ^ 2 * Real.exp S)).add
      ((tendsto_const_nhds (x := S ^ 2 * Real.exp S)).div_atTop tendsto_natCast_atTop_atTop))
  filter_upwards [Filter.eventually_ge_atTop 1, hw] with n hn hnot
  have hlt : rhoInftyMulti (w n) (stdWord N n) < p n / Real.sqrt n :=
    lt_of_not_ge fun hge ↦ hnot (mem_filter.mpr ⟨mem_univ _, hge⟩)
  exact (norm_wordExpProdMulti_sub_exp_sum_le hn A (w n)).trans (by gcongr)

/-- **Corollary (`Revision3-arXiv.tex:671-677`)** for complex square matrices:
almost surely with respect to `productWordMeasure N`, `wordExpProdMulti A (w n) → exp (∑ k, A k)`
topologically. -/
theorem ae_tendsto_matrix_wordExpProdMulti {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (A : Fin N → Matrix ι ι ℂ) :
    ∀ᵐ w ∂productWordMeasure N,
      Filter.Tendsto (fun n : ℕ ↦ wordExpProdMulti A (w n)) Filter.atTop
        (nhds (NormedSpace.exp (∑ k : Fin N, A k))) := by
  open scoped Matrix.Norms.Operator in exact ae_tendsto_wordExpProdMulti A

/-- **Corollary (`Revision3-arXiv.tex:671-677`)** with respect to ANY matrix norm/seminorm:
almost surely with respect to `productWordMeasure N`,
`ν (wordExpProdMulti A (w n) - exp (∑ k, A k)) → 0`. -/
theorem ae_tendsto_seminorm_matrix_wordExpProdMulti {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Seminorm ℂ (Matrix ι ι ℂ)) {N : ℕ} (A : Fin N → Matrix ι ι ℂ) :
    ∀ᵐ w ∂productWordMeasure N,
      Filter.Tendsto
        (fun n : ℕ ↦ ν (wordExpProdMulti A (w n) - NormedSpace.exp (∑ k : Fin N, A k)))
        Filter.atTop (nhds 0) :=
  (ae_tendsto_matrix_wordExpProdMulti A).mono fun w hw ↦ by
    have hsub : Filter.Tendsto (fun n ↦ wordExpProdMulti A (w n) -
        NormedSpace.exp (∑ k : Fin N, A k)) Filter.atTop (nhds 0) := by
      simpa only [sub_self] using
        hw.sub (tendsto_const_nhds (x := NormedSpace.exp (∑ k : Fin N, A k)))
    simpa only [Function.comp_def, map_zero] using
      ((Seminorm.continuous_of_finiteDimensional ν).tendsto 0).comp hsub

end AlmostSure

end Papers.arxiv_2207_00613
