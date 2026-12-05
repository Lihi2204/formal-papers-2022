module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anna A. Taranenko, "Multidimensional threshold matrices and extremal matrices of order 2",
arXiv:2210.12405 (v1), https://arxiv.org/abs/2210.12405. Original paper copyright (c) 2022 Anna A.
Taranenko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original author is implied.
See README.md. -/

public import Papers.arxiv_2210_12405.HyperplaneProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.ZuevAsymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Bounds, Rate Parity, Zuev Asymptotics, and 2D Extremal and Stepped Matrices

Formalizes Section 2.2 (lines 210–314) and the Introduction König–Hall–Egerváry remark (line 56)
of Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*
(`arXiv:2210.12405v1`).

## Main declarations

- `thresholdMatrixClassCount`, `extremalMatrixClassCount`, `thresholdMatrixClassCount_le`,
  `counterexample_thresupbound_dim_one`, `extremalMatrixClassCount_le`.
- `hyperplaneRate_mod_two_eq_of_isSelfDualBool`,
  `hyperplaneRate_mod_two_eq_of_isExtremalMultiMatrix_order_two`,
  `counterexample_rateparity_dim_two`, `extremalMatrixClassCount_order_two_le`,
  `counterexample_order_two_upper_bound_dim_three`.
- `tendsto_logb_two_extremalMatrixClassCount_order_two_div_sq`,
  `tendsto_logb_two_thresholdMatrixClassCount_order_two_div_sq`,
  `AsymptoticExtremalThresholdConjecture`, `common_asymptotics_classCount_order_two`.
- `pairIdx`, `isExtremalMultiMatrix_dim_two_iff_exists_zero_submatrix`,
  `extremalMatrixClassCount_dim_two`, `IsSteppedMatrix`,
  `isThresholdMultiMatrix_dim_two_iff_exists_isSteppedMatrix`, `card_isSteppedMatrix`,
  `thresholdMatrixClassCount_dim_two_bounds`.

## Source correspondence

Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
`arXiv:2210.12405v1`, Section 2.2 (lines 210–314) and Introduction (line 56):
- Counting functions & order-$2$ bridge: `thresholdMatrixClassCount`, `extremalMatrixClassCount`,
  `extremalMatrixClassCount_le_thresholdMatrixClassCount`, `extremalMatrixClassCount_order_two_eq`,
  `thresholdMatrixClassCount_order_two_eq`.
- `\label{thresupbound}` (L216–222) & `\label{extrupbound}` (L226–228):
  `thresholdMatrixClassCount_le`, `counterexample_thresupbound_dim_one`,
  `extremalMatrixClassCount_le`.
- `\label{rateparity}` (L236–244) & order-$2$ bound (L247–257):
  `hyperplaneRate_mod_two_eq_of_isSelfDualBool`,
  `hyperplaneRate_mod_two_eq_of_isExtremalMultiMatrix_order_two`,
  `counterexample_rateparity_dim_two`, `extremalMatrixClassCount_order_two_le`,
  `counterexample_order_two_upper_bound_dim_three`.
- Zuev transfer (L264–274) & `\label{asympcon}` (L280–283):
  `tendsto_logb_two_extremalMatrixClassCount_order_two_div_sq`,
  `tendsto_logb_two_thresholdMatrixClassCount_order_two_div_sq`,
  `AsymptoticExtremalThresholdConjecture`, `common_asymptotics_classCount_order_two`.
- König–Hall–Egerváry (L56, L287): `pairIdx`,
  `isExtremalMultiMatrix_dim_two_iff_exists_zero_submatrix`, `extremalMatrixClassCount_dim_two`.
- Stepped matrices & staircase count (L289–305): `IsSteppedMatrix`,
  `isThresholdMultiMatrix_dim_two_iff_exists_isSteppedMatrix`, `card_isSteppedMatrix`,
  `thresholdMatrixClassCount_dim_two_bounds`.

## Formalization Notes

1. `\label{thresupbound}` (L216–222): $T(1, 2) = 3 > 2 = 2^0 + 1$
   (`counterexample_thresupbound_dim_one`); holds for all $d \ge 2$ (`\label{extrupbound}` holds
   for all $d, n$).
2. `\label{rateparity}` (L236–244): at $d = 2$, `fun α ↦ α 0 == 0` has rates $\{0, 1, 2\}$
   (`counterexample_rateparity_dim_two`); holds for all $d \ge 3$.
3. Order-$2$ upper bound (L247–257): at $d = 3$, $M(3, 2) \ge 2 > 1 = 2^0$
   (`counterexample_order_two_upper_bound_dim_three`); holds for all $d \ge 4$.
-/

@[expose] public section

namespace Papers.arxiv_2210_12405

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma bool_eq_of_eq_false_iff {b₁ b₂ : Bool} (h : b₁ = false ↔ b₂ = false) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

/-! ### 1. Counting functions and order-2 Boolean bridge -/

/-- Number $T(d, n)$ of equivalence classes of $d$-dimensional threshold $(0,1)$-matrices of order
$n$ modulo `IsMultiMatrixEquiv`. -/
noncomputable def thresholdMatrixClassCount (d n : ℕ) : ℕ := by
  classical exact
    ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsThresholdMultiMatrix A).image
      (Quotient.mk (multiMatrixEquivSetoid d n))).card

/-- Definitional unfolding of `thresholdMatrixClassCount`. -/
lemma thresholdMatrixClassCount_def (d n : ℕ) : thresholdMatrixClassCount d n = by
    classical exact
      ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsThresholdMultiMatrix A).image
        (Quotient.mk (multiMatrixEquivSetoid d n))).card := rfl

/-- Number $M(d, n)$ of equivalence classes of $d$-dimensional extremal $(0,1)$-matrices of order
$n$ modulo `IsMultiMatrixEquiv`. -/
noncomputable def extremalMatrixClassCount (d n : ℕ) : ℕ := by
  classical exact
    ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsExtremalMultiMatrix A).image
      (Quotient.mk (multiMatrixEquivSetoid d n))).card

/-- Definitional unfolding of `extremalMatrixClassCount`. -/
lemma extremalMatrixClassCount_def (d n : ℕ) : extremalMatrixClassCount d n = by
    classical exact
      ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsExtremalMultiMatrix A).image
        (Quotient.mk (multiMatrixEquivSetoid d n))).card := rfl

private lemma thresholdMatrixClassCount_eq (d n : ℕ)
    [DecidablePred fun A : (Fin d → Fin n) → Bool ↦ IsThresholdMultiMatrix A]
    [DecidableEq (Quotient (multiMatrixEquivSetoid d n))] :
    thresholdMatrixClassCount d n =
      ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsThresholdMultiMatrix A).image
        (Quotient.mk (multiMatrixEquivSetoid d n))).card := by
  rw [thresholdMatrixClassCount_def]; congr 1; ext q; simp

private lemma extremalMatrixClassCount_eq (d n : ℕ)
    [DecidablePred fun A : (Fin d → Fin n) → Bool ↦ IsExtremalMultiMatrix A]
    [DecidableEq (Quotient (multiMatrixEquivSetoid d n))] :
    extremalMatrixClassCount d n =
      ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsExtremalMultiMatrix A).image
        (Quotient.mk (multiMatrixEquivSetoid d n))).card := by
  rw [extremalMatrixClassCount_def]; congr 1; ext q; simp

/-- Every extremal matrix is threshold, so $M(d, n) \le T(d, n)$ for all $d, n \in \mathbb{N}$. -/
theorem extremalMatrixClassCount_le_thresholdMatrixClassCount (d n : ℕ) :
    extremalMatrixClassCount d n ≤ thresholdMatrixClassCount d n := by
  classical
  rw [extremalMatrixClassCount_eq, thresholdMatrixClassCount_eq]
  exact Finset.card_le_card (Finset.image_subset_image fun A hA ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ A, (Finset.mem_filter.mp hA).2.isThresholdMultiMatrix⟩)

private lemma card_image_quotient_order_two_eq {d : ℕ}
    (P : ((Fin d → Fin 2) → Bool) → Prop) (Q : ((Fin d → Bool) → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q]
    [DecidableEq (Quotient (multiMatrixEquivSetoid d 2))]
    [DecidableEq (Quotient (BooleanFunction.signedPermSetoid (Fin d)))]
    (hPQ : ∀ A, P A ↔ Q (boolFunOfOrderTwo d A)) :
    ((Finset.univ.filter P).image (Quotient.mk (multiMatrixEquivSetoid d 2))).card =
      ((Finset.univ.filter Q).image
        (Quotient.mk (BooleanFunction.signedPermSetoid (Fin d)))).card := by
  let qMap : Quotient (multiMatrixEquivSetoid d 2) →
      Quotient (BooleanFunction.signedPermSetoid (Fin d)) :=
    Quotient.lift (fun A ↦ Quotient.mk _ (boolFunOfOrderTwo d A)) fun A B hAB ↦
      Quotient.sound (BooleanFunction.signedPermSetoid_r_iff.mpr
        (isMultiMatrixEquiv_order_two_iff_isSignedPermEquiv.mp
          ((multiMatrixEquivSetoid_r A B).mp hAB)))
  refine Finset.card_bij (fun q _ ↦ qMap q) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ hq ↦ ?_)
    (fun q' hq' ↦ ?_)
  · rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩
    exact Finset.mem_image.mpr ⟨boolFunOfOrderTwo d A,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ A).mp (Finset.mem_filter.mp hA).2⟩, rfl⟩
  · refine Quotient.inductionOn₂ q₁ q₂ (fun A B hAB ↦ Quotient.sound ?_) hq
    exact (multiMatrixEquivSetoid_r A B).mpr
      (isMultiMatrixEquiv_order_two_iff_isSignedPermEquiv.mpr
        (BooleanFunction.signedPermSetoid_r_iff.mp (Quotient.exact hAB)))
  · rcases Finset.mem_image.mp hq' with ⟨f, hf, rfl⟩
    let A := (boolFunOfOrderTwo d).symm f
    have hAf : boolFunOfOrderTwo d A = f := (boolFunOfOrderTwo d).apply_symm_apply f
    refine ⟨Quotient.mk (multiMatrixEquivSetoid d 2) A, Finset.mem_image.mpr ⟨A,
      Finset.mem_filter.mpr ⟨Finset.mem_univ A,
        (hPQ A).mpr (hAf.symm ▸ (Finset.mem_filter.mp hf).2)⟩, rfl⟩,
      congrArg (Quotient.mk (BooleanFunction.signedPermSetoid (Fin d))) hAf⟩

/-- Equivalence classes of $d$-dimensional extremal matrices of order $2$ are in bijection with
signed-permutation classes of $d$-variable self-dual threshold Boolean functions. -/
theorem extremalMatrixClassCount_order_two_eq (d : ℕ) :
    extremalMatrixClassCount d 2 = BooleanFunction.selfDualThresholdClassCount d := by
  classical
  rw [extremalMatrixClassCount_eq, BooleanFunction.selfDualThresholdClassCount_def]
  exact card_image_quotient_order_two_eq _ _ fun _ ↦ isExtremalMultiMatrix_order_two_iff

/-- In positive dimension $d \ge 1$, equivalence classes of $d$-dimensional threshold matrices of
order $2$ are in bijection with signed-permutation classes of linear threshold Boolean functions. -/
theorem thresholdMatrixClassCount_order_two_eq {d : ℕ} (hd : 1 ≤ d) :
    thresholdMatrixClassCount d 2 = BooleanFunction.thresholdClassCount d := by
  classical
  rw [thresholdMatrixClassCount_eq, BooleanFunction.thresholdClassCount_def]
  exact card_image_quotient_order_two_eq _ _ fun _ ↦
    isThresholdMultiMatrix_order_two_iff_isLinearThreshold hd

/-! ### 2. General upper bounds (`\label{thresupbound}` and `\label{extrupbound}`) -/

private lemma exists_fun_val_map_eq_sym {α : Type*} {k : ℕ} (s : Sym α k) :
    ∃ f : Fin k → α, (Finset.univ : Finset (Fin k)).val.map f = s.1 := by
  obtain ⟨l, hl⟩ : ∃ l : List α, (l : Multiset α) = s.1 := Quot.exists_rep s.1
  have hlen : l.length = k := by rw [← Multiset.coe_card, hl, s.2]
  refine ⟨fun i ↦ l[i.1]'(by omega), ?_⟩
  rw [← hl, show (Finset.univ : Finset (Fin k)).val = ↑(List.finRange k) from rfl, Multiset.map_coe]
  congr 1; exact List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp

private lemma card_sym_le_pow {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    Fintype.card (Sym α k) ≤ (Fintype.card α) ^ k := by
  let g : (Fin k → α) → Sym α k := fun f ↦ ⟨(Finset.univ : Finset (Fin k)).val.map f, by simp⟩
  have hsurj : Function.Surjective g := fun s ↦ by
    rcases exists_fun_val_map_eq_sym s with ⟨f, hf⟩; exact ⟨f, Subtype.ext hf⟩
  exact (Fintype.card_le_of_surjective g hsurj).trans_eq (by simp)

private lemma choose_add_le_pow_of_three_le {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (m + n).choose n ≤ m ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction k with
  | zero =>
    have hfac : 6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
      rw [show Nat.factorial 3 = 6 by decide] at h
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h
      rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] at h
      linarith [show (m + 3) * (m + 2) * (m + 1) = (m + 1) * ((m + 2) * ((m + 3) * 1)) by ring]
    have hpoly : (m + 3) * (m + 2) * (m + 1) ≤ 6 * m ^ 3 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      have : 6 * (3 + r) ^ 3 = (3 + r + 3) * (3 + r + 2) * (3 + r + 1) +
          (5 * r ^ 3 + 39 * r ^ 2 + 88 * r + 42) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left (hfac ▸ hpoly) (by omega)
  | succ k ih =>
    have hrec : (3 + k + 1) * (m + (3 + k + 1)).choose (3 + k + 1) =
        (m + (3 + k) + 1) * (m + (3 + k)).choose (3 + k) := by
      have h := Nat.add_one_mul_choose_eq (m + (3 + k)) (3 + k)
      rw [show m + (3 + k + 1) = m + (3 + k) + 1 by omega]; linarith
    have hmul : (3 + k + 1) * (m + (3 + k + 1)).choose (3 + k + 1) ≤
        (3 + k + 1) * m ^ (3 + k + 1) :=
      hrec.le.trans ((Nat.mul_le_mul_right _
          (by nlinarith : m + (3 + k) + 1 ≤ m * (3 + k + 1))).trans
        ((Nat.mul_le_mul_left _ ih).trans_eq (by rw [pow_succ]; ring)))
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma choose_add_two_le_sq {m : ℕ} (hm : 4 ≤ m) : (m + 2).choose 2 ≤ m ^ 2 := by
  have hfac : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
    rw [show Nat.factorial 2 = 2 by decide] at h
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h
    rw [show m + 2 - 1 = m + 1 by omega] at h
    linarith [show (m + 2) * (m + 1) = (m + 1) * ((m + 2) * 1) by ring]
  have hpoly : (m + 2) * (m + 1) ≤ 2 * m ^ 2 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    have : 2 * (4 + r) ^ 2 = (4 + r + 2) * (4 + r + 1) + (r ^ 2 + 5 * r + 2) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left (hfac ▸ hpoly) (by omega)

/-- **Upper bound on threshold matrix classes**: for every dimension $d \ge 2$ and every order
$n \in \mathbb{N}$, the number of inequivalent $d$-dimensional threshold matrices of order $n$ is
at most $n^{nd(d-1)} + 1$. -/
theorem thresholdMatrixClassCount_le {d n : ℕ} (hd : 2 ≤ d) :
    thresholdMatrixClassCount d n ≤ n ^ (n * d * (d - 1)) + 1 := by
  classical
  rw [thresholdMatrixClassCount_eq]
  let S := (Finset.univ.filter fun A : (Fin d → Fin n) → Bool ↦ IsThresholdMultiMatrix A).image
    (Quotient.mk (multiMatrixEquivSetoid d n))
  have hS_le_univ : S.card ≤ 2 ^ (n ^ d) :=
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (by simp))
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [zero_pow (by omega), pow_zero] at hS_le_univ; exact hS_le_univ.trans (Nat.le_add_left 1 _)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn0) with rfl | hn2
    · simpa using hS_le_univ
    · by_cases h22 : d = 2 ∧ n = 2
      · rcases h22 with ⟨rfl, rfl⟩; exact hS_le_univ.trans (by norm_num)
      · let m := n ^ (d - 1)
        let inner (A : (Fin d → Fin n) → Bool) (i : Fin d) : Sym (Fin (m + 1)) n :=
          ⟨(Finset.univ : Finset (Fin n)).val.map fun j ↦
            ⟨hyperplaneRate A i j, Nat.lt_succ_of_le (hyperplaneRate_le_pow A i j)⟩, by simp⟩
        let outer (A : (Fin d → Fin n) → Bool) : Sym (Sym (Fin (m + 1)) n) d :=
          ⟨(Finset.univ : Finset (Fin d)).val.map (inner A), by simp⟩
        let decodeInner (s : Sym (Fin (m + 1)) n) : Multiset ℕ := s.1.map Fin.val
        let decode (t : Sym (Sym (Fin (m + 1)) n) d) : Multiset (Multiset ℕ) :=
          t.1.map decodeInner
        have hdecode : ∀ A, decode (outer A) = directionalProfile A := fun A ↦ by
          rw [directionalProfile_def]
          change ((Finset.univ : Finset (Fin d)).val.map (inner A)).map decodeInner = _
          rw [Multiset.map_map]; congr 1; funext i
          change ((Finset.univ : Finset (Fin n)).val.map fun j ↦
            (⟨hyperplaneRate A i j, _⟩ : Fin (m + 1))).map Fin.val = _
          rw [Multiset.map_map]; rfl
        have hinj : Set.InjOn (fun q : Quotient (multiMatrixEquivSetoid d n) ↦ outer q.out)
            (S : Set (Quotient (multiMatrixEquivSetoid d n))) := by
          intro q₁ hq₁ q₂ hq₂ hEq
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₁) with ⟨A₁, hA₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₂) with ⟨A₂, hA₂, rfl⟩
          have h1 : IsMultiMatrixEquiv (Quotient.mk (multiMatrixEquivSetoid d n) A₁).out A₁ :=
            (multiMatrixEquivSetoid_r _ _).mp (Quotient.exact (Quotient.out_eq _))
          have h2 : IsMultiMatrixEquiv (Quotient.mk (multiMatrixEquivSetoid d n) A₂).out A₂ :=
            (multiMatrixEquivSetoid_r _ _).mp (Quotient.exact (Quotient.out_eq _))
          have hprof : directionalProfile (Quotient.mk (multiMatrixEquivSetoid d n) A₁).out =
              directionalProfile (Quotient.mk (multiMatrixEquivSetoid d n) A₂).out := by
            rw [← hdecode, ← hdecode]; exact congrArg decode hEq
          exact Quotient.sound ((multiMatrixEquivSetoid_r A₁ A₂).mpr (h1.symm.trans
            ((isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq
              (h1.isThresholdMultiMatrix_iff.mpr (Finset.mem_filter.mp hA₁).2)
              (h2.isThresholdMultiMatrix_iff.mpr (Finset.mem_filter.mp hA₂).2) hprof).trans h2)))
        have hchoose_le : (m + n).choose n ≤ m ^ n := by
          by_cases hn_eq : n = 2
          · subst hn_eq
            exact choose_add_two_le_sq
              (by change 2 ^ 2 ≤ 2 ^ (d - 1); exact Nat.pow_le_pow_right (by omega) (by omega))
          · have hpow1 : n ≤ n ^ (d - 1) := by
              simpa using Nat.pow_le_pow_right hn0 (show 1 ≤ d - 1 by omega)
            exact choose_add_le_pow_of_three_le (by omega) (by omega)
        have hcard_inner : Fintype.card (Sym (Fin (m + 1)) n) = (m + n).choose n := by
          rw [Sym.card_sym_eq_choose, Fintype.card_fin]; congr 1; omega
        have hcard_S : S.card ≤ ((m + n).choose n) ^ d :=
          (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_univ _).trans
            ((card_sym_le_pow d).trans_eq (by rw [hcard_inner])))
        have hpow_eq : (m ^ n) ^ d = n ^ (n * d * (d - 1)) := by
          dsimp only [m]; rw [← pow_mul, ← pow_mul]; congr 1; ring
        exact (hcard_S.trans ((Nat.pow_le_pow_left hchoose_le d).trans_eq hpow_eq)).trans
          (Nat.le_add_right _ 1)

private lemma card_multiSupport_eq_of_isMultiMatrixEquiv {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : (multiSupport A).card = (multiSupport B).card := by
  rcases isMultiMatrixEquiv_iff.mp h with ⟨π, σ, rfl⟩
  let e := reindexMultiIndexEquiv π σ
  refine Finset.card_bij (fun α _ ↦ e α) (fun α hα ↦ by rw [mem_multiSupport_iff] at hα ⊢; exact hα)
    (fun _ _ _ _ he ↦ e.injective he) (fun β hβ ↦ ⟨e.symm β, ?_, e.apply_symm_apply β⟩)
  rw [mem_multiSupport_iff] at hβ ⊢; simpa [e, reindexMultiMatrix_eq_comp] using hβ

/-- **Sharpness witness at $d = 1$ for the threshold class upper bound**: all $1$-dimensional
matrices of order $2$ are threshold and fall into $3$ classes (support sizes $0, 1, 2$), whereas
$2^{2 \cdot 1 \cdot (1 - 1)} + 1 = 2$. -/
theorem counterexample_thresupbound_dim_one :
    thresholdMatrixClassCount 1 2 = 3 ∧
      ¬ (thresholdMatrixClassCount 1 2 ≤ 2 ^ (2 * 1 * (1 - 1)) + 1) := by
  classical
  have hall : ∀ A : (Fin 1 → Fin 2) → Bool, IsThresholdMultiMatrix A := fun A ↦ by
    refine isThresholdMultiMatrix_iff.mpr ⟨fun _ j ↦ if A (fun _ ↦ j) then 1 else 0,
      fun _ j ↦ by dsimp only; split_ifs <;> norm_num, funext fun α ↦ ?_⟩
    rw [Bool.eq_iff_iff, multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def,
      Fin.sum_univ_one,
      show (fun _ : Fin 1 ↦ α 0) = α from funext fun i ↦ congrArg α (Fin.eq_zero i).symm]
    cases A α <;> simp
  let qmk := Quotient.mk (multiMatrixEquivSetoid 1 2)
  let A₀ : (Fin 1 → Fin 2) → Bool := fun _ ↦ false
  let A₁ : (Fin 1 → Fin 2) → Bool := fun α ↦ α 0 == 0
  let A₂ : (Fin 1 → Fin 2) → Bool := fun _ ↦ true
  have himg : ((Finset.univ.filter fun A : (Fin 1 → Fin 2) → Bool ↦
      IsThresholdMultiMatrix A).image qmk) = {qmk A₀, qmk A₁, qmk A₂} := by
    ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨_, hall _, rfl⟩⟩
    rintro ⟨A, _, rfl⟩
    have hα : ∀ α : Fin 1 → Fin 2, α = fun _ ↦ α 0 := fun α ↦
      funext fun i ↦ congrArg α (Fin.eq_zero i)
    cases h0 : A (fun _ ↦ 0) <;> cases h1 : A (fun _ ↦ 1)
    · exact .inl (congrArg qmk (funext fun α ↦ by
        rw [hα α]; rcases fin2_cases (α 0) with hj | hj <;> simp [hj, A₀, h0, h1]))
    · refine .inr (.inl (Quotient.sound ((multiMatrixEquivSetoid_r A A₁).mpr
        ⟨Equiv.refl _, fun _ ↦ Equiv.swap 0 1, funext fun α ↦ ?_⟩)))
      rw [reindexMultiMatrix_apply, hα α]
      rcases fin2_cases (α 0) with hj | hj <;> simp [hj, A₁, h0, h1]
    · exact .inr (.inl (congrArg qmk (funext fun α ↦ by
        rw [hα α]; rcases fin2_cases (α 0) with hj | hj <;> simp [hj, A₁, h0, h1])))
    · exact .inr (.inr (congrArg qmk (funext fun α ↦ by
        rw [hα α]; rcases fin2_cases (α 0) with hj | hj <;> simp [hj, A₂, h0, h1])))
  have hne : ∀ {X Y : (Fin 1 → Fin 2) → Bool},
      (multiSupport X).card ≠ (multiSupport Y).card → qmk X ≠ qmk Y := fun hne hq ↦
    hne (card_multiSupport_eq_of_isMultiMatrixEquiv
      ((multiMatrixEquivSetoid_r _ _).mp (Quotient.exact hq)))
  have hcount : thresholdMatrixClassCount 1 2 = 3 := by
    rw [thresholdMatrixClassCount_eq, himg,
      Finset.card_insert_of_notMem (by simp [hne (X := A₀) (Y := A₁) (by decide),
        hne (X := A₀) (Y := A₂) (by decide)]),
      Finset.card_pair (hne (X := A₁) (Y := A₂) (by decide))]
  exact ⟨hcount, by rw [hcount]; norm_num⟩

/-- **Upper bound on extremal matrix classes**: for all $d, n \in \mathbb{N}$, there are at most
$n^{nd(d-1)} + 1$ inequivalent $d$-dimensional extremal matrices of order $n$. -/
theorem extremalMatrixClassCount_le (d n : ℕ) :
    extremalMatrixClassCount d n ≤ n ^ (n * d * (d - 1)) + 1 := by
  classical
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
    · rw [extremalMatrixClassCount_eq, Finset.filter_eq_empty_iff.mpr fun A _ hA ↦ by
        have := hA.one_le_dim; omega]
      simp
    · rw [extremalMatrixClassCount_eq]
      have huniq : ∀ A : (Fin 1 → Fin n) → Bool, IsExtremalMultiMatrix A →
          ∃ a : Fin n, ∀ α : Fin 1 → Fin n, A α = false ↔ α 0 = a := fun A hA ↦ by
        obtain ⟨β₀, hβ₀⟩ := hA.exists_eq_false
        refine ⟨β₀ 0, fun α ↦ ⟨fun hα ↦ ?_, fun h0 ↦
          (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0 : α = β₀) ▸ hβ₀⟩⟩
        by_contra hne; obtain ⟨K, _, hK0, hKhyp⟩ := hA.2 β₀ hβ₀
        have hsum := hKhyp 0 (α 0)
        have hzero : ∑ γ ∈ multiHyperplane 1 n 0 (α 0), K γ = 0 :=
          Finset.sum_eq_zero fun γ hγ ↦ hK0 γ (by
            have hγα : γ = α := funext fun i ↦ by
              rw [Fin.eq_zero i]; exact mem_multiHyperplane_iff.mp hγ
            rw [hγα, Function.update_of_ne (fun h ↦ hne (congrFun h 0)), hα])
        linarith
      refine (Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_).trans (Nat.le_add_left 1 _)
      rcases Finset.mem_image.mp hq₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨B, hB, rfl⟩
      obtain ⟨a, ha⟩ := huniq A (Finset.mem_filter.mp hA).2
      obtain ⟨b, hb⟩ := huniq B (Finset.mem_filter.mp hB).2
      refine Quotient.sound ((multiMatrixEquivSetoid_r A B).mpr
        ⟨Equiv.refl (Fin 1), fun _ ↦ Equiv.swap a b, funext fun α ↦ ?_⟩)
      rw [reindexMultiMatrix_apply]; refine bool_eq_of_eq_false_iff ?_
      have hswap : Equiv.swap a b (α 0) = b ↔ α 0 = a :=
        ⟨fun h ↦ (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm),
          fun h ↦ by rw [h, Equiv.swap_apply_left]⟩
      rw [ha α, hb, Equiv.refl_apply, hswap]
  · exact (extremalMatrixClassCount_le_thresholdMatrixClassCount d n).trans
      (thresholdMatrixClassCount_le hd)

/-! ### 3. Rate parity and order-2 upper bound -/

private def anti2 {d : ℕ} (α : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i ↦ if α i = 0 then 1 else 0

private lemma anti2_anti2 {d : ℕ} (α : Fin d → Fin 2) : anti2 (anti2 α) = α := by
  funext i; dsimp only [anti2]; rcases fin2_cases (α i) with h | h <;> simp [h]

private lemma isSelfDualBool_order_two_iff_anti2 {d : ℕ} {A : (Fin d → Fin 2) → Bool} :
    BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo d A) ↔ ∀ α, A (anti2 α) = !A α := by
  rw [BooleanFunction.isSelfDualBool_iff]
  refine ⟨fun h α ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (fun i ↦ finTwoEquivBool (α i))
    rw [boolFunOfOrderTwo_apply, boolFunOfOrderTwo_apply] at hx
    have h1 : (fun i ↦ if BooleanFunction.boolAntipode (fun k ↦ finTwoEquivBool (α k)) i then
        (1 : Fin 2) else 0) = anti2 α := funext fun i ↦ by
      rw [BooleanFunction.boolAntipode_apply, finTwoEquivBool_apply]; dsimp only [anti2]
      rcases fin2_cases (α i) with h | h <;> simp [h]
    rw [h1, show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α from
      funext fun i ↦ finTwoEquivBool.left_inv (α i)] at hx
    exact hx
  · rw [boolFunOfOrderTwo_apply, boolFunOfOrderTwo_apply]
    have h1 : (fun i ↦ if BooleanFunction.boolAntipode x i then (1 : Fin 2) else 0) =
        anti2 (fun i ↦ if x i then 1 else 0) := funext fun i ↦ by
      rw [BooleanFunction.boolAntipode_apply]; dsimp only [anti2]
      by_cases hx : x i = true <;> simp [hx]
    rw [h1]; exact h _

private def flipPair {d : ℕ} (A : (Fin d → Fin 2) → Bool) (γ : Fin d → Fin 2) :
    (Fin d → Fin 2) → Bool :=
  fun α ↦ if α = γ ∨ α = anti2 γ then !A α else A α

private lemma flipPair_flipPair {d : ℕ} (A : (Fin d → Fin 2) → Bool) (γ : Fin d → Fin 2) :
    flipPair (flipPair A γ) γ = A := by
  funext α; dsimp only [flipPair]; split_ifs <;> simp

private lemma flipPair_anti2 {d : ℕ} {A : (Fin d → Fin 2) → Bool}
    (hA : ∀ α, A (anti2 α) = !A α) (γ α : Fin d → Fin 2) :
    flipPair A γ (anti2 α) = !(flipPair A γ α) := by
  have hiff : (anti2 α = γ ∨ anti2 α = anti2 γ) ↔ (α = γ ∨ α = anti2 γ) :=
    ⟨fun h ↦ h.elim (fun e ↦ .inr (by rw [← e, anti2_anti2]))
        (fun e ↦ .inl (by rw [← anti2_anti2 α, e, anti2_anti2])),
     fun h ↦ h.elim (fun e ↦ .inr (congrArg anti2 e)) (fun e ↦ .inl (by rw [e, anti2_anti2]))⟩
  dsimp only [flipPair]
  by_cases h : α = γ ∨ α = anti2 γ
  · simp [h, hiff.mpr h, hA α]
  · simp [h, mt hiff.mp h, hA α]

private lemma hyperplaneRate_flipPair_mod_two {d : ℕ} (A : (Fin d → Fin 2) → Bool)
    (γ : Fin d → Fin 2) (i : Fin d) (j : Fin 2) :
    hyperplaneRate (flipPair A γ) i j % 2 = (hyperplaneRate A i j + 1) % 2 := by
  classical
  let ω : Fin d → Fin 2 := if γ i = j then γ else anti2 γ
  have hω_mem : ω i = j := by
    dsimp only [ω]; split_ifs with h
    · exact h
    · dsimp only [anti2]
      rcases fin2_cases (γ i) with h0 | h1 <;> rcases fin2_cases j with hj | hj <;> simp_all
  have hω_or : ∀ α : Fin d → Fin 2, α i = j → ((α = γ ∨ α = anti2 γ) ↔ α = ω) := by
    intro α hα; dsimp only [ω]; split_ifs with h
    · refine ⟨?_, .inl⟩; rintro (rfl | rfl)
      · rfl
      · dsimp only [anti2] at hα; rw [h] at hα
        rcases fin2_cases j with hj | hj <;> simp [hj] at hα
    · exact ⟨fun ho ↦ ho.elim (fun e ↦ absurd (e ▸ hα) h) id, .inr⟩
  let S := Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i = j ∧ A α = true
  let S' := Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i = j ∧ flipPair A γ α = true
  rw [hyperplaneRate_def, hyperplaneRate_def]; change S'.card % 2 = (S.card + 1) % 2
  have hdiff : ∀ α : Fin d → Fin 2, α ≠ ω → (α ∈ S' ↔ α ∈ S) := fun α hαω ↦ by
    simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hαi, hfl⟩ ↦ ⟨hαi, ?_⟩, fun ⟨hαi, hAα⟩ ↦ ⟨hαi, ?_⟩⟩ <;>
      have hnot : ¬ (α = γ ∨ α = anti2 γ) := mt (hω_or α hαi).mp hαω
    · simpa [flipPair, hnot] using hfl
    · simp [flipPair, hnot, hAα]
  cases hAω : A ω
  · have hEq : S' = insert ω S := by
      ext α; by_cases hαω : α = ω
      · subst hαω; simp [S', hω_mem, flipPair, (hω_or ω hω_mem).mpr rfl, hAω]
      · simp [hαω, hdiff α hαω]
    rw [hEq, Finset.card_insert_of_notMem (by simp [S, hAω])]
  · have hEq : S = insert ω S' := by
      ext α; by_cases hαω : α = ω
      · subst hαω; simp [S, hω_mem, hAω]
      · simp [hαω, hdiff α hαω]
    rw [hEq, Finset.card_insert_of_notMem (by simp [S', flipPair, (hω_or ω hω_mem).mpr rfl, hAω])]
    omega

private lemma hyperplaneRate_dictator_even {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (j : Fin 2) :
    hyperplaneRate (fun α : Fin d → Fin 2 ↦ α ⟨0, by omega⟩ == 1) i j % 2 = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  rw [hyperplaneRate_def]
  by_cases hi : i = i₀
  · subst hi; rcases fin2_cases j with rfl | rfl
    · rw [Finset.filter_eq_empty_iff.mpr fun α _ ⟨h0, h1⟩ ↦ by
        dsimp only [i₀] at h0; simp [h0] at h1]; simp
    · rw [show (Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i₀ = 1 ∧ (α i₀ == 1) = true) =
          multiHyperplane d 2 i₀ 1 from by ext α; simp,
        card_multiHyperplane, show d - 1 = (d - 2) + 1 by omega, pow_succ]; omega
  · let S := Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i = j ∧ (α i₀ == 1) = true
    let e : ↥S ≃ ({k : Fin d // k ≠ i ∧ k ≠ i₀} → Fin 2) :=
      { toFun := fun α k ↦ α.1 k.1
        invFun := fun β ↦ ⟨fun k ↦ if hki : k = i then j else if hki₀ : k = i₀ then 1 else
            β ⟨k, hki, hki₀⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [Ne.symm hi]⟩⟩
        left_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <| funext fun k ↦ by
          obtain ⟨hαi, hα0⟩ := (Finset.mem_filter.mp hα).2
          have hα0' : α i₀ = 1 := by simpa using hα0
          by_cases hki : k = i
          · subst hki; simp [hαi]
          · by_cases hki₀ : k = i₀ <;> simp_all
        right_inv := fun β ↦ funext fun ⟨k, hki, hki₀⟩ ↦ by simp [hki, hki₀] }
    have hcard : S.card = 2 ^ (d - 2) := by
      have hc := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype,
        show (Finset.univ.filter fun k : Fin d ↦ k ≠ i ∧ k ≠ i₀) = (Finset.univ.erase i).erase i₀
          from by ext k; simp [and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hc
      simpa [Nat.sub_sub] using hc
    change S.card % 2 = 0
    rw [hcard, show d - 2 = (d - 3) + 1 by omega, pow_succ]; omega

/-- **Hyperplane rate parity for self-dual Boolean functions**: in every dimension $d \ge 3$, all
hyperplane rates of any self-dual order-$2$ matrix have the same parity. -/
theorem hyperplaneRate_mod_two_eq_of_isSelfDualBool {d : ℕ} (hd : 3 ≤ d)
    {A : (Fin d → Fin 2) → Bool} (hA : BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo d A))
    (i₁ i₂ : Fin d) (j₁ j₂ : Fin 2) :
    hyperplaneRate A i₁ j₁ % 2 = hyperplaneRate A i₂ j₂ % 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let A₀ : (Fin d → Fin 2) → Bool := fun α ↦ α i₀ == 1
  have hA₀_sd : ∀ α, A₀ (anti2 α) = !A₀ α := fun α ↦ by
    dsimp only [A₀, anti2]; rcases fin2_cases (α i₀) with h | h <;> simp [h]
  suffices ∀ (k : ℕ) (B : (Fin d → Fin 2) → Bool), (∀ α, B (anti2 α) = !B α) →
      (Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i₀ = 0 ∧ B α ≠ A₀ α).card = k →
      ∀ (a₁ a₂ : Fin d) (b₁ b₂ : Fin 2),
        hyperplaneRate B a₁ b₁ % 2 = hyperplaneRate B a₂ b₂ % 2 from
    this _ A (isSelfDualBool_order_two_iff_anti2.mp hA) rfl i₁ i₂ j₁ j₂
  intro k; induction k with
  | zero =>
    intro B hB_sd hcard a₁ a₂ b₁ b₂
    have hempty := Finset.card_eq_zero.mp hcard
    have hBA₀ : B = A₀ := funext fun α ↦ by
      by_cases h0 : α i₀ = 0
      · exact by_contra fun hne ↦ Finset.notMem_empty α
          (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ α, h0, hne⟩)
      · have hanti0 : anti2 α i₀ = 0 := by
          dsimp only [anti2]; rcases fin2_cases (α i₀) with ha | ha <;> simp_all
        have heq_anti : B (anti2 α) = A₀ (anti2 α) := by_contra fun hne ↦
          Finset.notMem_empty (anti2 α)
            (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti0, hne⟩)
        have h1 := hB_sd α; rw [heq_anti, hA₀_sd α] at h1; exact Bool.not_inj h1.symm
    rw [hBA₀, hyperplaneRate_dictator_even hd a₁ b₁, hyperplaneRate_dictator_even hd a₂ b₂]
  | succ k ih =>
    intro B hB_sd hcard a₁ a₂ b₁ b₂
    rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun α : Fin d → Fin 2 ↦
      α i₀ = 0 ∧ B α ≠ A₀ α).card) with ⟨γ, hγ⟩
    obtain ⟨hγ0, hγne⟩ := (Finset.mem_filter.mp hγ).2
    let B' := flipPair B γ
    have hflt_eq : (Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i₀ = 0 ∧ B' α ≠ A₀ α) =
        (Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i₀ = 0 ∧ B α ≠ A₀ α).erase γ := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hαγ : α = γ
      · subst hαγ
        have hB'γ : B' α = A₀ α := by
          dsimp only [B', flipPair]; simp only [true_or, ↓reduceIte]
          cases hBα : B α <;> cases hAα : A₀ α <;> simp_all
        simp [hB'γ]
      · have hnot : α i₀ = 0 → ¬ (α = γ ∨ α = anti2 γ) := fun hα0 ho ↦
          ho.elim hαγ fun e ↦ by rw [e] at hα0; simp [anti2, hγ0] at hα0
        exact ⟨fun ⟨hα0, hne'⟩ ↦ ⟨hαγ, hα0, by simpa [B', flipPair, hnot hα0] using hne'⟩,
          fun ⟨_, hα0, hneB⟩ ↦ ⟨hα0, by simpa [B', flipPair, hnot hα0] using hneB⟩⟩
    have hcard' : (Finset.univ.filter fun α : Fin d → Fin 2 ↦ α i₀ = 0 ∧ B' α ≠ A₀ α).card = k := by
      rw [hflt_eq, Finset.card_erase_of_mem hγ, hcard]; omega
    have hpar := ih B' (flipPair_anti2 hB_sd γ) hcard' a₁ a₂ b₁ b₂
    rw [← flipPair_flipPair B γ, hyperplaneRate_flipPair_mod_two B' γ a₁ b₁,
      hyperplaneRate_flipPair_mod_two B' γ a₂ b₂]; omega

/-- **Hyperplane rate parity for extremal matrices of order $2$**: in every dimension $d \ge 3$, all
hyperplane rates of an extremal matrix of order $2$ share the same parity. -/
theorem hyperplaneRate_mod_two_eq_of_isExtremalMultiMatrix_order_two {d : ℕ} (hd : 3 ≤ d)
    {A : (Fin d → Fin 2) → Bool} (hA : IsExtremalMultiMatrix A)
    (i₁ i₂ : Fin d) (j₁ j₂ : Fin 2) :
    hyperplaneRate A i₁ j₁ % 2 = hyperplaneRate A i₂ j₂ % 2 :=
  hyperplaneRate_mod_two_eq_of_isSelfDualBool hd (isExtremalMultiMatrix_order_two_iff.mp hA).1
    i₁ i₂ j₁ j₂

/-- **Sharpness witness at $d = 2$ for hyperplane rate parity**: the $2 \times 2$ extremal matrix
`fun α ↦ α 0 == 0` has hyperplane rate $2$ (even) on row $0$ and rate $1$ (odd) on column $0$. -/
theorem counterexample_rateparity_dim_two :
    IsExtremalMultiMatrix (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) ∧
      hyperplaneRate (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) 0 0 % 2 ≠
        hyperplaneRate (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) 1 0 % 2 :=
  ⟨isExtremalMultiMatrix_rowZero_two, by decide⟩

private lemma choose_step_le_mul {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (m + k).choose (k + 1) ≤ m * (m + k - 1).choose k := by
  have hrec : (k + 1) * (m + k).choose (k + 1) = (m + k) * (m + k - 1).choose k := by
    have h := Nat.add_one_mul_choose_eq (m + k - 1) k
    rw [show m + k - 1 + 1 = m + k by omega] at h; linarith
  exact Nat.le_of_mul_le_mul_left (hrec.le.trans
    ((Nat.mul_le_mul_right _ (by nlinarith : m + k ≤ m * (k + 1))).trans_eq (by ring))) (by omega)

private lemma one_add_two_mul_choose_le_pow {m d : ℕ} (hm : 2 ≤ m) (hd : 4 ≤ d) :
    1 + 2 * (m + d - 1).choose d ≤ m ^ d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd; clear hd
  induction t with
  | zero =>
    have hfac : 24 * (m + 3).choose 4 = (m + 3) * (m + 2) * (m + 1) * m := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 4
      rw [show Nat.factorial 4 = 24 by decide] at h
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h
      rw [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
        show m + 3 - 1 = m + 2 by omega] at h
      linarith [show (m + 3) * (m + 2) * (m + 1) * m =
        m * ((m + 1) * ((m + 2) * ((m + 3) * 1))) by ring]
    have hpoly : 24 + 2 * ((m + 3) * (m + 2) * (m + 1) * m) ≤ 24 * m ^ 4 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      have : 24 * (2 + r) ^ 4 = 24 + 2 * ((2 + r + 3) * (2 + r + 2) * (2 + r + 1) * (2 + r)) +
          (22 * r ^ 4 + 164 * r ^ 3 + 434 * r ^ 2 + 460 * r + 120) := by ring
      omega
    have hmul : 24 * (1 + 2 * (m + 3).choose 4) ≤ 24 * m ^ 4 := by
      rw [show 24 * (1 + 2 * (m + 3).choose 4) = 24 + 2 * (24 * (m + 3).choose 4) by ring, hfac]
      exact hpoly
    simpa [show m + 4 - 1 = m + 3 by omega] using Nat.le_of_mul_le_mul_left hmul (by omega)
  | succ t ih =>
    have hstep := choose_step_le_mul hm (show 1 ≤ 4 + t by omega)
    have h1 : 1 + 2 * (m + (4 + t + 1) - 1).choose (4 + t + 1) ≤
        m * (1 + 2 * (m + (4 + t) - 1).choose (4 + t)) := by
      rw [show m + (4 + t + 1) - 1 = m + (4 + t) by omega]
      calc 1 + 2 * (m + (4 + t)).choose (4 + t + 1)
          ≤ 1 + 2 * (m * (m + (4 + t) - 1).choose (4 + t)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hstep) 1
        _ ≤ m * (1 + 2 * (m + (4 + t) - 1).choose (4 + t)) := by nlinarith
    exact (h1.trans (Nat.mul_le_mul_left m ih)).trans_eq (pow_succ' _ _).symm

private lemma minRate_mod_two_eq {d : ℕ} (hd : 3 ≤ d) {A : (Fin d → Fin 2) → Bool}
    (hA : IsExtremalMultiMatrix A) (i₁ i₂ : Fin d) :
    min (hyperplaneRate A i₁ 0) (hyperplaneRate A i₁ 1) % 2 =
      min (hyperplaneRate A i₂ 0) (hyperplaneRate A i₂ 1) % 2 := by
  have h := hyperplaneRate_mod_two_eq_of_isExtremalMultiMatrix_order_two hd hA
  rcases min_choice (hyperplaneRate A i₁ 0) (hyperplaneRate A i₁ 1) with h1 | h1 <;>
    rcases min_choice (hyperplaneRate A i₂ 0) (hyperplaneRate A i₂ 1) with h2 | h2 <;>
    rw [h1, h2] <;> exact h i₁ i₂ _ _

private lemma isMultiMatrixEquiv_dictator_of_rate_zero {d : ℕ} (hd : 1 ≤ d)
    {A : (Fin d → Fin 2) → Bool} (hA : IsExtremalMultiMatrix A) {i : Fin d} {j₀ : Fin 2}
    (hz : hyperplaneRate A i j₀ = 0) :
    IsMultiMatrixEquiv A (fun α : Fin d → Fin 2 ↦ α ⟨0, hd⟩ == 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let j₁ : Fin 2 := if j₀ = 0 then 1 else 0
  have hcard : (multiSupport A).card = 2 ^ (d - 1) := by
    have : Nonempty (Fin d) := ⟨i₀⟩
    rw [card_multiSupport_eq_chowTotal, BooleanFunction.chowTotal_def,
      BooleanFunction.IsSelfDualBool.card_true_eq (isExtremalMultiMatrix_order_two_iff.mp hA).1,
      Fintype.card_fin]
  have hr1 : hyperplaneRate A i j₁ = (multiHyperplane d 2 i j₁).card := by
    have hs := sum_hyperplaneRate_eq_card_multiSupport A i
    rw [Fin.sum_univ_two, hcard] at hs; rw [card_multiHyperplane]
    rcases fin2_cases j₀ with rfl | rfl <;> dsimp only [j₁] at * <;> simp at * <;> omega
  have heq1 : (Finset.univ.filter fun γ : Fin d → Fin 2 ↦ γ i = j₁ ∧ A γ = true) =
      multiHyperplane d 2 i j₁ :=
    Finset.eq_of_subset_of_card_le
      (fun γ hγ ↦ mem_multiHyperplane_iff.mpr (Finset.mem_filter.mp hγ).2.1)
      (by rw [← hyperplaneRate_def, hr1])
  have hempty0 : (Finset.univ.filter fun γ : Fin d → Fin 2 ↦ γ i = j₀ ∧ A γ = true) = ∅ :=
    Finset.card_eq_zero.mp (by rwa [← hyperplaneRate_def])
  have hAform : ∀ α : Fin d → Fin 2, A α = (α i == j₁) := fun α ↦ by
    by_cases hα : α i = j₁
    · simp [(Finset.mem_filter.mp (heq1 ▸ mem_multiHyperplane_iff.mpr hα)).2.2, hα]
    · have hα0 : α i = j₀ := by
        rcases fin2_cases (α i) with h | h <;> rcases fin2_cases j₀ with rfl | rfl <;>
          dsimp only [j₁] at hα <;> simp_all
      cases hAα : A α
      · simp [hα]
      · exact absurd (hempty0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0, hAα⟩)
          (Finset.notMem_empty α)
  refine ⟨Equiv.swap i₀ i, fun _ ↦ if j₁ = 1 then Equiv.refl (Fin 2) else Equiv.swap 0 1,
    funext fun α ↦ ?_⟩
  rw [hAform α, reindexMultiMatrix_apply]
  change (α i == j₁) = ((if j₁ = 1 then Equiv.refl (Fin 2) else Equiv.swap 0 1)
    (α ((Equiv.swap i₀ i) i₀)) == 1)
  rw [Equiv.swap_apply_left]
  rcases fin2_cases j₁ with hj | hj <;> rcases fin2_cases (α i) with ha | ha <;> simp [hj, ha]

/-- **Improved order-$2$ upper bound**: for every dimension $d \ge 4$, the number of inequivalent
$d$-dimensional extremal matrices of order $2$ is at most $2^{d(d - 3)}$. -/
theorem extremalMatrixClassCount_order_two_le {d : ℕ} (hd : 4 ≤ d) :
    extremalMatrixClassCount d 2 ≤ 2 ^ (d * (d - 3)) := by
  classical
  rw [extremalMatrixClassCount_eq]
  let S := (Finset.univ.filter fun A : (Fin d → Fin 2) → Bool ↦ IsExtremalMultiMatrix A).image
    (Quotient.mk (multiMatrixEquivSetoid d 2))
  let i₀ : Fin d := ⟨0, by omega⟩
  let m : ℕ := 2 ^ (d - 3)
  have hm2 : 2 ≤ m := by
    simpa [m] using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ d - 3)
  have h4m : 4 * m = 2 ^ (d - 1) := by
    dsimp only [m]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  let minRate (A : (Fin d → Fin 2) → Bool) (i : Fin d) : ℕ :=
    min (hyperplaneRate A i 0) (hyperplaneRate A i 1)
  have hsum_extr : ∀ A : (Fin d → Fin 2) → Bool, IsExtremalMultiMatrix A →
      ∀ i : Fin d, hyperplaneRate A i 0 + hyperplaneRate A i 1 = 4 * m := fun A hA i ↦ by
    have : Nonempty (Fin d) := ⟨i₀⟩
    have hs := sum_hyperplaneRate_eq_card_multiSupport A i
    rw [Fin.sum_univ_two, card_multiSupport_eq_chowTotal, BooleanFunction.chowTotal_def,
      BooleanFunction.IsSelfDualBool.card_true_eq (isExtremalMultiMatrix_order_two_iff.mp hA).1,
      Fintype.card_fin, ← h4m] at hs
    exact hs
  have hmin_le : ∀ A : (Fin d → Fin 2) → Bool, IsExtremalMultiMatrix A →
      ∀ i : Fin d, minRate A i ≤ 2 * m := fun A hA i ↦ by
    have := hsum_extr A hA i; dsimp only [minRate]; omega
  let encodeA (A : (Fin d → Fin 2) → Bool) : Option (Bool × Sym (Fin m) d) :=
    if h0 : (∃ i : Fin d, minRate A i = 0) ∨ ¬ IsExtremalMultiMatrix A then none
    else
      some (decide (minRate A i₀ % 2 = 1), ⟨(Finset.univ : Finset (Fin d)).val.map fun i ↦
        if hodd : minRate A i₀ % 2 = 1 then
          ⟨minRate A i / 2, by
            have hA : IsExtremalMultiMatrix A := by tauto
            have := hmin_le A hA i; have := minRate_mod_two_eq (by omega) hA i i₀
            dsimp only [minRate] at *; omega⟩
        else
          ⟨minRate A i / 2 - 1, by
            have hA : IsExtremalMultiMatrix A := by tauto
            have := hmin_le A hA i; have : minRate A i ≠ 0 := fun hz ↦ h0 (.inl ⟨i, hz⟩); omega⟩,
        by simp⟩)
  have hdecode : ∀ A : (Fin d → Fin 2) → Bool, IsExtremalMultiMatrix A →
      ∀ (b : Bool) (s : Sym (Fin m) d), encodeA A = some (b, s) →
      directionalProfile A = s.1.map fun x : Fin m ↦
        let r := if b then 2 * x.1 + 1 else 2 * (x.1 + 1)
        ({r, 4 * m - r} : Multiset ℕ) := by
    intro A hA b s henc
    have hnot0 : ¬ ((∃ i : Fin d, minRate A i = 0) ∨ ¬ IsExtremalMultiMatrix A) := fun h0 ↦ by
      dsimp only [encodeA] at henc; simp only [h0, ↓reduceDIte] at henc
      exact Option.some_ne_none _ henc.symm
    have hnz : ∀ i : Fin d, minRate A i ≠ 0 := fun i hi ↦ hnot0 (.inl ⟨i, hi⟩)
    dsimp only [encodeA] at henc; simp only [hnot0, ↓reduceDIte] at henc
    rcases Prod.mk.inj (Option.some.inj henc) with ⟨hb, hs⟩
    rw [directionalProfile_def, ← hs, Multiset.map_map]; congr 1; funext i; rw [Function.comp_apply]
    have hpar := minRate_mod_two_eq (by omega) hA i i₀
    have hsum := hsum_extr A hA i
    have hr_pair : ((Finset.univ : Finset (Fin 2)).val.map (hyperplaneRate A i)) =
        ({minRate A i, 4 * m - minRate A i} : Multiset ℕ) := by
      rw [show (Finset.univ : Finset (Fin 2)).val = {0, 1} by decide]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      dsimp only [minRate]
      by_cases hle : hyperplaneRate A i 0 ≤ hyperplaneRate A i 1
      · rw [min_eq_left hle, show 4 * m - hyperplaneRate A i 0 = hyperplaneRate A i 1 by omega]
      · rw [min_eq_right (le_of_not_ge hle),
          show 4 * m - hyperplaneRate A i 1 = hyperplaneRate A i 0 by omega]
        exact Multiset.pair_comm _ _
    have hni := hnz i; rw [hr_pair]; dsimp only
    by_cases hodd : minRate A i₀ % 2 = 1
    · have hb' : b = true := by rw [← hb]; exact decide_eq_true hodd
      simp only [hodd, ↓reduceDIte, hb', ↓reduceIte]
      have hrec : minRate A i = 2 * (minRate A i / 2) + 1 := by
        dsimp only [minRate] at hpar hodd hni ⊢; omega
      rw [← hrec]
    · have hb' : b = false := by rw [← hb]; exact decide_eq_false hodd
      simp only [hodd, ↓reduceDIte, hb', Bool.false_eq_true, ↓reduceIte]
      have hrec : minRate A i = 2 * (minRate A i / 2 - 1 + 1) := by
        dsimp only [minRate] at hpar hodd hni ⊢; omega
      rw [← hrec]
  have hinj : Set.InjOn (fun q : Quotient (multiMatrixEquivSetoid d 2) ↦ encodeA q.out)
      (S : Set (Quotient (multiMatrixEquivSetoid d 2))) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₁) with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₂) with ⟨A₂, hA₂, rfl⟩
    let B₁ := (Quotient.mk (multiMatrixEquivSetoid d 2) A₁).out
    let B₂ := (Quotient.mk (multiMatrixEquivSetoid d 2) A₂).out
    have h1 : IsMultiMatrixEquiv B₁ A₁ :=
      (multiMatrixEquivSetoid_r _ _).mp (Quotient.exact (Quotient.out_eq _))
    have h2 : IsMultiMatrixEquiv B₂ A₂ :=
      (multiMatrixEquivSetoid_r _ _).mp (Quotient.exact (Quotient.out_eq _))
    have hE1 : IsExtremalMultiMatrix B₁ :=
      h1.isExtremalMultiMatrix_iff.mpr (Finset.mem_filter.mp hA₁).2
    have hE2 : IsExtremalMultiMatrix B₂ :=
      h2.isExtremalMultiMatrix_iff.mpr (Finset.mem_filter.mp hA₂).2
    change encodeA B₁ = encodeA B₂ at hEq
    cases henc1 : encodeA B₁ with
    | none =>
      have hzero : ∀ (B : (Fin d → Fin 2) → Bool), IsExtremalMultiMatrix B →
          encodeA B = none → IsMultiMatrixEquiv B (fun α ↦ α i₀ == 1) := fun B hE he ↦ by
        have hz : ∃ i : Fin d, minRate B i = 0 := by_contra fun hnot ↦ by
          have hcond : ¬ ((∃ i : Fin d, minRate B i = 0) ∨ ¬ IsExtremalMultiMatrix B) :=
            not_or.mpr ⟨hnot, not_not.mpr hE⟩
          dsimp only [encodeA] at he; simp only [hcond, ↓reduceDIte] at he
          exact Option.some_ne_none _ he
        rcases hz with ⟨i, hi⟩
        rcases (show hyperplaneRate B i 0 = 0 ∨ hyperplaneRate B i 1 = 0 by
          dsimp only [minRate] at hi; omega) with h0 | h1 <;>
          exact isMultiMatrixEquiv_dictator_of_rate_zero (by omega) hE ‹_›
      have hB12 := (hzero B₁ hE1 henc1).trans (hzero B₂ hE2 (hEq.symm.trans henc1)).symm
      exact Quotient.sound ((multiMatrixEquivSetoid_r A₁ A₂).mpr (h1.symm.trans (hB12.trans h2)))
    | some p =>
      rcases p with ⟨b, s⟩
      have hB12 := isMultiMatrixEquiv_of_isThresholdMultiMatrix_of_directionalProfile_eq
        hE1.isThresholdMultiMatrix hE2.isThresholdMultiMatrix
        (by rw [hdecode B₁ hE1 b s henc1, hdecode B₂ hE2 b s (hEq.symm.trans henc1)])
      exact Quotient.sound ((multiMatrixEquivSetoid_r A₁ A₂).mpr (h1.symm.trans (hB12.trans h2)))
  have hcard_S : S.card ≤ 1 + 2 * (m + d - 1).choose d :=
    (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_univ _).trans_eq (by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Sym.card_sym_eq_choose,
        Fintype.card_fin]; omega))
  exact (hcard_S.trans (one_add_two_mul_choose_le_pow hm2 hd)).trans_eq
    (by dsimp only [m]; rw [← pow_mul, mul_comm])

/-- **Sharpness witness at $d = 3$ for the order-$2$ upper bound**: the $3$-variable dictator and
$3$-variable majority yield two inequivalent $3$-dimensional extremal matrices of order $2$,
whereas $2^{3 \cdot (3 - 3)} = 1$. -/
theorem counterexample_order_two_upper_bound_dim_three :
    2 ≤ extremalMatrixClassCount 3 2 ∧
      ¬ (extremalMatrixClassCount 3 2 ≤ 2 ^ (3 * (3 - 3))) := by
  classical
  let A₁ := (boolFunOfOrderTwo 3).symm (BooleanFunction.boolDictator (0 : Fin 3))
  let A₂ := (boolFunOfOrderTwo 3).symm (BooleanFunction.oddMajority 1)
  have hA₁ : IsExtremalMultiMatrix A₁ := by
    rw [isExtremalMultiMatrix_order_two_iff, (boolFunOfOrderTwo 3).apply_symm_apply]
    exact ⟨BooleanFunction.isSelfDualBool_boolDictator 0,
      BooleanFunction.isLinearThreshold_boolDictator 0⟩
  have hA₂ : IsExtremalMultiMatrix A₂ := by
    rw [isExtremalMultiMatrix_order_two_iff, (boolFunOfOrderTwo 3).apply_symm_apply]
    exact ⟨BooleanFunction.isSelfDualBool_oddMajority 1,
      BooleanFunction.isLinearThreshold_oddMajority 1⟩
  let qmk := Quotient.mk (multiMatrixEquivSetoid 3 2)
  have hq_ne : qmk A₁ ≠ qmk A₂ := fun h ↦
    (by decide : directionalProfile A₁ ≠ directionalProfile A₂)
      (((multiMatrixEquivSetoid_r A₁ A₂).mp (Quotient.exact h)).directionalProfile_eq)
  have hge : 2 ≤ extremalMatrixClassCount 3 2 := by
    rw [extremalMatrixClassCount_eq]
    calc 2 = ({qmk A₁, qmk A₂} : Finset _).card := (Finset.card_pair hq_ne).symm
      _ ≤ _ := Finset.card_le_card fun q hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_image.mpr ⟨A₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₁⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨A₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₂⟩, rfl⟩
  exact ⟨hge, by omega⟩

/-! ### 4. Zuev asymptotics transfer and asymptotic conjecture -/

/-- **Asymptotics of order-$2$ extremal matrix classes**:
$\lim_{d \to \infty} d^{-2} \log_2 M(d, 2) = 1$, transferred from Zuev's theorem via the bijection
with self-dual threshold Boolean functions. -/
theorem tendsto_logb_two_extremalMatrixClassCount_order_two_div_sq :
    Filter.Tendsto
      (fun d : ℕ ↦ Real.logb 2 (extremalMatrixClassCount d 2 : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  simp_rw [extremalMatrixClassCount_order_two_eq]
  exact BooleanFunction.tendsto_logb_two_selfDualThresholdClassCount_div_sq

/-- **Asymptotics of order-$2$ threshold matrix classes**:
$\lim_{d \to \infty} d^{-2} \log_2 T(d, 2) = 1$, transferred from Zuev's theorem via the bijection
with linear threshold Boolean functions for $d \ge 1$. -/
theorem tendsto_logb_two_thresholdMatrixClassCount_order_two_div_sq :
    Filter.Tendsto
      (fun d : ℕ ↦ Real.logb 2 (thresholdMatrixClassCount d 2 : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  refine BooleanFunction.tendsto_logb_two_thresholdClassCount_div_sq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  rw [thresholdMatrixClassCount_order_two_eq hd]

/-- **Asymptotic Extremal–Threshold Conjecture** (Taranenko, `arXiv:2210.12405v1`): for every fixed
order $n \ge 1$, there exists a constant $c = c(n) \in \mathbb{R}$ such that both
$d^{-2} \log_2 M(d, n)$ and $d^{-2} \log_2 T(d, n)$ converge to $c$ as $d \to \infty$. -/
def AsymptoticExtremalThresholdConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ,
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (extremalMatrixClassCount d n : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds c) ∧
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (thresholdMatrixClassCount d n : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds c)

/-- Definitional unfolding of `AsymptoticExtremalThresholdConjecture`. -/
lemma asymptoticExtremalThresholdConjecture_def :
    AsymptoticExtremalThresholdConjecture = (∀ n : ℕ, 1 ≤ n → ∃ c : ℝ,
      Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (extremalMatrixClassCount d n : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (thresholdMatrixClassCount d n : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds c)) := rfl

/-- Logical characterization of `AsymptoticExtremalThresholdConjecture`. -/
lemma asymptoticExtremalThresholdConjecture_iff :
    AsymptoticExtremalThresholdConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ,
      Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (extremalMatrixClassCount d n : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (thresholdMatrixClassCount d n : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds c) := Iff.rfl

/-- Common quadratic base-$2$ logarithmic asymptotics ($c = 1$) of $M(d, 2)$ and $T(d, 2)$ at
order $n = 2$. -/
theorem common_asymptotics_classCount_order_two :
    ∃ c : ℝ,
      Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (extremalMatrixClassCount d 2 : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (thresholdMatrixClassCount d 2 : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  ⟨1, tendsto_logb_two_extremalMatrixClassCount_order_two_div_sq,
    tendsto_logb_two_thresholdMatrixClassCount_order_two_div_sq⟩

/-! ### 5. Two-dimensional extremal matrices (König–Hall–Egerváry) -/

/-- Two-dimensional multi-index $(r, c) : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, n$ with row index
$r$ and column index $c$. -/
def pairIdx {n : ℕ} (r c : Fin n) : Fin 2 → Fin n := fun k ↦ if k = 0 then r else c

/-- Definitional unfolding of `pairIdx`. -/
lemma pairIdx_def {n : ℕ} (r c : Fin n) : pairIdx r c = fun k ↦ if k = 0 then r else c := rfl

/-- Row projection of `pairIdx`. -/
@[simp, grind =] lemma pairIdx_zero {n : ℕ} (r c : Fin n) : pairIdx r c 0 = r := rfl

/-- Column projection of `pairIdx`. -/
@[simp, grind =] lemma pairIdx_one {n : ℕ} (r c : Fin n) : pairIdx r c 1 = c := rfl

/-- Eta expansion for $2$-dimensional multi-indices via `pairIdx`. -/
@[simp] lemma pairIdx_eta {n : ℕ} (α : Fin 2 → Fin n) : pairIdx (α 0) (α 1) = α := by
  funext k; fin_cases k <;> rfl

/-- Equality characterization for `pairIdx`. -/
@[simp] lemma pairIdx_eq_iff {n : ℕ} {r₁ c₁ r₂ c₂ : Fin n} :
    pairIdx r₁ c₁ = pairIdx r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨hr, hc⟩ ↦ by rw [hr, hc]⟩

private lemma not_exists_isPolydiagonal_of_zero_block {n : ℕ} {A : (Fin 2 → Fin n) → Bool}
    {R C : Finset (Fin n)} (hcard : n + 1 ≤ R.card + C.card)
    (hzero : ∀ α : Fin 2 → Fin n, α 0 ∈ R → α 1 ∈ C → A α = false) :
    ¬ ∃ K, IsPolydiagonal A K := by
  rintro ⟨K, hK⟩
  have hwt : polyplexWeight K = (n : ℝ) :=
    ((isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq (by omega : 1 ≤ 2)).mp hK).2
  obtain ⟨hK_nn, hK0, hKhyp⟩ := isPolydiagonal_iff.mp hK
  have hpt : ∀ α : Fin 2 → Fin n,
      (if α 0 ∈ R then K α else 0) + (if α 1 ∈ C then K α else 0) ≤ K α := fun α ↦ by
    by_cases hR : α 0 ∈ R <;> by_cases hC : α 1 ∈ C <;>
      simp [hR, hC, hK_nn α, fun hR' hC' ↦ hK0 α (hzero α hR' hC')]
  have hsum_dir : ∀ (dir : Fin 2) (U : Finset (Fin n)),
      ∑ α : Fin 2 → Fin n, (if α dir ∈ U then K α else 0) = (U.card : ℝ) := fun dir U ↦ by
    rw [← sum_multiHyperplane dir]
    have hinner : ∀ u : Fin n,
        (∑ α ∈ multiHyperplane 2 n dir u, if α dir ∈ U then K α else 0) =
          if u ∈ U then 1 else 0 := fun u ↦ by
      rw [Finset.sum_congr rfl fun α hα ↦ by rw [mem_multiHyperplane_iff.mp hα]]
      by_cases hu : u ∈ U <;> simp [hu, hKhyp dir u]
    simp_rw [hinner]; simp
  have hle : (R.card : ℝ) + (C.card : ℝ) ≤ (n : ℝ) := by
    rw [← hsum_dir 0 R, ← hsum_dir 1 C, ← Finset.sum_add_distrib, ← hwt, polyplexWeight_def]
    exact Finset.sum_le_sum fun α _ ↦ hpt α
  have hcardR : (n : ℝ) + 1 ≤ (R.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hcard
  linarith

private lemma isPolydiagonal_of_perm {n : ℕ} {A : (Fin 2 → Fin n) → Bool} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ r : Fin n, A (pairIdx r (σ r)) = true) :
    IsPolydiagonal A (fun α ↦ if α 1 = σ (α 0) then 1 else 0) := by
  refine isPolydiagonal_iff.mpr ⟨fun α ↦ by split_ifs <;> norm_num, fun α hα ↦ ?_, fun i j ↦ ?_⟩
  · split_ifs with h
    · exfalso; have hT := hσ (α 0); rw [← h, pairIdx_eta] at hT
      exact Bool.false_ne_true (hα.symm.trans hT)
    · rfl
  · rcases fin2_cases i with rfl | rfl
    · refine (Finset.sum_eq_single (pairIdx j (σ j)) (fun α hα hne ↦ ?_)
        (fun habs ↦ absurd (mem_multiHyperplane_iff.mpr (pairIdx_zero j (σ j))) habs)).trans
          (by simp)
      rw [mem_multiHyperplane_iff] at hα
      simp [show α 1 ≠ σ (α 0) from fun h ↦ hne (by rw [← pairIdx_eta α, h, hα])]
    · refine (Finset.sum_eq_single (pairIdx (σ.symm j) j) (fun α hα hne ↦ ?_)
        (fun habs ↦ absurd (mem_multiHyperplane_iff.mpr (pairIdx_one (σ.symm j) j)) habs)).trans
          (by simp)
      rw [mem_multiHyperplane_iff] at hα
      simp [show α 1 ≠ σ (α 0) from fun h ↦ hne (by
        rw [← pairIdx_eta α, show α 0 = σ.symm j by rw [← hα, h, Equiv.symm_apply_apply], hα])]

/-- **König–Hall–Egerváry characterization of $2$-dimensional extremal matrices**: a
$2$-dimensional $(0,1)$-matrix $A$ of order $n$ is extremal if and only if its zero entries form an
$R \times C$ rectangular submatrix with $|R| + |C| = n + 1$. -/
theorem isExtremalMultiMatrix_dim_two_iff_exists_zero_submatrix {n : ℕ}
    (A : (Fin 2 → Fin n) → Bool) :
    IsExtremalMultiMatrix A ↔
      ∃ (R C : Finset (Fin n)), R.card + C.card = n + 1 ∧
        ∀ α : Fin 2 → Fin n, A α = false ↔ α 0 ∈ R ∧ α 1 ∈ C := by
  classical
  refine ⟨fun hA ↦ ?_, ?_⟩
  · let nbr : Fin n → Finset (Fin n) := fun r ↦ Finset.univ.filter fun c ↦ A (pairIdx r c) = true
    have hno_inj : ¬ ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ r, f r ∈ nbr r := by
      rintro ⟨f, hfinj, hfnbr⟩
      exact hA.1 ⟨_, isPolydiagonal_of_perm
        (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj))
        fun r ↦ (Finset.mem_filter.mp (hfnbr r)).2⟩
    have hnot_hall : ¬ ∀ s : Finset (Fin n), s.card ≤ (s.biUnion nbr).card := fun hall ↦
      hno_inj ((Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall)
    push Not at hnot_hall; rcases hnot_hall with ⟨R, hR⟩
    let C₀ : Finset (Fin n) := (R.biUnion nbr)ᶜ
    have hC₀_card : (R.biUnion nbr).card + C₀.card = n := by
      dsimp only [C₀]; rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.add_sub_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hR_le : R.card ≤ n := (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)
    obtain ⟨C, hCC₀, hCcard⟩ := Finset.exists_subset_card_eq (s := C₀) (n := n + 1 - R.card)
      (by omega)
    have hRC_sum : R.card + C.card = n + 1 := by omega
    have hzero : ∀ α : Fin 2 → Fin n, α 0 ∈ R → α 1 ∈ C → A α = false := fun α hα0 hα1 ↦ by
      have hnot : α 1 ∉ nbr (α 0) := fun hm ↦
        Finset.mem_compl.mp (hCC₀ hα1) (Finset.mem_biUnion.mpr ⟨α 0, hα0, hm⟩)
      simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and, pairIdx_eta] at hnot
      exact Bool.eq_false_iff.mpr hnot
    refine ⟨R, C, hRC_sum, fun α ↦ ⟨fun hα ↦ ?_, fun ⟨hα0, hα1⟩ ↦ hzero α hα0 hα1⟩⟩
    by_contra hnot
    refine not_exists_isPolydiagonal_of_zero_block hRC_sum.ge (fun γ hγ0 hγ1 ↦ ?_) (hA.2 α hα)
    rw [Function.update_of_ne (fun h ↦ hnot (by rw [← h]; exact ⟨hγ0, hγ1⟩))]
    exact hzero γ hγ0 hγ1
  · rintro ⟨R, C, hRC, hA⟩
    refine ⟨not_exists_isPolydiagonal_of_zero_block hRC.ge fun α h0 h1 ↦ (hA α).mpr ⟨h0, h1⟩,
      fun β hβ ↦ ?_⟩
    obtain ⟨hr0, hc0⟩ := (hA β).mp hβ
    have hR_le : R.card ≤ n := (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)
    have hC_le : C.card ≤ n := (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
    let e₁ : ↥(R.erase (β 0)) ≃ ↥(Cᶜ : Finset (Fin n)) := Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, Finset.card_erase_of_mem hr0, Finset.card_compl,
        Fintype.card_fin]; omega)
    let e₂ : ↥(Rᶜ : Finset (Fin n)) ≃ ↥(C.erase (β 1)) := Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, Finset.card_erase_of_mem hc0, Finset.card_compl,
        Fintype.card_fin]; omega)
    let f : Fin n → Fin n := fun r ↦
      if h0 : r = β 0 then β 1
      else if hR : r ∈ R then (e₁ ⟨r, Finset.mem_erase.mpr ⟨h0, hR⟩⟩).1
      else (e₂ ⟨r, Finset.mem_compl.mpr hR⟩).1
    have hfinj : Function.Injective f := fun r₁ r₂ hEq ↦ by
      dsimp only [f] at hEq
      by_cases h10 : r₁ = β 0 <;> by_cases h20 : r₂ = β 0
      · exact h10.trans h20.symm
      · simp only [h10, h20, ↓reduceDIte] at hEq; split_ifs at hEq with h2R
        · exact absurd hc0 (Finset.mem_compl.mp (hEq ▸ (e₁ _).2))
        · exact absurd hEq.symm (Finset.mem_erase.mp (e₂ _).2).1
      · simp only [h10, h20, ↓reduceDIte] at hEq; split_ifs at hEq with h1R
        · exact absurd hc0 (Finset.mem_compl.mp (hEq.symm ▸ (e₁ _).2))
        · exact absurd hEq (Finset.mem_erase.mp (e₂ _).2).1
      · simp only [h10, h20, ↓reduceDIte] at hEq
        by_cases h1R : r₁ ∈ R <;> by_cases h2R : r₂ ∈ R <;>
          simp only [h1R, h2R, ↓reduceDIte] at hEq
        · exact congrArg Subtype.val (e₁.injective (Subtype.ext hEq))
        · exact absurd (Finset.mem_of_mem_erase (e₂ _).2) (Finset.mem_compl.mp (hEq ▸ (e₁ _).2))
        · exact absurd (Finset.mem_of_mem_erase (e₂ _).2)
            (Finset.mem_compl.mp (hEq.symm ▸ (e₁ _).2))
        · exact congrArg Subtype.val (e₂.injective (Subtype.ext hEq))
    refine ⟨_, isPolydiagonal_of_perm
      (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)) fun r ↦ ?_⟩
    change Function.update A β true (pairIdx r (f r)) = true; dsimp only [f]
    by_cases h0 : r = β 0
    · subst h0; simp [pairIdx_eta]
    · by_cases hR : r ∈ R <;> simp only [h0, hR, ↓reduceDIte] <;>
        rw [Function.update_of_ne (fun h ↦ h0 (congrFun h 0))]
      · cases hT : A (pairIdx r (e₁ ⟨r, Finset.mem_erase.mpr ⟨h0, hR⟩⟩).1)
        · exact absurd ((hA _).mp hT).2 (Finset.mem_compl.mp (e₁ _).2)
        · rfl
      · cases hT : A (pairIdx r (e₂ ⟨r, Finset.mem_compl.mpr hR⟩).1)
        · exact absurd ((hA _).mp hT).1 hR
        · rfl

private lemma exists_perm_maps_finset {n : ℕ} (S T : Finset (Fin n)) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x : Fin n, σ x ∈ T ↔ x ∈ S := by
  classical
  let e₁ : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : ↥(Sᶜ : Finset (Fin n)) ≃ ↥(Tᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp [hcard])
  let f : Fin n → Fin n := fun x ↦
    if hx : x ∈ S then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hfinj : Function.Injective f := fun x y hEq ↦ by
    dsimp only [f] at hEq
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val (e₁.injective (Subtype.ext hEq))
    · exact absurd (e₁ ⟨x, hx⟩).2 (Finset.mem_compl.mp (hEq ▸ (e₂ _).2))
    · exact absurd (e₁ ⟨y, hy⟩).2 (Finset.mem_compl.mp (hEq.symm ▸ (e₂ _).2))
    · exact congrArg Subtype.val (e₂.injective (Subtype.ext hEq))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun x ↦ ?_⟩
  change f x ∈ T ↔ x ∈ S; dsimp only [f]
  by_cases hx : x ∈ S
  · simp [hx, (e₁ ⟨x, hx⟩).2]
  · simp [hx, Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2]

private lemma card_fin_filter_lt {n s : ℕ} (hs : s ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ x.1 < s).card = s :=
  Eq.trans (Finset.card_bij
      (s := Finset.univ.filter fun x : Fin n ↦ x.1 < s) (t := (Finset.univ : Finset (Fin s)))
      (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin s → ℕ) h))
      (fun y _ ↦ ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩))
    (Finset.card_fin s)

/-- **Exact count of $2$-dimensional extremal matrix classes**: for every order $n \in \mathbb{N}$,
there are exactly $\lfloor (n + 1) / 2 \rfloor$ inequivalent $2$-dimensional extremal matrices of
order $n$. -/
theorem extremalMatrixClassCount_dim_two (n : ℕ) :
    extremalMatrixClassCount 2 n = (n + 1) / 2 := by
  classical
  rw [extremalMatrixClassCount_eq]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let canon (k : Fin ((n + 1) / 2)) : (Fin 2 → Fin n) → Bool :=
    fun α ↦ decide (¬ ((α 0).1 < k.1 + 1 ∧ (α 1).1 < n + 1 - (k.1 + 1)))
  have hcanon_extr : ∀ k : Fin ((n + 1) / 2), IsExtremalMultiMatrix (canon k) := fun k ↦ by
    rw [isExtremalMultiMatrix_dim_two_iff_exists_zero_submatrix]
    refine ⟨Finset.univ.filter (·.1 < k.1 + 1), Finset.univ.filter (·.1 < n + 1 - (k.1 + 1)),
      by rw [card_fin_filter_lt (by omega), card_fin_filter_lt (by omega)]; omega, fun α ↦ by
        simp only [canon, decide_eq_false_iff_not, not_not, Finset.mem_filter,
          Finset.mem_univ, true_and]⟩
  have hcanon_zeros : ∀ k : Fin ((n + 1) / 2),
      (Finset.univ.filter fun α : Fin 2 → Fin n ↦ canon k α = false).card =
        (k.1 + 1) * (n + 1 - (k.1 + 1)) := fun k ↦ by
    let R := Finset.univ.filter fun r : Fin n ↦ r.1 < k.1 + 1
    let C := Finset.univ.filter fun c : Fin n ↦ c.1 < n + 1 - (k.1 + 1)
    have hbij : (Finset.univ.filter fun α : Fin 2 → Fin n ↦ canon k α = false).card =
        (R ×ˢ C).card :=
      Finset.card_bij (fun α _ ↦ (α 0, α 1))
        (fun α hα ↦ by
          have h := (Finset.mem_filter.mp hα).2
          simp only [canon, decide_eq_false_iff_not, not_not] at h
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
        (fun α₁ _ α₂ _ h ↦ by
          rcases Prod.mk.inj h with ⟨h0, h1⟩; rw [← pairIdx_eta α₁, ← pairIdx_eta α₂, h0, h1])
        (fun p hp ↦ ⟨pairIdx p.1 p.2, by
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, canon, decide_eq_false_iff_not,
            not_not, pairIdx_zero, pairIdx_one]
          exact ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩, rfl⟩)
    rw [hbij, Finset.card_product, card_fin_filter_lt (by omega), card_fin_filter_lt (by omega)]
  symm; rw [← Finset.card_fin ((n + 1) / 2)]
  refine Finset.card_bij (fun k _ ↦ Quotient.mk (multiMatrixEquivSetoid 2 n) (canon k))
    (fun k _ ↦ Finset.mem_image.mpr ⟨canon k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcanon_extr k⟩, rfl⟩)
    (fun k₁ _ k₂ _ hEq ↦ ?_) (fun q hq ↦ ?_)
  · have hsupp := card_multiSupport_eq_of_isMultiMatrixEquiv
      ((multiMatrixEquivSetoid_r _ _).mp (Quotient.exact hEq))
    have htot : ∀ A : (Fin 2 → Fin n) → Bool,
        (multiSupport A).card + (Finset.univ.filter fun α ↦ A α = false).card = n ^ 2 := fun A ↦ by
      rw [multiSupport_def,
        show (Finset.univ.filter fun α : Fin 2 → Fin n ↦ A α = false) =
          Finset.univ.filter fun α ↦ ¬ A α = true from by ext α; simp,
        Finset.card_filter_add_card_filter_not]; simp
    have hz1 := htot (canon k₁); have hz2 := htot (canon k₂)
    rw [hcanon_zeros k₁] at hz1; rw [hcanon_zeros k₂] at hz2
    have hprod : (k₁.1 + 1) * (n + 1 - (k₁.1 + 1)) = (k₂.1 + 1) * (n + 1 - (k₂.1 + 1)) := by omega
    have hle1 : 2 * (k₁.1 + 1) ≤ n + 1 := by omega
    have hle2 : 2 * (k₂.1 + 1) ≤ n + 1 := by omega
    refine Fin.ext (by_contra fun hne ↦ ?_)
    have hmono : ∀ a b : ℕ, a < b → 2 * b ≤ n + 1 → a * (n + 1 - a) < b * (n + 1 - b) :=
      fun a b hab hb ↦ by zify [show a ≤ n + 1 by omega, show b ≤ n + 1 by omega]; nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hprod (ne_of_lt (hmono _ _ (by omega) hle2))
    · exact absurd hprod.symm (ne_of_lt (hmono _ _ (by omega) hle1))
  · rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩
    obtain ⟨R, C, hRC, hA0⟩ :=
      (isExtremalMultiMatrix_dim_two_iff_exists_zero_submatrix A).mp (Finset.mem_filter.mp hA).2
    have hR_le : R.card ≤ n := (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)
    have hC_le : C.card ≤ n := (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
    let s := min R.card C.card
    let k : Fin ((n + 1) / 2) := ⟨s - 1, by dsimp only [s]; omega⟩
    refine ⟨k, Finset.mem_univ k, Quotient.sound ((multiMatrixEquivSetoid_r _ _).mpr
      (IsMultiMatrixEquiv.symm ?_))⟩
    let R₀ := Finset.univ.filter fun r : Fin n ↦ r.1 < k.1 + 1
    let C₀ := Finset.univ.filter fun c : Fin n ↦ c.1 < n + 1 - (k.1 + 1)
    have hR₀_card : R₀.card = s := by
      dsimp only [R₀, k]; rw [show s - 1 + 1 = s by dsimp only [s]; omega,
        card_fin_filter_lt (by dsimp only [s]; omega)]
    have hC₀_card : C₀.card = n + 1 - s := by
      dsimp only [C₀, k]; rw [show s - 1 + 1 = s by dsimp only [s]; omega,
        card_fin_filter_lt (by dsimp only [s]; omega)]
    by_cases hle : R.card ≤ C.card
    · have hsR : s = R.card := min_eq_left hle
      obtain ⟨σ₀, hσ₀⟩ := exists_perm_maps_finset R R₀ (by omega)
      obtain ⟨σ₁, hσ₁⟩ := exists_perm_maps_finset C C₀ (by omega)
      refine ⟨Equiv.refl (Fin 2), fun i ↦ if i = 0 then σ₀ else σ₁, funext fun α ↦ ?_⟩
      rw [reindexMultiMatrix_apply]; refine bool_eq_of_eq_false_iff ?_
      rw [hA0 α]; simp only [canon, decide_eq_false_iff_not, not_not, ↓reduceIte, h10]
      have h0 := hσ₀ (α 0); have h1 := hσ₁ (α 1)
      simp only [R₀, C₀, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      exact ⟨fun ⟨a, b⟩ ↦ ⟨h0.mpr a, h1.mpr b⟩, fun ⟨a, b⟩ ↦ ⟨h0.mp a, h1.mp b⟩⟩
    · have hsC : s = C.card := min_eq_right (le_of_not_ge hle)
      obtain ⟨σ₀, hσ₀⟩ := exists_perm_maps_finset C R₀ (by omega)
      obtain ⟨σ₁, hσ₁⟩ := exists_perm_maps_finset R C₀ (by omega)
      refine ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then σ₀ else σ₁, funext fun α ↦ ?_⟩
      rw [reindexMultiMatrix_apply]; refine bool_eq_of_eq_false_iff ?_
      rw [hA0 α]; simp only [canon, decide_eq_false_iff_not, not_not, ↓reduceIte, h10,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      have h0 := hσ₀ (α 1); have h1 := hσ₁ (α 0)
      simp only [R₀, C₀, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      exact ⟨fun ⟨a, b⟩ ↦ ⟨h0.mpr b, h1.mpr a⟩, fun ⟨a, b⟩ ↦ ⟨h1.mp b, h0.mp a⟩⟩

/-! ### 6. Stepped matrices and staircase walks (Section 2.2, lines 289–305) -/

/-- A $2$-dimensional $(0,1)$-matrix $A$ of order $n$ is stepped if for all $j < i$, the support
of row $i$ is contained in the support of row $j$ and the support of column $i$ is contained in the
support of column $j$. -/
def IsSteppedMatrix {n : ℕ} (A : (Fin 2 → Fin n) → Bool) : Prop :=
  (∀ i j : Fin n, j < i → ∀ c : Fin n, A (pairIdx i c) = true → A (pairIdx j c) = true) ∧
    (∀ i j : Fin n, j < i → ∀ r : Fin n, A (pairIdx r i) = true → A (pairIdx r j) = true)

/-- Definitional unfolding of `IsSteppedMatrix`. -/
lemma isSteppedMatrix_def {n : ℕ} (A : (Fin 2 → Fin n) → Bool) :
    IsSteppedMatrix A =
      ((∀ i j : Fin n, j < i → ∀ c : Fin n, A (pairIdx i c) = true → A (pairIdx j c) = true) ∧
        (∀ i j : Fin n, j < i → ∀ r : Fin n, A (pairIdx r i) = true → A (pairIdx r j) = true)) :=
  rfl

/-- Logical characterization of `IsSteppedMatrix`. -/
@[simp, grind =] lemma isSteppedMatrix_iff {n : ℕ} {A : (Fin 2 → Fin n) → Bool} :
    IsSteppedMatrix A ↔
      (∀ i j : Fin n, j < i → ∀ c : Fin n, A (pairIdx i c) = true → A (pairIdx j c) = true) ∧
        (∀ i j : Fin n, j < i → ∀ r : Fin n, A (pairIdx r i) = true → A (pairIdx r j) = true) :=
  Iff.rfl

/-- Computable decidability of `IsSteppedMatrix`. -/
instance instDecidableIsSteppedMatrix {n : ℕ} (A : (Fin 2 → Fin n) → Bool) :
    Decidable (IsSteppedMatrix A) :=
  show Decidable
    ((∀ i j : Fin n, j < i → ∀ c : Fin n, A (pairIdx i c) = true → A (pairIdx j c) = true) ∧
      (∀ i j : Fin n, j < i → ∀ r : Fin n, A (pairIdx r i) = true → A (pairIdx r j) = true)) from
    inferInstance

private lemma hyperplaneRate_dim_two_zero {n : ℕ} (A : (Fin 2 → Fin n) → Bool) (r : Fin n) :
    hyperplaneRate A 0 r = (Finset.univ.filter fun c : Fin n ↦ A (pairIdx r c) = true).card := by
  rw [hyperplaneRate_def]
  refine Finset.card_bij (fun α _ ↦ α 1) (fun α hα ↦ ?_) (fun α₁ h₁ α₂ h₂ hEq ↦ ?_)
    (fun c hc ↦ ⟨pairIdx r c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
      (Finset.mem_filter.mp hc).2⟩, rfl⟩)
  · obtain ⟨h0, hT⟩ := (Finset.mem_filter.mp hα).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← h0, pairIdx_eta]⟩
  · rw [← pairIdx_eta α₁, ← pairIdx_eta α₂, (Finset.mem_filter.mp h₁).2.1,
      (Finset.mem_filter.mp h₂).2.1, hEq]

private lemma isSteppedMatrix_apply_eq_true_iff {n : ℕ} {A : (Fin 2 → Fin n) → Bool}
    (hA : IsSteppedMatrix A) (r c : Fin n) :
    A (pairIdx r c) = true ↔ c.1 < hyperplaneRate A 0 r := by
  rw [hyperplaneRate_dim_two_zero]
  let S := Finset.univ.filter fun j : Fin n ↦ A (pairIdx r j) = true
  change A (pairIdx r c) = true ↔ c.1 < S.card
  refine ⟨fun hT ↦ ?_, fun hlt ↦ by_contra fun hnot ↦ ?_⟩
  · have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < c.1 + 1) ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2) with hEq | hlt'
        · exact (Fin.ext hEq).symm ▸ hT
        · exact hA.2 c j hlt' r hT⟩
    have := (card_fin_filter_lt (n := n) (s := c.1 + 1) (by omega)).symm.le.trans
      (Finset.card_le_card hsub)
    omega
  · have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ j.1 < c.1 := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by_contra fun hge ↦ by
        push Not at hge
        rcases eq_or_lt_of_le hge with hEq | hlt'
        · exact hnot ((Fin.ext hEq) ▸ (Finset.mem_filter.mp hj).2)
        · exact hnot (hA.2 j c hlt' r (Finset.mem_filter.mp hj).2)⟩
    have := (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt (by omega))
    omega

private lemma antitone_hyperplaneRate_of_isSteppedMatrix {n : ℕ} {A : (Fin 2 → Fin n) → Bool}
    (hA : IsSteppedMatrix A) : Antitone (hyperplaneRate A 0) := fun r₁ r₂ hle ↦ by
  rw [hyperplaneRate_dim_two_zero, hyperplaneRate_dim_two_zero]
  refine Finset.card_le_card fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact (Finset.mem_filter.mp hc).2
  · exact hA.1 r₂ r₁ hlt c (Finset.mem_filter.mp hc).2

private lemma isThresholdMultiMatrix_of_isSteppedMatrix {n : ℕ} {A : (Fin 2 → Fin n) → Bool}
    (hA : IsSteppedMatrix A) : IsThresholdMultiMatrix A := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let V : Finset ℕ := (Finset.univ.image (hyperplaneRate A 0)).filter (0 < ·)
  let k : ℕ := V.card
  let Λ : Fin 2 → Fin n → ℝ := fun i j ↦
    if i = 0 then ((V.filter (· ≤ hyperplaneRate A 0 j)).card : ℝ) / ((k : ℝ) + 1)
    else ((V.filter (j.1 < ·)).card : ℝ) / ((k : ℝ) + 1)
  refine isThresholdMultiMatrix_iff.mpr ⟨Λ, fun i j ↦ by dsimp only [Λ]; split_ifs <;> positivity,
    funext fun α ↦ ?_⟩
  rw [Bool.eq_iff_iff, ← pairIdx_eta α, isSteppedMatrix_apply_eq_true_iff hA,
    multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def, Fin.sum_univ_two]
  simp only [pairIdx_zero, pairIdx_one, Λ, ↓reduceIte, h10]
  rw [← add_div, one_le_div (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  let Ar := V.filter (· ≤ hyperplaneRate A 0 (α 0))
  let Bc := V.filter ((α 1).1 < ·)
  change (α 1).1 < hyperplaneRate A 0 (α 0) ↔ (k : ℝ) + 1 ≤ (Ar.card : ℝ) + (Bc.card : ℝ)
  norm_cast
  refine ⟨fun hlt ↦ ?_, fun hge ↦ by_contra fun hle ↦ ?_⟩
  · have hrV : hyperplaneRate A 0 (α 0) ∈ V :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨α 0, Finset.mem_univ _, rfl⟩, by omega⟩
    have hunion : Ar ∪ Bc = V := by
      ext v; simp only [Ar, Bc, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ by
        by_cases hle : v ≤ hyperplaneRate A 0 (α 0)
        · exact .inl ⟨hv, hle⟩
        · exact .inr ⟨hv, by omega⟩⟩
    have hcard_ie := Finset.card_union_add_card_inter Ar Bc
    have hpos : 1 ≤ (Ar ∩ Bc).card := Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hrV, le_rfl⟩, Finset.mem_filter.mpr ⟨hrV, hlt⟩⟩⟩
    rw [hunion] at hcard_ie; dsimp only [k]; omega
  · push Not at hle
    have hdisj : Disjoint Ar Bc := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      have := (Finset.mem_filter.mp hvA).2; have := (Finset.mem_filter.mp hvB).2; omega
    have hcard_le : Ar.card + Bc.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    omega

/-- **Stepped-matrix characterization of $2$-dimensional threshold matrices**: a $2$-dimensional
$(0,1)$-matrix $A$ of order $n$ is threshold if and only if it is equivalent to a stepped
matrix. -/
theorem isThresholdMultiMatrix_dim_two_iff_exists_isSteppedMatrix {n : ℕ}
    (A : (Fin 2 → Fin n) → Bool) :
    IsThresholdMultiMatrix A ↔ ∃ B, IsMultiMatrixEquiv A B ∧ IsSteppedMatrix B := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨fun hA ↦ ?_, fun ⟨B, hAB, hB⟩ ↦
    hAB.isThresholdMultiMatrix_iff.mpr (isThresholdMultiMatrix_of_isSteppedMatrix hB)⟩
  obtain ⟨Λ, _, hAΛ⟩ := isThresholdMultiMatrix_iff.mp hA
  let σ₀ := Tuple.sortDesc (Λ 0); let σ₁ := Tuple.sortDesc (Λ 1)
  let B := reindexMultiMatrix (Equiv.refl (Fin 2)) (fun i ↦ if i = 0 then σ₀ else σ₁) A
  refine ⟨B, IsMultiMatrixEquiv.symm ⟨Equiv.refl (Fin 2), fun i ↦ if i = 0 then σ₀ else σ₁, rfl⟩,
    ⟨fun i j hji c hT ↦ ?_, fun i j hji r hT ↦ ?_⟩⟩ <;>
    simp only [B, reindexMultiMatrix_apply, hAΛ, multiMatrixOfWeights_apply_eq_true_iff,
      coverEntryWeight_def, Fin.sum_univ_two, Equiv.refl_apply, ↓reduceIte, h10,
      pairIdx_zero, pairIdx_one] at hT ⊢
  · have hle : Λ 0 (σ₀ i) ≤ Λ 0 (σ₀ j) := Tuple.antitone_sortDesc (Λ 0) hji.le
    linarith
  · have hle : Λ 1 (σ₁ i) ≤ Λ 1 (σ₁ j) := Tuple.antitone_sortDesc (Λ 1) hji.le
    linarith

private lemma eq_of_antitone_of_val_map_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : Antitone f) (hg : Antitone g)
    (hmap : (Finset.univ : Finset (Fin n)).val.map f = (Finset.univ : Finset (Fin n)).val.map g) :
    f = g := by
  have hprefix : ∀ (h : Fin n → ℕ), Antitone h → ∀ (i : Fin n) (t : ℕ),
      t ≤ h i ↔ i.1 < (Finset.univ.filter fun j : Fin n ↦ t ≤ h j).card := fun h hh i t ↦ by
    refine ⟨fun hti ↦ ?_, fun hlt ↦ by_contra fun hnot ↦ ?_⟩
    · have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 + 1) ⊆
          Finset.univ.filter fun j : Fin n ↦ t ≤ h j := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          hti.trans (hh (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))⟩
      have := (card_fin_filter_lt (n := n) (s := i.1 + 1) (by omega)).symm.le.trans
        (Finset.card_le_card hsub)
      omega
    · have hsub : (Finset.univ.filter fun j : Fin n ↦ t ≤ h j) ⊆
          Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by_contra fun hge ↦ by
          push Not at hge; exact hnot ((Finset.mem_filter.mp hj).2.trans (hh hge))⟩
      have := (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt (by omega))
      omega
  have hcount : ∀ t : ℕ, (Finset.univ.filter fun j : Fin n ↦ t ≤ f j).card =
      (Finset.univ.filter fun j : Fin n ↦ t ≤ g j).card := fun t ↦ by
    have h1 : ∀ h : Fin n → ℕ, (Finset.univ.filter fun j : Fin n ↦ t ≤ h j).card =
        ((Finset.univ : Finset (Fin n)).val.map h).countP (t ≤ ·) := fun h ↦ by
      rw [Multiset.countP_eq_card_filter, Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1 f, h1 g, hmap]
  funext i
  exact le_antisymm
    ((hprefix g hg i (f i)).mpr (by rw [← hcount]; exact (hprefix f hf i (f i)).mp le_rfl))
    ((hprefix f hf i (g i)).mpr (by rw [hcount]; exact (hprefix g hg i (g i)).mp le_rfl))

private lemma eq_of_isSteppedMatrix_of_row_val_map_eq {n : ℕ} {A B : (Fin 2 → Fin n) → Bool}
    (hA : IsSteppedMatrix A) (hB : IsSteppedMatrix B)
    (hmap : (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate A 0) =
      (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate B 0)) : A = B := by
  have hrate := eq_of_antitone_of_val_map_eq (antitone_hyperplaneRate_of_isSteppedMatrix hA)
    (antitone_hyperplaneRate_of_isSteppedMatrix hB) hmap
  funext α
  rw [← pairIdx_eta α, Bool.eq_iff_iff, isSteppedMatrix_apply_eq_true_iff hA,
    isSteppedMatrix_apply_eq_true_iff hB, hrate]

/-- **Exact count of $n \times n$ stepped matrices**: stepped $n \times n$ $(0,1)$-matrices are in
bijection with weakly decreasing row-rate profiles of length $n$ in $\{0, \dots, n\}$ (staircase
walks from $(0,0)$ to $(n,n)$), giving cardinality $\binom{2n}{n}$. -/
theorem card_isSteppedMatrix (n : ℕ) :
    (Finset.univ.filter fun A : (Fin 2 → Fin n) → Bool ↦ IsSteppedMatrix A).card =
      (2 * n).choose n := by
  let φ : ((Fin 2 → Fin n) → Bool) → Sym (Fin (n + 1)) n := fun A ↦
    ⟨(Finset.univ : Finset (Fin n)).val.map fun r ↦
      ⟨hyperplaneRate A 0 r, Nat.lt_succ_of_le (by simpa using hyperplaneRate_le_pow A 0 r)⟩,
      by simp⟩
  have hbij : (Finset.univ.filter fun A : (Fin 2 → Fin n) → Bool ↦ IsSteppedMatrix A).card =
      (Finset.univ : Finset (Sym (Fin (n + 1)) n)).card := by
    refine Finset.card_bij (fun A _ ↦ φ A) (fun _ _ ↦ Finset.mem_univ _)
      (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_) (fun s _ ↦ ?_)
    · have hmap : (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate A₁ 0) =
          (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate A₂ 0) := by
        have h1 := congrArg (fun t : Sym (Fin (n + 1)) n ↦ t.1.map Fin.val) hEq
        dsimp only [φ] at h1; rw [Multiset.map_map, Multiset.map_map] at h1; exact h1
      exact eq_of_isSteppedMatrix_of_row_val_map_eq (Finset.mem_filter.mp hA₁).2
        (Finset.mem_filter.mp hA₂).2 hmap
    · obtain ⟨f₀, hf₀⟩ := exists_fun_val_map_eq_sym s
      let τ := Tuple.sortDesc f₀; let f : Fin n → Fin (n + 1) := f₀ ∘ τ
      let A : (Fin 2 → Fin n) → Bool := fun α ↦ decide ((α 1).1 < (f (α 0)).1)
      have hA_step : IsSteppedMatrix A := ⟨fun i j hji c hT ↦
        decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hT) (Tuple.antitone_sortDesc f₀ hji.le)),
        fun i j hji r hT ↦ decide_eq_true (lt_trans hji (of_decide_eq_true hT))⟩
      have hA_rate : ∀ r : Fin n, hyperplaneRate A 0 r = (f r).1 := fun r ↦ by
        rw [hyperplaneRate_dim_two_zero, show (Finset.univ.filter fun c : Fin n ↦
            A (pairIdx r c) = true) = Finset.univ.filter fun c : Fin n ↦ c.1 < (f r).1 from by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, pairIdx_zero,
              pairIdx_one]; exact ⟨of_decide_eq_true, decide_eq_true⟩,
          card_fin_filter_lt (Nat.lt_succ_iff.mp (f r).2)]
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA_step⟩, Subtype.ext ?_⟩
      have hEq_f : (fun r : Fin n ↦
          (⟨hyperplaneRate A 0 r, Nat.lt_succ_of_le
            (by simpa using hyperplaneRate_le_pow A 0 r)⟩ : Fin (n + 1))) = f :=
        funext fun r ↦ Fin.ext (hA_rate r)
      dsimp only [φ]; rw [hEq_f]
      have huniv : (Finset.univ : Finset (Fin n)).map τ.toEmbedding = Finset.univ := by ext x; simp
      exact (Multiset.map_map f₀ τ (Finset.univ : Finset (Fin n)).val).symm.trans (by
        change ((Finset.univ : Finset (Fin n)).map τ.toEmbedding).val.map f₀ = s.1
        rw [huniv, hf₀])
  rw [hbij, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]; congr 1; omega

/-- **Two-sided staircase estimate on $2$-dimensional threshold classes**: every $2$-dimensional
threshold class contains at least one and at most two stepped matrices (a stepped matrix and its
transpose), yielding $\binom{2n}{n} \le 2\, T(2, n)$ and $T(2, n) \le \binom{2n}{n}$. -/
theorem thresholdMatrixClassCount_dim_two_bounds (n : ℕ) :
    (2 * n).choose n ≤ 2 * thresholdMatrixClassCount 2 n ∧
      thresholdMatrixClassCount 2 n ≤ (2 * n).choose n := by
  classical
  let qmk := Quotient.mk (multiMatrixEquivSetoid 2 n)
  let S_step := Finset.univ.filter fun A : (Fin 2 → Fin n) → Bool ↦ IsSteppedMatrix A
  let T_cls := (Finset.univ.filter fun A : (Fin 2 → Fin n) → Bool ↦
    IsThresholdMultiMatrix A).image qmk
  have hT_eq : thresholdMatrixClassCount 2 n = T_cls.card := thresholdMatrixClassCount_eq 2 n
  have himg_eq : S_step.image qmk = T_cls := by
    ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_step, T_cls]
    refine ⟨fun ⟨B, hB, hq⟩ ↦ ⟨B, isThresholdMultiMatrix_of_isSteppedMatrix hB, hq⟩,
      fun ⟨A, hA, hq⟩ ↦ ?_⟩
    obtain ⟨B, hAB, hB⟩ := (isThresholdMultiMatrix_dim_two_iff_exists_isSteppedMatrix A).mp hA
    exact ⟨B, hB, (Quotient.sound ((multiMatrixEquivSetoid_r B A).mpr hAB.symm)).trans hq⟩
  have hupper : thresholdMatrixClassCount 2 n ≤ (2 * n).choose n := by
    rw [hT_eq, ← himg_eq, ← card_isSteppedMatrix n]; exact Finset.card_image_le
  have hlower : (2 * n).choose n ≤ 2 * thresholdMatrixClassCount 2 n := by
    rw [hT_eq, ← himg_eq, ← card_isSteppedMatrix n]
    change S_step.card ≤ 2 * (S_step.image qmk).card
    rw [Finset.card_eq_sum_card_image qmk S_step]
    have hfiber : ∀ q ∈ S_step.image qmk, (S_step.filter fun B ↦ qmk B = q).card ≤ 2 := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨A₀, hA₀_mem, rfl⟩
      have hA₀ : IsSteppedMatrix A₀ := (Finset.mem_filter.mp hA₀_mem).2
      let A₀T : (Fin 2 → Fin n) → Bool := fun α ↦ A₀ (pairIdx (α 1) (α 0))
      have hA₀T_step : IsSteppedMatrix A₀T :=
        ⟨fun i j hji c hT ↦ hA₀.2 i j hji c hT, fun i j hji r hT ↦ hA₀.1 i j hji r hT⟩
      have hrate_T : ∀ r : Fin n, hyperplaneRate A₀T 0 r = hyperplaneRate A₀ 1 r := fun r ↦ by
        rw [hyperplaneRate_def, hyperplaneRate_def]
        refine Finset.card_bij (fun α _ ↦ pairIdx (α 1) (α 0))
          (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.1,
            (Finset.mem_filter.mp hα).2.2⟩)
          (fun α₁ _ α₂ _ h ↦ by
            rw [pairIdx_eq_iff] at h; rw [← pairIdx_eta α₁, ← pairIdx_eta α₂, h.1, h.2])
          (fun β hβ ↦ ⟨pairIdx (β 1) (β 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hβ).2.1, by simpa [A₀T] using (Finset.mem_filter.mp hβ).2.2⟩,
            by simp⟩)
      have hsub : (S_step.filter fun B ↦ qmk B = qmk A₀) ⊆ {A₀, A₀T} := fun B hB ↦ by
        have hB_step : IsSteppedMatrix B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
        have hprof := ((multiMatrixEquivSetoid_r B A₀).mp
          (Quotient.exact (Finset.mem_filter.mp hB).2)).directionalProfile_eq
        have hmem_row : (Finset.univ : Finset (Fin n)).val.map (hyperplaneRate B 0) ∈
            directionalProfile A₀ := by
          rw [← hprof, directionalProfile_def]
          exact Multiset.mem_map.mpr ⟨(0 : Fin 2), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        rw [directionalProfile_def] at hmem_row
        rcases Multiset.mem_map.mp hmem_row with ⟨dir, _, hdir⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        fin_cases dir
        · exact .inl (eq_of_isSteppedMatrix_of_row_val_map_eq hB_step hA₀ hdir.symm)
        · exact .inr (eq_of_isSteppedMatrix_of_row_val_map_eq hB_step hA₀T_step
            (by rw [← hdir]; congr 1; funext r; exact (hrate_T r).symm))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc ∑ q ∈ S_step.image qmk, (S_step.filter fun B ↦ qmk B = q).card
        ≤ ∑ _q ∈ S_step.image qmk, 2 := Finset.sum_le_sum hfiber
      _ = 2 * (S_step.image qmk).card := by simp [mul_comm]
  exact ⟨hlower, hupper⟩

end Papers.arxiv_2210_12405
