module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Li, Lisa Sauermann, "Sárközy’s Theorem
   in Various Finite Field Settings", arXiv:2212.12754, https://arxiv.org/abs/2212.12754, DOI:
   https://doi.org/10.1137/23m1563256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Order.Compact

/-!
# Preliminary Polynomial, Matrix-Rank, and Optimization Tools

This module formalizes the preliminary algebraic, matrix-rank, and analytic tools for
"Sárközy's Theorem in Various Finite Field Settings" (`arXiv:2212.12754`) in Lean with standard
axioms.

## Main declarations

* `exists_weight_poly_sum_ne_zero`: constructs a low-degree multivariate polynomial with nonzero
  sum over a nonempty finite set of points.
* `finiteField_sum_pow_lt_card_sub_one`: vanishing of power sums over a finite field for
  exponents strictly below `q - 1`.
* `exists_poly_support_subset_range_of_sum_ne_zero`: polynomial-method support and degree lemma
  for polynomial maps over finite fields.
* `matrix_rank_eval_sub_le`: Croot-Lev-Pach rank bound for matrices `M_{u,v} = P(u - v)`.
* `tExpD`, `tExpExp`, `tExpRatio`, `tExp`: base optimization parameter `t_{q,k}` and its
  positivity, upper bound `< q`, `k = 1` evaluation and non-attainment, and attainment for `k ≥ 2`.

## Source correspondence

* `lem:weight1` -> `exists_weight_poly_sum_ne_zero`
* `obs:sum` -> `finiteField_sum_pow_lt_card_sub_one`
* `lem:Green` -> `exists_poly_support_subset_range_of_sum_ne_zero`
* `lem:CLP` -> `matrix_rank_eval_sub_le`
* `eq:t-exp` -> `tExpD`, `tExpExp`, `tExpRatio`, `tExp`, `tExp_pos`, `tExp_lt_card`,
  `tExp_one_eq_one`, `one_lt_tExpRatio_one`, `not_exists_tExpRatio_eq_tExp_one`,
  `exists_tExpRatio_eq_tExp_of_two_le`

## Formalization Notes

None on the formal theorem/lemma statements: all Section 2 statements (`lem:weight1`, `obs:sum`,
`lem:Green`, `lem:CLP`) and the strict bound `t_{q,k} < q` in `eq:t-exp` hold as stated. For a
minor remark in the Section 3 proof (`main.tex`, line 229) concerning attainment of the infimum
`eq:t-exp` when `k = 1`, see `README.md#formalization-notes` and `tExp_one_eq_one` /
`one_lt_tExpRatio_one` / `not_exists_tExpRatio_eq_tExp_one`.

## Formalization notes

* In the proof of `lem:CLP`, grouping monomials of `P(u - v)` by factors of degree at most
  `(deg P) / 2` implicitly reduces coordinates modulo `x ^ q = x` over `F_q` so that indexing
  exponents lie in `{0, ..., q - 1}^n` without increasing total degree.
-/

@[expose] public section

namespace Papers.arxiv_2212_12754

/-! ### Weight Polynomial and Finite-Field Power Sums -/

/-- Existence of a low-degree polynomial whose evaluation sum over a nonempty finite set is
nonzero. -/
theorem exists_weight_poly_sum_ne_zero {F : Type*} [Field F] {m : ℕ}
    (S : Finset (Fin m → F)) (hS : 1 ≤ S.card) :
    ∃ μ : MvPolynomial (Fin m) F,
      μ.totalDegree ≤ S.card - 1 ∧ ∑ a ∈ S, MvPolynomial.eval a μ ≠ 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hS
  have hbuild : ∀ T : Finset (Fin m → F), v₀ ∉ T →
      ∃ μ : MvPolynomial (Fin m) F,
        μ.totalDegree ≤ T.card ∧
        MvPolynomial.eval v₀ μ ≠ 0 ∧
        ∀ a ∈ T, MvPolynomial.eval a μ = 0 := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      refine ⟨1, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro a ha
        simp at ha
    | @insert a T ha ih =>
      intro hv₀mem
      have hv₀a : v₀ ≠ a := fun h ↦ hv₀mem (h ▸ Finset.mem_insert_self v₀ T)
      have hv₀T : v₀ ∉ T := fun h ↦ hv₀mem (Finset.mem_insert_of_mem h)
      obtain ⟨μ₀, hdeg₀, hval₀, hzero₀⟩ := ih hv₀T
      obtain ⟨i, hi⟩ : ∃ i : Fin m, v₀ i ≠ a i := by
        by_contra h
        push Not at h
        exact hv₀a (funext h)
      let ℓ : MvPolynomial (Fin m) F := MvPolynomial.X i - MvPolynomial.C (a i)
      refine ⟨ℓ * μ₀, ?_, ?_, ?_⟩
      · have hℓ : ℓ.totalDegree ≤ 1 := by
          dsimp [ℓ]
          rw [sub_eq_add_neg, ← map_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
          simp
        calc
          (ℓ * μ₀).totalDegree ≤ ℓ.totalDegree + μ₀.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + T.card := Nat.add_le_add hℓ hdeg₀
          _ = (insert a T).card := by rw [Finset.card_insert_of_notMem ha, Nat.add_comm]
      · simp only [ℓ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        exact mul_ne_zero (sub_ne_zero.mpr hi) hval₀
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · simp [ℓ]
        · simp [hzero₀ b hbT]
  obtain ⟨μ, hdeg, hval, hzero⟩ := hbuild (S.erase v₀) (Finset.notMem_erase v₀ S)
  refine ⟨μ, ?_, ?_⟩
  · simpa [Finset.card_erase_of_mem hv₀] using hdeg
  · rw [← Finset.add_sum_erase S (fun a ↦ MvPolynomial.eval a μ) hv₀]
    rw [Finset.sum_eq_zero (fun a ha ↦ hzero a ha), add_zero]
    exact hval

/-- The sum of `x ^ k` over a finite field of size `q` vanishes whenever `k < q - 1`. -/
theorem finiteField_sum_pow_lt_card_sub_one (F : Type*) [Field F] [Fintype F]
    (k : ℕ) (hk : k < Fintype.card F - 1) : ∑ x : F, x ^ k = 0 :=
  FiniteField.sum_pow_lt_card_sub_one F k hk

/-! ### Weighted Polynomial Degree and Polynomial-Method Support Lemma -/

private noncomputable def weightedDeg {σ F : Type*} [CommSemiring F]
    (w : σ → ℕ) (p : MvPolynomial σ F) : ℕ :=
  p.support.sup (Finsupp.weight w)

private theorem le_weightedDeg {σ F : Type*} [CommSemiring F] (w : σ → ℕ)
    {p : MvPolynomial σ F} {s : σ →₀ ℕ} (hs : s ∈ p.support) :
    Finsupp.weight w s ≤ weightedDeg w p :=
  Finset.le_sup (f := fun t ↦ Finsupp.weight w t) hs

private theorem weightedDeg_C {σ F : Type*} [CommSemiring F] (w : σ → ℕ) (c : F) :
    weightedDeg w (MvPolynomial.C c : MvPolynomial σ F) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.C_apply] at hs
  have hs0 : s = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  simp [hs0]

private theorem weightedDeg_one {σ F : Type*} [CommSemiring F] (w : σ → ℕ) :
    weightedDeg w (1 : MvPolynomial σ F) = 0 := by
  rw [← MvPolynomial.C_1]
  exact weightedDeg_C w 1

private theorem weightedDeg_X_le {σ F : Type*} [CommSemiring F] (w : σ → ℕ) (i : σ) :
    weightedDeg w (MvPolynomial.X i : MvPolynomial σ F) ≤ w i := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  have hsi : s = Finsupp.single i 1 := by
    simpa [MvPolynomial.X] using MvPolynomial.support_monomial_subset hs
  rw [hsi, Finsupp.weight_single, one_smul]

private theorem weightedDeg_add_le {σ F : Type*} [CommSemiring F] (w : σ → ℕ)
    (p q : MvPolynomial σ F) :
    weightedDeg w (p + q) ≤ max (weightedDeg w p) (weightedDeg w q) := by
  classical
  exact (Finset.sup_mono MvPolynomial.support_add).trans_eq Finset.sup_union

private theorem weightedDeg_neg {σ F : Type*} [CommRing F] (w : σ → ℕ)
    (p : MvPolynomial σ F) : weightedDeg w (-p) = weightedDeg w p := by
  simp only [weightedDeg, MvPolynomial.support_neg]

private theorem weightedDeg_sub_le {σ F : Type*} [CommRing F] (w : σ → ℕ)
    (p q : MvPolynomial σ F) :
    weightedDeg w (p - q) ≤ max (weightedDeg w p) (weightedDeg w q) := by
  rw [sub_eq_add_neg]
  exact (weightedDeg_add_le w p (-q)).trans_eq (by rw [weightedDeg_neg])

private theorem weightedDeg_mul_le {σ F : Type*} [CommSemiring F] (w : σ → ℕ)
    (p q : MvPolynomial σ F) :
    weightedDeg w (p * q) ≤ weightedDeg w p + weightedDeg w q := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  rw [map_add]
  exact Nat.add_le_add (le_weightedDeg w ha) (le_weightedDeg w hb)

private theorem weightedDeg_pow_le {σ F : Type*} [CommSemiring F] (w : σ → ℕ)
    (p : MvPolynomial σ F) (k : ℕ) :
    weightedDeg w (p ^ k) ≤ k * weightedDeg w p := by
  induction k with
  | zero => simp [weightedDeg_one]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (weightedDeg_mul_le w (p ^ k) p).trans (Nat.add_le_add ih le_rfl)

private theorem weightedDeg_prod_le {ι σ F : Type*} [CommSemiring F] (w : σ → ℕ)
    (s : Finset ι) (f : ι → MvPolynomial σ F) :
    weightedDeg w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, weightedDeg w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [weightedDeg_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (weightedDeg_mul_le w (f a) (∏ i ∈ s, f i)).trans (Nat.add_le_add le_rfl ih)

private theorem weightedDeg_rename_inl {m n d : ℕ} {F : Type*} [CommSemiring F]
    (p : MvPolynomial (Fin m) F) :
    weightedDeg (Sum.elim (fun _ ↦ 1) (fun _ ↦ d) : Fin m ⊕ Fin n → ℕ)
      (MvPolynomial.rename Sum.inl p) ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  have hs' : s ∈ Finsupp.mapDomain Sum.inl '' (p.support : Set (Fin m →₀ ℕ)) := by
    simpa [MvPolynomial.support_rename_of_injective Sum.inl_injective] using hs
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  have hright : (∑ i : Fin n,
      (Finsupp.mapDomain Sum.inl t) (Sum.inr i) •
        (Sum.elim (fun _ ↦ 1) (fun _ ↦ d) : Fin m ⊕ Fin n → ℕ) (Sum.inr i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnotin : Sum.inr i ∉ Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n) := by
      rintro ⟨j, hj⟩
      cases hj
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin, zero_smul]
  rw [hright, add_zero]
  calc
    (∑ j : Fin m,
        (Finsupp.mapDomain Sum.inl t) (Sum.inl j) •
          Sum.elim (fun _ ↦ 1) (fun _ ↦ d) (Sum.inl j))
      = ∑ j : Fin m, t j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Sum.elim_inl,
          smul_eq_mul, mul_one]
    _ = t.sum (fun _ e ↦ e) := (Finsupp.sum_fintype t (fun _ e ↦ e) (fun _ ↦ rfl)).symm
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree ht

/-- Polynomial-method existence of a low-degree polynomial supported inside the image of a
polynomial map `Φ : F^m → F^n` and nonvanishing at `0`. -/
theorem exists_poly_support_subset_range_of_sum_ne_zero {F : Type*} [Field F] [Fintype F]
    {m n d : ℕ} (hd : 0 < d) (Φ : Fin n → MvPolynomial (Fin m) F)
    (hdeg : ∀ i : Fin n, (Φ i).totalDegree ≤ d) (μ : MvPolynomial (Fin m) F)
    (hμ : ∑ a ∈ by classical exact Finset.univ.filter (fun a : Fin m → F ↦
      (fun i ↦ MvPolynomial.eval a (Φ i)) = 0), MvPolynomial.eval a μ ≠ 0) :
    ∃ P : MvPolynomial (Fin n) F,
      (P.totalDegree : ℝ) ≤
        ((Fintype.card F : ℝ) - 1) * ((n : ℝ) - (m : ℝ) / (d : ℝ)) +
          (μ.totalDegree : ℝ) / (d : ℝ) ∧
      MvPolynomial.eval 0 P ≠ 0 ∧
      ∀ b : Fin n → F, MvPolynomial.eval b P ≠ 0 →
        ∃ a : Fin m → F, (fun i ↦ MvPolynomial.eval a (Φ i)) = b := by
  classical
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqm1 : 0 < q - 1 := Nat.sub_pos_of_lt hq1
  let Q : MvPolynomial (Fin m ⊕ Fin n) F :=
    MvPolynomial.rename Sum.inl μ *
      ∏ i : Fin n,
        (1 - (MvPolynomial.X (Sum.inr i) - MvPolynomial.rename Sum.inl (Φ i)) ^ (q - 1))
  let evalAt (a : Fin m → F) : MvPolynomial (Fin m ⊕ Fin n) F →+* MvPolynomial (Fin n) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun j ↦ MvPolynomial.C (a j)) MvPolynomial.X)
  have heval_evalAt : ∀ (a : Fin m → F) (b : Fin n → F) (f : MvPolynomial (Fin m ⊕ Fin n) F),
      MvPolynomial.eval b (evalAt a f) = MvPolynomial.eval (Sum.elim a b) f := by
    intro a b f
    induction f using MvPolynomial.induction_on with
    | C r => simp [evalAt]
    | add p q hp hq => simp [hp, hq]
    | mul_X p x hp =>
      rw [map_mul, map_mul, hp]
      cases x with
      | inl j => simp [evalAt]
      | inr i => simp [evalAt]
  let P : MvPolynomial (Fin n) F := ∑ a : Fin m → F, evalAt a Q
  have heval_P : ∀ b : Fin n → F,
      MvPolynomial.eval b P =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m → F ↦
          (fun i ↦ MvPolynomial.eval a (Φ i)) = b), MvPolynomial.eval a μ := by
    intro b
    have hQeval : ∀ a : Fin m → F,
        MvPolynomial.eval (Sum.elim a b) Q =
          if (fun i ↦ MvPolynomial.eval a (Φ i)) = b then MvPolynomial.eval a μ else 0 := by
      intro a
      have hμ_eval :
          MvPolynomial.eval (Sum.elim a b) (MvPolynomial.rename Sum.inl μ) =
            MvPolynomial.eval a μ := by
        rw [MvPolynomial.eval_rename]
        rfl
      have hprod_eval :
          MvPolynomial.eval (Sum.elim a b)
            (∏ i : Fin n,
              (1 - (MvPolynomial.X (Sum.inr i) - MvPolynomial.rename Sum.inl (Φ i)) ^ (q - 1))) =
            if (fun i ↦ MvPolynomial.eval a (Φ i)) = b then (1 : F) else 0 := by
        rw [MvPolynomial.eval_prod]
        by_cases hab : (fun i ↦ MvPolynomial.eval a (Φ i)) = b
        · rw [ite_eq_left hab]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hi : MvPolynomial.eval a (Φ i) = b i := congrFun hab i
          simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, Sum.elim_inr,
            MvPolynomial.eval_rename]
          have hsub : b i - MvPolynomial.eval ((Sum.elim a b) ∘ Sum.inl) (Φ i) = 0 := by
            change b i - MvPolynomial.eval a (Φ i) = 0
            rw [hi, sub_self]
          rw [hsub, zero_pow hqm1.ne', sub_zero]
        · rw [ite_eq_right hab]
          obtain ⟨i, hi⟩ : ∃ i : Fin n, MvPolynomial.eval a (Φ i) ≠ b i := by
            by_contra h
            push Not at h
            exact hab (funext h)
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, Sum.elim_inr,
            MvPolynomial.eval_rename]
          have hne : b i - MvPolynomial.eval ((Sum.elim a b) ∘ Sum.inl) (Φ i) ≠ 0 := by
            change b i - MvPolynomial.eval a (Φ i) ≠ 0
            exact sub_ne_zero.mpr hi.symm
          rw [FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]
      rw [MvPolynomial.eval_mul, hμ_eval, hprod_eval]
      split_ifs <;> simp
    simp only [P, MvPolynomial.eval_sum]
    calc
      ∑ a : Fin m → F, MvPolynomial.eval b (evalAt a Q)
        = ∑ a : Fin m → F, MvPolynomial.eval (Sum.elim a b) Q := by
          refine Finset.sum_congr rfl fun a _ ↦ heval_evalAt a b Q
      _ = ∑ a : Fin m → F,
            if (fun i ↦ MvPolynomial.eval a (Φ i)) = b then MvPolynomial.eval a μ else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ hQeval a
      _ = ∑ a ∈ Finset.univ.filter (fun a : Fin m → F ↦
            (fun i ↦ MvPolynomial.eval a (Φ i)) = b), MvPolynomial.eval a μ := by
          rw [Finset.sum_filter]
  have hP0 : MvPolynomial.eval 0 P ≠ 0 := by
    rw [heval_P 0]
    exact hμ
  have hPsupp : ∀ b : Fin n → F, MvPolynomial.eval b P ≠ 0 →
      ∃ a : Fin m → F, (fun i ↦ MvPolynomial.eval a (Φ i)) = b := by
    intro b hb
    rw [heval_P b] at hb
    have hne : (Finset.univ.filter (fun a : Fin m → F ↦
        (fun i ↦ MvPolynomial.eval a (Φ i)) = b)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hb
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  let w : Fin m ⊕ Fin n → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ d)
  have hwQ : weightedDeg w Q ≤ μ.totalDegree + n * ((q - 1) * d) := by
    have hμ_w : weightedDeg w (MvPolynomial.rename Sum.inl μ) ≤ μ.totalDegree :=
      weightedDeg_rename_inl μ
    have hprod_w :
        weightedDeg w
          (∏ i : Fin n,
            (1 - (MvPolynomial.X (Sum.inr i) - MvPolynomial.rename Sum.inl (Φ i)) ^ (q - 1))) ≤
          n * ((q - 1) * d) := by
      refine (weightedDeg_prod_le w Finset.univ _).trans ?_
      calc
        ∑ i : Fin n,
            weightedDeg w
              (1 - (MvPolynomial.X (Sum.inr i) - MvPolynomial.rename Sum.inl (Φ i)) ^ (q - 1))
          ≤ ∑ _i : Fin n, (q - 1) * d := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine (weightedDeg_sub_le w _ _).trans ?_
            rw [weightedDeg_one]
            refine max_le (Nat.zero_le _) ?_
            refine (weightedDeg_pow_le w _ (q - 1)).trans ?_
            refine Nat.mul_le_mul_left (q - 1) ?_
            refine (weightedDeg_sub_le w _ _).trans ?_
            exact max_le (by simpa [w] using weightedDeg_X_le w (Sum.inr i))
              ((weightedDeg_rename_inl (Φ i)).trans (hdeg i))
        _ = n * ((q - 1) * d) := by simp [Finset.sum_const]
    exact (weightedDeg_mul_le w _ _).trans (Nat.add_le_add hμ_w hprod_w)
  let term (s : Fin m ⊕ Fin n →₀ ℕ) : MvPolynomial (Fin n) F :=
    MvPolynomial.C (Q.coeff s * ∑ a : Fin m → F, ∏ j : Fin m, a j ^ s (Sum.inl j)) *
      ∏ i : Fin n, MvPolynomial.X i ^ s (Sum.inr i)
  have hevalAt_monomial : ∀ (a : Fin m → F) (s : Fin m ⊕ Fin n →₀ ℕ) (c : F),
      evalAt a (MvPolynomial.monomial s c) =
        MvPolynomial.C (c * ∏ j : Fin m, a j ^ s (Sum.inl j)) *
          ∏ i : Fin n, MvPolynomial.X i ^ s (Sum.inr i) := by
    intro a s c
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod :
        s.prod (fun x e ↦ (Sum.elim (fun j ↦ MvPolynomial.C (a j)) MvPolynomial.X x) ^ e) =
          (∏ j : Fin m, MvPolynomial.C (a j) ^ s (Sum.inl j)) *
            ∏ i : Fin n, MvPolynomial.X i ^ s (Sum.inr i) := by
      rw [Finsupp.prod_fintype _ _ (fun x ↦ by simp)]
      exact Fintype.prod_sum_type _
    rw [hprod]
    have hCprod :
        (∏ j : Fin m, (MvPolynomial.C (a j) : MvPolynomial (Fin n) F) ^ s (Sum.inl j)) =
          MvPolynomial.C (∏ j : Fin m, a j ^ s (Sum.inl j)) := by
      simp [map_prod, map_pow]
    rw [hCprod, ← mul_assoc, ← map_mul]
  have hP_eq :
      P = ∑ s ∈ Q.support.filter (fun s ↦ (q - 1) * m ≤ ∑ j : Fin m, s (Sum.inl j)), term s := by
    have hQsum : Q = ∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s) := Q.as_sum
    have h1 :
        P = ∑ s ∈ Q.support, ∑ a : Fin m → F, evalAt a (MvPolynomial.monomial s (Q.coeff s)) := by
      calc
        P = ∑ a : Fin m → F, evalAt a (∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← hQsum]
        _ = ∑ a : Fin m → F, ∑ s ∈ Q.support, evalAt a (MvPolynomial.monomial s (Q.coeff s)) := by
            refine Finset.sum_congr rfl fun a _ ↦ map_sum (evalAt a) _ _
        _ = ∑ s ∈ Q.support, ∑ a : Fin m → F, evalAt a (MvPolynomial.monomial s (Q.coeff s)) :=
            Finset.sum_comm
    have h2 : ∀ s : Fin m ⊕ Fin n →₀ ℕ,
        (∑ a : Fin m → F, evalAt a (MvPolynomial.monomial s (Q.coeff s))) = term s := by
      intro s
      calc
        (∑ a : Fin m → F, evalAt a (MvPolynomial.monomial s (Q.coeff s)))
          = ∑ a : Fin m → F,
              MvPolynomial.C (Q.coeff s * ∏ j : Fin m, a j ^ s (Sum.inl j)) *
                ∏ i : Fin n, MvPolynomial.X i ^ s (Sum.inr i) := by
            refine Finset.sum_congr rfl fun a _ ↦ hevalAt_monomial a s (Q.coeff s)
        _ = (∑ a : Fin m → F, MvPolynomial.C (Q.coeff s * ∏ j : Fin m, a j ^ s (Sum.inl j))) *
              ∏ i : Fin n, MvPolynomial.X i ^ s (Sum.inr i) := by
            rw [← Finset.sum_mul]
        _ = MvPolynomial.C (Q.coeff s * ∑ a : Fin m → F, ∏ j : Fin m, a j ^ s (Sum.inl j)) *
              ∏ i : Fin n, MvPolynomial.X i ^ s (Sum.inr i) := by
            rw [← map_sum, ← Finset.mul_sum]
    have h3 : ∀ s ∈ Q.support,
        ¬ ((q - 1) * m ≤ ∑ j : Fin m, s (Sum.inl j)) → term s = 0 := by
      intro s _ hs
      have hlt : ∑ j : Fin m, s (Sum.inl j) < ∑ _j : Fin m, (q - 1) := by
        simpa [Finset.sum_const, Nat.mul_comm] using Nat.lt_of_not_ge hs
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_of_sum_lt hlt
      have hsum_zero : (∑ a : Fin m → F, ∏ j : Fin m, a j ^ s (Sum.inl j)) = 0 := by
        rw [← Fintype.prod_sum (fun j (x : F) ↦ x ^ s (Sum.inl j))]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact finiteField_sum_pow_lt_card_sub_one F (s (Sum.inl j₀)) hj₀
      dsimp [term]
      rw [hsum_zero, mul_zero, map_zero, zero_mul]
    rw [h1]
    calc
      ∑ s ∈ Q.support, ∑ a : Fin m → F, evalAt a (MvPolynomial.monomial s (Q.coeff s))
        = ∑ s ∈ Q.support, term s := Finset.sum_congr rfl fun s _ ↦ h2 s
      _ = ∑ s ∈ Q.support.filter (fun s ↦ (q - 1) * m ≤ ∑ j : Fin m, s (Sum.inl j)),
            term s := by
          rw [← Finset.sum_filter_add_sum_filter_not Q.support
            (fun s ↦ (q - 1) * m ≤ ∑ j : Fin m, s (Sum.inl j))]
          rw [Finset.sum_eq_zero (fun s hs ↦
            h3 s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2), add_zero]
  let Sfilt := Q.support.filter (fun s ↦ (q - 1) * m ≤ ∑ j : Fin m, s (Sum.inl j))
  have hSfilt_ne : Sfilt.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hPz : P = 0 := by rw [hP_eq]; simp [Sfilt, hempty]
    exact hP0 (by simp [hPz])
  obtain ⟨smax, hsmax, hsup⟩ :=
    Sfilt.exists_mem_eq_sup hSfilt_ne (fun s ↦ (term s).totalDegree)
  have hPdeg_le : P.totalDegree ≤ ∑ i : Fin n, smax (Sum.inr i) := by
    have h1 : P.totalDegree ≤ Sfilt.sup (fun s ↦ (term s).totalDegree) := by
      rw [hP_eq]
      exact MvPolynomial.totalDegree_finsetSum Sfilt term
    have h2 : (term smax).totalDegree ≤ ∑ i : Fin n, smax (Sum.inr i) := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [MvPolynomial.totalDegree_X_pow]
    exact h1.trans (hsup.le.trans h2)
  have hsmax_mem := Finset.mem_filter.mp hsmax
  have hsmax_w : Finsupp.weight w smax ≤ μ.totalDegree + n * ((q - 1) * d) :=
    (le_weightedDeg w hsmax_mem.1).trans hwQ
  have hw_smax :
      Finsupp.weight w smax =
        (∑ j : Fin m, smax (Sum.inl j)) + d * ∑ i : Fin n, smax (Sum.inr i) := by
    rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_one]
    rw [← Finset.sum_mul, mul_comm _ d]
  have hnat_bound :
      (q - 1) * m + d * ∑ i : Fin n, smax (Sum.inr i) ≤ μ.totalDegree + n * ((q - 1) * d) := by
    calc
      (q - 1) * m + d * ∑ i : Fin n, smax (Sum.inr i)
        ≤ (∑ j : Fin m, smax (Sum.inl j)) + d * ∑ i : Fin n, smax (Sum.inr i) :=
          Nat.add_le_add_right hsmax_mem.2 _
      _ = Finsupp.weight w smax := hw_smax.symm
      _ ≤ μ.totalDegree + n * ((q - 1) * d) := hsmax_w
  have hreal_bound :
      (P.totalDegree : ℝ) ≤
        ((Fintype.card F : ℝ) - 1) * ((n : ℝ) - (m : ℝ) / (d : ℝ)) +
          (μ.totalDegree : ℝ) / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hq_ge : 1 ≤ q := hq1.le
    have hnat_r :
        ((q : ℝ) - 1) * (m : ℝ) + (d : ℝ) * ((∑ i : Fin n, smax (Sum.inr i) : ℕ) : ℝ) ≤
          (μ.totalDegree : ℝ) + (n : ℝ) * (((q : ℝ) - 1) * (d : ℝ)) := by
      have hcast : (((q - 1) * m + d * ∑ i : Fin n, smax (Sum.inr i) : ℕ) : ℝ) ≤
          ((μ.totalDegree + n * ((q - 1) * d) : ℕ) : ℝ) := by
        exact_mod_cast hnat_bound
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_ge, Nat.cast_one] at hcast
      exact hcast
    have hP_r : (P.totalDegree : ℝ) ≤ ((∑ i : Fin n, smax (Sum.inr i) : ℕ) : ℝ) := by
      exact_mod_cast hPdeg_le
    have hdiv :
        ((∑ i : Fin n, smax (Sum.inr i) : ℕ) : ℝ) ≤
          ((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ) / (d : ℝ)) + (μ.totalDegree : ℝ) / (d : ℝ) := by
      rw [← mul_le_mul_iff_right₀ hd_pos]
      have hring :
          (d : ℝ) *
              (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ) / (d : ℝ)) + (μ.totalDegree : ℝ) / (d : ℝ)) =
            (μ.totalDegree : ℝ) + (n : ℝ) * (((q : ℝ) - 1) * (d : ℝ)) -
              ((q : ℝ) - 1) * (m : ℝ) := by
        field_simp [hd_pos.ne']
        ring
      rw [hring]
      linarith
    exact hP_r.trans (by simpa [q] using hdiv)
  exact ⟨P, hreal_bound, hP0, hPsupp⟩

/-! ### Croot-Lev-Pach Matrix Rank Bound -/

private def reduceExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (q - 1) + 1

private theorem reduceExp_lt {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : reduceExp q e < q := by
  unfold reduceExp
  split_ifs with he
  · omega
  · have hmod := Nat.mod_lt (e - 1) (by omega : 0 < q - 1)
    omega

private theorem reduceExp_le (q e : ℕ) : reduceExp q e ≤ e := by
  unfold reduceExp
  split_ifs with he
  · omega
  · have hmod := Nat.mod_le (e - 1) (q - 1)
    omega

private theorem pow_reduceExp {F : Type*} [Field F] [Fintype F] (x : F) (e : ℕ) :
    x ^ reduceExp (Fintype.card F) e = x ^ e := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  unfold reduceExp
  split_ifs with he
  · simp [he]
  · by_cases hx : x = 0
    · rw [hx, zero_pow (by omega), zero_pow he]
    · have hdiv : (e - 1) = (q - 1) * ((e - 1) / (q - 1)) + (e - 1) % (q - 1) :=
        (Nat.div_add_mod (e - 1) (q - 1)).symm
      have he_eq : e = (q - 1) * ((e - 1) / (q - 1)) + ((e - 1) % (q - 1) + 1) := by
        omega
      calc
        x ^ ((e - 1) % (Fintype.card F - 1) + 1)
          = 1 ^ ((e - 1) / (q - 1)) * x ^ ((e - 1) % (q - 1) + 1) := by
            rw [one_pow, one_mul]
        _ = (x ^ (q - 1)) ^ ((e - 1) / (q - 1)) * x ^ ((e - 1) % (q - 1) + 1) := by
            rw [FiniteField.pow_card_sub_one_eq_one x hx]
        _ = x ^ ((q - 1) * ((e - 1) / (q - 1)) + ((e - 1) % (q - 1) + 1)) := by
            rw [← pow_mul, ← pow_add]
        _ = x ^ e := by rw [← he_eq]

private theorem matrix_rank_add_le {F m n : Type*} [Field F] [Fintype n]
    (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc
    (A + B).rank = Module.finrank F (LinearMap.range (A + B).mulVecLin) := rfl
    _ ≤ Module.finrank F ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank F (LinearMap.range A.mulVecLin) +
          Module.finrank F (LinearMap.range B.mulVecLin) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ = A.rank + B.rank := rfl

private theorem matrix_rank_sum_le {ι F m n : Type*} [Field F] [Fintype n]
    (s : Finset ι) (A : ι → Matrix m n F) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add le_rfl ih)

/-- Croot-Lev-Pach polynomial-method rank bound for matrices with `(u, v)` entry `P(u - v)`. -/
theorem matrix_rank_eval_sub_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) :
    (Matrix.of fun u v : Fin n → F ↦ MvPolynomial.eval (u - v) P).rank ≤
      2 * (Finset.univ.filter fun α : Fin n → Fin (Fintype.card F) ↦
        (∑ i : Fin n, (α i : ℕ)) ≤ P.totalDegree / 2).card := by
  classical
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let idxSet : Finset (Fin n → Fin q) :=
    Finset.univ.filter fun α : Fin n → Fin q ↦ (∑ i : Fin n, (α i : ℕ)) ≤ P.totalDegree / 2
  let red (k : Fin n → ℕ) : Fin n → Fin q :=
    fun i ↦ ⟨reduceExp q (k i), reduceExp_lt hq (k i)⟩
  let monVal (α : Fin n → Fin q) (x : Fin n → F) : F := ∏ i : Fin n, x i ^ (α i : ℕ)
  let T (s : Fin n →₀ ℕ) : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun i : Fin n ↦ Finset.range (s i + 1)
  have hred_le : ∀ k : Fin n → ℕ, (∑ i : Fin n, ((red k i : Fin q) : ℕ)) ≤ ∑ i : Fin n, k i :=
    fun k ↦ Finset.sum_le_sum fun i _ ↦ reduceExp_le q (k i)
  have hmon_red : ∀ (k : Fin n → ℕ) (x : Fin n → F),
      (∏ i : Fin n, x i ^ k i) = monVal (red k) x := by
    intro k x
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (pow_reduceExp (x i) (k i)).symm
  let f₁ (α : Fin n → Fin q) (u : Fin n → F) : F := monVal α u
  let g₁ (α : Fin n → Fin q) (v : Fin n → F) : F :=
    ∑ s ∈ P.support, ∑ k ∈ T s,
      if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then
        if red k = α then
          P.coeff s * ∏ i : Fin n, (-v i) ^ (s i - k i) * ((s i).choose (k i) : F)
        else 0
      else 0
  let f₂ (β : Fin n → Fin q) (u : Fin n → F) : F :=
    ∑ s ∈ P.support, ∑ k ∈ T s,
      if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then 0
      else
        if red (fun i ↦ s i - k i) = β then
          P.coeff s *
            ∏ i : Fin n, u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F)
        else 0
  let g₂ (β : Fin n → Fin q) (v : Fin n → F) : F := monVal β v
  have hsplit : ∀ u v : Fin n → F,
      MvPolynomial.eval (u - v) P =
        (∑ α ∈ idxSet, f₁ α u * g₁ α v) + (∑ β ∈ idxSet, f₂ β u * g₂ β v) := by
    intro u v
    have hP_eval : MvPolynomial.eval (u - v) P =
        ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, (u i - v i) ^ s i := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [Pi.sub_apply]
    have hterm_expand : ∀ s ∈ P.support,
        P.coeff s * ∏ i : Fin n, (u i - v i) ^ s i =
          ∑ k ∈ T s, P.coeff s *
            ∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F)) := by
      intro s _
      have hpow_i : ∀ i : Fin n,
          (u i - v i) ^ s i =
            ∑ k ∈ Finset.range (s i + 1),
              u i ^ k * (-v i) ^ (s i - k) * ((s i).choose k : F) := by
        intro i
        rw [sub_eq_add_neg, add_pow]
      calc
        P.coeff s * ∏ i : Fin n, (u i - v i) ^ s i
          = P.coeff s * ∏ i : Fin n, ∑ k ∈ Finset.range (s i + 1),
              (u i ^ k * (-v i) ^ (s i - k) * ((s i).choose k : F)) := by
            congr 1
            exact Finset.prod_congr rfl fun i _ ↦ hpow_i i
        _ = P.coeff s * ∑ k ∈ T s,
              ∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F)) := by
            rw [Finset.prod_univ_sum]
        _ = ∑ k ∈ T s, P.coeff s *
              ∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F)) := by
            rw [Finset.mul_sum]
    have hpiece : ∀ s ∈ P.support, ∀ k ∈ T s,
        P.coeff s * ∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F)) =
          (∑ α ∈ idxSet,
            if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then
              if red k = α then
                f₁ α u * (P.coeff s * ∏ i : Fin n, (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))
              else 0
            else 0) +
          (∑ β ∈ idxSet,
            if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then 0
            else
              if red (fun i ↦ s i - k i) = β then
                (P.coeff s *
                  ∏ i : Fin n, u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F)) *
                  g₂ β v
              else 0) := by
      intro s hs k hk
      have hks : ∀ i : Fin n, k i ≤ s i := by
        intro i
        have hki := (Fintype.mem_piFinset.mp hk) i
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hki)
      have hs_deg : (∑ i : Fin n, s i) ≤ P.totalDegree := by
        have := MvPolynomial.le_totalDegree hs
        simpa [Finsupp.sum_fintype] using this
      have hsum_ks : (∑ i : Fin n, k i) + (∑ i : Fin n, (s i - k i)) = ∑ i : Fin n, s i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hks i)
      by_cases hle : ∑ i : Fin n, k i ≤ P.totalDegree / 2
      · have hmem : red k ∈ idxSet := by
          simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hred_le k).trans hle
        simp only [hle, ↓reduceIte, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_ite_eq, ite_eq_left hmem]
        have hprod_split :
            (∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))) =
              (∏ i : Fin n, u i ^ k i) *
                ∏ i : Fin n, ((-v i) ^ (s i - k i) * ((s i).choose (k i) : F)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hprod_split, hmon_red k u]
        dsimp [f₁]
        ring
      · have hle2 : ∑ i : Fin n, (s i - k i) ≤ P.totalDegree / 2 := by omega
        have hmem : red (fun i ↦ s i - k i) ∈ idxSet := by
          simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hred_le _).trans hle2
        simp only [hle, ↓reduceIte, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_ite_eq, ite_eq_left hmem]
        have hneg_v : ∀ i : Fin n,
            (-v i) ^ (s i - k i) = (-1 : F) ^ (s i - k i) * v i ^ (s i - k i) := by
          intro i
          rw [neg_eq_neg_one_mul, mul_pow]
        have hprod_split :
            (∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))) =
              (∏ i : Fin n, (u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F))) *
                ∏ i : Fin n, v i ^ (s i - k i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hneg_v i]
          ring
        rw [hprod_split, hmon_red (fun i ↦ s i - k i) v]
        dsimp [g₂]
        ring
    rw [hP_eval]
    calc
      ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, (u i - v i) ^ s i
        = ∑ s ∈ P.support, ∑ k ∈ T s, P.coeff s *
            ∏ i : Fin n, (u i ^ k i * (-v i) ^ (s i - k i) * ((s i).choose (k i) : F)) :=
          Finset.sum_congr rfl hterm_expand
      _ = (∑ s ∈ P.support, ∑ k ∈ T s, ∑ α ∈ idxSet,
            if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then
              if red k = α then
                f₁ α u * (P.coeff s * ∏ i : Fin n, (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))
              else 0
            else 0) +
          (∑ s ∈ P.support, ∑ k ∈ T s, ∑ β ∈ idxSet,
            if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then 0
            else
              if red (fun i ↦ s i - k i) = β then
                (P.coeff s *
                  ∏ i : Fin n, u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F)) *
                  g₂ β v
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k hk ↦ hpiece s hs k hk
      _ = (∑ α ∈ idxSet, f₁ α u * g₁ α v) + (∑ β ∈ idxSet, f₂ β u * g₂ β v) := by
          congr 1
          · calc
              (∑ s ∈ P.support, ∑ k ∈ T s, ∑ α ∈ idxSet,
                  if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then
                    if red k = α then
                      f₁ α u *
                        (P.coeff s * ∏ i : Fin n, (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))
                    else 0
                  else 0)
                = ∑ s ∈ P.support, ∑ α ∈ idxSet, ∑ k ∈ T s,
                    if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then
                      if red k = α then
                        f₁ α u *
                          (P.coeff s * ∏ i : Fin n, (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))
                      else 0
                    else 0 :=
                  Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
              _ = ∑ α ∈ idxSet, ∑ s ∈ P.support, ∑ k ∈ T s,
                    if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then
                      if red k = α then
                        f₁ α u *
                          (P.coeff s * ∏ i : Fin n, (-v i) ^ (s i - k i) * ((s i).choose (k i) : F))
                      else 0
                    else 0 := Finset.sum_comm
              _ = ∑ α ∈ idxSet, f₁ α u * g₁ α v := by
                  refine Finset.sum_congr rfl fun α _ ↦ ?_
                  simp only [g₁, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                  split_ifs <;> simp
          · calc
              (∑ s ∈ P.support, ∑ k ∈ T s, ∑ β ∈ idxSet,
                  if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then 0
                  else
                    if red (fun i ↦ s i - k i) = β then
                      (P.coeff s * ∏ i : Fin n,
                          u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F)) *
                        g₂ β v
                    else 0)
                = ∑ s ∈ P.support, ∑ β ∈ idxSet, ∑ k ∈ T s,
                    if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then 0
                    else
                      if red (fun i ↦ s i - k i) = β then
                        (P.coeff s * ∏ i : Fin n,
                            u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F)) *
                          g₂ β v
                      else 0 :=
                  Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
              _ = ∑ β ∈ idxSet, ∑ s ∈ P.support, ∑ k ∈ T s,
                    if ∑ i : Fin n, k i ≤ P.totalDegree / 2 then 0
                    else
                      if red (fun i ↦ s i - k i) = β then
                        (P.coeff s * ∏ i : Fin n,
                            u i ^ k i * (-1 : F) ^ (s i - k i) * ((s i).choose (k i) : F)) *
                          g₂ β v
                      else 0 := Finset.sum_comm
              _ = ∑ β ∈ idxSet, f₂ β u * g₂ β v := by
                  refine Finset.sum_congr rfl fun β _ ↦ ?_
                  simp only [f₂, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                  split_ifs <;> simp
  have hM :
      (Matrix.of fun u v : Fin n → F ↦ MvPolynomial.eval (u - v) P) =
        (∑ α ∈ idxSet, Matrix.vecMulVec (f₁ α) (g₁ α)) +
          (∑ β ∈ idxSet, Matrix.vecMulVec (f₂ β) (g₂ β)) := by
    ext u v
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact hsplit u v
  rw [hM]
  calc
    ((∑ α ∈ idxSet, Matrix.vecMulVec (f₁ α) (g₁ α)) +
        ∑ β ∈ idxSet, Matrix.vecMulVec (f₂ β) (g₂ β)).rank
      ≤ (∑ α ∈ idxSet, Matrix.vecMulVec (f₁ α) (g₁ α)).rank +
          (∑ β ∈ idxSet, Matrix.vecMulVec (f₂ β) (g₂ β)).rank := matrix_rank_add_le _ _
    _ ≤ (∑ α ∈ idxSet, (Matrix.vecMulVec (f₁ α) (g₁ α)).rank) +
          (∑ β ∈ idxSet, (Matrix.vecMulVec (f₂ β) (g₂ β)).rank) :=
        Nat.add_le_add (matrix_rank_sum_le _ _) (matrix_rank_sum_le _ _)
    _ ≤ (∑ _α ∈ idxSet, 1) + (∑ _β ∈ idxSet, 1) :=
        Nat.add_le_add (Finset.sum_le_sum fun α _ ↦ Matrix.rank_vecMulVec_le _ _)
          (Finset.sum_le_sum fun β _ ↦ Matrix.rank_vecMulVec_le _ _)
    _ = 2 * idxSet.card := by simp [Finset.sum_const, Nat.two_mul]

/-! ### Base Optimization Parameter `t_{q,k}` and Its Analytic Properties -/

section TExp

open scoped Topology

/-- Auxiliary degree parameter `d(q, k) = min(k, (q - 1)(1 + log_q k))`. -/
noncomputable def tExpD (q k : ℕ) : ℝ :=
  min (k : ℝ) (((q : ℝ) - 1) * (1 + Real.logb (q : ℝ) (k : ℝ)))

/-- Unfolding identity for `tExpD`. -/
theorem tExpD_def (q k : ℕ) :
    tExpD q k = min (k : ℝ) (((q : ℝ) - 1) * (1 + Real.logb (q : ℝ) (k : ℝ))) := rfl

/-- Auxiliary exponent `(q - 1)(1 - 1 / (k d)) / 2` in the denominator of the `t_{q,k}` ratio. -/
noncomputable def tExpExp (q k : ℕ) : ℝ :=
  ((q : ℝ) - 1) * (1 - 1 / ((k : ℝ) * tExpD q k)) / 2

/-- Unfolding identity for `tExpExp`. -/
theorem tExpExp_def (q k : ℕ) :
    tExpExp q k = ((q : ℝ) - 1) * (1 - 1 / ((k : ℝ) * tExpD q k)) / 2 := rfl

/-- Function `(1 + x + ... + x^{q - 1}) / x ^ tExpExp q k` minimized on `(0, 1)`. -/
noncomputable def tExpRatio (q k : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range q, x ^ j) / x ^ tExpExp q k

/-- Unfolding identity for `tExpRatio`. -/
theorem tExpRatio_def (q k : ℕ) (x : ℝ) :
    tExpRatio q k x = (∑ j ∈ Finset.range q, x ^ j) / x ^ tExpExp q k := rfl

/-- Base constant `t_{q,k} = inf_{0 < x < 1} tExpRatio q k x`. -/
noncomputable def tExp (q k : ℕ) : ℝ :=
  sInf (tExpRatio q k '' Set.Ioo 0 1)

/-- Unfolding identity for `tExp`. -/
theorem tExp_def (q k : ℕ) : tExp q k = sInf (tExpRatio q k '' Set.Ioo 0 1) := rfl

private theorem one_le_tExpD {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 1 ≤ tExpD q k := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_sub : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : 0 ≤ Real.logb (q : ℝ) (k : ℝ) := Real.logb_nonneg hq1 hk1
  rw [tExpD_def]
  exact le_min hk1 (by nlinarith)

/-- `tExpD q k` is positive when `q ≥ 2` and `k ≥ 1`. -/
theorem tExpD_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 0 < tExpD q k :=
  lt_of_lt_of_le zero_lt_one (one_le_tExpD hq hk)

/-- `tExpD q k` is bounded above by `k`. -/
theorem tExpD_le_left (q k : ℕ) : tExpD q k ≤ k :=
  min_le_left _ _

/-- The denominator exponent `tExpExp q k` is nonnegative when `q ≥ 2` and `k ≥ 1`. -/
theorem tExpExp_nonneg {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 0 ≤ tExpExp q k := by
  have hq_sub : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : 1 ≤ tExpD q k := one_le_tExpD hq hk
  have hkd : 1 ≤ (k : ℝ) * tExpD q k := by nlinarith
  have hdiv : 1 / ((k : ℝ) * tExpD q k) ≤ 1 := div_le_one_of_le₀ hkd (by linarith)
  rw [tExpExp_def]
  exact div_nonneg (mul_nonneg hq_sub.le (sub_nonneg.mpr hdiv)) (by norm_num)

/-- The denominator exponent `tExpExp q k` is strictly positive when `q ≥ 2` and `k ≥ 2`. -/
theorem tExpExp_pos_of_two_le {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < tExpExp q k := by
  have hq_sub : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : 1 ≤ tExpD q k := one_le_tExpD hq (by omega)
  have hkd : 1 < (k : ℝ) * tExpD q k := by nlinarith
  have hdiv : 1 / ((k : ℝ) * tExpD q k) < 1 := (div_lt_one (by linarith)).mpr hkd
  rw [tExpExp_def]
  exact div_pos (mul_pos hq_sub (sub_pos.mpr hdiv)) (by norm_num)

/-- The denominator exponent `tExpExp q k` is strictly less than `(q - 1) / 2`. -/
theorem tExpExp_lt_half_sub_one {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    tExpExp q k < ((q : ℝ) - 1) / 2 := by
  have hq_sub : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < tExpD q k := tExpD_pos hq hk
  have hinv_pos : 0 < 1 / ((k : ℝ) * tExpD q k) := div_pos one_pos (mul_pos hk_pos hd_pos)
  rw [tExpExp_def]
  have hlt : 1 - 1 / ((k : ℝ) * tExpD q k) < 1 := by linarith
  have hmul : ((q : ℝ) - 1) * (1 - 1 / ((k : ℝ) * tExpD q k)) < ((q : ℝ) - 1) * 1 :=
    mul_lt_mul_of_pos_left hlt hq_sub
  linarith

/-- For `x ∈ (0, 1)`, the ratio `tExpRatio q k x` is at least `1`. -/
theorem tExpRatio_ge_one {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 1 ≤ tExpRatio q k x := by
  have hq_pos : 0 < q := by omega
  have hnum : 1 ≤ ∑ j ∈ Finset.range q, x ^ j := by
    have hmem : 0 ∈ Finset.range q := Finset.mem_range.mpr hq_pos
    calc
      (1 : ℝ) = x ^ 0 := (pow_zero x).symm
      _ ≤ ∑ j ∈ Finset.range q, x ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg hx.1.le j) hmem
  have hden_pos : 0 < x ^ tExpExp q k := Real.rpow_pos_of_pos hx.1 _
  have hden_le : x ^ tExpExp q k ≤ 1 :=
    Real.rpow_le_one hx.1.le hx.2.le (tExpExp_nonneg hq hk)
  rw [tExpRatio_def, one_le_div hden_pos]
  exact hden_le.trans hnum

/-- The base `tExp q k` is at least `1` whenever `q ≥ 2` and `k ≥ 1`. -/
theorem one_le_tExp {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 1 ≤ tExp q k := by
  rw [tExp_def]
  refine le_csInf ⟨tExpRatio q k (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact tExpRatio_ge_one hq hk hx

/-- The base `tExp q k` is positive whenever `q ≥ 2` and `k ≥ 1`. -/
theorem tExp_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 0 < tExp q k :=
  lt_of_lt_of_le zero_lt_one (one_le_tExp hq hk)

/-- The infimum `tExp q k` is at most `tExpRatio q k x` for every `x ∈ (0, 1)`. -/
theorem tExp_le_tExpRatio {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : tExp q k ≤ tExpRatio q k x := by
  rw [tExp_def]
  refine csInf_le ⟨1, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact tExpRatio_ge_one hq hk hy

private theorem exists_tExpRatio_lt_card {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, tExpRatio q k x < (q : ℝ) := by
  let α : ℝ := tExpExp q k
  have hα_lt : α < ((q : ℝ) - 1) / 2 := tExpExp_lt_half_sub_one hq hk
  let num : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range q, x ^ j
  let den : ℝ → ℝ := fun x ↦ x ^ α
  have hnum_deriv : HasDerivAt num (∑ j ∈ Finset.range q, (j : ℝ) * (1 : ℝ) ^ (j - 1)) 1 := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasStrictDerivAt_pow j 1).hasDerivAt
  have hsum_id : (∑ j ∈ Finset.range q, (j : ℝ) * (1 : ℝ) ^ (j - 1)) =
      (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    have hnat : 2 * (∑ j ∈ Finset.range q, j) = q * (q - 1) := by
      rw [Finset.sum_range_id, mul_comm q (q - 1)]
      have hdiv : 2 ∣ (q - 1) * q := by
        rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
        · exact dvd_mul_of_dvd_left ⟨t, by omega⟩ _
      exact Nat.mul_div_cancel' hdiv
    have hcast : (2 : ℝ) * (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) := by
      have hq1 : 1 ≤ q := by omega
      have hc : ((2 * ∑ j ∈ Finset.range q, j : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hq1, Nat.cast_one] at hc
      exact hc
    simp only [one_pow, mul_one]
    linarith
  rw [hsum_id] at hnum_deriv
  have hden_deriv : HasDerivAt den (α * (1 : ℝ) ^ (α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  simp only [Real.one_rpow, mul_one] at hden_deriv
  have hden_one : den 1 = 1 := Real.one_rpow α
  have hnum_one : num 1 = q := by simp [num]
  have hratio_deriv :
      HasDerivAt (tExpRatio q k)
        (((q : ℝ) * ((q : ℝ) - 1) / 2 * den 1 - num 1 * α) / den 1 ^ 2) 1 := by
    change HasDerivAt (fun x ↦ num x / den x) _ 1
    exact hnum_deriv.div hden_deriv (by rw [hden_one]; exact one_ne_zero)
  have hderiv_val :
      ((q : ℝ) * ((q : ℝ) - 1) / 2 * den 1 - num 1 * α) / den 1 ^ 2 =
        (q : ℝ) * (((q : ℝ) - 1) / 2 - α) := by
    rw [hden_one, hnum_one]
    ring
  rw [hderiv_val] at hratio_deriv
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd_pos : 0 < (q : ℝ) * (((q : ℝ) - 1) / 2 - α) := mul_pos hq_pos (sub_pos.mpr hα_lt)
  have htend := hasDerivAt_iff_tendsto_slope.mp hratio_deriv
  have hev_pos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < slope (tExpRatio q k) 1 x :=
    (htend.mono_left (nhdsLT_le_nhdsNE 1)).eventually (Ioi_mem_nhds hd_pos)
  have hev_Ioo : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨x, hx_Ioo, hx_slope⟩ := (hev_Ioo.and hev_pos).exists
  have hx_lt : x - 1 < 0 := sub_neg.mpr hx_Ioo.2
  rw [slope_def_field] at hx_slope
  have hf_lt : tExpRatio q k x - tExpRatio q k 1 < 0 := by
    by_contra h
    push Not at h
    have hle : (tExpRatio q k x - tExpRatio q k 1) / (x - 1) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos h hx_lt.le
    linarith
  have hrat_one : tExpRatio q k 1 = (q : ℝ) := by
    simp [tExpRatio_def, show (1 : ℝ) ^ tExpExp q k = 1 from Real.one_rpow _]
  refine ⟨x, hx_Ioo, ?_⟩
  linarith

/-- The base `tExp q k` is strictly smaller than `q` for `q ≥ 2` and `k ≥ 1`. -/
theorem tExp_lt_card {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : tExp q k < (q : ℝ) := by
  obtain ⟨x, hx, hfx⟩ := exists_tExpRatio_lt_card hq hk
  exact (tExp_le_tExpRatio hq hk hx).trans_lt hfx

private theorem tExpExp_one {q : ℕ} (hq : 2 ≤ q) : tExpExp q 1 = 0 := by
  have hd1 : tExpD q 1 = 1 := by
    have hq_sub : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    rw [tExpD_def]
    simp [Real.logb_one, hq_sub]
  rw [tExpExp_def, hd1]
  simp

/-- At `k = 1`, `tExpRatio q 1 x` is strictly greater than `1` on `(0, 1)`. -/
theorem one_lt_tExpRatio_one {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    1 < tExpRatio q 1 x := by
  rw [tExpRatio_def, tExpExp_one hq, Real.rpow_zero, div_one]
  have hmem0 : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem1 : 1 ∈ Finset.range q := Finset.mem_range.mpr hq
  have hsum : (x ^ 0 + x ^ 1) ≤ ∑ j ∈ Finset.range q, x ^ j := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range q := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · exact hmem0
      · rw [Finset.mem_singleton.mp hj1]; exact hmem1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ pow_nonneg hx.1.le j)
    simpa [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] using hle
  have hxpos : 1 < 1 + x := by linarith [hx.1]
  rw [pow_zero, pow_one] at hsum
  exact hxpos.trans_le hsum

/-- At `k = 1`, the infimum `tExp q 1` equals `1` (even though it is unattained on `(0, 1)`). -/
theorem tExp_one_eq_one {q : ℕ} (hq : 2 ≤ q) : tExp q 1 = 1 := by
  refine le_antisymm ?_ (one_le_tExp hq le_rfl)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let x : ℝ := min (1 / 2) (ε / (2 * (q : ℝ)))
  have hx_pos : 0 < x := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hq_pos))
  have hx_lt_one : x < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt_one⟩
  have hpow_le : ∀ j ∈ Finset.Ico 1 q, x ^ j ≤ x := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    calc
      x ^ j ≤ x ^ 1 := pow_le_pow_of_le_one hx_pos.le hx_lt_one.le hj1
      _ = x := pow_one x
  have hratio_le : tExpRatio q 1 x ≤ 1 + (q : ℝ) * x := by
    rw [tExpRatio_def, tExpExp_one hq, Real.rpow_zero, div_one]
    have hsplit : (∑ j ∈ Finset.range q, x ^ j) = 1 + ∑ j ∈ Finset.Ico 1 q, x ^ j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < q), pow_zero]
    rw [hsplit]
    have hsum_ico : (∑ j ∈ Finset.Ico 1 q, x ^ j) ≤ ∑ _j ∈ Finset.Ico 1 q, x :=
      Finset.sum_le_sum hpow_le
    have hcard_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.sub_le q 1
    calc
      1 + ∑ j ∈ Finset.Ico 1 q, x ^ j
        ≤ 1 + ∑ _j ∈ Finset.Ico 1 q, x := by linarith
      _ = 1 + ((q - 1 : ℕ) : ℝ) * x := by simp [Finset.sum_const, Nat.card_Ico]
      _ ≤ 1 + (q : ℝ) * x := by nlinarith [hx_pos.le]
  have hqx : (q : ℝ) * x ≤ ε / 2 := by
    have hx_eps : x ≤ ε / (2 * (q : ℝ)) := min_le_right _ _
    calc
      (q : ℝ) * x ≤ (q : ℝ) * (ε / (2 * (q : ℝ))) := mul_le_mul_of_nonneg_left hx_eps hq_pos.le
      _ = ε / 2 := by field_simp [hq_pos.ne']
  calc
    tExp q 1 ≤ tExpRatio q 1 x := tExp_le_tExpRatio hq le_rfl hx_Ioo
    _ ≤ 1 + (q : ℝ) * x := hratio_le
    _ ≤ 1 + ε := by linarith

/-- At `k = 1`, the infimum `tExp q 1 = 1` is not attained at any point `x ∈ (0, 1)`. -/
theorem not_exists_tExpRatio_eq_tExp_one {q : ℕ} (hq : 2 ≤ q) :
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, tExpRatio q 1 x = tExp q 1 := by
  rintro ⟨x, hx, hxeq⟩
  have h1 : 1 < tExpRatio q 1 x := one_lt_tExpRatio_one hq hx
  rw [hxeq, tExp_one_eq_one hq] at h1
  exact lt_irrefl (1 : ℝ) h1

/-- For `k ≥ 2`, the infimum `tExp q k` is attained at some point `x ∈ (0, 1)`. -/
theorem exists_tExpRatio_eq_tExp_of_two_le {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, tExpRatio q k x = tExp q k := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨x₀, hx₀, hfx₀⟩ := exists_tExpRatio_lt_card hq hk1
  let α : ℝ := tExpExp q k
  have hα_pos : 0 < α := tExpExp_pos_of_two_le hq hk
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let c : ℝ := ((q : ℝ) + 1)⁻¹ ^ α⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _
  let a : ℝ := min x₀ c
  have ha_pos : 0 < a := lt_min hx₀.1 hc_pos
  have ha_le_x₀ : a ≤ x₀ := min_le_left _ _
  have ha_le_one : a ≤ 1 := ha_le_x₀.trans hx₀.2.le
  have hx₀_Icc : x₀ ∈ Set.Icc a 1 := ⟨ha_le_x₀, hx₀.2.le⟩
  have hcont : ContinuousOn (tExpRatio q k) (Set.Icc a 1) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_finsetSum _ fun j _ ↦ continuous_pow j).continuousOn
    · intro y hy
      exact (Real.continuousAt_rpow_const y α
        (Or.inl (lt_of_lt_of_le ha_pos hy.1).ne')).continuousWithinAt
    · intro y hy
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le ha_pos hy.1) α).ne'
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr ha_le_one⟩ hcont
  have hrat_one : tExpRatio q k 1 = (q : ℝ) := by
    simp [tExpRatio_def, show (1 : ℝ) ^ tExpExp q k = 1 from Real.one_rpow _]
  have hxmin_lt_one : xmin < 1 := by
    refine lt_of_le_of_ne hxmin_mem.2 fun h ↦ ?_
    have hle : tExpRatio q k xmin ≤ tExpRatio q k x₀ := hxmin_min hx₀_Icc
    rw [h, hrat_one] at hle
    linarith
  have hxmin_Ioo : xmin ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le ha_pos hxmin_mem.1, hxmin_lt_one⟩
  have hmin_all : ∀ y ∈ Set.Ioo (0 : ℝ) 1, tExpRatio q k xmin ≤ tExpRatio q k y := by
    intro y hy
    by_cases hya : a ≤ y
    · exact hxmin_min ⟨hya, hy.2.le⟩
    · push Not at hya
      have hy_le_c : y ≤ c := hya.le.trans (min_le_right _ _)
      have hyα_le : y ^ α ≤ ((q : ℝ) + 1)⁻¹ := by
        calc
          y ^ α ≤ c ^ α := Real.rpow_le_rpow hy.1.le hy_le_c hα_pos.le
          _ = ((q : ℝ) + 1)⁻¹ := by
            dsimp [c]
            rw [← Real.rpow_mul (inv_pos.mpr (by linarith)).le, inv_mul_cancel₀ hα_pos.ne',
              Real.rpow_one]
      have hyα_pos : 0 < y ^ α := Real.rpow_pos_of_pos hy.1 α
      have hnum : 1 ≤ ∑ j ∈ Finset.range q, y ^ j := by
        have hmem : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
        calc
          (1 : ℝ) = y ^ 0 := (pow_zero y).symm
          _ ≤ ∑ j ∈ Finset.range q, y ^ j :=
            Finset.single_le_sum (fun j _ ↦ pow_nonneg hy.1.le j) hmem
      have hdiv_ge : (q : ℝ) + 1 ≤ tExpRatio q k y := by
        rw [tExpRatio_def]
        have hinv : (q : ℝ) + 1 ≤ (y ^ α)⁻¹ := by
          rw [← inv_inv ((q : ℝ) + 1)]
          exact inv_anti₀ hyα_pos hyα_le
        calc
          (q : ℝ) + 1 ≤ (y ^ α)⁻¹ := hinv
          _ = 1 / y ^ α := (one_div _).symm
          _ ≤ (∑ j ∈ Finset.range q, y ^ j) / y ^ α :=
            div_le_div_of_nonneg_right hnum hyα_pos.le
      have hxmin_le : tExpRatio q k xmin ≤ tExpRatio q k x₀ := hxmin_min hx₀_Icc
      linarith
  refine ⟨xmin, hxmin_Ioo, le_antisymm ?_ (tExp_le_tExpRatio hq hk1 hxmin_Ioo)⟩
  rw [tExp_def]
  refine le_csInf ⟨tExpRatio q k xmin, xmin, hxmin_Ioo, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin_all y hy

end TExp

end Papers.arxiv_2212_12754
