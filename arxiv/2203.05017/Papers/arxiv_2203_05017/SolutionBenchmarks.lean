module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.JumpProjection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmark Solution Multiplicity and Uniqueness at `F₀ = 0.4`

Formalization of the concrete steady-state solution counts in Subsection 4.3 of
Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*
(`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`, line 616).

At the benchmark parameters `(γ, ζ, F, F₀) = (0.0783, 0.025, 0.1, 0.4)`, we prove that:
1. At `Ω = 0.67` (strictly inside the multi-valued band), Eq. `(A0)` has **exactly five** real
   roots `A₀ 0 < ⋯ < A₀ 4` and system `(1d)`–`(1e)` has **exactly five** positive-amplitude
   physical solutions `(A₀ i, B i)`.
2. At `Ω = 0.1` (below the multi-valued band), Eq. `(A0)` has a **unique** real root `A₀` and
   system `(1d)`–`(1e)` has a **unique** positive-amplitude solution `(A₀, A₁)`.

## Main declarations

* `Papers.arxiv_2203_05017.benchmark_five_steadyStates_at_0_67`:
  exact five-solution certification and completeness at `(Ω, F₀) = (0.67, 0.4)`.
* `Papers.arxiv_2203_05017.benchmark_unique_steadyState_at_0_1`:
  global uniqueness of the steady-state solution at `(Ω, F₀) = (0.1, 0.4)`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.3,
  , line 616):
  `Papers.arxiv_2203_05017.benchmark_five_steadyStates_at_0_67`,
  `Papers.arxiv_2203_05017.benchmark_unique_steadyState_at_0_1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Homogeneous Polynomial Enclosure and Root Helpers -/

private def lAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: lAdd xs ys

private def lScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: lScale c xs

private def lMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => lAdd (lScale x ys) (0 :: lMul xs ys)

private def lPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => lMul xs (lPow xs n)

private def lHomShift (q p r : ℤ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: cs => lAdd (lScale c (lPow [q, q] cs.length)) (lMul [p, r] (lHomShift q p r cs))

private def lEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * lEval cs x

private def lEvalHom : ℕ → List ℤ → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | n, c :: cs, u, v => (c : ℝ) * v ^ n + u * lEvalHom (n - 1) cs u v

private lemma lAdd_length (xs ys : List ℤ) : (lAdd xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [lAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd]
    | cons y ys => have := ih ys; simp only [lAdd, List.length_cons]; omega

private lemma lScale_length (c : ℤ) (xs : List ℤ) : (lScale c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lScale, ih]

private lemma lMul_pair_nonempty_length (a b : ℤ) {ys : List ℤ} (hy : ys ≠ []) :
    lMul [a, b] ys ≠ [] ∧ (lMul [a, b] ys).length ≤ ys.length + 1 := by
  cases ys with
  | nil => exact (hy rfl).elim
  | cons y ys' =>
    have h1 : lMul [a, b] (y :: ys') =
        lAdd (lScale a (y :: ys')) (0 :: lAdd (lScale b (y :: ys')) [0]) := by simp [lMul]
    have h2 : (lAdd (lScale b (y :: ys')) [0]).length ≤ ys'.length + 1 :=
      (lAdd_length _ _).trans (by rw [lScale_length]; simp)
    have h3 : (lMul [a, b] (y :: ys')).length ≤ ys'.length + 2 := by
      rw [h1]; exact (lAdd_length _ _).trans (by rw [lScale_length]; simp; omega)
    exact ⟨by rw [h1]; simp [lScale, lAdd], by simpa using h3⟩

private lemma lPow_nonempty_length (a b : ℤ) (n : ℕ) :
    lPow [a, b] n ≠ [] ∧ (lPow [a, b] n).length ≤ n + 1 := by
  induction n with
  | zero => simp [lPow]
  | succ n ih => have h := lMul_pair_nonempty_length a b ih.1; exact ⟨h.1, h.2.trans (by omega)⟩

private lemma lHomShift_nonempty_length (q p r : ℤ) (xs : List ℤ) (hxs : xs ≠ []) :
    lHomShift q p r xs ≠ [] ∧ (lHomShift q p r xs).length ≤ xs.length := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShift]
    | cons d ds =>
      have hsub := ih (by simp)
      have hm := lMul_pair_nonempty_length p r hsub.1
      have hdef : lHomShift q p r (c :: d :: ds) =
          lAdd (lScale c (lPow [q, q] (d :: ds).length))
            (lMul [p, r] (lHomShift q p r (d :: ds))) := rfl
      have hadd : (lHomShift q p r (c :: d :: ds)).length ≤ (c :: d :: ds).length := by
        rw [hdef]; refine (lAdd_length _ _).trans (max_le ?_ ?_)
        · rw [lScale_length]; exact (lPow_nonempty_length q q _).2.trans (by simp)
        · exact hm.2.trans (by simp at hsub ⊢; omega)
      have hne : lHomShift q p r (c :: d :: ds) ≠ [] := by
        rw [hdef]
        cases hP : lScale c (lPow [q, q] (d :: ds).length) with
        | nil =>
          have h0 : (lScale c (lPow [q, q] (d :: ds).length)).length = 0 := by rw [hP]; rfl
          rw [lScale_length] at h0
          exact ((lPow_nonempty_length q q _).1 (List.length_eq_zero_iff.mp h0)).elim
        | cons u us =>
          cases hQ : lMul [p, r] (lHomShift q p r (d :: ds)) with
          | nil => exact (hm.1 hQ).elim
          | cons v vs => simp [lAdd]
      exact ⟨hne, hadd⟩

private lemma lEvalHom_lAdd (n : ℕ) (xs ys : List ℤ) (u v : ℝ) :
    lEvalHom n (lAdd xs ys) u v = lEvalHom n xs u v + lEvalHom n ys u v := by
  induction xs generalizing n ys with
  | nil => simp [lAdd, lEvalHom]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd, lEvalHom]
    | cons y ys => simp [lAdd, lEvalHom, ih (n - 1) ys]; ring

private lemma lEvalHom_lScale (n : ℕ) (c : ℤ) (xs : List ℤ) (u v : ℝ) :
    lEvalHom n (lScale c xs) u v = (c : ℝ) * lEvalHom n xs u v := by
  induction xs generalizing n with
  | nil => simp [lScale, lEvalHom]
  | cons x xs ih => simp [lScale, lEvalHom, ih (n - 1)]; ring

private lemma lEvalHom_succ (k : ℕ) (ys : List ℤ) (u v : ℝ) (hlen : ys.length ≤ k + 1) :
    lEvalHom (k + 1) ys u v = v * lEvalHom k ys u v := by
  induction ys generalizing k with
  | nil => simp [lEvalHom]
  | cons y ys ih =>
    cases ys with
    | nil => simp [lEvalHom, pow_succ]; ring
    | cons y' ys' =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
        have h1 : lEvalHom (k' + 1 + 1) (y :: y' :: ys') u v =
            (y : ℝ) * v ^ (k' + 1 + 1) + u * lEvalHom (k' + 1) (y' :: ys') u v := rfl
        have h2 : lEvalHom (k' + 1) (y :: y' :: ys') u v =
            (y : ℝ) * v ^ (k' + 1) + u * lEvalHom k' (y' :: ys') u v := rfl
        rw [h1, ih k' (by simpa using hlen), h2, pow_succ]; ring

private lemma lEvalHom_lMul (n m : ℕ) (xs ys : List ℤ) (u v : ℝ)
    (hx : xs.length ≤ n + 1) (hy : ys.length ≤ m + 1) :
    lEvalHom (n + m) (lMul xs ys) u v = lEvalHom n xs u v * lEvalHom m ys u v := by
  induction xs generalizing n with
  | nil => simp [lMul, lEvalHom]
  | cons x xs ih =>
    rw [lMul, lEvalHom_lAdd, lEvalHom_lScale]
    have hs : lEvalHom (n + m) ys u v = v ^ n * lEvalHom m ys u v := by
      clear hx ih; induction n with
      | zero => simp
      | succ n' ihn => rw [Nat.succ_add, lEvalHom_succ _ ys u v (by omega), ihn, pow_succ]; ring
    cases xs with
    | nil => simp [lMul, lEvalHom, hs]; ring
    | cons x' xs' =>
      cases n with
      | zero => simp at hx
      | succ n' =>
        have htail : lEvalHom (n' + 1 + m) (0 :: lMul (x' :: xs') ys) u v =
            u * (lEvalHom n' (x' :: xs') u v * lEvalHom m ys u v) := by
          have hstep : lEvalHom (n' + 1 + m) (0 :: lMul (x' :: xs') ys) u v =
              (0 : ℝ) * v ^ (n' + 1 + m) +
                u * lEvalHom (n' + 1 + m - 1) (lMul (x' :: xs') ys) u v := by simp [lEvalHom]
          rw [hstep, show n' + 1 + m - 1 = n' + m by omega, ih n' (by simpa using hx)]; ring
        have hlhs : lEvalHom (n' + 1) (x :: x' :: xs') u v =
            (x : ℝ) * v ^ (n' + 1) + u * lEvalHom n' (x' :: xs') u v := rfl
        rw [hs, htail, hlhs]; ring

private lemma lEvalHom_lPow_add (q : ℤ) (n : ℕ) (u v : ℝ) :
    lEvalHom n (lPow [q, q] n) u v = ((q : ℝ) * (u + v)) ^ n := by
  induction n with
  | zero => simp [lPow, lEvalHom]
  | succ n ih =>
    rw [lPow, show n + 1 = 1 + n by omega,
      lEvalHom_lMul 1 n [q, q] (lPow [q, q] n) u v (by simp) (lPow_nonempty_length q q n).2, ih]
    simp only [lEvalHom, pow_succ]; ring

private lemma lEvalHom_lHomShift {q p r : ℤ} {u v : ℝ} (hne : (q : ℝ) * (u + v) ≠ 0)
    (xs : List ℤ) (hxs : xs ≠ []) :
    lEvalHom (xs.length - 1) (lHomShift q p r xs) u v =
      ((q : ℝ) * (u + v)) ^ (xs.length - 1) *
        lEval xs (((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v))) := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShift, lEvalHom, lEval]
    | cons d ds =>
      simp only [lHomShift, List.length_cons, Nat.add_sub_cancel]
      rw [lEvalHom_lAdd, lEvalHom_lScale, lEvalHom_lPow_add]
      have hmul := lEvalHom_lMul 1 ds.length [p, r] (lHomShift q p r (d :: ds)) u v (by simp)
        ((lHomShift_nonempty_length q p r (d :: ds) (by simp)).2.trans (by simp))
      rw [show 1 + ds.length = ds.length + 1 by omega] at hmul
      rw [hmul, show ds.length = (d :: ds).length - 1 by simp, ih (by simp)]
      have hpr : lEvalHom 1 [p, r] u v = (p : ℝ) * v + (r : ℝ) * u := by
        simp only [lEvalHom, pow_one]; ring
      set x : ℝ := ((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v))
      set y : ℝ := (q : ℝ) * (u + v)
      have hyx : y * x = (p : ℝ) * v + (r : ℝ) * u := mul_div_cancel₀ _ hne
      have hev : lEval (c :: d :: ds) x = (c : ℝ) + x * lEval (d :: ds) x := rfl
      rw [hpr, hev, ← hyx]; ring

private lemma lEvalHom_pos {n : ℕ} {xs : List ℤ} {u v : ℝ}
    (hlen : xs.length = n + 1) (hpos : xs.all (· > 0) = true)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < lEvalHom n xs u v := by
  induction xs generalizing n with
  | nil => simp at hlen
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    have hc : (0 : ℝ) < c := Int.cast_pos.mpr hpos.1
    cases cs with
    | nil => have hn0 : n = 0 := by simp at hlen; omega
             subst hn0; simp [lEvalHom, hc]
    | cons d ds =>
      have hlen' : (d :: ds).length = (n - 1) + 1 := by simp at hlen ⊢; omega
      have htail := ih hlen' hpos.2
      rw [lEvalHom]
      rcases hu.eq_or_lt with rfl | hu_pos
      · have hv_pos : 0 < v := by linarith
        rw [zero_mul, add_zero]; positivity
      · have h1 : 0 ≤ (c : ℝ) * v ^ n := by positivity
        have h2 : 0 < u * lEvalHom (n - 1) (d :: ds) u v := mul_pos hu_pos htail
        linarith

private lemma lEval_pos_Icc {xs : List ℤ} {p r q : ℤ} (hq : 0 < q) (hpr : p < r) (hxs : xs ≠ [])
    (hcert : ((lHomShift q p r xs).length == xs.length &&
      (lHomShift q p r xs).all (· > 0)) = true) :
    ∀ x ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / q), 0 < lEval xs x := by
  intro x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  have hqR : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have hprR : (p : ℝ) < r := Int.cast_lt.mpr hpr
  set u : ℝ := (q : ℝ) * x - p
  set v : ℝ := (r : ℝ) - (q : ℝ) * x
  have hu : 0 ≤ u := sub_nonneg.mpr (by have := (div_le_iff₀ hqR).mp hx.1; rwa [mul_comm] at this)
  have hv : 0 ≤ v := sub_nonneg.mpr (by have := (le_div_iff₀ hqR).mp hx.2; rwa [mul_comm])
  have huv : u + v = (r : ℝ) - p := by simp only [u, v]; ring
  have huv_pos : 0 < u + v := by linarith
  have hne : (q : ℝ) * (u + v) ≠ 0 := (mul_pos hqR huv_pos).ne'
  have hx_eq : ((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v)) = x := by
    rw [huv]; simp only [u, v]; field_simp [hqR.ne', (sub_pos.mpr hprR).ne']; ring
  have hid := lEvalHom_lHomShift (p := p) (r := r) hne xs hxs
  rw [hx_eq] at hid
  have hlen : (lHomShift q p r xs).length = (xs.length - 1) + 1 := by
    rw [hcert.1]; cases xs with
    | nil => exact (hxs rfl).elim
    | cons _ _ => simp
  have hpos := lEvalHom_pos hlen hcert.2 hu hv huv_pos
  rw [hid] at hpos
  exact (mul_pos_iff_of_pos_left (pow_pos (mul_pos hqR huv_pos) _)).mp hpos

private lemma lEval_map_mul (xs : List ℤ) (s : ℤ) (a : ℝ) :
    lEval (xs.map (· * s)) a = (s : ℝ) * lEval xs a := by
  induction xs with
  | nil => simp [lEval]
  | cons c cs ih => simp only [List.map_cons, lEval, Int.cast_mul, ih]; ring

private lemma steadyFn_root_of_opp_signs (Ω a b : ℝ) {γ ζ F F₀ : ℝ} (hab : a < b)
    (hopp : (steadyFn Ω a γ ζ F F₀ < 0 ∧ 0 < steadyFn Ω b γ ζ F F₀) ∨
      (0 < steadyFn Ω a γ ζ F F₀ ∧ steadyFn Ω b γ ζ F F₀ < 0)) :
    ∃ r ∈ Set.Ioo a b, steadyFn Ω r γ ζ F F₀ = 0 := by
  have hcont : Continuous fun x ↦ steadyFn Ω x γ ζ F F₀ := by
    simp_rw [steadyFn_eq_factored]; fun_prop
  rcases hopp with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab.le hcont.continuousOn ⟨hfa.le, hfb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab.le hcont.continuousOn ⟨hfb.le, hfa.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩

private lemma physical_five_of_steadyFn_roots {Ω F₀ : ℝ} {A₀ : Fin 5 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, steadyFn Ω (A₀ i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hF0 : 0 < F₀) : ∃ B : Fin 5 → ℝ, (∀ i, 0 < B i) ∧ Function.Injective B ∧
      (∀ i, ImplicitSteadyState Ω (A₀ i) (B i) benchmarkGamma benchmarkZeta benchmarkF F₀) ∧
      (∀ i, steadyFnA1 Ω (B i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hex : ∀ i, ∃ b > 0,
      ImplicitSteadyState Ω (A₀ i) b benchmarkGamma benchmarkZeta benchmarkF F₀ := fun i ↦
    (exists_pos_implicitSteadyState_iff_steadyFn_eq_zero hγ hF hF0).mpr (hroots i)
  let B : Fin 5 → ℝ := fun i ↦ (hex i).choose
  refine ⟨B, fun i ↦ (hex i).choose_spec.1, fun i j hij ↦ ?_, fun i ↦ (hex i).choose_spec.2,
    fun i ↦ (steadyFnA1_eq_zero_iff hγ.ne').mpr ⟨A₀ i, (hex i).choose_spec.2⟩⟩
  have hi : A₀ i = cardanoA0 (B i) benchmarkGamma F₀ := (eq1e_iff_eq_cardanoA0 hγ.ne').mp
    ((implicitSteadyState_iff ..).mp (hex i).choose_spec.2).2
  have hj : A₀ j = cardanoA0 (B j) benchmarkGamma F₀ := (eq1e_iff_eq_cardanoA0 hγ.ne').mp
    ((implicitSteadyState_iff ..).mp (hex j).choose_spec.2).2
  rw [hij] at hi; exact hmono.injective (hi.trans hj.symm)

/-! ### 2. Exact Five-Solution Completeness at `(Ω, F₀) = (0.67, 0.4)` -/

private def benchFInts : List ℤ :=
  [-64000000000, 287296000000, -324213536000, -108054000000, 224952768000,
   63464799672, -36785340000, -55043130420, 0, 12001217175]

private def benchDFInts : List ℤ :=
  [287296000000, -648427072000, -324162000000, 899811072000,
   317323998360, -220712040000, -385301912940, 0, 108010954575]

private lemma lEval_benchFInts (a : ℝ) :
    lEval benchFInts a =
      1000000000000 * steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
  rw [steadyFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  simp only [benchFInts, lEval]; ring

private lemma lEval_benchDFInts (a : ℝ) :
    lEval benchDFInts a = 1000000000000 *
      deriv (fun x ↦ steadyFn (67 / 100) x benchmarkGamma benchmarkZeta benchmarkF (2 / 5)) a := by
  rw [deriv_steadyFn_A0_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  simp only [benchDFInts, lEval]; ring

private lemma bench067_lHom_pos {p r s : ℤ} (hpr : p < r)
    (hcert : ((lHomShift 10000 p r (benchFInts.map (· * s))).length ==
        (benchFInts.map (· * s)).length &&
      (lHomShift 10000 p r (benchFInts.map (· * s))).all (· > 0)) = true) :
    ∀ a ∈ Set.Icc ((p : ℝ) / 10000) ((r : ℝ) / 10000),
      steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := by
  intro a ha hz
  have hpos := lEval_pos_Icc (by decide) hpr (by simp [benchFInts]) hcert a ha
  rw [lEval_map_mul, lEval_benchFInts, hz, mul_zero, mul_zero] at hpos; linarith

private lemma bench067_unique_in {p r s : ℤ} (hpr : p < r) (hs : s = 1 ∨ s = -1)
    (hcert : ((lHomShift 10000 p r (benchDFInts.map (· * s))).length ==
        (benchDFInts.map (· * s)).length &&
      (lHomShift 10000 p r (benchDFInts.map (· * s))).all (· > 0)) = true)
    {a b : ℝ} (ha : a ∈ Set.Icc ((p : ℝ) / 10000) ((r : ℝ) / 10000))
    (hb : b ∈ Set.Icc ((p : ℝ) / 10000) ((r : ℝ) / 10000))
    (hfa : steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0)
    (hfb : steadyFn (67 / 100) b benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0) : a = b := by
  have hcont : Continuous fun x ↦
      steadyFn (67 / 100) x benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
    simp_rw [steadyFn_eq_factored]; fun_prop
  have hpos := lEval_pos_Icc (by decide) hpr (by simp [benchDFInts]) hcert
  rcases hs with rfl | rfl
  · refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_).injOn
      ha hb (hfa.trans hfb.symm)
    rw [interior_Icc] at hx
    have hx' := hpos x ⟨hx.1.le, hx.2.le⟩
    rw [lEval_map_mul, lEval_benchDFInts] at hx'; linarith
  · refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_).injOn
      ha hb (hfa.trans hfb.symm)
    rw [interior_Icc] at hx
    have hx' := hpos x ⟨hx.1.le, hx.2.le⟩
    rw [lEval_map_mul, lEval_benchDFInts] at hx'; linarith

private lemma bench067_no_root_1 : ∀ a ∈ Set.Icc (0 : ℝ) (4736 / 10000),
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  bench067_lHom_pos (p := 0) (r := 4736) (s := -1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma bench067_no_root_2 : ∀ a ∈ Set.Icc (4737 / 10000 : ℝ) (5430 / 10000),
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  bench067_lHom_pos (p := 4737) (r := 5430) (s := 1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma bench067_no_root_3 : ∀ a ∈ Set.Icc (5431 / 10000 : ℝ) (10110 / 10000),
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  bench067_lHom_pos (p := 5431) (r := 10110) (s := -1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma bench067_no_root_4 : ∀ a ∈ Set.Icc (10111 / 10000 : ℝ) (14372 / 10000),
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  bench067_lHom_pos (p := 10111) (r := 14372) (s := 1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma bench067_no_root_5 : ∀ a ∈ Set.Icc (14373 / 10000 : ℝ) (16579 / 10000),
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  bench067_lHom_pos (p := 14373) (r := 16579) (s := -1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma bench067_no_root_6 : ∀ a ∈ Set.Icc (16580 / 10000 : ℝ) (173 / 100),
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  bench067_lHom_pos (p := 16580) (r := 17300) (s := 1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma bench067_no_root_hi : ∀ a : ℝ, (173 / 100 : ℝ) ≤ a →
    steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := by
  intro a ha hz
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hcub := (pos_and_cube_lt_of_steadyFn_eq_zero hγ hF (by norm_num) hz).2
  have hp3 : (173 / 100 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
  rw [benchmarkGamma_def] at hcub; linarith

/-- Concrete five-solution benchmark at `(Ω, F₀) = (0.67, 0.4)` and
`(γ, ζ, F) = (0.0783, 0.025, 0.1)`: there exist exactly five strictly ordered positive real roots
`A₀ 0 < ⋯ < A₀ 4` of Eq. `(A0)` (located inside tight intervals near
`0.473655, 0.543065, 1.011057, 1.437288, 1.657998`), with pairwise distinct positive AC amplitudes
`B i > 0` solving `(1d)`–`(1e)` and `(A1-b)`, and every real root of `steadyFn` and positive-`A₁`
solution of `ImplicitSteadyState` coincides with one of these five solutions. -/
theorem benchmark_five_steadyStates_at_0_67 :
    ∃ A₀ B : Fin 5 → ℝ,
      A₀ 0 ∈ Set.Ioo (473654 / 1000000 : ℝ) (473656 / 1000000) ∧
      A₀ 1 ∈ Set.Ioo (543064 / 1000000 : ℝ) (543066 / 1000000) ∧
      A₀ 2 ∈ Set.Ioo (1011056 / 1000000 : ℝ) (1011058 / 1000000) ∧
      A₀ 3 ∈ Set.Ioo (1437287 / 1000000 : ℝ) (1437289 / 1000000) ∧
      A₀ 4 ∈ Set.Ioo (1657997 / 1000000 : ℝ) (1657999 / 1000000) ∧
      StrictMono A₀ ∧ (∀ i, 0 < B i) ∧ Function.Injective B ∧
      (∀ i, steadyFn (67 / 100) (A₀ i) benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0) ∧
      (∀ i, ImplicitSteadyState (67 / 100) (A₀ i) (B i)
        benchmarkGamma benchmarkZeta benchmarkF (2 / 5)) ∧
      (∀ i, steadyFnA1 (67 / 100) (B i) benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0) ∧
      (∀ a : ℝ, steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 →
        ∃ i : Fin 5, a = A₀ i) ∧
      (∀ a b : ℝ, 0 < b →
        ImplicitSteadyState (67 / 100) a b benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
        ∃ i : Fin 5, a = A₀ i ∧ b = B i) := by
  have heq : ∀ a, steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) =
      ((783 / 10000 : ℝ) * a ^ 3 - 2 / 5) *
        ((5 * (783 / 10000) * a ^ 3 - 2 * a * (67 / 100) ^ 2 + 2 / 5) ^ 2 +
          16 * (67 / 100) ^ 2 * (25 / 1000) ^ 2 * a ^ 2) +
        6 * (783 / 10000) * (1 / 10) ^ 2 * a ^ 3 := fun a ↦ by
    rw [steadyFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  obtain ⟨a₀, ha₀, hr₀⟩ := steadyFn_root_of_opp_signs (67 / 100) (473654 / 1000000)
    (473656 / 1000000) (by norm_num) (Or.inl ⟨by rw [heq]; norm_num, by rw [heq]; norm_num⟩)
  obtain ⟨a₁, ha₁, hr₁⟩ := steadyFn_root_of_opp_signs (67 / 100) (543064 / 1000000)
    (543066 / 1000000) (by norm_num) (Or.inr ⟨by rw [heq]; norm_num, by rw [heq]; norm_num⟩)
  obtain ⟨a₂, ha₂, hr₂⟩ := steadyFn_root_of_opp_signs (67 / 100) (1011056 / 1000000)
    (1011058 / 1000000) (by norm_num) (Or.inl ⟨by rw [heq]; norm_num, by rw [heq]; norm_num⟩)
  obtain ⟨a₃, ha₃, hr₃⟩ := steadyFn_root_of_opp_signs (67 / 100) (1437287 / 1000000)
    (1437289 / 1000000) (by norm_num) (Or.inr ⟨by rw [heq]; norm_num, by rw [heq]; norm_num⟩)
  obtain ⟨a₄, ha₄, hr₄⟩ := steadyFn_root_of_opp_signs (67 / 100) (1657997 / 1000000)
    (1657999 / 1000000) (by norm_num) (Or.inl ⟨by rw [heq]; norm_num, by rw [heq]; norm_num⟩)
  let A₀ : Fin 5 → ℝ := ![a₀, a₁, a₂, a₃, a₄]
  have hmono : StrictMono A₀ := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i <;> simp [A₀] <;> linarith [ha₀.2, ha₁.1, ha₁.2, ha₂.1, ha₂.2, ha₃.1, ha₃.2, ha₄.1]
  have hroots : ∀ i,
      steadyFn (67 / 100) (A₀ i) benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 := fun i ↦ by
    fin_cases i <;> simp [A₀, hr₀, hr₁, hr₂, hr₃, hr₄]
  obtain ⟨B, hB_pos, hB_inj, hImp, hA1⟩ :=
    physical_five_of_steadyFn_roots hmono hroots (by norm_num)
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have h0_mem : a₀ ∈ Set.Icc (4736 / 10000 : ℝ) (4737 / 10000) :=
    ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
  have h1_mem : a₁ ∈ Set.Icc (5430 / 10000 : ℝ) (5431 / 10000) :=
    ⟨by linarith [ha₁.1], by linarith [ha₁.2]⟩
  have h2_mem : a₂ ∈ Set.Icc (10110 / 10000 : ℝ) (10111 / 10000) :=
    ⟨by linarith [ha₂.1], by linarith [ha₂.2]⟩
  have h3_mem : a₃ ∈ Set.Icc (14372 / 10000 : ℝ) (14373 / 10000) :=
    ⟨by linarith [ha₃.1], by linarith [ha₃.2]⟩
  have h4_mem : a₄ ∈ Set.Icc (16579 / 10000 : ℝ) (16580 / 10000) :=
    ⟨by linarith [ha₄.1], by linarith [ha₄.2]⟩
  have hall : ∀ a : ℝ, steadyFn (67 / 100) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 →
      ∃ i : Fin 5, a = A₀ i := by
    intro a ha
    have ha_pos := pos_of_steadyFn_eq_zero hγ hF (by norm_num) ha
    by_cases c1 : a ≤ 4736 / 10000
    · exact False.elim (bench067_no_root_1 a ⟨ha_pos.le, c1⟩ ha)
    by_cases c2 : a ≤ 4737 / 10000
    · exact ⟨0, (bench067_unique_in (p := 4736) (r := 4737) (s := 1) (by decide) (Or.inl rfl)
        (by decide) ⟨by linarith, c2⟩ h0_mem ha hr₀).trans (by simp [A₀])⟩
    by_cases c3 : a ≤ 5430 / 10000
    · exact False.elim (bench067_no_root_2 a ⟨by linarith, c3⟩ ha)
    by_cases c4 : a ≤ 5431 / 10000
    · exact ⟨1, (bench067_unique_in (p := 5430) (r := 5431) (s := -1) (by decide) (Or.inr rfl)
        (by decide) ⟨by linarith, c4⟩ h1_mem ha hr₁).trans (by simp [A₀])⟩
    by_cases c5 : a ≤ 10110 / 10000
    · exact False.elim (bench067_no_root_3 a ⟨by linarith, c5⟩ ha)
    by_cases c6 : a ≤ 10111 / 10000
    · exact ⟨2, (bench067_unique_in (p := 10110) (r := 10111) (s := 1) (by decide) (Or.inl rfl)
        (by decide) ⟨by linarith, c6⟩ h2_mem ha hr₂).trans (by simp [A₀])⟩
    by_cases c7 : a ≤ 14372 / 10000
    · exact False.elim (bench067_no_root_4 a ⟨by linarith, c7⟩ ha)
    by_cases c8 : a ≤ 14373 / 10000
    · exact ⟨3, (bench067_unique_in (p := 14372) (r := 14373) (s := -1) (by decide) (Or.inr rfl)
        (by decide) ⟨by linarith, c8⟩ h3_mem ha hr₃).trans (by simp [A₀])⟩
    by_cases c9 : a ≤ 16579 / 10000
    · exact False.elim (bench067_no_root_5 a ⟨by linarith, c9⟩ ha)
    by_cases c10 : a ≤ 16580 / 10000
    · exact ⟨4, (bench067_unique_in (p := 16579) (r := 16580) (s := 1) (by decide) (Or.inl rfl)
        (by decide) ⟨by linarith, c10⟩ h4_mem ha hr₄).trans (by simp [A₀])⟩
    by_cases c11 : a ≤ 173 / 100
    · exact False.elim (bench067_no_root_6 a ⟨by linarith, c11⟩ ha)
    exact False.elim (bench067_no_root_hi a (le_of_not_ge c11) ha)
  refine ⟨A₀, B, ha₀, ha₁, ha₂, ha₃, ha₄, hmono, hB_pos, hB_inj, hroots, hImp, hA1, hall, ?_⟩
  intro a b hb himp
  obtain ⟨i, rfl⟩ := hall a (steadyFn_eq_zero_of_implicitSteadyState himp)
  have ha_pos := pos_of_steadyFn_eq_zero hγ hF (by norm_num) (hroots i)
  have h1e1 := ((implicitSteadyState_iff ..).mp himp).2
  have h1e2 := ((implicitSteadyState_iff ..).mp (hImp i)).2
  rw [eq1e_def] at h1e1 h1e2
  have hsq : b ^ 2 = (B i) ^ 2 := by
    have : (3 / 2) * benchmarkGamma * A₀ i * (b ^ 2 - (B i) ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  exact ⟨i, rfl, by rwa [sq_eq_sq_iff_abs_eq_abs, abs_of_pos hb, abs_of_pos (hB_pos i)] at hsq⟩

/-! ### 3. Unique Steady-State Solution at `(Ω, F₀) = (0.1, 0.4)` -/

private lemma pos_hom9 {u v c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u ∨ 0 < v)
    (hc : 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      0 < c5 ∧ 0 < c6 ∧ 0 < c7 ∧ 0 < c8 ∧ 0 < c9) :
    0 < c0 * u ^ 9 + c1 * u ^ 8 * v + c2 * u ^ 7 * v ^ 2 + c3 * u ^ 6 * v ^ 3 +
        c4 * u ^ 5 * v ^ 4 + c5 * u ^ 4 * v ^ 5 + c6 * u ^ 3 * v ^ 6 +
        c7 * u ^ 2 * v ^ 7 + c8 * u * v ^ 8 + c9 * v ^ 9 := by
  rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
  rcases huv with h | h <;> positivity

/-- Global uniqueness of both the real steady-state root `A₀` of Eq. `(A0)` and the positive-`A₁`
solution `(A₀, A₁)` of system `(1d)`–`(1e)` at `(Ω, F₀) = (0.1, 0.4)` and
`(γ, ζ, F) = (0.0783, 0.025, 0.1)`. -/
theorem benchmark_unique_steadyState_at_0_1 :
    (∃! A₀ : ℝ,
      steadyFn (1 / 10) A₀ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0) ∧
    (∃! p : ℝ × ℝ, 0 < p.2 ∧
      ImplicitSteadyState (1 / 10) p.1 p.2 benchmarkGamma benchmarkZeta benchmarkF (2 / 5)) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hneg_below : ∀ a ≤ (171 / 100 : ℝ),
      steadyFn (1 / 10) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) < 0 := by
    intro a ha
    rcases le_or_gt a 0 with ha0 | ha_pos
    · exact steadyFn_neg_of_nonpos hγ hF (by norm_num) ha0
    · set u := a; set v := (171 / 100 : ℝ) - a
      have hid : -steadyFn (1 / 10) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) =
          (892248515710933710931881403 / 5000633026712975757240000000000 : ℝ) * u ^ 9 +
            (17727087368434770556511 / 347266182410623316475000) * u ^ 8 * v +
            (23136829480557467080337 / 231510788273748877650000) * u ^ 7 * v ^ 2 +
            (267973440979242224369 / 2083597094463739898850) * u ^ 6 * v ^ 3 +
            (1689774492636074815 / 13890647296424932659) * u ^ 5 * v ^ 4 +
            (394900979565664000 / 4630215765474977553) * u ^ 4 * v ^ 5 +
            (1871318179798000000 / 41671941889274797977) * u ^ 3 * v ^ 6 +
            (246336980000000000 / 13890647296424932659) * u ^ 2 * v ^ 7 +
            (6976000000000000 / 1543405255158325851) * u * v ^ 8 +
            (64000000000000000 / 125015825667824393931) * v ^ 9 := by
        rw [steadyFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
        simp only [u, v]; ring
      have hpos : 0 < -steadyFn (1 / 10) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
        rw [hid]; exact pos_hom9 ha_pos.le (sub_nonneg.2 ha) (Or.inl ha_pos) (by norm_num)
      linarith
  have hmono_above : StrictMonoOn
      (fun a ↦ steadyFn (1 / 10) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5))
      (Set.Ici (171 / 100)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (171 / 100))
      (by simp_rw [steadyFn_eq_factored]; fun_prop) fun a ha ↦ ?_
    rw [interior_Ici] at ha; set t := a - 171 / 100
    have ht : 0 ≤ t := sub_nonneg.2 (Set.mem_Ioi.1 ha).le
    have hid :
        deriv (fun x ↦ steadyFn (1 / 10) x benchmarkGamma benchmarkZeta benchmarkF (2 / 5)) a =
          (1445846909146563114709774663 / 400000000000000000000000000 : ℝ) +
            (12912383310232641373253653 / 500000000000000000000000) * t +
            (632592363480722119417401 / 10000000000000000000000) * t ^ 2 +
            (4057333354390605745131 / 50000000000000000000) * t ^ 3 +
            (24953567230793965761 / 400000000000000000) * t ^ 4 +
            (149677836972396291 / 5000000000000000) * t ^ 5 +
            (883479205763721 / 100000000000000) * t ^ 6 +
            (738794929293 / 500000000000) * t ^ 7 + (4320438183 / 40000000000) * t ^ 8 := by
      rw [deriv_steadyFn_A0_eq_factored, show a = 171 / 100 + t by simp only [t]; ring]
      simp only [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; ring
    rw [hid]; positivity
  have h172 :
      0 < steadyFn (1 / 10) (172 / 100) benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
    rw [steadyFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; norm_num
  obtain ⟨r, hr_mem, hr0⟩ := steadyFn_root_of_opp_signs (1 / 10) (171 / 100) (172 / 100)
    (by norm_num) (Or.inl ⟨hneg_below _ le_rfl, h172⟩)
  have huniq : ∀ a : ℝ,
      steadyFn (1 / 10) a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 → a = r := by
    intro a ha; by_contra! hne
    have ha_ge : (171 / 100 : ℝ) ≤ a := by by_contra! hlt; linarith [hneg_below a hlt.le]
    exact hne (hmono_above.injOn ha_ge hr_mem.1.le (ha.trans hr0.symm))
  obtain ⟨b, hb_pos, himp⟩ :=
    (exists_pos_implicitSteadyState_iff_steadyFn_eq_zero hγ hF (by norm_num)).mpr hr0
  refine ⟨⟨r, hr0, huniq⟩, ⟨(r, b), ⟨hb_pos, himp⟩, ?_⟩⟩
  rintro ⟨a, b'⟩ ⟨hb'_pos, himp'⟩
  have ha_eq : a = r := huniq a (steadyFn_eq_zero_of_implicitSteadyState himp')
  have hr_pos := pos_of_steadyFn_eq_zero hγ hF (by norm_num) hr0
  have h1e1 := ((implicitSteadyState_iff ..).mp himp').2
  have h1e2 := ((implicitSteadyState_iff ..).mp himp).2
  rw [eq1e_def] at h1e1 h1e2
  dsimp only at hb'_pos h1e1
  rw [ha_eq] at h1e1
  have hsq : b' ^ 2 = b ^ 2 := by
    have : (3 / 2) * benchmarkGamma * r * (b' ^ 2 - b ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  have hb_eq : b' = b := by
    rwa [sq_eq_sq_iff_abs_eq_abs, abs_of_pos hb'_pos, abs_of_pos hb_pos] at hsq
  exact Prod.ext ha_eq hb_eq

end Papers.arxiv_2203_05017
