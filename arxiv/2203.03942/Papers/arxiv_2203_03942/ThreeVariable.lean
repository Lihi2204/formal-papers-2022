module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Maciej Ulas, "On the
   Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$",
   arXiv:2203.03942, https://arxiv.org/abs/2203.03942. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Pell
public import Papers.arxiv_2203_03942.Asymptotics
public import Papers.arxiv_2203_03942.Boundedness
public import Papers.arxiv_2203_03942.Defs
public import Papers.arxiv_2203_03942.Enumeration

/-!
# Analysis of $S_3(n)$, Pell Recurrences, and Density of Ratios

This module formalizes Section 3 of Miska and Ulas (`arXiv:2203.03942`), analyzing the
three-variable solution subset $S_3(n) = \{(\overline{1}_{n-3}, x, y, z) \in S(n) :
2 \leq x \leq y \leq z\}$ and its applications to solution multiplicities and ratios
$x_n / x_{n-1}$.

## Main declarations

* `mem_solutionSetWith_three_iff`: divisor parametrization of $(\overline{1}_{n-3}, x, y, z) \in
  S_3(n)$ via $f(n, x) = \frac{1}{2}(n-2)((x+1)n + 2x^2 - 3x - 3)$ (`\eqref{yzsol}`).
* `ncard_solutionSetWith_three_le`: upper bound $|S_3(n)| \leq \sum_{x=2}^{1 + \lfloor
  2(n-2)^{2/3} \rfloor} \tau(f(n, x))$.
* `three_le_ncard_solutionSetWith_three`: lower bound $|S_3(n)| \geq 3$ for $n = 3$ and all
  $n \geq 5$.
* `half_tau_le_ncard_solutionSetWith_three`, `limsup_ncard_solutionSetWith_three_eq_top`, and
  `limsup_ncard_solutionSet_eq_top`: lower bound $|S_3(n)| \geq \frac{1}{2}\tau(\frac{1}{2}(n-2)
  (3n-1))$ and unboundedness $\limsup_{n \to \infty} |S_3(n)| = \limsup_{n \to \infty} |S(n)| =
  +\infty$.
* `exists_solutionSetWith_three_three_iff`: solvability criterion $(\overline{1}_{n-3}, 3, y, z)
  \in S(n) \iff 4 \nmid n$.
* `pellRec`, `pell_twentyfour_recurrence`, `infinitely_many_equal_last_two`, `minLastRatio`,
  `liminf_inf_ratio_eq_one`, and `liminf_inf_ratio_real_eq_one`: linear recurrence $f_m(a,b) =
  10f_{m-1}(a,b) - f_{m-2}(a,b)$ producing infinitely many solutions with $x_{n-1} = x_n$ and
  $\liminf_{n \to \infty} \min_{\overline{X}_n \in S(n)} x_n / x_{n-1} = 1$
  (`Theorem \ref{xneqxn}`).
* `pell_general_ab_infinitely_many`, `dense_ratioSetThree`, and `dense_ratioSet`: infinitely
  many solutions to $u^2 - 24ab t^2 = 25$ with $u \equiv 5 \pmod{6}$ and density of $D_3$ and
  $D$ in $[1, +\infty)$.

## Source correspondence

* Section 3: equations (`\eqref{yzsol}`) and (`\eqref{pell}`), Theorem
  , Table 2, and the cardinality and density theorems in
  `main.tex` (`arXiv:2203.03942`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03942

open Filter Finset

/-! ### Divisor characterization of $S_3(n)$ and upper bound on $|S_3(n)|$ -/

private theorem two_mul_choose_sub_three (n : ℕ) : 2 * (n - 3).choose 2 = (n - 3) * (n - 4) := by
  rw [Nat.choose_two_right,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 3))),
    show n - 3 - 1 = n - 4 by omega]

private theorem two_dvd_rhsFactorThree_num (n x : ℕ) :
    2 ∣ (n - 2) * ((x + 1) * n + 2 * x ^ 2 - 3 * x - 3) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact dvd_mul_of_dvd_left ⟨k - 1, by omega⟩ _
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact dvd_mul_of_dvd_right ⟨k - 1, by omega⟩ _
    · refine dvd_mul_of_dvd_right ⟨(x + 1) * k + x ^ 2 - x - 1, ?_⟩ _
      have hxsq : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
      have hid : (x + 1) * (2 * k + 1) + 2 * x ^ 2 = 2 * ((x + 1) * k + x ^ 2) + (x + 1) := by
        ring
      rw [hid]
      omega

private theorem two_mul_rhsFactorThree_two (n : ℕ) :
    2 * rhsFactorThree n 2 = (n - 2) * (3 * n - 1) := by
  rw [rhsFactorThree_def]
  have hdvd := two_dvd_rhsFactorThree_num n 2
  have hnum : (n - 2) * ((2 + 1) * n + 2 * 2 ^ 2 - 3 * 2 - 3) = (n - 2) * (3 * n - 1) := by
    congr 1
  rw [hnum] at hdvd ⊢
  exact Nat.mul_div_cancel' hdvd

private theorem esymmTuple_init_tuple3 {n x y z : ℕ} (hn : 3 ≤ n) :
    esymmTuple (initTuple (tuple3 n x y z)) 1 = (n - 3) + x ∧
      esymmTuple (initTuple (tuple3 n x y z)) 2 = (n - 3).choose 2 + (n - 3) * x ∧
      esymmTuple (initTuple (tuple3 n x y z)) (n - 2) = x := by
  have hinit : initTuple (tuple3 n x y z) = onesPrefix (n - 2) 1 ![x] := initTuple_tuple3 hn
  have hsub : 1 ≤ n - 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hinit, esymmTuple_onesPrefix_one hsub]
    simp
    omega
  · rw [hinit, esymmTuple_onesPrefix_two hsub]
    have h1 : esymmTuple (![x] : Fin 1 → ℕ) 1 = x := by simp
    have h2 : esymmTuple (![x] : Fin 1 → ℕ) 2 = 0 := esymmTuple_of_lt _ (by omega)
    rw [h1, h2, show n - 2 - 1 = n - 3 by omega]
    ring
  · rw [hinit, esymmTuple_onesPrefix_self hsub]
    simp [esymmTuple_self]

private theorem tuple3_pos_and_monotone {n x y z : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    (∀ j, 0 < tuple3 n x y z j) ∧ Monotone (tuple3 n x y z) := by
  refine ⟨?_, ?_⟩
  · intro j
    by_cases hj : j.1 < n - 3
    · rw [tuple3_apply_of_lt hj]; omega
    · have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
        have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
        rcases this with h0 | h1 | h2
        · left; ext; exact h0
        · right; left; ext; exact h1
        · right; right; ext; exact h2
      rcases hj' with h0 | h1 | h2
      · rw [h0, tuple3_apply_third_last hn]; omega
      · rw [h1, tuple3_apply_second_last hn]; omega
      · rw [h2, tuple3_apply_last hn]; omega
  · intro j k hjk
    have hval : ∀ l : Fin n, tuple3 n x y z l =
        if l.1 < n - 3 then 1 else if l.1 = n - 3 then x else if l.1 = n - 2 then y else z := by
      intro l
      split_ifs with h1 h2 h3
      · exact tuple3_apply_of_lt h1
      · have hl : l = ⟨n - 3, by omega⟩ := by ext; exact h2
        rw [hl, tuple3_apply_third_last hn]
      · have hl : l = ⟨n - 2, by omega⟩ := by ext; exact h3
        rw [hl, tuple3_apply_second_last hn]
      · have hl : l = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
        rw [hl, tuple3_apply_last hn]
    rw [hval j, hval k]
    have hjk' : j.1 ≤ k.1 := hjk
    split_ifs <;> omega

/-- Positivity of $f(n, x) = \frac{1}{2}(n-2)((x+1)n + 2x^2 - 3x - 3)$ for $n \geq 3$ and
$x \geq 2$. -/
theorem rhsFactorThree_pos {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x) : 0 < rhsFactorThree n x := by
  rw [rhsFactorThree_def]
  have h1 : 1 ≤ n - 2 := by omega
  have h2 : 8 ≤ (x + 1) * n + 2 * x ^ 2 - 3 * x - 3 := by
    have : 9 ≤ (x + 1) * n := by nlinarith
    have : 8 ≤ 2 * x ^ 2 := by nlinarith
    have : 3 * x + 11 ≤ (x + 1) * n + 2 * x ^ 2 := by nlinarith
    omega
  have : 8 ≤ (n - 2) * ((x + 1) * n + 2 * x ^ 2 - 3 * x - 3) := by nlinarith
  omega

private theorem rhsFactor_init_tuple3 {n x y z : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x) :
    rhsFactor n (initTuple (tuple3 n x y z)) = rhsFactorThree n x := by
  rcases esymmTuple_init_tuple3 (x := x) (y := y) (z := z) hn with ⟨hs1, hs2, hsn2⟩
  rw [rhsFactor_def, rhsFactorThree_def, hs1, hs2, hsn2]
  have h2c := two_mul_choose_sub_three n
  have hmul : 2 * (((n - 3) + x) ^ 2 + ((n - 3).choose 2 + (n - 3) * x) * (x - 1)) =
      (n - 2) * ((x + 1) * n + 2 * x ^ 2 - 3 * x - 3) := by
    have h9 : 9 ≤ (x + 1) * n := by nlinarith
    have h8 : 8 ≤ 2 * x ^ 2 := by nlinarith
    have hge1 : 3 * x ≤ (x + 1) * n + 2 * x ^ 2 := by nlinarith
    have hge2 : 3 ≤ (x + 1) * n + 2 * x ^ 2 - 3 * x := by
      have : 3 * x + 3 ≤ (x + 1) * n + 2 * x ^ 2 := by nlinarith
      omega
    rcases eq_or_lt_of_le hn with rfl | hn4
    · norm_num at h2c ⊢
      zify [show 1 ≤ x by omega, hge1, hge2]
      ring
    · zify [show 3 ≤ n by omega, show 4 ≤ n by omega, show 2 ≤ n by omega,
        show 1 ≤ x by omega, hge1, hge2] at h2c ⊢
      calc
        2 * (((n : ℤ) - 3 + (x : ℤ)) ^ 2 +
            (((n - 3).choose 2 : ℤ) + ((n : ℤ) - 3) * (x : ℤ)) * ((x : ℤ) - 1))
            = 2 * ((n : ℤ) - 3 + (x : ℤ)) ^ 2 +
                ((2 * ((n - 3).choose 2 : ℤ)) + 2 * ((n : ℤ) - 3) * (x : ℤ)) * ((x : ℤ) - 1) := by
              ring
        _ = 2 * ((n : ℤ) - 3 + (x : ℤ)) ^ 2 +
              (((n : ℤ) - 3) * ((n : ℤ) - 4) + 2 * ((n : ℤ) - 3) * (x : ℤ)) * ((x : ℤ) - 1) := by
            rw [h2c]
        _ = ((n : ℤ) - 2) * (((x : ℤ) + 1) * (n : ℤ) + 2 * (x : ℤ) ^ 2 - 3 * (x : ℤ) - 3) := by
            ring
  omega

/-- Divisor characterization (`\eqref{yzsol}`): for $n \geq 3$, the tuple
$(\overline{1}_{n-3}, x, y, z)$ lies in $S_3(n)$ if and only if $2 \leq x \leq y \leq z$ and there
exist positive integers $d_1 \leq d_2$ with $d_1 d_2 = f(n, x)$ such that
$(x - 1)(y - 1) = n + d_1 - 2$ and $(x - 1)(z - 1) = n + d_2 - 2$. -/
theorem mem_solutionSetWith_three_iff {n : ℕ} (hn : 3 ≤ n) (x y z : ℕ) :
    tuple3 n x y z ∈ solutionSetWith n 3 ↔
      2 ≤ x ∧ x ≤ y ∧ y ≤ z ∧
      ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≤ d₂ ∧
        d₁ * d₂ = rhsFactorThree n x ∧
        (x - 1) * (y - 1) = n + d₁ - 2 ∧
        (x - 1) * (z - 1) = n + d₂ - 2 := by
  constructor
  · intro hw
    have hx2 : 2 ≤ x := by
      have := hw.2.2 ⟨n - 3, by omega⟩ (by dsimp; omega)
      rwa [tuple3_apply_third_last hn] at this
    have hxy : x ≤ y := by
      have hmono := hw.1.2.1 (show (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 2, by omega⟩ by
        simp [Fin.le_def]; omega)
      rwa [tuple3_apply_third_last hn, tuple3_apply_second_last hn] at hmono
    have hyz : y ≤ z := by
      have hmono := hw.1.2.1 (show (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
        simp [Fin.le_def]; omega)
      rwa [tuple3_apply_second_last hn, tuple3_apply_last hn] at hmono
    rcases (mem_solutionSet_iff_divisors hn (tuple3 n x y z)).mp hw.1 with
      ⟨_, _, _, d₁, d₂, hd₁, hd₂, hd12, hdprod, heq1, heq2⟩
    rcases esymmTuple_init_tuple3 (x := x) (y := y) (z := z) hn with ⟨hs1, _, hsn2⟩
    rw [rhsFactor_init_tuple3 hn hx2] at hdprod
    rw [tuple3_apply_second_last hn, hsn2, hs1] at heq1
    rw [tuple3_apply_last hn, hsn2, hs1] at heq2
    refine ⟨hx2, hxy, hyz, d₁, d₂, hd₁, hd₂, hd12, hdprod, ?_, ?_⟩
    · have hy_split : y * (x - 1) = (x - 1) * (y - 1) + (x - 1) := by
        calc
          y * (x - 1) = (x - 1) * ((y - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ y), mul_comm]
          _ = (x - 1) * (y - 1) + (x - 1) := by ring
      omega
    · have hz_split : z * (x - 1) = (x - 1) * (z - 1) + (x - 1) := by
        calc
          z * (x - 1) = (x - 1) * ((z - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ z), mul_comm]
          _ = (x - 1) * (z - 1) + (x - 1) := by ring
      omega
  · rintro ⟨hx2, hxy, hyz, d₁, d₂, hd₁, hd₂, hd12, hdprod, heq1, heq2⟩
    rcases tuple3_pos_and_monotone hn hx2 hxy hyz with ⟨hpos, hmono⟩
    rcases esymmTuple_init_tuple3 (x := x) (y := y) (z := z) hn with ⟨hs1, _, hsn2⟩
    refine ⟨(mem_solutionSet_iff_divisors hn (tuple3 n x y z)).mpr ⟨hpos, hmono,
      by rw [hsn2]; exact hx2, d₁, d₂, hd₁, hd₂, hd12, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [rhsFactor_init_tuple3 hn hx2]; exact hdprod
    · rw [tuple3_apply_second_last hn, hsn2, hs1]
      have hy_split : y * (x - 1) = (x - 1) * (y - 1) + (x - 1) := by
        calc
          y * (x - 1) = (x - 1) * ((y - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ y), mul_comm]
          _ = (x - 1) * (y - 1) + (x - 1) := by ring
      omega
    · rw [tuple3_apply_last hn, hsn2, hs1]
      have hz_split : z * (x - 1) = (x - 1) * (z - 1) + (x - 1) := by
        calc
          z * (x - 1) = (x - 1) * ((z - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ z), mul_comm]
          _ = (x - 1) * (z - 1) + (x - 1) := by ring
      omega
    · intro j hj; exact tuple3_apply_of_lt hj
    · intro j hj
      have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
        have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
        rcases this with h0 | h1 | h2
        · left; ext; exact h0
        · right; left; ext; exact h1
        · right; right; ext; exact h2
      rcases hj' with h0 | h1 | h2
      · rw [h0, tuple3_apply_third_last hn]; omega
      · rw [h1, tuple3_apply_second_last hn]; omega
      · rw [h2, tuple3_apply_last hn]; omega

private theorem eq_tuple3_of_mem_solutionSetWith_three {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℕ}
    (hw : w ∈ solutionSetWith n 3) :
    w = tuple3 n (w ⟨n - 3, by omega⟩) (w ⟨n - 2, by omega⟩) (w ⟨n - 1, by omega⟩) := by
  ext j
  by_cases hj : j.1 < n - 3
  · rw [hw.2.1 j hj, tuple3_apply_of_lt hj]
  · have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
      have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
      rcases this with h0 | h1 | h2
      · left; ext; exact h0
      · right; left; ext; exact h1
      · right; right; ext; exact h2
    rcases hj' with h0 | h1 | h2
    · rw [h0, tuple3_apply_third_last hn]
    · rw [h1, tuple3_apply_second_last hn]
    · rw [h2, tuple3_apply_last hn]

/-- Upper bound on $|S_3(n)|$ (Section 3): for $n \geq 3$,
$|S_3(n)| \leq \sum_{x=2}^{1 + \lfloor 2(n-2)^{2/3} \rfloor} \tau(f(n, x))$. -/
theorem ncard_solutionSetWith_three_le {n : ℕ} (hn : 3 ≤ n) :
    (solutionSetWith n 3).ncard ≤
      ∑ x ∈ Finset.Icc 2 (1 + ⌊2 * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊),
        ArithmeticFunction.sigma 0 (rhsFactorThree n x) := by
  let B : ℕ := 1 + ⌊2 * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  let cand : ℕ → Finset (Fin n → ℕ) := fun x ↦
    (rhsFactorThree n x).divisors.image fun d₁ ↦
      let d₂ := rhsFactorThree n x / d₁
      tuple3 n x ((n + d₁ - 2) / (x - 1) + 1) ((n + d₂ - 2) / (x - 1) + 1)
  have hsub : solutionSetWith n 3 ⊆ (((Finset.Icc 2 B).biUnion cand : Finset (Fin n → ℕ)) :
      Set (Fin n → ℕ)) := by
    intro w hw
    have hw_sol : w ∈ solutionSet n := hw.1
    have hw_eq := eq_tuple3_of_mem_solutionSetWith_three hn hw
    set x := w ⟨n - 3, by omega⟩
    set y := w ⟨n - 2, by omega⟩
    set z := w ⟨n - 1, by omega⟩
    rw [hw_eq] at hw
    rcases (mem_solutionSetWith_three_iff hn x y z).mp hw with
      ⟨hx2, _, _, d₁, d₂, hd₁, _, _, hdprod, heq1, heq2⟩
    have hxB : x ≤ B := third_last_le_one_add_floor hn hw_sol
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨x, Finset.mem_Icc.mpr ⟨hx2, hxB⟩, ?_⟩
    rw [Finset.mem_image]
    have hf_pos : 0 < rhsFactorThree n x := rhsFactorThree_pos hn hx2
    have hd1_dvd : d₁ ∣ rhsFactorThree n x := ⟨d₂, hdprod.symm⟩
    have hd2_eq : rhsFactorThree n x / d₁ = d₂ := by
      rw [← hdprod, Nat.mul_div_cancel_left d₂ hd₁]
    have hx1_pos : 0 < x - 1 := by omega
    have hy_eq : (n + d₁ - 2) / (x - 1) + 1 = y := by
      rw [← heq1, Nat.mul_div_cancel_left (y - 1) hx1_pos]
      omega
    have hz_eq : (n + rhsFactorThree n x / d₁ - 2) / (x - 1) + 1 = z := by
      rw [hd2_eq, ← heq2, Nat.mul_div_cancel_left (z - 1) hx1_pos]
      omega
    refine ⟨d₁, Nat.mem_divisors.mpr ⟨hd1_dvd, ne_of_gt hf_pos⟩, ?_⟩
    dsimp only
    rw [hy_eq, hz_eq, ← hw_eq]
  calc
    (solutionSetWith n 3).ncard
        ≤ (((Finset.Icc 2 B).biUnion cand : Finset (Fin n → ℕ)) : Set (Fin n → ℕ)).ncard :=
          Set.ncard_le_ncard hsub
    _ = ((Finset.Icc 2 B).biUnion cand).card := Set.ncard_coe_finset _
    _ ≤ ∑ x ∈ Finset.Icc 2 B, (cand x).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ Finset.Icc 2 B, #(rhsFactorThree n x).divisors :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ x ∈ Finset.Icc 2 B, ArithmeticFunction.sigma 0 (rhsFactorThree n x) :=
          Finset.sum_congr rfl fun x _ ↦ (ArithmeticFunction.sigma_zero_apply _).symm

/-! ### Explicit odd and even families and lower bounds on $|S_3(n)|$ -/

private theorem rhsFactorThree_two (n : ℕ) :
    rhsFactorThree n 2 = ((n - 2) * (3 * n - 1)) / 2 := by
  rw [rhsFactorThree_def]
  congr 2

private theorem rhsFactorThree_three (n : ℕ) :
    rhsFactorThree n 3 = (n - 2) * (2 * n + 3) := by
  rw [rhsFactorThree_def]
  have hnum : (n - 2) * ((3 + 1) * n + 2 * 3 ^ 2 - 3 * 3 - 3) = 2 * ((n - 2) * (2 * n + 3)) := by
    have : (3 + 1) * n + 2 * 3 ^ 2 - 3 * 3 - 3 = 2 * (2 * n + 3) := by omega
    rw [this]
    ring
  rw [hnum, Nat.mul_div_cancel_left _ (by omega)]

private theorem rhsFactorThree_four (n : ℕ) :
    rhsFactorThree n 4 = ((n - 2) * (5 * n + 17)) / 2 := by
  rw [rhsFactorThree_def]
  congr 2

/-- First odd-`n` family in $S_3(n)$ (Section 3): for odd $n \geq 3$,
$(\overline{1}_{n-3}, 2, 2n - 3, \frac{1}{2}(5n - 3)) \in S_3(n)$. -/
theorem odd_family_one_mem_solutionSetWith_three {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    tuple3 n 2 (2 * n - 3) ((5 * n - 3) / 2) ∈ solutionSetWith n 3 := by
  rw [mem_solutionSetWith_three_iff hn]
  have h2z : 2 * ((5 * n - 3) / 2) = 5 * n - 3 := by omega
  have h2f := two_mul_rhsFactorThree_two n
  refine ⟨le_rfl, by omega, by omega, n - 2, (3 * n - 1) / 2, by omega, by omega, by omega, ?_,
    by omega, by omega⟩
  have h2d2 : 2 * ((3 * n - 1) / 2) = 3 * n - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  calc
    2 * ((n - 2) * ((3 * n - 1) / 2)) = (n - 2) * (2 * ((3 * n - 1) / 2)) := by ring
    _ = (n - 2) * (3 * n - 1) := by rw [h2d2]
    _ = 2 * rhsFactorThree n 2 := h2f.symm

/-- Second odd-`n` family in $S_3(n)$ (Section 3): for odd $n \geq 5$,
$(\overline{1}_{n-3}, 3, n - 1, \frac{3}{2}(n + 1)) \in S_3(n)$. -/
theorem odd_family_two_mem_solutionSetWith_three {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    tuple3 n 3 (n - 1) (3 * (n + 1) / 2) ∈ solutionSetWith n 3 := by
  rw [mem_solutionSetWith_three_iff (by omega)]
  have h2z : 2 * (3 * (n + 1) / 2) = 3 * (n + 1) := by omega
  refine ⟨by omega, by omega, by omega, n - 2, 2 * n + 3, by omega, by omega, by omega, ?_,
    by omega, by omega⟩
  rw [rhsFactorThree_three]

/-- First even-`n` family in $S_3(n)$ (Section 3): for even $n \geq 4$,
$(\overline{1}_{n-3}, 2, \frac{1}{2}(3n - 4), 2(2n - 1)) \in S_3(n)$. -/
theorem even_family_one_mem_solutionSetWith_three {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0) :
    tuple3 n 2 ((3 * n - 4) / 2) (2 * (2 * n - 1)) ∈ solutionSetWith n 3 := by
  rw [mem_solutionSetWith_three_iff (by omega)]
  have h2y : 2 * ((3 * n - 4) / 2) = 3 * n - 4 := by omega
  have h2f := two_mul_rhsFactorThree_two n
  refine ⟨le_rfl, by omega, by omega, (n - 2) / 2, 3 * n - 1, by omega, by omega, by omega, ?_,
    by omega, by omega⟩
  have h2d1 : 2 * ((n - 2) / 2) = n - 2 := by omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  calc
    2 * ((n - 2) / 2 * (3 * n - 1)) = (2 * ((n - 2) / 2)) * (3 * n - 1) := by ring
    _ = (n - 2) * (3 * n - 1) := by rw [h2d1]
    _ = 2 * rhsFactorThree n 2 := h2f.symm

/-- Second even-`n` family in $S_3(n)$ (Section 3): for even $n \geq 8$,
$(\overline{1}_{n-3}, 4, \frac{1}{2}n, 2(n + 3)) \in S_3(n)$. -/
theorem even_family_two_mem_solutionSetWith_three {n : ℕ} (hn : 8 ≤ n) (heven : n % 2 = 0) :
    tuple3 n 4 (n / 2) (2 * (n + 3)) ∈ solutionSetWith n 3 := by
  rw [mem_solutionSetWith_three_iff (by omega)]
  have h2y : 2 * (n / 2) = n := by omega
  have h2f : 2 * rhsFactorThree n 4 = (n - 2) * (5 * n + 17) := by
    rw [rhsFactorThree_four]
    have hdvd := two_dvd_rhsFactorThree_num n 4
    have hnum : (n - 2) * ((4 + 1) * n + 2 * 4 ^ 2 - 3 * 4 - 3) = (n - 2) * (5 * n + 17) := by
      congr 1
    rw [hnum] at hdvd
    exact Nat.mul_div_cancel' hdvd
  refine ⟨by omega, by omega, by omega, (n - 2) / 2, 5 * n + 17, by omega, by omega, by omega, ?_,
    by omega, by omega⟩
  have h2d1 : 2 * ((n - 2) / 2) = n - 2 := by omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  calc
    2 * ((n - 2) / 2 * (5 * n + 17)) = (2 * ((n - 2) / 2)) * (5 * n + 17) := by ring
    _ = (n - 2) * (5 * n + 17) := by rw [h2d1]
    _ = 2 * rhsFactorThree n 4 := h2f.symm

private theorem tuple3_mem_solutionSetWith_three_of_mem_solutionSet {n x y z : ℕ} (hn : 3 ≤ n)
    (hx : 2 ≤ x) (hmem : tuple3 n x y z ∈ solutionSet n) :
    tuple3 n x y z ∈ solutionSetWith n 3 := by
  refine ⟨hmem, fun j hj ↦ tuple3_apply_of_lt hj, fun j hj ↦ ?_⟩
  have hmono : tuple3 n x y z ⟨n - 3, by omega⟩ ≤ tuple3 n x y z j :=
    hmem.2.1 (show (⟨n - 3, by omega⟩ : Fin n) ≤ j by simp only [Fin.le_def]; omega)
  rw [tuple3_apply_third_last hn] at hmono
  exact hx.trans hmono

private theorem three_le_ncard_of_three_distinct {n : ℕ} (hn : 3 ≤ n)
    {t₁ t₂ t₃ : Fin n → ℕ} (h1 : t₁ ∈ solutionSetWith n 3) (h2 : t₂ ∈ solutionSetWith n 3)
    (h3 : t₃ ∈ solutionSetWith n 3) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    3 ≤ (solutionSetWith n 3).ncard := by
  have hsub : ({t₁, t₂, t₃} : Set (Fin n → ℕ)) ⊆ solutionSetWith n 3 := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hfin : (solutionSetWith n 3).Finite := (finite_solutionSet hn).subset fun _ h ↦ h.1
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton] at hle
  omega

/-- Lower bound on $|S_3(n)|$ (Theorem in Section 3): for $n = 3$ and every $n \geq 5$,
$|S_3(n)| \geq 3$. -/
theorem three_le_ncard_solutionSetWith_three {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    3 ≤ (solutionSetWith n 3).ncard := by
  rcases hn with rfl | hn5
  · have h1 : tuple3 3 2 3 6 ∈ solutionSetWith 3 3 :=
      tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
        (by rw [solutionSet_three_eq]; simp)
    have h2 : tuple3 3 2 4 4 ∈ solutionSetWith 3 3 :=
      tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
        (by rw [solutionSet_three_eq]; simp)
    have h3 : tuple3 3 3 3 3 ∈ solutionSetWith 3 3 :=
      tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
        (by rw [solutionSet_three_eq]; simp)
    refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
      intro h <;> have h0 := congrFun h ⟨3 - 3, by omega⟩ <;>
      have h1' := congrFun h ⟨3 - 2, by omega⟩ <;>
      rw [tuple3_apply_third_last (by omega), tuple3_apply_third_last (by omega)] at h0 <;>
      rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at h1' <;> omega
  · by_cases hn9 : n < 9
    · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have h1 : tuple3 5 2 5 25 ∈ solutionSetWith 5 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_five_eq]; simp)
        have h2 : tuple3 5 2 7 11 ∈ solutionSetWith 5 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_five_eq]; simp)
        have h3 : tuple3 5 3 3 22 ∈ solutionSetWith 5 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_five_eq]; simp)
        refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
          intro h <;> have ha := congrFun h ⟨5 - 3, by omega⟩ <;>
          have hb := congrFun h ⟨5 - 2, by omega⟩ <;>
          rw [tuple3_apply_third_last (by omega), tuple3_apply_third_last (by omega)] at ha <;>
          rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at hb <;>
          omega
      · have h1 : tuple3 6 2 6 39 ∈ solutionSetWith 6 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_six_eq]; simp)
        have h2 : tuple3 6 2 7 22 ∈ solutionSetWith 6 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_six_eq]; simp)
        have h3 : tuple3 6 3 4 18 ∈ solutionSetWith 6 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_six_eq]; simp)
        refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
          intro h <;> have ha := congrFun h ⟨6 - 3, by omega⟩ <;>
          have hb := congrFun h ⟨6 - 2, by omega⟩ <;>
          rw [tuple3_apply_third_last (by omega), tuple3_apply_third_last (by omega)] at ha <;>
          rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at hb <;>
          omega
      · have h1 : tuple3 7 2 7 56 ∈ solutionSetWith 7 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_seven_eq]; simp)
        have h2 : tuple3 7 2 8 31 ∈ solutionSetWith 7 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_seven_eq]; simp)
        have h3 : tuple3 7 2 11 16 ∈ solutionSetWith 7 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_seven_eq]; simp)
        refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
          intro h <;> have hb := congrFun h ⟨7 - 2, by omega⟩ <;>
          rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at hb <;>
          omega
      · have h1 : tuple3 8 2 8 76 ∈ solutionSetWith 8 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_eight_eq]; simp)
        have h2 : tuple3 8 2 10 30 ∈ solutionSetWith 8 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_eight_eq]; simp)
        have h3 : tuple3 8 4 4 22 ∈ solutionSetWith 8 3 :=
          tuple3_mem_solutionSetWith_three_of_mem_solutionSet (by omega) (by omega)
            (by rw [solutionSet_eight_eq]; simp)
        refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
          intro h <;> have ha := congrFun h ⟨8 - 3, by omega⟩ <;>
          have hb := congrFun h ⟨8 - 2, by omega⟩ <;>
          rw [tuple3_apply_third_last (by omega), tuple3_apply_third_last (by omega)] at ha <;>
          rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at hb <;>
          omega
    · have h1 := canonical_solution_mem_solutionSetWith_three (by omega : 3 ≤ n)
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have h2 := even_family_one_mem_solutionSetWith_three (by omega) heven
        have h3 := even_family_two_mem_solutionSetWith_three (by omega) heven
        refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
          intro h <;> have ha := congrFun h ⟨n - 3, by omega⟩ <;>
          have hb := congrFun h ⟨n - 2, by omega⟩ <;>
          rw [tuple3_apply_third_last (by omega), tuple3_apply_third_last (by omega)] at ha <;>
          rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at hb <;>
          omega
      · have h2 := odd_family_one_mem_solutionSetWith_three (by omega) hodd
        have h3 := odd_family_two_mem_solutionSetWith_three (by omega) hodd
        refine three_le_ncard_of_three_distinct (by omega) h1 h2 h3 ?_ ?_ ?_ <;>
          intro h <;> have ha := congrFun h ⟨n - 3, by omega⟩ <;>
          have hb := congrFun h ⟨n - 2, by omega⟩ <;>
          rw [tuple3_apply_third_last (by omega), tuple3_apply_third_last (by omega)] at ha <;>
          rw [tuple3_apply_second_last (by omega), tuple3_apply_second_last (by omega)] at hb <;>
          omega

/-- Divisor lower bound on $|S_3(n)|$ (Theorem in Section 3): for every $n \geq 3$,
$\tau(\frac{1}{2}(n-2)(3n-1)) \leq 2 |S_3(n)|$. -/
theorem half_tau_le_ncard_solutionSetWith_three {n : ℕ} (hn : 3 ≤ n) :
    ArithmeticFunction.sigma 0 (((n - 2) * (3 * n - 1)) / 2) ≤
      2 * (solutionSetWith n 3).ncard := by
  let M : ℕ := ((n - 2) * (3 * n - 1)) / 2
  have hM_eq : rhsFactorThree n 2 = M := rhsFactorThree_two n
  have hM_pos : 0 < M := by
    rw [← hM_eq]
    exact rhsFactorThree_pos hn le_rfl
  let φ : ℕ → Fin n → ℕ := fun d ↦
    if d ≤ M / d then tuple3 n 2 (n + d - 1) (n + M / d - 1)
    else tuple3 n 2 (n + M / d - 1) (n + d - 1)
  have hφ_mem : ∀ d ∈ M.divisors, φ d ∈ solutionSetWith n 3 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hM_pos
    have hprod : d * (M / d) = M := Nat.mul_div_cancel' hd.1
    have hq_pos : 0 < M / d := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hprod
      omega
    dsimp only [φ]
    split_ifs with hle
    · rw [mem_solutionSetWith_three_iff hn]
      exact ⟨le_rfl, by omega, by omega, d, M / d, hd_pos, hq_pos, hle,
        by rw [hM_eq]; exact hprod, by omega, by omega⟩
    · rw [mem_solutionSetWith_three_iff hn]
      exact ⟨le_rfl, by omega, by omega, M / d, d, hq_pos, hd_pos, by omega,
        by rw [hM_eq, mul_comm]; exact hprod, by omega, by omega⟩
  let fibers : (Fin n → ℕ) → Finset ℕ := fun w ↦
    {w ⟨n - 2, by omega⟩ + 1 - n, w ⟨n - 1, by omega⟩ + 1 - n}
  have hcov : M.divisors ⊆ (M.divisors.image φ).biUnion fibers := by
    intro d hd
    rw [Finset.mem_biUnion]
    refine ⟨φ d, Finset.mem_image_of_mem φ hd, ?_⟩
    dsimp only [fibers, φ]
    split_ifs with hle
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      rw [tuple3_apply_second_last hn]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      rw [tuple3_apply_last hn]
      omega
  have hcard_le : #M.divisors ≤ 2 * (M.divisors.image φ).card := by
    calc
      #M.divisors ≤ ((M.divisors.image φ).biUnion fibers).card := Finset.card_le_card hcov
      _ ≤ ∑ w ∈ M.divisors.image φ, (fibers w).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ M.divisors.image φ, 2 :=
            Finset.sum_le_sum fun w _ ↦ (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * (M.divisors.image φ).card := by simp [mul_comm]
  have himg_sub : (M.divisors.image φ : Set (Fin n → ℕ)) ⊆ solutionSetWith n 3 := by
    rw [Finset.coe_image, Set.image_subset_iff]
    intro d hd
    exact hφ_mem d hd
  have hfin : (solutionSetWith n 3).Finite := (finite_solutionSet hn).subset fun _ h ↦ h.1
  have himg_le : (M.divisors.image φ).card ≤ (solutionSetWith n 3).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg_sub hfin
  rw [← ArithmeticFunction.sigma_zero_apply] at hcard_le
  exact hcard_le.trans (Nat.mul_le_mul_left 2 himg_le)

private theorem prime_dvd_finset_prod_nat {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · rcases ih hqs with ⟨i, hi, hqi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private theorem two_pow_le_sigma_zero_prod_primes (k : ℕ) :
    let P := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i
    2 ^ k ≤ ArithmeticFunction.sigma 0 (((2 * P + 2 - 2) * (3 * (2 * P + 2) - 1)) / 2) := by
  intro P
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hp_prime : ∀ i, (p i).Prime :=
    fun i ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i _ ↦ (hp_prime i).pos
  let M : ℕ := ((2 * P + 2 - 2) * (3 * (2 * P + 2) - 1)) / 2
  have hM_eq : M = P * (3 * (2 * P + 2) - 1) := by
    dsimp only [M]
    rw [show 2 * P + 2 - 2 = 2 * P by omega, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact Nat.mul_pos hP_pos (by omega)
  let f : Finset ℕ → ℕ := fun s ↦ ∏ i ∈ s, p i
  have hf_inj : Set.InjOn f ((Finset.range k).powerset : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    ext j
    constructor
    · intro hj
      by_contra hj2
      have hdvd : p j ∣ f s₂ := by
        rw [← heq]
        exact Finset.dvd_prod_of_mem p hj
      rcases prime_dvd_finset_prod_nat (hp_prime j) hdvd with ⟨i, hi, hji⟩
      have heq_p : p j = p i := (Nat.prime_dvd_prime_iff_eq (hp_prime j) (hp_prime i)).mp hji
      exact hj2 (hp_inj heq_p ▸ hi)
    · intro hj
      by_contra hj1
      have hdvd : p j ∣ f s₁ := by
        rw [heq]
        exact Finset.dvd_prod_of_mem p hj
      rcases prime_dvd_finset_prod_nat (hp_prime j) hdvd with ⟨i, hi, hji⟩
      have heq_p : p j = p i := (Nat.prime_dvd_prime_iff_eq (hp_prime j) (hp_prime i)).mp hji
      exact hj1 (hp_inj heq_p ▸ hi)
  have hf_mem : ∀ s ∈ (Finset.range k).powerset, f s ∈ M.divisors := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, ne_of_gt hM_pos⟩
    rw [hM_eq]
    exact dvd_mul_of_dvd_left (Finset.prod_dvd_prod_of_subset s (Finset.range k) p hs) _
  have hcard : 2 ^ k ≤ #M.divisors := by
    calc
      2 ^ k = ((Finset.range k).powerset).card := by simp
      _ = ((Finset.range k).powerset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ #M.divisors := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  rwa [← ArithmeticFunction.sigma_zero_apply] at hcard

/-- Unboundedness of $|S_3(n)|$ (Theorem in Section 3):
$\limsup_{n \to +\infty} |S_3(n)| = +\infty$. -/
theorem limsup_ncard_solutionSetWith_three_eq_top :
    Filter.limsup (fun n ↦ ((solutionSetWith n 3).ncard : EReal)) Filter.atTop = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun B hB ↦ ?_
  obtain ⟨N, hNB⟩ : ∃ N : ℕ, B < (N : EReal) := by
    cases B with
    | bot => exact ⟨0, by simp⟩
    | top => exact absurd hB (lt_irrefl ⊤)
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt r
      exact ⟨N, EReal.coe_lt_coe_iff.mpr hN⟩
  refine hNB.trans_le (le_limsup_of_frequently_le ?_)
  rw [frequently_atTop]
  intro N₀
  let k : ℕ := max (N + 1) (N₀ + 1)
  let P : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i
  let n : ℕ := 2 * P + 2
  have hP_ge : 2 ^ k ≤ P := by
    calc
      2 ^ k = ∏ _ ∈ Finset.range k, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
            Finset.prod_le_prod fun i _ ↦
              (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).two_le
  have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hk_le_pow : k ≤ 2 ^ (k - 1) := by
    have : k - 1 + 1 = k := by omega
    calc
      k = (k - 1) + 1 := this.symm
      _ ≤ 2 ^ (k - 1) := Nat.lt_two_pow_self
  have h2pos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
  have hn_ge : N₀ ≤ n := by
    dsimp only [n]
    omega
  refine ⟨n, hn_ge, ?_⟩
  have htau := two_pow_le_sigma_zero_prod_primes k
  have hhalf := half_tau_le_ncard_solutionSetWith_three (n := n) (by dsimp only [n]; omega)
  have hN_le : N ≤ (solutionSetWith n 3).ncard := by
    dsimp only [n, P] at hhalf htau ⊢
    omega
  exact_mod_cast hN_le

/-- Unboundedness of $|S(n)|$ (Theorem in Section 3):
$\limsup_{n \to +\infty} |S(n)| = +\infty$. -/
theorem limsup_ncard_solutionSet_eq_top :
    Filter.limsup (fun n ↦ ((solutionSet n).ncard : EReal)) Filter.atTop = ⊤ := by
  refine eq_top_iff.mpr (limsup_ncard_solutionSetWith_three_eq_top.symm.trans_le ?_)
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hle : (solutionSetWith n 3).ncard ≤ (solutionSet n).ncard :=
    Set.ncard_le_ncard (fun _ h ↦ h.1) (finite_solutionSet hn)
  exact_mod_cast hle

/-! ### Solvability criterion for $x = 3$ -/

/-- Solvability criterion for $x = 3$ (Remark in Section 3): for $n \geq 3$, there exist $y, z$
with $(\overline{1}_{n-3}, 3, y, z) \in S(n)$ if and only if $4 \nmid n$. -/
theorem exists_solutionSetWith_three_three_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ y z, tuple3 n 3 y z ∈ solutionSet n) ↔ ¬ (4 ∣ n) := by
  constructor
  · rintro ⟨y, z, hmem⟩ ⟨k, rfl⟩
    have hmem3 : tuple3 (4 * k) 3 y z ∈ solutionSetWith (4 * k) 3 :=
      tuple3_mem_solutionSetWith_three_of_mem_solutionSet hn (by omega) hmem
    rcases (mem_solutionSetWith_three_iff hn 3 y z).mp hmem3 with
      ⟨_, _, _, d₁, d₂, _, _, _, hdprod, heq1, heq2⟩
    rw [rhsFactorThree_three] at hdprod
    have hprod_mod : (d₁ * d₂) % 4 = 2 := by
      have hk1 : 1 ≤ k := by omega
      have hid : (4 * k - 2) * (2 * (4 * k) + 3) = 4 * (8 * k ^ 2 - k - 2) + 2 := by
        have hsub : 2 ≤ 8 * k ^ 2 - k := by
          have : k + 2 ≤ 8 * k ^ 2 := by nlinarith
          omega
        zify [show 2 ≤ 4 * k by omega, hsub, show k ≤ 8 * k ^ 2 by nlinarith]
        ring
      rw [hdprod, hid]
      omega
    obtain ⟨a, ha⟩ : ∃ a, d₁ = 2 * a := ⟨d₁ / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, d₂ = 2 * b := ⟨d₂ / 2, by omega⟩
    have hmul4 : d₁ * d₂ = 4 * (a * b) := by rw [ha, hb]; ring
    omega
  · intro hndvd
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hmod4 : n % 4 = 2 := by omega
      have hn6 : 6 ≤ n := by omega
      have h2k : (n - 2) / 2 = 2 * (n / 4) := by omega
      refine ⟨n / 2 + 1, ((n - 2) / 2 * (2 * n + 3) + n - 2) / 2 + 1, ?_⟩
      refine ((mem_solutionSetWith_three_iff hn 3 _ _).mpr ?_).1
      refine ⟨by omega, by omega, ?_, 2, (n - 2) / 2 * (2 * n + 3), by omega, ?_, ?_, ?_,
        by omega, ?_⟩
      · have hprod_ge : 15 ≤ (n - 2) / 2 * (2 * n + 3) := by
          nlinarith [show 2 ≤ (n - 2) / 2 by omega]
        omega
      · nlinarith [show 2 ≤ (n - 2) / 2 by omega]
      · nlinarith [show 2 ≤ (n - 2) / 2 by omega]
      · rw [rhsFactorThree_three]
        have h2d : 2 * ((n - 2) / 2) = n - 2 := by omega
        calc
          2 * ((n - 2) / 2 * (2 * n + 3)) = (2 * ((n - 2) / 2)) * (2 * n + 3) := by ring
          _ = (n - 2) * (2 * n + 3) := by rw [h2d]
      · rw [h2k, mul_assoc]
        omega
    · rcases eq_or_lt_of_le hn with rfl | hn4
      · refine ⟨3, 3, ?_⟩
        rw [solutionSet_three_eq]
        simp
      · exact ⟨n - 1, 3 * (n + 1) / 2,
          (odd_family_two_mem_solutionSetWith_three (by omega) hodd).1⟩

/-! ### Pell recurrence for $x_{n-1} = x_n$ and $\liminf_{n \to \infty} \min x_n / x_{n-1} = 1$ -/

/-- Linear recurrence $f_m(a, b) = 10 f_{m-1}(a, b) - f_{m-2}(a, b)$ with $f_0(a, b) = a$ and
$f_1(a, b) = b$ from Section 3 (`Theorem \ref{xneqxn}`). -/
def pellRec (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | m + 2 => 10 * pellRec a b (m + 1) - pellRec a b m

@[simp]
theorem pellRec_zero (a b : ℕ) : pellRec a b 0 = a := rfl

@[simp]
theorem pellRec_one (a b : ℕ) : pellRec a b 1 = b := rfl

theorem pellRec_succ_succ (a b m : ℕ) :
    pellRec a b (m + 2) = 10 * pellRec a b (m + 1) - pellRec a b m := rfl

private theorem pellRec_pos_and_strictMono_and_int {a b : ℕ} (ha : 0 < a) (hab : a < b) (m : ℕ) :
    0 < pellRec a b m ∧ pellRec a b m < pellRec a b (m + 1) ∧
      (pellRec a b (m + 2) : ℤ) = 10 * (pellRec a b (m + 1) : ℤ) - (pellRec a b m : ℤ) := by
  induction m with
  | zero =>
    refine ⟨ha, hab, ?_⟩
    rw [pellRec_succ_succ, pellRec_one, pellRec_zero]
    zify [show a ≤ 10 * b by omega]
  | succ m ih =>
    rcases ih with ⟨_, hlt, _⟩
    have hpos1 : 0 < pellRec a b (m + 1) := by omega
    have hlt2 : pellRec a b (m + 1) < pellRec a b (m + 2) := by
      rw [pellRec_succ_succ]
      omega
    refine ⟨hpos1, hlt2, ?_⟩
    rw [pellRec_succ_succ a b (m + 1)]
    zify [show pellRec a b (m + 1) ≤ 10 * pellRec a b (m + 2) by omega]

private theorem pellRec_strictMono {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    StrictMono (pellRec a b) :=
  strictMono_nat_of_lt_succ fun m ↦ (pellRec_pos_and_strictMono_and_int ha hab m).2.1

private theorem pell_twentyfour_invariant (m : ℕ) :
    (pellRec 5 49 m : ℤ) ^ 2 - 24 * (pellRec 1 10 m : ℤ) ^ 2 = 1 ∧
      (pellRec 5 49 (m + 1) : ℤ) ^ 2 - 24 * (pellRec 1 10 (m + 1) : ℤ) ^ 2 = 1 ∧
      (pellRec 5 49 m : ℤ) * (pellRec 5 49 (m + 1) : ℤ) -
        24 * (pellRec 1 10 m : ℤ) * (pellRec 1 10 (m + 1) : ℤ) = 5 := by
  induction m with
  | zero => norm_num [pellRec]
  | succ m ih =>
    rcases ih with ⟨h1, h2, h12⟩
    have hY := (pellRec_pos_and_strictMono_and_int (by omega : 0 < 5) (by omega : 5 < 49) m).2.2
    have hd := (pellRec_pos_and_strictMono_and_int (by omega : 0 < 1) (by omega : 1 < 10) m).2.2
    refine ⟨h2, ?_, ?_⟩
    · rw [hY, hd]
      linear_combination 100 * h2 - 20 * h12 + h1
    · rw [hY, hd]
      linear_combination 10 * h2 - h12

/-- Pell-equation identities (`Theorem \ref{xneqxn}`): for every $m \in \mathbb{N}$,
$Y_m^2 - 24 d_m^2 = 1$ and $(5 Y_m)^2 - 24 (5 d_m)^2 = 25$, where $d_m = f_m(1, 10)$ and
$Y_m = f_m(5, 49)$. -/
theorem pell_twentyfour_recurrence (m : ℕ) :
    (pellRec 5 49 m : ℤ) ^ 2 - 24 * (pellRec 1 10 m : ℤ) ^ 2 = 1 ∧
      (5 * pellRec 5 49 m : ℤ) ^ 2 - 24 * (5 * pellRec 1 10 m : ℤ) ^ 2 = 25 := by
  have h1 := (pell_twentyfour_invariant m).1
  refine ⟨h1, ?_⟩
  linear_combination 25 * h1

private theorem pellRec_five_fortynine_mod_six (m : ℕ) :
    pellRec 5 49 (2 * m) % 6 = 5 ∧ pellRec 5 49 (2 * m + 1) % 6 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨heven, hodd⟩
    have hlt1 :=
      (pellRec_pos_and_strictMono_and_int (by omega : 0 < 5) (by omega : 5 < 49) (2 * m)).2.1
    have hlt2 :=
      (pellRec_pos_and_strictMono_and_int (by omega : 0 < 5) (by omega : 5 < 49) (2 * m + 1)).2.1
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hlt2
    have h2' : pellRec 5 49 (2 * m + 2) % 6 = 5 := by
      rw [pellRec_succ_succ]
      omega
    have h2 : pellRec 5 49 (2 * (m + 1)) % 6 = 5 := by
      rwa [show 2 * (m + 1) = 2 * m + 2 by omega]
    have hle : pellRec 5 49 (2 * m + 1) ≤ 10 * pellRec 5 49 (2 * m + 2) := by omega
    have h3 : pellRec 5 49 (2 * (m + 1) + 1) % 6 = 1 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pellRec_succ_succ,
        show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      omega
    exact ⟨h2, h3⟩

private def pellEvenN (m : ℕ) : ℕ :=
  (5 * pellRec 5 49 (2 * m + 1) + 7) / 6

private def pellEvenX (m : ℕ) : ℕ :=
  pellEvenN m + 5 * pellRec 1 10 (2 * m + 1) - 1

private theorem pellEvenN_ge_three (m : ℕ) : 3 ≤ pellEvenN m := by
  have hY : 49 ≤ pellRec 5 49 (2 * m + 1) := by
    have hmono := (pellRec_strictMono (by omega : 0 < 5) (by omega : 5 < 49)).monotone
      (show 1 ≤ 2 * m + 1 by omega)
    simpa using hmono
  dsimp only [pellEvenN]
  omega

private theorem pellEvenN_strictMono : StrictMono pellEvenN := by
  intro a b hab
  have hlt : pellRec 5 49 (2 * a + 1) < pellRec 5 49 (2 * b + 1) :=
    pellRec_strictMono (by omega : 0 < 5) (by omega : 5 < 49) (by omega)
  have hmoda := (pellRec_five_fortynine_mod_six a).2
  have hmodb := (pellRec_five_fortynine_mod_six b).2
  dsimp only [pellEvenN]
  omega

private theorem pellEven_mem_solutionSetWith_three (m : ℕ) :
    tuple3 (pellEvenN m) 2 (pellEvenX m) (pellEvenX m) ∈ solutionSetWith (pellEvenN m) 3 := by
  set n := pellEvenN m
  set D := 5 * pellRec 1 10 (2 * m + 1)
  set X := pellEvenX m
  have hn3 : 3 ≤ n := pellEvenN_ge_three m
  have hmod := (pellRec_five_fortynine_mod_six m).2
  have h6n : 6 * n - 7 = 5 * pellRec 5 49 (2 * m + 1) := by
    dsimp only [n, pellEvenN]
    omega
  have hpell := (pell_twentyfour_recurrence (2 * m + 1)).2
  have hD_pos : 0 < D := by
    have hd1 : 1 ≤ pellRec 1 10 (2 * m + 1) := by
      have hmono := (pellRec_strictMono (by omega : 0 < 1) (by omega : 1 < 10)).monotone
        (Nat.zero_le (2 * m + 1))
      simpa using hmono
    dsimp only [D]
    omega
  have hDsq : D * D = rhsFactorThree n 2 := by
    have h2f := two_mul_rhsFactorThree_two n
    have hint : ((D * D : ℕ) : ℤ) = (rhsFactorThree n 2 : ℤ) := by
      have h2fz : 2 * (rhsFactorThree n 2 : ℤ) = ((n : ℤ) - 2) * (3 * (n : ℤ) - 1) := by
        have hcast : ((2 * rhsFactorThree n 2 : ℕ) : ℤ) = (((n - 2) * (3 * n - 1) : ℕ) : ℤ) := by
          exact_mod_cast h2f
        push_cast [show 2 ≤ n by omega, show 1 ≤ 3 * n by omega] at hcast
        exact hcast
      have h6nz : (6 * (n : ℤ) - 7) ^ 2 - 24 * (D : ℤ) ^ 2 = 25 := by
        have hcast : ((6 * n - 7 : ℕ) : ℤ) = ((5 * pellRec 5 49 (2 * m + 1) : ℕ) : ℤ) := by
          exact_mod_cast h6n
        push_cast [show 7 ≤ 6 * n by omega] at hcast
        dsimp only [D]
        push_cast
        rw [hcast]
        exact hpell
      have hid : (6 * (n : ℤ) - 7) ^ 2 - 25 = 12 * (((n : ℤ) - 2) * (3 * (n : ℤ) - 1)) := by ring
      linarith [show ((D * D : ℕ) : ℤ) = (D : ℤ) ^ 2 by push_cast; ring]
    exact_mod_cast hint
  have hX_eq : X = n + D - 1 := rfl
  have hD1 : 1 ≤ D := hD_pos
  rw [mem_solutionSetWith_three_iff hn3]
  refine ⟨le_rfl, by omega, le_rfl, D, D, hD_pos, hD_pos, le_rfl, hDsq, by omega, by omega⟩

/-- Infinitude of solutions with equal last two entries (`Theorem \ref{xneqxn}`): there are
infinitely many pairs $(n, X)$ with $n \geq 3$ and $(\overline{1}_{n-3}, 2, X, X) \in S_3(n)$. -/
theorem infinitely_many_equal_last_two :
    {p : ℕ × ℕ | 3 ≤ p.1 ∧ tuple3 p.1 2 p.2 p.2 ∈ solutionSetWith p.1 3}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ (pellEvenN m, pellEvenX m)) ?_ ?_
  · intro a b hab
    exact pellEvenN_strictMono.injective (Prod.mk.inj hab).1
  · intro m
    exact ⟨pellEvenN_ge_three m, pellEven_mem_solutionSetWith_three m⟩

/-- The minimal ratio $\min_{\overline{X}_n \in S(n)} x_n / x_{n-1}$ for $n \geq 3$ (and `0`
for $n < 3$). -/
noncomputable def minLastRatio (n : ℕ) : ℝ :=
  if hn : 3 ≤ n then
    sInf ((fun x : Fin n → ℕ ↦ (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ)) ''
      solutionSet n)
  else 0

theorem minLastRatio_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    minLastRatio n =
      sInf ((fun x : Fin n → ℕ ↦ (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ)) ''
        solutionSet n) := by
  dsimp only [minLastRatio]
  split_ifs
  rfl

private theorem one_le_minLastRatio {n : ℕ} (hn : 3 ≤ n) : 1 ≤ minLastRatio n := by
  rw [minLastRatio_of_three_le hn]
  rcases solutionSet_nonempty hn with ⟨x₀, hx₀⟩
  refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hpos : (0 : ℝ) < (x ⟨n - 2, by omega⟩ : ℝ) := by exact_mod_cast hx.1 _
  have hle_fin : (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := by
    simp [Fin.le_def]; omega
  have hle : (x ⟨n - 2, by omega⟩ : ℝ) ≤ (x ⟨n - 1, by omega⟩ : ℝ) :=
    Nat.cast_le.mpr (hx.2.1 hle_fin)
  exact (one_le_div hpos).mpr hle

private theorem frequently_minLastRatio_le_one :
    ∃ᶠ n in Filter.atTop, minLastRatio n ≤ 1 := by
  rw [frequently_atTop]
  intro N
  refine ⟨pellEvenN N, pellEvenN_strictMono.id_le N, ?_⟩
  have hn3 := pellEvenN_ge_three N
  have hmem := (pellEven_mem_solutionSetWith_three N).1
  rw [minLastRatio_of_three_le hn3]
  refine csInf_le ⟨1, ?_⟩ ⟨tuple3 (pellEvenN N) 2 (pellEvenX N) (pellEvenX N), hmem, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hpos : (0 : ℝ) < (x ⟨pellEvenN N - 2, by omega⟩ : ℝ) := by exact_mod_cast hx.1 _
    have hle_fin : (⟨pellEvenN N - 2, by omega⟩ : Fin (pellEvenN N)) ≤
        ⟨pellEvenN N - 1, by omega⟩ := by
      simp [Fin.le_def]; omega
    have hle : (x ⟨pellEvenN N - 2, by omega⟩ : ℝ) ≤ (x ⟨pellEvenN N - 1, by omega⟩ : ℝ) :=
      Nat.cast_le.mpr (hx.2.1 hle_fin)
    exact (one_le_div hpos).mpr hle
  · dsimp only
    rw [tuple3_apply_last hn3, tuple3_apply_second_last hn3]
    have hX : (0 : ℝ) < (pellEvenX N : ℝ) := by
      have hd1 : 1 ≤ pellRec 1 10 (2 * N + 1) :=
        (pellRec_pos_and_strictMono_and_int (by omega : 0 < 1) (by omega : 1 < 10) (2 * N + 1)).1
      have : 3 ≤ pellEvenX N := by
        dsimp only [pellEvenX]
        omega
      exact_mod_cast (show 0 < pellEvenX N by omega)
    exact div_self (ne_of_gt hX)

/-- Limit inferior of the minimal ratio (`Theorem \ref{xneqxn}`):
$\liminf_{n \to +\infty} \min_{\overline{X}_n \in S(n)} x_n / x_{n-1} = 1$ in `EReal`. -/
theorem liminf_inf_ratio_eq_one :
    Filter.liminf (fun n ↦ (minLastRatio n : EReal)) Filter.atTop = 1 := by
  have hcobdd : IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ (minLastRatio n : EReal)) :=
    IsCoboundedUnder.of_frequently_le (a := (1 : EReal))
      (frequently_minLastRatio_le_one.mono fun _ h ↦ by exact_mod_cast h)
  refine le_antisymm ?_ ?_
  · refine liminf_le_of_frequently_le ?_
    exact frequently_minLastRatio_le_one.mono fun _ h ↦ by exact_mod_cast h
  · refine le_liminf_of_le hcobdd ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact_mod_cast one_le_minLastRatio hn

/-- Limit inferior of the minimal ratio in $\mathbb{R}$ (`Theorem \ref{xneqxn}`):
$\liminf_{n \to +\infty} \min_{\overline{X}_n \in S(n)} x_n / x_{n-1} = 1$. -/
theorem liminf_inf_ratio_real_eq_one :
    Filter.liminf minLastRatio Filter.atTop = 1 := by
  have hbdd : IsBoundedUnder (· ≥ ·) Filter.atTop minLastRatio :=
    ⟨1, eventually_atTop.mpr ⟨3, fun _ hn ↦ one_le_minLastRatio hn⟩⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) Filter.atTop minLastRatio :=
    IsCoboundedUnder.of_frequently_le (a := 1) frequently_minLastRatio_le_one
  refine le_antisymm ?_ ?_
  · exact liminf_le_of_frequently_le frequently_minLastRatio_le_one hbdd
  · refine le_liminf_of_le hcobdd ?_
    filter_upwards [eventually_ge_atTop 3] with _ hn
    exact one_le_minLastRatio hn

/-! ### General Pell equation $u^2 - 24ab t^2 = 25$ and density of $D_3$ and $D$ in $[1, +\infty)$
-/

private theorem pell_sixth_power_mod_six {d : ℤ} (hd24 : 24 ∣ d) (g : Pell.Solution₁ d) :
    (g ^ 6).x % 6 = 1 ∧ (g ^ 6).y % 6 = 0 := by
  let h : Pell.Solution₁ d := g ^ 3
  have hw_eq : g ^ 6 = h * h := by
    dsimp only [h]
    rw [← pow_add]
  have hy3 : h.y = (4 * g.x ^ 2 - 1) * g.y := by
    have h3_eq : h = (g * g) * g := by
      dsimp only [h]
      rw [pow_succ, pow_two]
    rw [h3_eq, Pell.Solution₁.y_mul, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, ← sq, ← sq,
      g.prop_y]
    ring
  obtain ⟨k, rfl⟩ := hd24
  have hx6 : (g ^ 6).x = 1 + 6 * (8 * k * h.y ^ 2) := by
    rw [hw_eq, Pell.Solution₁.x_mul, ← sq, ← sq, h.prop_x]
    ring
  have hfac : 4 * g.x ^ 2 - 1 = 3 * (1 + 32 * k * g.y ^ 2) := by
    have hprop := g.prop_x
    linear_combination 4 * hprop
  have hdvd3 : (3 : ℤ) ∣ h.y := by
    rw [hy3, hfac]
    exact ⟨(1 + 32 * k * g.y ^ 2) * g.y, by ring⟩
  obtain ⟨q, hq⟩ := hdvd3
  have hy6 : (g ^ 6).y = 6 * (h.x * q) := by
    rw [hw_eq, Pell.Solution₁.y_mul, hq]
    ring
  omega

/-- Infinitely many congruence-constrained solutions to $u^2 - 24ab t^2 = 25$ (Section 3): for
all positive integers $a, b$ such that $24ab$ is not a square, there are infinitely many pairs
$(u, t) \in \mathbb{N}^2$ with $t > 0$, $u^2 - 24ab t^2 = 25$, and $u \equiv 5 \pmod{6}$. -/
theorem pell_general_ab_infinitely_many {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hnsq : ¬IsSquare (24 * a * b)) :
    {p : ℕ × ℕ | 0 < p.2 ∧
      (p.1 : ℤ) ^ 2 - 24 * (a : ℤ) * (b : ℤ) * (p.2 : ℤ) ^ 2 = 25 ∧
      p.1 % 6 = 5}.Infinite := by
  let d : ℤ := 24 * (a : ℤ) * (b : ℤ)
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_nsq : ¬IsSquare d := by
    rintro ⟨c, hc⟩
    refine hnsq ⟨c.natAbs, ?_⟩
    have hc_eq : (c.natAbs * c.natAbs : ℕ) = 24 * a * b := by
      have hcast : ((c.natAbs * c.natAbs : ℕ) : ℤ) = ((24 * a * b : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_mul_abs_self, ← hc]
        dsimp only [d]
        push_cast
        ring
      exact Nat.cast_injective hcast
    exact hc_eq.symm
  obtain ⟨g, hgx, hgy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd_pos hd_nsq
  let w : Pell.Solution₁ d := g ^ 6
  have hw_x : 1 < w.x := by
    have hx_pos : 0 < w.x := Pell.Solution₁.x_pow_pos (by linarith) 6
    have hy_pos : 0 < w.y := Pell.Solution₁.y_pow_succ_pos (by linarith) hgy 5
    have hprop := w.prop
    nlinarith
  have hw_y : 0 < w.y := Pell.Solution₁.y_pow_succ_pos (by linarith) hgy 5
  have hd24 : 24 ∣ d := ⟨(a : ℤ) * (b : ℤ), by dsimp only [d]; ring⟩
  have hw_mod := pell_sixth_power_mod_six hd24 g
  let p : ℕ → Pell.Solution₁ d := fun k ↦ w ^ (k + 1)
  have hp_pos : ∀ k, 0 < (p k).x ∧ 0 < (p k).y := fun k ↦
    ⟨Pell.Solution₁.x_pow_pos (by linarith) (k + 1),
      Pell.Solution₁.y_pow_succ_pos (by linarith) hw_y k⟩
  have hp_y_mono : StrictMono (fun k ↦ (p k).y) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hstep : p (k + 1) = p k * w := pow_succ (w : Pell.Solution₁ d) (k + 1)
    rw [hstep, Pell.Solution₁.y_mul]
    rcases hp_pos k with ⟨hxk, hyk⟩
    nlinarith
  have hp_mod : ∀ k, (p k).x % 6 = 1 ∧ (p k).y % 6 = 0 := by
    intro k
    induction k with
    | zero => simpa [p] using hw_mod
    | succ k ih =>
      have hstep : p (k + 1) = p k * w := pow_succ (w : Pell.Solution₁ d) (k + 1)
      rw [hstep, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
      rcases ih with ⟨hxk, hyk⟩
      rcases hw_mod with ⟨hxw, hyw⟩
      have hxk_eq : (p k).x = 6 * ((p k).x / 6) + 1 := by omega
      have hxw_eq : w.x = 6 * (w.x / 6) + 1 := by dsimp only [w] at hxw ⊢; omega
      have hyk_eq : (p k).y = 6 * ((p k).y / 6) := by omega
      have hyw_eq : w.y = 6 * (w.y / 6) := by dsimp only [w] at hyw ⊢; omega
      have hx_id : (p k).x * w.x + d * ((p k).y * w.y) =
          1 + 6 * ((p k).x / 6 + w.x / 6 + 6 * ((p k).x / 6) * (w.x / 6) +
            d * ((p k).y / 6) * (6 * (w.y / 6))) := by
        linear_combination w.x * hxk_eq + (6 * ((p k).x / 6) + 1) * hxw_eq +
          (d * w.y) * hyk_eq + (d * (6 * ((p k).y / 6))) * hyw_eq
      have hy_id : (p k).x * w.y + (p k).y * w.x =
          6 * ((p k).x * (w.y / 6) + ((p k).y / 6) * w.x) := by
        linear_combination (p k).x * hyw_eq + w.x * hyk_eq
      omega
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((5 * (p k).x).toNat, (5 * (p k).y).toNat)) ?_ ?_
  · intro k₁ k₂ heq
    have hy_eq : (5 * (p k₁).y).toNat = (5 * (p k₂).y).toNat := (Prod.mk.inj heq).2
    have hy1 := (hp_pos k₁).2
    have hy2 := (hp_pos k₂).2
    have hy_int : (p k₁).y = (p k₂).y := by omega
    exact hp_y_mono.injective hy_int
  · intro k
    rcases hp_pos k with ⟨hxk, hyk⟩
    rcases hp_mod k with ⟨hxmod, _⟩
    have hx_cast : (((5 * (p k).x).toNat : ℕ) : ℤ) = 5 * (p k).x := by omega
    have hy_cast : (((5 * (p k).y).toNat : ℕ) : ℤ) = 5 * (p k).y := by omega
    refine ⟨by omega, ?_, by omega⟩
    rw [hx_cast, hy_cast]
    have hprop := (p k).prop
    dsimp only [d] at hprop
    linear_combination 25 * hprop

private theorem limit_point_mem_closure_ratioSetThree {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hnsq : ¬IsSquare (24 * a * b)) :
    (Real.sqrt (24 * (a : ℝ) * (b : ℝ)) + 6 * (b : ℝ)) /
      (Real.sqrt (24 * (a : ℝ) * (b : ℝ)) + 6 * (a : ℝ)) ∈ closure ratioSetThree := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hd_pos_r : (0 : ℝ) < 24 * (a : ℝ) * (b : ℝ) := by nlinarith
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (24 * (a : ℝ) * (b : ℝ)) := ⟨_, rfl⟩
  rw [← hs_def]
  have hs_pos : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr hd_pos_r
  have hs_sq : s ^ 2 = 24 * (a : ℝ) * (b : ℝ) := by
    rw [hs_def]; exact Real.sq_sqrt (le_of_lt hd_pos_r)
  let S := {p : ℕ × ℕ | 0 < p.2 ∧
    (p.1 : ℤ) ^ 2 - 24 * (a : ℤ) * (b : ℤ) * (p.2 : ℤ) ^ 2 = 25 ∧ p.1 % 6 = 5}
  have hS_inf : S.Infinite := pell_general_ab_infinitely_many ha (by omega) hnsq
  obtain ⟨T, hT⟩ :=
    exists_nat_gt ((6 * ((b : ℝ) - (a : ℝ)) * (25 / s + 1)) / (36 * (a : ℝ) ^ 2 * ε))
  let B_u : ℕ := 25 + 24 * a * b * (T + 1) ^ 2
  have hfin : (S ∩ (Set.Iic B_u ×ˢ Set.Iic (T + 1))).Finite :=
    ((Set.finite_Iic B_u).prod (Set.finite_Iic (T + 1))).inter_of_right S
  obtain ⟨⟨u, t⟩, hut_mem, hut_not⟩ := (hS_inf.sdiff hfin).nonempty
  rcases hut_mem with ⟨ht_pos, hpell, humod⟩
  have ht_gt : T + 1 < t := by
    by_contra hle
    push Not at hle
    refine hut_not ⟨⟨ht_pos, hpell, humod⟩, ?_, hle⟩
    dsimp only [B_u]
    have hpell_nat : u ^ 2 = 25 + 24 * a * b * t ^ 2 := by
      have hcast : ((u ^ 2 : ℕ) : ℤ) = ((25 + 24 * a * b * t ^ 2 : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hcast
    have ht_sq : t ^ 2 ≤ (T + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    have hmul_sq : 24 * a * b * t ^ 2 ≤ 24 * a * b * (T + 1) ^ 2 :=
      Nat.mul_le_mul_left (24 * a * b) ht_sq
    calc
      u ≤ u ^ 2 := Nat.le_self_pow (by omega) u
      _ = 25 + 24 * a * b * t ^ 2 := hpell_nat
      _ ≤ 25 + 24 * a * b * (T + 1) ^ 2 := Nat.add_le_add_left hmul_sq 25
  have hu_ge : 11 ≤ u := by
    have hpell_nat : u ^ 2 = 25 + 24 * a * b * t ^ 2 := by
      have hcast : ((u ^ 2 : ℕ) : ℤ) = ((25 + 24 * a * b * t ^ 2 : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hcast
    nlinarith [show 1 ≤ a * b by nlinarith, show 1 ≤ t ^ 2 by nlinarith]
  let n : ℕ := (u + 7) / 6
  let y : ℕ := n + a * t - 1
  let z : ℕ := n + b * t - 1
  have hn3 : 3 ≤ n := by dsimp only [n]; omega
  have h6n : 6 * n = u + 7 := by dsimp only [n]; omega
  have hw_mem : tuple3 n 2 y z ∈ solutionSetWith n 3 := by
    rw [mem_solutionSetWith_three_iff hn3]
    have h2f := two_mul_rhsFactorThree_two n
    have hdprod : (a * t) * (b * t) = rhsFactorThree n 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24)
      have hint :
          ((24 * ((a * t) * (b * t)) : ℕ) : ℤ) = ((24 * rhsFactorThree n 2 : ℕ) : ℤ) := by
        have h2fz : 2 * (rhsFactorThree n 2 : ℤ) = ((n : ℤ) - 2) * (3 * (n : ℤ) - 1) := by
          have hcast : ((2 * rhsFactorThree n 2 : ℕ) : ℤ) = (((n - 2) * (3 * n - 1) : ℕ) : ℤ) := by
            exact_mod_cast h2f
          push_cast [show 2 ≤ n by omega, show 1 ≤ 3 * n by omega] at hcast
          exact hcast
        have h6nz : 6 * (n : ℤ) = (u : ℤ) + 7 := by exact_mod_cast h6n
        have h24f : ((24 * rhsFactorThree n 2 : ℕ) : ℤ) = (u : ℤ) ^ 2 - 25 := by
          have h2 : 2 * ((24 * rhsFactorThree n 2 : ℕ) : ℤ) = 2 * ((u : ℤ) ^ 2 - 25) := by
            calc
              2 * ((24 * rhsFactorThree n 2 : ℕ) : ℤ) = 24 * (2 * (rhsFactorThree n 2 : ℤ)) := by
                push_cast; ring
              _ = 24 * (((n : ℤ) - 2) * (3 * (n : ℤ) - 1)) := by rw [h2fz]
              _ = 2 * ((6 * (n : ℤ) - 12) * (6 * (n : ℤ) - 2)) := by ring
              _ = 2 * (((u : ℤ) + 7 - 12) * ((u : ℤ) + 7 - 2)) := by rw [h6nz]
              _ = 2 * ((u : ℤ) ^ 2 - 25) := by ring
          linarith
        have h24 : ((24 * ((a * t) * (b * t)) : ℕ) : ℤ) = (u : ℤ) ^ 2 - 25 := by
          push_cast; linarith
        linarith
      exact_mod_cast hint
    have hat_pos : 1 ≤ a * t := by nlinarith
    have hbt_ge : a * t ≤ b * t := Nat.mul_le_mul_right t hab
    refine ⟨le_rfl, by dsimp only [y]; omega, by dsimp only [y, z]; omega,
      a * t, b * t, hat_pos, by omega, hbt_ge, hdprod,
      by dsimp only [y]; omega, by dsimp only [z]; omega⟩
  refine ⟨(z : ℝ) / (y : ℝ), ⟨n, hn3, tuple3 n 2 y z, hw_mem, ?_⟩, ?_⟩
  · rw [tuple3_apply_last hn3, tuple3_apply_second_last hn3]
  · rw [Real.dist_eq, abs_sub_comm]
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have ht_pos_r : (0 : ℝ) < (t : ℝ) := by positivity
    have hu_pos_r : (0 : ℝ) < (u : ℝ) := by positivity
    have hy_nat_pos : 0 < y := by have : 1 ≤ a * t := (by nlinarith); dsimp only [y]; omega
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_nat_pos
    have h6y : 6 * (y : ℝ) = (u : ℝ) + 6 * (a : ℝ) * (t : ℝ) + 1 := by
      have hnat : 6 * y = u + 6 * (a * t) + 1 := by dsimp only [y]; omega
      have hcast : ((6 * y : ℕ) : ℝ) = ((u + 6 * (a * t) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    have h6z : 6 * (z : ℝ) = (u : ℝ) + 6 * (b : ℝ) * (t : ℝ) + 1 := by
      have hnat : 6 * z = u + 6 * (b * t) + 1 := by dsimp only [z]; omega
      have hcast : ((6 * z : ℕ) : ℝ) = ((u + 6 * (b * t) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    have hdiff_sq : ((u : ℝ) - s * (t : ℝ)) * ((u : ℝ) + s * (t : ℝ)) = 25 := by
      have hpell_r : (u : ℝ) ^ 2 - 24 * (a : ℝ) * (b : ℝ) * (t : ℝ) ^ 2 = 25 := by
        exact_mod_cast hpell
      calc
        ((u : ℝ) - s * (t : ℝ)) * ((u : ℝ) + s * (t : ℝ))
            = (u : ℝ) ^ 2 - s ^ 2 * (t : ℝ) ^ 2 := by ring
        _ = (u : ℝ) ^ 2 - 24 * (a : ℝ) * (b : ℝ) * (t : ℝ) ^ 2 := by rw [hs_sq]
        _ = 25 := hpell_r
    have hust_pos : 0 < (u : ℝ) + s * (t : ℝ) := by positivity
    have hust_nonneg : 0 ≤ (u : ℝ) - s * (t : ℝ) := by nlinarith
    have hust_le : (u : ℝ) - s * (t : ℝ) ≤ 25 / s := by
      have h1 : ((u : ℝ) - s * (t : ℝ)) * s ≤
          ((u : ℝ) - s * (t : ℝ)) * ((u : ℝ) + s * (t : ℝ)) := by nlinarith
      exact (le_div_iff₀ hs_pos).mpr (by linarith)
    have hsa_pos : (0 : ℝ) < s + 6 * (a : ℝ) := by positivity
    have hy_div6 : (y : ℝ) = ((u : ℝ) + 6 * (a : ℝ) * (t : ℝ) + 1) / 6 := by linarith
    have hz_div6 : (z : ℝ) = ((u : ℝ) + 6 * (b : ℝ) * (t : ℝ) + 1) / 6 := by linarith
    have hsub_eq : (z : ℝ) / (y : ℝ) - (s + 6 * (b : ℝ)) / (s + 6 * (a : ℝ)) =
        (6 * ((a : ℝ) - (b : ℝ)) * ((u : ℝ) - s * (t : ℝ) + 1)) /
          ((6 * (y : ℝ)) * (s + 6 * (a : ℝ))) := by
      rw [hz_div6, hy_div6]
      field_simp [show (u : ℝ) + 6 * (a : ℝ) * (t : ℝ) + 1 ≠ 0 by positivity, ne_of_gt hsa_pos]
      ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos (by linarith) hsa_pos)]
    have habs_num : |6 * ((a : ℝ) - (b : ℝ)) * ((u : ℝ) - s * (t : ℝ) + 1)| ≤
        6 * ((b : ℝ) - (a : ℝ)) * (25 / s + 1) := by
      have hneg : 6 * ((a : ℝ) - (b : ℝ)) * ((u : ℝ) - s * (t : ℝ) + 1) ≤ 0 := by
        have : (a : ℝ) - (b : ℝ) ≤ 0 := by linarith
        nlinarith
      rw [abs_of_nonpos hneg]
      nlinarith
    have hden_ge : 36 * (a : ℝ) ^ 2 * (t : ℝ) ≤ (6 * (y : ℝ)) * (s + 6 * (a : ℝ)) := by
      have h1 : 6 * (a : ℝ) * (t : ℝ) ≤ 6 * (y : ℝ) := by linarith
      have h2 : 6 * (a : ℝ) ≤ s + 6 * (a : ℝ) := by linarith
      calc
        36 * (a : ℝ) ^ 2 * (t : ℝ) = (6 * (a : ℝ) * (t : ℝ)) * (6 * (a : ℝ)) := by ring
        _ ≤ (6 * (y : ℝ)) * (s + 6 * (a : ℝ)) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hden_pos : 0 < 36 * (a : ℝ) ^ 2 * (t : ℝ) := by positivity
    have ht_real_gt :
        (6 * ((b : ℝ) - (a : ℝ)) * (25 / s + 1)) / (36 * (a : ℝ) ^ 2 * ε) < (t : ℝ) :=
      lt_trans hT (by exact_mod_cast (show T < t by omega))
    have hnum_lt : 6 * ((b : ℝ) - (a : ℝ)) * (25 / s + 1) < (t : ℝ) * (36 * (a : ℝ) ^ 2 * ε) :=
      (div_lt_iff₀ (by positivity : 0 < 36 * (a : ℝ) ^ 2 * ε)).mp ht_real_gt
    calc
      |6 * ((a : ℝ) - (b : ℝ)) * ((u : ℝ) - s * (t : ℝ) + 1)| /
          ((6 * (y : ℝ)) * (s + 6 * (a : ℝ)))
          ≤ (6 * ((b : ℝ) - (a : ℝ)) * (25 / s + 1)) / (36 * (a : ℝ) ^ 2 * (t : ℝ)) :=
            div_le_div₀ (by positivity) habs_num hden_pos hden_ge
      _ < ε := by
            rw [div_lt_iff₀ hden_pos]
            linarith [show ε * (36 * (a : ℝ) ^ 2 * (t : ℝ)) =
              (t : ℝ) * (36 * (a : ℝ) ^ 2 * ε) by ring]

private noncomputable def limitRatioFn (q : ℝ) : ℝ :=
  (Real.sqrt (6 * q) + 3 * q) / (Real.sqrt (6 * q) + 3)

private theorem limitRatioFn_eq_of_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    limitRatioFn ((b : ℝ) / (a : ℝ)) =
      (Real.sqrt (24 * (a : ℝ) * (b : ℝ)) + 6 * (b : ℝ)) /
        (Real.sqrt (24 * (a : ℝ) * (b : ℝ)) + 6 * (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsqrt :
      Real.sqrt (24 * (a : ℝ) * (b : ℝ)) = 2 * (a : ℝ) * Real.sqrt (6 * ((b : ℝ) / (a : ℝ))) := by
    have hmul : 24 * (a : ℝ) * (b : ℝ) = (2 * (a : ℝ)) ^ 2 * (6 * ((b : ℝ) / (a : ℝ))) := by
      field_simp [ne_of_gt ha_pos]
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  dsimp only [limitRatioFn]
  rw [hsqrt]
  field_simp [ne_of_gt ha_pos]
  ring

private theorem exists_ge_one_limitRatioFn_eq {r : ℝ} (hr : 1 ≤ r) :
    ∃ q₀ : ℝ, 1 ≤ q₀ ∧ limitRatioFn q₀ = r := by
  set w : ℝ := (r - 1) + Real.sqrt ((r - 1) ^ 2 + 6 * r)
  have hrad_ge : 6 ≤ (r - 1) ^ 2 + 6 * r := by nlinarith
  have hw_ge_sqrt6 : Real.sqrt 6 ≤ w := by
    dsimp only [w]
    linarith [Real.sqrt_le_sqrt hrad_ge]
  have hw_pos : 0 < w := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hw_ge_sqrt6
  have hw_sq : w ^ 2 = 2 * (r - 1) * w + 6 * r := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ (r - 1) ^ 2 + 6 * r)
    dsimp only [w]
    nlinarith
  refine ⟨w ^ 2 / 6, ?_, ?_⟩
  · have h6 : (6 : ℝ) ≤ w ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg 6) hw_ge_sqrt6 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    linarith
  · dsimp only [limitRatioFn]
    have h6q : 6 * (w ^ 2 / 6) = w ^ 2 := by ring
    rw [h6q, Real.sqrt_sq (le_of_lt hw_pos)]
    field_simp [show w + 3 ≠ 0 by linarith]
    linarith

private theorem ratio_algebra_sub (w w₀ : ℝ) (hw : 0 ≤ w) (hw₀ : 0 ≤ w₀) :
    (w + 3 * (w ^ 2 / 6)) / (w + 3) - (w₀ + 3 * (w₀ ^ 2 / 6)) / (w₀ + 3) =
      (w - w₀) * (w * w₀ + 3 * (w + w₀) + 6) / (2 * (w + 3) * (w₀ + 3)) := by
  field_simp [show w + 3 ≠ 0 by linarith, show w₀ + 3 ≠ 0 by linarith]
  ring

private theorem limitRatioFn_lipschitz {q q₀ : ℝ} (hq : 1 ≤ q) (hq₀ : 1 ≤ q₀) :
    |limitRatioFn q - limitRatioFn q₀| ≤ (3 / 2) * |q - q₀| := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set w : ℝ := Real.sqrt (6 * q)
  set w₀ : ℝ := Real.sqrt (6 * q₀)
  have hw_ge2 : 2 ≤ w := by
    have : Real.sqrt 4 ≤ w := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hw₀_ge2 : 2 ≤ w₀ := by
    have : Real.sqrt 4 ≤ w₀ := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hw_sq : w ^ 2 = 6 * q := Real.sq_sqrt (by linarith)
  have hw₀_sq : w₀ ^ 2 = 6 * q₀ := Real.sq_sqrt (by linarith)
  have hdiff_id : limitRatioFn q - limitRatioFn q₀ =
      (w - w₀) * (w * w₀ + 3 * (w + w₀) + 6) / (2 * (w + 3) * (w₀ + 3)) := by
    change (w + 3 * q) / (w + 3) - (w₀ + 3 * q₀) / (w₀ + 3) = _
    have hq_eq : q = w ^ 2 / 6 := by linarith
    have hq₀_eq : q₀ = w₀ ^ 2 / 6 := by linarith
    rw [hq_eq, hq₀_eq]
    exact ratio_algebra_sub w w₀ (by linarith) (by linarith)
  have hfac_pos : 0 < w * w₀ + 3 * (w + w₀) + 6 := by positivity
  have hden_pos : 0 < 2 * (w + 3) * (w₀ + 3) := by positivity
  have hfac_le_den : w * w₀ + 3 * (w + w₀) + 6 ≤ 2 * (w + 3) * (w₀ + 3) := by nlinarith
  have hw_diff : |w - w₀| ≤ (3 / 2) * |q - q₀| := by
    have hprod : (w - w₀) * (w + w₀) = 6 * (q - q₀) := by
      linarith [show w ^ 2 - w₀ ^ 2 = 6 * (q - q₀) by linarith]
    have habs_prod : |w - w₀| * (w + w₀) = 6 * |q - q₀| := by
      have h1 := congrArg abs hprod
      rw [abs_mul, abs_of_pos (by linarith : 0 < w + w₀), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h1
      exact h1
    nlinarith [abs_nonneg (w - w₀)]
  rw [hdiff_id, abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_pos hden_pos]
  have hquot_le1 : (w * w₀ + 3 * (w + w₀) + 6) / (2 * (w + 3) * (w₀ + 3)) ≤ 1 :=
    (div_le_one hden_pos).mpr hfac_le_den
  calc
    |w - w₀| * (w * w₀ + 3 * (w + w₀) + 6) / (2 * (w + 3) * (w₀ + 3))
        = |w - w₀| * ((w * w₀ + 3 * (w + w₀) + 6) / (2 * (w + 3) * (w₀ + 3))) := by ring
    _ ≤ |w - w₀| * 1 := mul_le_mul_of_nonneg_left hquot_le1 (abs_nonneg _)
    _ = |w - w₀| := mul_one _
    _ ≤ (3 / 2) * |q - q₀| := hw_diff

private theorem mod16_sq_ne_eight (r : Fin 16) : (r.1 * r.1) % 16 ≠ 8 := by
  fin_cases r <;> decide

private theorem not_isSquare_twentyfour_odd_mul_odd (m k : ℕ) :
    ¬IsSquare (24 * (2 * m + 1) * (2 * k + 1)) := by
  rintro ⟨s, hs⟩
  have hmod16 : (24 * (2 * m + 1) * (2 * k + 1)) % 16 = 8 := by
    have hodd : (2 * m + 1) * (2 * k + 1) = 2 * (2 * m * k + m + k) + 1 := by ring
    have hprod : 24 * (2 * m + 1) * (2 * k + 1) =
        16 * (3 * (2 * m * k + m + k) + 1) + 8 := by
      calc
        24 * (2 * m + 1) * (2 * k + 1) = 24 * ((2 * m + 1) * (2 * k + 1)) := by ring
        _ = 24 * (2 * (2 * m * k + m + k) + 1) := by rw [hodd]
        _ = 16 * (3 * (2 * m * k + m + k) + 1) + 8 := by ring
    rw [hprod]
    omega
  have hsq_mod16 : (s * s) % 16 ≠ 8 := by
    have hcongr : (s * s) % 16 = ((s % 16) * (s % 16)) % 16 := by
      have hdecomp : s * s =
          16 * (16 * (s / 16) ^ 2 + 2 * (s / 16) * (s % 16)) + (s % 16) * (s % 16) := by
        have hdiv : s = 16 * (s / 16) + s % 16 := (Nat.div_add_mod s 16).symm
        conv_lhs => rw [hdiv]
        ring
      rw [hdecomp]
      omega
    rw [hcongr]
    exact mod16_sq_ne_eight ⟨s % 16, Nat.mod_lt s (by omega)⟩
  omega

/-- Density of $D_3$ in $[1, +\infty)$ (Theorem in Section 3):
$[1, +\infty) \subseteq \overline{D_3}$. -/
theorem dense_ratioSetThree : Set.Ici (1 : ℝ) ⊆ closure ratioSetThree := by
  intro r hr
  rw [Set.mem_Ici] at hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q₀, hq₀, hφq₀⟩ := exists_ge_one_limitRatioFn_eq hr
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let m : ℕ := ⌈2 / δ⌉₊ + 1
  let a : ℕ := 2 * m + 1
  let k : ℕ := ⌈(q₀ * (a : ℝ) - 1) / 2⌉₊
  let b : ℕ := 2 * k + 1
  have ha_pos : 0 < a := by dsimp only [a]; omega
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have ha_gt : 2 / δ < (a : ℝ) := by
    have hm : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have ha_cast : (a : ℝ) = 2 * ((⌈2 / δ⌉₊ : ℝ) + 1) + 1 := by
      dsimp only [a, m]; push_cast; ring
    linarith
  have hk_bound : (q₀ * (a : ℝ) - 1) / 2 ≤ (k : ℝ) ∧ (k : ℝ) < (q₀ * (a : ℝ) - 1) / 2 + 1 := by
    refine ⟨Nat.le_ceil _, ?_⟩
    have hnonneg : 0 ≤ (q₀ * (a : ℝ) - 1) / 2 := by
      have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 3 ≤ a by dsimp only [a, m]; omega)
      nlinarith
    exact Nat.ceil_lt_add_one hnonneg
  have hb_cast : (b : ℝ) = 2 * (k : ℝ) + 1 := by dsimp only [b]; push_cast; rfl
  have hq_lo : q₀ ≤ (b : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_r]
    linarith
  have hq_hi : (b : ℝ) / (a : ℝ) < q₀ + δ := by
    rw [div_lt_iff₀ ha_r]
    have h2 : 2 < (a : ℝ) * δ := (div_lt_iff₀ hδ).mp ha_gt
    linarith [show (a : ℝ) * δ = δ * (a : ℝ) by ring]
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ (b : ℝ) := by
      have : 1 ≤ (b : ℝ) / (a : ℝ) := le_trans hq₀ hq_lo
      exact (one_le_div ha_r).mp this
    exact_mod_cast this
  have hL_mem : limitRatioFn ((b : ℝ) / (a : ℝ)) ∈ closure ratioSetThree := by
    rw [limitRatioFn_eq_of_nat ha_pos (by omega : 0 < b)]
    exact limit_point_mem_closure_ratioSetThree ha_pos hab
      (not_isSquare_twentyfour_odd_mul_odd m k)
  have hdist_L : |limitRatioFn ((b : ℝ) / (a : ℝ)) - r| < ε / 2 := by
    rw [← hφq₀]
    have hlip := limitRatioFn_lipschitz (le_trans hq₀ hq_lo) hq₀
    have habs : |(b : ℝ) / (a : ℝ) - q₀| < δ := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h32 : (3 / 2 : ℝ) * |(b : ℝ) / (a : ℝ) - q₀| < ε / 2 := by
      dsimp only [δ] at habs
      linarith
    linarith
  obtain ⟨x, hx_mem, hx_dist⟩ := Metric.mem_closure_iff.mp hL_mem (ε / 2) (by linarith)
  refine ⟨x, hx_mem, ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hx_dist ⊢
  have habs_tri : |x - r| ≤ |x - limitRatioFn ((b : ℝ) / (a : ℝ))| +
      |limitRatioFn ((b : ℝ) / (a : ℝ)) - r| := abs_sub_le _ _ _
  linarith

/-- Density of $D$ in $[1, +\infty)$ (Theorem in Section 3):
$[1, +\infty) \subseteq \overline{D}$. -/
theorem dense_ratioSet : Set.Ici (1 : ℝ) ⊆ closure ratioSet :=
  dense_ratioSetThree.trans (closure_mono ratioSetThree_subset_ratioSet)

end Papers.arxiv_2203_03942
