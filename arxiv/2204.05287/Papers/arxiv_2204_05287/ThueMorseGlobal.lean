module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2204_05287.Defs

/-!
# Global Monochromatic Arithmetic Progressions in the Thue–Morse Sequence (`arxiv-2204.05287`)

Global monochromatic arithmetic progression lengths $A_{\mathbf{t}}(d) = A_1(d)$ in the Thue–Morse
sequence `TauCeti.thueMorse` (`patternWord [true]`) for Bartosz Sobolewski, *On monochromatic
arithmetic progressions in binary words associated with pattern sequences* (`arXiv:2204.05287v2`).

We prove:
1. **Even-difference invariance**: $A_{\mathbf{t}}(2d) = A_{\mathbf{t}}(d)$ and
   $A_{\mathbf{t}}(2^j d) = A_{\mathbf{t}}(d)$ for all $j, d \in \mathbb{N}$.
2. **Dyadic block and shift-collision structure**: block decomposition of `TauCeti.thueMorse` on
   $2^k m + r$ ($r < 2^k$), bitwise complementation on $[0, 2^k)$, and the shift-collision
   divisibility criterion forcing $2^b \mid m$ whenever `bne (thueMorse (m + i)) (thueMorse i)` is
   constant on $0 \le i \le 2^b$.
3. **Parshina's theorem**: exact evaluation of $A_{\mathbf{t}}(2^k - 1)$ for all $k \ge 1$
   ($2^k + 4$ for even $k$, $2^k$ for odd $k$) and
   $\max_{1 \le d \le 2^k - 2} A_{\mathbf{t}}(d) \le 2^k$.
4. **Aedo–Grimm–Nagai–Staynova theorem**: $A_{\mathbf{t}}(2^k + 1) = 2^k + 2$ for all $k \ge 2$,
   with benchmark $A_1(9) = 10$.
5. **Specialization of the general $2$-adic bound to $v = 1$**: unweighted odd-$k$ bound
   $\max_{1 \le d < 2^k} A_1(d) \le 2^k$, exact criteria for $A_1(d) \le 2^{k - \nu_2(d)}$ and
   $A_{\mathbf{t}}(d) \le 2^{\ell(d) - \nu_2(d)}$, and counterexamples whenever the odd part
   $d / 2^{\nu_2(d)}$ equals $2^m - 1$ with $m \ge 2$ even.

## Main declarations
- `Papers.arxiv_2204_05287.monoProgLen_thueMorse_two_mul`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_two_mul`,
  `Papers.arxiv_2204_05287.monoProgLen_thueMorse_two_pow_mul`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_two_pow_mul`.
- `Papers.arxiv_2204_05287.thueMorse_two_pow_mul_add`,
  `Papers.arxiv_2204_05287.thueMorse_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.thueMorse_two_pow_sub_one_sub`,
  `Papers.arxiv_2204_05287.thueMorse_bne_shift_collision`,
  `Papers.arxiv_2204_05287.exists_thueMorse_bne_shift_ne_of_not_dvd`.
- `Papers.arxiv_2204_05287.thueMorse_progLen_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.thueMorse_progLen_le_two_pow`,
  `Papers.arxiv_2204_05287.sup_thueMorse_progLen_Icc_le_two_pow`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_two_pow`,
  `Papers.arxiv_2204_05287.sup_patternProgLen_singleton_true_Icc_le_two_pow`.
- `Papers.arxiv_2204_05287.thueMorse_progLen_two_pow_add_one`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_two_pow_add_one`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_nine`.
- `Papers.arxiv_2204_05287.sup_patternProgLen_singleton_true_Ico_le_two_pow_of_odd`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_general_bound_of_odd`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_general_bound_of_odd_of_odd`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_general_bound_iff`,
  `Papers.arxiv_2204_05287.not_patternProgLen_singleton_true_le_general_bound_of_even`,
  `Papers.arxiv_2204_05287.not_patternProgLen_singleton_true_le_general_bound_three_six`,
  `Papers.arxiv_2204_05287.not_patternProgLen_singleton_true_le_general_bound_three_mul_two_pow`,
  `Papers.arxiv_2204_05287.thueMorse_progLen_le_two_pow_binLength_sub_padicValNat`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
-  (, ,
  , Remark 2): `thueMorse_progLen_le_two_pow`,
  `sup_thueMorse_progLen_Icc_le_two_pow`, `thueMorse_progLen_two_pow_sub_one`,
  `thueMorse_progLen_two_pow_add_one`, `monoProgLen_thueMorse_two_mul`,
  `sup_patternProgLen_singleton_true_Ico_le_two_pow_of_odd`,
  `patternProgLen_singleton_true_le_general_bound_of_odd`,
  `patternProgLen_singleton_true_le_general_bound_of_odd_of_odd`,
  `patternProgLen_singleton_true_le_general_bound_iff`,
  `not_patternProgLen_singleton_true_le_general_bound_of_even`,
  `not_patternProgLen_singleton_true_le_general_bound_three_six`.
- , , : `patternProgLen_singleton_true_two_mul`,
  `thueMorse_progLen_le_two_pow_binLength_sub_padicValNat`.

## Formalization Notes
In `arXiv:2204.05287v2`, Remark 2 (lines 178–180) states that the $\nu_2(d)$-weighted inequality
$A_v(d) \le 2^{k + |v| - \nu_2(d) - 1}$ of
($A_1(d) \le 2^{k - \nu_2(d)}$ for $v = 1$ and $1 \le d < 2^k$) holds when $k$ is odd, and
Section 7 (lines 1321–1323, ) states $A_1(d) \le 2^{\ell(d) - \nu_2(d)}$
for $d \ne 2^k - 1$. When $\nu_2(d) \ge 1$, dividing out $2^{\nu_2(d)}$ can change the exponent
parity so that the odd part $d / 2^{\nu_2(d)}$ equals $2^m - 1$ with $m \ge 2$ even: for $k = 3$
(odd) and $d = 6 = 2(2^2 - 1)$ ($\ell(6) = 3$, $\nu_2(6) = 1$),
$A_1(6) = A_{\mathbf{t}}(3) = 8 > 4 = 2^{3 - \nu_2(6)}$ (proved in
`not_patternProgLen_singleton_true_le_general_bound_three_six`, and for all $k \ge 2$ at
$d = 3 \cdot 2^{k - 2}$ in
`not_patternProgLen_singleton_true_le_general_bound_three_mul_two_pow`). Both the unweighted bound
$\max_{1 \le d < 2^k} A_1(d) \le 2^k$ for odd $k \ge 1$ and the exact odd-part criteria are proved
alongside. -/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Even-Difference Invariance $A_{\mathbf{t}}(2d) = A_{\mathbf{t}}(d)$ -/

private lemma monoProgLenFrom_thueMorse_two_mul_start (n d : ℕ) :
    monoProgLenFrom TauCeti.thueMorse (2 * n) (2 * d) =
      monoProgLenFrom TauCeti.thueMorse n d := by
  rw [monoProgLenFrom_def, monoProgLenFrom_def]; congr 2; ext l; simp only [Set.mem_ofPred_eq]
  rw [show 2 * n + l * (2 * d) = 2 * (n + l * d) by ring, thueMorse_two_mul, thueMorse_two_mul]
private lemma monoProgLenFrom_thueMorse_two_mul_step (n d : ℕ) :
    monoProgLenFrom TauCeti.thueMorse n (2 * d) =
      monoProgLenFrom TauCeti.thueMorse (n / 2) d := by
  set q := n / 2; have hdiv : 2 * q + n % 2 = n := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · conv_lhs => rw [show n = 2 * q by omega]
    exact monoProgLenFrom_thueMorse_two_mul_start q d
  · rw [monoProgLenFrom_def, monoProgLenFrom_def]; congr 2; ext l; simp only [Set.mem_ofPred_eq]
    have hn : n = 2 * q + 1 := by omega
    rw [show n + l * (2 * d) = 2 * (q + l * d) + 1 by rw [hn]; ring, thueMorse_two_mul_add_one]
    conv_lhs => rw [hn, thueMorse_two_mul_add_one]
    simp
/-- Doubling the common difference preserves $A_{\mathbf{t}}(2d) = A_{\mathbf{t}}(d)$ in the
Thue–Morse sequence. -/
theorem monoProgLen_thueMorse_two_mul (d : ℕ) :
    monoProgLen TauCeti.thueMorse (2 * d) = monoProgLen TauCeti.thueMorse d :=
  le_antisymm
    (monoProgLen_le_iff.mpr fun n ↦ (monoProgLenFrom_thueMorse_two_mul_step n d).trans_le
      (monoProgLenFrom_le_monoProgLen _ _ _))
    (monoProgLen_le_iff.mpr fun n ↦ (monoProgLenFrom_thueMorse_two_mul_start n d).symm.trans_le
      (monoProgLenFrom_le_monoProgLen _ _ _))
/-- Doubling the common difference preserves $A_1(2d) = A_1(d)$ for the pattern `v = [true]`. -/
theorem patternProgLen_singleton_true_two_mul (d : ℕ) :
    patternProgLen [true] (2 * d) = patternProgLen [true] d := by
  simp [monoProgLen_thueMorse_two_mul]
/-- Scaling the common difference by $2^j$ preserves `monoProgLen TauCeti.thueMorse`. -/
theorem monoProgLen_thueMorse_two_pow_mul (j d : ℕ) :
    monoProgLen TauCeti.thueMorse (2 ^ j * d) = monoProgLen TauCeti.thueMorse d := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, monoProgLen_thueMorse_two_mul, ih]
/-- Scaling the common difference by $2^j$ preserves `patternProgLen [true]`. -/
theorem patternProgLen_singleton_true_two_pow_mul (j d : ℕ) :
    patternProgLen [true] (2 ^ j * d) = patternProgLen [true] d := by
  simp [monoProgLen_thueMorse_two_pow_mul]

/-! ### 2. Dyadic Block Laws and the Shift-Collision Divisibility Criterion -/

private lemma four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k :=
  (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.zero_lt_two hk)
private lemma thueMorse_two : TauCeti.thueMorse 2 = true := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, thueMorse_two_mul, thueMorse_one]
private lemma thueMorse_three : TauCeti.thueMorse 3 = false := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, thueMorse_two_mul_add_one, thueMorse_one]; rfl
private lemma forall_thueMorse_eq_of_lt {n d L : ℕ}
    (hgt : ((L : ℕ) : ℕ∞) < monoProgLenFrom TauCeti.thueMorse n d) :
    ∀ i < L + 1, TauCeti.thueMorse (n + i * d) = TauCeti.thueMorse n := by
  refine natCast_le_monoProgLenFrom_iff.mp ?_
  cases h : monoProgLenFrom TauCeti.thueMorse n d with
  | top => simp
  | coe u => rw [h] at hgt; exact_mod_cast hgt
/-- Dyadic block decomposition of `TauCeti.thueMorse` on `2 ^ k * m + r` for `r < 2 ^ k`. -/
theorem thueMorse_two_pow_mul_add {k r : ℕ} (hr : r < 2 ^ k) (m : ℕ) :
    TauCeti.thueMorse (2 ^ k * m + r) = bne (TauCeti.thueMorse m) (TauCeti.thueMorse r) := by
  induction k generalizing r with
  | zero => obtain rfl : r = 0 := by simpa using hr
            simp
  | succ k ih =>
    have hq : r / 2 < 2 ^ k := by rw [pow_succ] at hr; omega
    have hdiv := Nat.div_add_mod r 2; rcases Nat.mod_two_eq_zero_or_one r with hm | hm
    · rw [show 2 ^ (k + 1) * m + r = 2 * (2 ^ k * m + r / 2) by rw [pow_succ', mul_assoc]; omega,
        thueMorse_two_mul, ih hq]
      conv_rhs => rw [show r = 2 * (r / 2) by omega, thueMorse_two_mul]
    · rw [show 2 ^ (k + 1) * m + r = 2 * (2 ^ k * m + r / 2) + 1 by
          rw [pow_succ', mul_assoc]; omega, thueMorse_two_mul_add_one, ih hq]
      conv_rhs => rw [show r = 2 * (r / 2) + 1 by omega, thueMorse_two_mul_add_one]
      cases TauCeti.thueMorse m <;> cases TauCeti.thueMorse (r / 2) <;> rfl
/-- At `2 ^ k - 1`, `TauCeti.thueMorse (2 ^ k - 1)` equals the parity of `k`. -/
theorem thueMorse_two_pow_sub_one (k : ℕ) :
    TauCeti.thueMorse (2 ^ k - 1) = decide (k % 2 = 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ']; omega,
      thueMorse_two_mul_add_one, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]
/-- Bitwise complementation identity `t_{2^k - 1 - i} = (k mod 2) ⊕ t_i` for `i < 2 ^ k`. -/
theorem thueMorse_two_pow_sub_one_sub {k i : ℕ} (hi : i < 2 ^ k) :
    TauCeti.thueMorse (2 ^ k - 1 - i) = bne (decide (k % 2 = 1)) (TauCeti.thueMorse i) := by
  induction k generalizing i with
  | zero => obtain rfl : i = 0 := by simpa using hi
            simp
  | succ k ih =>
    have hq : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have hdiv := Nat.div_add_mod i 2
    rcases Nat.mod_two_eq_zero_or_one i with hm | hm
    · rw [show 2 ^ (k + 1) - 1 - i = 2 * (2 ^ k - 1 - i / 2) + 1 by rw [pow_succ']; omega,
        thueMorse_two_mul_add_one, ih hq]
      conv_rhs => rw [show i = 2 * (i / 2) by omega, thueMorse_two_mul]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        cases TauCeti.thueMorse (i / 2) <;> simp [Nat.add_mod, hk]
    · rw [show 2 ^ (k + 1) - 1 - i = 2 * (2 ^ k - 1 - i / 2) by rw [pow_succ']; omega,
        thueMorse_two_mul, ih hq]
      conv_rhs => rw [show i = 2 * (i / 2) + 1 by omega, thueMorse_two_mul_add_one]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        cases TauCeti.thueMorse (i / 2) <;> simp [Nat.add_mod, hk]
private lemma thueMorse_two_pow_sub_two {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.thueMorse (2 ^ k - 2) = !decide (k % 2 = 1) := by
  have h4 := four_le_two_pow hk
  rw [show 2 ^ k - 2 = 2 ^ k - 1 - 1 by omega, thueMorse_two_pow_sub_one_sub (by omega),
    thueMorse_one]; cases decide (k % 2 = 1) <;> rfl
private lemma thueMorse_two_pow_sub_three {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.thueMorse (2 ^ k - 3) = !decide (k % 2 = 1) := by
  have h4 := four_le_two_pow hk
  rw [show 2 ^ k - 3 = 2 ^ k - 1 - 2 by omega, thueMorse_two_pow_sub_one_sub (by omega),
    thueMorse_two]; cases decide (k % 2 = 1) <;> rfl
/-- **Shift-collision lemma for Thue–Morse**: for every `a : ℕ` and odd `q`, writing
`m = 2 ^ a * q`, at least one of `i = 2 ^ a` or `i = 2 ^ (a + 1)` satisfies
`bne (thueMorse (m + i)) (thueMorse i) ≠ thueMorse m`. -/
theorem thueMorse_bne_shift_collision {a q : ℕ} (hq : Odd q) :
    bne (TauCeti.thueMorse (2 ^ a * q + 2 ^ a)) (TauCeti.thueMorse (2 ^ a)) ≠
        TauCeti.thueMorse (2 ^ a * q) ∨
      bne (TauCeti.thueMorse (2 ^ a * q + 2 ^ (a + 1))) (TauCeti.thueMorse (2 ^ (a + 1))) ≠
        TauCeti.thueMorse (2 ^ a * q) := by
  obtain ⟨r, rfl⟩ := hq
  rw [show 2 ^ a * (2 * r + 1) + 2 ^ a = 2 ^ a * (2 * (r + 1)) by ring,
    show 2 ^ a * (2 * r + 1) + 2 ^ (a + 1) = 2 ^ a * (2 * (r + 1) + 1) by rw [pow_succ]; ring,
    thueMorse_two_pow_mul, thueMorse_two_pow_mul, thueMorse_two_pow_mul, thueMorse_two_pow,
    thueMorse_two_pow, thueMorse_two_mul, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one]
  cases TauCeti.thueMorse (r + 1) <;> cases TauCeti.thueMorse r <;> simp
private lemma two_pow_padicValNat_mul_odd {m : ℕ} (hm : m ≠ 0) :
    Odd (m.divMaxPow 2) ∧ 2 ^ padicValNat 2 m * m.divMaxPow 2 = m := by
  have hndvd : ¬ 2 ∣ m.divMaxPow 2 := Nat.not_dvd_divMaxPow Nat.one_lt_two hm
  exact ⟨Nat.not_even_iff_odd.mp fun he ↦ hndvd (even_iff_two_dvd.mp he),
    (mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 m)⟩
/-- Whenever `¬ 2 ^ b ∣ m`, there exists a shift `1 ≤ i ≤ 2 ^ b` breaking the additive identity
`bne (thueMorse (m + i)) (thueMorse i) = thueMorse m`. -/
theorem exists_thueMorse_bne_shift_ne_of_not_dvd {m b : ℕ} (hndvd : ¬ 2 ^ b ∣ m) :
    ∃ i, 1 ≤ i ∧ i ≤ 2 ^ b ∧
      bne (TauCeti.thueMorse (m + i)) (TauCeti.thueMorse i) ≠ TauCeti.thueMorse m := by
  have hm : m ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero _)
  obtain ⟨hq, hmeq⟩ := two_pow_padicValNat_mul_odd hm; set a := padicValNat 2 m
  have hab : a + 1 ≤ b := by
    by_contra! hlt
    exact hndvd ((Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ hlt)).trans ⟨m.divMaxPow 2, hmeq.symm⟩)
  rw [← hmeq]; rcases thueMorse_bne_shift_collision (a := a) hq with h1 | h2
  · exact ⟨2 ^ a, Nat.one_le_two_pow, Nat.pow_le_pow_right Nat.zero_lt_two (by omega), h1⟩
  · exact ⟨2 ^ (a + 1), Nat.one_le_two_pow, Nat.pow_le_pow_right Nat.zero_lt_two hab, h2⟩
private lemma dvd_pred_of_forall_bne_thueMorse_eq {k M : ℕ} (hk : 1 ≤ k)
    (hlow : ∀ i < 2 ^ k, bne (TauCeti.thueMorse (M + i)) (TauCeti.thueMorse i) =
      TauCeti.thueMorse M) : 2 ^ (k - 1) ∣ M := by
  by_contra hndvd; obtain ⟨i, _, hi_le, hne⟩ := exists_thueMorse_bne_shift_ne_of_not_dvd hndvd
  exact hne (hlow i (lt_of_le_of_lt hi_le (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))))

/-! ### 3. Parshina's Theorem -/

private lemma monoProgLen_thueMorse_two_pow_sub_one_le_of_odd {k : ℕ} (hodd : Odd k) :
    monoProgLen TauCeti.thueMorse (2 ^ k - 1) ≤ (2 ^ k : ℕ∞) := by
  rw [show (2 ^ k : ℕ∞) = ((2 ^ k : ℕ) : ℕ∞) by norm_cast, monoProgLen_le_iff]
  intro n; rw [monoProgLenFrom_le_natCast_iff]; set l := n % 2 ^ k; set m := n / 2 ^ k
  have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
  have hn_eq : n = 2 ^ k * m + l := (Nat.div_add_mod n (2 ^ k)).symm
  have hodd_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
  have step_l : n + l * (2 ^ k - 1) = 2 ^ k * (m + l) := by
    rw [hn_eq]; zify [@Nat.one_le_two_pow k]; ring
  have ht_l : TauCeti.thueMorse (n + l * (2 ^ k - 1)) = TauCeti.thueMorse (m + l) := by
    rw [step_l, thueMorse_two_pow_mul]
  have ht_l1 : TauCeti.thueMorse (n + (l + 1) * (2 ^ k - 1)) = !TauCeti.thueMorse (m + l) := by
    rw [show n + (l + 1) * (2 ^ k - 1) = (n + l * (2 ^ k - 1)) + (2 ^ k - 1) by ring, step_l,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_one, hodd_mod]
    cases TauCeti.thueMorse (m + l) <;> rfl
  rcases eq_or_ne l 0 with hl0 | hl0
  · refine ⟨1, le_rfl, Nat.one_le_two_pow, ?_⟩; simp only [hl0, zero_add] at ht_l1
    rw [ht_l1, show n = 2 ^ k * m by rw [hn_eq, hl0, add_zero], thueMorse_two_pow_mul]
    cases TauCeti.thueMorse m <;> decide
  · by_cases hsame : TauCeti.thueMorse (n + l * (2 ^ k - 1)) = TauCeti.thueMorse n
    · refine ⟨l + 1, by omega, by omega, ?_⟩
      rw [ht_l1, ← hsame, ht_l]; cases TauCeti.thueMorse (m + l) <;> decide
    · exact ⟨l, Nat.pos_of_ne_zero hl0, by omega, hsame⟩
private lemma thueMorse_two_pow_sub_one_ge_of_odd {k : ℕ} (hodd : Odd k) :
    (2 ^ k : ℕ∞) ≤ monoProgLen TauCeti.thueMorse (2 ^ k - 1) := by
  rw [show (2 ^ k : ℕ∞) = ((2 ^ k : ℕ) : ℕ∞) by norm_cast, natCast_le_monoProgLen_iff]
  refine ⟨2 ^ k - 1, natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_⟩
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have hodd_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hbase : TauCeti.thueMorse (2 ^ k - 1) = true := by
    rw [thueMorse_two_pow_sub_one, hodd_mod]; rfl
  rw [hbase]; rcases eq_or_lt_of_le (Nat.lt_iff_le_pred hpow |>.mp hi) with rfl | hi_lt
  · rw [show 2 ^ k - 1 + (2 ^ k - 1) * (2 ^ k - 1) = 2 ^ k * (2 ^ k - 1) by zify [hpow]; ring,
      thueMorse_two_pow_mul, hbase]
  · rw [show 2 ^ k - 1 + i * (2 ^ k - 1) = 2 ^ k * i + (2 ^ k - 1 - i) by
      zify [hpow, show i ≤ 2 ^ k - 1 by omega]; ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_one_sub hi, hodd_mod]
    cases TauCeti.thueMorse i <;> rfl
private lemma monoProgLenFrom_anchor_two_pow_sub_one_le {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (M : ℕ) : monoProgLenFrom TauCeti.thueMorse (2 ^ k * M + (2 ^ k - 1)) (2 ^ k - 1) ≤
      (2 ^ k + 2 : ℕ∞) := by
  by_contra! hgt
  have hall := forall_thueMorse_eq_of_lt (L := 2 ^ k + 2) (by exact_mod_cast hgt)
  have hpow4 := four_le_two_pow hk; have heven_mod : k % 2 = 0 := Nat.even_iff.mp heven
  set d := 2 ^ k - 1; set N := 2 ^ k * M + d
  have hN0 : TauCeti.thueMorse N = TauCeti.thueMorse M := by
    rw [show N = 2 ^ k * M + (2 ^ k - 1) from rfl, thueMorse_two_pow_mul_add (by omega),
      thueMorse_two_pow_sub_one, heven_mod]; cases TauCeti.thueMorse M <;> rfl
  have hlow : ∀ i < 2 ^ k, bne (TauCeti.thueMorse (M + i)) (TauCeti.thueMorse i) =
      TauCeti.thueMorse M := fun i hi ↦ by
    have hstep := hall i (by omega)
    rw [show N + i * d = 2 ^ k * (M + i) + (2 ^ k - 1 - i) by
        simp only [N, d]; zify [show 1 ≤ 2 ^ k by omega, show i ≤ 2 ^ k - 1 by omega]; ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_one_sub hi,
      heven_mod, hN0] at hstep; simpa using hstep
  have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by cases k <;> [omega; simp [pow_succ']]
  have hstep1 : (!TauCeti.thueMorse (M + 2 ^ k)) = TauCeti.thueMorse M := by
    have h := hall (2 ^ k + 1) (by omega)
    rw [show N + (2 ^ k + 1) * d = 2 ^ k * (M + 2 ^ k) + (2 ^ k - 2) by
        simp only [N, d]; zify [show 1 ≤ 2 ^ k by omega, show 2 ≤ 2 ^ k by omega]; ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_two hk, heven_mod, hN0] at h
    simpa using h
  obtain ⟨q, rfl⟩ := dvd_pred_of_forall_bne_thueMorse_eq (by omega) hlow
  rcases Nat.even_or_odd q with ⟨J, rfl⟩ | ⟨r, rfl⟩
  · have hM_eq : 2 ^ (k - 1) * (J + J) = 2 ^ k * J := by linear_combination J * h2k_split.symm
    have hstep2 := hall (2 ^ k + 2) (by omega)
    rw [show N + (2 ^ k + 2) * d = 2 ^ k * (2 ^ k * (J + 1) + 1) + (2 ^ k - 3) by
        simp only [N, d]; rw [hM_eq]; zify [show 1 ≤ 2 ^ k by omega, show 3 ≤ 2 ^ k by omega]; ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega), thueMorse_one,
      thueMorse_two_pow_sub_three hk, heven_mod, hN0, hM_eq, thueMorse_two_pow_mul] at hstep2
    rw [hM_eq, show 2 ^ k * J + 2 ^ k = 2 ^ k * (J + 1) by ring, thueMorse_two_pow_mul,
      thueMorse_two_pow_mul] at hstep1
    cases TauCeti.thueMorse (J + 1) <;> cases TauCeti.thueMorse J <;> simp_all
  · have hhalf := hlow (2 ^ (k - 1)) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    rw [show 2 ^ (k - 1) * (2 * r + 1) + 2 ^ (k - 1) = 2 ^ (k - 1) * (2 * (r + 1)) by ring,
      thueMorse_two_pow_mul, thueMorse_two_pow, thueMorse_two_pow_mul, thueMorse_two_mul] at hhalf
    rw [show 2 ^ (k - 1) * (2 * r + 1) + 2 ^ k = 2 ^ (k - 1) * (2 * (r + 1) + 1) by
        linear_combination h2k_split,
      thueMorse_two_pow_mul, thueMorse_two_pow_mul, thueMorse_two_mul_add_one] at hstep1
    cases TauCeti.thueMorse (r + 1) <;> cases TauCeti.thueMorse (2 * r + 1) <;> simp_all
private lemma monoProgLen_thueMorse_two_pow_sub_one_le_of_even {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) : monoProgLen TauCeti.thueMorse (2 ^ k - 1) ≤ (2 ^ k + 4 : ℕ∞) := by
  rw [monoProgLen_le_iff]; intro n; have hpow4 := four_le_two_pow hk
  set d := 2 ^ k - 1; set l := n % 2 ^ k; set m := n / 2 ^ k
  have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
  have hn_eq : n = 2 ^ k * m + l := (Nat.div_add_mod n (2 ^ k)).symm
  rcases eq_or_lt_of_le ((Nat.lt_iff_le_pred (by positivity)).mp hl_lt) with hl_top | hl_le
  · rw [hn_eq, hl_top]
    exact (monoProgLenFrom_anchor_two_pow_sub_one_le hk heven m).trans (by norm_cast; omega)
  · have hshift_anc : n + (l + 1) * d = 2 ^ k * (m + l) + (2 ^ k - 1) := by
      rw [hn_eq]; simp only [d]; zify [show 1 ≤ 2 ^ k by omega]; ring
    rcases lt_or_ge l 2 with hl_small | hl2
    · calc monoProgLenFrom TauCeti.thueMorse n d
          ≤ ((l + 1 : ℕ) : ℕ∞) + monoProgLenFrom TauCeti.thueMorse (n + (l + 1) * d) d :=
            monoProgLenFrom_shift_le _ _ _ _
        _ ≤ ((l + 1 : ℕ) : ℕ∞) + (2 ^ k + 2 : ℕ∞) := by
            gcongr; rw [hshift_anc]; exact monoProgLenFrom_anchor_two_pow_sub_one_le hk heven _
        _ ≤ (2 ^ k + 4 : ℕ∞) := by norm_cast; omega
    · by_contra! hgt
      have hall := forall_thueMorse_eq_of_lt (L := 2 ^ k + 4) (by exact_mod_cast hgt)
      set M := m + l; have hM2 : 2 ≤ M := le_add_of_le_right hl2
      have heven_mod : k % 2 = 0 := Nat.even_iff.mp heven
      have hb3 := hall (l - 2) (by omega); have hb2 := hall (l - 1) (by omega)
      have hf1 := hall (l + 2) (by omega); have hf2 := hall (l + 3) (by omega)
      rw [show n + (l - 2) * d = 2 ^ k * (M - 2) + 2 by
          rw [hn_eq]; simp only [M, d]
          zify [show 1 ≤ 2 ^ k by omega, hl2, show 2 ≤ m + l by omega]; ring,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two] at hb3
      rw [show n + (l - 1) * d = 2 ^ k * (M - 1) + 1 by
          rw [hn_eq]; simp only [M, d]
          zify [show 1 ≤ 2 ^ k by omega, show 1 ≤ l by omega, show 1 ≤ m + l by omega]; ring,
        thueMorse_two_pow_mul_add (by omega), thueMorse_one] at hb2
      rw [show n + (l + 2) * d = 2 ^ k * (M + 1) + (2 ^ k - 2) by
          rw [hn_eq]; simp only [M, d]; zify [show 1 ≤ 2 ^ k by omega, show 2 ≤ 2 ^ k by omega]
          ring,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_two hk, heven_mod] at hf1
      rw [show n + (l + 3) * d = 2 ^ k * (M + 2) + (2 ^ k - 3) by
          rw [hn_eq]; simp only [M, d]; zify [show 1 ≤ 2 ^ k by omega, show 3 ≤ 2 ^ k by omega]
          ring,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_three hk, heven_mod] at hf2
      rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hrM⟩
      · rw [show M - 2 = 2 * (r - 1) by omega, thueMorse_two_mul] at hb3
        rw [show M - 1 = 2 * (r - 1) + 1 by omega, thueMorse_two_mul_add_one] at hb2
        cases TauCeti.thueMorse (r - 1) <;> cases TauCeti.thueMorse n <;> simp_all
      · rw [hrM, show 2 * r + 1 + 1 = 2 * (r + 1) by ring, thueMorse_two_mul] at hf1
        rw [hrM, show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by ring, thueMorse_two_mul_add_one] at hf2
        cases TauCeti.thueMorse (r + 1) <;> cases TauCeti.thueMorse n <;> simp_all
private lemma thueMorse_two_pow_sub_one_ge_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    (2 ^ k + 4 : ℕ∞) ≤ monoProgLen TauCeti.thueMorse (2 ^ k - 1) := by
  rw [show (2 ^ k + 4 : ℕ∞) = ((2 ^ k + 4 : ℕ) : ℕ∞) by norm_cast, natCast_le_monoProgLen_iff]
  have hpow4 := four_le_two_pow hk; have heven_mod : k % 2 = 0 := Nat.even_iff.mp heven
  set d := 2 ^ k - 1; have h2pow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  have hn_pos : d ≤ 3 * 2 ^ (2 * k) := by
    have : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
    rw [h2pow2k]; simp only [d]; omega
  set n := 3 * 2 ^ (2 * k) - d; have hn_add : n + d = 3 * 2 ^ (2 * k) := Nat.sub_add_cancel hn_pos
  have hn0 : TauCeti.thueMorse n = false := by
    have hn_eq : n = 2 ^ k * (2 ^ k * 2 + (2 ^ k - 1)) + 1 := by
      have : (2 ^ k * (2 ^ k * 2 + (2 ^ k - 1)) + 1) + d = 3 * 2 ^ (2 * k) := by
        simp only [d]; rw [h2pow2k]; zify [show 1 ≤ 2 ^ k by omega]; ring
      omega
    rw [hn_eq, thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega),
      thueMorse_two, thueMorse_two_pow_sub_one, heven_mod, thueMorse_one]; rfl
  refine ⟨n, natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_⟩; rw [hn0]
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using hn0
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [show n + 1 * d = 2 ^ (2 * k) * 3 by omega, thueMorse_two_pow_mul, thueMorse_three]
  by_cases hi_mid : i ≤ 2 ^ k
  · set u := i - 2; have hu_lt : u < 2 ^ k := by omega
    rw [show n + i * d = 2 ^ k * (2 ^ k * 3 + u) + (2 ^ k - 1 - u) by
        rw [show i = u + 2 by omega, show n + (u + 2) * d = (n + d) + (u + 1) * d by ring, hn_add]
        simp only [d]; rw [h2pow2k]; zify [show 1 ≤ 2 ^ k by omega, show u ≤ 2 ^ k - 1 by omega]
        ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add hu_lt, thueMorse_three,
      thueMorse_two_pow_sub_one_sub hu_lt, heven_mod]
    cases TauCeti.thueMorse u <;> rfl
  · rcases eq_or_ne i (2 ^ k + 1) with rfl | hi_p1
    · rw [show n + (2 ^ k + 1) * d = 2 ^ k * (2 ^ (k + 2) - 1) by
          rw [show n + (2 ^ k + 1) * d = (n + d) + 2 ^ k * d by ring, hn_add]; simp only [d]
          rw [h2pow2k, pow_add]; zify [show 1 ≤ 2 ^ k by omega,
            show 1 ≤ 2 ^ k * 2 ^ 2 from Nat.one_le_iff_ne_zero.mpr (by positivity)]; ring,
        thueMorse_two_pow_mul, thueMorse_two_pow_sub_one]
      simp [show (k + 2) % 2 = 0 by omega]
    rcases eq_or_ne i (2 ^ k + 2) with rfl | hi_p2
    · rw [show n + (2 ^ k + 2) * d = 2 ^ (2 * k + 2) - 1 by
          rw [show n + (2 ^ k + 2) * d = (n + d) + (2 ^ k + 1) * d by ring, hn_add]; simp only [d]
          rw [pow_add, h2pow2k]; zify [show 1 ≤ 2 ^ k by omega,
            show 1 ≤ 2 ^ k * 2 ^ k * 2 ^ 2 from Nat.one_le_iff_ne_zero.mpr (by positivity)]; ring,
        thueMorse_two_pow_sub_one]; simp [show (2 * k + 2) % 2 = 0 by omega]
    · rw [show i = 2 ^ k + 3 by omega]
      have hlt_pow : 2 ^ k - 2 < 2 ^ (2 * k + 2) :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
      rw [show n + (2 ^ k + 3) * d = 2 ^ (2 * k + 2) + (2 ^ k - 2) by
          rw [show n + (2 ^ k + 3) * d = (n + d) + (2 ^ k + 2) * d by ring, hn_add]; simp only [d]
          rw [pow_add, h2pow2k]; zify [show 1 ≤ 2 ^ k by omega, show 2 ≤ 2 ^ k by omega]; ring,
        thueMorse_two_pow_add hlt_pow, thueMorse_two_pow_sub_two hk, heven_mod]; rfl
/-- **Parshina's theorem (part 2)**: for all $k \ge 1$, the maximal monochromatic arithmetic
progression length in the Thue–Morse sequence of difference $2^k - 1$ equals $2^k + 4$ when $k$
is even and $2^k$ when $k$ is odd. -/
theorem thueMorse_progLen_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    monoProgLen TauCeti.thueMorse (2 ^ k - 1) =
      if Even k then (2 ^ k + 4 : ℕ∞) else (2 ^ k : ℕ∞) := by
  split_ifs with heven
  · have hk2 : 2 ≤ k := by rcases eq_or_lt_of_le hk with rfl | _ <;> [simp at heven; omega]
    exact le_antisymm (monoProgLen_thueMorse_two_pow_sub_one_le_of_even hk2 heven)
      (thueMorse_two_pow_sub_one_ge_of_even hk2 heven)
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    exact le_antisymm (monoProgLen_thueMorse_two_pow_sub_one_le_of_odd hodd)
      (thueMorse_two_pow_sub_one_ge_of_odd hodd)
/-- Pattern-word formulation of `thueMorse_progLen_two_pow_sub_one` for `v = [true]`. -/
theorem patternProgLen_singleton_true_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    patternProgLen [true] (2 ^ k - 1) =
      if Even k then (2 ^ k + 4 : ℕ∞) else (2 ^ k : ℕ∞) := by
  simpa using thueMorse_progLen_two_pow_sub_one hk
private lemma exists_residue_flip_of_odd_le_sub_three {m d : ℕ} (hm : 2 ≤ m) (hodd : Odd d)
    (hd : d ≤ 2 ^ m - 3) :
    ∃ r, r + d < 2 ^ m ∧ TauCeti.thueMorse (r + d) ≠ TauCeti.thueMorse r := by
  have hpow4 := four_le_two_pow hm
  obtain ⟨hq_odd, hd1_eq⟩ := two_pow_padicValNat_mul_odd (show d + 1 ≠ 0 by omega)
  set b := padicValNat 2 (d + 1); set q := (d + 1).divMaxPow 2
  have hb1 : 1 ≤ b := by
    by_contra! hb0; rw [show b = 0 by omega, pow_zero, one_mul] at hd1_eq
    obtain ⟨u, rfl⟩ := hodd; obtain ⟨v, hv⟩ := hq_odd; omega
  rcases eq_or_lt_of_le hb1 with hb_one | hb2
  · obtain ⟨s, hqs⟩ := hq_odd
    have htd : TauCeti.thueMorse (1 + d) = TauCeti.thueMorse d := by
      have h1d : 1 + d = 2 * (2 * s + 1) := by
        have := hd1_eq; rw [← hb_one, pow_one] at this; omega
      rw [h1d, thueMorse_two_mul, thueMorse_two_mul_add_one, show d = 2 * (2 * s) + 1 by omega,
        thueMorse_two_mul_add_one, thueMorse_two_mul]
    cases hval : TauCeti.thueMorse d
    · exact ⟨1, by omega, by rw [htd, hval, thueMorse_one]; decide⟩
    · exact ⟨0, by omega, by rw [zero_add, hval, thueMorse_zero]; decide⟩
  · have h1_lt : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
    have ht1 : TauCeti.thueMorse (1 + d) = TauCeti.thueMorse q := by
      rw [add_comm, ← hd1_eq, thueMorse_two_pow_mul]
    have ht2_step : TauCeti.thueMorse (2 + d) = !TauCeti.thueMorse q := by
      rw [show 2 + d = (d + 1) + 1 by omega, ← hd1_eq, thueMorse_two_pow_mul_add h1_lt,
        thueMorse_one]; cases TauCeti.thueMorse q <;> rfl
    cases hq_val : TauCeti.thueMorse q
    · exact ⟨1, by omega, by rw [ht1, hq_val, thueMorse_one]; decide⟩
    · exact ⟨2, by omega, by rw [ht2_step, hq_val, thueMorse_two]; decide⟩
private lemma exists_step_mod_two_pow_eq {m d : ℕ} (hodd : Odd d) (n : ℕ) {r : ℕ}
    (hr : r < 2 ^ m) : ∃ j < 2 ^ m, (n + j * d) % 2 ^ m = r := by
  have hcop : Nat.Coprime (2 ^ m) d := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
    Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)).pow_left m
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun j ↦
    ⟨(n + j.1 * d) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hmod : (n + j₁.1 * d) % 2 ^ m = (n + j₂.1 * d) % 2 ^ m := congrArg Fin.val hfeq
    wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
    · exact (this hfeq.symm hmod.symm (le_of_not_ge hle)).symm
    have hcong : n + j₁.1 * d ≡ n + j₁.1 * d + (j₂.1 - j₁.1) * d [MOD 2 ^ m] := by
      rwa [show n + j₁.1 * d + (j₂.1 - j₁.1) * d = n + j₂.1 * d by zify [hle]; ring]
    have h0 : 0 ≡ (j₂.1 - j₁.1) * d [MOD 2 ^ m] := by
      simpa using Nat.ModEq.add_left_cancel' (n + j₁.1 * d) hcong
    have hdvd_j := hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0.symm)
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd_j (by omega)
    exact Fin.ext (by omega)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨j.1, j.2, congrArg Fin.val hj⟩
/-- **Parshina's theorem (part 1, pointwise form)**: for all $k \ge 1$ and $1 \le d \le 2^k - 2$,
every monochromatic arithmetic progression in the Thue–Morse sequence of difference $d$ has length
at most $2^k$. -/
theorem thueMorse_progLen_le_two_pow {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ k - 2) :
    monoProgLen TauCeti.thueMorse d ≤ (2 ^ k : ℕ∞) := by
  induction k, hk using Nat.le_induction generalizing d with
  | base => omega
  | succ k hk ih =>
    rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hodd
    · rw [show d' + d' = 2 * d' by ring, monoProgLen_thueMorse_two_mul]
      have hd'_le : d' ≤ 2 ^ k - 1 := by rw [pow_succ'] at hd2; omega
      rcases eq_or_lt_of_le hd'_le with rfl | hd'_lt
      · rw [thueMorse_progLen_two_pow_sub_one hk]; split_ifs with heven
        · have hk2 : 2 ≤ k := by rcases eq_or_lt_of_le hk with rfl | _ <;> [simp at heven; omega]
          have := four_le_two_pow hk2; rw [pow_succ']; norm_cast; omega
        · rw [pow_succ']; norm_cast; omega
      · exact (ih (by omega) (by omega)).trans (by rw [pow_succ']; norm_cast; omega)
    · have hm : 2 ≤ k + 1 := by omega
      have hpow4 := four_le_two_pow hm
      have hd_sub3 : d ≤ 2 ^ (k + 1) - 3 := by
        have heven_top : Even (2 ^ (k + 1) - 2) := by
          rw [pow_succ', show 2 * 2 ^ k - 2 = 2 * (2 ^ k - 1) by
            have := @Nat.one_le_two_pow k; omega]; exact even_two_mul _
        rcases eq_or_lt_of_le hd2 with rfl | _ <;>
          [exact absurd heven_top (Nat.not_even_iff_odd.mpr hodd); omega]
      obtain ⟨r, hrd_lt, hflip⟩ := exists_residue_flip_of_odd_le_sub_three hm hodd hd_sub3
      rw [monoProgLen_le_iff]; intro n
      obtain ⟨j, hj_lt, hj_mod⟩ := exists_step_mod_two_pow_eq hodd n (show r < 2 ^ (k + 1) by omega)
      set Q := (n + j * d) / 2 ^ (k + 1)
      have hstep_j : n + j * d = 2 ^ (k + 1) * Q + r := by
        have hdiv := Nat.div_add_mod (n + j * d) (2 ^ (k + 1)); rw [hj_mod] at hdiv; exact hdiv.symm
      have hne_step : TauCeti.thueMorse (n + (j + 1) * d) ≠ TauCeti.thueMorse (n + j * d) := by
        rw [show n + (j + 1) * d = 2 ^ (k + 1) * Q + (r + d) by
            calc n + (j + 1) * d = (n + j * d) + d := by ring
              _ = 2 ^ (k + 1) * Q + (r + d) := by rw [hstep_j]; ring,
          hstep_j, thueMorse_two_pow_mul_add hrd_lt, thueMorse_two_pow_mul_add (by omega)]
        intro heq; apply hflip
        cases TauCeti.thueMorse Q <;> cases TauCeti.thueMorse (r + d) <;>
          cases TauCeti.thueMorse r <;> simp_all
      rw [show (2 ^ (k + 1) : ℕ∞) = ((2 ^ (k + 1) : ℕ) : ℕ∞) by norm_cast,
        monoProgLenFrom_le_natCast_iff]
      rcases eq_or_ne j 0 with rfl | hj0
      · exact ⟨1, le_rfl, Nat.one_le_two_pow, by simpa using hne_step⟩
      · by_cases hsame : TauCeti.thueMorse (n + j * d) = TauCeti.thueMorse n
        · exact ⟨j + 1, by omega, by omega, by rwa [← hsame]⟩
        · exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, hsame⟩
/-- **Parshina's theorem (part 1, `Finset.sup` form)**: for all $k \ge 1$,
$\max_{1 \le d \le 2^k - 2} A_{\mathbf{t}}(d) \le 2^k$. -/
theorem sup_thueMorse_progLen_Icc_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 (2 ^ k - 2)).sup (monoProgLen TauCeti.thueMorse) ≤ (2 ^ k : ℕ∞) :=
  Finset.sup_le fun _ hd ↦
    thueMorse_progLen_le_two_pow hk (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
/-- Pointwise Parshina bound for `patternProgLen [true]`. -/
theorem patternProgLen_singleton_true_le_two_pow {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2 ^ k - 2) : patternProgLen [true] d ≤ (2 ^ k : ℕ∞) := by
  simpa using thueMorse_progLen_le_two_pow hk hd1 hd2
/-- `Finset.sup` Parshina bound for `patternProgLen [true]`. -/
theorem sup_patternProgLen_singleton_true_Icc_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 (2 ^ k - 2)).sup (patternProgLen [true]) ≤ (2 ^ k : ℕ∞) :=
  Finset.sup_le fun _ hd ↦
    patternProgLen_singleton_true_le_two_pow hk (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2

/-! ### 4. Aedo–Grimm–Nagai–Staynova Theorem -/

private lemma monoProgLenFrom_anchor_two_pow_add_one_le {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    monoProgLenFrom TauCeti.thueMorse (2 ^ k * M) (2 ^ k + 1) ≤ (2 ^ k + 1 : ℕ∞) := by
  by_contra! hgt
  have hall := forall_thueMorse_eq_of_lt (L := 2 ^ k + 1) (by exact_mod_cast hgt)
  have hpow4 := four_le_two_pow hk; set d := 2 ^ k + 1
  have hM0 : TauCeti.thueMorse (2 ^ k * M) = TauCeti.thueMorse M := thueMorse_two_pow_mul k M
  have hlow : ∀ i < 2 ^ k, bne (TauCeti.thueMorse (M + i)) (TauCeti.thueMorse i) =
      TauCeti.thueMorse M := fun i hi ↦ by
    have h := hall i (by omega)
    rwa [show 2 ^ k * M + i * d = 2 ^ k * (M + i) + i by simp only [d]; ring,
      thueMorse_two_pow_mul_add hi, hM0] at h
  have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by cases k <;> [omega; simp [pow_succ']]
  obtain ⟨q, rfl⟩ := dvd_pred_of_forall_bne_thueMorse_eq (by omega) hlow
  rcases Nat.even_or_odd q with ⟨J, rfl⟩ | ⟨r, rfl⟩
  · have hM_eq : 2 ^ (k - 1) * (J + J) = 2 ^ k * J := by linear_combination J * h2k_split.symm
    have hstep0 := hall (2 ^ k) (by omega); have hstep1 := hall (2 ^ k + 1) (by omega)
    rw [hM_eq, show 2 ^ k * (2 ^ k * J) + 2 ^ k * d = 2 ^ k * (2 ^ k * (J + 1) + 1) by
        simp only [d]; ring,
      thueMorse_two_pow_mul, thueMorse_two_pow_mul_add (by omega), thueMorse_one,
      thueMorse_two_pow_mul, thueMorse_two_pow_mul] at hstep0
    rw [hM_eq, show 2 ^ k * (2 ^ k * J) + (2 ^ k + 1) * d = 2 ^ k * (2 ^ k * (J + 1) + 2) + 1 by
        simp only [d]; ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega), thueMorse_two,
      thueMorse_one, thueMorse_two_pow_mul, thueMorse_two_pow_mul] at hstep1
    cases TauCeti.thueMorse (J + 1) <;> cases TauCeti.thueMorse J <;> simp_all
  · have hhalf := hlow (2 ^ (k - 1)) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    rw [show 2 ^ (k - 1) * (2 * r + 1) + 2 ^ (k - 1) = 2 ^ (k - 1) * (2 * (r + 1)) by ring,
      thueMorse_two_pow_mul, thueMorse_two_pow, thueMorse_two_pow_mul, thueMorse_two_mul] at hhalf
    have h1_lt : 1 < 2 ^ (k - 1) := Nat.one_lt_two_pow (by omega)
    have hstep0 := hall (2 ^ k) (by omega)
    rw [show 2 ^ k * (2 ^ (k - 1) * (2 * r + 1)) + 2 ^ k * d =
        2 ^ k * (2 ^ (k - 1) * (2 * (r + 1) + 1) + 1) by
          simp only [d]; linear_combination (2 ^ k : ℕ) * h2k_split,
      thueMorse_two_pow_mul, thueMorse_two_pow_mul_add h1_lt, thueMorse_one,
      thueMorse_two_pow_mul, thueMorse_two_pow_mul, thueMorse_two_mul_add_one] at hstep0
    cases TauCeti.thueMorse (r + 1) <;> cases TauCeti.thueMorse (2 * r + 1) <;> simp_all
private lemma back_step_two_pow_add_one {k n t M j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hj_t : j ≤ t) (hj_M : j + 1 ≤ M) (hpow : j + 1 ≤ 2 ^ k)
    (hanc : n + t * (2 ^ k + 1) = 2 ^ k * M) :
    n + (t - j) * (2 ^ k + 1) = 2 ^ k * (M - (j + 1)) + (2 ^ k - j) := by
  set d := 2 ^ k + 1
  have hlhs : (n + (t - j) * d) + j * d = 2 ^ k * M := by
    rw [← hanc]; (conv_rhs => rw [show t = (t - j) + j by omega]); ring
  have hrhs : (2 ^ k * (M - (j + 1)) + (2 ^ k - j)) + j * d = 2 ^ k * M := by
    have hk_eq : (2 ^ k - j) + j * d = 2 ^ k * (j + 1) := by
      simp only [d]; interval_cases j <;> omega
    (conv_rhs => rw [show M = (M - (j + 1)) + (j + 1) by omega]); linear_combination hk_eq
  omega
private lemma monoProgLen_thueMorse_two_pow_add_one_le {k : ℕ} (hk : 2 ≤ k) :
    monoProgLen TauCeti.thueMorse (2 ^ k + 1) ≤ (2 ^ k + 2 : ℕ∞) := by
  rw [monoProgLen_le_iff]; intro n; have hpow4 := four_le_two_pow hk
  set d := 2 ^ k + 1; set l := n % 2 ^ k; set m := n / 2 ^ k
  have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
  have hn_eq : n = 2 ^ k * m + l := (Nat.div_add_mod n (2 ^ k)).symm
  rcases eq_or_ne l 0 with hl0 | hl0
  · rw [hn_eq, hl0, add_zero]
    exact (monoProgLenFrom_anchor_two_pow_add_one_le hk m).trans (by norm_cast; omega)
  rcases eq_or_lt_of_le ((Nat.lt_iff_le_pred (by positivity)).mp hl_lt) with hl_top | hl_le
  · have hshift1 : n + 1 * d = 2 ^ k * (m + 2) := by
      rw [hn_eq, hl_top]; simp only [d]; zify [show 1 ≤ 2 ^ k by omega]; ring
    calc monoProgLenFrom TauCeti.thueMorse n d
        ≤ ((1 : ℕ) : ℕ∞) + monoProgLenFrom TauCeti.thueMorse (n + 1 * d) d :=
          monoProgLenFrom_shift_le _ _ _ _
      _ ≤ ((1 : ℕ) : ℕ∞) + (2 ^ k + 1 : ℕ∞) := by
          gcongr; rw [hshift1]; exact monoProgLenFrom_anchor_two_pow_add_one_le hk _
      _ = (2 ^ k + 2 : ℕ∞) := by ring
  · by_contra! hgt
    have hall := forall_thueMorse_eq_of_lt (L := 2 ^ k + 2) (by exact_mod_cast hgt)
    set t := 2 ^ k - l; set M := m + t + 1; have ht2 : 2 ≤ t := by omega
    have hM3 : 3 ≤ M := Nat.succ_le_succ (le_add_of_le_right ht2)
    have hanc : n + t * d = 2 ^ k * M := by
      rw [hn_eq]; simp only [M, t, d]; zify [show l ≤ 2 ^ k by omega]; ring
    have hf0 := hall t (by omega); have hb1 := hall (t - 1) (by omega)
    have hb2 := hall (t - 2) (by omega); rw [hanc, thueMorse_two_pow_mul] at hf0
    rw [back_step_two_pow_add_one le_rfl (by decide) (by omega) (by omega) (by omega) hanc,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_one, ← hf0] at hb1
    rw [back_step_two_pow_add_one (by decide) (by decide) ht2 hM3 (by omega) hanc,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_two hk, ← hf0] at hb2
    have h_fwd_eq : ∀ i < 2 ^ k, t + i < 2 ^ k + 3 →
        bne (TauCeti.thueMorse (M + i)) (TauCeti.thueMorse i) = TauCeti.thueMorse M :=
      fun i hi hti ↦ by
        have hfi := hall (t + i) hti
        rwa [show n + (t + i) * d = 2 ^ k * (M + i) + i by
            rw [show n + (t + i) * d = (n + t * d) + i * d by ring, hanc]; simp only [d]; ring,
          thueMorse_two_pow_mul_add hi, ← hf0] at hfi
    have hM_even : 2 ∣ M := by
      by_contra hndvd
      obtain ⟨i, _, hi_le, hne⟩ := exists_thueMorse_bne_shift_ne_of_not_dvd (b := 1)
        (by simpa using hndvd)
      exact hne (h_fwd_eq i (by omega) (by omega))
    have hM_not4 : ¬ 4 ∣ M := by
      rintro ⟨q, hMq⟩
      rw [show M - 3 = 2 * (2 * (q - 1)) + 1 by omega, thueMorse_two_mul_add_one,
        thueMorse_two_mul] at hb2
      rw [show M - 2 = 2 * (2 * (q - 1) + 1) by omega, thueMorse_two_mul,
        thueMorse_two_mul_add_one] at hb1
      cases TauCeti.thueMorse (q - 1) <;> cases decide (k % 2 = 1) <;>
        cases TauCeti.thueMorse M <;> simp_all
    obtain ⟨r, hrM⟩ := hM_even
    obtain ⟨s, rfl⟩ : Odd r := by
      rcases Nat.even_or_odd r with ⟨q, rfl⟩ | hodd <;> [exact absurd ⟨q, by omega⟩ hM_not4;
        exact hodd]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · rw [show TauCeti.thueMorse M = !TauCeti.thueMorse s by
          rw [hrM, thueMorse_two_mul, thueMorse_two_mul_add_one],
        show TauCeti.thueMorse (M - 2) = TauCeti.thueMorse s by
          rw [show M - 2 = 2 * (2 * s) by omega, thueMorse_two_mul, thueMorse_two_mul],
        Nat.even_iff.mp heven_k] at hb1; cases TauCeti.thueMorse s <;> simp_all
    · have hk3 : 3 ≤ k := by
        rcases eq_or_lt_of_le hk with rfl | _ <;> [exact absurd hodd_k (by decide); omega]
      have hpow8 : 8 ≤ 2 ^ k :=
        (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right Nat.zero_lt_two hk3)
      rcases lt_or_ge l 2 with hl1 | hl2
      · have ht_ge : 7 ≤ t := by omega
        have hM8 : 8 ≤ M := Nat.succ_le_succ (le_add_of_le_right ht_ge)
        have hb3 := hall (t - 3) (by omega)
        rw [back_step_two_pow_add_one (by decide) le_rfl (by omega) (by omega) (by omega) hanc,
          thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_three hk, ← hf0] at hb3
        rw [show M - 3 = 2 * (2 * (s - 1) + 1) + 1 by omega, thueMorse_two_mul_add_one,
          thueMorse_two_mul_add_one] at hb2
        rw [show M - 4 = 2 * (2 * (s - 1) + 1) by omega, thueMorse_two_mul,
          thueMorse_two_mul_add_one] at hb3
        cases TauCeti.thueMorse (s - 1) <;> cases decide (k % 2 = 1) <;>
          cases TauCeti.thueMorse M <;> simp_all
      · obtain ⟨i, _, hi_le, hne⟩ := exists_thueMorse_bne_shift_ne_of_not_dvd (b := 2)
          (by simpa using hM_not4)
        exact hne (h_fwd_eq i (by omega) (by omega))
private lemma thueMorse_two_pow_add_one_ge {k : ℕ} (hk : 2 ≤ k) :
    (2 ^ k + 2 : ℕ∞) ≤ monoProgLen TauCeti.thueMorse (2 ^ k + 1) := by
  rw [show (2 ^ k + 2 : ℕ∞) = ((2 ^ k + 2 : ℕ) : ℕ∞) by norm_cast, natCast_le_monoProgLen_iff]
  have hpow4 := four_le_two_pow hk; set d := 2 ^ k + 1
  have h2pow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  have hn_pos : d ≤ 3 * 2 ^ (2 * k) := by
    have : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
    rw [h2pow2k]; simp only [d]; omega
  set n := 3 * 2 ^ (2 * k) - d; have hn_add : n + d = 3 * 2 ^ (2 * k) := Nat.sub_add_cancel hn_pos
  have hn0 : TauCeti.thueMorse n = false := by
    have hlt_sub : 2 ^ (k - 1) - 1 < 2 ^ k :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    have hn_eq : n = 2 ^ k * (2 * (2 ^ k + (2 ^ (k - 1) - 1))) + (2 ^ k - 1) := by
      have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by cases k <;> [omega; simp [pow_succ']]
      have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have hpart : 2 * (2 ^ k + (2 ^ (k - 1) - 1)) + 2 = 3 * 2 ^ k := by omega
      have hd_sum : (2 ^ k - 1) + d = 2 ^ k * 2 := by simp only [d]; omega
      have hsum : (2 ^ k * (2 * (2 ^ k + (2 ^ (k - 1) - 1))) + (2 ^ k - 1)) + d =
          3 * 2 ^ (2 * k) := by
        rw [h2pow2k, show (2 ^ k * (2 * (2 ^ k + (2 ^ (k - 1) - 1))) + (2 ^ k - 1)) + d =
          2 ^ k * (2 * (2 ^ k + (2 ^ (k - 1) - 1)) + 2) by linear_combination hd_sum, hpart]; ring
      omega
    have hpar : decide ((k - 1) % 2 = 1) = !decide (k % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one (k - 1) with hm | hm <;>
        [simp [hm, show k % 2 = 1 by omega]; simp [hm, show k % 2 = 0 by omega]]
    rw [hn_eq, thueMorse_two_pow_mul_add (by omega), thueMorse_two_mul,
      thueMorse_two_pow_add hlt_sub, thueMorse_two_pow_sub_one, thueMorse_two_pow_sub_one, hpar]
    cases decide (k % 2 = 1) <;> rfl
  refine ⟨n, natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_⟩; rw [hn0]
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using hn0
  by_cases hi_mid : i ≤ 2 ^ k
  · set j := i - 1; have hj_lt : j < 2 ^ k := by omega
    rw [show n + i * d = 2 ^ k * (2 ^ k * 3 + j) + j by
        rw [show i = j + 1 by omega, show n + (j + 1) * d = (n + d) + j * d by ring, hn_add]
        simp only [d]; rw [h2pow2k]; ring,
      thueMorse_two_pow_mul_add hj_lt, thueMorse_two_pow_mul_add hj_lt, thueMorse_three]
    cases TauCeti.thueMorse j <;> rfl
  · rw [show i = 2 ^ k + 1 by omega]
    have hlt_pow : 2 ^ k < 2 ^ (2 * k + 2) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    rw [show n + (2 ^ k + 1) * d = 2 ^ (2 * k + 2) + 2 ^ k by
        rw [show n + (2 ^ k + 1) * d = (n + d) + 2 ^ k * d by ring, hn_add]
        simp only [d]; rw [pow_add, h2pow2k]; ring,
      thueMorse_two_pow_add hlt_pow, thueMorse_two_pow]; rfl
/-- **Aedo–Grimm–Nagai–Staynova theorem**: for all $k \ge 2$, the maximal monochromatic arithmetic
progression length in the Thue–Morse sequence of difference $2^k + 1$ equals $2^k + 2$. -/
theorem thueMorse_progLen_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    monoProgLen TauCeti.thueMorse (2 ^ k + 1) = (2 ^ k + 2 : ℕ∞) :=
  le_antisymm (monoProgLen_thueMorse_two_pow_add_one_le hk) (thueMorse_two_pow_add_one_ge hk)
/-- Pattern-word formulation of `thueMorse_progLen_two_pow_add_one` for `v = [true]`. -/
theorem patternProgLen_singleton_true_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    patternProgLen [true] (2 ^ k + 1) = (2 ^ k + 2 : ℕ∞) := by
  simpa using thueMorse_progLen_two_pow_add_one hk
/-- Benchmark specialization $A_1(9) = 10$ ($k = 3$, $2^3 + 1 = 9$). -/
theorem patternProgLen_singleton_true_nine : patternProgLen [true] 9 = 10 := by
  have h := patternProgLen_singleton_true_two_pow_add_one (k := 3) (by decide)
  norm_num at h ⊢; exact h

/-! ### 5. Specialization of the General $2$-adic Bound to $v = 1$ -/

private lemma padicValNat_two_eq_of_odd {a q : ℕ} (hq : Odd q) :
    padicValNat 2 (2 ^ a * q) = a := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hn0 : 2 ^ a * q ≠ 0 := mul_ne_zero (by positivity) hq0
  have hndvd : ¬ 2 ∣ q := fun hdvd ↦ Nat.not_even_iff_odd.mpr hq (even_iff_two_dvd.mpr hdvd)
  rw [Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_pow_mul_eq hn0 rfl hndvd]
private lemma padicValNat_two_lt_of_lt_two_pow {k d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 2 ^ k) :
    padicValNat 2 d < k ∧ 1 ≤ d.divMaxPow 2 := by
  obtain ⟨_, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega); set a := padicValNat 2 d
  have hq_pos : 1 ≤ d.divMaxPow 2 := by
    by_contra! h0; rw [show d.divMaxPow 2 = 0 by omega, mul_zero] at hd_eq; omega
  refine ⟨?_, hq_pos⟩; by_contra! hge
  have h1 : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right Nat.zero_lt_two hge
  have h2 : 2 ^ a ≤ d := by rw [← hd_eq]; exact Nat.le_mul_of_pos_right _ hq_pos
  omega
/-- For every odd $k \ge 1$, the unweighted dyadic bound $\max_{1 \le d < 2^k} A_1(d) \le 2^k$
holds for `v = [true]`. -/
theorem sup_patternProgLen_singleton_true_Ico_le_two_pow_of_odd {k : ℕ} (hk : 1 ≤ k)
    (hodd : Odd k) : (Finset.Ico 1 (2 ^ k)).sup (patternProgLen [true]) ≤ (2 ^ k : ℕ∞) := by
  refine Finset.sup_le fun d hd ↦ ?_; rw [Finset.mem_Ico] at hd
  rcases eq_or_lt_of_le (Nat.lt_iff_le_pred Nat.one_le_two_pow |>.mp hd.2) with rfl | hd_lt
  · simp [patternProgLen_singleton_true_two_pow_sub_one hk, Nat.not_even_iff_odd.mpr hodd]
  · exact patternProgLen_singleton_true_le_two_pow hk hd.1 (by omega)
/-- Exact characterization of when the $\nu_2(d)$-weighted general bound
$A_1(d) \le 2^{k + |[1]| - \nu_2(d) - 1} = 2^{k - \nu_2(d)}$ holds for $1 \le d < 2^k$. -/
theorem patternProgLen_singleton_true_le_general_bound_iff {k d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d < 2 ^ k) :
    patternProgLen [true] d ≤ (2 ^ (k + [true].length - padicValNat 2 d - 1) : ℕ∞) ↔
      ¬ (Even (k - padicValNat 2 d) ∧
        d = 2 ^ padicValNat 2 d * (2 ^ (k - padicValNat 2 d) - 1)) := by
  obtain ⟨_, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega)
  obtain ⟨ha_lt, hq_pos⟩ := padicValNat_two_lt_of_lt_two_pow hd1 hd2
  set a := padicValNat 2 d; set q := d.divMaxPow 2; have hm_pos : 1 ≤ k - a := by omega
  rw [show k + [true].length - a - 1 = k - a by simp only [List.length_singleton]; omega]
  have hq_lt : q < 2 ^ (k - a) := by
    rw [← hd_eq, show 2 ^ k = 2 ^ a * 2 ^ (k - a) by rw [← pow_add]; congr 1; omega] at hd2
    exact (Nat.mul_lt_mul_left (by positivity)).mp hd2
  rw [show patternProgLen [true] d = monoProgLen TauCeti.thueMorse q by
    rw [← hd_eq, patternProgLen_singleton_true_two_pow_mul, patternProgLen_singleton_true]]
  rcases eq_or_lt_of_le (Nat.lt_iff_le_pred Nat.one_le_two_pow |>.mp hq_lt) with hq_top | hq_small
  · have hd_form : d = 2 ^ a * (2 ^ (k - a) - 1) := by rw [← hd_eq, hq_top]
    rw [hq_top, thueMorse_progLen_two_pow_sub_one hm_pos]; split_ifs with heven
    · simp only [heven, hd_form, and_self, not_true_eq_false, iff_false]; norm_cast; omega
    · simp [heven]
  · have hnd : d ≠ 2 ^ a * (2 ^ (k - a) - 1) := fun heq ↦ by
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) (hd_eq.trans heq); omega
    simp only [hnd, and_false, not_false_eq_true, iff_true]
    exact thueMorse_progLen_le_two_pow hm_pos hq_pos (by omega)
/-- For odd `k - padicValNat 2 d`, $A_1(d) \le 2^{k - \nu_2(d)}$ holds for $1 \le d < 2^k$. -/
theorem patternProgLen_singleton_true_le_general_bound_of_odd {k d : ℕ}
    (hodd : Odd (k - padicValNat 2 d)) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ k) :
    patternProgLen [true] d ≤ (2 ^ (k - padicValNat 2 d) : ℕ∞) := by
  have hiff := (patternProgLen_singleton_true_le_general_bound_iff hd1 hd2).mpr
    fun ⟨heven, _⟩ ↦ Nat.not_even_iff_odd.mpr hodd heven
  have hp : 0 < k - padicValNat 2 d := by obtain ⟨r, hr⟩ := hodd; omega
  rwa [show k + [true].length - padicValNat 2 d - 1 = k - padicValNat 2 d by
    simp only [List.length_singleton]; omega] at hiff
/-- For odd $k$ and odd $d < 2^k$, $A_1(d) \le 2^{k - \nu_2(d)}$ holds. -/
theorem patternProgLen_singleton_true_le_general_bound_of_odd_of_odd {k d : ℕ}
    (hk : Odd k) (hd : Odd d) (hd2 : d < 2 ^ k) :
    patternProgLen [true] d ≤ (2 ^ (k - padicValNat 2 d) : ℕ∞) := by
  have hv0 : padicValNat 2 d = 0 := by simpa using padicValNat_two_eq_of_odd (a := 0) hd
  exact patternProgLen_singleton_true_le_general_bound_of_odd (by simpa [hv0] using hk)
    (by obtain ⟨r, rfl⟩ := hd; omega) hd2
/-- For every even $k \ge 2$, the $\nu_2(d)$-weighted bound
$A_1(d) \le 2^{k + |[1]| - \nu_2(d) - 1}$ fails at $d = 2^k - 1$. -/
theorem not_patternProgLen_singleton_true_le_general_bound_of_even {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) : ¬ patternProgLen [true] (2 ^ k - 1) ≤
      (2 ^ (k + [true].length - padicValNat 2 (2 ^ k - 1) - 1) : ℕ∞) := by
  have hpow4 := four_le_two_pow hk
  have hd_odd : Odd (2 ^ k - 1) := ⟨2 ^ (k - 1) - 1, by
    have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by cases k <;> [omega; simp [pow_succ']]
    have := @Nat.one_le_two_pow (k - 1); omega⟩
  have hv0 : padicValNat 2 (2 ^ k - 1) = 0 := by
    simpa using padicValNat_two_eq_of_odd (a := 0) hd_odd
  rw [patternProgLen_singleton_true_le_general_bound_iff (by omega) (by omega)]; simp [hv0, heven]
/-- For every $k \ge 2$, the $\nu_2(d)$-weighted bound $A_1(d) \le 2^{k + |[1]| - \nu_2(d) - 1}$
fails at $d = 3 \cdot 2^{k - 2} < 2^k$. -/
theorem not_patternProgLen_singleton_true_le_general_bound_three_mul_two_pow {k : ℕ} (hk : 2 ≤ k) :
    ¬ patternProgLen [true] (3 * 2 ^ (k - 2)) ≤
      (2 ^ (k + [true].length - padicValNat 2 (3 * 2 ^ (k - 2)) - 1) : ℕ∞) := by
  have hpos_pow : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hd_lt : 3 * 2 ^ (k - 2) < 2 ^ k := by
    have : 2 ^ k = 4 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
    omega
  have hv : padicValNat 2 (3 * 2 ^ (k - 2)) = k - 2 := by
    rw [mul_comm]; exact padicValNat_two_eq_of_odd (a := k - 2) (by decide)
  rw [patternProgLen_singleton_true_le_general_bound_iff (by omega) hd_lt]
  simp only [hv, show k - (k - 2) = 2 by omega, Nat.even_iff, show 2 % 2 = 0 from rfl, true_and,
    not_not]; ring
/-- Explicit counterexample at $k = 3$ (odd) and $d = 6 < 2^3$:
$A_1(6) = 8 > 4 = 2^{3 - \nu_2(6)}$. -/
theorem not_patternProgLen_singleton_true_le_general_bound_three_six :
    ¬ patternProgLen [true] 6 ≤ (2 ^ (3 + [true].length - padicValNat 2 6 - 1) : ℕ∞) := by
  simpa using not_patternProgLen_singleton_true_le_general_bound_three_mul_two_pow (k := 3)
    (by decide)
/-- Sharp odd-part a priori bound $A_{\mathbf{t}}(d) \le 2^{\ell(d) - \nu_2(d)}$ for every $d \ge 1$
whose odd part $d / 2^{\nu_2(d)}$ is not of the form $2^m - 1$ with $m \ge 2$ even. -/
theorem thueMorse_progLen_le_two_pow_binLength_sub_padicValNat {d : ℕ} (hd : 1 ≤ d)
    (hodd_part : ∀ m ≥ 2, Even m → d / 2 ^ padicValNat 2 d ≠ 2 ^ m - 1) :
    monoProgLen TauCeti.thueMorse d ≤ (2 ^ (binLength d - padicValNat 2 d) : ℕ∞) := by
  have hd_lt : d < 2 ^ binLength d := lt_two_pow_binLength d
  obtain ⟨ha_lt, _⟩ := padicValNat_two_lt_of_lt_two_pow hd hd_lt
  set a := padicValNat 2 d; set m := binLength d - a
  rw [← patternProgLen_singleton_true]
  have hiff := patternProgLen_singleton_true_le_general_bound_iff hd hd_lt
  rw [show binLength d + [true].length - a - 1 = m by simp only [List.length_singleton, m]; omega]
    at hiff
  refine hiff.mpr fun ⟨heven, hd_eq⟩ ↦ ?_
  have hm2 : 2 ≤ m := by
    by_contra! hm1; have hm_eq : m = 1 := by omega
    exact absurd (hm_eq ▸ heven : Even 1) (by decide)
  exact hodd_part m hm2 heven (by rw [hd_eq, Nat.mul_div_cancel_left _ (by positivity)])

end Papers.arxiv_2204_05287
