module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.Errata
public import Papers.arxiv_2210_02280.IndefiniteComponentsS10

/-!
# Errata Counterexamples for Sections 5–10 (`arXiv:2210.02280v2`)

This module continues `Papers/arxiv_2210_02280/Errata.lean` and proves explicit counterexamples to
the literal printed statements of Items 4–8 in `README.md#formalization-notes`:

- **Item 4**: Missing $a \ge 0$ hypotheses in Lemma 5.1(2),
  Lemma 5.2(1)–(2), and Proposition 5.1.
- **Item 5**: Missing $p \ge 0$ hypotheses in Lemma 6.1 and
  Lemma 6.2.
- **Item 6**: Argument $(\tau, 0)$ vs. $(\tau, z)$ in the leading terms of Proposition 7.1(1)–(2).
- **Item 7**: Typographical $p$ vs. $p'$ on $g_0$ inside the $p'$-sum of Propositions 9.3(1)(i)
  and 10.1(1)(i).
- **Item 8**: Inclusive summation range $-p \le r \le p$ vs. strict $-p < r < p$ in
  Propositions 9.4(1)(iii) and 9.4(2)(iii).
-/

@[expose] public section

open Complex Real

namespace Papers.arxiv_2210_02280

private lemma im_I_pos : 0 < (I : ℂ).im := by simp

/-! ### Item 4: Missing $a \ge 0$ in Lemma 5.1(2), Lemma 5.2, and Proposition 5.1 -/

private lemma zwegersQ_zero_one_I_neg_I :
    zwegersQ 0 1 I (-I) = -((Real.exp (-2 * π) : ℝ) : ℂ) := by
  have hsupp : ∀ n : ℤ, n ≠ -1 → zwegersQTerm 0 1 I (-I) n = 0 := by
    intro n hn
    rw [zwegersQTerm_def]
    have him : (-I : ℂ).im / (I : ℂ).im = -1 := by simp
    rw [him, show (0 : ℝ) / (2 * 1) = 0 by norm_num, add_zero, sub_neg_eq_add]
    have hsgn : Real.sign ((n : ℝ) + 1 / 2) = Real.sign ((n : ℝ) + 1) := by
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have hle : n ≤ -2 := by omega
        have hleR : (n : ℝ) ≤ -2 := by exact_mod_cast hle
        rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]
      · have hge : 0 ≤ n := by omega
        have hgeR : (0 : ℝ) ≤ n := by exact_mod_cast hge
        rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]
    rw [hsgn, sub_self, Complex.ofReal_zero, zero_mul]
  rw [zwegersQ_def, tsum_eq_single (-1 : ℤ) hsupp, zwegersQTerm_def]
  have him : (-I : ℂ).im / (I : ℂ).im = -1 := by simp
  rw [him, show ((-1 : ℤ) : ℝ) + 1 / 2 = -1 / 2 by norm_num,
    show ((-1 : ℤ) : ℝ) + 0 / (2 * 1) - -1 = 0 by norm_num,
    Real.sign_of_neg (by norm_num : (-1 / 2 : ℝ) < 0), Real.sign_zero, sub_zero]
  have hexp :
      cexp (-2 * π * I * I * ((1 : ℝ) : ℂ) *
          (((-1 : ℤ) : ℂ) + ((0 : ℝ) : ℂ) / (2 * ((1 : ℝ) : ℂ))) ^ 2 +
        4 * π * I * ((1 : ℝ) : ℂ) *
          (((-1 : ℤ) : ℂ) + ((0 : ℝ) : ℂ) / (2 * ((1 : ℝ) : ℂ))) * (-I)) =
      ((Real.exp (-2 * π) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    calc
      -2 * π * I * I * 1 * (-1 + 0 / (2 * 1)) ^ 2 + 4 * π * I * 1 * (-1 + 0 / (2 * 1)) * -I
        = (I * I) * (2 * π) := by ring
      _ = -2 * π := by rw [I_mul_I]; ring
  rw [hexp]
  push_cast
  ring

private lemma zwegersQ_zero_one_I_neg_I_ne_zero :
    zwegersQ 0 1 I (-I) ≠ 0 := by
  rw [zwegersQ_zero_one_I_neg_I, neg_ne_zero, Complex.ofReal_ne_zero]
  exact (Real.exp_pos _).ne'

/-- **Counterexample for Lemma 5.1(2)** (`\label{m1:lemma:2022-921b}`, `main.tex` lines 1933–1947):
at $m = 1, j = 0, a = -1, b = 0, \tau = i$ (satisfying $2a = -2 \in \mathbb{Z}$ and
$4mb = 0 \in \mathbb{Z}$, violating $a \ge 0$), the printed $0 \le k \le 2a$ sums are empty ($= 0$),
whereas $2 Q_{0,1}(i, -i) = -2 e^{-2\pi} \neq 0$. -/
theorem errata_lemma_5_1_part2_counterexample :
    let m : ℝ := 1
    let j : ℝ := 0
    let a : ℝ := -1
    let b : ℝ := 0
    let τ : ℂ := I
    zwegersQ j m τ (a * τ + b) +
        cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          zwegersQ (-j) m τ (a * τ + b) ≠
      cexp (2 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          (∑ k ∈ Finset.Icc (0 : ℤ) (-2 : ℤ),
            cexp (4 * π * I * m * b * k) *
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) +
        cexp (2 * π * I * j * b) *
          (∑ k ∈ Finset.Icc (0 : ℤ) (-2 : ℤ),
            cexp (4 * π * I * m * b * k) *
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j - 2 * m * (2 * a - k)) * (j + 2 * m * k)))) := by
  dsimp only
  rw [Finset.Icc_eq_empty (by omega : ¬((0 : ℤ) ≤ -2))]
  simp only [Finset.sum_empty, mul_zero, add_zero, neg_zero, Complex.ofReal_zero,
    Complex.ofReal_neg, Complex.ofReal_one, zero_mul, Complex.exp_zero, one_mul, neg_one_mul]
  rw [← two_mul]
  exact mul_ne_zero two_ne_zero zwegersQ_zero_one_I_neg_I_ne_zero

/-- **Counterexample for Lemma 5.2(1)** (`\label{m1:lemma:2022-921a}`, `main.tex` lines 1964–1970):
at $m = 1, j = 1, a = -\frac12, b = 0, \tau = i$ (violating $a \ge 0$), the printed
$1 \le k \le 2a = -1$ sum is empty ($= 0$), whereas
$2 R_{1,1}(i, -i/2) = -2 R_{1,1}(i, i/2) = -2 e^{-\pi/2} \neq 0$. -/
theorem errata_lemma_5_2_part1_counterexample :
    let m : ℕ := 1
    let j : ℤ := 1
    let a : ℝ := -1 / 2
    let b : ℝ := 0
    let τ : ℂ := I
    zwegersR (j : ℝ) m τ (a * τ + b) + zwegersR (2 * m - j : ℝ) m τ (a * τ + b) ≠
      2 * cexp (2 * π * I * j * b) *
        ∑ k ∈ Finset.Icc (1 : ℤ) (-1 : ℤ),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) := by
  dsimp only
  rw [Finset.Icc_eq_empty (by omega : ¬((1 : ℤ) ≤ -1)), Finset.sum_empty, mul_zero]
  have h52 := lemma_5_2_part1 (m := 1) one_pos (K := 1) (B := 0) (j := 1) im_I_pos
  dsimp only at h52
  have hIcc1 : Finset.Icc (1 : ℤ) (1 : ℕ) = {1} := by decide
  rw [hIcc1, Finset.sum_singleton] at h52
  have href := zwegersR_two_mul_sub_neg (m := 1) one_pos 1 im_I_pos ((1 / 2 : ℝ) * I)
  have hcast_lhs : ((2 * (1 : ℕ) - (1 : ℤ) : ℝ)) = 1 := by norm_num
  have harg_neg : (((-1 / 2 : ℝ) : ℂ) * I + ((0 : ℝ) : ℂ)) = -(((1 / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring
  have harg_pos : ((((1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * I + (((0 : ℤ) : ℝ) / 2 : ℝ) =
      (((1 / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hcast_lhs] at href h52
  rw [harg_pos] at h52
  rw [harg_neg, show (2 * ((1 : ℕ) : ℝ) - ((1 : ℤ) : ℝ)) = 1 by norm_num, Int.cast_one,
    Nat.cast_one, ← two_mul]
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, Int.cast_one] at href h52
  rw [href]
  have h52' : 2 * zwegersR 1 1 I (((1 / 2 : ℝ) : ℂ) * I) ≠ 0 := by
    rw [two_mul, h52]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  intro h0
  apply h52'
  linear_combination -h0

/-- **Counterexample for Lemma 5.2(2)** (`\label{m1:lemma:2022-921a}`, `main.tex` lines 1971–1973):
at $m = 1, a = -1, b = 0, \tau = i$ (violating $a \ge 0$), the printed $0 \le k \le 2a = -2$ sum is
empty ($= 0$), whereas $R_{0,1}(i, -i) = Q_{0,1}(i, -i) = -e^{-2\pi} \neq 0$. -/
theorem errata_lemma_5_2_part2_counterexample :
    let m : ℕ := 1
    let a : ℝ := -1
    let b : ℝ := 0
    let τ : ℂ := I
    zwegersR 0 m τ (a * τ + b) ≠
      ∑ k ∈ Finset.Icc (0 : ℤ) (-2 : ℤ), cexp (2 * π * I * τ * (m * k * (2 * a - k))) := by
  dsimp only
  rw [Finset.Icc_eq_empty (by omega : ¬((0 : ℤ) ≤ -2)), Finset.sum_empty]
  have hP := lemma_5_1_part1 (m := 1) zero_lt_one 0 (a := -1) ⟨-2, by norm_num⟩ (b := 0)
    ⟨0, by norm_num⟩ im_I_pos
  simp only [neg_zero, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, mul_zero,
    Complex.exp_zero, one_mul, neg_one_mul, add_zero] at hP
  have hP0 : zwegersP 0 1 I (-I) = 0 := by
    have h2 : (2 : ℂ) * zwegersP 0 1 I (-I) = 0 := by linear_combination hP
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simp only [Nat.cast_one, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, neg_one_mul,
    add_zero]
  rw [zwegersR_eq_P_add_Q 0 zero_lt_one im_I_pos (-I), hP0, zero_add]
  exact zwegersQ_zero_one_I_neg_I_ne_zero

/-- **Counterexample for Proposition 5.1** (`\label{m1:prop:2022-921a}`, `main.tex`
lines 2034–2058): at $m = 1, a = -\frac12, b = 0, \tau = i, z_1 = -\frac{i}{2}, z_2 = \frac{i}{2}$
(so $z_1 - z_2 = 2a\tau + 2b$ with $a < 0$), both printed sums over $0 \le k \le -1$ and
$1 \le k \le -1$ are empty ($= 0$), whereas
$\mathrm{Re}\,\Phi_{\rm add}^{[1,0]\,\ast}(i, -i/2, i/2, 0) > 0$. -/
theorem errata_prop_5_1_counterexample :
    let m : ℕ := 1
    let a : ℝ := -1 / 2
    let b : ℝ := 0
    let τ : ℂ := I
    let z1 : ℂ := -I / 2
    let z2 : ℂ := I / 2
    phiAdd m τ z1 z2 ≠
      -(∑ k ∈ Finset.Icc (0 : ℤ) (-1 : ℤ),
          cexp (2 * π * I * τ * (m * k * (2 * a - k)))) * thetaPlus 0 m τ (z1 + z2) -
        (1 / 2) * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * j * b) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (-1 : ℤ),
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
  dsimp only
  rw [Finset.Icc_eq_empty (by omega : ¬((0 : ℤ) ≤ -1)),
    Finset.Icc_eq_empty (by omega : ¬((1 : ℤ) ≤ -1))]
  simp only [Finset.sum_empty, neg_zero, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re] at hre
  linarith [phiAdd_one_I_neg_half_I_half_I_pos]

/-! ### Item 5: Missing $p \ge 0$ in Lemmas 6.1 and 6.2 -/

private lemma half_I_sub_half_notMem_lattice_I :
    (I / 2 - 1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
  intro h
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp h
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  have him := congrArg Complex.im hab
  have hrhs : (I / 2 - 1 / 2 : ℂ).im = 1 / 2 := by simp
  rw [hrhs] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
  have h2 : 2 * a = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * a = 1)
  omega

private lemma neg_half_I_add_half_notMem_lattice_I :
    (-I / 2 + 1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
  intro h
  refine half_I_sub_half_notMem_lattice_I ?_
  have hneg := neg_mem h
  rwa [show -(-I / 2 + 1 / 2 : ℂ) = I / 2 - 1 / 2 by ring] at hneg

private lemma phiTildeAst_one_I_half_I_sub_half :
    phiTildeAst 1 I (I / 2 - 1 / 2) (-I / 2 + 1 / 2) = 0 := by
  have hper1 : phiTildeAst 1 I (I / 2 + 1 / 2) (-I / 2 - 1 / 2) =
      phiTildeAst 1 I (I / 2 - 1 / 2) (-I / 2 + 1 / 2) := by
    rw [show (I / 2 + 1 / 2 : ℂ) = (I / 2 - 1 / 2) + 1 by ring,
      phiTildeAst_add_one_fst one_pos,
      ← phiTildeAst_add_one_snd one_pos I (I / 2 - 1 / 2) (-I / 2 - 1 / 2),
      show (-I / 2 - 1 / 2 : ℂ) + 1 = -I / 2 + 1 / 2 by ring]
  have hS := phiTildeAst_S_transform one_pos im_I_pos half_I_sub_half_notMem_lattice_I
    neg_half_I_add_half_notMem_lattice_I
  have hdiv1 : (I / 2 - 1 / 2 : ℂ) / I = I / 2 + 1 / 2 := by
    field_simp [I_ne_zero]; calc
      I - 1 = I * I + I := by rw [I_mul_I]; ring
      _ = I * (I + 1) := by ring
  have hdiv2 : (-I / 2 + 1 / 2 : ℂ) / I = -I / 2 - 1 / 2 := by
    field_simp [I_ne_zero]; calc
      -I + 1 = -(I * I) - I := by rw [I_mul_I]; ring
      _ = I * (-I - 1) := by ring
  have hinvI : (-1 / I : ℂ) = I := by field_simp [I_ne_zero]; rw [I_sq]
  have hexp : cexp (2 * π * I * (1 : ℕ) * (I / 2 - 1 / 2) * (-I / 2 + 1 / 2) / I) = -1 := by
    have harg : 2 * π * I * (1 : ℕ) * (I / 2 - 1 / 2) * (-I / 2 + 1 / 2) / I = π * I := by
      push_cast; field_simp [I_ne_zero]; calc
        (I - 1) * (-I + 1) = -(I * I) + 2 * I - 1 := by ring
        _ = 2 * I := by rw [I_mul_I]; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hinvI, hdiv1, hdiv2, hper1, hexp] at hS
  have hne : (1 + I : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hmul : (1 + I : ℂ) * phiTildeAst 1 I (I / 2 - 1 / 2) (-I / 2 + 1 / 2) = 0 := by
    linear_combination hS
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma phiAdd_one_I_neg_half_I_sub_half_eq :
    phiAdd 1 I (-I / 2 - 1 / 2) (I / 2 + 1 / 2) =
      -((Real.exp (-π / 2) : ℝ) : ℂ) * thetaPlus 1 1 I 0 := by
  have h1 := phiAdd_neg_add_self one_pos im_I_pos (I / 2 + 1 / 2) (-I / 2 - 1 / 2)
  rw [show -(I / 2 + 1 / 2 : ℂ) = -I / 2 - 1 / 2 by ring,
    show -(-I / 2 - 1 / 2 : ℂ) = I / 2 + 1 / 2 by ring,
    show (I / 2 + 1 / 2 : ℂ) + (-I / 2 - 1 / 2) = 0 by ring, Nat.cast_one] at h1
  have h51 := prop_5_1 (m := 1) one_pos (K := 1) (B := 1) im_I_pos
    (z1 := I / 2 + 1 / 2) (z2 := -I / 2 - 1 / 2) (by push_cast; ring)
  dsimp only at h51
  rw [show (I / 2 + 1 / 2 : ℂ) + (-I / 2 - 1 / 2) = 0 by ring, Nat.cast_one] at h51
  have hIoo : Finset.Ioo (0 : ℤ) (2 * (1 : ℕ)) = {1} := by decide
  have hIcc : Finset.Icc (1 : ℤ) (1 : ℕ) = {1} := by decide
  rw [hIoo, hIcc, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_singleton,
    Finset.sum_singleton] at h51
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, Complex.exp_zero, Int.cast_one,
    one_mul] at h51
  have he1 : cexp (2 * π * I * I * (2 * ((1 / 2 : ℝ) : ℂ) - 1)) = 1 := by
    have h0 : (2 * ((1 / 2 : ℝ) : ℂ) - 1) = 0 := by push_cast; ring
    rw [h0, mul_zero, Complex.exp_zero]
  have he2 : cexp (2 * π * I * 1 * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * π * I * 1 * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have he3 : cexp (2 * π * I * I * (-(1 : ℂ) / (4 * 1) * (1 + 2 * 1 * (2 * (1 / 2 : ℝ) - 1)) *
      (1 - 2 * 1 * 1))) = ((Real.exp (-π / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    calc
      2 * π * I * I * (-1 / (4 * 1) * (1 + 2 * 1 * (2 * (1 / 2) - 1)) * (1 - 2 * 1 * 1))
        = (I * I) * (π / 2) := by ring
      _ = -π / 2 := by rw [I_mul_I]; ring
  rw [he1, he2, he3, thetaPlus_neg_index, neg_zero] at h51
  linear_combination h1 - h51

/-- **Counterexample for Lemma 6.1** (`\label{m1:lemma:2022-919a}`, `main.tex` lines 2341–2375):
at $m = 1, p = -1, \tau = i, z = 0$ (violating $p \ge 0$), all three printed finite sums on the
right-hand side are empty and $\widetilde{\Phi}^{[1,0]\,\ast}(i, \frac{i-1}{2}, \frac{-i+1}{2}, 0)
= 0$, whereas $\Phi^{[1,0]\,\ast}(i, -\frac{i+1}{2}, \frac{i+1}{2}, 0) =
e^{-\pi/2}\theta_{1,1}(i, 0) \neq 0$. -/
theorem errata_lemma_6_1_counterexample :
    let m : ℕ := 1
    let p : ℤ := -1
    let τ : ℂ := I
    let z : ℂ := 0
    let z1 : ℂ := z / 2 + τ / 2 - 1 / 2
    let z2 : ℂ := z / 2 - τ / 2 + 1 / 2
    phiAst 1 m 0 τ (z1 + p * τ) (z2 - p * τ) 0 ≠
      cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) *
        (phiTildeAst m τ z1 z2 +
          (∑ r ∈ Finset.Icc (-p) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
            2 * (∑ r ∈ Finset.Icc (0 : ℤ) (p - 1),
                cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
            (-1 : ℂ) ^ m * (∑ r ∈ Finset.Icc (-p) p,
                cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
              thetaPlus m m τ z) := by
  dsimp only
  rw [Finset.Icc_eq_empty (by omega : ¬(-(-1 : ℤ) ≤ -1)),
    Finset.Icc_eq_empty (by omega : ¬((0 : ℤ) ≤ -1 - 1))]
  simp only [Finset.sum_empty, mul_zero, zero_mul, add_zero, sub_zero, zero_div, zero_add,
    zero_sub, Int.cast_neg, Int.cast_one, neg_one_mul]
  rw [show -(I / 2 : ℂ) + 1 / 2 = -I / 2 + 1 / 2 by ring, phiTildeAst_one_I_half_I_sub_half,
    mul_zero]
  have h1 : (I / 2 - 1 / 2 + -I : ℂ) = -I / 2 - 1 / 2 := by ring
  have h2 : (-I / 2 + 1 / 2 - -I : ℂ) = I / 2 + 1 / 2 := by ring
  rw [h1, h2]
  have hz1_not : (-I / 2 - 1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
    intro h
    refine half_I_sub_half_notMem_lattice_I ?_
    have h1L : (1 : ℂ) ∈ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
      simpa [UpperHalfPlane.periodPair_ω₂] using
        (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).ω₂_mem_lattice
    have hsub := sub_mem (neg_mem h) h1L
    rwa [show -(-I / 2 - 1 / 2 : ℂ) - 1 = I / 2 - 1 / 2 by ring] at hsub
  have hz2_not : (I / 2 + 1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
    intro h
    refine hz1_not ?_
    have hneg := neg_mem h
    rwa [show -(I / 2 + 1 / 2 : ℂ) = -I / 2 - 1 / 2 by ring] at hneg
  have htilde0 : phiTildeAst 1 I (-I / 2 - 1 / 2) (I / 2 + 1 / 2) = 0 := by
    have hswap := phiTildeAst_antisymm one_pos im_I_pos hz1_not hz2_not
    have hper : phiTildeAst 1 I (I / 2 + 1 / 2) (-I / 2 - 1 / 2) =
        phiTildeAst 1 I (I / 2 - 1 / 2) (-I / 2 + 1 / 2) := by
      rw [show (I / 2 + 1 / 2 : ℂ) = (I / 2 - 1 / 2) + 1 by ring,
        phiTildeAst_add_one_fst one_pos,
        ← phiTildeAst_add_one_snd one_pos I (I / 2 - 1 / 2) (-I / 2 - 1 / 2),
        show (-I / 2 - 1 / 2 : ℂ) + 1 = -I / 2 + 1 / 2 by ring]
    rw [hper, phiTildeAst_one_I_half_I_sub_half] at hswap
    exact neg_eq_zero.mp hswap.symm
  rw [phiTildeAst_def, Nat.cast_one] at htilde0
  have hphi : phiAst 1 1 0 I (-I / 2 - 1 / 2) (I / 2 + 1 / 2) 0 =
      ((Real.exp (-π / 2) : ℝ) : ℂ) * thetaPlus 1 1 I 0 := by
    linear_combination htilde0 - phiAdd_one_I_neg_half_I_sub_half_eq
  rw [Nat.cast_one, hphi]
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
    at hre
  linarith [mul_pos (Real.exp_pos (-π / 2)) thetaPlus_one_one_I_pos]

/-- **Counterexample for Lemma 6.2** (`\label{m1:lemma:2022-920a}`, `main.tex` lines 2768–2803):
at $m = 1, p = -1, \tau = i, z = 0$ (violating $p \ge 0$), all three printed finite sums on the
right-hand side are empty and $\widetilde{\Phi}^{[1,0]\,\ast}(i, \frac{i}{2}, -\frac{i}{2}, 0) = 0$,
whereas $\Phi^{[1,0]\,\ast}(i, -\frac{i}{2}, \frac{i}{2}, 0) =
-\Phi_{\rm add}^{[1,0]\,\ast}(i, -\frac{i}{2}, \frac{i}{2}, 0) \neq 0$. -/
theorem errata_lemma_6_2_counterexample :
    let m : ℕ := 1
    let p : ℤ := -1
    let τ : ℂ := I
    let z : ℂ := 0
    let z1 : ℂ := z / 2 + τ / 2
    let z2 : ℂ := z / 2 - τ / 2
    phiAst 1 m 0 τ (z1 + p * τ) (z2 - p * τ) 0 ≠
      cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) *
        (phiTildeAst m τ z1 z2 +
          (∑ r ∈ Finset.Icc (-p) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
            2 * (∑ r ∈ Finset.Icc (0 : ℤ) (p - 1),
                cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
            (∑ r ∈ Finset.Icc (-p) p,
                cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
              thetaPlus m m τ z) := by
  dsimp only
  rw [Finset.Icc_eq_empty (by omega : ¬(-(-1 : ℤ) ≤ -1)),
    Finset.Icc_eq_empty (by omega : ¬((0 : ℤ) ≤ -1 - 1))]
  simp only [Finset.sum_empty, mul_zero, zero_mul, add_zero, sub_zero, zero_div, zero_add,
    zero_sub, Int.cast_neg, Int.cast_one, neg_one_mul]
  have h1 : (I / 2 + -I : ℂ) = -I / 2 := by ring
  have h2 : (-(I / 2) - -I : ℂ) = I / 2 := by ring
  have h3 : (-(I / 2) : ℂ) = -I / 2 := by ring
  rw [h1, h2, h3]
  have htilde_neg : phiTildeAst 1 I (-I / 2) (I / 2) = 0 := by
    rw [phiTildeAst_def, Nat.cast_one, phiAst_one_I_neg_half_I_half_I_eq, neg_add_cancel]
  have htilde_pos : phiTildeAst 1 I (I / 2) (-I / 2) = 0 := by
    rw [phiTildeAst_antisymm one_pos im_I_pos neg_half_I_notMem_lattice_I half_I_notMem_lattice_I,
      htilde_neg, neg_zero]
  rw [htilde_pos, mul_zero, Nat.cast_one, phiAst_one_I_neg_half_I_half_I_eq]
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.neg_re, Complex.zero_re] at hre
  linarith [phiAdd_one_I_neg_half_I_half_I_pos]

/-! ### Item 6: Argument $(\tau, 0)$ vs. $(\tau, z)$ in Proposition 7.1(1)–(2) -/

/-- **Counterexample for Proposition 7.1(1)** (`\label{m1:prop:2022-921b}`, `main.tex` line 3194):
at $m = 1, p = 0, \tau = i, z = \frac12$, replacing $(\tau, z)$ by the printed $(\tau, 0)$ in
$\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}$ falsifies the identity, since
$\eta(i)^3 / \theta_{0,\frac12}(i, \frac12) \neq 0$ and
$\theta_{0,\frac32}(i, \frac12) \neq \theta_{0,\frac32}(i, 0)$. -/
theorem errata_prop_7_1_part1_counterexample :
    let m : ℕ := 1
    let p : ℕ := 0
    let τ : ℂ := I
    let z : ℂ := 1 / 2
    (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
        phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) ≠
      (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
          (thetaPlus p ((m : ℝ) + 1 / 2) τ 0 + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ 0) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k)) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k)) -
        (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
        2 * (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
            thetaPlus 0 m τ z -
        (-1 : ℂ) ^ (m + p) * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) *
            thetaPlus m m τ z := by
  dsimp only
  intro hbad
  have htrue := prop_7_1_part1 one_pos 0 im_I_pos thetaPlus_zero_half_I_half_ne_zero
  have hdiff : (ModularForm.eta I ^ 3 / thetaPlus 0 (1 / 2) I (1 / 2)) *
      ((thetaPlus 0 (3 / 2) I (1 / 2) + thetaPlus 0 (3 / 2) I (1 / 2)) -
        (thetaPlus 0 (3 / 2) I 0 + thetaPlus 0 (3 / 2) I 0)) = 0 := by
    simp only [Nat.cast_zero, neg_zero, Nat.cast_one,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at htrue hbad
    linear_combination hbad - htrue
  have hfac : ModularForm.eta I ^ 3 / thetaPlus 0 (1 / 2) I (1 / 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (ModularForm.eta_ne_zero im_I_pos))
      thetaPlus_zero_half_I_half_ne_zero
  have hth_eq : (2 : ℂ) * (thetaPlus 0 (3 / 2) I (1 / 2) - thetaPlus 0 (3 / 2) I 0) = 0 := by
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hfac
    linear_combination h0
  exact thetaPlus_zero_three_halves_half_ne_zero
    ((mul_eq_zero.mp hth_eq).resolve_left two_ne_zero)

/-- **Counterexample for Proposition 7.1(2)** (`\label{m1:prop:2022-921b}`, `main.tex` line 3268):
at $m = 1, p = 0, \tau = i, z = \frac12$, replacing $(\tau, z)$ by the printed $(\tau, 0)$ in
$\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}$ falsifies the identity, since
$\eta(i)^3 / \theta_{0,\frac12}^{(-)}(i, \frac12) \neq 0$ and
$\theta_{0,\frac32}^{(-)}(i, \frac12) \neq \theta_{0,\frac32}^{(-)}(i, 0)$. -/
theorem errata_prop_7_1_part2_counterexample :
    let m : ℕ := 1
    let p : ℕ := 0
    let τ : ℂ := I
    let z : ℂ := 1 / 2
    (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
        phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) ≠
      (-1 : ℂ) ^ p * (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
          (thetaMinus p ((m : ℝ) + 1 / 2) τ 0 + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ 0) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k)) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k)) -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
        2 * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
            thetaPlus 0 m τ z -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) *
            thetaPlus m m τ z := by
  dsimp only
  intro hbad
  have htrue := prop_7_1_part2 one_pos 0 im_I_pos thetaMinus_zero_half_I_half_ne_zero
  have hdiff : (ModularForm.eta I ^ 3 / thetaMinus 0 (1 / 2) I (1 / 2)) *
      ((thetaMinus 0 (3 / 2) I (1 / 2) + thetaMinus 0 (3 / 2) I (1 / 2)) -
        (thetaMinus 0 (3 / 2) I 0 + thetaMinus 0 (3 / 2) I 0)) = 0 := by
    simp only [Nat.cast_zero, neg_zero, Nat.cast_one, pow_zero, one_mul,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at htrue hbad
    linear_combination hbad - htrue
  have hfac : ModularForm.eta I ^ 3 / thetaMinus 0 (1 / 2) I (1 / 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (ModularForm.eta_ne_zero im_I_pos))
      thetaMinus_zero_half_I_half_ne_zero
  have hth_eq : (2 : ℂ) * (thetaMinus 0 (3 / 2) I (1 / 2) - thetaMinus 0 (3 / 2) I 0) = 0 := by
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hfac
    linear_combination h0
  exact thetaMinus_zero_three_halves_half_ne_zero
    ((mul_eq_zero.mp hth_eq).resolve_left two_ne_zero)

/-! ### Item 7: Typographical $p$ vs. $p'$ in Propositions 9.3(1)(i) and 10.1(1)(i) -/

private lemma norm_indBlock2Coeff_m2_p0 (j r k : ℤ) :
    ‖indBlock2Coeff (-1) 2 0 I j r k‖ =
      Real.exp (-2 * π * ((5 / 2 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2 -
        (4 * ((r : ℝ) + 1 / 2) + k) ^ 2 / 8)) := by
  rw [indBlock2Coeff_def, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_add]
  congr 1
  have h1 : (2 * π * I * I * ((((2 : ℕ) : ℂ) + 1 / 2) *
      ((j : ℂ) + 1 / 2 + 2 * (0 : ℤ) * (2 : ℕ) / (2 * (2 : ℕ) + 1)) ^ 2)).re =
      -2 * π * ((5 / 2 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2) := by
    have heq : 2 * π * I * I * ((((2 : ℕ) : ℂ) + 1 / 2) *
        ((j : ℂ) + 1 / 2 + 2 * (0 : ℤ) * (2 : ℕ) / (2 * (2 : ℕ) + 1)) ^ 2) =
        ((-2 * π * ((5 / 2 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
      push_cast
      calc
        2 * π * I * I * ((2 + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * 0 * 2 / (2 * 2 + 1)) ^ 2)
          = (I * I) * (2 * π * (5 / 2 * ((j : ℂ) + 1 / 2) ^ 2)) := by ring
        _ = -1 * (2 * π * (5 / 2 * ((j : ℂ) + 1 / 2) ^ 2)) := by rw [I_mul_I]
        _ = _ := by ring
    rw [heq, Complex.ofReal_re]
  have h2 : (2 * π * I * I *
      (-((2 * (2 : ℕ) * ((r : ℂ) + 1 / 2) + k + 2 * (2 : ℕ) * (0 : ℤ)) ^ 2) / (4 * (2 : ℕ)))).re =
      2 * π * ((4 * ((r : ℝ) + 1 / 2) + k) ^ 2 / 8) := by
    have heq : 2 * π * I * I *
        (-((2 * (2 : ℕ) * ((r : ℂ) + 1 / 2) + k + 2 * (2 : ℕ) * (0 : ℤ)) ^ 2) / (4 * (2 : ℕ))) =
        ((2 * π * ((4 * ((r : ℝ) + 1 / 2) + k) ^ 2 / 8) : ℝ) : ℂ) := by
      push_cast
      calc
        2 * π * I * I * (-((2 * 2 * ((r : ℂ) + 1 / 2) + k + 2 * 2 * 0) ^ 2) / (4 * 2))
          = -(I * I) * (2 * π * ((4 * ((r : ℂ) + 1 / 2) + k) ^ 2 / 8)) := by ring
        _ = -(-1) * (2 * π * ((4 * ((r : ℂ) + 1 / 2) + k) ^ 2 / 8)) := by rw [I_mul_I]
        _ = _ := by ring
    rw [heq, Complex.ofReal_re]
  rw [h1, h2]
  ring

private lemma norm_indBlock1Coeff_m2_p0 (j r k : ℤ) :
    ‖indBlock1Coeff (-1) 2 0 I j r k‖ =
      Real.exp (-2 * π * ((5 / 2 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2 -
        (4 * ((r : ℝ) + 1 / 2) - k) ^ 2 / 8)) := by
  rw [indBlock1Coeff_def, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_add]
  congr 1
  have h1 : (2 * π * I * I * ((((2 : ℕ) : ℂ) + 1 / 2) *
      ((j : ℂ) + 1 / 2 + 2 * (0 : ℤ) * (2 : ℕ) / (2 * (2 : ℕ) + 1)) ^ 2)).re =
      -2 * π * ((5 / 2 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2) := by
    have heq : 2 * π * I * I * ((((2 : ℕ) : ℂ) + 1 / 2) *
        ((j : ℂ) + 1 / 2 + 2 * (0 : ℤ) * (2 : ℕ) / (2 * (2 : ℕ) + 1)) ^ 2) =
        ((-2 * π * ((5 / 2 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
      push_cast
      calc
        2 * π * I * I * ((2 + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * 0 * 2 / (2 * 2 + 1)) ^ 2)
          = (I * I) * (2 * π * (5 / 2 * ((j : ℂ) + 1 / 2) ^ 2)) := by ring
        _ = -1 * (2 * π * (5 / 2 * ((j : ℂ) + 1 / 2) ^ 2)) := by rw [I_mul_I]
        _ = _ := by ring
    rw [heq, Complex.ofReal_re]
  have h2 : (2 * π * I * I *
      (-((2 * (2 : ℕ) * ((r : ℂ) + 1 / 2) - k + 2 * (2 : ℕ) * (0 : ℤ)) ^ 2) / (4 * (2 : ℕ)))).re =
      2 * π * ((4 * ((r : ℝ) + 1 / 2) - k) ^ 2 / 8) := by
    have heq : 2 * π * I * I *
        (-((2 * (2 : ℕ) * ((r : ℂ) + 1 / 2) - k + 2 * (2 : ℕ) * (0 : ℤ)) ^ 2) / (4 * (2 : ℕ))) =
        ((2 * π * ((4 * ((r : ℝ) + 1 / 2) - k) ^ 2 / 8) : ℝ) : ℂ) := by
      push_cast
      calc
        2 * π * I * I * (-((2 * 2 * ((r : ℂ) + 1 / 2) - k + 2 * 2 * 0) ^ 2) / (4 * 2))
          = -(I * I) * (2 * π * ((4 * ((r : ℂ) + 1 / 2) - k) ^ 2 / 8)) := by ring
        _ = -(-1) * (2 * π * ((4 * ((r : ℂ) + 1 / 2) - k) ^ 2 / 8)) := by rw [I_mul_I]
        _ = _ := by ring
    rw [heq, Complex.ofReal_re]
  rw [h1, h2]
  ring

private lemma indBlock1_m2_p0_term_le {j r k : ℤ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2)
    (hr : r ∈ Finset.Icc (0 : ℤ) j ∨ r ∈ Finset.Ioo j (0 : ℤ)) :
    ‖indBlock1Coeff (-1) 2 0 I j r k‖ ≤ Real.exp (-π * ((j : ℝ) + 1 / 2) ^ 2) := by
  rw [norm_indBlock1Coeff_m2_p0, Real.exp_le_exp]
  have hkR0 : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkR2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hsq : (4 * ((r : ℝ) + 1 / 2) - k) ^ 2 ≤ (4 * ((j : ℝ) + 1 / 2)) ^ 2 := by
    rw [sq_le_sq]
    rcases hr with hr1 | hr2
    · rw [Finset.mem_Icc] at hr1
      have h0r : (0 : ℝ) ≤ r := by exact_mod_cast hr1.1
      have hrj : (r : ℝ) ≤ j := by exact_mod_cast hr1.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [Finset.mem_Ioo] at hr2
      have h1 : (j : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : j + 1 ≤ r)
      have h2 : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  nlinarith [Real.pi_pos]

private lemma indBlock2_m2_p0_term_le {j r : ℤ}
    (hr : r ∈ Finset.Ico (0 : ℤ) j ∨ r ∈ Finset.Ico j (0 : ℤ)) :
    ‖indBlock2Coeff (-1) 2 0 I j r 1‖ ≤ Real.exp (-π * ((j : ℝ) + 1 / 2) ^ 2) := by
  rw [norm_indBlock2Coeff_m2_p0, Real.exp_le_exp]
  have hsq : (4 * ((r : ℝ) + 1 / 2) + (1 : ℤ)) ^ 2 ≤ (4 * ((j : ℝ) + 1 / 2)) ^ 2 := by
    rw [sq_le_sq]
    rcases hr with hr1 | hr2
    · rw [Finset.mem_Ico] at hr1
      have h0r : (0 : ℝ) ≤ r := by exact_mod_cast hr1.1
      have hrj1 : (r : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : r + 1 ≤ j)
      rw [abs_of_nonneg (by norm_num; linarith), abs_of_nonneg (by linarith)]
      norm_num; linarith
    · rw [Finset.mem_Ico] at hr2
      have h1 : (j : ℝ) ≤ r := by exact_mod_cast hr2.1
      have h2 : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
      rw [abs_of_nonpos (by norm_num; linarith), abs_of_nonpos (by linarith)]
      norm_num; linarith
  nlinarith [Real.pi_pos]

private lemma indBlock1_m2_p0_row_le {k : ℤ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (j : ℤ) :
    ‖(∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r k‖ ≤
      ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-π * ((j : ℝ) + 1 / 2) ^ 2) := by
  by_cases hj : 0 ≤ j
  · rw [Finset.Ioo_eq_empty (by omega), Finset.sum_empty, sub_zero]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun r hr ↦
      indBlock1_m2_p0_term_le hk0 hk2 (Or.inl hr)).trans ?_
    rw [nsmul_eq_mul, Int.card_Icc]
    have hcard : ((j + 1 - 0).toNat : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (j + 1 - 0).toNat ≤ j.natAbs + 1)
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun r hr ↦
      indBlock1_m2_p0_term_le hk0 hk2 (Or.inr hr)).trans ?_
    rw [nsmul_eq_mul, Int.card_Ioo]
    have hcard : ((0 - j - 1).toNat : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (0 - j - 1).toNat ≤ j.natAbs + 1)
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

private lemma indBlock2_m2_p0_row_le (j : ℤ) :
    ‖(∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) 2 0 I j r 1) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) 2 0 I j r 1‖ ≤
      ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-π * ((j : ℝ) + 1 / 2) ^ 2) := by
  by_cases hj : 0 ≤ j
  · rw [Finset.Ico_eq_empty (by omega : ¬(j < 0)), Finset.sum_empty, sub_zero]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun r hr ↦
      indBlock2_m2_p0_term_le (Or.inl hr)).trans ?_
    rw [nsmul_eq_mul, Int.card_Ico]
    have hcard : ((j - 0).toNat : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (j - 0).toNat ≤ j.natAbs + 1)
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · rw [Finset.Ico_eq_empty (by omega : ¬(0 < j)), Finset.sum_empty, zero_sub, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun r hr ↦
      indBlock2_m2_p0_term_le (Or.inr hr)).trans ?_
    rw [nsmul_eq_mul, Int.card_Ico]
    have hcard : ((0 - j).toNat : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (0 - j).toNat ≤ j.natAbs + 1)
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

private lemma indBlock_tail_norm_le {f : ℤ → ℂ} (hs : Summable f)
    (hf : ∀ j : ℤ,
      ‖f j‖ ≤ ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-π * ((j : ℝ) + 1 / 2) ^ 2)) :
    ‖(∑' j : ℤ, f j) - f 0 - f (-1)‖ ≤
      5 * Real.exp (-9 * π / 4) / (1 - Real.exp (-π)) := by
  let g : ℤ → ℂ := fun j ↦ if j = 0 ∨ j = -1 then 0 else f j
  have hs0 : Summable fun j : ℤ ↦ if j = 0 then f 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp_all
  have hsm1 : Summable fun j : ℤ ↦ if j = -1 then f (-1) else 0 :=
    summable_of_ne_finset_zero (s := {-1}) fun j hj ↦ by simp_all
  have hfg : ∀ j : ℤ, f j = g j + (if j = 0 then f 0 else 0) + (if j = -1 then f (-1) else 0) := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp [g]
    · by_cases hm1 : j = -1
      · subst hm1; simp [g]
      · simp [g, h0, hm1]
  have hsg : Summable g := ((hs.sub hs0).sub hsm1).congr fun j ↦ by
    have h := hfg j
    linear_combination h
  have hdiff_eq : (∑' j : ℤ, f j) - f 0 - f (-1) = ∑' j : ℤ, g j := by
    have hsum : ∑' j : ℤ, f j = (∑' j : ℤ, g j) + f 0 + f (-1) := by
      rw [tsum_congr hfg, (hsg.add hs0).tsum_add hsm1, hsg.tsum_add hs0, tsum_ite_eq, tsum_ite_eq]
    linear_combination hsum
  rw [hdiff_eq]
  have hgeom : Summable fun k : ℕ ↦ (5 * Real.exp (-9 * π / 4)) * Real.exp (-π) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
  have hpair_le : ∀ k : ℕ, ‖g ((k : ℤ) + 1) + g (-((k : ℤ) + 2))‖ ≤
      (5 * Real.exp (-9 * π / 4)) * Real.exp (-π) ^ k := by
    intro k
    have hp_ne0 : ((k : ℤ) + 1) ≠ 0 := by omega
    have hp_nem1 : ((k : ℤ) + 1) ≠ -1 := by omega
    have hn_ne0 : (-((k : ℤ) + 2)) ≠ 0 := by omega
    have hn_nem1 : (-((k : ℤ) + 2)) ≠ -1 := by omega
    have hgp : ‖g ((k : ℤ) + 1)‖ ≤
        ((k + 2 : ℕ) : ℝ) * Real.exp (-π * ((k : ℝ) + 3 / 2) ^ 2) := by
      simp only [g, hp_ne0, hp_nem1, or_self, ↓reduceIte]
      have h := hf ((k : ℤ) + 1)
      have habs : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      have hshift : (((k : ℤ) + 1 : ℤ) : ℝ) + 1 / 2 = (k : ℝ) + 3 / 2 := by push_cast; ring
      rw [habs, hshift] at h
      exact h
    have hgn : ‖g (-((k : ℤ) + 2))‖ ≤
        ((k + 3 : ℕ) : ℝ) * Real.exp (-π * ((k : ℝ) + 3 / 2) ^ 2) := by
      simp only [g, hn_ne0, hn_nem1, or_self, ↓reduceIte]
      have h := hf (-((k : ℤ) + 2))
      have habs : (-((k : ℤ) + 2)).natAbs = k + 2 := by omega
      have hsq : ((-((k : ℤ) + 2) : ℤ) + 1 / 2 : ℝ) ^ 2 = ((k : ℝ) + 3 / 2) ^ 2 := by
        push_cast; ring
      rw [habs, hsq] at h
      exact h
    have hlin : ((k + 2 : ℕ) : ℝ) + ((k + 3 : ℕ) : ℝ) ≤ 5 * Real.exp (π * (k : ℝ)) := by
      have hex := Real.add_one_le_exp (π * (k : ℝ))
      push_cast
      nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
    have hexp_drop : Real.exp (π * (k : ℝ)) * Real.exp (-π * ((k : ℝ) + 3 / 2) ^ 2) ≤
        Real.exp (-9 * π / 4) * Real.exp (-π) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_sq : 0 ≤ π * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
      have hdiff : -9 * π / 4 + (k : ℝ) * (-π) - (π * (k : ℝ) + -π * ((k : ℝ) + 3 / 2) ^ 2) =
          π * (k : ℝ) + π * (k : ℝ) ^ 2 := by ring
      nlinarith [Real.pi_pos]
    calc
      ‖g ((k : ℤ) + 1) + g (-((k : ℤ) + 2))‖
        ≤ ‖g ((k : ℤ) + 1)‖ + ‖g (-((k : ℤ) + 2))‖ := norm_add_le _ _
      _ ≤ (((k + 2 : ℕ) : ℝ) + ((k + 3 : ℕ) : ℝ)) * Real.exp (-π * ((k : ℝ) + 3 / 2) ^ 2) := by
          linarith
      _ ≤ (5 * Real.exp (π * (k : ℝ))) * Real.exp (-π * ((k : ℝ) + 3 / 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = 5 * (Real.exp (π * (k : ℝ)) * Real.exp (-π * ((k : ℝ) + 3 / 2) ^ 2)) := by ring
      _ ≤ 5 * (Real.exp (-9 * π / 4) * Real.exp (-π) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_drop (by norm_num)
      _ = (5 * Real.exp (-9 * π / 4)) * Real.exp (-π) ^ k := by ring
  have htsum_eq : ∑' j : ℤ, g j = ∑' k : ℕ, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 2))) := by
    have hsplit := tsum_nat_add_neg (f := g) hsg
    have hg0 : g 0 = 0 := by simp [g]
    have hgm1 : g (-1) = 0 := by simp [g]
    have hpos : Summable fun n : ℕ ↦ g (n : ℤ) :=
      hsg.comp_injective fun a b h ↦ by omega
    have hneg : Summable fun n : ℕ ↦ g (-(n : ℤ)) :=
      hsg.comp_injective fun a b h ↦ by omega
    rw [hpos.tsum_add hneg, hpos.tsum_eq_zero_add, hneg.tsum_eq_zero_add] at hsplit
    have hneg1 : Summable fun n : ℕ ↦ g (-((n + 1 : ℕ) : ℤ)) :=
      hsg.comp_injective fun a b h ↦ by omega
    rw [hneg1.tsum_eq_zero_add] at hsplit
    simp only [Nat.cast_zero, neg_zero, zero_add, Nat.cast_one, hg0, hgm1] at hsplit
    have hpos' : Summable fun k : ℕ ↦ g ((k : ℤ) + 1) :=
      hsg.comp_injective fun a b h ↦ by omega
    have hneg' : Summable fun k : ℕ ↦ g (-((k : ℤ) + 2)) :=
      hsg.comp_injective fun a b h ↦ by omega
    rw [hpos'.tsum_add hneg']
    have hcast1 : (fun k : ℕ ↦ g (((k + 1 : ℕ) : ℤ))) = fun k : ℕ ↦ g ((k : ℤ) + 1) := by
      ext k; push_cast; rfl
    have hcast2 : (fun k : ℕ ↦ g (-(((k + 1 + 1 : ℕ) : ℤ)))) = fun k : ℕ ↦ g (-((k : ℤ) + 2)) := by
      ext k; exact congrArg g (by omega)
    rw [hcast1, hcast2] at hsplit
    linear_combination -hsplit
  rw [htsum_eq]
  have hnorm_sum : Summable fun k : ℕ ↦ ‖g ((k : ℤ) + 1) + g (-((k : ℤ) + 2))‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpair_le
  calc
    ‖∑' k : ℕ, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 2)))‖
      ≤ ∑' k : ℕ, ‖g ((k : ℤ) + 1) + g (-((k : ℤ) + 2))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (5 * Real.exp (-9 * π / 4)) * Real.exp (-π) ^ k :=
        hnorm_sum.tsum_le_tsum hpair_le hgeom
    _ = 5 * Real.exp (-9 * π / 4) / (1 - Real.exp (-π)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))]
        ring

private lemma exp_pi_ge_eight : (8 : ℝ) ≤ Real.exp π := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  exact h3.trans (Real.exp_le_exp.mpr Real.pi_gt_three.le)

private lemma exp_three_quarter_pi_ge_five : (5 : ℝ) ≤ Real.exp (3 * π / 4) := by
  have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have h3 : (5 : ℝ) ≤ Real.exp (9 / 4) := by
    calc
      (5 : ℝ) ≤ (7 / 4 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp (3 / 4)) ^ 3 := by gcongr
      _ = Real.exp (9 / 4) := by rw [← Real.exp_nat_mul]; norm_num
  exact h3.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))

private lemma g1_m2_p0_ineq :
    ‖g1_k 2 0 1 I‖ + ‖g1_k 2 0 2 I‖ < 2 * ‖g1_k 2 0 0 I‖ := by
  set E : ℝ := Real.exp (-π / 4)
  have hE_pos : 0 < E := Real.exp_pos _
  have h8 : Real.exp (-π) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_pi_ge_eight
  have h5 : Real.exp (-3 * π / 4) ≤ 1 / 5 := by
    rw [show -3 * π / 4 = -(3 * π / 4) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_three_quarter_pi_ge_five
  have hE_pi : Real.exp (-π) ≤ (1 / 5) * E := by
    rw [show -π = -3 * π / 4 + (-π / 4) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h5 hE_pos.le
  have hE_54 : Real.exp (-5 * π / 4) ≤ (1 / 8) * E := by
    rw [show -5 * π / 4 = -π + (-π / 4) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h8 hE_pos.le
  have hE_94 : Real.exp (-9 * π / 4) ≤ (1 / 64) * E := by
    rw [show -9 * π / 4 = -π + (-π + (-π / 4)) by ring, Real.exp_add, Real.exp_add]
    calc
      Real.exp (-π) * (Real.exp (-π) * E) ≤ (1 / 8) * ((1 / 8) * E) := by gcongr
      _ = (1 / 64) * E := by ring
  have htail_val : 5 * Real.exp (-9 * π / 4) / (1 - Real.exp (-π)) ≤ (5 / 56) * E := by
    have hden : (7 / 8 : ℝ) ≤ 1 - Real.exp (-π) := by linarith
    rw [div_le_iff₀ (by linarith)]
    calc
      5 * Real.exp (-9 * π / 4) ≤ 5 * ((1 / 64) * E) := by gcongr
      _ = (5 / 56) * E * (7 / 8) := by ring
      _ ≤ (5 / 56) * E * (1 - Real.exp (-π)) := by gcongr
  -- Evaluate g1_k 2 0 0 I
  have hg0_eq : g1_k 2 0 0 I =
      -(∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r 0) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r 0)) := by
    rw [g1_k_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, Nat.cast_zero]
  have hs0 := summable_indBlock1Coeff (Or.inr rfl) (m := 2) (by omega) 0 im_I_pos 0
    (by omega) (by omega)
  have ht0 := indBlock_tail_norm_le hs0 (indBlock1_m2_p0_row_le (by omega) (by omega))
  have h0_at0 : ‖indBlock1Coeff (-1) 2 0 I 0 0 0‖ = E := by
    rw [norm_indBlock1Coeff_m2_p0]; congr 1; norm_num; ring
  have hg0_lb : (51 / 56) * E ≤ ‖g1_k 2 0 0 I‖ := by
    rw [hg0_eq, norm_neg]
    have hIcc0 : Finset.Icc (0 : ℤ) 0 = {0} := by decide
    have hIoo0 : Finset.Ioo (0 : ℤ) 0 = ∅ := by decide
    have hIcc_m1 : Finset.Icc (0 : ℤ) (-1) = ∅ := by decide
    have hIoo_m1 : Finset.Ioo (-1 : ℤ) 0 = ∅ := by decide
    simp only [hIcc0, hIoo0, hIcc_m1, hIoo_m1, Finset.sum_singleton, Finset.sum_empty,
      sub_zero, sub_self] at ht0
    have htri := norm_sub_norm_le (indBlock1Coeff (-1) 2 0 I 0 0 0)
      (∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r 0) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r 0))
    rw [norm_sub_rev, h0_at0] at htri
    linarith
  -- Evaluate g1_k 2 0 1 I
  have hg1_eq : g1_k 2 0 1 I =
      -(∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) 2 0 I j r 1) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) 2 0 I j r 1)) -
        (∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r 1) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r 1)) := by
    rw [g1_k_pos_lt one_pos (by omega), Finset.Ioc_eq_empty (by omega), Finset.sum_empty,
      mul_zero, sub_zero, Nat.cast_zero, Nat.cast_one]
  have hs1a := summable_indBlock2Coeff (Or.inr rfl) (m := 2) (by omega) 0 im_I_pos 1
    (by omega) (by omega)
  have hs1b := summable_indBlock1Coeff (Or.inr rfl) (m := 2) (by omega) 0 im_I_pos 1
    (by omega) (by omega)
  have ht1a := indBlock_tail_norm_le hs1a indBlock2_m2_p0_row_le
  have ht1b := indBlock_tail_norm_le hs1b (indBlock1_m2_p0_row_le (by omega) (by omega))
  have h1a_m1 : ‖indBlock2Coeff (-1) 2 0 I (-1) (-1) 1‖ = Real.exp (-π) := by
    rw [norm_indBlock2Coeff_m2_p0]; congr 1; norm_num; ring
  have h1b_0 : ‖indBlock1Coeff (-1) 2 0 I 0 0 1‖ = Real.exp (-π) := by
    rw [norm_indBlock1Coeff_m2_p0]; congr 1; norm_num; ring
  have hg1_ub : ‖g1_k 2 0 1 I‖ ≤ (2 / 5 + 10 / 56) * E := by
    have hIco0 : Finset.Ico (0 : ℤ) 0 = ∅ := by decide
    have hIco_m1_0 : Finset.Ico (0 : ℤ) (-1) = ∅ := by decide
    have hIco_0_m1 : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
    have hIcc0 : Finset.Icc (0 : ℤ) 0 = {0} := by decide
    have hIoo0 : Finset.Ioo (0 : ℤ) 0 = ∅ := by decide
    have hIcc_m1 : Finset.Icc (0 : ℤ) (-1) = ∅ := by decide
    have hIoo_m1 : Finset.Ioo (-1 : ℤ) 0 = ∅ := by decide
    simp only [hIco0, hIco_m1_0, hIco_0_m1, Finset.sum_empty, Finset.sum_singleton, sub_zero,
      zero_sub, sub_neg_eq_add] at ht1a
    simp only [hIcc0, hIoo0, hIcc_m1, hIoo_m1, Finset.sum_empty, Finset.sum_singleton, sub_zero,
      sub_self] at ht1b
    set S1a := ∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) 2 0 I j r 1) -
      ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) 2 0 I j r 1)
    set S1b := ∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r 1) -
      ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r 1)
    have hnorm_S1a : ‖S1a‖ ≤ Real.exp (-π) + 5 * Real.exp (-9 * π / 4) / (1 - Real.exp (-π)) := by
      have h := norm_add_le (S1a + indBlock2Coeff (-1) 2 0 I (-1) (-1) 1)
        (-indBlock2Coeff (-1) 2 0 I (-1) (-1) 1)
      rw [add_neg_cancel_right, norm_neg, h1a_m1] at h
      linarith
    have hnorm_S1b : ‖S1b‖ ≤ Real.exp (-π) + 5 * Real.exp (-9 * π / 4) / (1 - Real.exp (-π)) := by
      have h := norm_add_le (S1b - indBlock1Coeff (-1) 2 0 I 0 0 1)
        (indBlock1Coeff (-1) 2 0 I 0 0 1)
      rw [sub_add_cancel, h1b_0] at h
      linarith
    rw [hg1_eq]
    have htri := norm_sub_le (-S1a) S1b
    rw [norm_neg] at htri
    linarith
  -- Evaluate g1_k 2 0 2 I
  have hg2_eq : g1_k 2 0 2 I =
      -(∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r 2) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r 2)) := by
    rw [g1_k_self (by omega), Finset.Ioo_eq_empty (by omega), Finset.sum_empty, mul_zero, sub_zero,
      Nat.cast_zero, Nat.cast_ofNat]
  have hs2 := summable_indBlock1Coeff (Or.inr rfl) (m := 2) (by omega) 0 im_I_pos 2
    (by omega) (by omega)
  have ht2 := indBlock_tail_norm_le hs2 (indBlock1_m2_p0_row_le (by omega) (by omega))
  have h2_0 : ‖indBlock1Coeff (-1) 2 0 I 0 0 2‖ = Real.exp (-5 * π / 4) := by
    rw [norm_indBlock1Coeff_m2_p0]; congr 1; norm_num; ring
  have hg2_ub : ‖g1_k 2 0 2 I‖ ≤ (1 / 8 + 5 / 56) * E := by
    have hIcc0 : Finset.Icc (0 : ℤ) 0 = {0} := by decide
    have hIoo0 : Finset.Ioo (0 : ℤ) 0 = ∅ := by decide
    have hIcc_m1 : Finset.Icc (0 : ℤ) (-1) = ∅ := by decide
    have hIoo_m1 : Finset.Ioo (-1 : ℤ) 0 = ∅ := by decide
    simp only [hIcc0, hIoo0, hIcc_m1, hIoo_m1, Finset.sum_empty, Finset.sum_singleton, sub_zero,
      sub_self] at ht2
    rw [hg2_eq, norm_neg]
    set S2 := ∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) 2 0 I j r 2) -
      ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) 2 0 I j r 2)
    have h := norm_add_le (S2 - indBlock1Coeff (-1) 2 0 I 0 0 2)
      (indBlock1Coeff (-1) 2 0 I 0 0 2)
    rw [sub_add_cancel, h2_0] at h
    linarith
  nlinarith

private lemma g1_m2_p0_sum_ne_five_mul :
    ∑ p' ∈ Finset.range 5, g1_k 2 p' 0 I ≠ (5 : ℂ) * g1_k 2 0 0 I := by
  have hinvI : (-1 / I : ℂ) = I := by field_simp [I_ne_zero]; rw [I_sq]
  have hnegII : (-I * I : ℂ) = 1 := by rw [neg_mul, I_mul_I, neg_neg]
  have hsqrt5 : (Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1 / 2)) : ℂ) = (Real.sqrt 5 : ℂ) := by
    congr 1; norm_num
  have hIoo2 : Finset.Ioo 0 2 = {1} := by decide
  have hcos : Complex.cos (π * (1 : ℕ) * (1 : ℕ) / (2 : ℕ)) = 0 := by
    rw [Nat.cast_one, Nat.cast_ofNat, mul_one, mul_one, Complex.cos_pi_div_two]
  have hp1 := prop_9_3_part1_i (m := 2) (by omega) (p := 0) (j := 1) (by omega) one_pos
    (by omega) im_I_pos
  have hp2 := prop_9_3_part1_ii (m := 2) (by omega) (p := 0) (by omega) im_I_pos
  have hp3 := prop_9_3_part1_iii (m := 2) (by omega) (p := 0) (by omega) im_I_pos
  rw [hinvI, hnegII, hsqrt5, hIoo2] at hp1 hp2 hp3
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    Finset.sum_singleton, hcos, Finset.sum_const_zero, pow_one, pow_two, neg_mul,
    neg_neg] at hp1 hp2 hp3
  have hsqrt5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  have heq1 : ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I - g1_k 2 p' 2 I) =
      (Real.sqrt 5 : ℂ) * g1_k 2 0 1 I := by
    have hmul := congrArg ((Real.sqrt 5 : ℂ) * ·) hp1
    simp only [zero_add] at hmul
    rw [show (Real.sqrt 5 : ℂ) * (1 / (Real.sqrt 5 : ℂ) *
        ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + -g1_k 2 p' 2 I)) =
        ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I - g1_k 2 p' 2 I) by
      rw [← mul_assoc, mul_one_div_cancel hsqrt5_ne, one_mul]
      refine Finset.sum_congr rfl fun p' _ ↦ by ring] at hmul
    exact hmul.symm
  have heq23 : ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + g1_k 2 p' 2 I) =
      (Real.sqrt 5 : ℂ) * (g1_k 2 0 0 I + g1_k 2 0 2 I) := by
    have hadd : g1_k 2 0 0 I + g1_k 2 0 2 I =
        1 / (Real.sqrt 5 : ℂ) * ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + g1_k 2 p' 2 I) := by
      have hsum_cancel :
          (∑ p' ∈ Finset.range 5, g1_k 2 p' 1 I) +
            ∑ p' ∈ Finset.range 5, -g1_k 2 p' 1 I = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun p' _ ↦ add_neg_cancel _
      rw [hp2, hp3, show 2 * 2 + 1 = 5 by norm_num]
      calc
        1 / (2 * (Real.sqrt 5 : ℂ)) * ∑ x ∈ Finset.range 5, g1_k 2 x 1 I +
              1 / (2 * (Real.sqrt 5 : ℂ)) * ∑ x ∈ Finset.range 5, (g1_k 2 x 0 I + g1_k 2 x 2 I) +
            (1 / (2 * (Real.sqrt 5 : ℂ)) * ∑ x ∈ Finset.range 5, -g1_k 2 x 1 I +
              1 / (2 * (Real.sqrt 5 : ℂ)) * ∑ x ∈ Finset.range 5, (g1_k 2 x 0 I + g1_k 2 x 2 I))
          = 1 / (2 * (Real.sqrt 5 : ℂ)) *
              ((∑ x ∈ Finset.range 5, g1_k 2 x 1 I) + ∑ x ∈ Finset.range 5, -g1_k 2 x 1 I) +
            1 / (Real.sqrt 5 : ℂ) * ∑ x ∈ Finset.range 5, (g1_k 2 x 0 I + g1_k 2 x 2 I) := by
              ring
        _ = 1 / (Real.sqrt 5 : ℂ) * ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + g1_k 2 p' 2 I) := by
              rw [hsum_cancel, mul_zero, zero_add]
    have hmul := congrArg ((Real.sqrt 5 : ℂ) * ·) hadd
    rw [← mul_assoc, mul_one_div_cancel hsqrt5_ne, one_mul] at hmul
    exact hmul.symm
  have hsum_g0 : 2 * ∑ p' ∈ Finset.range 5, g1_k 2 p' 0 I =
      (Real.sqrt 5 : ℂ) * (g1_k 2 0 0 I + g1_k 2 0 1 I + g1_k 2 0 2 I) := by
    have hcombine :
        (∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I - g1_k 2 p' 2 I)) +
          ∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + g1_k 2 p' 2 I) =
          2 * ∑ p' ∈ Finset.range 5, g1_k 2 p' 0 I := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ ↦ by ring
    linear_combination -hcombine + heq1 + heq23
  intro h5eq
  rw [h5eq] at hsum_g0
  have h10 : ((10 - Real.sqrt 5 : ℝ) : ℂ) * g1_k 2 0 0 I =
      (Real.sqrt 5 : ℂ) * (g1_k 2 0 1 I + g1_k 2 0 2 I) := by
    push_cast
    linear_combination hsum_g0
  have hnorm := congrArg (‖·‖) h10
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hnorm
  have hsq5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_of_pos (by linarith), abs_of_pos hsq5_pos] at hnorm
  have htri := norm_add_le (g1_k 2 0 1 I) (g1_k 2 0 2 I)
  have hgt : 2 * Real.sqrt 5 < 10 - Real.sqrt 5 := by linarith
  have h0_pos : 0 < ‖g1_k 2 0 0 I‖ := by
    have := g1_m2_p0_ineq
    have h1 := norm_nonneg (g1_k 2 0 1 I)
    have h2 := norm_nonneg (g1_k 2 0 2 I)
    linarith
  nlinarith [g1_m2_p0_ineq]

/-- **Counterexample for Proposition 9.3(1)(i)** (`\label{m1:prop:2022-924a}`, `main.tex`
line 4819): at $m = 2, p = 0, j = 1, \tau = i$, replacing $g_0^{(1)[m,p']\,\ast}(\tau)$ by the
printed $g_0^{(1)[m,p]\,\ast}(\tau)$ inside the $p'$-sum falsifies the $S$-transformation. -/
theorem errata_prop_9_3_part1_i_counterexample :
    let m : ℕ := 2
    let p : ℕ := 0
    let j : ℕ := 1
    let τ : ℂ := I
    g1_k m p j (-1 / τ) ≠
      (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * p * p' / (2 * m + 1)) * Complex.cos (π * j * k / m) *
            g1_k m p' k τ) +
        (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g1_k m p 0 τ + (-1 : ℂ) ^ j * g1_k m p' m τ)) := by
  dsimp only
  intro hbad
  have htrue := prop_9_3_part1_i (m := 2) (by omega) (p := 0) (j := 1) (by omega) one_pos
    (by omega) im_I_pos
  have hdiff :
      ((-I * I) / (Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1 / 2)) : ℂ)) *
        ((∑ p' ∈ Finset.range 5, g1_k 2 p' 0 I) - (5 : ℂ) * g1_k 2 0 0 I) = 0 := by
    have h5sum : (∑ p' ∈ Finset.range 5, (g1_k 2 0 0 I + (-1 : ℂ) ^ 1 * g1_k 2 p' 2 I)) -
        (∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + (-1 : ℂ) ^ 1 * g1_k 2 p' 2 I)) =
        (5 : ℂ) * g1_k 2 0 0 I - ∑ p' ∈ Finset.range 5, g1_k 2 p' 0 I := by
      rw [← Finset.sum_sub_distrib]
      simp only [add_sub_add_right_eq_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul]
      at htrue hbad
    have hsub :
        ((-I * I) / (Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1 / 2)) : ℂ)) *
          ((∑ p' ∈ Finset.range 5, (g1_k 2 p' 0 I + (-1 : ℂ) ^ 1 * g1_k 2 p' 2 I)) -
            ∑ p' ∈ Finset.range 5, (g1_k 2 0 0 I + (-1 : ℂ) ^ 1 * g1_k 2 p' 2 I)) = 0 := by
      linear_combination hbad - htrue
    linear_combination hsub +
      ((-I * I) / (Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1 / 2)) : ℂ)) * h5sum
  have hfac : (-I * I) / (Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1 / 2)) : ℂ) ≠ 0 := by
    rw [neg_mul, I_mul_I, neg_neg]
    refine div_ne_zero one_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (2 : ℕ) * ((2 : ℕ) + 1 / 2))).ne'
  exact g1_m2_p0_sum_ne_five_mul (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfac))

/-- **Counterexample for Proposition 10.1(1)(i)** (`\label{m1:prop:2022-924c}`, `main.tex` line
5483): at $m = 2, p = 0, j = 1, \tau = i$, replacing $g_0^{[m,p']\,\ast}(\tau)$ by the printed
$g_0^{[m,p]\,\ast}(\tau)$ inside the $p'$-sum falsifies the $S$-transformation. -/
theorem errata_prop_10_1_part1_i_counterexample :
    let m : ℕ := 2
    let p : ℕ := 0
    let j : ℕ := 1
    let τ : ℂ := I
    g_j m p j (-1 / τ) ≠
      (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * p * p' / (2 * m + 1)) * Complex.cos (π * j * k / m) *
            g_j m p' k τ) +
        (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g_j m p 0 τ + (-1 : ℂ) ^ j * g_j m p' m τ)) := by
  simpa only [g_j_def] using errata_prop_9_3_part1_i_counterexample

/-! ### Item 8: Inclusive $-p \le r \le p$ vs. strict $-p < r < p$ in Proposition 9.4 -/

/-- **Counterexample for Proposition 9.4(1)(iii)** (`\label{m1:prop:2022-924b}`, `main.tex` line
5344): at $m = 1, p = 1, \tau = i$, replacing $-p < r < p$ by the printed $-p \le r \le p$ adds
the extra endpoints $r = \pm 1$, shifting the right-hand side by
$2 e^{-2\pi} \theta_{\frac72, \frac32}^{(-)}(i, 0) \neq 0$. -/
theorem errata_prop_9_4_part1_iii_counterexample :
    let m : ℕ := 1
    let p : ℕ := 1
    let τ : ℂ := I
    2 * g1_k m p m τ ≠
      -2 * (-1 : ℂ) ^ m * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2)))) -
        (-1 : ℂ) ^ m * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Icc (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)) := by
  dsimp only
  intro hbad
  have htrue := prop_9_4_part1_iii (m := 1) one_pos 1 I
  have hIoo : Finset.Ioo (-(1 : ℕ) : ℤ) (1 : ℕ) = {0} := by decide
  have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIoo, Finset.sum_singleton] at htrue
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    at hbad
  have hdiff :
      thetaMinus (7 / 2) (3 / 2) I 0 * (2 * cexp (2 * π * I * I * (-1))) = 0 := by
    simp only [Nat.cast_one, pow_one, neg_one_mul, Int.cast_neg, Int.cast_one, Int.cast_zero,
      neg_sq, one_pow, mul_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at htrue hbad
    rw [show (2 : ℝ) + 3 / 2 = 7 / 2 by norm_num] at htrue hbad
    linear_combination htrue - hbad
  exact mul_ne_zero thetaMinus_seven_halves_three_halves_I_ne_zero
    (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hdiff

/-- **Counterexample for Proposition 9.4(2)(iii)** (`\label{m1:prop:2022-924b}`, `main.tex` line
5424): at $m = 1, p = 1, \tau = i$, replacing $-p < r < p$ by the printed $-p \le r \le p$ adds
the extra endpoints $r = \pm 1$, shifting the right-hand side by
$2 e^{-2\pi} \theta_{\frac72, \frac32}^{(-)}(i, 0) \neq 0$. -/
theorem errata_prop_9_4_part2_iii_counterexample :
    let m : ℕ := 1
    let p : ℕ := 1
    let τ : ℂ := I
    2 * g2_k m p m τ ≠
      -2 * (-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2)))) -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Icc (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)) := by
  dsimp only
  intro hbad
  have htrue := prop_9_4_part2_iii (m := 1) one_pos 1 I
  have hIoo : Finset.Ioo (-(1 : ℕ) : ℤ) (1 : ℕ) = {0} := by decide
  have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIoo, Finset.sum_singleton] at htrue
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    at hbad
  have hdiff :
      thetaMinus (7 / 2) (3 / 2) I 0 * (2 * cexp (2 * π * I * I * (-1))) = 0 := by
    simp only [Nat.cast_one, pow_one, neg_one_mul, Int.cast_neg, Int.cast_one, Int.cast_zero,
      neg_sq, one_pow, mul_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at htrue hbad
    rw [show (2 : ℝ) + 3 / 2 = 7 / 2 by norm_num] at htrue hbad
    linear_combination htrue - hbad
  exact mul_ne_zero thetaMinus_seven_halves_three_halves_I_ne_zero
    (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hdiff

end Papers.arxiv_2210_02280
