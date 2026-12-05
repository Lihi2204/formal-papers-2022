module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2212_09852.ChristoffelTree
public import Papers.arxiv_2212_09852.QMarkoffPolynomials

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Evaluation at $\zeta_6 = \exp(i\pi / 3)$ and $q$-Markoff Injectivity on Christoffel Words

This module formalizes under standard Lean axioms the specialization bridge at $q = 1$ and the
complete proof of Theorem 1.2 from Sébastien Labbé, Mélodie Lapointe, and
Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds*
(`arXiv:2212.09852v4`, `qmarkoff.tex`, Section 1 lines 129–137,
170–198 and Section 2 lines 215–515).

Evaluating the $q$-Markoff matrix morphism $\mu_q(w)$ at the primitive sixth root of unity
$\zeta_6 = \exp(2\pi i / 6) = \exp(i\pi / 3)$ collapses the $(1, 2)$-entry to
$\mu_{\zeta_6}(w)_{12} = \zeta_6^{|w| + |w|_{\mathtt{1}}}(|w| - (|w| + |w|_{\mathtt{1}})\zeta_6)$
(Lemma 2.1). Partitioning $\mathbb{C} \setminus \{0\}$ into six half-open angular cones of aperture
$\pi / 3$ (Lemma 2.2) recovers both letter counts $(|w|_{\mathtt{0}}, |w|_{\mathtt{1}})$ from
$\mu_{\zeta_6}(w)_{12}$ for every word $w \in \{\mathtt{0}, \mathtt{1}\}^*$ (Proposition 2.3).
Combined with letter-count determination of Christoffel words via the Stern–Brocot tree, this
establishes injectivity of $w \mapsto \mu_{\zeta_6}(w)_{12}$, $w \mapsto \mu_q(w)_{12} \in
\mathbb{Z}[q^{\pm 1}]$, and $w \mapsto \mu_X(w)_{12} \in \mathbb{Z}[X]$ on the set of all
Christoffel words (Theorem 1.2).

## Main declarations

- **Specialization bridge at $q = 1$**:
  `qMu_one_eq_mu`, `eval_one_polyMu_eq_mu`, `eval_one_polyMu12_eq_mu_12`,
  `isMarkoffNumber_eval_one_polyMu12`, `bijOn_mu_12_iff_markoffInjectivityConjecture`.
- **Primitive roots of unity $\zeta_k = \exp(2\pi i / k)$ and cyclotomic arithmetic at $k = 6$**:
  `zeta`, `zeta_def`, `zetaUnit`, `zetaUnit_def`, `val_zetaUnit`, `zeta_ne_zero`, `norm_zeta`,
  `zeta_pow_self`, `zeta_one`, `zeta_two`, `zeta_four`, `zeta_six_eq_exp`, `re_zeta_six`,
  `im_zeta_six`, `zeta_six_sq`, `zeta_six_cube`, `zeta_six_pow_six`,
  `eq_zero_of_add_mul_zeta_six_eq_zero`.
- **Closed form of $\mu_{\zeta_6}(w)$ (Lemma 2.1)**:
  `qMu_zeta_six`, `qMu_zeta_six_12`, `qMu_zeta_six_12_example_011`.
- **Six-cone partition of $\mathbb{C} \setminus \{0\}$ (Lemma 2.2)**:
  `sixCone`, `sixCone_def`, `mem_sixCone_iff`, `qMu_zeta_six_12_mem_sixCone`,
  `eq_nil_iff_qMu_zeta_six_12_eq_zero`, `mod_six_eq_of_mem_sixCone`.
- **Recovery of letter occurrences at $q = \zeta_6$ (Proposition 2.3)**:
  `counts_eq_of_qMu_zeta_six_12_eq`.
- **$q$-Markoff injectivity on Christoffel words (Theorem 1.2)**:
  `injOn_qMu_zeta_six_12_christoffel`, `injOn_laurentMu12_christoffel`,
  `injOn_polyMu12_christoffel`, `laurentMu12_00101_ne_01011`.

## Source correspondence

- `qmarkoff.tex`, Section 1 (lines 129–137, 170–176):
  equivalence between bijectivity of $w \mapsto \mu(w)_{12}$ from Christoffel words onto Markoff
  numbers and the Markoff Injectivity Conjecture, $\mu_1(w) = \mu(w)$, and Markoff-number
  specialization of $\mu_q(w)_{12}$ at $q = 1$ for Christoffel words —
  `bijOn_mu_12_iff_markoffInjectivityConjecture`, `qMu_one_eq_mu`,
  `eval_one_polyMu_eq_mu`, `eval_one_polyMu12_eq_mu_12`, `isMarkoffNumber_eval_one_polyMu12`.
- `qmarkoff.tex`, Section 1 (`\label{thm:main}`, lines 196–198)
  and Section 2 (lines 495–515): Theorem 1.2 and $\zeta_6$-specialization
  injectivity on Christoffel words — `injOn_laurentMu12_christoffel`,
  `injOn_polyMu12_christoffel`, `injOn_qMu_zeta_six_12_christoffel`,
  `laurentMu12_00101_ne_01011`.
- `qmarkoff.tex`, Section 2 (lines 215–245, 314–318, 361):
  definition of $\zeta_k = \exp(2\pi i / k)$, Lemma 2.1 (`\label{lem:mu_q_evaluated_at_q6}`,
  lines 223–245; Eq. `\label{e:mu-q6}`, lines 226–244), Eq. `\label{eq:mu-q6-12}`
  (lines 314–318), and Figure 1 example on $\mathtt{011}$ (line 361, supplying the omitted
  $(1, 2)$-entry subscript and $q = \zeta_6$ specialization) —
  `zeta`, `zetaUnit`, `qMu_zeta_six`, `qMu_zeta_six_12`, `qMu_zeta_six_12_example_011`.
- `qmarkoff.tex`, Section 2 (lines 368–484):
  Lemma 2.2 (`\label{lem:6-cones-complex-plane}`, lines 368–383) and Proposition 2.3
  (`\label{prop:recover-number-occ-letters}`, lines 431–484, using the upper angle bound
  $(|w| + |w|_{\mathtt{1}} + 5)\frac{\pi}{3}$ for $\mu_{\zeta_6}(w)_{12}$ on line 457) —
  `sixCone`, `qMu_zeta_six_12_mem_sixCone`, `eq_nil_iff_qMu_zeta_six_12_eq_zero`,
  `mod_six_eq_of_mem_sixCone`, `counts_eq_of_qMu_zeta_six_12_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Specialization Bridge at $q = 1$ -/

private lemma qMuGen_one_eq_muGen (b : Bool) : qMuGen (1 : ℤ) b = muGen b := by
  cases b
  · rw [qMuGen_one_false, muGen_false]
  · rw [qMuGen_one_true, muGen_true]

/-- Specializing the $q$-Markoff matrix product $\mu_q(w)$ at $q = 1 \in \mathbb{Z}$ recovers the
classical Markoff matrix product $\mu(w)$ for every binary word
$w \in \{\mathtt{0}, \mathtt{1}\}^*$. -/
theorem qMu_one_eq_mu (w : List Bool) : qMu (1 : ℤ) w = mu w := by
  induction w with
  | nil => rw [qMu_nil, mu_nil]
  | cons b w ih => rw [qMu_cons, mu_cons, qMuGen_one_eq_muGen, ih]

/-- Evaluating any matrix entry $\mu_X(w)_{ij} \in \mathbb{Z}[X]$ at $X = 1$ recovers the classical
Markoff matrix entry $\mu(w)_{ij}$. -/
theorem eval_one_polyMu_eq_mu (w : List Bool) (i j : Fin 2) :
    (polyMu w i j).eval 1 = mu w i j := by
  rw [eval_one_polyMu, qMu_one_eq_mu]

/-- Evaluating the upper-right polynomial $\mu_X(w)_{12} \in \mathbb{Z}[X]$ at $X = 1$ recovers
$\mu(w)_{12}$. -/
theorem eval_one_polyMu12_eq_mu_12 (w : List Bool) :
    (polyMu12 w).eval 1 = mu w 0 1 := by
  rw [eval_one_polyMu12, qMu_one_eq_mu]

/-- For every Christoffel word $w$, evaluating $\mu_X(w)_{12}$ at $X = 1$ yields a Markoff number.
-/
theorem isMarkoffNumber_eval_one_polyMu12 {w : List Bool} (hw : IsChristoffelWord w) :
    TauCeti.IsMarkoffNumber ((polyMu12 w).eval 1) := by
  rw [eval_one_polyMu12_eq_mu_12]
  exact isMarkoffNumber_mu_12 hw

/-- The classical $(1, 2)$-entry map $w \mapsto \mu(w)_{12}$ restricts to a bijection between the
set of Christoffel words and the set of Markoff numbers if and only if
`MarkoffInjectivityConjecture` holds. -/
theorem bijOn_mu_12_iff_markoffInjectivityConjecture :
    Set.BijOn (fun w ↦ mu w 0 1) {w | IsChristoffelWord w} {m | TauCeti.IsMarkoffNumber m} ↔
      MarkoffInjectivityConjecture := by
  rw [markoffInjectivityConjecture_iff]
  refine ⟨fun h ↦ h.injOn, fun hinj ↦ ⟨fun w hw ↦ isMarkoffNumber_mu_12 hw, hinj, ?_⟩⟩
  intro m hm
  exact isMarkoffNumber_iff_exists_christoffelWord.mp hm

/-! ### 2. Primitive Roots of Unity $\zeta_k = \exp(2\pi i / k)$ and $\zeta_6 = \exp(i\pi / 3)$ -/

/-- The complex primitive $k$-th root of unity $\zeta_k = \exp(2\pi i / k) \in \mathbb{C}$ for
$k \ge 1$. -/
noncomputable def zeta (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))

theorem zeta_def (k : ℕ) :
    zeta k = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) := by
  rfl

/-- Every $\zeta_k$ is nonzero in $\mathbb{C}$. -/
@[simp]
theorem zeta_ne_zero (k : ℕ) : zeta k ≠ 0 := by
  rw [zeta_def]
  exact Complex.exp_ne_zero _

/-- The root of unity $\zeta_k$ bundled as a unit in $\mathbb{C}^\times$, suitable for evaluating
Laurent polynomials in $\mathbb{Z}[q^{\pm 1}]$ via `evalLaurentUnit`. -/
noncomputable def zetaUnit (k : ℕ) : ℂˣ :=
  Units.mk0 (zeta k) (zeta_ne_zero k)

theorem zetaUnit_def (k : ℕ) :
    zetaUnit k = Units.mk0 (zeta k) (zeta_ne_zero k) := by
  rfl

@[simp, grind =]
theorem val_zetaUnit (k : ℕ) : ((zetaUnit k : ℂˣ) : ℂ) = zeta k := by
  rfl

/-- Every $\zeta_k$ lies on the complex unit circle: $\|\zeta_k\| = 1$. -/
@[simp, grind =]
theorem norm_zeta (k : ℕ) : ‖zeta k‖ = 1 := by
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / (k : ℂ) =
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [zeta_def, hexp, Complex.norm_exp_ofReal_mul_I]

/-- For every nonzero $k \in \mathbb{N}$, $\zeta_k^k = 1$. -/
theorem zeta_pow_self {k : ℕ} (hk : k ≠ 0) : zeta k ^ k = 1 := by
  rw [zeta_def, ← Complex.exp_nat_mul]
  have hmul : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)
  rw [hmul, Complex.exp_two_pi_mul_I]

@[simp, grind =]
theorem zeta_one : zeta 1 = 1 :=
  pow_one (zeta 1) ▸ zeta_pow_self one_ne_zero

@[simp, grind =]
theorem zeta_two : zeta 2 = -1 := by
  rw [zeta_def]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_mul_I]

@[simp, grind =]
theorem zeta_four : zeta 4 = Complex.I := by
  rw [zeta_def]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_div_two_mul_I]

/-- Simplified exponential representation $\zeta_6 = \exp(\pi i / 3)$. -/
theorem zeta_six_eq_exp : zeta 6 = Complex.exp ((Real.pi : ℂ) * Complex.I / 3) := by
  rw [zeta_def]
  congr 1
  push_cast
  ring

private lemma zeta_six_eq_cos_add_sin :
    zeta 6 = (Real.cos (Real.pi / 3) : ℂ) + (Real.sin (Real.pi / 3) : ℂ) * Complex.I := by
  rw [zeta_six_eq_exp]
  have hexp : (Real.pi : ℂ) * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I]

/-- The real part of $\zeta_6$ equals $1 / 2$. -/
@[simp, grind =]
theorem re_zeta_six : (zeta 6).re = 1 / 2 := by
  rw [zeta_six_eq_cos_add_sin]
  simp [Real.cos_pi_div_three]

/-- The imaginary part of $\zeta_6$ equals $\sqrt{3} / 2$. -/
@[simp, grind =]
theorem im_zeta_six : (zeta 6).im = Real.sqrt 3 / 2 := by
  rw [zeta_six_eq_cos_add_sin]
  simp [Real.sin_pi_div_three]

/-- Minimal cyclotomic relation $\zeta_6^2 = \zeta_6 - 1$ of the sixth cyclotomic polynomial
$\Phi_6(q) = q^2 - q + 1$. -/
theorem zeta_six_sq : zeta 6 ^ 2 = zeta 6 - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re, re_zeta_six, im_zeta_six]
    linarith
  · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im, re_zeta_six, im_zeta_six]
    ring

/-- Half-period relation $\zeta_6^3 = -1$. -/
theorem zeta_six_cube : zeta 6 ^ 3 = -1 := by
  calc
    zeta 6 ^ 3 = zeta 6 ^ 2 * zeta 6 := by ring
    _ = (zeta 6 - 1) * zeta 6 := by rw [zeta_six_sq]
    _ = zeta 6 ^ 2 - zeta 6 := by ring
    _ = (zeta 6 - 1) - zeta 6 := by rw [zeta_six_sq]
    _ = -1 := by ring

/-- Full-period relation $\zeta_6^6 = 1$. -/
theorem zeta_six_pow_six : zeta 6 ^ 6 = 1 :=
  zeta_pow_self (by decide)

/-- $\mathbb{R}$-linear independence of $\{1, \zeta_6\}$ in $\mathbb{C}$: if $a + b\zeta_6 = 0$ for
$a, b \in \mathbb{R}$, then $a = 0$ and $b = 0$. -/
theorem eq_zero_of_add_mul_zeta_six_eq_zero {a b : ℝ}
    (h : (a : ℂ) + (b : ℂ) * zeta 6 = 0) : a = 0 ∧ b = 0 := by
  have him : b * (Real.sqrt 3 / 2) = 0 := by
    simpa [im_zeta_six] using congrArg Complex.im h
  have hsqrt_ne : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hb : b = 0 := (mul_eq_zero.mp him).resolve_right hsqrt_ne
  subst hb
  have ha : a = 0 := by simpa using congrArg Complex.re h
  exact ⟨ha, rfl⟩

/-! ### 3. Closed Form of $\mu_{\zeta_6}(w)$ (Lemma 2.1) -/

private lemma qMuGen_zeta_six_false :
    qMuGen (zeta 6) false = Matrix.of ![![2 * zeta 6 - 1, 1], ![zeta 6, 1]] := by
  rw [qMuGen_false]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [zeta_six_sq]; ring
  · simp
  · simp
  · simp

private lemma qMuGen_zeta_six_true :
    qMuGen (zeta 6) true =
      Matrix.of ![![2 * zeta 6 - 3, 1 + zeta 6], ![2 * zeta 6 - 1, 1]] := by
  have h4 : zeta 6 ^ 4 = -zeta 6 := by
    calc
      zeta 6 ^ 4 = zeta 6 ^ 3 * zeta 6 := by ring
      _ = -zeta 6 := by rw [zeta_six_cube]; ring
  rw [qMuGen_true]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [zeta_six_sq, zeta_six_cube, h4]; ring
  · simp
  · simp [zeta_six_sq]; ring
  · simp

/-- Closed-form matrix expression for $\mu_{\zeta_6}(w)$ in terms of $\zeta_6$, the word length
$|w|$, and the number of $\mathtt{1}$'s $|w|_{\mathtt{1}}$ (`countOne w`). -/
theorem qMu_zeta_six (w : List Bool) :
    qMu (zeta 6) w =
      zeta 6 ^ (w.length + countOne w) •
        (zeta 6 • Matrix.of ![![(w.length : ℂ), -((w.length : ℂ)) - (countOne w : ℂ)],
            ![-((countOne w : ℂ)), -((w.length : ℂ))]] +
          Matrix.of ![![(countOne w : ℂ), (w.length : ℂ)],
            ![(w.length : ℂ) + (countOne w : ℂ), -((countOne w : ℂ))]] +
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qMu_nil]
  | cons b w ih =>
    rw [qMu_cons, ih, mul_smul_comm]
    cases b
    · have hcnt : countOne (false :: w) = countOne w := by simp [countOne_cons]
      have hpow : zeta 6 ^ ((false :: w).length + countOne (false :: w)) =
          zeta 6 ^ (w.length + countOne w) * zeta 6 := by
        rw [List.length_cons, hcnt, show w.length + 1 + countOne w = (w.length + countOne w) + 1 by
          omega, pow_succ]
      rw [hpow, mul_smul, qMuGen_zeta_six_false, List.length_cons, hcnt]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Nat.cast_add, Nat.cast_one, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, zero_ne_one,
          one_ne_zero, smul_eq_mul]
         ring_nf
         rw [zeta_six_sq]
         ring)
    · have hcnt : countOne (true :: w) = countOne w + 1 := by simp [countOne_cons]
      have hpow : zeta 6 ^ ((true :: w).length + countOne (true :: w)) =
          zeta 6 ^ (w.length + countOne w) * zeta 6 ^ 2 := by
        rw [List.length_cons, hcnt, show w.length + 1 + (countOne w + 1) =
          (w.length + countOne w) + 2 by omega, pow_add]
      rw [hpow, mul_smul, qMuGen_zeta_six_true, List.length_cons, hcnt]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Nat.cast_add, Nat.cast_one, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, zero_ne_one,
          one_ne_zero, smul_eq_mul]
         ring_nf
         rw [zeta_six_cube, zeta_six_sq]
         ring)

/-- For every binary word $w \in \{\mathtt{0}, \mathtt{1}\}^*$, the upper-right entry of
$\mu_{\zeta_6}(w)$ equals
$\zeta_6^{|w| + |w|_{\mathtt{1}}}(|w| - (|w| + |w|_{\mathtt{1}})\zeta_6)$. -/
theorem qMu_zeta_six_12 (w : List Bool) :
    qMu (zeta 6) w 0 1 =
      zeta 6 ^ (w.length + countOne w) *
        ((w.length : ℂ) - ((w.length + countOne w : ℕ) : ℂ) * zeta 6) := by
  rw [qMu_zeta_six]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul,
    Nat.cast_add]
  ring

/-- For the binary word $w = \mathtt{011}$,
$\mu_{\zeta_6}(\mathtt{011})_{12} = \zeta_6^5(3 - 5\zeta_6) = 3\zeta_6^5 - 5$. -/
theorem qMu_zeta_six_12_example_011 :
    qMu (zeta 6) [false, true, true] 0 1 = 3 * zeta 6 ^ 5 - 5 := by
  have hcnt : countOne [false, true, true] = 2 := by
    simp [countOne_cons, countOne_nil]
  rw [qMu_zeta_six_12, hcnt]
  simp only [List.length_cons, List.length_nil]
  calc
    zeta 6 ^ (3 + 2) * (((3 : ℕ) : ℂ) - ((3 + 2 : ℕ) : ℂ) * zeta 6)
      = 3 * zeta 6 ^ 5 - 5 * zeta 6 ^ 6 := by push_cast; ring
    _ = 3 * zeta 6 ^ 5 - 5 := by rw [zeta_six_pow_six]; ring

/-! ### 4. Six-Cone Partition of $\mathbb{C} \setminus \{0\}$ (Lemma 2.2) -/

/-- Half-open angular cone sector
$\{\rho e^{i\theta} \mid \rho > 0,\; (n + 4)\frac{\pi}{3} < \theta \le (n + 5)\frac{\pi}{3}\}
\subseteq \mathbb{C} \setminus \{0\}$ indexed by $n \in \mathbb{N}$. -/
def sixCone (n : ℕ) : Set ℂ :=
  {z : ℂ | ∃ ρ : ℝ, ∃ θ : ℝ, 0 < ρ ∧
    (n + 4 : ℝ) * (Real.pi / 3) < θ ∧ θ ≤ (n + 5 : ℝ) * (Real.pi / 3) ∧
    z = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

theorem sixCone_def (n : ℕ) :
    sixCone n =
      {z : ℂ | ∃ ρ : ℝ, ∃ θ : ℝ, 0 < ρ ∧
        (n + 4 : ℝ) * (Real.pi / 3) < θ ∧ θ ≤ (n + 5 : ℝ) * (Real.pi / 3) ∧
        z = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by
  rfl

@[simp, grind =]
theorem mem_sixCone_iff {n : ℕ} {z : ℂ} :
    z ∈ sixCone n ↔
      ∃ ρ : ℝ, ∃ θ : ℝ, 0 < ρ ∧
        (n + 4 : ℝ) * (Real.pi / 3) < θ ∧ θ ≤ (n + 5 : ℝ) * (Real.pi / 3) ∧
        z = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rfl

/-- Every complex number belonging to `sixCone n` is nonzero. -/
theorem ne_zero_of_mem_sixCone {n : ℕ} {z : ℂ} (hz : z ∈ sixCone n) : z ≠ 0 := by
  obtain ⟨ρ, θ, hρ, _, _, rfl⟩ := hz
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)

/-- For every nonempty binary word $w \in \{\mathtt{0}, \mathtt{1}\}^* \setminus \{\varepsilon\}$,
$\mu_{\zeta_6}(w)_{12}$ lies in `sixCone (w.length + countOne w)`. -/
theorem qMu_zeta_six_12_mem_sixCone {w : List Bool} (hw : w ≠ []) :
    qMu (zeta 6) w 0 1 ∈ sixCone (w.length + countOne w) := by
  set n : ℕ := w.length + countOne w
  set L : ℝ := (w.length : ℝ)
  set M : ℝ := (n : ℝ)
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hw
  have hL_pos : 0 < L := Nat.cast_pos.mpr hlen_pos
  have hM_eq : M = L + (countOne w : ℝ) := by simp [M, n, L]
  have hLM : L ≤ M := by
    rw [hM_eq]
    linarith [Nat.cast_nonneg (α := ℝ) (countOne w)]
  have hM_le_two_L : M ≤ 2 * L := by
    have hsum := length_eq_countZero_add_countOne w
    have hsum_r : L = (countZero w : ℝ) + (countOne w : ℝ) := by
      dsimp only [L]
      exact_mod_cast hsum
    linarith [Nat.cast_nonneg (α := ℝ) (countZero w)]
  have hM_pos : 0 < M := lt_of_lt_of_le hL_pos hLM
  set z₀ : ℂ := (L : ℂ) - (M : ℂ) * zeta 6
  have hz₀_re : z₀.re = L - M / 2 := by
    simp only [z₀, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      re_zeta_six, zero_mul, sub_zero]
    ring
  have hz₀_im : z₀.im = -(M * (Real.sqrt 3 / 2)) := by
    simp only [z₀, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      im_zeta_six, zero_mul, add_zero, zero_sub]
  have hz₀_im_neg : z₀.im < 0 := by
    rw [hz₀_im]
    linarith [mul_pos hM_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_im_neg
  set ρ : ℝ := ‖z₀‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hz₀_ne
  have hρ_sq : ρ ^ 2 = L ^ 2 - L * M + M ^ 2 := by
    have hsq : ρ ^ 2 = z₀.re * z₀.re + z₀.im * z₀.im := by
      calc
        ρ ^ 2 = Complex.normSq z₀ := Complex.sq_norm z₀
        _ = z₀.re * z₀.re + z₀.im * z₀.im := Complex.normSq_apply z₀
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [hsq, hz₀_re, hz₀_im]
    nlinarith [h3]
  have harg_neg : z₀.arg < 0 := Complex.arg_neg_iff.mpr hz₀_im_neg
  have harg_gt : -Real.pi < z₀.arg := Complex.neg_pi_lt_arg z₀
  have hmem_arg : -z₀.arg ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem_p3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hmem_2p3 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos_val : Real.cos (-z₀.arg) = (L - M / 2) / ρ := by
    rw [Real.cos_neg, Complex.cos_arg hz₀_ne, hz₀_re]
  have hcos_le : Real.cos (-z₀.arg) ≤ Real.cos (Real.pi / 3) := by
    rw [hcos_val, Real.cos_pi_div_three, div_le_iff₀ hρ_pos]
    nlinarith [hρ_sq]
  have hcos_lt : Real.cos (2 * Real.pi / 3) < Real.cos (-z₀.arg) := by
    have hcos_2p3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hre_nonneg : 0 ≤ (L - M / 2) / ρ := div_nonneg (by linarith) hρ_pos.le
    rw [hcos_2p3, hcos_val]
    linarith
  have h_p3_le : Real.pi / 3 ≤ -z₀.arg := by
    rcases lt_or_ge (-z₀.arg) (Real.pi / 3) with hlt | hge
    · linarith [Real.strictAntiOn_cos hmem_arg hmem_p3 hlt]
    · exact hge
  have h_lt_2p3 : -z₀.arg < 2 * Real.pi / 3 := by
    rcases lt_or_ge (-z₀.arg) (2 * Real.pi / 3) with hlt | hge
    · exact hlt
    · linarith [Real.strictAntiOn_cos.antitoneOn hmem_2p3 hmem_arg hge]
  refine ⟨ρ, z₀.arg + 2 * Real.pi + M * (Real.pi / 3), hρ_pos, ?_, ?_, ?_⟩
  · dsimp only [M]
    linarith
  · dsimp only [M]
    linarith
  · have hexp_split :
        ((z₀.arg + 2 * Real.pi + M * (Real.pi / 3) : ℝ) : ℂ) * Complex.I =
          (z₀.arg : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I +
            (n : ℂ) * ((Real.pi : ℂ) * Complex.I / 3) := by
      dsimp only [M]
      push_cast
      ring
    have hz₀_eq : ((w.length : ℂ) - (n : ℂ) * zeta 6) = z₀ := by
      simp [z₀, L, M]
    rw [qMu_zeta_six_12, hz₀_eq, hexp_split, Complex.exp_add, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one, Complex.exp_nat_mul, ← zeta_six_eq_exp, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I, mul_comm]

/-- A binary word $w$ is empty if and only if $\mu_{\zeta_6}(w)_{12} = 0$. -/
theorem eq_nil_iff_qMu_zeta_six_12_eq_zero (w : List Bool) :
    w = [] ↔ qMu (zeta 6) w 0 1 = 0 := by
  constructor
  · rintro rfl
    simp [qMu_nil]
  · intro h0
    by_contra hw
    exact ne_zero_of_mem_sixCone (qMu_zeta_six_12_mem_sixCone hw) h0

/-- Pairwise disjointness modulo $6$ of the cones `sixCone`: if a complex number $z$ belongs to both
`sixCone m` and `sixCone n`, then $m \equiv n \pmod{6}$. -/
theorem mod_six_eq_of_mem_sixCone {z : ℂ} {m n : ℕ}
    (hm : z ∈ sixCone m) (hn : z ∈ sixCone n) : m % 6 = n % 6 := by
  obtain ⟨ρ₁, θ₁, hρ₁, hθ₁_lo, hθ₁_hi, hz₁⟩ := hm
  obtain ⟨ρ₂, θ₂, hρ₂, hθ₂_lo, hθ₂_hi, hz₂⟩ := hn
  have hnorm₁ : ‖z‖ = ρ₁ := by
    rw [hz₁, norm_mul, Complex.norm_of_nonneg hρ₁.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm₂ : ‖z‖ = ρ₂ := by
    rw [hz₂, norm_mul, Complex.norm_of_nonneg hρ₂.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hρ_eq : ρ₁ = ρ₂ := hnorm₁.symm.trans hnorm₂
  have hexp_eq : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ₂.ne')
    rw [← hz₂, hz₁, hρ_eq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hθ_c : (θ₁ : ℂ) = ((θ₂ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]
    push_cast
    ring
  have hθ_diff : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
    have hθ_r : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hθ_c
    linarith
  have hpi3 : 0 < Real.pi / 3 := by positivity
  have hlo_mul : ((m : ℝ) - (n : ℝ) - 1) * (Real.pi / 3) < (6 * (k : ℝ)) * (Real.pi / 3) := by
    linarith
  have hhi_mul : (6 * (k : ℝ)) * (Real.pi / 3) < ((m : ℝ) - (n : ℝ) + 1) * (Real.pi / 3) := by
    linarith
  have hlo_r : 6 * (k : ℝ) - 1 < (m : ℝ) - (n : ℝ) := by nlinarith
  have hhi_r : (m : ℝ) - (n : ℝ) < 6 * (k : ℝ) + 1 := by nlinarith
  have hlo_z : 6 * k - 1 < (m : ℤ) - (n : ℤ) := by
    exact_mod_cast (show ((6 * k - 1 : ℤ) : ℝ) < (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) by
      push_cast; linarith)
  have hhi_z : (m : ℤ) - (n : ℤ) < 6 * k + 1 := by
    exact_mod_cast (show (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) < ((6 * k + 1 : ℤ) : ℝ) by
      push_cast; linarith)
  omega

/-! ### 5. Recovery of Letter Counts at $q = \zeta_6$ (Proposition 2.3) -/

private lemma zeta_six_pow_eq_mod_six (n : ℕ) : zeta 6 ^ n = zeta 6 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6]
  rw [pow_add, pow_mul, zeta_six_pow_six, one_pow, one_mul]

/-- If two binary words $w, w' \in \{\mathtt{0}, \mathtt{1}\}^*$ have the same evaluation
$\mu_{\zeta_6}(w)_{12} = \mu_{\zeta_6}(w')_{12}$, then $|w|_{\mathtt{0}} = |w'|_{\mathtt{0}}$ and
$|w|_{\mathtt{1}} = |w'|_{\mathtt{1}}$. -/
theorem counts_eq_of_qMu_zeta_six_12_eq {w w' : List Bool}
    (h : qMu (zeta 6) w 0 1 = qMu (zeta 6) w' 0 1) :
    countZero w = countZero w' ∧ countOne w = countOne w' := by
  by_cases hw : w = []
  · subst hw
    have hw' : w' = [] :=
      (eq_nil_iff_qMu_zeta_six_12_eq_zero w').mpr (h.symm.trans (by simp [qMu_nil]))
    subst hw'
    exact ⟨rfl, rfl⟩
  · have hw' : w' ≠ [] := fun hnil ↦
      hw ((eq_nil_iff_qMu_zeta_six_12_eq_zero w).mpr
        (h.trans ((eq_nil_iff_qMu_zeta_six_12_eq_zero w').mp hnil)))
    have hm : qMu (zeta 6) w 0 1 ∈ sixCone (w.length + countOne w) :=
      qMu_zeta_six_12_mem_sixCone hw
    have hn : qMu (zeta 6) w 0 1 ∈ sixCone (w'.length + countOne w') := by
      rw [h]
      exact qMu_zeta_six_12_mem_sixCone hw'
    have hmod : (w.length + countOne w) % 6 = (w'.length + countOne w') % 6 :=
      mod_six_eq_of_mem_sixCone hm hn
    have hpow : zeta 6 ^ (w.length + countOne w) = zeta 6 ^ (w'.length + countOne w') := by
      rw [zeta_six_pow_eq_mod_six (w.length + countOne w),
        zeta_six_pow_eq_mod_six (w'.length + countOne w'), hmod]
    have hpow_ne : zeta 6 ^ (w'.length + countOne w') ≠ 0 := pow_ne_zero _ (zeta_ne_zero 6)
    have hlin :
        (w.length : ℂ) - ((w.length + countOne w : ℕ) : ℂ) * zeta 6 =
          (w'.length : ℂ) - ((w'.length + countOne w' : ℕ) : ℂ) * zeta 6 := by
      apply mul_left_cancel₀ hpow_ne
      calc
        zeta 6 ^ (w'.length + countOne w') *
            ((w.length : ℂ) - ((w.length + countOne w : ℕ) : ℂ) * zeta 6)
          = zeta 6 ^ (w.length + countOne w) *
              ((w.length : ℂ) - ((w.length + countOne w : ℕ) : ℂ) * zeta 6) := by rw [hpow]
        _ = qMu (zeta 6) w 0 1 := (qMu_zeta_six_12 w).symm
        _ = qMu (zeta 6) w' 0 1 := h
        _ = zeta 6 ^ (w'.length + countOne w') *
              ((w'.length : ℂ) - ((w'.length + countOne w' : ℕ) : ℂ) * zeta 6) := qMu_zeta_six_12 w'
    have hcomb :
        (((w.length : ℝ) - (w'.length : ℝ) : ℝ) : ℂ) +
          ((((w'.length + countOne w' : ℕ) : ℝ) -
            ((w.length + countOne w : ℕ) : ℝ) : ℝ) : ℂ) * zeta 6 = 0 := by
      push_cast at hlin ⊢
      linear_combination hlin
    obtain ⟨ha, hb⟩ := eq_zero_of_add_mul_zeta_six_eq_zero hcomb
    have hlen_eq : w.length = w'.length := by
      exact_mod_cast (sub_eq_zero.mp ha)
    have hsum_eq : w.length + countOne w = w'.length + countOne w' := by
      exact_mod_cast (sub_eq_zero.mp hb).symm
    have hl₁ := length_eq_countZero_add_countOne w
    have hl₂ := length_eq_countZero_add_countOne w'
    omega

/-! ### 6. Main Theorem: $q$-Markoff Injectivity on Christoffel Words (Theorem 1.2) -/

/-- The specialized scalar evaluation $w \mapsto \mu_{\zeta_6}(w)_{12} \in \mathbb{C}$ is injective
on the set of all Christoffel words. -/
theorem injOn_qMu_zeta_six_12_christoffel :
    Set.InjOn (fun w ↦ qMu (zeta 6) w 0 1) {w | IsChristoffelWord w} := by
  intro w hw w' hw' h
  obtain ⟨h0, h1⟩ := counts_eq_of_qMu_zeta_six_12_eq h
  exact eq_of_isChristoffelWord_of_counts_eq hw hw' h0 h1

/-- The $q$-Markoff $(1, 2)$-entry map $w \mapsto \mu_q(w)_{12} \in \mathbb{Z}[q^{\pm 1}]$
(`laurentMu12`) is injective on the set of all Christoffel words. -/
theorem injOn_laurentMu12_christoffel :
    Set.InjOn laurentMu12 {w | IsChristoffelWord w} := by
  intro w hw w' hw' h
  apply injOn_qMu_zeta_six_12_christoffel hw hw'
  have heval := congrArg (evalLaurentUnit (zetaUnit 6)) h
  simpa [evalLaurentUnit_laurentMu12, val_zetaUnit] using heval

/-- The polynomial $(1, 2)$-entry map $w \mapsto \mu_X(w)_{12} \in \mathbb{Z}[X]$ (`polyMu12`) is
injective on the set of all Christoffel words. -/
theorem injOn_polyMu12_christoffel :
    Set.InjOn polyMu12 {w | IsChristoffelWord w} := by
  intro w hw w' hw' h
  exact injOn_laurentMu12_christoffel hw hw' ((laurentMu12_eq_iff_polyMu12_eq w w').mpr h)

/-- Concrete non-vacuity witness on two distinct Christoffel words of equal length $5$
($\mathtt{00101}$ and $\mathtt{01011}$): both belong to `{w | IsChristoffelWord w}` and have
distinct images under `laurentMu12`. -/
theorem laurentMu12_00101_ne_01011 :
    [false, false, true, false, true] ∈ {w | IsChristoffelWord w} ∧
      [false, true, false, true, true] ∈ {w | IsChristoffelWord w} ∧
      [false, false, true, false, true].length =
        [false, true, false, true, true].length ∧
      laurentMu12 [false, false, true, false, true] ≠
        laurentMu12 [false, true, false, true, true] :=
  ⟨isChristoffelWord_00101, isChristoffelWord_01011, rfl,
    injOn_laurentMu12_christoffel.ne isChristoffelWord_00101 isChristoffelWord_01011 (by decide)⟩

end Papers.arxiv_2212_09852
