module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Uysal, Ilker Inam, Engin Ozkan, "A
   Short Note on the Pell-Lucas-Eisenstein Series", arXiv:2207.06762,
   https://arxiv.org/abs/2207.06762, DOI: https://doi.org/10.1142/S1793557122502199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06762.Convergence
public import Papers.arxiv_2207_06762.WeierstrassConvergence

/-!
# Functional Equations of the Pell–Lucas–Eisenstein Series

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the domain symmetries, termwise even-weight transformation laws, half-series shift and swap
equations, convergent `tsum` and `HasSum` functional equations (Theorem 1.5), `UpperHalfPlane`
modular inversion and functional equations, and joint non-vacuity witness for the
Pell–Lucas–Eisenstein series in Mine Uysal, Ilker Inam, and Engin Özkan,
*A Short Note on the Pell-Lucas-Eisenstein Series* (`arXiv:2207.06762v1`), built on `Int.pellLucas`
via `Series`, `PellLucas`, `Convergence`, and `WeierstrassConvergence`:

1. **Domain symmetries on `pellLucasDomain`**: closure under $z \mapsto -1 / z$ ($z \ne 0$) and
   $z \mapsto 2 - z$, plus $z + 2 \in \mathrm{pellLucasDomain} \iff
   1 / z \in \mathrm{pellLucasDomain}$ and
   $-z \in \mathrm{pellLucasDomain} \iff 1 / z \in \mathrm{pellLucasDomain}$ ($z \ne 0$).
2. **Termwise even-weight identities**: algebraic identities for `pellLucasEisensteinTerm (2 * k)`
   at $-1 / z$, $2 - z$, $z + 2$, and $-z$ via `cast_pellLucas_neg` and `Int.pellLucas_add_one`.
3. **Half-series shift and swap identities**: convergent shift equations at $z + 2$ with scaled
   boundary term $(2 z + 2)^{-2 k}$ (plus counterexamples at $z = 4 i$, $k = 1$ refuting the
   unscaled $(2 / z + 2)^{-2 k}$ term) and swap laws at $-z$ for $k \ge 1$ and
   $1 / z \in \mathrm{pellLucasDomain}$.
4. **Main Theorem 1.5(i)–(iv), `UpperHalfPlane` equations, and non-vacuity**: convergent `tsum` and
   `HasSum` functional equations on `pellLucasDomain`, `UpperHalfPlane` modular inversion and
   functional equations, and `pellLucasEisenstein_four_I_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2207_06762

/-! ### Private algebraic and denominator helpers -/

private lemma one_add_sqrt_two_mul_one_sub_sqrt_two :
    ((1 + Real.sqrt 2 : ℝ) : ℂ) * ((1 - Real.sqrt 2 : ℝ) : ℂ) = -1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast (by linear_combination -hsq : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1)

private lemma one_sub_sqrt_two_mul_one_add_sqrt_two :
    ((1 - Real.sqrt 2 : ℝ) : ℂ) * ((1 + Real.sqrt 2 : ℝ) : ℂ) = -1 := by
  rw [mul_comm, one_add_sqrt_two_mul_one_sub_sqrt_two]

private lemma one_add_sqrt_two_add_one_sub_sqrt_two :
    ((1 + Real.sqrt 2 : ℝ) : ℂ) + ((1 - Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  exact_mod_cast (by ring : (1 + Real.sqrt 2) + (1 - Real.sqrt 2) = 2)

private lemma one_sub_sqrt_two_mul_sub_two :
    ((1 - Real.sqrt 2 : ℝ) : ℂ) * (((1 - Real.sqrt 2 : ℝ) : ℂ) - 2) = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast (by linear_combination hsq : (1 - Real.sqrt 2) * ((1 - Real.sqrt 2) - 2) = 1)

private lemma one_add_sqrt_two_mul_sub_two :
    ((1 + Real.sqrt 2 : ℝ) : ℂ) * (((1 + Real.sqrt 2 : ℝ) : ℂ) - 2) = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast (by linear_combination hsq : (1 + Real.sqrt 2) * ((1 + Real.sqrt 2) - 2) = 1)

private lemma neg_one_div_eq_iff {z c d : ℂ} (hz : z ≠ 0) (hcd : c * d = -1) :
    -1 / z = c ↔ z = d := by
  have hc : c ≠ 0 := by rintro rfl; simp at hcd
  rw [div_eq_iff hz]
  refine ⟨fun h ↦ mul_left_cancel₀ hc (by linear_combination -h - hcd), ?_⟩
  rintro rfl
  linear_combination -hcd

private lemma add_two_eq_iff_one_div_eq {z c : ℂ} (hz : z ≠ 0) (hc : c * (c - 2) = 1) :
    z + 2 = c ↔ 1 / z = c := by
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  rw [div_eq_iff hz]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_sub_of_add_eq h, hc]
  · rw [mul_left_cancel₀ hc_ne (h.symm.trans hc.symm), sub_add_cancel]

private lemma neg_eq_iff_one_div_eq {z c d : ℂ} (hz : z ≠ 0) (hcd : c * d = -1) :
    -z = c ↔ 1 / z = d := by
  have hd : d ≠ 0 := by rintro rfl; simp at hcd
  rw [div_eq_iff hz]
  exact ⟨fun h ↦ by linear_combination d * h + hcd,
    fun h ↦ mul_right_cancel₀ hd (by linear_combination h - hcd)⟩

private lemma neg_one_zpow_neg_two_mul (n k : ℤ) :
    ((-1 : ℂ) ^ n) ^ (-(2 * k)) = 1 := by
  rw [← zpow_mul, show n * -(2 * k) = 2 * (-(n * k)) by ring, zpow_mul]
  norm_num

private lemma pellLucasDenom_neg_one_div (j : ℤ) {z : ℂ} (hz : z ≠ 0) :
    pellLucasDenom j (-1 / z) =
      ((-1 : ℂ) ^ (1 - j) * z⁻¹) * pellLucasDenom (1 - j) z := by
  have h1 : (Int.pellLucas (1 - j) : ℂ) =
      (-1 : ℂ) ^ (j - 1) * (Int.pellLucas (j - 1) : ℂ) := by
    simpa only [show (1 : ℤ) - j = -(j - 1) by omega] using
      cast_pellLucas_neg (K := ℂ) (j - 1)
  have h2 : (Int.pellLucas (1 - j - 1) : ℂ) = (-1 : ℂ) ^ j * (Int.pellLucas j : ℂ) := by
    simpa only [show (1 : ℤ) - j - 1 = -j by omega] using cast_pellLucas_neg (K := ℂ) j
  have hs1 : (-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ (j - 1) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (1 : ℤ) - j + (j - 1) = 0 by omega,
      zpow_zero]
  have hs2 : (-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ j = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (1 : ℤ) - j + j = 1 by omega, zpow_one]
  rw [pellLucasDenom_apply, pellLucasDenom_apply, h1, h2]
  calc
    (Int.pellLucas j : ℂ) * (-1 / z) + (Int.pellLucas (j - 1) : ℂ) =
        1 * (z⁻¹ * z) * (Int.pellLucas (j - 1) : ℂ) +
          (-1) * z⁻¹ * (Int.pellLucas j : ℂ) := by
      rw [inv_mul_cancel₀ hz]; ring
    _ = ((-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ (j - 1)) * (z⁻¹ * z) *
          (Int.pellLucas (j - 1) : ℂ) +
          ((-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ j) * z⁻¹ * (Int.pellLucas j : ℂ) := by
      rw [hs1, hs2]
    _ = ((-1 : ℂ) ^ (1 - j) * z⁻¹) *
          ((-1 : ℂ) ^ (j - 1) * (Int.pellLucas (j - 1) : ℂ) * z +
            (-1 : ℂ) ^ j * (Int.pellLucas j : ℂ)) := by ring

private lemma pellLucasDenom_two_sub (j : ℤ) (z : ℂ) :
    pellLucasDenom j (2 - z) = (-1 : ℂ) ^ (1 - j) * pellLucasDenom (-j) z := by
  have hrec : (Int.pellLucas (j + 1) : ℂ) =
      2 * (Int.pellLucas j : ℂ) + (Int.pellLucas (j - 1) : ℂ) := by
    exact_mod_cast Int.pellLucas_add_one j
  have h1 : (Int.pellLucas (-j) : ℂ) = (-1 : ℂ) ^ j * (Int.pellLucas j : ℂ) :=
    cast_pellLucas_neg (K := ℂ) j
  have h2 : (Int.pellLucas (-j - 1) : ℂ) =
      (-1 : ℂ) ^ (j + 1) * (Int.pellLucas (j + 1) : ℂ) := by
    simpa only [show -j - 1 = -(j + 1) by omega] using cast_pellLucas_neg (K := ℂ) (j + 1)
  have hs1 : (-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ j = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (1 : ℤ) - j + j = 1 by omega, zpow_one]
  have hs2 : (-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ (j + 1) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (1 : ℤ) - j + (j + 1) = 2 by omega]
    norm_num
  rw [pellLucasDenom_apply, pellLucasDenom_apply, h1, h2]
  calc
    (Int.pellLucas j : ℂ) * (2 - z) + (Int.pellLucas (j - 1) : ℂ) =
        (-1) * (Int.pellLucas j : ℂ) * z + 1 * (Int.pellLucas (j + 1) : ℂ) := by
      rw [hrec]; ring
    _ = ((-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ j) * (Int.pellLucas j : ℂ) * z +
          ((-1 : ℂ) ^ (1 - j) * (-1 : ℂ) ^ (j + 1)) * (Int.pellLucas (j + 1) : ℂ) := by
      rw [hs1, hs2]
    _ = (-1 : ℂ) ^ (1 - j) *
          ((-1 : ℂ) ^ j * (Int.pellLucas j : ℂ) * z +
            (-1 : ℂ) ^ (j + 1) * (Int.pellLucas (j + 1) : ℂ)) := by ring

private lemma pellLucasDenom_add_two (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    pellLucasDenom n (z + 2) = z * pellLucasDenom (n + 1) (1 / z) := by
  have hrec : (Int.pellLucas (n + 1) : ℂ) =
      2 * (Int.pellLucas n : ℂ) + (Int.pellLucas (n - 1) : ℂ) := by
    exact_mod_cast Int.pellLucas_add_one n
  rw [pellLucasDenom_apply, pellLucasDenom_apply, show n + 1 - 1 = n by omega]
  calc
    (Int.pellLucas n : ℂ) * (z + 2) + (Int.pellLucas (n - 1) : ℂ) =
        (Int.pellLucas (n + 1) : ℂ) * (z * (1 / z)) + (Int.pellLucas n : ℂ) * z := by
      rw [mul_one_div_cancel hz, hrec]; ring
    _ = z * ((Int.pellLucas (n + 1) : ℂ) * (1 / z) + (Int.pellLucas n : ℂ)) := by ring

private lemma pellLucasDenom_neg (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    pellLucasDenom n (-z) = ((-1 : ℂ) ^ (1 - n) * z) * pellLucasDenom (1 - n) (1 / z) := by
  have h := pellLucasDenom_neg_one_div n (one_div_ne_zero hz)
  have harg : -1 / (1 / z) = -z := by field_simp [hz]
  have hinv : (1 / z)⁻¹ = z := by simp
  rwa [harg, hinv] at h

/-! ### Domain symmetries on `pellLucasDomain` -/

/-- Inversion symmetry of `pellLucasDomain`: if $z \ne 0$ and $z \in \mathrm{pellLucasDomain}$, then
$-1 / z \in \mathrm{pellLucasDomain}$. -/
theorem neg_one_div_mem_pellLucasDomain {z : ℂ} (hz : z ≠ 0) (hdom : z ∈ pellLucasDomain) :
    -1 / z ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff] at hdom ⊢
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [pellLucasDenom_neg_one_div j hz]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (inv_ne_zero hz))
      (hdom.1 (1 - j))
  · rw [(neg_one_div_eq_iff hz one_sub_sqrt_two_mul_one_add_sqrt_two).ne]; exact hdom.2.2
  · rw [(neg_one_div_eq_iff hz one_add_sqrt_two_mul_one_sub_sqrt_two).ne]; exact hdom.2.1

/-- Reflection symmetry of `pellLucasDomain` around $1$: if $z \in \mathrm{pellLucasDomain}$, then
$2 - z \in \mathrm{pellLucasDomain}$. -/
theorem two_sub_mem_pellLucasDomain {z : ℂ} (hdom : z ∈ pellLucasDomain) :
    2 - z ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff] at hdom ⊢
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [pellLucasDenom_two_sub j z]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (hdom.1 (-j))
  · intro h; apply hdom.2.2; linear_combination -h + one_add_sqrt_two_add_one_sub_sqrt_two.symm
  · intro h; apply hdom.2.1; linear_combination -h + one_add_sqrt_two_add_one_sub_sqrt_two.symm

/-- For every nonzero $z \in \mathbb{C}$, $z + 2 \in \mathrm{pellLucasDomain}$ if and only if
$1 / z \in \mathrm{pellLucasDomain}$. -/
theorem add_two_mem_pellLucasDomain_iff_one_div {z : ℂ} (hz : z ≠ 0) :
    z + 2 ∈ pellLucasDomain ↔ 1 / z ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff, mem_pellLucasDomain_iff]
  have hdenom : (∀ n : ℤ, pellLucasDenom n (z + 2) ≠ 0) ↔
      (∀ j : ℤ, pellLucasDenom j (1 / z) ≠ 0) := by
    refine ⟨fun h j ↦ ?_, fun h n ↦ ?_⟩
    · have hj := h (j - 1)
      rw [pellLucasDenom_add_two (j - 1) hz, show j - 1 + 1 = j by omega] at hj
      exact right_ne_zero_of_mul hj
    · rw [pellLucasDenom_add_two n hz]; exact mul_ne_zero hz (h (n + 1))
  rw [hdenom, (add_two_eq_iff_one_div_eq hz one_sub_sqrt_two_mul_sub_two).ne,
    (add_two_eq_iff_one_div_eq hz one_add_sqrt_two_mul_sub_two).ne]

/-- For every nonzero $z \in \mathbb{C}$, $-z \in \mathrm{pellLucasDomain}$ if and only if
$1 / z \in \mathrm{pellLucasDomain}$. -/
theorem neg_mem_pellLucasDomain_iff_one_div {z : ℂ} (hz : z ≠ 0) :
    -z ∈ pellLucasDomain ↔ 1 / z ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff, mem_pellLucasDomain_iff]
  have hdenom : (∀ n : ℤ, pellLucasDenom n (-z) ≠ 0) ↔
      (∀ j : ℤ, pellLucasDenom j (1 / z) ≠ 0) := by
    refine ⟨fun h j ↦ ?_, fun h n ↦ ?_⟩
    · have hj := h (1 - j)
      rw [pellLucasDenom_neg (1 - j) hz, show (1 : ℤ) - (1 - j) = j by omega] at hj
      exact right_ne_zero_of_mul hj
    · rw [pellLucasDenom_neg n hz]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hz) (h (1 - n))
  rw [hdenom,
    (neg_eq_iff_one_div_eq hz one_sub_sqrt_two_mul_one_add_sqrt_two).ne,
    (neg_eq_iff_one_div_eq hz one_add_sqrt_two_mul_one_sub_sqrt_two).ne,
    and_comm (a := 1 / z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ))]

/-! ### Termwise even-weight identities -/

/-- For every integer $k \in \mathbb{Z}$, nonzero $z \in \mathbb{C}$, and index $j \in \mathbb{Z}$,
the weight-$2 k$ Pell–Lucas–Eisenstein summand at $-1 / z$ satisfies
$(Q_j (-1 / z) + Q_{j - 1})^{-2 k} = z^{2 k} (Q_{1 - j} z + Q_{-j})^{-2 k}$. -/
theorem pellLucasEisensteinTerm_neg_one_div (k : ℤ) {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    pellLucasEisensteinTerm (2 * k) (-1 / z) j =
      z ^ (2 * k) * pellLucasEisensteinTerm (2 * k) z (1 - j) := by
  rw [pellLucasEisensteinTerm_apply, pellLucasEisensteinTerm_apply,
    pellLucasDenom_neg_one_div j hz, mul_zpow, mul_zpow, neg_one_zpow_neg_two_mul, one_mul,
    inv_zpow, zpow_neg, inv_inv]

/-- For every integer $k \in \mathbb{Z}$, complex point $z \in \mathbb{C}$, and index
$j \in \mathbb{Z}$, the weight-$2 k$ Pell–Lucas–Eisenstein summand at $2 - z$ satisfies
$(Q_j (2 - z) + Q_{j - 1})^{-2 k} = (Q_{-j} z + Q_{-j - 1})^{-2 k}$. -/
theorem pellLucasEisensteinTerm_two_sub (k : ℤ) (z : ℂ) (j : ℤ) :
    pellLucasEisensteinTerm (2 * k) (2 - z) j =
      pellLucasEisensteinTerm (2 * k) z (-j) := by
  rw [pellLucasEisensteinTerm_apply, pellLucasEisensteinTerm_apply, pellLucasDenom_two_sub j z,
    mul_zpow, neg_one_zpow_neg_two_mul, one_mul]

/-- For every integer $k \in \mathbb{Z}$, nonzero $z \in \mathbb{C}$, and index $n \in \mathbb{Z}$,
the weight-$2 k$ Pell–Lucas–Eisenstein summand at $z + 2$ satisfies
$(Q_n (z + 2) + Q_{n - 1})^{-2 k} = z^{-2 k} (Q_{n + 1} (1 / z) + Q_n)^{-2 k}$. -/
theorem pellLucasEisensteinTerm_add_two (k : ℤ) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    pellLucasEisensteinTerm (2 * k) (z + 2) n =
      z ^ (-(2 * k)) * pellLucasEisensteinTerm (2 * k) (1 / z) (n + 1) := by
  rw [pellLucasEisensteinTerm_apply, pellLucasEisensteinTerm_apply,
    pellLucasDenom_add_two n hz, mul_zpow]

/-- For every integer $k \in \mathbb{Z}$, nonzero $z \in \mathbb{C}$, and index $n \in \mathbb{Z}$,
the weight-$2 k$ Pell–Lucas–Eisenstein summand at $-z$ satisfies
$(Q_n (-z) + Q_{n - 1})^{-2 k} = z^{-2 k} (Q_{1 - n} (1 / z) + Q_{-n})^{-2 k}$. -/
theorem pellLucasEisensteinTerm_neg (k : ℤ) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    pellLucasEisensteinTerm (2 * k) (-z) n =
      z ^ (-(2 * k)) * pellLucasEisensteinTerm (2 * k) (1 / z) (1 - n) := by
  rw [pellLucasEisensteinTerm_apply, pellLucasEisensteinTerm_apply,
    pellLucasDenom_neg n hz, mul_zpow, mul_zpow, neg_one_zpow_neg_two_mul, one_mul]

/-! ### Half-series functional equations and boundary-term counterexamples -/

private lemma pellLucasEisensteinTerm_add_two_zero (k : ℤ) (z : ℂ) :
    pellLucasEisensteinTerm (2 * k) (z + 2) 0 = (2 * z + 2) ^ (-(2 * k)) := by
  rw [pellLucasEisensteinTerm_apply, pellLucasDenom_apply, Int.pellLucas_zero,
    show (0 : ℤ) - 1 = -1 by omega, Int.pellLucas_neg_one]
  push_cast; ring_nf

/-- For every integer $k \ge 1$ and nonzero $z \in \mathbb{C}$ with
$1 / z \in \mathrm{pellLucasDomain}$, the positive-index half-series of weight $2 k$ satisfies
$Q_{2 k}^+(z + 2) = z^{-2 k} Q_{2 k}^+(1 / z) - (2 z + 2)^{-2 k}$. -/
theorem pellLucasEisensteinPos_add_two {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    pellLucasEisensteinPos (2 * k) (z + 2) =
      z ^ (-(2 * k)) * pellLucasEisensteinPos (2 * k) (1 / z) -
        (2 * z + 2) ^ (-(2 * k)) := by
  have hm : 1 ≤ 2 * k := by omega
  have hs : Summable (fun n : ℕ ↦
      pellLucasEisensteinTerm (2 * k) (1 / z) ((n + 1 : ℕ) : ℤ)) :=
    (summable_pellLucasEisensteinPos_iff hm).mpr (mem_pellLucasDomain_iff.mp hdom).2.1
  have h0 : z ^ (-(2 * k)) *
      pellLucasEisensteinTerm (2 * k) (1 / z) (((0 : ℕ) + 1 : ℕ) : ℤ) =
        (2 * z + 2) ^ (-(2 * k)) := by
    rw [show (((0 : ℕ) + 1 : ℕ) : ℤ) = 0 + 1 by omega, ← pellLucasEisensteinTerm_add_two k hz,
      pellLucasEisensteinTerm_add_two_zero]
  have hshift : pellLucasEisensteinPos (2 * k) (z + 2) =
      z ^ (-(2 * k)) * ∑' n : ℕ,
        pellLucasEisensteinTerm (2 * k) (1 / z) (((n + 1 : ℕ) + 1 : ℕ) : ℤ) := by
    rw [pellLucasEisensteinPos_eq_tsum_nat, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pellLucasEisensteinTerm_add_two k hz]; push_cast; rfl
  rw [hshift, pellLucasEisensteinPos_eq_tsum_nat (2 * k) (1 / z), hs.tsum_eq_zero_add, mul_add, h0]
  ring

/-- For every integer $k \ge 1$ and nonzero $z \in \mathbb{C}$ with
$1 / z \in \mathrm{pellLucasDomain}$, the nonpositive-index half-series of weight $2 k$ satisfies
$Q_{2 k}^-(z + 2) = z^{-2 k} Q_{2 k}^-(1 / z) + (2 z + 2)^{-2 k}$. -/
theorem pellLucasEisensteinNeg_add_two {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    pellLucasEisensteinNeg (2 * k) (z + 2) =
      z ^ (-(2 * k)) * pellLucasEisensteinNeg (2 * k) (1 / z) +
        (2 * z + 2) ^ (-(2 * k)) := by
  have hm : 1 ≤ 2 * k := by omega
  have hz2 : z + 2 ∈ pellLucasDomain := (add_two_mem_pellLucasDomain_iff_one_div hz).mpr hdom
  have hs : Summable (fun n : ℕ ↦ pellLucasEisensteinTerm (2 * k) (z + 2) (-(n : ℤ))) :=
    (summable_pellLucasEisensteinNeg_iff hm).mpr (mem_pellLucasDomain_iff.mp hz2).2.2
  have htail : (∑' n : ℕ, pellLucasEisensteinTerm (2 * k) (z + 2) (-((n + 1 : ℕ) : ℤ))) =
      z ^ (-(2 * k)) * pellLucasEisensteinNeg (2 * k) (1 / z) := by
    rw [pellLucasEisensteinNeg_eq_tsum_nat, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pellLucasEisensteinTerm_add_two k hz, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega]
  rw [pellLucasEisensteinNeg_eq_tsum_nat, hs.tsum_eq_zero_add, Nat.cast_zero, neg_zero,
    pellLucasEisensteinTerm_add_two_zero, htail, add_comm]

private lemma four_I_ne_zero : (4 * Complex.I : ℂ) ≠ 0 := by norm_num

private lemma one_div_four_I_im_ne_zero : ((1 / (4 * Complex.I) : ℂ)).im ≠ 0 := by
  norm_num [Complex.div_im]

private lemma boundary_term_four_I_ne :
    (2 * (4 * Complex.I) + 2 : ℂ) ^ (-2 : ℤ) ≠ (2 / (4 * Complex.I) + 2 : ℂ) ^ (-2 : ℤ) := by
  intro h
  have hinv : ((2 * (4 * Complex.I) + 2 : ℂ) ^ (2 : ℕ))⁻¹ =
      ((2 / (4 * Complex.I) + 2 : ℂ) ^ (2 : ℕ))⁻¹ := by
    simpa only [zpow_neg, zpow_ofNat] using h
  have hre := congrArg Complex.re (inv_inj.mp hinv)
  norm_num [sq, Complex.div_re, Complex.div_im] at hre

/-- At $z = 4 i$ on the upper half-plane and weight $2$ ($k = 1$), the positive-index half-series
$Q_2^+(z + 2)$ does not equal the unscaled expression
$z^{-2} Q_2^+(1 / z) - (2 / z + 2)^{-2}$. -/
theorem pellLucasEisensteinPos_add_two_unscaled_ne :
    pellLucasEisensteinPos 2 (4 * Complex.I + 2) ≠
      (4 * Complex.I) ^ (-2 : ℤ) * pellLucasEisensteinPos 2 (1 / (4 * Complex.I)) -
        (2 / (4 * Complex.I) + 2) ^ (-2 : ℤ) := by
  have hdom : 1 / (4 * Complex.I) ∈ pellLucasDomain :=
    mem_pellLucasDomain_of_im_ne_zero one_div_four_I_im_ne_zero
  have hpos := pellLucasEisensteinPos_add_two (k := 1) (by omega) four_I_ne_zero hdom
  rw [show (2 * (1 : ℤ)) = 2 from rfl] at hpos
  intro hunscaled
  apply boundary_term_four_I_ne
  linear_combination hpos - hunscaled

/-- At $z = 4 i$ on the upper half-plane and weight $2$ ($k = 1$), the nonpositive-index
half-series $Q_2^-(z + 2)$ does not equal the unscaled expression
$z^{-2} Q_2^-(1 / z) + (2 / z + 2)^{-2}$. -/
theorem pellLucasEisensteinNeg_add_two_unscaled_ne :
    pellLucasEisensteinNeg 2 (4 * Complex.I + 2) ≠
      (4 * Complex.I) ^ (-2 : ℤ) * pellLucasEisensteinNeg 2 (1 / (4 * Complex.I)) +
        (2 / (4 * Complex.I) + 2) ^ (-2 : ℤ) := by
  have hdom : 1 / (4 * Complex.I) ∈ pellLucasDomain :=
    mem_pellLucasDomain_of_im_ne_zero one_div_four_I_im_ne_zero
  have hneg := pellLucasEisensteinNeg_add_two (k := 1) (by omega) four_I_ne_zero hdom
  rw [show (2 * (1 : ℤ)) = 2 from rfl] at hneg
  intro hunscaled
  apply boundary_term_four_I_ne
  linear_combination hunscaled - hneg

/-- For every integer $k \ge 1$ and nonzero $z \in \mathbb{C}$ with
$1 / z \in \mathrm{pellLucasDomain}$, the nonpositive-index half-series at $-z$ equals
$z^{-2 k}$ times the positive-index half-series at $1 / z$:
$Q_{2 k}^-(-z) = z^{-2 k} Q_{2 k}^+(1 / z)$. -/
theorem pellLucasEisensteinNeg_neg {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    pellLucasEisensteinNeg (2 * k) (-z) =
      z ^ (-(2 * k)) * pellLucasEisensteinPos (2 * k) (1 / z) := by
  have hm : 1 ≤ 2 * k := by omega
  have hs : Summable (fun n : ℕ ↦
      pellLucasEisensteinTerm (2 * k) (1 / z) ((n + 1 : ℕ) : ℤ)) :=
    (summable_pellLucasEisensteinPos_iff hm).mpr (mem_pellLucasDomain_iff.mp hdom).2.1
  have hsum : HasSum (fun n : ℕ ↦ pellLucasEisensteinTerm (2 * k) (-z) (-(n : ℤ)))
      (z ^ (-(2 * k)) * pellLucasEisensteinPos (2 * k) (1 / z)) := by
    rw [pellLucasEisensteinPos_eq_tsum_nat]
    refine (hs.hasSum.mul_left (z ^ (-(2 * k)))).congr_fun fun n ↦ ?_
    rw [pellLucasEisensteinTerm_neg k hz, show (1 : ℤ) - -(n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega]
  rw [pellLucasEisensteinNeg_eq_tsum_nat]
  exact hsum.tsum_eq

/-- For every integer $k \ge 1$ and nonzero $z \in \mathbb{C}$ with
$1 / z \in \mathrm{pellLucasDomain}$, the positive-index half-series at $-z$ equals
$z^{-2 k}$ times the nonpositive-index half-series at $1 / z$:
$Q_{2 k}^+(-z) = z^{-2 k} Q_{2 k}^-(1 / z)$. -/
theorem pellLucasEisensteinPos_neg {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    pellLucasEisensteinPos (2 * k) (-z) =
      z ^ (-(2 * k)) * pellLucasEisensteinNeg (2 * k) (1 / z) := by
  have hm : 1 ≤ 2 * k := by omega
  have hs : Summable (fun n : ℕ ↦ pellLucasEisensteinTerm (2 * k) (1 / z) (-(n : ℤ))) :=
    (summable_pellLucasEisensteinNeg_iff hm).mpr (mem_pellLucasDomain_iff.mp hdom).2.2
  have hsum : HasSum (fun n : ℕ ↦ pellLucasEisensteinTerm (2 * k) (-z) ((n + 1 : ℕ) : ℤ))
      (z ^ (-(2 * k)) * pellLucasEisensteinNeg (2 * k) (1 / z)) := by
    rw [pellLucasEisensteinNeg_eq_tsum_nat]
    refine (hs.hasSum.mul_left (z ^ (-(2 * k)))).congr_fun fun n ↦ ?_
    rw [pellLucasEisensteinTerm_neg k hz, show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega]
  rw [pellLucasEisensteinPos_eq_tsum_nat]
  exact hsum.tsum_eq

/-! ### Convergent functional equations on `pellLucasDomain` (`HasSum` and `tsum`) -/

private lemma hasSum_pellLucasEisenstein_of_mem_domain {k : ℤ} (hk : 1 ≤ k) {w : ℂ}
    (hw : w ∈ pellLucasDomain) :
    HasSum (pellLucasEisensteinTerm (2 * k) w) (pellLucasEisenstein (2 * k) w) := by
  have hm : 1 ≤ 2 * k := by omega
  rw [pellLucasEisenstein_def]
  exact (summable_pellLucasEisensteinTerm_of_mem_pellLucasDomain hm hw).hasSum

/-- Convergent `HasSum` form of the first functional equation: for integer $k \ge 1$ and nonzero
$z \in \mathrm{pellLucasDomain}$, the series defining $Q_{2 k}(-1 / z)$ converges to
$z^{2 k} Q_{2 k}(z)$. -/
theorem hasSum_pellLucasEisenstein_neg_one_div {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : z ∈ pellLucasDomain) :
    HasSum (pellLucasEisensteinTerm (2 * k) (-1 / z))
      (z ^ (2 * k) * pellLucasEisenstein (2 * k) z) := by
  have hsub : HasSum (fun j : ℤ ↦ pellLucasEisensteinTerm (2 * k) z (1 - j))
      (pellLucasEisenstein (2 * k) z) :=
    ((Equiv.subLeft (1 : ℤ)).hasSum_iff).mpr (hasSum_pellLucasEisenstein_of_mem_domain hk hdom)
  exact (hsub.mul_left (z ^ (2 * k))).congr_fun fun j ↦ pellLucasEisensteinTerm_neg_one_div k hz j

/-- Convergent `HasSum` form of the second functional equation: for integer $k \ge 1$ and
$z \in \mathrm{pellLucasDomain}$, the series defining $Q_{2 k}(2 - z)$ converges to
$Q_{2 k}(z)$. -/
theorem hasSum_pellLucasEisenstein_two_sub {k : ℤ} (hk : 1 ≤ k) {z : ℂ}
    (hdom : z ∈ pellLucasDomain) :
    HasSum (pellLucasEisensteinTerm (2 * k) (2 - z))
      (pellLucasEisenstein (2 * k) z) := by
  have hneg : HasSum (fun j : ℤ ↦ pellLucasEisensteinTerm (2 * k) z (-j))
      (pellLucasEisenstein (2 * k) z) :=
    ((Equiv.neg ℤ).hasSum_iff).mpr (hasSum_pellLucasEisenstein_of_mem_domain hk hdom)
  exact hneg.congr_fun fun j ↦ pellLucasEisensteinTerm_two_sub k z j

/-- First functional equation of the Pell–Lucas–Eisenstein series on `pellLucasDomain`: for every
integer $k \ge 1$ and nonzero $z \in \mathrm{pellLucasDomain}$,
$Q_{2 k}(-1 / z) = z^{2 k} Q_{2 k}(z)$. -/
theorem pellLucasEisenstein_neg_one_div {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : z ∈ pellLucasDomain) :
    pellLucasEisenstein (2 * k) (-1 / z) = z ^ (2 * k) * pellLucasEisenstein (2 * k) z := by
  rw [pellLucasEisenstein_def]
  exact (hasSum_pellLucasEisenstein_neg_one_div hk hz hdom).tsum_eq

/-- Second functional equation of the Pell–Lucas–Eisenstein series on `pellLucasDomain`: for every
integer $k \ge 1$ and $z \in \mathrm{pellLucasDomain}$,
$Q_{2 k}(2 - z) = Q_{2 k}(z)$. -/
theorem pellLucasEisenstein_two_sub {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hdom : z ∈ pellLucasDomain) :
    pellLucasEisenstein (2 * k) (2 - z) = pellLucasEisenstein (2 * k) z := by
  rw [pellLucasEisenstein_def]
  exact (hasSum_pellLucasEisenstein_two_sub hk hdom).tsum_eq

/-- Third functional equation of the Pell–Lucas–Eisenstein series on `pellLucasDomain`: for every
integer $k \ge 1$ and nonzero $z \in \mathbb{C}$ with $1 / z \in \mathrm{pellLucasDomain}$,
$Q_{2 k}(z + 2) = z^{-2 k} Q_{2 k}(1 / z)$. -/
theorem pellLucasEisenstein_add_two {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    pellLucasEisenstein (2 * k) (z + 2) =
      z ^ (-(2 * k)) * pellLucasEisenstein (2 * k) (1 / z) := by
  have hm : 1 ≤ 2 * k := by omega
  have hz2_dom : z + 2 ∈ pellLucasDomain :=
    (add_two_mem_pellLucasDomain_iff_one_div hz).mpr hdom
  rw [pellLucasEisenstein_eq_neg_add_pos hm hz2_dom,
    pellLucasEisensteinNeg_add_two hk hz hdom, pellLucasEisensteinPos_add_two hk hz hdom,
    pellLucasEisenstein_eq_neg_add_pos hm hdom]
  ring

/-- Fourth functional equation of the Pell–Lucas–Eisenstein series on `pellLucasDomain`: for every
integer $k \ge 1$ and nonzero $z \in \mathbb{C}$ with $1 / z \in \mathrm{pellLucasDomain}$,
$Q_{2 k}(-z) = z^{-2 k} Q_{2 k}(1 / z)$. -/
theorem pellLucasEisenstein_neg {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    pellLucasEisenstein (2 * k) (-z) =
      z ^ (-(2 * k)) * pellLucasEisenstein (2 * k) (1 / z) := by
  have hm : 1 ≤ 2 * k := by omega
  have hneg_dom : -z ∈ pellLucasDomain :=
    (neg_mem_pellLucasDomain_iff_one_div hz).mpr hdom
  rw [pellLucasEisenstein_eq_neg_add_pos hm hneg_dom,
    pellLucasEisensteinNeg_neg hk hz hdom, pellLucasEisensteinPos_neg hk hz hdom,
    pellLucasEisenstein_eq_neg_add_pos hm hdom]
  ring

/-- Convergent `HasSum` form of the third functional equation: for integer $k \ge 1$ and nonzero
$z \in \mathbb{C}$ with $1 / z \in \mathrm{pellLucasDomain}$, the series defining $Q_{2 k}(z + 2)$
converges to $z^{-2 k} Q_{2 k}(1 / z)$. -/
theorem hasSum_pellLucasEisenstein_add_two {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    HasSum (pellLucasEisensteinTerm (2 * k) (z + 2))
      (z ^ (-(2 * k)) * pellLucasEisenstein (2 * k) (1 / z)) := by
  have hsum := hasSum_pellLucasEisenstein_of_mem_domain hk
    ((add_two_mem_pellLucasDomain_iff_one_div hz).mpr hdom)
  rwa [pellLucasEisenstein_add_two hk hz hdom] at hsum

/-- Convergent `HasSum` form of the fourth functional equation: for integer $k \ge 1$ and nonzero
$z \in \mathbb{C}$ with $1 / z \in \mathrm{pellLucasDomain}$, the series defining $Q_{2 k}(-z)$
converges to $z^{-2 k} Q_{2 k}(1 / z)$. -/
theorem hasSum_pellLucasEisenstein_neg {k : ℤ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hdom : 1 / z ∈ pellLucasDomain) :
    HasSum (pellLucasEisensteinTerm (2 * k) (-z))
      (z ^ (-(2 * k)) * pellLucasEisenstein (2 * k) (1 / z)) := by
  have hsum := hasSum_pellLucasEisenstein_of_mem_domain hk
    ((neg_mem_pellLucasDomain_iff_one_div hz).mpr hdom)
  rwa [pellLucasEisenstein_neg hk hz hdom] at hsum

/-! ### `UpperHalfPlane` modular inversion, functional equations, and joint non-vacuity -/

private lemma one_div_coe_mem_pellLucasDomain (τ : UpperHalfPlane) :
    1 / (τ : ℂ) ∈ pellLucasDomain := by
  have him : (1 / (τ : ℂ)).im ≠ 0 := by
    rw [one_div, Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr (ne_of_gt τ.im_pos))
      (Complex.normSq_pos.mpr τ.ne_zero).ne'
  exact mem_pellLucasDomain_of_im_ne_zero him

/-- Modular $S$-inversion formula on the complex upper half-plane: for every integer $k \ge 1$ and
$\tau \in \mathrm{UpperHalfPlane}$,
$Q_{2 k}(-1 / \tau) = \tau^{2 k} Q_{2 k}(\tau)$. -/
theorem pellLucasEisensteinUpper_modular_S {k : ℤ} (hk : 1 ≤ k) (τ : UpperHalfPlane) :
    pellLucasEisenstein (2 * k) (-1 / (τ : ℂ)) =
      (τ : ℂ) ^ (2 * k) * pellLucasEisensteinUpper (2 * k) τ := by
  rw [pellLucasEisensteinUpper_apply]
  exact pellLucasEisenstein_neg_one_div hk τ.ne_zero (coe_mem_pellLucasDomain τ)

/-- Reflection identity around $1$ on the complex upper half-plane: for every integer $k \ge 1$
and $\tau \in \mathrm{UpperHalfPlane}$,
$Q_{2 k}(2 - \tau) = Q_{2 k}(\tau)$. -/
theorem pellLucasEisensteinUpper_two_sub {k : ℤ} (hk : 1 ≤ k) (τ : UpperHalfPlane) :
    pellLucasEisenstein (2 * k) (2 - (τ : ℂ)) = pellLucasEisensteinUpper (2 * k) τ := by
  rw [pellLucasEisensteinUpper_apply]
  exact pellLucasEisenstein_two_sub hk (coe_mem_pellLucasDomain τ)

/-- Translation-inversion functional equation on the complex upper half-plane: for every integer
$k \ge 1$ and $\tau \in \mathrm{UpperHalfPlane}$,
$Q_{2 k}(\tau + 2) = \tau^{-2 k} Q_{2 k}(1 / \tau)$. -/
theorem pellLucasEisensteinUpper_add_two {k : ℤ} (hk : 1 ≤ k) (τ : UpperHalfPlane) :
    pellLucasEisensteinUpper (2 * k) ⟨(τ : ℂ) + 2, by simpa using τ.im_pos⟩ =
      (τ : ℂ) ^ (-(2 * k)) * pellLucasEisenstein (2 * k) (1 / (τ : ℂ)) := by
  rw [pellLucasEisensteinUpper_apply]
  exact pellLucasEisenstein_add_two hk τ.ne_zero (one_div_coe_mem_pellLucasDomain τ)

/-- Negation-inversion functional equation on the complex upper half-plane: for every integer
$k \ge 1$ and $\tau \in \mathrm{UpperHalfPlane}$,
$Q_{2 k}(-\tau) = \tau^{-2 k} Q_{2 k}(1 / \tau)$. -/
theorem pellLucasEisensteinUpper_neg {k : ℤ} (hk : 1 ≤ k) (τ : UpperHalfPlane) :
    pellLucasEisenstein (2 * k) (-(τ : ℂ)) =
      (τ : ℂ) ^ (-(2 * k)) * pellLucasEisenstein (2 * k) (1 / (τ : ℂ)) :=
  pellLucasEisenstein_neg hk τ.ne_zero (one_div_coe_mem_pellLucasDomain τ)

private lemma pellLucasEisenstein_star (m : ℤ) (z : ℂ) :
    pellLucasEisenstein m (star z) = star (pellLucasEisenstein m z) := by
  rw [pellLucasEisenstein_def, pellLucasEisenstein_def]
  change (∑' j : ℤ, pellLucasEisensteinTerm m (Complex.conjCLE z) j) =
    Complex.conjCLE (∑' j : ℤ, pellLucasEisensteinTerm m z j)
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr fun j ↦ ?_
  change pellLucasEisensteinTerm m (starRingEnd ℂ z) j =
    starRingEnd ℂ (pellLucasEisensteinTerm m z j)
  rw [pellLucasEisensteinTerm_apply, pellLucasEisensteinTerm_apply, pellLucasDenom_apply,
    pellLucasDenom_apply, map_zpow₀, map_add, map_mul, map_intCast, map_intCast]

/-- Joint non-vacuity witness at $z = 4 i$ and weight $2$ ($k = 1$): $4 i$ lies in the upper
half-plane, both $4 i$ and $1 / (4 i)$ belong to `pellLucasDomain`, the weight-$2$ series at $4 i$
is summable, all five series values $Q_2(4 i)$, $Q_2(-1 / (4 i))$, $Q_2(2 - 4 i)$,
$Q_2(4 i + 2)$, and $Q_2(-4 i)$ are nonzero, and all four even-weight functional equations hold
at $z = 4 i$, $k = 1$. -/
theorem pellLucasEisenstein_four_I_joint_nonvacuity :
    0 < (4 * Complex.I).im ∧
    4 * Complex.I ∈ pellLucasDomain ∧
    1 / (4 * Complex.I) ∈ pellLucasDomain ∧
    Summable (pellLucasEisensteinTerm 2 (4 * Complex.I)) ∧
    pellLucasEisenstein 2 (4 * Complex.I) ≠ 0 ∧
    pellLucasEisenstein 2 (-1 / (4 * Complex.I)) ≠ 0 ∧
    pellLucasEisenstein 2 (2 - 4 * Complex.I) ≠ 0 ∧
    pellLucasEisenstein 2 (4 * Complex.I + 2) ≠ 0 ∧
    pellLucasEisenstein 2 (-(4 * Complex.I)) ≠ 0 ∧
    pellLucasEisenstein 2 (-1 / (4 * Complex.I)) =
      (4 * Complex.I) ^ (2 : ℤ) * pellLucasEisenstein 2 (4 * Complex.I) ∧
    pellLucasEisenstein 2 (2 - 4 * Complex.I) =
      pellLucasEisenstein 2 (4 * Complex.I) ∧
    pellLucasEisenstein 2 (4 * Complex.I + 2) =
      (4 * Complex.I) ^ (-2 : ℤ) * pellLucasEisenstein 2 (1 / (4 * Complex.I)) ∧
    pellLucasEisenstein 2 (-(4 * Complex.I)) =
      (4 * Complex.I) ^ (-2 : ℤ) * pellLucasEisenstein 2 (1 / (4 * Complex.I)) := by
  have hdom : 4 * Complex.I ∈ pellLucasDomain := mem_pellLucasDomain_of_im_ne_zero (by norm_num)
  have hdom_inv : 1 / (4 * Complex.I) ∈ pellLucasDomain :=
    mem_pellLucasDomain_of_im_ne_zero one_div_four_I_im_ne_zero
  have hsum : Summable (pellLucasEisensteinTerm 2 (4 * Complex.I)) :=
    summable_pellLucasEisensteinTerm_of_mem_pellLucasDomain (m := 2) (by decide) hdom
  have hfe1 : pellLucasEisenstein 2 (-1 / (4 * Complex.I)) =
      (4 * Complex.I) ^ (2 : ℤ) * pellLucasEisenstein 2 (4 * Complex.I) := by
    simpa using pellLucasEisenstein_neg_one_div (k := 1) (by decide) four_I_ne_zero hdom
  have hfe2 : pellLucasEisenstein 2 (2 - 4 * Complex.I) =
      pellLucasEisenstein 2 (4 * Complex.I) := by
    simpa using pellLucasEisenstein_two_sub (k := 1) (by decide) hdom
  have hfe3 : pellLucasEisenstein 2 (4 * Complex.I + 2) =
      (4 * Complex.I) ^ (-2 : ℤ) * pellLucasEisenstein 2 (1 / (4 * Complex.I)) := by
    simpa using pellLucasEisenstein_add_two (k := 1) (by decide) four_I_ne_zero hdom_inv
  have hfe4 : pellLucasEisenstein 2 (-(4 * Complex.I)) =
      (4 * Complex.I) ^ (-2 : ℤ) * pellLucasEisenstein 2 (1 / (4 * Complex.I)) := by
    simpa using pellLucasEisenstein_neg (k := 1) (by decide) four_I_ne_zero hdom_inv
  have hne : pellLucasEisenstein 2 (4 * Complex.I) ≠ 0 := pellLucasEisenstein_two_four_I_ne_zero
  have hne_neg : pellLucasEisenstein 2 (-(4 * Complex.I)) ≠ 0 := by
    have hstar : star (4 * Complex.I : ℂ) = -(4 * Complex.I) := by simp
    rw [← hstar, show (2 : ℤ) = 2 * 1 by omega, pellLucasEisenstein_star]
    exact star_ne_zero.mpr hne
  refine ⟨by norm_num, hdom, hdom_inv, hsum, hne, ?_, ?_, ?_, hne_neg, hfe1, hfe2, hfe3, hfe4⟩
  · rw [hfe1]; exact mul_ne_zero (zpow_ne_zero 2 four_I_ne_zero) hne
  · rw [hfe2]; exact hne
  · rw [hfe3, ← hfe4]; exact hne_neg

end Papers.arxiv_2207_06762

end
