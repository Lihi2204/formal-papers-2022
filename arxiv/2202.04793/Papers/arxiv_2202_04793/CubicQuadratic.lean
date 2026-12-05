module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04793.AmbiguityZone
public import Papers.arxiv_2202_04793.ExponentialSums
public import Papers.arxiv_2202_04793.UnimodularBounds

/-!
# Cubic and Quadratic Phase Doppler-Resilient Sequences

This module formalizes the constructions and ambiguity-function distributions of Alltop and
generic cubic sequences and quadratic phase sequences with optimal low and zero ambiguity zones
from Section V-B and Section V-C of `arXiv:2202.04793v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04793.alltopCubicSeq`, `Papers.arxiv_2202_04793.alltopCubicFamily`,
  `Papers.arxiv_2202_04793.genericCubicSeq`, `Papers.arxiv_2202_04793.cubicCrossShiftX`,
  `Papers.arxiv_2202_04793.cubicCrossShiftY`, and
  `Papers.arxiv_2202_04793.injective_alltopCubicFamily`: Alltop cubic sequence family,
  generic cubic sequences $u_{a,b,c}(t) = \omega_N^{a t^3 + b t^2 + c t}$, and shifted
  cross-ambiguity quadratic/linear coefficients.
* `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_genericCubicSeq`,
  `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_genericCubicSeq_eq_prime`,
  `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_genericCubicSeq_eq_sqrt`,
  `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_genericCubicSeq_eq_zero`, and
  `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_genericCubicSeq_le_two_mul_sqrt`:
  cross-ambiguity exponential sum reduction and four-branch cross-ambiguity distribution of
  generic cubic sequences over odd primes.
* `Papers.arxiv_2202_04793.norm_periodicAutoAmbiguity_genericCubicSeq`,
  `Papers.arxiv_2202_04793.isGlobalAutoAmbiguityBounded_genericCubicSeq`,
  `Papers.arxiv_2202_04793.autoAmbiguityMax_genericCubicSeq`,
  `Papers.arxiv_2202_04793.globalAmbiguityMax_genericCubicSeq`,
  `Papers.arxiv_2202_04793.genericCubicSeq_achieves_corollary1_bound`,
  `Papers.arxiv_2202_04793.isLowAmbiguityZone_genericCubicSeq_global`, and
  `Papers.arxiv_2202_04793.isLowAmbiguityZone_cubicPair`: three-valued periodic
  auto-ambiguity distribution, global $\sqrt{p}$ optimality of generic cubic sequences for
  primes $p \ge 5$, and two-sequence cubic LAZ pairs.
* `Papers.arxiv_2202_04793.quadraticPhaseSeq`,
  `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_quadraticPhaseSeq`,
  `Papers.arxiv_2202_04793.norm_periodicAutoAmbiguity_quadraticPhaseSeq`,
  `Papers.arxiv_2202_04793.isZeroAutoAmbiguityZone_quadraticPhaseSeq`,
  `Papers.arxiv_2202_04793.norm_periodicAutoAmbiguity_quadraticPhaseSeq_boundary`,
  `Papers.arxiv_2202_04793.exists_second_boundary_peak_quadraticPhaseSeq`, and
  `Papers.arxiv_2202_04793.theorem8_quadraticPhaseSeq_optimal_zaaz`: quadratic phase
  sequences $u_{a,b}(t) = \omega_N^{a t^2 + b t}$, exact cross- and auto-ambiguity formulas,
  boundary peaks, maximality, and optimality of the zero auto-ambiguity zone
  $(-N/r, N/r) \times (-r, r)$ where $r = \gcd(2a, N)$.
* `Papers.arxiv_2202_04793.quadraticPhaseZazFamily`,
  `Papers.arxiv_2202_04793.injective_quadraticPhaseZazFamily`,
  `Papers.arxiv_2202_04793.isZeroAmbiguityZone_quadraticPhaseZazFamily_general`,
  `Papers.arxiv_2202_04793.isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd`,
  `Papers.arxiv_2202_04793.isZeroAmbiguityZone_quadraticPhaseZazFamily`, and
  `Papers.arxiv_2202_04793.quadraticPhaseZazFamily_achieves_zaz_bound`: optimal quadratic phase
  sequence family with ZAZ $(-1, 1) \times (-N/M, N/M)$ in general and
  $(-(N/M)/d, (N/M)/d) \times (-d, d)$ with $d = \gcd(2a, N/M)$ whenever $M \mid N$.

## Source correspondence

* Section V-B, Construction 1, Eqs. (53)–(54):
  `alltopCubicSeq`, `alltopCubicFamily`, `genericCubicSeq`, `alltopCubicSeq_eq_genericCubicSeq`,
  `isUnimodularSeq_genericCubicSeq`, `isUnimodularSeq_alltopCubicSeq`,
  `isUnimodularFamily_alltopCubicFamily`, `injective_alltopCubicFamily`.
* Section V-B, Theorem 5, Eqs. (56)–(59):
  `cubicCrossShiftX`, `cubicCrossShiftY`, `norm_periodicCrossAmbiguity_genericCubicSeq`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_eq_prime`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_eq_sqrt`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_eq_zero`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_le_two_mul_sqrt`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_int_eq_prime`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_int_eq_sqrt`,
  `norm_periodicCrossAmbiguity_genericCubicSeq_int_eq_zero`.
* Section V-B, Theorem 6, Eq. (60):
  `norm_periodicAutoAmbiguity_genericCubicSeq`,
  `isGlobalAutoAmbiguityBounded_genericCubicSeq`,
  `autoAmbiguityMax_genericCubicSeq`, `globalAmbiguityMax_genericCubicSeq`,
  `genericCubicSeq_achieves_corollary1_bound`, `isLowAmbiguityZone_genericCubicSeq_global`,
  `isLowAmbiguityZone_cubicPair`.
* Section V-C, Theorem 7, Eqs. (61)–(62):
  `quadraticPhaseSeq`, `norm_periodicCrossAmbiguity_quadraticPhaseSeq`,
  `norm_periodicAutoAmbiguity_quadraticPhaseSeq`,
  `norm_periodicAutoAmbiguity_quadraticPhaseSeq_int`.
* Section V-C, Theorem 8, Eq. (63):
  `isZeroAutoAmbiguityZone_quadraticPhaseSeq`,
  `isZeroAmbiguityZone_singleton_quadraticPhaseSeq`,
  `mul_gcd_quadraticPhaseSeq`, `rectZoneArea_quadraticPhaseSeq`,
  `norm_periodicAutoAmbiguity_quadraticPhaseSeq_boundary`,
  `exists_second_boundary_peak_quadraticPhaseSeq`,
  `not_isZeroAutoAmbiguityZone_enlarged_left_quadraticPhaseSeq`,
  `not_isZeroAutoAmbiguityZone_enlarged_right_quadraticPhaseSeq`,
  `theorem8_quadraticPhaseSeq_optimal_zaaz`.
* Section V-C, Construction 2, Eqs. (64)–(65):
  `quadraticPhaseZazFamily`, `isUnimodularFamily_quadraticPhaseZazFamily`,
  `injective_quadraticPhaseZazFamily`,
  `isZeroAmbiguityZone_quadraticPhaseZazFamily_general`,
  `isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd`,
  `isZeroAmbiguityZone_quadraticPhaseZazFamily`,
  `rectZoneArea_quadraticPhaseZazFamily`, `mul_zone_quadraticPhaseZazFamily`,
  `quadraticPhaseZazFamily_achieves_zaz_bound`.

## Formalization Notes

See `README.md#formalization-notes` for Construction 2's proof
(`JSAC1570751880_final.tex:781-786`):
- (`isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd` establishes the sharp ZAZ
  $(-(N/M)/d, (N/M)/d) \times (-d, d)$ with $d = \gcd(2a, N/M)$ for all $M \mid N$.)
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### Private Additive Character and Modular Arithmetic Helpers -/

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (N := N) x : ℂ) = ZMod.stdAddChar (N := N) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar (N := N) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma sum_stdAddChar_mul_left {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (N := N) (b * x) : ℂ) =
      if b = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
  simp_rw [mul_comm b]
  simpa [ZMod.card] using h

private lemma int_eq_zero_of_dvd_of_lt {d x : ℤ} (hdvd : d ∣ x) (hlow : -d < x) (hhigh : x < d) :
    x = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hd_pos : 0 < d := by omega
  have hk1 : -1 < k := by nlinarith
  have hk2 : k < 1 := by nlinarith
  have hk0 : k = 0 := by omega
  simp [hk0]

private lemma odd_of_prime_of_ge_five {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) : Odd p :=
  (Fact.out : p.Prime).odd_of_ne_two (by omega)

private lemma three_ne_zero_zmod_of_ge_five {p : ℕ} (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-! ### 1. Alltop Cubic Family and Generic Cubic Sequences -/

/-- The Alltop cubic sequence $u_j(t) = \omega_N^{t^3 + j t}$ on $\mathrm{ZMod}\, N$. -/
noncomputable def alltopCubicSeq {N : ℕ} [NeZero N] (j : ZMod N) (t : ZMod N) : ℂ :=
  (ZMod.stdAddChar (N := N) (t ^ 3 + j * t) : ℂ)

/-- Unfolding lemma for `alltopCubicSeq`. -/
theorem alltopCubicSeq_def {N : ℕ} [NeZero N] (j t : ZMod N) :
    alltopCubicSeq j t = (ZMod.stdAddChar (N := N) (t ^ 3 + j * t) : ℂ) := rfl

/-- Pointwise evaluation of `alltopCubicSeq`. -/
@[simp, grind =]
theorem alltopCubicSeq_apply {N : ℕ} [NeZero N] (j t : ZMod N) :
    alltopCubicSeq j t = (ZMod.stdAddChar (N := N) (t ^ 3 + j * t) : ℂ) := rfl

/-- The Alltop cubic sequence family $\mathcal{U} = \{\mathbf{u}_j : 0 \le j < N\}$ of size $N$
and period $N$. -/
noncomputable def alltopCubicFamily (N : ℕ) [NeZero N] (j : Fin N) : ZMod N → ℂ :=
  alltopCubicSeq (j : ZMod N)

/-- Unfolding lemma for `alltopCubicFamily`. -/
theorem alltopCubicFamily_def (N : ℕ) [NeZero N] (j : Fin N) :
    alltopCubicFamily N j = alltopCubicSeq (j : ZMod N) := rfl

/-- Pointwise evaluation of `alltopCubicFamily`. -/
@[simp, grind =]
theorem alltopCubicFamily_apply (N : ℕ) [NeZero N] (j : Fin N) (t : ZMod N) :
    alltopCubicFamily N j t = alltopCubicSeq (j : ZMod N) t := rfl

/-- The generic cubic sequence $u_{a,b,c}(t) = \omega_N^{a t^3 + b t^2 + c t}$ on
$\mathrm{ZMod}\, N$. -/
noncomputable def genericCubicSeq {N : ℕ} [NeZero N] (a b c : ZMod N) (t : ZMod N) : ℂ :=
  (ZMod.stdAddChar (N := N) (a * t ^ 3 + b * t ^ 2 + c * t) : ℂ)

/-- Unfolding lemma for `genericCubicSeq`. -/
theorem genericCubicSeq_def {N : ℕ} [NeZero N] (a b c t : ZMod N) :
    genericCubicSeq a b c t =
      (ZMod.stdAddChar (N := N) (a * t ^ 3 + b * t ^ 2 + c * t) : ℂ) := rfl

/-- Pointwise evaluation of `genericCubicSeq`. -/
@[simp, grind =]
theorem genericCubicSeq_apply {N : ℕ} [NeZero N] (a b c t : ZMod N) :
    genericCubicSeq a b c t =
      (ZMod.stdAddChar (N := N) (a * t ^ 3 + b * t ^ 2 + c * t) : ℂ) := rfl

/-- The Alltop cubic sequence `alltopCubicSeq j` is the special case `genericCubicSeq 1 0 j` of
the generic cubic sequence. -/
theorem alltopCubicSeq_eq_genericCubicSeq {N : ℕ} [NeZero N] (j : ZMod N) :
    alltopCubicSeq j = genericCubicSeq 1 0 j := by
  ext t
  simp

/-- Every generic cubic sequence is unimodular. -/
theorem isUnimodularSeq_genericCubicSeq {N : ℕ} [NeZero N] (a b c : ZMod N) :
    IsUnimodularSeq (genericCubicSeq a b c) := fun t ↦ by
  rw [genericCubicSeq_apply, norm_stdAddChar]

/-- Every Alltop cubic sequence is unimodular. -/
theorem isUnimodularSeq_alltopCubicSeq {N : ℕ} [NeZero N] (j : ZMod N) :
    IsUnimodularSeq (alltopCubicSeq j) := by
  rw [alltopCubicSeq_eq_genericCubicSeq]
  exact isUnimodularSeq_genericCubicSeq 1 0 j

/-- The Alltop cubic sequence family is unimodular. -/
theorem isUnimodularFamily_alltopCubicFamily (N : ℕ) [NeZero N] :
    IsUnimodularFamily (alltopCubicFamily N) := fun j ↦
  isUnimodularSeq_alltopCubicSeq (j : ZMod N)

/-- The Alltop cubic sequence family `alltopCubicFamily N` consists of $N$ distinct sequences. -/
theorem injective_alltopCubicFamily (N : ℕ) [NeZero N] :
    Function.Injective (alltopCubicFamily N) := by
  intro i j hij
  have h1 : alltopCubicFamily N i (1 : ZMod N) = alltopCubicFamily N j (1 : ZMod N) :=
    congrFun hij 1
  simp only [alltopCubicFamily_apply, alltopCubicSeq_apply, one_pow, mul_one] at h1
  have harg := add_left_cancel (ZMod.injective_stdAddChar h1)
  have hval := congrArg ZMod.val harg
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
  exact Fin.ext hval

/-- The shifted quadratic coefficient $x = b_1 - 3 a_2 \tau - b_2$ appearing in the periodic
cross-ambiguity function of two generic cubic sequences. -/
def cubicCrossShiftX {N : ℕ} (b₁ a₂ b₂ τ : ZMod N) : ZMod N :=
  b₁ - 3 * a₂ * τ - b₂

/-- Unfolding lemma for `cubicCrossShiftX`. -/
theorem cubicCrossShiftX_def {N : ℕ} (b₁ a₂ b₂ τ : ZMod N) :
    cubicCrossShiftX b₁ a₂ b₂ τ = b₁ - 3 * a₂ * τ - b₂ := rfl

/-- The shifted linear coefficient $y = c_1 - 3 a_2 \tau^2 - 2 b_2 \tau - c_2 + \nu$ appearing in
the periodic cross-ambiguity function of two generic cubic sequences. -/
def cubicCrossShiftY {N : ℕ} (c₁ a₂ b₂ c₂ τ ν : ZMod N) : ZMod N :=
  c₁ - 3 * a₂ * τ ^ 2 - 2 * b₂ * τ - c₂ + ν

/-- Unfolding lemma for `cubicCrossShiftY`. -/
theorem cubicCrossShiftY_def {N : ℕ} (c₁ a₂ b₂ c₂ τ ν : ZMod N) :
    cubicCrossShiftY c₁ a₂ b₂ c₂ τ ν = c₁ - 3 * a₂ * τ ^ 2 - 2 * b₂ * τ - c₂ + ν := rfl

/-- Exact factorization of the periodic cross-ambiguity function of two generic cubic sequences into
a unit-modulus phase factor and a cubic exponential sum. -/
theorem periodicCrossAmbiguity_genericCubicSeq {N : ℕ} [NeZero N]
    (a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ZMod N) :
    periodicCrossAmbiguity (genericCubicSeq a₁ b₁ c₁) (genericCubicSeq a₂ b₂ c₂) τ ν =
      star (genericCubicSeq a₂ b₂ c₂ τ) *
        ∑ t : ZMod N,
          (ZMod.stdAddChar (N := N)
            ((a₁ - a₂) * t ^ 3 +
              cubicCrossShiftX b₁ a₂ b₂ τ * t ^ 2 +
              cubicCrossShiftY c₁ a₂ b₂ c₂ τ ν * t) : ℂ) := by
  rw [periodicCrossAmbiguity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [genericCubicSeq_apply, star_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [cubicCrossShiftX_def, cubicCrossShiftY_def]
  ring

/-- Magnitude reduction of the periodic cross-ambiguity function of two generic cubic sequences to
the modulus of a cubic exponential sum. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq {N : ℕ} [NeZero N]
    (a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ZMod N) :
    ‖periodicCrossAmbiguity (genericCubicSeq a₁ b₁ c₁) (genericCubicSeq a₂ b₂ c₂) τ ν‖ =
      ‖∑ t : ZMod N,
        (ZMod.stdAddChar (N := N)
          ((a₁ - a₂) * t ^ 3 +
            cubicCrossShiftX b₁ a₂ b₂ τ * t ^ 2 +
            cubicCrossShiftY c₁ a₂ b₂ c₂ τ ν * t) : ℂ)‖ := by
  rw [periodicCrossAmbiguity_genericCubicSeq, norm_mul, norm_star,
    isUnimodularSeq_genericCubicSeq a₂ b₂ c₂ τ, one_mul]

/-! ### 2. Four-Branch Cross-Ambiguity Distribution of Generic Cubic Sequences -/

/-- Branch 1 of the cross-ambiguity distribution of generic cubic sequences: when $a_1 = a_2$,
$x = 0$, and $y = 0$ in $\mathrm{ZMod}\, p$, the periodic cross-ambiguity magnitude equals $p$. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_eq_prime
    {p : ℕ} [NeZero p] {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ZMod p}
    (ha : a₁ = a₂) (hx : cubicCrossShiftX b₁ a₂ b₂ τ = 0)
    (hy : cubicCrossShiftY c₁ a₂ b₂ c₂ τ ν = 0) :
    ‖periodicCrossAmbiguity (genericCubicSeq a₁ b₁ c₁) (genericCubicSeq a₂ b₂ c₂) τ ν‖ =
      (p : ℝ) := by
  rw [norm_periodicCrossAmbiguity_genericCubicSeq, ha, sub_self]
  simp_rw [zero_mul, zero_add]
  exact norm_sum_stdAddChar_quad_eq_of_eq_zero_of_eq_zero hx hy

/-- Branch 2 of the cross-ambiguity distribution of generic cubic sequences: for an odd prime $p$,
when $a_1 = a_2$ and $x \ne 0$ in $\mathrm{ZMod}\, p$, the periodic cross-ambiguity magnitude
equals $\sqrt{p}$. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_eq_sqrt
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ZMod p}
    (ha : a₁ = a₂) (hx : cubicCrossShiftX b₁ a₂ b₂ τ ≠ 0) :
    ‖periodicCrossAmbiguity (genericCubicSeq a₁ b₁ c₁) (genericCubicSeq a₂ b₂ c₂) τ ν‖ =
      Real.sqrt p := by
  rw [norm_periodicCrossAmbiguity_genericCubicSeq, ha, sub_self]
  simp_rw [zero_mul, zero_add]
  exact norm_sum_stdAddChar_quad_eq_sqrt_of_ne_zero hp hx _

/-- Branch 3 of the cross-ambiguity distribution of generic cubic sequences: when $a_1 = a_2$,
$x = 0$, and $y \ne 0$ in $\mathrm{ZMod}\, p$, the periodic cross-ambiguity magnitude vanishes. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_eq_zero
    {p : ℕ} [NeZero p] {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ZMod p}
    (ha : a₁ = a₂) (hx : cubicCrossShiftX b₁ a₂ b₂ τ = 0)
    (hy : cubicCrossShiftY c₁ a₂ b₂ c₂ τ ν ≠ 0) :
    ‖periodicCrossAmbiguity (genericCubicSeq a₁ b₁ c₁) (genericCubicSeq a₂ b₂ c₂) τ ν‖ = 0 := by
  rw [norm_periodicCrossAmbiguity_genericCubicSeq, ha, sub_self]
  simp_rw [zero_mul, zero_add]
  exact norm_sum_stdAddChar_quad_eq_zero_of_eq_zero_of_ne_zero hx hy

/-- Branch 4 of the cross-ambiguity distribution of generic cubic sequences: for an odd prime $p$,
when $a_1 \ne a_2$ in $\mathrm{ZMod}\, p$, the periodic cross-ambiguity magnitude is bounded by
$2\sqrt{p}$. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_le_two_mul_sqrt
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ZMod p}
    (ha : a₁ ≠ a₂) :
    ‖periodicCrossAmbiguity (genericCubicSeq a₁ b₁ c₁) (genericCubicSeq a₂ b₂ c₂) τ ν‖ ≤
      2 * Real.sqrt p := by
  rw [norm_periodicCrossAmbiguity_genericCubicSeq]
  exact norm_sum_stdAddChar_cubic_le hp (sub_ne_zero.mpr ha) _ _

/-- Integer-divisibility form of Branch 1 of the cross-ambiguity distribution of generic cubic
sequences: when $a_1 \equiv a_2 \pmod p$, $p \mid (b_1 - 3 a_2 \tau - b_2)$, and
$p \mid (c_1 - 3 a_2 \tau^2 - 2 b_2 \tau - c_2 + \nu)$, the cross-ambiguity magnitude equals
$p$. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_int_eq_prime
    {p : ℕ} [NeZero p] {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ℤ}
    (ha : (a₁ : ZMod p) = (a₂ : ZMod p))
    (hx : (p : ℤ) ∣ (b₁ - 3 * a₂ * τ - b₂))
    (hy : (p : ℤ) ∣ (c₁ - 3 * a₂ * τ ^ 2 - 2 * b₂ * τ - c₂ + ν)) :
    ‖periodicCrossAmbiguity
        (genericCubicSeq (a₁ : ZMod p) (b₁ : ZMod p) (c₁ : ZMod p))
        (genericCubicSeq (a₂ : ZMod p) (b₂ : ZMod p) (c₂ : ZMod p))
        (τ : ZMod p) (ν : ZMod p)‖ = (p : ℝ) := by
  refine norm_periodicCrossAmbiguity_genericCubicSeq_eq_prime ha ?_ ?_
  · have hx0 : (((b₁ - 3 * a₂ * τ - b₂ : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
    simpa [cubicCrossShiftX_def] using hx0
  · have hy0 : (((c₁ - 3 * a₂ * τ ^ 2 - 2 * b₂ * τ - c₂ + ν : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy
    simpa [cubicCrossShiftY_def] using hy0

/-- Integer-divisibility form of Branch 2 of the cross-ambiguity distribution of generic cubic
sequences: for an odd prime $p$, when $a_1 \equiv a_2 \pmod p$ and
$p \nmid (b_1 - 3 a_2 \tau - b_2)$, the cross-ambiguity magnitude equals $\sqrt{p}$. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_int_eq_sqrt
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ℤ}
    (ha : (a₁ : ZMod p) = (a₂ : ZMod p))
    (hx : ¬ (p : ℤ) ∣ (b₁ - 3 * a₂ * τ - b₂)) :
    ‖periodicCrossAmbiguity
        (genericCubicSeq (a₁ : ZMod p) (b₁ : ZMod p) (c₁ : ZMod p))
        (genericCubicSeq (a₂ : ZMod p) (b₂ : ZMod p) (c₂ : ZMod p))
        (τ : ZMod p) (ν : ZMod p)‖ = Real.sqrt p := by
  refine norm_periodicCrossAmbiguity_genericCubicSeq_eq_sqrt hp ha fun hx0 ↦ hx ?_
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa [cubicCrossShiftX_def] using hx0

/-- Integer-divisibility form of Branch 3 of the cross-ambiguity distribution of generic cubic
sequences: when $a_1 \equiv a_2 \pmod p$, $p \mid (b_1 - 3 a_2 \tau - b_2)$, and
$p \nmid (c_1 - 3 a_2 \tau^2 - 2 b_2 \tau - c_2 + \nu)$, the cross-ambiguity magnitude equals
$0$. -/
theorem norm_periodicCrossAmbiguity_genericCubicSeq_int_eq_zero
    {p : ℕ} [NeZero p] {a₁ b₁ c₁ a₂ b₂ c₂ τ ν : ℤ}
    (ha : (a₁ : ZMod p) = (a₂ : ZMod p))
    (hx : (p : ℤ) ∣ (b₁ - 3 * a₂ * τ - b₂))
    (hy : ¬ (p : ℤ) ∣ (c₁ - 3 * a₂ * τ ^ 2 - 2 * b₂ * τ - c₂ + ν)) :
    ‖periodicCrossAmbiguity
        (genericCubicSeq (a₁ : ZMod p) (b₁ : ZMod p) (c₁ : ZMod p))
        (genericCubicSeq (a₂ : ZMod p) (b₂ : ZMod p) (c₂ : ZMod p))
        (τ : ZMod p) (ν : ZMod p)‖ = 0 := by
  refine norm_periodicCrossAmbiguity_genericCubicSeq_eq_zero ha ?_ (fun hy0 ↦ hy ?_)
  · have hx0 : (((b₁ - 3 * a₂ * τ - b₂ : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
    simpa [cubicCrossShiftX_def] using hx0
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [cubicCrossShiftY_def] using hy0

/-! ### 3. Auto-Ambiguity Distribution and Global Optimality of Generic Cubic Sequences -/

/-- Three-valued periodic auto-ambiguity distribution of a generic cubic sequence
$u_{a,b,c}(t) = \omega_p^{a t^3 + b t^2 + c t}$ for any prime $p \ge 5$ and $a \ne 0$:
$$
  \|AF_{u_{a,b,c}}(\tau, \nu)\| = \begin{cases}
    p & \text{if } \tau = 0 \text{ and } \nu = 0, \\
    0 & \text{if } \tau = 0 \text{ and } \nu \ne 0, \\
    \sqrt{p} & \text{otherwise.}
  \end{cases}
$$ -/
theorem norm_periodicAutoAmbiguity_genericCubicSeq
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b c τ ν : ZMod p) :
    ‖periodicAutoAmbiguity (genericCubicSeq a b c) τ ν‖ =
      if τ = 0 ∧ ν = 0 then (p : ℝ)
      else if τ = 0 ∧ ν ≠ 0 then 0
      else Real.sqrt p := by
  rw [periodicAutoAmbiguity_def]
  have hp_odd : Odd p := odd_of_prime_of_ge_five hp
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod_of_ge_five hp
  by_cases hτ : τ = 0
  · subst hτ
    have hx : cubicCrossShiftX b a b 0 = 0 := by
      simp [cubicCrossShiftX_def]
    have hy_eq : cubicCrossShiftY c a b c 0 ν = ν := by
      simp [cubicCrossShiftY_def]
    by_cases hν : ν = 0
    · subst hν
      simp only [and_self, ↓reduceIte]
      exact norm_periodicCrossAmbiguity_genericCubicSeq_eq_prime rfl hx (by simp [hy_eq])
    · simp only [hν, and_false, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
      exact norm_periodicCrossAmbiguity_genericCubicSeq_eq_zero rfl hx (by simpa [hy_eq] using hν)
  · simp only [hτ, false_and, ↓reduceIte]
    have hx : cubicCrossShiftX b a b τ ≠ 0 := by
      rw [cubicCrossShiftX_def, show b - 3 * a * τ - b = -(3 * a * τ) by ring, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero h3 ha) hτ
    exact norm_periodicCrossAmbiguity_genericCubicSeq_eq_sqrt hp_odd rfl hx

/-- For any prime $p \ge 5$ and $a \ne 0$, the singleton family $\{u_{a,b,c}\}$ has global
periodic auto-ambiguity sidelobes bounded by $\sqrt{p}$. -/
theorem isGlobalAutoAmbiguityBounded_genericCubicSeq
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b c : ZMod p) :
    IsGlobalAutoAmbiguityBounded (fun _ : Fin 1 ↦ genericCubicSeq a b c) (Real.sqrt p) := by
  refine ⟨Real.sqrt_nonneg p, fun _ τ ν hne ↦ ?_⟩
  rw [norm_periodicAutoAmbiguity_genericCubicSeq hp ha b c τ ν]
  have hnot : ¬ (τ = 0 ∧ ν = 0) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rw [ite_eq_right hnot]
  split_ifs
  · exact Real.sqrt_nonneg p
  · exact le_rfl

/-- For any prime $p \ge 5$ and $a \ne 0$, the maximum periodic auto-ambiguity sidelobe magnitude
$\theta_A$ of the singleton generic cubic sequence family $\{u_{a,b,c}\}$ equals $\sqrt{p}$. -/
theorem autoAmbiguityMax_genericCubicSeq
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b c : ZMod p) :
    autoAmbiguityMax (fun _ : Fin 1 ↦ genericCubicSeq a b c) = Real.sqrt p := by
  apply le_antisymm
  · have hsup :
        ((Finset.univ ×ˢ ((Finset.univ ×ˢ Finset.univ).filter
            (fun q : ZMod p × ZMod p ↦ q ≠ (0, 0)))).sup
          (fun x : Fin 1 × (ZMod p × ZMod p) ↦
            ‖periodicAutoAmbiguity (genericCubicSeq a b c) x.2.1 x.2.2‖₊)) ≤
          Real.toNNReal (Real.sqrt p) := by
      refine Finset.sup_le fun x hx ↦ ?_
      have hne : x.2 ≠ (0, 0) := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg p)]
      exact (isGlobalAutoAmbiguityBounded_genericCubicSeq hp ha b c).2 x.1 x.2.1 x.2.2 hne
    exact (NNReal.coe_le_coe.mpr hsup).trans (by rw [Real.coe_toNNReal _ (Real.sqrt_nonneg p)])
  · have h10 : ((1 : ZMod p), (0 : ZMod p)) ≠ (0, 0) := by
      intro h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (Prod.ext_iff.mp h).1
    have hle := norm_periodicAutoAmbiguity_le_autoAmbiguityMax
      (fun _ : Fin 1 ↦ genericCubicSeq a b c) 0 h10
    rw [norm_periodicAutoAmbiguity_genericCubicSeq hp ha b c 1 0] at hle
    simpa [one_ne_zero] using hle

/-- For any prime $p \ge 5$ and $a \ne 0$, the global maximum periodic ambiguity magnitude
$\theta_{\max}$ of the singleton generic cubic sequence family $\{u_{a,b,c}\}$ equals
$\sqrt{p}$, achieving the single-sequence global ambiguity lower bound with equality. -/
theorem globalAmbiguityMax_genericCubicSeq
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b c : ZMod p) :
    globalAmbiguityMax (fun _ : Fin 1 ↦ genericCubicSeq a b c) = Real.sqrt p := by
  rw [globalAmbiguityMax_def, autoAmbiguityMax_genericCubicSeq hp ha b c]
  have hcross : crossAmbiguityMax (fun _ : Fin 1 ↦ genericCubicSeq a b c) = 0 := by
    rw [crossAmbiguityMax_def]
    have hempty :
        (((Finset.univ ×ˢ Finset.univ).filter (fun jk : Fin 1 × Fin 1 ↦ jk.1 ≠ jk.2)) ×ˢ
          (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hne : x.1.1 ≠ x.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      exact hne (Subsingleton.elim _ _)
    rw [hempty, Finset.sup_empty, NNReal.bot_eq_zero, NNReal.coe_zero]
  rw [hcross, max_eq_left (Real.sqrt_nonneg p)]

/-- For any prime $p \ge 5$ and $a \ne 0$, the singleton generic cubic sequence family
$\{u_{a,b,c}\}$ attains the global ambiguity lower bound $\theta_{\max} \ge \sqrt{p}$ with exact
equality. -/
theorem genericCubicSeq_achieves_corollary1_bound
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b c : ZMod p) :
    Real.sqrt (p : ℝ) ≤ globalAmbiguityMax (fun _ : Fin 1 ↦ genericCubicSeq a b c) ∧
      globalAmbiguityMax (fun _ : Fin 1 ↦ genericCubicSeq a b c) = Real.sqrt (p : ℝ) ∧
      (∀ θ : ℝ, IsLowAmbiguityZone (fun _ : Fin 1 ↦ genericCubicSeq a b c) (rectZone p p) θ →
        Real.sqrt (p : ℝ) ≤ θ) := by
  have hu : IsUnimodularFamily (fun _ : Fin 1 ↦ genericCubicSeq a b c) := fun _ ↦
    isUnimodularSeq_genericCubicSeq a b c
  have hp1 : 1 < 1 * p := by omega
  refine ⟨sqrt_le_globalAmbiguityMax hu le_rfl hp1, globalAmbiguityMax_genericCubicSeq hp ha b c,
    fun θ hLAZ ↦ unimodular_global_ambiguity_lower_bound hu hp1 hLAZ⟩

/-- For any prime $p \ge 5$ and $a \ne 0$, the singleton generic cubic sequence family
$\{u_{a,b,c}\}$ has a periodic low ambiguity zone on the full period box
$(-p, p) \times (-p, p)$ with threshold $\sqrt{p}$. -/
theorem isLowAmbiguityZone_genericCubicSeq_global
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b c : ZMod p) :
    IsLowAmbiguityZone (fun _ : Fin 1 ↦ genericCubicSeq a b c) (rectZone p p) (Real.sqrt p) := by
  refine ⟨Real.sqrt_nonneg p, ?_, ?_⟩
  · intro j q hq hq0
    rw [mem_rectZone] at hq
    have hcast_ne : ((q.1 : ZMod p), (q.2 : ZMod p)) ≠ (0, 0) := by
      intro h0
      have h1 : (p : ℤ) ∣ q.1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd q.1 p).mp (Prod.ext_iff.mp h0).1
      have h2 : (p : ℤ) ∣ q.2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd q.2 p).mp (Prod.ext_iff.mp h0).2
      exact hq0 (Prod.ext (int_eq_zero_of_dvd_of_lt h1 hq.1 hq.2.1)
        (int_eq_zero_of_dvd_of_lt h2 hq.2.2.1 hq.2.2.2))
    exact (isGlobalAutoAmbiguityBounded_genericCubicSeq hp ha b c).2 j _ _ hcast_ne
  · intro j k hjk
    exact (hjk (Subsingleton.elim j k)).elim

/-- For any prime $p \ge 5$ and integer shift $c < p$, the two-sequence cubic family
$\{u_{1,0,0}, u_{1,0,c}\}$ with $u_{1,0,0}(t) = \omega_p^{t^3}$ and
$u_{1,0,c}(t) = \omega_p^{t^3 + c t}$ has a periodic low ambiguity zone on
$(-p, p) \times (-Z_y, Z_y)$ with $Z_y = \min(c, p - c)$ and threshold $\sqrt{p}$. -/
theorem isLowAmbiguityZone_cubicPair
    {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {c : ℕ} (hc : c < p) :
    IsLowAmbiguityZone
      (![genericCubicSeq (N := p) 1 0 0, genericCubicSeq (N := p) 1 0 (c : ZMod p)] :
        Fin 2 → ZMod p → ℂ)
      (rectZone p (min c (p - c))) (Real.sqrt p) := by
  have hp_odd : Odd p := odd_of_prime_of_ge_five hp
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod_of_ge_five hp
  have hZy_le_c : min c (p - c) ≤ c := Nat.min_le_left c (p - c)
  have hZy_le_pc : min c (p - c) ≤ p - c := Nat.min_le_right c (p - c)
  refine ⟨Real.sqrt_nonneg p, ?_, ?_⟩
  · intro j q hq hq0
    rw [mem_rectZone] at hq
    have hcast_ne : ((q.1 : ZMod p), (q.2 : ZMod p)) ≠ (0, 0) := by
      intro h0
      have h1 : (p : ℤ) ∣ q.1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd q.1 p).mp (Prod.ext_iff.mp h0).1
      have h2 : (p : ℤ) ∣ q.2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd q.2 p).mp (Prod.ext_iff.mp h0).2
      exact hq0 (Prod.ext (int_eq_zero_of_dvd_of_lt h1 hq.1 hq.2.1)
        (int_eq_zero_of_dvd_of_lt h2 (by omega) (by omega)))
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (isGlobalAutoAmbiguityBounded_genericCubicSeq hp
        (a := 1) one_ne_zero 0 0).2 0 (q.1 : ZMod p) (q.2 : ZMod p) hcast_ne
    · exact (isGlobalAutoAmbiguityBounded_genericCubicSeq hp
        (a := 1) one_ne_zero 0 (c : ZMod p)).2 0 (q.1 : ZMod p) (q.2 : ZMod p) hcast_ne
  · rintro j k hjk ⟨τ, ν⟩ hmem
    rw [mem_rectZone] at hmem
    dsimp at hmem ⊢
    have hcross : ∀ (c₁ c₂ : ℤ), (c₁ = 0 ∧ c₂ = (c : ℤ) ∨ c₁ = (c : ℤ) ∧ c₂ = 0) →
        ‖periodicCrossAmbiguity
            (genericCubicSeq (N := p) 1 0 (c₁ : ZMod p))
            (genericCubicSeq (N := p) 1 0 (c₂ : ZMod p))
            (τ : ZMod p) (ν : ZMod p)‖ ≤ Real.sqrt p := by
      intro c₁ c₂ hc_eq
      by_cases hτ : (τ : ZMod p) = 0
      · have hx : cubicCrossShiftX (0 : ZMod p) 1 0 (τ : ZMod p) = 0 := by
          simp [cubicCrossShiftX_def, hτ]
        have hy : cubicCrossShiftY (c₁ : ZMod p) 1 0 (c₂ : ZMod p) (τ : ZMod p) (ν : ZMod p) ≠
            0 := by
          rw [cubicCrossShiftY_def, hτ]
          intro hy0
          have hy_int : (((c₁ - c₂ + ν : ℤ) : ZMod p)) = 0 := by
            push_cast
            simpa using hy0
          have hdvd : (p : ℤ) ∣ (c₁ - c₂ + ν) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy_int
          have h0 : c₁ - c₂ + ν = 0 :=
            int_eq_zero_of_dvd_of_lt hdvd (by omega) (by omega)
          omega
        rw [norm_periodicCrossAmbiguity_genericCubicSeq_eq_zero rfl hx hy]
        exact Real.sqrt_nonneg p
      · have hx : cubicCrossShiftX (0 : ZMod p) 1 0 (τ : ZMod p) ≠ 0 := by
          rw [cubicCrossShiftX_def, show (0 : ZMod p) - 3 * 1 * (τ : ZMod p) - 0 =
              -(3 * (τ : ZMod p)) by ring, neg_ne_zero]
          exact mul_ne_zero h3 hτ
        rw [norm_periodicCrossAmbiguity_genericCubicSeq_eq_sqrt hp_odd rfl hx]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact (hjk rfl).elim
    · simpa using hcross 0 (c : ℤ) (Or.inl ⟨rfl, rfl⟩)
    · simpa using hcross (c : ℤ) 0 (Or.inr ⟨rfl, rfl⟩)
    · exact (hjk rfl).elim

/-! ### 4. Quadratic Phase Sequences and Maximum Zero Auto-Ambiguity Zone -/

/-- The quadratic phase sequence $u_{a,b}(t) = \omega_N^{a t^2 + b t}$ on $\mathrm{ZMod}\, N$. -/
noncomputable def quadraticPhaseSeq {N : ℕ} [NeZero N] (a b : ZMod N) (t : ZMod N) : ℂ :=
  (ZMod.stdAddChar (N := N) (a * t ^ 2 + b * t) : ℂ)

/-- Unfolding lemma for `quadraticPhaseSeq`. -/
theorem quadraticPhaseSeq_def {N : ℕ} [NeZero N] (a b t : ZMod N) :
    quadraticPhaseSeq a b t = (ZMod.stdAddChar (N := N) (a * t ^ 2 + b * t) : ℂ) := rfl

/-- Pointwise evaluation of `quadraticPhaseSeq`. -/
@[simp, grind =]
theorem quadraticPhaseSeq_apply {N : ℕ} [NeZero N] (a b t : ZMod N) :
    quadraticPhaseSeq a b t = (ZMod.stdAddChar (N := N) (a * t ^ 2 + b * t) : ℂ) := rfl

/-- A quadratic phase sequence `quadraticPhaseSeq a b` is the special case
`genericCubicSeq 0 a b` of a generic cubic sequence with vanishing cubic coefficient. -/
theorem quadraticPhaseSeq_eq_genericCubicSeq {N : ℕ} [NeZero N] (a b : ZMod N) :
    quadraticPhaseSeq a b = genericCubicSeq 0 a b := by
  ext t
  simp

/-- Every quadratic phase sequence is unimodular. -/
theorem isUnimodularSeq_quadraticPhaseSeq {N : ℕ} [NeZero N] (a b : ZMod N) :
    IsUnimodularSeq (quadraticPhaseSeq a b) := fun t ↦ by
  rw [quadraticPhaseSeq_apply, norm_stdAddChar]

/-- Exact evaluation of the periodic cross-ambiguity function between two quadratic phase sequences
sharing the same quadratic coefficient $a$. -/
theorem periodicCrossAmbiguity_quadraticPhaseSeq {N : ℕ} [NeZero N]
    (a b₁ b₂ τ ν : ZMod N) :
    periodicCrossAmbiguity (quadraticPhaseSeq a b₁) (quadraticPhaseSeq a b₂) τ ν =
      if ν = 2 * a * τ - b₁ + b₂ then star (quadraticPhaseSeq a b₂ τ) * (N : ℂ) else 0 := by
  rw [quadraticPhaseSeq_eq_genericCubicSeq a b₁, quadraticPhaseSeq_eq_genericCubicSeq a b₂,
    periodicCrossAmbiguity_genericCubicSeq, sub_self]
  simp_rw [zero_mul, zero_add]
  have hx : cubicCrossShiftX a 0 a τ = 0 := by
    rw [cubicCrossShiftX_def]; ring
  have hy : cubicCrossShiftY b₁ 0 a b₂ τ ν = ν - (2 * a * τ - b₁ + b₂) := by
    rw [cubicCrossShiftY_def]; ring
  rw [hx, hy]
  simp_rw [zero_mul, zero_add]
  rw [sum_stdAddChar_mul_left, ← quadraticPhaseSeq_eq_genericCubicSeq]
  simp only [sub_eq_zero]
  split_ifs <;> ring

/-- Exact cross-ambiguity magnitude distribution between two quadratic phase sequences
$u_{a,b_1}$ and $u_{a,b_2}$ sharing quadratic coefficient $a$:
$$
  \|AF_{u_{a,b_1}, u_{a,b_2}}(\tau, \nu)\| = \begin{cases}
    N & \text{if } \nu = 2 a \tau - b_1 + b_2 \text{ in } \mathrm{ZMod}\, N, \\
    0 & \text{otherwise.}
  \end{cases}
$$ -/
theorem norm_periodicCrossAmbiguity_quadraticPhaseSeq {N : ℕ} [NeZero N]
    (a b₁ b₂ τ ν : ZMod N) :
    ‖periodicCrossAmbiguity (quadraticPhaseSeq a b₁) (quadraticPhaseSeq a b₂) τ ν‖ =
      if ν = 2 * a * τ - b₁ + b₂ then (N : ℝ) else 0 := by
  rw [periodicCrossAmbiguity_quadraticPhaseSeq]
  split_ifs
  · rw [norm_mul, norm_star, isUnimodularSeq_quadraticPhaseSeq a b₂ τ, one_mul,
      Complex.norm_natCast]
  · exact norm_zero

/-- Auto-ambiguity magnitude distribution of an $N$-periodic quadratic phase sequence
$u_{a,b}(t) = \omega_N^{a t^2 + b t}$:
$$
  \|AF_{u_{a,b}}(\tau, \nu)\| = \begin{cases}
    N & \text{if } \nu = 2 a \tau \text{ in } \mathrm{ZMod}\, N, \\
    0 & \text{otherwise.}
  \end{cases}
$$ -/
theorem norm_periodicAutoAmbiguity_quadraticPhaseSeq {N : ℕ} [NeZero N]
    (a b τ ν : ZMod N) :
    ‖periodicAutoAmbiguity (quadraticPhaseSeq a b) τ ν‖ =
      if ν = 2 * a * τ then (N : ℝ) else 0 := by
  rw [periodicAutoAmbiguity_def, norm_periodicCrossAmbiguity_quadraticPhaseSeq]
  have hsub : 2 * a * τ - b + b = 2 * a * τ := by ring
  rw [hsub]

/-- Integer-congruence form of the auto-ambiguity magnitude distribution of a quadratic phase
sequence: $\|AF_{u_{a,b}}(\tau, \nu)\| = N$ if $\nu \equiv 2 a \tau \pmod N$ and $0$ otherwise. -/
theorem norm_periodicAutoAmbiguity_quadraticPhaseSeq_int {N : ℕ} [NeZero N]
    (a b τ ν : ℤ) :
    ‖periodicAutoAmbiguity (quadraticPhaseSeq (a : ZMod N) (b : ZMod N))
      (τ : ZMod N) (ν : ZMod N)‖ =
      if ν ≡ 2 * a * τ [ZMOD N] then (N : ℝ) else 0 := by
  rw [norm_periodicAutoAmbiguity_quadraticPhaseSeq]
  have hiff : ((ν : ZMod N) = 2 * (a : ZMod N) * (τ : ZMod N)) ↔ ν ≡ 2 * a * τ [ZMOD N] := by
    rw [show 2 * (a : ZMod N) * (τ : ZMod N) = (((2 * a * τ : ℤ) : ZMod N)) by push_cast; ring]
    exact ZMod.intCast_eq_intCast_iff ν (2 * a * τ) N
  by_cases h : (ν : ZMod N) = 2 * (a : ZMod N) * (τ : ZMod N)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hm ↦ h (hiff.mpr hm))]

/-- Every $N$-periodic quadratic phase sequence $u_{a,b}(t) = \omega_N^{a t^2 + b t}$ has a
periodic zero auto-ambiguity zone on $(-N/r, N/r) \times (-r, r)$ where $r = \gcd(2a, N)$. -/
theorem isZeroAutoAmbiguityZone_quadraticPhaseSeq
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b)
      (rectZone (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N)) := by
  set r : ℕ := Nat.gcd (2 * a) N
  have hN_pos : 0 < N := NeZero.pos N
  have hr_dvd_N : r ∣ N := Nat.gcd_dvd_right (2 * a) N
  have hr_dvd_2a : r ∣ 2 * a := Nat.gcd_dvd_left (2 * a) N
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd_N hN_pos
  rintro ⟨τ, ν⟩ hmem hne
  rw [mem_rectZone] at hmem
  dsimp at hmem ⊢
  rw [ ← norm_eq_zero, norm_periodicAutoAmbiguity_quadraticPhaseSeq]
  refine ite_eq_right fun hcong ↦ hne ?_
  have hdvdN : (N : ℤ) ∣ (2 * (a : ℤ) * τ - ν) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    push_cast
    rw [hcong, sub_self]
  have hr_dvd_diff : (r : ℤ) ∣ (2 * (a : ℤ) * τ - ν) :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hr_dvd_N) hdvdN
  have hr_dvd_2aτ : (r : ℤ) ∣ 2 * (a : ℤ) * τ := by
    have h1 : (r : ℤ) ∣ ((2 * a : ℕ) : ℤ) := Int.ofNat_dvd.mpr hr_dvd_2a
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    exact dvd_mul_of_dvd_left h1 τ
  have hr_dvd_ν : (r : ℤ) ∣ ν := by
    have hsub := Int.dvd_sub hr_dvd_2aτ hr_dvd_diff
    rwa [sub_sub_cancel] at hsub
  have hν0 : ν = 0 := int_eq_zero_of_dvd_of_lt hr_dvd_ν hmem.2.2.1 hmem.2.2.2
  rw [hν0, sub_zero] at hdvdN
  have hcop : Nat.Coprime ((2 * a) / r) (N / r) := Nat.coprime_div_gcd_div_gcd hr_pos
  have hN_eq : r * (N / r) = N := Nat.mul_div_cancel' hr_dvd_N
  have h2a_eq : r * ((2 * a) / r) = 2 * a := Nat.mul_div_cancel' hr_dvd_2a
  have hdvd_nat : N ∣ (2 * a) * τ.natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul,
      show (2 * (a : ℤ)).natAbs = 2 * a by omega] at hdvdN
    exact hdvdN
  have hdvd_mul : r * (N / r) ∣ r * (((2 * a) / r) * τ.natAbs) := by
    rwa [← mul_assoc, h2a_eq, hN_eq]
  have hdvd_div : (N / r) ∣ ((2 * a) / r) * τ.natAbs :=
    (Nat.mul_dvd_mul_iff_left hr_pos).mp hdvd_mul
  have hdvd_τ_nat : (N / r) ∣ τ.natAbs := hcop.symm.dvd_of_dvd_mul_left hdvd_div
  have hdvd_τ : ((N / r : ℕ) : ℤ) ∣ τ :=
    Int.natCast_dvd.mpr hdvd_τ_nat
  have hτ0 : τ = 0 := int_eq_zero_of_dvd_of_lt hdvd_τ hmem.1 hmem.2.1
  exact Prod.ext hτ0 hν0

/-- The singleton family $\{u_{a,b}\}$ of an $N$-periodic quadratic phase sequence has periodic
zero ambiguity zone $(-N/r, N/r) \times (-r, r)$ where $r = \gcd(2a, N)$. -/
theorem isZeroAmbiguityZone_singleton_quadraticPhaseSeq
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    IsZeroAmbiguityZone (fun _ : Fin 1 ↦ quadraticPhaseSeq (a : ZMod N) b)
      (rectZone (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N)) := by
  rw [isZeroAmbiguityZone_iff]
  refine ⟨fun _ p hp hp0 ↦ isZeroAutoAmbiguityZone_quadraticPhaseSeq a b p hp hp0,
    fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim⟩

/-- The dimensions $Z_x = N / \gcd(2a, N)$ and $Z_y = \gcd(2a, N)$ of the quadratic phase zero
auto-ambiguity zone satisfy $Z_x Z_y = N$, achieving the single-sequence ZAZ bound $Z_x Z_y \le N$
with equality. -/
theorem mul_gcd_quadraticPhaseSeq (N a : ℕ) :
    (N / Nat.gcd (2 * a) N) * Nat.gcd (2 * a) N = N :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right (2 * a) N)

/-- The geometric area `rectZoneArea (N / gcd(2a, N)) (gcd(2a, N))` of the quadratic phase zero
auto-ambiguity zone equals $4N$. -/
theorem rectZoneArea_quadraticPhaseSeq (N a : ℕ) :
    rectZoneArea (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N) = 4 * N := by
  rw [rectZoneArea_def, mul_assoc, mul_gcd_quadraticPhaseSeq]

/-- Boundary sharpness of the quadratic phase zero auto-ambiguity zone: at the boundary shift
$(\tau, \nu) = (N / \gcd(2a, N), 0)$, the periodic auto-ambiguity function has peak magnitude
$N$. -/
theorem norm_periodicAutoAmbiguity_quadraticPhaseSeq_boundary
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    ‖periodicAutoAmbiguity (quadraticPhaseSeq (a : ZMod N) b)
      ((N / Nat.gcd (2 * a) N : ℕ) : ZMod N) 0‖ = (N : ℝ) := by
  rw [norm_periodicAutoAmbiguity_quadraticPhaseSeq]
  set r : ℕ := Nat.gcd (2 * a) N
  have hmul : (2 * a) * (N / r) = ((2 * a) / r) * N := by
    calc
      (2 * a) * (N / r) = (((2 * a) / r) * r) * (N / r) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left (2 * a) N)]
      _ = ((2 * a) / r) * (r * (N / r)) := by ring
      _ = ((2 * a) / r) * N := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right (2 * a) N)]
  have hzero : (0 : ZMod N) = 2 * (a : ZMod N) * ((N / r : ℕ) : ZMod N) := by
    have hcast : 2 * (a : ZMod N) * ((N / r : ℕ) : ZMod N) =
        (((2 * a) * (N / r) : ℕ) : ZMod N) := by
      push_cast; ring
    rw [hcast, hmul, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  exact ite_eq_left hzero

/-- Second boundary peak of a quadratic phase sequence: for $r = \gcd(2a, N)$ and
$0 \le h < N / r$ solving $\frac{2a}{r} h \equiv 1 \pmod{N / r}$, the periodic auto-ambiguity
of `quadraticPhaseSeq (a : ZMod N) b` at $(h, r)$ has peak magnitude $N$. -/
theorem exists_second_boundary_peak_quadraticPhaseSeq
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    ∃ h : ℕ, h < N / Nat.gcd (2 * a) N ∧
      (((2 * a) / Nat.gcd (2 * a) N) * h) ≡ 1 [MOD (N / Nat.gcd (2 * a) N)] ∧
      ‖periodicAutoAmbiguity (quadraticPhaseSeq (a : ZMod N) b)
        (h : ZMod N) ((Nat.gcd (2 * a) N : ℕ) : ZMod N)‖ = (N : ℝ) := by
  set r : ℕ := Nat.gcd (2 * a) N
  set q : ℕ := N / r
  set u : ℕ := (2 * a) / r
  have hN_pos : 0 < N := NeZero.pos N
  have hr_dvd_N : r ∣ N := Nat.gcd_dvd_right (2 * a) N
  have hr_dvd_2a : r ∣ 2 * a := Nat.gcd_dvd_left (2 * a) N
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd_N hN_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN_pos hr_dvd_N) hr_pos
  have : NeZero q := ⟨Nat.ne_of_gt hq_pos⟩
  have hcop : Nat.Coprime u q := Nat.coprime_div_gcd_div_gcd hr_pos
  let invUnit : (ZMod q)ˣ := (ZMod.unitOfCoprime u hcop)⁻¹
  let h : ℕ := (invUnit : ZMod q).val
  have hh_lt : h < q := ZMod.val_lt _
  have huh_mod : (u : ZMod q) * (h : ZMod q) = 1 := by
    have hval : (h : ZMod q) = (invUnit : ZMod q) := ZMod.natCast_zmod_val _
    have hmul_u : ZMod.unitOfCoprime u hcop * invUnit = 1 := mul_inv_cancel _
    rw [hval, ← ZMod.coe_unitOfCoprime u hcop]
    have hcoe : ((ZMod.unitOfCoprime u hcop * invUnit : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [hmul_u, Units.val_one]
    simpa [Units.val_mul] using hcoe
  have hmodeq : (u * h) ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact huh_mod
  have hq_dvd : (q : ℤ) ∣ ((u : ℤ) * (h : ℤ) - 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [huh_mod, sub_self]
  have hN_dvd : (N : ℤ) ∣ (2 * (a : ℤ) * (h : ℤ) - (r : ℤ)) := by
    have hmul_dvd := mul_dvd_mul_left (r : ℤ) hq_dvd
    have hN_eq : (r : ℤ) * (q : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hr_dvd_N
    have h2a_eq : (r : ℤ) * (u : ℤ) = 2 * (a : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hr_dvd_2a
    have hrhs : (r : ℤ) * ((u : ℤ) * (h : ℤ) - 1) = 2 * (a : ℤ) * (h : ℤ) - (r : ℤ) := by
      rw [mul_sub, mul_one, ← mul_assoc, h2a_eq]
    rwa [hN_eq, hrhs] at hmul_dvd
  have hcong : (r : ZMod N) = 2 * (a : ZMod N) * (h : ZMod N) := by
    have hz : ((2 * (a : ℤ) * (h : ℤ) - (r : ℤ) : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hN_dvd
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  refine ⟨h, hh_lt, hmodeq, ?_⟩
  rw [norm_periodicAutoAmbiguity_quadraticPhaseSeq]
  exact ite_eq_left hcong

/-- Maximality of the zero auto-ambiguity zone `rectZone (N / r) r` in the delay coordinate:
enlarging `Z_x` to `N / r + 1` includes the peak `(N / r, 0)`. -/
theorem not_isZeroAutoAmbiguityZone_enlarged_left_quadraticPhaseSeq
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    ¬ IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b)
        (rectZone (N / Nat.gcd (2 * a) N + 1) (Nat.gcd (2 * a) N)) := by
  set r : ℕ := Nat.gcd (2 * a) N
  set q : ℕ := N / r
  have hN_pos : 0 < N := NeZero.pos N
  have hr_dvd : r ∣ N := Nat.gcd_dvd_right (2 * a) N
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hN_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN_pos hr_dvd) hr_pos
  intro hZ
  have hmem : ((q : ℤ), (0 : ℤ)) ∈ rectZone (q + 1) r := by
    rw [mem_rectZone]; dsimp; omega
  have hne : ((q : ℤ), (0 : ℤ)) ≠ (0, 0) := by
    intro h0; exact (Nat.ne_of_gt hq_pos) (by simpa using congrArg Prod.fst h0)
  have h0 := hZ ((q : ℤ), (0 : ℤ)) hmem hne
  have hnorm0 : ‖periodicAutoAmbiguity (quadraticPhaseSeq (a : ZMod N) b)
      ((q : ℤ) : ZMod N) ((0 : ℤ) : ZMod N)‖ = 0 := by rw [h0, norm_zero]
  have hpeak := norm_periodicAutoAmbiguity_quadraticPhaseSeq_boundary (N := N) a b
  simp only [Int.cast_natCast, Int.cast_zero] at hnorm0
  rw [hnorm0] at hpeak
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  linarith

/-- Maximality of the zero auto-ambiguity zone `rectZone (N / r) r` in the Doppler coordinate:
enlarging `Z_y` to `r + 1` includes the second boundary peak `(h, r)`. -/
theorem not_isZeroAutoAmbiguityZone_enlarged_right_quadraticPhaseSeq
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    ¬ IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b)
        (rectZone (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N + 1)) := by
  set r : ℕ := Nat.gcd (2 * a) N
  set q : ℕ := N / r
  have hN_pos : 0 < N := NeZero.pos N
  have hr_dvd : r ∣ N := Nat.gcd_dvd_right (2 * a) N
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hN_pos
  obtain ⟨h, hh_lt, _, hpeak⟩ := exists_second_boundary_peak_quadraticPhaseSeq (N := N) a b
  have hh_lt_q : h < q := hh_lt
  intro hZ
  have hmem : ((h : ℤ), (r : ℤ)) ∈ rectZone q (r + 1) := by
    rw [mem_rectZone]; dsimp; omega
  have hne : ((h : ℤ), (r : ℤ)) ≠ (0, 0) := by
    intro h0; exact (Nat.ne_of_gt hr_pos) (by simpa using congrArg Prod.snd h0)
  have h0 := hZ ((h : ℤ), (r : ℤ)) hmem hne
  have hnorm0 : ‖periodicAutoAmbiguity (quadraticPhaseSeq (a : ZMod N) b)
      ((h : ℤ) : ZMod N) ((r : ℤ) : ZMod N)‖ = 0 := by rw [h0, norm_zero]
  simp only [Int.cast_natCast] at hnorm0
  rw [hnorm0] at hpeak
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  linarith

/-- Optimality and maximality of the quadratic phase zero auto-ambiguity zone
$(-N/r, N/r) \times (-r, r)$ where $r = \gcd(2a, N)$ (in particular giving genuine Doppler
tolerance whenever $r > 1$): it is a maximal rectangular ZAAZ, has product $(N/r) r = N$ and
area $4N$, and attains the single-sequence ZAZ upper bound `Zx * Zy ≤ N` and
`rectZoneArea Zx Zy ≤ 4N`. -/
theorem theorem8_quadraticPhaseSeq_optimal_zaaz
    {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b)
        (rectZone (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N)) ∧
      ¬ IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b)
        (rectZone (N / Nat.gcd (2 * a) N + 1) (Nat.gcd (2 * a) N)) ∧
      ¬ IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b)
        (rectZone (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N + 1)) ∧
      (N / Nat.gcd (2 * a) N) * Nat.gcd (2 * a) N = N ∧
      rectZoneArea (N / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N) = 4 * N ∧
      (∀ Zx Zy : ℕ, 1 ≤ Zx → 1 ≤ Zy → Zy ≤ N →
        IsZeroAutoAmbiguityZone (quadraticPhaseSeq (a : ZMod N) b) (rectZone Zx Zy) →
          Zx * Zy ≤ N ∧ rectZoneArea Zx Zy ≤ 4 * N) := by
  refine ⟨isZeroAutoAmbiguityZone_quadraticPhaseSeq a b,
    not_isZeroAutoAmbiguityZone_enlarged_left_quadraticPhaseSeq a b,
    not_isZeroAutoAmbiguityZone_enlarged_right_quadraticPhaseSeq a b,
    mul_gcd_quadraticPhaseSeq N a, rectZoneArea_quadraticPhaseSeq N a, ?_⟩
  intro Zx Zy hZx hZy hZyN hZAAZ
  have hfam : IsZeroAmbiguityZone (fun _ : Fin 1 ↦ quadraticPhaseSeq (a : ZMod N) b)
      (rectZone Zx Zy) := by
    rw [isZeroAmbiguityZone_iff]
    exact ⟨fun _ p hp hp0 ↦ hZAAZ p hp hp0, fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim⟩
  have hu : IsUnimodularFamily (fun _ : Fin 1 ↦ quadraticPhaseSeq (a : ZMod N) b) := fun _ ↦
    isUnimodularSeq_quadraticPhaseSeq (a : ZMod N) b
  have hmul : 1 * Zx * Zy ≤ N := unimodular_zaz_mul_le hu le_rfl hZx hZy hZyN hfam
  refine ⟨by simpa using hmul, ?_⟩
  rw [rectZoneArea_def]
  linarith

/-! ### 5. Optimal Quadratic Phase Sequence Family with Periodic Zero Ambiguity Zone -/

/-- The family $\mathcal{S} = \{\mathbf{s}_i : 0 \le i < M\}$ of $M$ quadratic phase sequences of
length $N$ defined by $s_i(t) = \omega_N^{a t^2 + b_i t}$ with $b_i = i \lfloor N / M \rfloor$. -/
noncomputable def quadraticPhaseZazFamily (N M : ℕ) [NeZero N] (a : ℕ)
    (i : Fin M) : ZMod N → ℂ :=
  quadraticPhaseSeq (a : ZMod N) (((i.val * (N / M) : ℕ) : ZMod N))

/-- Unfolding lemma for `quadraticPhaseZazFamily`. -/
theorem quadraticPhaseZazFamily_def (N M : ℕ) [NeZero N] (a : ℕ) (i : Fin M) :
    quadraticPhaseZazFamily N M a i =
      quadraticPhaseSeq (a : ZMod N) (((i.val * (N / M) : ℕ) : ZMod N)) := rfl

/-- Pointwise evaluation of `quadraticPhaseZazFamily`. -/
@[simp, grind =]
theorem quadraticPhaseZazFamily_apply (N M : ℕ) [NeZero N] (a : ℕ) (i : Fin M) (t : ZMod N) :
    quadraticPhaseZazFamily N M a i t =
      quadraticPhaseSeq (a : ZMod N) (((i.val * (N / M) : ℕ) : ZMod N)) t := rfl

/-- The quadratic phase ZAZ sequence family `quadraticPhaseZazFamily N M a` is unimodular. -/
theorem isUnimodularFamily_quadraticPhaseZazFamily (N M : ℕ) [NeZero N] (a : ℕ) :
    IsUnimodularFamily (quadraticPhaseZazFamily N M a) := fun _ ↦
  isUnimodularSeq_quadraticPhaseSeq (a : ZMod N) _

/-- Without any divisibility hypothesis, for $1 \le M \le N$, the quadratic phase sequence family
`quadraticPhaseZazFamily N M a` always possesses the zero ambiguity zone
`rectZone 1 (N / M)` ($= (-1, 1) \times (-\lfloor N/M \rfloor, \lfloor N/M \rfloor)$) of area
$4 \lfloor N / M \rfloor$. -/
theorem isZeroAmbiguityZone_quadraticPhaseZazFamily_general
    {N M a : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N) :
    IsZeroAmbiguityZone (quadraticPhaseZazFamily N M a) (rectZone 1 (N / M)) := by
  set q : ℕ := N / M
  have hN_pos : 0 < N := NeZero.pos N
  have hq_pos : 0 < q := Nat.div_pos hMN hM
  have hq_le : q ≤ N := Nat.div_le_self N M
  rw [isZeroAmbiguityZone_iff]
  refine ⟨?_, ?_⟩
  · intro i p hp hp0
    rw [mem_rectZone] at hp
    have hτ0 : p.1 = 0 := by omega
    have hν_ne : (p.2 : ZMod N) ≠ 0 := intCast_zmod_ne_zero_of_mem_Ioo hq_le
      (Finset.mem_Ioo.mpr ⟨hp.2.2.1, hp.2.2.2⟩) (fun h ↦ hp0 (Prod.ext hτ0 h))
    rw [hτ0, Int.cast_zero, periodicAutoAmbiguity_def]
    exact (isUnimodularSeq_quadraticPhaseSeq (a : ZMod N)
      _).periodicAutoAmbiguity_zero_left_of_ne_zero hν_ne
  · rintro i j hij ⟨τ, ν⟩ hmem
    rw [mem_rectZone] at hmem
    have hτ0 : τ = 0 := by omega
    subst hτ0
    dsimp [quadraticPhaseZazFamily] at hmem ⊢
    rw [← norm_eq_zero, norm_periodicCrossAmbiguity_quadraticPhaseSeq]
    refine ite_eq_right fun hcong ↦ hij ?_
    have hdvdN :
        (N : ℤ) ∣ (-(((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ)) - ν) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      have hcast :
          (((-(((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ)) - ν : ℤ) : ZMod N)) =
            (2 * (a : ZMod N) * ((0 : ℤ) : ZMod N) - ((i.val * q : ℕ) : ZMod N) +
              ((j.val * q : ℕ) : ZMod N)) - (ν : ZMod N) := by
        push_cast
        ring
      rw [hcast, ← hcong, sub_self]
    have hij_ne : (i.val : ℤ) ≠ (j.val : ℤ) := fun h ↦ hij (Fin.ext (by omega))
    have hi := i.isLt
    have hj := j.isLt
    have hMq_le_N : (M : ℤ) * (q : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast Nat.mul_div_le N M
    set err : ℤ := -(((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ)) - ν
    have hd_cases :
        (1 ≤ (i.val : ℤ) - (j.val : ℤ) ∧ (i.val : ℤ) - (j.val : ℤ) ≤ (M : ℤ) - 1) ∨
        (-(M : ℤ) + 1 ≤ (i.val : ℤ) - (j.val : ℤ) ∧ (i.val : ℤ) - (j.val : ℤ) ≤ -1) := by
      omega
    rcases hd_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have herr_gt : -(N : ℤ) < err := by nlinarith
      have herr_lt : err < 0 := by nlinarith
      have hdvd_neg : (N : ℤ) ∣ -err := dvd_neg.mpr hdvdN
      have hle := Int.le_of_dvd (by omega) hdvd_neg
      omega
    · have herr_gt : 0 < err := by nlinarith
      have herr_lt : err < (N : ℤ) := by nlinarith
      have hle := Int.le_of_dvd herr_gt hdvdN
      omega

/-- Whenever $1 \le M \le N$, all $M$ sequences in `quadraticPhaseZazFamily N M a` are pairwise
distinct. -/
theorem injective_quadraticPhaseZazFamily
    {N M a : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N) :
    Function.Injective (quadraticPhaseZazFamily N M a) := by
  have hq_pos : 0 < N / M := Nat.div_pos hMN hM
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ rectZone 1 (N / M) := by
    rw [mem_rectZone]; dsimp; omega
  exact (isZeroAmbiguityZone_quadraticPhaseZazFamily_general (a := a) hM hMN
    ).injective_of_isUnimodularFamily (isUnimodularFamily_quadraticPhaseZazFamily N M a) h0

/-- Sharp periodic ZAZ theorem for `quadraticPhaseZazFamily N M a` when $M \mid N$: with
$q = N / M$ and $d = \gcd(2a, q)$, `quadraticPhaseZazFamily N M a` has periodic zero ambiguity zone
`rectZone (q / d) d`, requiring no assumption that $\gcd(2a, N)$ divides $N / M$. -/
theorem isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd
    {N M a : ℕ} [NeZero N] (hdvd : M ∣ N) :
    IsZeroAmbiguityZone (quadraticPhaseZazFamily N M a)
      (rectZone ((N / M) / Nat.gcd (2 * a) (N / M)) (Nat.gcd (2 * a) (N / M))) := by
  set q : ℕ := N / M
  set d : ℕ := Nat.gcd (2 * a) q
  set Zx : ℕ := q / d
  set r : ℕ := Nat.gcd (2 * a) N
  have hN_pos : 0 < N := NeZero.pos N
  have hNM_eq : q * M = N := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, zero_mul] at hNM_eq
    exact (NeZero.ne N) hNM_eq.symm
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right (2 * a) q
  have hd_dvd_2a : d ∣ 2 * a := Nat.gcd_dvd_left (2 * a) q
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_q hq_pos
  have hd_dvd_N : d ∣ N := dvd_trans hd_dvd_q ⟨M, hNM_eq.symm⟩
  have hZx_mul_d : Zx * d = q := Nat.div_mul_cancel hd_dvd_q
  have hZx_pos : 0 < Zx := by
    by_contra h0
    have hZx0 : Zx = 0 := Nat.eq_zero_of_not_pos h0
    rw [hZx0, zero_mul] at hZx_mul_d
    exact (Nat.ne_of_gt hq_pos) hZx_mul_d.symm
  have hr_dvd_N : r ∣ N := Nat.gcd_dvd_right (2 * a) N
  have hr_dvd_2a : r ∣ 2 * a := Nat.gcd_dvd_left (2 * a) N
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd_N hN_pos
  have hd_le_r : d ≤ r := Nat.le_of_dvd hr_pos (Nat.dvd_gcd hd_dvd_2a hd_dvd_N)
  have hr_dvd_Md : r ∣ M * d := by
    have h1 : r ∣ M * (2 * a) := dvd_mul_of_dvd_right hr_dvd_2a M
    have h2 : r ∣ M * q := by rw [mul_comm M q, hNM_eq]; exact hr_dvd_N
    have hg := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_left] at hg
  have hZx_le_Nr : Zx ≤ N / r := by
    refine (Nat.le_div_iff_mul_le hr_pos).mpr ?_
    have hmul_dvd : Zx * r ∣ Zx * (M * d) := Nat.mul_dvd_mul_left Zx hr_dvd_Md
    have hrhs : Zx * (M * d) = N := by
      calc
        Zx * (M * d) = (Zx * d) * M := by ring
        _ = q * M := by rw [hZx_mul_d]
        _ = N := hNM_eq
    rw [hrhs] at hmul_dvd
    exact Nat.le_of_dvd hN_pos hmul_dvd
  rw [isZeroAmbiguityZone_iff]
  refine ⟨?_, ?_⟩
  · intro i p hp hp0
    have hp_sub : p ∈ rectZone (N / r) r := by
      rw [mem_rectZone] at hp ⊢
      omega
    exact isZeroAutoAmbiguityZone_quadraticPhaseSeq a _ p hp_sub hp0
  · rintro i j hij ⟨τ, ν⟩ hmem
    rw [mem_rectZone] at hmem
    dsimp [quadraticPhaseZazFamily] at hmem ⊢
    rw [← norm_eq_zero, norm_periodicCrossAmbiguity_quadraticPhaseSeq]
    refine ite_eq_right fun hcong ↦ hij ?_
    have hdvdN :
        (N : ℤ) ∣ (2 * (a : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ) - ν) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      have hcast :
          (((2 * (a : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ) - ν : ℤ) : ZMod N)) =
            (2 * (a : ZMod N) * (τ : ZMod N) - ((i.val * q : ℕ) : ZMod N) +
              ((j.val * q : ℕ) : ZMod N)) - (ν : ZMod N) := by
        push_cast
        ring
      rw [hcast, ← hcong, sub_self]
    have hd_dvd_diff :
        (d : ℤ) ∣ (2 * (a : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ) - ν) :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hd_dvd_N) hdvdN
    have hd_dvd_2aτ : (d : ℤ) ∣ 2 * (a : ℤ) * τ := by
      have h1 : (d : ℤ) ∣ ((2 * a : ℕ) : ℤ) := Int.ofNat_dvd.mpr hd_dvd_2a
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      exact dvd_mul_of_dvd_left h1 τ
    have hd_dvd_q_int : (d : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd_dvd_q) _
    have hd_dvd_ν : (d : ℤ) ∣ ν := by
      have h1 := Int.dvd_sub hd_dvd_2aτ hd_dvd_q_int
      have h2 := Int.dvd_sub h1 hd_dvd_diff
      rwa [sub_sub_cancel] at h2
    have hν0 : ν = 0 := int_eq_zero_of_dvd_of_lt hd_dvd_ν hmem.2.2.1 hmem.2.2.2
    rw [hν0, sub_zero] at hdvdN
    set u : ℕ := (2 * a) / d
    have h2a_eq : d * u = 2 * a := Nat.mul_div_cancel' hd_dvd_2a
    have hN_factor : (N : ℤ) = (d : ℤ) * ((M : ℤ) * (Zx : ℤ)) := by
      have hnat : N = d * (M * Zx) := by
        calc
          N = q * M := hNM_eq.symm
          _ = (Zx * d) * M := by rw [hZx_mul_d]
          _ = d * (M * Zx) := by ring
      exact_mod_cast hnat
    have hterm_factor :
        2 * (a : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (q : ℤ) =
          (d : ℤ) * ((u : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (Zx : ℤ)) := by
      have h2a_int : 2 * (a : ℤ) = (d : ℤ) * (u : ℤ) := by exact_mod_cast h2a_eq.symm
      have hq_int : (q : ℤ) = (Zx : ℤ) * (d : ℤ) := by exact_mod_cast hZx_mul_d.symm
      rw [h2a_int, hq_int]
      ring
    rw [hN_factor, hterm_factor] at hdvdN
    have hd_ne0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hMZx_dvd :
        ((M : ℤ) * (Zx : ℤ)) ∣ ((u : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (Zx : ℤ)) :=
      (mul_dvd_mul_iff_left hd_ne0).mp hdvdN
    have hZx_dvd_diff :
        (Zx : ℤ) ∣ ((u : ℤ) * τ - ((i.val : ℤ) - (j.val : ℤ)) * (Zx : ℤ)) :=
      Int.dvd_trans (dvd_mul_left (Zx : ℤ) (M : ℤ)) hMZx_dvd
    have hZx_dvd_uτ : (Zx : ℤ) ∣ (u : ℤ) * τ := by
      have hadd := Int.dvd_add hZx_dvd_diff (dvd_mul_left (Zx : ℤ) ((i.val : ℤ) - (j.val : ℤ)))
      rwa [sub_add_cancel] at hadd
    have hcop_Zx : Nat.Coprime u Zx := Nat.coprime_div_gcd_div_gcd hd_pos
    have hZx_dvd_τ_nat : Zx ∣ τ.natAbs := by
      have hnat : Zx ∣ u * τ.natAbs := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul,
          Int.natAbs_natCast] at hZx_dvd_uτ
        exact hZx_dvd_uτ
      exact hcop_Zx.symm.dvd_of_dvd_mul_left hnat
    have hZx_dvd_τ : (Zx : ℤ) ∣ τ := Int.natCast_dvd.mpr hZx_dvd_τ_nat
    have hτ0 : τ = 0 := int_eq_zero_of_dvd_of_lt hZx_dvd_τ hmem.1 hmem.2.1
    rw [hτ0, mul_zero, zero_sub, dvd_neg] at hMZx_dvd
    have hZx_ne0 : (Zx : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hZx_pos.ne'
    have hM_dvd_ij : (M : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) :=
      (mul_dvd_mul_iff_right hZx_ne0).mp hMZx_dvd
    have hij_lt1 : -(M : ℤ) < (i.val : ℤ) - (j.val : ℤ) := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hij_lt2 : (i.val : ℤ) - (j.val : ℤ) < (M : ℤ) := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hij0 : (i.val : ℤ) - (j.val : ℤ) = 0 :=
      int_eq_zero_of_dvd_of_lt hM_dvd_ij hij_lt1 hij_lt2
    exact Fin.ext (by omega)

private lemma gcd_div_eq_gcd_of_mul_dvd {N M a : ℕ} (hM : 1 ≤ M)
    (hdvd : Nat.gcd (2 * a) N * M ∣ N) :
    Nat.gcd (2 * a) (N / M) = Nat.gcd (2 * a) N := by
  have hM_dvd_N : M ∣ N := dvd_of_mul_left_dvd hdvd
  have hdiv_dvd : N / M ∣ N := ⟨M, (Nat.div_mul_cancel hM_dvd_N).symm⟩
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) hdiv_dvd)) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, Nat.eq_of_mul_eq_mul_right hM ?_⟩
  rw [Nat.div_mul_cancel hM_dvd_N]
  conv_lhs => rw [hk]
  ring

/-- When $r M \mid N$ where $r = \gcd(2a, N)$ and $M \ge 1$, the quadratic phase sequence family
`quadraticPhaseZazFamily N M a` has periodic zero ambiguity zone
$(-Z_x, Z_x) \times (-Z_y, Z_y)$ with $Z_x = (N / M) / r$ and $Z_y = r$. -/
theorem isZeroAmbiguityZone_quadraticPhaseZazFamily
    {N M a : ℕ} [NeZero N] (hM : 1 ≤ M)
    (hdvd : Nat.gcd (2 * a) N * M ∣ N) :
    IsZeroAmbiguityZone (quadraticPhaseZazFamily N M a)
      (rectZone ((N / M) / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N)) := by
  rw [← gcd_div_eq_gcd_of_mul_dvd hM hdvd]
  exact isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd (dvd_of_mul_left_dvd hdvd)

/-- When $r M \mid N$ where $r = \gcd(2a, N)$ and $M \ge 1$, the ZAZ dimensions
$Z_x = (N / M) / r$ and $Z_y = r$ of `quadraticPhaseZazFamily N M a` satisfy $M Z_x Z_y = N$,
achieving the multi-sequence ZAZ bound $M Z_x Z_y \le N$ with equality. -/
theorem mul_zone_quadraticPhaseZazFamily
    {N M a : ℕ} (hdvd : Nat.gcd (2 * a) N * M ∣ N) :
    M * ((N / M) / Nat.gcd (2 * a) N) * Nat.gcd (2 * a) N = N := by
  by_cases hM0 : M = 0
  · subst hM0; rw [mul_zero, zero_dvd_iff] at hdvd; subst hdvd; norm_num
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hM_dvd_N : M ∣ N := dvd_of_mul_left_dvd hdvd
    rw [← gcd_div_eq_gcd_of_mul_dvd hM1 hdvd]
    calc
      M * ((N / M) / Nat.gcd (2 * a) (N / M)) * Nat.gcd (2 * a) (N / M)
        = M * (((N / M) / Nat.gcd (2 * a) (N / M)) * Nat.gcd (2 * a) (N / M)) := by ring
      _ = M * (N / M) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      _ = N := Nat.mul_div_cancel' hM_dvd_N

/-- When $r M \mid N$ where $r = \gcd(2a, N)$ and $M \ge 1$, the geometric area of the zero
ambiguity zone of `quadraticPhaseZazFamily N M a` equals $4 (N / M)$. -/
theorem rectZoneArea_quadraticPhaseZazFamily
    {N M a : ℕ} (hdvd : Nat.gcd (2 * a) N * M ∣ N) :
    rectZoneArea ((N / M) / Nat.gcd (2 * a) N) (Nat.gcd (2 * a) N) = 4 * (N / M) := by
  by_cases hM0 : M = 0
  · subst hM0; simp [rectZoneArea_def]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    rw [← gcd_div_eq_gcd_of_mul_dvd hM1 hdvd, rectZoneArea_def, mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

/-- Optimality of `quadraticPhaseZazFamily N M a` with respect to the multi-sequence unimodular ZAZ
bound for every $M \mid N$ on `rectZone ((N / M) / d) d` with $d = \gcd(2a, N / M)$. -/
theorem quadraticPhaseZazFamily_achieves_zaz_bound
    {N M a : ℕ} [NeZero N] (hdvd : M ∣ N) :
    let d := Nat.gcd (2 * a) (N / M)
    let Zx := (N / M) / d
    IsZeroAmbiguityZone (quadraticPhaseZazFamily N M a) (rectZone Zx d) ∧
      M * Zx * d = N ∧
      (rectZoneArea Zx d : ℝ) = 4 * (N : ℝ) / (M : ℝ) ∧
      (∀ Zx' Zy' : ℕ, 1 ≤ Zx' → 1 ≤ Zy' → Zy' ≤ N →
        IsZeroAmbiguityZone (quadraticPhaseZazFamily N M a) (rectZone Zx' Zy') →
          M * Zx' * Zy' ≤ N ∧ (rectZoneArea Zx' Zy' : ℝ) ≤ 4 * (N : ℝ) / (M : ℝ)) := by
  intro d Zx
  have hM_ne : M ≠ 0 := fun h ↦ by
    rw [h, zero_dvd_iff] at hdvd
    exact NeZero.ne N hdvd
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM_ne
  have hNM_eq : (N / M) * M = N := Nat.div_mul_cancel hdvd
  have hd_dvd_q : d ∣ N / M := Nat.gcd_dvd_right (2 * a) (N / M)
  have hZx_mul_d : Zx * d = N / M := Nat.div_mul_cancel hd_dvd_q
  refine ⟨isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd hdvd, ?_, ?_, ?_⟩
  · calc
      M * Zx * d = (Zx * d) * M := by ring
      _ = (N / M) * M := by rw [hZx_mul_d]
      _ = N := hNM_eq
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hmul : (M : ℝ) * (4 * (Zx : ℝ) * (d : ℝ)) = 4 * (N : ℝ) := by
      have hnat : M * (4 * Zx * d) = 4 * N := by
        calc
          M * (4 * Zx * d) = 4 * ((Zx * d) * M) := by ring
          _ = 4 * ((N / M) * M) := by rw [hZx_mul_d]
          _ = 4 * N := by rw [hNM_eq]
      exact_mod_cast hnat
    rw [rectZoneArea_def]
    push_cast
    rw [eq_div_iff (ne_of_gt hM_pos)]
    linarith
  · intro Zx' Zy' hZx hZy hZyN hZAZ
    have hu := isUnimodularFamily_quadraticPhaseZazFamily N M a
    exact ⟨unimodular_zaz_mul_le hu hM hZx hZy hZyN hZAZ,
      unimodular_zaz_rectZoneArea_le hu hM hZx hZy hZyN hZAZ⟩

end Papers.arxiv_2202_04793
