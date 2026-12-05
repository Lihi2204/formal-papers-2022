module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2201_06172.Defs
public import Papers.arxiv_2201_06172.SpectrumProperties

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_06172.Lemmas
import Papers.arxiv_2201_06172.QuinaryAPcN
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace

/-!
# The $(-1)$-Differential Spectrum of $x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$

Formalizes Section 5 (lines 740–921) of Zhang–Yan, *"On the c-differential spectrum of power
functions over finite fields"* (`arXiv:2201.06172v1`):

* **Equation (19)** (`Gamma_{(5,n)}`): `quinaryCubicCharSum` ($\Gamma_{5,n}$) and
  `quinaryCubicCharSum_eq`, proved via the Frobenius trace of $y^2 = x^3 - x$ over $\mathbb{F}_5$
  and its base change to $\mathbb{F}_{5^n}$.
* **Lemma 7** (`N_4value`): `four_mul_cN4_quinaryHalf` and `cN4_quinaryHalf`, computing
  ${}_{-1}N_4$ for $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$ ($n \ge 1$) via zero-coordinate
  fibers and quadratic character triples $n_{(i,j,k)}$.
* **Theorem 9** (`p=5spectrum`): `sum_sq_mul_cDiffSpectrumCount_quinaryHalf`,
  `cDiffSpectrumCount_quinaryHalf_zero`, `cDiffSpectrumCount_quinaryHalf_one`,
  `cDiffSpectrumCount_quinaryHalf_two`, `cDiffSpectrumCount_quinaryHalf_of_three_le`, and
  `cDiffSpectrum_quinaryHalf`, determining the $(-1)$-differential spectrum of
  $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$ ($n \ge 2$) for even and odd $n$.

## Formalization Notes

* In `arXiv:2201.06172v1`, Theorem 9 (`p=5spectrum`) inherits the standing $n \ge 2$ condition
  of Theorem 8 (`p=5theorem`): when $n = 1$, $d = (5^1 - 3)/2 = 1$, so $F(x) = x$ is
  $\mathrm{P}c\mathrm{N}$ (${}_{-1}\Delta_F = 1$) rather than $\mathrm{AP}c\mathrm{N}$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_06172

section CharFiveBasics

variable {F : Type*} [Field F] [Algebra (ZMod 5) F]

private lemma five_eq_zero_charFive' : (5 : F) = 0 := by
  have h := (map_natCast (algebraMap (ZMod 5) F) 5).symm
  simp only [Nat.cast_ofNat] at h; rw [h, show (5 : ZMod 5) = 0 from rfl, map_zero]

private lemma two_ne_zero_charFive' : (2 : F) ≠ 0 := fun h2 ↦
  (one_ne_zero : (1 : F) ≠ 0) (by linear_combination five_eq_zero_charFive' (F := F) - 2 * h2)

private lemma ringChar_ne_two_charFive' : ringChar F ≠ 2 := fun h2 ↦ by
  have hdvd : ringChar F ∣ 5 := ringChar.dvd (by exact_mod_cast five_eq_zero_charFive' (F := F))
  rw [h2] at hdvd; norm_num at hdvd

private lemma quadraticChar_neg_one_charFive' [Fintype F] [DecidableEq F] :
    quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    ⟨2, by have h5 := five_eq_zero_charFive' (F := F); linear_combination -h5⟩

omit [Algebra (ZMod 5) F] in
private lemma quadraticChar_inv_eq' [Fintype F] [DecidableEq F] {b : F} (hb0 : b ≠ 0) :
    quadraticChar F b⁻¹ = quadraticChar F b := by
  have hmul : quadraticChar F b * quadraticChar F b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb0, MulChar.map_one]
  rcases quadraticChar_dichotomy (F := F) hb0 with hb | hb <;>
    rcases quadraticChar_dichotomy (F := F) (inv_ne_zero hb0) with hbi | hbi <;> simp_all

private lemma five_pow_mod_four' (n : ℕ) : 5 ^ n % 4 = 1 := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma five_le_pow' {n : ℕ} (hn : 1 ≤ n) : 5 ≤ 5 ^ n :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hn)

private lemma quadraticChar_two_charFive' [Fintype F] [DecidableEq F] {n : ℕ}
    (hq : Fintype.card F = 5 ^ n) : quadraticChar F 2 = if Even n then 1 else -1 := by
  have hgeom : ∀ m : ℕ, 5 ^ m - 1 = 4 * ∑ i ∈ Finset.range m, 5 ^ i := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hparity : Even (∑ i ∈ Finset.range n, 5 ^ i) ↔ Even n := by
    clear hq; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.even_add, ih, Nat.even_add_one]
      have hodd5 : ¬ Even (5 ^ k) := Nat.not_even_iff_odd.mpr (by decide : Odd 5).pow; tauto
  rw [quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two_charFive' (F := F))
    (two_ne_zero_charFive' (F := F)), hq]
  have hg := hgeom n; rcases (by decide : Odd 5).pow (n := n) with ⟨m, hm⟩
  have h2sq : (2 : F) ^ 2 = -1 := by
    have h5 := five_eq_zero_charFive' (F := F); linear_combination h5
  rw [(show 5 ^ n / 2 = 2 * ∑ i ∈ Finset.range n, 5 ^ i by omega), pow_mul, h2sq]
  by_cases hn_even : Even n
  · simp [(hparity.mpr hn_even).neg_one_pow, hn_even]
  · have hm1_ne1 : (-1 : F) ≠ 1 := fun h ↦ two_ne_zero_charFive' (F := F) (by linear_combination -h)
    simp [(Nat.not_even_iff_odd.mp (mt hparity.mp hn_even)).neg_one_pow, hm1_ne1, hn_even]

private lemma quinaryHalf_odd' {n : ℕ} (hn : 1 ≤ n) : Odd ((5 ^ n - 3) / 2) := by
  have h5n := five_le_pow' hn; have hmod := five_pow_mod_four' n; exact ⟨(5 ^ n - 5) / 4, by omega⟩

private lemma quinaryHalf_coprime {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime ((5 ^ n - 3) / 2) (5 ^ n - 1) := by
  have h5n := five_le_pow' hn; have hmod := five_pow_mod_four' n
  set g := Nat.gcd ((5 ^ n - 3) / 2) (5 ^ n - 1); rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd2 : g ∣ 2 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ((5 ^ n - 3) / 2) (5 ^ n - 1)) 2)).mp
      ((show 2 * ((5 ^ n - 3) / 2) + 2 = 5 ^ n - 1 by omega).symm ▸ Nat.gcd_dvd_right _ _)
  rcases (quinaryHalf_odd' hn).of_dvd_nat (Nat.gcd_dvd_left ((5 ^ n - 3) / 2) (5 ^ n - 1)) with
    ⟨r, hr⟩
  have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  change g = 2 * r + 1 at hr
  omega

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (g := fun _ ↦ 1) fun x _ ↦ by by_cases hx : p x <;> simp [hx]]
  simp
omit [Algebra (ZMod 5) F] in
private lemma sub_div_mul_cancel {a b : F} (hb : b ≠ 0) : (-a / b - 1) * b = -a - b := by
  rw [sub_mul, div_mul_cancel₀ _ hb, one_mul]
end CharFiveBasics
section CubicCharSum
/-- The cubic quadratic character sum
$\Gamma_{5,n} = \sum_{x \in \mathbb{F}_{5^n}} \chi(x(x - 1)(x + 1))$
of Section 5 of Zhang–Yan (`arXiv:2201.06172v1`). -/
noncomputable def quinaryCubicCharSum (F : Type*) [Field F] [Fintype F] [DecidableEq F] : ℤ :=
  ∑ x : F, quadraticChar F (x * (x - 1) * (x + 1))
private def zmod5X3SubXSols : Finset (ZMod 5 × ZMod 5) :=
  Finset.univ.filter fun p : ZMod 5 × ZMod 5 ↦ p.2 ^ 2 = p.1 ^ 3 - p.1

private lemma zmod5X3SubXSols_card : zmod5X3SubXSols.card = 7 := by decide
private instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance instNeZeroTwoZMod5 : NeZero (2 : ZMod 5) := ⟨by decide⟩

private lemma curveX3SubX_zmod5_frobeniusTrace :
    (TauCeti.CurveX3SubX.curve (ZMod 5)).frobeniusTrace = -2 := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def]
  have e : {p : ZMod 5 × ZMod 5 //
      (TauCeti.CurveX3SubX.curve (ZMod 5)).toAffine.Equation p.1 p.2} ≃
      {p : ZMod 5 × ZMod 5 // p ∈ zmod5X3SubXSols} :=
    Equiv.subtypeEquivRight fun ⟨x, y⟩ ↦ by
      rw [TauCeti.CurveX3SubX.equation_iff]
      simp only [zmod5X3SubXSols, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, zmod5X3SubXSols_card, ZMod.card]; norm_num

private lemma quinaryCubicCharSum_eq_neg_frobeniusTrace {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 5) F] :
    quinaryCubicCharSum F = -(TauCeti.CurveX3SubX.curve F).frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
    Nat.card_eq_fintype_card]
  have e : {p : F × F // (TauCeti.CurveX3SubX.curve F).toAffine.Equation p.1 p.2} ≃
      Σ x : F, {y : F // y ^ 2 = x * (x - 1) * (x + 1)} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, by
        have h1 := (TauCeti.CurveX3SubX.equation_iff x y).mp h; linear_combination h1⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨(x, y),
        (TauCeti.CurveX3SubX.equation_iff x y).mpr (by linear_combination h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hsols : (Nat.card {p : F × F //
      (TauCeti.CurveX3SubX.curve F).toAffine.Equation p.1 p.2} : ℤ) =
      quinaryCubicCharSum F + (Fintype.card F : ℤ) := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    have hpt : ∀ x : F, (Fintype.card {y : F // y ^ 2 = x * (x - 1) * (x + 1)} : ℤ) =
        quadraticChar F (x * (x - 1) * (x + 1)) + 1 := fun x ↦ by
      have h1 :=
        quadraticChar_card_sqrts (ringChar_ne_two_charFive' (F := F)) (x * (x - 1) * (x + 1))
      rwa [Set.toFinset_card] at h1
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change quinaryCubicCharSum F + (Fintype.card F : ℤ) * 1 = _; ring
  rw [Nat.cast_add, Nat.cast_one, hsols]; ring
private lemma curveX3SubX_frobeniusTrace_eq_frobeniusPowTrace {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 5) F] {n : ℕ} (hq : Fintype.card F = 5 ^ n) :
    (TauCeti.CurveX3SubX.curve F).frobeniusTrace =
      (TauCeti.CurveX3SubX.curve (ZMod 5)).frobeniusPowTrace n := by
  have hfinrank : Module.finrank (ZMod 5) F = n := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 5) (V := F)
    rw [Nat.card_eq_fintype_card, hq, Nat.card_eq_fintype_card, ZMod.card] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 5) hcard.symm
  rw [← hfinrank,
    WeierstrassCurve.frobeniusPowTrace_finrank (TauCeti.CurveX3SubX.curve (ZMod 5)) F]
  change (TauCeti.CurveX3SubX.curve F).frobeniusTrace =
    ((TauCeti.CurveX3SubX.curve (ZMod 5)).map (algebraMap (ZMod 5) F)).frobeniusTrace
  rw [TauCeti.CurveX3SubX.map_curve]
private lemma curveX3SubX_frobeniusPowTrace_eq_zsqrtd (n : ℕ) :
    (TauCeti.CurveX3SubX.curve (ZMod 5)).frobeniusPowTrace n =
      2 * ((⟨-1, 2⟩ : Zsqrtd (-1)) ^ n).re := by
  let z : Zsqrtd (-1) := ⟨-1, 2⟩
  have hz2 : z ^ 2 = -2 * z - 5 := by rw [sq]; ext <;> simp [z]
  have hz_rec : ∀ k : ℕ, (z ^ (k + 2)).re = -2 * (z ^ (k + 1)).re - 5 * (z ^ k).re := fun k ↦ by
    have hpow : z ^ (k + 2) = -2 * z ^ (k + 1) - 5 * z ^ k := by
      calc z ^ (k + 2) = z ^ k * z ^ 2 := by rw [pow_add]
        _ = -2 * z ^ (k + 1) - 5 * z ^ k := by rw [hz2, pow_succ]; ring
    simpa [Zsqrtd.re_sub, Zsqrtd.re_mul] using congrArg Zsqrtd.re hpow
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [WeierstrassCurve.frobeniusPowTrace_zero]; simp
    · rw [WeierstrassCurve.frobeniusPowTrace_one, curveX3SubX_zmod5_frobeniusTrace]; simp
    · rw [WeierstrassCurve.frobeniusPowTrace_add_two, curveX3SubX_zmod5_frobeniusTrace,
        Nat.card_eq_fintype_card, ZMod.card, ih (k + 1) (by omega), ih k (by omega), hz_rec k]
      norm_num; ring

private lemma zsqrtd_natCast (m : ℕ) : (m : Zsqrtd (-1)) = ⟨m, 0⟩ := by
  induction m with | zero => rfl | succ c ih => push_cast; rw [ih]; ext <;> simp

private lemma zsqrtd_two_i_pow_even (k : ℕ) :
    ((⟨0, 2⟩ : Zsqrtd (-1)) ^ (2 * k)) = ⟨(-1 : ℤ) ^ k * (2 : ℤ) ^ (2 * k), 0⟩ := by
  induction k with | zero => ext <;> simp | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih]; ext <;> simp [pow_succ]; ring

private lemma zsqrtd_two_i_pow_odd (k : ℕ) :
    ((⟨0, 2⟩ : Zsqrtd (-1)) ^ (2 * k + 1)) = ⟨0, (-1 : ℤ) ^ k * (2 : ℤ) ^ (2 * k + 1)⟩ := by
  rw [pow_succ, zsqrtd_two_i_pow_even k]; ext <;> simp [pow_succ]; ring

private lemma zsqrtd_neg_one_pow (m : ℕ) : ((-1 : Zsqrtd (-1)) ^ m) = ⟨(-1 : ℤ) ^ m, 0⟩ := by
  induction m with | zero => ext <;> simp | succ m ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]

private lemma zsqrtd_neg_one_two_pow_re (n : ℕ) :
    ((⟨-1, 2⟩ : Zsqrtd (-1)) ^ n).re =
      (-1 : ℤ) ^ n * ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k) := by
  let w : Zsqrtd (-1) := ⟨0, 2⟩
  let reHom : Zsqrtd (-1) →+ ℤ := AddMonoidHom.mk' Zsqrtd.re Zsqrtd.re_add
  have hsplit : (⟨-1, 2⟩ : Zsqrtd (-1)) = w + (-1 : Zsqrtd (-1)) := by ext <;> simp [w]
  rw [hsplit, add_pow w (-1) n]; change reHom (∑ m ∈ Finset.range (n + 1), _) = _; rw [map_sum]
  have hodd : ∀ k : ℕ, reHom (w ^ (2 * k + 1) * (-1 : Zsqrtd (-1)) ^ (n - (2 * k + 1)) *
      (Nat.choose n (2 * k + 1) : Zsqrtd (-1))) = 0 := fun k ↦ by
    dsimp only [reHom, AddMonoidHom.mk'_apply, w]
    rw [zsqrtd_two_i_pow_odd, zsqrtd_neg_one_pow, zsqrtd_natCast]; simp
  have heven : ∀ k : ℕ, k ≤ n / 2 →
      reHom (w ^ (2 * k) * (-1 : Zsqrtd (-1)) ^ (n - 2 * k) *
        (Nat.choose n (2 * k) : Zsqrtd (-1))) =
        (-1 : ℤ) ^ n * ((-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k)) :=
    fun k hk ↦ by
      dsimp only [reHom, w]
      rw [zsqrtd_two_i_pow_even, zsqrtd_neg_one_pow, zsqrtd_natCast]
      change ((⟨(-1 : ℤ) ^ k * (2 : ℤ) ^ (2 * k), 0⟩ : Zsqrtd (-1)) *
        ⟨(-1 : ℤ) ^ (n - 2 * k), 0⟩ * ⟨(Nat.choose n (2 * k) : ℤ), 0⟩).re = _
      rw [Zsqrtd.re_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
      simp only [mul_zero, add_zero, zero_mul]
      rw [show (-1 : ℤ) ^ (n - 2 * k) = (-1 : ℤ) ^ n by
        calc (-1 : ℤ) ^ (n - 2 * k) = (-1 : ℤ) ^ (n - 2 * k) * ((-1 : ℤ) ^ 2) ^ k := by norm_num
          _ = (-1 : ℤ) ^ n := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]]; ring
  rw [← Finset.sum_subset (s₁ := (Finset.Icc 0 (n / 2)).image (fun k ↦ 2 * k))
    (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have := (Finset.mem_Icc.mp hk).2; exact Finset.mem_range.mpr (by omega))
    (fun m hm hm_not ↦ by
      have := Finset.mem_range.mp hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd (Finset.mem_image.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, by omega⟩, by omega⟩) hm_not
      · exact hodd k),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ heven k (Finset.mem_Icc.mp hk).2

/-- **Equation (19)** (`Gamma_{(5,n)}`): for a finite field $F$ of characteristic $5$ with
$|F| = 5^n$,
$\Gamma_{5,n} = (-1)^{n+1} \sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n}{2k} 2^{2k+1}$. -/
theorem quinaryCubicCharSum_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 5) F] {n : ℕ} (hq : Fintype.card F = 5 ^ n) :
    quinaryCubicCharSum F = (-1 : ℤ) ^ (n + 1) * ∑ k ∈ Finset.Icc 0 (n / 2),
      (-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k + 1) := by
  rw [quinaryCubicCharSum_eq_neg_frobeniusTrace,
    curveX3SubX_frobeniusTrace_eq_frobeniusPowTrace hq,
    curveX3SubX_frobeniusPowTrace_eq_zsqrtd n, zsqrtd_neg_one_two_pow_re n]
  calc -(2 * ((-1 : ℤ) ^ n * ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k)))
      = ((-1 : ℤ) ^ (n + 1)) * ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k) * 2) := by
        rw [pow_succ (-1 : ℤ) n, ← Finset.sum_mul]; ring
    _ = ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : ℤ) ^ (n + 1)) *
            ((-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k) * 2) :=
        Finset.mul_sum _ _ _
    _ = ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ (n + 1) *
            ((-1 : ℤ) ^ k * (Nat.choose n (2 * k) : ℤ) * (2 : ℤ) ^ (2 * k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ (2 : ℤ) (2 * k)]; ring
    _ = _ := (Finset.mul_sum _ _ _).symm
private lemma abs_quinaryCubicCharSum_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 5) F] {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    |quinaryCubicCharSum F| ≤ (5 : ℤ) ^ n - 3 := by
  have h5n := five_le_pow' hn
  have hm1_ne1 : (-1 : F) ≠ 1 := fun h ↦ two_ne_zero_charFive' (F := F) (by linear_combination -h)
  let s : Finset F := ((Finset.univ.erase (0 : F)).erase 1).erase (-1)
  have hs_card : s.card = 5 ^ n - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hm1_ne1, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq]; omega
  let f : F → ℤ := fun x ↦ quadraticChar F (x * (x - 1) * (x + 1))
  have hsum_eq : ∑ x : F, f x = ∑ x ∈ s, f x := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : F)),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : F)) f
        (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase ((Finset.univ.erase (0 : F)).erase 1) f (Finset.mem_erase.mpr
        ⟨hm1_ne1, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩)]
    change f 0 + (f 1 + (f (-1) + ∑ x ∈ s, f x)) = ∑ x ∈ s, f x; simp [f]
  change |∑ x : F, f x| ≤ _; rw [hsum_eq]
  calc |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ by
        rcases eq_or_ne (x * (x - 1) * (x + 1)) 0 with hz | hnz
        · simp [f, hz]
        · rcases quadraticChar_dichotomy (F := F) hnz with h | h <;> simp only [f, h] <;> norm_num
    _ = (5 : ℤ) ^ n - 3 := by
        rw [Finset.sum_const, hs_card, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]; simp
end CubicCharSum
section Lemma7
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F]
omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F] in
private def symSys4 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (F × F × F × F) :=
  Finset.univ.filter fun p : F × F × F × F ↦
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧ p.1 ^ d - p.2.1 ^ d - p.2.2.1 ^ d + p.2.2.2 ^ d = 0
omit [Algebra (ZMod 5) F] in
private lemma cN4_eq_card_symSys4 {n : ℕ} (hn : 1 ≤ n) :
    cN4 F ((5 ^ n - 3) / 2) (-1) = (symSys4 F ((5 ^ n - 3) / 2)).card := by
  have hodd : Odd ((5 ^ n - 3) / 2) := quinaryHalf_odd' hn
  rw [cN4_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun p _ ↦ (p.1, -p.2.1, p.2.2.1, -p.2.2.2))
    (fun ⟨x₁, x₂, x₃, x₄⟩ hp ↦ by
      simp only [symSys4, Finset.mem_filter, Finset.mem_univ, true_and, hodd.neg_pow] at hp ⊢
      exact ⟨by linear_combination hp.1, by linear_combination hp.2⟩)
    (fun ⟨x₁, x₂, x₃, x₄⟩ _ ⟨y₁, y₂, y₃, y₄⟩ _ h ↦ by
      simp only [Prod.mk.injEq, neg_inj] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    (fun ⟨y₁, y₂, y₃, y₄⟩ hy ↦ by
      simp only [symSys4, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(y₁, -y₂, y₃, -y₄), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hodd.neg_pow]
      exact ⟨by linear_combination hy.1, by linear_combination hy.2⟩)
omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F] in
private def symSys3 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset (F × F × F) :=
  Finset.univ.filter fun p : F × F × F ↦
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 + 1 = 0 ∧
      quadraticChar F p.1 * p.1⁻¹ - quadraticChar F p.2.1 * p.2.1⁻¹ -
        quadraticChar F p.2.2 * p.2.2⁻¹ + 1 = 0
private lemma card_symSys4_nonzero {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    ((symSys4 F ((5 ^ n - 3) / 2)).filter
      fun p : F × F × F × F ↦ p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0).card =
      (5 ^ n - 1) * (symSys3 F).card := by
  set d := (5 ^ n - 3) / 2
  have hpow : ∀ x : F, x ^ d = quadraticChar F x * x⁻¹ :=
    quinaryHalf_pow_eq_quadraticChar_mul_inv hn ((Nat.card_eq_fintype_card (α := F)).trans hq)
  have heq_card :
      ((symSys4 F d).filter fun p : F × F × F × F ↦
          p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0).card =
        ((Finset.univ.erase (0 : F)) ×ˢ symSys3 F).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2.2.2, (p.1 / p.2.2.2, p.2.1 / p.2.2.2,
      p.2.2.1 / p.2.2.2))) ?_ ?_ ?_
    · intro ⟨x₁, x₂, x₃, x₄⟩ hp
      simp only [Finset.mem_filter, symSys4, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨h1, h2⟩, hx₁, hx₂, hx₃, hx₄⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx₄, Finset.mem_univ _⟩, ?_⟩
      simp only [symSys3, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨div_ne_zero hx₁ hx₄, div_ne_zero hx₂ hx₄, div_ne_zero hx₃ hx₄,
        by calc x₁ / x₄ + x₂ / x₄ + x₃ / x₄ + 1 = (x₁ + x₂ + x₃ + x₄) / x₄ := by field_simp [hx₄]
          _ = 0 := by rw [h1, zero_div], ?_⟩
      rw [← hpow, ← hpow, ← hpow, div_pow, div_pow, div_pow]
      calc x₁ ^ d / x₄ ^ d - x₂ ^ d / x₄ ^ d - x₃ ^ d / x₄ ^ d + 1 =
            (x₁ ^ d - x₂ ^ d - x₃ ^ d + x₄ ^ d) / x₄ ^ d := by field_simp [pow_ne_zero d hx₄]
        _ = 0 := by rw [h2, zero_div]
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hp ⟨y₁, y₂, y₃, y₄⟩ _ h
      simp only [Finset.mem_filter] at hp; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, h1, h2, h3⟩; have hx₄ := hp.2.2.2.2
      exact Prod.ext ((div_left_inj₀ hx₄).mp h1)
        (Prod.ext ((div_left_inj₀ hx₄).mp h2) (Prod.ext ((div_left_inj₀ hx₄).mp h3) rfl))
    · intro ⟨x₄, ⟨y₁, y₂, y₃⟩⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hx₄_mem, hy_mem⟩
      have hx₄ : x₄ ≠ 0 := (Finset.mem_erase.mp hx₄_mem).1
      simp only [symSys3, Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
      rcases hy_mem with ⟨hy₁, hy₂, hy₃, hlin, hinv⟩
      refine ⟨(y₁ * x₄, y₂ * x₄, y₃ * x₄, x₄), ?_, by simp [mul_div_cancel_right₀ _ hx₄]⟩
      simp only [Finset.mem_filter, symSys4, Finset.mem_univ, true_and]
      refine ⟨⟨by linear_combination x₄ * hlin, ?_⟩,
        mul_ne_zero hy₁ hx₄, mul_ne_zero hy₂ hx₄, mul_ne_zero hy₃ hx₄, hx₄⟩
      rw [mul_pow, mul_pow, mul_pow, hpow y₁, hpow y₂, hpow y₃]
      linear_combination x₄ ^ d * hinv
  rw [heq_card, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hq]
private lemma card_one_zero_fiber {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (Finset.univ.filter fun y : F ↦
      y ≠ 0 ∧ (y + 1) ^ ((5 ^ n - 3) / 2) - (-1) * y ^ ((5 ^ n - 3) / 2) = 1).card =
      (if Even n then 2 else 1) - 1 := by
  set d := (5 ^ n - 3) / 2; have h5n := five_le_pow' hn
  let sFull : Finset F := Finset.univ.filter fun y : F ↦ (y + 1) ^ d - (-1) * y ^ d = 1
  have herase : (Finset.univ.filter fun y : F ↦
      y ≠ 0 ∧ (y + 1) ^ d - (-1) * y ^ d = 1) = sFull.erase 0 := by ext y; simp [sFull]
  rw [herase, Finset.card_erase_of_mem (by simp [sFull, (show 0 < d by omega).ne'])]
  have h1 := cDiffEntry_quinaryHalf_one (F := F) hn ((Nat.card_eq_fintype_card (α := F)).trans hq)
  rw [cDiffEntry_eq_card_filter] at h1; exact congrArg (· - 1) h1
private lemma card_symSys4_has_zero {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    ((symSys4 F ((5 ^ n - 3) / 2)).filter
      fun p : F × F × F × F ↦ ¬(p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0)).card =
      1 + (5 ^ n - 1) * (4 * (if Even n then 2 else 1) - 2) := by
  set d := (5 ^ n - 3) / 2
  have h2 := two_ne_zero_charFive' (F := F); have hodd : Odd d := quinaryHalf_odd' hn
  have h5n := five_le_pow' hn; have hd_pos : 0 < d := by omega
  have hfib := card_one_zero_fiber (F := F) hn hq
  let sZ := (symSys4 F d).filter
    fun p : F × F × F × F ↦ ¬(p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0)
  let sOne := Finset.univ.filter fun y : F ↦ y ≠ 0 ∧ (y + 1) ^ d - (-1) * y ^ d = 1
  let sNZ := Finset.univ.erase (0 : F)
  change sOne.card = (if Even n then 2 else 1) - 1 at hfib
  have hx₁₂_imp_hx₃ : ∀ x₃ x₄ : F, 0 + 0 + x₃ + x₄ = 0 →
      (0 : F) ^ d - (0 : F) ^ d - x₃ ^ d + x₄ ^ d = 0 → x₃ = 0 := by
    intro x₃ x₄ hlin hpow
    rw [show x₄ = -x₃ by linear_combination hlin, zero_pow hd_pos.ne', hodd.neg_pow] at hpow
    exact (pow_eq_zero_iff hd_pos.ne').mp ((mul_eq_zero.mp
      (show (-2 : F) * x₃ ^ d = 0 by linear_combination hpow)).resolve_left (neg_ne_zero.mpr h2))
  have hx₃_imp_hx₄ : ∀ x₁ x₂ x₄ : F, x₁ ≠ 0 → x₁ + x₂ + 0 + x₄ = 0 →
      x₁ ^ d - x₂ ^ d - (0 : F) ^ d + x₄ ^ d = 0 → x₄ ≠ 0 := by
    rintro x₁ x₂ _ hx₁ hlin hpow rfl
    rw [show x₂ = -x₁ by linear_combination hlin, zero_pow hd_pos.ne', hodd.neg_pow] at hpow
    exact hx₁ ((pow_eq_zero_iff hd_pos.ne').mp ((mul_eq_zero.mp
      (show (2 : F) * x₁ ^ d = 0 by linear_combination hpow)).resolve_left h2))
  have hx₁₃_imp_hx₂ : ∀ x₂ x₄ : F, 0 + x₂ + 0 + x₄ = 0 →
      (0 : F) ^ d - x₂ ^ d - (0 : F) ^ d + x₄ ^ d = 0 → x₂ = 0 := by
    intro x₂ x₄ hlin hpow
    rw [show x₄ = -x₂ by linear_combination hlin, zero_pow hd_pos.ne', hodd.neg_pow] at hpow
    exact (pow_eq_zero_iff hd_pos.ne').mp ((mul_eq_zero.mp
      (show (-2 : F) * x₂ ^ d = 0 by linear_combination hpow)).resolve_left (neg_ne_zero.mpr h2))
  have hstep : ∀ y x : F, y ≠ 0 → x ≠ 0 → (y + 1) ^ d - (-1) * y ^ d = 1 →
      (-y - 1) ^ d * x ^ d - y ^ d * x ^ d + x ^ d = 0 ∧ (-y - 1) * x ≠ 0 := by
    intro y x hy0 hx0 hy_eq
    have hneg : (-y - 1) ^ d = -((y + 1) ^ d) := by
      rw [show -y - 1 = -(y + 1) by ring, hodd.neg_pow]
    refine ⟨by rw [hneg]; linear_combination -x ^ d * hy_eq, fun h0 ↦ ?_⟩
    have hym1 : y = -1 := by
      have h := (mul_eq_zero.mp h0).resolve_right hx0; linear_combination -h
    rw [hym1, neg_add_cancel, zero_pow hd_pos.ne', hodd.neg_pow, one_pow] at hy_eq
    exact h2 (by linear_combination -hy_eq)
  have hquot : ∀ a b c : F, b ≠ 0 → a + b + c = 0 → a ^ d - b ^ d - c ^ d = 0 →
      (a / b + 1) ^ d - (-1) * (a / b) ^ d = 1 := by
    intro a b c hb hlin hpow
    have hcb : c / b = -(a / b + 1) := by field_simp [hb]; linear_combination hlin
    have h1 : (a / b) ^ d - 1 - (c / b) ^ d = 0 := by
      rw [div_pow, div_pow]
      calc a ^ d / b ^ d - 1 - c ^ d / b ^ d = (a ^ d - b ^ d - c ^ d) / b ^ d := by
            field_simp [pow_ne_zero d hb]
        _ = 0 := by rw [hpow, zero_div]
    have h2' : (a / b + 1) ^ d = -((c / b) ^ d) := by
      rw [show a / b + 1 = -(c / b) by linear_combination hcb, hodd.neg_pow]
    linear_combination h2' + h1
  have hmemOne : ∀ a b c : F, a ≠ 0 → b ≠ 0 → a + b + c = 0 → a ^ d - b ^ d - c ^ d = 0 →
      a / b ∈ sOne := fun a b c ha hb hlin hpow ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero ha hb, hquot a b c hb hlin hpow⟩
  have hmk4 : ∀ a b c f : F, a + b + c + f = 0 → a ^ d - b ^ d - c ^ d + f ^ d = 0 →
      ¬(a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ f ≠ 0) → (a, b, c, f) ∈ sZ := by
    intro a b c f h1 h2' hz
    simp only [sZ, symSys4, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨h1, h2'⟩, hz⟩
  have hmem4 : ∀ p : F × F × F × F, p ∈ sZ →
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧ p.1 ^ d - p.2.1 ^ d - p.2.2.1 ^ d + p.2.2.2 ^ d = 0 :=
    fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  let e : {p : F × F × F × F // p ∈ sZ} ≃
      Unit ⊕ (sNZ ⊕ sNZ) ⊕ ((Bool × Bool) × sOne × sNZ) :=
    { toFun := fun ⟨⟨x₁, x₂, x₃, x₄⟩, hp⟩ ↦
        have hp' : x₁ + x₂ + x₃ + x₄ = 0 ∧ x₁ ^ d - x₂ ^ d - x₃ ^ d + x₄ ^ d = 0 :=
          hmem4 (x₁, x₂, x₃, x₄) hp
        if hx₁ : x₁ = 0 then
          if hx₂ : x₂ = 0 then .inl ()
          else if hx₄ : x₄ = 0 then
            .inr (.inl (.inr ⟨x₂, Finset.mem_erase.mpr ⟨hx₂, Finset.mem_univ _⟩⟩))
          else .inr (.inr ((false, false), ⟨x₄ / x₂, by
            rw [hx₁, zero_pow hd_pos.ne'] at hp'
            exact hmemOne x₄ x₂ x₃ hx₄ hx₂ (by linear_combination hp'.1)
              (by linear_combination hp'.2)⟩, ⟨x₂, Finset.mem_erase.mpr ⟨hx₂, Finset.mem_univ _⟩⟩))
        else if hx₂ : x₂ = 0 then
          if hx₃ : x₃ = 0 then
            .inr (.inl (.inl ⟨x₁, Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ _⟩⟩))
          else
            have hx₄ : x₄ ≠ 0 := fun h4 ↦ by
              rw [hx₂, h4] at hp'
              exact hx₃_imp_hx₄ x₁ x₃ x₄ hx₁
                (by linear_combination hp'.1 + h4) (by rw [h4]; linear_combination hp'.2) h4
            .inr (.inr ((false, true), ⟨x₃ / x₁, by
              rw [hx₂, zero_pow hd_pos.ne'] at hp'
              exact hmemOne x₃ x₁ x₄ hx₃ hx₁ (by linear_combination hp'.1)
                (by linear_combination -hp'.2)⟩,
              ⟨x₁, Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ _⟩⟩))
        else if hx₃ : x₃ = 0 then
          have hx₄ : x₄ ≠ 0 := by
            rw [hx₃] at hp'; exact hx₃_imp_hx₄ x₁ x₂ x₄ hx₁ hp'.1 hp'.2
          .inr (.inr ((true, false), ⟨x₂ / x₄, by
            rw [hx₃, zero_pow hd_pos.ne'] at hp'
            exact hmemOne x₂ x₄ x₁ hx₂ hx₄ (by linear_combination hp'.1)
              (by linear_combination -hp'.2)⟩, ⟨x₄, Finset.mem_erase.mpr ⟨hx₄, Finset.mem_univ _⟩⟩))
        else .inr (.inr ((true, true), ⟨x₁ / x₃, by
          have hx₄ : x₄ = 0 := by
            by_contra h4; exact (Finset.mem_filter.mp hp).2 ⟨hx₁, hx₂, hx₃, h4⟩
          rw [hx₄, zero_pow hd_pos.ne'] at hp'
          exact hmemOne x₁ x₃ x₂ hx₁ hx₃ (by linear_combination hp'.1)
            (by linear_combination hp'.2)⟩, ⟨x₃, Finset.mem_erase.mpr ⟨hx₃, Finset.mem_univ _⟩⟩))
      invFun :=
        have hmk : ∀ y x : F, y ∈ sOne → x ∈ sNZ →
            ((-y - 1) * x) ^ d - (y * x) ^ d + x ^ d = 0 := fun y x hy hx ↦ by
          rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hy_eq⟩
          rw [mul_pow, mul_pow]; exact (hstep y x hy0 (Finset.mem_erase.mp hx).1 hy_eq).1
        fun s ↦ match s with
        | .inl () => ⟨(0, 0, 0, 0), by simp [sZ, symSys4, hd_pos.ne']⟩
        | .inr (.inl (.inl ⟨x, _⟩)) => ⟨(x, 0, 0, -x), hmk4 _ _ _ _ (by ring)
            (by simp [hodd.neg_pow, zero_pow hd_pos.ne']) (by simp)⟩
        | .inr (.inl (.inr ⟨x, _⟩)) => ⟨(0, x, -x, 0), hmk4 _ _ _ _ (by ring)
            (by simp [hodd.neg_pow, zero_pow hd_pos.ne']) (by simp)⟩
        | .inr (.inr (b, ⟨y, hy⟩, ⟨x, hx⟩)) =>
          have h0 := hmk y x hy hx
          match b with
          | (false, false) => ⟨(0, x, (-y - 1) * x, y * x), hmk4 _ _ _ _ (by ring)
              (by rw [zero_pow hd_pos.ne']; linear_combination -h0) (by simp)⟩
          | (false, true) => ⟨(x, 0, y * x, (-y - 1) * x), hmk4 _ _ _ _ (by ring)
              (by rw [zero_pow hd_pos.ne']; linear_combination h0) (by simp)⟩
          | (true, false) => ⟨((-y - 1) * x, y * x, 0, x), hmk4 _ _ _ _ (by ring)
              (by rw [zero_pow hd_pos.ne']; linear_combination h0) (by simp)⟩
          | (true, true) => ⟨(y * x, (-y - 1) * x, x, 0), hmk4 _ _ _ _ (by ring)
              (by rw [zero_pow hd_pos.ne']; linear_combination -h0) (by simp)⟩
      left_inv := fun ⟨⟨x₁, x₂, x₃, x₄⟩, hp⟩ ↦ by
        apply Subtype.ext
        have hp' : x₁ + x₂ + x₃ + x₄ = 0 ∧ x₁ ^ d - x₂ ^ d - x₃ ^ d + x₄ ^ d = 0 :=
          hmem4 (x₁, x₂, x₃, x₄) hp
        dsimp only; split_ifs with h1 h2_ h4 h5_ h6 h7
        · have hx₃0 : x₃ = 0 := hx₁₂_imp_hx₃ x₃ x₄
            (by rw [h1, h2_] at hp'; exact hp'.1) (by rw [h1, h2_] at hp'; exact hp'.2)
          exact Prod.ext h1.symm (Prod.ext h2_.symm (Prod.ext hx₃0.symm
            (by rw [h1, h2_, hx₃0] at hp'; linear_combination -hp'.1)))
        · exact Prod.ext h1.symm (Prod.ext rfl
            (Prod.ext (by linear_combination -hp'.1 + h1 + h4) h4.symm))
        · change (0, x₂, (-(x₄ / x₂) - 1) * x₂, (x₄ / x₂) * x₂) = (x₁, x₂, x₃, x₄)
          exact Prod.ext h1.symm (Prod.ext rfl (Prod.ext
            (by rw [sub_mul, neg_mul, div_mul_cancel₀ _ h2_, one_mul]
                linear_combination -hp'.1 + h1)
            (div_mul_cancel₀ x₄ h2_)))
        · exact Prod.ext rfl (Prod.ext h5_.symm
            (Prod.ext h6.symm (by linear_combination -hp'.1 + h5_ + h6)))
        · change (x₁, 0, (x₃ / x₁) * x₁, (-(x₃ / x₁) - 1) * x₁) = (x₁, x₂, x₃, x₄)
          exact Prod.ext rfl (Prod.ext h5_.symm (Prod.ext (div_mul_cancel₀ x₃ h1)
            (by rw [sub_mul, neg_mul, div_mul_cancel₀ _ h1, one_mul]
                linear_combination -hp'.1 + h5_)))
        · change ((-(x₂ / x₄) - 1) * x₄, (x₂ / x₄) * x₄, 0, x₄) = (x₁, x₂, x₃, x₄)
          have hx₄0 := hx₃_imp_hx₄ x₁ x₂ x₄ h1
            (by rw [h7] at hp'; exact hp'.1) (by rw [h7] at hp'; exact hp'.2)
          exact Prod.ext
            (by rw [sub_mul, neg_mul, div_mul_cancel₀ _ hx₄0, one_mul]
                linear_combination -hp'.1 + h7)
            (Prod.ext (div_mul_cancel₀ x₂ hx₄0) (Prod.ext h7.symm rfl))
        · change ((x₁ / x₃) * x₃, (-(x₁ / x₃) - 1) * x₃, x₃, 0) = (x₁, x₂, x₃, x₄)
          have hx₄0 : x₄ = 0 := by_contra fun h4' ↦
            (Finset.mem_filter.mp hp).2 ⟨h1, h5_, h7, h4'⟩
          exact Prod.ext (div_mul_cancel₀ x₁ h7) (Prod.ext
            (by rw [sub_mul, neg_mul, div_mul_cancel₀ _ h7, one_mul]
                linear_combination -hp'.1 + hx₄0)
            (Prod.ext rfl hx₄0.symm))
      right_inv := fun s ↦ by
        rcases s with ⟨⟨⟩⟩ | (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨⟨b1, b2⟩, ⟨y, hy⟩, ⟨x, hx⟩⟩
        · simp
        · simp [(Finset.mem_erase.mp hx).1]
        · simp [(Finset.mem_erase.mp hx).1]
        · rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hy_eq⟩
          have hx0 := (Finset.mem_erase.mp hx).1
          cases b1 <;> cases b2 <;>
            simp [hx0, hy0, (hstep y x hy0 hx0 hy_eq).2, mul_div_cancel_right₀ _ hx0] }
  have hcard_e := Fintype.card_congr e; rw [Fintype.card_coe] at hcard_e; rw [hcard_e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, sNZ, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq, hfib]
  split_ifs <;> omega
omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F] in
private def chiTripleSet (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε₁ ε₂ ε₃ : ℤ) : Finset (F × F × F) :=
  Finset.univ.filter fun p : F × F × F ↦
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
      quadraticChar F p.1 = ε₁ ∧ quadraticChar F p.2.1 = ε₂ ∧ quadraticChar F p.2.2 = ε₃ ∧
      p.1 + p.2.1 + p.2.2 + 1 = 0 ∧ ε₁ * p.1⁻¹ - ε₂ * p.2.1⁻¹ - ε₃ * p.2.2⁻¹ + 1 = 0
omit [Algebra (ZMod 5) F] in
private lemma mem_chiTripleSet_iff {ε₁ ε₂ ε₃ : ℤ} {y₁ y₂ y₃ : F} :
    (y₁, y₂, y₃) ∈ chiTripleSet F ε₁ ε₂ ε₃ ↔
      y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 ∧
      quadraticChar F y₁ = ε₁ ∧ quadraticChar F y₂ = ε₂ ∧ quadraticChar F y₃ = ε₃ ∧
      y₁ + y₂ + y₃ + 1 = 0 ∧ ε₁ * y₁⁻¹ - ε₂ * y₂⁻¹ - ε₃ * y₃⁻¹ + 1 = 0 := by
  simp [chiTripleSet]
omit [Algebra (ZMod 5) F] in
private lemma card_symSys3_eq_sum_triples :
    (symSys3 F).card =
      (chiTripleSet F 1 1 1).card + (chiTripleSet F 1 1 (-1)).card +
        (chiTripleSet F 1 (-1) 1).card + (chiTripleSet F (-1) 1 1).card +
        (chiTripleSet F 1 (-1) (-1)).card + (chiTripleSet F (-1) 1 (-1)).card +
        (chiTripleSet F (-1) (-1) 1).card + (chiTripleSet F (-1) (-1) (-1)).card := by
  let S : Finset (ℤ × ℤ × ℤ) :=
    ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ)
  have hbi : symSys3 F = S.biUnion fun t ↦ chiTripleSet F t.1 t.2.1 t.2.2 := by
    ext ⟨y₁, y₂, y₃⟩
    simp only [symSys3, chiTripleSet, S, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hy₁, hy₂, hy₃, hlin, hinv⟩ ↦
      ⟨(quadraticChar F y₁, quadraticChar F y₂, quadraticChar F y₃),
        ⟨quadraticChar_dichotomy (F := F) hy₁, quadraticChar_dichotomy (F := F) hy₂,
          quadraticChar_dichotomy (F := F) hy₃⟩, hy₁, hy₂, hy₃, rfl, rfl, rfl, hlin, hinv⟩,
      fun ⟨_, _, hy₁, hy₂, hy₃, hc1, hc2, hc3, hlin, hinv⟩ ↦
        ⟨hy₁, hy₂, hy₃, hlin, by rw [← hc1, ← hc2, ← hc3] at hinv; exact hinv⟩⟩
  rw [hbi, Finset.card_biUnion]
  · simp [S, Finset.sum_product]; ring
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ hp1 hp2
    rw [mem_chiTripleSet_iff] at hp1 hp2
    exact hne (Prod.ext (by linarith [hp1.2.2.2.1, hp2.2.2.2.1])
      (Prod.ext (by linarith [hp1.2.2.2.2.1, hp2.2.2.2.2.1])
        (by linarith [hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.1])))

private lemma no_sol_aux_system {y₁ y₂ y₃ : F} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (hchi : quadraticChar F y₁ = quadraticChar F y₂ ∧ quadraticChar F y₃ = -1)
    (hlin : y₁ + y₂ + y₃ + 1 = 0) (hinv : y₁⁻¹ - y₂⁻¹ + y₃⁻¹ + 1 = 0) : False := by
  have h5 := five_eq_zero_charFive' (F := F); have h2 := two_ne_zero_charFive' (F := F)
  have hy₂_ne1 : y₂ ≠ 1 := by
    rintro rfl
    have hy₃_eq : y₃ = -y₁ := by
      have hmul : y₁ * y₃ * (y₁⁻¹ + y₃⁻¹) = y₃ + y₁ := by field_simp [hy₁, hy₃]
      rw [show y₁⁻¹ + y₃⁻¹ = 0 by linear_combination hinv, mul_zero] at hmul
      linear_combination -hmul
    have hcy₃ : quadraticChar F y₃ = 1 := by
      rw [hy₃_eq, show -y₁ = (-1) * y₁ by ring, map_mul, quadraticChar_neg_one_charFive',
        one_mul, hchi.1, map_one]
    linarith [hchi.2]
  have hy₂_nem1 : y₂ ≠ -1 := by
    rintro rfl; rw [show y₃ = -y₁ by linear_combination hlin, inv_neg, inv_neg] at hinv
    exact h2 (by linear_combination hinv)
  have hy₂_sub1 : y₂ - 1 ≠ 0 := sub_ne_zero.mpr hy₂_ne1
  have hy₂_add1 : y₂ + 1 ≠ 0 := fun h ↦ hy₂_nem1 (by linear_combination h)
  have hprod : y₁ * y₃ = y₂ * (y₂ + 1) / (y₂ - 1) := by
    have h1 : (y₁ + y₃) / (y₁ * y₃) = (1 - y₂) / y₂ := by
      calc (y₁ + y₃) / (y₁ * y₃) = y₁⁻¹ + y₃⁻¹ := by field_simp [hy₁, hy₃]; ring
        _ = y₂⁻¹ - 1 := by linear_combination hinv
        _ = (1 - y₂) / y₂ := by field_simp [hy₂]
    have h2' := (div_eq_div_iff (mul_ne_zero hy₁ hy₃) hy₂).mp h1
    rw [show y₁ + y₃ = -(y₂ + 1) by linear_combination hlin] at h2'
    rw [eq_div_iff hy₂_sub1]; linear_combination h2'
  have hchi_ratio : quadraticChar F ((y₂ + 1) / (y₂ - 1)) = -1 := by
    have hm := congrArg (quadraticChar F) hprod
    rw [map_mul, hchi.1, hchi.2, mul_div_assoc, map_mul] at hm
    rcases quadraticChar_dichotomy (F := F) hy₂ with hc | hc <;> rw [hc] at hm <;> linarith
  have hsq : (2 * y₁ + (y₂ + 1)) ^ 2 = ((y₂ + 1) / (y₂ - 1)) * (y₂ - 2) ^ 2 := by
    have hdiff : (2 * y₁ + (y₂ + 1)) ^ 2 = (y₁ + y₃) ^ 2 - 4 * (y₁ * y₃) := by
      linear_combination (3 * y₁ + y₂ + 1 - y₃) * hlin
    rw [hdiff, show y₁ + y₃ = -(y₂ + 1) by linear_combination hlin, hprod]
    field_simp [hy₂_sub1]; linear_combination -h5
  by_cases hy₂_eq2 : y₂ = 2
  · rw [hy₂_eq2] at hsq; norm_num at hsq
    have hy₁_eq1 : y₁ = 1 := by linear_combination 3 * hsq - (y₁ + 2) * h5
    have hy₃_eq1 : y₃ = 1 := by rw [hy₁_eq1, hy₂_eq2] at hlin; linear_combination hlin - h5
    rw [hy₃_eq1, MulChar.map_one] at hchi; linarith [hchi.2]
  · have hy₂_sub2 : y₂ - 2 ≠ 0 := sub_ne_zero.mpr hy₂_eq2
    have hratio_sq : (y₂ + 1) / (y₂ - 1) = ((2 * y₁ + (y₂ + 1)) / (y₂ - 2)) ^ 2 := by
      rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hy₂_sub2)]
    have hratio_ne0 : (2 * y₁ + (y₂ + 1)) / (y₂ - 2) ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow two_ne_zero] at hratio_sq; exact div_ne_zero hy₂_add1 hy₂_sub1 hratio_sq
    rw [hratio_sq, quadraticChar_sq_one' hratio_ne0] at hchi_ratio; norm_num at hchi_ratio

omit [Algebra (ZMod 5) F] in
private lemma card_chiTripleSet_eq_zero_of_imp {ε₁ ε₂ ε₃ : ℤ}
    (h : ∀ y₁ y₂ y₃ : F, y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 →
      quadraticChar F y₁ = ε₁ → quadraticChar F y₂ = ε₂ → quadraticChar F y₃ = ε₃ →
      y₁ + y₂ + y₃ + 1 = 0 → ε₁ * y₁⁻¹ - ε₂ * y₂⁻¹ - ε₃ * y₃⁻¹ + 1 = 0 → False) :
    (chiTripleSet F ε₁ ε₂ ε₃).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; rintro ⟨y₁, y₂, y₃⟩ hp
  rcases mem_chiTripleSet_iff.mp hp with ⟨h1, h2, h3, c1, c2, c3, hl, hi⟩
  exact h y₁ y₂ y₃ h1 h2 h3 c1 c2 c3 hl hi

private lemma card_chiTripleSet_1_1_m1 : (chiTripleSet F 1 1 (-1)).card = 0 :=
  card_chiTripleSet_eq_zero_of_imp fun y₁ y₂ y₃ hy₁ hy₂ hy₃ hc1 hc2 hc3 hlin hinv ↦ by
    push_cast at hinv
    exact no_sol_aux_system hy₁ hy₂ hy₃ ⟨hc1.trans hc2.symm, hc3⟩ hlin (by linear_combination hinv)
private lemma card_chiTripleSet_1_m1_1 : (chiTripleSet F 1 (-1) 1).card = 0 :=
  card_chiTripleSet_eq_zero_of_imp fun y₁ y₂ y₃ hy₁ hy₂ hy₃ hc1 hc2 hc3 hlin hinv ↦ by
    push_cast at hinv; exact no_sol_aux_system hy₁ hy₃ hy₂ ⟨hc1.trans hc3.symm, hc2⟩
      (by linear_combination hlin) (by linear_combination hinv)
private lemma card_chiTripleSet_m1_1_1 : (chiTripleSet F (-1) 1 1).card = 0 :=
  card_chiTripleSet_eq_zero_of_imp fun y₁ y₂ y₃ hy₁ hy₂ hy₃ hc1 hc2 hc3 hlin hinv ↦ by
    push_cast at hinv
    refine no_sol_aux_system (div_ne_zero hy₂ hy₃) (inv_ne_zero hy₃) (div_ne_zero hy₁ hy₃)
      ⟨by rw [div_eq_mul_inv, map_mul, quadraticChar_inv_eq' hy₃, hc2, hc3]; norm_num,
       by rw [div_eq_mul_inv, map_mul, quadraticChar_inv_eq' hy₃, hc1, hc3]; norm_num⟩
      (by calc y₂ / y₃ + y₃⁻¹ + y₁ / y₃ + 1 = (y₁ + y₂ + y₃ + 1) / y₃ := by field_simp [hy₃]; ring
        _ = 0 := by rw [hlin, zero_div]) ?_
    have hmul : y₃⁻¹ * ((y₂ / y₃)⁻¹ - (y₃⁻¹)⁻¹ + (y₁ / y₃)⁻¹ + 1) =
        -(-y₁⁻¹ - y₂⁻¹ - y₃⁻¹ + 1) := by field_simp [hy₁, hy₂, hy₃]; ring
    have hinv' : -y₁⁻¹ - y₂⁻¹ - y₃⁻¹ + 1 = 0 := by linear_combination hinv
    rw [hinv', neg_zero] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hy₃)
private lemma card_chiTripleSet_m1_m1_m1 : (chiTripleSet F (-1) (-1) (-1)).card = 0 :=
  card_chiTripleSet_eq_zero_of_imp fun y₁ y₂ y₃ hy₁ hy₂ hy₃ hc1 hc2 hc3 hlin hinv ↦ by
    push_cast at hinv; exact no_sol_aux_system hy₂ hy₁ hy₃ ⟨hc2.trans hc1.symm, hc3⟩
      (by linear_combination hlin) (by linear_combination hinv)
private lemma two_mul_card_quadraticChar_eq {n : ℕ} (hq : Fintype.card F = 5 ^ n) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    (2 : ℤ) * ((Finset.univ.filter fun y : F ↦ y ≠ 0 ∧ quadraticChar F y = ε).card : ℤ) =
      (5 : ℤ) ^ n - 1 := by
  let s := Finset.univ.filter fun y : F ↦ y ≠ 0 ∧ quadraticChar F y = ε
  have hsub_s : s ⊆ Finset.univ.erase (0 : F) := fun y hy ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, Finset.mem_univ _⟩
  have hsum : ∑ y : F, (quadraticChar F y + ε) = (5 : ℤ) ^ n * ε := by
    simp_rw [Finset.sum_add_distrib, quadraticChar_sum_zero (ringChar_ne_two_charFive' (F := F)),
      Finset.sum_const, Finset.card_univ, hq, nsmul_eq_mul, zero_add, Nat.cast_pow, Nat.cast_ofNat]
  have hsub : ∑ y : F, (quadraticChar F y + ε) = ε + (2 * ε) * (s.card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
      show quadraticChar F 0 + ε = ε by simp]; congr 1
    have h1 : ∑ y ∈ s, (2 * ε) = ∑ y ∈ Finset.univ.erase (0 : F), (quadraticChar F y + ε) := by
      rw [← Finset.sum_subset hsub_s]
      · exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2]; ring
      · intro y hy hy_not; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hy_not
        rcases hε with rfl | rfl
        · rcases quadraticChar_dichotomy (F := F) (Finset.mem_erase.mp hy).1 with hcy | hcy
          · exact absurd ⟨(Finset.mem_erase.mp hy).1, hcy⟩ hy_not
          · rw [hcy]; ring
        · rcases quadraticChar_dichotomy (F := F) (Finset.mem_erase.mp hy).1 with hcy | hcy
          · rw [hcy]; ring
          · exact absurd ⟨(Finset.mem_erase.mp hy).1, hcy⟩ hy_not
    rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith
  rcases hε with rfl | rfl <;> linarith
private lemma ne_neg_one_of_quadraticChar_neg_one {x : F} (hx : quadraticChar F x = -1) : x ≠ -1 :=
  fun h ↦ by rw [h, quadraticChar_neg_one_charFive'] at hx; norm_num at hx
private lemma two_mul_card_chiTripleSet_1_m1_m1 {n : ℕ} (hq : Fintype.card F = 5 ^ n) :
    (2 : ℤ) * ((chiTripleSet F 1 (-1) (-1)).card : ℤ) = (5 : ℤ) ^ n - 1 := by
  let s := Finset.univ.filter fun y : F ↦ y ≠ 0 ∧ quadraticChar F y = -1
  have hbij : (chiTripleSet F 1 (-1) (-1)).card = s.card := by
    refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
    · intro ⟨y₁, y₂, y₃⟩ hp; rw [mem_chiTripleSet_iff] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2.2.2.1⟩
    · rintro ⟨y₁, y₂, y₃⟩ hp ⟨z₁, z₂, z₃⟩ hq_mem h; dsimp only at h; subst h
      rw [mem_chiTripleSet_iff] at hp hq_mem
      have hsolve : ∀ a c : F, a ≠ 0 → c ≠ 0 → quadraticChar F c = -1 → a + y₂ + c + 1 = 0 →
          (1 : ℤ) * a⁻¹ - (-1 : ℤ) * y₂⁻¹ - (-1 : ℤ) * c⁻¹ + 1 = 0 → a = -1 ∧ c = -y₂ := by
        intro a c ha hc hcc hlin hinv
        have hab_prod : a * y₂ = c := by
          have h1 : (a + y₂) / (a * y₂) = -(c + 1) / c := by
            calc (a + y₂) / (a * y₂) = a⁻¹ + y₂⁻¹ := by field_simp [ha, hp.2.1]; ring
              _ = -(c⁻¹ + 1) := by linear_combination hinv
              _ = -(c + 1) / c := by field_simp [hc]; ring
          have h2' := (div_eq_div_iff (mul_ne_zero ha hp.2.1) hc).mp h1
          rw [show a + y₂ = -(c + 1) by linear_combination hlin] at h2'
          have hcn : -(c + 1) ≠ 0 := neg_ne_zero.mpr fun h ↦
            ne_neg_one_of_quadraticChar_neg_one hcc (by linear_combination h)
          exact (mul_left_cancel₀ hcn h2').symm
        have ha1 : a + 1 = 0 := (mul_eq_zero.mp (show (a + 1) * (y₂ + 1) = 0 by
          linear_combination hlin + hab_prod)).resolve_right
          (fun h : y₂ + 1 = 0 ↦
            ne_neg_one_of_quadraticChar_neg_one hp.2.2.2.2.1 (by linear_combination h))
        exact ⟨by linear_combination ha1, by linear_combination hlin - ha1⟩
      have h1 := hsolve y₁ y₃ hp.1 hp.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
      have h2 := hsolve z₁ z₃ hq_mem.1 hq_mem.2.2.1 hq_mem.2.2.2.2.2.1
        hq_mem.2.2.2.2.2.2.1 hq_mem.2.2.2.2.2.2.2
      rw [h1.1, h2.1, h1.2, h2.2]
    · intro y hy; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(-1, y, -y), ?_, rfl⟩; rw [mem_chiTripleSet_iff]
      refine ⟨neg_ne_zero.mpr one_ne_zero, hy.1, neg_ne_zero.mpr hy.1,
        quadraticChar_neg_one_charFive', hy.2,
        by rw [show -y = (-1) * y by ring, map_mul, quadraticChar_neg_one_charFive', one_mul, hy.2],
        by ring, by push_cast; field_simp [hy.1]; ring⟩
  rw [hbij]; exact two_mul_card_quadraticChar_eq hq (-1) (Or.inr rfl)
private lemma four_mul_card_sBase_filter {n : ℕ} (hq : Fintype.card F = 5 ^ n) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    (4 * ε) * ((((Finset.univ.erase (0 : F)).erase 1).erase (-1)).filter
      fun y : F ↦ quadraticChar F y = ε ∧ quadraticChar F (y ^ 2 - 1) = 1).card =
      quinaryCubicCharSum F + ε * (5 : ℤ) ^ n - 5 * ε - 2 := by
  have hm1_ne1 : (-1 : F) ≠ 1 := fun h ↦ two_ne_zero_charFive' (F := F) (by linear_combination -h)
  let sBase : Finset F := ((Finset.univ.erase (0 : F)).erase 1).erase (-1)
  let sFilt := sBase.filter fun y : F ↦ quadraticChar F y = ε ∧ quadraticChar F (y ^ 2 - 1) = 1
  let f : F → ℤ := fun y ↦ (quadraticChar F y + ε) * (quadraticChar F (y ^ 2 - 1) + 1)
  have hcard_sum : (4 * ε) * (sFilt.card : ℤ) = ∑ y ∈ sBase, f y := by
    have h1 : ∑ y ∈ sFilt, (4 * ε) = ∑ y ∈ sBase, f y := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun y : F ↦ quadraticChar F y = ε ∧ quadraticChar F (y ^ 2 - 1) = 1) sBase)]
      · exact Finset.sum_congr rfl fun y hy ↦ by
          obtain ⟨_, hcy, hcsq⟩ := Finset.mem_filter.mp hy; simp only [f, hcy, hcsq]; ring
      · intro y hy hy_not; have hy_in : y ∈ sBase := hy
        simp only [sBase, Finset.mem_erase, Finset.mem_univ] at hy
        simp only [Finset.mem_filter, not_and] at hy_not
        have hsq_ne : y ^ 2 - 1 ≠ 0 := fun h0 ↦ by
          rcases mul_eq_zero.mp (show (y - 1) * (y + 1) = 0 by linear_combination h0) with h | h
          · exact hy.2.1 (sub_eq_zero.mp h)
          · exact hy.1 (by linear_combination h)
        rcases hε with rfl | rfl <;>
          rcases quadraticChar_dichotomy (F := F) hy.2.2.1 with hcy | hcy <;>
          rcases quadraticChar_dichotomy (F := F) hsq_ne with hcsq | hcsq <;>
          first | exact absurd hcsq (hy_not hy_in hcy) | (simp only [f, hcy, hcsq]; ring)
    rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have her0 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : F))).symm
  have her1 := (Finset.add_sum_erase (Finset.univ.erase (0 : F)) f
    (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)).symm
  have herm1 := (Finset.add_sum_erase ((Finset.univ.erase (0 : F)).erase 1) f (Finset.mem_erase.mpr
    ⟨hm1_ne1, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩)).symm
  have hf_vals : f 0 = 2 * ε ∧ f 1 = 1 + ε ∧ f (-1) = 1 + ε :=
    ⟨by dsimp only [f]; rw [zero_pow two_ne_zero, zero_sub, quadraticChar_zero,
        quadraticChar_neg_one_charFive']; ring,
     by dsimp only [f]; rw [one_pow, sub_self, map_one, quadraticChar_zero]; ring,
     by dsimp only [f]; rw [neg_sq, one_pow, sub_self, quadraticChar_neg_one_charFive',
        quadraticChar_zero]; ring⟩
  have hfull : ∑ y : F, f y = quinaryCubicCharSum F + ε * (5 : ℤ) ^ n - ε := by
    have hterm : ∀ y : F, f y = quadraticChar F (y * (y - 1) * (y + 1)) +
        quadraticChar F y + ε * quadraticChar F (1 * y ^ 2 + 0 * y + (-1)) + ε := fun y ↦ by
      have hsq : y * (y - 1) * (y + 1) = y * (y ^ 2 - 1) := by ring
      have hq2 := congrArg (quadraticChar F) (show y ^ 2 - 1 = 1 * y ^ 2 + 0 * y + (-1) by ring)
      simp only [f]; rw [hsq, map_mul, hq2]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hdisc : (0 : F) ^ 2 - 4 * (-1) * 1 ≠ 0 := fun h ↦
      (one_ne_zero : (1 : F) ≠ 0) (by linear_combination five_eq_zero_charFive' (F := F) - h)
    rw [sum_quadraticChar_quadratic (ringChar_ne_two_charFive' (F := F)) one_ne_zero 0 (-1),
      ite_eq_right_iff.mpr fun h ↦ absurd h hdisc, map_one,
      quadraticChar_sum_zero (ringChar_ne_two_charFive' (F := F)), hq]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    change quinaryCubicCharSum F + 0 + ε * (-1) + (5 : ℤ) ^ n * ε = _; ring
  change (4 * ε) * (sFilt.card : ℤ) = _
  rw [hcard_sum]; linarith [hf_vals.1, hf_vals.2.1, hf_vals.2.2]
omit [Fintype F] [DecidableEq F] in
private lemma rat_triple_param {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ham1 : a ≠ -1) (hlin : a + b + c + 1 = 0) (hinv : a⁻¹ - b⁻¹ - c⁻¹ + 1 = 0) :
    b ≠ 1 ∧ b ≠ -1 ∧ c = (b + 1) / (b - 1) ∧ a = -b * (b + 1) / (b - 1) := by
  have h2 := two_ne_zero_charFive' (F := F)
  have hb_ne1 : b ≠ 1 := by
    rintro rfl
    have hac : a = c := by
      have hmul : a * c * (a⁻¹ - c⁻¹) = c - a := by field_simp [ha, hc]
      rw [show a⁻¹ - c⁻¹ = 0 by linear_combination hinv, mul_zero] at hmul; linear_combination hmul
    rw [hac] at hlin
    have hcm1 : c = -1 := by
      have h0 := (mul_eq_zero.mp (show 2 * (c + 1) = 0 by linear_combination hlin)).resolve_left h2
      linear_combination h0
    exact ham1 (hac.trans hcm1)
  have hb_nem1 : b ≠ -1 := by
    rintro rfl; rw [show c = -a by linear_combination hlin, inv_neg, inv_neg] at hinv
    have h0 := (mul_eq_zero.mp (show 2 * (a⁻¹ + 1) = 0 by linear_combination hinv)).resolve_left h2
    have hmul := congrArg (· * a) h0
    simp only [add_mul, inv_mul_cancel₀ ha, one_mul, zero_mul] at hmul
    exact ham1 (by linear_combination hmul)
  have hb_sub1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb_ne1
  have hprod : a = -(b * c) := by
    have h1 : (b + c) / (b * c) = (a + 1) / a := by
      calc (b + c) / (b * c) = b⁻¹ + c⁻¹ := by field_simp [hb, hc]; ring
        _ = a⁻¹ + 1 := by linear_combination -hinv
        _ = (a + 1) / a := by field_simp [ha]; ring
    have h2' := (div_eq_div_iff (mul_ne_zero hb hc) ha).mp h1
    rw [show b + c = -(a + 1) by linear_combination hlin] at h2'
    exact mul_left_cancel₀ (fun h : a + 1 = 0 ↦ ham1 (by linear_combination h))
      (by linear_combination -h2')
  have hc_eq : c = (b + 1) / (b - 1) := by rw [eq_div_iff hb_sub1]; linear_combination hprod - hlin
  exact ⟨hb_ne1, hb_nem1, hc_eq, by rw [hprod, hc_eq]; ring⟩
private lemma four_mul_card_chiTripleSet_m1_1_m1 {n : ℕ} (hq : Fintype.card F = 5 ^ n) :
    (4 : ℤ) * ((chiTripleSet F (-1) 1 (-1)).card : ℤ) =
      -quinaryCubicCharSum F + (5 : ℤ) ^ n - 3 := by
  let sBase := ((Finset.univ.erase (0 : F)).erase 1).erase (-1)
  let sNP := sBase.filter fun y : F ↦ quadraticChar F y = -1 ∧ quadraticChar F (y ^ 2 - 1) = 1
  have hbij : (chiTripleSet F (-1) 1 (-1)).card = sNP.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨y₁, y₂, y₃⟩ hp; rw [mem_chiTripleSet_iff] at hp
      rcases hp with ⟨hy₁, hy₂, hy₃, hc1, hc2, hc3, hlin, hinv⟩; push_cast at hinv
      obtain ⟨hy₁_ne1, hy₁_nem1, hy₂_eq, _⟩ := rat_triple_param hy₃ hy₁ hy₂
        (ne_neg_one_of_quadraticChar_neg_one hc3)
        (by linear_combination hlin) (by linear_combination hinv)
      have hchi_sq : quadraticChar F (y₁ ^ 2 - 1) = 1 := by
        have hm := congrArg (quadraticChar F) hy₂_eq
        rw [hc2, div_eq_mul_inv, map_mul, quadraticChar_inv_eq' (sub_ne_zero.mpr hy₁_ne1),
          ← map_mul, show (y₁ + 1) * (y₁ - 1) = y₁ ^ 2 - 1 by ring] at hm; exact hm.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy₁_nem1, Finset.mem_erase.mpr
        ⟨hy₁_ne1, Finset.mem_erase.mpr ⟨hy₁, Finset.mem_univ _⟩⟩⟩, hc1, hchi_sq⟩
    · rintro ⟨y₁, y₂, y₃⟩ hp ⟨z₁, z₂, z₃⟩ hq_mem h; dsimp only at h; subst h
      rw [mem_chiTripleSet_iff] at hp hq_mem; push_cast at hp hq_mem
      have huniq : ∀ u v : F, u ≠ 0 → v ≠ 0 → quadraticChar F v = -1 →
          y₁ + u + v + 1 = 0 → -y₁⁻¹ - u⁻¹ + v⁻¹ + 1 = 0 →
          u = (y₁ + 1) / (y₁ - 1) ∧ v = -y₁ * (y₁ + 1) / (y₁ - 1) := fun u v hu hv hcv hl hi ↦
        (rat_triple_param hv hp.1 hu (ne_neg_one_of_quadraticChar_neg_one hcv)
          (by linear_combination hl) (by linear_combination hi)).2.2
      obtain ⟨hy₂, hy₃⟩ := huniq y₂ y₃ hp.2.1 hp.2.2.1 hp.2.2.2.2.2.1
        hp.2.2.2.2.2.2.1 (by linear_combination hp.2.2.2.2.2.2.2)
      obtain ⟨hz₂, hz₃⟩ := huniq z₂ z₃ hq_mem.2.1 hq_mem.2.2.1 hq_mem.2.2.2.2.2.1
        hq_mem.2.2.2.2.2.2.1 (by linear_combination hq_mem.2.2.2.2.2.2.2)
      rw [hy₂, hz₂, hy₃, hz₃]
    · intro y hy; obtain ⟨hy_base, hcy, hcsq⟩ := Finset.mem_filter.mp hy
      simp only [sBase, Finset.mem_erase, Finset.mem_univ] at hy_base
      rcases hy_base with ⟨hym1, hy1, hy0, _⟩
      have hsub1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      have hadd1 : y + 1 ≠ 0 := fun h ↦ hym1 (by linear_combination h)
      have hc2 : quadraticChar F ((y + 1) / (y - 1)) = 1 := by
        rw [div_eq_mul_inv, map_mul, quadraticChar_inv_eq' hsub1, ← map_mul,
          show (y + 1) * (y - 1) = y ^ 2 - 1 by ring, hcsq]
      refine ⟨(y, (y + 1) / (y - 1), -y * (y + 1) / (y - 1)), ?_, rfl⟩
      rw [mem_chiTripleSet_iff]
      refine ⟨hy0, div_ne_zero hadd1 hsub1,
        div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy0) hadd1) hsub1, hcy, hc2,
        by rw [show -y * (y + 1) / (y - 1) = (-1) * y * ((y + 1) / (y - 1)) by ring,
          map_mul, map_mul, quadraticChar_neg_one_charFive', hcy, hc2, one_mul, mul_one],
        by field_simp [hsub1]; ring, by push_cast; field_simp [hy0, hadd1, hsub1]; ring⟩
  rw [hbij]; have hs := four_mul_card_sBase_filter (F := F) hq (-1) (Or.inr rfl)
  change (4 * -1) * (sNP.card : ℤ) = _ at hs; linarith
omit [Algebra (ZMod 5) F] in
private lemma card_chiTripleSet_m1_m1_1 :
    (chiTripleSet F (-1) (-1) 1).card = (chiTripleSet F (-1) 1 (-1)).card := by
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2.2, p.2.1)) ?_ ?_ ?_
  · intro ⟨y₁, y₂, y₃⟩ hp; rw [mem_chiTripleSet_iff] at hp ⊢
    rcases hp with ⟨hy₁, hy₂, hy₃, hc1, hc2, hc3, hlin, hinv⟩
    exact ⟨hy₁, hy₃, hy₂, hc1, hc3, hc2, by linear_combination hlin, by linear_combination hinv⟩
  · rintro ⟨y₁, y₂, y₃⟩ _ ⟨z₁, z₂, z₃⟩ _ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨z₁, z₂, z₃⟩ hz; rw [mem_chiTripleSet_iff] at hz
    refine ⟨(z₁, z₃, z₂), ?_, rfl⟩; rw [mem_chiTripleSet_iff]
    exact ⟨hz.1, hz.2.2.1, hz.2.1, hz.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.1,
      by linear_combination hz.2.2.2.2.2.2.1, by linear_combination hz.2.2.2.2.2.2.2⟩
private lemma four_mul_card_chiTripleSet_1_1_1 {n : ℕ} (hq : Fintype.card F = 5 ^ n) :
    (4 : ℤ) * ((chiTripleSet F 1 1 1).card : ℤ) =
      3 * (5 : ℤ) ^ n - 9 + quinaryCubicCharSum F - (if Even n then 8 else 0) := by
  have h5 := five_eq_zero_charFive' (F := F); have h2 := two_ne_zero_charFive' (F := F)
  let sEq := (chiTripleSet F 1 1 1).filter fun p : F × F × F ↦ p.1 = -1
  let sNe := (chiTripleSet F 1 1 1).filter fun p : F × F × F ↦ p.1 ≠ -1
  have hsplit : (chiTripleSet F 1 1 1).card = sEq.card + sNe.card :=
    (card_filter_add_not (chiTripleSet F 1 1 1) fun p : F × F × F ↦ p.1 = -1).symm
  have hsEq : (2 : ℤ) * (sEq.card : ℤ) = (5 : ℤ) ^ n - 1 := by
    let sPos := Finset.univ.filter fun y : F ↦ y ≠ 0 ∧ quadraticChar F y = 1
    have hbij : sEq.card = sPos.card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
      · intro ⟨y₁, y₂, y₃⟩ hp; simp only [sEq, Finset.mem_filter, mem_chiTripleSet_iff] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2.1, hp.1.2.2.2.2.1⟩
      · rintro ⟨y₁, y₂, y₃⟩ hp ⟨z₁, z₂, z₃⟩ hq_mem h; dsimp only at h; subst h
        simp only [sEq, Finset.mem_filter, mem_chiTripleSet_iff] at hp hq_mem
        have hy₃ : y₃ = -y₂ := by
          have hl := hp.1.2.2.2.2.2.2.1; rw [hp.2] at hl; linear_combination hl
        have hz₃ : z₃ = -y₂ := by
          have hl := hq_mem.1.2.2.2.2.2.2.1; rw [hq_mem.2] at hl; linear_combination hl
        rw [hp.2, hq_mem.2, hy₃, hz₃]
      · intro y hy; simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(-1, y, -y), ?_, rfl⟩; rw [Finset.mem_filter, mem_chiTripleSet_iff]
        refine ⟨⟨neg_ne_zero.mpr one_ne_zero, hy.1, neg_ne_zero.mpr hy.1,
          quadraticChar_neg_one_charFive', hy.2, ?_, by ring, ?_⟩, rfl⟩
        · rw [show -y = (-1) * y by ring, map_mul, quadraticChar_neg_one_charFive', one_mul, hy.2]
        · push_cast; field_simp [hy.1]; ring
    rw [hbij]; exact two_mul_card_quadraticChar_eq hq 1 (Or.inl rfl)
  let sBase := ((Finset.univ.erase (0 : F)).erase 1).erase (-1)
  let sPP := sBase.filter fun y : F ↦ quadraticChar F y = 1 ∧ quadraticChar F (y ^ 2 - 1) = 1
  let sPP' := (sPP.erase 2).erase (-2)
  have hsNe : (4 : ℤ) * (sNe.card : ℤ) =
      quinaryCubicCharSum F + (5 : ℤ) ^ n - 7 - (if Even n then 8 else 0) := by
    have hbij : sNe.card = sPP'.card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
      · intro ⟨y₁, y₂, y₃⟩ hp
        simp only [sNe, Finset.mem_filter, mem_chiTripleSet_iff] at hp; push_cast at hp
        rcases hp with ⟨⟨hy₁, hy₂, hy₃, hc1, hc2, hc3, hlin, hinv⟩, hy₁_nem1⟩
        obtain ⟨hy₂_ne1, hy₂_nem1, hy₃_eq, hy₁_eq⟩ :=
          rat_triple_param hy₁ hy₂ hy₃ hy₁_nem1 hlin (by linear_combination hinv)
        have hy₂_ne2 : y₂ ≠ 2 := fun h2eq ↦
          hy₁_nem1 (by rw [hy₁_eq, h2eq]; field_simp [h2]; linear_combination -h5)
        have hy₂_nem2 : y₂ ≠ -2 := fun hm2eq ↦ hy₁_nem1 (by
          have hm3 : (-3 : F) ≠ 0 := fun h ↦ h2 (by linear_combination h5 + h)
          rw [hy₁_eq, hm2eq, show (-2 : F) - 1 = -3 by ring, div_eq_iff hm3]
          linear_combination -h5)
        have hchi_sq : quadraticChar F (y₂ ^ 2 - 1) = 1 := by
          have hm := congrArg (quadraticChar F) hy₃_eq
          rw [hc3, div_eq_mul_inv, map_mul, quadraticChar_inv_eq' (sub_ne_zero.mpr hy₂_ne1),
            ← map_mul, show (y₂ + 1) * (y₂ - 1) = y₂ ^ 2 - 1 by ring] at hm; exact hm.symm
        exact Finset.mem_erase.mpr ⟨hy₂_nem2, Finset.mem_erase.mpr ⟨hy₂_ne2, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hy₂_nem1, Finset.mem_erase.mpr
            ⟨hy₂_ne1, Finset.mem_erase.mpr ⟨hy₂, Finset.mem_univ _⟩⟩⟩, hc2, hchi_sq⟩⟩⟩
      · rintro ⟨y₁, y₂, y₃⟩ hp ⟨z₁, z₂, z₃⟩ hq_mem h; dsimp only at h; subst h
        simp only [sNe, Finset.mem_filter, mem_chiTripleSet_iff] at hp hq_mem
        push_cast at hp hq_mem
        obtain ⟨_, _, hy₃, hy₁⟩ := rat_triple_param hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.2
          hp.1.2.2.2.2.2.2.1 (by linear_combination hp.1.2.2.2.2.2.2.2)
        obtain ⟨_, _, hz₃, hz₁⟩ := rat_triple_param hq_mem.1.1 hq_mem.1.2.1 hq_mem.1.2.2.1 hq_mem.2
          hq_mem.1.2.2.2.2.2.2.1 (by linear_combination hq_mem.1.2.2.2.2.2.2.2)
        rw [hy₁, hz₁, hy₃, hz₃]
      · intro y hy; simp only [sPP', sPP, Finset.mem_erase, Finset.mem_filter] at hy
        rcases hy with ⟨hy_nem2, hy_ne2, hy_base, hcy, hcsq⟩
        simp only [sBase, Finset.mem_erase, Finset.mem_univ] at hy_base
        rcases hy_base with ⟨hym1, hy1, hy0, _⟩
        have hsub1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
        have hadd1 : y + 1 ≠ 0 := fun h ↦ hym1 (by linear_combination h)
        have hc3 : quadraticChar F ((y + 1) / (y - 1)) = 1 := by
          rw [div_eq_mul_inv, map_mul, quadraticChar_inv_eq' hsub1, ← map_mul,
            show (y + 1) * (y - 1) = y ^ 2 - 1 by ring, hcsq]
        have hc1 : quadraticChar F (-y * (y + 1) / (y - 1)) = 1 := by
          rw [show -y * (y + 1) / (y - 1) = (-1) * y * ((y + 1) / (y - 1)) by ring,
            map_mul, map_mul, quadraticChar_neg_one_charFive', hcy, hc3, one_mul, mul_one]
        have hne_m1 : -y * (y + 1) / (y - 1) ≠ -1 := fun heq ↦ by
          rcases mul_eq_zero.mp (show (y - 2) * (y + 2) = 0 by
            linear_combination -(div_eq_iff hsub1).mp heq - h5) with h | h
          · exact hy_ne2 (sub_eq_zero.mp h)
          · exact hy_nem2 (by linear_combination h)
        refine ⟨(-y * (y + 1) / (y - 1), y, (y + 1) / (y - 1)), ?_, rfl⟩
        rw [Finset.mem_filter, mem_chiTripleSet_iff]
        refine ⟨⟨div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy0) hadd1) hsub1, hy0,
          div_ne_zero hadd1 hsub1, hc1, hcy, hc3, ?_, ?_⟩, hne_m1⟩
        · field_simp [hsub1]; ring
        · push_cast; field_simp [hy0, hadd1, hsub1]; ring
    have hsum_pp := four_mul_card_sBase_filter (F := F) hq 1 (Or.inl rfl)
    change (4 * 1) * (sPP.card : ℤ) = _ at hsum_pp
    have h2_mem : (2 : F) ∈ sBase := by
      simp only [sBase, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h2 (by linear_combination h5 - h),
        fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by linear_combination h), h2⟩
    have hm2_mem : (-2 : F) ∈ sBase := by
      simp only [sBase, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by linear_combination -h),
        fun h ↦ h2 (by linear_combination h5 + h), neg_ne_zero.mpr h2⟩
    have h2_ne_m2 : (-2 : F) ≠ 2 := fun h ↦
      (one_ne_zero : (1 : F) ≠ 0) (by linear_combination h5 + h)
    have hc2_m2 : quadraticChar F (-2) = quadraticChar F 2 := by
      rw [show (-2 : F) = (-1) * 2 by ring, map_mul, quadraticChar_neg_one_charFive', one_mul]
    have hsPP_iff : ∀ x : F, x ∈ sBase → x ^ 2 - 1 = -2 →
        quadraticChar F x = quadraticChar F 2 → (x ∈ sPP ↔ Even n) := fun x hxb hsq hcx ↦ by
      simp only [sPP, hxb, true_and, Finset.mem_filter, hsq, hcx, hc2_m2, and_self,
        quadraticChar_two_charFive' hq]; split_ifs with he <;> simp [he]
    have h2_iff := hsPP_iff 2 h2_mem (by linear_combination h5) rfl
    have hm2_iff := hsPP_iff (-2) hm2_mem (by linear_combination h5) hc2_m2
    rw [hbij]; by_cases he : Even n
    · have hc1 := Finset.card_erase_of_mem (h2_iff.mpr he)
      have hc2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h2_ne_m2, hm2_iff.mpr he⟩)
      have hcard2 : 2 ≤ sPP.card := by
        simpa [Finset.card_pair h2_ne_m2.symm] using
          Finset.card_le_card (show ({2, -2} : Finset F) ⊆ sPP by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact h2_iff.mpr he
            · rw [Finset.mem_singleton.mp hx']; exact hm2_iff.mpr he)
      change sPP'.card = (sPP.erase 2).card - 1 at hc2
      simp only [he, ↓reduceIte]; omega
    · rw [show sPP' = sPP by dsimp only [sPP']; rw [Finset.erase_eq_of_notMem (mt h2_iff.mp he),
        Finset.erase_eq_of_notMem (mt hm2_iff.mp he)]]; simp only [he, ↓reduceIte]; omega
  omega

/-- Scaled integer form of **Lemma 7** (`N_4value`):
$4 \cdot {}_{-1}N_4 = 4 + 16(5^n - 1) + (5^n - 1)(7 \cdot 5^n - 17 - \Gamma_{5,n})$ for even $n$,
and $4 + 8(5^n - 1) + (5^n - 1)(7 \cdot 5^n - 17 - \Gamma_{5,n})$ for odd $n$. -/
theorem four_mul_cN4_quinaryHalf {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (4 : ℤ) * (cN4 F ((5 ^ n - 3) / 2) (-1) : ℤ) =
      if Even n then 4 + 16 * ((5 : ℤ) ^ n - 1) +
        ((5 : ℤ) ^ n - 1) * (7 * (5 : ℤ) ^ n - 17 - quinaryCubicCharSum F)
      else 4 + 8 * ((5 : ℤ) ^ n - 1) +
        ((5 : ℤ) ^ n - 1) * (7 * (5 : ℤ) ^ n - 17 - quinaryCubicCharSum F) := by
  have h5n := five_le_pow' hn; have h111 := four_mul_card_chiTripleSet_1_1_1 (F := F) hq
  rw [cN4_eq_card_symSys4 hn, ← card_filter_add_not (symSys4 F ((5 ^ n - 3) / 2))
      (fun p : F × F × F × F ↦ p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0),
    card_symSys4_nonzero hn hq, card_symSys4_has_zero hn hq]
  have hsys3 : (4 : ℤ) * ((symSys3 F).card : ℤ) =
      7 * (5 : ℤ) ^ n - 17 - quinaryCubicCharSum F - (if Even n then 8 else 0) := by
    rw [card_symSys3_eq_sum_triples]; push_cast
    linarith [card_chiTripleSet_1_1_m1 (F := F), card_chiTripleSet_1_m1_1 (F := F),
      card_chiTripleSet_m1_1_1 (F := F), card_chiTripleSet_m1_m1_m1 (F := F),
      two_mul_card_chiTripleSet_1_m1_m1 (F := F) hq,
      four_mul_card_chiTripleSet_m1_1_m1 (F := F) hq, card_chiTripleSet_m1_m1_1 (F := F)]
  push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 5 ^ n)]; simp only [Nat.cast_pow, Nat.cast_ofNat]
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h111 hsys3 ⊢
  · rw [show ((4 * 2 - 2 : ℕ) : ℤ) = 6 by norm_num]
    calc 4 * (((5 : ℤ) ^ n - 1) * ↑(symSys3 F).card + (1 + ((5 : ℤ) ^ n - 1) * 6))
        = 4 + 24 * ((5 : ℤ) ^ n - 1) + ((5 : ℤ) ^ n - 1) * (4 * ↑(symSys3 F).card) := by ring
      _ = _ := by rw [hsys3]; ring
  · rw [show ((4 * 1 - 2 : ℕ) : ℤ) = 2 by norm_num]
    calc 4 * (((5 : ℤ) ^ n - 1) * ↑(symSys3 F).card + (1 + ((5 : ℤ) ^ n - 1) * 2))
        = 4 + 8 * ((5 : ℤ) ^ n - 1) + ((5 : ℤ) ^ n - 1) * (4 * ↑(symSys3 F).card) := by ring
      _ = _ := by rw [hsys3]; ring
/-- **Lemma 7** (`N_4value`): exact value of ${}_{-1}N_4$ for $F(x) = x^{(5^n - 3)/2}$
over $\mathbb{F}_{5^n}$ ($1 \le n$). -/
theorem cN4_quinaryHalf {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (cN4 F ((5 ^ n - 3) / 2) (-1) : ℤ) =
      if Even n then 1 + 4 * ((5 : ℤ) ^ n - 1) +
        ((5 : ℤ) ^ n - 1) * (7 * (5 : ℤ) ^ n - 17 - quinaryCubicCharSum F) / 4
      else 1 + 2 * ((5 : ℤ) ^ n - 1) +
        ((5 : ℤ) ^ n - 1) * (7 * (5 : ℤ) ^ n - 17 - quinaryCubicCharSum F) / 4 := by
  have h4 := four_mul_cN4_quinaryHalf (F := F) hn hq
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h4 ⊢ <;> omega
end Lemma7
section Theorem9
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F]
private lemma four_mul_sum_sq_quinaryHalf {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (4 : ℤ) * (∑ i ∈ Finset.Icc (0 : ℕ) 2,
        (i : ℤ) ^ 2 * (cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) i : ℤ)) =
      if Even n then -quinaryCubicCharSum F + 7 * (5 : ℤ) ^ n - 5
      else -quinaryCubicCharSum F + 7 * (5 : ℤ) ^ n - 13 := by
  have h5n := five_le_pow' (show 1 ≤ n by omega)
  have hq' : Nat.card F = 5 ^ n := (Nat.card_eq_fintype_card (α := F)).trans hq
  have hcm1 : (-1 : F) ≠ 1 := fun h ↦ two_ne_zero_charFive' (F := F) (by linear_combination -h)
  have hmom := cN4_eq_sum_sq_cDiffSpectrumCount (K := F) (show 0 < (5 ^ n - 3) / 2 by omega) hcm1
  rw [cDiffUniformity_quinaryHalf hn hq', hq',
    (quinaryHalf_coprime (show 1 ≤ n by omega)).gcd_eq_one, mul_one] at hmom
  have hm := congrArg (Nat.cast : ℕ → ℤ) hmom
  push_cast [Nat.cast_sub (show 1 ≤ 5 ^ n by omega)] at hm
  have h4n4 := four_mul_cN4_quinaryHalf (F := F) (show 1 ≤ n by omega) hq
  have hsub_pos : (0 : ℤ) < (5 : ℤ) ^ n - 1 := by
    have : (25 : ℤ) ≤ (5 : ℤ) ^ n := by
      exact_mod_cast (show (25 : ℕ) ≤ 5 ^ n from Nat.pow_le_pow_right (by decide : 1 ≤ 5) hn)
    omega
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h4n4 ⊢ <;>
    exact mul_left_cancel₀ hsub_pos.ne' (by linarith)
/-- Second moment of the $(-1)$-differential spectrum of $F(x) = x^{(5^n - 3)/2}$ over
$\mathbb{F}_{5^n}$ ($2 \le n$), matching Eq. (32) of Zhang–Yan (`arXiv:2201.06172v1`). -/
theorem sum_sq_mul_cDiffSpectrumCount_quinaryHalf {n : ℕ} (hn : 2 ≤ n)
    (hq : Fintype.card F = 5 ^ n) :
    (∑ i ∈ Finset.Icc (0 : ℕ) 2,
        (i : ℤ) ^ 2 * (cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) i : ℤ)) =
      if Even n then (-quinaryCubicCharSum F + 7 * (5 : ℤ) ^ n - 5) / 4
      else (-quinaryCubicCharSum F + 7 * (5 : ℤ) ^ n - 13) / 4 := by
  have h4 := four_mul_sum_sq_quinaryHalf (F := F) hn hq
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h4 ⊢ <;> omega
private lemma quinaryHalf_spectrum_linear_system {n : ℕ} (hn : 2 ≤ n)
    (hq : Fintype.card F = 5 ^ n) :
    let ω₀ : ℤ := cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 0
    let ω₁ : ℤ := cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1
    let ω₂ : ℤ := cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 2
    ω₀ + ω₁ + ω₂ = (5 : ℤ) ^ n ∧ ω₁ + 2 * ω₂ = (5 : ℤ) ^ n ∧
      (4 : ℤ) * (ω₁ + 4 * ω₂) = if Even n then -quinaryCubicCharSum F + 7 * (5 : ℤ) ^ n - 5
        else -quinaryCubicCharSum F + 7 * (5 : ℤ) ^ n - 13 := by
  have hq' : Nat.card F = 5 ^ n := (Nat.card_eq_fintype_card (α := F)).trans hq
  have hIcc : Finset.Icc (0 : ℕ) 2 = {0, 1, 2} := by decide
  have hs0 := sum_cDiffSpectrumCount_eq_card (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1)
  have hs1 := sum_mul_cDiffSpectrumCount_eq_card (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1)
  have hs2 := four_mul_sum_sq_quinaryHalf (F := F) hn hq
  rw [cDiffUniformity_quinaryHalf hn hq', hq', hIcc] at hs0 hs1; rw [hIcc] at hs2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true,
    Finset.sum_singleton] at hs0 hs1 hs2
  exact ⟨by have h := congrArg (Nat.cast : ℕ → ℤ) hs0; push_cast at h; linarith,
    by have h := congrArg (Nat.cast : ℕ → ℤ) hs1; push_cast at h; linarith, by simpa using hs2⟩
/-- Exact multiplicity ${}_{-1}\omega_0$ of $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$
($2 \le n$) in **Theorem 9** (`p=5spectrum`). -/
theorem cDiffSpectrumCount_quinaryHalf_zero {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 0 : ℤ) =
      if Even n then (-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 5) / 8
      else (-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 13) / 8 := by
  rcases quinaryHalf_spectrum_linear_system (F := F) hn hq with ⟨_, _, h2⟩
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h2 ⊢ <;> omega
/-- Exact multiplicity ${}_{-1}\omega_1$ of $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$
($2 \le n$) in **Theorem 9** (`p=5spectrum`). -/
theorem cDiffSpectrumCount_quinaryHalf_one {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 : ℤ) =
      if Even n then (quinaryCubicCharSum F + (5 : ℤ) ^ n + 5) / 4
      else (quinaryCubicCharSum F + (5 : ℤ) ^ n + 13) / 4 := by
  rcases quinaryHalf_spectrum_linear_system (F := F) hn hq with ⟨_, _, h2⟩
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h2 ⊢ <;> omega
/-- Exact multiplicity ${}_{-1}\omega_2$ of $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$
($2 \le n$) in **Theorem 9** (`p=5spectrum`). -/
theorem cDiffSpectrumCount_quinaryHalf_two {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    (cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 2 : ℤ) =
      if Even n then (-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 5) / 8
      else (-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 13) / 8 := by
  rcases quinaryHalf_spectrum_linear_system (F := F) hn hq with ⟨_, _, h2⟩
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at h2 ⊢ <;> omega
omit [DecidableEq F] in
/-- For $2 \le n$ and $3 \le i$, ${}_{-1}\omega_i = 0$ for $F(x) = x^{(5^n - 3)/2}$. -/
theorem cDiffSpectrumCount_quinaryHalf_of_three_le {n i : ℕ} (hn : 2 ≤ n)
    (hq : Fintype.card F = 5 ^ n) (hi : 3 ≤ i) :
    cDiffSpectrumCount (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) i = 0 := by
  refine cDiffSpectrumCount_eq_zero_of_lt_cDiffUniformity _ (-1) ?_ one_ne_zero
  rw [cDiffUniformity_quinaryHalf hn ((Nat.card_eq_fintype_card (α := F)).trans hq)]; omega
/-- **Theorem 9** (`p=5spectrum`): for $2 \le n$ and $|F| = 5^n$ with $\mathrm{char}(F) = 5$,
$F(x) = x^{(5^n - 3)/2}$ is $\mathrm{AP}c\mathrm{N}$ with $c = -1$ and has $(-1)$-differential
spectrum multiset $\mathbb{S} = \{ {}_{-1}\omega_0, {}_{-1}\omega_1, {}_{-1}\omega_2 \}$ with
explicit multiplicities given in terms of $\Gamma_{5,n}$ for even and odd $n$. -/
theorem cDiffSpectrum_quinaryHalf {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 5 ^ n) :
    cDiffSpectrum (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) =
      if Even n then
        {((-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 5) / 8).toNat,
         ((quinaryCubicCharSum F + (5 : ℤ) ^ n + 5) / 4).toNat,
         ((-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 5) / 8).toNat}
      else
        {((-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 13) / 8).toNat,
         ((quinaryCubicCharSum F + (5 : ℤ) ^ n + 13) / 4).toNat,
         ((-quinaryCubicCharSum F + 3 * (5 : ℤ) ^ n - 13) / 8).toNat} := by
  have h5n_z : (25 : ℤ) ≤ (5 : ℤ) ^ n := by
    exact_mod_cast (show (25 : ℕ) ≤ 5 ^ n from Nat.pow_le_pow_right (by decide : 1 ≤ 5) hn)
  rcases abs_le.mp (abs_quinaryCubicCharSum_le (F := F) (show 1 ≤ n by omega) hq) with ⟨_, _⟩
  have hc0 := cDiffSpectrumCount_quinaryHalf_zero (F := F) hn hq
  have hc1 := cDiffSpectrumCount_quinaryHalf_one (F := F) hn hq
  have hc2 := cDiffSpectrumCount_quinaryHalf_two (F := F) hn hq
  have hu := cDiffUniformity_quinaryHalf hn ((Nat.card_eq_fintype_card (α := F)).trans hq)
  rw [cDiffSpectrum_eq_of_counts (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) ({0, 1, 2} : Finset ℕ)
      (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rw [hu]; omega)
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        by_cases he : Even n <;> simp only [he, ↓reduceIte] at hc0 hc1 hc2 <;>
          rcases hi with rfl | rfl | rfl <;> omega)
      (fun i hi ↦ cDiffSpectrumCount_quinaryHalf_of_three_le hn hq (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; omega)),
    (by decide : ({0, 1, 2} : Finset ℕ).val = 0 ::ₘ 1 ::ₘ {2}),
    Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton]
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at hc0 hc1 hc2 ⊢ <;>
    exact congrArg₂ (· ::ₘ ·) (Int.ofNat_inj.mp (by omega))
      (congrArg₂ (· ::ₘ ·) (Int.ofNat_inj.mp (by omega)) (congrArg _ (Int.ofNat_inj.mp (by omega))))
end Theorem9
end Papers.arxiv_2201_06172
end
