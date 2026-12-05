module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2205_08511.Defs
public import Papers.arxiv_2205_08511.DensityAndConjectures
public import Papers.arxiv_2205_08511.DingSetup

import PaperLib.NumberTheory.Sieve.BrunPureSieve
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Coprimality and Sieve Upper Bounds for $S_1(x)$ in Ding's Sumset

Formalizes Parts 1–2 (`main.tex` lines 150–156) of the upper-bound analysis for Ding's
counterexample to Chen's Romanov-type conjectures (`Papers.arxiv_2205_08511`):

1. **Coprimality**: for $b \in \mathscr{B}_t$, $\gcd(2^a + b, d_t) = 1$, yielding
   $S_1(x) \le |\{1 \le c \le \lfloor x \rfloor_+ \mid \gcd(c, d_{j(x)}) = 1\}|$.
2. **Bound on $S_1(x)$**: for $x \ge 65536$ ($j(x) \ge 2$), the order of $2 \bmod d_j$ is at most
   $\varphi(p_j\#) / 2$, giving $S_1(x) \le |\{1 \le c \le \lfloor x \rfloor_+ \mid \gcd(c, p_j\#)
   = 1\}| \le x \prod_{p \le p_j} (1 - 1 / p) + 2^j$ (sharp at $x = 16$), together with the
   odd-primorial sieve bound and Euler-product positivity helper.

## Main declarations

* Coprimality on blocks:
  `Papers.arxiv_2205_08511.not_oddPrime_dvd_two_pow_add_of_mem_dingBlock`,
  `Papers.arxiv_2205_08511.coprime_two_pow_add_oddPrimorial_of_mem_dingBlock`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_dingBlock_le_card_coprime_oddPrimorial`,
  `Papers.arxiv_2205_08511.dingS1_le_card_coprime_oddPrimorial`.
* Estimate for $S_1(x)$ and Euler-product sieve helpers:
  `Papers.arxiv_2205_08511.dingS1_le_card_coprime_primorial`,
  `Papers.arxiv_2205_08511.not_dingS1_le_card_coprime_primorial_sixteen`,
  `Papers.arxiv_2205_08511.card_coprime_primorial_eq_sum_moebius`,
  `Papers.arxiv_2205_08511.sum_moebius_primorial_le_eulerProd_add_two_pow`,
  `Papers.arxiv_2205_08511.dingS1_le_eulerProd_add_two_pow`,
  `Papers.arxiv_2205_08511.card_coprime_oddPrimorial_le_two_mul_eulerProd_add_two_pow`,
  `Papers.arxiv_2205_08511.prod_primesLE_one_sub_one_div_pos`.

## Source correspondence

Corresponds to `main.tex`:
* Line 150 ($p_i \nmid 2^a + b$): `not_oddPrime_dvd_two_pow_add_of_mem_dingBlock`,
  `coprime_two_pow_add_oddPrimorial_of_mem_dingBlock`,
  `posCount_romanovSumset_dingBlock_le_card_coprime_oddPrimorial`,
  `dingS1_le_card_coprime_oddPrimorial`.
*  (lines 151–156): `dingS1_le_card_coprime_primorial`,
  `not_dingS1_le_card_coprime_primorial_sixteen`, `card_coprime_primorial_eq_sum_moebius`,
  `sum_moebius_primorial_le_eulerProd_add_two_pow`, `dingS1_le_eulerProd_add_two_pow`,
  `card_coprime_oddPrimorial_le_two_mul_eulerProd_add_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

/-! ### Part 1: Odd-prime coprimality on Ding's blocks -/

section Coprimality

/-- If $b \in \mathscr{B}_t$, then no odd prime $p_i$ with $1 \le i \le t$ divides $2^a + b$. -/
theorem not_oddPrime_dvd_two_pow_add_of_mem_dingBlock {t a b i : ℕ} (hb : b ∈ dingBlock t)
    (hi1 : 1 ≤ i) (hit : i ≤ t) : ¬ oddPrime i ∣ 2 ^ a + b := by
  have hdvd_b : oddPrime i ∣ b :=
    dvd_trans ((oddPrime_dvd_oddPrimorial_iff hi1).mpr hit) (mem_dingBlock_iff.mp hb).2.1
  intro hdvd_sum
  have hdvd_two : oddPrime i ∣ 2 :=
    (oddPrime_prime i).dvd_of_dvd_pow ((Nat.dvd_add_left hdvd_b).mp hdvd_sum)
  have hle_two : oddPrime i ≤ 2 := Nat.le_of_dvd (by decide) hdvd_two
  have hgt_two : 2 < oddPrime i := two_lt_oddPrime i
  omega

/-- Every integer of the form $2^a + b$ with $b \in \mathscr{B}_t$ is coprime to the odd primorial
$d_t$. -/
theorem coprime_two_pow_add_oddPrimorial_of_mem_dingBlock {t a b : ℕ} (hb : b ∈ dingBlock t) :
    Nat.Coprime (2 ^ a + b) (oddPrimorial t) := by
  rw [oddPrimorial_def, Nat.coprime_prod_right_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact ((oddPrime_prime i).coprime_iff_not_dvd.mpr
    (not_oddPrime_dvd_two_pow_add_of_mem_dingBlock hb hi.1 hi.2)).symm

/-- For every block index $t$ and cutoff $x \in \mathbb{R}$, the counting function of
$2^{\mathscr{A}} + \mathscr{B}_t$ up to $x$ is at most the number of integers in
$\{1, \dots, \lfloor x \rfloor_+\}$ coprime to $d_t$. -/
theorem posCount_romanovSumset_dingBlock_le_card_coprime_oddPrimorial (t : ℕ) (x : ℝ) :
    posCount (romanovSumset dingSetA (dingBlock t)) x ≤
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun c : ℕ ↦ Nat.Coprime c (oddPrimorial t))).card := by
  classical
  rw [posCount_eq_card_filter]
  refine Finset.card_le_card fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc ⊢
  obtain ⟨hcIcc, a, -, b, hb, rfl⟩ := hc.1, mem_romanovSumset_iff.mp hc.2
  exact ⟨hcIcc, coprime_two_pow_add_oddPrimorial_of_mem_dingBlock hb⟩

/-- For every $x \in \mathbb{R}$, $S_1(x)$ never exceeds the number of integers in
$\{1, \dots, \lfloor x \rfloor_+\}$ coprime to the odd primorial $d_{j(x)}$. -/
theorem dingS1_le_card_coprime_oddPrimorial (x : ℝ) :
    dingS1 x ≤
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun c : ℕ ↦ Nat.Coprime c (oddPrimorial (dingIndex x)))).card := by
  rw [dingS1_def]
  exact posCount_romanovSumset_dingBlock_le_card_coprime_oddPrimorial (dingIndex x) x

end Coprimality

/-! ### Part 2: Sieve bound and Legendre–Möbius decomposition for $S_1(x)$ -/

section BoundS1

private noncomputable def oddOrderPeriod (t : ℕ) : ℕ :=
  (Finset.Icc 1 t).lcm (fun i ↦ oddPrime i - 1)

private lemma oddOrderPeriod_zero : oddOrderPeriod 0 = 1 := by simp [oddOrderPeriod]

private lemma oddOrderPeriod_succ (t : ℕ) :
    oddOrderPeriod (t + 1) = Nat.lcm (oddOrderPeriod t) (oddPrime (t + 1) - 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [oddOrderPeriod, oddOrderPeriod, hIcc, Finset.lcm_insert]; exact Nat.lcm_comm _ _

private lemma oddOrderPeriod_pos (t : ℕ) : 0 < oddOrderPeriod t := by
  induction t with
  | zero => simp [oddOrderPeriod_zero]
  | succ t ih =>
    rw [oddOrderPeriod_succ]; have := two_lt_oddPrime (t + 1); exact Nat.lcm_pos ih (by omega)

private lemma two_dvd_oddOrderPeriod {t : ℕ} (ht : 1 ≤ t) : 2 ∣ oddOrderPeriod t := by
  have hdvd : oddPrime 1 - 1 ∣ oddOrderPeriod t := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)
  simpa using hdvd

private lemma totient_oddPrimorial_succ (t : ℕ) :
    (oddPrimorial (t + 1)).totient = (oddPrimorial t).totient * (oddPrime (t + 1) - 1) := by
  have hndvd : ¬ oddPrime (t + 1) ∣ oddPrimorial t := by
    rw [oddPrime_dvd_oddPrimorial_iff (by omega)]; omega
  have hcop := ((oddPrime_prime (t + 1)).coprime_iff_not_dvd.mpr hndvd).symm
  rw [oddPrimorial_succ, Nat.totient_mul hcop, Nat.totient_prime (oddPrime_prime (t + 1))]

private lemma oddOrderPeriod_le_totient (t : ℕ) :
    oddOrderPeriod t ≤ (oddPrimorial t).totient := by
  induction t with
  | zero => simp [oddOrderPeriod_zero]
  | succ t ih =>
    rw [oddOrderPeriod_succ, totient_oddPrimorial_succ]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma two_mul_oddOrderPeriod_le_totient {t : ℕ} (ht : 2 ≤ t) :
    2 * oddOrderPeriod t ≤ (oddPrimorial t).totient := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨a, ha⟩ := two_dvd_oddOrderPeriod (by omega : 1 ≤ k)
  let B : ℕ := oddPrime (k + 1) - 1
  have hB_pos : 0 < B := by have := two_lt_oddPrime (k + 1); omega
  obtain ⟨b, hb⟩ : 2 ∣ B := by obtain ⟨m, hm⟩ := oddPrime_odd (k + 1); exact ⟨m, by omega⟩
  have ha_pos : 0 < a := by have := oddOrderPeriod_pos k; omega
  have hlcm_le : Nat.lcm (oddOrderPeriod k) B ≤ a * B :=
    Nat.le_of_dvd (Nat.mul_pos ha_pos hB_pos)
      (Nat.lcm_dvd ⟨b, by rw [ha, hb]; ring⟩ (dvd_mul_left B a))
  rw [oddOrderPeriod_succ, totient_oddPrimorial_succ]
  calc 2 * Nat.lcm (oddOrderPeriod k) B ≤ 2 * (a * B) := Nat.mul_le_mul_left 2 hlcm_le
    _ = oddOrderPeriod k * B := by rw [ha]; ring
    _ ≤ (oddPrimorial k).totient * B := Nat.mul_le_mul_right B (oddOrderPeriod_le_totient k)

private lemma two_pow_oddOrderPeriod_modEq_one (t : ℕ) :
    2 ^ oddOrderPeriod t ≡ 1 [MOD oddPrimorial t] := by
  suffices ∀ s ≤ t, 2 ^ oddOrderPeriod t ≡ 1 [MOD oddPrimorial s] from this t le_rfl
  intro s; induction s with
  | zero => intro _; rw [oddPrimorial_zero]; exact Nat.modEq_one
  | succ s ih =>
    intro hst
    have hndvd : ¬ oddPrime (s + 1) ∣ oddPrimorial s := by
      rw [oddPrime_dvd_oddPrimorial_iff (by omega)]; omega
    have hcop_prod := ((oddPrime_prime (s + 1)).coprime_iff_not_dvd.mpr hndvd).symm
    have hcop2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Odd.not_two_dvd_nat (oddPrime_odd (s + 1)))
    have hflt := Nat.ModEq.pow_card_sub_one_eq_one (oddPrime_prime (s + 1)) hcop2
    obtain ⟨q, hq⟩ : oddPrime (s + 1) - 1 ∣ oddOrderPeriod t :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hst⟩)
    have hp : 2 ^ oddOrderPeriod t ≡ 1 [MOD oddPrime (s + 1)] := by
      rw [hq, pow_mul]; simpa only [one_pow] using hflt.pow q
    rw [oddPrimorial_succ, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_prod]
    exact ⟨ih (by omega), hp⟩

private lemma two_pow_mod_mem_image_oddOrderPeriod (t a : ℕ) :
    (2 ^ a) % oddPrimorial t ∈
      (Finset.range (oddOrderPeriod t)).image (fun r ↦ (2 ^ r) % oddPrimorial t) := by
  let M := oddOrderPeriod t
  refine Finset.mem_image.mpr ⟨a % M, Finset.mem_range.mpr (Nat.mod_lt a (oddOrderPeriod_pos t)),
    ?_⟩
  have hmod : 2 ^ a ≡ 2 ^ (a % M) [MOD oddPrimorial t] := by
    conv_lhs => rw [(Nat.div_add_mod a M).symm]
    rw [pow_add, pow_mul]
    have h1 : (2 ^ M) ^ (a / M) ≡ 1 [MOD oddPrimorial t] := by
      simpa only [one_pow] using (two_pow_oddOrderPeriod_modEq_one t).pow (a / M)
    simpa only [one_mul] using h1.mul_right (2 ^ (a % M))
  exact hmod.symm

private lemma oddPrime_le_two_pow_add_one : ∀ i : ℕ, 1 ≤ i → oddPrime i ≤ 2 ^ (i + 1)
  | 0, hi => by omega
  | 1, _ => by simp
  | i + 2, _ => by
    have ih := oddPrime_le_two_pow_add_one (i + 1) (by omega)
    obtain ⟨q, hq_prime, hgt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (oddPrime (i + 1)) (oddPrime_prime (i + 1)).ne_zero
    obtain ⟨m, -, rfl⟩ := Nat.exists_lt_card_nth_eq hq_prime
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
      subst hm0; rw [Nat.nth_prime_zero_eq_two] at hgt; have := two_lt_oddPrime (i + 1); omega
    rw [← oddPrime_eq_nth_prime hm1] at hgt hle
    have him : i + 2 ≤ m := (oddPrime_lt_oddPrime_iff (by omega) hm1).mp hgt
    calc oddPrime (i + 2) ≤ oddPrime m := (oddPrime_le_oddPrime_iff (by omega) hm1).mpr him
      _ ≤ 2 * oddPrime (i + 1) := hle
      _ ≤ 2 * 2 ^ (i + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (i + 3) := by ring

private lemma two_mul_oddPrimorial_le_dingTower {j : ℕ} (hj : 2 ≤ j) :
    2 * oddPrimorial j ≤ dingTower j := by
  have hj1 : 1 ≤ j := by omega
  rw [two_mul_oddPrimorial_eq_primorial hj1, dingTower_def]
  calc primorial (oddPrime j) ≤ 4 ^ oddPrime j := primorial_le_four_pow (oddPrime j)
    _ ≤ 4 ^ (2 ^ (j + 1)) := Nat.pow_le_pow_right (by decide) (oddPrime_le_two_pow_add_one j hj1)
    _ = 2 ^ (2 ^ (j + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * 2 ^ (j + 1) = 2 ^ (j + 2) by ring]
    _ ≤ 2 ^ (2 ^ (j ^ 2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by nlinarith))

private lemma card_Ioc_filter_mod_mem_le (L N d : ℕ) (R : Finset ℕ) :
    ((Finset.Ioc L N).filter (fun c ↦ c % d ∈ R)).card ≤ ((N - L) / d + 1) * R.card := by
  let f : ℕ → ℕ × ℕ := fun c ↦ ((c - (L + 1)) / d, c % d)
  have hmaps : ∀ c ∈ (Finset.Ioc L N).filter (fun c ↦ c % d ∈ R),
      f c ∈ Finset.range ((N - L) / d + 1) ×ˢ R := fun c hc ↦ by
    rw [Finset.mem_filter, Finset.mem_Ioc] at hc
    rw [Finset.mem_product, Finset.mem_range]; dsimp only [f]
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), hc.2⟩
  have hinj : Set.InjOn f ((Finset.Ioc L N).filter (fun c ↦ c % d ∈ R)) := by
    intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hc₁ hc₂
    have hmod : c₁ ≡ c₂ [MOD d] := congr_arg Prod.snd heq
    have hmod_sub : c₁ - (L + 1) ≡ c₂ - (L + 1) [MOD d] := by
      rw [← show (c₁ - (L + 1)) + (L + 1) = c₁ by omega,
        ← show (c₂ - (L + 1)) + (L + 1) = c₂ by omega] at hmod
      exact Nat.ModEq.add_right_cancel' (L + 1) hmod
    have := Nat.ext_div_modEq (congr_arg Prod.fst heq) hmod_sub; omega
  calc ((Finset.Ioc L N).filter (fun c ↦ c % d ∈ R)).card
      ≤ (Finset.range ((N - L) / d + 1) ×ˢ R).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = ((N - L) / d + 1) * R.card := by rw [Finset.card_product, Finset.card_range]

private lemma mul_totient_le_card_Icc_coprime (N : ℕ) {m : ℕ} (hm : 1 < m) :
    (N / m) * m.totient ≤ ((Finset.Icc 1 N).filter (fun c ↦ Nat.Coprime c m)).card := by
  let S := (Finset.range m).filter (fun r ↦ Nat.Coprime r m)
  have hS_card : S.card = m.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext r; dsimp only [S]
    simp only [Finset.mem_filter, Nat.coprime_comm]
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * m + p.2
  have hmaps : ∀ p ∈ Finset.range (N / m) ×ˢ S,
      g p ∈ (Finset.Icc 1 N).filter (fun c ↦ Nat.Coprime c m) := by
    rintro ⟨q, r⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hq, hr_lt, hcop⟩
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by
      rw [hr0, Nat.coprime_zero_left] at hcop; omega
    have hupper : q * m + r ≤ N :=
      ((by nlinarith : q * m + r < (q + 1) * m).trans_le
        ((Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq)).trans (Nat.div_mul_le_self N m))).le
    dsimp only [g]; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.le_add_left_of_le hr_pos, hupper⟩, (Nat.coprime_mul_right_add_left r m q).mpr hcop⟩
  rw [← hS_card, ← Finset.card_range (N / m), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn g hmaps fun ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq ↦ ?_
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
    Finset.mem_range] at hp₁ hp₂
  dsimp only [g] at heq; have hm_pos : 0 < m := by omega
  have hq_eq : q₁ = q₂ := by
    have h1 : (q₁ * m + r₁) / m = q₁ := by
      rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hp₁.2.1, add_zero]
    have h2 : (q₂ * m + r₂) / m = q₂ := by
      rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hp₂.2.1, add_zero]
    rw [← h1, ← h2, heq]
  subst hq_eq; exact Prod.ext rfl (Nat.add_left_cancel heq)

/-- For every $x \ge 65536$ (so $j(x) \ge 2$), $S_1(x)$ does not exceed the number of integers in
$\{1, \dots, \lfloor x \rfloor_+\}$ coprime to the full primorial $\prod_{p \le p_{j(x)}} p$. -/
theorem dingS1_le_card_coprime_primorial {x : ℝ} (hx : 65536 ≤ x) :
    dingS1 x ≤ ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun c : ℕ ↦ Nat.Coprime c (primorial (oddPrime (dingIndex x))))).card := by
  classical
  let j := dingIndex x
  have hj2 : 2 ≤ j := two_le_dingIndex_iff.mpr hx
  have hj1 : 1 ≤ j := by omega
  have hx0 : 0 ≤ x := by linarith
  let N := ⌊x⌋₊; let L := dingTower j; let d := oddPrimorial j
  have hLN : L ≤ N := (Nat.le_floor_iff hx0).mpr (dingTower_dingIndex_le (by linarith))
  have h2d_le_L : 2 * d ≤ L := two_mul_oddPrimorial_le_dingTower hj2
  let R := (Finset.range (oddOrderPeriod j)).image (fun r ↦ (2 ^ r) % d)
  have hR_card : R.card ≤ oddOrderPeriod j :=
    Finset.card_image_le.trans (by rw [Finset.card_range])
  have hsub : (Finset.Icc 1 N).filter (· ∈ romanovSumset dingSetA (dingBlock j)) ⊆
      (Finset.Ioc L N).filter (fun c ↦ c % d ∈ R) := by
    intro c hc; rw [Finset.mem_filter, Finset.mem_Icc] at hc
    rcases mem_romanovSumset_iff.mp hc.2 with ⟨a, haA, b, hb, rfl⟩
    rw [mem_dingSetA_iff] at haA
    rcases mem_dingBlock_iff.mp hb with ⟨-, ⟨k, rfl⟩, hLb, -⟩
    have h2a_ge : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) haA
    rw [Finset.mem_filter, Finset.mem_Ioc, Nat.add_mul_mod_self_left]
    exact ⟨⟨by omega, hc.1.2⟩, two_pow_mod_mem_image_oddOrderPeriod j a⟩
  have hS1_le : dingS1 x ≤ ((N - L) / d + 1) * oddOrderPeriod j := by
    rw [dingS1_def, posCount_eq_card_filter]
    exact ((Finset.card_le_card hsub).trans (card_Ioc_filter_mod_mem_le L N d R)).trans
      (Nat.mul_le_mul_left _ hR_card)
  have hdiv_bound : (N - L) / d + 1 ≤ 2 * (N / (2 * d)) := by
    let q := N / (2 * d)
    have hd_pos : 0 < d := oddPrimorial_pos j
    have hmod_lt : N % (2 * d) < 2 * d := Nat.mod_lt N (by omega)
    have hN_eq : (2 * d) * q + N % (2 * d) = N := Nat.div_add_mod N (2 * d)
    have hsub_lt : N - L < d * (2 * q) := by
      rw [Nat.sub_lt_iff_lt_add hLN]
      have hq_pos : 1 ≤ q := by
        by_contra! hq0; rw [Nat.lt_one_iff.mp hq0, mul_zero, zero_add] at hN_eq; omega
      nlinarith
    have hlt_q : (N - L) / d < 2 * q := Nat.div_lt_of_lt_mul hsub_lt
    omega
  have htot_eq : (2 * d).totient = d.totient := Nat.totient_two_mul_of_odd (oddPrimorial_odd j)
  have h2d_gt_one : 1 < 2 * d := by have hd_pos := oddPrimorial_pos j; omega
  rw [← two_mul_oddPrimorial_eq_primorial hj1]
  calc dingS1 x ≤ ((N - L) / d + 1) * oddOrderPeriod j := hS1_le
    _ ≤ (2 * (N / (2 * d))) * oddOrderPeriod j := Nat.mul_le_mul_right _ hdiv_bound
    _ = (N / (2 * d)) * (2 * oddOrderPeriod j) := by ring
    _ ≤ (N / (2 * d)) * d.totient := Nat.mul_le_mul_left _ (two_mul_oddOrderPeriod_le_totient hj2)
    _ = (N / (2 * d)) * (2 * d).totient := by rw [htot_eq]
    _ ≤ ((Finset.Icc 1 N).filter (fun c ↦ Nat.Coprime c (2 * d))).card :=
        mul_totient_le_card_Icc_coprime N h2d_gt_one

/-- Sharpness of the large-$x$ regime $j(x) \ge 2$ ($x \ge 65536$) in
`dingS1_le_card_coprime_primorial`: at $x = 16$ (where $j(16) = 1$), $S_1(16) \ge 6$ exceeds
$|\{1 \le c \le 16 \mid \gcd(c, 6) = 1\}| = 5$. -/
theorem not_dingS1_le_card_coprime_primorial_sixteen :
    ¬ dingS1 16 ≤ ((Finset.Icc 1 ⌊(16 : ℝ)⌋₊).filter
      (fun c : ℕ ↦ Nat.Coprime c (primorial (oddPrime (dingIndex 16))))).card := by
  have hj : dingIndex 16 = 1 := (dingIndex_eq_iff le_rfl).mpr ⟨by norm_num, by norm_num⟩
  have hfl : ⌊(16 : ℝ)⌋₊ = 16 := by norm_num
  have hprim : primorial (oddPrime 1) = 6 := by
    rw [← two_mul_oddPrimorial_eq_primorial le_rfl, oddPrimorial_one]
  have hcop : ((Finset.Icc 1 16).filter (fun c : ℕ ↦ Nat.Coprime c 6)).card = 5 := by decide
  let W : Finset ℕ := {8, 10, 11, 13, 14, 16}
  have hW_card : W.card = 6 := by decide
  have hW_sub : ∀ c ∈ W, c ∈ romanovSumset dingSetA (dingBlock 1) ∩ Set.Icc 1 16 := by
    have hmemB : ∀ b ∈ ({6, 9, 12} : Finset ℕ), b ∈ dingBlock 1 := fun b hb ↦ by
      rw [mem_dingBlock_iff, dingTower_one, dingTower_two, oddPrimorial_one]
      fin_cases hb <;> decide
    intro c hc; rw [Set.mem_inter_iff, mem_romanovSumset_iff, Set.mem_Icc]; fin_cases hc
    · exact ⟨⟨1, by simp, 6, hmemB 6 (by decide), by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by simp, 6, hmemB 6 (by decide), by decide⟩, by decide, by decide⟩
    · exact ⟨⟨1, by simp, 9, hmemB 9 (by decide), by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by simp, 9, hmemB 9 (by decide), by decide⟩, by decide, by decide⟩
    · exact ⟨⟨1, by simp, 12, hmemB 12 (by decide), by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by simp, 12, hmemB 12 (by decide), by decide⟩, by decide, by decide⟩
  have hS1_ge : 6 ≤ dingS1 16 := by
    classical
    rw [dingS1_def, hj, posCount_eq_card_filter, hfl, ← hW_card]
    exact Finset.card_le_card fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hW_sub c hc).2, (hW_sub c hc).1⟩
  rw [hj, hfl, hprim, hcop]; omega

private lemma card_Icc_filter_dvd_eq_div (N : ℕ) {l : ℕ} (hl : 0 < l) :
    ((Finset.Icc 1 N).filter (l ∣ ·)).card = N / l := by
  have hcard : (Finset.Icc 1 (N / l)).card = N / l := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  refine Finset.card_bij (fun c _ ↦ c / l) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc] at hc; obtain ⟨k, rfl⟩ := hc.2
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hc
    rw [Finset.mem_Icc, Nat.mul_div_cancel_left k hl]
    exact ⟨hk_pos, (Nat.le_div_iff_mul_le hl).mpr (by simpa only [mul_comm] using hc.1.2)⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_filter] at hc₁ hc₂
    rw [← Nat.mul_div_cancel' hc₁.2, ← Nat.mul_div_cancel' hc₂.2, heq]
  · intro k hk; rw [Finset.mem_Icc] at hk
    refine ⟨l * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right l k⟩,
      Nat.mul_div_cancel_left k hl⟩
    · exact le_trans hk.1 (Nat.le_mul_of_pos_left k hl)
    · exact (mul_comm l k) ▸ (Nat.le_div_iff_mul_le hl).mp hk.2

private lemma card_coprime_eq_sum_moebius {P : ℕ} (hP : P ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun c : ℕ ↦ Nat.Coprime c P)).card : ℤ) =
      ∑ l ∈ P.divisors, ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ) := by
  let N := ⌊x⌋₊
  have hmoeb : ∀ n : ℕ, (∑ l ∈ n.divisors, ArithmeticFunction.moebius l) =
      if n = 1 then (1 : ℤ) else 0 := fun n ↦ by
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using
      congr_arg (fun f : ArithmeticFunction ℤ ↦ f n) ArithmeticFunction.moebius_mul_coe_zeta
  have hg : ∀ c : ℕ, (Nat.gcd c P).divisors = P.divisors.filter (· ∣ c) := fun c ↦ by
    ext l; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hlc, hlP⟩, _⟩ ↦ ⟨⟨hlP, hP⟩, hlc⟩,
      fun ⟨⟨hlP, _⟩, hlc⟩ ↦ ⟨⟨hlc, hlP⟩, Nat.gcd_ne_zero_right hP⟩⟩
  calc (((Finset.Icc 1 N).filter (fun c : ℕ ↦ Nat.Coprime c P)).card : ℤ)
      = ∑ c ∈ Finset.Icc 1 N, (if Nat.gcd c P = 1 then (1 : ℤ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases h : Nat.Coprime c P
        · rw [ite_eq_left h, ite_eq_left h.gcd_eq_one, Nat.cast_one]
        · rw [ite_eq_right h, ite_eq_right (mt Nat.coprime_iff_gcd_eq_one.mpr h), Nat.cast_zero]
    _ = ∑ c ∈ Finset.Icc 1 N, ∑ l ∈ P.divisors,
          if l ∣ c then ArithmeticFunction.moebius l else 0 :=
        Finset.sum_congr rfl fun c _ ↦ by rw [← hmoeb (Nat.gcd c P), hg c, Finset.sum_filter]
    _ = ∑ l ∈ P.divisors,
          ArithmeticFunction.moebius l * (((Finset.Icc 1 N).filter (l ∣ ·)).card : ℤ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    _ = ∑ l ∈ P.divisors, ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_pos : 0 < l := Nat.pos_of_mem_divisors hl
        have hl_real : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
        have hfl_div : ⌊x / (l : ℝ)⌋₊ = N / l := by
          rw [Nat.floor_eq_iff (div_nonneg hx hl_real.le)]
          refine ⟨(le_div_iff₀ hl_real).mpr ?_, (div_lt_iff₀ hl_real).mpr ?_⟩
          · exact (by exact_mod_cast Nat.div_mul_le_self N l :
              ((N / l : ℕ) : ℝ) * (l : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx)
          · have hlt2 : N + 1 ≤ (N / l + 1) * l := by
              rw [mul_comm]; exact Nat.succ_le_of_lt (Nat.lt_mul_div_succ N hl_pos)
            exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hlt2)
        rw [card_Icc_filter_dvd_eq_div N hl_pos, hfl_div]

/-- Legendre–Möbius identity for the primorial $\prod_{p \le p_j} p$: for every $x \ge 0$ and
$j \in \mathbb{N}$, the count of integers in $\{1, \dots, \lfloor x \rfloor_+\}$ coprime to
$\prod_{p \le p_j} p$ equals $\sum_{\ell \mid \prod_{p \le p_j} p} \mu(\ell) \lfloor x / \ell
\rfloor$. -/
theorem card_coprime_primorial_eq_sum_moebius {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun c : ℕ ↦ Nat.Coprime c (primorial (oddPrime j)))).card : ℤ) =
      ∑ l ∈ (primorial (oddPrime j)).divisors,
        ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ) :=
  card_coprime_eq_sum_moebius (primorial_ne_zero (oddPrime j)) hx

private lemma sum_powerset_odd_card_eq_two_pow_sub_one {S : Finset ℕ} (hS : S.Nonempty) :
    (∑ A ∈ S.powerset, if Odd A.card then (1 : ℝ) else 0) = (2 : ℝ) ^ (S.card - 1) := by
  have hterm : ∀ A : Finset ℕ,
      (if Odd A.card then (1 : ℝ) else 0) = (1 - (-1 : ℝ) ^ A.card) / 2 := fun A ↦ by
    rcases Nat.even_or_odd A.card with hev | hodd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), Even.neg_one_pow hev]; norm_num
    · rw [ite_eq_left hodd, Odd.neg_one_pow hodd]; norm_num
  have hsum_alt : ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card = 0 := by
    exact_mod_cast (by simpa [hS.ne_empty] using Finset.sum_powerset_neg_one_pow_card (x := S) :
      ∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card = 0)
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel (Finset.one_le_card.mpr hS)).symm
  calc (∑ A ∈ S.powerset, if Odd A.card then (1 : ℝ) else 0)
      = ∑ A ∈ S.powerset, (1 - (-1 : ℝ) ^ A.card) / 2 := Finset.sum_congr rfl fun A _ ↦ hterm A
    _ = ((∑ _A ∈ S.powerset, (1 : ℝ)) - ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card) / 2 := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    _ = ((2 : ℝ) ^ S.card - 0) / 2 := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat, hsum_alt]
    _ = (2 : ℝ) ^ (S.card - 1) := by (conv_lhs => rw [hcard, pow_succ]); ring

private lemma sum_moebius_prod_primes_le_eulerProd_add_two_pow {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) {x : ℝ} (hx : 0 ≤ x) :
    ((∑ l ∈ (∏ p ∈ S, p).divisors,
        ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ)) : ℝ) ≤
      x * (∏ p ∈ S, (1 - 1 / (p : ℝ))) + (2 : ℝ) ^ (S.card - 1) := by
  let P := ∏ p ∈ S, p
  have hP_pos : 1 ≤ P := Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos
  have hcast : ((∑ l ∈ P.divisors, ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ)) : ℝ) =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (⌊x / ((∏ p ∈ A, p : ℕ) : ℝ)⌋₊ : ℝ) := by
    have h := Nat.sum_divisors_moebiusSieveWeight_mul_primeFactors hP_pos (fun _ ↦ 1)
      (fun l ↦ (⌊x / (l : ℝ)⌋₊ : ℝ))
    rw [Nat.primeFactors_prod hS_prime] at h
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.moebiusSieveWeight_apply,
      mul_one] using h
  rw [hcast]
  have hsplit : ∀ A ∈ S.powerset,
      (-1 : ℝ) ^ A.card * (⌊x / ((∏ p ∈ A, p : ℕ) : ℝ)⌋₊ : ℝ) ≤
        x * ((-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ))) +
          if Odd A.card then (1 : ℝ) else 0 := by
    intro A _; let L : ℝ := ((∏ p ∈ A, p : ℕ) : ℝ)
    have hfl_le : (⌊x / L⌋₊ : ℝ) ≤ x / L := Nat.floor_le (div_nonneg hx (Nat.cast_nonneg _))
    have hlt_fl : x / L - 1 < (⌊x / L⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / L)]
    have hxL : x / L = x * ∏ p ∈ A, (1 / (p : ℝ)) := by
      dsimp only [L]; rw [Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      simp only [one_div]
    rcases Nat.even_or_odd A.card with hev | hodd
    · rw [Even.neg_one_pow hev, ite_eq_right (Nat.not_odd_iff_even.mpr hev), one_mul, one_mul,
        add_zero, ← hxL]; exact hfl_le
    · rw [Odd.neg_one_pow hodd, ite_eq_left hodd,
        show x * (-1 * ∏ p ∈ A, (1 / (p : ℝ))) = -(x / L) by rw [hxL]; ring]
      change -1 * (⌊x / L⌋₊ : ℝ) ≤ -(x / L) + 1; linarith
  calc ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (⌊x / ((∏ p ∈ A, p : ℕ) : ℝ)⌋₊ : ℝ)
      ≤ ∑ A ∈ S.powerset, (x * ((-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ))) +
          if Odd A.card then (1 : ℝ) else 0) := Finset.sum_le_sum hsplit
    _ = x * (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ))) +
          ∑ A ∈ S.powerset, (if Odd A.card then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = x * (∏ p ∈ S, (1 - 1 / (p : ℝ))) + (2 : ℝ) ^ (S.card - 1) := by
        rw [Nat.sum_powerset_neg_one_pow_mul_prod, sum_powerset_odd_card_eq_two_pow_sub_one hS_ne]

private lemma card_primesLE_oddPrime {j : ℕ} (hj : 1 ≤ j) :
    (Nat.primesLE (oddPrime j)).card = j + 1 := by
  have hnot2 : 2 ∉ (Finset.Icc 1 j).image oddPrime := by
    simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ ↦ (two_lt_oddPrime i).ne'
  have hinj := strictMonoOn_oddPrime.injOn.mono fun i (hi : i ∈ (Finset.Icc 1 j : Set ℕ)) ↦
    (Finset.mem_Icc.mp hi).1
  rw [← insert_two_image_oddPrime_Icc hj, Finset.card_insert_of_notMem hnot2,
    Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]

/-- Euler-product and $2^j$ remainder bound: for every $x \ge 0$ and $j \ge 1$, the
Legendre–Möbius sum over divisors of $\prod_{p \le p_j} p$ is bounded above by
$x \prod_{p \le p_j} (1 - 1 / p) + 2^j$. -/
theorem sum_moebius_primorial_le_eulerProd_add_two_pow {x : ℝ} (hx : 0 ≤ x) {j : ℕ}
    (hj : 1 ≤ j) :
    ((∑ l ∈ (primorial (oddPrime j)).divisors,
        ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ)) : ℝ) ≤
      x * (∏ p ∈ Nat.primesLE (oddPrime j), (1 - 1 / (p : ℝ))) + (2 : ℝ) ^ j := by
  let S := Nat.primesLE (oddPrime j)
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primesLE hp
  have hS_ne : S.Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨(two_lt_oddPrime j).le, Nat.prime_two⟩⟩
  have hcard : S.card - 1 = j := by
    have hc := card_primesLE_oddPrime hj; dsimp only [S] at hc ⊢; omega
  rw [primorial_eq_prod_primesLE]
  simpa only [S, hcard] using sum_moebius_prod_primes_le_eulerProd_add_two_pow hS_prime hS_ne hx

/-- For every $x \ge 65536$, $S_1(x) \le x \prod_{p \le p_{j(x)}} (1 - 1 / p) + 2^{j(x)}$. -/
theorem dingS1_le_eulerProd_add_two_pow {x : ℝ} (hx : 65536 ≤ x) :
    (dingS1 x : ℝ) ≤
      x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x)), (1 - 1 / (p : ℝ))) +
        (2 : ℝ) ^ (dingIndex x) := by
  have hx0 : 0 ≤ x := by linarith
  have hj1 : 1 ≤ dingIndex x := one_le_dingIndex (by linarith)
  have h9a : (dingS1 x : ℝ) ≤ (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun c : ℕ ↦ Nat.Coprime c (primorial (oddPrime (dingIndex x))))).card : ℝ) :=
    Nat.cast_le.mpr (dingS1_le_card_coprime_primorial hx)
  have h9b : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun c : ℕ ↦ Nat.Coprime c (primorial (oddPrime (dingIndex x))))).card : ℝ) =
      ((∑ l ∈ (primorial (oddPrime (dingIndex x))).divisors,
        ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ)) : ℝ) := by
    exact_mod_cast card_coprime_primorial_eq_sum_moebius hx0 (dingIndex x)
  exact h9a.trans (h9b.trans_le (sum_moebius_primorial_le_eulerProd_add_two_pow hx0 hj1))

/-- Odd-primorial sieve bound: for every $x \ge 0$ and $t \ge 1$, the number of integers in
$\{1, \dots, \lfloor x \rfloor_+\}$ coprime to $d_t = \prod_{i=1}^t p_i$ is at most
$2 x \prod_{p \le p_t} (1 - 1 / p) + 2^{t - 1}$. -/
theorem card_coprime_oddPrimorial_le_two_mul_eulerProd_add_two_pow {x : ℝ} (hx : 0 ≤ x)
    {t : ℕ} (ht : 1 ≤ t) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun c : ℕ ↦ Nat.Coprime c (oddPrimorial t))).card : ℝ) ≤
      2 * x * (∏ p ∈ Nat.primesLE (oddPrime t), (1 - 1 / (p : ℝ))) + (2 : ℝ) ^ (t - 1) := by
  let S := (Finset.Icc 1 t).image oddPrime
  have hinj := strictMonoOn_oddPrime.injOn.mono fun i (hi : i ∈ (Finset.Icc 1 t : Set ℕ)) ↦
    (Finset.mem_Icc.mp hi).1
  have hprod : ∏ p ∈ S, p = oddPrimorial t := by rw [Finset.prod_image hinj, oddPrimorial_def]
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩; exact oddPrime_prime i
  have hS_ne : S.Nonempty :=
    ⟨oddPrime 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, rfl⟩⟩
  have hS_card : S.card = t := by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hnot2 : 2 ∉ S := by
    simp only [S, Finset.mem_image, not_exists, not_and]; exact fun i _ ↦ (two_lt_oddPrime i).ne'
  have heuler : ∏ p ∈ S, (1 - 1 / (p : ℝ)) =
      2 * ∏ p ∈ Nat.primesLE (oddPrime t), (1 - 1 / (p : ℝ)) := by
    rw [← insert_two_image_oddPrime_Icc ht, Finset.prod_insert hnot2]; norm_num; ring
  have hmoeb : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun c : ℕ ↦ Nat.Coprime c (oddPrimorial t))).card : ℝ) =
      ((∑ l ∈ (oddPrimorial t).divisors,
        ArithmeticFunction.moebius l * (⌊x / (l : ℝ)⌋₊ : ℤ)) : ℝ) := by
    exact_mod_cast card_coprime_eq_sum_moebius (oddPrimorial_ne_zero t) hx
  rw [hmoeb, ← hprod]
  have hbound := sum_moebius_prod_primes_le_eulerProd_add_two_pow hS_prime hS_ne hx
  rw [hS_card, heuler] at hbound; linarith

/-- Positivity of the finite Euler product $\prod_{p \le n} (1 - 1 / p)$ for every $n \in
\mathbb{N}$. -/
theorem prod_primesLE_one_sub_one_div_pos (n : ℕ) :
    0 < ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]

end BoundS1

end Papers.arxiv_2205_08511
