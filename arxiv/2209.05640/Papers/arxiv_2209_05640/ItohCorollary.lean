module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxu Hou, Mario Blaum, "On MDS Condition
   and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
   Codes", arXiv:2209.05640 (v1), https://arxiv.org/abs/2209.05640. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Papers.arxiv_2209_05640.Recoverable
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Itoh's Irreducibility Criterion and Corollary 3

Formalizes the finite-field irreducibility input (citing Itoh, 1991) and Corollary 3
(`\label{coro:g(x)}`, Section III, lines 666–693) of Hanxu Hou and Mario Blaum,
*"On MDS Condition and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and
Generalized Blaum-Roth Codes"* (`arXiv:2209.05640v1`).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2209_05640`.

## Main Results

- `geomSumPoly_zmod_two_eq_cyclotomic`, `irreducible_geomSumPoly_zmod_two_of_orderOf`,
  `orderOf_two_prime_pow_of_not_wieferich`, `irreducible_geomSumPoly_zmod_two_of_not_wieferich`:
  Irreducibility of $\Phi_{p, p^\nu}(x) = \Phi_{p^{\nu+1}}(x)$ over $\mathbb{F}_2$ whenever $2$
  has full multiplicative order $(p - 1) p^\nu$ modulo $p^{\nu+1}$ (in particular, when $2$ is a
  primitive root modulo $p$ and either $\nu = 0$ or $p$ is not a base-$2$ Wieferich prime).
- `coro_gx_part2_counterexample`: Explicit verified counterexample over $\mathbb{F}_2$
  ($p = 5, j = 1, \ell = 3, \nu = 0, \tau = 6, k = 4, r = 2, g(x) = \Phi_{5,1}(x)^2$) satisfying
  every literal hypothesis of Corollary 3(ii) while remaining $(6, 4)$ recoverable.
- `coro_gx_standing_hypotheses_nonvacuous`: Joint satisfiability witness covering both
  recoverability regimes $k + r \le p^{\nu+1}$ and $k + r > p^{\nu+1}$.
- `coro_gx_of_ell_eq_one`, `coro_gx_of_ell_eq_one_of_not_wieferich`: Genuine UFD deduction in
  $\mathbb{F}_2[x]$ when $\ell = 1$ ($\tau = 2^j p^\nu$), showing that irreducibility of
  $\Phi_{p, p^\nu}(x)$ forces $g(x) = \Phi_{p, p^\nu}(x)^t$ ($1 \le t \le 2^j - 1$).
- `coro_gx_repaired_mdsEquation`, `coro_gx_repaired`: Sharp repaired Corollary 3 for general $\ell$
  under $g(x) \mid \Phi_{p, p^\nu}(x)^{2^j - 1}$.
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators

variable {F : Type*}

/-! ## Itoh (1991) Irreducibility of $\Phi_{p, p^\nu}(x)$ over $\mathbb{F}_2$ -/

/-- Over $\mathbb{F}_2$, $\Phi_{p, p^\nu}(x)$ coincides with the $p^{\nu+1}$-th cyclotomic
polynomial $\Phi_{p^{\nu+1}}(x)$ (for prime $p$). -/
theorem geomSumPoly_zmod_two_eq_cyclotomic {p ν : ℕ} (hp : p.Prime) :
    geomSumPoly (ZMod 2) p (p ^ ν) = cyclotomic (p ^ (ν + 1)) (ZMod 2) := by
  rw [geomSumPoly_eq_sum_pow, cyclotomic_prime_pow_eq_geom_sum hp]

/-- If $2$ has multiplicative order $(p - 1) p^\nu$ modulo $p^{\nu+1}$, then
$\Phi_{p, p^\nu}(x) \in \mathbb{F}_2[x]$ is irreducible. -/
theorem irreducible_geomSumPoly_zmod_two_of_orderOf {p ν : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hcop : Nat.Coprime 2 (p ^ (ν + 1)))
    (hord : orderOf (ZMod.unitOfCoprime 2 hcop : (ZMod (p ^ (ν + 1)))ˣ) = (p - 1) * p ^ ν) :
    Irreducible (geomSumPoly (ZMod 2) p (p ^ ν)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_ndvd : ¬ 2 ∣ p ^ (ν + 1) := (hp_odd.pow).not_two_dvd_nat
  have hP : geomSumPoly (ZMod 2) p (p ^ ν) ∣ cyclotomic (p ^ (ν + 1)) (ZMod 2) := by
    rw [geomSumPoly_zmod_two_eq_cyclotomic hp]
  have hdeg :
      (geomSumPoly (ZMod 2) p (p ^ ν)).natDegree =
        orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd) :
          (ZMod (p ^ (ν + 1)))ˣ) := by
    rw [natDegree_geomSumPoly hp.pos (pow_pos hp.pos ν)]
    exact hord.symm
  exact ZMod.irreducible_of_dvd_cyclotomic_of_natDegree h2_ndvd hP hdeg

private theorem orderOf_unitOfCoprime_eq_of_eq {m n a : ℕ} (h : m = n)
    (hm : Nat.Coprime a m) (hn : Nat.Coprime a n) :
    orderOf (ZMod.unitOfCoprime a hm : (ZMod m)ˣ) =
      orderOf (ZMod.unitOfCoprime a hn : (ZMod n)ˣ) := by
  subst h
  rfl

private theorem pow_prime_pow_sub_one_exact {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha1 : 1 < a) (hdvd1 : p ∣ a - 1) (hndvd2 : ¬ p ^ 2 ∣ a - 1) :
    ∀ k : ℕ, ∃ c : ℕ, a ^ (p ^ k) = 1 + c * p ^ (k + 1) ∧ ¬ p ∣ c := by
  have hp3 : 3 ≤ p := by
    have h2le := hp.two_le
    rcases hp_odd with ⟨m, rfl⟩
    omega
  intro k
  induction k with
  | zero =>
    rcases hdvd1 with ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · rw [pow_zero, pow_one, pow_one, ← Nat.sub_add_cancel ha1.le, hc]
      ring
    · rintro ⟨d, rfl⟩
      apply hndvd2
      refine ⟨d, ?_⟩
      rw [hc]
      ring
  | succ k ih =>
    rcases ih with ⟨c, hca, hnc⟩
    have hbinom :
        a ^ (p ^ (k + 1)) =
          ∑ m ∈ Finset.range (p + 1), (c * p ^ (k + 1)) ^ m * Nat.choose p m := by
      calc a ^ (p ^ (k + 1))
          = (a ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
        _ = (c * p ^ (k + 1) + 1) ^ p := by rw [hca, add_comm 1]
        _ = ∑ m ∈ Finset.range (p + 1),
              (c * p ^ (k + 1)) ^ m * 1 ^ (p - m) * Nat.choose p m := by
            rw [add_pow]
            simp only [Nat.cast_id]
        _ = ∑ m ∈ Finset.range (p + 1), (c * p ^ (k + 1)) ^ m * Nat.choose p m := by
            simp only [one_pow, mul_one]
    have hsplit :
        (∑ m ∈ Finset.range (p + 1), (c * p ^ (k + 1)) ^ m * Nat.choose p m) =
          1 + c * p ^ (k + 2) +
            ∑ i ∈ Finset.range (p - 1),
              (c * p ^ (k + 1)) ^ (i + 2) * Nat.choose p (i + 2) := by
      have hp_eq : p + 1 = (p - 1) + 1 + 1 := by omega
      rw [hp_eq, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, mul_one, zero_add, pow_one,
        Nat.choose_one_right]
      have hmid : c * p ^ (k + 1) * p = c * p ^ (k + 2) := by
        rw [pow_succ (p : ℕ) (k + 1)]
        ring
      rw [hmid]
      ring
    have hdvd_tail :
        p ^ (k + 3) ∣
          ∑ i ∈ Finset.range (p - 1),
            (c * p ^ (k + 1)) ^ (i + 2) * Nat.choose p (i + 2) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      by_cases hip : i + 2 < p
      · have hch : p ∣ Nat.choose p (i + 2) := Nat.Prime.dvd_choose_self hp (by omega) hip
        have hpow_le : p ^ (2 * (k + 1)) ∣ (p ^ (k + 1)) ^ (i + 2) := by
          rw [← pow_mul]
          exact pow_dvd_pow p (by nlinarith)
        have hprod : p ^ (k + 3) ∣ (p ^ (k + 1)) ^ (i + 2) * Nat.choose p (i + 2) := by
          have hle : k + 3 ≤ 2 * (k + 1) + 1 := by omega
          calc p ^ (k + 3) ∣ p ^ (2 * (k + 1) + 1) := pow_dvd_pow p hle
            _ = p ^ (2 * (k + 1)) * p := by rw [pow_succ]
            _ ∣ (p ^ (k + 1)) ^ (i + 2) * Nat.choose p (i + 2) := mul_dvd_mul hpow_le hch
        rw [mul_pow, mul_assoc]
        exact dvd_mul_of_dvd_right hprod _
      · have hieq : i + 2 = p := by omega
        rw [hieq, mul_pow, ← pow_mul]
        have hle : k + 3 ≤ (k + 1) * p := by nlinarith
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pow_dvd_pow p hle) _) _
    rcases hdvd_tail with ⟨M, hM⟩
    refine ⟨c + M * p, ?_, ?_⟩
    · rw [hbinom, hsplit, hM]
      have hp3_eq : p ^ (k + 3) = p ^ (k + 2) * p := pow_succ p (k + 2)
      rw [hp3_eq]
      ring
    · intro hdvd
      exact hnc ((Nat.dvd_add_left (dvd_mul_left p M)).mp hdvd)

/-- Lifting the multiplicative order of $2$ modulo $p^{\nu+1}$ (Itoh 1991): if $p$ is an odd prime,
$2$ is a primitive root modulo $p$, and either $\nu = 0$ or $p$ is not a base-$2$ Wieferich prime
($p^2 \nmid 2^{p-1} - 1$), then $2$ has full multiplicative order $(p - 1) p^\nu$ modulo
$p^{\nu+1}$. -/
theorem orderOf_two_prime_pow_of_not_wieferich {p ν : ℕ}
    (hp : p.Prime) (hp_odd : Odd p)
    (hcop1 : Nat.Coprime 2 p) (hcop_nu : Nat.Coprime 2 (p ^ (ν + 1)))
    (hprim : orderOf (ZMod.unitOfCoprime 2 hcop1 : (ZMod p)ˣ) = p - 1)
    (hW : ν = 0 ∨ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) :
    orderOf (ZMod.unitOfCoprime 2 hcop_nu : (ZMod (p ^ (ν + 1)))ˣ) = (p - 1) * p ^ ν := by
  rcases hW with rfl | hnot_wief
  · rw [pow_zero, mul_one]
    exact (orderOf_unitOfCoprime_eq_of_eq (pow_one p) hcop_nu hcop1).trans hprim
  · let u : (ZMod (p ^ (ν + 1)))ˣ := ZMod.unitOfCoprime 2 hcop_nu
    let d : ℕ := orderOf u
    have hphi : (p ^ (ν + 1)).totient = (p - 1) * p ^ ν := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos ν), Nat.succ_sub_one, mul_comm]
    have hd_dvd_tot : d ∣ (p - 1) * p ^ ν := by
      rw [← hphi]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
    have hp_dvd_d : p - 1 ∣ d := by
      have hud : u ^ d = 1 := pow_orderOf_eq_one u
      have hud_val := congrArg Units.val hud
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow,
        ← Nat.cast_one (R := ZMod (p ^ (ν + 1))), ZMod.natCast_eq_natCast_iff] at hud_val
      have hpow_dvd : p ^ (ν + 1) ∣ 2 ^ d - 1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide))).mp hud_val.symm
      have hp_dvd : p ∣ 2 ^ d - 1 :=
        dvd_trans (dvd_pow_self p (Nat.succ_ne_zero ν)) hpow_dvd
      have hmod1 : (2 ^ d : ℕ) ≡ 1 [MOD p] :=
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide))).mpr hp_dvd).symm
      have hu1_pow : (ZMod.unitOfCoprime 2 hcop1 : (ZMod p)ˣ) ^ d = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow,
          ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
        exact hmod1
      rw [← hprim]
      exact orderOf_dvd_of_pow_eq_one hu1_pow
    rcases hp_dvd_d with ⟨q, hq⟩
    have hq_dvd : q ∣ p ^ ν := by
      have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      rw [hq] at hd_dvd_tot
      exact (Nat.mul_dvd_mul_iff_left hp1_pos).mp hd_dvd_tot
    rcases (Nat.dvd_prime_pow hp).mp hq_dvd with ⟨k, hk_le, rfl⟩
    have hk_eq : k = ν := by
      by_contra hkne
      have hk_lt : k < ν := lt_of_le_of_ne hk_le hkne
      have hdvd_p_two : p ∣ 2 ^ (p - 1) - 1 := by
        have h1 : (ZMod.unitOfCoprime 2 hcop1 : (ZMod p)ˣ) ^ (p - 1) = 1 := by
          rw [← hprim]
          exact pow_orderOf_eq_one _
        have h1_val := congrArg Units.val h1
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow,
          ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff] at h1_val
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow (p - 1) 2 (by decide))).mp h1_val.symm
      have h2gt : 1 < 2 ^ (p - 1) := by
        have hp2 : 2 ≤ p := hp.two_le
        exact Nat.one_lt_pow (by omega) (by decide)
      rcases pow_prime_pow_sub_one_exact hp hp_odd h2gt hdvd_p_two hnot_wief k with
        ⟨c, hc_eq, hnc⟩
      have hud : u ^ d = 1 := pow_orderOf_eq_one u
      have hud_val := congrArg Units.val hud
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow,
        ← Nat.cast_one (R := ZMod (p ^ (ν + 1))), ZMod.natCast_eq_natCast_iff] at hud_val
      have hpow_dvd : p ^ (ν + 1) ∣ 2 ^ d - 1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide))).mp hud_val.symm
      have hsub_eq : 2 ^ d - 1 = c * p ^ (k + 1) := by
        rw [hq, pow_mul, hc_eq, Nat.add_sub_cancel_left]
      have hk2_dvd : p ^ (k + 2) ∣ p ^ (ν + 1) := pow_dvd_pow p (by omega)
      have hp_mul_dvd : p * p ^ (k + 1) ∣ c * p ^ (k + 1) := by
        rw [← pow_succ', ← hsub_eq]
        exact dvd_trans hk2_dvd hpow_dvd
      exact hnc ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (k + 1))).mp hp_mul_dvd)
    change d = (p - 1) * p ^ ν
    rw [hq, hk_eq]

/-- Itoh's irreducibility theorem (1991): if $p$ is an odd prime, $2$ is a primitive root modulo
$p$, and either $\nu = 0$ or $p$ is not a base-$2$ Wieferich prime ($p^2 \nmid 2^{p-1} - 1$), then
$\Phi_{p, p^\nu}(x) = 1 + x^{p^\nu} + \cdots + x^{(p-1)p^\nu} \in \mathbb{F}_2[x]$ is
irreducible. -/
theorem irreducible_geomSumPoly_zmod_two_of_not_wieferich {p ν : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hcop1 : Nat.Coprime 2 p)
    (hprim : orderOf (ZMod.unitOfCoprime 2 hcop1 : (ZMod p)ˣ) = p - 1)
    (hW : ν = 0 ∨ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) :
    Irreducible (geomSumPoly (ZMod 2) p (p ^ ν)) := by
  have hcop_nu : Nat.Coprime 2 (p ^ (ν + 1)) := hcop1.pow_right (ν + 1)
  exact irreducible_geomSumPoly_zmod_two_of_orderOf hp hp_odd hcop_nu
    (orderOf_two_prime_pow_of_not_wieferich hp hp_odd hcop1 hcop_nu hprim hW)

/-! ## Section III: Corollary 3 Counterexample, UFD Case, and Repair -/

private theorem two_eq_zero_zmod2_poly : (2 : (ZMod 2)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 2)[X]) 2

private theorem orderOf_two_mod_five :
    orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) = 5 - 1 := by
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu4 : u ^ 4 = 1 := by decide
  have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
  have hpos : 0 < orderOf u := orderOf_pos u
  have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have h1 : u ^ 1 ≠ 1 := by decide
  have h2 : u ^ 2 ≠ 1 := by decide
  have h3 : u ^ 3 ≠ 1 := by decide
  have hpow := pow_orderOf_eq_one u
  change orderOf u = 4
  interval_cases h : orderOf u
  · exact absurd hpow h1
  · exact absurd hpow h2
  · exact absurd hpow h3
  · rfl

/-- **Disproof of the unguarded literal claim of Corollary 3(ii)** (`\label{coro:g(x)}`,
Section III, lines 673–693): For $p = 5, j = 1, \ell = 3, \nu = 0, \tau = 6, k = 4, r = 2,
F = \mathbb{F}_2$, and $g(x) = (1 + x + x^2 + x^3 + x^4)^2 = \Phi_{5, 1}(x)^2$, all literal
hypotheses of Corollary 3(ii) hold ($\tau = 2^j \ell p^\nu = 6$, $j \ge 1$, $\gcd(\ell, 2) = 1$,
$\gcd(\ell, p) = 1$, $\Phi_{5, 1}(x) \mid g(x)$, $g(x) \mid \Phi_{5, 6}(x)$ with
$\deg(g) = 8 < 24 = \deg(\Phi_{5, 6})$, $2$ is primitive mod $5$, and
$k + r = 6 > 5 = p^{\nu+1}$), yet $\textsf{GEBR}(5, 6, 4, 2, 2, g(x))$ **is** $(6, 4)$
recoverable (`HasUniqueMdsEquationSolution 5 6 4 2 g` and `IsNKRecoverableGEBR 5 6 4 2 g`). -/
theorem coro_gx_part2_counterexample :
    let g : (ZMod 2)[X] := (geomSumPoly (ZMod 2) 5 1) ^ 2
    Nat.Prime 5 ∧ Odd 5 ∧ (6 = 2 ^ 1 * 3 * 5 ^ 0) ∧ 1 ≤ 1 ∧
      Nat.Coprime 3 2 ∧ Nat.Coprime 3 5 ∧
      orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) = 5 - 1 ∧
      Irreducible (geomSumPoly (ZMod 2) 5 (5 ^ 0)) ∧
      (geomSumPoly (ZMod 2) 5 (5 ^ 0) ∣ g) ∧
      (g ∣ geomSumPoly (ZMod 2) 5 6) ∧
      g.degree < (geomSumPoly (ZMod 2) 5 6).degree ∧
      2 ≤ 2 ∧ (5 ^ (0 + 1) < 4 + 2 ∧ 4 + 2 ≤ 5 * 6) ∧
      HasUniqueMdsEquationSolution 5 6 4 2 g ∧
      IsNKRecoverableGEBR 5 6 4 2 g := by
  dsimp only
  let g : (ZMod 2)[X] := (geomSumPoly (ZMod 2) 5 1) ^ 2
  have hirr : Irreducible (geomSumPoly (ZMod 2) 5 (5 ^ 0)) :=
    irreducible_geomSumPoly_zmod_two_of_orderOf Nat.prime_five ⟨2, by ring⟩ (by decide)
      (by simpa using orderOf_two_mod_five)
  have hg_dvd : g ∣ geomSumPoly (ZMod 2) 5 6 :=
    geomSumPoly_pow_dvd_geomSumPoly (j := 1) (ℓ := 3) (ν := 0) (t := 2)
      (by decide) (by decide) (by decide) (by decide)
  have hg_deg : g.degree < (geomSumPoly (ZMod 2) 5 6).degree := by
    have hg_eq : g = geomSumPoly (ZMod 2) 5 2 := by
      change (geomSumPoly (ZMod 2) 5 1) ^ (2 ^ 1) = _
      rw [geomSumPoly_pow_two_pow]
      norm_num
    rw [hg_eq, degree_geomSumPoly (F := ZMod 2) (by decide) (by decide),
      degree_geomSumPoly (F := ZMod 2) (by decide) (by decide), Nat.cast_lt]
    decide
  have hmds : HasUniqueMdsEquationSolution 5 6 4 2 g := by
    rw [hasUniqueMdsEquationSolution_iff]
    intro i hi1 hi5 s hs hdvd
    rcases lt_or_eq_of_le hi5 with hi4 | rfl
    · have hmds4 := gebr_hasUniqueMdsEquationSolution_of_le (F := ZMod 2)
        (τ := 6) (γ := 6) (ν := 0) (k := 3) (r := 2) (g := g)
        Nat.prime_five ⟨2, by ring⟩ (by decide) (by decide) (by decide) (by decide)
      rw [hasUniqueMdsEquationSolution_iff] at hmds4
      exact hmds4 i hi1 (by omega) s hs hdvd
    · let P16 : (ZMod 2)[X] := 1 + X ^ 2 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 14 + X ^ 16
      have hg_expand : g = 1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 := by
        change (geomSumPoly (ZMod 2) 5 1) ^ (2 ^ 1) = _
        rw [geomSumPoly_pow_two_pow, geomSumPoly_def]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          zero_mul, pow_zero]
        ring
      have hfact : (1 + X ^ 6) * g * P16 = 1 + X ^ 30 := by
        rw [hg_expand]
        dsimp [P16]
        calc (1 + (X : (ZMod 2)[X]) ^ 6) *
              (1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8) *
              (1 + X ^ 2 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 14 + X ^ 16)
            = (1 + X ^ 30) +
                2 * (X ^ 2 + X ^ 4 + 2 * X ^ 6 + 3 * X ^ 8 + 3 * X ^ 10 + 3 * X ^ 12 +
                  4 * X ^ 14 + 4 * X ^ 16 + 3 * X ^ 18 + 3 * X ^ 20 + 3 * X ^ 22 +
                  2 * X ^ 24 + X ^ 26 + X ^ 28) := by ring
          _ = 1 + X ^ 30 := by rw [two_eq_zero_zmod2_poly, zero_mul, add_zero]
      have hcop : (1 + X ^ 2 + X ^ 4) * P16 + (X ^ 10 * (1 + X ^ 5)) * (1 + X ^ 5) = 1 := by
        dsimp [P16]
        calc (1 + (X : (ZMod 2)[X]) ^ 2 + X ^ 4) *
              (1 + X ^ 2 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 14 + X ^ 16) +
              (X ^ 10 * (1 + X ^ 5)) * (1 + X ^ 5)
            = 1 + 2 * (X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + 2 * X ^ 10 + X ^ 12 + X ^ 14 +
                X ^ 15 + X ^ 16 + X ^ 18 + X ^ 20) := by ring
          _ = 1 := by rw [two_eq_zero_zmod2_poly, zero_mul, add_zero]
      rcases hs.dvd with ⟨q, hsq⟩
      rcases hdvd with ⟨u, hu⟩
      have hq_eq : (1 + X ^ 5) * q = P16 * u := by
        have hmonic_30 : (1 + (X : (ZMod 2)[X]) ^ 30).Monic :=
          monic_one_add_X_pow (by decide)
        refine eq_of_monic_mul_eq_left hmonic_30 ?_
        calc (1 + (X : (ZMod 2)[X]) ^ 30) * ((1 + X ^ 5) * q)
            = P16 * ((1 + X ^ 5) * ((1 + X ^ 6) * g * q)) := by
              rw [← hfact]
              ring
          _ = P16 * ((1 + X ^ 30) * u) := by rw [← hsq, hu]
          _ = (1 + X ^ 30) * (P16 * u) := by ring
      have hdvd_q : P16 ∣ q := by
        refine ⟨(1 + X ^ 2 + X ^ 4) * q + (X ^ 10 * (1 + X ^ 5)) * u, ?_⟩
        calc q = ((1 + X ^ 2 + X ^ 4) * P16 + (X ^ 10 * (1 + X ^ 5)) * (1 + X ^ 5)) * q := by
              rw [hcop, one_mul]
          _ = P16 * ((1 + X ^ 2 + X ^ 4) * q) +
                (X ^ 10 * (1 + X ^ 5)) * ((1 + X ^ 5) * q) := by ring
          _ = P16 * ((1 + X ^ 2 + X ^ 4) * q + (X ^ 10 * (1 + X ^ 5)) * u) := by
              rw [hq_eq]
              ring
      rcases hdvd_q with ⟨v, rfl⟩
      have hdvd_30_s : 1 + (X : (ZMod 2)[X]) ^ 30 ∣ s := by
        refine ⟨v, ?_⟩
        rw [hsq, ← hfact]
        ring
      exact eq_zero_of_degree_lt_of_one_add_X_pow_dvd hs.degree_lt hdvd_30_s
  refine ⟨Nat.prime_five, ⟨2, by ring⟩, by decide, le_rfl, by decide, by decide,
    orderOf_two_mod_five, hirr, dvd_pow_self _ (by decide), hg_dvd, hg_deg, le_rfl,
    ⟨by decide, by decide⟩, hmds, isNKRecoverableGEBR_of_hasUniqueMdsEquationSolution hg_dvd hmds⟩

/-- Standing hypotheses of Corollary 3 are jointly satisfiable and
non-vacuous across both recoverability regimes $k + r \le p^{\nu+1}$ and $k + r > p^{\nu+1}$. -/
theorem coro_gx_standing_hypotheses_nonvacuous :
    ∃ (p j ℓ ν τ : ℕ) (hcop : Nat.Coprime 2 p) (g : (ZMod 2)[X]),
      p.Prime ∧ Odd p ∧ 1 ≤ j ∧ Nat.Coprime ℓ 2 ∧ Nat.Coprime ℓ p ∧
      τ = 2 ^ j * ℓ * p ^ ν ∧
      orderOf (ZMod.unitOfCoprime 2 hcop : (ZMod p)ˣ) = p - 1 ∧
      Irreducible (geomSumPoly (ZMod 2) p (p ^ ν)) ∧
      geomSumPoly (ZMod 2) p (p ^ ν) ∣ g ∧
      g ∣ (geomSumPoly (ZMod 2) p (p ^ ν)) ^ (2 ^ j - 1) ∧
      (∃ k₁ r₁ : ℕ, 2 ≤ r₁ ∧ k₁ + r₁ ≤ p ^ (ν + 1) ∧ k₁ + r₁ ≤ p * τ) ∧
      (∃ k₂ r₂ : ℕ, 2 ≤ r₂ ∧ p ^ (ν + 1) < k₂ + r₂ ∧ k₂ + r₂ ≤ p * τ) := by
  have hirr : Irreducible (geomSumPoly (ZMod 2) 5 (5 ^ 0)) :=
    irreducible_geomSumPoly_zmod_two_of_orderOf Nat.prime_five ⟨2, by ring⟩ (by decide)
      (by simpa using orderOf_two_mod_five)
  refine ⟨5, 1, 1, 0, 2, by decide, geomSumPoly (ZMod 2) 5 1,
    Nat.prime_five, ⟨2, by ring⟩, le_rfl, by decide, by decide, rfl,
    orderOf_two_mod_five, hirr, dvd_rfl, by simp,
    ⟨3, 2, le_rfl, by decide, by decide⟩,
    ⟨4, 2, le_rfl, by decide, by decide⟩⟩

private theorem exists_unit_mul_pow_of_dvd_irreducible_pow {K : Type*} [Field K]
    {P : K[X]} (hirr : Irreducible P) :
    ∀ {n : ℕ} {g : K[X]}, g ∣ P ^ n →
      ∃ (u : K[X]ˣ) (t : ℕ), t ≤ n ∧ g = (u : K[X]) * P ^ t := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    rcases isUnit_iff_dvd_one.mpr hg with ⟨u, rfl⟩
    exact ⟨u, 0, le_rfl, (mul_one _).symm⟩
  | succ n ih =>
    intro g hg
    by_cases hPg : P ∣ g
    · rcases hPg with ⟨g', rfl⟩
      rw [pow_succ'] at hg
      have hg' : g' ∣ P ^ n := (mul_dvd_mul_iff_left hirr.ne_zero).mp hg
      rcases ih hg' with ⟨u, t, ht_le, rfl⟩
      refine ⟨u, t + 1, Nat.succ_le_succ ht_le, ?_⟩
      rw [pow_succ']
      ring
    · rcases hg with ⟨q, hq⟩
      have hPq_prod : P ∣ g * q := by
        rw [← hq]
        exact dvd_pow_self P (Nat.succ_ne_zero n)
      have hPq : P ∣ q := (hirr.prime.dvd_or_dvd hPq_prod).resolve_left hPg
      rcases hPq with ⟨q', rfl⟩
      have hq' : g * q' = P ^ n := by
        apply mul_left_cancel₀ hirr.ne_zero
        calc P * (g * q') = g * (P * q') := by ring
          _ = P ^ (n + 1) := hq.symm
          _ = P * P ^ n := pow_succ' P n
      rcases ih ⟨q', hq'.symm⟩ with ⟨u, t, ht_le, rfl⟩
      exact ⟨u, t, Nat.le_succ_of_le ht_le, rfl⟩

private theorem eq_pow_of_monic_dvd_irreducible_pow {K : Type*} [Field K]
    {P g : K[X]} (hirr : Irreducible P) (hP_monic : P.Monic) (hg_monic : g.Monic)
    {n : ℕ} (hg : g ∣ P ^ n) :
    ∃ t ≤ n, g = P ^ t := by
  rcases exists_unit_mul_pow_of_dvd_irreducible_pow hirr hg with ⟨u, t, ht_le, rfl⟩
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, _, hcu⟩
  have hc1 : c = 1 := by
    have hlead := hg_monic.leadingCoeff
    rw [← hcu, leadingCoeff_mul, leadingCoeff_C, (hP_monic.pow t).leadingCoeff, mul_one] at hlead
    exact hlead
  refine ⟨t, ht_le, ?_⟩
  rw [← hcu, hc1, map_one, one_mul]

/-- **Corollary 3 (UFD / $\ell = 1$ case)** (`\label{coro:g(x)}`, Section III, lines 666–693):
Over $\mathbb{F}_2[x]$ when $\ell = 1$ ($\tau = 2^j p^\nu$, $j \ge 1$) and $\Phi_{p, p^\nu}(x)$
is irreducible, any proper divisor $g(x)$ of $\Phi_{p, \tau}(x) = \Phi_{p, p^\nu}(x)^{2^j}$
divisible by $\Phi_{p, p^\nu}(x)$ is necessarily a power $\Phi_{p, p^\nu}(x)^t$ with
$1 \le t \le 2^j - 1$, and Theorem 2 yields the sharp recoverability criterion
$k + r \le p^{\nu+1}$. -/
theorem coro_gx_of_ell_eq_one {p τ j ν k r : ℕ} {g : (ZMod 2)[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * p ^ ν) (hj : 1 ≤ j)
    (hirr : Irreducible (geomSumPoly (ZMod 2) p (p ^ ν)))
    (hg_base : geomSumPoly (ZMod 2) p (p ^ ν) ∣ g)
    (hg_tau : g ∣ geomSumPoly (ZMod 2) p τ)
    (hg_deg : g.degree < (geomSumPoly (ZMod 2) p τ).degree) :
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 ^ j - 1 ∧ g = (geomSumPoly (ZMod 2) p (p ^ ν)) ^ t) ∧
      (HasUniqueMdsEquationSolution p τ k r g ↔ k + r ≤ p ^ (ν + 1)) ∧
      (2 ≤ r → (IsNKRecoverableGEBR p τ k r g ↔ k + r ≤ p ^ (ν + 1))) := by
  let P : (ZMod 2)[X] := geomSumPoly (ZMod 2) p (p ^ ν)
  have hP_monic : P.Monic := monic_geomSumPoly hp.pos (pow_pos hp.pos ν)
  have htau_pow : geomSumPoly (ZMod 2) p τ = P ^ (2 ^ j) := by
    rw [hτ, geomSumPoly_pow_two_pow]
  have hg_pow : g ∣ P ^ (2 ^ j) := by
    rwa [← htau_pow]
  have hg_ne0 : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_dvd_iff] at hg_pow
    exact (hP_monic.pow (2 ^ j)).ne_zero hg_pow
  have hg_monic : g.Monic := by
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hg_ne0
    have hval0 : g.leadingCoeff.val ≠ 0 := fun h0 ↦
      hlead (by rw [← ZMod.natCast_zmod_val g.leadingCoeff, h0, Nat.cast_zero])
    have hlt2 : g.leadingCoeff.val < 2 := ZMod.val_lt g.leadingCoeff
    rw [Polynomial.Monic, ← ZMod.natCast_zmod_val g.leadingCoeff,
      (by omega : g.leadingCoeff.val = 1), Nat.cast_one]
  rcases eq_pow_of_monic_dvd_irreducible_pow hirr hP_monic hg_monic hg_pow with ⟨t, ht_le, rfl⟩
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    rw [h0, pow_zero] at hg_base
    exact hirr.not_isUnit (isUnit_iff_dvd_one.mpr hg_base)
  have ht_lt : t < 2 ^ j := by
    by_contra hnot
    have hteq : t = 2 ^ j := by omega
    rw [hteq, ← htau_pow] at hg_deg
    exact lt_irrefl _ hg_deg
  have ht_sub : t ≤ 2 ^ j - 1 := Nat.le_pred_of_lt ht_lt
  have hτ1 : τ = 2 ^ j * 1 * p ^ ν := by rw [mul_one, hτ]
  refine ⟨⟨t, ht_pos, ht_sub, rfl⟩,
    theo_gx_mdsEquation hp hp_odd hτ1 hj (by decide) (Nat.coprime_one_left p) ht_sub rfl,
    fun hr ↦ theo_gx hp hp_odd hτ1 hj (by decide) (Nat.coprime_one_left p) ht_sub rfl hr⟩

/-- **Corollary 3 (Itoh + UFD form for $\ell = 1$)** (`\label{coro:g(x)}`, Section III,
lines 666–693): Combines Itoh's irreducibility theorem (`orderOf_two_prime_pow_of_not_wieferich`)
with `coro_gx_of_ell_eq_one` under the primitive-root and non-Wieferich hypotheses. -/
theorem coro_gx_of_ell_eq_one_of_not_wieferich {p τ j ν k r : ℕ} {g : (ZMod 2)[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * p ^ ν) (hj : 1 ≤ j)
    (hcop1 : Nat.Coprime 2 p)
    (hprim : orderOf (ZMod.unitOfCoprime 2 hcop1 : (ZMod p)ˣ) = p - 1)
    (hW : ν = 0 ∨ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1))
    (hg_base : geomSumPoly (ZMod 2) p (p ^ ν) ∣ g)
    (hg_tau : g ∣ geomSumPoly (ZMod 2) p τ)
    (hg_deg : g.degree < (geomSumPoly (ZMod 2) p τ).degree) :
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 ^ j - 1 ∧ g = (geomSumPoly (ZMod 2) p (p ^ ν)) ^ t) ∧
      (HasUniqueMdsEquationSolution p τ k r g ↔ k + r ≤ p ^ (ν + 1)) ∧
      (2 ≤ r → (IsNKRecoverableGEBR p τ k r g ↔ k + r ≤ p ^ (ν + 1))) :=
  coro_gx_of_ell_eq_one hp hp_odd hτ hj
    (irreducible_geomSumPoly_zmod_two_of_not_wieferich hp hp_odd hcop1 hprim hW)
    hg_base hg_tau hg_deg

/-- **Repaired Corollary 3** (Eq. (3) form, Section III, lines 666–693):
When $\tau = 2^j \ell p^\nu$ ($j \ge 1$, $\gcd(\ell, 2) = \gcd(\ell, p) = 1$) and
$g(x) \mid \Phi_{p, p^\nu}(x)^{2^j - 1}$ (matching lines 669–670 and Theorem 2),
`HasUniqueMdsEquationSolution p τ k r g ↔ k + r ≤ p ^ (ν + 1)`. -/
theorem coro_gx_repaired_mdsEquation [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (hg_dvd : g ∣ (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1)) :
    HasUniqueMdsEquationSolution p τ k r g ↔ k + r ≤ p ^ (ν + 1) := by
  constructor
  · intro hmds
    by_contra hnot
    have hkr : p ^ (ν + 1) < k + r := not_le.mp hnot
    rcases theo_gx_witness_properties hp hτ hj hcop2 hcop_p hg_dvd with ⟨hs_ne, hs_mem, hdvd_s⟩
    rw [hasUniqueMdsEquationSolution_iff] at hmds
    exact hs_ne (hmds (p ^ (ν + 1)) (Nat.one_le_pow (ν + 1) p hp.pos) (by omega) _ hs_mem hdvd_s)
  · intro hkr
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hcop2
      omega
    have hγ_pos : 0 < 2 ^ j * ℓ := Nat.mul_pos (by positivity) hℓ_pos
    have h2p : Nat.Coprime 2 p :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hp_odd)
    have hcop_γ : Nat.Coprime (2 ^ j * ℓ) p := (h2p.pow_left j).mul_left hcop_p
    exact gebr_hasUniqueMdsEquationSolution_of_le hp hp_odd hτ hγ_pos hcop_γ hkr

/-- **Repaired Corollary 3** (`\label{coro:g(x)}`, Section III, lines 666–693):
When $\tau = 2^j \ell p^\nu$ ($j \ge 1$, $\gcd(\ell, 2) = \gcd(\ell, p) = 1$), $r \ge 2$, and
$g(x) \mid \Phi_{p, p^\nu}(x)^{2^j - 1}$ (matching lines 669–670 and Theorem 2),
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is $(n, k)$ recoverable if and only if
$k + r \le p^{\nu+1}$. -/
theorem coro_gx_repaired [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (hg_dvd : g ∣ (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1)) (hr : 2 ≤ r) :
    IsNKRecoverableGEBR p τ k r g ↔ k + r ≤ p ^ (ν + 1) := by
  constructor
  · intro hrec
    exact (coro_gx_repaired_mdsEquation hp hp_odd hτ hj hcop2 hcop_p hg_dvd).mp
      (hasUniqueMdsEquationSolution_of_isNKRecoverableGEBR hr hrec)
  · intro hkr
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hcop2
      omega
    have hγ_pos : 0 < 2 ^ j * ℓ := Nat.mul_pos (by positivity) hℓ_pos
    have h2p : Nat.Coprime 2 p :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hp_odd)
    have hcop_γ : Nat.Coprime (2 ^ j * ℓ) p := (h2p.pow_left j).mul_left hcop_p
    have hg_tau : g ∣ geomSumPoly F p τ :=
      dvd_trans hg_dvd (geomSumPoly_pow_dvd_geomSumPoly hp.pos hτ hcop_p (Nat.sub_le _ _))
    exact gebr_nkRecoverable_of_le hp hp_odd hτ hγ_pos hcop_γ hg_tau hkr

end Papers.arxiv_2209_05640

end
