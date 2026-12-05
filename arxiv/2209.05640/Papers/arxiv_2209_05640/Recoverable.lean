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

public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Papers.arxiv_2209_05640.RecoverableCriteria

/-!
# The $(n, k)$ Recoverable Property of GEBR Codes (Theorems 1–2 and Example 2)

Formalizes Section III (`\label{sec:mds}`, lines 421–664) of Hanxu Hou and Mario Blaum,
*"On MDS Condition and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and
Generalized Blaum-Roth Codes"* (`arXiv:2209.05640v1`).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2209_05640`.

## Main Results

- `gebr_hasUniqueMdsEquationSolution_of_le`, `gebr_not_hasUniqueMdsEquationSolution_of_gt`,
  `thm_mds3_mdsEquation`, `gebr_nkRecoverable_of_le`, `gebr_not_nkRecoverable_of_gt`, `thm_mds3`:
  **Theorem 1** (`\label{thm:mds3}`, lines 424–522), establishing $(n, k)$ recoverability of
  $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ when $k + r \le p^{\nu+1}$ and non-recoverability when
  $k + r > p^{\nu+1}$ and $\Phi_{p, p^\nu}(x) \nmid g(x)$.
- `geomSumPoly_pow_two_pow`, `geomSumPoly_dvd_geomSumPoly_mul`, `geomSumPoly_pow_dvd_geomSumPoly`:
  Characteristic-$2$ Frobenius and divisibility identities for $\Phi_{p, d}(x)$.
- `gebr_power_gx_hasUniqueMdsEquationSolution_of_le`, `gebr_power_gx_nkRecoverable_of_le`,
  `theo_gx_witness_properties`, `gebr_power_gx_not_hasUniqueMdsEquationSolution_of_gt`,
  `gebr_power_gx_not_nkRecoverable_of_gt`, `theo_gx_mdsEquation`, `theo_gx`:
  **Theorem 2** (`\label{theo:g(x)}`, lines 537–639) for $\tau = 2^j \ell p^\nu$ and
  $g(x) = \Phi_{p, p^\nu}(x)^t$ ($1 \le t \le 2^j - 1$).
- `example2_recoverable_of_le`, `example2_not_recoverable_of_gt`: **Example 2**
  (`\label{exm:g(x)}`, lines 641–664) for $p = 5, \tau = 10, m = 50$.
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

private theorem degree_one_add_X_pow [CommRing F] [Nontrivial F] {m : ℕ} (hm : 0 < m) :
    (1 + (X : F[X]) ^ m).degree = (m : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_one_add_X_pow hm).ne_zero, add_comm]
  simp

/-! ## Section III: Theorem 1 -/

private theorem gcd_dvd_tau_of_lt_prime_pow {p ν γ i : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime γ p) (hi_pos : 0 < i) (hi_lt : i < p ^ (ν + 1)) :
    Nat.gcd i (p * (γ * p ^ ν)) ∣ γ * p ^ ν := by
  let d := Nat.gcd i (p * (γ * p ^ ν))
  have hd_i : d ∣ i := Nat.gcd_dvd_left i (p * (γ * p ^ ν))
  have hd_m : d ∣ γ * p ^ (ν + 1) := by
    have h1 : d ∣ p * (γ * p ^ ν) := Nat.gcd_dvd_right i (p * (γ * p ^ ν))
    have h2 : p * (γ * p ^ ν) = γ * p ^ (ν + 1) := by ring
    rwa [h2] at h1
  have hgd_pow : Nat.gcd d (p ^ (ν + 1)) ∣ p ^ (ν + 1) := Nat.gcd_dvd_right d (p ^ (ν + 1))
  rcases (Nat.dvd_prime_pow hp).mp hgd_pow with ⟨s, hs_le, hgd_eq⟩
  have hs_lt : s ≤ ν := by
    by_contra hnot
    have hs_eq : s = ν + 1 := by omega
    rw [hs_eq] at hgd_eq
    have hdvd_d : p ^ (ν + 1) ∣ d := by
      rw [← hgd_eq]
      exact Nat.gcd_dvd_left d (p ^ (ν + 1))
    have hdvd_i : p ^ (ν + 1) ∣ i := dvd_trans hdvd_d hd_i
    exact not_le_of_gt hi_lt (Nat.le_of_dvd hi_pos hdvd_i)
  have hgd_dvd_pnu : Nat.gcd d (p ^ (ν + 1)) ∣ p ^ ν := by
    rw [hgd_eq]
    exact pow_dvd_pow p hs_lt
  have hd_eq : Nat.gcd d γ * Nat.gcd d (p ^ (ν + 1)) = d :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hcop.pow_right (ν + 1))).mpr hd_m
  change d ∣ γ * p ^ ν
  rw [← hd_eq]
  exact mul_dvd_mul (Nat.gcd_dvd_right d γ) hgd_dvd_pnu

/-- **Theorem 1(i)** (Eq. (3) form, Section III, lines 424–433 and 444–472):
Let $p$ be an odd prime and $\tau = \gamma p^\nu$ with $\gamma > 0$ and $\gcd(\gamma, p) = 1$.
If $k + r \le p^{\nu+1}$, then Eq. (3) (`HasUniqueMdsEquationSolution p τ k r g`) holds for
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$. -/
theorem gebr_hasUniqueMdsEquationSolution_of_le [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hkr : k + r ≤ p ^ (ν + 1)) :
    HasUniqueMdsEquationSolution p τ k r g := by
  rw [hasUniqueMdsEquationSolution_iff]
  intro i hi1 hikr s hs hdvd
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  have hm_pos : 0 < p * τ := Nat.mul_pos hp.pos hτ_pos
  have : NeZero (p * τ) := ⟨ne_of_gt hm_pos⟩
  have hstep : ∀ ℓ : ZMod (p * τ), s.coeff (ℓ + (i : ZMod (p * τ))).val = s.coeff ℓ.val := by
    intro ℓ
    have hcyc := cyclicCoeff_eq_zero_of_one_add_X_pow_dvd hdvd (ℓ + (i : ZMod (p * τ)))
    rw [add_mul, one_mul, cyclicCoeff_add, cyclicCoeff_of_degree_lt hs.degree_lt,
      cyclicCoeff_X_pow_mul_of_degree_lt hs.degree_lt, add_sub_cancel_right] at hcyc
    exact CharTwo.add_eq_zero.mp hcyc
  have hind :
      ∀ (c : ℕ) (ℓ : ZMod (p * τ)),
        s.coeff (ℓ + (c : ZMod (p * τ)) * (i : ZMod (p * τ))).val = s.coeff ℓ.val := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      intro ℓ
      have h1 :
          ℓ + ((c + 1 : ℕ) : ZMod (p * τ)) * (i : ZMod (p * τ)) =
            (ℓ + (c : ZMod (p * τ)) * (i : ZMod (p * τ))) + (i : ZMod (p * τ)) := by
        push_cast
        ring
      rw [h1, hstep, ih]
  have hgcd_dvd : Nat.gcd i (p * τ) ∣ τ := by
    rw [hτ]
    exact gcd_dvd_tau_of_lt_prime_pow hp hcop hi1 (by omega)
  rcases hgcd_dvd with ⟨q, hq⟩
  have htau_mult :
      ∃ c : ℕ, (c : ZMod (p * τ)) * (i : ZMod (p * τ)) = (τ : ZMod (p * τ)) := by
    have hbez :
        ((Nat.gcd i (p * τ) : ℕ) : ℤ) =
          (i : ℤ) * Nat.gcdA i (p * τ) + ((p * τ : ℕ) : ℤ) * Nat.gcdB i (p * τ) :=
      Nat.gcd_eq_gcd_ab i (p * τ)
    have hbez_zmod :
        ((Nat.gcd i (p * τ) : ℕ) : ZMod (p * τ)) =
          (Nat.gcdA i (p * τ) : ZMod (p * τ)) * (i : ZMod (p * τ)) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod (p * τ)) hbez
      rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hcast
      rw [hcast]
      ring
    let z : ZMod (p * τ) := (q : ZMod (p * τ)) * (Nat.gcdA i (p * τ) : ZMod (p * τ))
    refine ⟨z.val, ?_⟩
    have hq_cast :
        (τ : ZMod (p * τ)) =
          ((Nat.gcd i (p * τ) : ℕ) : ZMod (p * τ)) * (q : ZMod (p * τ)) := by
      rw [← Nat.cast_mul, ← hq]
    rw [ZMod.natCast_zmod_val, hq_cast, hbez_zmod]
    ring
  rcases htau_mult with ⟨c, hc_eq⟩
  have htau_step : ∀ ℓ : ZMod (p * τ), s.coeff (ℓ + (τ : ZMod (p * τ))).val = s.coeff ℓ.val := by
    intro ℓ
    rw [← hc_eq, hind c ℓ]
  have htau_pow :
      ∀ (v : ℕ) (ℓ : ZMod (p * τ)),
        s.coeff (ℓ + (v : ZMod (p * τ)) * (τ : ZMod (p * τ))).val = s.coeff ℓ.val := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      intro ℓ
      have h1 :
          ℓ + ((v + 1 : ℕ) : ZMod (p * τ)) * (τ : ZMod (p * τ)) =
            (ℓ + (v : ZMod (p * τ)) * (τ : ZMod (p * τ))) + (τ : ZMod (p * τ)) := by
        push_cast
        ring
      rw [h1, htau_step, ih]
  have hcoeff_mu : ∀ μ < τ, s.coeff μ = 0 := by
    intro μ hμ
    have hsum0 := sum_coeff_arith_prog_eq_zero hp.pos hμ hs
    have hconst : ∀ v ∈ Finset.range p, s.coeff (v * τ + μ) = s.coeff μ := by
      intro v hv
      rw [Finset.mem_range] at hv
      have hlt : v * τ + μ < p * τ := by
        calc v * τ + μ < v * τ + τ := Nat.add_lt_add_left hμ (v * τ)
          _ = (v + 1) * τ := by ring
          _ ≤ p * τ := Nat.mul_le_mul_right τ hv
      have hμ_lt : μ < p * τ := lt_of_lt_of_le hμ (Nat.le_mul_of_pos_left τ hp.pos)
      have hval :
          (((μ : ZMod (p * τ)) + (v : ZMod (p * τ)) * (τ : ZMod (p * τ))).val) = v * τ + μ := by
        have hcast :
            (μ : ZMod (p * τ)) + (v : ZMod (p * τ)) * (τ : ZMod (p * τ)) =
              ((v * τ + μ : ℕ) : ZMod (p * τ)) := by
          push_cast
          ring
        rw [hcast, ZMod.val_natCast_of_lt hlt]
      rw [← hval, htau_pow v (μ : ZMod (p * τ)), ZMod.val_natCast_of_lt hμ_lt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      odd_natCast_eq_one hp_odd, one_mul] at hsum0
    exact hsum0
  ext d
  rw [coeff_zero]
  by_cases hd : d < p * τ
  · have hmod_lt : d % τ < τ := Nat.mod_lt d hτ_pos
    have hdiv_lt : d / τ < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hd_eq : (d / τ) * τ + d % τ = d := by
      rw [mul_comm]
      exact Nat.div_add_mod d τ
    have hconst_d : s.coeff d = s.coeff (d % τ) := by
      have hμ_lt : d % τ < p * τ := lt_of_lt_of_le hmod_lt (Nat.le_mul_of_pos_left τ hp.pos)
      have hval :
          (((d % τ : ℕ) : ZMod (p * τ)) +
            ((d / τ : ℕ) : ZMod (p * τ)) * (τ : ZMod (p * τ))).val = d := by
        have hcast :
            ((d % τ : ℕ) : ZMod (p * τ)) +
              ((d / τ : ℕ) : ZMod (p * τ)) * (τ : ZMod (p * τ)) = (d : ZMod (p * τ)) := by
          conv_rhs => rw [← hd_eq]
          push_cast
          ring
        rw [hcast, ZMod.val_natCast_of_lt hd]
      conv_lhs => rw [← hval]
      rw [htau_pow (d / τ) ((d % τ : ℕ) : ZMod (p * τ)), ZMod.val_natCast_of_lt hμ_lt]
    rw [hconst_d, hcoeff_mu (d % τ) hmod_lt]
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hs.degree_lt (WithBot.coe_le_coe.mpr (not_lt.mp hd)))

/-- **Theorem 1(i)** (`\label{thm:mds3}`, Section III, lines 424–433 and 444–472):
Let $p$ be an odd prime and $\tau = \gamma p^\nu$ with $\gamma > 0$ and $\gcd(\gamma, p) = 1$.
If $k + r \le p^{\nu+1}$, then $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is $(n, k)$ recoverable
(`IsNKRecoverableGEBR p τ k r g`). -/
theorem gebr_nkRecoverable_of_le [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hg : g ∣ geomSumPoly F p τ) (hkr : k + r ≤ p ^ (ν + 1)) :
    IsNKRecoverableGEBR p τ k r g := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  have : NeZero (p * τ) := ⟨ne_of_gt (Nat.mul_pos hp.pos hτ_pos)⟩
  exact isNKRecoverableGEBR_of_hasUniqueMdsEquationSolution hg
    (gebr_hasUniqueMdsEquationSolution_of_le hp hp_odd hτ hγ hcop hkr)

/-- **Theorem 1(ii)** (Eq. (3) form, Section III, lines 434–440 and 473–522):
Let $\tau = \gamma p^\nu$ with $\gamma > 0$ and $\gcd(\gamma, p) = 1$. If $k + r > p^{\nu+1}$ and
$\Phi_{p, p^\nu}(x) = 1 + x^{p^\nu} + \cdots + x^{(p-1)p^\nu} \nmid g(x)$ (where
$g(x) \mid \Phi_{p, \tau}(x)$), then Eq. (3) has a non-zero solution in
$\mathcal{C}_{p\tau}(g(x), \tau, q, d)$ at $i = p^{\nu+1}$, so
`¬ HasUniqueMdsEquationSolution p τ k r g`. -/
theorem gebr_not_hasUniqueMdsEquationSolution_of_gt [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g : F[X]}
    (hp : 0 < p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ) (hcop : Nat.Coprime γ p)
    (hg : g ∣ geomSumPoly F p τ) (hkr : p ^ (ν + 1) < k + r)
    (hng : ¬ (geomSumPoly F p (p ^ ν) ∣ g)) :
    ¬ HasUniqueMdsEquationSolution p τ k r g := by
  intro hmds
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp ν)
  have hm_pos : 0 < p * τ := Nat.mul_pos hp hτ_pos
  have : NeZero (p * τ) := ⟨ne_of_gt hm_pos⟩
  let raw : F[X] := g * ((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1)))
  let s : F[X] := cyclicRepr (p * τ) raw
  have hraw_dvd : (1 + X ^ τ) * g ∣ raw := by
    dsimp [raw]
    rw [mul_comm (1 + X ^ τ) g, hτ]
    exact mul_dvd_mul_left g (one_add_X_pow_tau_dvd_one_add_X_pow_mul_geomSumPoly hcop)
  have hs_mem : MemColumnPolyCode p τ g s := memColumnPolyCode_cyclicRepr hg hraw_dvd
  have hraw_eq : (1 + X ^ (p ^ (ν + 1))) * raw = (1 + X ^ (p * τ)) * (g * (1 + X ^ (p ^ ν))) := by
    dsimp [raw]
    calc (1 + (X : F[X]) ^ (p ^ (ν + 1))) *
          (g * ((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))))
        = ((1 + X ^ (p ^ (ν + 1))) * geomSumPoly F γ (p ^ (ν + 1))) *
            (g * (1 + X ^ (p ^ ν))) := by
          ring
      _ = (1 + X ^ (γ * p ^ (ν + 1))) * (g * (1 + X ^ (p ^ ν))) := by
          rw [one_add_X_pow_mul_geomSumPoly]
      _ = (1 + X ^ (p * τ)) * (g * (1 + X ^ (p ^ ν))) := by
          rw [hτ, show p * (γ * p ^ ν) = γ * p ^ (ν + 1) by ring]
  have hdvd_s : 1 + X ^ (p * τ) ∣ (1 + X ^ (p ^ (ν + 1))) * s := by
    have hsum : 1 + X ^ (p * τ) ∣ raw + s := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) raw
    have h1 : 1 + X ^ (p * τ) ∣ (1 + X ^ (p ^ (ν + 1))) * (raw + s) :=
      dvd_mul_of_dvd_right hsum _
    have h2 : 1 + X ^ (p * τ) ∣ (1 + X ^ (p ^ (ν + 1))) * raw := ⟨g * (1 + X ^ (p ^ ν)), hraw_eq⟩
    have heq :
        (1 + X ^ (p ^ (ν + 1))) * s =
          (1 + X ^ (p ^ (ν + 1))) * (raw + s) - (1 + X ^ (p ^ (ν + 1))) * raw := by ring
    rw [heq]
    exact dvd_sub h1 h2
  have hs0 : s = 0 := by
    rw [hasUniqueMdsEquationSolution_iff] at hmds
    exact hmds (p ^ (ν + 1)) (Nat.one_le_pow (ν + 1) p hp) (by omega) s hs_mem hdvd_s
  have hdvd_raw : 1 + X ^ (p * τ) ∣ raw := by
    have hsum : 1 + X ^ (p * τ) ∣ raw + s := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) raw
    rwa [hs0, add_zero] at hsum
  rcases hdvd_raw with ⟨q, hq⟩
  have hcancel :
      ((1 + (X : F[X]) ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) * g =
        ((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) *
          (geomSumPoly F p (p ^ ν) * q) := by
    calc ((1 + (X : F[X]) ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) * g
        = raw := by dsimp [raw]; ring
      _ = (1 + X ^ (p * τ)) * q := hq
      _ = (1 + X ^ (γ * p ^ (ν + 1))) * q := by
          rw [hτ, show p * (γ * p ^ ν) = γ * p ^ (ν + 1) by ring]
      _ = ((1 + X ^ (p ^ (ν + 1))) * geomSumPoly F γ (p ^ (ν + 1))) * q := by
          rw [one_add_X_pow_mul_geomSumPoly]
      _ = (((1 + X ^ (p ^ ν)) * geomSumPoly F p (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) * q := by
          rw [pow_succ', ← one_add_X_pow_mul_geomSumPoly p (p ^ ν)]
      _ = ((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) *
            (geomSumPoly F p (p ^ ν) * q) := by ring
  have hmul_eq :
      (1 + (X : F[X]) ^ (p ^ (ν + 1))) * ((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) =
        (1 + X ^ (p ^ ν)) * (1 + X ^ (p * τ)) := by
    calc (1 + (X : F[X]) ^ (p ^ (ν + 1))) * ((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1)))
        = (1 + X ^ (p ^ ν)) * ((1 + X ^ (p ^ (ν + 1))) * geomSumPoly F γ (p ^ (ν + 1))) := by ring
      _ = (1 + X ^ (p ^ ν)) * (1 + X ^ (γ * p ^ (ν + 1))) := by
          rw [one_add_X_pow_mul_geomSumPoly]
      _ = (1 + X ^ (p ^ ν)) * (1 + X ^ (p * τ)) := by
          rw [hτ, show p * (γ * p ^ ν) = γ * p ^ (ν + 1) by ring]
  have hmonic : ((1 + (X : F[X]) ^ (p ^ ν)) * (1 + X ^ (p * τ))).Monic :=
    (monic_one_add_X_pow (pow_pos hp ν)).mul (monic_one_add_X_pow hm_pos)
  have hcancel2 :
      ((1 + (X : F[X]) ^ (p ^ ν)) * (1 + X ^ (p * τ))) * g =
        ((1 + X ^ (p ^ ν)) * (1 + X ^ (p * τ))) * (geomSumPoly F p (p ^ ν) * q) := by
    calc ((1 + (X : F[X]) ^ (p ^ ν)) * (1 + X ^ (p * τ))) * g
        = (1 + X ^ (p ^ (ν + 1))) *
            (((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) * g) := by
          rw [← hmul_eq, mul_assoc]
      _ = (1 + X ^ (p ^ (ν + 1))) *
            (((1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1))) *
              (geomSumPoly F p (p ^ ν) * q)) := by
          rw [hcancel]
      _ = ((1 + X ^ (p ^ ν)) * (1 + X ^ (p * τ))) * (geomSumPoly F p (p ^ ν) * q) := by
          rw [← mul_assoc, hmul_eq]
  have hg_eq : g = geomSumPoly F p (p ^ ν) * q := eq_of_monic_mul_eq_left hmonic hcancel2
  exact hng ⟨q, hg_eq⟩

/-- **Theorem 1(ii)** (`\label{thm:mds3}`, Section III, lines 434–440 and 473–522):
For $r \ge 2$, $\tau = \gamma p^\nu$ ($\gamma > 0$, $\gcd(\gamma, p) = 1$), $k + r > p^{\nu+1}$,
and $\Phi_{p, p^\nu}(x) \nmid g(x)$ (with $g(x) \mid \Phi_{p, \tau}(x)$),
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is not $(n, k)$ recoverable
(`¬ IsNKRecoverableGEBR p τ k r g`). -/
theorem gebr_not_nkRecoverable_of_gt [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g : F[X]}
    (hp : 0 < p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ) (hcop : Nat.Coprime γ p)
    (hg : g ∣ geomSumPoly F p τ) (hr : 2 ≤ r) (hkr : p ^ (ν + 1) < k + r)
    (hng : ¬ (geomSumPoly F p (p ^ ν) ∣ g)) :
    ¬ IsNKRecoverableGEBR p τ k r g :=
  fun hrec ↦
    gebr_not_hasUniqueMdsEquationSolution_of_gt hp hτ hγ hcop hg hkr hng
      (hasUniqueMdsEquationSolution_of_isNKRecoverableGEBR hr hrec)

/-- **Theorem 1** (Eq. (3) form, Section III, lines 424–442): Combined
recoverability criterion in terms of `HasUniqueMdsEquationSolution` for
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$ with $\tau = \gamma p^\nu$ ($\gamma > 0$,
$\gcd(\gamma, p) = 1$). -/
theorem thm_mds3_mdsEquation [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hg : g ∣ geomSumPoly F p τ) :
    (k + r ≤ p ^ (ν + 1) → HasUniqueMdsEquationSolution p τ k r g) ∧
      (p ^ (ν + 1) < k + r → ¬ (geomSumPoly F p (p ^ ν) ∣ g) →
        ¬ HasUniqueMdsEquationSolution p τ k r g) :=
  ⟨gebr_hasUniqueMdsEquationSolution_of_le hp hp_odd hτ hγ hcop,
    gebr_not_hasUniqueMdsEquationSolution_of_gt hp.pos hτ hγ hcop hg⟩

/-- **Theorem 1** (`\label{thm:mds3}`, Section III, lines 424–442): Combined $(n, k)$
recoverability theorem for $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ codes with
$\tau = \gamma p^\nu$ ($\gamma > 0$, $\gcd(\gamma, p) = 1$). -/
theorem thm_mds3 [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hg : g ∣ geomSumPoly F p τ) :
    (k + r ≤ p ^ (ν + 1) → IsNKRecoverableGEBR p τ k r g) ∧
      (2 ≤ r → p ^ (ν + 1) < k + r → ¬ (geomSumPoly F p (p ^ ν) ∣ g) →
        ¬ IsNKRecoverableGEBR p τ k r g) :=
  ⟨gebr_nkRecoverable_of_le hp hp_odd hτ hγ hcop hg,
    fun hr hkr hng ↦ gebr_not_nkRecoverable_of_gt hp.pos hτ hγ hcop hg hr hkr hng⟩

/-! ## Section III: Theorem 2 and Example 2 -/

private theorem add_pow_two_pow_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (a b : R) (j : ℕ) :
    (a + b) ^ (2 ^ j) = a ^ (2 ^ j) + b ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, add_sq, two_mul, CharTwo.add_self_eq_zero, zero_mul, add_zero,
      ← pow_mul, ← pow_mul]

private theorem finset_sum_pow_two_pow_charTwo {R ι : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (f : ι → R) (j : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ j) = ∑ i ∈ s, (f i) ^ (2 ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.pos_iff_ne_zero.mp (by positivity))]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow_charTwo, ih, Finset.sum_insert ha]

/-- Frobenius power identity in characteristic $2$:
$\Phi_{p, d}(x)^{2^j} = \Phi_{p, 2^j d}(x)$. -/
theorem geomSumPoly_pow_two_pow [CommRing F] [CharP F 2] (p d j : ℕ) :
    (geomSumPoly F p d) ^ (2 ^ j) = geomSumPoly F p (2 ^ j * d) := by
  rw [geomSumPoly_def, geomSumPoly_def, finset_sum_pow_two_pow_charTwo]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← pow_mul, mul_comm (ℓ * d) (2 ^ j), mul_left_comm]

/-- Divisibility step from Theorem 2 (`\label{theo:g(x)}`, lines 567–580): if $p > 0$ and
$\gcd(\ell, p) = 1$, then $\Phi_{p, p^\nu}(x) \mid \Phi_{p, \ell p^\nu}(x)$. -/
theorem geomSumPoly_dvd_geomSumPoly_mul [CommRing F] [CharP F 2]
    {p ℓ ν : ℕ} (hp : 0 < p) (hcop : Nat.Coprime ℓ p) :
    geomSumPoly F p (p ^ ν) ∣ geomSumPoly F p (ℓ * p ^ ν) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · have hp1 : p = 1 := by simpa using hcop
    rw [hp1, geomSumPoly_one, geomSumPoly_one]
  · have hdvd :
        1 + (X : F[X]) ^ (p ^ (ν + 1)) ∣
          (1 + X ^ (p ^ ν)) * geomSumPoly F p (ℓ * p ^ ν) := by
      have h1 := one_add_X_pow_tau_dvd_one_add_X_pow_mul_geomSumPoly (F := F) (ν := ν) hcop
      have h2 :
          (1 + (X : F[X]) ^ (p ^ ν)) * geomSumPoly F p (ℓ * p ^ ν) * (1 + X ^ (ℓ * p ^ ν)) =
            (1 + X ^ (p ^ ν)) * geomSumPoly F ℓ (p ^ (ν + 1)) * (1 + X ^ (p ^ (ν + 1))) := by
        calc (1 + (X : F[X]) ^ (p ^ ν)) * geomSumPoly F p (ℓ * p ^ ν) * (1 + X ^ (ℓ * p ^ ν))
            = (1 + X ^ (p ^ ν)) * ((1 + X ^ (ℓ * p ^ ν)) * geomSumPoly F p (ℓ * p ^ ν)) := by ring
          _ = (1 + X ^ (p ^ ν)) * (1 + X ^ (p * (ℓ * p ^ ν))) := by
              rw [one_add_X_pow_mul_geomSumPoly]
          _ = (1 + X ^ (p ^ ν)) * (1 + X ^ (ℓ * p ^ (ν + 1))) := by
              rw [show p * (ℓ * p ^ ν) = ℓ * p ^ (ν + 1) by ring]
          _ = (1 + X ^ (p ^ ν)) * ((1 + X ^ (p ^ (ν + 1))) * geomSumPoly F ℓ (p ^ (ν + 1))) := by
              rw [one_add_X_pow_mul_geomSumPoly]
          _ = (1 + X ^ (p ^ ν)) * geomSumPoly F ℓ (p ^ (ν + 1)) * (1 + X ^ (p ^ (ν + 1))) := by ring
      rcases h1 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hmonic : (1 + (X : F[X]) ^ (ℓ * p ^ ν)).Monic :=
        monic_one_add_X_pow (Nat.mul_pos hℓ_pos (pow_pos hp ν))
      refine eq_of_monic_mul_eq_right hmonic ?_
      rw [h2, hq]
      ring
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmonic : (1 + (X : F[X]) ^ (p ^ ν)).Monic := monic_one_add_X_pow (pow_pos hp ν)
    refine eq_of_monic_mul_eq_left hmonic ?_
    rw [hq, ← mul_assoc, one_add_X_pow_mul_geomSumPoly, pow_succ']

/-- Divisibility property from the proof of Theorem 2 (`\label{theo:g(x)}`, Section III,
lines 561–584): when $\tau = 2^j \ell p^\nu$ with $\gcd(\ell, p) = 1$,
$\Phi_{p, p^\nu}(x)^t \mid \Phi_{p, \tau}(x)$ for every $t \le 2^j$. -/
theorem geomSumPoly_pow_dvd_geomSumPoly [CommRing F] [CharP F 2]
    {p τ j ℓ ν t : ℕ} (hp : 0 < p) (hτ : τ = 2 ^ j * ℓ * p ^ ν)
    (hcop : Nat.Coprime ℓ p) (ht : t ≤ 2 ^ j) :
    (geomSumPoly F p (p ^ ν)) ^ t ∣ geomSumPoly F p τ := by
  have hdvd1 :
      (geomSumPoly F p (p ^ ν)) ^ t ∣ (geomSumPoly F p (p ^ ν)) ^ (2 ^ j) :=
    pow_dvd_pow (geomSumPoly F p (p ^ ν)) ht
  have hdvd2 :
      (geomSumPoly F p (p ^ ν)) ^ (2 ^ j) ∣ geomSumPoly F p τ := by
    rw [hτ, mul_assoc (2 ^ j) ℓ (p ^ ν), ← geomSumPoly_pow_two_pow]
    exact pow_dvd_pow_of_dvd (geomSumPoly_dvd_geomSumPoly_mul hp hcop) (2 ^ j)
  exact dvd_trans hdvd1 hdvd2

/-- **Theorem 2(i)** (Eq. (3) form, Section III, lines 537–550 and 559–560):
Let $\tau = 2^j \ell p^\nu$ with $\gcd(\ell, 2) = \gcd(\ell, p) = 1$ and
$g(x) = \Phi_{p, p^\nu}(x)^t$. If $k + r \le p^{\nu+1}$, then
`HasUniqueMdsEquationSolution p τ k r g`. -/
theorem gebr_power_gx_hasUniqueMdsEquationSolution_of_le [CommRing F] [CharP F 2]
    {p τ j ℓ ν t k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * ℓ * p ^ ν)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (hg : g = (geomSumPoly F p (p ^ ν)) ^ t) (hkr : k + r ≤ p ^ (ν + 1)) :
    HasUniqueMdsEquationSolution p τ k r g := by
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop2
    omega
  have hγ_pos : 0 < 2 ^ j * ℓ := Nat.mul_pos (by positivity) hℓ_pos
  have h2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hp_odd)
  have hcop_γ : Nat.Coprime (2 ^ j * ℓ) p := (h2p.pow_left j).mul_left hcop_p
  rw [hg]
  exact gebr_hasUniqueMdsEquationSolution_of_le hp hp_odd hτ hγ_pos hcop_γ hkr

/-- **Theorem 2(i)** (`\label{theo:g(x)}`, Section III, lines 537–550 and 559–560):
Let $\tau = 2^j \ell p^\nu$ with $\gcd(\ell, 2) = \gcd(\ell, p) = 1$ and
$g(x) = \Phi_{p, p^\nu}(x)^t$ with $t \le 2^j$. If $k + r \le p^{\nu+1}$, then
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is $(n, k)$ recoverable
(`IsNKRecoverableGEBR p τ k r g`). -/
theorem gebr_power_gx_nkRecoverable_of_le [CommRing F] [CharP F 2]
    {p τ j ℓ ν t k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * ℓ * p ^ ν)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p) (ht : t ≤ 2 ^ j)
    (hg : g = (geomSumPoly F p (p ^ ν)) ^ t) (hkr : k + r ≤ p ^ (ν + 1)) :
    IsNKRecoverableGEBR p τ k r g := by
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop2
    omega
  have hγ_pos : 0 < 2 ^ j * ℓ := Nat.mul_pos (by positivity) hℓ_pos
  have h2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hp_odd)
  have hcop_γ : Nat.Coprime (2 ^ j * ℓ) p := (h2p.pow_left j).mul_left hcop_p
  have hg_dvd : g ∣ geomSumPoly F p τ := by
    rw [hg]
    exact geomSumPoly_pow_dvd_geomSumPoly hp.pos hτ hcop_p ht
  exact gebr_nkRecoverable_of_le hp hp_odd hτ hγ_pos hcop_γ hg_dvd hkr

/-- The explicit non-zero witness polynomial
$s(x) = \Phi_{2^j \ell, p^{\nu+1}}(x) (1 + x^{p^\nu})$ from the proof of Theorem 2(ii)
(`\label{theo:g(x)}`, Section III, lines 585–639) belongs to
$\mathcal{C}_{p\tau}(g(x), \tau, q, d)$ and satisfies
$(1 + x^{p^{\nu+1}}) s(x) \equiv 0 \pmod{1 + x^{p\tau}}$ whenever
$g(x) \mid \Phi_{p, p^\nu}(x)^{2^j - 1}$. -/
theorem theo_gx_witness_properties [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν : ℕ} {g : F[X]}
    (hp : p.Prime) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (hg_dvd : g ∣ (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1)) :
    let s : F[X] := geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1)) * (1 + X ^ (p ^ ν))
    s ≠ 0 ∧ MemColumnPolyCode p τ g s ∧ 1 + X ^ (p * τ) ∣ (1 + X ^ (p ^ (ν + 1))) * s := by
  dsimp only
  let s : F[X] := geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1)) * (1 + X ^ (p ^ ν))
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop2
    omega
  have hγ_pos : 0 < 2 ^ j * ℓ := Nat.mul_pos (by positivity) hℓ_pos
  have hdvd_s_one_add : 1 + X ^ (p * τ) ∣ (1 + X ^ (p ^ (ν + 1))) * s := by
    refine ⟨1 + X ^ (p ^ ν), ?_⟩
    dsimp [s]
    calc (1 + (X : F[X]) ^ (p ^ (ν + 1))) *
          (geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1)) * (1 + X ^ (p ^ ν)))
        = ((1 + X ^ (p ^ (ν + 1))) * geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1))) *
            (1 + X ^ (p ^ ν)) := by ring
      _ = (1 + X ^ (2 ^ j * ℓ * p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) := by
          rw [one_add_X_pow_mul_geomSumPoly]
      _ = (1 + X ^ (p * τ)) * (1 + X ^ (p ^ ν)) := by
          rw [hτ, show p * (2 ^ j * ℓ * p ^ ν) = 2 ^ j * ℓ * p ^ (ν + 1) by ring]
  have hdeg_geom :
      (geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1))).degree =
        (((2 ^ j * ℓ - 1) * p ^ (ν + 1) : ℕ) : WithBot ℕ) :=
    degree_geomSumPoly hγ_pos (pow_pos hp.pos (ν + 1))
  have hs_deg_eq :
      s.degree = (((2 ^ j * ℓ - 1) * p ^ (ν + 1) + p ^ ν : ℕ) : WithBot ℕ) := by
    dsimp [s]
    have hmonic : (1 + (X : F[X]) ^ (p ^ ν)).Monic := monic_one_add_X_pow (pow_pos hp.pos ν)
    rw [degree_mul' (by
      rw [hmonic.leadingCoeff, mul_one]
      intro hlead
      have hdeg_bot : (geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1))).degree = ⊥ :=
        degree_eq_bot.mpr (leadingCoeff_eq_zero.mp hlead)
      rw [hdeg_geom] at hdeg_bot
      exact WithBot.coe_ne_bot hdeg_bot)]
    rw [hdeg_geom, degree_one_add_X_pow (pow_pos hp.pos ν), ← Nat.cast_add]
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hbot : s.degree = ⊥ := by rw [hs0, degree_zero]
    rw [hs_deg_eq] at hbot
    exact WithBot.coe_ne_bot hbot
  have hs_deg_lt : s.degree < ((p * τ : ℕ) : WithBot ℕ) := by
    rw [hs_deg_eq, Nat.cast_lt, hτ]
    have hp_gt : p ^ ν < p ^ (ν + 1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos hp.pos ν) hp.one_lt
    calc (2 ^ j * ℓ - 1) * p ^ (ν + 1) + p ^ ν
        < (2 ^ j * ℓ - 1) * p ^ (ν + 1) + p ^ (ν + 1) := Nat.add_lt_add_left hp_gt _
      _ = (2 ^ j * ℓ - 1 + 1) * p ^ (ν + 1) := by ring
      _ = 2 ^ j * ℓ * p ^ (ν + 1) := by rw [Nat.sub_add_cancel hγ_pos]
      _ = p * (2 ^ j * ℓ * p ^ ν) := by ring
  rcases geomSumPoly_dvd_geomSumPoly_mul (F := F) (ν := ν) hp.pos hcop_p with ⟨Q, hQ⟩
  have hj_pow : 1 ≤ 2 ^ j := le_trans hj (Nat.le_of_lt Nat.lt_two_pow_self)
  have hj_add : (2 ^ j - 1) + 1 = 2 ^ j := Nat.sub_add_cancel hj_pow
  have hs_factor :
      s = (1 + X ^ τ) * (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1) * Q ^ (2 ^ j) := by
    have hmonic :
        ((1 + (X : F[X]) ^ (p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) ^ (2 ^ j - 1)).Monic :=
      (monic_one_add_X_pow (pow_pos hp.pos (ν + 1))).mul
        ((monic_one_add_X_pow (pow_pos hp.pos ν)).pow (2 ^ j - 1))
    refine eq_of_monic_mul_eq_left hmonic ?_
    have hlhs :
        ((1 + (X : F[X]) ^ (p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) ^ (2 ^ j - 1)) * s =
          (1 + X ^ (p * τ)) * (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
      dsimp [s]
      calc ((1 + (X : F[X]) ^ (p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) ^ (2 ^ j - 1)) *
            (geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1)) * (1 + X ^ (p ^ ν)))
          = ((1 + X ^ (p ^ (ν + 1))) * geomSumPoly F (2 ^ j * ℓ) (p ^ (ν + 1))) *
              ((1 + X ^ (p ^ ν)) ^ (2 ^ j - 1) * (1 + X ^ (p ^ ν))) := by ring
        _ = (1 + X ^ (2 ^ j * ℓ * p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
            rw [one_add_X_pow_mul_geomSumPoly, ← pow_succ, hj_add]
        _ = (1 + X ^ (p * τ)) * (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
            rw [hτ, show p * (2 ^ j * ℓ * p ^ ν) = 2 ^ j * ℓ * p ^ (ν + 1) by ring]
    have hrhs :
        ((1 + (X : F[X]) ^ (p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) ^ (2 ^ j - 1)) *
          ((1 + X ^ τ) * (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1) * Q ^ (2 ^ j)) =
          (1 + X ^ (p * τ)) * (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
      calc ((1 + (X : F[X]) ^ (p ^ (ν + 1))) * (1 + X ^ (p ^ ν)) ^ (2 ^ j - 1)) *
            ((1 + X ^ τ) * (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1) * Q ^ (2 ^ j))
          = (1 + X ^ τ) *
              (((1 + X ^ (p ^ ν)) * geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1) *
                (1 + X ^ (p ^ (ν + 1)))) * Q ^ (2 ^ j) := by
            rw [mul_pow]
            ring
        _ = (1 + X ^ τ) * (1 + X ^ (p ^ (ν + 1))) ^ (2 ^ j) * Q ^ (2 ^ j) := by
            rw [one_add_X_pow_mul_geomSumPoly, pow_succ', ← pow_succ, hj_add]
        _ = (1 + X ^ τ) * ((1 + X ^ (p ^ (ν + 1))) * Q) ^ (2 ^ j) := by
            rw [mul_assoc, ← mul_pow]
        _ = (1 + X ^ τ) * ((1 + X ^ (p ^ ν)) * (geomSumPoly F p (p ^ ν) * Q)) ^ (2 ^ j) := by
            rw [← mul_assoc (1 + X ^ (p ^ ν)), one_add_X_pow_mul_geomSumPoly, pow_succ']
        _ = (1 + X ^ τ) * (geomSumPoly F p (ℓ * p ^ ν)) ^ (2 ^ j) *
              (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
            rw [← hQ, mul_pow]
            ring
        _ = ((1 + X ^ τ) * geomSumPoly F p τ) * (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
            rw [geomSumPoly_pow_two_pow, ← mul_assoc (2 ^ j) ℓ, ← hτ]
        _ = (1 + X ^ (p * τ)) * (1 + X ^ (p ^ ν)) ^ (2 ^ j) := by
            rw [one_add_X_pow_mul_geomSumPoly]
    rw [hlhs, hrhs]
  have hs_dvd : (1 + X ^ τ) * g ∣ s := by
    have hdvd1 : (1 + X ^ τ) * g ∣ (1 + X ^ τ) * (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1) :=
      mul_dvd_mul_left (1 + X ^ τ) hg_dvd
    refine dvd_trans hdvd1 ⟨Q ^ (2 ^ j), hs_factor⟩
  exact ⟨hs_ne, memColumnPolyCode_iff.mpr ⟨hs_deg_lt, hs_dvd⟩, hdvd_s_one_add⟩

/-- **Theorem 2(ii)** (Eq. (3) form, Section III, lines 551–558 and 585–639):
Let $\tau = 2^j \ell p^\nu$ with $j \ge 1$, $\gcd(\ell, 2) = 1$, and $\gcd(\ell, p) = 1$, and
$g(x) = \Phi_{p, p^\nu}(x)^t$ with $t \le 2^j - 1$. If $k + r > p^{\nu+1}$, then
`¬ HasUniqueMdsEquationSolution p τ k r g`. -/
theorem gebr_power_gx_not_hasUniqueMdsEquationSolution_of_gt [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν t k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (ht : t ≤ 2 ^ j - 1) (hg : g = (geomSumPoly F p (p ^ ν)) ^ t)
    (hkr : p ^ (ν + 1) < k + r) :
    ¬ HasUniqueMdsEquationSolution p τ k r g := by
  intro hmds
  have hg_dvd : g ∣ (geomSumPoly F p (p ^ ν)) ^ (2 ^ j - 1) := by
    rw [hg]
    exact pow_dvd_pow _ ht
  rcases theo_gx_witness_properties hp hτ hj hcop2 hcop_p hg_dvd with ⟨hs_ne, hs_mem, hdvd_s⟩
  rw [hasUniqueMdsEquationSolution_iff] at hmds
  exact hs_ne (hmds (p ^ (ν + 1)) (Nat.one_le_pow (ν + 1) p hp.pos) (by omega) _ hs_mem hdvd_s)

/-- **Theorem 2(ii)** (`\label{theo:g(x)}`, Section III, lines 551–558 and 585–639):
For $r \ge 2$, $\tau = 2^j \ell p^\nu$ ($j \ge 1$, $\gcd(\ell, 2) = \gcd(\ell, p) = 1$),
$g(x) = \Phi_{p, p^\nu}(x)^t$ ($t \le 2^j - 1$), and $k + r > p^{\nu+1}$,
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is not $(n, k)$ recoverable
(`¬ IsNKRecoverableGEBR p τ k r g`). -/
theorem gebr_power_gx_not_nkRecoverable_of_gt [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν t k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (ht : t ≤ 2 ^ j - 1) (hg : g = (geomSumPoly F p (p ^ ν)) ^ t)
    (hr : 2 ≤ r) (hkr : p ^ (ν + 1) < k + r) :
    ¬ IsNKRecoverableGEBR p τ k r g :=
  fun hrec ↦
    gebr_power_gx_not_hasUniqueMdsEquationSolution_of_gt hp hτ hj hcop2 hcop_p ht hg hkr
      (hasUniqueMdsEquationSolution_of_isNKRecoverableGEBR hr hrec)

/-- **Theorem 2** (Eq. (3) form, Section III, lines 537–558): Combined
necessary and sufficient condition for `HasUniqueMdsEquationSolution p τ k r g` when
$\tau = 2^j \ell p^\nu$ and $g(x) = \Phi_{p, p^\nu}(x)^t$ ($t \le 2^j - 1$). -/
theorem theo_gx_mdsEquation [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν t k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (ht : t ≤ 2 ^ j - 1) (hg : g = (geomSumPoly F p (p ^ ν)) ^ t) :
    HasUniqueMdsEquationSolution p τ k r g ↔ k + r ≤ p ^ (ν + 1) := by
  constructor
  · intro hmds
    by_contra hnot
    exact gebr_power_gx_not_hasUniqueMdsEquationSolution_of_gt hp hτ hj hcop2 hcop_p ht hg
      (not_le.mp hnot) hmds
  · exact gebr_power_gx_hasUniqueMdsEquationSolution_of_le hp hp_odd hτ hcop2 hcop_p hg

/-- **Theorem 2** (`\label{theo:g(x)}`, Section III, lines 537–558): Combined necessary and
sufficient $(n, k)$ recoverability condition for $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ when
$\tau = 2^j \ell p^\nu$, $r \ge 2$, and $g(x) = \Phi_{p, p^\nu}(x)^t$ ($1 \le t \le 2^j - 1$). -/
theorem theo_gx [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ j ℓ ν t k r : ℕ} {g : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = 2 ^ j * ℓ * p ^ ν) (hj : 1 ≤ j)
    (hcop2 : Nat.Coprime ℓ 2) (hcop_p : Nat.Coprime ℓ p)
    (ht : t ≤ 2 ^ j - 1) (hg : g = (geomSumPoly F p (p ^ ν)) ^ t) (hr : 2 ≤ r) :
    IsNKRecoverableGEBR p τ k r g ↔ k + r ≤ p ^ (ν + 1) := by
  constructor
  · intro hrec
    by_contra hnot
    exact gebr_power_gx_not_nkRecoverable_of_gt hp hτ hj hcop2 hcop_p ht hg hr
      (not_le.mp hnot) hrec
  · exact gebr_power_gx_nkRecoverable_of_le hp hp_odd hτ hcop2 hcop_p
      (le_trans ht (Nat.sub_le _ _)) hg

/-- **Example 2** (`\label{exm:g(x)}`, Section III, lines 641–654): For $p = 5, j = 1, \ell = 1,
\nu = 1, t = 1$ ($\tau = 10, m = 50, g(x) = 1 + x^5 + x^{10} + x^{15} + x^{20}$), the code
$\textsf{GEBR}(5, 10, k, r, q, g(x))$ satisfies Eq. (3) and is $(n, k)$ recoverable whenever
$k + r \le 25$. -/
theorem example2_recoverable_of_le [CommRing F] [CharP F 2] {k r : ℕ} (hkr : k + r ≤ 25) :
    HasUniqueMdsEquationSolution 5 10 k r (geomSumPoly F 5 5) ∧
      IsNKRecoverableGEBR 5 10 k r (geomSumPoly F 5 5) :=
  ⟨gebr_power_gx_hasUniqueMdsEquationSolution_of_le (j := 1) (ℓ := 1) (ν := 1) (t := 1)
    Nat.prime_five ⟨2, by ring⟩ (by decide) (by decide) (by decide) (pow_one _).symm hkr,
   gebr_power_gx_nkRecoverable_of_le (j := 1) (ℓ := 1) (ν := 1) (t := 1)
    Nat.prime_five ⟨2, by ring⟩ (by decide) (by decide) (by decide) (by decide)
    (pow_one _).symm hkr⟩

/-- **Example 2** (`\label{exm:g(x)}`, Section III, lines 656–664): For $p = 5, \tau = 10,
m = 50, g(x) = 1 + x^5 + x^{10} + x^{15} + x^{20}$, the explicit witness
$s(x) = (1 + x^{25})(1 + x^5) \ne 0$ belongs to
$\mathcal{C}_{50}(1 + x^5 + x^{10} + x^{15} + x^{20}, 10, q, d)$ and satisfies
$(1 + x^{25}) s(x) \equiv 0 \pmod{1 + x^{50}}$, so the code is not $(n, k)$ recoverable when
$k + r > 25$ (and $r \ge 2$). -/
theorem example2_not_recoverable_of_gt [CommRing F] [CharP F 2] [Nontrivial F]
    {k r : ℕ} (hkr : 25 < k + r) :
    let s : F[X] := (1 + X ^ 25) * (1 + X ^ 5)
    s ≠ 0 ∧ MemColumnPolyCode 5 10 (geomSumPoly F 5 5) s ∧
      1 + X ^ 50 ∣ (1 + X ^ 25) * s ∧
      ¬ HasUniqueMdsEquationSolution 5 10 k r (geomSumPoly F 5 5) ∧
      (2 ≤ r → ¬ IsNKRecoverableGEBR 5 10 k r (geomSumPoly F 5 5)) := by
  dsimp only
  have hw := theo_gx_witness_properties (F := F) (p := 5) (τ := 10) (j := 1) (ℓ := 1) (ν := 1)
    (g := geomSumPoly F 5 5) Nat.prime_five (by decide) (by decide) (by decide) (by decide)
    (by simp)
  have hgeom2 : geomSumPoly F (2 ^ 1 * 1) (5 ^ (1 + 1)) = 1 + X ^ 25 := by
    rw [geomSumPoly_def]
    simp [Finset.sum_range_succ]
  rw [hgeom2] at hw
  exact ⟨hw.1, hw.2.1, hw.2.2,
    gebr_power_gx_not_hasUniqueMdsEquationSolution_of_gt (j := 1) (ℓ := 1) (ν := 1) (t := 1)
      Nat.prime_five (by decide) (by decide) (by decide) (by decide) (by decide)
      (pow_one _).symm hkr,
    fun hr ↦ gebr_power_gx_not_nkRecoverable_of_gt (j := 1) (ℓ := 1) (ν := 1) (t := 1)
      Nat.prime_five (by decide) (by decide) (by decide) (by decide) (by decide)
      (pow_one _).symm hr hkr⟩

end Papers.arxiv_2209_05640

end
