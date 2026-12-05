module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriyan Bilyk, Javad Doliskani, Zhiyong
   Gong, "Cryptanalysis of Three Quantum Money Schemes", arXiv:2205.10488,
   https://arxiv.org/abs/2205.10488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10488.BrandtHecke
public import CslibFrontier.Computability.Circuit.Quantum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Section 5 (Part 2): Eichler Theta Pairing, Lemma 5.2, and Quantum State Preparation

This module completes the formalization of Section 5 (`main.tex:715-834`) of Bilyk, Doliskani,
and Gong (`arXiv:2205.10488`):

* **Eichler–Brandt theta pairing and Lemma 5.2 (`main.tex:724-787`)**: `brandtTheta`,
  `brandtTheta_hecke_prime`, `brandtTheta_hecke_equivariant` (`thm:eichler-basis` equivariance),
  `lemma_eigen_coeff_hecke`, `lemma_eigen_coeff_ne_zero_iff` (`lem:eigen-coeff`),
  `normalized_brandtTheta_coeffs`, `eigen_lin_sys`, `eigen_lin_sys_of_unitCount_two`,
  `pureState_normalized_alpha_eq_phi`, and the non-degenerate level-11 witness & `w_k = 4`
  counterexample (`witnessBrandtHeckeLevel11`, `witness_and_counterexample_unitCount_four`).
* **Main Theorem (`main.tex:803-833`, solving Problem `prb:init-state`)**: `squarefreeProd`,
  `eigenvalue_squarefreeProd`, `sum_sq_eigenCoeff_eq_prod`, `singleQubitEigenState`,
  `eigenCoeffState`, `eigenCoeffState_eq_productQubitState`, the explicit `s`-gate
  `Cslib.Quantum.Circuit` `eigenPrepCircuit` (`eigenPrepCircuit_length`,
  `eigenPrepCircuit_run_zero`), `singleQubitEigenState_traceNorm_eq`,
  `theorem_eigenState_prep_traceNorm`, `theorem_eigenState_prep_traceDistance`,
  `theorem_brandt_eigenform_state_prep`, and `counterexample_line825_factor_two`.
-/

public section

namespace Papers.arxiv_2205_10488

open Matrix Finset Cslib.Quantum PowerSeries
open scoped BigOperators

/-! ### Eichler–Brandt theta pairing, Lemma 5.2, and linear system (`main.tex:724-787`) -/

section EichlerThetaAndLemma

/-- The bilinear Eichler–Brandt theta pairing `Θ : M_ℂ × M_ℂ → ℂ⟦q⟧` (`main.tex:724-727`),
extending `Θ([I_i], [I_j]) = 1 + 2 ∑_{n ≥ 1} ⟨T_n [I_i], [I_j]⟩_w q^n` bilinearly. -/
noncomputable def brandtTheta {p d : ℕ} (B : BrandtHeckeModule p d) :
    (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun u :=
    { toFun := fun v ↦ PowerSeries.mk fun n ↦
        match n with
        | 0 => (∑ i : Fin d, u i) * (∑ j : Fin d, v j)
        | m + 1 =>
            2 * ∑ i : Fin d, u i * brandtInner B.unitCount (B.hecke (m + 1) (Pi.single i 1)) v
      map_add' := fun v₁ v₂ ↦ by
        ext n
        cases n with
        | zero => simp [Finset.sum_add_distrib, mul_add]
        | succ m =>
          simp only [PowerSeries.coeff_mk, map_add, brandtInner_add_right, mul_add,
            Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext n
        cases n with
        | zero =>
          simp only [PowerSeries.coeff_mk, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum]
          ring
        | succ m =>
          simp only [PowerSeries.coeff_mk, map_smul, brandtInner_smul_right, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    ext n
    cases n with
    | zero =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        PowerSeries.coeff_mk, Pi.add_apply, Finset.sum_add_distrib, add_mul]
    | succ m =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        PowerSeries.coeff_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    apply LinearMap.ext; intro v
    ext n
    cases n with
    | zero =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        PowerSeries.coeff_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
      ring
    | succ m =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        PowerSeries.coeff_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Equation `equ:theta-expand` (`main.tex:744-749`):
`Θ([I_k], φ) = ∑_j φ_j + 2 ∑_{n ≥ 1} ⟨T_n [I_k], φ⟩_w q^n`. -/
theorem coeff_zero_brandtTheta_basis {p d : ℕ} (B : BrandtHeckeModule p d) (k : Fin d)
    (φ : Fin d → ℂ) :
    (brandtTheta B (Pi.single k 1) φ).coeff 0 = ∑ j : Fin d, φ j := by
  simp [brandtTheta]

theorem coeff_succ_brandtTheta_basis {p d : ℕ} (B : BrandtHeckeModule p d) (k : Fin d)
    (φ : Fin d → ℂ) (m : ℕ) :
    (brandtTheta B (Pi.single k 1) φ).coeff (m + 1) =
      2 * brandtInner B.unitCount (B.hecke (m + 1) (Pi.single k 1)) φ := by
  simp only [brandtTheta, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Hecke equivariance of the Eichler–Brandt pairing (`thm:eichler-basis`, `main.tex:732`)**:
for any prime `ℓ ∤ p` and any `u, v ∈ M_ℂ`,
`T_ℓ(Θ(u, v)) = Θ(u, T_ℓ v)`. -/
theorem brandtTheta_hecke_prime {p d : ℕ} (B : BrandtHeckeModule p d) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : Nat.Coprime ℓ p) (u v : Fin d → ℂ) :
    heckePowerSeriesOp 2 p ℓ (brandtTheta B u v) = brandtTheta B u (B.hecke ℓ v) := by
  have hbasis : ∀ k : Fin d,
      heckePowerSeriesOp 2 p ℓ (brandtTheta B (Pi.single k 1) v) =
        brandtTheta B (Pi.single k 1) (B.hecke ℓ v) := by
    intro k
    ext m
    rw [coeff_heckePowerSeriesOp_prime 2 p hℓ hℓp]
    cases m with
    | zero =>
      simp only [dvd_zero, ↓reduceIte, zero_mul, Nat.zero_div, show 2 - 1 = 1 from rfl, pow_one,
        coeff_zero_brandtTheta_basis]
      have hsum : ∑ j : Fin d, (B.hecke ℓ v) j = (sigmaPrime p ℓ : ℂ) * ∑ j : Fin d, v j := by
        rw [← brandtInner_eisenstein_eq_sum B.unitCount_pos, ← B.hecke_hermitian,
          B.hecke_eisenstein ℓ hℓ.one_lt.le, brandtInner_smul_left,
          brandtInner_eisenstein_eq_sum B.unitCount_pos v]
        simp
      rw [hsum, sigmaPrime_prime hℓ hℓp]
      push_cast
      ring
    | succ r =>
      set n := r + 1
      have hn : 1 ≤ n := Nat.succ_pos r
      have hnℓ : 1 ≤ n * ℓ := Nat.mul_pos hn hℓ.pos
      have hcoeff_mul :
          (brandtTheta B (Pi.single k 1) v).coeff (n * ℓ) =
            2 * brandtInner B.unitCount (B.hecke (n * ℓ) (Pi.single k 1)) v := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n * ℓ ≠ 0)
        rw [ht, coeff_succ_brandtTheta_basis]
      rw [coeff_succ_brandtTheta_basis, hcoeff_mul]
      by_cases hdiv : ℓ ∣ n
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hdiv hc, show 2 - 1 = 1 from rfl, pow_one]
        set e := n.factorization ℓ
        have he_ge : 1 ≤ e :=
          (hℓ.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by rwa [pow_one] : ℓ ^ 1 ∣ n)
        have hord : ℓ ^ e ∣ n := Nat.ordProj_dvd n ℓ
        obtain ⟨q, hq⟩ := hord
        have hq_not : ¬ ℓ ∣ q := by
          intro hd
          have hpow : ℓ ^ (e + 1) ∣ n := by
            rw [hq, pow_succ]
            obtain ⟨u, rfl⟩ := hd
            exact ⟨u, by ring⟩
          have hle := (hℓ.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpow
          omega
        have hcop_q : Nat.Coprime (ℓ ^ e) q :=
          (hℓ.coprime_iff_not_dvd.mpr hq_not).pow_left e
        have hcop_q_succ : Nat.Coprime (ℓ ^ (e + 1)) q :=
          (hℓ.coprime_iff_not_dvd.mpr hq_not).pow_left (e + 1)
        have hcop_q_pred : Nat.Coprime (ℓ ^ (e - 1)) q :=
          (hℓ.coprime_iff_not_dvd.mpr hq_not).pow_left (e - 1)
        have hn_div : n / ℓ = ℓ ^ (e - 1) * q := by
          have hpow : ℓ ^ e = ℓ * ℓ ^ (e - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel he_ge, pow_succ']
          rw [hq, hpow, mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos]
        have hn_div_pos : 1 ≤ n / ℓ := by
          have hqpos : 0 < q := by
            by_contra hq0
            have hq0' : q = 0 := by omega
            rw [hq0', mul_zero] at hq
            omega
          rw [hn_div]
          exact Nat.mul_pos (pow_pos hℓ.pos _) hqpos
        have hcoeff_div :
            (brandtTheta B (Pi.single k 1) v).coeff (n / ℓ) =
              2 * brandtInner B.unitCount (B.hecke (n / ℓ) (Pi.single k 1)) v := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n / ℓ ≠ 0)
          rw [ht, coeff_succ_brandtTheta_basis]
        rw [hcoeff_div]
        have hrec := B.hecke_prime_pow hℓ hℓp he_ge
        have hmul_eq : n * ℓ = ℓ ^ (e + 1) * q := by
          rw [hq, pow_succ]; ring
        rw [hmul_eq, hn_div, B.hecke_mul hcop_q_succ, B.hecke_mul hcop_q_pred, hrec]
        have hhq : B.hecke n (Pi.single k 1) = B.hecke (ℓ ^ e) (B.hecke q (Pi.single k 1)) := by
          rw [hq, B.hecke_mul hcop_q]; rfl
        rw [← B.hecke_hermitian ℓ (B.hecke n (Pi.single k 1)) v, hhq]
        have hcomm : B.hecke ℓ (B.hecke (ℓ ^ e) (B.hecke q (Pi.single k 1))) =
            (B.hecke (ℓ ^ e)).comp (B.hecke ℓ) (B.hecke q (Pi.single k 1)) := by
          have hcomm_op : ∀ t : ℕ, (B.hecke ℓ).comp (B.hecke (ℓ ^ t)) =
              (B.hecke (ℓ ^ t)).comp (B.hecke ℓ) := fun t ↦ by
            induction t using Nat.strong_induction_on with
            | ind t ih =>
              cases t with
              | zero => simp [B.hecke_one]
              | succ s =>
                cases s with
                | zero => simp
                | succ s' =>
                  rw [B.hecke_prime_pow hℓ hℓp (Nat.succ_pos s')]
                  have ih1 := ih (s' + 1) (by omega)
                  have ih2 := ih s' (by omega)
                  apply LinearMap.ext; intro w
                  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                    map_sub, map_smul, show s' + 1 - 1 = s' from rfl]
                  have hstep1 := LinearMap.congr_fun ih1 (B.hecke ℓ w)
                  have hstep2 := LinearMap.congr_fun ih2 w
                  simp only [LinearMap.comp_apply] at hstep1 hstep2
                  rw [hstep1, hstep2]
          exact LinearMap.congr_fun (hcomm_op e) (B.hecke q (Pi.single k 1))
        rw [hcomm]
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply]
        have hlin :
            brandtInner B.unitCount
              ((B.hecke (ℓ ^ e)) (B.hecke ℓ (B.hecke q (Pi.single k 1))) -
                (ℓ : ℂ) • (B.hecke (ℓ ^ (e - 1))) (B.hecke q (Pi.single k 1))) v =
            brandtInner B.unitCount
              ((B.hecke (ℓ ^ e)) (B.hecke ℓ (B.hecke q (Pi.single k 1)))) v -
              (ℓ : ℂ) * brandtInner B.unitCount
                ((B.hecke (ℓ ^ (e - 1))) (B.hecke q (Pi.single k 1))) v := by
          rw [brandtInner_sub_left, brandtInner_smul_left]
          simp
        rw [hlin]
        ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hdiv]
        have hcop : Nat.Coprime ℓ n := hℓ.coprime_iff_not_dvd.mpr hdiv
        rw [mul_comm n ℓ, B.hecke_mul hcop, LinearMap.comp_apply, B.hecke_hermitian ℓ]
  have hu : u = ∑ k : Fin d, u k • Pi.single k (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hbasis k]

/-- **Hecke equivariance for all `n ≥ 1` coprime to `p` (`thm:eichler-basis`, `main.tex:732`)**:
`T_n(Θ(u, v)) = Θ(u, T_n v)`. -/
theorem brandtTheta_hecke_equivariant {p d : ℕ} (B : BrandtHeckeModule p d) :
    ∀ {n : ℕ}, 1 ≤ n → Nat.Coprime n p → ∀ (u v : Fin d → ℂ),
      heckePowerSeriesOp 2 p n (brandtTheta B u v) = brandtTheta B u (B.hecke n v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnp u v
    by_cases hn1 : n = 1
    · subst hn1; simp [heckePowerSeriesOp_one, B.hecke_one]
    · have hgt : 1 < n := by omega
      let ℓ := n.minFac
      have hℓ : ℓ.Prime := Nat.minFac_prime hn1
      have hℓ_dvd : ℓ ∣ n := Nat.minFac_dvd n
      have hℓp : Nat.Coprime ℓ p := hnp.coprime_dvd_left hℓ_dvd
      set e := n.factorization ℓ
      have he_ge : 1 ≤ e :=
        (hℓ.pow_dvd_iff_le_factorization (by omega)).mp (by rwa [pow_one] : ℓ ^ 1 ∣ n)
      have hord : ℓ ^ e ∣ n := Nat.ordProj_dvd n ℓ
      obtain ⟨q, hq⟩ := hord
      have hq_not : ¬ ℓ ∣ q := by
        intro hd
        have hpow : ℓ ^ (e + 1) ∣ n := by
          rw [hq, pow_succ]; obtain ⟨w, rfl⟩ := hd; exact ⟨w, by ring⟩
        have hle := (hℓ.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hcop_q : Nat.Coprime (ℓ ^ e) q := (hℓ.coprime_iff_not_dvd.mpr hq_not).pow_left e
      have hqp : Nat.Coprime q p := hnp.coprime_dvd_left ⟨ℓ ^ e, by rw [hq, mul_comm]⟩
      by_cases hq1 : q = 1
      · rw [hq1, mul_one] at hq
        obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
        rw [hr_eq] at hq
        cases r with
        | zero =>
          rw [hq, pow_one]
          exact brandtTheta_hecke_prime B hℓ hℓp u v
        | succ r' =>
          have hr : 1 ≤ r' + 1 := Nat.succ_pos r'
          have hpow_lt1 : ℓ ^ (r' + 1) < n := by
            rw [hq]; exact Nat.pow_lt_pow_right hℓ.one_lt (by omega)
          have hpow_lt2 : ℓ ^ r' < n := by
            rw [hq]; exact Nat.pow_lt_pow_right hℓ.one_lt (by omega)
          rw [hq, heckePowerSeriesOp_prime_pow 2 p hℓ hℓp hr, B.hecke_prime_pow hℓ hℓp hr]
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            show 2 - 1 = 1 from rfl, pow_one, show r' + 1 - 1 = r' from rfl, map_sub, map_smul]
          rw [brandtTheta_hecke_prime B hℓ hℓp u v,
            ih (ℓ ^ (r' + 1)) hpow_lt1 (Nat.one_le_pow _ _ hℓ.pos) (hℓp.pow_left _),
            ih (ℓ ^ r') hpow_lt2 (Nat.one_le_pow _ _ hℓ.pos) (hℓp.pow_left _)]
      · have hle_lt : ℓ ^ e < n := by
          have hq_gt : 1 < q := by omega
          calc ℓ ^ e = ℓ ^ e * 1 := (mul_one _).symm
            _ < ℓ ^ e * q := Nat.mul_lt_mul_of_pos_left hq_gt (pow_pos hℓ.pos e)
            _ = n := hq.symm
        have hq_lt : q < n := by
          have hpow_gt : 1 < ℓ ^ e := one_lt_pow₀ hℓ.one_lt (by omega)
          calc q = 1 * q := (one_mul _).symm
            _ < ℓ ^ e * q := Nat.mul_lt_mul_of_pos_right hpow_gt (by omega)
            _ = n := hq.symm
        rw [hq, heckePowerSeriesOp_mul 2 p hcop_q, B.hecke_mul hcop_q, LinearMap.comp_apply,
          LinearMap.comp_apply, ih q hq_lt hq_pos hqp,
          ih (ℓ ^ e) hle_lt (Nat.one_le_pow _ _ hℓ.pos) (hℓp.pow_left _)]

/-- **Lemma 5.2, Part 1 (`\label{lem:eigen-coeff}`, `main.tex:736-742`)**: if `φ` is a Hecke
eigenform in `M_ℂ` (`T_n φ = λ_n φ`), then for every `1 ≤ k ≤ d`, `Θ([I_k], φ)` is a Hecke
eigenfunction with the same eigenvalues `λ_n`. -/
theorem lemma_eigen_coeff_hecke {p d : ℕ} (B : BrandtHeckeModule p d) {φ : Fin d → ℂ}
    {lam : ℕ → ℂ} (heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = lam n • φ) (k : Fin d)
    {n : ℕ} (hn : 1 ≤ n) (hnp : Nat.Coprime n p) :
    heckePowerSeriesOp 2 p n (brandtTheta B (Pi.single k 1) φ) =
      lam n • brandtTheta B (Pi.single k 1) φ := by
  rw [brandtTheta_hecke_equivariant B hn hnp, heig n hn, map_smul]

/-- **Lemma 5.2, Part 2 (`\label{lem:eigen-coeff}`, `main.tex:736-757`)**: for an eigenform
`φ = ∑_j α_j [I_j]` (either a cuspform `∑_j α_j = 0` or a nonzero multiple of the Eisenstein
eigenform `φ_E`), `Θ([I_k], φ) ≠ 0 ↔ α_k ≠ 0`. -/
theorem lemma_eigen_coeff_ne_zero_iff {p d : ℕ} (B : BrandtHeckeModule p d) {φ : Fin d → ℂ}
    {lam : ℕ → ℂ} (heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = lam n • φ)
    (hform : (∑ j : Fin d, φ j = 0) ∨ ∃ c : ℂ, c ≠ 0 ∧ φ = c • eisensteinForm B.unitCount)
    (k : Fin d) :
    brandtTheta B (Pi.single k 1) φ ≠ 0 ↔ φ k ≠ 0 := by
  have hwne : (B.unitCount k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (B.unitCount_pos k).ne'
  have hcoeff1 : (brandtTheta B (Pi.single k 1) φ).coeff 1 = (B.unitCount k : ℂ) * φ k := by
    rw [coeff_succ_brandtTheta_basis B k φ 0, B.hecke_one, LinearMap.id_apply,
      brandtInner_basis_right]
    ring
  constructor
  · intro hne hφk
    apply hne
    rcases hform with hcusp | ⟨c, hc, rfl⟩
    · ext n
      cases n with
      | zero =>
        rw [coeff_zero_brandtTheta_basis, hcusp, map_zero]
      | succ m =>
        rw [coeff_succ_brandtTheta_basis, B.hecke_hermitian, heig (m + 1) (Nat.succ_pos m),
          brandtInner_smul_right, brandtInner_basis_right, hφk]
        simp
    · exfalso
      have hk : c * (2 / (B.unitCount k : ℂ)) = 0 := by
        simpa [eisensteinForm_apply] using hφk
      have hdiv : (2 : ℂ) / (B.unitCount k : ℂ) ≠ 0 := div_ne_zero two_ne_zero hwne
      exact hc ((mul_eq_zero.mp hk).resolve_right hdiv)
  · intro hφk hzero
    have h1 := congrArg (PowerSeries.coeff 1) hzero
    rw [hcoeff1, map_zero] at h1
    exact hφk ((mul_eq_zero.mp h1).resolve_left hwne)

/-- Normalized modular eigenform `f = (w_k α_k)⁻¹ Θ([I_k], φ)` (`main.tex:767-772`) for a cusp
eigenform `φ` with `α_k ≠ 0`: satisfies `a₀(f) = 0`, `a₁(f) = 1`, and `a_n(f) = λ_n`. -/
theorem normalized_brandtTheta_coeffs {p d : ℕ} (B : BrandtHeckeModule p d) {φ : Fin d → ℂ}
    {lam : ℕ → ℂ} (heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = lam n • φ)
    (hcusp : ∑ j : Fin d, φ j = 0) {k : Fin d} (hφk : φ k ≠ 0) :
    let f : PowerSeries ℂ :=
      (((B.unitCount k : ℂ) * φ k)⁻¹) • brandtTheta B (Pi.single k 1) φ
    f.coeff 0 = 0 ∧ f.coeff 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → f.coeff n = lam n := by
  intro f
  have hwne : (B.unitCount k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (B.unitCount_pos k).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [f, coeff_zero_brandtTheta_basis, hcusp]
  · simp only [f, map_smul, smul_eq_mul, coeff_succ_brandtTheta_basis B k φ 0, B.hecke_one,
      LinearMap.id_apply, brandtInner_basis_right]
    field_simp [hwne, hφk]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [f, map_smul, smul_eq_mul, coeff_succ_brandtTheta_basis, B.hecke_hermitian,
      heig (m + 1) hn, brandtInner_smul_right, brandtInner_basis_right]
    field_simp [hwne, hφk]

/-- **Linear system reduction (`equ:eigen-equ-lin`, `equ:lin-sys`, `main.tex:773-782`)**:
for the matrix `A_{i, j} = ⟨T_{n_i} [I_k], [I_j]⟩_w` and unknown vector `α_j = φ_j / φ_k`,
`(A α)_i = (w_k / 2) λ_{n_i}` (which equals `λ_{n_i}` when `w_k = 2`). -/
theorem eigen_lin_sys {p d : ℕ} (B : BrandtHeckeModule p d) {φ : Fin d → ℂ} {lam : ℕ → ℂ}
    (heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = lam n • φ) {k : Fin d} (hφk : φ k ≠ 0)
    (ns : Fin d → ℕ) (hns : ∀ i : Fin d, 1 ≤ ns i) :
    let A : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j ↦ brandtInner B.unitCount (B.hecke (ns i) (Pi.single k 1)) (Pi.single j 1)
    let α : Fin d → ℂ := fun j ↦ φ j / φ k
    ∀ i : Fin d, (A *ᵥ α) i = ((B.unitCount k : ℂ) / 2) * lam (ns i) := by
  intro A α i
  have hsum_phi : φ = ∑ j : Fin d, φ j • Pi.single j (1 : ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  have hinner :
      ∑ j : Fin d, brandtInner B.unitCount (B.hecke (ns i) (Pi.single k 1)) (Pi.single j 1) *
          (φ j / φ k) =
      (φ k)⁻¹ * brandtInner B.unitCount (B.hecke (ns i) (Pi.single k 1)) φ := by
    have hlin :
        brandtInner B.unitCount (B.hecke (ns i) (Pi.single k 1)) φ =
          ∑ j : Fin d, φ j *
            brandtInner B.unitCount (B.hecke (ns i) (Pi.single k 1)) (Pi.single j 1) := by
      conv_lhs => rw [hsum_phi]
      clear hsum_phi
      have hgen : ∀ (s : Finset (Fin d)) (u : Fin d → ℂ),
          brandtInner B.unitCount u (∑ j ∈ s, φ j • Pi.single j (1 : ℂ)) =
            ∑ j ∈ s, φ j * brandtInner B.unitCount u (Pi.single j 1) := by
        intro s u
        classical
        induction s using Finset.induction with
        | empty => simp [brandtInner_zero_right]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, brandtInner_add_right, brandtInner_smul_right, ih,
            Finset.sum_insert ha]
      exact hgen Finset.univ _
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ∑ j : Fin d, A i j * α j = _
  simp only [A, Matrix.of_apply, α]
  rw [hinner, B.hecke_hermitian, heig (ns i) (hns i), brandtInner_smul_right,
    brandtInner_basis_right]
  field_simp [hφk]

/-- When `w_k = 2`, the linear system `A α = a` (`equ:lin-sys`, `main.tex:780`) holds with
coefficient `1`. -/
theorem eigen_lin_sys_of_unitCount_two {p d : ℕ} (B : BrandtHeckeModule p d) {φ : Fin d → ℂ}
    {lam : ℕ → ℂ} (heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = lam n • φ) {k : Fin d} (hφk : φ k ≠ 0)
    (hwk : B.unitCount k = 2) (ns : Fin d → ℕ) (hns : ∀ i : Fin d, 1 ≤ ns i) :
    let A : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j ↦ brandtInner B.unitCount (B.hecke (ns i) (Pi.single k 1)) (Pi.single j 1)
    let α : Fin d → ℂ := fun j ↦ φ j / φ k
    ∀ i : Fin d, (A *ᵥ α) i = lam (ns i) := by
  intro A α i
  have h := eigen_lin_sys B heig hφk ns hns i
  simpa [hwk] using h

/-- The normalized state `|α⟩` obtained from `α_j = φ_j / φ_k` represents the exact same pure
quantum state (density operator) as `|φ⟩` (`main.tex:785`). -/
theorem pureState_normalized_alpha_eq_phi {d : ℕ} (φ : EuclideanSpace ℂ (Fin d))
    {k : Fin d} (hφk : φ.ofLp k ≠ 0) :
    let α : EuclideanSpace ℂ (Fin d) := (φ.ofLp k)⁻¹ • φ
    pureState (((‖α‖⁻¹ : ℝ) : ℂ) • α) = pureState (((‖φ‖⁻¹ : ℝ) : ℂ) • φ) := by
  intro α
  have hnorm_α : ‖α‖ = ‖φ.ofLp k‖⁻¹ * ‖φ‖ := by
    simp [α, norm_smul]
  set c : ℂ := (‖φ.ofLp k‖ : ℂ) * (φ.ofLp k)⁻¹
  have hrel : (((‖α‖⁻¹ : ℝ) : ℂ) • α) = c • ((((‖φ‖⁻¹ : ℝ) : ℂ) • φ)) := by
    simp only [α, c, hnorm_α, mul_inv, inv_inv, smul_smul]
    congr 1
    push_cast
    ring
  have hc1 : c * star c = 1 := by
    have hnorm : ‖c‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_inv,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hφk)]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  rw [hrel]
  ext i j
  simp only [pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    c * ((‖φ‖⁻¹ : ℝ) * φ.ofLp i) * (star (φ.ofLp j) * star ((‖φ‖⁻¹ : ℝ) : ℂ) * star c)
      = (c * star c) *
          ((‖φ‖⁻¹ : ℝ) * φ.ofLp i * (star (φ.ofLp j) * star ((‖φ‖⁻¹ : ℝ) : ℂ))) := by ring
    _ = (‖φ‖⁻¹ : ℝ) * φ.ofLp i * (star (φ.ofLp j) * star ((‖φ‖⁻¹ : ℝ) : ℂ)) := by
          rw [hc1, one_mul]

/-- Signed divisor sum `(-1)^{Ω(n)} σ'(n)` used as the explicit cusp-eigenvalue family in the
level-11 Brandt–Hecke module witness. -/
noncomputable def signedSigmaPrime (p n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (n.factorization.sum fun _ e ↦ e)) * (sigmaPrime p n : ℂ)

theorem signedSigmaPrime_one (p : ℕ) : signedSigmaPrime p 1 = 1 := by
  simp [signedSigmaPrime, sigmaPrime_one]

theorem signedSigmaPrime_mul (p : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    signedSigmaPrime p (m * n) = signedSigmaPrime p m * signedSigmaPrime p n := by
  by_cases hm0 : m = 0
  · subst hm0; simp [signedSigmaPrime, sigmaPrime_zero]
  · by_cases hn0 : n = 0
    · subst hn0; simp [signedSigmaPrime, sigmaPrime_zero]
    · have hsum : ((m * n).factorization.sum fun _ e ↦ e) =
          (m.factorization.sum fun _ e ↦ e) + (n.factorization.sum fun _ e ↦ e) := by
        rw [Nat.factorization_mul hm0 hn0]
        exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      simp only [signedSigmaPrime, hsum, pow_add, sigmaPrime_mul p hmn, Nat.cast_mul]
      ring

theorem signedSigmaPrime_prime_pow_rec {p ℓ r : ℕ} (hℓ : ℓ.Prime)
    (hℓp : Nat.Coprime ℓ p) (hr : 1 ≤ r) :
    signedSigmaPrime p (ℓ ^ (r + 1)) =
      signedSigmaPrime p (ℓ ^ r) * signedSigmaPrime p ℓ -
        (ℓ : ℂ) * signedSigmaPrime p (ℓ ^ (r - 1)) := by
  have hsum_pow : ∀ t : ℕ, ((ℓ ^ t).factorization.sum fun _ e ↦ e) = t := fun t ↦ by
    rw [hℓ.factorization_pow, Finsupp.sum_single_index rfl]
  have hsum_one : (ℓ.factorization.sum fun _ e ↦ e) = 1 := by
    simpa using hsum_pow 1
  simp only [signedSigmaPrime, hsum_pow, hsum_one]
  have hrec := sigmaPrime_prime_pow_rec hℓ hℓp hr
  have hpow1 : (-1 : ℂ) ^ (r + 1) = (-1 : ℂ) ^ r * (-1 : ℂ) ^ 1 := by rw [pow_add]
  have hpow2 : (-1 : ℂ) ^ (r + 1) = (-1 : ℂ) ^ (r - 1) := by
    have he : r + 1 = (r - 1) + 2 := by omega
    rw [he, pow_add]; norm_num
  rw [hrec]
  linear_combination (sigmaPrime p (ℓ ^ r) : ℂ) * (sigmaPrime p ℓ : ℂ) * hpow1 -
    (ℓ : ℂ) * (sigmaPrime p (ℓ ^ (r - 1)) : ℂ) * hpow2

/-- Explicit `d = 2, p = 11` Brandt–Hecke module witness (`w = (6, 4)`). -/
noncomputable def witnessBrandtHeckeLevel11 : BrandtHeckeModule 11 2 where
  unitCount := ![6, 4]
  unitCount_pos i := by fin_cases i <;> decide
  hecke n :=
    { toFun := fun v ↦
        let sE := (6 : ℂ) / 5 * (v 0 + v 1)
        let sC := (3 * v 0 - 2 * v 1) / 5
        fun i ↦
          match i with
          | 0 => (sigmaPrime 11 n : ℂ) * (sE / 3) + signedSigmaPrime 11 n * sC
          | 1 => (sigmaPrime 11 n : ℂ) * (sE / 2) - signedSigmaPrime 11 n * sC
      map_add' := fun v₁ v₂ ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  hecke_one := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;> simp [sigmaPrime_one, signedSigmaPrime_one] <;> ring
  hecke_hermitian n u v := by
    rw [brandtInner_eq_sum, brandtInner_eq_sum]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def]
    have hconj_s : (starRingEnd ℂ) (signedSigmaPrime 11 n) = signedSigmaPrime 11 n := by
      simp [signedSigmaPrime]
    simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_natCast, Complex.conj_ofNat,
      hconj_s]
    ring
  hecke_mul {m n} hmn := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        sigmaPrime_mul 11 hmn, signedSigmaPrime_mul 11 hmn, Nat.cast_mul] <;>
      ring
  hecke_prime_pow {ℓ r} hℓ hℓp hr := by
    apply LinearMap.ext; intro v; ext i
    have h1 := sigmaPrime_prime_pow_rec hℓ hℓp hr
    have h2 := signedSigmaPrime_prime_pow_rec hℓ hℓp hr
    fin_cases i <;>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2] <;>
      ring
  hecke_eisenstein n _ := by
    ext i
    fin_cases i <;> simp [eisensteinForm_apply] <;> ring

/-- **Non-degenerate witness & counterexample for `w_k = 4 ≠ 2` in `equ:eigen-equ-lin`
(`main.tex:775`)**: in `witnessBrandtHeckeLevel11` (`w = (6, 4)`), `φ_c = (1, -1)` is a cusp
eigenform with `Θ([I_1], φ_c) ≠ 0`, yet at `k = 1` (`w_1 = 4`) the linear system yields
`(A α)_0 = 2 λ_1 = 2 ≠ 1 = λ_1` (differing by the global factor `w_k / 2 = 2`). -/
theorem witness_and_counterexample_unitCount_four :
    let B := witnessBrandtHeckeLevel11
    let φ : Fin 2 → ℂ := ![1, -1]
    (∀ n : ℕ, 1 ≤ n → B.hecke n φ = signedSigmaPrime 11 n • φ) ∧
      (∑ j : Fin 2, φ j = 0) ∧
      brandtTheta B (Pi.single 1 1) φ ≠ 0 ∧
      (let A : Matrix (Fin 2) (Fin 2) ℂ :=
          Matrix.of fun _ j ↦ brandtInner B.unitCount (B.hecke 1 (Pi.single 1 1)) (Pi.single j 1)
       let α : Fin 2 → ℂ := fun j ↦ φ j / φ 1
       (A *ᵥ α) 0 = 2 * signedSigmaPrime 11 1 ∧ (A *ᵥ α) 0 ≠ signedSigmaPrime 11 1) := by
  intro B φ
  have heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = signedSigmaPrime 11 n • φ := fun n _ ↦ by
    ext i
    fin_cases i <;> simp [B, witnessBrandtHeckeLevel11, φ] <;> ring
  have hcusp : ∑ j : Fin 2, φ j = 0 := by simp [Fin.sum_univ_two, φ]
  have hφ1 : φ 1 ≠ 0 := by simp [φ]
  have hne : brandtTheta B (Pi.single 1 1) φ ≠ 0 :=
    (lemma_eigen_coeff_ne_zero_iff B heig (Or.inl hcusp) 1).mpr hφ1
  have hlin := eigen_lin_sys B heig hφ1 (fun _ ↦ 1) (fun _ ↦ le_rfl) 0
  have hw1 : B.unitCount 1 = 4 := rfl
  refine ⟨heig, hcusp, hne, ?_, ?_⟩
  · simpa [hw1, show (4 : ℂ) / 2 = 2 by norm_num] using hlin
  · rw [show (Matrix.of (fun (_ j : Fin 2) ↦
        brandtInner B.unitCount (B.hecke 1 (Pi.single 1 1)) (Pi.single j 1)) *ᵥ
        fun j ↦ φ j / φ 1) 0 = ((B.unitCount 1 : ℂ) / 2) * signedSigmaPrime 11 1 from hlin]
    simp [hw1, signedSigmaPrime_one]
    norm_num

end EichlerThetaAndLemma

/-! ### Main Theorem of Section 5: Quantum State Preparation of `|a⟩` (`main.tex:796-833`) -/

section QuantumStatePreparation

/-- Squarefree product `n_b = ∏_{r=1}^s ℓ_r^{b_r}` indexed by `b ∈ {0, 1}^s`
(`equ:n_i`, `main.tex:799-801`). -/
def squarefreeProd {s : ℕ} (primes : Fin s → ℕ) (b : Fin s → Bool) : ℕ :=
  ∏ r : Fin s, if b r then primes r else 1

/-- Multiplicativity of eigenvalues on squarefree products of distinct primes (`main.tex:818`):
`a_{n_b} = ∏_{r=1}^s a_{ℓ_r}^{b_r}`. -/
theorem eigenvalue_squarefreeProd {s : ℕ} {a : ℕ → ℝ} {primes : Fin s → ℕ}
    (ha1 : a 1 = 1)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n)
    (hprime : ∀ r : Fin s, (primes r).Prime) (hinj : Function.Injective primes)
    (b : Fin s → Bool) :
    a (squarefreeProd primes b) = ∏ r : Fin s, if b r then a (primes r) else 1 := by
  have hgen : ∀ S : Finset (Fin s),
      a (∏ r ∈ S, if b r then primes r else 1) = ∏ r ∈ S, if b r then a (primes r) else 1 := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => simp [ha1]
    | insert r₀ S hr₀ ih =>
      rw [Finset.prod_insert hr₀, Finset.prod_insert hr₀]
      have hpos1 : 1 ≤ if b r₀ then primes r₀ else 1 := by
        cases b r₀
        · simp
        · exact (hprime r₀).pos
      have hpos2 : 1 ≤ ∏ r ∈ S, if b r then primes r else 1 := by
        refine Finset.one_le_prod fun r _ ↦ ?_
        cases b r
        · simp
        · exact (hprime r).pos
      have hcop : Nat.Coprime (if b r₀ then primes r₀ else 1)
          (∏ r ∈ S, if b r then primes r else 1) := by
        cases hbr : b r₀
        · simp
        · simp only [↓reduceIte]
          refine Nat.Coprime.prod_right fun r hr ↦ ?_
          cases hb : b r
          · simp
          · simp only [↓reduceIte]
            have hne : primes r₀ ≠ primes r := fun h ↦ hr₀ (hinj h ▸ hr)
            exact (Nat.coprime_primes (hprime r₀) (hprime r)).mpr hne
      rw [hamul hpos1 hpos2 hcop, ih]
      cases b r₀ <;> simp [ha1]
  exact hgen Finset.univ

/-- Normalization sum identity (`main.tex:821`):
`∑_{b ∈ {0, 1}^s} a_{n_b}² = ∏_{r=1}^s (1 + a_{ℓ_r}²)`. -/
theorem sum_sq_eigenCoeff_eq_prod {s : ℕ} {a : ℕ → ℝ} {primes : Fin s → ℕ}
    (ha1 : a 1 = 1)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n)
    (hprime : ∀ r : Fin s, (primes r).Prime) (hinj : Function.Injective primes) :
    ∑ b : Fin s → Bool, a (squarefreeProd primes b) ^ 2 =
      ∏ r : Fin s, (1 + a (primes r) ^ 2) := by
  have hterm : ∀ b : Fin s → Bool,
      a (squarefreeProd primes b) ^ 2 =
        ∏ r : Fin s, (if b r then a (primes r) ^ 2 else 1) := fun b ↦ by
    rw [eigenvalue_squarefreeProd ha1 hamul hprime hinj b, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    cases b r <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (r : Fin s) (bit : Bool) ↦ if bit then a (primes r) ^ 2 else 1)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp [add_comm]

/-- Single-qubit eigenstate `|ψ(val)⟩ = (1 + val²)^{-1/2} (|0⟩ + val |1⟩)` (`main.tex:817, 824`). -/
noncomputable def singleQubitEigenState (val : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦
    (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (if b then (val : ℂ) else 1)

@[simp]
theorem singleQubitEigenState_apply (val : ℝ) (b : Bool) :
    (singleQubitEigenState val).ofLp b =
      (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (if b then (val : ℂ) else 1) := by
  simp [singleQubitEigenState]

theorem norm_singleQubitEigenState (val : ℝ) : ‖singleQubitEigenState val‖ = 1 := by
  have hpos : (0 : ℝ) < 1 + val ^ 2 := by positivity
  have hsq : ‖singleQubitEigenState val‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [singleQubitEigenState_apply, ↓reduceIte, Bool.false_eq_true, mul_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  nlinarith [norm_nonneg (singleQubitEigenState val)]

/-- Target quantum state `|a⟩ = (∑_b a_{n_b}²)^{-1/2} ∑_b a_{n_b} |b⟩` (`main.tex:805`). -/
noncomputable def eigenCoeffState {s : ℕ} (a : ℕ → ℝ) (primes : Fin s → ℕ) :
    EuclideanSpace ℂ (Fin s → Bool) :=
  WithLp.toLp 2 fun b ↦
    (((Real.sqrt (∑ b' : Fin s → Bool, a (squarefreeProd primes b') ^ 2))⁻¹ : ℝ) : ℂ) *
      (a (squarefreeProd primes b) : ℂ)

/-- **Tensor-product factorization (`main.tex:819-823`)**:
`|a⟩ = ⨂_{r=1}^s (1 + a_{ℓ_r}²)^{-1/2} (|0⟩ + a_{ℓ_r} |1⟩)`. -/
theorem eigenCoeffState_eq_productQubitState {s : ℕ} {a : ℕ → ℝ} {primes : Fin s → ℕ}
    (ha1 : a 1 = 1)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n)
    (hprime : ∀ r : Fin s, (primes r).Prime) (hinj : Function.Injective primes) :
    eigenCoeffState a primes =
      productQubitState (fun r : Fin s ↦ singleQubitEigenState (a (primes r))) := by
  have hsqrt_prod :
      Real.sqrt (∏ r : Fin s, (1 + a (primes r) ^ 2)) =
        ∏ r : Fin s, Real.sqrt (1 + a (primes r) ^ 2) := by
    have hgen : ∀ S : Finset (Fin s),
        Real.sqrt (∏ r ∈ S, (1 + a (primes r) ^ 2)) =
          ∏ r ∈ S, Real.sqrt (1 + a (primes r) ^ 2) := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp
      | insert r₀ S hr₀ ih =>
        rw [Finset.prod_insert hr₀, Finset.prod_insert hr₀, Real.sqrt_mul (by positivity), ih]
    exact hgen Finset.univ
  ext b
  simp only [eigenCoeffState, WithLp.ofLp_toLp, productQubitState_apply,
    singleQubitEigenState_apply]
  rw [sum_sq_eigenCoeff_eq_prod ha1 hamul hprime hinj, hsqrt_prod,
    eigenvalue_squarefreeProd ha1 hamul hprime hinj b, Finset.prod_mul_distrib,
    ← Finset.prod_inv_distrib]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  cases b r <;> simp

/-- Single-qubit rotation matrix `R̃(val) = (1 + val²)^{-1/2} [[1, -val], [val, 1]]`
(`main.tex:810-815`). -/
noncomputable def rotationGateMatrix (val : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) *
      match y 0, x 0 with
      | false, false => 1
      | false, true => -(val : ℂ)
      | true, false => (val : ℂ)
      | true, true => 1

theorem rotationGateMatrix_mem_unitaryGroup (val : ℝ) :
    rotationGateMatrix val ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  have hpos : (0 : ℝ) < 1 + val ^ 2 := by positivity
  have hsq : (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) =
      (((1 + val ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    push_cast
    rfl
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    rotationGateMatrix, Matrix.of_apply, Matrix.one_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; ext i; rw [Fin.eq_zero i]; exact hx
      · right; ext i; rw [Fin.eq_zero i]; exact hx
    rw [huniv, Finset.sum_pair]
    intro h
    have h0 := congrFun h 0
    simp at h0
  rw [hsum]
  have hyz : y = z ↔ y 0 = z 0 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by ext i; rw [Fin.eq_zero i]; exact h⟩
  rw [if_congr hyz rfl rfl]
  cases hy0 : y 0 <;> cases hz0 : z 0
  · simp only [↓reduceIte, mul_one, star_mul, Complex.star_def, Complex.conj_ofReal, star_neg,
      mul_neg, neg_mul, neg_neg]
    have hcalc :
        (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (val : ℂ) *
          ((val : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ)) =
        ((((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ)) *
          ((1 + val ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcalc, hsq, inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  · simp only [Bool.true_eq_false, ↓reduceIte, mul_one, star_mul, Complex.star_def,
      Complex.conj_ofReal, star_neg]
    ring
  · simp only [↓reduceIte, mul_one, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hcalc :
        (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (val : ℂ) *
          ((val : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ)) +
        (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) =
        ((((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + val ^ 2))⁻¹ : ℝ) : ℂ)) *
          ((1 + val ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcalc, hsq, inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]

/-- The single-qubit rotation `Cslib.Quantum.Gate 1` implementing `R̃_ℓ` (`main.tex:810-815`). -/
noncomputable def rotationGate (val : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨rotationGateMatrix val, rotationGateMatrix_mem_unitaryGroup val⟩

/-- Single-wire embedding selecting qubit `r : Fin s`. -/
private def singleWireEmbedding {s : ℕ} (r : Fin s) : Fin 1 ↪ Fin s where
  toFun _ := r
  inj' _ _ _ := Subsingleton.elim _ _

private theorem singleWireEmbedding_apply {s : ℕ} (r : Fin s) (i : Fin 1) :
    singleWireEmbedding r i = r := rfl

/-- Single-wire placement of `rotationGate val` on wire `r : Fin s`. -/
noncomputable def placedRotationGate {s : ℕ} (r : Fin s) (val : ℝ) :
    Cslib.Quantum.PlacedGate s where
  arity := 1
  gate := rotationGate val
  wires := singleWireEmbedding r

/-- **Explicit `s`-gate quantum circuit (`main.tex:809-818`)**: applies `R̃_{ℓ_r}` to wire `r`
for `r = 0, …, s - 1`. -/
noncomputable def eigenPrepCircuit {s : ℕ} (approx : Fin s → ℝ) : Cslib.Quantum.Circuit s :=
  (List.finRange s).map fun r ↦ placedRotationGate r (approx r)

/-- The state-preparation circuit has exact gate count `s` (`O(log d) = O(κ)`). -/
theorem eigenPrepCircuit_length {s : ℕ} (approx : Fin s → ℝ) :
    (eigenPrepCircuit approx).length = s := by
  simp [eigenPrepCircuit]

/-- Evaluating a single placed rotation gate on wire `r` multiplies a product state on wire `r`
by `R̃(val)`. -/
private theorem eval_placedRotationGate_productQubitState {s : ℕ} (r : Fin s) (val : ℝ)
    (ψ : Fin s → EuclideanSpace ℂ Bool) (h0 : ψ r = ket false) :
    (placedRotationGate r val).eval (productQubitState ψ) =
      productQubitState (Function.update ψ r (singleQubitEigenState val)) := by
  ext y
  change (((placedRotationGate r val).matrix : Matrix _ _ ℂ) *ᵥ (productQubitState ψ).ofLp) y = _
  simp only [Matrix.mulVec, dotProduct, PlacedGate.matrix_apply, placedRotationGate,
    productQubitState_apply, singleWireEmbedding_apply, exists_const]
  let x₀ : Fin s → Bool := Function.update y r false
  rw [Finset.sum_eq_single x₀]
  · have hrest : ∀ j : Fin s, ¬ r = j → y j = x₀ j := fun j hj ↦ by
      have hne : j ≠ r := fun h ↦ hj h.symm
      simp [x₀, hne]
    simp only [rotationGate, rotationGateMatrix, Matrix.of_apply, Function.comp_apply,
      singleWireEmbedding_apply]
    have hx₀r : x₀ r = false := by simp [x₀]
    rw [hx₀r]
    have hprod_split : ∀ f : Fin s → ℂ, ∏ j : Fin s, f j = f r * ∏ j ∈ Finset.univ.erase r, f j :=
      fun f ↦ (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ r)).symm
    rw [hprod_split (fun j ↦ (ψ j).ofLp (x₀ j)),
      hprod_split (fun j ↦ (Function.update ψ r (singleQubitEigenState val) j).ofLp (y j))]
    have htail :
        ∏ j ∈ Finset.univ.erase r, (ψ j).ofLp (x₀ j) =
          ∏ j ∈ Finset.univ.erase r,
            (Function.update ψ r (singleQubitEigenState val) j).ofLp (y j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ r := (Finset.mem_erase.mp hj).1
      simp [x₀, hne]
    rw [htail, hx₀r, h0, ket_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      Function.update_self, singleQubitEigenState_apply,
      ite_eq_left_iff.mpr (fun hc ↦ absurd hrest hc)]
    cases y r <;> simp
  · intro x _ hx
    by_cases hagree : ∀ j : Fin s, ¬ r = j → y j = x j
    · have hxr : x r = true := by
        cases hxr' : x r
        · exfalso
          apply hx
          ext j
          by_cases hjr : j = r
          · subst hjr; simp [x₀, hxr']
          · simp [x₀, hjr, (hagree j fun h ↦ hjr h.symm).symm]
        · rfl
      have hprod0 : ∏ j : Fin s, (ψ j).ofLp (x j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        rw [hxr, h0, ket_apply]
        simp
      simp [hprod0]
    · simp [hagree]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Circuit execution (`main.tex:816-818`)**: running `eigenPrepCircuit approx` on `|0^s⟩`
prepares the exact product state `|ã⟩ = ⨂_{r=1}^s (1 + ã_r²)^{-1/2} (|0⟩ + ã_r |1⟩)`. -/
theorem eigenPrepCircuit_run_zero {s : ℕ} (approx : Fin s → ℝ) :
    (eigenPrepCircuit approx).run (fun _ ↦ false) =
      productQubitState (fun r : Fin s ↦ singleQubitEigenState (approx r)) := by
  have hket0 : ket (fun _ : Fin s ↦ false) = productQubitState (fun _ : Fin s ↦ ket false) := by
    ext b
    simp only [ket_apply, productQubitState_apply]
    by_cases hb : b = fun _ ↦ false
    · subst hb; simp
    · simp only [hb, ↓reduceIte]
      have hex : ∃ r : Fin s, b r = true := by
        by_contra hall
        push Not at hall
        apply hb
        ext r
        cases hr : b r
        · rfl
        · exact absurd hr (hall r)
      obtain ⟨r, hr⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp [hr]
  have hgen : ∀ (L : List (Fin s)) (hnd : L.Nodup) (ψ : Fin s → EuclideanSpace ℂ Bool),
      (∀ r ∈ L, ψ r = ket false) →
      Cslib.Quantum.Circuit.eval (L.map fun r ↦ placedRotationGate r (approx r))
          (productQubitState ψ) =
        productQubitState (fun r : Fin s ↦
          if r ∈ L then singleQubitEigenState (approx r) else ψ r) := by
    intro L hnd
    induction L with
    | nil =>
      intro ψ _
      simp [Cslib.Quantum.Circuit.eval_nil]
    | cons r₀ L ih =>
      intro ψ hψ
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, Cslib.Quantum.Circuit.eval_cons,
        eval_placedRotationGate_productQubitState r₀ (approx r₀) ψ
          (hψ r₀ (List.mem_cons_self ..)),
        ih hnd.2 _ (fun r hr ↦ by
          have hne : r ≠ r₀ := fun h ↦ hnd.1 (h ▸ hr)
          simp [hne, hψ r (List.mem_cons_of_mem _ hr)])]
      congr 1
      ext r b
      by_cases hrL : r ∈ L
      · have hne : r ≠ r₀ := fun h ↦ hnd.1 (h ▸ hrL)
        simp [hrL, hne]
      · by_cases hrr₀ : r = r₀
        · subst hrr₀; simp [hrL]
        · simp [hrL, hrr₀]
  change Cslib.Quantum.Circuit.eval (eigenPrepCircuit approx) (ket (fun _ ↦ false)) = _
  rw [hket0, eigenPrepCircuit, hgen (List.finRange s) (List.nodup_finRange s) _ (fun _ _ ↦ rfl)]
  congr 1
  ext r b
  simp [List.mem_finRange]

/-- **Exact single-qubit trace-norm formula (`main.tex:223, 825`)**:
`‖|ψ(a)⟩⟨ψ(a)| - |ψ(a')⟩⟨ψ(a')|‖₁ = 2 |a - a'| / √((1 + a²)(1 + a'²))`. -/
theorem singleQubitEigenState_traceNorm_eq (a a' : ℝ) :
    (pureState (singleQubitEigenState a) - pureState (singleQubitEigenState a')).traceNorm =
      2 * |a - a'| / Real.sqrt ((1 + a ^ 2) * (1 + a' ^ 2)) := by
  rw [traceNorm_pureState_sub (norm_singleQubitEigenState a) (norm_singleQubitEigenState a')]
  have hpos1 : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < 1 + a' ^ 2 := by positivity
  have hinner : inner ℂ (singleQubitEigenState a) (singleQubitEigenState a') =
      (((1 + a * a') / Real.sqrt ((1 + a ^ 2) * (1 + a' ^ 2)) : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    simp only [singleQubitEigenState_apply, ↓reduceIte, Bool.false_eq_true, mul_one, star_mul,
      Complex.star_def, Complex.conj_ofReal, Pi.star_apply]
    rw [Real.sqrt_mul hpos1.le]
    push_cast
    ring
  rw [hinner, Complex.norm_real, Real.norm_eq_abs]
  have hsq_id :
      1 - |(1 + a * a') / Real.sqrt ((1 + a ^ 2) * (1 + a' ^ 2))| ^ 2 =
        (a - a') ^ 2 / ((1 + a ^ 2) * (1 + a' ^ 2)) := by
    rw [sq_abs, div_pow, Real.sq_sqrt (mul_nonneg hpos1.le hpos2.le)]
    field_simp [(mul_pos hpos1 hpos2).ne']
    ring
  rw [hsq_id, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  ring

theorem singleQubitEigenState_traceNorm_le (a a' : ℝ) :
    (pureState (singleQubitEigenState a) - pureState (singleQubitEigenState a')).traceNorm ≤
      2 * |a - a'| := by
  rw [singleQubitEigenState_traceNorm_eq]
  have hge1 : 1 ≤ Real.sqrt ((1 + a ^ 2) * (1 + a' ^ 2)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((1 + a ^ 2) * (1 + a' ^ 2)) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg a'])
  exact div_le_self (by positivity) hge1

theorem singleQubitEigenState_traceDistance_le (a a' : ℝ) :
    traceDistance (pureState (singleQubitEigenState a)) (pureState (singleQubitEigenState a')) ≤
      |a - a'| := by
  rw [traceDistance]
  linarith [singleQubitEigenState_traceNorm_le a a']

/-- **Main Theorem of Section 5 (`main.tex:803-833`, solving Problem `prb:init-state`)**:
given multiplicative real Hecke eigenvalues `a`, `s ≥ 1` distinct primes `ℓ₁, …, ℓ_s`, `κ > 0`,
`c : ℝ`, and approximate prime eigenvalues `ã_r` satisfying `|a_{ℓ_r} - ã_r| ≤ 1 / (2 s κ^c)`,
the `s`-gate quantum circuit `C = eigenPrepCircuit ã` prepares `|ã⟩ = C.run 0^s` within trace norm
`‖|a⟩⟨a| - |ã⟩⟨ã|‖₁ ≤ 1 / κ^c`. -/
theorem theorem_eigenState_prep_traceNorm {s : ℕ} (hs : 1 ≤ s)
    {a : ℕ → ℝ} {primes : Fin s → ℕ}
    (ha1 : a 1 = 1)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n)
    (hprime : ∀ r : Fin s, (primes r).Prime) (hinj : Function.Injective primes)
    {κ c : ℝ} (hκ : 0 < κ) (approx : Fin s → ℝ)
    (happrox : ∀ r : Fin s, |a (primes r) - approx r| ≤ 1 / (2 * (s : ℝ) * κ ^ c)) :
    (eigenPrepCircuit approx).length = s ∧
    (pureState (eigenCoeffState a primes) -
      pureState ((eigenPrepCircuit approx).run (fun _ ↦ false))).traceNorm ≤
        1 / κ ^ c := by
  refine ⟨eigenPrepCircuit_length approx, ?_⟩
  rw [eigenCoeffState_eq_productQubitState ha1 hamul hprime hinj, eigenPrepCircuit_run_zero]
  have hsub := traceNorm_productQubitState_sub_le
    (fun r : Fin s ↦ singleQubitEigenState (a (primes r)))
    (fun r : Fin s ↦ singleQubitEigenState (approx r))
    (fun r ↦ norm_singleQubitEigenState _)
    (fun r ↦ norm_singleQubitEigenState _)
  have hsum :
      ∑ r : Fin s,
        (pureState (singleQubitEigenState (a (primes r))) -
          pureState (singleQubitEigenState (approx r))).traceNorm ≤
        1 / κ ^ c := by
    calc
      ∑ r : Fin s,
          (pureState (singleQubitEigenState (a (primes r))) -
            pureState (singleQubitEigenState (approx r))).traceNorm
        ≤ ∑ r : Fin s, 2 * |a (primes r) - approx r| :=
            Finset.sum_le_sum fun r _ ↦ singleQubitEigenState_traceNorm_le _ _
      _ ≤ ∑ _r : Fin s, (2 * (1 / (2 * (s : ℝ) * κ ^ c))) :=
            Finset.sum_le_sum fun r _ ↦ by linarith [happrox r]
      _ = (s : ℝ) * (2 * (1 / (2 * (s : ℝ) * κ ^ c))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / κ ^ c := by
            have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hκ_ne : κ ^ c ≠ 0 := (Real.rpow_pos_of_pos hκ c).ne'
            field_simp [hs_ne, hκ_ne]
  exact hsub.trans hsum

/-- Half-normalized `Cslib.Quantum.traceDistance` version of the Main Theorem (`main.tex:803-833`):
with per-prime accuracy `|a_{ℓ_r} - ã_r| ≤ 1 / (s κ^c)` (as written at `main.tex:809`), the
half-normalized trace distance is at most `1 / κ^c` (and the trace norm is at most `2 / κ^c`). -/
theorem theorem_eigenState_prep_traceDistance {s : ℕ} (hs : 1 ≤ s)
    {a : ℕ → ℝ} {primes : Fin s → ℕ}
    (ha1 : a 1 = 1)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n)
    (hprime : ∀ r : Fin s, (primes r).Prime) (hinj : Function.Injective primes)
    {κ c : ℝ} (hκ : 0 < κ) (approx : Fin s → ℝ)
    (happrox : ∀ r : Fin s, |a (primes r) - approx r| ≤ 1 / ((s : ℝ) * κ ^ c)) :
    (eigenPrepCircuit approx).length = s ∧
    traceDistance (pureState (eigenCoeffState a primes))
      (pureState ((eigenPrepCircuit approx).run (fun _ ↦ false))) ≤ 1 / κ ^ c := by
  refine ⟨eigenPrepCircuit_length approx, ?_⟩
  rw [traceDistance, eigenCoeffState_eq_productQubitState ha1 hamul hprime hinj,
    eigenPrepCircuit_run_zero]
  have hsub := traceNorm_productQubitState_sub_le
    (fun r : Fin s ↦ singleQubitEigenState (a (primes r)))
    (fun r : Fin s ↦ singleQubitEigenState (approx r))
    (fun r ↦ norm_singleQubitEigenState _)
    (fun r ↦ norm_singleQubitEigenState _)
  have hsum :
      ∑ r : Fin s,
        (pureState (singleQubitEigenState (a (primes r))) -
          pureState (singleQubitEigenState (approx r))).traceNorm ≤
        2 / κ ^ c := by
    calc
      ∑ r : Fin s,
          (pureState (singleQubitEigenState (a (primes r))) -
            pureState (singleQubitEigenState (approx r))).traceNorm
        ≤ ∑ r : Fin s, 2 * |a (primes r) - approx r| :=
            Finset.sum_le_sum fun r _ ↦ singleQubitEigenState_traceNorm_le _ _
      _ ≤ ∑ _r : Fin s, (2 * (1 / ((s : ℝ) * κ ^ c))) :=
            Finset.sum_le_sum fun r _ ↦ by linarith [happrox r]
      _ = (s : ℝ) * (2 * (1 / ((s : ℝ) * κ ^ c))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 / κ ^ c := by
            have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hκ_ne : κ ^ c ≠ 0 := (Real.rpow_pos_of_pos hκ c).ne'
            field_simp [hs_ne, hκ_ne]
  have hle :
      (pureState (productQubitState fun r ↦ singleQubitEigenState (a (primes r))) -
        pureState (productQubitState fun r ↦ singleQubitEigenState (approx r))).traceNorm ≤
        2 / κ ^ c := hsub.trans hsum
  calc
    (pureState (productQubitState fun r ↦ singleQubitEigenState (a (primes r))) -
        pureState (productQubitState fun r ↦ singleQubitEigenState (approx r))).traceNorm / 2
      ≤ (2 / κ ^ c) / 2 := by linarith
    _ = 1 / κ ^ c := by ring

/-- **End-to-end Brandt eigenform corollary (`main.tex:736-833`)**: combining Lemma 5.2,
normalized modular eigenform construction, Hermiticity (real eigenvalues), and
`theorem_eigenState_prep_traceNorm` directly for any cusp eigenform `φ` of a
`BrandtHeckeModule p d`. -/
theorem theorem_brandt_eigenform_state_prep {p d s : ℕ} (hs : 1 ≤ s)
    (B : BrandtHeckeModule p d) {φ : Fin d → ℂ} {lam : ℕ → ℂ}
    (heig : ∀ n : ℕ, 1 ≤ n → B.hecke n φ = lam n • φ)
    (hcusp : ∑ j : Fin d, φ j = 0) {k : Fin d} (hφk : φ k ≠ 0)
    {primes : Fin s → ℕ} (hprime : ∀ r : Fin s, (primes r).Prime)
    (hinj : Function.Injective primes)
    {κ c : ℝ} (hκ : 0 < κ) (approx : Fin s → ℝ)
    (happrox : ∀ r : Fin s, |(lam (primes r)).re - approx r| ≤ 1 / (2 * (s : ℝ) * κ ^ c)) :
    let f : PowerSeries ℂ :=
      (((B.unitCount k : ℂ) * φ k)⁻¹) • brandtTheta B (Pi.single k 1) φ
    (f.coeff 0 = 0 ∧ f.coeff 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → f.coeff n = ((lam n).re : ℂ)) ∧
    (eigenPrepCircuit approx).length = s ∧
    (pureState (eigenCoeffState (fun n ↦ (lam n).re) primes) -
      pureState ((eigenPrepCircuit approx).run (fun _ ↦ false))).traceNorm ≤
        1 / κ ^ c := by
  intro f
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hφk (by simp [h0])
  have him : ∀ n : ℕ, 1 ≤ n → (lam n).im = 0 := fun n hn ↦
    eigenvalue_im_eq_zero B hφ_ne (heig n hn)
  have hreal : ∀ n : ℕ, 1 ≤ n → lam n = ((lam n).re : ℂ) := fun n hn ↦
    Complex.ext rfl (by simp [him n hn])
  have hf := normalized_brandtTheta_coeffs B heig hcusp hφk
  have ha1 : (lam 1).re = 1 := by
    have h1 := hf.2.1.symm.trans (hf.2.2 1 le_rfl)
    simpa using congrArg Complex.re h1.symm
  have hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      (lam (m * n)).re = (lam m).re * (lam n).re := by
    intro m n hm hn hmn
    have hcomp := congrFun (heig (m * n) (Nat.mul_pos hm hn)) k
    have hcomp2 : (B.hecke (m * n) φ) k = (lam m * lam n) * φ k := by
      rw [B.hecke_mul hmn, LinearMap.comp_apply, heig n hn, map_smul, heig m hm, smul_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm (lam n)]
    rw [Pi.smul_apply, smul_eq_mul] at hcomp
    have hlam_eq : lam (m * n) = lam m * lam n := by
      have hsub : (lam (m * n) - lam m * lam n) * φ k = 0 := by
        linear_combination hcomp.symm.trans hcomp2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hφk)
    have hre := congrArg Complex.re hlam_eq
    rw [Complex.mul_re, him m hm, him n hn, mul_zero, sub_zero] at hre
    exact hre
  have hprep := theorem_eigenState_prep_traceNorm (a := fun n ↦ (lam n).re)
    hs ha1 hamul hprime hinj hκ approx happrox
  exact ⟨⟨hf.1, hf.2.1, fun n hn ↦ (hf.2.2 n hn).trans (hreal n hn)⟩, hprep.1, hprep.2⟩

/-- **Counterexample to the omitted factor of `2` in `main.tex:825`**: for `s = 1, κ = 2, c = 1`,
`a = 0`, and `ã = 1/2`, we have `|a - ã| = 1 / (s κ^c) = 1/2`, yet the unnormalized trace norm
defined at `main.tex:222-223` equals `2 / √5 > 1 / 2 = 1 / κ^c`. -/
theorem counterexample_line825_factor_two :
    let a : ℝ := 0
    let a' : ℝ := 1 / 2
    |a - a'| ≤ 1 / ((1 : ℝ) * (2 : ℝ) ^ (1 : ℝ)) ∧
      1 / (2 : ℝ) ^ (1 : ℝ) <
        (pureState (singleQubitEigenState a) - pureState (singleQubitEigenState a')).traceNorm := by
  intro a a'
  refine ⟨by norm_num [a, a'], ?_⟩
  rw [singleQubitEigenState_traceNorm_eq]
  have hval : (2 : ℝ) * |a - a'| / Real.sqrt ((1 + a ^ 2) * (1 + a' ^ 2)) =
      1 / Real.sqrt (5 / 4) := by
    norm_num [a, a']
  rw [hval]
  have hsq : Real.sqrt (5 / 4 : ℝ) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < Real.sqrt (5 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [show (1 : ℝ) / (2 : ℝ) ^ (1 : ℝ) = 1 / 2 by norm_num, lt_div_iff₀ hpos]
  linarith

end QuantumStatePreparation

end Papers.arxiv_2205_10488
