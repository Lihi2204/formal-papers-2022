module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.Bounds
public import Papers.arxiv_2202_07961.DedekindZetaLData
public import Papers.arxiv_2202_07961.ExplicitFormulaBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Papers.arxiv_2202_07961.PrimeDensityGRH
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Effective Chebotarev Density for Completely Split Primes (`arXiv:2202.07961`)

This module proves the quantitative Chebotarev density lower bound for completely split primes
in Galois number fields (`prop:number_of_primes`, `conp.tex`) and the resulting explicit prime
count lower bound for radical splitting fields (`prop:bound_p_conp`, `conp.tex`) of N. Balaji,
K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical Expressions"*
(`arXiv:2202.07961`), together with a compiling small-`s` counterexample witness (`s = 1`,
`K = ℚ(√2)`, `π₁(16) ≤ 1 < 3`).

## Main definitions

- `primeCount`: `π(x)`, the number of rational primes `p ≤ x`.

## Main results

- `effective_chebotarev_splitPrimeCount` (`prop:number_of_primes`): under
  `DedekindRiemannHypothesis K` and `DedekindRiemannHypothesis ℚ`,
  `π₁(x) ≥ (1 / [K : ℚ]) * (π(x) - log |Δ_K| - c * √x * log(|Δ_K| * x^[K : ℚ]))`.
- `effective_chebotarev_splitPrimeCount_of_erh`: corollary under global `DedekindRiemannHypothesis`.
- `bound_p_conp` (`prop:bound_p_conp`): there exists an effective threshold `s₀ ≥ 4` such that for
  all `s ≥ s₀` and radical splitting fields `K` of parameter `≤ s`, under
  `DedekindRiemannHypothesis K`, `2^(s³) + 1 ≤ splitPrimeCount K (2^(4 s³))`.
- `bound_p_conp_small_s_counterexample`: Case-1 witness at `s = 1`, `K = ℚ(√2)` showing
  `splitPrimeCount K 16 < 2^(1³) + 1`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real NumberField ArithmeticFunction
open scoped BigOperators NumberField nonZeroDivisors Interval

namespace Papers.arxiv_2202_07961

/-! ### 1. Rational prime count and exact Abel partial summation -/

/-- `π(x)`: the number of rational primes `p ≤ x` (`conp.tex`, Section 3.2). -/
@[expose] noncomputable def primeCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card

/-- Fundamental-theorem antiderivative `∫_a^b 1 / (t * (log t)^2) dt = 1 / log a - 1 / log b`
for `2 ≤ a ≤ b`. -/
private lemma integral_inv_mul_log_sq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (t * (Real.log t) ^ 2)⁻¹) = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have h1 := ((Real.hasDerivAt_log ht_pos.ne').inv hlog_pos.ne').neg
    convert h1 using 1
    field_simp [ht_pos.ne', hlog_pos.ne']
  have hint : IntervalIntegrable (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact ((continuousAt_id.mul ((Real.continuousAt_log ht_pos.ne').pow 2)).inv₀
      (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_pos.ne'))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

/-- Exact Abel partial summation for any set of rational primes `P`:
both integrability and `#{p ≤ x : p.Prime ∧
  P p} = θ_P(x) / log x + ∫_2^x θ_P(t) / (t (log t)²) dt`. -/
private lemma abel_prime_card_eq (P : ℕ → Prop) [DecidablePred P] {x : ℝ} (hx : 2 ≤ x) :
    let θP : ℝ → ℝ := fun t =>
      ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ P p), Real.log (p : ℝ)
    IntervalIntegrable (fun t : ℝ => θP t / (t * (Real.log t) ^ 2)) volume 2 x ∧
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ P p)).card : ℝ) =
      θP x / Real.log x + ∫ t in (2 : ℝ)..x, θP t / (t * (Real.log t) ^ 2) := by
  intro θP
  set F : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ P p)
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hθ_eq : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      θP t / (t * (Real.log t) ^ 2) =
        ∑ p ∈ F, if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0 := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have hsub : (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ P p) =
        F.filter (fun p : ℕ => (p : ℝ) ≤ t) := by
      ext p
      simp only [F, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hp
        have hpt : (p : ℝ) ≤ t := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by linarith [ht.1]))
        exact ⟨⟨⟨hp.1.1, Nat.le_floor (hpt.trans ht.2)⟩, hp.2⟩, hpt⟩
      · intro hp
        exact ⟨⟨hp.1.1.1, Nat.le_floor hp.2⟩, hp.1.2⟩
    dsimp only [θP]
    rw [hsub, Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hterm : ∀ p ∈ F,
      IntervalIntegrable
        (fun t : ℝ => if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0)
        volume 2 x ∧
      (∫ t in (2 : ℝ)..x,
        if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0) =
        1 - Real.log (p : ℝ) / Real.log x := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp_mem.2.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_mem.1).2).trans
      (Nat.floor_le hx0.le)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    let g : ℝ → ℝ := fun t => if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0
    have hae_left : ∀ᵐ t ∂volume, t ∈ Set.uIoc (2 : ℝ) (p : ℝ) → (0 : ℝ) = g t := by
      have hne : ∀ᵐ t ∂volume, t ≠ (p : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t hne ht
      rw [Set.uIoc_of_le hp2] at ht
      have hlt : t < (p : ℝ) := lt_of_le_of_ne ht.2 hne
      simp [g, not_le.mpr hlt]
    have hint_left : IntervalIntegrable g volume 2 (p : ℝ) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr hae_left)
    have hval_left : (∫ t in (2 : ℝ)..(p : ℝ), g t) = 0 := by
      rw [← intervalIntegral.integral_congr_ae hae_left, intervalIntegral.integral_zero]
    have hint_right_base : IntervalIntegrable
        (fun t : ℝ => Real.log (p : ℝ) / (t * (Real.log t) ^ 2)) volume (p : ℝ) x := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hpx] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht_pos.ne').pow 2))
        (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_pos.ne'))).continuousWithinAt
    have hright_eq : ∀ t ∈ Set.uIcc (p : ℝ) x,
        Real.log (p : ℝ) / (t * (Real.log t) ^ 2) = g t := by
      intro t ht
      rw [Set.uIcc_of_le hpx] at ht
      simp [g, ht.1]
    have hint_right : IntervalIntegrable g volume (p : ℝ) x :=
      hint_right_base.congr (fun t ht => hright_eq t (Set.uIoc_subset_uIcc ht))
    have hval_right : (∫ t in (p : ℝ)..x, g t) = 1 - Real.log (p : ℝ) / Real.log x := by
      rw [← intervalIntegral.integral_congr hright_eq]
      have hdiv : ∀ t : ℝ, Real.log (p : ℝ) / (t * (Real.log t) ^ 2) =
          Real.log (p : ℝ) * (t * (Real.log t) ^ 2)⁻¹ := fun _ => div_eq_mul_inv _ _
      simp_rw [hdiv]
      rw [intervalIntegral.integral_const_mul, integral_inv_mul_log_sq hp2 hpx]
      field_simp [hlogp_pos.ne', hlogx_pos.ne']
    refine ⟨hint_left.trans hint_right, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hval_left,
      hval_right, zero_add]
  have hint_sum_eq : ∀ s : Finset ℕ, s ⊆ F →
      IntervalIntegrable
        (fun t : ℝ => ∑ p ∈ s,
          if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0) volume 2 x ∧
      (∫ t in (2 : ℝ)..x, ∑ p ∈ s,
          if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0) =
        ∑ p ∈ s, ∫ t in (2 : ℝ)..x,
          if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | insert p s hp ih =>
        have hp_int := (hterm p (hs (Finset.mem_insert_self p s))).1
        obtain ⟨hs_int, hs_eq⟩ := ih (fun q hq => hs (Finset.mem_insert_of_mem hq))
        have hfun : (fun t : ℝ => ∑ q ∈ insert p s,
              if (q : ℝ) ≤ t then Real.log (q : ℝ) / (t * (Real.log t) ^ 2) else 0) =
            fun t => (if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0) +
              ∑ q ∈ s, if (q : ℝ) ≤ t then Real.log (q : ℝ) / (t * (Real.log t) ^ 2) else 0 := by
          funext t; exact Finset.sum_insert hp
        rw [hfun]
        refine ⟨hp_int.add hs_int, ?_⟩
        rw [intervalIntegral.integral_add hp_int hs_int, hs_eq, Finset.sum_insert hp]
  obtain ⟨hint_sum, hint_sum_val⟩ := hint_sum_eq F (Finset.Subset.refl F)
  have hint_θ : IntervalIntegrable (fun t : ℝ => θP t / (t * (Real.log t) ^ 2)) volume 2 x :=
    hint_sum.congr (fun t ht => (hθ_eq t (Set.uIoc_subset_uIcc ht)).symm)
  refine ⟨hint_θ, ?_⟩
  rw [intervalIntegral.integral_congr hθ_eq, hint_sum_val]
  have hsum_val : ∑ p ∈ F, (∫ t in (2 : ℝ)..x,
        if (p : ℝ) ≤ t then Real.log (p : ℝ) / (t * (Real.log t) ^ 2) else 0) =
      ∑ p ∈ F, (1 - Real.log (p : ℝ) / Real.log x) :=
    Finset.sum_congr rfl fun p hp => (hterm p hp).2
  rw [hsum_val, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_div]
  change (F.card : ℝ) = (∑ p ∈ F, Real.log (p : ℝ)) / Real.log x +
    ((F.card : ℝ) - (∑ p ∈ F, Real.log (p : ℝ)) / Real.log x)
  ring

/-! ### 2. Splitting and ramified prime ideals in Galois number fields -/

/-- Any integral ideal of `𝓞 K` with prime absolute norm `p` is maximal and lies over `(p : ℤ)`. -/
private lemma isMaximal_and_liesOver_of_absNorm_prime {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hnorm : Ideal.absNorm I = p) :
    I.IsMaximal ∧ I.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hI_ne_top : I ≠ ⊤ := by
    intro h; rw [h, Ideal.absNorm_top] at hnorm; exact hp.ne_one hnorm.symm
  obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_ne_top
  obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIM
  have hmul : Ideal.absNorm M * Ideal.absNorm J = p := by
    rw [← map_mul, ← hIJ, hnorm]
  obtain ⟨q, f, hf_pos, _, hq_prime, hM_norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow M
  have hM_gt1 : 1 < Ideal.absNorm M := by
    rw [hM_norm]; exact Nat.one_lt_pow hf_pos.ne' hq_prime.one_lt
  have hJ_norm : Ideal.absNorm J = 1 := by
    rcases (Nat.dvd_prime hp).mp ⟨Ideal.absNorm J, hmul.symm⟩ with h1 | hp'
    · omega
    · rw [hp'] at hmul; nlinarith [hp.pos]
  have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJ_norm
  have hI_eq_M : I = M := by rw [hIJ, hJ_top, Ideal.mul_top]
  rw [hI_eq_M]
  refine ⟨hM_max, ?_⟩
  rw [Ideal.liesOver_iff, Ideal.under_def]
  have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  refine hp_max.eq_of_le (Ideal.comap_ne_top (algebraMap ℤ (𝓞 K)) hM_max.isPrime.ne_top) ?_
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← hI_eq_M]
  have hmem := Ideal.absNorm_mem I
  rw [hnorm] at hmem
  simpa using hmem

/-- If `SplitsCompletelyIn K p`, every prime ideal `P` above `(p : ℤ)` has `ramificationIdx = 1`
and `inertiaDeg = 1` (hence `absNorm P = p`). -/
private lemma ramificationIdx_and_inertiaDeg_eq_one_of_splitsCompletely
    {K : Type*} [Field K] [NumberField K] {p : ℕ} (hsplit : SplitsCompletelyIn K p)
    {P : Ideal (𝓞 K)} (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)) :
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1 := by
  classical
  have hp : p.Prime := hsplit.1
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
  have hp_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [hp.ne_zero]
  set S := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hcard : S.card = Module.finrank ℚ K := by
    have hcoe : (S : Set (Ideal (𝓞 K))) = Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
      IsDedekindDomain.coe_primesOverFinset hp_ne_bot (𝓞 K)
    rw [← Set.ncard_coe_finset S, hcoe]
    exact hsplit.2
  have hsum : ∑ Q ∈ S, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = S.card := by
    rw [hcard]
    have : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := Fintype.ofFinite _
    have h1 := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K)
      (p := Ideal.span {(p : ℤ)})
    rw [NumberField.RingOfIntegers.rank K] at h1
    rw [← h1]
    exact Finset.sum_bij (fun Q hQ => ⟨Q, (IsDedekindDomain.mem_primesOverFinset_iff
      hp_ne_bot (𝓞 K)).mp hQ⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun q _ =>
        ⟨q.1, (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mpr q.2, rfl⟩)
      (fun _ _ => rfl)
  have hge1 : ∀ Q ∈ S, 1 ≤ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
    intro Q hQ
    have hQ' := (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mp hQ
    have : Q.IsPrime := hQ'.1
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ'.2
    have he : 0 < Q.ramificationIdx ℤ :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' (R := ℤ) (S := 𝓞 K)
        (p := Ideal.span {(p : ℤ)}) (q := Q) hp_ne_bot
    have hf : 0 < Q.inertiaDeg ℤ := by
      have : Q.IsMaximal := hQ'.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne_bot Q)
      have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) Q
      rw [Int.natAbs_natCast] at h1
      obtain ⟨q, f, hf_pos, _, hq_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
      by_contra h0
      have hf0 : Q.inertiaDeg ℤ = 0 := by omega
      rw [hf0, pow_zero] at h1
      have hgt1 : 1 < Ideal.absNorm Q := by
        rw [hnorm]; exact Nat.one_lt_pow hf_pos.ne' hq_prime.one_lt
      omega
    exact Nat.mul_pos he hf
  have heq1 : P.ramificationIdx ℤ * P.inertiaDeg ℤ = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ := by
      have := hge1 P hP; omega
    have hrest : (S.erase P).card ≤ ∑ Q ∈ S.erase P, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
      calc (S.erase P).card = ∑ _Q ∈ S.erase P, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun Q hQ => hge1 Q (Finset.mem_of_mem_erase hQ)
    have hsplit_sum := Finset.add_sum_erase S
      (fun Q => Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) hP
    have hcard_er := Finset.card_erase_add_one hP
    omega
  exact mul_eq_one.mp heq1

/-- At a completely split prime `p`, `primeVonMangoldtCoeff K Set.univ p = [K : ℚ] * log p`. -/
private lemma primeVonMangoldtCoeff_univ_eq_of_splitsCompletely
    {K : Type*} [Field K] [NumberField K] {p : ℕ} (hsplit : SplitsCompletelyIn K p) :
    TauCeti.primeVonMangoldtCoeff K Set.univ p = (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := by
  have hp : p.Prime := hsplit.1
  have hp_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [hp.ne_zero]
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  set S := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hcard : S.card = Module.finrank ℚ K := by
    have hcoe : (S : Set (Ideal (𝓞 K))) = Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
      IsDedekindDomain.coe_primesOverFinset hp_ne_bot (𝓞 K)
    rw [← Set.ncard_coe_finset S, hcoe]
    exact hsplit.2
  have hbij : (TauCeti.normFiber K p).card = S.card := by
    refine Finset.card_bij (fun I _ => (I : Ideal (𝓞 K))) (fun I hI => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun P hP => ?_)
    · have hnorm : Ideal.absNorm (I : Ideal (𝓞 K)) = p := (TauCeti.mem_normFiber K).mp hI
      obtain ⟨hmax, hlo⟩ := isMaximal_and_liesOver_of_absNorm_prime hp hnorm
      exact (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mpr ⟨hmax.isPrime, hlo⟩
    · have hP' := (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mp hP
      have : P.IsPrime := hP'.1
      have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
      have hne0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne_bot P
      have hnorm : Ideal.absNorm P = p := by
        have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
        rw [Int.natAbs_natCast,
          (ramificationIdx_and_inertiaDeg_eq_one_of_splitsCompletely hsplit hP).2, pow_one] at h1
        exact h1.symm
      exact ⟨⟨P, mem_nonZeroDivisors_of_ne_zero hne0⟩, (TauCeti.mem_normFiber K).mpr hnorm, rfl⟩
  rw [TauCeti.primeVonMangoldtCoeff_apply]
  have hval : ∀ I ∈ TauCeti.normFiber K p,
      TauCeti.primeVonMangoldtWeight K Set.univ I = Real.log (p : ℝ) := by
    intro I hI
    have hnorm : Ideal.absNorm (I : Ideal (𝓞 K)) = p := (TauCeti.mem_normFiber K).mp hI
    obtain ⟨hmax, _⟩ := isMaximal_and_liesOver_of_absNorm_prime hp hnorm
    have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
    let 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨(I : Ideal (𝓞 K)), hmax.isPrime, hI_ne⟩
    have heq : 𝔭.asIdeal ^ 1 = (I : Ideal (𝓞 K)) := by simp [𝔭]
    rw [TauCeti.primeVonMangoldtWeight_of_pow_of_mem (S := Set.univ) (Set.mem_univ 𝔭) one_pos heq]
    simp [𝔭, hnorm]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hbij, hcard]

/-- In a Galois number field `K / ℚ`, the total contribution to `ψ_K(x)` of rational primes `p ≤ x`
that do NOT split completely in `K` is bounded by `log |discr K|` (every norm-`p` ideal above such
`p` is ramified and hence divides `differentIdeal ℤ (𝓞 K)`). -/
private lemma sum_primeVonMangoldtCoeff_not_splits_le_log_discr
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidablePred (SplitsCompletelyIn K)] (x : ℝ) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ SplitsCompletelyIn K p),
        TauCeti.primeVonMangoldtCoeff K Set.univ p ≤
      Real.log ((NumberField.discr K).natAbs : ℝ) := by
  set B : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ SplitsCompletelyIn K p)
  classical
  set R : Finset (Ideal (𝓞 K))⁰ := B.biUnion (fun p => TauCeti.normFiber K p)
  have hdisj : Set.PairwiseDisjoint (B : Set ℕ) (fun p => TauCeti.normFiber K p) := by
    intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro I hIp hIq
    exact hpq (((TauCeti.mem_normFiber K).mp hIp).symm.trans ((TauCeti.mem_normFiber K).mp hIq))
  have hsum_R : ∑ p ∈ B, TauCeti.primeVonMangoldtCoeff K Set.univ p =
      ∑ I ∈ R, Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
    simp_rw [TauCeti.primeVonMangoldtCoeff_apply]
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨p, hpB, hIp⟩ := Finset.mem_biUnion.mp hI
    have hp : p.Prime := (Finset.mem_filter.mp hpB).2.1
    have hnorm : Ideal.absNorm (I : Ideal (𝓞 K)) = p := (TauCeti.mem_normFiber K).mp hIp
    obtain ⟨hmax, _⟩ := isMaximal_and_liesOver_of_absNorm_prime hp hnorm
    let 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨(I : Ideal (𝓞 K)), hmax.isPrime, nonZeroDivisors.ne_zero I.2⟩
    rw [TauCeti.primeVonMangoldtWeight_of_pow_of_mem (S := Set.univ) (Set.mem_univ 𝔭) one_pos
      (by simp [𝔭])]
  have hmem_dvd : ∀ I ∈ R, (I : Ideal (𝓞 K)).IsMaximal ∧
      (I : Ideal (𝓞 K)) ∣ differentIdeal ℤ (𝓞 K) := by
    intro I hI
    obtain ⟨p, hpB, hIp⟩ := Finset.mem_biUnion.mp hI
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpB).2.1
    have hnot_split : ¬ SplitsCompletelyIn K p := (Finset.mem_filter.mp hpB).2.2
    have hnorm : Ideal.absNorm (I : Ideal (𝓞 K)) = p := (TauCeti.mem_normFiber K).mp hIp
    obtain ⟨hmax, hlo⟩ := isMaximal_and_liesOver_of_absNorm_prime hp_prime hnorm
    have : (I : Ideal (𝓞 K)).IsPrime := hmax.isPrime
    have : (I : Ideal (𝓞 K)).LiesOver (Ideal.span {(p : ℤ)}) := hlo
    refine ⟨hmax, ?_⟩
    rw [← TauCeti.differentIdeal_ringOfIntegers_rat_eq_int (K := K), dvd_differentIdeal_iff]
    intro hunram
    have hf_eq : (I : Ideal (𝓞 K)).inertiaDeg ℤ = 1 := by
      have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) (I : Ideal (𝓞 K))
      rw [Int.natAbs_natCast, hnorm] at h1
      exact Nat.pow_right_injective hp_prime.two_le (by simpa using h1)
    have hmul := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt
      (K := K) (p := p) (I : Ideal (𝓞 K))
    rw [hf_eq, mul_one] at hmul
    exact hnot_split ⟨hp_prime, hmul⟩
  have hprod_dvd : (∏ I ∈ R, (I : Ideal (𝓞 K))) ∣ differentIdeal ℤ (𝓞 K) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun I hI => (hmem_dvd I hI).2)
    intro I₁ hI₁ I₂ hI₂ hne
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((hmem_dvd I₁ hI₁).1.coprime_of_ne (hmem_dvd I₂ hI₂).1 (Subtype.coe_ne_coe.mpr hne))
  have hnorm_dvd : (∏ I ∈ R, Ideal.absNorm (I : Ideal (𝓞 K))) ∣ (NumberField.discr K).natAbs := by
    rw [← NumberField.absNorm_differentIdeal K (𝓞 K), ← map_prod]
    exact map_dvd Ideal.absNorm hprod_dvd
  have hprod_pos : 0 < ∏ I ∈ R, Ideal.absNorm (I : Ideal (𝓞 K)) := by
    refine Finset.prod_pos fun I hI => ?_
    obtain ⟨p, hpB, hIp⟩ := Finset.mem_biUnion.mp hI
    rw [(TauCeti.mem_normFiber K).mp hIp]
    exact (Finset.mem_filter.mp hpB).2.1.pos
  have hprod_le : ∏ I ∈ R, Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (NumberField.discr K).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hnorm_dvd
  rw [hsum_R, ← Real.log_prod (fun I hI => by
    obtain ⟨p, hpB, hIp⟩ := Finset.mem_biUnion.mp hI
    rw [(TauCeti.mem_normFiber K).mp hIp]
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hpB).2.1.ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)

/-! ### 3. Chebyshev lower bound for completely split primes under Dedekind GRH -/

/-- Under `DedekindRiemannHypothesis K` for Galois `K / ℚ`, for all `t ≥ 4`:
`[K : ℚ] * θ_1(t) ≥ t - log |Δ_K| - (C_ef + 1) * √t * log t * (log |Δ_K| + [K : ℚ] * log t)`. -/
private lemma split_theta_lower_bound {C_ef : ℝ}
    (hCef : ∀ (L : StandardLData),
      (∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.re = 1 / 2) →
      ∀ {x y u : ℝ}, 4 ≤ x → y ≤ x → x ≤ u → u - y = Real.sqrt x →
        ‖(rieszPsi1C L.vonMangoldtCoeff u - rieszPsi1C L.vonMangoldtCoeff y) / (Real.sqrt x : ℂ) -
            (L.poleOrderAtOne : ℂ) * (x : ℂ)‖ ≤
          C_ef * Real.sqrt x * Real.log x *
            (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log x))
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidablePred (SplitsCompletelyIn K)]
    (hDRH : DedekindRiemannHypothesis K) {t : ℝ} (ht : 4 ≤ t) :
    t - Real.log ((NumberField.discr K).natAbs : ℝ) -
        (C_ef + 1) * Real.sqrt t * Real.log t *
          (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log t) ≤
      (Module.finrank ℚ K : ℝ) *
        ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p),
          Real.log (p : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  set L := dedekindStandardLData K
  have hRH := dedekindStandardLData_re_eq_half K hDRH
  have hmain := hCef L hRH ht (by linarith) le_rfl (by ring : t - (t - Real.sqrt t) = Real.sqrt t)
  have hpo : (L.poleOrderAtOne : ℂ) = 1 := by
    rw [dedekindStandardLData_poleOrderAtOne]; simp
  have hcond : (L.data.conductor : ℕ) = (NumberField.discr K).natAbs :=
    dedekindStandardLData_conductor K
  have hdeg : (L.data.degree : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rw [dedekindStandardLData_degree]
  rw [hpo, one_mul, hcond, hdeg] at hmain
  set a : ℕ → ℝ := fun n => TauCeti.primeVonMangoldtCoeff K Set.univ n
  have ha_nn : ∀ n, 0 ≤ a n := fun n => TauCeti.primeVonMangoldtCoeff_nonneg Set.univ n
  have hreal_eq :
      (rieszPsi1C L.vonMangoldtCoeff t - rieszPsi1C L.vonMangoldtCoeff (t - Real.sqrt t)) /
          (Real.sqrt t : ℂ) - (t : ℂ) =
        ((((rieszPsi1 a t - rieszPsi1 a (t - Real.sqrt t)) / Real.sqrt t - t) : ℝ) : ℂ) := by
    have hfun : L.vonMangoldtCoeff = fun n => (a n : ℂ) :=
      funext fun n => dedekindStandardLData_vonMangoldtCoeff K n
    rw [hfun, ← ofReal_rieszPsi1 a t, ← ofReal_rieszPsi1 a (t - Real.sqrt t)]
    push_cast; rfl
  rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs] at hmain
  have hdiff_ge : t - C_ef * Real.sqrt t * Real.log t *
      (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log t) ≤
      (rieszPsi1 a t - rieszPsi1 a (t - Real.sqrt t)) / Real.sqrt t := by
    linarith [neg_abs_le ((rieszPsi1 a t - rieszPsi1 a (t - Real.sqrt t)) / Real.sqrt t - t)]
  have hpsi_ge : (rieszPsi1 a t - rieszPsi1 a (t - Real.sqrt t)) / Real.sqrt t ≤ summatory a t :=
    rieszPsi1_sub_div_le_summatory ha_nn hsq_pos
  -- Split `summatory a t` into completely split primes, non-split primes, and non-primes.
  have hsplit_sum : summatory a t =
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p), a p) +
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ ¬ SplitsCompletelyIn K p), a p) +
      (∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m => ¬ m.Prime), a m) := by
    rw [summatory_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊t⌋₊) Nat.Prime]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime)
      (SplitsCompletelyIn K)]
    simp [Finset.filter_filter]
  have hpart1 : ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p), a p =
      (Module.finrank ℚ K : ℝ) *
        ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p),
          Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact primeVonMangoldtCoeff_univ_eq_of_splitsCompletely (Finset.mem_filter.mp hp).2.2
  have hpart2 : ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧
    ¬ SplitsCompletelyIn K p), a p ≤
      Real.log ((NumberField.discr K).natAbs : ℝ) :=
    sum_primeVonMangoldtCoeff_not_splits_le_log_discr K t
  have hpart3 : ∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m => ¬ m.Prime), a m ≤
      (Module.finrank ℚ K : ℝ) * Real.sqrt t * Real.log t := by
    calc ∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m => ¬ m.Prime), a m
        ≤ ∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m => ¬ m.Prime),
            (Module.finrank ℚ K : ℝ) * Λ m :=
          Finset.sum_le_sum fun m _ => primeVonMangoldtCoeff_univ_le_finrank_mul_vonMangoldt K m
      _ = (Module.finrank ℚ K : ℝ) *
            ∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m => ¬ m.Prime), Λ m :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Module.finrank ℚ K : ℝ) * (Real.sqrt t * Real.log t) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_nonprime_le (by linarith)) (Nat.cast_nonneg _)
      _ = (Module.finrank ℚ K : ℝ) * Real.sqrt t * Real.log t := by ring
  have hlogt_ge1 : (1 : ℝ) ≤ Real.log t := by
    have : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) this
  have hlogD_nn : 0 ≤ Real.log ((NumberField.discr K).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)))
  have hpart3_le : (Module.finrank ℚ K : ℝ) * Real.sqrt t * Real.log t ≤
      Real.sqrt t * Real.log t *
        (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log t) := by
    have hdeg_le : (Module.finrank ℚ K : ℝ) ≤
        Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log t := by
      have : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
      nlinarith
    calc (Module.finrank ℚ K : ℝ) * Real.sqrt t * Real.log t
        = Real.sqrt t * Real.log t * (Module.finrank ℚ K : ℝ) := by ring
      _ ≤ Real.sqrt t * Real.log t *
            (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log t) :=
          mul_le_mul_of_nonneg_left hdeg_le (by positivity)
  linarith

/-- Over `ℚ`, `primeVonMangoldtCoeff ℚ Set.univ n = Λ n`. -/
private lemma primeVonMangoldtCoeff_rat_univ (n : ℕ) :
    TauCeti.primeVonMangoldtCoeff ℚ Set.univ n = Λ n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    rw [← hv, TauCeti.primeVonMangoldtCoeff_rat_natGenerator_pow Set.univ v hk, hv,
      vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
    simp
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hn,
      vonMangoldt_eq_zero_iff.mpr hn]

/-- Upper Chebyshev bound for `ℚ` under `DedekindRiemannHypothesis ℚ`:
for all `t ≥ 4`, `θ(t) ≤ t + C_ef * √t * (log t)^2`. -/
private lemma rat_theta_upper_bound {C_ef : ℝ}
    (hCef : ∀ (L : StandardLData),
      (∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.re = 1 / 2) →
      ∀ {x y u : ℝ}, 4 ≤ x → y ≤ x → x ≤ u → u - y = Real.sqrt x →
        ‖(rieszPsi1C L.vonMangoldtCoeff u - rieszPsi1C L.vonMangoldtCoeff y) / (Real.sqrt x : ℂ) -
            (L.poleOrderAtOne : ℂ) * (x : ℂ)‖ ≤
          C_ef * Real.sqrt x * Real.log x *
            (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log x))
    (hRHQ : DedekindRiemannHypothesis ℚ) {t : ℝ} (ht : 4 ≤ t) :
    ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) ≤
      t + C_ef * Real.sqrt t * (Real.log t) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  set L := dedekindStandardLData ℚ
  have hRH := dedekindStandardLData_re_eq_half ℚ hRHQ
  have hmain := hCef L hRH ht le_rfl (by linarith) (by ring : t + Real.sqrt t - t = Real.sqrt t)
  have hpo : (L.poleOrderAtOne : ℂ) = 1 := by
    rw [dedekindStandardLData_poleOrderAtOne]; simp
  have hcond : (L.data.conductor : ℕ) = 1 := by
    rw [dedekindStandardLData_conductor, NumberField.discr_rat]; norm_num
  have hdeg : (L.data.degree : ℝ) = 1 := by
    rw [dedekindStandardLData_degree]; simp
  rw [hpo, one_mul, hcond, hdeg, Nat.cast_one, Real.log_one, zero_add, one_mul] at hmain
  have hcoeff : ∀ n, L.vonMangoldtCoeff n = (Λ n : ℂ) := fun n => by
    rw [dedekindStandardLData_vonMangoldtCoeff, primeVonMangoldtCoeff_rat_univ]
  have hreal_eq :
      (rieszPsi1C L.vonMangoldtCoeff (t + Real.sqrt t) - rieszPsi1C L.vonMangoldtCoeff t) /
          (Real.sqrt t : ℂ) - (t : ℂ) =
        ((((rieszPsi1 Λ (t + Real.sqrt t) - rieszPsi1 Λ t) / Real.sqrt t - t) : ℝ) : ℂ) := by
    have hfun : L.vonMangoldtCoeff = fun n => (Λ n : ℂ) := funext hcoeff
    rw [hfun, ← ofReal_rieszPsi1 Λ (t + Real.sqrt t), ← ofReal_rieszPsi1 Λ t]
    push_cast; rfl
  rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs] at hmain
  have hpsi_le : summatory Λ t ≤ (rieszPsi1 Λ (t + Real.sqrt t) - rieszPsi1 Λ t) / Real.sqrt t :=
    summatory_le_rieszPsi1_add_div (fun _ => vonMangoldt_nonneg) hsq_pos ht0.le
  have hθ_le : ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) ≤ summatory Λ t := by
    rw [summatory_eq_sum]
    calc ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Λ p :=
          Finset.sum_congr rfl fun p hp =>
            (vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, Λ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            vonMangoldt_nonneg
  have hbd : (rieszPsi1 Λ (t + Real.sqrt t) - rieszPsi1 Λ t) / Real.sqrt t - t ≤
      C_ef * Real.sqrt t * (Real.log t) ^ 2 := by
    calc (rieszPsi1 Λ (t + Real.sqrt t) - rieszPsi1 Λ t) / Real.sqrt t - t
        ≤ |(rieszPsi1 Λ (t + Real.sqrt t) - rieszPsi1 Λ t) / Real.sqrt t - t| := le_abs_self _
      _ ≤ C_ef * Real.sqrt t * Real.log t * Real.log t := hmain
      _ = C_ef * Real.sqrt t * (Real.log t) ^ 2 := by ring
  linarith

/-! ### 4. Proposition `prop:number_of_primes` (`conp.tex`) -/

/-- Lower bound on `∫_4^x ((finrank ℚ K) * θ₁(t) - θ₀(t)) / (t * (log t)^2) dt`, factored out
from `effective_chebotarev_splitPrimeCount_ge_four` to keep elaboration well within heartbeats. -/
private lemma integral_diffFn_ge_four {C_ef B D : ℝ} (hCef_pos : 0 < C_ef) (hB_pos : 0 < B)
    {x : ℝ} (hx4 : 4 ≤ x) {diffFn : ℝ → ℝ} (hint_4x : IntervalIntegrable diffFn volume 4 x)
    (hdiff_ge4 : ∀ t ∈ Set.Icc (4 : ℝ) x,
      -D - (2 * C_ef + 1) * Real.sqrt t * Real.log t * B ≤ diffFn t * (t * (Real.log t) ^ 2)) :
    -D * ((Real.log 4)⁻¹ - (Real.log x)⁻¹) -
      (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x ≤ ∫ t in (4 : ℝ)..x, diffFn t := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlb_int1 : IntervalIntegrable
      (fun t : ℝ => -D * (t * (Real.log t) ^ 2)⁻¹) volume 4 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hx4] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (continuousAt_const.mul ((continuousAt_id.mul
      ((Real.continuousAt_log ht_pos.ne').pow 2)).inv₀
      (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_pos.ne')))).continuousWithinAt
  have hlb_int2 : IntervalIntegrable
      (fun t : ℝ => (2 * C_ef + 1) * B * (Real.log 2)⁻¹ * (Real.sqrt t)⁻¹) volume 4 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hx4] at ht
    exact (continuousAt_const.mul ((Real.continuous_sqrt.continuousAt).inv₀
      (Real.sqrt_pos.mpr (by linarith [ht.1])).ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on hx4 (hlb_int1.sub hlb_int2) hint_4x
    fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hlogt_ge : Real.log 2 ≤ Real.log t :=
        Real.log_le_log (by norm_num) (by linarith [ht.1])
      have hden_pos : 0 < t * (Real.log t) ^ 2 := by positivity
      have h1 := div_le_div_of_nonneg_right (hdiff_ge4 t ht) hden_pos.le
      rw [mul_div_cancel_right₀ _ hden_pos.ne'] at h1
      have hterm2 : Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2) ≤
          (Real.log 2)⁻¹ * (Real.sqrt t)⁻¹ := by
        have hsimp : Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2) =
            (Real.log t)⁻¹ * (Real.sqrt t)⁻¹ := by
          have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
          have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
          field_simp [ht_pos.ne', hlogt_pos.ne', hs_ne]; nlinarith
        rw [hsimp]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hlog2_pos hlogt_ge) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ (2 * C_ef + 1) * B)
      have heq_l : (-D - (2 * C_ef + 1) * Real.sqrt t * Real.log t * B) / (t * (Real.log t) ^ 2) =
          -D * (t * (Real.log t) ^ 2)⁻¹ -
            (2 * C_ef + 1) * B * (Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2)) := by ring
      rw [heq_l] at h1; linarith
  have hsqrt_int : (∫ t in (4 : ℝ)..x, (Real.sqrt t)⁻¹) = 2 * Real.sqrt x - 4 := by
    have hderiv : ∀ t ∈ Set.uIcc (4 : ℝ) x, HasDerivAt (fun u : ℝ => 2 * Real.sqrt u)
        ((Real.sqrt t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hx4] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hsqrt_fun : (fun u : ℝ => 2 * Real.sqrt u) = fun u : ℝ => 2 * u ^ (1 / 2 : ℝ) := by
        funext u; rw [Real.sqrt_eq_rpow]
      rw [hsqrt_fun]
      have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht_pos.ne')).const_mul 2
      convert h1 using 1
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg ht_pos.le]
      ring
    have hint_sq : IntervalIntegrable (fun t : ℝ => (Real.sqrt t)⁻¹) volume 4 x := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx4] at ht
      exact ((Real.continuous_sqrt.continuousAt).inv₀
        (Real.sqrt_pos.mpr (by linarith [ht.1])).ne').continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sq
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4] at hftc; linarith
  rw [intervalIntegral.integral_sub hlb_int1 hlb_int2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv_mul_log_sq (by norm_num) hx4,
    hsqrt_int] at hmono
  have hstep : (2 * C_ef + 1) * B * (Real.log 2)⁻¹ * (2 * Real.sqrt x - 4) ≤
      (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x := by
    have hnn : 0 ≤ (2 * C_ef + 1) * B * (Real.log 2)⁻¹ := by positivity
    calc (2 * C_ef + 1) * B * (Real.log 2)⁻¹ * (2 * Real.sqrt x - 4)
        ≤ (2 * C_ef + 1) * B * (Real.log 2)⁻¹ * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x := by ring
  linarith

/-- Large-`x` (`4 ≤ x`) case of `effective_chebotarev_splitPrimeCount`, factored out to keep
elaboration fast. -/
private lemma effective_chebotarev_splitPrimeCount_ge_four {C_ef : ℝ} (hCef_pos : 0 < C_ef)
    (hCef : ∀ (L : StandardLData),
      (∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.re = 1 / 2) →
      ∀ {x y u : ℝ}, 4 ≤ x → y ≤ x → x ≤ u → u - y = Real.sqrt x →
        ‖(rieszPsi1C L.vonMangoldtCoeff u - rieszPsi1C L.vonMangoldtCoeff y) / (Real.sqrt x : ℂ) -
            (L.poleOrderAtOne : ℂ) * (x : ℂ)‖ ≤
          C_ef * Real.sqrt x * Real.log x *
            (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log x))
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hDRH : DedekindRiemannHypothesis K) (hRHQ : DedekindRiemannHypothesis ℚ)
    {x : ℝ} (hx4 : 4 ≤ x) :
    let c : ℝ := 5 * (2 * C_ef + 1) + 40
    (primeCount x : ℝ) - Real.log ((NumberField.discr K).natAbs : ℝ) -
        c * Real.sqrt x *
          (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x) ≤
      (Module.finrank ℚ K : ℝ) * (splitPrimeCount K x : ℝ) := by
  intro c
  classical
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdeg_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlogD_nn : 0 ≤ Real.log ((NumberField.discr K).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hsqx_ge1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  set B : ℝ := Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x
  have hB_ge : Real.log 2 ≤ B := by nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le hlog2_pos hB_ge
  let θ1 : ℝ → ℝ := fun t =>
    ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p), Real.log (p : ℝ)
  let θ0 : ℝ → ℝ := fun t =>
    ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ True), Real.log (p : ℝ)
  obtain ⟨hint1, habel1⟩ := abel_prime_card_eq (SplitsCompletelyIn K) hx2
  obtain ⟨hint0, habel0⟩ := abel_prime_card_eq (fun _ => True) hx2
  have hsplit_eq : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧
      SplitsCompletelyIn K p)).card : ℝ) = (splitPrimeCount K x : ℝ) := by
    rw [splitPrimeCount_eq_card]
    congr 2; ext p; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2⟩⟩
  have hpi_eq : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ True)).card : ℝ) =
      (primeCount x : ℝ) := by
    unfold primeCount; simp
  rw [hsplit_eq] at habel1
  rw [hpi_eq] at habel0
  have hdiff_ge4 : ∀ t ∈ Set.Icc (4 : ℝ) x,
      -Real.log ((NumberField.discr K).natAbs : ℝ) -
        (2 * C_ef + 1) * Real.sqrt t * Real.log t * B ≤
      (Module.finrank ℚ K : ℝ) * θ1 t - θ0 t := by
    intro t ht
    have h1 := split_theta_lower_bound hCef K hDRH ht.1
    have h2 := rat_theta_upper_bound hCef hRHQ ht.1
    have hθ0_eq : θ0 t = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
      simp [θ0]
    rw [hθ0_eq]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlogt_le : Real.log t ≤ Real.log x := Real.log_le_log (by linarith [ht.1]) ht.2
    have hBt_le : Real.log ((NumberField.discr K).natAbs : ℝ) +
        (Module.finrank ℚ K : ℝ) * Real.log t ≤ B := by dsimp only [B]; nlinarith
    have hlogt_le_B : Real.log t ≤ B := by
      calc Real.log t ≤ (Module.finrank ℚ K : ℝ) * Real.log t := by nlinarith
        _ ≤ B := by dsimp only [B]; linarith
    have hA : (C_ef + 1) * Real.sqrt t * Real.log t *
        (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log t) ≤
        (C_ef + 1) * Real.sqrt t * Real.log t * B :=
      mul_le_mul_of_nonneg_left hBt_le (by positivity)
    have hC : C_ef * Real.sqrt t * (Real.log t) ^ 2 ≤ C_ef * Real.sqrt t * Real.log t * B := by
      calc C_ef * Real.sqrt t * (Real.log t) ^ 2
          = C_ef * Real.sqrt t * Real.log t * Real.log t := by ring
        _ ≤ C_ef * Real.sqrt t * Real.log t * B :=
          mul_le_mul_of_nonneg_left hlogt_le_B (by positivity)
    linarith
  have hdiff_small : ∀ t ∈ Set.Icc (2 : ℝ) 4, -(4 * Real.log 4) ≤
      (Module.finrank ℚ K : ℝ) * θ1 t - θ0 t := by
    intro t ht
    have h1_nn : 0 ≤ (Module.finrank ℚ K : ℝ) * θ1 t := by
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p hp => ?_)
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)
    have h0_le : θ0 t ≤ 4 * Real.log 4 := by
      have hcard : ((Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ True)).card ≤ 4 := by
        calc ((Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ True)).card
            ≤ (Finset.Icc 1 ⌊t⌋₊).card := Finset.card_filter_le _ _
          _ = ⌊t⌋₊ := by simp
          _ ≤ 4 := Nat.floor_le_of_le (by norm_num; exact ht.2)
      calc θ0 t ≤ ∑ _p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ True), Real.log 4 :=
            Finset.sum_le_sum fun p hp => Real.log_le_log
              (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos)
              ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
                ((Nat.floor_le (by linarith [ht.1])).trans ht.2))
        _ = (((Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ True)).card : ℝ) * Real.log 4 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * Real.log 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (Real.log_nonneg (by norm_num))
    linarith
  let diffFn : ℝ → ℝ := fun t => ((Module.finrank ℚ K : ℝ) * θ1 t - θ0 t) / (t * (Real.log t) ^ 2)
  have hcomb_eq : (Module.finrank ℚ K : ℝ) * (splitPrimeCount K x : ℝ) - (primeCount x : ℝ) =
      ((Module.finrank ℚ K : ℝ) * θ1 x - θ0 x) / Real.log x + ∫ t in (2 : ℝ)..x, diffFn t := by
    have hint1' : IntervalIntegrable
        (fun t => (Module.finrank ℚ K : ℝ) * (θ1 t / (t * (Real.log t) ^ 2))) volume 2 x :=
      hint1.const_mul _
    have hsub_int := intervalIntegral.integral_sub hint1' hint0
    have hfun : (fun t => (Module.finrank ℚ K : ℝ) * (θ1 t / (t * (Real.log t) ^ 2)) -
        θ0 t / (t * (Real.log t) ^ 2)) = diffFn := by funext t; dsimp only [diffFn]; ring
    rw [hfun, intervalIntegral.integral_const_mul] at hsub_int
    rw [habel1, habel0, hsub_int]
    dsimp only [θ1, θ0]
    ring
  have hint_diff : IntervalIntegrable diffFn volume 2 x := by
    have hfun : diffFn = fun t => (Module.finrank ℚ K : ℝ) * (θ1 t / (t * (Real.log t) ^ 2)) -
        θ0 t / (t * (Real.log t) ^ 2) := by funext t; dsimp only [diffFn]; ring
    rw [hfun]; exact (hint1.const_mul _).sub hint0
  have h4_mem : (4 : ℝ) ∈ Set.uIcc (2 : ℝ) x := by
    rw [Set.uIcc_of_le hx2]; exact ⟨by norm_num, hx4⟩
  have hint_24 : IntervalIntegrable diffFn volume 2 4 :=
    hint_diff.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h4_mem)
  have hint_4x : IntervalIntegrable diffFn volume 4 x :=
    hint_diff.mono_set (Set.uIcc_subset_uIcc h4_mem Set.right_mem_uIcc)
  have h24_ge : -(4 * Real.log 4) * ((Real.log 2)⁻¹ - (Real.log 4)⁻¹) ≤
      ∫ t in (2 : ℝ)..4, diffFn t := by
    have hlow_int : IntervalIntegrable (fun t : ℝ => -(4 * Real.log 4) * (t * (Real.log t) ^ 2)⁻¹)
        volume 2 4 := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact (continuousAt_const.mul ((continuousAt_id.mul
        ((Real.continuousAt_log ht_pos.ne').pow 2)).inv₀
        (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_pos.ne')))).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 4) hlow_int hint_24
      fun t ht => by
        dsimp only [diffFn]; rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hdiff_small t ht) (by
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity)
    rw [intervalIntegral.integral_const_mul, integral_inv_mul_log_sq le_rfl (by norm_num)] at hmono
    exact hmono
  have h4x_ge : -Real.log ((NumberField.discr K).natAbs : ℝ) * ((Real.log 4)⁻¹ - (Real.log x)⁻¹) -
      (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x ≤ ∫ t in (4 : ℝ)..x, diffFn t :=
    integral_diffFn_ge_four hCef_pos hB_pos hx4 hint_4x fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hden_ne : t * (Real.log t) ^ 2 ≠ 0 := by positivity
      dsimp only [diffFn]
      rw [div_mul_cancel₀ _ hden_ne]
      exact hdiff_ge4 t ht
  have hbd_x : -Real.log ((NumberField.discr K).natAbs : ℝ) * (Real.log x)⁻¹ -
      (2 * C_ef + 1) * Real.sqrt x * B ≤
      ((Module.finrank ℚ K : ℝ) * θ1 x - θ0 x) / Real.log x := by
    have h1 := div_le_div_of_nonneg_right (hdiff_ge4 x ⟨hx4, le_rfl⟩) hlogx_pos.le
    have heq : (-Real.log ((NumberField.discr K).natAbs : ℝ) -
        (2 * C_ef + 1) * Real.sqrt x * Real.log x * B) / Real.log x =
        -Real.log ((NumberField.discr K).natAbs : ℝ) * (Real.log x)⁻¹ -
          (2 * C_ef + 1) * Real.sqrt x * B := by field_simp [hlogx_pos.ne']
    linarith
  have hsplit_int : (∫ t in (2 : ℝ)..x, diffFn t) =
      (∫ t in (2 : ℝ)..4, diffFn t) + (∫ t in (4 : ℝ)..x, diffFn t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_24 hint_4x).symm
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hD_term : Real.log ((NumberField.discr K).natAbs : ℝ) * (Real.log 4)⁻¹ ≤
      Real.log ((NumberField.discr K).natAbs : ℝ) := by
    have hinv_le1 : (Real.log 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [hlog4_eq]; linarith)
    nlinarith
  have hsmall_term : (4 * Real.log 4) * ((Real.log 2)⁻¹ - (Real.log 4)⁻¹) ≤
      40 * Real.sqrt x * B := by
    have hval : (4 * Real.log 4) * ((Real.log 2)⁻¹ - (Real.log 4)⁻¹) = 4 := by
      rw [hlog4_eq]; field_simp [hlog2_pos.ne']; ring
    rw [hval]
    have hmul := mul_le_mul_of_nonneg_left hsqx_ge1 (by norm_num : (0 : ℝ) ≤ 40)
    have hmul2 := mul_le_mul hmul (hlog2_ge.trans hB_ge) (by positivity) (by positivity)
    linarith
  have hmain_err : (2 * C_ef + 1) * Real.sqrt x * B +
      (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x ≤
      5 * (2 * C_ef + 1) * Real.sqrt x * B := by
    have h2div : 2 / Real.log 2 ≤ 4 := by rw [div_le_iff₀ hlog2_pos]; linarith [hlog2_ge]
    have hnn : 0 ≤ (2 * C_ef + 1) * B * Real.sqrt x := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2div hnn
    have h1 : (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x =
        (2 * C_ef + 1) * B * Real.sqrt x * (2 / Real.log 2) := by ring
    have h2 : (2 * C_ef + 1) * B * Real.sqrt x * 4 =
        4 * ((2 * C_ef + 1) * Real.sqrt x * B) := by ring
    linarith [h1, h2, hmul]
  have hsum_step :
      -Real.log ((NumberField.discr K).natAbs : ℝ) * (Real.log 4)⁻¹ -
        (4 * Real.log 4) * ((Real.log 2)⁻¹ - (Real.log 4)⁻¹) -
        ((2 * C_ef + 1) * Real.sqrt x * B +
          (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x) ≤
      (Module.finrank ℚ K : ℝ) * (splitPrimeCount K x : ℝ) - (primeCount x : ℝ) := by
    rw [hcomb_eq, hsplit_int]
    have hadd := add_le_add hbd_x (add_le_add h24_ge h4x_ge)
    linarith
  have hcomb_all : -Real.log ((NumberField.discr K).natAbs : ℝ) - c * Real.sqrt x * B ≤
      (Module.finrank ℚ K : ℝ) * (splitPrimeCount K x : ℝ) - (primeCount x : ℝ) := by
    have hleft : -Real.log ((NumberField.discr K).natAbs : ℝ) - c * Real.sqrt x * B ≤
        -Real.log ((NumberField.discr K).natAbs : ℝ) * (Real.log 4)⁻¹ -
          (4 * Real.log 4) * ((Real.log 2)⁻¹ - (Real.log 4)⁻¹) -
          ((2 * C_ef + 1) * Real.sqrt x * B +
            (2 * C_ef + 1) * B * (2 / Real.log 2) * Real.sqrt x) := by
      dsimp only [c]; linarith [hD_term, hsmall_term, hmain_err]
    exact hleft.trans hsum_step
  linarith [hcomb_all]

/-- **Proposition `prop:number_of_primes` (`conp.tex`)**: there exists an absolute constant `c > 0`
such that for every finite Galois extension `K / ℚ`, assuming `DedekindRiemannHypothesis K` and
`DedekindRiemannHypothesis ℚ`, and every `x ≥ 2`,
`π₁(x) ≥ (1 / [K : ℚ]) * (π(x) - log |Δ_K| - c * √x * log(|Δ_K| * x ^ [K : ℚ]))`. -/
theorem effective_chebotarev_splitPrimeCount :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K],
        DedekindRiemannHypothesis K → DedekindRiemannHypothesis ℚ →
        ∀ x : ℝ, 2 ≤ x →
          ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) *
            ((primeCount x : ℝ) - Real.log ((NumberField.discr K).natAbs : ℝ) -
              c * Real.sqrt x *
                Real.log (((NumberField.discr K).natAbs : ℝ) * x ^ Module.finrank ℚ K)) ≤
            (splitPrimeCount K x : ℝ) := by
  obtain ⟨C_ef, hCef_pos, hCef⟩ := StandardLData.exists_rieszPsi1_diff_bound_of_re_eq_half
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set c : ℝ := 5 * (2 * C_ef + 1) + 40
  refine ⟨c, by positivity, fun K _ _ _ hDRH hRHQ x hx2 => ?_⟩
  have hx0 : 0 < x := by linarith
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdeg_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hlogD_nn : 0 ≤ Real.log ((NumberField.discr K).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)))
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hsqx_ge1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  have hlog_prod : Real.log (((NumberField.discr K).natAbs : ℝ) * x ^ Module.finrank ℚ K) =
      Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x := by
    rw [Real.log_mul hD_pos.ne' (pow_ne_zero _ hx0.ne'), Real.log_pow]
  rw [hlog_prod, one_div, inv_mul_le_iff₀ hdeg_pos]
  by_cases hx4 : x < 4
  · set B : ℝ := Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x
    have hB_ge : Real.log 2 ≤ B := by nlinarith
    have hpi_le : (primeCount x : ℝ) ≤ 4 := by
      have hcard : primeCount x ≤ ⌊x⌋₊ :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact (Nat.cast_le.mpr hcard).trans ((Nat.floor_le hx0.le).trans hx4.le)
    have hnn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (splitPrimeCount K x : ℝ) := by positivity
    have hbig : (4 : ℝ) ≤ c * Real.sqrt x * B := by
      have hc40 : (40 : ℝ) ≤ c := by dsimp only [c]; linarith [hCef_pos]
      have hmul := mul_le_mul hc40 hsqx_ge1 (by positivity) (by positivity)
      have hmul2 := mul_le_mul hmul (hlog2_ge.trans hB_ge) (by positivity) (by positivity)
      linarith
    linarith
  · exact effective_chebotarev_splitPrimeCount_ge_four hCef_pos hCef K hDRH hRHQ (not_lt.mp hx4)

/-- Corollary of `effective_chebotarev_splitPrimeCount` under global Dedekind-zeta ERH. -/
theorem effective_chebotarev_splitPrimeCount_of_erh :
    ∃ c : ℝ, 0 < c ∧
      ((∀ (K : Type) [Field K] [NumberField K], DedekindRiemannHypothesis K) →
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (x : ℝ), 2 ≤ x →
        ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) *
          ((primeCount x : ℝ) - Real.log ((NumberField.discr K).natAbs : ℝ) -
            c * Real.sqrt x *
              Real.log (((NumberField.discr K).natAbs : ℝ) * x ^ Module.finrank ℚ K)) ≤
          (splitPrimeCount K x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := effective_chebotarev_splitPrimeCount
  exact ⟨c, hc_pos, fun hERH K _ _ _ x hx => hc K (hERH K) (hERH ℚ) x hx⟩

/-! ### 5. Lemma `prop:bound_p_conp` (`conp.tex`) and small-`s` Case-1 witness -/

/-- **Lemma `prop:bound_p_conp` (`conp.tex`)**: there exists an effective threshold `s₀ ≥ 4` such
that for every `s ≥ s₀` and radical splitting field `K = ℚ(a₁^(1/d₁), ..., a_k^(1/d_k), ζ_d)`
with `k ≤ s`, `0 < d_i, a_i ≤ 2^s`, assuming `DedekindRiemannHypothesis K`,
`2 ^ (s ^ 3) + 1 ≤ splitPrimeCount K (2 ^ (4 * s ^ 3))`. -/
theorem bound_p_conp :
    ∃ s₀ : ℕ, 4 ≤ s₀ ∧
      ∀ (k s : ℕ) (d a : Fin k → ℕ),
        s₀ ≤ s → k ≤ s →
        (hd_pos : ∀ i, 0 < d i) → (∀ i, d i ≤ 2 ^ s) →
        (∀ i, 0 < a i) → (∀ i, a i ≤ 2 ^ s) →
        let _ := radicalSplittingField_numberField (a := a) hd_pos
        DedekindRiemannHypothesis (radicalSplittingField d a) →
        2 ^ (s ^ 3) + 1 ≤
          splitPrimeCount (radicalSplittingField d a) ((2 : ℝ) ^ (4 * s ^ 3)) := by
  obtain ⟨C_ef, hCef_pos, hCef⟩ := StandardLData.exists_rieszPsi1_diff_bound_of_re_eq_half
  set s₀ : ℕ := max 20 (⌈C_ef⌉₊ + 20)
  refine ⟨s₀, by omega, fun k s d a hs hk hd_pos hd_le _ha_pos ha_le => ?_⟩
  classical
  dsimp only
  let _ := radicalSplittingField_numberField (a := a) hd_pos
  have := radicalSplittingField_isGalois (a := a) hd_pos
  intro hDRH
  set K := radicalSplittingField d a
  have hs20 : 20 ≤ s := le_trans (le_max_left _ _) hs
  have hs4 : 4 ≤ s := by omega
  have hs3_ge : 20 * s ^ 2 ≤ s ^ 3 := by
    calc 20 * s ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul_right _ hs20
      _ = s ^ 3 := by ring
  have hCef_le_s : C_ef + 1 ≤ (s : ℝ) := by
    have h1 : ⌈C_ef⌉₊ + 20 ≤ s := le_trans (le_max_right _ _) hs
    have h2 : C_ef ≤ (⌈C_ef⌉₊ : ℝ) := Nat.le_ceil C_ef
    have h3 : ((⌈C_ef⌉₊ + 20 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  -- Obtain the degree and discriminant bounds from `Bounds.lean`.
  obtain ⟨c₀, c, hc₀, hc, hgen, _, _⟩ := bound_primitive_element hk hd_pos hd_le
  have hfinrank_le : Module.finrank ℚ K ≤ 2 ^ (2 * s ^ 2) := by
    have hD_le : radicalLcm d ≤ 2 ^ (s ^ 2) := by
      calc radicalLcm d ≤ ∏ i : Fin k, d i := radicalLcm_le_prod hd_pos
        _ ≤ ∏ _i : Fin k, 2 ^ s := Finset.prod_le_prod fun i _ => hd_le i
        _ = 2 ^ (s * k) := by simp [← pow_mul]
        _ ≤ 2 ^ (s ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by rw [sq]; exact Nat.mul_le_mul_left s hk)
    calc Module.finrank ℚ K ≤ radicalLcm d * ∏ i : Fin k, d i :=
          finrank_radicalSplittingField_le hd_pos
      _ ≤ 2 ^ (s ^ 2) * ∏ _i : Fin k, 2 ^ s :=
          Nat.mul_le_mul hD_le (Finset.prod_le_prod fun i _ => hd_le i)
      _ = 2 ^ (s ^ 2) * 2 ^ (s * k) := by simp [← pow_mul]
      _ ≤ 2 ^ (s ^ 2) * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (by rw [sq]; exact Nat.mul_le_mul_left s hk))
      _ = 2 ^ (2 * s ^ 2) := by rw [← pow_add]; ring_nf
  have hdiscr_le : (NumberField.discr K).natAbs ≤ 2 ^ (2 ^ (5 * s ^ 2)) :=
    (bound_discriminant hs4 hk hd_pos hd_le ha_le hc₀ hc hgen).2
  set x : ℝ := (2 : ℝ) ^ (4 * s ^ 3)
  have hx4 : (4 : ℝ) ≤ x := by
    have : 2 ≤ 4 * s ^ 3 := by nlinarith [hs3_ge, sq_nonneg s]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * s ^ 3) := pow_le_pow_right₀ (by norm_num) this
  have hsqx : Real.sqrt x = (2 : ℝ) ^ (2 * s ^ 3) := by
    have h1 : x = ((2 : ℝ) ^ (2 * s ^ 3)) ^ 2 := by
      dsimp only [x]; rw [← pow_mul]; congr 1; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  have hlogx_eq : Real.log x = (4 * (s : ℝ) ^ 3) * Real.log 2 := by
    dsimp only [x]; rw [Real.log_pow]; push_cast; ring
  have hlogx_le : Real.log x ≤ 4 * (s : ℝ) ^ 3 := by
    rw [hlogx_eq]
    exact mul_le_of_le_one_right (by positivity) hlog2_le1
  have hlogD_le : Real.log ((NumberField.discr K).natAbs : ℝ) ≤ (2 : ℝ) ^ (5 * s ^ 2) := by
    have h1 : ((NumberField.discr K).natAbs : ℝ) ≤ (2 : ℝ) ^ (2 ^ (5 * s ^ 2)) := by
      exact_mod_cast hdiscr_le
    calc Real.log ((NumberField.discr K).natAbs : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 ^ (5 * s ^ 2))) :=
          Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))) h1
      _ = ((2 ^ (5 * s ^ 2) : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ ≤ (2 : ℝ) ^ (5 * s ^ 2) * 1 := by push_cast; gcongr
      _ = (2 : ℝ) ^ (5 * s ^ 2) := mul_one _
  -- Apply `split_theta_lower_bound` at `x = 2^(4 s^3)`.
  have htheta := split_theta_lower_bound hCef K hDRH hx4
  have htheta_upper :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p),
          Real.log (p : ℝ) ≤
        (splitPrimeCount K x : ℝ) * Real.log x := by
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p) =
        (Finset.Icc 1 ⌊x⌋₊).filter (SplitsCompletelyIn K) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2⟩⟩
    rw [hsub]
    calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (SplitsCompletelyIn K), Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (SplitsCompletelyIn K), Real.log x :=
          Finset.sum_le_sum fun p hp => Real.log_le_log
            (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos)
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
              (Nat.floor_le (by positivity)))
      _ = (splitPrimeCount K x : ℝ) * Real.log x := by
          rw [splitPrimeCount_eq_card]; simp [Finset.sum_const, nsmul_eq_mul]
  -- Bound the error term by `x / 2`.
  have hs_le_pow : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
  have h4s3_le : 4 * (s : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * s + 2) := by
    calc 4 * (s : ℝ) ^ 3 = (2 : ℝ) ^ 2 * ((s : ℝ) * s * s) := by ring
      _ ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ s * (2 : ℝ) ^ s * (2 : ℝ) ^ s) := by gcongr
      _ = (2 : ℝ) ^ (3 * s + 2) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have h4s4_le : 4 * (s : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * s + 2) := by
    calc 4 * (s : ℝ) ^ 4 = (2 : ℝ) ^ 2 * ((s : ℝ) * s * s * s) := by ring
      _ ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ s * (2 : ℝ) ^ s * (2 : ℝ) ^ s * (2 : ℝ) ^ s) := by gcongr
      _ = (2 : ℝ) ^ (4 * s + 2) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hdeg_logx_le : (Module.finrank ℚ K : ℝ) * Real.log x ≤ (2 : ℝ) ^ (5 * s ^ 2) := by
    have h1 : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ) ^ (2 * s ^ 2) := by exact_mod_cast hfinrank_le
    have hexp : 2 * s ^ 2 + (3 * s + 2) ≤ 5 * s ^ 2 := by nlinarith [hs20]
    calc (Module.finrank ℚ K : ℝ) * Real.log x
        ≤ (2 : ℝ) ^ (2 * s ^ 2) * (2 : ℝ) ^ (3 * s + 2) :=
          mul_le_mul h1 (hlogx_le.trans h4s3_le) (Real.log_nonneg (by linarith)) (by positivity)
      _ = (2 : ℝ) ^ (2 * s ^ 2 + (3 * s + 2)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (5 * s ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
  have herr_le : Real.log ((NumberField.discr K).natAbs : ℝ) +
      (C_ef + 1) * Real.sqrt x * Real.log x *
        (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x) ≤
      x / 2 := by
    have hsum_B : Real.log ((NumberField.discr K).natAbs : ℝ) +
        (Module.finrank ℚ K : ℝ) * Real.log x ≤ (2 : ℝ) ^ (5 * s ^ 2 + 1) := by
      calc _ ≤ (2 : ℝ) ^ (5 * s ^ 2) + (2 : ℝ) ^ (5 * s ^ 2) := add_le_add hlogD_le hdeg_logx_le
        _ = (2 : ℝ) ^ (5 * s ^ 2 + 1) := by rw [pow_succ]; ring
    have hterm2 : (C_ef + 1) * Real.sqrt x * Real.log x *
        (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x) ≤
        (2 : ℝ) ^ (2 * s ^ 3 + 5 * s ^ 2 + 4 * s + 3) := by
      rw [hsqx]
      have hfac1 : (C_ef + 1) * Real.log x ≤ (2 : ℝ) ^ (4 * s + 2) := by
        calc (C_ef + 1) * Real.log x ≤ (s : ℝ) * (4 * (s : ℝ) ^ 3) :=
              mul_le_mul hCef_le_s hlogx_le (Real.log_nonneg (by linarith)) (by positivity)
          _ = 4 * (s : ℝ) ^ 4 := by ring
          _ ≤ (2 : ℝ) ^ (4 * s + 2) := h4s4_le
      have hlogD_nn' : 0 ≤ Real.log ((NumberField.discr K).natAbs : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)))
      have hB_nn : 0 ≤ Real.log ((NumberField.discr K).natAbs : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log x :=
        add_nonneg hlogD_nn' (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
      calc (C_ef + 1) * (2 : ℝ) ^ (2 * s ^ 3) * Real.log x *
            (Real.log ((NumberField.discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) * Real.log x)
          = ((C_ef + 1) * Real.log x) * (2 : ℝ) ^ (2 * s ^ 3) *
            (Real.log ((NumberField.discr K).natAbs : ℝ) +
              (Module.finrank ℚ K : ℝ) * Real.log x) := by ring
        _ ≤ (2 : ℝ) ^ (4 * s + 2) * (2 : ℝ) ^ (2 * s ^ 3) * (2 : ℝ) ^ (5 * s ^ 2 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (by positivity)) hsum_B hB_nn
              (by positivity)
        _ = (2 : ℝ) ^ (2 * s ^ 3 + 5 * s ^ 2 + 4 * s + 3) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    have hexp1 : 5 * s ^ 2 ≤ 4 * s ^ 3 - 2 := by
      have : 5 * s ^ 2 + 2 ≤ 4 * s ^ 3 := by nlinarith [hs3_ge, hs20]
      omega
    have hexp2 : 2 * s ^ 3 + 5 * s ^ 2 + 4 * s + 3 ≤ 4 * s ^ 3 - 2 := by
      have : 2 * s ^ 3 + 5 * s ^ 2 + 4 * s + 5 ≤ 4 * s ^ 3 := by nlinarith [hs3_ge, hs20]
      omega
    have h1 : (2 : ℝ) ^ (5 * s ^ 2) ≤ (2 : ℝ) ^ (4 * s ^ 3 - 2) :=
      pow_le_pow_right₀ (by norm_num) hexp1
    have h2 : (2 : ℝ) ^ (2 * s ^ 3 + 5 * s ^ 2 + 4 * s + 3) ≤ (2 : ℝ) ^ (4 * s ^ 3 - 2) :=
      pow_le_pow_right₀ (by norm_num) hexp2
    have hhalf : (2 : ℝ) ^ (4 * s ^ 3 - 2) + (2 : ℝ) ^ (4 * s ^ 3 - 2) = x / 2 := by
      have hge2 : 2 ≤ 4 * s ^ 3 := by nlinarith [hs3_ge, hs20]
      dsimp only [x]
      have hpow : (2 : ℝ) ^ (4 * s ^ 3) = (2 : ℝ) ^ (4 * s ^ 3 - 2) * 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hge2]
      linarith
    linarith
  have hmain_ge : x / 2 ≤ (Module.finrank ℚ K : ℝ) * (splitPrimeCount K x : ℝ) * Real.log x := by
    have h1 : (Module.finrank ℚ K : ℝ) *
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ SplitsCompletelyIn K p),
          Real.log (p : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * ((splitPrimeCount K x : ℝ) * Real.log x) :=
      mul_le_mul_of_nonneg_left htheta_upper (Nat.cast_nonneg _)
    linarith
  -- Divide by `[K : ℚ] * log x ≤ 2^(5 s²)`.
  have hden_pos : 0 < (Module.finrank ℚ K : ℝ) * Real.log x :=
    mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Real.log_pos (by linarith))
  have hcount_real : (2 ^ (s ^ 3) + 1 : ℝ) ≤ (splitPrimeCount K x : ℝ) := by
    have h1 : x / 2 / ((2 : ℝ) ^ (5 * s ^ 2)) ≤ (splitPrimeCount K x : ℝ) := by
      calc x / 2 / ((2 : ℝ) ^ (5 * s ^ 2))
          ≤ x / 2 / ((Module.finrank ℚ K : ℝ) * Real.log x) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hdeg_logx_le
        _ ≤ (splitPrimeCount K x : ℝ) := by
            rw [div_le_iff₀ hden_pos]; linarith
    have hge1 : 1 + 5 * s ^ 2 ≤ 4 * s ^ 3 := by nlinarith [hs3_ge, hs20]
    have hexp : s ^ 3 + 1 ≤ 4 * s ^ 3 - 1 - 5 * s ^ 2 := by
      have : s ^ 3 + 5 * s ^ 2 + 2 ≤ 4 * s ^ 3 := by nlinarith [hs3_ge, hs20]
      omega
    have h2 : (2 : ℝ) ^ (s ^ 3) + 1 ≤ x / 2 / ((2 : ℝ) ^ (5 * s ^ 2)) := by
      have hdiv_eq : x / 2 / ((2 : ℝ) ^ (5 * s ^ 2)) = (2 : ℝ) ^ (4 * s ^ 3 - 1 - 5 * s ^ 2) := by
        dsimp only [x]
        rw [div_div, ← pow_succ', div_eq_iff (by positivity), ← pow_add,
          show 4 * s ^ 3 - 1 - 5 * s ^ 2 + (5 * s ^ 2 + 1) = 4 * s ^ 3 by omega]
      rw [hdiv_eq]
      calc (2 : ℝ) ^ (s ^ 3) + 1 ≤ (2 : ℝ) ^ (s ^ 3) + (2 : ℝ) ^ (s ^ 3) := by
            gcongr; exact one_le_pow₀ (by norm_num)
        _ = (2 : ℝ) ^ (s ^ 3 + 1) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (4 * s ^ 3 - 1 - 5 * s ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    linarith
  exact_mod_cast hcount_real

/-- **Case-1 counterexample witness for `prop:bound_p_conp` at small `s`** (`conp.tex:323-326`):
for `s = 1`, `k = 1`, `d = ![2]`, `a = ![2]` (so `K = ℚ(√2)` and `2^(4 s³) = 16`), every odd
completely split prime `p` has a square root of `2` mod `p` and `p = 2` ramifies, leaving at most
`p = 7` below `16`; hence `splitPrimeCount K 16 ≤ 1 < 3 = 2^(1³) + 1`. -/
theorem bound_p_conp_small_s_counterexample :
    let d : Fin 1 → ℕ := ![2]
    let a : Fin 1 → ℕ := ![2]
    have hd_pos : ∀ i, 0 < d i := fun i => by fin_cases i; norm_num [d]
    let _ := radicalSplittingField_numberField (a := a) hd_pos
    splitPrimeCount (radicalSplittingField d a) ((2 : ℝ) ^ (4 * 1 ^ 3)) < 2 ^ (1 ^ 3) + 1 := by
  dsimp only
  classical
  let d : Fin 1 → ℕ := ![2]
  let a : Fin 1 → ℕ := ![2]
  have hd_pos : ∀ i, 0 < d i := fun i => by fin_cases i; norm_num [d]
  let _ := radicalSplittingField_numberField (a := a) hd_pos
  set K := radicalSplittingField d a
  have hfloor : ⌊((2 : ℝ) ^ (4 * 1 ^ 3))⌋₊ = 16 := by norm_num
  have hsub : (Finset.Icc 1 ⌊((2 : ℝ) ^ (4 * 1 ^ 3))⌋₊).filter (SplitsCompletelyIn K) ⊆ {7} := by
    intro p hp
    rw [hfloor, Finset.mem_filter, Finset.mem_Icc] at hp
    have hsplit : SplitsCompletelyIn K p := hp.2
    have hp_prime : p.Prime := hsplit.1
    have hp_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simp [hp_prime.ne_zero]
    have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp_prime).irreducible
    -- Pick a prime ideal `P` of `𝓞 K` above `(p : ℤ)`.
    have hnonempty : (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).Nonempty := by
      rw [← Finset.card_pos]
      have hcoe : ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)) :
          Set (Ideal (𝓞 K))) = Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
        IsDedekindDomain.coe_primesOverFinset hp_ne_bot (𝓞 K)
      rw [← Set.ncard_coe_finset, hcoe, hsplit.2]
      exact Module.finrank_pos
    obtain ⟨P, hP⟩ := hnonempty
    have hP' := (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mp hP
    have : P.IsPrime := hP'.1
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
    have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne_bot P
    have hP_max : P.IsMaximal := hP'.1.isMaximal hP_ne_bot
    obtain ⟨he1, hf1⟩ := ramificationIdx_and_inertiaDeg_eq_one_of_splitsCompletely hsplit hP
    have hP_norm : Ideal.absNorm P = p := by
      have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
      rw [Int.natAbs_natCast, hf1, pow_one] at h1
      exact h1.symm
    let α : 𝓞 K := ⟨radicalGen d a 0, isIntegral_radicalGen (hd_pos 0)⟩
    have hα_sq : α ^ 2 = 2 := by
      apply Subtype.ext
      change (radicalGen d a 0) ^ 2 = (2 : K)
      have hpow := radicalGen_pow (d := d) (a := a) (i := 0) (hd_pos 0)
      simpa [d, a] using hpow
    -- First rule out `p = 2` via ramification (`α^2 = 2` gives `2 ∈ P^2`).
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      subst hp2
      have h2_mem : (2 : 𝓞 K) ∈ P := by
        have h := Ideal.absNorm_mem P
        rwa [hP_norm] at h
      have hα_mem : α ∈ P := by
        have hsq_mem : α * α ∈ P := by rw [← sq, hα_sq]; exact h2_mem
        exact (hP'.1.mem_or_mem hsq_mem).elim id id
      have h2_mem_sq : (2 : 𝓞 K) ∈ P ^ 2 := by
        rw [← hα_sq, sq, pow_two]; exact Ideal.mul_mem_mul hα_mem hα_mem
      have hle_sq : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)}) ≤ P ^ 2 := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
        simpa using h2_mem_sq
      have hdvd_sq : P ^ 2 ∣ Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)}) :=
        Ideal.dvd_iff_le.mpr hle_sq
      have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)}) ≠ ⊥ := by
        intro hbot
        have h20 : (2 : 𝓞 K) = 0 := by
          have : (2 : 𝓞 K) ∈ Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)}) := by
            rw [Ideal.map_span, Set.image_singleton]; exact Ideal.subset_span (Set.mem_singleton _)
          rwa [hbot, Ideal.mem_bot] at this
        norm_num at h20
      have hge2 : 2 ≤ P.ramificationIdx ℤ := by
        have hram := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
          (R := ℤ) (S := 𝓞 K) (p := Ideal.span {(2 : ℤ)}) (q := P) hmap_ne
        rw [hram]
        have hfm : FiniteMultiplicity P (Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)})) :=
          FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP_ne_bot hP'.1) hmap_ne
        exact hfm.le_multiplicity_of_pow_dvd hdvd_sq
      omega
    -- Show `∃ r : ZMod p, r ^ 2 = 2` using the isomorphism `ZMod p ≃+* 𝓞 K ⧸ P`.
    let _ : Fact p.Prime := ⟨hp_prime⟩
    have hcard_quot : Nat.card (𝓞 K ⧸ P) = p := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hP_norm]
    have hp_zero : (p : 𝓞 K ⧸ P) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      simpa [hP_norm] using Ideal.absNorm_mem P
    let φ : ZMod p →+* 𝓞 K ⧸ P := ZMod.castHom (ringChar.dvd hp_zero) (𝓞 K ⧸ P)
    have hφ_bij : Function.Bijective φ := by
      have hinj : Function.Injective φ := φ.injective
      have hfin : Finite (𝓞 K ⧸ P) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_quot]; exact hp_prime.ne_zero)
      let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, ?_⟩
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_quot]
    obtain ⟨r, hr⟩ := hφ_bij.2 (Ideal.Quotient.mk P α)
    have hr_sq : r ^ 2 = (2 : ZMod p) := by
      apply hφ_bij.1
      rw [map_pow, hr, ← map_pow, hα_sq, map_ofNat, map_ofNat]
    -- Exhaustively check `p ∈ [3, 16]`, `p.Prime`, `∃ r : ZMod p, r ^ 2 = 2`.
    have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      have h1 : 3 ≤ p := by have := hp_prime.two_le; omega
      have h2 : p ≤ 16 := hp.1.2
      interval_cases p <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | exact absurd hp_prime (by decide)
    have hval_lt : r.val < p := ZMod.val_lt r
    have hmod : (r.val ^ 2) % p = 2 % p := by
      have h1 : ((r.val ^ 2 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
        simpa [ZMod.natCast_zmod_val] using hr_sq
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    set v : ℕ := r.val
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl
    · interval_cases v <;> norm_num at hmod
    · interval_cases v <;> norm_num at hmod
    · exact Finset.mem_singleton_self 7
    · interval_cases v <;> norm_num at hmod
    · interval_cases v <;> norm_num at hmod
  rw [splitPrimeCount_eq_card]
  calc ((Finset.Icc 1 ⌊((2 : ℝ) ^ (4 * 1 ^ 3))⌋₊).filter (SplitsCompletelyIn K)).card
      ≤ ({7} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton 7
    _ < 2 ^ (1 ^ 3) + 1 := by norm_num

end Papers.arxiv_2202_07961

end
