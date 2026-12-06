module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture on shifted
   primes with large prime factors", arXiv:2208.11316, https://arxiv.org/abs/2208.11316.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.PomeranceConjecture
public import Papers.arxiv_2208_11316.ShiftedPrimeCounts

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Dickman Uniqueness, Pomerance's Conjecture, and Conditional Shifted-Prime Limits

Formalization under standard Lean axioms of the delay-differential uniqueness characterization of
the Dickman–de Bruijn function $\rho(u)$ on $[0, \infty)$, the complement partition identity and
overlap bound for the canonical $x^c$-smooth shifted-prime finset
`Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)`, and the conditional asymptotic deductions from
Pomerance's 1980 conjecture (`Nat.PomeranceShiftedPrimeSmoothConjecture`) refuting the $k = 1$ case
of the Chen–Chen conjecture (`Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt 1`) from
Yuchen Ding, *On a conjecture on shifted primes with large prime factors*
(`main.tex`).

## Main declarations

- `Papers.arxiv_2208_11316.eqOn_dickmanRho_Ici_zero_iff`: characterization of `dickmanRho` as the
  unique continuous function on $[0, \infty)$ equal to $1$ on $[0, 1]$ and differentiable on
  $(1, \infty)$ with $u \rho'(u) = -\rho(u - 1)$.
- `Papers.arxiv_2208_11316.primeCounting_le_card_smoothShiftedPrimesUpTo_add_uniform`,
  `Papers.arxiv_2208_11316.card_smoothShiftedPrimesUpTo_add_uniform_sub_primeCounting_le`,
  `Papers.arxiv_2208_11316.tendsto_card_smoothShiftedPrimesUpTo_add_uniform_div_primeCounting`:
  covering lower bound, $x^{1 - c} + 1$ overlap bound at $P^+(p - 1) = x^c$, and asymptotic
  partition identity pairing `(Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card` with
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x`.
- Conditional shifted-prime limits and refutation in `Papers.arxiv_2208_11316`:
  `tendsto_shiftedPrimeUniformLargeFactorCount_div_primeCounting_of_pomerance`,
  `tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_pomerance`,
  `tendsto_one_sub_dickmanRho_inv_nhdsWithin_one`,
  `exists_delta_tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_lt_of_pomerance`, and
  `not_chenChenShiftedPrimeConjectureAt_one_of_pomerance` (giving shifted-prime density limits
  $1 - \rho(1 / c)$ for $T'_c(x)$ and $T_c(x) = \text{Nat.shiftedPrimeLargeFactorCount } x\, c$,
  vanishing limit as $c \to 1^-$, and conditional refutation of
  `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt 1` under
  `Nat.PomeranceShiftedPrimeSmoothConjecture` with standard Lean axioms).

## Source correspondence

`main.tex`:
- Section 1, lines 121–128 (delay-differential characterization of $\rho(u)$):
  `Papers.arxiv_2208_11316.eqOn_dickmanRho_Ici_zero_iff` (building on `dickmanRho`,
  `continuous_dickmanRho`, `dickmanRho_of_le_one`, `differentiableAt_dickmanRho`, and
  `mul_deriv_dickmanRho`).
- Section 3, lines 243–244 (complement partition and overlap bound for smooth vs. large-factor
  shifted primes using canonical `Nat.smoothShiftedPrimesUpTo` and
  `Nat.PomeranceShiftedPrimeSmoothConjecture`):
  `Papers.arxiv_2208_11316.primeCounting_le_card_smoothShiftedPrimesUpTo_add_uniform`,
  `Papers.arxiv_2208_11316.card_smoothShiftedPrimesUpTo_add_uniform_sub_primeCounting_le`,
  `Papers.arxiv_2208_11316.tendsto_card_smoothShiftedPrimesUpTo_add_uniform_div_primeCounting`.
- Section 3, lines 245–246 (conditional limit $\lim_{x \to \infty} T_c(x) / \pi(x) \to 0$ as
  $c \to 1^-$ via `\label{lem3}` and conditional disproof of `\label{conje1}` at $k = 1$, in
  `Papers.arxiv_2208_11316`):
  `tendsto_shiftedPrimeUniformLargeFactorCount_div_primeCounting_of_pomerance`,
  `tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_pomerance`,
  `tendsto_one_sub_dickmanRho_inv_nhdsWithin_one`,
  `exists_delta_tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_lt_of_pomerance`,
  `not_chenChenShiftedPrimeConjectureAt_one_of_pomerance`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11316

open Filter Finset
open scoped Asymptotics

/-! ### 1. Delay-Differential Uniqueness Characterization of the Dickman Function -/

/-- Uniqueness characterization of the Dickman–de Bruijn function on $[0, \infty)$: a function
$f : \mathbb{R} \to \mathbb{R}$ agrees with `dickmanRho` on $[0, \infty)$ if and only if $f$ is
continuous on $[0, \infty)$, equals $1$ on $[0, 1]$, and is differentiable on $(1, \infty)$ with
$u f'(u) = -f(u - 1)$ for all $u > 1$. -/
theorem eqOn_dickmanRho_Ici_zero_iff {f : ℝ → ℝ} :
    Set.EqOn f dickmanRho (Set.Ici 0) ↔
      ContinuousOn f (Set.Ici 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, f u = 1) ∧
      (∀ u > (1 : ℝ), DifferentiableAt ℝ f u ∧ u * deriv f u = -f (u - 1)) := by
  refine ⟨fun h ↦ ⟨continuous_dickmanRho.continuousOn.congr fun _ hu ↦ h hu,
    fun u hu ↦ (h hu.1).trans (dickmanRho_of_le_one hu.2), fun u hu ↦ ?_⟩, ?_⟩
  · have hev : f =ᶠ[nhds u] dickmanRho :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds (zero_lt_one.trans hu)) fun _ ht ↦ h (le_of_lt ht)
    refine ⟨(differentiableAt_dickmanRho hu).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.deriv_eq, mul_deriv_dickmanRho hu, h (show (0 : ℝ) ≤ u - 1 by linarith)]
  · rintro ⟨hf_cont, hf_init, hf_ode⟩
    have hstage : ∀ (k : ℕ) {u : ℝ}, u ∈ Set.Icc (0 : ℝ) (k + 1 : ℝ) → f u = dickmanRho u := by
      intro k
      induction k with
      | zero =>
        intro u hu
        rw [Nat.cast_zero, zero_add] at hu
        exact (hf_init u hu).trans (dickmanRho_of_le_one hu.2).symm
      | succ k ih =>
        intro u hu
        by_cases hle : u ≤ (k + 1 : ℝ)
        · exact ih ⟨hu.1, hle⟩
        · have hgt : (k + 1 : ℝ) < u := not_le.mp hle
          let g : ℝ → ℝ := f - dickmanRho
          have hk0 : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
          have hsub_Ici : Set.Icc (k + 1 : ℝ) u ⊆ Set.Ici 0 := fun _ ht ↦ hk0.trans ht.1
          have hg_cont : ContinuousOn g (Set.Icc (k + 1 : ℝ) u) :=
            (hf_cont.mono hsub_Ici).sub continuous_dickmanRho.continuousOn
          have hg_deriv : ∀ t ∈ Set.Ioo (k + 1 : ℝ) u, HasDerivAt g 0 t := by
            intro t ht
            have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos k) ht.1
            have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
            rcases hf_ode t ht1 with ⟨hfd, hf_eq⟩
            have ht_sub : t - 1 ∈ Set.Icc (0 : ℝ) (k + 1 : ℝ) := by
              push_cast at hu
              exact ⟨by linarith, by linarith [ht.2, hu.2]⟩
            have hd_eq : deriv f t = deriv dickmanRho t := by
              apply mul_left_cancel₀ ht0
              rw [hf_eq, mul_deriv_dickmanRho ht1, ih ht_sub]
            have hsub := hfd.hasDerivAt.sub (differentiableAt_dickmanRho ht1).hasDerivAt
            rwa [hd_eq, sub_self] at hsub
          obtain ⟨_, _, hc_slope⟩ :=
            exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt hg_cont hg_deriv
          have hg_base : g (k + 1 : ℝ) = 0 := by
            simpa [g, Pi.sub_apply] using sub_eq_zero.mpr (ih ⟨hk0, le_rfl⟩)
          have hsub_ne : u - (k + 1 : ℝ) ≠ 0 := sub_ne_zero.mpr hgt.ne'
          have hgu : g u = 0 := by
            have := (div_eq_zero_iff.mp hc_slope.symm).resolve_right hsub_ne
            linarith
          exact sub_eq_zero.mp (by simpa [g, Pi.sub_apply] using hgu)
    intro u hu
    exact hstage ⌊u⌋₊ ⟨hu, (Nat.lt_floor_add_one u).le⟩

/-! ### 2. Shifted-Prime Complement Partition and Overlap Bound -/

section ShiftedPrimeComplement

private lemma smoothShiftedPrimesUpTo_union_uniform {c : ℝ} (hc0 : 0 < c) (x : ℝ) :
    Nat.smoothShiftedPrimesUpTo 1 x (x ^ c) ∪ shiftedPrimeUniformLargeFactorFinset c x =
      Nat.primesLE ⌊x⌋₊ := by
  ext p
  rw [Finset.mem_union, Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0,
    mem_shiftedPrimeUniformLargeFactorFinset_iff, Nat.mem_primesLE]
  constructor
  · rintro (⟨hpr, hpx, _⟩ | ⟨hpr, hpx, _⟩) <;>
      exact ⟨(Nat.le_floor_iff (le_trans (Nat.cast_nonneg p) hpx)).mpr hpx, hpr⟩
  · rintro ⟨hpx, hpr⟩
    have hx0 : 0 ≤ x := by
      by_contra! hlt
      rw [Nat.floor_of_nonpos hlt.le] at hpx
      have := hpr.two_le
      omega
    have hpx' : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hpx
    rcases le_total ((p - 1).maxPrimeFac : ℝ) (x ^ c) with hle | hge
    · exact Or.inl ⟨hpr, hpx', hle⟩
    · exact Or.inr ⟨hpr, hpx', hge⟩

private lemma card_smoothShiftedPrimesUpTo_add_uniform_eq {c : ℝ} (hc0 : 0 < c) (x : ℝ) :
    (Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card + shiftedPrimeUniformLargeFactorCount c x =
      Nat.primeCounting ⌊x⌋₊ +
        (Nat.smoothShiftedPrimesUpTo 1 x (x ^ c) ∩
          shiftedPrimeUniformLargeFactorFinset c x).card := by
  rw [shiftedPrimeUniformLargeFactorCount_def, ← Finset.card_union_add_card_inter,
    smoothShiftedPrimesUpTo_union_uniform hc0, Nat.primesLE_card_eq_primeCounting]

private lemma primeCounting_floor_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h2 : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor hx, Nat.prime_two⟩
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast Finset.card_pos.mpr ⟨2, h2⟩

/-- For $c > 0$, every prime $p \le \lfloor x \rfloor_+$ satisfies either $P^+(p - 1) \le x^c$ or
$P^+(p - 1) \ge x^c$, so $\pi(\lfloor x \rfloor_+)$ is at most the sum of
`(Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card` and
`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x`. -/
theorem primeCounting_le_card_smoothShiftedPrimesUpTo_add_uniform {c x : ℝ} (hc0 : 0 < c) :
    Nat.primeCounting ⌊x⌋₊ ≤
      (Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card +
        shiftedPrimeUniformLargeFactorCount c x := by
  rw [card_smoothShiftedPrimesUpTo_add_uniform_eq hc0]
  exact Nat.le_add_right _ _

/-- Overlap bound between `(Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card` and
`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x` for $0 < c < 1$ and $x \ge 2$:
primes counted in both sets satisfy $P^+(p - 1) = x^c$, so at most $x^{1 - c} + 1$ primes lie in
the intersection. -/
theorem card_smoothShiftedPrimesUpTo_add_uniform_sub_primeCounting_le {c x : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hx : 2 ≤ x) :
    (((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card +
      shiftedPrimeUniformLargeFactorCount c x - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) ≤
      x ^ (1 - c) + 1 := by
  rw [card_smoothShiftedPrimesUpTo_add_uniform_eq hc0, Nat.add_sub_cancel_left]
  let I := Nat.smoothShiftedPrimesUpTo 1 x (x ^ c) ∩ shiftedPrimeUniformLargeFactorFinset c x
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have h1_lt_1c : 1 < x ^ (1 - c) := Real.one_lt_rpow hx1 (sub_pos.mpr hc1)
  rcases I.eq_empty_or_nonempty with h_emp | ⟨p₀, hp₀⟩
  · change ((I.card : ℕ) : ℝ) ≤ x ^ (1 - c) + 1
    rw [h_emp, Finset.card_empty, Nat.cast_zero]
    linarith
  · rcases Finset.mem_inter.mp hp₀ with ⟨hp₀_sm, hp₀_lg⟩
    let q : ℕ := (p₀ - 1).maxPrimeFac
    have hq_eq : (q : ℝ) = x ^ c := le_antisymm
      ((Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0).mp hp₀_sm).2.2
      (mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp₀_lg).2.2
    have hq_gt1 : 1 < (q : ℝ) := hq_eq ▸ Real.one_lt_rpow hx1 hc0
    have hq_pos : 0 < (q : ℝ) := zero_lt_one.trans hq_gt1
    have hcard_le : I.card ≤ (Finset.Icc 1 ⌊x ^ (1 - c)⌋₊).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p - 1) / q) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · simp only [Finset.mem_coe] at hp
        rcases Finset.mem_inter.mp hp with ⟨hp_sm, hp_lg⟩
        rcases (Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0).mp hp_sm with
          ⟨hpr, hpx, hp_le_xc⟩
        have hxc_le_p := (mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp_lg).2.2
        have hfac_eq : (p - 1).maxPrimeFac = q :=
          Nat.cast_injective ((le_antisymm hp_le_xc hxc_le_p).trans hq_eq.symm)
        have hq_dvd : q ∣ p - 1 := hfac_eq ▸ Nat.maxPrimeFac_dvd
        have hmul : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' hq_dvd
        have hk_pos : 1 ≤ (p - 1) / q := by
          refine Nat.pos_of_ne_zero fun hk0 ↦ ?_
          rw [hk0, mul_zero] at hmul
          exact absurd hmul.symm (Nat.sub_ne_zero_of_lt hpr.one_lt)
        have hk_le : (((p - 1) / q : ℕ) : ℝ) ≤ x ^ (1 - c) := by
          have hprod_le : (q : ℝ) * (((p - 1) / q : ℕ) : ℝ) ≤ x := by
            have h1 : ((q * ((p - 1) / q) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
            have h2 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
            simpa [Nat.cast_mul] using (h1.trans_le h2).trans hpx
          rw [hq_eq] at hprod_le
          have hdiv : (((p - 1) / q : ℕ) : ℝ) ≤ x / x ^ c :=
            (le_div_iff₀' (Real.rpow_pos_of_pos hx_pos c)).mpr hprod_le
          have hrpow : x / x ^ c = x ^ (1 - c) := by
            symm; rw [Real.rpow_sub hx_pos 1 c, Real.rpow_one]
          exact hrpow ▸ hdiv
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨hk_pos, (Nat.le_floor_iff (by linarith)).mpr hk_le⟩)
      · simp only [Finset.mem_coe] at hp₁ hp₂
        dsimp only at heq
        rcases Finset.mem_inter.mp hp₁ with ⟨hp₁_sm, hp₁_lg⟩
        rcases Finset.mem_inter.mp hp₂ with ⟨hp₂_sm, hp₂_lg⟩
        have hp₁_pr := ((Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0).mp hp₁_sm).1
        have hp₂_pr := ((Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0).mp hp₂_sm).1
        have hf₁ : (p₁ - 1).maxPrimeFac = q := Nat.cast_injective
          ((le_antisymm ((Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0).mp hp₁_sm).2.2
            (mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp₁_lg).2.2).trans hq_eq.symm)
        have hf₂ : (p₂ - 1).maxPrimeFac = q := Nat.cast_injective
          ((le_antisymm ((Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff hc0).mp hp₂_sm).2.2
            (mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp₂_lg).2.2).trans hq_eq.symm)
        have hd₁ : q * ((p₁ - 1) / q) = p₁ - 1 :=
          Nat.mul_div_cancel' (hf₁ ▸ Nat.maxPrimeFac_dvd)
        have hd₂ : q * ((p₂ - 1) / q) = p₂ - 1 :=
          Nat.mul_div_cancel' (hf₂ ▸ Nat.maxPrimeFac_dvd)
        have hsub_eq : p₁ - 1 = p₂ - 1 := by rw [← hd₁, heq, hd₂]
        have hp₁_le := hp₁_pr.one_le
        have hp₂_le := hp₂_pr.one_le
        omega
    have hfl_pos : 1 ≤ ⌊x ^ (1 - c)⌋₊ := (Nat.one_le_floor_iff _).mpr h1_lt_1c.le
    have hIcc_card : (Finset.Icc 1 ⌊x ^ (1 - c)⌋₊).card = ⌊x ^ (1 - c)⌋₊ := by
      rw [Nat.card_Icc]; omega
    calc (I.card : ℝ)
        ≤ (⌊x ^ (1 - c)⌋₊ : ℝ) := by exact_mod_cast (hcard_le.trans_eq hIcc_card)
      _ ≤ x ^ (1 - c) := Nat.floor_le (by linarith)
      _ ≤ x ^ (1 - c) + 1 := le_add_of_nonneg_right zero_le_one

/-- Asymptotic partition identity for $0 < c < 1$: the sum of the $x^c$-smooth shifted-prime count
`(Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card` and the uniform $x^c$-large shifted-prime count
`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x` is asymptotic to
$\pi(\lfloor x \rfloor_+)$ as $x \to \infty$. -/
theorem tendsto_card_smoothShiftedPrimesUpTo_add_uniform_div_primeCounting {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) +
          (shiftedPrimeUniformLargeFactorCount c x : ℝ)) /
          (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds 1) := by
  have hlog_xc : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ c) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hc0).tendsto_div_nhds_zero
  have hlog_x : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnum : Filter.Tendsto (fun x : ℝ ↦ (x ^ (1 - c) + 1) / (x / Real.log x))
      Filter.atTop (nhds 0) := by
    have hadd := hlog_xc.add hlog_x
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hxc_ne : x ^ c ≠ 0 := (Real.rpow_pos_of_pos hx_pos c).ne'
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hrpow : x ^ (1 - c) = x / x ^ c := by
      rw [Real.rpow_sub hx_pos 1 c, Real.rpow_one]
    rw [hrpow]
    field_simp [hx_pos.ne', hxc_ne, hlog_ne]
  have herr : Filter.Tendsto
      (fun x : ℝ ↦ (x ^ (1 - c) + 1) / (Nat.primeCounting ⌊x⌋₊ : ℝ)) Filter.atTop (nhds 0) := by
    have hdiv := hnum.div Nat.tendsto_primeCounting_floor_div_div_log one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hq_ne : x / Real.log x ≠ 0 :=
      (_root_.div_pos (by linarith) (Real.log_pos (by linarith))).ne'
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hq_ne _ _
  have hub : Filter.Tendsto
      (fun x : ℝ ↦ 1 + (x ^ (1 - c) + 1) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [one_le_div (primeCounting_floor_pos hx)]
    exact_mod_cast primeCounting_le_card_smoothShiftedPrimesUpTo_add_uniform (x := x) hc0
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hpi_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := primeCounting_floor_pos hx
    have hle_nat := primeCounting_le_card_smoothShiftedPrimesUpTo_add_uniform (x := x) hc0
    have hbd := card_smoothShiftedPrimesUpTo_add_uniform_sub_primeCounting_le hc0 hc1 hx
    rw [Nat.cast_sub hle_nat, Nat.cast_add] at hbd
    rw [div_le_iff₀ hpi_pos]
    calc ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) +
          (shiftedPrimeUniformLargeFactorCount c x : ℝ)
        ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) + (x ^ (1 - c) + 1) := by linarith
      _ = (1 + (x ^ (1 - c) + 1) / (Nat.primeCounting ⌊x⌋₊ : ℝ)) *
            (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
          field_simp [hpi_pos.ne']

end ShiftedPrimeComplement

/-! ### 3. Conditional Shifted-Prime Limits and Refutation at $k = 1$ -/

section ConditionalDeductions

/-- Under `Nat.PomeranceShiftedPrimeSmoothConjecture`, for every $c \in (0, 1)$ the uniform-cutoff
shifted-prime density $T'_c(x) / \pi(\lfloor x \rfloor_+)$
(`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x / Nat.primeCounting ⌊x⌋₊`)
converges to $1 - \rho(1 / c)$ as $x \to \infty$. -/
theorem tendsto_shiftedPrimeUniformLargeFactorCount_div_primeCounting_of_pomerance
    (hPom : Nat.PomeranceShiftedPrimeSmoothConjecture) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (shiftedPrimeUniformLargeFactorCount c x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds (1 - dickmanRho (1 / c))) := by
  have hsum := tendsto_card_smoothShiftedPrimesUpTo_add_uniform_div_primeCounting hc.1 hc.2
  have hsm := (Nat.pomeranceShiftedPrimeSmoothConjecture_iff_tendsto_div.mp hPom) c hc
  refine (hsum.sub hsm).congr fun x ↦ ?_
  rw [add_div, add_sub_cancel_left]

private lemma tendsto_sub_uniform_div_primeCounting {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ((Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
          (shiftedPrimeUniformLargeFactorCount c x : ℝ)) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, X₀, hX₀, hbd⟩ := exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le hc0 hc1
  have hll : Filter.Tendsto (fun x : ℝ ↦ C * (Real.log (Real.log x) / Real.log x))
      Filter.atTop (nhds 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      Real.tendsto_log_atTop).const_mul C
  have hnum : Filter.Tendsto
      (fun x : ℝ ↦
        ((Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
          (shiftedPrimeUniformLargeFactorCount c x : ℝ)) / (x / Real.log x))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hll
    filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
    have hx_ee : Real.exp (Real.exp 1) ≤ x := hX₀.trans hx
    have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le hx_ee
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hquot_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlog_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hquot_pos]
    calc |(Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
            (shiftedPrimeUniformLargeFactorCount c x : ℝ)| / (x / Real.log x)
        ≤ C * (x * Real.log (Real.log x) / (Real.log x) ^ 2) / (x / Real.log x) :=
          div_le_div_of_nonneg_right (hbd hx) hquot_pos.le
      _ = C * (Real.log (Real.log x) / Real.log x) := by
          field_simp [hx_pos.ne', hlog_pos.ne']
  have hdiv := hnum.div Nat.tendsto_primeCounting_floor_div_div_log one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hq_ne : x / Real.log x ≠ 0 :=
    (_root_.div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hq_ne _ _

/-- Under `Nat.PomeranceShiftedPrimeSmoothConjecture`, for every $c \in (0, 1)$ the shifted-prime
large-factor density $T_c(x) / \pi(\lfloor x \rfloor_+)$
(`Nat.shiftedPrimeLargeFactorCount x c / Nat.primeCounting ⌊x⌋₊`) converges to $1 - \rho(1 / c)$
as $x \to \infty$. -/
theorem tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_pomerance
    (hPom : Nat.PomeranceShiftedPrimeSmoothConjecture) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds (1 - dickmanRho (1 / c))) := by
  have hdiff := tendsto_sub_uniform_div_primeCounting hc.1 hc.2
  have hunif := tendsto_shiftedPrimeUniformLargeFactorCount_div_primeCounting_of_pomerance hPom hc
  have hadd := hdiff.add hunif
  rw [zero_add] at hadd
  refine hadd.congr fun x ↦ ?_
  rw [← add_div, sub_add_cancel]

/-- As $c \to 1^-$, the asymptotic shifted-prime density $1 - \rho(1 / c)$ converges to $0$ by
continuity of `dickmanRho` at $1$ and $\rho(1) = 1$. -/
theorem tendsto_one_sub_dickmanRho_inv_nhdsWithin_one :
    Filter.Tendsto (fun c : ℝ ↦ 1 - dickmanRho (1 / c)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ 1 - dickmanRho (1 / c)) 1 :=
    continuousAt_const.sub
      (continuous_dickmanRho.continuousAt.comp
        (continuousAt_const.div continuousAt_id one_ne_zero))
  have heval : (1 : ℝ) - dickmanRho (1 / (1 : ℝ)) = 0 := by
    rw [div_one, dickmanRho_one, sub_self]
  exact heval ▸ hcont.continuousWithinAt

/-- Under `Nat.PomeranceShiftedPrimeSmoothConjecture`, for every $\varepsilon > 0$ there exists
$\delta \in (0, 1)$ such that for every $c \in (1 - \delta, 1)$, the ratio
$T_c(x) / \pi(\lfloor x \rfloor_+)$
(`Nat.shiftedPrimeLargeFactorCount x c / Nat.primeCounting ⌊x⌋₊`) converges as $x \to \infty$ to a
limit $L \in [0, \varepsilon)$. -/
theorem exists_delta_tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_lt_of_pomerance
    (hPom : Nat.PomeranceShiftedPrimeSmoothConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ {c : ℝ}, 1 - δ < c → c < 1 →
      ∃ L : ℝ,
        Filter.Tendsto
          (fun x : ℝ ↦
            (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
          Filter.atTop (nhds L) ∧
        0 ≤ L ∧ L < ε := by
  have hmem : {c : ℝ | 1 - dickmanRho (1 / c) < ε} ∈ nhdsWithin 1 (Set.Iio 1) :=
    tendsto_one_sub_dickmanRho_inv_nhdsWithin_one (Iio_mem_nhds hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_r : δ ≤ r / 2 := min_le_left _ _
  refine ⟨δ, ⟨hδ0, by linarith⟩, fun {c} hc_lo hc_hi ↦ ?_⟩
  have hc0 : 0 < c := by linarith
  have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc0, hc_hi⟩
  have hc_dist : c ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc_hi)]
    linarith
  have hlt : 1 - dickmanRho (1 / c) < ε := hball ⟨hc_dist, hc_hi⟩
  have h1_lt : 1 < 1 / c := (one_lt_div hc0).mpr hc_hi
  have hnn : 0 ≤ 1 - dickmanRho (1 / c) := sub_nonneg.mpr (dickmanRho_lt_one_of_one_lt h1_lt).le
  exact ⟨1 - dickmanRho (1 / c),
    tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_pomerance hPom hc_Ioo, hnn, hlt⟩

/-- Conditional refutation under standard Lean axioms of
`Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt 1` assuming
`Nat.PomeranceShiftedPrimeSmoothConjecture`. -/
theorem not_chenChenShiftedPrimeConjectureAt_one_of_pomerance
    (hPom : Nat.PomeranceShiftedPrimeSmoothConjecture) :
    ¬ ChenChenShiftedPrimeConjectureAt 1 := by
  intro hCC
  obtain ⟨δ, ⟨hδ0, _⟩, hlim⟩ :=
    exists_delta_tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_lt_of_pomerance
      hPom (ε := 1 / 4) (by norm_num)
  let c : ℝ := max (1 / 2) (1 - δ / 2)
  have hc_lo : 1 - δ < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc_hi : c < 1 := max_lt (by norm_num) (by linarith)
  have hc_Ico : c ∈ Set.Ico (1 / (((1 : ℕ) : ℝ) + 1)) (1 / ((1 : ℕ) : ℝ)) := by
    push_cast
    refine ⟨?_, ?_⟩
    · norm_num; exact le_max_left _ _
    · norm_num; exact hc_hi
  obtain ⟨L, hTL, _, hL_lt⟩ := hlim hc_lo hc_hi
  have hprod : Filter.Tendsto
      (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (x / Real.log x))
      Filter.atTop (nhds L) := by
    have hm := hTL.mul Nat.tendsto_primeCounting_floor_div_div_log
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_mul_div_cancel₀ (primeCounting_floor_pos hx).ne'
  have hev_lt : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (x / Real.log x) < 3 / 8 :=
    hprod.eventually (Iio_mem_nhds (by linarith))
  have hev_ge :=
    (chenChenShiftedPrimeConjectureAt_iff_eventually_ge 1).mp hCC c hc_Ico (1 / 8) (by norm_num)
  have hev_contra : ∀ᶠ _ : ℝ in Filter.atTop, False := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hev_lt, hev_ge] with x hx hlt hge
    have hquot_pos : 0 < x / Real.log x :=
      _root_.div_pos (by linarith) (Real.log_pos (by linarith))
    have hub : (Nat.shiftedPrimeLargeFactorCount x c : ℝ) < (3 / 8) * (x / Real.log x) :=
      (div_lt_iff₀ hquot_pos).mp hlt
    push_cast at hge
    linarith
  exact hev_contra.exists.choose_spec

end ConditionalDeductions

end Papers.arxiv_2208_11316
