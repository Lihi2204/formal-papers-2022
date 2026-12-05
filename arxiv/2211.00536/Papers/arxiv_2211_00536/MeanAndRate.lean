module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2211_00536.AbelPoisson
public import Papers.arxiv_2211_00536.ShuffleComponent

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Mean Asymptotics and Total Variation Convergence Rates

This module formalizes the conditional expectation of the last car's parking preference
`a_n` given `OneWayAllPark` and the total-variation convergence rates of `Q_{n, p}`
(`lastCarCondMeasure n p`) to the uniform distribution on `Fin n`:
* exact closed form, street-reversal symmetry (`E(p) + E(1 - p) = n + 1`, exact `(n + 1) / 2` at
  `p = 1 / 2`), and asymptotic expansion of `lastCarCondMean n p`;
* exact `Θ(1 / n)` convergence rate in `probTvDist` at `p = 1 / 2`;
* convexity comparison bounds `|2p - 1| ‖Q_{n, 1} - Uni_n‖_TV ≤ ‖Q_{n, p} - Uni_n‖_TV ≤
  ‖Q_{n, 1} - Uni_n‖_TV`;
* exact `Θ(1 / √n)` convergence rate for every `p ∈ [0, 1]` with `p ≠ 1 / 2`, proving the `p = 1`
  upper bound unconditionally via `Combinatorics.abs_parkingMarginalDev_le` and the lower bound via
  the variational formula `half_sum_sub_le_probTvDist`.

## Main declarations

* `Papers.arxiv_2211_00536.lastCarCondMean`,
  `Papers.arxiv_2211_00536.lastCarCondMean_eq_integral`,
  `Papers.arxiv_2211_00536.lastCarCondMean_eq_cond_integral`,
  `Papers.arxiv_2211_00536.lastCarCondMean_eq`,
  `Papers.arxiv_2211_00536.lastCarCondMean_add_rev`,
  `Papers.arxiv_2211_00536.lastCarCondMean_half`,
  `Papers.arxiv_2211_00536.lastCarCondMean_tendsto`,
  `Papers.arxiv_2211_00536.lastCarCondMean_asymptotic`:
  1-indexed conditional expectation of `a_n`, exact formula, symmetries, and asymptotic limit.
* `Papers.arxiv_2211_00536.lastCarTvDist`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_eq`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_zero_eq_one`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_bounds`:
  total variation representation, `p = 0`/`p = 1` symmetry, and convexity comparison bounds.
* `Papers.arxiv_2211_00536.lastCarCondPMF_half_eq`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_half_le`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_half_ge`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_half_isTheta`:
  exact `Θ(1 / n)` total-variation convergence at `p = 1 / 2`.
* `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_one_isBigO`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_one_lower_eventually`,
  `Papers.arxiv_2211_00536.probTvDist_lastCarCondMeasure_isTheta`:
  exact `Θ(1 / √n)` total-variation convergence for generic `p ∈ [0, 1]`, `p ≠ 1 / 2`.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{mean}`, `\eqref{A1}`, `\eqref{A2}`, `\eqref{def:dTV}`, `\eqref{eq:identity}`,
  `\eqref{eq:dTV}`,
  `\eqref{eq:convex}`, `\eqref{eq:dTV01}`, `\eqref{ineq:lb}`, `\eqref{ineq: ub}`,
  `\eqref{eq:uni}`, `\eqref{eq:qnp}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_00536

open scoped Topology
open Asymptotics Combinatorics Filter MeasureTheory ProbabilityTheory

public section

/-! ### Conditional expectation of the last car's parking preference -/

/-- Conditional expectation `E(a_n | α ∈ PF_n)` of the 1-indexed preference `j.1 + 1 ∈ {1, …, n}`
of the last car under `lastCarCondPMF n p`. -/
noncomputable def lastCarCondMean (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j : Fin n, ((j.1 + 1 : ℕ) : ℝ) * lastCarCondPMF n p j

/-- Definitional unfolding of `lastCarCondMean`. -/
theorem lastCarCondMean_def (n : ℕ) (p : ℝ) :
    lastCarCondMean n p = ∑ j : Fin n, ((j.1 + 1 : ℕ) : ℝ) * lastCarCondPMF n p j := by rfl

/-- Integral representation of `lastCarCondMean n p` against `lastCarCondMeasure n p` for
`p ∈ Set.Icc 0 1`. -/
theorem lastCarCondMean_eq_integral {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    lastCarCondMean n p = ∫ j : Fin n, ((j.1 + 1 : ℕ) : ℝ) ∂(lastCarCondMeasure n p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lastCarCondMean_def, lastCarCondMeasure_def]
  · have := isProbabilityMeasure_lastCarCondMeasure hn hp
    rw [integral_fintype Integrable.of_finite, lastCarCondMean_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, lastCarCondMeasure_real_singleton hp j, mul_comm]

/-- Conditional expectation representation of `lastCarCondMean n p` under
`oneWayParkingMeasure n n p` conditioned on `OneWayAllPark` for `1 ≤ n` and `p ∈ Set.Icc 0 1`. -/
theorem lastCarCondMean_eq_cond_integral {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    lastCarCondMean n p =
      ∫ x : (Fin n → Fin n) × (Fin n → Bool),
        (((x.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1 + 1 : ℕ) : ℝ)
        ∂((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]) := by
  simp only [lastCarCondMean_eq_integral hp, lastCarCondMeasure_def, hn, ↓reduceDIte]
  rw [integral_map Measurable.of_discrete.aemeasurable
    (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable)]

private noncomputable def shuffleTerm' (n s : ℕ) : ℝ :=
  ((n - 1).choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ ((n : ℤ) - (s : ℤ) - 2) *
    ((s : ℝ) + 1) ^ ((s : ℤ) - 1)

private theorem two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ j : Fin n, ((j.1 + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private theorem two_mul_sum_Icc_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add, ih]
    push_cast; ring

private theorem sum_filter_ge_succ (n a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) :
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1), ((j.1 + 1 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1) := by
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1), ((j.1 + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc (a + 1) n, (k : ℝ) :=
    Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Finset.mem_filter.mp hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hk; dsimp only; omega⟩,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩)
      fun _ _ ↦ rfl
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 a ∪ Finset.Icc (a + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) n) :=
    Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
      have := (Finset.mem_Icc.mp h₁).2; have := (Finset.mem_Icc.mp h₂).1; omega
  have htot := two_mul_sum_Icc_one n
  rw [hsplit, Finset.sum_union hdisj, mul_add, two_mul_sum_Icc_one a] at htot
  rw [hbij]; linarith

private theorem sum_filter_lt_succ (n a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) :
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < a), ((j.1 + 1 : ℕ) : ℝ) =
      (a : ℝ) * ((a : ℝ) - 1) := by
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < a), ((j.1 + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 (a - 1), (k : ℝ) :=
    Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hk; dsimp only; omega⟩,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩)
      fun _ _ ↦ rfl
  rw [hbij, two_mul_sum_Icc_one (a - 1), Nat.cast_sub ha1, Nat.cast_one]
  ring

private theorem sum_range_factorial_mul_sub (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1),
        (m.factorial : ℝ) * (((m + 2 : ℕ) : ℝ) ^ s / (s.factorial : ℝ)) *
          ((m + 1 - s : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ m -
        (m.factorial : ℝ) * ∑ s ∈ Finset.range m, ((m + 2 : ℕ) : ℝ) ^ s / (s.factorial : ℝ) := by
  set b : ℝ := ((m + 2 : ℕ) : ℝ)
  have hcast : ∀ s ∈ Finset.range (m + 1),
      ((m + 1 - s : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (s : ℝ) := fun s hs ↦ by
    rw [Nat.cast_sub ((Finset.mem_range.mp hs).le)]
  have hsplit : ∑ s ∈ Finset.range (m + 1),
      (m.factorial : ℝ) * (b ^ s / (s.factorial : ℝ)) * ((m + 1 - s : ℕ) : ℝ) =
      (m.factorial : ℝ) *
        (((m + 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (m + 1), b ^ s / (s.factorial : ℝ) -
          ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (b ^ s / (s.factorial : ℝ))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hcast s hs]; ring
  have hshift : ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (b ^ s / (s.factorial : ℝ)) =
      b * ∑ s ∈ Finset.range m, b ^ s / (s.factorial : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
    have hs_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    field_simp [hs_ne, hf_ne]
  rw [hsplit, hshift, Finset.sum_range_succ _ m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hb_eq : b - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast [b]; ring
  calc (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * (∑ s ∈ Finset.range m, b ^ s / (s.factorial : ℝ) +
        b ^ m / (m.factorial : ℝ)) - b * ∑ s ∈ Finset.range m, b ^ s / (s.factorial : ℝ))
      = ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (b ^ m / (m.factorial : ℝ))) -
          (m.factorial : ℝ) * ((b - ((m + 1 : ℕ) : ℝ)) *
            ∑ s ∈ Finset.range m, b ^ s / (s.factorial : ℝ)) := by ring
    _ = ((m + 1 : ℕ) : ℝ) * b ^ m -
          (m.factorial : ℝ) * ∑ s ∈ Finset.range m, b ^ s / (s.factorial : ℝ) := by
        rw [hb_eq, one_mul, mul_div_cancel₀ _ hmf]

/-- Exact finite-sum closed form for `lastCarCondMean n p` valid for all `1 ≤ n` and `p : ℝ`:
`E(a_n | α ∈ PF_n) = (n + 1) / 2 - (2p - 1) * ((n - 1)! / (2 (n + 1)^(n - 1))) *
  ∑_{s=0}^{n-2} (n + 1)^s / s!`. -/
theorem lastCarCondMean_eq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    lastCarCondMean n p = ((n : ℝ) + 1) / 2 -
      (2 * p - 1) * (((n - 1).factorial : ℝ) / (2 * ((n : ℝ) + 1) ^ (n - 1))) *
        ∑ s ∈ Finset.range (n - 1), ((n : ℝ) + 1) ^ s / (s.factorial : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpmf : lastCarCondPMF 1 p 0 = 1 := by simp [lastCarCondPMF_eq]; norm_num
    simp [lastCarCondMean_def, hpmf]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set N : ℕ := m + 2
  have hN1 : 1 ≤ N := by omega
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hpow_ne : ((N : ℝ) + 1) ^ (N - 1) ≠ 0 := pow_ne_zero _ hN_ne
  have hmain : lastCarCondMean N p = (N : ℝ) - (1 / ((N : ℝ) + 1) ^ (N - 1)) *
      ∑ s ∈ Finset.range N, shuffleTerm' N s *
        (p * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1), ((j.1 + 1 : ℕ) : ℝ) +
          (1 - p) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
            ((j.1 + 1 : ℕ) : ℝ)) := by
    rw [lastCarCondMean_def]
    simp_rw [lastCarCondPMF_eq p, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_mul, show ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) =
          (N : ℝ) * ((N : ℝ) + 1) / 2 by linarith [two_mul_sum_fin_succ N]]
      field_simp [hN_ne]
    · simp_rw [mul_left_comm ((_ : ℝ)) (1 / ((N : ℝ) + 1) ^ (N - 1))]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [mul_add, ← mul_assoc]
      rw [Finset.sum_add_distrib]
      have hswap₁ : (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) * p *
            ∑ s ∈ Finset.Icc (N - j.1) (N - 1), shuffleTerm' N s) =
          ∑ s ∈ Finset.range N, shuffleTerm' N s * (p *
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1), ((j.1 + 1 : ℕ) : ℝ)) := by
        simp_rw [Finset.mul_sum]
        calc (∑ j : Fin N, ∑ s ∈ Finset.Icc (N - j.1) (N - 1),
              ((j.1 + 1 : ℕ) : ℝ) * p * shuffleTerm' N s)
            = ∑ j : Fin N, ∑ s ∈ Finset.range N,
                if s ∈ Finset.Icc (N - j.1) (N - 1) then
                  ((j.1 + 1 : ℕ) : ℝ) * p * shuffleTerm' N s else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun s hs ↦ Finset.mem_range.mpr
                  ((Finset.mem_Icc.mp hs).2.trans_lt (Nat.sub_lt hN1 Nat.one_pos))]
          _ = ∑ s ∈ Finset.range N, ∑ j : Fin N,
                if s ∈ Finset.Icc (N - j.1) (N - 1) then
                  ((j.1 + 1 : ℕ) : ℝ) * p * shuffleTerm' N s else 0 := Finset.sum_comm
          _ = ∑ s ∈ Finset.range N, ∑ j : Fin N,
                shuffleTerm' N s * (p * if N - s ≤ j.1 then ((j.1 + 1 : ℕ) : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              have hsn : s < N := Finset.mem_range.mp hs
              have hmem : s ∈ Finset.Icc (N - j.1) (N - 1) ↔ N - s ≤ j.1 := by
                simp only [Finset.mem_Icc]; exact ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
              by_cases hcond : N - s ≤ j.1 <;> simp [hmem, hcond]; ring
          _ = _ := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      have hswap₂ : (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) * (1 - p) *
            ∑ s ∈ Finset.range (N - 1 - j.1), shuffleTerm' N s) =
          ∑ s ∈ Finset.range N, shuffleTerm' N s * ((1 - p) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
              ((j.1 + 1 : ℕ) : ℝ)) := by
        simp_rw [Finset.mul_sum]
        calc (∑ j : Fin N, ∑ s ∈ Finset.range (N - 1 - j.1),
              ((j.1 + 1 : ℕ) : ℝ) * (1 - p) * shuffleTerm' N s)
            = ∑ j : Fin N, ∑ s ∈ Finset.range N,
                if s ∈ Finset.range (N - 1 - j.1) then
                  ((j.1 + 1 : ℕ) : ℝ) * (1 - p) * shuffleTerm' N s else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
          _ = ∑ s ∈ Finset.range N, ∑ j : Fin N,
                if s ∈ Finset.range (N - 1 - j.1) then
                  ((j.1 + 1 : ℕ) : ℝ) * (1 - p) * shuffleTerm' N s else 0 := Finset.sum_comm
          _ = ∑ s ∈ Finset.range N, ∑ j : Fin N,
                shuffleTerm' N s * ((1 - p) * if j.1 + 1 < N - s then ((j.1 + 1 : ℕ) : ℝ) else 0) :=
              Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun j _ ↦ by
                have hsn : s < N := Finset.mem_range.mp hs
                have hmem : s ∈ Finset.range (N - 1 - j.1) ↔ j.1 + 1 < N - s := by
                  simp only [Finset.mem_range]; have := j.2; omega
                by_cases hcond : j.1 + 1 < N - s <;> simp [hmem, hcond]; ring
          _ = _ := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      change (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) * p *
            ∑ s ∈ Finset.Icc (N - j.1) (N - 1), shuffleTerm' N s) +
          (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) * (1 - p) *
            ∑ s ∈ Finset.range (N - 1 - j.1), shuffleTerm' N s) = _
      rw [hswap₁, hswap₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hpoly : ∀ s ∈ Finset.range N, shuffleTerm' N s *
      (p * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1), ((j.1 + 1 : ℕ) : ℝ) +
        (1 - p) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
          ((j.1 + 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * ((1 - p) * ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + (-1 : ℤ)) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (1 : ℤ)) +
        p * ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + (0 : ℤ)) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (0 : ℤ)) +
        p * ((N : ℝ) + 1) * ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + (0 : ℤ)) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (-1 : ℤ)) -
        ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + (-1 : ℤ)) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (0 : ℤ)) -
        p * ((N : ℝ) + 1) * ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + (-1 : ℤ)) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (-1 : ℤ))) := by
    intro s hs
    have hsn : s < N := Finset.mem_range.mp hs
    have h1 := sum_filter_ge_succ N (N - s) (by omega) (Nat.sub_le N s)
    have h2 := sum_filter_lt_succ N (N - s) (by omega) (Nat.sub_le N s)
    let a : ℝ := ((N - s : ℕ) : ℝ)
    let b : ℝ := (s : ℝ) + 1
    have ha_ne : a ≠ 0 := by dsimp only [a]; exact_mod_cast (by omega : N - s ≠ 0)
    have hb_ne : b ≠ 0 := by positivity
    have hab : a + b = (N : ℝ) + 1 := by
      dsimp only [a, b]; rw [Nat.cast_sub hsn.le]; ring
    have ha_eq : (1 : ℝ) + ((N - 1 : ℕ) : ℝ) - (s : ℝ) = a := by
      dsimp only [a]; rw [Nat.cast_sub hN1, Nat.cast_sub hsn.le]; push_cast; ring
    have hb_eq : (1 : ℝ) + (s : ℝ) = b := by dsimp only [b]; ring
    have he1 : (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (1 : ℤ)) = ((N : ℤ) - (s : ℤ) - 2) + 2 := by omega
    have he0 : (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (0 : ℤ)) = ((N : ℤ) - (s : ℤ) - 2) + 1 := by omega
    have hem : (((N - 1 : ℕ) : ℤ) - (s : ℤ) + (-1 : ℤ)) = (N : ℤ) - (s : ℤ) - 2 := by omega
    have hs1 : ((s : ℤ) + (0 : ℤ)) = ((s : ℤ) - 1) + 1 := by omega
    have hsm : ((s : ℤ) + (-1 : ℤ)) = (s : ℤ) - 1 := by omega
    have haz2 : a ^ (((N : ℤ) - (s : ℤ) - 2) + 2) = a ^ ((N : ℤ) - (s : ℤ) - 2) * a ^ 2 := by
      rw [zpow_add₀ ha_ne]; norm_cast
    have haz1 : a ^ (((N : ℤ) - (s : ℤ) - 2) + 1) = a ^ ((N : ℤ) - (s : ℤ) - 2) * a := by
      rw [zpow_add₀ ha_ne, zpow_one]
    have hbz1 : b ^ (((s : ℤ) - 1) + 1) = b ^ ((s : ℤ) - 1) * b := by
      rw [zpow_add₀ hb_ne, zpow_one]
    rw [ha_eq, hb_eq, he1, he0, hem, hs1, hsm, haz2, haz1, hbz1]
    have hlin : p * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1), ((j.1 + 1 : ℕ) : ℝ) +
          (1 - p) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
            ((j.1 + 1 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * ((1 - p) * a ^ 2 + p * a * b + p * ((N : ℝ) + 1) * b - a -
          p * ((N : ℝ) + 1)) := by
      have h1' : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1),
          ((j.1 + 1 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) - a * (a + 1) := h1
      have h2' : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
          ((j.1 + 1 : ℕ) : ℝ) = a * (a - 1) := h2
      have hN_eq : (N : ℝ) = a + b - 1 := by linarith
      linarith [show 2 * (p * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1),
            ((j.1 + 1 : ℕ) : ℝ) +
          (1 - p) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
            ((j.1 + 1 : ℕ) : ℝ)) =
          (1 - p) * a ^ 2 + p * a * b + p * ((N : ℝ) + 1) * b - a - p * ((N : ℝ) + 1) by
        rw [mul_add, ← mul_assoc, mul_comm (2 : ℝ) p, mul_assoc, h1', ← mul_assoc,
          mul_comm (2 : ℝ) (1 - p), mul_assoc, h2', hN_eq]; ring]
    rw [hlin]; dsimp only [shuffleTerm', a, b]; ring
  have hsum_abel : ∑ s ∈ Finset.range N, shuffleTerm' N s *
      (p * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - s ≤ j.1), ((j.1 + 1 : ℕ) : ℝ) +
        (1 - p) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N - s),
          ((j.1 + 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * ((1 - p) * abelSum (m + 1) 1 1 (-1) 1 +
        p * abelSum (m + 1) 1 1 0 0 +
        (p * ((N : ℝ) + 1) - 1) * abelSum (m + 1) 1 1 (-1) 0 -
        p * ((N : ℝ) + 1) * abelSum (m + 1) 1 1 (-1) (-1)) := by
    rw [Finset.sum_congr rfl hpoly, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∀ (u v : ℤ), abelSum (m + 1) 1 1 u v =
        ∑ s ∈ Finset.range N, ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + u) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + v) := by
      intro u v; rw [abelSum_def, show m + 1 + 1 = N from rfl, show N - 1 = m + 1 from rfl]
    have hS : ∀ (c : ℝ) (u v : ℤ),
        (∑ s ∈ Finset.range N, c * ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + u) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + v)) =
          c * abelSum (m + 1) 1 1 u v := fun c u v ↦ by
      rw [hA u v, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hS1 : (∑ s ∈ Finset.range N, ((N - 1).choose s : ℝ) * (1 + (s : ℝ)) ^ ((s : ℤ) + (-1)) *
          (1 + ((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((N - 1 : ℕ) : ℤ) - (s : ℤ) + 0)) =
        abelSum (m + 1) 1 1 (-1) 0 := by
      rw [hA (-1) 0]
    have h0neg : abelSum (m + 1) 1 1 0 (-1) = abelSum (m + 1) 1 1 (-1) 0 :=
      abelSum_symm _ 1 1 0 (-1)
    rw [hS (1 - p) (-1) 1, hS p 0 0, hS (p * ((N : ℝ) + 1)) 0 (-1), hS1,
      hS (p * ((N : ℝ) + 1)) (-1) (-1), h0neg]
    ring
  have hA1 : abelSum (m + 1) 1 1 (-1) (-1) = 2 * ((N : ℝ) + 1) ^ m := by
    rw [abelSum_neg_one_neg_one (m + 1) one_ne_zero one_ne_zero (Or.inl (Nat.succ_pos m))]
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
    norm_num [N]; ring
  have hA2 : abelSum (m + 1) 1 1 (-1) 0 = ((N : ℝ) + 1) ^ (m + 1) := by
    rw [abelSum_neg_one_zero (m + 1) 1 one_ne_zero]
    norm_num [N]; ring
  have hA34 : (1 - p) * abelSum (m + 1) 1 1 (-1) 1 + p * abelSum (m + 1) 1 1 0 0 =
      ((N : ℝ) - (N : ℝ) * p + p) * ((N : ℝ) + 1) ^ (m + 1) +
        (2 * p - 1) * ((m + 1).factorial : ℝ) *
          ∑ s ∈ Finset.range (m + 1), ((N : ℝ) + 1) ^ s / (s.factorial : ℝ) := by
    rw [abelSum_neg_one_one (m + 1) 1 one_ne_zero, abelSum_zero_zero (m + 1) 1 1, inv_one, one_mul]
    have hsum1 : ∑ s ∈ Finset.range (m + 2), ((m + 1).choose s : ℝ) *
          (1 + 1 + ((m + 1 : ℕ) : ℝ)) ^ s * (1 + ((m + 1 : ℕ) : ℝ) - (s : ℝ)) *
          (((m + 1 - s).factorial : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) ^ (m + 1) -
          ((m + 1).factorial : ℝ) *
            ∑ s ∈ Finset.range (m + 1), ((m + 3 : ℕ) : ℝ) ^ s / (s.factorial : ℝ) := by
      rw [← sum_range_factorial_mul_sub (m + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hch : ((m + 1).choose s : ℝ) * (s.factorial : ℝ) * ((m + 1 - s).factorial : ℝ) =
          ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hf_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      rw [show (1 + 1 + ((m + 1 : ℕ) : ℝ)) = ((m + 1 + 2 : ℕ) : ℝ) by push_cast; ring,
        show 1 + ((m + 1 : ℕ) : ℝ) - (s : ℝ) = ((m + 1 + 1 - s : ℕ) : ℝ) by
          rw [Nat.cast_sub (hle.trans (Nat.le_succ _))]; push_cast; ring, ← hch]
      field_simp [hf_ne]
    have hsum0 : ∑ s ∈ Finset.range (m + 2), ((m + 1).choose s : ℝ) *
          (1 + 1 + ((m + 1 : ℕ) : ℝ)) ^ s * (((m + 1 - s).factorial : ℕ) : ℝ) =
        ((m + 3 : ℕ) : ℝ) ^ (m + 1) +
          ((m + 1).factorial : ℝ) *
            ∑ s ∈ Finset.range (m + 1), ((m + 3 : ℕ) : ℝ) ^ s / (s.factorial : ℝ) := by
      rw [Finset.sum_range_succ _ (m + 1), Nat.choose_self, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, one_mul, mul_one,
        show (1 + 1 + ((m + 1 : ℕ) : ℝ)) = ((m + 3 : ℕ) : ℝ) by push_cast; ring,
        add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle : s ≤ m + 1 := (Finset.mem_range.mp hs).le
      have hch : ((m + 1).choose s : ℝ) * (s.factorial : ℝ) * ((m + 1 - s).factorial : ℝ) =
          ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hf_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      rw [← hch]; field_simp [hf_ne]
    rw [hsum1, hsum0, show ((m + 3 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast [N]; ring,
      show ((m + 2 : ℕ) : ℝ) = (N : ℝ) by push_cast [N]; ring]
    ring
  rw [hmain, hsum_abel, hA1, hA2, hA34]
  rw [show N - 1 = m + 1 from rfl, show ((N : ℝ) + 1) ^ (m + 1) =
      ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ m by rw [pow_succ']]
  field_simp [hN_ne, (pow_ne_zero m hN_ne)]; ring

/-- Street-reversal symmetry for the conditional expectation of `a_n`:
`lastCarCondMean n p + lastCarCondMean n (1 - p) = n + 1` for every `1 ≤ n` and `p : ℝ`. -/
theorem lastCarCondMean_add_rev {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    lastCarCondMean n p + lastCarCondMean n (1 - p) = (n : ℝ) + 1 := by
  rw [lastCarCondMean_eq hn p, lastCarCondMean_eq hn (1 - p)]; ring

/-- At the symmetric midpoint `p = 1 / 2`, the lower-order correction vanishes and
`lastCarCondMean n (1 / 2) = (n + 1) / 2` identically for every `1 ≤ n`. -/
theorem lastCarCondMean_half {n : ℕ} (hn : 1 ≤ n) :
    lastCarCondMean n (1 / 2) = ((n : ℝ) + 1) / 2 := by
  rw [lastCarCondMean_eq hn (1 / 2)]; ring

/-- Convergence of the centered conditional expectation error to `0`:
`lastCarCondMean n p - ((n + 1) / 2 - (2p - 1) * (√(2π) / 4 * √n - 7 / 6)) → 0` as `n → ∞`. -/
theorem lastCarCondMean_tendsto (p : ℝ) :
    Tendsto (fun n : ℕ ↦ lastCarCondMean n p -
        (((n : ℝ) + 1) / 2 - (2 * p - 1) * (Real.sqrt (2 * Real.pi) / 4 * Real.sqrt (n : ℝ) -
          7 / 6)))
      atTop (𝓝 0) := by
  have h := factorial_div_pow_mul_sum_tendsto.const_mul (-(2 * p - 1))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  rw [lastCarCondMean_eq (Set.mem_Ici.mp hn) p]
  ring

/-- Asymptotic expansion (`o(1)`) of `lastCarCondMean n p` as `n → ∞`:
`E(a_n | α ∈ PF_n) = (n + 1) / 2 - (2p - 1) * (√(2π) / 4 * √n - 7 / 6) + o(1)`. -/
theorem lastCarCondMean_asymptotic (p : ℝ) :
    (fun n : ℕ ↦ lastCarCondMean n p -
        (((n : ℝ) + 1) / 2 - (2 * p - 1) * (Real.sqrt (2 * Real.pi) / 4 * Real.sqrt (n : ℝ) -
          7 / 6)))
      =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  rw [Asymptotics.isLittleO_one_iff]
  exact lastCarCondMean_tendsto p

/-! ### Total variation bounds, `p = 1 / 2` rate `Θ(1 / n)`, and generic `Θ(1 / √n)` rate -/

/-- Total variation distance `(1 / 2) ∑_{j : Fin n} |Q_{n, p}(j) - 1 / n|` between
`lastCarCondPMF n p` and the uniform distribution on `Fin n`. -/
noncomputable def lastCarTvDist (n : ℕ) (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n p j - 1 / (n : ℝ)|

/-- Definitional unfolding of `lastCarTvDist`. -/
theorem lastCarTvDist_def (n : ℕ) (p : ℝ) :
    lastCarTvDist n p = (1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n p j - 1 / (n : ℝ)| := by rfl

/-- Nonnegativity of `lastCarTvDist n p`. -/
theorem lastCarTvDist_nonneg (n : ℕ) (p : ℝ) : 0 ≤ lastCarTvDist n p := by
  rw [lastCarTvDist_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Exact equality between `probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n))` and
`lastCarTvDist n p` for `1 ≤ n` and `p ∈ Set.Icc 0 1`. -/
theorem probTvDist_lastCarCondMeasure_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) = lastCarTvDist n p := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := isProbabilityMeasure_lastCarCondMeasure hn hp
  have := isProbabilityMeasure_unifFinMeasure (Fin n)
  rw [InformationTheory.probTvDist_eq_half_sum_abs, lastCarTvDist_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lastCarCondMeasure_real_singleton hp j, measureReal_def, unifFinMeasure_singleton,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Street-reversal invariance of `lastCarTvDist`: `lastCarTvDist n (1 - p) = lastCarTvDist n p`. -/
theorem lastCarTvDist_rev (n : ℕ) (p : ℝ) : lastCarTvDist n (1 - p) = lastCarTvDist n p := by
  rw [lastCarTvDist_def, lastCarTvDist_def]; congr 1
  refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
    fun j _ ↦ ?_
  rw [lastCarCondPMF_rev (1 - p) j, sub_sub_cancel]

/-- Total variation symmetry between `p = 0` and `p = 1`:
`probTvDist (lastCarCondMeasure n 0) (unifFinMeasure (Fin n)) =
  probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n))` for `1 ≤ n`. -/
theorem probTvDist_lastCarCondMeasure_zero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    probTvDist (lastCarCondMeasure n 0) (unifFinMeasure (Fin n)) =
      probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) := by
  rw [probTvDist_lastCarCondMeasure_eq hn ⟨le_rfl, zero_le_one⟩,
    probTvDist_lastCarCondMeasure_eq hn ⟨zero_le_one, le_rfl⟩, show (0 : ℝ) = 1 - 1 by norm_num,
    lastCarTvDist_rev]

/-- Convexity total-variation bounds for `lastCarTvDist`: for `p ∈ Set.Icc 0 1`,
`|2p - 1| * lastCarTvDist n 1 ≤ lastCarTvDist n p ≤ lastCarTvDist n 1`. -/
theorem lastCarTvDist_bounds (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    |2 * p - 1| * lastCarTvDist n 1 ≤ lastCarTvDist n p ∧
      lastCarTvDist n p ≤ lastCarTvDist n 1 := by
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hup : lastCarTvDist n p ≤ p * lastCarTvDist n 1 + (1 - p) * lastCarTvDist n 0 := by
    rw [lastCarTvDist_def, lastCarTvDist_def, lastCarTvDist_def]
    have hrhs : p * ((1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n 1 j - 1 / (n : ℝ)|) +
          (1 - p) * ((1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n 0 j - 1 / (n : ℝ)|) =
        (1 / 2 : ℝ) * ∑ j : Fin n, (p * |lastCarCondPMF n 1 j - 1 / (n : ℝ)| +
          (1 - p) * |lastCarCondPMF n 0 j - 1 / (n : ℝ)|) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    rw [lastCarCondPMF_eq_convex p j,
      show p * lastCarCondPMF n 1 j + (1 - p) * lastCarCondPMF n 0 j - 1 / (n : ℝ) =
        p * (lastCarCondPMF n 1 j - 1 / (n : ℝ)) +
          (1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ)) by ring]
    calc |p * (lastCarCondPMF n 1 j - 1 / (n : ℝ)) +
            (1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ))|
        ≤ |p * (lastCarCondPMF n 1 j - 1 / (n : ℝ))| +
            |(1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ))| := abs_add_le _ _
      _ = p * |lastCarCondPMF n 1 j - 1 / (n : ℝ)| +
            (1 - p) * |lastCarCondPMF n 0 j - 1 / (n : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1]
  have hrev0 : lastCarTvDist n 0 = lastCarTvDist n 1 := by
    rw [show (0 : ℝ) = 1 - 1 by norm_num, lastCarTvDist_rev]
  have hupper : lastCarTvDist n p ≤ lastCarTvDist n 1 := by
    rw [hrev0] at hup; linarith
  have hlow1 : p * lastCarTvDist n 1 - (1 - p) * lastCarTvDist n 0 ≤ lastCarTvDist n p := by
    rw [lastCarTvDist_def, lastCarTvDist_def, lastCarTvDist_def]
    have hlhs : p * ((1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n 1 j - 1 / (n : ℝ)|) -
          (1 - p) * ((1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n 0 j - 1 / (n : ℝ)|) =
        (1 / 2 : ℝ) * ∑ j : Fin n, (p * |lastCarCondPMF n 1 j - 1 / (n : ℝ)| -
          (1 - p) * |lastCarCondPMF n 0 j - 1 / (n : ℝ)|) := by
      simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    have hA : p * |lastCarCondPMF n 1 j - 1 / (n : ℝ)| =
        |p * (lastCarCondPMF n 1 j - 1 / (n : ℝ))| := by
      rw [abs_mul, abs_of_nonneg hp0]
    have hB : (1 - p) * |lastCarCondPMF n 0 j - 1 / (n : ℝ)| =
        |(-(1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ)))| := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp1]
    rw [lastCarCondPMF_eq_convex p j,
      show p * lastCarCondPMF n 1 j + (1 - p) * lastCarCondPMF n 0 j - 1 / (n : ℝ) =
        p * (lastCarCondPMF n 1 j - 1 / (n : ℝ)) -
          (-(1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ))) by ring, hA, hB]
    exact abs_sub_abs_le_abs_sub _ _
  have hlow2 : (1 - p) * lastCarTvDist n 0 - p * lastCarTvDist n 1 ≤ lastCarTvDist n p := by
    rw [lastCarTvDist_def, lastCarTvDist_def, lastCarTvDist_def]
    have hlhs : (1 - p) * ((1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n 0 j - 1 / (n : ℝ)|) -
          p * ((1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n 1 j - 1 / (n : ℝ)|) =
        (1 / 2 : ℝ) * ∑ j : Fin n, ((1 - p) * |lastCarCondPMF n 0 j - 1 / (n : ℝ)| -
          p * |lastCarCondPMF n 1 j - 1 / (n : ℝ)|) := by
      simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    have hA : (1 - p) * |lastCarCondPMF n 0 j - 1 / (n : ℝ)| =
        |(1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ))| := by
      rw [abs_mul, abs_of_nonneg hp1]
    have hB : p * |lastCarCondPMF n 1 j - 1 / (n : ℝ)| =
        |(-p * (lastCarCondPMF n 1 j - 1 / (n : ℝ)))| := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp0]
    rw [lastCarCondPMF_eq_convex p j,
      show p * lastCarCondPMF n 1 j + (1 - p) * lastCarCondPMF n 0 j - 1 / (n : ℝ) =
        (1 - p) * (lastCarCondPMF n 0 j - 1 / (n : ℝ)) -
          (-p * (lastCarCondPMF n 1 j - 1 / (n : ℝ))) by ring, hA, hB]
    exact abs_sub_abs_le_abs_sub _ _
  rw [hrev0] at hlow1 hlow2
  refine ⟨?_, hupper⟩
  rcases le_total (1 / 2 : ℝ) p with hge | hle
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- Convexity total-variation comparison bounds for `lastCarCondMeasure n p`: for `1 ≤ n` and
`p ∈ Set.Icc 0 1`, `|2p - 1| * probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) ≤
  probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) ≤
  probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n))`. -/
theorem probTvDist_lastCarCondMeasure_bounds {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    |2 * p - 1| * probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) ≤
        probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) ∧
      probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) ≤
        probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) := by
  rw [probTvDist_lastCarCondMeasure_eq hn hp,
    probTvDist_lastCarCondMeasure_eq hn ⟨zero_le_one, le_rfl⟩]
  exact lastCarTvDist_bounds n hp

/-- Closed-form midpoint identity for `Q_{n, 1 / 2}(j)`:
`Q_{n, 1 / 2}(j) = 1 / (n + 1) + C(n - 1, n - 1 - j) * (j + 1)^(j - 1) * (n - j)^(n - j - 2) /
  (2 * (n + 1)^(n - 1))`. -/
theorem lastCarCondPMF_half_eq {n : ℕ} (j : Fin n) :
    lastCarCondPMF n (1 / 2) j = 1 / ((n : ℝ) + 1) +
      ((n - 1).choose (n - 1 - j.1) : ℝ) * ((j.1 + 1 : ℝ) ^ ((j.1 : ℤ) - 1)) *
        ((n - j.1 : ℝ) ^ (((n - 1 - j.1 : ℕ) : ℤ) - 1)) /
        (2 * ((n : ℝ) + 1) ^ (n - 1)) := by
  have hn : 1 ≤ n := j.pos
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Fin.fin_one_eq_zero j, lastCarCondPMF_eq (1 / 2) 0]
    simp; norm_num
  have hsum : ∑ s ∈ Finset.range n, shuffleTerm' n s = 2 * ((n : ℝ) + 1) ^ (n - 2) := by
    have hA := abelSum_neg_one_neg_one (n - 1) one_ne_zero one_ne_zero
      (Or.inl (Nat.le_sub_of_add_le hn2))
    have hcast : ∀ s ∈ Finset.range n, shuffleTerm' n s = ((n - 1).choose s : ℝ) *
        (1 + (s : ℝ)) ^ ((s : ℤ) + (-1 : ℤ)) *
          (1 + ((n - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((n - 1 : ℕ) : ℤ) - (s : ℤ) + (-1 : ℤ)) :=
      fun s hs ↦ by
        have := Finset.mem_range.mp hs
        dsimp only [shuffleTerm']
        rw [Nat.cast_sub (by omega),
          show 1 + ((n - 1 : ℕ) : ℝ) - (s : ℝ) = (n : ℝ) - (s : ℝ) by
            rw [Nat.cast_sub hn]; push_cast; ring,
          show (1 : ℝ) + (s : ℝ) = (s : ℝ) + 1 by ring,
          show ((n - 1 : ℕ) : ℤ) - (s : ℤ) + (-1 : ℤ) = (n : ℤ) - (s : ℤ) - 2 by omega,
          show (s : ℤ) + (-1 : ℤ) = (s : ℤ) - 1 by omega]
        ring
    have hA_eq : ∑ s ∈ Finset.range n, ((n - 1).choose s : ℝ) *
        (1 + (s : ℝ)) ^ ((s : ℤ) + (-1 : ℤ)) *
          (1 + ((n - 1 : ℕ) : ℝ) - (s : ℝ)) ^ (((n - 1 : ℕ) : ℤ) - (s : ℤ) + (-1 : ℤ)) =
        abelSum (n - 1) 1 1 (-1) (-1) := by
      rw [abelSum_def, show (n - 1) + 1 = n by omega]
    rw [Finset.sum_congr rfl hcast, hA_eq, hA,
      show (((n - 1 : ℕ) : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast,
      show (1 : ℝ) + 1 + ((n - 1 : ℕ) : ℝ) = (n : ℝ) + 1 by rw [Nat.cast_sub hn]; push_cast; ring]
    norm_num
  have hpart : (∑ s ∈ Finset.Icc (n - j.1) (n - 1), shuffleTerm' n s) +
        (∑ s ∈ Finset.range (n - 1 - j.1), shuffleTerm' n s) =
      (∑ s ∈ Finset.range n, shuffleTerm' n s) - shuffleTerm' n (n - 1 - j.1) := by
    have hsplit : Finset.range n =
        Finset.range (n - 1 - j.1) ∪
          insert (n - 1 - j.1) (Finset.Icc (n - j.1) (n - 1)) := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
      have := j.2; omega
    have hdisj : Disjoint (Finset.range (n - 1 - j.1))
        (insert (n - 1 - j.1) (Finset.Icc (n - j.1) (n - 1))) :=
      Finset.disjoint_left.mpr fun s h₁ h₂ ↦ by
        simp only [Finset.mem_range] at h₁
        simp only [Finset.mem_insert, Finset.mem_Icc] at h₂; omega
    have hnot : n - 1 - j.1 ∉ Finset.Icc (n - j.1) (n - 1) := by
      simp only [Finset.mem_Icc]; have := j.2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnot]; ring
  have hsymm : shuffleTerm' n (n - 1 - j.1) = ((n - 1).choose (n - 1 - j.1) : ℝ) *
      ((j.1 + 1 : ℝ) ^ ((j.1 : ℤ) - 1)) *
      ((n - j.1 : ℝ) ^ (((n - 1 - j.1 : ℕ) : ℤ) - 1)) := by
    dsimp only [shuffleTerm']
    rw [show (n - (n - 1 - j.1) : ℕ) = j.1 + 1 by have := j.2; omega,
      show (n : ℤ) - ((n - 1 - j.1 : ℕ) : ℤ) - 2 = (j.1 : ℤ) - 1 by have := j.2; omega,
      show (((n - 1 - j.1 : ℕ) : ℝ) + 1) = (n : ℝ) - (j.1 : ℝ) by
        rw [Nat.cast_sub (Nat.le_sub_one_of_lt j.2), Nat.cast_sub hn]; ring]
    push_cast; rfl
  rw [lastCarCondPMF_eq (1 / 2) j, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  change 2 / ((n : ℝ) + 1) - (1 / ((n : ℝ) + 1) ^ (n - 1)) *
      ((1 / 2 : ℝ) * ∑ s ∈ Finset.Icc (n - j.1) (n - 1), shuffleTerm' n s +
        (1 / 2 : ℝ) * ∑ s ∈ Finset.range (n - 1 - j.1), shuffleTerm' n s) = _
  rw [← mul_add, hpart, hsum, hsymm]
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpow : ((n : ℝ) + 1) ^ (n - 1) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  rw [hpow]; field_simp [hn1_ne, pow_ne_zero (n - 2) hn1_ne]; ring

/-- Non-asymptotic upper bound at `p = 1 / 2`: `probTvDist Q_{n, 1 / 2} Uni_n ≤ 1 / (n + 1)`
for all `1 ≤ n`. -/
theorem probTvDist_lastCarCondMeasure_half_le {n : ℕ} (hn : 1 ≤ n) :
    probTvDist (lastCarCondMeasure n (1 / 2)) (unifFinMeasure (Fin n)) ≤ 1 / ((n : ℝ) + 1) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  rw [probTvDist_lastCarCondMeasure_eq hn hp, lastCarTvDist_def]
  have hsum1 : ∑ j : Fin n, lastCarCondPMF n (1 / 2) j = 1 := by
    have : IsProbabilityMeasure (lastCarCondMeasure n (1 / 2)) :=
      isProbabilityMeasure_lastCarCondMeasure hn hp
    calc ∑ j : Fin n, lastCarCondPMF n (1 / 2) j
        = ∑ j ∈ Finset.univ, (lastCarCondMeasure n (1 / 2)).real {j} :=
          Finset.sum_congr rfl fun j _ ↦ (lastCarCondMeasure_real_singleton hp j).symm
      _ = (lastCarCondMeasure n (1 / 2)).real Set.univ := by
          rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ]
      _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hge : ∀ j : Fin n, 1 / ((n : ℝ) + 1) ≤ lastCarCondPMF n (1 / 2) j := fun j ↦ by
    rw [lastCarCondPMF_half_eq j]
    have h1 : (0 : ℝ) ≤ ((j.1 + 1 : ℝ) ^ ((j.1 : ℤ) - 1)) := zpow_nonneg (by positivity) _
    have h2 : (0 : ℝ) ≤ ((n - j.1 : ℝ) ^ (((n - 1 - j.1 : ℕ) : ℤ) - 1)) := by
      refine zpow_nonneg ?_ _
      have : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.2.le
      linarith
    linarith [show 0 ≤ ((n - 1).choose (n - 1 - j.1) : ℝ) *
        ((j.1 + 1 : ℝ) ^ ((j.1 : ℤ) - 1)) *
        ((n - j.1 : ℝ) ^ (((n - 1 - j.1 : ℕ) : ℤ) - 1)) /
        (2 * ((n : ℝ) + 1) ^ (n - 1)) by positivity]
  have hpt : ∀ j : Fin n, |lastCarCondPMF n (1 / 2) j - 1 / (n : ℝ)| ≤
      (lastCarCondPMF n (1 / 2) j - 1 / ((n : ℝ) + 1)) +
        1 / ((n : ℝ) * ((n : ℝ) + 1)) := fun j ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsub : lastCarCondPMF n (1 / 2) j - 1 / (n : ℝ) =
        (lastCarCondPMF n (1 / 2) j - 1 / ((n : ℝ) + 1)) - 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp [hn_ne, hn1_ne]; ring
    rw [hsub]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (sub_nonneg.mpr (hge j)),
        abs_of_pos (show 0 < 1 / ((n : ℝ) * ((n : ℝ) + 1)) by positivity)])
  calc (1 / 2 : ℝ) * ∑ j : Fin n, |lastCarCondPMF n (1 / 2) j - 1 / (n : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ j : Fin n, ((lastCarCondPMF n (1 / 2) j - 1 / ((n : ℝ) + 1)) +
          1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
    _ = 1 / ((n : ℝ) + 1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn_ne, hn1_ne]; ring

/-- Non-asymptotic lower bound at `p = 1 / 2` from the `j = 0` (`s = n - 1`) summand for `1 ≤ n`. -/
theorem probTvDist_lastCarCondMeasure_half_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * |((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) -
        1 / ((n : ℝ) * ((n : ℝ) + 1))| ≤
      probTvDist (lastCarCondMeasure n (1 / 2)) (unifFinMeasure (Fin n)) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  rw [probTvDist_lastCarCondMeasure_eq hn hp, lastCarTvDist_def]
  have hsingle := Finset.single_le_sum
    (f := fun j : Fin n ↦ |lastCarCondPMF n (1 / 2) j - 1 / (n : ℝ)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have h0 : lastCarCondPMF n (1 / 2) ⟨0, hn⟩ - 1 / (n : ℝ) =
      ((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) -
        1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [lastCarCondPMF_half_eq ⟨0, hn⟩]
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add, zero_sub, sub_zero, zpow_neg_one, inv_one,
      mul_one, Nat.choose_self, Nat.cast_one, one_mul]
    rw [show (((n - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 2 by omega]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn_ne, hn1_ne]; ring
  rw [← h0]
  exact mul_le_mul_of_nonneg_left hsingle (by positivity)

private lemma exp_neg_one_le_div_pow (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-1) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (((n : ℝ) + 1) / (n : ℝ)) ^ (n - 1) ≤ Real.exp 1 := by
    rw [show ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) by field_simp [hn_pos.ne']]
    calc (1 + 1 / (n : ℝ)) ^ (n - 1)
        ≤ (Real.exp (1 / (n : ℝ))) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hn_pos).mpr
          (by exact_mod_cast Nat.sub_le n 1))
  rw [Real.exp_neg, show (n : ℝ) / ((n : ℝ) + 1) = (((n : ℝ) + 1) / (n : ℝ))⁻¹ by rw [inv_div],
    inv_pow]
  exact inv_anti₀ (by positivity) hpow

/-- Exact `Θ(1 / n)` total-variation convergence rate at `p = 1 / 2`: the total variation
distance between `lastCarCondMeasure n (1 / 2)` and the uniform measure `unifFinMeasure (Fin n)`
satisfies `‖Q_{n, 1 / 2} - Uni_n‖_TV = Θ(1 / n)`. -/
theorem probTvDist_lastCarCondMeasure_half_isTheta :
    (fun n : ℕ ↦ probTvDist (lastCarCondMeasure n (1 / 2)) (unifFinMeasure (Fin n)))
      =Θ[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
  have hup : (fun n : ℕ ↦ probTvDist (lastCarCondMeasure n (1 / 2)) (unifFinMeasure (Fin n)))
      =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ici_mem_atTop 1] with n hn
    have hn1 : 1 ≤ n := Set.mem_Ici.mp hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Real.norm_of_nonneg (probTvDist_nonneg _ _), Real.norm_of_nonneg (by positivity), one_mul]
    exact (probTvDist_lastCarCondMeasure_half_le hn1).trans
      (div_le_div_of_nonneg_left zero_le_one hn_pos (by linarith))
  have hlo : (fun n : ℕ ↦ 1 / (n : ℝ))
      =O[atTop] fun n : ℕ ↦ probTvDist (lastCarCondMeasure n (1 / 2)) (unifFinMeasure (Fin n)) := by
    let c : ℝ := 1 / (8 * Real.exp 1)
    have hc_pos : 0 < c := by positivity
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [Ici_mem_atTop 16] with n hn
    have hn16 : 16 ≤ n := Set.mem_Ici.mp hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow := exp_neg_one_le_div_pow n hn1
    have hexp_lt : Real.exp 1 < 4 := by
      have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hinv : Real.exp (1 / 2) < 2 := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg] at hhalf
        have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
        nlinarith [inv_mul_cancel₀ hexp_pos.ne']
      calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
        _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
        _ < 2 * 2 := mul_lt_mul' hinv.le hinv (by positivity) (by positivity)
        _ = 4 := by norm_num
    have hge1 : 1 / (2 * Real.exp 1 * (n : ℝ)) ≤
        ((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) := by
      have hrew : ((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) =
          (1 / (2 * (n : ℝ))) * ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) := by
        rw [div_pow, show ((n : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) - 1 by omega,
          zpow_sub₀ hn_pos.ne', zpow_natCast, zpow_one]
        field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ^ (n - 1) ≠ 0)]
      rw [Real.exp_neg] at hpow
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
      linarith [show (1 / (2 * (n : ℝ))) * (Real.exp 1)⁻¹ = 1 / (2 * Real.exp 1 * (n : ℝ)) by ring]
    have hdiff_ge : c * (1 / (n : ℝ)) ≤ (1 / 2 : ℝ) *
        |((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) -
          1 / ((n : ℝ) * ((n : ℝ) + 1))| := by
      have hsub_pos : 0 < 1 / (4 * Real.exp 1 * (n : ℝ)) - 1 / (2 * ((n : ℝ) * ((n : ℝ) + 1))) := by
        have h16R : (16 : ℝ) ≤ n := by exact_mod_cast hn16
        rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.exp_pos 1, hexp_lt]
      have hge_main : c * (1 / (n : ℝ)) ≤
          1 / (4 * Real.exp 1 * (n : ℝ)) - 1 / (2 * ((n : ℝ) * ((n : ℝ) + 1))) := by
        have h16R : (16 : ℝ) ≤ n := by exact_mod_cast hn16
        have h1 : 1 / (2 * ((n : ℝ) * ((n : ℝ) + 1))) ≤ 1 / (8 * Real.exp 1 * (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.exp_pos 1, hexp_lt]
        have h2 : 1 / (4 * Real.exp 1 * (n : ℝ)) - 1 / (8 * Real.exp 1 * (n : ℝ)) =
            c * (1 / (n : ℝ)) := by dsimp only [c]; ring
        linarith
      have hle_abs : 1 / (4 * Real.exp 1 * (n : ℝ)) - 1 / (2 * ((n : ℝ) * ((n : ℝ) + 1))) ≤
          (1 / 2 : ℝ) * |((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) -
            1 / ((n : ℝ) * ((n : ℝ) + 1))| := by
        have hhalf_ge : 1 / (4 * Real.exp 1 * (n : ℝ)) ≤
            (1 / 2 : ℝ) * (((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1))) := by
          linarith [hge1, show (1 / 2 : ℝ) * (1 / (2 * Real.exp 1 * (n : ℝ))) =
            1 / (4 * Real.exp 1 * (n : ℝ)) by ring]
        have hdiv2 : (1 : ℝ) / (2 * ((n : ℝ) * ((n : ℝ) + 1))) =
            (1 / 2 : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
          field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        have hpos_inner : 0 ≤ ((n : ℝ) ^ ((n : ℤ) - 2)) / (2 * ((n : ℝ) + 1) ^ (n - 1)) -
            1 / ((n : ℝ) * ((n : ℝ) + 1)) := by linarith [hhalf_ge, hsub_pos, hdiv2]
        rw [abs_of_nonneg hpos_inner]; linarith [hhalf_ge, hdiv2]
      exact hge_main.trans hle_abs
    have hfinal := hdiff_ge.trans (probTvDist_lastCarCondMeasure_half_ge hn1)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (probTvDist_nonneg _ _),
      le_inv_mul_iff₀ hc_pos]
    exact hfinal
  exact ⟨hup, hlo⟩

private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have ha_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
      rw [div_le_iff₀ ha_pos]
      nlinarith [Real.sqrt_nonneg (N : ℝ),
        Real.sqrt_le_sqrt (show (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ N)]
    linarith

/-- Unconditional upper convergence rate at `p = 1` via `Combinatorics.abs_parkingMarginalDev_le`:
`‖Q_{n, 1} - Uni_n‖_TV = O(1 / √n)`. -/
theorem probTvDist_lastCarCondMeasure_one_isBigO :
    (fun n : ℕ ↦ probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)))
      =O[atTop] fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := Combinatorics.abs_parkingMarginalDev_le
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [Ici_mem_atTop 2] with n hn
  have hn2 : 2 ≤ n := Set.mem_Ici.mp hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_of_nonneg (probTvDist_nonneg _ _), Real.norm_of_nonneg (by positivity),
    probTvDist_lastCarCondMeasure_eq hn1 hp1, lastCarTvDist_def]
  have hpt : ∀ j : Fin n, |lastCarCondPMF n 1 j - 1 / (n : ℝ)| ≤
      (C / (n : ℝ)) * (1 / Real.sqrt ((j.1 + 1 : ℕ) : ℝ) +
        1 / Real.sqrt ((n - j.1 : ℕ) : ℝ)) := fun j ↦ by
    rw [lastCarCondPMF_one_eq_parkingMarginal]
    have hdev : parkingMarginal n j - 1 / (n : ℝ) = parkingMarginalDev n j / (n : ℝ) := by
      rw [parkingMarginalDev_def]; field_simp [hn_pos.ne']
    rw [hdev, abs_div, abs_of_pos hn_pos]
    have hmin_le : C / Real.sqrt ((min (j.1 + 1) (n - j.1) : ℕ) : ℝ) ≤
        C * (1 / Real.sqrt ((j.1 + 1 : ℕ) : ℝ) + 1 / Real.sqrt ((n - j.1 : ℕ) : ℝ)) := by
      rcases min_cases (j.1 + 1) (n - j.1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin, mul_add]
        have : 0 ≤ C * (1 / Real.sqrt ((n - j.1 : ℕ) : ℝ)) := by positivity
        linarith [show C / Real.sqrt ((j.1 + 1 : ℕ) : ℝ) =
          C * (1 / Real.sqrt ((j.1 + 1 : ℕ) : ℝ)) by ring]
      · rw [hmin, mul_add]
        have : 0 ≤ C * (1 / Real.sqrt ((j.1 + 1 : ℕ) : ℝ)) := by positivity
        linarith [show C / Real.sqrt ((n - j.1 : ℕ) : ℝ) =
          C * (1 / Real.sqrt ((n - j.1 : ℕ) : ℝ)) by ring]
    calc |parkingMarginalDev n j| / (n : ℝ)
        ≤ (C / Real.sqrt ((min (j.1 + 1) (n - j.1) : ℕ) : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hC n hn2 j) hn_pos.le
      _ ≤ (C * (1 / Real.sqrt ((j.1 + 1 : ℕ) : ℝ) +
            1 / Real.sqrt ((n - j.1 : ℕ) : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hmin_le hn_pos.le
      _ = _ := by ring
  have hs1 : ∑ j : Fin n, (1 : ℝ) / Real.sqrt ((j.1 + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ) :=
    Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) fun _ _ ↦ rfl
  have hs2 : ∑ j : Fin n, (1 : ℝ) / Real.sqrt ((n - j.1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ) :=
    Finset.sum_bij (fun j _ ↦ n - j.1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt j.2, Nat.sub_le n j.1⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨n - k, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) fun _ _ ↦ rfl
  have hsum := (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2])
  have htot : (1 / 2 : ℝ) * ((C / (n : ℝ)) *
        (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ) +
          ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ))) ≤
      (2 * C) * (1 / Real.sqrt (n : ℝ)) := by
    have hI := sum_inv_sqrt_Icc_le n
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc (1 / 2 : ℝ) * ((C / (n : ℝ)) *
          (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ) +
            ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ)))
        ≤ (1 / 2 : ℝ) * ((C / (n : ℝ)) * (2 * Real.sqrt (n : ℝ) + 2 * Real.sqrt (n : ℝ))) := by
          gcongr
      _ = (2 * C) * (1 / Real.sqrt (n : ℝ)) := by
          field_simp [hn_pos.ne', hs_pos.ne']; rw [hsq]; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans htot

/-- Eventual `1 / √n`-scale lower bound at `p = 1` proved via the variational formula
`half_sum_sub_le_probTvDist` with test function `f(j) = (j + 1) / n` and `lastCarCondMean_tendsto`:
`√(2π) / (16 √n) ≤ ‖Q_{n, 1} - Uni_n‖_TV` eventually as `n → ∞`. -/
theorem probTvDist_lastCarCondMeasure_one_lower_eventually :
    ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (2 * Real.pi) / 16) * (1 / Real.sqrt (n : ℝ)) ≤
        probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) := by
  have hmean := lastCarCondMean_tendsto 1
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1) / (2 * Real.sqrt (n : ℝ)) - lastCarCondMean n 1 / Real.sqrt (n : ℝ))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) / 4)) := by
    have h0 := (hmean.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).add
      (hsqrt_lim.const_mul (7 / 6 : ℝ))
    have hsimp : Tendsto (fun n : ℕ ↦
        (lastCarCondMean n 1 - (((n : ℝ) + 1) / 2 -
          (2 * (1 : ℝ) - 1) * (Real.sqrt (2 * Real.pi) / 4 * Real.sqrt (n : ℝ) - 7 / 6))) /
            Real.sqrt (n : ℝ) +
          (7 / 6 : ℝ) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using h0
    have hneg := hsimp.neg
    rw [neg_zero] at hneg
    have hadd := hneg.add (tendsto_const_nhds (x := Real.sqrt (2 * Real.pi) / 4))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with n hn
    have hs_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (Set.mem_Ici.mp hn))).ne'
    field_simp [hs_ne]; ring
  have hlt : Real.sqrt (2 * Real.pi) / 8 < Real.sqrt (2 * Real.pi) / 4 := by
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hev_pos := hratio.eventually (Ici_mem_nhds hlt)
  filter_upwards [hev_pos, Ici_mem_atTop 1] with n hn_lim hn1
  have hn1' : 1 ≤ n := Set.mem_Ici.mp hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hp1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn1'⟩⟩
  have := isProbabilityMeasure_lastCarCondMeasure hn1' hp1
  have := isProbabilityMeasure_unifFinMeasure (Fin n)
  let f : Fin n → ℝ := fun j ↦ ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  have hf_le : ∀ j : Fin n, |f j| ≤ 1 := fun j ↦ by
    have hj_pos : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) := by positivity
    have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.2
    rw [abs_of_nonneg (div_nonneg hj_pos hn_pos.le)]
    exact (div_le_one hn_pos).mpr hj_le
  have hvar := half_sum_sub_le_probTvDist (unifFinMeasure (Fin n)) (lastCarCondMeasure n 1) hf_le
  have hsymm_tv : probTvDist (unifFinMeasure (Fin n)) (lastCarCondMeasure n 1) =
      probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) := by
    simp_rw [InformationTheory.probTvDist_eq_half_sum_abs, abs_sub_comm]
  rw [hsymm_tv] at hvar
  have huni : ∑ j : Fin n, f j * (unifFinMeasure (Fin n)).real {j} =
      ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
    have hterm : ∀ j : Fin n, f j * (unifFinMeasure (Fin n)).real {j} =
        ((j.1 + 1 : ℕ) : ℝ) / ((n : ℝ) ^ 2) := fun j ↦ by
      rw [measureReal_def, unifFinMeasure_singleton, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      dsimp only [f]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div,
      show ∑ j : Fin n, ((j.1 + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 by
        linarith [two_mul_sum_fin_succ n]]
    field_simp [hn_pos.ne']
  have hq : ∑ j : Fin n, f j * (lastCarCondMeasure n 1).real {j} =
      lastCarCondMean n 1 / (n : ℝ) := by
    rw [lastCarCondMean_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lastCarCondMeasure_real_singleton hp1 j]; dsimp only [f]; ring
  rw [huni, hq] at hvar
  have hrew : (1 / 2 : ℝ) * (((n : ℝ) + 1) / (2 * (n : ℝ)) - lastCarCondMean n 1 / (n : ℝ)) =
      (1 / 2 : ℝ) * (((n : ℝ) + 1) / (2 * Real.sqrt (n : ℝ)) -
        lastCarCondMean n 1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne', hs_pos.ne']; rw [hsq]; ring
  rw [hrew] at hvar
  have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Set.mem_Ici.mp hn_lim)
    (by positivity : (0 : ℝ) ≤ 1 / 2)) (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ))
  have hcoef : (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi) / 8) * (1 / Real.sqrt (n : ℝ)) =
      (Real.sqrt (2 * Real.pi) / 16) * (1 / Real.sqrt (n : ℝ)) := by ring
  linarith [hcoef, hstep, hvar]

/-- Generic `Θ(1 / √n)` total-variation convergence rate: for every `p ∈ Set.Icc 0 1` with
`p ≠ 1 / 2`, `probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) = Θ(1 / √n)`. -/
theorem probTvDist_lastCarCondMeasure_isTheta {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp_ne : p ≠ 1 / 2) :
    (fun n : ℕ ↦ probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)))
      =Θ[atTop] fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ) := by
  have hup : (fun n : ℕ ↦ probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)))
      =O[atTop] fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ) := by
    have hb : (fun n : ℕ ↦ probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)))
        =O[atTop] fun n : ℕ ↦ probTvDist (lastCarCondMeasure n 1) (unifFinMeasure (Fin n)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ici_mem_atTop 1] with n hn
      rw [Real.norm_of_nonneg (probTvDist_nonneg _ _),
        Real.norm_of_nonneg (probTvDist_nonneg _ _), one_mul]
      exact (probTvDist_lastCarCondMeasure_bounds (Set.mem_Ici.mp hn) hp).2
    exact hb.trans probTvDist_lastCarCondMeasure_one_isBigO
  have hlo : (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ))
      =O[atTop] fun n : ℕ ↦ probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) := by
    let a : ℝ := |2 * p - 1| * (Real.sqrt (2 * Real.pi) / 16)
    have h2p : 0 < |2 * p - 1| := abs_pos.mpr (sub_ne_zero.mpr (by intro h; apply hp_ne; linarith))
    have ha_pos : 0 < a := by positivity
    refine Asymptotics.IsBigO.of_bound a⁻¹ ?_
    filter_upwards [Ici_mem_atTop 1, probTvDist_lastCarCondMeasure_one_lower_eventually]
      with n hn1 hlow1
    have hn1' : 1 ≤ n := Set.mem_Ici.mp hn1
    have hbd := (probTvDist_lastCarCondMeasure_bounds hn1' hp).1
    have hmul := mul_le_mul_of_nonneg_left hlow1 (abs_nonneg (2 * p - 1))
    have hineq : a * (1 / Real.sqrt (n : ℝ)) ≤
        probTvDist (lastCarCondMeasure n p) (unifFinMeasure (Fin n)) := by
      dsimp only [a]; linarith [mul_assoc (|2 * p - 1|) (Real.sqrt (2 * Real.pi) / 16)
        (1 / Real.sqrt (n : ℝ))]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (probTvDist_nonneg _ _),
      le_inv_mul_iff₀ ha_pos]
    exact hineq
  exact ⟨hup, hlo⟩

end

end Papers.arxiv_2211_00536
