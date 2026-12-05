module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ChartPartition
public import Papers.arxiv_2210_17413.ParticularPoleAsymptotics

/-!
# Timelike Asymptotics for the Particular Solution

Combines the far-field decay, spherical partition of unity, away-from-poles decay, and pole-chart
stationary-phase expansions around $\pm w$ to prove the full timelike asymptotic expansion
`particularSolution_timelike_asymp` for the inhomogeneous solution $u^f$ (`Section 5`,
`main.tex:658–950`) of M. N. Demchenko, *Asymptotic properties of solutions to a certain
ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `particularSolution_timelike_asymp`: `HasTimelikeAsymptotics m (particularSolution m f)` with
  forward amplitude `asymptoticCoeffPlus m f 0` and backward amplitude
  `asymptoticCoeffMinus m f 0`.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 658–950.

## Formalization notes

None in `particularSolution_timelike_asymp`; see `Papers/arxiv_2210_17413/README.md` under
`## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped SchwartzMap

section ParticularTimelikeAsymptotics

private lemma isBigO_rpow_of_nat_neg_ge_pa {g : ℝ → ℂ} {N : ℕ} {r : ℝ} (hr : r ≤ (N : ℝ))
    (hg : g =O[atTop] (fun s : ℝ ↦ |s| ^ (-(N : ℝ)))) :
    g =O[atTop] (fun s : ℝ ↦ s ^ (-r)) := by
  refine hg.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
  have hs_pos : 0 < s := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    abs_of_pos hs_pos]
  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)

/-- Timelike asymptotic expansion of the particular inhomogeneous solution $u^f$ with forward
amplitude `asymptoticCoeffPlus m f 0` and backward amplitude `asymptoticCoeffMinus m f 0`. -/
theorem particularSolution_timelike_asymp {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) :
    HasTimelikeAsymptotics m (particularSolution m f)
      (fun q ↦ asymptoticCoeffPlus m f 0 q.1 q.2)
      (fun q ↦ asymptoticCoeffMinus m f 0 q.1 q.2) := by
  rw [hasTimelikeAsymptotics_iff]
  intro θ w
  have hθ : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp θ.2
  let δ_cap : ℝ := (1 - ‖θ.1‖) / 16
  have hδ0 : 0 < δ_cap := by dsimp [δ_cap]; linarith
  have hδ1 : δ_cap < 1 / 4 := by dsimp [δ_cap]; linarith [norm_nonneg θ.1]
  obtain ⟨χ_plus, χ_minus, k, u_away, ψ_away, hχp_cd, hχm_cd, hψ_cd, hχp_supp, hχm_supp,
    hψ_supp, hχp_0, hχm_0, hcap_p, hcap_m, haway, hsum⟩ :=
    exists_nearChart_partition_sum hn hm f θ.1 w hδ0 hδ1
  let c_norm : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ)))
  let rem : ℝ → ℝ := fun s ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))
  have hr_le : ((d : ℝ) + (n : ℝ) + 1) / 2 ≤ ((d + n + 1 : ℕ) : ℝ) := by
    have hnn : (0 : ℝ) ≤ (d : ℝ) + (n : ℝ) + 1 := by positivity
    push_cast; linarith
  have h_far :
      (fun s : ℝ ↦ c_norm * particularFar m f (s • θ.1, s • (w : TimeVec n))) =O[atTop] rem :=
    (isBigO_rpow_of_nat_neg_ge_pa hr_le
      (particularFar_timelike_decay hm f θ.1 w (d + n + 1))).const_mul_left c_norm
  have h_plus := nearChart_plus_asymp hn hm f hθ w hχp_cd hχp_supp hχp_0 hcap_p
  have h_minus := nearChart_minus_asymp hn hm f hθ w hχm_cd hχm_supp hχm_0 hcap_m
  have h_away :
      (fun s : ℝ ↦ ∑ i : Fin k,
        c_norm * nearChartPrincipalValue hm f θ.1 w (u_away i) (hψ_cd i) (hψ_supp i) s) =O[atTop]
      rem := by
    have hsum_bigO :
        (∑ i ∈ (Finset.univ : Finset (Fin k)), fun s : ℝ ↦
          c_norm * nearChartPrincipalValue hm f θ.1 w (u_away i) (hψ_cd i) (hψ_supp i) s)
          =O[atTop] rem :=
      Asymptotics.IsBigO.sum fun i _ ↦
        (isBigO_rpow_of_nat_neg_ge_pa hr_le
          (nearChart_away_decay hm f θ.1 w (u_away i) (hψ_cd i) (hψ_supp i) hδ0 (haway i)
            (d + n + 1))).const_mul_left c_norm
    refine hsum_bigO.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Finset.sum_apply]
  refine (((h_far.add h_plus).add h_minus).add h_away).congr'
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [c_norm]
  rw [particularSolution_eq_far_add_near hn hm f, hsum s]
  simp only [mul_add, Finset.mul_sum]
  ring

end ParticularTimelikeAsymptotics

end Papers.arxiv_2210_17413
