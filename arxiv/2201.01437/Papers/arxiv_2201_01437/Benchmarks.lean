module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01437.FlowFormulation

import Mathlib.Algebra.BigOperators.Field

/-!
# Benchmark Path-Share Strategies and Four-Route Disruption Witnesses

This module formalizes the uniform, capacity-based, and survey-informed status-quo benchmark
path-share models together with four-route (`Fin 4`) feasibility and pairwise separation witnesses
from Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen, and Jinhua Zhao, *Robust Path
Recommendations During Public Transit Disruptions Under Demand Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **Benchmark path-share models** (`Papers.arxiv_2201_01437`): `uniformPathShares`,
  `validPathShares_uniformPathShares`, `not_validPathShares_uniformPathShares_of_isEmpty`,
  `capacityPathShares`, `validPathShares_capacityPathShares`,
  `capacityPathShares_eq_zero_of_zero_cap`, `capacityPathShares_mul_cap_comm`,
  `capacityPathShares_const_eq_uniformPathShares`, `statusQuoPathShares`,
  `statusQuoPathShares_wait`, `statusQuoPathShares_ne_wait`,
  `statusQuoPathShares_ne_wait_eq_div_sub`, `validPathShares_statusQuoPathShares`,
  `statusQuoPathShares_mul_delta_comm`.
- **Four-route (`Fin 4`) disruption witnesses** (`Papers.arxiv_2201_01437`): `ctaFourRouteCap`,
  `ctaFourRouteWaitProp`, `ctaFourRouteDelta`, `validPathShares_ctaFourRoute_uniform`,
  `validPathShares_ctaFourRoute_capacity`, `validPathShares_ctaFourRoute_statusQuo`,
  `uniformPathShares_ne_capacityPathShares_fin4`, `capacityPathShares_ne_statusQuoPathShares_fin4`,
  `uniformPathShares_ne_statusQuoPathShares_fin4`.

## Source correspondence

- `main.tex`, Section 5.4 (Benchmark models, lines 767–786):
  - Line 770 (uniform path shares $p_{hkr} = 1 / \lvert R_k \rvert$): `uniformPathShares`,
    `validPathShares_uniformPathShares`, `not_validPathShares_uniformPathShares_of_isEmpty`.
  - Lines 772–776 (capacity-based path shares proportional to available first-boarding capacity,
    assigning zero share to suspended routes): `capacityPathShares`,
    `validPathShares_capacityPathShares`, `capacityPathShares_eq_zero_of_zero_cap`,
    `capacityPathShares_mul_cap_comm`, `capacityPathShares_const_eq_uniformPathShares`.
  - Lines 778–786 (status-quo path shares fixing the waiting proportion on the disrupted route and
    distributing the complementary share proportionally to observed alternative-route demand
    increases): `statusQuoPathShares`, `statusQuoPathShares_wait`, `statusQuoPathShares_ne_wait`,
    `validPathShares_statusQuoPathShares`, `statusQuoPathShares_mul_delta_comm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. Benchmark path-share models -/

section BenchmarkModels

variable {H_idx K_idx : Type*}

/-- Uniform benchmark path shares `p_{hkr} = 1 / |R_k|`, assigning equal probability to every
available route of OD pair `k`. -/
noncomputable def uniformPathShares (R : K_idx → Type*) [∀ k, Fintype (R k)]
    (idx : PathIndex H_idx K_idx R) : ℝ :=
  1 / (Fintype.card (R idx.1.2) : ℝ)

theorem uniformPathShares_def (R : K_idx → Type*) [∀ k, Fintype (R k)] :
    uniformPathShares (H_idx := H_idx) R = fun idx ↦ 1 / (Fintype.card (R idx.1.2) : ℝ) := by rfl

@[simp, grind =]
theorem uniformPathShares_apply (R : K_idx → Type*) [∀ k, Fintype (R k)]
    (idx : PathIndex H_idx K_idx R) :
    uniformPathShares R idx = 1 / (Fintype.card (R idx.1.2) : ℝ) := by rfl

section BenchmarkAPI

variable {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- When every OD pair `k` has at least one available route, `uniformPathShares R` is a valid
path-share profile. -/
theorem validPathShares_uniformPathShares (hne : ∀ k, Nonempty (R k)) :
    ValidPathShares R (uniformPathShares (H_idx := H_idx) R) := by
  rw [validPathShares_iff_sum_eq_one_and_nonneg]
  refine ⟨fun h k ↦ ?_, fun idx ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
  have hpos : (0 : ℝ) < Fintype.card (R k) := by
    exact_mod_cast @Fintype.card_pos (R k) _ (hne k)
  change (∑ _ ∈ (Finset.univ : Finset (R k)), (1 / (Fintype.card (R k) : ℝ))) = 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hpos.ne'

/-- If `H_idx` is nonempty and some OD pair `k` has no feasible routes, `uniformPathShares R` is
not a valid path-share profile. -/
theorem not_validPathShares_uniformPathShares_of_isEmpty (hH : Nonempty H_idx) {k : K_idx}
    (hk : IsEmpty (R k)) : ¬ ValidPathShares R (uniformPathShares (H_idx := H_idx) R) := by
  rcases hH with ⟨h₀⟩
  intro hval
  have hsum := hval.sum_eq_one h₀ k
  simp [Finset.univ_eq_empty] at hsum

/-- Capacity-based benchmark path shares assigning passengers to routes in proportion to the
available first-boarding vehicle capacity `cap_{hkr}`. -/
noncomputable def capacityPathShares (cap : PathIndex H_idx K_idx R → ℝ)
    (idx : PathIndex H_idx K_idx R) : ℝ :=
  cap idx / ∑ r' : R idx.1.2, cap ⟨idx.1, r'⟩

theorem capacityPathShares_def (cap : PathIndex H_idx K_idx R → ℝ) :
    capacityPathShares cap = fun idx ↦ cap idx / ∑ r' : R idx.1.2, cap ⟨idx.1, r'⟩ := by rfl

@[simp, grind =]
theorem capacityPathShares_apply (cap : PathIndex H_idx K_idx R → ℝ)
    (idx : PathIndex H_idx K_idx R) :
    capacityPathShares cap idx = cap idx / ∑ r' : R idx.1.2, cap ⟨idx.1, r'⟩ := by rfl

/-- When route capacities are nonnegative and every `(h, k)` has positive total route capacity,
`capacityPathShares cap` is a valid path-share profile. -/
theorem validPathShares_capacityPathShares {cap : PathIndex H_idx K_idx R → ℝ}
    (hcap_nonneg : ∀ idx, 0 ≤ cap idx)
    (hcap_pos : ∀ (h : H_idx) (k : K_idx), 0 < ∑ r : R k, cap ⟨(h, k), r⟩) :
    ValidPathShares R (capacityPathShares cap) := by
  rw [validPathShares_iff_sum_eq_one_and_nonneg]
  refine ⟨fun h k ↦ ?_, fun ⟨⟨h, k⟩, r⟩ ↦ div_nonneg (hcap_nonneg ⟨(h, k), r⟩) (hcap_pos h k).le⟩
  change (∑ r ∈ (Finset.univ : Finset (R k)), cap ⟨(h, k), r⟩ / ∑ r' : R k, cap ⟨(h, k), r'⟩) = 1
  rw [← Finset.sum_div]
  exact div_self (hcap_pos h k).ne'

/-- Any suspended route with zero available capacity receives zero share under
`capacityPathShares`. -/
theorem capacityPathShares_eq_zero_of_zero_cap {cap : PathIndex H_idx K_idx R → ℝ}
    {idx : PathIndex H_idx K_idx R} (h0 : cap idx = 0) : capacityPathShares cap idx = 0 := by
  simp [capacityPathShares_apply, h0]

/-- Cross-multiplied proportionality of `capacityPathShares` with route capacities at `(h, k)`. -/
theorem capacityPathShares_mul_cap_comm (cap : PathIndex H_idx K_idx R → ℝ)
    (h : H_idx) (k : K_idx) (r₁ r₂ : R k) :
    capacityPathShares cap ⟨(h, k), r₁⟩ * cap ⟨(h, k), r₂⟩ =
      capacityPathShares cap ⟨(h, k), r₂⟩ * cap ⟨(h, k), r₁⟩ := by
  simp only [capacityPathShares_apply]
  ring

/-- When all routes for each `(h, k)` have the same strictly positive capacity `c (h, k)`,
`capacityPathShares` reduces to `uniformPathShares`. -/
theorem capacityPathShares_const_eq_uniformPathShares
    {c : H_idx × K_idx → ℝ} (hc : ∀ hk, 0 < c hk) :
    capacityPathShares (R := R) (fun idx ↦ c idx.1) = uniformPathShares R := by
  ext ⟨⟨h, k⟩, r⟩
  have hc_ne : c (h, k) ≠ 0 := (hc (h, k)).ne'
  simp only [capacityPathShares_apply, uniformPathShares_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [mul_comm (Fintype.card (R k) : ℝ) (c (h, k)), div_mul_eq_div_div, div_self hc_ne]

/-- Status-quo benchmark path shares: assigns the survey-estimated waiting proportion `w (h, k)` to
the disrupted waiting route `rWait k`, and distributes the complementary share `1 - w (h, k)`
across alternative routes `r ≠ rWait k` proportionally to observed demand increases `delta`. -/
noncomputable def statusQuoPathShares (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) : ℝ := by
  classical
  exact if idx.2 = rWait idx.1.2 then w idx.1
    else (1 - w idx.1) * delta idx / ∑ r' ∈ Finset.univ.erase (rWait idx.1.2), delta ⟨idx.1, r'⟩

theorem statusQuoPathShares_def (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R)
    [DecidableEq (R idx.1.2)] :
    statusQuoPathShares rWait w delta idx =
      if idx.2 = rWait idx.1.2 then w idx.1
      else (1 - w idx.1) * delta idx /
        ∑ r' ∈ Finset.univ.erase (rWait idx.1.2), delta ⟨idx.1, r'⟩ := by
  dsimp only [statusQuoPathShares]
  split_ifs with h
  · rfl
  · congr 3
    exact Subsingleton.elim _ _

/-- On the waiting route `rWait k`, `statusQuoPathShares` evaluates to `w (h, k)`. -/
@[simp, grind =]
theorem statusQuoPathShares_wait (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) (h : H_idx) (k : K_idx) :
    statusQuoPathShares rWait w delta ⟨(h, k), rWait k⟩ = w (h, k) := by
  classical
  simp [statusQuoPathShares]

/-- Pointwise evaluation of `statusQuoPathShares` whenever `idx.2 = rWait idx.1.2`. -/
theorem statusQuoPathShares_eq_wait (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) {idx : PathIndex H_idx K_idx R}
    (hwait : idx.2 = rWait idx.1.2) :
    statusQuoPathShares rWait w delta idx = w idx.1 := by
  rcases idx with ⟨⟨h, k⟩, r⟩
  dsimp at hwait
  subst hwait
  exact statusQuoPathShares_wait rWait w delta h k

/-- On any alternative route `r ≠ rWait k`, `statusQuoPathShares` divides `(1 - w (h, k)) * delta`
by the sum of `delta` over `Finset.univ.erase (rWait k)`. -/
theorem statusQuoPathShares_ne_wait (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) (h : H_idx) {k : K_idx} [DecidableEq (R k)]
    {r : R k} (hr : r ≠ rWait k) :
    statusQuoPathShares rWait w delta ⟨(h, k), r⟩ =
      (1 - w (h, k)) * delta ⟨(h, k), r⟩ /
        ∑ r' ∈ Finset.univ.erase (rWait k), delta ⟨(h, k), r'⟩ := by
  rw [statusQuoPathShares_def, ite_eq_right_iff.mpr fun heq ↦ (hr heq).elim]

/-- `DecidableEq`-free formula for `statusQuoPathShares` on an alternative route `r ≠ rWait k`. -/
theorem statusQuoPathShares_ne_wait_eq_div_sub (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) (h : H_idx) {k : K_idx} {r : R k} (hr : r ≠ rWait k) :
    statusQuoPathShares rWait w delta ⟨(h, k), r⟩ =
      (1 - w (h, k)) * delta ⟨(h, k), r⟩ /
        ((∑ r' : R k, delta ⟨(h, k), r'⟩) - delta ⟨(h, k), rWait k⟩) := by
  classical
  rw [statusQuoPathShares_ne_wait rWait w delta h hr]
  congr 1
  linarith [Finset.sum_erase_add (s := (Finset.univ : Finset (R k)))
    (f := fun r' ↦ delta ⟨(h, k), r'⟩) (Finset.mem_univ (rWait k))]

/-- When the waiting proportion `w (h, k)` lies in `[0, 1]`, alternative-route demand increases are
nonnegative, and every `(h, k)` has at least one alternative route with strictly positive demand
increase, `statusQuoPathShares rWait w delta` is a valid path-share profile. -/
theorem validPathShares_statusQuoPathShares (rWait : ∀ k, R k) {w : H_idx × K_idx → ℝ}
    {delta : PathIndex H_idx K_idx R → ℝ}
    (hw_nonneg : ∀ hk, 0 ≤ w hk) (hw_le_one : ∀ hk, w hk ≤ 1)
    (hdelta_nonneg : ∀ (h : H_idx) (k : K_idx) (r : R k), r ≠ rWait k → 0 ≤ delta ⟨(h, k), r⟩)
    (hdelta_pos : ∀ (h : H_idx) (k : K_idx),
      ∃ r : R k, r ≠ rWait k ∧ 0 < delta ⟨(h, k), r⟩) :
    ValidPathShares R (statusQuoPathShares rWait w delta) := by
  classical
  have hsum_pos : ∀ (h : H_idx) (k : K_idx),
      0 < ∑ r' ∈ Finset.univ.erase (rWait k), delta ⟨(h, k), r'⟩ := fun h k ↦ by
    rcases hdelta_pos h k with ⟨r₀, hr₀_ne, hr₀_pos⟩
    exact hr₀_pos.trans_le <| Finset.single_le_sum
      (fun r' hr' ↦ hdelta_nonneg h k r' (Finset.ne_of_mem_erase hr'))
      (Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ r₀⟩)
  rw [validPathShares_iff_sum_eq_one_and_nonneg]
  refine ⟨fun h k ↦ ?_, fun ⟨⟨h, k⟩, r⟩ ↦ ?_⟩
  · rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (rWait k)), statusQuoPathShares_wait]
    have herase :
        ∑ r ∈ Finset.univ.erase (rWait k), statusQuoPathShares rWait w delta ⟨(h, k), r⟩ =
          1 - w (h, k) := by
      rw [Finset.sum_congr rfl fun r hr ↦
          statusQuoPathShares_ne_wait rWait w delta h (Finset.ne_of_mem_erase hr),
        ← Finset.sum_div, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ (1 - w (h, k)) (hsum_pos h k).ne'
    linarith
  · by_cases hr : r = rWait k
    · subst hr
      simpa using hw_nonneg (h, k)
    · rw [statusQuoPathShares_ne_wait rWait w delta h hr]
      exact div_nonneg (mul_nonneg (by linarith [hw_le_one (h, k)]) (hdelta_nonneg h k r hr))
        (hsum_pos h k).le

/-- Alternative-route proportionality: for any two non-waiting routes `r₁ ≠ rWait k` and
`r₂ ≠ rWait k`, their `statusQuoPathShares` values are proportional to their observed demand
increases `delta`. -/
theorem statusQuoPathShares_mul_delta_comm (rWait : ∀ k, R k) (w : H_idx × K_idx → ℝ)
    (delta : PathIndex H_idx K_idx R → ℝ) (h : H_idx) {k : K_idx}
    {r₁ r₂ : R k} (hr₁ : r₁ ≠ rWait k) (hr₂ : r₂ ≠ rWait k) :
    statusQuoPathShares rWait w delta ⟨(h, k), r₁⟩ * delta ⟨(h, k), r₂⟩ =
      statusQuoPathShares rWait w delta ⟨(h, k), r₂⟩ * delta ⟨(h, k), r₁⟩ := by
  rw [statusQuoPathShares_ne_wait_eq_div_sub rWait w delta h hr₁,
    statusQuoPathShares_ne_wait_eq_div_sub rWait w delta h hr₂]
  ring

end BenchmarkAPI

end BenchmarkModels

/-! ### 2. Concrete four-route (`Fin 4`) disruption sanity witnesses -/

section FourRouteWitness

/-- Concrete four-route capacity profile over `H_idx = Fin 2`, `K_idx = Unit`, and `R _ = Fin 4`
modeling a suspended rail route (`0 : Fin 4` with capacity `0` during period `0` and `100` after
partial recovery in period `1`) alongside three unequal-capacity bus and rail transfer alternatives
(`1, 2, 3 : Fin 4` with capacities `100`, `150`, and `250`). -/
noncomputable def ctaFourRouteCap (idx : PathIndex (Fin 2) Unit (fun _ ↦ Fin 4)) : ℝ :=
  match idx.1.1, idx.2 with
  | 0, 0 => 0 | 0, 1 => 100 | 0, 2 => 150 | 0, 3 => 250
  | 1, 0 => 100 | 1, 1 => 100 | 1, 2 => 150 | 1, 3 => 250

/-- Concrete waiting-passenger proportions (`20%` during period `0`, `40%` during period `1`) for
the four-route benchmark witness. -/
noncomputable def ctaFourRouteWaitProp (hk : Fin 2 × Unit) : ℝ :=
  match hk.1 with | 0 => 1 / 5 | 1 => 2 / 5

/-- Concrete alternative-route tap-in increases for the four-route status-quo witness, reflecting
heavy crowding on the parallel bus route (`1 : Fin 4`). -/
noncomputable def ctaFourRouteDelta (idx : PathIndex (Fin 2) Unit (fun _ ↦ Fin 4)) : ℝ :=
  match idx.2 with | 0 => 0 | 1 => 300 | 2 => 60 | 3 => 40

/-- Uniform path shares are valid on the four-route (`Fin 4`) disruption network. -/
theorem validPathShares_ctaFourRoute_uniform :
    ValidPathShares (H_idx := Fin 2) (fun _ : Unit ↦ Fin 4)
      (uniformPathShares (fun _ : Unit ↦ Fin 4)) :=
  validPathShares_uniformPathShares fun _ ↦ inferInstance

/-- Capacity-based path shares are valid on the concrete four-route capacity profile
`ctaFourRouteCap`. -/
theorem validPathShares_ctaFourRoute_capacity :
    ValidPathShares (fun _ : Unit ↦ Fin 4) (capacityPathShares ctaFourRouteCap) := by
  refine validPathShares_capacityPathShares (fun ⟨⟨h, _⟩, r⟩ ↦ ?_) (fun h _ ↦ ?_)
  · fin_cases h <;> fin_cases r <;> norm_num [ctaFourRouteCap]
  · fin_cases h <;> norm_num [Fin.sum_univ_four, ctaFourRouteCap]

/-- Status-quo path shares are valid on the concrete four-route disruption witness. -/
theorem validPathShares_ctaFourRoute_statusQuo :
    ValidPathShares (fun _ : Unit ↦ Fin 4)
      (statusQuoPathShares (fun _ : Unit ↦ (0 : Fin 4)) ctaFourRouteWaitProp ctaFourRouteDelta) :=
  validPathShares_statusQuoPathShares (fun _ ↦ (0 : Fin 4))
    (fun ⟨h, _⟩ ↦ by fin_cases h <;> norm_num [ctaFourRouteWaitProp])
    (fun ⟨h, _⟩ ↦ by fin_cases h <;> norm_num [ctaFourRouteWaitProp])
    (fun _ _ r _ ↦ by fin_cases r <;> norm_num [ctaFourRouteDelta])
    (fun _ _ ↦ ⟨1, by decide, by norm_num [ctaFourRouteDelta]⟩)

/-- Concrete four-route (`Fin 4`) separation witness: when route capacities are unequal,
`uniformPathShares` (`1/4` per route) and `capacityPathShares ctaFourRouteCap` (`0` on the
suspended route `0` at period `0`) are distinct valid path-share profiles. -/
theorem uniformPathShares_ne_capacityPathShares_fin4 :
    uniformPathShares (H_idx := Fin 2) (fun _ : Unit ↦ Fin 4) ≠
      capacityPathShares ctaFourRouteCap := by
  intro heq
  have hval := congr_fun heq ⟨(0, ()), 0⟩
  rw [capacityPathShares_eq_zero_of_zero_cap rfl] at hval
  norm_num [uniformPathShares_apply] at hval

/-- On the four-route witness, capacity-based path shares and status-quo path shares are also
distinct. -/
theorem capacityPathShares_ne_statusQuoPathShares_fin4 :
    capacityPathShares ctaFourRouteCap ≠
      statusQuoPathShares (fun _ : Unit ↦ (0 : Fin 4)) ctaFourRouteWaitProp ctaFourRouteDelta := by
  intro heq
  have hval := congr_fun heq ⟨(0, ()), 0⟩
  rw [capacityPathShares_eq_zero_of_zero_cap rfl, statusQuoPathShares_wait] at hval
  norm_num [ctaFourRouteWaitProp] at hval

/-- On the four-route witness, uniform path shares and status-quo path shares are distinct. -/
theorem uniformPathShares_ne_statusQuoPathShares_fin4 :
    uniformPathShares (H_idx := Fin 2) (fun _ : Unit ↦ Fin 4) ≠
      statusQuoPathShares (fun _ : Unit ↦ (0 : Fin 4)) ctaFourRouteWaitProp ctaFourRouteDelta := by
  intro heq
  have hval := congr_fun heq ⟨(0, ()), 0⟩
  rw [uniformPathShares_apply, statusQuoPathShares_wait] at hval
  norm_num [ctaFourRouteWaitProp] at hval

end FourRouteWitness

end Papers.arxiv_2201_01437
