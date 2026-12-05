module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi
   Yang, Naofal Al-Dhahir, "Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge
   Computing Systems", arXiv:2206.04205 (v1), https://arxiv.org/abs/2206.04205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2206_04205.SystemModel

/-!
# Offloading Data Size and Edge Computing Resource Subproblem (`P2`)

This module formalizes Section III-A and Appendix A of *Min-Max Latency Optimization for
IRS-aided Cell-Free Mobile Edge Computing Systems* (`arXiv:2206.04205v1`), establishing:
1. The closed-form continuous optimal offloading volume `ℓ̂_k*` (`Eq11`) equalizing local and
   edge computation latencies, together with its interval containment `ℓ̂_k* ∈ [0, L_k]` and
   resulting optimal latency (`OptD1`).
2. The piecewise V-shaped structure of continuous overall latency `D̂_k(ℓ̂_k)` (`eq57`), its
   strict antitonicity to the left of `ℓ̂_k*`, strict monotonicity to the right of `ℓ̂_k*`, and
   global minimality at `ℓ̂_k*`.
3. **Proposition 1 (`proposition1_integer_offloading_optimal`, `Eq10`)**: for any fixed edge
   computing resource allocation, the optimal integer offloading volume in `{0, 1, ..., L_k}`
   is attained at either `⌊ℓ̂_k*⌋` or `⌈ℓ̂_k*⌉`.
4. Subproblems `P2` (`IsFeasibleP2`), `P2.1` (`IsFeasibleP2_1`), and the repaired affine
   feasibility subproblem `P2.2` (`IsFeasibleP2_2`), including convexity of `P2.2` for fixed
   target latency `t`, monotonicity in `t`, exact feasibility equivalence with `P2.1`, and the
   bisection optimality bounds (`bisection_feasible_ge_opt`, `bisection_infeasible_le_opt`).

## Main declarations
- `optimalContinuousOffloading`: closed-form continuous optimal offloading `ℓ̂_k*` (`Eq11`).
- `optimalContinuousOffloading_mem_Icc`: `0 ≤ ℓ̂_k* ∧ ℓ̂_k* ≤ L_k`.
- `localLatency_eq_edgeLatency_at_opt`: `D_k^l(ℓ̂_k*) = D_k^e(ℓ̂_k*)`.
- `optContinuousLatency`, `overallLatency_at_opt_eq`: closed-form minimum continuous latency.
- `overallLatency_eq_localLatency_of_le`, `overallLatency_eq_edgeLatency_of_ge`,
  `overallLatency_strictAnti_left`, `overallLatency_strictMono_right`,
  `optimalContinuousOffloading_isMinOn`: piecewise analysis (`eq57`) and global minimality.
- `proposition1_integer_offloading_optimal`: integer optimality over `{⌊ℓ̂_k*⌋, ⌈ℓ̂_k*⌉}` (`Eq10`).
- `IsFeasibleP2`, `IsFeasibleP2_1`, `IsFeasibleP2_2`, `p21_constraint_iff_affine`,
  `isConvex_feasibleP2_2`, `isFeasibleP2_2_mono`, `isFeasibleP2_1_iff_p2_2`,
  `bisection_feasible_ge_opt`, `bisection_infeasible_le_opt`: subproblem reformulations and
  bisection bounds.

## Source correspondence
- `main.tex` Section III-A (`OptC`, `Eq10`, `Eq11`, `OptD`, `OptL`, lines 239–310): subproblem
  `P2`, Proposition 1, continuous substitution `P2.1`, and affine feasibility `P2.2`.
- `main.tex` Appendix A (`eq57`, lines 693–698): proof of Proposition 1.
-/

public section

namespace Papers.arxiv_2206_04205

section ContinuousOffloading

/-- Closed-form continuous optimal offloading volume
`ℓ̂_k* = L_k c_k R_k f_k^e / (f_k^e f_k^l + c_k R_k (f_k^e + f_k^l))` (`Eq11`). -/
noncomputable def optimalContinuousOffloading (L_k : ℕ) (c_k R_k f_l f_e : ℝ) : ℝ :=
  ((L_k : ℝ) * c_k * R_k * f_e) / (f_e * f_l + c_k * R_k * (f_e + f_l))

theorem optimalContinuousOffloading_def (L_k : ℕ) (c_k R_k f_l f_e : ℝ) :
    optimalContinuousOffloading L_k c_k R_k f_l f_e =
      ((L_k : ℝ) * c_k * R_k * f_e) / (f_e * f_l + c_k * R_k * (f_e + f_l)) := by
  unfold optimalContinuousOffloading
  rfl

private lemma offloading_denom_pos {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e) :
    0 < f_e * f_l + c_k * R_k * (f_e + f_l) := by
  have h1 : 0 ≤ f_e * f_l := mul_nonneg hfe hfl.le
  have h2 : 0 < c_k * R_k * (f_e + f_l) :=
    mul_pos (mul_pos hc hR) (by linarith)
  linarith

private lemma offloading_denom_ne_zero {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e) :
    f_e * f_l + c_k * R_k * (f_e + f_l) ≠ 0 :=
  (offloading_denom_pos hc hR hfl hfe).ne'

/-- The continuous optimal offloading volume lies in `[0, L_k]` (`main.tex` line 694). -/
theorem optimalContinuousOffloading_mem_Icc {L_k : ℕ} {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e) :
    0 ≤ optimalContinuousOffloading L_k c_k R_k f_l f_e ∧
      optimalContinuousOffloading L_k c_k R_k f_l f_e ≤ L_k := by
  rw [optimalContinuousOffloading_def]
  have hD : 0 < f_e * f_l + c_k * R_k * (f_e + f_l) := offloading_denom_pos hc hR hfl hfe
  refine ⟨?_, ?_⟩
  · refine div_nonneg ?_ hD.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg L_k) hc.le) hR.le) hfe
  · rw [div_le_iff₀ hD]
    have hL : (0 : ℝ) ≤ L_k := Nat.cast_nonneg L_k
    have hrem : 0 ≤ (L_k : ℝ) * (f_e * f_l + c_k * R_k * f_l) :=
      mul_nonneg hL
        (add_nonneg (mul_nonneg hfe hfl.le) (mul_nonneg (mul_nonneg hc.le hR.le) hfl.le))
    have h_eq : (L_k : ℝ) * (f_e * f_l + c_k * R_k * (f_e + f_l)) =
        (L_k : ℝ) * c_k * R_k * f_e + (L_k : ℝ) * (f_e * f_l + c_k * R_k * f_l) := by ring
    linarith

/-- At `ℓ̂_k*`, local computation latency equals edge offloading plus processing latency
(`main.tex` line 256). -/
theorem localLatency_eq_edgeLatency_at_opt {L_k : ℕ} {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 < f_e) :
    localLatency L_k c_k f_l (optimalContinuousOffloading L_k c_k R_k f_l f_e) =
      edgeLatency R_k c_k f_e (optimalContinuousOffloading L_k c_k R_k f_l f_e) := by
  rw [localLatency_def, edgeLatency_def, optimalContinuousOffloading_def]
  have hD : f_e * f_l + c_k * R_k * (f_e + f_l) ≠ 0 :=
    offloading_denom_ne_zero hc hR hfl hfe.le
  have hR' : R_k ≠ 0 := hR.ne'
  have hfl' : f_l ≠ 0 := hfl.ne'
  have hfe' : f_e ≠ 0 := hfe.ne'
  field_simp [hD, hR', hfl', hfe']
  ring

/-- Closed-form continuous optimal latency `OptD1` (`main.tex` line 267). -/
noncomputable def optContinuousLatency (R_k : ℝ) (L_k : ℕ) (c_k f_l f_e : ℝ) : ℝ :=
  ((L_k : ℝ) * c_k ^ 2 * R_k + (L_k : ℝ) * c_k * f_e) /
    (f_e * f_l + c_k * R_k * (f_e + f_l))

theorem optContinuousLatency_def (R_k : ℝ) (L_k : ℕ) (c_k f_l f_e : ℝ) :
    optContinuousLatency R_k L_k c_k f_l f_e =
      ((L_k : ℝ) * c_k ^ 2 * R_k + (L_k : ℝ) * c_k * f_e) /
        (f_e * f_l + c_k * R_k * (f_e + f_l)) := by
  unfold optContinuousLatency
  rfl

/-- Evaluating overall latency at `ℓ̂_k*` yields `optContinuousLatency` (`OptD1`). -/
theorem overallLatency_at_opt_eq {L_k : ℕ} {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e) :
    overallLatency R_k L_k c_k f_l f_e (optimalContinuousOffloading L_k c_k R_k f_l f_e) =
      optContinuousLatency R_k L_k c_k f_l f_e := by
  rcases hfe.eq_or_lt with rfl | hfe_pos
  · rw [overallLatency_def, optimalContinuousOffloading_def, optContinuousLatency_def,
      localLatency_def, edgeLatency_def]
    have hD : (0 : ℝ) * f_l + c_k * R_k * (0 + f_l) ≠ 0 :=
      offloading_denom_ne_zero hc hR hfl le_rfl
    have hfl' : f_l ≠ 0 := hfl.ne'
    simp only [mul_zero, zero_div, sub_zero, div_zero, add_zero]
    have h_loc_nonneg : 0 ≤ (L_k : ℝ) * c_k / f_l :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg L_k) hc.le) hfl.le
    rw [max_eq_left h_loc_nonneg]
    field_simp [hD, hfl']
    ring
  · rw [overallLatency_def, localLatency_eq_edgeLatency_at_opt hc hR hfl hfe_pos, max_self,
      edgeLatency_def, optimalContinuousOffloading_def, optContinuousLatency_def]
    have hD : f_e * f_l + c_k * R_k * (f_e + f_l) ≠ 0 :=
      offloading_denom_ne_zero hc hR hfl hfe_pos.le
    have hR' : R_k ≠ 0 := hR.ne'
    have hfe' : f_e ≠ 0 := hfe_pos.ne'
    field_simp [hD, hR', hfe']
    ring

/-- Piecewise representation on `ℓ ≤ ℓ̂_k*`: overall latency equals local latency (`eq57`). -/
theorem overallLatency_eq_localLatency_of_le {L_k : ℕ} {c_k R_k f_l f_e ℓ : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e)
    (hℓ : ℓ ≤ optimalContinuousOffloading L_k c_k R_k f_l f_e) :
    overallLatency R_k L_k c_k f_l f_e ℓ = localLatency L_k c_k f_l ℓ := by
  rw [overallLatency_def, max_eq_left_iff]
  rcases hfe.eq_or_lt with rfl | hfe_pos
  · rw [optimalContinuousOffloading_def] at hℓ
    simp only [mul_zero, zero_div] at hℓ
    rw [edgeLatency_def, localLatency_def]
    have h1 : ℓ / R_k + ℓ * c_k / 0 ≤ 0 := by
      simp only [div_zero, add_zero]
      exact div_nonpos_of_nonpos_of_nonneg hℓ hR.le
    have h2 : 0 ≤ ((L_k : ℝ) - ℓ) * c_k / f_l :=
      div_nonneg (mul_nonneg (by linarith [show (0 : ℝ) ≤ L_k from Nat.cast_nonneg L_k]) hc.le)
        hfl.le
    exact h1.trans h2
  · calc
      edgeLatency R_k c_k f_e ℓ
        ≤ edgeLatency R_k c_k f_e (optimalContinuousOffloading L_k c_k R_k f_l f_e) :=
          edgeLatency_mono hR.le hc.le hfe_pos.le hℓ
      _ = localLatency L_k c_k f_l (optimalContinuousOffloading L_k c_k R_k f_l f_e) :=
          (localLatency_eq_edgeLatency_at_opt hc hR hfl hfe_pos).symm
      _ ≤ localLatency L_k c_k f_l ℓ :=
          localLatency_anti hc.le hfl hℓ

/-- Piecewise representation on `ℓ̂_k* ≤ ℓ`: overall latency equals edge latency (`eq57`). -/
theorem overallLatency_eq_edgeLatency_of_ge {L_k : ℕ} {c_k R_k f_l f_e ℓ : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 < f_e)
    (hℓ : optimalContinuousOffloading L_k c_k R_k f_l f_e ≤ ℓ) :
    overallLatency R_k L_k c_k f_l f_e ℓ = edgeLatency R_k c_k f_e ℓ := by
  rw [overallLatency_def, max_eq_right_iff]
  calc
    localLatency L_k c_k f_l ℓ
      ≤ localLatency L_k c_k f_l (optimalContinuousOffloading L_k c_k R_k f_l f_e) :=
        localLatency_anti hc.le hfl hℓ
    _ = edgeLatency R_k c_k f_e (optimalContinuousOffloading L_k c_k R_k f_l f_e) :=
        localLatency_eq_edgeLatency_at_opt hc hR hfl hfe
    _ ≤ edgeLatency R_k c_k f_e ℓ :=
        edgeLatency_mono hR.le hc.le hfe.le hℓ

/-- Overall latency is strictly decreasing on `(-∞, ℓ̂_k*]` (`main.tex` line 698). -/
theorem overallLatency_strictAnti_left {L_k : ℕ} {c_k R_k f_l f_e ℓ₁ ℓ₂ : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e)
    (h12 : ℓ₁ < ℓ₂) (h2 : ℓ₂ ≤ optimalContinuousOffloading L_k c_k R_k f_l f_e) :
    overallLatency R_k L_k c_k f_l f_e ℓ₂ < overallLatency R_k L_k c_k f_l f_e ℓ₁ := by
  rw [overallLatency_eq_localLatency_of_le hc hR hfl hfe (h12.le.trans h2),
    overallLatency_eq_localLatency_of_le hc hR hfl hfe h2,
    localLatency_def, localLatency_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hc) hfl

/-- Overall latency is strictly increasing on `[ℓ̂_k*, +∞)` (`main.tex` line 698). -/
theorem overallLatency_strictMono_right {L_k : ℕ} {c_k R_k f_l f_e ℓ₁ ℓ₂ : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 < f_e)
    (h1 : optimalContinuousOffloading L_k c_k R_k f_l f_e ≤ ℓ₁) (h12 : ℓ₁ < ℓ₂) :
    overallLatency R_k L_k c_k f_l f_e ℓ₁ < overallLatency R_k L_k c_k f_l f_e ℓ₂ := by
  rw [overallLatency_eq_edgeLatency_of_ge hc hR hfl hfe h1,
    overallLatency_eq_edgeLatency_of_ge hc hR hfl hfe (h1.trans h12.le),
    edgeLatency_def, edgeLatency_def]
  exact add_lt_add (div_lt_div_of_pos_right h12 hR)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h12 hc) hfe)

/-- Continuous optimal offloading `ℓ̂_k*` is a global minimizer of `overallLatency` on `ℝ`. -/
theorem optimalContinuousOffloading_isMinOn {L_k : ℕ} {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 < f_e) :
    IsMinOn (overallLatency R_k L_k c_k f_l f_e) Set.univ
      (optimalContinuousOffloading L_k c_k R_k f_l f_e) := by
  intro ℓ _
  set ℓ_star := optimalContinuousOffloading L_k c_k R_k f_l f_e
  change overallLatency R_k L_k c_k f_l f_e ℓ_star ≤ overallLatency R_k L_k c_k f_l f_e ℓ
  rcases le_total ℓ ℓ_star with h | h
  · rw [overallLatency_eq_localLatency_of_le hc hR hfl hfe.le le_rfl,
      overallLatency_eq_localLatency_of_le hc hR hfl hfe.le h]
    exact localLatency_anti hc.le hfl h
  · rw [overallLatency_eq_edgeLatency_of_ge hc hR hfl hfe le_rfl,
      overallLatency_eq_edgeLatency_of_ge hc hR hfl hfe h]
    exact edgeLatency_mono hR.le hc.le hfe.le h

end ContinuousOffloading

section Proposition1

/-- **Proposition 1 (`Eq10` & `Eq11`, `main.tex` lines 252–260 & Appendix A)**:
For any fixed positive edge computing resource `f_e > 0`, both `⌊ℓ̂_k*⌋` and `⌈ℓ̂_k*⌉` belong to
`{0, 1, ..., L_k}`, and the minimum overall latency over `{⌊ℓ̂_k*⌋, ⌈ℓ̂_k*⌉}` is less than or
equal to the overall latency at every integer offloading volume `ℓ ≤ L_k`. -/
theorem proposition1_integer_offloading_optimal {L_k : ℕ} {c_k R_k f_l f_e : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 < f_e) :
    let ℓ_star := optimalContinuousOffloading L_k c_k R_k f_l f_e
    let ℓ_floor := Nat.floor ℓ_star
    let ℓ_ceil := Nat.ceil ℓ_star
    ℓ_floor ≤ L_k ∧ ℓ_ceil ≤ L_k ∧
      ∀ ℓ : ℕ, ℓ ≤ L_k →
        min (overallLatency R_k L_k c_k f_l f_e ℓ_floor)
            (overallLatency R_k L_k c_k f_l f_e ℓ_ceil) ≤
          overallLatency R_k L_k c_k f_l f_e ℓ := by
  intro ℓ_star ℓ_floor ℓ_ceil
  obtain ⟨h_nonneg, h_le_L⟩ := optimalContinuousOffloading_mem_Icc hc hR hfl hfe.le
  have h_floor_le : ℓ_floor ≤ L_k := Nat.floor_le_of_le h_le_L
  have h_ceil_le : ℓ_ceil ≤ L_k := Nat.ceil_le.mpr h_le_L
  refine ⟨h_floor_le, h_ceil_le, fun ℓ _ => ?_⟩
  rcases le_total (ℓ : ℝ) ℓ_star with h_left | h_right
  · refine min_le_of_left_le ?_
    have h_ℓ_le_floor : ℓ ≤ ℓ_floor := Nat.le_floor h_left
    have h_cast_le : (ℓ : ℝ) ≤ (ℓ_floor : ℝ) := Nat.cast_le.mpr h_ℓ_le_floor
    have h_floor_le_star : (ℓ_floor : ℝ) ≤ ℓ_star := Nat.floor_le h_nonneg
    rw [overallLatency_eq_localLatency_of_le hc hR hfl hfe.le h_floor_le_star,
      overallLatency_eq_localLatency_of_le hc hR hfl hfe.le h_left]
    exact localLatency_anti hc.le hfl h_cast_le
  · refine min_le_of_right_le ?_
    have h_ceil_le_ℓ : ℓ_ceil ≤ ℓ := Nat.ceil_le.mpr h_right
    have h_cast_le : (ℓ_ceil : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr h_ceil_le_ℓ
    have h_star_le_ceil : ℓ_star ≤ (ℓ_ceil : ℝ) := Nat.le_ceil ℓ_star
    rw [overallLatency_eq_edgeLatency_of_ge hc hR hfl hfe h_star_le_ceil,
      overallLatency_eq_edgeLatency_of_ge hc hR hfl hfe h_right]
    exact edgeLatency_mono hR.le hc.le hfe.le h_cast_le

end Proposition1

section SubproblemP2

/-- Feasibility predicate of subproblem `P2` (`OptC1`–`OptC4`, `main.tex` lines 242–249)
for fixed achievable rates `R : Fin K → ℝ`, guarding `0 < R k` and `0 < f_e k` whenever
`0 < ℓ k`. -/
def IsFeasibleP2 {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ) (t : ℝ) : Prop :=
  (∀ k, overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ k) ≤ t) ∧
    (∀ k, ℓ k ≤ L k) ∧
    (∑ k : Fin K, f_e k ≤ f_total_e) ∧
    (∀ k, 0 ≤ f_e k) ∧
    (∀ k, 0 < ℓ k → 0 < R k ∧ 0 < f_e k)

theorem isFeasibleP2_def {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ) (t : ℝ) :
    IsFeasibleP2 R L c f_l f_total_e ℓ f_e t ↔
      (∀ k, overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ k) ≤ t) ∧
        (∀ k, ℓ k ≤ L k) ∧
        (∑ k : Fin K, f_e k ≤ f_total_e) ∧
        (∀ k, 0 ≤ f_e k) ∧
        (∀ k, 0 < ℓ k → 0 < R k ∧ 0 < f_e k) := by
  unfold IsFeasibleP2
  rfl

/-- Feasibility predicate of continuous-offloading subproblem `P2.1` (`OptD1`–`OptD3`,
`main.tex` lines 265–271). -/
def IsFeasibleP2_1 {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (f_e : Fin K → ℝ) (t : ℝ) : Prop :=
  (∀ k, optContinuousLatency (R k) (L k) (c k) (f_l k) (f_e k) ≤ t) ∧
    (∑ k : Fin K, f_e k ≤ f_total_e) ∧
    (∀ k, 0 ≤ f_e k)

theorem isFeasibleP2_1_def {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (f_e : Fin K → ℝ) (t : ℝ) :
    IsFeasibleP2_1 R L c f_l f_total_e f_e t ↔
      (∀ k, optContinuousLatency (R k) (L k) (c k) (f_l k) (f_e k) ≤ t) ∧
        (∑ k : Fin K, f_e k ≤ f_total_e) ∧
        (∀ k, 0 ≤ f_e k) := by
  unfold IsFeasibleP2_1
  rfl

/-- Repaired linear feasibility predicate of subproblem `P2.2` (`OptL1`–`OptL3`,
`main.tex` lines 274–281, preserving `f_k^l` in the first denominator term `f_e k * f_l k`). -/
def IsFeasibleP2_2 {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (f_e : Fin K → ℝ) (t : ℝ) : Prop :=
  (∀ k, ((L k : ℝ) * (c k) ^ 2 * R k + (L k : ℝ) * c k * f_e k) -
    t * (f_e k * f_l k + c k * R k * (f_e k + f_l k)) ≤ 0) ∧
    (∑ k : Fin K, f_e k ≤ f_total_e) ∧
    (∀ k, 0 ≤ f_e k)

theorem isFeasibleP2_2_def {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (f_e : Fin K → ℝ) (t : ℝ) :
    IsFeasibleP2_2 R L c f_l f_total_e f_e t ↔
      (∀ k, ((L k : ℝ) * (c k) ^ 2 * R k + (L k : ℝ) * c k * f_e k) -
        t * (f_e k * f_l k + c k * R k * (f_e k + f_l k)) ≤ 0) ∧
        (∑ k : Fin K, f_e k ≤ f_total_e) ∧
        (∀ k, 0 ≤ f_e k) := by
  unfold IsFeasibleP2_2
  rfl

/-- Lower bound for the optimal value set of `P2.1` when `K ≥ 1`. -/
theorem p21_feasible_bddBelow {K : ℕ} [Nonempty (Fin K)]
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k) :
    BddBelow {t : ℝ | ∃ f_e, IsFeasibleP2_1 R L c f_l f_total_e f_e t} := by
  refine ⟨0, ?_⟩
  rintro t ⟨f_e, h_opt, _, h_nonneg⟩
  obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›
  have hD : 0 < f_e k₀ * f_l k₀ + c k₀ * R k₀ * (f_e k₀ + f_l k₀) :=
    offloading_denom_pos (hc k₀) (hR k₀) (hfl k₀) (h_nonneg k₀)
  have hN : 0 ≤ (L k₀ : ℝ) * (c k₀) ^ 2 * R k₀ + (L k₀ : ℝ) * c k₀ * f_e k₀ := by
    have hL : (0 : ℝ) ≤ L k₀ := Nat.cast_nonneg (L k₀)
    exact add_nonneg (mul_nonneg (mul_nonneg hL (sq_nonneg _)) (hR k₀).le)
      (mul_nonneg (mul_nonneg hL (hc k₀).le) (h_nonneg k₀))
  have h0 : 0 ≤ optContinuousLatency (R k₀) (L k₀) (c k₀) (f_l k₀) (f_e k₀) := by
    rw [optContinuousLatency_def]
    exact div_nonneg hN hD.le
  exact h0.trans (h_opt k₀)

/-- Bridge from `P1` to `P2`: fixing `(w, θ)` inside `IsFeasibleP1` yields `IsFeasibleP2` for the
induced achievable rates `R k = achievableRate ... w k`. -/
theorem isFeasibleP1_imp_p2 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ)
    (h_p1 : IsFeasibleP1 B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t) :
    IsFeasibleP2 (fun k => achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      L c f_l f_total_e ℓ f_e t := by
  rw [isFeasibleP1_def, isFeasibleP0_def] at h_p1
  rw [isFeasibleP2_def]
  exact ⟨h_p1.2, h_p1.1.2.1, h_p1.1.2.2.1, h_p1.1.2.2.2.1, h_p1.1.2.2.2.2.2⟩

/-- Continuous relaxation bridge from `P2` to `P2.1` (`main.tex` lines 263–271): every
`P2`-feasible allocation `(ℓ, f_e, t)` makes `(f_e, t)` feasible for `P2.1`, because
`optContinuousLatency ≤ overallLatency` for all `0 ≤ ℓ k` (covering both `f_e k > 0` and
`f_e k = 0` where `ℓ k = 0`). -/
theorem isFeasibleP2_imp_p2_1 {K : ℕ}
    {R : Fin K → ℝ} {L : Fin K → ℕ} {c f_l : Fin K → ℝ} {f_total_e : ℝ}
    {ℓ : Fin K → ℕ} {f_e : Fin K → ℝ} {t : ℝ}
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k)
    (h_p2 : IsFeasibleP2 R L c f_l f_total_e ℓ f_e t) :
    IsFeasibleP2_1 R L c f_l f_total_e f_e t := by
  rw [isFeasibleP2_def] at h_p2
  rcases h_p2 with ⟨h_lat, h_le_L, h_sum, h_fe_nonneg, h_pos_guard⟩
  refine ⟨fun k => ?_, h_sum, h_fe_nonneg⟩
  rcases (h_fe_nonneg k).eq_or_lt with hfe_zero | hfe_pos
  · have hℓ_zero : ℓ k = 0 := by
      by_contra hℓ_ne
      have hℓ_pos : 0 < ℓ k := Nat.pos_of_ne_zero hℓ_ne
      linarith [(h_pos_guard k hℓ_pos).2]
    have h_eq :
        overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ k) =
          optContinuousLatency (R k) (L k) (c k) (f_l k) (f_e k) := by
      have hopt0 : optimalContinuousOffloading (L k) (c k) (R k) (f_l k) (f_e k) = 0 := by
        rw [optimalContinuousOffloading_def, ← hfe_zero, mul_zero, zero_div]
      rw [hℓ_zero, Nat.cast_zero, ← hopt0]
      exact overallLatency_at_opt_eq (hc k) (hR k) (hfl k) (h_fe_nonneg k)
    rw [← h_eq]
    exact h_lat k
  · have h_min := optimalContinuousOffloading_isMinOn (L_k := L k) (hc k) (hR k) (hfl k) hfe_pos
      (Set.mem_univ (ℓ k : ℝ))
    rw [overallLatency_at_opt_eq (hc k) (hR k) (hfl k) hfe_pos.le] at h_min
    exact h_min.trans (h_lat k)

/-- Proposition 1 integer construction from a `P2.1`-feasible resource allocation `f_e`
(`main.tex` lines 252–261): choosing `ℓ k` from `{⌊ℓ̂_k*⌋, ⌈ℓ̂_k*⌉}` minimizes latency for each
WD under `0 < f_e k`, and satisfies the integer feasibility bounds `ℓ k ≤ L k` and
`IsFeasibleP2` at the resulting maximum latency. -/
theorem p2_1_constructs_optimal_integer_offloading {K : ℕ} [Nonempty (Fin K)]
    {R : Fin K → ℝ} {L : Fin K → ℕ} {c f_l : Fin K → ℝ} {f_total_e : ℝ}
    {f_e : Fin K → ℝ} {t : ℝ}
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k)
    (hfe_pos : ∀ k, 0 < f_e k)
    (h_p2_1 : IsFeasibleP2_1 R L c f_l f_total_e f_e t) :
    ∃ ℓ : Fin K → ℕ,
      IsFeasibleP2 R L c f_l f_total_e ℓ f_e
        (Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
          overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ k)) ∧
      (∀ k, ℓ k = Nat.floor (optimalContinuousOffloading (L k) (c k) (R k) (f_l k) (f_e k)) ∨
        ℓ k = Nat.ceil (optimalContinuousOffloading (L k) (c k) (R k) (f_l k) (f_e k))) ∧
      (∀ k (ℓ' : ℕ), ℓ' ≤ L k →
        overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ k) ≤
          overallLatency (R k) (L k) (c k) (f_l k) (f_e k) ℓ') := by
  classical
  rcases (isFeasibleP2_1_def ..).mp h_p2_1 with ⟨_, h_sum, h_fe_nonneg⟩
  let ℓ_f : Fin K → ℕ := fun k =>
    Nat.floor (optimalContinuousOffloading (L k) (c k) (R k) (f_l k) (f_e k))
  let ℓ_c : Fin K → ℕ := fun k =>
    Nat.ceil (optimalContinuousOffloading (L k) (c k) (R k) (f_l k) (f_e k))
  let ℓ : Fin K → ℕ := fun k =>
    if overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ_f k) ≤
        overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ_c k)
    then ℓ_f k else ℓ_c k
  have h_le_L : ∀ k, ℓ k ≤ L k := by
    intro k
    have hprop := proposition1_integer_offloading_optimal (L_k := L k) (hc k) (hR k) (hfl k)
      (hfe_pos k)
    dsimp only [ℓ, ℓ_f, ℓ_c]
    split_ifs <;> [exact hprop.1; exact hprop.2.1]
  refine ⟨ℓ, ?_, fun k => ?_, fun k ℓ' hℓ' => ?_⟩
  · rw [isFeasibleP2_def]
    refine ⟨fun k => Finset.le_sup' (f := fun j =>
        overallLatency (R j) (L j) (c j) (f_l j) (f_e j) (ℓ j)) (Finset.mem_univ k),
      h_le_L, h_sum, h_fe_nonneg, fun k _ => ⟨hR k, hfe_pos k⟩⟩
  · dsimp only [ℓ, ℓ_f, ℓ_c]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · have hprop := proposition1_integer_offloading_optimal (L_k := L k) (hc k) (hR k) (hfl k)
      (hfe_pos k)
    have hmin_eq :
        overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ k) =
          min (overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ_f k))
              (overallLatency (R k) (L k) (c k) (f_l k) (f_e k) (ℓ_c k)) := by
      dsimp only [ℓ]
      split_ifs with hle
      · exact (min_eq_left hle).symm
      · exact (min_eq_right (le_of_not_ge hle)).symm
    rw [hmin_eq]
    exact hprop.2.2 ℓ' hℓ'

/-- Continuous relaxation lower bound: `sInf P2.1 ≤ sInf P2`. -/
theorem p2_1_sInf_le_p2_sInf {K : ℕ} [Nonempty (Fin K)]
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k)
    (h_ne : {t : ℝ | ∃ ℓ f_e, IsFeasibleP2 R L c f_l f_total_e ℓ f_e t}.Nonempty) :
    sInf {t : ℝ | ∃ f_e, IsFeasibleP2_1 R L c f_l f_total_e f_e t} ≤
      sInf {t : ℝ | ∃ ℓ f_e, IsFeasibleP2 R L c f_l f_total_e ℓ f_e t} := by
  refine le_csInf h_ne ?_
  rintro t ⟨ℓ, f_e, hp2⟩
  exact csInf_le (p21_feasible_bddBelow R L c f_l f_total_e hc hR hfl)
    ⟨f_e, isFeasibleP2_imp_p2_1 hc hR hfl hp2⟩

/-- Equivalence between the fractional latency constraint `OptD1` and the affine-in-`f_e`
constraint `OptL1` for fixed target latency `t`. -/
theorem p21_constraint_iff_affine {L_k : ℕ} {c_k R_k f_l f_e t : ℝ}
    (hc : 0 < c_k) (hR : 0 < R_k) (hfl : 0 < f_l) (hfe : 0 ≤ f_e) :
    optContinuousLatency R_k L_k c_k f_l f_e ≤ t ↔
      ((L_k : ℝ) * c_k ^ 2 * R_k + (L_k : ℝ) * c_k * f_e) -
        t * (f_e * f_l + c_k * R_k * (f_e + f_l)) ≤ 0 := by
  rw [optContinuousLatency_def]
  have hD : 0 < f_e * f_l + c_k * R_k * (f_e + f_l) := offloading_denom_pos hc hR hfl hfe
  rw [div_le_iff₀ hD, sub_nonpos]

/-- For any fixed latency target `t`, the feasible set of `P2.2` is convex in `f_e`
(`main.tex` line 282). -/
theorem isConvex_feasibleP2_2 {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e t : ℝ) :
    Convex ℝ {f_e : Fin K → ℝ | IsFeasibleP2_2 R L c f_l f_total_e f_e t} := by
  rintro x ⟨hx_aff, hx_sum, hx_nonneg⟩ y ⟨hy_aff, hy_sum, hy_nonneg⟩ a b ha hb hab
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h_lin :
        ((L k : ℝ) * (c k) ^ 2 * R k + (L k : ℝ) * c k * (a * x k + b * y k)) -
          t * ((a * x k + b * y k) * f_l k + c k * R k * (a * x k + b * y k + f_l k)) =
        a * (((L k : ℝ) * (c k) ^ 2 * R k + (L k : ℝ) * c k * x k) -
          t * (x k * f_l k + c k * R k * (x k + f_l k))) +
        b * (((L k : ℝ) * (c k) ^ 2 * R k + (L k : ℝ) * c k * y k) -
          t * (y k * f_l k + c k * R k * (y k + f_l k))) := by
      linear_combination
        ((L k : ℝ) * (c k) ^ 2 * R k - t * (c k * R k * f_l k)) * hab.symm
    rw [h_lin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx_aff k))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy_aff k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * ∑ k : Fin K, x k + b * ∑ k : Fin K, y k
        ≤ a * f_total_e + b * f_total_e :=
          add_le_add (mul_le_mul_of_nonneg_left hx_sum ha) (mul_le_mul_of_nonneg_left hy_sum hb)
      _ = (a + b) * f_total_e := by ring
      _ = f_total_e := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx_nonneg k)) (mul_nonneg hb (hy_nonneg k))

/-- Monotonicity of `P2.2` feasibility in the target latency `t`. -/
theorem isFeasibleP2_2_mono {K : ℕ}
    {R : Fin K → ℝ} {L : Fin K → ℕ} {c f_l : Fin K → ℝ} {f_total_e : ℝ}
    {f_e : Fin K → ℝ} {t₁ t₂ : ℝ}
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k)
    (ht : t₁ ≤ t₂) (h1 : IsFeasibleP2_2 R L c f_l f_total_e f_e t₁) :
    IsFeasibleP2_2 R L c f_l f_total_e f_e t₂ := by
  rcases h1 with ⟨h_aff, h_sum, h_nonneg⟩
  refine ⟨fun k => ?_, h_sum, h_nonneg⟩
  have hD : 0 < f_e k * f_l k + c k * R k * (f_e k + f_l k) :=
    offloading_denom_pos (hc k) (hR k) (hfl k) (h_nonneg k)
  have hmul : t₁ * (f_e k * f_l k + c k * R k * (f_e k + f_l k)) ≤
      t₂ * (f_e k * f_l k + c k * R k * (f_e k + f_l k)) :=
    mul_le_mul_of_nonneg_right ht hD.le
  linarith [h_aff k]

/-- Exact feasibility equivalence between `P2.1` and `P2.2` (`main.tex` line 272). -/
theorem isFeasibleP2_1_iff_p2_2 {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (f_e : Fin K → ℝ) (t : ℝ)
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k) :
    IsFeasibleP2_1 R L c f_l f_total_e f_e t ↔
      IsFeasibleP2_2 R L c f_l f_total_e f_e t := by
  unfold IsFeasibleP2_1 IsFeasibleP2_2
  refine ⟨fun ⟨h_opt, h_sum, h_nonneg⟩ => ⟨fun k => ?_, h_sum, h_nonneg⟩,
    fun ⟨h_aff, h_sum, h_nonneg⟩ => ⟨fun k => ?_, h_sum, h_nonneg⟩⟩
  · exact (p21_constraint_iff_affine (hc k) (hR k) (hfl k) (h_nonneg k)).mp (h_opt k)
  · exact (p21_constraint_iff_affine (hc k) (hR k) (hfl k) (h_nonneg k)).mpr (h_aff k)

/-- Bisection soundness (feasible case, `main.tex` line 284): if `P2.2` is feasible at target
latency `t`, then `t ≥ t̂`, where `t̂` is the optimal value of `P2.1`. -/
theorem bisection_feasible_ge_opt {K : ℕ} [Nonempty (Fin K)]
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e t : ℝ)
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k)
    (h_feas : ∃ f_e, IsFeasibleP2_2 R L c f_l f_total_e f_e t) :
    sInf {t' : ℝ | ∃ f_e, IsFeasibleP2_1 R L c f_l f_total_e f_e t'} ≤ t := by
  rcases h_feas with ⟨f_e, hf⟩
  exact csInf_le (p21_feasible_bddBelow R L c f_l f_total_e hc hR hfl)
    ⟨f_e, (isFeasibleP2_1_iff_p2_2 R L c f_l f_total_e f_e t hc hR hfl).mpr hf⟩

/-- Bisection soundness (infeasible case, `main.tex` line 284): if `P2.2` is infeasible at target
latency `t` while `P2.1` is feasible for some `(f_e₀, t₀)`, then `t ≤ t̂`. -/
theorem bisection_infeasible_le_opt {K : ℕ}
    (R : Fin K → ℝ) (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e t : ℝ)
    (hc : ∀ k, 0 < c k) (hR : ∀ k, 0 < R k) (hfl : ∀ k, 0 < f_l k)
    (h_ne : {t' : ℝ | ∃ f_e, IsFeasibleP2_1 R L c f_l f_total_e f_e t'}.Nonempty)
    (h_infeas : ¬ ∃ f_e, IsFeasibleP2_2 R L c f_l f_total_e f_e t) :
    t ≤ sInf {t' : ℝ | ∃ f_e, IsFeasibleP2_1 R L c f_l f_total_e f_e t'} := by
  refine le_csInf h_ne ?_
  rintro t' ⟨f_e', hf'⟩
  by_contra! hlt
  have hf2' : IsFeasibleP2_2 R L c f_l f_total_e f_e' t' :=
    (isFeasibleP2_1_iff_p2_2 R L c f_l f_total_e f_e' t' hc hR hfl).mp hf'
  exact h_infeas ⟨f_e', isFeasibleP2_2_mono hc hR hfl hlt.le hf2'⟩

end SubproblemP2

end Papers.arxiv_2206_04205
