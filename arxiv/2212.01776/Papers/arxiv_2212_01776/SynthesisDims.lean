module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Notes on the complexity
   of coverings for Kronecker powers of symmetric matrices", arXiv:2212.01776,
   https://arxiv.org/abs/2212.01776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01776.Characteristic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Pair Synthesis Engine for Theorem 1

This module implements the non-dependent dimension-pair layer of Sergeev's synthesis algorithm
(`main.tex` Steps I, II, III, lines 366–784). Tracking only positive dimension pairs `(a, b)`
together with integer aspect-ratio bucket tags cleanly decouples the analytic complexity
estimates from the dependent Kronecker-product rectangle constructions in `Synthesis.lean`.

## Main definitions

* `Papers.arxiv_2212_01776.dimOrient`: adaptive orientation of a step pair `s` against `p`.
* `Papers.arxiv_2212_01776.synthStateDims`: coupled `(F_post, G_acc)` dimension-pair state.

## Main results

* `Papers.arxiv_2212_01776.synthStateDims_complexity_bound`: linear-in-`σ(F)^n` complexity bound
  on the final `G_acc` multiset of dimension pairs.
-/

public section

namespace Papers.arxiv_2212_01776

open Finset

/-! ### Dimension-pair orientation, narrowness, and spectral weight -/

/-- Adaptive Kronecker dimension step: multiply `(s.1, s.2)` when `p.1 ≤ p.2` and `(s.2, s.1)`
otherwise (`main.tex` lines 297–298). -/
@[expose] def dimOrient (s p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ p.2 then (s.1 * p.1, s.2 * p.2) else (s.2 * p.1, s.1 * p.2)

theorem dimOrient_of_le {s p : ℕ × ℕ} (h : p.1 ≤ p.2) :
    dimOrient s p = (s.1 * p.1, s.2 * p.2) := by
  simp [dimOrient, h]

theorem dimOrient_of_gt {s p : ℕ × ℕ} (h : ¬ p.1 ≤ p.2) :
    dimOrient s p = (s.2 * p.1, s.1 * p.2) := by
  simp [dimOrient, h]

/-- Complexity `a + b` of a dimension pair `(a, b)`. -/
@[expose] def dimComp (p : ℕ × ℕ) : ℕ :=
  p.1 + p.2

private noncomputable def dimNarrowness (p : ℕ × ℕ) : ℝ :=
  max (p.1 : ℝ) (p.2 : ℝ) / min (p.1 : ℝ) (p.2 : ℝ)

private noncomputable def dimSW (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) * p.2)

private theorem dimSW_pos {p : ℕ × ℕ} (hp : 0 < p.1 ∧ 0 < p.2) : 0 < dimSW p :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2))

private theorem dimOrient_pos {s p : ℕ × ℕ} (hs : 0 < s.1 ∧ 0 < s.2)
    (hp : 0 < p.1 ∧ 0 < p.2) : 0 < (dimOrient s p).1 ∧ 0 < (dimOrient s p).2 := by
  unfold dimOrient
  split_ifs
  · exact ⟨Nat.mul_pos hs.1 hp.1, Nat.mul_pos hs.2 hp.2⟩
  · exact ⟨Nat.mul_pos hs.2 hp.1, Nat.mul_pos hs.1 hp.2⟩

private theorem dimSW_dimOrient (s p : ℕ × ℕ) :
    dimSW (dimOrient s p) = dimSW s * dimSW p := by
  unfold dimSW dimOrient
  split_ifs
  · simp only [Nat.cast_mul]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  · simp only [Nat.cast_mul]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring

private theorem dimNarrowness_eq_max_div {p : ℕ × ℕ} (hp : 0 < p.1 ∧ 0 < p.2) :
    dimNarrowness p = max ((p.1 : ℝ) / p.2) ((p.2 : ℝ) / p.1) := by
  unfold dimNarrowness
  have ha : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
  have hb : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
  rcases le_total (p.1 : ℝ) (p.2 : ℝ) with hR | hR
  · rw [max_eq_right hR, min_eq_left hR, max_eq_right]
    exact ((div_le_one hb).mpr hR).trans ((one_le_div ha).mpr hR)
  · rw [max_eq_left hR, min_eq_right hR, max_eq_left]
    exact ((div_le_one ha).mpr hR).trans ((one_le_div hb).mpr hR)

private theorem dimComp_le_two_mul_sqrt_narrowness_mul_sw {p : ℕ × ℕ} (hp : 0 < p.1 ∧ 0 < p.2) :
    (dimComp p : ℝ) ≤ 2 * Real.sqrt (dimNarrowness p) * dimSW p := by
  have ha : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
  have hb : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
  have h1 : (1 : ℝ) ≤ dimNarrowness p := by
    unfold dimNarrowness
    rw [one_le_div (lt_min ha hb)]
    exact min_le_max
  have heq : (dimComp p : ℝ) =
      (Real.sqrt (dimNarrowness p) + Real.sqrt (1 / dimNarrowness p)) * dimSW p := by
    unfold dimComp dimNarrowness dimSW
    rcases le_total (p.1 : ℝ) (p.2 : ℝ) with hR | hR
    · rw [max_eq_right hR, min_eq_left hR, one_div_div, add_mul,
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have hA : (p.2 : ℝ) / p.1 * (p.1 * p.2) = (p.2 : ℝ) ^ 2 := by field_simp
      have hB : (p.1 : ℝ) / p.2 * (p.1 * p.2) = (p.1 : ℝ) ^ 2 := by field_simp
      rw [hA, hB, Real.sqrt_sq hb.le, Real.sqrt_sq ha.le, Nat.cast_add, add_comm]
    · rw [max_eq_left hR, min_eq_right hR, one_div_div, add_mul,
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have hA : (p.1 : ℝ) / p.2 * (p.1 * p.2) = (p.1 : ℝ) ^ 2 := by field_simp
      have hB : (p.2 : ℝ) / p.1 * (p.1 * p.2) = (p.2 : ℝ) ^ 2 := by field_simp
      rw [hA, hB, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Nat.cast_add]
  rw [heq]
  have hinv : 1 / dimNarrowness p ≤ dimNarrowness p := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsq := Real.sqrt_le_sqrt hinv
  have hsw : 0 ≤ dimSW p := (dimSW_pos hp).le
  nlinarith

/-- Key aspect-ratio transition bound: if `ρ(p) ≤ r · τ^m` and `1 ≤ s.1, s.2 ≤ r`, then
`ρ(dimOrient s p) ≤ r · τ^{(m - ⌊log_τ(s.1 / s.2)⌋)_+}`. -/
private theorem dimNarrowness_dimOrient_le {r : ℕ} {tau : ℝ} (htau : 1 < tau)
    {s p : ℕ × ℕ} (hs : 0 < s.1 ∧ 0 < s.2) (hsr : s.1 ≤ r ∧ s.2 ≤ r)
    (hp : 0 < p.1 ∧ 0 < p.2) {m : ℕ}
    (hpm : dimNarrowness p ≤ (r : ℝ) * tau ^ (m : ℝ)) :
    dimNarrowness (dimOrient s p) ≤
      (r : ℝ) * tau ^ ((((m : ℤ) - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat : ℕ) : ℝ) := by
  have hs1 : (0 : ℝ) < s.1 := Nat.cast_pos.mpr hs.1
  have hs2 : (0 : ℝ) < s.2 := Nat.cast_pos.mpr hs.2
  have hp1 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
  have hp2 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_of_lt_of_le hs.1 hsr.1)
  set j : ℤ := ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋
  set m' : ℕ := ((m : ℤ) - j).toNat
  have htau_ge1 : (1 : ℝ) ≤ tau ^ (m' : ℝ) := Real.one_le_rpow htau.le (Nat.cast_nonneg m')
  have hj_le : (j : ℝ) ≤ Real.logb tau ((s.1 : ℝ) / s.2) := Int.floor_le _
  have hratio_ge : tau ^ (j : ℝ) ≤ (s.1 : ℝ) / s.2 := by
    have := Real.rpow_le_rpow_of_exponent_le htau.le hj_le
    rwa [Real.rpow_logb (by linarith) htau.ne' (div_pos hs1 hs2)] at this
  have hinv_le : (s.2 : ℝ) / s.1 ≤ tau ^ (-(j : ℝ)) := by
    rw [Real.rpow_neg (by linarith),
      le_inv_comm₀ (div_pos hs2 hs1) (Real.rpow_pos_of_pos (by linarith) _)]
    simpa [inv_div] using hratio_ge
  have hm'_ge : (m : ℝ) - (j : ℝ) ≤ (m' : ℝ) := by
    have hZ : ((m : ℤ) - j : ℤ) ≤ (m' : ℤ) := Int.self_le_toNat _
    exact_mod_cast hZ
  have htau_mj : tau ^ ((m : ℝ) - (j : ℝ)) ≤ tau ^ (m' : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le htau.le hm'_ge
  have hs1_le_r : (s.1 : ℝ) / s.2 ≤ (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ s.2 := by exact_mod_cast hs.2
    have h2 : (s.1 : ℝ) ≤ r := Nat.cast_le.mpr hsr.1
    calc (s.1 : ℝ) / s.2 ≤ (s.1 : ℝ) / 1 := div_le_div_of_nonneg_left hs1.le zero_lt_one h1
      _ = s.1 := div_one _
      _ ≤ r := h2
  rw [dimNarrowness_eq_max_div (dimOrient_pos hs hp)]
  unfold dimOrient
  split_ifs with hle
  · have hleR : (p.1 : ℝ) ≤ p.2 := Nat.cast_le.mpr hle
    have hnar_p : dimNarrowness p = (p.2 : ℝ) / p.1 := by
      unfold dimNarrowness
      rw [max_eq_right hleR, min_eq_left hleR]
    rw [hnar_p] at hpm
    refine max_le ?_ ?_
    · have hp_le1 : (p.1 : ℝ) / p.2 ≤ 1 := (div_le_one hp2).mpr hleR
      have hprod : ((s.1 * p.1 : ℕ) : ℝ) / ((s.2 * p.2 : ℕ) : ℝ) =
          ((s.1 : ℝ) / s.2) * ((p.1 : ℝ) / p.2) := by push_cast; ring
      rw [hprod]
      calc ((s.1 : ℝ) / s.2) * ((p.1 : ℝ) / p.2)
          ≤ (r : ℝ) * 1 := mul_le_mul hs1_le_r hp_le1 (by positivity) hr_pos.le
        _ = (r : ℝ) := mul_one _
        _ ≤ (r : ℝ) * tau ^ (m' : ℝ) := le_mul_of_one_le_right hr_pos.le htau_ge1
    · have hprod : ((s.2 * p.2 : ℕ) : ℝ) / ((s.1 * p.1 : ℕ) : ℝ) =
          ((s.2 : ℝ) / s.1) * ((p.2 : ℝ) / p.1) := by push_cast; ring
      rw [hprod]
      calc ((s.2 : ℝ) / s.1) * ((p.2 : ℝ) / p.1)
          ≤ tau ^ (-(j : ℝ)) * ((r : ℝ) * tau ^ (m : ℝ)) :=
            mul_le_mul hinv_le hpm (by positivity) (Real.rpow_pos_of_pos (by linarith) _).le
        _ = (r : ℝ) * (tau ^ (m : ℝ) * tau ^ (-(j : ℝ))) := by ring
        _ = (r : ℝ) * tau ^ ((m : ℝ) - (j : ℝ)) := by
            rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
        _ ≤ (r : ℝ) * tau ^ (m' : ℝ) := mul_le_mul_of_nonneg_left htau_mj hr_pos.le
  · push Not at hle
    have hleR : (p.2 : ℝ) ≤ p.1 := Nat.cast_le.mpr hle.le
    have hnar_p : dimNarrowness p = (p.1 : ℝ) / p.2 := by
      unfold dimNarrowness
      rw [max_eq_left hleR, min_eq_right hleR]
    rw [hnar_p] at hpm
    refine max_le ?_ ?_
    · have hprod : ((s.2 * p.1 : ℕ) : ℝ) / ((s.1 * p.2 : ℕ) : ℝ) =
          ((s.2 : ℝ) / s.1) * ((p.1 : ℝ) / p.2) := by push_cast; ring
      rw [hprod]
      calc ((s.2 : ℝ) / s.1) * ((p.1 : ℝ) / p.2)
          ≤ tau ^ (-(j : ℝ)) * ((r : ℝ) * tau ^ (m : ℝ)) :=
            mul_le_mul hinv_le hpm (by positivity) (Real.rpow_pos_of_pos (by linarith) _).le
        _ = (r : ℝ) * (tau ^ (m : ℝ) * tau ^ (-(j : ℝ))) := by ring
        _ = (r : ℝ) * tau ^ ((m : ℝ) - (j : ℝ)) := by
            rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
        _ ≤ (r : ℝ) * tau ^ (m' : ℝ) := mul_le_mul_of_nonneg_left htau_mj hr_pos.le
    · have hp_le1 : (p.2 : ℝ) / p.1 ≤ 1 := (div_le_one hp1).mpr hleR
      have hprod : ((s.1 * p.2 : ℕ) : ℝ) / ((s.2 * p.1 : ℕ) : ℝ) =
          ((s.1 : ℝ) / s.2) * ((p.2 : ℝ) / p.1) := by push_cast; ring
      rw [hprod]
      calc ((s.1 : ℝ) / s.2) * ((p.2 : ℝ) / p.1)
          ≤ (r : ℝ) * 1 := mul_le_mul hs1_le_r hp_le1 (by positivity) hr_pos.le
        _ = (r : ℝ) := mul_one _
        _ ≤ (r : ℝ) * tau ^ (m' : ℝ) := le_mul_of_one_le_right hr_pos.le htau_ge1

private theorem toNat_sub_natCast (z : ℤ) (j : ℕ) :
    ((z.toNat : ℤ) - (j : ℤ)).toNat = (z - (j : ℤ)).toNat := by
  omega

private theorem list_filter_flatMap {α β : Type*} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).filter p = l.flatMap fun x ↦ (g x).filter p := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem list_sum_flatMap_real {ι κ : Type*} (l : List ι) (g : ι → List κ) (f : κ → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun x ↦ ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_map_mul_left {ι : Type*} (l : List ι) (c : ℝ) (f : ι → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_sum_map_mul_right {ι : Type*} (l : List ι) (c : ℝ) (f : ι → ℝ) :
    (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_sum_map_le {ι : Type*} (l : List ι) (f g : ι → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-! ### `F`-step, `G`-step, and iterated `G`-evolution -/

/-- One `F`-step on tagged dimension pairs `(dim, m : ℕ)`. -/
@[expose] noncomputable def stepFDims (dimsF : List (ℕ × ℕ)) (tau : ℝ)
    (S : List ((ℕ × ℕ) × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  S.flatMap fun (p, m) ↦
    dimsF.map fun s ↦ (dimOrient s p, ((m : ℤ) - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat)

theorem stepFDims_eq_flatMap (dimsF : List (ℕ × ℕ)) (tau : ℝ) (S : List ((ℕ × ℕ) × ℕ)) :
    stepFDims dimsF tau S = S.flatMap fun (p, m) ↦
      dimsF.map fun s ↦ (dimOrient s p, ((m : ℤ) - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat) :=
  rfl

/-- One `G`-step on unclamped tagged dimension pairs `(dim, z : ℤ)`. -/
@[expose] noncomputable def stepGDims (dimsG : List (ℕ × ℕ)) (tau : ℝ)
    (S : List ((ℕ × ℕ) × ℤ)) : List ((ℕ × ℕ) × ℤ) :=
  S.flatMap fun (p, z) ↦
    dimsG.map fun s ↦ (dimOrient s p, z - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋)

theorem stepGDims_eq_flatMap (dimsG : List (ℕ × ℕ)) (tau : ℝ) (S : List ((ℕ × ℕ) × ℤ)) :
    stepGDims dimsG tau S = S.flatMap fun (p, z) ↦
      dimsG.map fun s ↦ (dimOrient s p, z - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋) :=
  rfl

/-- `s`-fold iterated `G`-step on unclamped tagged dimension pairs. -/
private noncomputable def iterGDims (dimsG : List (ℕ × ℕ)) (tau : ℝ) :
    ℕ → List ((ℕ × ℕ) × ℤ) → List ((ℕ × ℕ) × ℤ)
  | 0, S => S
  | s + 1, S => stepGDims dimsG tau (iterGDims dimsG tau s S)

private theorem iterGDims_nil (dimsG : List (ℕ × ℕ)) (tau : ℝ) (s : ℕ) :
    iterGDims dimsG tau s [] = [] := by
  induction s with
  | zero => rfl
  | succ s ih => simp [iterGDims, ih, stepGDims]

private theorem iterGDims_append (dimsG : List (ℕ × ℕ)) (tau : ℝ) (s : ℕ)
    (S₁ S₂ : List ((ℕ × ℕ) × ℤ)) :
    iterGDims dimsG tau s (S₁ ++ S₂) = iterGDims dimsG tau s S₁ ++ iterGDims dimsG tau s S₂ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [iterGDims, ih, stepGDims, List.flatMap_append]

private theorem iterGDims_stepGDims (dimsG : List (ℕ × ℕ)) (tau : ℝ) (s : ℕ)
    (S : List ((ℕ × ℕ) × ℤ)) :
    iterGDims dimsG tau s (stepGDims dimsG tau S) = iterGDims dimsG tau (s + 1) S := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [iterGDims, ih]

/-- Exact spectral-weight evolution under `iterGDims`. -/
private theorem iterGDims_sw (dimsG : List (ℕ × ℕ)) (tau : ℝ) (s : ℕ)
    (S : List ((ℕ × ℕ) × ℤ)) :
    ((iterGDims dimsG tau s S).map fun q ↦ dimSW q.1).sum =
      (dimSpectralWeight dimsG) ^ s * (S.map fun q ↦ dimSW q.1).sum := by
  induction s with
  | zero => simp [iterGDims]
  | succ s ih =>
    simp only [iterGDims, stepGDims, list_sum_flatMap_real, List.map_map]
    have hinner : ∀ x : (ℕ × ℕ) × ℤ,
        (dimsG.map ((fun q : (ℕ × ℕ) × ℤ ↦ dimSW q.1) ∘
          fun g ↦ (dimOrient g x.1, x.2 - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋))).sum =
        dimSpectralWeight dimsG * dimSW x.1 := fun x ↦ by
      have hmap : dimsG.map ((fun q : (ℕ × ℕ) × ℤ ↦ dimSW q.1) ∘
          fun g ↦ (dimOrient g x.1, x.2 - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋)) =
          dimsG.map fun g ↦ dimSW g * dimSW x.1 :=
        List.map_congr_left fun g _ ↦ dimSW_dimOrient g x.1
      rw [hmap, list_sum_map_mul_right]
      rfl
    have houter : ((iterGDims dimsG tau s S).map fun x ↦
        (dimsG.map ((fun q : (ℕ × ℕ) × ℤ ↦ dimSW q.1) ∘
          fun g ↦ (dimOrient g x.1, x.2 - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋))).sum) =
        (iterGDims dimsG tau s S).map fun x ↦ dimSpectralWeight dimsG * dimSW x.1 :=
      List.map_congr_left fun x _ ↦ hinner x
    rw [houter, list_sum_map_mul_left, ih]
    ring

/-- Exact unclamped potential evolution under `iterGDims`. -/
private theorem iterGDims_potential (dimsG : List (ℕ × ℕ))
    (hOneG : ∀ g ∈ dimsG, g.2 ≤ g.1)
    {tau : ℝ} (htau : 1 < tau) (hσG : dimSpectralWeight dimsG ≠ 0)
    (s : ℕ) (S : List ((ℕ × ℕ) × ℤ)) :
    ((iterGDims dimsG tau s S).map fun q ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1).sum =
      (dimSpectralWeight dimsG * dimPiFun dimsG tau) ^ s *
        (S.map fun q ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1).sum := by
  have hpi_mul : dimSpectralWeight dimsG * dimPiFun dimsG tau =
      (dimsG.map fun g ↦
        dimSW g * tau ^ (-(⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋ : ℝ) / 2)).sum := by
    rw [dimPiFun_eq_mul_sum, ← mul_assoc, mul_one_div_cancel hσG, one_mul]
    congr 1
    refine List.map_congr_left fun g hg ↦ ?_
    have hle : (g.2 : ℝ) ≤ g.1 := Nat.cast_le.mpr (hOneG g hg)
    rw [max_eq_left hle, min_eq_right hle]
    rfl
  induction s with
  | zero => simp [iterGDims]
  | succ s ih =>
    simp only [iterGDims, stepGDims, list_sum_flatMap_real, List.map_map]
    have hinner : ∀ x : (ℕ × ℕ) × ℤ,
        (dimsG.map ((fun q : (ℕ × ℕ) × ℤ ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1) ∘
          fun g ↦ (dimOrient g x.1, x.2 - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋))).sum =
        (dimSpectralWeight dimsG * dimPiFun dimsG tau) *
          (tau ^ ((x.2 : ℝ) / 2) * dimSW x.1) := fun x ↦ by
      rw [hpi_mul, ← list_sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun g _ ↦ ?_
      simp only [Function.comp_apply, Int.cast_sub, dimSW_dimOrient]
      have hexp : ((x.2 : ℝ) - (⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋ : ℝ)) / 2 =
          (x.2 : ℝ) / 2 + (-(⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋ : ℝ) / 2) := by ring
      rw [hexp, Real.rpow_add (by linarith)]
      ring
    have houter : ((iterGDims dimsG tau s S).map fun x ↦
        (dimsG.map ((fun q : (ℕ × ℕ) × ℤ ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1) ∘
          fun g ↦ (dimOrient g x.1, x.2 - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋))).sum) =
        (iterGDims dimsG tau s S).map fun x ↦
          (dimSpectralWeight dimsG * dimPiFun dimsG tau) *
            (tau ^ ((x.2 : ℝ) / 2) * dimSW x.1) :=
      List.map_congr_left fun x _ ↦ hinner x
    rw [houter, list_sum_map_mul_left, ih]
    ring

/-- Positivity and aspect-ratio invariant for `iterGDims`. -/
private theorem iterGDims_inv {r : ℕ} (dimsG : List (ℕ × ℕ))
    (hposG : ∀ g ∈ dimsG, 0 < g.1 ∧ 0 < g.2) (hGr : ∀ g ∈ dimsG, g.1 ≤ r ∧ g.2 ≤ r)
    (hOneG : ∀ g ∈ dimsG, g.2 ≤ g.1) {tau : ℝ} (htau : 1 < tau)
    (s : ℕ) (S : List ((ℕ × ℕ) × ℤ))
    (hS : ∀ q ∈ S, (0 < q.1.1 ∧ 0 < q.1.2) ∧
      dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2.toNat : ℝ)) :
    ∀ q ∈ iterGDims dimsG tau s S,
      (0 < q.1.1 ∧ 0 < q.1.2) ∧ dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2.toNat : ℝ) := by
  induction s with
  | zero => exact hS
  | succ s ih =>
    intro q hq
    simp only [iterGDims, stepGDims, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨⟨p, z⟩, hpz, g, hg, rfl⟩ := hq
    have hinv := ih (p, z) hpz
    have hgpos := hposG g hg
    have hgr := hGr g hg
    refine ⟨dimOrient_pos hgpos hinv.1, ?_⟩
    have hstep := dimNarrowness_dimOrient_le htau hgpos hgr hinv.1 hinv.2
    have hlog_nonneg : 0 ≤ Real.logb tau ((g.1 : ℝ) / g.2) :=
      Real.logb_nonneg htau
        ((one_le_div (Nat.cast_pos.mpr hgpos.2)).mpr (Nat.cast_le.mpr (hOneG g hg)))
    have hj_nonneg : 0 ≤ ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋ := Int.floor_nonneg.mpr hlog_nonneg
    have htoNat : ((z.toNat : ℤ) - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋).toNat =
        (z - ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋).toNat := by
      have hj_eq : (⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋.toNat : ℤ) =
          ⌊Real.logb tau ((g.1 : ℝ) / g.2)⌋ := Int.toNat_of_nonneg hj_nonneg
      rw [← hj_eq]
      exact toNat_sub_natCast z _
    rwa [htoNat] at hstep

/-- Complexity bound for `iterGDims`. -/
private theorem iterGDims_complexity_le {r : ℕ} (dimsG : List (ℕ × ℕ))
    (hposG : ∀ g ∈ dimsG, 0 < g.1 ∧ 0 < g.2) (hGr : ∀ g ∈ dimsG, g.1 ≤ r ∧ g.2 ≤ r)
    (hOneG : ∀ g ∈ dimsG, g.2 ≤ g.1) {tau : ℝ} (htau : 1 < tau)
    (hσG : dimSpectralWeight dimsG ≠ 0) (s : ℕ) (S : List ((ℕ × ℕ) × ℤ))
    (hS : ∀ q ∈ S, (0 < q.1.1 ∧ 0 < q.1.2) ∧
      dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2.toNat : ℝ)) :
    (((iterGDims dimsG tau s S).map fun q ↦ dimComp q.1).sum : ℝ) ≤
      2 * Real.sqrt r * (dimSpectralWeight dimsG) ^ s *
        ((S.map fun q ↦ dimSW q.1).sum +
          (dimPiFun dimsG tau) ^ s * (S.map fun q ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1).sum) := by
  have hinv := iterGDims_inv dimsG hposG hGr hOneG htau s S hS
  have hcast : (((iterGDims dimsG tau s S).map fun q ↦ dimComp q.1).sum : ℝ) =
      ((iterGDims dimsG tau s S).map fun q ↦ (dimComp q.1 : ℝ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [hcast]
  have hterm : ∀ q ∈ iterGDims dimsG tau s S,
      (dimComp q.1 : ℝ) ≤
        2 * Real.sqrt r * (dimSW q.1 + tau ^ ((q.2 : ℝ) / 2) * dimSW q.1) := by
    intro q hq
    have hq' := hinv q hq
    have hc := dimComp_le_two_mul_sqrt_narrowness_mul_sw hq'.1
    have hsq : Real.sqrt (dimNarrowness q.1) ≤ Real.sqrt r * tau ^ ((q.2.toNat : ℝ) / 2) := by
      calc Real.sqrt (dimNarrowness q.1)
          ≤ Real.sqrt ((r : ℝ) * tau ^ (q.2.toNat : ℝ)) := Real.sqrt_le_sqrt hq'.2
        _ = Real.sqrt r * Real.sqrt (tau ^ (q.2.toNat : ℝ)) := Real.sqrt_mul (Nat.cast_nonneg r) _
        _ = Real.sqrt r * tau ^ ((q.2.toNat : ℝ) / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
            congr 1; ring
    have hmax : tau ^ ((q.2.toNat : ℝ) / 2) ≤ 1 + tau ^ ((q.2 : ℝ) / 2) := by
      by_cases hz : 0 ≤ q.2
      · have heq : (q.2.toNat : ℝ) = (q.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
        rw [heq]; linarith
      · have h0 : q.2.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge hz)
        rw [h0]
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
        linarith [Real.rpow_pos_of_pos (show 0 < tau by linarith) ((q.2 : ℝ) / 2)]
    have hsw : 0 ≤ dimSW q.1 := (dimSW_pos hq'.1).le
    have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
    have h1 : Real.sqrt (dimNarrowness q.1) ≤ Real.sqrt r * (1 + tau ^ ((q.2 : ℝ) / 2)) :=
      hsq.trans (mul_le_mul_of_nonneg_left hmax hsr)
    calc (dimComp q.1 : ℝ)
        ≤ 2 * Real.sqrt (dimNarrowness q.1) * dimSW q.1 := hc
      _ ≤ 2 * (Real.sqrt r * (1 + tau ^ ((q.2 : ℝ) / 2))) * dimSW q.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hsw
      _ = 2 * Real.sqrt r * (dimSW q.1 + tau ^ ((q.2 : ℝ) / 2) * dimSW q.1) := by ring
  have hsum_le := list_sum_map_le (iterGDims dimsG tau s S) (fun q ↦ (dimComp q.1 : ℝ))
    (fun q ↦ 2 * Real.sqrt r * (dimSW q.1 + tau ^ ((q.2 : ℝ) / 2) * dimSW q.1)) hterm
  have hsplit : ((iterGDims dimsG tau s S).map fun q ↦
      2 * Real.sqrt r * (dimSW q.1 + tau ^ ((q.2 : ℝ) / 2) * dimSW q.1)).sum =
      2 * Real.sqrt r * (((iterGDims dimsG tau s S).map fun q ↦ dimSW q.1).sum +
        ((iterGDims dimsG tau s S).map fun q ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1).sum) := by
    rw [list_sum_map_mul_left]
    congr 1
    generalize iterGDims dimsG tau s S = L
    induction L with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit, iterGDims_sw, iterGDims_potential dimsG hOneG htau hσG, mul_pow] at hsum_le
  linarith

/-! ### Full synthesis schedule on dimension pairs (`Steps I, II, III`) -/

/-- Threshold `⌈γ (n - t)⌉₊` for moving rectangles from `F` to `G` at step `t`. -/
@[expose] noncomputable def synthThresh (gamma : ℝ) (n t : ℕ) : ℕ :=
  Nat.ceil (gamma * ((n - t : ℕ) : ℝ))

@[simp] theorem synthThresh_self (gamma : ℝ) (n : ℕ) : synthThresh gamma n n = 0 := by
  simp [synthThresh]

/-- Maximum upward bucket jump `d = max_{s ∈ F} (-⌊log_τ(s.1/s.2)⌋)_+`. -/
private noncomputable def maxJump (dimsF : List (ℕ × ℕ)) (tau : ℝ) : ℕ :=
  (dimsF.map fun s ↦ (-⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat).foldr max 0

private theorem neg_floor_le_maxJump (dimsF : List (ℕ × ℕ)) (tau : ℝ) {s : ℕ × ℕ}
    (hs : s ∈ dimsF) :
    -⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ ≤ (maxJump dimsF tau : ℤ) := by
  have hle : (-⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat ≤ maxJump dimsF tau := by
    unfold maxJump
    induction dimsF with
    | nil => nomatch hs
    | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_max_left _ _
      · exact (ih hs').trans (le_max_right _ _)
  have h1 : -⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ ≤
      ((-⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat : ℤ) := Int.self_le_toNat _
  exact h1.trans (Int.ofNat_le.mpr hle)

/-- Bucket spectral weight at label `k : ℕ`. -/
private noncomputable def bucketSW (S : List ((ℕ × ℕ) × ℕ)) (k : ℕ) : ℝ :=
  ((S.filter fun q ↦ q.2 == k).map fun q ↦ dimSW q.1).sum

private theorem bucketSW_filter_le (S : List ((ℕ × ℕ) × ℕ)) (p : ((ℕ × ℕ) × ℕ) → Bool) (k : ℕ) :
    bucketSW (S.filter p) k ≤ bucketSW S k := by
  unfold bucketSW
  induction S with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have hsw : 0 ≤ dimSW a.1 := Real.sqrt_nonneg _
    cases hp : p a <;> cases hk : (a.2 == k) <;>
      simp only [List.filter_cons, hk, List.map_cons, List.sum_cons, Bool.false_eq_true,
        ↓reduceIte] at ih ⊢
    · exact ih
    · linarith
    · exact ih
    · linarith

private theorem totalSW_filter_le (S : List ((ℕ × ℕ) × ℕ)) (p : ((ℕ × ℕ) × ℕ) → Bool) :
    ((S.filter p).map fun q ↦ dimSW q.1).sum ≤ (S.map fun q ↦ dimSW q.1).sum := by
  induction S with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have hsw : 0 ≤ dimSW a.1 := Real.sqrt_nonneg _
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      linarith
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      linarith

private theorem bucketSW_le_totalSW (S : List ((ℕ × ℕ) × ℕ)) (k : ℕ) :
    bucketSW S k ≤ (S.map fun q ↦ dimSW q.1).sum :=
  totalSW_filter_le S (fun q ↦ q.2 == k)

private theorem list_sum_eq_sum_bucketSW (L : List ((ℕ × ℕ) × ℕ)) (B : ℕ)
    (hmem : ∀ q ∈ L, q.2 ∈ Finset.Icc 0 B) :
    (L.map fun q ↦ dimSW q.1).sum = ∑ m ∈ Finset.Icc 0 B, bucketSW L m := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    exact Finset.sum_eq_zero fun m _ ↦ by simp [bucketSW]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons,
      ih fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq)]
    have hsplit : ∀ m, bucketSW (a :: as) m =
        (if a.2 = m then dimSW a.1 else 0) + bucketSW as m := fun m ↦ by
      unfold bucketSW
      simp only [List.filter_cons, beq_iff_eq]
      split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq]
    simp [hmem a (List.mem_cons_self ..)]

private theorem totalSW_stepFDims (dimsF : List (ℕ × ℕ)) (tau : ℝ) (S : List ((ℕ × ℕ) × ℕ)) :
    ((stepFDims dimsF tau S).map fun q ↦ dimSW q.1).sum =
      dimSpectralWeight dimsF * (S.map fun q ↦ dimSW q.1).sum := by
  unfold stepFDims
  rw [list_sum_flatMap_real]
  have hinner : ∀ x : (ℕ × ℕ) × ℕ,
      ((dimsF.map fun s ↦ (dimOrient s x.1,
        ((x.2 : ℤ) - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat)).map fun q ↦ dimSW q.1).sum =
      dimSpectralWeight dimsF * dimSW x.1 := fun x ↦ by
    rw [List.map_map]
    have hmap : dimsF.map ((fun q : (ℕ × ℕ) × ℕ ↦ dimSW q.1) ∘
        fun s ↦ (dimOrient s x.1, ((x.2 : ℤ) - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat)) =
        dimsF.map fun s ↦ dimSW s * dimSW x.1 :=
      List.map_congr_left fun s _ ↦ dimSW_dimOrient s x.1
    rw [hmap, list_sum_map_mul_right]
    rfl
  rw [List.map_congr_left fun x _ ↦ hinner x, list_sum_map_mul_left]

/-- Exact bucket-weight recurrence for `k > 0` under `stepFDims`. -/
private theorem bucketSW_stepFDims_pos (dimsF : List (ℕ × ℕ)) (tau : ℝ)
    (S : List ((ℕ × ℕ) × ℕ)) {k : ℕ} (hk : 0 < k) :
    bucketSW (stepFDims dimsF tau S) k =
      (dimsF.map fun s ↦
        dimSW s *
          if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
            bucketSW S ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat
          else 0).sum := by
  unfold bucketSW stepFDims
  rw [list_filter_flatMap, list_sum_flatMap_real]
  induction S with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    split_ifs <;> simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hhead : (((dimsF.map fun s ↦ (dimOrient s a.1,
        ((a.2 : ℤ) - ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat)).filter
        fun q ↦ q.2 == k).map fun q ↦ dimSW q.1).sum =
        (dimsF.map fun s ↦
          dimSW s *
            if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
              if a.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat then dimSW a.1 else 0
            else 0).sum := by
      clear ih
      induction dimsF with
      | nil => simp
      | cons s ss ihs =>
        simp only [List.map_cons, List.filter_cons]
        set j : ℤ := ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋
        have hiff : ((a.2 : ℤ) - j).toNat = k ↔ 0 ≤ (k : ℤ) + j ∧ a.2 = ((k : ℤ) + j).toNat := by
          omega
        by_cases h1 : ((a.2 : ℤ) - j).toNat = k
        · obtain ⟨hnonneg, ha2⟩ := hiff.mp h1
          have h1b : (((a.2 : ℤ) - j).toNat == k) = true := beq_iff_eq.mpr h1
          have ha2b : (a.2 == ((k : ℤ) + j).toNat) = true := beq_iff_eq.mpr ha2
          simp only [h1b, ha2b, hnonneg, ↓reduceIte, List.map_cons, List.sum_cons,
            dimSW_dimOrient, ihs]
        · have hnot : ¬ (0 ≤ (k : ℤ) + j ∧ a.2 = ((k : ℤ) + j).toNat) := fun h ↦ h1 (hiff.mpr h)
          have h1b : (((a.2 : ℤ) - j).toNat == k) = false := beq_eq_false_iff_ne.mpr h1
          simp only [h1b, Bool.false_eq_true, ↓reduceIte, List.sum_cons, ihs]
          split_ifs with hnonneg ha2
          · exact absurd ⟨hnonneg, beq_iff_eq.mp ha2⟩ hnot
          · simp
          · simp
    rw [hhead]
    have hmerge : ∀ (l : List (ℕ × ℕ)),
        (l.map fun s ↦ dimSW s *
          if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
            if a.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat then dimSW a.1 else 0
          else 0).sum +
        (l.map fun s ↦ dimSW s *
          if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
            (((as.filter fun q ↦ q.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat).map
              fun q ↦ dimSW q.1).sum)
          else 0).sum =
        (l.map fun s ↦ dimSW s *
          if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
            ((((a :: as).filter fun q ↦
              q.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat).map
                fun q ↦ dimSW q.1).sum)
          else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons s ss ihl =>
        simp only [List.map_cons, List.sum_cons]
        have hpt :
            dimSW s * (if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
              if a.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat then dimSW a.1 else 0
              else 0) +
            dimSW s * (if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
              (((as.filter fun q ↦ q.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat).map
                fun q ↦ dimSW q.1).sum)
              else 0) =
            dimSW s * (if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
              ((((a :: as).filter fun q ↦
                q.2 == ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat).map
                  fun q ↦ dimSW q.1).sum)
              else 0) := by
          rw [List.filter_cons]
          split_ifs
          · simp only [List.map_cons, List.sum_cons]; ring
          · ring
          · ring
        linarith
    exact hmerge dimsF

/-- Coupled synthesis state `(F_post, G_acc)` on dimension pairs at step `t`. -/
@[expose] noncomputable def synthStateDims (dimsF dimsG : List (ℕ × ℕ)) (tau gamma : ℝ) (n : ℕ) :
    ℕ → List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℤ)
  | 0 => ([((1, 1), 0)], [])
  | t + 1 =>
    let prev := synthStateDims dimsF dimsG tau gamma n t
    let fPre := stepFDims dimsF tau prev.1
    let thr := synthThresh gamma n (t + 1)
    let migrated := fPre.filter fun q ↦ decide (thr ≤ q.2)
    let fPost := fPre.filter fun q ↦ decide (q.2 < thr)
    let gNext := stepGDims dimsG tau prev.2 ++ migrated.map fun q ↦ (q.1, (q.2 : ℤ))
    (fPost, gNext)

theorem synthStateDims_zero (dimsF dimsG : List (ℕ × ℕ)) (tau gamma : ℝ) (n : ℕ) :
    synthStateDims dimsF dimsG tau gamma n 0 = ([((1, 1), 0)], []) := rfl

theorem synthStateDims_succ (dimsF dimsG : List (ℕ × ℕ)) (tau gamma : ℝ) (n t : ℕ) :
    synthStateDims dimsF dimsG tau gamma n (t + 1) =
      ((stepFDims dimsF tau (synthStateDims dimsF dimsG tau gamma n t).1).filter
          fun q ↦ decide (q.2 < synthThresh gamma n (t + 1)),
        stepGDims dimsG tau (synthStateDims dimsF dimsG tau gamma n t).2 ++
          ((stepFDims dimsF tau (synthStateDims dimsF dimsG tau gamma n t).1).filter
            fun q ↦ decide (synthThresh gamma n (t + 1) ≤ q.2)).map
            fun q ↦ (q.1, (q.2 : ℤ))) := rfl

private noncomputable def fPreDims (dimsF dimsG : List (ℕ × ℕ)) (tau gamma : ℝ) (n : ℕ) :
    ℕ → List ((ℕ × ℕ) × ℕ)
  | 0 => [((1, 1), 0)]
  | t + 1 => stepFDims dimsF tau (synthStateDims dimsF dimsG tau gamma n t).1

private noncomputable def migratedDims (dimsF dimsG : List (ℕ × ℕ)) (tau gamma : ℝ) (n t : ℕ) :
    List ((ℕ × ℕ) × ℕ) :=
  (fPreDims dimsF dimsG tau gamma n t).filter fun q ↦ decide (synthThresh gamma n t ≤ q.2)

/-- Step I majorization: at every step `t`, total weight in `F_pre(t)` is at most `σ(F)^t` and
bucket `k` has weight at most `σ(F)^t · τ^{λ k}`. -/
private theorem fPreDims_majorization (dimsF dimsG : List (ℕ × ℕ))
    {lam tau gamma : ℝ} (htau : 1 < tau)
    (hchi_app : (dimsF.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) *
        tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ))).sum ≤
      dimSpectralWeight dimsF) (n t : ℕ) :
    ((fPreDims dimsF dimsG tau gamma n t).map fun q ↦ dimSW q.1).sum ≤
      (dimSpectralWeight dimsF) ^ t ∧
    ∀ k : ℕ, bucketSW (fPreDims dimsF dimsG tau gamma n t) k ≤
      (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ k := by
  have hσF_nonneg : 0 ≤ dimSpectralWeight dimsF :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact Real.sqrt_nonneg _
  have hν_pos : 0 < tau ^ lam := Real.rpow_pos_of_pos (by linarith) lam
  induction t with
  | zero =>
    refine ⟨by simp [fPreDims, dimSW], fun k ↦ ?_⟩
    cases k with
    | zero => simp [fPreDims, bucketSW, dimSW]
    | succ k =>
      have h0 : bucketSW (fPreDims dimsF dimsG tau gamma n 0) (k + 1) = 0 := by
        simp [fPreDims, bucketSW]
      rw [h0, pow_zero, one_mul]
      exact pow_nonneg hν_pos.le _
  | succ t ih =>
    have hpost_tot : (((synthStateDims dimsF dimsG tau gamma n t).1).map fun q ↦ dimSW q.1).sum ≤
        (dimSpectralWeight dimsF) ^ t := by
      cases t with
      | zero => simpa [synthStateDims, fPreDims] using ih.1
      | succ t' =>
        exact (totalSW_filter_le _ _).trans ih.1
    have hpost_bkt : ∀ m : ℕ,
        bucketSW (synthStateDims dimsF dimsG tau gamma n t).1 m ≤
          (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ m := by
      intro m
      cases t with
      | zero => simpa [synthStateDims, fPreDims] using ih.2 m
      | succ t' => exact (bucketSW_filter_le _ _ m).trans (ih.2 m)
    have htot : ((fPreDims dimsF dimsG tau gamma n (t + 1)).map fun q ↦ dimSW q.1).sum ≤
        (dimSpectralWeight dimsF) ^ (t + 1) := by
      rw [fPreDims, totalSW_stepFDims, pow_succ']
      exact mul_le_mul_of_nonneg_left hpost_tot hσF_nonneg
    refine ⟨htot, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, mul_one]
      exact (bucketSW_le_totalSW _ 0).trans htot
    · rw [fPreDims, bucketSW_stepFDims_pos dimsF tau _ hk]
      have hterm : ∀ s ∈ dimsF,
          dimSW s * (if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
              bucketSW (synthStateDims dimsF dimsG tau gamma n t).1
                ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat
            else 0) ≤
          (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ k *
            (dimSW s * tau ^ (lam * (⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ : ℝ))) := by
        intro s _
        set j : ℤ := ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋
        split_ifs with hnonneg
        · have h1 := hpost_bkt ((k : ℤ) + j).toNat
          have hpow : (tau ^ lam) ^ ((k : ℤ) + j).toNat =
              (tau ^ lam) ^ k * tau ^ (lam * (j : ℝ)) := by
            have hcast : (((k : ℤ) + j).toNat : ℝ) = (k : ℝ) + (j : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hnonneg
            rw [← Real.rpow_natCast (tau ^ lam), ← Real.rpow_natCast (tau ^ lam) k,
              ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
              ← Real.rpow_add (by linarith), hcast]
            congr 1; ring
          rw [hpow] at h1
          have hsw : 0 ≤ dimSW s := Real.sqrt_nonneg _
          calc dimSW s * bucketSW (synthStateDims dimsF dimsG tau gamma n t).1 ((k : ℤ) + j).toNat
              ≤ dimSW s * ((dimSpectralWeight dimsF) ^ t *
                  ((tau ^ lam) ^ k * tau ^ (lam * (j : ℝ)))) :=
                mul_le_mul_of_nonneg_left h1 hsw
            _ = (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ k *
                  (dimSW s * tau ^ (lam * (j : ℝ))) := by ring
        · rw [mul_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg hσF_nonneg _) (pow_nonneg hν_pos.le _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos (by linarith) _).le)
      have hsum_le := list_sum_map_le dimsF
        (fun s ↦ dimSW s * (if 0 ≤ (k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ then
          bucketSW (synthStateDims dimsF dimsG tau gamma n t).1
            ((k : ℤ) + ⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋).toNat
          else 0))
        (fun s ↦ (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ k *
          (dimSW s * tau ^ (lam * (⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ : ℝ)))) hterm
      rw [list_sum_map_mul_left] at hsum_le
      calc _ ≤ (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ k *
            (dimsF.map fun s ↦
              dimSW s * tau ^ (lam * (⌊Real.logb tau ((s.1 : ℝ) / s.2)⌋ : ℝ))).sum := hsum_le
        _ ≤ (dimSpectralWeight dimsF) ^ t * (tau ^ lam) ^ k * dimSpectralWeight dimsF :=
            mul_le_mul_of_nonneg_left hchi_app
              (mul_nonneg (pow_nonneg hσF_nonneg _) (pow_nonneg hν_pos.le _))
        _ = (dimSpectralWeight dimsF) ^ (t + 1) * (tau ^ lam) ^ k := by rw [pow_succ]; ring

/-- Invariant for `synthStateDims`: every element has positive dims and satisfies the aspect-ratio
bound, and `F_post` labels are strictly below the migration threshold and at most `d * t`. -/
private theorem synthStateDims_inv {r : ℕ} (hr : 1 ≤ r)
    (dimsF dimsG : List (ℕ × ℕ))
    (hposF : ∀ f ∈ dimsF, 0 < f.1 ∧ 0 < f.2) (hFr : ∀ f ∈ dimsF, f.1 ≤ r ∧ f.2 ≤ r)
    (hposG : ∀ g ∈ dimsG, 0 < g.1 ∧ 0 < g.2) (hGr : ∀ g ∈ dimsG, g.1 ≤ r ∧ g.2 ≤ r)
    (hOneG : ∀ g ∈ dimsG, g.2 ≤ g.1)
    {tau gamma : ℝ} (htau : 1 < tau) (hgamma : 0 < gamma) (n : ℕ) (hn : 1 ≤ n) :
    ∀ t ≤ n,
      (∀ q ∈ (synthStateDims dimsF dimsG tau gamma n t).1,
        (0 < q.1.1 ∧ 0 < q.1.2) ∧ dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2 : ℝ) ∧
        q.2 < synthThresh gamma n t ∧ q.2 ≤ maxJump dimsF tau * t) ∧
      (∀ q ∈ (synthStateDims dimsF dimsG tau gamma n t).2,
        (0 < q.1.1 ∧ 0 < q.1.2) ∧ dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2.toNat : ℝ)) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨fun q hq ↦ ?_, fun _ hq ↦ nomatch hq⟩
    simp only [synthStateDims, List.mem_singleton] at hq
    subst hq
    have hnar : dimNarrowness (1, 1) ≤ (r : ℝ) * tau ^ ((0 : ℕ) : ℝ) := by
      simp only [dimNarrowness, Nat.cast_one, max_self, min_self, div_one, Nat.cast_zero,
        Real.rpow_zero, mul_one]
      exact_mod_cast hr
    have hthr : 0 < synthThresh gamma n 0 := by
      unfold synthThresh
      rw [Nat.sub_zero, Nat.ceil_pos]
      exact mul_pos hgamma (Nat.cast_pos.mpr hn)
    exact ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, hnar, hthr, le_rfl⟩
  | succ t ih =>
    obtain ⟨ihF, ihG⟩ := ih (Nat.le_of_succ_le ht)
    have hfPre : ∀ q ∈ stepFDims dimsF tau (synthStateDims dimsF dimsG tau gamma n t).1,
        (0 < q.1.1 ∧ 0 < q.1.2) ∧ dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2 : ℝ) ∧
        q.2 ≤ maxJump dimsF tau * (t + 1) := by
      intro q hq
      simp only [stepFDims, List.mem_flatMap, List.mem_map] at hq
      obtain ⟨⟨p, m⟩, hpm, f, hf, rfl⟩ := hq
      have hinv := ihF (p, m) hpm
      refine ⟨dimOrient_pos (hposF f hf) hinv.1,
        dimNarrowness_dimOrient_le htau (hposF f hf) (hFr f hf) hinv.1 hinv.2.1, ?_⟩
      have hj := neg_floor_le_maxJump dimsF tau hf
      have hle_m : ((m : ℤ) - ⌊Real.logb tau ((f.1 : ℝ) / f.2)⌋).toNat ≤
          m + maxJump dimsF tau := by omega
      have := hinv.2.2.2
      nlinarith
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [synthStateDims, List.mem_filter, decide_eq_true_eq] at hq
      have hq' := hfPre q hq.1
      exact ⟨hq'.1, hq'.2.1, hq.2, hq'.2.2⟩
    · simp only [synthStateDims, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hq
      rcases hq with hG | ⟨⟨p, m⟩, ⟨hpm, _⟩, rfl⟩
      · exact iterGDims_inv dimsG hposG hGr hOneG htau 1 _ ihG q hG
      · have hq' := hfPre (p, m) hpm
        simpa only [Int.toNat_natCast] using ⟨hq'.1, hq'.2.1⟩

/-- Migration window lemma: for `1 ≤ t ≤ n` and every migrated `(p, m) ∈ migratedDims t`,
`γ (n - t) ≤ m < γ (n - t) + γ + d`, `m ≤ d * n`, and `ρ(p) ≤ r · τ^m`. -/
private theorem migratedDims_props {r : ℕ} (hr : 1 ≤ r)
    (dimsF dimsG : List (ℕ × ℕ))
    (hposF : ∀ f ∈ dimsF, 0 < f.1 ∧ 0 < f.2) (hFr : ∀ f ∈ dimsF, f.1 ≤ r ∧ f.2 ≤ r)
    (hposG : ∀ g ∈ dimsG, 0 < g.1 ∧ 0 < g.2) (hGr : ∀ g ∈ dimsG, g.1 ≤ r ∧ g.2 ≤ r)
    (hOneG : ∀ g ∈ dimsG, g.2 ≤ g.1)
    {tau gamma : ℝ} (htau : 1 < tau) (hgamma : 0 < gamma) {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {q : (ℕ × ℕ) × ℕ} (hq : q ∈ migratedDims dimsF dimsG tau gamma n t) :
    (0 < q.1.1 ∧ 0 < q.1.2) ∧ dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2 : ℝ) ∧
    gamma * ((n - t : ℕ) : ℝ) ≤ (q.2 : ℝ) ∧
    (q.2 : ℝ) < gamma * ((n - t : ℕ) : ℝ) + gamma + (maxJump dimsF tau : ℝ) ∧
    q.2 ≤ maxJump dimsF tau * n := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hinv := (synthStateDims_inv hr dimsF dimsG hposF hFr hposG hGr hOneG htau hgamma n
    (ht1.trans htn) t' (Nat.le_of_succ_le htn)).1
  simp only [migratedDims, fPreDims, List.mem_filter, decide_eq_true_eq, stepFDims,
    List.mem_flatMap, List.mem_map] at hq
  obtain ⟨⟨⟨p, m⟩, hpm, f, hf, rfl⟩, hge⟩ := hq
  have hp_inv := hinv (p, m) hpm
  have hlow : gamma * ((n - (t' + 1) : ℕ) : ℝ) ≤
      (((m : ℤ) - ⌊Real.logb tau ((f.1 : ℝ) / f.2)⌋).toNat : ℝ) :=
    Nat.ceil_le.mp hge
  have hm_lt : (m : ℝ) < gamma * ((n - t' : ℕ) : ℝ) := by
    have hceil_lt := hp_inv.2.2.1
    unfold synthThresh at hceil_lt
    exact (Nat.lt_ceil).mp hceil_lt
  have hj := neg_floor_le_maxJump dimsF tau hf
  have hstep_le : ((m : ℤ) - ⌊Real.logb tau ((f.1 : ℝ) / f.2)⌋).toNat ≤
      m + maxJump dimsF tau := by omega
  have hsub_eq : ((n - t' : ℕ) : ℝ) = ((n - (t' + 1) : ℕ) : ℝ) + 1 := by
    have : n - t' = n - (t' + 1) + 1 := by omega
    exact_mod_cast this
  have hhigh : ((((m : ℤ) - ⌊Real.logb tau ((f.1 : ℝ) / f.2)⌋).toNat : ℕ) : ℝ) <
      gamma * ((n - (t' + 1) : ℕ) : ℝ) + gamma + (maxJump dimsF tau : ℝ) := by
    have hstepR : ((((m : ℤ) - ⌊Real.logb tau ((f.1 : ℝ) / f.2)⌋).toNat : ℕ) : ℝ) ≤
        (m : ℝ) + (maxJump dimsF tau : ℝ) := by exact_mod_cast hstep_le
    rw [hsub_eq] at hm_lt
    linarith
  have hdn : ((m : ℤ) - ⌊Real.logb tau ((f.1 : ℝ) / f.2)⌋).toNat ≤ maxJump dimsF tau * n := by
    have h1 := hp_inv.2.2.2
    have h2 : maxJump dimsF tau * (t' + 1) ≤ maxJump dimsF tau * n :=
      Nat.mul_le_mul_left _ htn
    nlinarith
  exact ⟨dimOrient_pos (hposF f hf) hp_inv.1,
    dimNarrowness_dimOrient_le htau (hposF f hf) (hFr f hf) hp_inv.1 hp_inv.2.1,
    hlow, hhigh, hdn⟩

/-- Decomposition of final `G_acc` complexity into per-step migrated batches. -/
private theorem gAcc_complexity_eq_sum (dimsF dimsG : List (ℕ × ℕ)) (tau gamma : ℝ) (n : ℕ) :
    ∀ k ≤ n,
      ((iterGDims dimsG tau (n - k) (synthStateDims dimsF dimsG tau gamma n k).2).map
        fun q ↦ dimComp q.1).sum =
      ∑ t ∈ Finset.Icc 1 k,
        ((iterGDims dimsG tau (n - t)
          ((migratedDims dimsF dimsG tau gamma n t).map fun q ↦ (q.1, (q.2 : ℤ)))).map
          fun q ↦ dimComp q.1).sum := by
  intro k hk
  induction k with
  | zero =>
    simp [synthStateDims, iterGDims_nil]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ← ih hk_le]
    have h2 : (synthStateDims dimsF dimsG tau gamma n (k + 1)).2 =
        stepGDims dimsG tau (synthStateDims dimsF dimsG tau gamma n k).2 ++
          (migratedDims dimsF dimsG tau gamma n (k + 1)).map fun q ↦ (q.1, (q.2 : ℤ)) := rfl
    rw [h2, iterGDims_append, List.map_append, List.sum_append]
    have hstep : iterGDims dimsG tau (n - (k + 1))
        (stepGDims dimsG tau (synthStateDims dimsF dimsG tau gamma n k).2) =
        iterGDims dimsG tau (n - k) (synthStateDims dimsF dimsG tau gamma n k).2 := by
      rw [iterGDims_stepGDims]
      congr 1
      omega
    rw [hstep, add_comm]

/-- Master complexity bound on `synthStateDims` (Theorem 1 core bound, `main.tex` lines 757–784). -/
theorem synthStateDims_complexity_bound {r : ℕ} (hr : 1 ≤ r)
    (dimsF dimsG : List (ℕ × ℕ))
    (hposF : ∀ f ∈ dimsF, 0 < f.1 ∧ 0 < f.2) (hFr : ∀ f ∈ dimsF, f.1 ≤ r ∧ f.2 ≤ r)
    (hposG : ∀ g ∈ dimsG, 0 < g.1 ∧ 0 < g.2) (hGr : ∀ g ∈ dimsG, g.1 ≤ r ∧ g.2 ≤ r)
    (hOneG : ∀ g ∈ dimsG, g.2 ≤ g.1)
    (hσF_pos : 0 < dimSpectralWeight dimsF)
    (hσle : dimSpectralWeight dimsF ≤ dimSpectralWeight dimsG)
    {lam tau gamma : ℝ} (htau : 1 < tau) (hgamma : 0 < gamma)
    (hchi_app : (dimsF.map fun p ↦
      Real.sqrt ((p.1 : ℝ) * p.2) *
        tau ^ (lam * (⌊Real.logb tau ((p.1 : ℝ) / p.2)⌋ : ℝ))).sum ≤
      dimSpectralWeight dimsF)
    (hpi_pos : 0 < dimPiFun dimsG tau) (hpi_lt1 : dimPiFun dimsG tau < 1)
    (hC0 : (dimSpectralWeight dimsG / dimSpectralWeight dimsF) * tau ^ (lam * gamma) < 1)
    (hC1 : tau ^ (gamma / 2) * dimPiFun dimsG tau ≤ 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (((synthStateDims dimsF dimsG tau gamma n n).2.map fun q ↦ dimComp q.1).sum : ℝ) ≤
        C * (dimSpectralWeight dimsF) ^ n := by
  set σF := dimSpectralWeight dimsF
  set σG := dimSpectralWeight dimsG
  set πG := dimPiFun dimsG tau
  set d := maxJump dimsF tau
  set C0 := (σG / σF) * tau ^ (lam * gamma)
  have hσG_pos : 0 < σG := lt_of_lt_of_le hσF_pos hσle
  have hC0_pos : 0 < C0 := mul_pos (div_pos hσG_pos hσF_pos) (Real.rpow_pos_of_pos (by linarith) _)
  set q0 : ℝ := C0 ^ (1 / gamma)
  have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos hC0_pos _
  have hq0_lt1 : q0 < 1 := Real.rpow_lt_one hC0_pos.le hC0 (div_pos zero_lt_one hgamma)
  have hq0_pow : ∀ m : ℕ, q0 ^ m = (σG / σF) ^ ((m : ℝ) / gamma) * (tau ^ lam) ^ m := by
    intro m
    dsimp [q0, C0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC0_pos.le,
      Real.mul_rpow (div_pos hσG_pos hσF_pos).le (Real.rpow_pos_of_pos (by linarith) _).le]
    congr 1
    · congr 1; ring
    · rw [← Real.rpow_mul (by linarith), ← Real.rpow_natCast (tau ^ lam),
        ← Real.rpow_mul (by linarith)]
      congr 1; field_simp [hgamma.ne']
  set K1 : ℝ := 2 * Real.sqrt r * (1 + πG ^ (-(1 + (d : ℝ) / gamma)))
  have hK1_pos : 0 < K1 := by
    refine mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))) ?_
    linarith [Real.rpow_pos_of_pos hpi_pos (-(1 + (d : ℝ) / gamma))]
  set W : ℕ := Nat.ceil ((d : ℝ) / gamma) + 2
  set C : ℝ := K1 * (W : ℝ) / (1 - q0)
  have hC_pos : 0 < C :=
    div_pos (mul_pos hK1_pos (Nat.cast_pos.mpr (by omega))) (by linarith)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hdecomp := gAcc_complexity_eq_sum dimsF dimsG tau gamma n n le_rfl
  rw [Nat.sub_self, iterGDims] at hdecomp
  rw [hdecomp, Nat.cast_sum]
  -- Step 1: bound each step `t ∈ Icc 1 n` by a sum over `m ∈ Icc 0 (d * n)` filtered by window.
  have hstep_bound : ∀ t ∈ Finset.Icc 1 n,
      (((iterGDims dimsG tau (n - t)
          ((migratedDims dimsF dimsG tau gamma n t).map fun q ↦ (q.1, (q.2 : ℤ)))).map
        fun q ↦ dimComp q.1).sum : ℝ) ≤
      ∑ m ∈ Finset.Icc 0 (d * n),
        if gamma * ((n - t : ℕ) : ℝ) ≤ (m : ℝ) ∧
            (m : ℝ) < gamma * ((n - t : ℕ) : ℝ) + gamma + (d : ℝ) then
          K1 * σF ^ n * q0 ^ m
        else 0 := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    set M := migratedDims dimsF dimsG tau gamma n t
    have hMinv : ∀ q ∈ M.map fun q ↦ (q.1, (q.2 : ℤ)),
        (0 < q.1.1 ∧ 0 < q.1.2) ∧ dimNarrowness q.1 ≤ (r : ℝ) * tau ^ (q.2.toNat : ℝ) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hprop := migratedDims_props hr dimsF dimsG hposF hFr hposG hGr hOneG htau hgamma
        ht.1 ht.2 hp
      simpa only [Int.toNat_natCast] using ⟨hprop.1, hprop.2.1⟩
    have hiter := iterGDims_complexity_le dimsG hposG hGr hOneG htau hσG_pos.ne' (n - t) _ hMinv
    have hM_eq : ((M.map fun q ↦ (q.1, (q.2 : ℤ))).map fun q ↦ dimSW q.1).sum +
        πG ^ (n - t) * ((M.map fun q ↦ (q.1, (q.2 : ℤ))).map
          fun q ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1).sum ≤
        (1 + πG ^ (-(1 + (d : ℝ) / gamma))) * (M.map fun q ↦ dimSW q.1).sum := by
      rw [List.map_map, List.map_map]
      have h1 : (M.map ((fun q : (ℕ × ℕ) × ℤ ↦ dimSW q.1) ∘ fun q ↦ (q.1, (q.2 : ℤ)))) =
          M.map fun q ↦ dimSW q.1 := rfl
      rw [h1]
      have h2 : πG ^ (n - t) * (M.map ((fun q : (ℕ × ℕ) × ℤ ↦ tau ^ ((q.2 : ℝ) / 2) * dimSW q.1) ∘
          fun q ↦ (q.1, (q.2 : ℤ)))).sum ≤
          πG ^ (-(1 + (d : ℝ) / gamma)) * (M.map fun q ↦ dimSW q.1).sum := by
        rw [← list_sum_map_mul_left, ← list_sum_map_mul_left]
        refine list_sum_map_le M _ _ fun q hq ↦ ?_
        have hprop := migratedDims_props hr dimsF dimsG hposF hFr hposG hGr hOneG htau hgamma
          ht.1 ht.2 hq
        have hhigh : (q.2 : ℝ) / gamma - (1 + (d : ℝ) / gamma) < ((n - t : ℕ) : ℝ) := by
          have := hprop.2.2.2.1
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hgamma]
          have : (1 + (d : ℝ) / gamma) * gamma = gamma + (d : ℝ) := by
            field_simp [hgamma.ne']
          linarith
        have hpi_pow : πG ^ (n - t) ≤
            πG ^ (-(1 + (d : ℝ) / gamma)) * πG ^ ((q.2 : ℝ) / gamma) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpi_pos]
          exact Real.rpow_le_rpow_of_exponent_ge hpi_pos hpi_lt1.le (by linarith)
        have hC1_m : tau ^ ((q.2 : ℝ) / 2) * πG ^ ((q.2 : ℝ) / gamma) ≤ 1 := by
          have heq : tau ^ ((q.2 : ℝ) / 2) * πG ^ ((q.2 : ℝ) / gamma) =
              (tau ^ (gamma / 2) * πG) ^ ((q.2 : ℝ) / gamma) := by
            rw [Real.mul_rpow (Real.rpow_pos_of_pos (by linarith) _).le hpi_pos.le,
              ← Real.rpow_mul (by linarith)]
            congr 2
            field_simp [hgamma.ne']
          rw [heq]
          exact Real.rpow_le_one
            (mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le hpi_pos.le)
            hC1 (div_nonneg (Nat.cast_nonneg _) hgamma.le)
        have hsw : 0 ≤ dimSW q.1 := Real.sqrt_nonneg _
        have htau_pos : 0 < tau ^ ((q.2 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
        have hpi_mul : πG ^ (n - t) * tau ^ ((q.2 : ℝ) / 2) ≤
            πG ^ (-(1 + (d : ℝ) / gamma)) := by
          calc πG ^ (n - t) * tau ^ ((q.2 : ℝ) / 2)
              ≤ (πG ^ (-(1 + (d : ℝ) / gamma)) * πG ^ ((q.2 : ℝ) / gamma)) *
                  tau ^ ((q.2 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hpi_pow htau_pos.le
            _ = πG ^ (-(1 + (d : ℝ) / gamma)) *
                  (tau ^ ((q.2 : ℝ) / 2) * πG ^ ((q.2 : ℝ) / gamma)) := by ring
            _ ≤ πG ^ (-(1 + (d : ℝ) / gamma)) * 1 :=
                mul_le_mul_of_nonneg_left hC1_m (Real.rpow_pos_of_pos hpi_pos _).le
            _ = πG ^ (-(1 + (d : ℝ) / gamma)) := mul_one _
        simp only [Function.comp_apply, Int.cast_natCast]
        calc πG ^ (n - t) * (tau ^ ((q.2 : ℝ) / 2) * dimSW q.1)
            = (πG ^ (n - t) * tau ^ ((q.2 : ℝ) / 2)) * dimSW q.1 := by ring
          _ ≤ πG ^ (-(1 + (d : ℝ) / gamma)) * dimSW q.1 :=
              mul_le_mul_of_nonneg_right hpi_mul hsw
      linarith
    have hM_buckets : (M.map fun q ↦ dimSW q.1).sum =
        ∑ m ∈ Finset.Icc 0 (d * n), bucketSW M m :=
      list_sum_eq_sum_bucketSW M (d * n) fun q hq ↦
        Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          (migratedDims_props hr dimsF dimsG hposF hFr hposG hGr hOneG htau hgamma
            ht.1 ht.2 hq).2.2.2.2⟩
    have hiter' : (((iterGDims dimsG tau (n - t)
          (M.map fun q ↦ (q.1, (q.2 : ℤ)))).map fun q ↦ dimComp q.1).sum : ℝ) ≤
        K1 * σG ^ (n - t) * ∑ m ∈ Finset.Icc 0 (d * n), bucketSW M m := by
      have h2r : 0 ≤ 2 * Real.sqrt r * σG ^ (n - t) := by positivity
      calc _ ≤ 2 * Real.sqrt r * σG ^ (n - t) *
            ((1 + πG ^ (-(1 + (d : ℝ) / gamma))) * (M.map fun q ↦ dimSW q.1).sum) :=
          hiter.trans (mul_le_mul_of_nonneg_left hM_eq h2r)
        _ = K1 * σG ^ (n - t) * ∑ m ∈ Finset.Icc 0 (d * n), bucketSW M m := by
          rw [hM_buckets]; dsimp [K1]; ring
    refine hiter'.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hwin : gamma * ((n - t : ℕ) : ℝ) ≤ (m : ℝ) ∧
        (m : ℝ) < gamma * ((n - t : ℕ) : ℝ) + gamma + (d : ℝ)
    · simp only [hwin]
      have hbkt_le : bucketSW M m ≤ σF ^ t * (tau ^ lam) ^ m :=
        (bucketSW_filter_le _ _ m).trans
          ((fPreDims_majorization dimsF dimsG htau hchi_app n t).2 m)
      have hnt_le : ((n - t : ℕ) : ℝ) ≤ (m : ℝ) / gamma :=
        (le_div_iff₀ hgamma).mpr (by linarith [hwin.1])
      have hratio_ge1 : 1 ≤ σG / σF := (one_le_div hσF_pos).mpr hσle
      have hpow_le : (σG / σF) ^ (n - t) ≤ (σG / σF) ^ ((m : ℝ) / gamma) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hnt_le
      have hσ_split : σG ^ (n - t) * σF ^ t = σF ^ n * (σG / σF) ^ (n - t) := by
        rw [div_pow]
        have hadd : n - t + t = n := Nat.sub_add_cancel ht.2
        have hne : σF ^ (n - t) ≠ 0 := pow_ne_zero _ hσF_pos.ne'
        calc σG ^ (n - t) * σF ^ t
            = σF ^ (n - t) * σF ^ t * (σG ^ (n - t) / σF ^ (n - t)) := by field_simp [hne]
          _ = σF ^ (n - t + t) * (σG ^ (n - t) / σF ^ (n - t)) := by rw [← pow_add]
          _ = σF ^ n * (σG ^ (n - t) / σF ^ (n - t)) := by rw [hadd]
      calc K1 * σG ^ (n - t) * bucketSW M m
          ≤ K1 * σG ^ (n - t) * (σF ^ t * (tau ^ lam) ^ m) :=
            mul_le_mul_of_nonneg_left hbkt_le (mul_nonneg hK1_pos.le (pow_nonneg hσG_pos.le _))
        _ = K1 * (σG ^ (n - t) * σF ^ t) * (tau ^ lam) ^ m := by ring
        _ = K1 * σF ^ n * ((σG / σF) ^ (n - t) * (tau ^ lam) ^ m) := by rw [hσ_split]; ring
        _ ≤ K1 * σF ^ n * ((σG / σF) ^ ((m : ℝ) / gamma) * (tau ^ lam) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le
                (pow_nonneg (Real.rpow_pos_of_pos (by linarith) _).le _))
              (mul_nonneg hK1_pos.le (pow_nonneg hσF_pos.le _))
        _ = K1 * σF ^ n * q0 ^ m := by rw [← hq0_pow m]
    · simp only [hwin, ↓reduceIte]
      have hzero : bucketSW M m = 0 := by
        unfold bucketSW
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_filter, beq_iff_eq] at hq
        have hprop := migratedDims_props hr dimsF dimsG hposF hFr hposG hGr hOneG htau hgamma
          ht.1 ht.2 hq.1
        rw [hq.2] at hprop
        exact absurd ⟨hprop.2.2.1, hprop.2.2.2.1⟩ hwin
      rw [hzero, mul_zero]
  -- Step 2: swap sums, count window hits `≤ W`, and sum the geometric series.
  have hswap : (∑ t ∈ Finset.Icc 1 n,
      ∑ m ∈ Finset.Icc 0 (d * n),
        if gamma * ((n - t : ℕ) : ℝ) ≤ (m : ℝ) ∧
            (m : ℝ) < gamma * ((n - t : ℕ) : ℝ) + gamma + (d : ℝ) then
          K1 * σF ^ n * q0 ^ m
        else 0) ≤
      ∑ m ∈ Finset.Icc 0 (d * n), (W : ℝ) * (K1 * σF ^ n * q0 ^ m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (mul_nonneg hK1_pos.le (pow_nonneg hσF_pos.le _)) (pow_nonneg hq0_pos.le _))
    set S_m := (Finset.Icc 1 n).filter fun t ↦
      gamma * ((n - t : ℕ) : ℝ) ≤ (m : ℝ) ∧
        (m : ℝ) < gamma * ((n - t : ℕ) : ℝ) + gamma + (d : ℝ)
    suffices hcard : S_m.card ≤ W by exact_mod_cast hcard
    by_cases hne : S_m.Nonempty
    · obtain ⟨t_min, ht_min⟩ := S_m.exists_min_image id hne
      have hsub : S_m ⊆ Finset.Icc t_min (t_min + (Nat.ceil ((d : ℝ) / gamma) + 1)) := by
        intro t ht
        rw [Finset.mem_Icc]
        refine ⟨ht_min.2 t ht, ?_⟩
        have ht_mem := (Finset.mem_filter.mp ht)
        have htm_mem := (Finset.mem_filter.mp ht_min.1)
        have ht_le : t ≤ n := (Finset.mem_Icc.mp ht_mem.1).2
        have htm_le : t_min ≤ n := (Finset.mem_Icc.mp htm_mem.1).2
        have htm_le_t : t_min ≤ t := ht_min.2 t ht
        have hdiff : gamma * ((t - t_min : ℕ) : ℝ) < gamma + (d : ℝ) := by
          have hsub_eq : ((n - t_min : ℕ) : ℝ) - ((n - t : ℕ) : ℝ) = ((t - t_min : ℕ) : ℝ) := by
            have : (n - t_min : ℕ) = (n - t) + (t - t_min) := by omega
            have hR : ((n - t_min : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) + ((t - t_min : ℕ) : ℝ) := by
              exact_mod_cast this
            linarith
          have hmul_sub : gamma * ((n - t_min : ℕ) : ℝ) - gamma * ((n - t : ℕ) : ℝ) =
              gamma * ((t - t_min : ℕ) : ℝ) := by
            rw [← mul_sub, hsub_eq]
          have h1 := htm_mem.2.1
          have h2 := ht_mem.2.2
          linarith
        have hlt_div : ((t - t_min : ℕ) : ℝ) < 1 + (d : ℝ) / gamma := by
          have hmul : ((t - t_min : ℕ) : ℝ) * gamma < (1 + (d : ℝ) / gamma) * gamma := by
            have : (1 + (d : ℝ) / gamma) * gamma = gamma + (d : ℝ) := by
              field_simp [hgamma.ne']
            linarith
          exact lt_of_mul_lt_mul_right hmul hgamma.le
        have hceil : (d : ℝ) / gamma ≤ (Nat.ceil ((d : ℝ) / gamma) : ℝ) := Nat.le_ceil _
        have hnat_lt : ((t - t_min : ℕ) : ℝ) < ((Nat.ceil ((d : ℝ) / gamma) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hnat : t - t_min < Nat.ceil ((d : ℝ) / gamma) + 1 := by exact_mod_cast hnat_lt
        omega
      calc S_m.card
          ≤ (Finset.Icc t_min (t_min + (Nat.ceil ((d : ℝ) / gamma) + 1))).card :=
            Finset.card_le_card hsub
        _ = Nat.ceil ((d : ℝ) / gamma) + 2 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hgeom : ∑ m ∈ Finset.Icc 0 (d * n), q0 ^ m ≤ 1 / (1 - q0) := by
    have hIco : Finset.Icc 0 (d * n) = Finset.range (d * n + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIco, geom_sum_eq hq0_lt1.ne]
    have hneg : 0 ≤ q0 ^ (d * n + 1) := pow_nonneg hq0_pos.le _
    rw [show (q0 ^ (d * n + 1) - 1) / (q0 - 1) = (1 - q0 ^ (d * n + 1)) / (1 - q0) by
      have h1 : q0 - 1 = -(1 - q0) := by ring
      have h2 : q0 ^ (d * n + 1) - 1 = -(1 - q0 ^ (d * n + 1)) := by ring
      rw [h1, h2, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc _ ≤ ∑ t ∈ Finset.Icc 1 n,
          ∑ m ∈ Finset.Icc 0 (d * n),
            if gamma * ((n - t : ℕ) : ℝ) ≤ (m : ℝ) ∧
                (m : ℝ) < gamma * ((n - t : ℕ) : ℝ) + gamma + (d : ℝ) then
              K1 * σF ^ n * q0 ^ m
            else 0 := Finset.sum_le_sum hstep_bound
    _ ≤ ∑ m ∈ Finset.Icc 0 (d * n), (W : ℝ) * (K1 * σF ^ n * q0 ^ m) := hswap
    _ = K1 * (W : ℝ) * σF ^ n * ∑ m ∈ Finset.Icc 0 (d * n), q0 ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ K1 * (W : ℝ) * σF ^ n * (1 / (1 - q0)) :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (mul_nonneg hK1_pos.le (Nat.cast_nonneg _)) (pow_nonneg hσF_pos.le _))
    _ = C * σF ^ n := by dsimp [C]; ring

end Papers.arxiv_2212_01776
