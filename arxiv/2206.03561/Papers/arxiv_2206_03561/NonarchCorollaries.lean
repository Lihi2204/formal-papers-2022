module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.NonarchStability
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Section 4 Stability Corollaries in Non-Archimedean Fields (`arXiv:2206.03561`)

This module formalizes repaired versions of `Corollaries 5–9` (`main.tex` lines 340–413) from
Section 4 of Idir Sadani, *"Stability of a new generalized reciprocal type functional equation"*
(`arXiv:2206.03561`), both for general `l ≥ 1` and in root-free `l = 2` (`root = id`) form,
together with concrete non-vacuity witnesses in $\mathbb{Q}_3$.

## Main declarations

- `Papers.arxiv_2206_03561.nonarch_stability_cor5_repaired`,
  `Papers.arxiv_2206_03561.nonarch_stability_cor5_repaired_two`:
  repaired constant-error stability (`Corollary 5`, `main.tex` lines 340–342) under `‖(3 : B)‖ < 1`
  via forward iteration, giving `‖f x - g x‖ ≤ ‖(3 : B) ^ l‖ * μ`.
- `Papers.arxiv_2206_03561.nonarch_stability_cor6_repaired`,
  `Papers.arxiv_2206_03561.nonarch_stability_cor6_repaired_two`:
  repaired homogeneous sum-of-powers stability (`Corollary 6`, `main.tex` lines 345–352) under the
  contraction dichotomy `1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a` vs.
  `‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a < 1` with real multiplicity `2`.
- `Papers.arxiv_2206_03561.nonarch_stability_cor7_repaired`,
  `Papers.arxiv_2206_03561.nonarch_stability_cor7_repaired_two`:
  repaired product-of-powers stability (`Corollary 7`, `main.tex` lines 355–361) with exponent
  `p + q`.
- `Papers.arxiv_2206_03561.nonarch_stability_cor8_repaired`,
  `Papers.arxiv_2206_03561.nonarch_stability_cor8_repaired_two`:
  repaired mixed homogeneous stability (`Corollary 8`, `main.tex` lines 366–377) with real
  multiplicity `3`.
- `Papers.arxiv_2206_03561.nonarch_stability_cor9_repaired`,
  `Papers.arxiv_2206_03561.nonarch_stability_cor9_repaired_two`:
  repaired submultiplicative control stability (`Corollary 9`, `main.tex` lines 383–395) with
  submultiplicativity restricted to `t > 0`.
- `Papers.arxiv_2206_03561.nonarch_stability_cor5_padic3_witness`,
  `Papers.arxiv_2206_03561.nonarch_stability_cor9_padic3_witness`:
  non-vacuity witnesses instantiating `nonarch_stability_cor5_repaired` and
  `nonarch_stability_cor9_repaired` in $\mathbb{Q}_3$ (`l = 1`, `root = id`).

## Source correspondence

- `main.tex` (`arXiv:2206.03561`), Section 4:
  - `Corollary 5` (lines 340–342): `nonarch_stability_cor5_repaired`,
    `nonarch_stability_cor5_repaired_two`, `nonarch_stability_cor5_padic3_witness`.
  - `Corollary 6` (lines 345–352): `nonarch_stability_cor6_repaired`,
    `nonarch_stability_cor6_repaired_two`.
  - `Corollary 7` (lines 355–361): `nonarch_stability_cor7_repaired`,
    `nonarch_stability_cor7_repaired_two`.
  - `Corollary 8` (lines 366–377): `nonarch_stability_cor8_repaired`,
    `nonarch_stability_cor8_repaired_two`.
  - `Corollary 9` (lines 383–395): `nonarch_stability_cor9_repaired`,
    `nonarch_stability_cor9_repaired_two`, `nonarch_stability_cor9_padic3_witness`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md` (Items 5–8) for full details
on the non-Archimedean contraction, real-multiplicity, and `t > 0` submultiplicativity repairs.
-/

public section

namespace Papers.arxiv_2206_03561

/-! ### Constant-Error Forward Supremum and Corollary 5 -/

private theorem nonarch_const_fwd_data {B : Type*} [NormedField B]
    (h3_lt : ‖(3 : B)‖ < 1) {l : ℕ} (hl : 0 < l) {μ : ℝ} (hμ : 0 ≤ μ) :
    Filter.Tendsto (fun m : ℕ ↦ ‖(3 : B) ^ (l * (m + 1))‖ * μ) Filter.atTop (nhds 0) ∧
      (⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ * μ) = ‖(3 : B) ^ l‖ * μ := by
  set r : ℝ := ‖(3 : B) ^ l‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_lt : r < 1 := by
    rw [show r = ‖(3 : B)‖ ^ l by simp [r]]
    exact pow_lt_one₀ (norm_nonneg _) h3_lt hl.ne'
  have hterm : ∀ m : ℕ, ‖(3 : B) ^ (l * (m + 1))‖ * μ = (r * μ) * r ^ m := by
    intro m
    rw [norm_three_pow_step B l m]
    dsimp only [r]
    ring
  have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖(3 : B) ^ (l * (m + 1))‖ * μ)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (r * μ) * r ^ m)
        Filter.atTop (nhds ((r * μ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
    rw [mul_zero] at h1
    simpa only [hterm] using h1
  have hle : ∀ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ * μ ≤ r * μ := by
    intro k
    rw [hterm k]
    have hk : r ^ k ≤ 1 := pow_le_one₀ hr_nonneg hr_lt.le
    calc
      (r * μ) * r ^ k ≤ (r * μ) * 1 :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg hr_nonneg hμ)
      _ = r * μ := mul_one _
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖(3 : B) ^ (l * (k + 1))‖ * μ) :=
    ⟨r * μ, Set.forall_mem_range.mpr hle⟩
  have hsup : (⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ * μ) = r * μ := by
    refine le_antisymm (ciSup_le hle) ?_
    have h0 : ‖(3 : B) ^ (l * (0 + 1))‖ * μ = r * μ := by simp [r]
    exact h0 ▸ le_ciSup hbdd 0
  exact ⟨hlim, hsup⟩

/-- Repaired Section 4 `Corollary 5` (`main.tex` lines 340–342) for general `l ≥ 1`: when
`‖(3 : B)‖ < 1`, forward iteration yields a unique scaling-compatible reciprocal solution `g`
satisfying `‖f x - g x‖ ≤ ‖(3 : B) ^ l‖ * μ`. -/
theorem nonarch_stability_cor5_repaired {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (h3_lt : ‖(3 : B)‖ < 1)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : Continuous root)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ μ) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤ ‖(3 : B) ^ l‖ * μ) := by
  obtain ⟨hlim, hsup⟩ := nonarch_const_fwd_data h3_lt hl hμ
  obtain ⟨g, _, hg_rec, hg_sc, hg_bnd, hg_uniq⟩ :=
    nonarch_stability_forward h3A h3B hl root (fun _ _ ↦ μ) (fun _ _ ↦ hμ)
      (fun _ _ ↦ hlim) f hf_ne hroot_f (fun _ _ ↦ hroot_cont.continuousAt) hroot_scale hf
  refine ⟨g, ⟨hg_rec, hg_sc, fun x ↦ ?_⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦
    hg_uniq g' hg'1 hg'2 fun x ↦ ?_⟩
  · simpa only [hsup] using hg_bnd x
  · simpa only [hsup] using hg'3 x

/-- Root-free specialization of repaired Section 4 `Corollary 5` (`main.tex` lines 340–342)
for `l = 2` and `root = id`. -/
theorem nonarch_stability_cor5_repaired_two {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (h3_lt : ‖(3 : B)‖ < 1)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ μ) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch 2 id g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤ ‖(3 : B) ^ 2‖ * μ) := by
  obtain ⟨hlim, hsup⟩ := nonarch_const_fwd_data h3_lt (by norm_num : 0 < 2) hμ
  obtain ⟨g, _, hg_rec, hg_sc, hg_bnd, hg_uniq⟩ :=
    nonarch_stability_forward_two h3A h3B (fun _ _ ↦ μ) (fun _ _ ↦ hμ)
      (fun _ _ ↦ hlim) f hf_ne hf
  refine ⟨g, ⟨hg_rec, hg_sc, fun x ↦ ?_⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦
    hg_uniq g' hg'1 hg'2 fun x ↦ ?_⟩
  · simpa only [hsup] using hg_bnd x
  · simpa only [hsup] using hg'3 x

/-! ### Homogeneous Control Helpers and Corollaries 6–8 -/

private theorem nonarch_homog_bwd_data {A B : Type*} [NormedField A] [NormedField B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0) (l : ℕ) {a M : ℝ} (hM : 0 ≤ M)
    (hgt : 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a)
    (G : Aˣ → Aˣ → ℝ)
    (hG_inv : ∀ (m : ℕ) (x y : Aˣ),
      G ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x) ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y) =
        (‖(3 : A)‖ ^ a)⁻¹ ^ m * G x y)
    (hG_diag : ∀ x : Aˣ, G x x = M * ‖(x : A)‖ ^ a) :
    (∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0)) ∧
    (∀ x : Aˣ,
      (⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) =
        (M / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a) := by
  set u3 : Aˣ := Units.mk0 (3 : A) h3A
  set p : ℝ := ‖(3 : A)‖ ^ a
  set q : ℝ := ‖(3 : B) ^ l‖
  set r : ℝ := q⁻¹ * p⁻¹
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (norm_pos_iff.mpr h3A) a
  have hq_pos : 0 < q := norm_pos_iff.mpr (pow_ne_zero l h3B)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have hr_eq : r = (q * p)⁻¹ := by simp only [r, mul_inv, mul_comm]
    rw [hr_eq]
    exact inv_lt_one_of_one_lt₀ hgt
  have hterm : ∀ (m : ℕ) (x y : Aˣ),
      ‖(1 : B) / (3 : B) ^ l‖ ^ m * G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y) =
        (p⁻¹ * G x y) * r ^ m := by
    intro m x y
    rw [hG_inv (m + 1) x y, pow_succ']
    have hnorm : ‖(1 : B) / (3 : B) ^ l‖ = q⁻¹ := by simp only [q, one_div, norm_inv]
    rw [hnorm]
    dsimp only [r, p]
    rw [mul_pow]
    ring
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : Filter.Tendsto (fun m : ℕ ↦ (p⁻¹ * G x y) * r ^ m)
        Filter.atTop (nhds ((p⁻¹ * G x y) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
    rw [mul_zero] at h1
    simpa only [hterm _ x y] using h1
  · have hdiag0 : p⁻¹ * G x x = (M / p) * ‖(x : A)‖ ^ a := by
      rw [hG_diag x]
      ring
    have hle : ∀ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x) ≤ (M / p) * ‖(x : A)‖ ^ a := by
      intro k
      rw [hterm k x x, hdiag0]
      have hk : r ^ k ≤ 1 := pow_le_one₀ hr_nonneg hr_lt.le
      have hc : 0 ≤ (M / p) * ‖(x : A)‖ ^ a :=
        mul_nonneg (div_nonneg hM hp_pos.le) (Real.rpow_nonneg (norm_nonneg _) a)
      calc
        (M / p) * ‖(x : A)‖ ^ a * r ^ k ≤ (M / p) * ‖(x : A)‖ ^ a * 1 :=
          mul_le_mul_of_nonneg_left hk hc
        _ = (M / p) * ‖(x : A)‖ ^ a := mul_one _
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ k *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x)) :=
      ⟨(M / p) * ‖(x : A)‖ ^ a, Set.forall_mem_range.mpr hle⟩
    refine le_antisymm (ciSup_le hle) ?_
    have h0 : ‖(1 : B) / (3 : B) ^ l‖ ^ 0 * G (u3⁻¹ ^ (0 + 1) * x) (u3⁻¹ ^ (0 + 1) * x) =
        (M / p) * ‖(x : A)‖ ^ a := by
      rw [hterm 0 x x, hdiag0, pow_zero, mul_one]
    exact h0 ▸ le_ciSup hbdd 0

private theorem nonarch_homog_fwd_data {A B : Type*} [NormedField A] [NormedField B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0) (l : ℕ) {a M : ℝ} (hM : 0 ≤ M)
    (hlt : ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a < 1)
    (G : Aˣ → Aˣ → ℝ)
    (hG_fwd : ∀ (m : ℕ) (x y : Aˣ),
      G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y) =
        (‖(3 : A)‖ ^ a) ^ m * G x y)
    (hG_diag : ∀ x : Aˣ, G x x = M * ‖(x : A)‖ ^ a) :
    (∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(3 : B) ^ (l * (m + 1))‖ *
        G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y))
      Filter.atTop (nhds 0)) ∧
    (∀ x : Aˣ,
      (⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
        G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) =
        M * ‖(3 : B) ^ l‖ * ‖(x : A)‖ ^ a) := by
  set u3 : Aˣ := Units.mk0 (3 : A) h3A
  set p : ℝ := ‖(3 : A)‖ ^ a
  set q : ℝ := ‖(3 : B) ^ l‖
  set r : ℝ := q * p
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (norm_pos_iff.mpr h3A) a
  have hq_pos : 0 < q := norm_pos_iff.mpr (pow_ne_zero l h3B)
  have hr_nonneg : 0 ≤ r := by positivity
  have hterm : ∀ (m : ℕ) (x y : Aˣ),
      ‖(3 : B) ^ (l * (m + 1))‖ * G (u3 ^ m * x) (u3 ^ m * y) = (q * G x y) * r ^ m := by
    intro m x y
    rw [norm_three_pow_step B l m, hG_fwd m x y]
    dsimp only [r, q, p]
    rw [mul_pow]
    ring
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : Filter.Tendsto (fun m : ℕ ↦ (q * G x y) * r ^ m)
        Filter.atTop (nhds ((q * G x y) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hlt)
    rw [mul_zero] at h1
    simpa only [hterm _ x y] using h1
  · have hdiag0 : q * G x x = M * q * ‖(x : A)‖ ^ a := by
      rw [hG_diag x]
      ring
    have hle : ∀ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
        G (u3 ^ k * x) (u3 ^ k * x) ≤ M * q * ‖(x : A)‖ ^ a := by
      intro k
      rw [hterm k x x, hdiag0]
      have hk : r ^ k ≤ 1 := pow_le_one₀ hr_nonneg hlt.le
      have hc : 0 ≤ M * q * ‖(x : A)‖ ^ a :=
        mul_nonneg (mul_nonneg hM hq_pos.le) (Real.rpow_nonneg (norm_nonneg _) a)
      calc
        M * q * ‖(x : A)‖ ^ a * r ^ k ≤ M * q * ‖(x : A)‖ ^ a * 1 :=
          mul_le_mul_of_nonneg_left hk hc
        _ = M * q * ‖(x : A)‖ ^ a := mul_one _
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖(3 : B) ^ (l * (k + 1))‖ *
        G (u3 ^ k * x) (u3 ^ k * x)) :=
      ⟨M * q * ‖(x : A)‖ ^ a, Set.forall_mem_range.mpr hle⟩
    refine le_antisymm (ciSup_le hle) ?_
    have h0 : ‖(3 : B) ^ (l * (0 + 1))‖ * G (u3 ^ 0 * x) (u3 ^ 0 * x) =
        M * q * ‖(x : A)‖ ^ a := by
      rw [hterm 0 x x, hdiag0, pow_zero, mul_one]
    exact h0 ▸ le_ciSup hbdd 0

private theorem nonarch_homog_core {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0) (l : ℕ) (root : B → B)
    {a M : ℝ} (hM : 0 ≤ M)
    (ha : 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a < 1)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_inv : ∀ (m : ℕ) (x y : Aˣ),
      G ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x) ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y) =
        (‖(3 : A)‖ ^ a)⁻¹ ^ m * G x y)
    (hG_fwd : ∀ (m : ℕ) (x y : Aˣ),
      G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y) =
        (‖(3 : A)‖ ^ a) ^ m * G x y)
    (hG_diag : ∀ x : Aˣ, G x x = M * ‖(x : A)‖ ^ a)
    (f : Aˣ → B)
    (hbwd : (∀ x y : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
        Filter.atTop (nhds 0)) →
      ∃ g : Aˣ → B,
        IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k *
            G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
              ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
        (∀ g' : Aˣ → B,
          IsReciprocalEqNonarch l root g' →
          (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g' x) →
          (∀ x : Aˣ, ‖f x - g' x‖ ≤
            ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
              G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
                ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) →
          g' = g))
    (hfwd : (∀ x y : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ‖(3 : B) ^ (l * (m + 1))‖ *
          G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y))
        Filter.atTop (nhds 0)) →
      ∃ g : Aˣ → B,
        IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
            G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) ∧
        (∀ g' : Aˣ → B,
          IsReciprocalEqNonarch l root g' →
          (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g' x) →
          (∀ x : Aˣ, ‖f x - g' x‖ ≤
            ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
              G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) →
          g' = g)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a then
            (M / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            M * ‖(3 : B) ^ l‖ * ‖(x : A)‖ ^ a) := by
  rcases ha with hgt | hlt
  · obtain ⟨hG_lim, hsup⟩ := nonarch_homog_bwd_data h3A h3B l hM hgt G hG_inv hG_diag
    obtain ⟨g, hg_rec, hg_sc, hg_bnd, hg_uniq⟩ := hbwd hG_lim
    refine ⟨g, ⟨hg_rec, hg_sc, fun x ↦ ?_⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦
      hg_uniq g' hg'1 hg'2 fun x ↦ ?_⟩
    · rw [ite_eq_left hgt, ← hsup x]; exact hg_bnd x
    · have h1 := hg'3 x
      rw [ite_eq_left hgt, ← hsup x] at h1
      exact h1.trans (iSup_le_shift_one h3B l _ (fun k ↦ hG_nonneg _ _) (hG_lim x x))
  · have hnot_gt : ¬ 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a := not_lt.mpr hlt.le
    obtain ⟨hG_lim, hsup⟩ := nonarch_homog_fwd_data h3A h3B l hM hlt G hG_fwd hG_diag
    obtain ⟨g, hg_rec, hg_sc, hg_bnd, hg_uniq⟩ := hfwd hG_lim
    refine ⟨g, ⟨hg_rec, hg_sc, fun x ↦ ?_⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦
      hg_uniq g' hg'1 hg'2 fun x ↦ ?_⟩
    · rw [ite_eq_right hnot_gt, ← hsup x]; exact hg_bnd x
    · have h1 := hg'3 x
      rw [ite_eq_right hnot_gt, ← hsup x] at h1
      exact h1

/-- Shared homogeneous-kernel stability theorem for general `l ≥ 1` (`Corollaries 6–8`). -/
private theorem nonarch_stability_homog {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    {a M : ℝ} (hM : 0 ≤ M)
    (ha : 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a < 1)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_inv : ∀ (m : ℕ) (x y : Aˣ),
      G ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x) ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y) =
        (‖(3 : A)‖ ^ a)⁻¹ ^ m * G x y)
    (hG_fwd : ∀ (m : ℕ) (x y : Aˣ),
      G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y) =
        (‖(3 : A)‖ ^ a) ^ m * G x y)
    (hG_diag : ∀ x : Aˣ, G x x = M * ‖(x : A)‖ ^ a)
    (f : Aˣ → B) (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : Continuous root)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ G x y) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a then
            (M / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            M * ‖(3 : B) ^ l‖ * ‖(x : A)‖ ^ a) :=
  nonarch_homog_core h3A h3B l root hM ha G hG_nonneg hG_inv hG_fwd hG_diag f
    (fun hG_lim ↦ by
      obtain ⟨g, _, h1, h2, h3, _, h4⟩ :=
        nonarch_stability_general h3A h3B hl root G hG_nonneg hG_lim f hf_ne hroot_f
          (fun _ _ ↦ hroot_cont.continuousAt) hroot_scale hf
      exact ⟨g, h1, h2, h3, h4⟩)
    (fun hG_lim ↦ by
      obtain ⟨g, _, h1, h2, h3, h4⟩ :=
        nonarch_stability_forward h3A h3B hl root G hG_nonneg hG_lim f hf_ne hroot_f
          (fun _ _ ↦ hroot_cont.continuousAt) hroot_scale hf
      exact ⟨g, h1, h2, h3, h4⟩)

/-- Root-free homogeneous-kernel stability theorem for `l = 2` and `root = id`
(`Corollaries 6–8`). -/
private theorem nonarch_stability_homog_two {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {a M : ℝ} (hM : 0 ≤ M)
    (ha : 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a < 1)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_inv : ∀ (m : ℕ) (x y : Aˣ),
      G ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x) ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y) =
        (‖(3 : A)‖ ^ a)⁻¹ ^ m * G x y)
    (hG_fwd : ∀ (m : ℕ) (x y : Aˣ),
      G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y) =
        (‖(3 : A)‖ ^ a) ^ m * G x y)
    (hG_diag : ∀ x : Aˣ, G x x = M * ‖(x : A)‖ ^ a)
    (f : Aˣ → B) (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch 2 id g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a then
            (M / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            M * ‖(3 : B) ^ 2‖ * ‖(x : A)‖ ^ a) :=
  nonarch_homog_core h3A h3B 2 id hM ha G hG_nonneg hG_inv hG_fwd hG_diag f
    (fun hG_lim ↦ by
      obtain ⟨g, _, h1, h2, h3, _, h4⟩ :=
        nonarch_stability_general_two h3A h3B G hG_nonneg hG_lim f hf_ne hf
      exact ⟨g, h1, h2, h3, h4⟩)
    (fun hG_lim ↦ by
      obtain ⟨g, _, h1, h2, h3, h4⟩ :=
        nonarch_stability_forward_two h3A h3B G hG_nonneg hG_lim f hf_ne hf
      exact ⟨g, h1, h2, h3, h4⟩)

private theorem cor6_kernel_scale {A : Type*} [NormedField A] (h3A : (3 : A) ≠ 0) (μ a : ℝ) :
    (∀ (m : ℕ) (x y : Aˣ),
      μ * (‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x : Aˣ) : A)‖ ^ a +
        ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y : Aˣ) : A)‖ ^ a) =
        (‖(3 : A)‖ ^ a)⁻¹ ^ m * (μ * (‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))) ∧
    (∀ (m : ℕ) (x y : Aˣ),
      μ * (‖((Units.mk0 (3 : A) h3A ^ m * x : Aˣ) : A)‖ ^ a +
        ‖((Units.mk0 (3 : A) h3A ^ m * y : Aˣ) : A)‖ ^ a) =
        (‖(3 : A)‖ ^ a) ^ m * (μ * (‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))) := by
  refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_⟩
  · rw [norm_inv_three_mul_rpow h3A m a x, norm_inv_three_mul_rpow h3A m a y]
    ring
  · rw [norm_three_mul_rpow h3A m a x, norm_three_mul_rpow h3A m a y]
    ring

/-- Repaired Section 4 `Corollary 6` (`main.tex` lines 345–352) for general `l ≥ 1`. -/
theorem nonarch_stability_cor6_repaired {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (μ a : ℝ) (hμ : 0 ≤ μ)
    (ha : 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a < 1)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : Continuous root)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ μ * (‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a then
            (2 * μ / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            2 * μ * ‖(3 : B) ^ l‖ * ‖(x : A)‖ ^ a) := by
  obtain ⟨hinv, hfwd⟩ := cor6_kernel_scale h3A μ a
  exact nonarch_stability_homog h3A h3B hl root (by positivity : 0 ≤ 2 * μ) ha
    (fun x y ↦ μ * (‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))
    (fun x y ↦ mul_nonneg hμ
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (norm_nonneg _) a)))
    hinv hfwd (fun x ↦ by ring) f hf_ne hroot_f hroot_cont hroot_scale hf

/-- Root-free specialization of repaired Section 4 `Corollary 6` (`main.tex` lines 345–352)
for `l = 2` and `root = id`. -/
theorem nonarch_stability_cor6_repaired_two {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (μ a : ℝ) (hμ : 0 ≤ μ)
    (ha : 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a < 1)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ μ * (‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch 2 id g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a then
            (2 * μ / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            2 * μ * ‖(3 : B) ^ 2‖ * ‖(x : A)‖ ^ a) := by
  obtain ⟨hinv, hfwd⟩ := cor6_kernel_scale h3A μ a
  exact nonarch_stability_homog_two h3A h3B (by positivity : 0 ≤ 2 * μ) ha
    (fun x y ↦ μ * (‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))
    (fun x y ↦ mul_nonneg hμ
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (norm_nonneg _) a)))
    hinv hfwd (fun x ↦ by ring) f hf_ne hf

private theorem cor7_kernel_scale {A : Type*} [NormedField A] (h3A : (3 : A) ≠ 0) (μ p q : ℝ) :
    (∀ (m : ℕ) (x y : Aˣ),
      μ * ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x : Aˣ) : A)‖ ^ p *
        ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y : Aˣ) : A)‖ ^ q =
        (‖(3 : A)‖ ^ (p + q))⁻¹ ^ m * (μ * ‖(x : A)‖ ^ p * ‖(y : A)‖ ^ q)) ∧
    (∀ (m : ℕ) (x y : Aˣ),
      μ * ‖((Units.mk0 (3 : A) h3A ^ m * x : Aˣ) : A)‖ ^ p *
        ‖((Units.mk0 (3 : A) h3A ^ m * y : Aˣ) : A)‖ ^ q =
        (‖(3 : A)‖ ^ (p + q)) ^ m * (μ * ‖(x : A)‖ ^ p * ‖(y : A)‖ ^ q)) := by
  have h3_pos : 0 < ‖(3 : A)‖ := norm_pos_iff.mpr h3A
  have hadd : ‖(3 : A)‖ ^ (p + q) = ‖(3 : A)‖ ^ p * ‖(3 : A)‖ ^ q := Real.rpow_add h3_pos p q
  refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_⟩
  · rw [norm_inv_three_mul_rpow h3A m p x, norm_inv_three_mul_rpow h3A m q y, hadd, mul_inv,
      mul_pow]
    ring
  · rw [norm_three_mul_rpow h3A m p x, norm_three_mul_rpow h3A m q y, hadd, mul_pow]
    ring

/-- Repaired Section 4 `Corollary 7` (`main.tex` lines 355–361) for general `l ≥ 1`. -/
theorem nonarch_stability_cor7_repaired {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (μ p q : ℝ) (hμ : 0 ≤ μ)
    (hpq : 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ (p + q) ∨ ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ (p + q) < 1)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : Continuous root)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ μ * ‖(x : A)‖ ^ p * ‖(y : A)‖ ^ q) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ (p + q) then
            (μ / ‖(3 : A)‖ ^ (p + q)) * ‖(x : A)‖ ^ (p + q)
          else
            μ * ‖(3 : B) ^ l‖ * ‖(x : A)‖ ^ (p + q)) := by
  obtain ⟨hinv, hfwd⟩ := cor7_kernel_scale h3A μ p q
  exact nonarch_stability_homog h3A h3B hl root hμ hpq
    (fun x y ↦ μ * ‖(x : A)‖ ^ p * ‖(y : A)‖ ^ q)
    (fun x y ↦ mul_nonneg (mul_nonneg hμ (Real.rpow_nonneg (norm_nonneg _) p))
      (Real.rpow_nonneg (norm_nonneg _) q))
    hinv hfwd
    (fun x ↦ by
      rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr x.ne_zero) p q])
    f hf_ne hroot_f hroot_cont hroot_scale hf

/-- Root-free specialization of repaired Section 4 `Corollary 7` (`main.tex` lines 355–361)
for `l = 2` and `root = id`. -/
theorem nonarch_stability_cor7_repaired_two {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (μ p q : ℝ) (hμ : 0 ≤ μ)
    (hpq : 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ (p + q) ∨ ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ (p + q) < 1)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ μ * ‖(x : A)‖ ^ p * ‖(y : A)‖ ^ q) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch 2 id g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ (p + q) then
            (μ / ‖(3 : A)‖ ^ (p + q)) * ‖(x : A)‖ ^ (p + q)
          else
            μ * ‖(3 : B) ^ 2‖ * ‖(x : A)‖ ^ (p + q)) := by
  obtain ⟨hinv, hfwd⟩ := cor7_kernel_scale h3A μ p q
  exact nonarch_stability_homog_two h3A h3B hμ hpq
    (fun x y ↦ μ * ‖(x : A)‖ ^ p * ‖(y : A)‖ ^ q)
    (fun x y ↦ mul_nonneg (mul_nonneg hμ (Real.rpow_nonneg (norm_nonneg _) p))
      (Real.rpow_nonneg (norm_nonneg _) q))
    hinv hfwd
    (fun x ↦ by
      rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr x.ne_zero) p q])
    f hf_ne hf

private theorem cor8_kernel_scale {A : Type*} [NormedField A] (h3A : (3 : A) ≠ 0) (μ a : ℝ) :
    (∀ (m : ℕ) (x y : Aˣ),
      μ * (‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x : Aˣ) : A)‖ ^ (a / 2) *
          ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y : Aˣ) : A)‖ ^ (a / 2) +
        ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x : Aˣ) : A)‖ ^ a +
        ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * y : Aˣ) : A)‖ ^ a) =
        (‖(3 : A)‖ ^ a)⁻¹ ^ m *
          (μ * (‖(x : A)‖ ^ (a / 2) * ‖(y : A)‖ ^ (a / 2) +
            ‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))) ∧
    (∀ (m : ℕ) (x y : Aˣ),
      μ * (‖((Units.mk0 (3 : A) h3A ^ m * x : Aˣ) : A)‖ ^ (a / 2) *
          ‖((Units.mk0 (3 : A) h3A ^ m * y : Aˣ) : A)‖ ^ (a / 2) +
        ‖((Units.mk0 (3 : A) h3A ^ m * x : Aˣ) : A)‖ ^ a +
        ‖((Units.mk0 (3 : A) h3A ^ m * y : Aˣ) : A)‖ ^ a) =
        (‖(3 : A)‖ ^ a) ^ m *
          (μ * (‖(x : A)‖ ^ (a / 2) * ‖(y : A)‖ ^ (a / 2) +
            ‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))) := by
  have h3_pos : 0 < ‖(3 : A)‖ := norm_pos_iff.mpr h3A
  have hadd : ‖(3 : A)‖ ^ a = ‖(3 : A)‖ ^ (a / 2) * ‖(3 : A)‖ ^ (a / 2) := by
    rw [← Real.rpow_add h3_pos (a / 2) (a / 2), add_halves]
  refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_⟩
  · rw [norm_inv_three_mul_rpow h3A m (a / 2) x, norm_inv_three_mul_rpow h3A m (a / 2) y,
      norm_inv_three_mul_rpow h3A m a x, norm_inv_three_mul_rpow h3A m a y, hadd, mul_inv,
      mul_pow]
    ring
  · rw [norm_three_mul_rpow h3A m (a / 2) x, norm_three_mul_rpow h3A m (a / 2) y,
      norm_three_mul_rpow h3A m a x, norm_three_mul_rpow h3A m a y, hadd, mul_pow]
    ring

/-- Repaired Section 4 `Corollary 8` (`main.tex` lines 366–377) for general `l ≥ 1`. -/
theorem nonarch_stability_cor8_repaired {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (μ a : ℝ) (hμ : 0 ≤ μ)
    (ha : 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a < 1)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : Continuous root)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤
        μ * (‖(x : A)‖ ^ (a / 2) * ‖(y : A)‖ ^ (a / 2) + ‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ l‖ * ‖(3 : A)‖ ^ a then
            (3 * μ / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            3 * μ * ‖(3 : B) ^ l‖ * ‖(x : A)‖ ^ a) := by
  obtain ⟨hinv, hfwd⟩ := cor8_kernel_scale h3A μ a
  exact nonarch_stability_homog h3A h3B hl root (by positivity : 0 ≤ 3 * μ) ha
    (fun x y ↦
      μ * (‖(x : A)‖ ^ (a / 2) * ‖(y : A)‖ ^ (a / 2) + ‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))
    (fun x y ↦ mul_nonneg hμ (add_nonneg (add_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) a)) (Real.rpow_nonneg (norm_nonneg _) a)))
    hinv hfwd
    (fun x ↦ by
      have hx : ‖(x : A)‖ ^ (a / 2) * ‖(x : A)‖ ^ (a / 2) = ‖(x : A)‖ ^ a := by
        rw [← Real.rpow_add (norm_pos_iff.mpr x.ne_zero) (a / 2) (a / 2), add_halves]
      rw [hx]
      ring)
    f hf_ne hroot_f hroot_cont hroot_scale hf

/-- Root-free specialization of repaired Section 4 `Corollary 8` (`main.tex` lines 366–377)
for `l = 2` and `root = id`. -/
theorem nonarch_stability_cor8_repaired_two {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (μ a : ℝ) (hμ : 0 ≤ μ)
    (ha : 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a ∨ ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a < 1)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        μ * (‖(x : A)‖ ^ (a / 2) * ‖(y : A)‖ ^ (a / 2) + ‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch 2 id g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          if 1 < ‖(3 : B) ^ 2‖ * ‖(3 : A)‖ ^ a then
            (3 * μ / ‖(3 : A)‖ ^ a) * ‖(x : A)‖ ^ a
          else
            3 * μ * ‖(3 : B) ^ 2‖ * ‖(x : A)‖ ^ a) := by
  obtain ⟨hinv, hfwd⟩ := cor8_kernel_scale h3A μ a
  exact nonarch_stability_homog_two h3A h3B (by positivity : 0 ≤ 3 * μ) ha
    (fun x y ↦
      μ * (‖(x : A)‖ ^ (a / 2) * ‖(y : A)‖ ^ (a / 2) + ‖(x : A)‖ ^ a + ‖(y : A)‖ ^ a))
    (fun x y ↦ mul_nonneg hμ (add_nonneg (add_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) a)) (Real.rpow_nonneg (norm_nonneg _) a)))
    hinv hfwd
    (fun x ↦ by
      have hx : ‖(x : A)‖ ^ (a / 2) * ‖(x : A)‖ ^ (a / 2) = ‖(x : A)‖ ^ a := by
        rw [← Real.rpow_add (norm_pos_iff.mpr x.ne_zero) (a / 2) (a / 2), add_halves]
      rw [hx]
      ring)
    f hf_ne hf

/-! ### Submultiplicative Control Helper and Corollary 9 -/

private theorem nonarch_submult_core {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0) (l : ℕ) (root : B → B)
    (α : ℝ → ℝ) (hα_nonneg : ∀ t > 0, 0 ≤ α t)
    (hα_sub : ∀ t > 0, α (‖(3 : A)‖⁻¹ * t) ≤ α ‖(3 : A)‖⁻¹ * α t)
    (hα_contr : ‖(1 : B) / (3 : B) ^ l‖ * α ‖(3 : A)‖⁻¹ < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (f : Aˣ → B)
    (hbwd : (∀ x y : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m *
          (δ * (α ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x : Aˣ) : A)‖ +
            α ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y : Aˣ) : A)‖)))
        Filter.atTop (nhds 0)) →
      ∃ g : Aˣ → B,
        IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤
          ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k *
            (δ * (α ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x : Aˣ) : A)‖ +
              α ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x : Aˣ) : A)‖)))) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤ 2 * δ * α ‖(((Units.mk0 (3 : A) h3A)⁻¹ * x : Aˣ) : A)‖) := by
  set u3 : Aˣ := Units.mk0 (3 : A) h3A
  set c : B := 1 / (3 : B) ^ l
  set r : ℝ := ‖c‖ * α ‖(3 : A)‖⁻¹
  have hc : c ≠ 0 := one_div_ne_zero (pow_ne_zero l h3B)
  have hinv3_pos : 0 < ‖(3 : A)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h3A)
  have hα3_nonneg : 0 ≤ α ‖(3 : A)‖⁻¹ := hα_nonneg _ hinv3_pos
  have hr_nonneg : 0 ≤ r := mul_nonneg (norm_nonneg _) hα3_nonneg
  have hiter : ∀ (m : ℕ) {t : ℝ}, 0 < t →
      α (‖(3 : A)‖⁻¹ ^ m * t) ≤ (α ‖(3 : A)‖⁻¹) ^ m * α t := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      have harg : ‖(3 : A)‖⁻¹ ^ (m + 1) * t = ‖(3 : A)‖⁻¹ * (‖(3 : A)‖⁻¹ ^ m * t) := by
        rw [pow_succ', mul_assoc]
      rw [harg]
      refine (hα_sub _ (mul_pos (pow_pos hinv3_pos m) ht)).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih ht) hα3_nonneg
  have hnorm_shift : ∀ (m : ℕ) (z : Aˣ),
      ‖((u3⁻¹ ^ (m + 1) * z : Aˣ) : A)‖ = ‖(3 : A)‖⁻¹ ^ m * ‖((u3⁻¹ * z : Aˣ) : A)‖ := by
    intro m z
    have hu : u3⁻¹ ^ (m + 1) * z = u3⁻¹ ^ m * (u3⁻¹ * z) := by rw [pow_succ, mul_assoc]
    rw [hu]
    simp only [u3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, norm_mul, norm_pow, norm_inv]
  have hterm_le : ∀ (m : ℕ) (x y : Aˣ),
      ‖c‖ ^ m * (δ * (α ‖((u3⁻¹ ^ (m + 1) * x : Aˣ) : A)‖ +
        α ‖((u3⁻¹ ^ (m + 1) * y : Aˣ) : A)‖)) ≤
        (δ * (α ‖((u3⁻¹ * x : Aˣ) : A)‖ + α ‖((u3⁻¹ * y : Aˣ) : A)‖)) * r ^ m := by
    intro m x y
    rw [hnorm_shift m x, hnorm_shift m y]
    have hx := hiter m (norm_pos_iff.mpr (u3⁻¹ * x).ne_zero)
    have hy := hiter m (norm_pos_iff.mpr (u3⁻¹ * y).ne_zero)
    have hsum : α (‖(3 : A)‖⁻¹ ^ m * ‖((u3⁻¹ * x : Aˣ) : A)‖) +
        α (‖(3 : A)‖⁻¹ ^ m * ‖((u3⁻¹ * y : Aˣ) : A)‖) ≤
        (α ‖(3 : A)‖⁻¹) ^ m * (α ‖((u3⁻¹ * x : Aˣ) : A)‖ + α ‖((u3⁻¹ * y : Aˣ) : A)‖) := by
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hδ)
      (pow_nonneg (norm_nonneg _) m)).trans_eq ?_
    dsimp only [r]; rw [mul_pow]; ring
  have hlim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖c‖ ^ m * (δ * (α ‖((u3⁻¹ ^ (m + 1) * x : Aˣ) : A)‖ +
        α ‖((u3⁻¹ ^ (m + 1) * y : Aˣ) : A)‖))) Filter.atTop (nhds 0) := by
    intro x y
    have h1 : Filter.Tendsto
        (fun m : ℕ ↦ (δ * (α ‖((u3⁻¹ * x : Aˣ) : A)‖ + α ‖((u3⁻¹ * y : Aˣ) : A)‖)) * r ^ m)
        Filter.atTop
        (nhds ((δ * (α ‖((u3⁻¹ * x : Aˣ) : A)‖ + α ‖((u3⁻¹ * y : Aˣ) : A)‖)) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hα_contr)
    rw [mul_zero] at h1
    refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg (norm_nonneg _) m)
      (mul_nonneg hδ (add_nonneg
        (hα_nonneg _ (norm_pos_iff.mpr (u3⁻¹ ^ (m + 1) * x).ne_zero))
        (hα_nonneg _ (norm_pos_iff.mpr (u3⁻¹ ^ (m + 1) * y).ne_zero)))))
      (fun m ↦ hterm_le m x y) h1
  obtain ⟨g, hg_rec, hg_sc, hg_bnd⟩ := hbwd hlim
  have hg_bnd' : ∀ x : Aˣ, ‖f x - g x‖ ≤ 2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖ := by
    intro x
    refine (hg_bnd x).trans (ciSup_le fun k ↦ ?_)
    have hk : r ^ k ≤ 1 := pow_le_one₀ hr_nonneg hα_contr.le
    have hcx : 0 ≤ 2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖ :=
      mul_nonneg (mul_nonneg (by norm_num) hδ)
        (hα_nonneg _ (norm_pos_iff.mpr (u3⁻¹ * x).ne_zero))
    calc
      ‖c‖ ^ k * (δ * (α ‖((u3⁻¹ ^ (k + 1) * x : Aˣ) : A)‖ +
          α ‖((u3⁻¹ ^ (k + 1) * x : Aˣ) : A)‖))
          ≤ (δ * (α ‖((u3⁻¹ * x : Aˣ) : A)‖ + α ‖((u3⁻¹ * x : Aˣ) : A)‖)) * r ^ k :=
        hterm_le k x x
      _ = (2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖) * r ^ k := by ring
      _ ≤ (2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖) * 1 := mul_le_mul_of_nonneg_left hk hcx
      _ = 2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖ := mul_one _
  refine ⟨g, ⟨hg_rec, hg_sc, hg_bnd'⟩, fun g' ⟨_, hg'2, hg'3⟩ ↦ ?_⟩
  have hinv_sc : ∀ (h : Aˣ → B),
      (∀ x : Aˣ, h (u3 * x) = c * h x) → ∀ x : Aˣ, h (u3⁻¹ * x) = c⁻¹ * h x := by
    intro h hh x
    have h1 := hh (u3⁻¹ * x)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
    rw [h1, inv_mul_cancel_left₀ hc]
  have hiter_eq : ∀ (h : Aˣ → B),
      (∀ x : Aˣ, h (u3⁻¹ * x) = c⁻¹ * h x) → ∀ (n : ℕ) (x : Aˣ),
        h x = c ^ n * h (u3⁻¹ ^ n * x) := by
    intro h hh n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have hu : u3⁻¹ ^ (n + 1) * x = u3⁻¹ * (u3⁻¹ ^ n * x) := by rw [pow_succ', mul_assoc]
      rw [hu, hh, pow_succ, mul_assoc (c ^ n) c _, mul_inv_cancel_left₀ hc]
      exact ih x
  ext x
  have hdiff_n : ∀ n : ℕ, ‖g' x - g x‖ ≤
      (2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖) * r ^ n := by
    intro n
    rw [hiter_eq g' (hinv_sc g' hg'2) n x, hiter_eq g (hinv_sc g hg_sc) n x,
      ← mul_sub, norm_mul, norm_pow]
    have hmax : ‖g' (u3⁻¹ ^ n * x) - g (u3⁻¹ ^ n * x)‖ ≤
        2 * δ * α ‖((u3⁻¹ * (u3⁻¹ ^ n * x) : Aˣ) : A)‖ := by
      have hsplit : g' (u3⁻¹ ^ n * x) - g (u3⁻¹ ^ n * x) =
          -(f (u3⁻¹ ^ n * x) - g' (u3⁻¹ ^ n * x)) + (f (u3⁻¹ ^ n * x) - g (u3⁻¹ ^ n * x)) := by
        ring
      rw [hsplit]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      exact max_le (hg'3 (u3⁻¹ ^ n * x)) (hg_bnd' (u3⁻¹ ^ n * x))
    have hu : u3⁻¹ * (u3⁻¹ ^ n * x) = u3⁻¹ ^ (n + 1) * x := by rw [← mul_assoc, ← pow_succ']
    rw [hu, hnorm_shift n x] at hmax
    have hx := hiter n (norm_pos_iff.mpr (u3⁻¹ * x).ne_zero)
    refine (mul_le_mul_of_nonneg_left
      (hmax.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      (pow_nonneg (norm_nonneg _) n)).trans_eq ?_
    dsimp only [r]; rw [mul_pow]; ring
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖) * r ^ n)
      Filter.atTop (nhds ((2 * δ * α ‖((u3⁻¹ * x : Aˣ) : A)‖) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hα_contr)
  rw [mul_zero] at htend
  have hle0 : ‖g' x - g x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hdiff_n)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

/-- Repaired Section 4 `Corollary 9` (`main.tex` lines 383–395) for general `l ≥ 1`, with
submultiplicativity restricted to `t > 0`. -/
theorem nonarch_stability_cor9_repaired {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (α : ℝ → ℝ)
    (hα_nonneg : ∀ t > 0, 0 ≤ α t)
    (hα_sub : ∀ t > 0, α (‖(3 : A)‖⁻¹ * t) ≤ α ‖(3 : A)‖⁻¹ * α t)
    (hα_contr : ‖(1 : B) / (3 : B) ^ l‖ * α ‖(3 : A)‖⁻¹ < 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : Continuous root)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ δ * (α ‖(x : A)‖ + α ‖(y : A)‖)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch l root g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤ 2 * δ * α ‖(((Units.mk0 (3 : A) h3A)⁻¹ * x : Aˣ) : A)‖) :=
  nonarch_submult_core h3A h3B l root α hα_nonneg hα_sub hα_contr hδ f fun hlim ↦ by
    obtain ⟨g, _, h1, h2, h3, _, _⟩ :=
      nonarch_stability_general h3A h3B hl root
        (fun x y ↦ δ * (α ‖(x : A)‖ + α ‖(y : A)‖))
        (fun x y ↦ mul_nonneg hδ (add_nonneg
          (hα_nonneg _ (norm_pos_iff.mpr x.ne_zero))
          (hα_nonneg _ (norm_pos_iff.mpr y.ne_zero))))
        hlim f hf_ne hroot_f (fun _ _ ↦ hroot_cont.continuousAt) hroot_scale hf
    exact ⟨g, h1, h2, h3⟩

/-- Root-free specialization of repaired Section 4 `Corollary 9` (`main.tex` lines 383–395)
for `l = 2` and `root = id`. -/
theorem nonarch_stability_cor9_repaired_two {A B : Type*}
    [NormedField A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (α : ℝ → ℝ)
    (hα_nonneg : ∀ t > 0, 0 ≤ α t)
    (hα_sub : ∀ t > 0, α (‖(3 : A)‖⁻¹ * t) ≤ α ‖(3 : A)‖⁻¹ * α t)
    (hα_contr : ‖(1 : B) / (3 : B) ^ 2‖ * α ‖(3 : A)‖⁻¹ < 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ δ * (α ‖(x : A)‖ + α ‖(y : A)‖)) :
    ∃! g : Aˣ → B,
      IsReciprocalEqNonarch 2 id g ∧
        (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
        (∀ x : Aˣ, ‖f x - g x‖ ≤ 2 * δ * α ‖(((Units.mk0 (3 : A) h3A)⁻¹ * x : Aˣ) : A)‖) :=
  nonarch_submult_core h3A h3B 2 id α hα_nonneg hα_sub hα_contr hδ f fun hlim ↦ by
    obtain ⟨g, _, h1, h2, h3, _, _⟩ :=
      nonarch_stability_general_two h3A h3B
        (fun x y ↦ δ * (α ‖(x : A)‖ + α ‖(y : A)‖))
        (fun x y ↦ mul_nonneg hδ (add_nonneg
          (hα_nonneg _ (norm_pos_iff.mpr x.ne_zero))
          (hα_nonneg _ (norm_pos_iff.mpr y.ne_zero))))
        hlim f hf_ne hf
    exact ⟨g, h1, h2, h3⟩

/-! ### Non-Vacuity Witnesses in $\mathbb{Q}_3$ (`l = 1`, `root = id`) -/

private lemma norm_three_padic3_cor : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
  have h : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
  rw [h, Padic.norm_p]
  norm_num

private lemma norm_two_padic3_cor : ‖(2 : ℚ_[3])‖ = 1 := by
  have h2 : (2 : ℚ_[3]) = (3 : ℚ_[3]) + (-1 : ℚ_[3]) := by norm_num
  have hne : ‖(3 : ℚ_[3])‖ ≠ ‖(-1 : ℚ_[3])‖ := by
    rw [norm_neg, norm_one, norm_three_padic3_cor]
    norm_num
  rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, norm_one,
    norm_three_padic3_cor]
  norm_num

/-- Non-vacuity witness instantiating `nonarch_stability_cor5_repaired` in `ℚ_[3]` with `l = 1`,
`root = id`, `μ = 3`, and `f(x) = 1`: `f` is not reciprocal, `‖diffOpNonarch 1 id f x y‖ = 3 ≤ 3`,
and `nonarch_stability_cor5_repaired` yields `g = 0` with `‖f x - g x‖ ≤ ‖(3 : ℚ_[3]) ^ 1‖ * 3 = 1`
and `‖f 1 - g 1‖ = 1`. -/
theorem nonarch_stability_cor5_padic3_witness :
    let f : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 1
    ¬ IsReciprocalEqNonarch 1 id f ∧
    ∃ g : ℚ_[3]ˣ → ℚ_[3],
      IsReciprocalEqNonarch 1 id g ∧
      (∀ x : ℚ_[3]ˣ, g (Units.mk0 (3 : ℚ_[3]) (by norm_num) * x) =
        (1 / (3 : ℚ_[3]) ^ 1) * g x) ∧
      (∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤ ‖(3 : ℚ_[3]) ^ 1‖ * 3) ∧
      g = 0 ∧
      ‖f 1 - g 1‖ = 1 := by
  intro f
  have h3_lt : ‖(3 : ℚ_[3])‖ < 1 := by
    rw [norm_three_padic3_cor]
    norm_num
  have heven1 : (Finset.range 2).filter Even = {0} := by decide
  have hdiff_val : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      diffOpNonarch 1 id f x y = (2 : ℚ_[3]) / 3 := by
    intro x y hplus hminus
    rw [diffOpNonarch_eq_of_ne 1 id f hplus hminus, heven1, Finset.sum_singleton]
    simp only [f, nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 0),
      nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 1),
      nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 2),
      Nat.div_one, Nat.sub_zero, pow_zero, pow_one,
      Nat.choose_zero_right, Nat.cast_one]
    norm_num
  have hnot : ¬ IsReciprocalEqNonarch 1 id f := by
    intro hrec
    have hden : 4 * nonarchRatPow id (f 1) 2 1 - nonarchRatPow id (f 1) 2 1 ≠ 0 := by
      simp only [f, nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 2), Nat.div_one]
      norm_num
    have h0 := hrec 1 1 (by norm_num) (by norm_num) hden
    rw [hdiff_val 1 1 (by norm_num) (by norm_num)] at h0
    exact div_ne_zero (by norm_num) (by norm_num) h0
  have hf : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 1 - nonarchRatPow id (f x) 2 1 ≠ 0 →
      ‖diffOpNonarch 1 id f x y‖ ≤ 3 := by
    intro x y hplus hminus _
    rw [hdiff_val x y hplus hminus, norm_div, norm_two_padic3_cor, norm_three_padic3_cor]
    norm_num
  obtain ⟨g, ⟨hg_rec, hg_sc, hg_bnd⟩, hg_uniq⟩ :=
    nonarch_stability_cor5_repaired (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : 0 < 1) id h3_lt 3 (by norm_num) f (fun _ ↦ one_ne_zero)
      (fun _ ↦ pow_one 1) continuous_id (fun _ ↦ by simp) hf
  have hg_zero : g = 0 := by
    refine (hg_uniq (0 : ℚ_[3]ˣ → ℚ_[3]) ⟨?_, fun _ ↦ by simp, fun _ ↦ ?_⟩).symm
    · rw [isReciprocalEqNonarch_def]
      intro x y _ _ hden
      simp only [Pi.zero_apply, nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 2), Nat.div_one] at hden
      norm_num at hden
    · simp only [f, Pi.zero_apply, sub_zero, norm_one, pow_one, norm_three_padic3_cor]
      norm_num
  refine ⟨hnot, g, hg_rec, hg_sc, hg_bnd, hg_zero, ?_⟩
  simp [f, hg_zero]

/-- Non-vacuity witness instantiating `nonarch_stability_cor9_repaired` in `ℚ_[3]` with `l = 1`,
`root = id`, `α(t) = t ^ (-2 : ℝ)`, `δ = 1`, and `f(x) = 1 / (x : ℚ_[3])`. -/
theorem nonarch_stability_cor9_padic3_witness :
    let α : ℝ → ℝ := fun t ↦ t ^ (-2 : ℝ)
    let f : ℚ_[3]ˣ → ℚ_[3] := fun x ↦ 1 / (x : ℚ_[3])
    (∀ t > 0, 0 ≤ α t) ∧
    (∀ t > 0, α (‖(3 : ℚ_[3])‖⁻¹ * t) ≤ α ‖(3 : ℚ_[3])‖⁻¹ * α t) ∧
    ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 1‖ * α ‖(3 : ℚ_[3])‖⁻¹ < 1 ∧
    ∃ g : ℚ_[3]ˣ → ℚ_[3],
      IsReciprocalEqNonarch 1 id g ∧
      (∀ x : ℚ_[3]ˣ, g (Units.mk0 (3 : ℚ_[3]) (by norm_num) * x) =
        (1 / (3 : ℚ_[3]) ^ 1) * g x) ∧
      (∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
        2 * 1 * α ‖(((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ * x : ℚ_[3]ˣ) : ℚ_[3])‖) ∧
      g = f := by
  intro α f
  have hα_nonneg : ∀ t > 0, 0 ≤ α t := fun t ht ↦ Real.rpow_nonneg ht.le _
  have hα_sub : ∀ t > 0, α (‖(3 : ℚ_[3])‖⁻¹ * t) ≤ α ‖(3 : ℚ_[3])‖⁻¹ * α t := by
    intro t ht
    dsimp only [α]
    rw [Real.mul_rpow (inv_nonneg.mpr (norm_nonneg _)) ht.le]
  have hα_contr : ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 1‖ * α ‖(3 : ℚ_[3])‖⁻¹ < 1 := by
    dsimp only [α]
    rw [one_div, pow_one, norm_inv, norm_three_padic3_cor]
    have h3 : ((1 / 3 : ℝ))⁻¹ = 3 := by norm_num
    rw [h3, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have heven1 : (Finset.range 2).filter Even = {0} := by decide
  have hf_rec : IsReciprocalEqNonarch 1 id f := by
    rw [isReciprocalEqNonarch_def]
    intro x y hplus hminus _
    rw [diffOpNonarch_eq_of_ne 1 id f hplus hminus, heven1, Finset.sum_singleton]
    simp only [f, nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 0),
      nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 1),
      nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 2),
      Nat.div_one, Nat.sub_zero, pow_zero, pow_one,
      Nat.choose_zero_right, Nat.cast_one, Units.val_mk0]
    have hxne : (x : ℚ_[3]) ≠ 0 := x.ne_zero
    have hyne : (y : ℚ_[3]) ≠ 0 := y.ne_zero
    have h4 : 4 * (1 / (y : ℚ_[3])) ^ 2 - (1 / (x : ℚ_[3])) ^ 2 =
        ((2 * (x : ℚ_[3]) + (y : ℚ_[3])) * (2 * (x : ℚ_[3]) - (y : ℚ_[3]))) /
          ((x : ℚ_[3]) ^ 2 * (y : ℚ_[3]) ^ 2) := by
      field_simp
      ring
    rw [h4]
    field_simp
    ring
  have hf : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 1 - nonarchRatPow id (f x) 2 1 ≠ 0 →
      ‖diffOpNonarch 1 id f x y‖ ≤ 1 * (α ‖(x : ℚ_[3])‖ + α ‖(y : ℚ_[3])‖) := by
    intro x y hplus hminus hden
    rw [hf_rec x y hplus hminus hden, norm_zero]
    exact mul_nonneg zero_le_one (add_nonneg
      (hα_nonneg _ (norm_pos_iff.mpr x.ne_zero))
      (hα_nonneg _ (norm_pos_iff.mpr y.ne_zero)))
  obtain ⟨g, ⟨hg_rec, hg_sc, hg_bnd⟩, hg_uniq⟩ :=
    nonarch_stability_cor9_repaired (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : 0 < 1) id α hα_nonneg hα_sub hα_contr 1 zero_le_one f
      (fun x ↦ one_div_ne_zero x.ne_zero)
      (fun _ ↦ pow_one _) continuous_id (fun _ ↦ by simp) hf
  have hgf : g = f := by
    refine (hg_uniq f ⟨hf_rec, fun x ↦ ?_, fun x ↦ ?_⟩).symm
    · simp only [f, Units.val_mul, Units.val_mk0, pow_one]
      have hxne : (x : ℚ_[3]) ≠ 0 := x.ne_zero
      field_simp
    · rw [sub_self, norm_zero]
      exact mul_nonneg (by norm_num)
        (hα_nonneg _ (norm_pos_iff.mpr (_ * x).ne_zero))
  exact ⟨hα_nonneg, hα_sub, hα_contr, g, hg_rec, hg_sc, hg_bnd, hgf⟩

private lemma norm_nine_padic3_cor : ‖(9 : ℚ_[3])‖ = 1 / 9 := by
  have h9 : (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 := by norm_num
  rw [h9, norm_pow, norm_three_padic3_cor]
  norm_num

private lemma norm_ten_div_nine_padic3_cor : ‖(10 : ℚ_[3]) / 9‖ = 9 := by
  have h10 : (10 : ℚ_[3]) = (9 : ℚ_[3]) + (1 : ℚ_[3]) := by norm_num
  have hne : ‖(9 : ℚ_[3])‖ ≠ ‖(1 : ℚ_[3])‖ := by
    rw [norm_nine_padic3_cor, norm_one]
    norm_num
  have h10_norm : ‖(10 : ℚ_[3])‖ = 1 := by
    rw [h10, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_nine_padic3_cor, norm_one]
    norm_num
  rw [norm_div, h10_norm, norm_nine_padic3_cor]
  norm_num

/-- Non-vacuity witness instantiating `nonarch_stability_cor6_repaired_two`,
`nonarch_stability_cor7_repaired_two`, and `nonarch_stability_cor8_repaired_two` in `ℚ_[3]` on the
non-reciprocal function `f(x) = 1` (`a = 0`, `p = 0`, `q = 0`), recovering the unique scaling
limit `g = 0` with `‖f 1 - g 1‖ = 1`. -/
theorem nonarch_stability_cor6_8_padic3_witness :
    let f : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 1
    let g : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 0
    ¬ IsReciprocalEqNonarch 2 id f ∧
    ‖(3 : ℚ_[3]) ^ 2‖ * ‖(3 : ℚ_[3])‖ ^ (0 : ℝ) < 1 ∧
    (∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        (9 / 2 : ℝ) * (‖(x : ℚ_[3])‖ ^ (0 : ℝ) + ‖(y : ℚ_[3])‖ ^ (0 : ℝ))) ∧
    (∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        (9 : ℝ) * ‖(x : ℚ_[3])‖ ^ (0 : ℝ) * ‖(y : ℚ_[3])‖ ^ (0 : ℝ)) ∧
    (∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        (3 : ℝ) * (‖(x : ℚ_[3])‖ ^ ((0 : ℝ) / 2) * ‖(y : ℚ_[3])‖ ^ ((0 : ℝ) / 2) +
          ‖(x : ℚ_[3])‖ ^ (0 : ℝ) + ‖(y : ℚ_[3])‖ ^ (0 : ℝ))) ∧
    IsReciprocalEqNonarch 2 id g ∧
    (∀ x : ℚ_[3]ˣ, g (Units.mk0 (3 : ℚ_[3]) (by norm_num) * x) =
      (1 / (3 : ℚ_[3]) ^ 2) * g x) ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
      2 * (9 / 2 : ℝ) * ‖(3 : ℚ_[3]) ^ 2‖ * ‖(x : ℚ_[3])‖ ^ (0 : ℝ)) ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
      (9 : ℝ) * ‖(3 : ℚ_[3]) ^ 2‖ * ‖(x : ℚ_[3])‖ ^ ((0 : ℝ) + (0 : ℝ))) ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
      3 * (3 : ℝ) * ‖(3 : ℚ_[3]) ^ 2‖ * ‖(x : ℚ_[3])‖ ^ (0 : ℝ)) ∧
    ‖f 1 - g 1‖ = 1 := by
  classical
  intro f g
  have hlt : ‖(3 : ℚ_[3]) ^ 2‖ * ‖(3 : ℚ_[3])‖ ^ (0 : ℝ) < 1 := by
    rw [Real.rpow_zero, mul_one, norm_pow, norm_three_padic3_cor]
    norm_num
  have hdiff_le9 : ∀ x y : ℚ_[3]ˣ, ‖diffOpNonarch 2 id f x y‖ ≤ 9 := by
    intro x y
    rw [diffOpNonarch_def]
    set t1 : ℚ_[3] := if h : 2 * (x : ℚ_[3]) + (y : ℚ_[3]) = 0 then 0 else 1
    set t2 : ℚ_[3] := if h : 2 * (x : ℚ_[3]) - (y : ℚ_[3]) = 0 then 0 else 1
    have ht1 : ‖t1‖ ≤ 1 := by dsimp [t1]; split_ifs <;> simp
    have ht2 : ‖t2‖ ≤ 1 := by dsimp [t2]; split_ifs <;> simp
    have heven : (Finset.range 3).filter Even = {0, 2} := by decide
    rw [heven, Finset.sum_pair (by decide), show 2 - 0 = 2 from rfl, Nat.sub_self]
    simp only [f, nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 0),
      nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 2),
      Nat.zero_div, Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    have hquot : (2 * (1 : ℚ_[3]) * 1 * (2 ^ 2 * 1 * 1 * 1 + 1 * 1 * 1 * 1)) /
        (4 * 1 - 1) ^ 2 = (10 : ℚ_[3]) / 9 := by norm_num
    rw [hquot, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact ((IsUltrametricDist.norm_add_le_max t1 t2).trans (max_le ht1 ht2)).trans (by norm_num)
    · rw [norm_neg, norm_ten_div_nine_padic3_cor]
  have hnot : ¬ IsReciprocalEqNonarch 2 id f := by
    intro hrec
    have hden : 4 * nonarchRatPow id (f 1) 2 2 - nonarchRatPow id (f 1) 2 2 ≠ 0 := by
      rw [nonarchRatPow_two_two]
      norm_num [f]
    have h0 := hrec 1 1 (by norm_num) (by norm_num) hden
    rw [diffOpNonarch_two_self (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : (3 : ℚ_[3]) ≠ 0) f 1] at h0
    norm_num [f] at h0
  have hcor6 : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        (9 / 2 : ℝ) * (‖(x : ℚ_[3])‖ ^ (0 : ℝ) + ‖(y : ℚ_[3])‖ ^ (0 : ℝ)) := by
    intro x y _ _ _
    simp only [Real.rpow_zero]
    linarith [hdiff_le9 x y]
  have hcor7 : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        (9 : ℝ) * ‖(x : ℚ_[3])‖ ^ (0 : ℝ) * ‖(y : ℚ_[3])‖ ^ (0 : ℝ) := by
    intro x y _ _ _
    simp only [Real.rpow_zero, mul_one]
    exact hdiff_le9 x y
  have hcor8 : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤
        (3 : ℝ) * (‖(x : ℚ_[3])‖ ^ ((0 : ℝ) / 2) * ‖(y : ℚ_[3])‖ ^ ((0 : ℝ) / 2) +
          ‖(x : ℚ_[3])‖ ^ (0 : ℝ) + ‖(y : ℚ_[3])‖ ^ (0 : ℝ)) := by
    intro x y _ _ _
    rw [show (0 : ℝ) / 2 = 0 from by norm_num]
    simp only [Real.rpow_zero]
    linarith [hdiff_le9 x y]
  have hg_rec : IsReciprocalEqNonarch 2 id g := by
    rw [isReciprocalEqNonarch_def]
    intro x y _ _ hden
    simp only [g, nonarchRatPow_two_two] at hden
    norm_num at hden
  have hg_sc : ∀ x : ℚ_[3]ˣ, g (Units.mk0 (3 : ℚ_[3]) (by norm_num) * x) =
      (1 / (3 : ℚ_[3]) ^ 2) * g x := fun _ ↦ by simp [g]
  have hb6 : ∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
      2 * (9 / 2 : ℝ) * ‖(3 : ℚ_[3]) ^ 2‖ * ‖(x : ℚ_[3])‖ ^ (0 : ℝ) := fun x ↦ by
    simp only [f, g, sub_zero, norm_one, Real.rpow_zero, mul_one, norm_pow, norm_three_padic3_cor]
    norm_num
  have hb7 : ∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
      (9 : ℝ) * ‖(3 : ℚ_[3]) ^ 2‖ * ‖(x : ℚ_[3])‖ ^ ((0 : ℝ) + (0 : ℝ)) := fun x ↦ by
    simp only [f, g, sub_zero, norm_one, add_zero, Real.rpow_zero, mul_one, norm_pow,
      norm_three_padic3_cor]
    norm_num
  have hb8 : ∀ x : ℚ_[3]ˣ, ‖f x - g x‖ ≤
      3 * (3 : ℝ) * ‖(3 : ℚ_[3]) ^ 2‖ * ‖(x : ℚ_[3])‖ ^ (0 : ℝ) := fun x ↦ by
    simp only [f, g, sub_zero, norm_one, Real.rpow_zero, mul_one, norm_pow, norm_three_padic3_cor]
    norm_num
  obtain ⟨g₆, _, hg₆_uniq⟩ := nonarch_stability_cor6_repaired_two
    (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
    (9 / 2) 0 (by norm_num) (Or.inr hlt) f (fun _ ↦ one_ne_zero) hcor6
  obtain ⟨g₇, _, hg₇_uniq⟩ := nonarch_stability_cor7_repaired_two
    (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
    9 0 0 (by norm_num) (Or.inr (by simpa using hlt)) f (fun _ ↦ one_ne_zero) hcor7
  obtain ⟨g₈, _, hg₈_uniq⟩ := nonarch_stability_cor8_repaired_two
    (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
    3 0 (by norm_num) (Or.inr hlt) f (fun _ ↦ one_ne_zero) hcor8
  have hnot_gt : ¬ 1 < ‖(3 : ℚ_[3]) ^ 2‖ * ‖(3 : ℚ_[3])‖ ^ (0 : ℝ) := not_lt.mpr hlt.le
  have hnot_gt7 : ¬ 1 < ‖(3 : ℚ_[3]) ^ 2‖ * ‖(3 : ℚ_[3])‖ ^ ((0 : ℝ) + (0 : ℝ)) := by
    simpa using hnot_gt
  have h6eq : g = g₆ := hg₆_uniq g ⟨hg_rec, hg_sc, fun x ↦ by
    simpa only [ite_eq_right hnot_gt] using hb6 x⟩
  have h7eq : g = g₇ := hg₇_uniq g ⟨hg_rec, hg_sc, fun x ↦ by
    simpa only [ite_eq_right hnot_gt7] using hb7 x⟩
  have h8eq : g = g₈ := hg₈_uniq g ⟨hg_rec, hg_sc, fun x ↦ by
    simpa only [ite_eq_right hnot_gt] using hb8 x⟩
  refine ⟨hnot, hlt, hcor6, hcor7, hcor8, hg_rec, hg_sc, ?_, ?_, ?_, by simp [f, g]⟩
  · simpa only [← h6eq] using hb6
  · simpa only [← h7eq] using hb7
  · simpa only [← h8eq] using hb8

end Papers.arxiv_2206_03561
