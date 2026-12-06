module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "On the banded Toeplitz structured distance to symmetric
positive semidefiniteness", arXiv:2204.05812 (https://arxiv.org/abs/2204.05812), Electron. J.
Linear Algebra 38 (2022), pp. 260-273 (DOI: 10.13001/ela.2022.6571). Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Toeplitz.Normal
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import Papers.arxiv_2204_05812.Tridiagonal

import Mathlib.Tactic.NormNum
import Papers.arxiv_2204_05812.BandedBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Tridiagonal Examples and Numerical Benchmarks (Examples 3 and 4)

This module formalizes Examples 3 and 4 from Section 4 of Silvia Noschese and Lothar Reichel,
*On the banded Toeplitz structured distance to symmetric positive semidefiniteness*
(`arXiv:2204.05812v1`, *Electron. J. Linear Algebra* 38 (2022), pp. 260–273):

- **Example 3**: downshift matrix
  `T_{(1)} = (n; 1; 1, 0, 0)`, its squared banded normality distance `(n - 1) / 2`, its squared
  non-banded normal Toeplitz distance `(n - 1) / n` attained by a circulant matrix, its squared
  unstructured PSD distance `δ_F^+ = 3(n - 1) / 4`, and the shifted PSD matrix
  `T̃_{(1)}^+ = (n; 1; 1 / 2, cos(π / (n + 1)), 1 / 2)`.
- **Example 4**: `T_{(1)}(p) = (15; 1; 0.05, p, 0.05)` (`p ∈ [0.02, 0.05]`),
  strict sharpness of the tridiagonal bound over the general banded bound, and `p = 0.03`
  comparison (`d₁ = 0.07`, `d₂^(3.4) = 0.0735`, `0.06950 < d₂^(4.4) < 0.06955`).

## Main declarations

- `Papers.arxiv_2204_05812.downshift`,
  `Papers.arxiv_2204_05812.downshiftCirculant`,
  `Papers.arxiv_2204_05812.downshift_bandedNormalDist_sq`,
  `Papers.arxiv_2204_05812.downshiftCirculant_isToeplitz_normal`,
  `Papers.arxiv_2204_05812.downshiftCirculant_dist_sq`,
  `Papers.arxiv_2204_05812.downshift_toeplitzNormalDist_sq_ge`,
  `Papers.arxiv_2204_05812.downshift_example_properties`.
- `Papers.arxiv_2204_05812.ex3Matrix`,
  `Papers.arxiv_2204_05812.ex3D1`,
  `Papers.arxiv_2204_05812.ex3D2Banded`,
  `Papers.arxiv_2204_05812.ex3D2Tridiag`,
  `Papers.arxiv_2204_05812.ex3_upper_bounds`,
  `Papers.arxiv_2204_05812.ex3_tridiag_sharper`,
  `Papers.arxiv_2204_05812.ex3_at_0_03`.

## Source correspondence

Corresponds to `paperfinal.tex`, Section 4 examples:
- Subsection 4.1, Eqs. (12)–(13) (Example 3):
  `Papers.arxiv_2204_05812.downshift`,
  `Papers.arxiv_2204_05812.downshiftCirculant`,
  `Papers.arxiv_2204_05812.downshift_bandedNormalDist_sq`,
  `Papers.arxiv_2204_05812.downshiftCirculant_isToeplitz_normal`,
  `Papers.arxiv_2204_05812.downshiftCirculant_dist_sq`,
  `Papers.arxiv_2204_05812.downshift_toeplitzNormalDist_sq_ge`,
  `Papers.arxiv_2204_05812.downshift_example_properties`.
- Subsection 4.2 (Example 4):
  `Papers.arxiv_2204_05812.ex3Matrix`,
  `Papers.arxiv_2204_05812.ex3D1`,
  `Papers.arxiv_2204_05812.ex3D2Banded`,
  `Papers.arxiv_2204_05812.ex3D2Tridiag`,
  `Papers.arxiv_2204_05812.ex3_upper_bounds`,
  `Papers.arxiv_2204_05812.ex3_tridiag_sharper`,
  `Papers.arxiv_2204_05812.ex3_at_0_03`.

## Formalization Notes

In Example 4 (`paperfinal.tex:726-727`), the printed value `d₂ = 0.0695` at `p = 0.03`
rounds `15 * (0.1 * cos(π / 16) - 0.03)² ≈ 0.069527`; `ex3_at_0_03` formalizes the exact
interval enclosure `0.06950 < ex3D2Tridiag 0.03 < 0.06955`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05812

open Matrix
open scoped Matrix.Norms.Frobenius

private lemma cos_pi_div_add_one_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have hpi := Real.pi_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_pos hpi hn_pos]
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]

/-! ### 1. The Downshift Matrix (Example 3) -/

section Example3

/-- The `n × n` downshift matrix `T_{(1)} = (n; 1; 1, 0, 0)`. -/
@[expose] def downshift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagToeplitz n 1 0 0

theorem downshift_def (n : ℕ) : downshift n = tridiagToeplitz n 1 0 0 := rfl

/-- Nearest normal Toeplitz circulant to the downshift matrix (`((n - 1) / n)` on the
subdiagonal `i ≡ j + 1 (mod n)`). -/
@[expose] def downshiftCirculant (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % n then ((n - 1 : ℕ) : ℝ) / n else 0

theorem downshiftCirculant_def (n : ℕ) :
    downshiftCirculant n =
      Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % n then ((n - 1 : ℕ) : ℝ) / n else 0 := rfl

@[simp] theorem downshiftCirculant_apply (n : ℕ) (i j : Fin n) :
    downshiftCirculant n i j = if i.1 = (j.1 + 1) % n then ((n - 1 : ℕ) : ℝ) / n else 0 := rfl

/-- Distances from `downshift n` to symmetric and skew-symmetric banded Toeplitz matrices, and
the squared `3`-banded Toeplitz structured distance to normality (`2 ≤ n`). -/
theorem downshift_bandedNormalDist_sq {n : ℕ} (hn : 2 ≤ n) :
    ‖downshift n - bandedToeplitzSymPart n 1 (fun _ ↦ 1) 0 (fun _ ↦ 0)‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 2 ∧
      ‖downshift n - bandedToeplitzSkewPart n 1 (fun _ ↦ 1) 0 (fun _ ↦ 0)‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 2 ∧
      bandedToeplitzNormalDist n 1 (downshift n) ^ 2 = ((n - 1 : ℕ) : ℝ) / 2 := by
  have hn1 : 1 ≤ n := by omega
  have hsym : ‖downshift n - bandedToeplitzSymPart n 1 (fun _ ↦ 1) 0 (fun _ ↦ 0)‖ ^ 2 =
      ((n - 1 : ℕ) : ℝ) / 2 := by
    rw [downshift_def, tridiagToeplitz_def,
      frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart hn1]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have hskew : ‖downshift n - bandedToeplitzSkewPart n 1 (fun _ ↦ 1) 0 (fun _ ↦ 0)‖ ^ 2 =
      ((n - 1 : ℕ) : ℝ) / 2 := by
    rw [downshift_def, tridiagToeplitz_def,
      frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart hn1]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have hdist : bandedToeplitzNormalDist n 1 (downshift n) ^ 2 = ((n - 1 : ℕ) : ℝ) / 2 := by
    rw [downshift_def, tridiagToeplitz_def, bandedToeplitzNormalDist_tridiag_sq hn]
    norm_num
  exact ⟨hsym, hskew, hdist⟩

/-- `downshiftCirculant n` is a normal Toeplitz matrix. -/
theorem downshiftCirculant_isToeplitz_normal (n : ℕ) :
    (downshiftCirculant n).IsToeplitz ∧
      (downshiftCirculant n)ᵀ * downshiftCirculant n =
        downshiftCirculant n * (downshiftCirculant n)ᵀ := by
  have hiff : ∀ i j : Fin n,
      i.1 = (j.1 + 1) % n ↔ (i : ℤ) - j = 1 ∨ (i : ℤ) - j = 1 - (n : ℤ) := by
    intro i j
    have hij := i.isLt
    have hj := j.isLt
    by_cases hlt : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hj_eq : j.1 + 1 = n := by omega
      rw [hj_eq, Nat.mod_self]; omega
  have htoep : (downshiftCirculant n).IsToeplitz := by
    intro i j i' j' h
    rw [downshiftCirculant_apply, downshiftCirculant_apply]
    have hcond : (i.1 = (j.1 + 1) % n) ↔ (i'.1 = (j'.1 + 1) % n) := by
      rw [hiff i j, hiff i' j', h]
    by_cases hp : i.1 = (j.1 + 1) % n
    · rw [ite_eq_left hp, ite_eq_left (hcond.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun h' ↦ hp (hcond.mpr h'))]
  let c : ℝ := ((n - 1 : ℕ) : ℝ) / n
  have hL : (downshiftCirculant n)ᵀ * downshiftCirculant n =
      (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hmod_inj : (a.1 + 1) % n = (b.1 + 1) % n ↔ a = b := by
      refine ⟨fun heq ↦ Fin.ext ?_, fun h ↦ by subst h; rfl⟩
      have ha := a.isLt
      have hb := b.isLt
      by_cases ha1 : a.1 + 1 < n <;> by_cases hb1 : b.1 + 1 < n
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
      · have hb_eq : b.1 + 1 = n := by omega
        rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at heq; omega
      · have ha_eq : a.1 + 1 = n := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
      · omega
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, mul_one]
      let r₀ : Fin n := ⟨(a.1 + 1) % n, Nat.mod_lt _ (Fin.pos a)⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, c, sq]
      · intro r _ hr
        have hne : r.1 ≠ (a.1 + 1) % n := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    · rw [Matrix.one_apply_ne hab, mul_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [transpose_apply, downshiftCirculant_apply]
      split_ifs with h1 h2
      · exact absurd (hmod_inj.mp (h1.symm.trans h2)) hab
      all_goals ring
  have hR : downshiftCirculant n * (downshiftCirculant n)ᵀ =
      (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, mul_one]
      have ha_pos : 0 < n := Fin.pos a
      let r₀ : Fin n := ⟨if a.1 = 0 then n - 1 else a.1 - 1, by split_ifs <;> omega⟩
      have hr₀_eq : a.1 = (r₀.1 + 1) % n := by
        dsimp [r₀]
        split_ifs with ha0
        · rw [show n - 1 + 1 = n by omega, Nat.mod_self, ha0]
        · rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]; omega
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀_eq, c, sq]
      · intro r _ hr
        have hne : a.1 ≠ (r.1 + 1) % n := by
          intro h; apply hr; ext
          have hr_lt := r.isLt
          by_cases hr1 : r.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hr1] at h; dsimp [r₀]; split_ifs <;> omega
          · rw [show r.1 + 1 = n by omega, Nat.mod_self] at h; dsimp [r₀]; split_ifs; omega
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    · rw [Matrix.one_apply_ne hab, mul_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [transpose_apply, downshiftCirculant_apply]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hab
      all_goals ring
  exact ⟨htoep, hL.trans hR.symm⟩

/-- Squared Frobenius distance from `downshift n` to `downshiftCirculant n` equals `(n - 1) / n`
for all `1 ≤ n`. -/
theorem downshiftCirculant_dist_sq {n : ℕ} (hn : 1 ≤ n) :
    ‖downshift n - downshiftCirculant n‖ ^ 2 = ((n - 1 : ℕ) : ℝ) / n := by
  have hnorm : ‖downshift n - downshiftCirculant n‖ ^ 2 =
      ∑ j : Fin n, ∑ i : Fin n, (downshift n i j - downshiftCirculant n i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.sub_apply, sq]
  have hn_pos : 0 < n := hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hcol : ∀ j : Fin n,
      (∑ i : Fin n, (downshift n i j - downshiftCirculant n i j) ^ 2) =
        if j.1 + 1 < n then (1 / (n : ℝ)) ^ 2 else (((n - 1 : ℕ) : ℝ) / n) ^ 2 := by
    intro j
    let i₀ : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ hn_pos⟩
    have hother : ∀ i : Fin n, i ≠ i₀ →
        (downshift n i j - downshiftCirculant n i j) ^ 2 = 0 := fun i hi ↦ by
      have hi_mod : i.1 ≠ (j.1 + 1) % n := fun h ↦ hi (Fin.ext h)
      have hcirc : downshiftCirculant n i j = 0 := by simp [downshiftCirculant_apply, hi_mod]
      have hdown : downshift n i j = 0 := by
        rw [downshift_def]
        by_cases h0 : i = j
        · subst h0; exact tridiagToeplitz_apply_self _ _ _ _ _
        · by_cases hup : i.1 + 1 = j.1
          · exact tridiagToeplitz_apply_upper _ _ _ hup
          · by_cases hlo : j.1 + 1 = i.1
            · exfalso; apply hi_mod
              rw [Nat.mod_eq_of_lt (by rw [hlo]; exact i.isLt), hlo]
            · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
              exact tridiagToeplitz_apply_of_dist_gt _ _ _ (by omega)
      rw [hdown, hcirc, sub_zero, zero_pow two_ne_zero]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hother i hi)
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
    by_cases hlt : j.1 + 1 < n
    · rw [ite_eq_left hlt]
      have hi₀_eq : j.1 + 1 = i₀.1 := by dsimp [i₀]; rw [Nat.mod_eq_of_lt hlt]
      have hdown : downshift n i₀ j = 1 := by
        rw [downshift_def]; exact tridiagToeplitz_apply_lower _ _ _ hi₀_eq
      have hcirc : downshiftCirculant n i₀ j = ((n - 1 : ℕ) : ℝ) / n := by
        simp [downshiftCirculant_apply, i₀]
      rw [hdown, hcirc, show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one]]
      congr 1; field_simp; ring
    · rw [ite_eq_right hlt]
      have hj_eq : j.1 + 1 = n := by have := j.isLt; omega
      have hi₀_0 : i₀.1 = 0 := by dsimp [i₀]; rw [hj_eq, Nat.mod_self]
      have hdown : downshift n i₀ j = 0 := by
        rw [downshift_def]
        by_cases h0 : i₀ = j
        · rw [h0]; exact tridiagToeplitz_apply_self _ _ _ _ _
        · have hne : i₀.1 ≠ j.1 := Fin.val_ne_of_ne h0
          rw [hi₀_0] at hne
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne.symm)) with h1 | hlt1
          · exact tridiagToeplitz_apply_upper _ _ _ (by rw [hi₀_0]; exact h1)
          · exact tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by rw [hi₀_0]; exact hlt1))
      have hcirc : downshiftCirculant n i₀ j = ((n - 1 : ℕ) : ℝ) / n := by
        simp [downshiftCirculant_apply, i₀]
      rw [hdown, hcirc, zero_sub, neg_sq]
  rw [hnorm]
  simp_rw [hcol]
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n)
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hsplit : (Finset.univ : Finset (Fin n)) = insert jlast S := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, jlast]
    have := j.isLt; omega
  have hjnot : jlast ∉ S := by
    simp only [S, jlast, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcardS : S.card = n - 1 := by
    have himg : S.card = (S.image Fin.val).card :=
      (Finset.card_image_of_injective S Fin.val_injective).symm
    have hEq : S.image Fin.val = Finset.range (n - 1) := by
      ext r
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun hr ↦ ⟨⟨r, by omega⟩, by dsimp; omega, rfl⟩⟩
    rw [himg, hEq, Finset.card_range]
  rw [hsplit, Finset.sum_insert hjnot, ite_eq_right (by dsimp only [jlast]; omega)]
  have hS_sum : ∑ j ∈ S, (if j.1 + 1 < n then (1 / (n : ℝ)) ^ 2 else (((n - 1 : ℕ) : ℝ) / n) ^ 2) =
      ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2 := by
    have hconst : ∑ j ∈ S, (if j.1 + 1 < n then (1 / (n : ℝ)) ^ 2
          else (((n - 1 : ℕ) : ℝ) / n) ^ 2) = ∑ _j ∈ S, (1 / (n : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_filter.mp hj).2
    rw [hconst, Finset.sum_const, hcardS, nsmul_eq_mul]
  rw [hS_sum, show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one]]
  field_simp; ring

private lemma downshift_toeplitzNormalDist_sq_ge_two {c : ℤ → ℝ}
    (hN : (toeplitz 2 c)ᵀ * toeplitz 2 c = toeplitz 2 c * (toeplitz 2 c)ᵀ)
    (hnorm : ‖downshift 2 - toeplitz 2 c‖ ^ 2 =
      ∑ p : Fin 2 × Fin 2, (downshift 2 p.1 p.2 - toeplitz 2 c p.1 p.2) ^ 2) :
    ((2 - 1 : ℕ) : ℝ) / 2 ≤ ‖downshift 2 - toeplitz 2 c‖ ^ 2 := by
  have h00 := congr_fun (congr_fun hN 0) 0
  simp only [Matrix.mul_apply, transpose_apply, toeplitz_apply, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, zero_sub, neg_zero] at h00
  have hc1 : c 1 ^ 2 = c (-1) ^ 2 := by nlinarith
  have hsub : (downshift 2 (1 : Fin 2) 0 - toeplitz 2 c 1 0) ^ 2 +
        (downshift 2 0 (1 : Fin 2) - toeplitz 2 c 0 1) ^ 2 ≤
      ‖downshift 2 - toeplitz 2 c‖ ^ 2 := by
    rw [hnorm]
    let S : Finset (Fin 2 × Fin 2) := {(1, 0), (0, 1)}
    have hsum_le : ∑ p ∈ S, (downshift 2 p.1 p.2 - toeplitz 2 c p.1 p.2) ^ 2 ≤
        ∑ p : Fin 2 × Fin 2, (downshift 2 p.1 p.2 - toeplitz 2 c p.1 p.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
    have hS : ∑ p ∈ S, (downshift 2 p.1 p.2 - toeplitz 2 c p.1 p.2) ^ 2 =
        (downshift 2 (1 : Fin 2) 0 - toeplitz 2 c 1 0) ^ 2 +
          (downshift 2 0 (1 : Fin 2) - toeplitz 2 c 0 1) ^ 2 := by
      dsimp [S]; rw [Finset.sum_insert (by decide), Finset.sum_singleton]; simp
    linarith
  have hd10 : downshift 2 (1 : Fin 2) 0 = 1 := by
    rw [downshift_def]; exact tridiagToeplitz_apply_lower _ _ _ rfl
  have hd01 : downshift 2 0 (1 : Fin 2) = 0 := by
    rw [downshift_def]; exact tridiagToeplitz_apply_upper _ _ _ rfl
  rw [hd10, hd01, show toeplitz 2 c (1 : Fin 2) 0 = c 1 by simp,
    show toeplitz 2 c 0 (1 : Fin 2) = c (-1) by simp] at hsub
  norm_num
  nlinarith [sq_nonneg (2 * c 1 - 1)]

private lemma toeplitz_normal_bal_of_succ {m : ℕ} (hm2 : 2 ≤ m) {c : ℤ → ℝ}
    (hN : (toeplitz (m + 1) c)ᵀ * toeplitz (m + 1) c =
      toeplitz (m + 1) c * (toeplitz (m + 1) c)ᵀ) :
    c 1 ^ 2 + c (m : ℤ) ^ 2 = c (-1) ^ 2 + c (-(m : ℤ)) ^ 2 := by
  have h00 := congr_fun (congr_fun hN 0) 0
  have h11 := congr_fun (congr_fun hN ⟨1, by omega⟩) ⟨1, by omega⟩
  have hL0 : ((toeplitz (m + 1) c)ᵀ * toeplitz (m + 1) c) 0 0 =
      (∑ r : Fin m, c (r.1 : ℤ) ^ 2) + c (m : ℤ) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by simp [transpose_apply, sq]
    · simp [transpose_apply, sq]
  have hR0 : (toeplitz (m + 1) c * (toeplitz (m + 1) c)ᵀ) 0 0 =
      (∑ r : Fin m, c (-(r.1 : ℤ)) ^ 2) + c (-(m : ℤ)) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by simp [transpose_apply, sq]
    · simp [transpose_apply, sq]
  have hL1 : ((toeplitz (m + 1) c)ᵀ * toeplitz (m + 1) c) ⟨1, by omega⟩ ⟨1, by omega⟩ =
      c (-1) ^ 2 + ∑ r : Fin m, c (r.1 : ℤ) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    congr 1
    · simp [transpose_apply, sq]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [transpose_apply, toeplitz_apply]
      have hsub : ((r.succ : Fin (m + 1)) : ℤ) - (⟨1, by omega⟩ : Fin (m + 1)) = (r.1 : ℤ) := by
        simp only [Fin.val_succ]; omega
      rw [hsub, sq]
  have hR1 : (toeplitz (m + 1) c * (toeplitz (m + 1) c)ᵀ) ⟨1, by omega⟩ ⟨1, by omega⟩ =
      c 1 ^ 2 + ∑ r : Fin m, c (-(r.1 : ℤ)) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    congr 1
    · simp [transpose_apply, sq]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [transpose_apply, toeplitz_apply]
      have hsub : ((⟨1, by omega⟩ : Fin (m + 1)) : ℤ) - (r.succ : Fin (m + 1)) = -(r.1 : ℤ) := by
        simp only [Fin.val_succ]; omega
      rw [hsub, sq]
  rw [hL0, hR0] at h00
  rw [hL1, hR1] at h11
  linarith

private lemma downshift_toeplitzNormalDist_sq_ge_succ {m : ℕ} (hm2 : 2 ≤ m) {c : ℤ → ℝ}
    (hN : (toeplitz (m + 1) c)ᵀ * toeplitz (m + 1) c =
      toeplitz (m + 1) c * (toeplitz (m + 1) c)ᵀ)
    (hnorm : ‖downshift (m + 1) - toeplitz (m + 1) c‖ ^ 2 =
      ∑ p : Fin (m + 1) × Fin (m + 1),
        (downshift (m + 1) p.1 p.2 - toeplitz (m + 1) c p.1 p.2) ^ 2) :
    ((m + 1 - 1 : ℕ) : ℝ) / (m + 1 : ℕ) ≤ ‖downshift (m + 1) - toeplitz (m + 1) c‖ ^ 2 := by
  have hbal := toeplitz_normal_bal_of_succ hm2 hN
  let S₁ : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.image fun r : Fin m ↦ (r.succ, r.castSucc)
  let S₂ : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.image fun r : Fin m ↦ (r.castSucc, r.succ)
  let p₃ : Fin (m + 1) × Fin (m + 1) := (Fin.last m, 0)
  let p₄ : Fin (m + 1) × Fin (m + 1) := (0, Fin.last m)
  have hdiff_S₁ : ∀ p ∈ S₁, (p.1 : ℤ) - p.2 = 1 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    simp [Fin.val_succ, Fin.val_castSucc]
  have hdiff_S₂ : ∀ p ∈ S₂, (p.1 : ℤ) - p.2 = -1 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    simp [Fin.val_succ, Fin.val_castSucc]
  have hdiff_p₃ : (p₃.1 : ℤ) - p₃.2 = (m : ℤ) := by simp [p₃]
  have hdiff_p₄ : (p₄.1 : ℤ) - p₄.2 = -(m : ℤ) := by simp [p₄]
  have hp₃_not : p₃ ∉ S₁ ∪ S₂ := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · linarith [hdiff_S₁ p₃ h1, hdiff_p₃]
    · linarith [hdiff_S₂ p₃ h2, hdiff_p₃]
  have hp₄_not : p₄ ∉ insert p₃ (S₁ ∪ S₂) := fun h ↦ by
    rcases Finset.mem_insert.mp h with heq | h12
    · have : (p₄.1 : ℤ) - p₄.2 = (p₃.1 : ℤ) - p₃.2 := congrArg (fun q ↦ (q.1 : ℤ) - q.2) heq
      linarith [hdiff_p₃, hdiff_p₄]
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · linarith [hdiff_S₁ p₄ h1, hdiff_p₄]
      · linarith [hdiff_S₂ p₄ h2, hdiff_p₄]
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    linarith [hdiff_S₁ p h1, hdiff_S₂ p h2]
  let f : Fin (m + 1) × Fin (m + 1) → ℝ :=
    fun p ↦ (downshift (m + 1) p.1 p.2 - toeplitz (m + 1) c p.1 p.2) ^ 2
  have hsub : ∑ p ∈ insert p₄ (insert p₃ (S₁ ∪ S₂)), f p ≤
      ‖downshift (m + 1) - toeplitz (m + 1) c‖ ^ 2 := by
    rw [hnorm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hS₁ : ∑ p ∈ S₁, f p = (m : ℝ) * (1 - c 1) ^ 2 := by
    have hinj : Function.Injective (fun r : Fin m ↦ (r.succ, r.castSucc)) := fun r₁ r₂ heq ↦
      Fin.ext (by simpa using congrArg (fun q : Fin (m + 1) × Fin (m + 1) ↦ q.2.1) heq)
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
    have hterm : ∀ r : Fin m, f (r.succ, r.castSucc) = (1 - c 1) ^ 2 := fun r ↦ by
      dsimp only [f]
      have hlo : (r.castSucc : Fin (m + 1)).1 + 1 = (r.succ : Fin (m + 1)).1 := by
        simp [Fin.val_castSucc, Fin.val_succ]
      rw [show downshift (m + 1) r.succ r.castSucc = 1 by
          rw [downshift_def]; exact tridiagToeplitz_apply_lower _ _ _ hlo,
        show toeplitz (m + 1) c r.succ r.castSucc = c 1 by
          rw [toeplitz_apply, show ((r.succ : Fin (m + 1)) : ℤ) - r.castSucc = 1 by
            simp [Fin.val_succ, Fin.val_castSucc]]]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS₂ : ∑ p ∈ S₂, f p = (m : ℝ) * c (-1) ^ 2 := by
    have hinj : Function.Injective (fun r : Fin m ↦ (r.castSucc, r.succ)) := fun r₁ r₂ heq ↦
      Fin.ext (by simpa using congrArg (fun q : Fin (m + 1) × Fin (m + 1) ↦ q.1.1) heq)
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
    have hterm : ∀ r : Fin m, f (r.castSucc, r.succ) = c (-1) ^ 2 := fun r ↦ by
      dsimp only [f]
      have hup : (r.castSucc : Fin (m + 1)).1 + 1 = (r.succ : Fin (m + 1)).1 := by
        simp [Fin.val_castSucc, Fin.val_succ]
      rw [show downshift (m + 1) r.castSucc r.succ = 0 by
          rw [downshift_def]; exact tridiagToeplitz_apply_upper _ _ _ hup,
        show toeplitz (m + 1) c r.castSucc r.succ = c (-1) by
          rw [toeplitz_apply, show ((r.castSucc : Fin (m + 1)) : ℤ) - r.succ = -1 by
            simp [Fin.val_succ, Fin.val_castSucc]], zero_sub, neg_sq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp₃_val : f p₃ = c (m : ℤ) ^ 2 := by
    dsimp only [f, p₃]
    have hdown : downshift (m + 1) (Fin.last m) 0 = 0 := by
      rw [downshift_def]; exact tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by simp; omega))
    rw [hdown, show toeplitz (m + 1) c (Fin.last m) 0 = c (m : ℤ) by simp, zero_sub, neg_sq]
  have hp₄_val : f p₄ = c (-(m : ℤ)) ^ 2 := by
    dsimp only [f, p₄]
    have hdown : downshift (m + 1) 0 (Fin.last m) = 0 := by
      rw [downshift_def]; exact tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by simp; omega))
    rw [hdown, show toeplitz (m + 1) c 0 (Fin.last m) = c (-(m : ℤ)) by simp, zero_sub, neg_sq]
  rw [Finset.sum_insert hp₄_not, Finset.sum_insert hp₃_not, Finset.sum_union hdisj12,
    hS₁, hS₂, hp₃_val, hp₄_val] at hsub
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hstep1 : (m : ℝ) * (1 - c 1) ^ 2 + c 1 ^ 2 ≤
      (m : ℝ) * (1 - c 1) ^ 2 + (m : ℝ) * c (-1) ^ 2 + c (m : ℤ) ^ 2 + c (-(m : ℤ)) ^ 2 := by
    have h1 : c (-1) ^ 2 * ((m : ℝ) - 1) ≥ 0 := mul_nonneg (sq_nonneg _) hm1_nn
    nlinarith [sq_nonneg (c (m : ℤ)), hbal]
  have hstep2 : (m : ℝ) / ((m : ℝ) + 1) ≤ (m : ℝ) * (1 - c 1) ^ 2 + c 1 ^ 2 := by
    rw [div_le_iff₀ hm_pos]
    nlinarith [sq_nonneg (((m : ℝ) + 1) * c 1 - (m : ℝ))]
  have hnat : (((m + 1 - 1 : ℕ) : ℝ) / (m + 1 : ℕ)) = (m : ℝ) / ((m : ℝ) + 1) := by simp
  rw [hnat]
  linarith

/-- Sharp lower bound for the non-banded Toeplitz structured distance to normality of
`downshift n`: every normal Toeplitz matrix `N` satisfies `(n - 1) / n ≤ ‖downshift n - N‖²`
(`1 ≤ n`). -/
theorem downshift_toeplitzNormalDist_sq_ge {n : ℕ} (hn : 1 ≤ n) {N : Matrix (Fin n) (Fin n) ℝ}
    (hT : N.IsToeplitz) (hN : Nᵀ * N = N * Nᵀ) :
    ((n - 1 : ℕ) : ℝ) / n ≤ ‖downshift n - N‖ ^ 2 := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hneq : n = 1 := by omega
    subst hneq; simp
  · obtain ⟨c, rfl⟩ := (isToeplitz_iff_exists_toeplitz N).mp hT
    have hnorm : ‖downshift n - toeplitz n c‖ ^ 2 =
        ∑ p : Fin n × Fin n, (downshift n p.1 p.2 - toeplitz n c p.1 p.2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
        ← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p _ ↦ by simp [Matrix.sub_apply, sq]
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · exact downshift_toeplitzNormalDist_sq_ge_two hN hnorm
    · cases n with
      | zero => omega
      | succ m => exact downshift_toeplitzNormalDist_sq_ge_succ (by omega) hN hnorm

/-- Suite of distance and spectral identities for the `n × n` downshift matrix `downshift n`
(`1 ≤ n`), comparing non-banded normal Toeplitz distance, unstructured and structured PSD
distances, spectral-shift PSD approximation, and zero-matrix distance. -/
theorem downshift_example_properties {n : ℕ} (hn : 1 ≤ n) : (
    let T : Matrix (Fin n) (Fin n) ℝ := downshift n
    let T₁ : Matrix (Fin n) (Fin n) ℝ :=
      bandedToeplitzSymPart n 1 (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ 0)
    let Tapprox : Matrix (Fin n) (Fin n) ℝ := approxPsdTridiag n 1 0 0
    let hT₁ : T₁.IsHermitian :=
      isHermitian_bandedToeplitzSymPart (n := n) (k := 1) (fun _ ↦ 1) 0 (fun _ ↦ 0)
    let hTapprox : Tapprox.IsHermitian := isHermitian_approxPsdTridiag n 1 0 0
    let toeplitzNormalSet := {N : Matrix (Fin n) (Fin n) ℝ | N.IsToeplitz ∧ Nᵀ * N = N * Nᵀ}
    sInf ((fun N ↦ ‖T - N‖) '' toeplitzNormalSet) ^ 2 = ((n - 1 : ℕ) : ℝ) / n ∧
      psdDist T ^ 2 = 3 * ((n - 1 : ℕ) : ℝ) / 4 ∧
      Tapprox = tridiagToeplitz n (1 / 2) (Real.cos (Real.pi / ((n : ℝ) + 1))) (1 / 2) ∧
      Tapprox ∈ bandedToeplitzPsdSet n 1 ∧
      ‖T - Tapprox‖ ^ 2 = (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 +
        ((n - 1 : ℕ) : ℝ) / 2 ∧
      ∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2 =
        (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 ∧
      ∑ i : Fin (Fintype.card (Fin n)),
          (hT₁.eigenvalues₀ i - hT₁.isHermitian_posSemidefPart.eigenvalues₀ i) ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 4 ∧
      ‖T - (0 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = ((n - 1 : ℕ) : ℝ) ∧
      ∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - 0) ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 2 ∧
      psdDist T ^ 2 ≤ bandedToeplitzPsdDist n 1 T ^ 2 ∧
      bandedToeplitzPsdDist n 1 T ^ 2 ≤ ‖T‖ ^ 2) := by
  intro T T₁ Tapprox hT₁ hTapprox toeplitzNormalSet
  have hcos_nn : 0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := cos_pi_div_add_one_nonneg hn
  have htoep_dist_sq :
      sInf ((fun N ↦ ‖T - N‖) '' toeplitzNormalSet) ^ 2 = ((n - 1 : ℕ) : ℝ) / n := by
    have hle : sInf ((fun N ↦ ‖T - N‖) '' toeplitzNormalSet) ≤ ‖T - downshiftCirculant n‖ :=
      csInf_le ⟨0, by rintro _ ⟨M, _, rfl⟩; exact norm_nonneg _⟩
        ⟨downshiftCirculant n, downshiftCirculant_isToeplitz_normal n, rfl⟩
    have hge : ‖T - downshiftCirculant n‖ ≤ sInf ((fun N ↦ ‖T - N‖) '' toeplitzNormalSet) := by
      refine le_csInf ⟨‖T - 0‖, 0, ⟨isToeplitz_zero, by simp⟩, rfl⟩ ?_
      rintro _ ⟨N, hN, rfl⟩
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [show T = downshift n from rfl, downshiftCirculant_dist_sq hn]
      exact downshift_toeplitzNormalDist_sq_ge hn hN.1 hN.2
    rw [le_antisymm hle hge]
    exact downshiftCirculant_dist_sq hn
  have hpsd_sq : psdDist T ^ 2 = 3 * ((n - 1 : ℕ) : ℝ) / 4 := by
    dsimp only [T]
    rw [downshift_def, psdDist_tridiagToeplitz_zero_diag_sq hn 1 0]
    ring
  have hTapprox_eq :
      Tapprox = tridiagToeplitz n (1 / 2) (Real.cos (Real.pi / ((n : ℝ) + 1))) (1 / 2) := by
    dsimp only [Tapprox]
    rw [approxPsdTridiag_eq_tridiagToeplitz, tridiagShift_def]
    have harg : |(1 : ℝ) + 0| * Real.cos (Real.pi / ((n : ℝ) + 1)) - 0 =
        Real.cos (Real.pi / ((n : ℝ) + 1)) := by norm_num
    rw [harg, max_eq_right hcos_nn]
    norm_num
  have hTapprox_mem : Tapprox ∈ bandedToeplitzPsdSet n 1 :=
    approxPsdTridiag_mem_psdSet hn 1 0 0
  have hdiff_sq : ‖T - Tapprox‖ ^ 2 =
      (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 + ((n - 1 : ℕ) : ℝ) / 2 := by
    have hsub : T - Tapprox =
        bandedToeplitz n 1 (fun _ ↦ 1 / 2) (-Real.cos (Real.pi / ((n : ℝ) + 1)))
          (fun _ ↦ -(1 / 2)) := by
      rw [show T = bandedToeplitz n 1 (fun _ ↦ 1) 0 (fun _ ↦ 0) from rfl, hTapprox_eq,
        tridiagToeplitz_def, bandedToeplitz_sub]
      congr 1
      · ext _; simp only [Pi.sub_apply]; ring
      · ring
      · ext _; simp only [Pi.sub_apply]; ring
    rw [hsub, frobenius_norm_sq_bandedToeplitz hn]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have heig_congr : ∀ {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
      (hB : B.IsHermitian), A = B → ∀ i, hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
    intro A B hA hB hAB i; subst hAB; rfl
  have hT1_eq : T₁ = tridiagToeplitz n (1 / 2) 0 (1 / 2) := by
    dsimp only [T₁]; rw [bandedToeplitzSymPart_def, bandedToeplitz_one_eq_tridiagToeplitz]; norm_num
  have hT1_eig : ∀ i : Fin (Fintype.card (Fin n)),
      hT₁.eigenvalues₀ i = (isHermitian_tridiagToeplitz_symm n (1 / 2) 0).eigenvalues₀ i :=
    heig_congr hT₁ (isHermitian_tridiagToeplitz_symm n (1 / 2) 0) hT1_eq
  have hTap_eig : ∀ i : Fin (Fintype.card (Fin n)),
      hTapprox.eigenvalues₀ i =
        (isHermitian_tridiagToeplitz_symm n (1 / 2)
          (Real.cos (Real.pi / ((n : ℝ) + 1)))).eigenvalues₀ i :=
    heig_congr hTapprox _ hTapprox_eq
  have hspec_approx :
      ∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2 =
        (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 := by
    have hterm : ∀ i : Fin (Fintype.card (Fin n)),
        (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2 =
          Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 := fun i ↦ by
      rw [hT1_eig i, hTap_eig i, eigenvalues₀_tridiagToeplitz_symm,
        eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def, tridiagSymmEig_def]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hspec_pos :
      ∑ i : Fin (Fintype.card (Fin n)),
          (hT₁.eigenvalues₀ i - hT₁.isHermitian_posSemidefPart.eigenvalues₀ i) ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 4 := by
    have hpart_eig : ∀ i : Fin (Fintype.card (Fin n)),
        (hT₁.eigenvalues₀ i - hT₁.isHermitian_posSemidefPart.eigenvalues₀ i) ^ 2 =
          if hT₁.eigenvalues₀ i < 0 then hT₁.eigenvalues₀ i ^ 2 else 0 := fun i ↦ by
      rw [hT₁.eigenvalues₀_posSemidefPart i]
      split_ifs with hlt
      · rw [max_eq_right hlt.le, sub_zero]
      · rw [max_eq_left (not_lt.mp hlt), sub_self, zero_pow two_ne_zero]
    simp_rw [hpart_eig]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let hhalf : (tridiagToeplitz n (1 / 2 : ℝ) 0 (1 / 2)).IsHermitian :=
      isHermitian_tridiagToeplitz_symm n (1 / 2) 0
    have hsum_reidx :
        ∑ i : Fin (Fintype.card (Fin n)),
            (if hT₁.eigenvalues₀ i < 0 then hT₁.eigenvalues₀ i ^ 2 else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ hhalf.eigenvalues j < 0),
            hhalf.eigenvalues j ^ 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_equiv e (fun i ↦ ?_) (fun i _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hhalf, ← hT1_eig i]
      · rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hhalf, ← hT1_eig i]
    rw [hsum_reidx, sum_neg_sq_eigenvalues_tridiagToeplitz_zero_diag]
    ring
  have hT_norm_sq : ‖T‖ ^ 2 = ((n - 1 : ℕ) : ℝ) := by
    rw [show T = bandedToeplitz n 1 (fun _ ↦ 1) 0 (fun _ ↦ 0) from rfl,
      frobenius_norm_sq_bandedToeplitz hn]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have hTzero_sq : ‖T - (0 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = ((n - 1 : ℕ) : ℝ) := by
    rw [sub_zero, hT_norm_sq]
  have hspec_zero :
      ∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - 0) ^ 2 = ((n - 1 : ℕ) : ℝ) / 2 := by
    simp_rw [sub_zero]
    rw [← frobenius_norm_sq_eq_sum_sq_eigenvalues₀ hT₁]
    dsimp only [T₁]
    rw [bandedToeplitzSymPart_def, frobenius_norm_sq_bandedToeplitz hn]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have hlo : psdDist T ^ 2 ≤ bandedToeplitzPsdDist n 1 T ^ 2 := by
    have hle := psdDist_le_bandedToeplitzPsdDist n 1 T
    nlinarith [psdDist_nonneg T]
  have hup : bandedToeplitzPsdDist n 1 T ^ 2 ≤ ‖T‖ ^ 2 := by
    have h0 := bandedToeplitzPsdDist_le_of_mem (zero_mem_bandedToeplitzPsdSet n 1 :
      (0 : Matrix (Fin n) (Fin n) ℝ) ∈ bandedToeplitzPsdSet n 1) (A := T)
    rw [sub_zero] at h0
    nlinarith [bandedToeplitzPsdDist_nonneg n 1 T]
  exact ⟨htoep_dist_sq, hpsd_sq, hTapprox_eq, hTapprox_mem, hdiff_sq, hspec_approx, hspec_pos,
    hTzero_sq, hspec_zero, hlo, hup⟩

end Example3

/-! ### 2. Tridiagonal vs. Banded Bounds at `n = 15` (Example 4) -/

section Example4

/-- Symmetric tridiagonal Toeplitz matrix `T_{(1)}(p) = (15; 1; 0.05, p, 0.05)`. -/
@[expose] def ex3Matrix (p : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  tridiagToeplitz 15 (1 / 20) p (1 / 20)

theorem ex3Matrix_def (p : ℝ) : ex3Matrix p = tridiagToeplitz 15 (1 / 20) p (1 / 20) := rfl

/-- Constant upper bound `d₁ = ((15 - 1) / 2)(0.05 + 0.05)² = 0.07` for the `15 × 15` symmetric
tridiagonal Toeplitz family `ex3Matrix p`. -/
def ex3D1 : ℝ := ((15 - 1 : ℕ) : ℝ) / 2 * ((1 / 20 : ℝ) + 1 / 20) ^ 2

theorem ex3D1_eq : ex3D1 = 7 / 100 := by
  dsimp [ex3D1]
  norm_num

/-- General banded-shift bound `d₂(p) = 15 max(0, |0.05 + 0.05| - p)²` for `ex3Matrix p`. -/
@[expose] def ex3D2Banded (p : ℝ) : ℝ := (15 : ℝ) * max 0 (|((1 / 20 : ℝ) + 1 / 20)| - p) ^ 2

theorem ex3D2Banded_def (p : ℝ) :
    ex3D2Banded p = (15 : ℝ) * max 0 (|((1 / 20 : ℝ) + 1 / 20)| - p) ^ 2 := rfl

/-- Refined tridiagonal-shift bound `d₂'(p) = 15 max(0, |0.05 + 0.05| cos(π / 16) - p)²` for
`ex3Matrix p`. -/
@[expose] def ex3D2Tridiag (p : ℝ) : ℝ :=
  (15 : ℝ) * max 0 (|((1 / 20 : ℝ) + 1 / 20)| * Real.cos (Real.pi / 16) - p) ^ 2

theorem ex3D2Tridiag_def (p : ℝ) :
    ex3D2Tridiag p =
      (15 : ℝ) * max 0 (|((1 / 20 : ℝ) + 1 / 20)| * Real.cos (Real.pi / 16) - p) ^ 2 := rfl

/-- Both the general banded and refined tridiagonal upper bounds hold for `ex3Matrix p` whenever
`0 < p`. -/
theorem ex3_upper_bounds {p : ℝ} (hp : 0 < p) :
    bandedToeplitzPsdDist 15 1 (ex3Matrix p) ^ 2 ≤ min ex3D1 (ex3D2Banded p) ∧
      bandedToeplitzPsdDist 15 1 (ex3Matrix p) ^ 2 ≤ min ex3D1 (ex3D2Tridiag p) := by
  have hgen := bandedToeplitz_psdDist_sq_upper_of_pos (n := 15) (k := 1) (by norm_num)
    (fun _ ↦ 1 / 20) hp (fun _ ↦ 1 / 20)
  have htri := tridiag_psdDist_sq_upper_of_pos (n := 15) (by norm_num) (1 / 20) hp (1 / 20)
  have hd1 : ∑ j : Fin 1, ((15 - (j.1 + 1) : ℕ) : ℝ) * ((1 / 20 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) =
      ex3D1 := by
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, ex3D1]; ring
  have hd1t : ((15 - 1 : ℕ) : ℝ) * ((1 / 20 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) = ex3D1 := by
    dsimp only [ex3D1]; ring
  have hd2b : ((15 : ℕ) : ℝ) * max 0 ((∑ j : Fin 1, |(1 / 20 : ℝ) + 1 / 20|) - p) ^ 2 +
        ∑ j : Fin 1, ((15 - (j.1 + 1) : ℕ) : ℝ) / 2 * ((1 / 20 : ℝ) - 1 / 20) ^ 2 =
      ex3D2Banded p := by
    simp [ex3D2Banded]
  have hd2t : ((15 : ℕ) : ℝ) * max 0 (|(1 / 20 : ℝ) + 1 / 20| *
          Real.cos (Real.pi / (((15 : ℕ) : ℝ) + 1)) - p) ^ 2 +
        ((15 - 1 : ℕ) : ℝ) / 2 * ((1 / 20 : ℝ) - 1 / 20) ^ 2 = ex3D2Tridiag p := by
    rw [ex3D2Tridiag_def]; norm_num
  have hmat1 : bandedToeplitz 15 1 (fun _ ↦ (1 / 20 : ℝ)) p (fun _ ↦ 1 / 20) = ex3Matrix p := rfl
  have hmat2 : tridiagToeplitz 15 (1 / 20) p (1 / 20) = ex3Matrix p := rfl
  rw [hmat1, hd1, hd2b] at hgen
  rw [hmat2, hd1t, hd2t] at htri
  exact ⟨hgen, htri⟩

private lemma cos_pi_div_sixteen_bounds :
    (0.98077 : ℝ) < Real.cos (Real.pi / 16) ∧ Real.cos (Real.pi / 16) < 0.98080 := by
  have hpi := Real.pi_pos
  have hsqrt2_lo : (1.4142 : ℝ) < √2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn := Real.sqrt_nonneg 2
    nlinarith
  have hsqrt2_hi : √2 < (1.4143 : ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn := Real.sqrt_nonneg 2
    nlinarith
  let c8 := Real.cos (Real.pi / 8)
  let c16 := Real.cos (Real.pi / 16)
  have hc8_nn : 0 ≤ c8 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc16_nn : 0 ≤ c16 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc8_sq : 2 * c8 ^ 2 - 1 = √2 / 2 := by
    dsimp [c8]
    rw [← Real.cos_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hc16_sq : 2 * c16 ^ 2 - 1 = c8 := by
    dsimp [c8, c16]
    rw [← Real.cos_two_mul, show 2 * (Real.pi / 16) = Real.pi / 8 by ring]
  have hc8_lo : (0.92385 : ℝ) < c8 := by nlinarith
  have hc8_hi : c8 < (0.9239 : ℝ) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- For all `p ∈ [0.02, 0.05]`, the tridiagonal shift bound `ex3D2Tridiag p` is strictly
sharper than the general banded bound `ex3D2Banded p`. -/
theorem ex3_tridiag_sharper {p : ℝ} (hp : p ∈ Set.Icc (0.02 : ℝ) 0.05) :
    ex3D2Tridiag p < ex3D2Banded p := by
  have hcos_lt : Real.cos (Real.pi / 16) < 1 := by
    have hpi := Real.pi_pos
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, hpi.le⟩
    have hmem16 : Real.pi / 16 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    simpa [Real.cos_zero] using Real.strictAntiOn_cos hmem0 hmem16 (by linarith)
  have hcos_lo := cos_pi_div_sixteen_bounds.1
  have habs : |(1 / 20 : ℝ) + 1 / 20| = 1 / 10 := by norm_num
  have hpos1 : 0 < (1 / 10 : ℝ) * Real.cos (Real.pi / 16) - p := by linarith [hp.2]
  have hpos2 : 0 < (1 / 10 : ℝ) - p := by linarith [hp.2]
  rw [ex3D2Tridiag_def, ex3D2Banded_def, habs, max_eq_right hpos1.le, max_eq_right hpos2.le]
  nlinarith

/-- Concrete benchmark values at `p = 0.03`:
`ex3D1 = 0.07`, `ex3D2Banded 0.03 = 0.0735`, and `0.06950 < ex3D2Tridiag 0.03 < 0.06955`. -/
theorem ex3_at_0_03 :
    ex3D1 = 0.07 ∧
      ex3D2Banded 0.03 = 0.0735 ∧
      0.06950 < ex3D2Tridiag 0.03 ∧ ex3D2Tridiag 0.03 < 0.06955 := by
  have hd1 : ex3D1 = 0.07 := by rw [ex3D1_eq]; norm_num
  have hd2b : ex3D2Banded 0.03 = 0.0735 := by rw [ex3D2Banded_def]; norm_num
  have hb := cos_pi_div_sixteen_bounds
  have habs : |(1 / 20 : ℝ) + 1 / 20| = 1 / 10 := by norm_num
  have hpos : 0 < (1 / 10 : ℝ) * Real.cos (Real.pi / 16) - 0.03 := by linarith [hb.1]
  have hd2t_eq : ex3D2Tridiag 0.03 = 15 * ((1 / 10 : ℝ) * Real.cos (Real.pi / 16) - 0.03) ^ 2 := by
    rw [ex3D2Tridiag_def, habs, max_eq_right hpos.le]
  refine ⟨hd1, hd2b, ?_, ?_⟩ <;> rw [hd2t_eq]
  · nlinarith [hb.1]
  · nlinarith [hb.2]

end Example4

end Papers.arxiv_2204_05812
