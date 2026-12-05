module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2211_06133.BoundarySystems

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# 1D O2 Boundary-System Invertibility, Equivalence, and Density Accuracy

Formalization of Section 3 (`tex/theory.tex`, lines 246–394) of
Qing Xia, *Local-basis Difference Potentials Method for elliptic PDEs in complex geometry*
(`arXiv:2211.06133v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sherman–Morrison–Woodbury invertibility & uniform `ℓ^∞` stability (`theory.tex:290-389`)**:
   `l1d2h_inv_rowSum_le`, `l1d2h_inv_col_zero`, `l1d2h_inv_col_last`, `dirichletO2Step1Matrix`,
   `isUnit_dirichletO2Step1Matrix`, `dirichletO2Step1Matrix_inv_rowSum_le`,
   `dirichletO2Step1Matrix_inv_col_last`, `dirichletO2Matrix`, `isUnit_dirichletO2Matrix`,
   `dirichletO2Matrix_inv_rowSum_le`, `dirichletO2Matrix_inv_linftyOpNorm_le`,
   `thm_O2_density_accuracy`, `thm_O2_density_accuracy_phi1Node`, and `o4_nonnegativity_failure`
   (`theory.tex:391-393`).
2. **Coupled `BoundaryEqs1DO2` equivalence (`schemes.tex:229-235`, `theory.tex:301-320`)**:
   `dirichletO2RHS`, `boundaryEqs1DO2_iff_dirichletO2Matrix`, and `existsUnique_boundaryEqs1DO2`.
3. **End-to-end `O(h²)` accuracy on `C⁴` solutions**:
   `thm_O2_density_accuracy_continuous` and `localDpm_1dO2_dirichlet_error_le` on `N⁺ = [1, N]`.

## Formalization Notes (`arXiv:2211.06133v1`)

- `theory.tex:375, 379`: omits `h²` in `[A₀⁻¹]_{21} = h²` and writes `=` for `≤` in `(379)`; our
  proof computes exact closed-form end columns of `A₀⁻¹` and `A₁⁻¹` and bounds `M⁻¹` directly.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_06133

/-! ### 1. Two-Stage Sherman–Morrison–Woodbury Invertibility & Uniform `ℓ^∞` Stability -/

section ShermanMorrisonStability

private def stdBasis (N : ℕ) (k : Fin N) : Fin N → ℝ := fun i ↦ if i = k then 1 else 0

private lemma stdBasis_apply (N : ℕ) (k i : Fin N) :
    stdBasis N k i = if i = k then 1 else 0 := rfl

private lemma mulVec_stdBasis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k i : Fin N) :
    (A *ᵥ stdBasis N k) i = A i k := by
  simp [Matrix.mulVec, dotProduct, stdBasis_apply]

private lemma inv_entry_of_mulVec_stdBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A)
    (k : Fin N) (c : Fin N → ℝ) (hc : A *ᵥ c = stdBasis N k) (j : Fin N) :
    A⁻¹ j k = c j := by
  have hcol : A⁻¹ *ᵥ stdBasis N k = c := by
    rw [← hc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
  simpa only [mulVec_stdBasis] using congr_fun hcol j

private def rowSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin N, |A i k|

private lemma abs_mulVec_le_rowSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    {B : ℝ} (hx : ∀ k : Fin N, |x k| ≤ B) (i : Fin N) :
    |(A *ᵥ x) i| ≤ rowSum A i * B := by
  rw [Matrix.mulVec, dotProduct, rowSum, Finset.sum_mul]
  calc |∑ k : Fin N, A i k * x k|
      ≤ ∑ k : Fin N, |A i k * x k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin N, |A i k| * |x k| := by simp_rw [abs_mul]
    _ ≤ ∑ k : Fin N, |A i k| * B :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)

private lemma sum_fin_ite_val {N : ℕ} (m : ℕ) (hm : m < N) (f : Fin N → ℝ) :
    (∑ k : Fin N, if k.1 = m then f k else 0) = f ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro k _ hk; exact ite_eq_right (fun hv ↦ hk (Fin.ext hv))
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_fin_ite_add_eq {N : ℕ} (d : ℕ) (hd0 : 0 < d) (hdN : d ≤ N) (f : Fin N → ℝ) :
    (∑ k : Fin N, if k.1 + d = N then f k else 0) = f ⟨N - d, by omega⟩ := by
  simp_rw [show ∀ k : Fin N, (k.1 + d = N) ↔ (k.1 = N - d) from fun _ ↦ by omega]
  exact sum_fin_ite_val (N - d) (by omega) f

private lemma sum_two_zero_one {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (v : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = 0 then a else if j.1 = 1 then b else 0) * v j) =
      a * v ⟨0, by omega⟩ + b * v ⟨1, by omega⟩ := by
  have hsplit : ∀ j : Fin N, (if j.1 = 0 then a else if j.1 = 1 then b else 0) * v j =
      (if j.1 = 0 then a * v j else 0) + (if j.1 = 1 then b * v j else 0) := fun j ↦ by
    split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_fin_ite_val 0 (by omega) (fun j ↦ a * v j),
    sum_fin_ite_val 1 (by omega) (fun j ↦ b * v j)]

private lemma sum_two_last {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (v : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 + 2 = N then a else if j.1 + 1 = N then b else 0) * v j) =
      a * v ⟨N - 2, by omega⟩ + b * v ⟨N - 1, by omega⟩ := by
  have hsplit : ∀ j : Fin N, (if j.1 + 2 = N then a else if j.1 + 1 = N then b else 0) * v j =
      (if j.1 + 2 = N then a * v j else 0) + (if j.1 + 1 = N then b * v j else 0) := fun j ↦ by
    split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_fin_ite_add_eq 2 (by omega) (by omega) (fun j ↦ a * v j),
    sum_fin_ite_add_eq 1 (by omega) (by omega) (fun j ↦ b * v j)]

private lemma sherman_morrison_rowSum_le {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsUnit B)
    {u v : Fin N → ℝ} (hd : 1 + v ⬝ᵥ (B⁻¹ *ᵥ u) ≠ 0) {L R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i : Fin N, ∑ k : Fin N, |B⁻¹ i k| ≤ L)
    (hratio : ∀ j : Fin N, |(B⁻¹ *ᵥ u) j| / |1 + v ⬝ᵥ (B⁻¹ *ᵥ u)| ≤ R)
    (hvB : ∑ k : Fin N, |(v ᵥ* B⁻¹) k| ≤ L + 1) (j : Fin N) :
    ∑ k : Fin N, |(B + Matrix.vecMulVec u v)⁻¹ j k| ≤ (R + 1) * L + R := by
  have hinv := Matrix.sherman_morrison_inv hB hd
  calc ∑ k : Fin N, |(B + Matrix.vecMulVec u v)⁻¹ j k|
      ≤ ∑ k : Fin N, (|B⁻¹ j k| +
          |(1 + v ⬝ᵥ (B⁻¹ *ᵥ u))⁻¹ * ((B⁻¹ *ᵥ u) j * (v ᵥ* B⁻¹) k)|) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [hinv, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
          exact abs_sub _ _
    _ = (∑ k : Fin N, |B⁻¹ j k|) +
          (|(B⁻¹ *ᵥ u) j| / |1 + v ⬝ᵥ (B⁻¹ *ᵥ u)|) * (∑ k : Fin N, |(v ᵥ* B⁻¹) k|) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_mul, abs_inv, div_eq_inv_mul]; ring
    _ ≤ L + R * (L + 1) :=
        add_le_add (hrow j) (mul_le_mul (hratio j) hvB
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hR)
    _ = (R + 1) * L + R := by ring

private lemma convex_vecMul_sum_le {N : ℕ} (B_inv : Matrix (Fin N) (Fin N) ℝ)
    (r₁ r₂ k₀ : Fin N) {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1)
    (hr₁ : ∑ k : Fin N, |B_inv r₁ k| ≤ L) (hr₂ : ∑ k : Fin N, |B_inv r₂ k| ≤ L)
    {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, w k = α * B_inv r₁ k + β * B_inv r₂ k - (if k = k₀ then 1 else 0)) :
    ∑ k : Fin N, |w k| ≤ L + 1 := by
  have hterm : ∀ k : Fin N,
      |w k| ≤ α * |B_inv r₁ k| + β * |B_inv r₂ k| + (if k = k₀ then 1 else 0) := fun k ↦ by
    rw [hw k]
    have h1 := abs_sub (α * B_inv r₁ k + β * B_inv r₂ k) (if k = k₀ then (1 : ℝ) else 0)
    have h2 := abs_add_le (α * B_inv r₁ k) (β * B_inv r₂ k)
    have h3 : |(if k = k₀ then (1 : ℝ) else 0)| = if k = k₀ then 1 else 0 := by
      split_ifs <;> norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] at h2
    linarith
  have hdelta : (∑ k : Fin N, if k = k₀ then (1 : ℝ) else 0) = 1 := by simp
  calc ∑ k : Fin N, |w k|
      ≤ ∑ k : Fin N, (α * |B_inv r₁ k| + β * |B_inv r₂ k| + (if k = k₀ then 1 else 0)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = α * (∑ k : Fin N, |B_inv r₁ k|) + β * (∑ k : Fin N, |B_inv r₂ k|) +
          (∑ k : Fin N, if k = k₀ then (1 : ℝ) else 0) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ α * L + β * L + 1 := by rw [hdelta]; nlinarith
    _ = L + 1 := by linear_combination L * hsum

private lemma l1d2h_zero_mulVec_affine {N : ℕ} (h : ℝ) (α β : ℝ) (i : Fin N) :
    (l1d2h N h 0 *ᵥ fun r : Fin N ↦ α * (r.1 : ℝ) + β) i =
      (-(if i.1 = 0 then -α + β else 0) - (if i.1 + 1 = N then α * (N : ℝ) + β else 0)) /
        h ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ α * t + β
  have hpred : dirichletExt (fun r : Fin N ↦ f (r.1 : ℝ)) ((i.1 : ℤ) - 1) =
      f ((i.1 : ℝ) - 1) - (if i.1 = 0 then -α + β else 0) := by
    rw [dirichletExt_def]; split_ifs with h1 h2 h3
    · omega
    · have : (((i.1 : ℤ) - 1).toNat : ℤ) = (i.1 : ℤ) - 1 := Int.toNat_of_nonneg h1.1
      rw [show ((((i.1 : ℤ) - 1).toNat : ℕ) : ℝ) = (i.1 : ℝ) - 1 by exact_mod_cast this]; ring
    · rw [h3, Nat.cast_zero]; dsimp only [f]; ring
    · omega
  have hsucc : dirichletExt (fun r : Fin N ↦ f (r.1 : ℝ)) ((i.1 : ℤ) + 1) =
      f ((i.1 : ℝ) + 1) - (if i.1 + 1 = N then α * (N : ℝ) + β else 0) := by
    rw [dirichletExt_def]; split_ifs with h1 h2 h3
    · omega
    · have : (((i.1 : ℤ) + 1).toNat : ℤ) = (i.1 : ℤ) + 1 := Int.toNat_of_nonneg h1.1
      rw [show ((((i.1 : ℤ) + 1).toNat : ℕ) : ℝ) = (i.1 : ℝ) + 1 by exact_mod_cast this]; ring
    · have hcast : (i.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h3
      dsimp only [f]; rw [hcast]; ring
    · omega
  change (l1d2h N h 0 *ᵥ fun r : Fin N ↦ f (r.1 : ℝ)) i = _
  rw [show l1d2h N h 0 = (1 / h ^ 2) • k1d2h N by rw [l1d2h_def, zero_smul, sub_zero],
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, k1d2h_mulVec, hpred, hsucc]
  dsimp only [f]; ring

/-- Every row sum of `(l1d2h N h 0)⁻¹` is bounded by `((N + 1) * h)² / 8` for `0 < N`, `0 < h`. -/
theorem l1d2h_inv_rowSum_le {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h) (i : Fin N) :
    ∑ k : Fin N, |(l1d2h N h 0)⁻¹ i k| ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 := by
  let A := l1d2h N h 0
  have hA : IsUnit A := isUnit_l1d2h N hh.ne' le_rfl
  let s : Fin N → ℝ := fun k ↦ if 0 ≤ A⁻¹ i k then 1 else -1
  have hs_abs : ∀ k : Fin N, |s k| = 1 := fun k ↦ by dsimp [s]; split_ifs <;> norm_num
  have hsum_eq : ∑ k : Fin N, |A⁻¹ i k| = (A⁻¹ *ᵥ s) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [s]; split_ifs with hnn
    · rw [abs_of_nonneg hnn, mul_one]
    · rw [abs_of_neg (lt_of_not_ge hnn), mul_neg_one]
  have hAu : A *ᵥ (A⁻¹ *ᵥ s) = s := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.one_mulVec]
  have hsup : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun j ↦ |(A *ᵥ (A⁻¹ *ᵥ s)) j|) ≤ 1 := by
    rw [hAu]; exact Finset.sup'_le _ _ fun j _ ↦ by rw [hs_abs j]
  have hbd := l1d2h_linf_bound hN hh le_rfl (A⁻¹ *ᵥ s) i
  have hnonneg : 0 ≤ ∑ k : Fin N, |A⁻¹ i k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  calc ∑ k : Fin N, |A⁻¹ i k| = |(A⁻¹ *ᵥ s) i| := by rw [← hsum_eq, abs_of_nonneg hnonneg]
    _ ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 *
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ |(A *ᵥ (A⁻¹ *ᵥ s)) j|) := hbd
    _ ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 * 1 := mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = (((N : ℝ) + 1) * h) ^ 2 / 8 := mul_one _

/-- Exact closed-form first column of `(l1d2h N h 0)⁻¹`:
`((l1d2h N h 0)⁻¹) j 0 = -h² * ((N - j) / (N + 1))` (`0 < N`, `0 < h`). -/
theorem l1d2h_inv_col_zero {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h) (j : Fin N) :
    (l1d2h N h 0)⁻¹ j ⟨0, hN⟩ = -h ^ 2 * (((N : ℝ) - (j.1 : ℝ)) / ((N : ℝ) + 1)) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  refine inv_entry_of_mulVec_stdBasis (isUnit_l1d2h N hh.ne' le_rfl) ⟨0, hN⟩
    (fun r ↦ -h ^ 2 * (((N : ℝ) - (r.1 : ℝ)) / ((N : ℝ) + 1))) ?_ j
  ext i
  have haff := l1d2h_zero_mulVec_affine h (h ^ 2 / ((N : ℝ) + 1))
    (-h ^ 2 * (N : ℝ) / ((N : ℝ) + 1)) i
  have hfun : (fun r : Fin N ↦ -h ^ 2 * (((N : ℝ) - (r.1 : ℝ)) / ((N : ℝ) + 1))) =
      fun r : Fin N ↦ h ^ 2 / ((N : ℝ) + 1) * (r.1 : ℝ) + -h ^ 2 * (N : ℝ) / ((N : ℝ) + 1) := by
    ext r; ring
  rw [hfun, haff, stdBasis_apply]
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0, ite_eq_left (Fin.ext hi0)]; split_ifs <;> field_simp <;> ring
  · rw [ite_eq_right hi0, ite_eq_right (fun h' ↦ hi0 (congrArg Fin.val h'))]
    split_ifs <;> field_simp <;> ring

/-- Exact closed-form last column of `(l1d2h N h 0)⁻¹`:
`((l1d2h N h 0)⁻¹) j (N - 1) = -h² * ((j + 1) / (N + 1))` (`0 < N`, `0 < h`). -/
theorem l1d2h_inv_col_last {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h) (j : Fin N) :
    (l1d2h N h 0)⁻¹ j ⟨N - 1, Nat.sub_lt hN one_pos⟩ =
      -h ^ 2 * (((j.1 : ℝ) + 1) / ((N : ℝ) + 1)) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  refine inv_entry_of_mulVec_stdBasis (isUnit_l1d2h N hh.ne' le_rfl) ⟨N - 1, Nat.sub_lt hN one_pos⟩
    (fun r ↦ -h ^ 2 * (((r.1 : ℝ) + 1) / ((N : ℝ) + 1))) ?_ j
  ext i
  have haff := l1d2h_zero_mulVec_affine h (-h ^ 2 / ((N : ℝ) + 1)) (-h ^ 2 / ((N : ℝ) + 1)) i
  have hfun : (fun r : Fin N ↦ -h ^ 2 * (((r.1 : ℝ) + 1) / ((N : ℝ) + 1))) =
      fun r : Fin N ↦ -h ^ 2 / ((N : ℝ) + 1) * (r.1 : ℝ) + -h ^ 2 / ((N : ℝ) + 1) := by
    ext r; ring
  rw [hfun, haff, stdBasis_apply]
  have hz : -(-h ^ 2 / ((N : ℝ) + 1)) + -h ^ 2 / ((N : ℝ) + 1) = 0 := by ring
  rw [hz, ite_self]
  by_cases hiN : i.1 + 1 = N
  · rw [ite_eq_left hiN, ite_eq_left (Fin.ext (by dsimp; omega))]; field_simp; ring
  · rw [ite_eq_right hiN,
      ite_eq_right (fun h' ↦ hiN (by have := congrArg Fin.val h'; dsimp at this; omega))]; ring

private noncomputable def step1UpdateVec (N : ℕ) (h φ₁a φ₂a : ℝ) : Fin N → ℝ :=
  fun k ↦ (if k.1 = 0 then φ₁a + 2 / h ^ 2 else 0) + (if k.1 = 1 then φ₂a - 1 / h ^ 2 else 0)

/-- Intermediate matrix `A₁` obtained from `A₀ = l1d2h N h 0` by replacing row `0` with the left
boundary equation `u₁ φ₁(a) + u₂ φ₂(a) = u_a` (`theory.tex:321`). -/
noncomputable def dirichletO2Step1Matrix (N : ℕ) (h φ₁a φ₂a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0) else l1d2h N h 0 i j

theorem dirichletO2Step1Matrix_def (N : ℕ) (h φ₁a φ₂a : ℝ) :
    dirichletO2Step1Matrix N h φ₁a φ₂a = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0)
      else l1d2h N h 0 i j := by rfl

@[simp, grind =]
theorem dirichletO2Step1Matrix_apply (N : ℕ) (h φ₁a φ₂a : ℝ) (i j : Fin N) :
    dirichletO2Step1Matrix N h φ₁a φ₂a i j =
      if i.1 = 0 then (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0)
      else l1d2h N h 0 i j := by rfl

/-- Full 1D O2 boundary-system matrix `M` (`theory.tex:311-318`): row `0` encodes
`u₁ φ₁(a) + u₂ φ₂(a) = u_a`, interior rows `1 ≤ i ≤ N - 2` encode the second-order Laplacian
`(u_{i-1} - 2 u_i + u_{i+1}) / h²`, and row `N - 1` encodes
`u_{N-1} φ_{N-1}(b) + u_N φ_N(b) = u_b`. -/
noncomputable def dirichletO2Matrix (N : ℕ) (h φ₁a φ₂a φN₁b φNb : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0)
    else if i.1 + 1 = N then (if j.1 + 2 = N then φN₁b else if j.1 + 1 = N then φNb else 0)
    else l1d2h N h 0 i j

theorem dirichletO2Matrix_def (N : ℕ) (h φ₁a φ₂a φN₁b φNb : ℝ) :
    dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0)
      else if i.1 + 1 = N then (if j.1 + 2 = N then φN₁b else if j.1 + 1 = N then φNb else 0)
      else l1d2h N h 0 i j := by rfl

@[simp, grind =]
theorem dirichletO2Matrix_apply (N : ℕ) (h φ₁a φ₂a φN₁b φNb : ℝ) (i j : Fin N) :
    dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb i j =
      if i.1 = 0 then (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0)
      else if i.1 + 1 = N then (if j.1 + 2 = N then φN₁b else if j.1 + 1 = N then φNb else 0)
      else l1d2h N h 0 i j := by rfl

private lemma dirichletO2Step1Matrix_eq_add_vecMulVec {N : ℕ} (hN : 2 ≤ N) (h φ₁a φ₂a : ℝ) :
    dirichletO2Step1Matrix N h φ₁a φ₂a =
      l1d2h N h 0 + Matrix.vecMulVec (stdBasis N ⟨0, by omega⟩) (step1UpdateVec N h φ₁a φ₂a) := by
  ext i j
  simp only [dirichletO2Step1Matrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    stdBasis_apply, step1UpdateVec]
  by_cases hi : i.1 = 0
  · rw [ite_eq_left hi, ite_eq_left (Fin.ext hi), one_mul, l1d2h_apply, k1d2h_apply, hi]
    simp only [ite_self, Nat.add_eq_zero_iff]
    split_ifs <;> first | omega | ring
  · rw [ite_eq_right hi, ite_eq_right (fun h' ↦ hi (congrArg Fin.val h')), zero_mul, add_zero]

private lemma step1_denom_eq {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a : ℝ} (hsum : φ₁a + φ₂a = 1) :
    1 + step1UpdateVec N h φ₁a φ₂a ⬝ᵥ ((l1d2h N h 0)⁻¹ *ᵥ stdBasis N ⟨0, by omega⟩) =
      -h ^ 2 * (((N : ℝ) - φ₂a) / ((N : ℝ) + 1)) := by
  have h0 : 0 < N := by omega
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  simp_rw [dotProduct, mulVec_stdBasis, step1UpdateVec, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib,
    sum_fin_ite_val 0 h0 (fun k ↦ (φ₁a + 2 / h ^ 2) * (l1d2h N h 0)⁻¹ k ⟨0, h0⟩),
    sum_fin_ite_val 1 (by omega) (fun k ↦ (φ₂a - 1 / h ^ 2) * (l1d2h N h 0)⁻¹ k ⟨0, h0⟩),
    l1d2h_inv_col_zero h0 hh ⟨0, h0⟩, l1d2h_inv_col_zero h0 hh ⟨1, by omega⟩]
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [show φ₁a = 1 - φ₂a by linarith]; field_simp; ring

private lemma step1_denom_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum : φ₁a + φ₂a = 1) :
    1 + step1UpdateVec N h φ₁a φ₂a ⬝ᵥ ((l1d2h N h 0)⁻¹ *ᵥ stdBasis N ⟨0, by omega⟩) ≠ 0 := by
  rw [step1_denom_eq hN hh hsum]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_ne_zero (neg_ne_zero.mpr (pow_pos hh 2).ne') (div_ne_zero (by linarith) (by linarith))

private lemma step1_vecMul_inv_apply {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    (φ₁a φ₂a : ℝ) (k : Fin N) :
    (step1UpdateVec N h φ₁a φ₂a ᵥ* (l1d2h N h 0)⁻¹) k =
      φ₁a * (l1d2h N h 0)⁻¹ ⟨0, by omega⟩ k + φ₂a * (l1d2h N h 0)⁻¹ ⟨1, by omega⟩ k -
        (if k = ⟨0, by omega⟩ then 1 else 0) := by
  have h0 : 0 < N := by omega
  let A := l1d2h N h 0
  have hA : IsUnit A := isUnit_l1d2h N hh.ne' le_rfl
  have hAA : (A * A⁻¹) ⟨0, h0⟩ k = if k = ⟨0, h0⟩ then 1 else 0 := by
    simp [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_apply,
      eq_comm]
  have hrow0 : (A * A⁻¹) ⟨0, h0⟩ k =
      -(2 / h ^ 2) * A⁻¹ ⟨0, h0⟩ k + (1 / h ^ 2) * A⁻¹ ⟨1, by omega⟩ k := by
    rw [Matrix.mul_apply]
    have hsplit : ∀ r : Fin N, A ⟨0, h0⟩ r * A⁻¹ r k =
        (if r.1 = 0 then -(2 / h ^ 2) * A⁻¹ r k else 0) +
          (if r.1 = 1 then (1 / h ^ 2) * A⁻¹ r k else 0) := fun r ↦ by
      rw [show A = l1d2h N h 0 from rfl, l1d2h_apply, k1d2h_apply]
      dsimp only
      simp only [ite_self, Nat.add_eq_zero_iff]
      split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_fin_ite_val 0 h0 (fun r ↦ -(2 / h ^ 2) * A⁻¹ r k),
      sum_fin_ite_val 1 (by omega) (fun r ↦ (1 / h ^ 2) * A⁻¹ r k)]
  have hvec : (step1UpdateVec N h φ₁a φ₂a ᵥ* A⁻¹) k =
      (φ₁a + 2 / h ^ 2) * A⁻¹ ⟨0, h0⟩ k + (φ₂a - 1 / h ^ 2) * A⁻¹ ⟨1, by omega⟩ k := by
    rw [Matrix.vecMul, dotProduct]
    simp_rw [step1UpdateVec, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib,
      sum_fin_ite_val 0 h0 (fun r ↦ (φ₁a + 2 / h ^ 2) * A⁻¹ r k),
      sum_fin_ite_val 1 (by omega) (fun r ↦ (φ₂a - 1 / h ^ 2) * A⁻¹ r k)]; ring
  rw [hvec, ← hAA, hrow0]; ring

/-- Invertibility of the intermediate matrix `A₁ = dirichletO2Step1Matrix N h φ₁a φ₂a` via
Sherman–Morrison (`Matrix.sherman_morrison_isUnit_iff`). -/
theorem isUnit_dirichletO2Step1Matrix {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum : φ₁a + φ₂a = 1) :
    IsUnit (dirichletO2Step1Matrix N h φ₁a φ₂a) := by
  rw [dirichletO2Step1Matrix_eq_add_vecMulVec hN]
  exact (Matrix.sherman_morrison_isUnit_iff (isUnit_l1d2h N hh.ne' le_rfl) _ _).mpr
    (step1_denom_ne_zero hN hh hφ₁ hsum)

/-- Uniform `ℓ^∞` row-sum bound for `A₁⁻¹` (`theory.tex:368-371`):
for `2 ≤ N`, `0 < h`, `0 ≤ φ₁a`, `0 ≤ φ₂a`, `φ₁a + φ₂a = 1`,
`∑ k, |(A₁⁻¹) j k| ≤ 3 * (((N + 1) * h)² / 8) + 2`. -/
theorem dirichletO2Step1Matrix_inv_rowSum_le {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a : ℝ} (hφ₁ : 0 ≤ φ₁a) (hφ₂ : 0 ≤ φ₂a) (hsum : φ₁a + φ₂a = 1) (j : Fin N) :
    ∑ k : Fin N, |(dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ j k| ≤
      3 * ((((N : ℝ) + 1) * h) ^ 2 / 8) + 2 := by
  have h0 : 0 < N := by omega
  let A₀ := l1d2h N h 0
  let u₀ := stdBasis N ⟨0, h0⟩
  let v₀ := step1UpdateVec N h φ₁a φ₂a
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hratio : ∀ r : Fin N, |(A₀⁻¹ *ᵥ u₀) r| / |1 + v₀ ⬝ᵥ (A₀⁻¹ *ᵥ u₀)| ≤ 2 := fun r ↦ by
    rw [mulVec_stdBasis, l1d2h_inv_col_zero h0 hh r, step1_denom_eq hN hh hsum]
    have hr_le : (r.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.isLt.le
    have hden_pos : 0 < (N : ℝ) - φ₂a := by linarith
    have hN1_pos : 0 < (N : ℝ) + 1 := by linarith
    have hh2_pos : 0 < h ^ 2 := pow_pos hh 2
    rw [abs_mul, abs_neg, abs_of_pos hh2_pos, abs_of_nonneg (div_nonneg (by linarith) hN1_pos.le),
      abs_mul, abs_neg, abs_of_pos hh2_pos, abs_of_pos (div_pos hden_pos hN1_pos)]
    have hcancel : h ^ 2 * (((N : ℝ) - (r.1 : ℝ)) / ((N : ℝ) + 1)) /
        (h ^ 2 * (((N : ℝ) - φ₂a) / ((N : ℝ) + 1))) =
        ((N : ℝ) - (r.1 : ℝ)) / ((N : ℝ) - φ₂a) := by
      have := hh2_pos.ne'; have := hN1_pos.ne'; have := hden_pos.ne'; field_simp
    rw [hcancel, div_le_iff₀ hden_pos]
    have : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hvA := convex_vecMul_sum_le A₀⁻¹ ⟨0, h0⟩ ⟨1, by omega⟩ ⟨0, h0⟩ hφ₁ hφ₂ hsum
    (l1d2h_inv_rowSum_le h0 hh _) (l1d2h_inv_rowSum_le h0 hh _)
    (step1_vecMul_inv_apply hN hh φ₁a φ₂a)
  rw [dirichletO2Step1Matrix_eq_add_vecMulVec hN]
  have hbd := sherman_morrison_rowSum_le (isUnit_l1d2h N hh.ne' le_rfl)
    (step1_denom_ne_zero hN hh hφ₁ hsum) (by norm_num : (0 : ℝ) ≤ 2)
    (l1d2h_inv_rowSum_le h0 hh) hratio hvA j
  linarith

/-- Exact closed-form last column of `A₁⁻¹` (`dirichletO2Step1Matrix N h φ₁a φ₂a`):
`(A₁⁻¹) j (N - 1) = -h² * ((j - φ₂a) / (N - φ₂a))` for `2 ≤ N`, `0 < h`, `0 ≤ φ₁a`,
`φ₁a + φ₂a = 1`. -/
theorem dirichletO2Step1Matrix_inv_col_last {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum : φ₁a + φ₂a = 1) (j : Fin N) :
    (dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ j ⟨N - 1, by omega⟩ =
      -h ^ 2 * (((j.1 : ℝ) - φ₂a) / ((N : ℝ) - φ₂a)) := by
  let A₁ := dirichletO2Step1Matrix N h φ₁a φ₂a
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (N : ℝ) - φ₂a ≠ 0 := by linarith
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  let c : Fin N → ℝ := fun r ↦ -h ^ 2 * (((r.1 : ℝ) - φ₂a) / ((N : ℝ) - φ₂a))
  refine inv_entry_of_mulVec_stdBasis (isUnit_dirichletO2Step1Matrix hN hh hφ₁ hsum)
    ⟨N - 1, by omega⟩ c ?_ j
  ext i
  by_cases hi0 : i.1 = 0
  · have hi_ne : i ≠ ⟨N - 1, by omega⟩ := fun h' ↦ by
      have := congrArg Fin.val h'; dsimp at this; omega
    rw [stdBasis_apply, ite_eq_right hi_ne, Matrix.mulVec, dotProduct]
    have hcongr : (∑ k : Fin N, A₁ i k * c k) =
        ∑ k : Fin N, (if k.1 = 0 then φ₁a else if k.1 = 1 then φ₂a else 0) * c k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show A₁ = dirichletO2Step1Matrix N h φ₁a φ₂a from rfl,
          dirichletO2Step1Matrix_apply, ite_eq_left hi0]
    rw [hcongr, sum_two_zero_one hN φ₁a φ₂a c]
    dsimp only [c]; simp only [Nat.cast_zero, Nat.cast_one]
    rw [show φ₁a = 1 - φ₂a by linarith]; field_simp; ring
  · have hrow : (A₁ *ᵥ c) i = (l1d2h N h 0 *ᵥ c) i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show A₁ = dirichletO2Step1Matrix N h φ₁a φ₂a from rfl,
          dirichletO2Step1Matrix_apply, ite_eq_right hi0]
    have hfun : c = fun r : Fin N ↦
        -h ^ 2 / ((N : ℝ) - φ₂a) * (r.1 : ℝ) + h ^ 2 * φ₂a / ((N : ℝ) - φ₂a) := by
      ext r; dsimp [c]; ring
    rw [hrow, hfun,
      l1d2h_zero_mulVec_affine h (-h ^ 2 / ((N : ℝ) - φ₂a)) (h ^ 2 * φ₂a / ((N : ℝ) - φ₂a)) i,
      ite_eq_right hi0, stdBasis_apply]
    by_cases hiN : i.1 + 1 = N
    · rw [ite_eq_left hiN, ite_eq_left (Fin.ext (by dsimp; omega))]; field_simp; ring
    · rw [ite_eq_right hiN,
        ite_eq_right (fun h' ↦ hiN (by have := congrArg Fin.val h'; dsimp at this; omega))]
      ring

private noncomputable def step2UpdateVec (N : ℕ) (h φN₁b φNb : ℝ) : Fin N → ℝ :=
  fun k ↦ (if k.1 + 2 = N then φN₁b - 1 / h ^ 2 else 0) +
    (if k.1 + 1 = N then φNb + 2 / h ^ 2 else 0)

private lemma dirichletO2Matrix_eq_step1_add_vecMulVec {N : ℕ} (hN : 3 ≤ N)
    (h φ₁a φ₂a φN₁b φNb : ℝ) :
    dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb =
      dirichletO2Step1Matrix N h φ₁a φ₂a +
        Matrix.vecMulVec (stdBasis N ⟨N - 1, by omega⟩) (step2UpdateVec N h φN₁b φNb) := by
  ext i j
  simp only [dirichletO2Matrix_apply, dirichletO2Step1Matrix_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, stdBasis_apply, step2UpdateVec]
  by_cases hi0 : i.1 = 0
  · have hi_ne : i ≠ ⟨N - 1, by omega⟩ := fun h' ↦ by
      have := congrArg Fin.val h'; dsimp at this; omega
    rw [ite_eq_left hi0, ite_eq_left hi0, ite_eq_right hi_ne, zero_mul, add_zero]
  · rw [ite_eq_right hi0, ite_eq_right hi0]
    by_cases hiN : i.1 + 1 = N
    · rw [ite_eq_left hiN, ite_eq_left (Fin.ext (by dsimp; omega)), one_mul, l1d2h_apply,
        k1d2h_apply]
      simp only [ite_self]
      split_ifs <;> first | omega | ring
    · have hi' : i ≠ ⟨N - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; dsimp at this; omega
      rw [ite_eq_right hiN, ite_eq_right hi', zero_mul, add_zero]

private lemma step2_denom_eq {N : ℕ} (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a φN₁b φNb : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum_a : φ₁a + φ₂a = 1) (hsum_b : φN₁b + φNb = 1) :
    1 + step2UpdateVec N h φN₁b φNb ⬝ᵥ
        ((dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ *ᵥ stdBasis N ⟨N - 1, by omega⟩) =
      -h ^ 2 * (((N : ℝ) - 1 - φ₂a - φN₁b) / ((N : ℝ) - φ₂a)) := by
  have hN2 : 2 ≤ N := by omega
  have hN3_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (N : ℝ) - φ₂a ≠ 0 := by linarith
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  simp_rw [dotProduct, mulVec_stdBasis, step2UpdateVec, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib,
    sum_fin_ite_add_eq 2 (by omega) (by omega)
      (fun k ↦ (φN₁b - 1 / h ^ 2) * (dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ k ⟨N - 1, by omega⟩),
    sum_fin_ite_add_eq 1 (by omega) (by omega)
      (fun k ↦ (φNb + 2 / h ^ 2) * (dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ k ⟨N - 1, by omega⟩),
    dirichletO2Step1Matrix_inv_col_last hN2 hh hφ₁ hsum_a ⟨N - 2, by omega⟩,
    dirichletO2Step1Matrix_inv_col_last hN2 hh hφ₁ hsum_a ⟨N - 1, by omega⟩]
  have hcast2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  dsimp only
  rw [hcast2, hcast1, show φNb = 1 - φN₁b by linarith]; field_simp; ring

private lemma step2_denom_ne_zero {N : ℕ} (hN : 4 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a φN₁b φNb : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum_a : φ₁a + φ₂a = 1)
    (hφNb : 0 ≤ φNb) (hsum_b : φN₁b + φNb = 1) :
    1 + step2UpdateVec N h φN₁b φNb ⬝ᵥ
        ((dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ *ᵥ stdBasis N ⟨N - 1, by omega⟩) ≠ 0 := by
  rw [step2_denom_eq (by omega) hh hφ₁ hsum_a hsum_b]
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_ne_zero (neg_ne_zero.mpr (pow_pos hh 2).ne') (div_ne_zero (by linarith) (by linarith))

private lemma step2_vecMul_inv_apply {N : ℕ} (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum_a : φ₁a + φ₂a = 1) (φN₁b φNb : ℝ) (k : Fin N) :
    (step2UpdateVec N h φN₁b φNb ᵥ* (dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹) k =
      φN₁b * (dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ ⟨N - 2, by omega⟩ k +
        φNb * (dirichletO2Step1Matrix N h φ₁a φ₂a)⁻¹ ⟨N - 1, by omega⟩ k -
        (if k = ⟨N - 1, by omega⟩ then 1 else 0) := by
  let A₁ := dirichletO2Step1Matrix N h φ₁a φ₂a
  have hA₁ : IsUnit A₁ := isUnit_dirichletO2Step1Matrix (by omega) hh hφ₁ hsum_a
  have hAA : (A₁ * A₁⁻¹) ⟨N - 1, by omega⟩ k = if k = ⟨N - 1, by omega⟩ then 1 else 0 := by
    simp [Matrix.mul_nonsing_inv A₁ ((Matrix.isUnit_iff_isUnit_det A₁).mp hA₁), Matrix.one_apply,
      eq_comm]
  have hrowN : (A₁ * A₁⁻¹) ⟨N - 1, by omega⟩ k =
      (1 / h ^ 2) * A₁⁻¹ ⟨N - 2, by omega⟩ k - (2 / h ^ 2) * A₁⁻¹ ⟨N - 1, by omega⟩ k := by
    rw [Matrix.mul_apply]
    have hsplit : ∀ r : Fin N, A₁ ⟨N - 1, by omega⟩ r * A₁⁻¹ r k =
        (if r.1 + 2 = N then (1 / h ^ 2) * A₁⁻¹ r k else 0) +
          (if r.1 + 1 = N then -(2 / h ^ 2) * A₁⁻¹ r k else 0) := fun r ↦ by
      rw [show A₁ = dirichletO2Step1Matrix N h φ₁a φ₂a from rfl,
        dirichletO2Step1Matrix_apply, ite_eq_right (by dsimp; omega), l1d2h_apply, k1d2h_apply]
      simp only [ite_self]
      split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_fin_ite_add_eq 2 (by omega) (by omega) (fun r ↦ (1 / h ^ 2) * A₁⁻¹ r k),
      sum_fin_ite_add_eq 1 (by omega) (by omega) (fun r ↦ -(2 / h ^ 2) * A₁⁻¹ r k)]
    ring
  have hvec : (step2UpdateVec N h φN₁b φNb ᵥ* A₁⁻¹) k =
      (φN₁b - 1 / h ^ 2) * A₁⁻¹ ⟨N - 2, by omega⟩ k +
        (φNb + 2 / h ^ 2) * A₁⁻¹ ⟨N - 1, by omega⟩ k := by
    rw [Matrix.vecMul, dotProduct]
    simp_rw [step2UpdateVec, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib,
      sum_fin_ite_add_eq 2 (by omega) (by omega) (fun r ↦ (φN₁b - 1 / h ^ 2) * A₁⁻¹ r k),
      sum_fin_ite_add_eq 1 (by omega) (by omega) (fun r ↦ (φNb + 2 / h ^ 2) * A₁⁻¹ r k)]; ring
  rw [hvec, ← hAA, hrowN]; ring

/-- Invertibility of the full 1D O2 boundary-system matrix `M = dirichletO2Matrix` via the second
Sherman–Morrison rank-1 update (`theory.tex:377-381`). -/
theorem isUnit_dirichletO2Matrix {N : ℕ} (hN : 4 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a φN₁b φNb : ℝ} (hφ₁ : 0 ≤ φ₁a) (hsum_a : φ₁a + φ₂a = 1)
    (hφNb : 0 ≤ φNb) (hsum_b : φN₁b + φNb = 1) :
    IsUnit (dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb) := by
  rw [dirichletO2Matrix_eq_step1_add_vecMulVec (by omega)]
  exact (Matrix.sherman_morrison_isUnit_iff
    (isUnit_dirichletO2Step1Matrix (by omega) hh hφ₁ hsum_a) _ _).mpr
    (step2_denom_ne_zero hN hh hφ₁ hsum_a hφNb hsum_b)

/-- Uniform `ℓ^∞` row-sum bound for `M⁻¹ = (dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb)⁻¹`
(`theory.tex:377-381`): for `4 ≤ N`, `0 < h`, `0 ≤ φ₁a, φ₂a, φN₁b, φNb`, `φ₁a + φ₂a = 1`,
`φN₁b + φNb = 1`, `∑ k, |M⁻¹ j k| ≤ 12 * (((N + 1) * h)² / 8) + 11`. -/
theorem dirichletO2Matrix_inv_rowSum_le {N : ℕ} (hN : 4 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a φN₁b φNb : ℝ} (hφ₁ : 0 ≤ φ₁a) (hφ₂ : 0 ≤ φ₂a) (hsum_a : φ₁a + φ₂a = 1)
    (hφN₁ : 0 ≤ φN₁b) (hφNb : 0 ≤ φNb) (hsum_b : φN₁b + φNb = 1) (j : Fin N) :
    ∑ k : Fin N, |(dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb)⁻¹ j k| ≤
      12 * ((((N : ℝ) + 1) * h) ^ 2 / 8) + 11 := by
  have hN2 : 2 ≤ N := by omega
  let A₁ := dirichletO2Step1Matrix N h φ₁a φ₂a
  let u₁ := stdBasis N ⟨N - 1, by omega⟩
  let v₁ := step2UpdateVec N h φN₁b φNb
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hratio : ∀ r : Fin N, |(A₁⁻¹ *ᵥ u₁) r| / |1 + v₁ ⬝ᵥ (A₁⁻¹ *ᵥ u₁)| ≤ 3 := fun r ↦ by
    rw [mulVec_stdBasis, dirichletO2Step1Matrix_inv_col_last hN2 hh hφ₁ hsum_a r,
      step2_denom_eq (by omega) hh hφ₁ hsum_a hsum_b]
    have hden1_pos : 0 < (N : ℝ) - φ₂a := by linarith
    have hden2_pos : 0 < (N : ℝ) - 1 - φ₂a - φN₁b := by linarith
    have hh2_pos : 0 < h ^ 2 := pow_pos hh 2
    rw [abs_mul, abs_neg, abs_of_pos hh2_pos, abs_div, abs_of_pos hden1_pos,
      abs_mul, abs_neg, abs_of_pos hh2_pos, abs_of_pos (div_pos hden2_pos hden1_pos)]
    have hcancel : h ^ 2 * (|(r.1 : ℝ) - φ₂a| / ((N : ℝ) - φ₂a)) /
        (h ^ 2 * (((N : ℝ) - 1 - φ₂a - φN₁b) / ((N : ℝ) - φ₂a))) =
        |(r.1 : ℝ) - φ₂a| / ((N : ℝ) - 1 - φ₂a - φN₁b) := by
      have := hh2_pos.ne'; have := hden1_pos.ne'; have := hden2_pos.ne'; field_simp
    rw [hcancel, div_le_iff₀ hden2_pos]
    have hr_nn : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
    have hr_le : (r.1 : ℝ) ≤ (N : ℝ) - 1 := by
      have hcast : ((r.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.isLt
      push_cast at hcast; linarith
    have habs : |(r.1 : ℝ) - φ₂a| ≤ (N : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hvA := convex_vecMul_sum_le A₁⁻¹ ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩
    hφN₁ hφNb hsum_b (dirichletO2Step1Matrix_inv_rowSum_le hN2 hh hφ₁ hφ₂ hsum_a _)
    (dirichletO2Step1Matrix_inv_rowSum_le hN2 hh hφ₁ hφ₂ hsum_a _)
    (step2_vecMul_inv_apply (by omega) hh hφ₁ hsum_a φN₁b φNb)
  rw [dirichletO2Matrix_eq_step1_add_vecMulVec (by omega)]
  have hbd := sherman_morrison_rowSum_le (isUnit_dirichletO2Step1Matrix hN2 hh hφ₁ hsum_a)
    (step2_denom_ne_zero hN hh hφ₁ hsum_a hφNb hsum_b) (by norm_num : (0 : ℝ) ≤ 3)
    (dirichletO2Step1Matrix_inv_rowSum_le hN2 hh hφ₁ hφ₂ hsum_a) hratio hvA j
  linarith

/-- Induced `ℓ^∞` operator-norm bound `‖M⁻¹‖ ≤ (3 / 2) * ((N + 1) * h)² + 11` for
`M = dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb` (using Mathlib's `Matrix.linftyOpNormedAddCommGroup`
scoped locally). -/
theorem dirichletO2Matrix_inv_linftyOpNorm_le {N : ℕ} (hN : 4 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a φN₁b φNb : ℝ} (hφ₁ : 0 ≤ φ₁a) (hφ₂ : 0 ≤ φ₂a) (hsum_a : φ₁a + φ₂a = 1)
    (hφN₁ : 0 ≤ φN₁b) (hφNb : 0 ≤ φNb) (hsum_b : φN₁b + φNb = 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
    ‖(dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb)⁻¹‖ ≤
      (3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11 := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  let M := dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb
  dsimp only; rw [Matrix.linfty_opNorm_def]
  let B : NNReal := ⟨(3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11, by positivity⟩
  change ((Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖M⁻¹ i j‖₊ : NNReal) : ℝ) ≤ (B : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnNorm, Real.norm_eq_abs]
    change ∑ k : Fin N, |M⁻¹ j k| ≤ (3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11
    linarith [dirichletO2Matrix_inv_rowSum_le hN hh hφ₁ hφ₂ hsum_a hφN₁ hφNb hsum_b j])

/-- Linear-algebraic form of  (`theory.tex:248-389`): let
`M = dirichletO2Matrix` with `4 ≤ N`, `0 < h`, and convex boundary basis weights
`φ₁a, φ₂a ≥ 0` (`φ₁a + φ₂a = 1`) and `φN₁b, φNb ≥ 0` (`φN₁b + φNb = 1`).
If `M *ᵥ u_h = b_h` and `M *ᵥ u_exact = b_h + τ_h` with local truncation error
`|τ_h i| ≤ C_τ * h²`, then for every grid node `i : Fin N`,
`|u_h i - u_exact i| ≤ ((3 / 2) * ((N + 1) * h)² + 11) * C_τ * h²`. -/
theorem thm_O2_density_accuracy {N : ℕ} (hN : 4 ≤ N) {h : ℝ} (hh : 0 < h)
    {φ₁a φ₂a φN₁b φNb : ℝ}
    (hφ₁ : 0 ≤ φ₁a) (hφ₂ : 0 ≤ φ₂a) (hsum_a : φ₁a + φ₂a = 1)
    (hφN₁ : 0 ≤ φN₁b) (hφNb : 0 ≤ φNb) (hsum_b : φN₁b + φNb = 1)
    {u_h u_exact b_h τ_h : Fin N → ℝ} {C_τ : ℝ} (hC_τ : 0 ≤ C_τ)
    (hsol : dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb *ᵥ u_h = b_h)
    (hexact : dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb *ᵥ u_exact = b_h + τ_h)
    (hτ : ∀ i : Fin N, |τ_h i| ≤ C_τ * h ^ 2) :
    ∀ i : Fin N,
      |u_h i - u_exact i| ≤
        ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * C_τ * h ^ 2 := by
  let M := dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb
  have hM : IsUnit M := isUnit_dirichletO2Matrix hN hh hφ₁ hsum_a hφNb hsum_b
  have hdiff : M *ᵥ (u_h - u_exact) = -τ_h := by
    rw [Matrix.mulVec_sub, hsol, hexact]; ext i; simp
  have herr : u_h - u_exact = M⁻¹ *ᵥ (-τ_h) := by
    rw [← Matrix.one_mulVec (u_h - u_exact),
      ← Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      ← Matrix.mulVec_mulVec, hdiff]
  intro i
  rw [show u_h i - u_exact i = (M⁻¹ *ᵥ (-τ_h)) i from congr_fun herr i]
  have hnegτ : ∀ k : Fin N, |(-τ_h) k| ≤ C_τ * h ^ 2 := fun k ↦ by
    rw [Pi.neg_apply, abs_neg]; exact hτ k
  have hrow := dirichletO2Matrix_inv_rowSum_le hN hh hφ₁ hφ₂ hsum_a hφN₁ hφNb hsum_b i
  have hrow' : rowSum M⁻¹ i ≤ (3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11 := by
    dsimp [rowSum]; linarith
  calc |(M⁻¹ *ᵥ (-τ_h)) i|
      ≤ rowSum M⁻¹ i * (C_τ * h ^ 2) := abs_mulVec_le_rowSum M⁻¹ (-τ_h) hnegτ i
    _ ≤ ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * (C_τ * h ^ 2) :=
        mul_le_mul_of_nonneg_right hrow' (mul_nonneg hC_τ (sq_nonneg h))
    _ = ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * C_τ * h ^ 2 := by ring

/-- Concrete instantiation of `thm_O2_density_accuracy` with the 1D degree-1 local basis functions
`phi1Node` evaluated at arbitrary boundary points `a ∈ [x₁, x₂]` and `b ∈ [x_{N-1}, x_N]`
(`theory.tex:301-320`). -/
theorem thm_O2_density_accuracy_phi1Node {N : ℕ} (hN : 4 ≤ N) {x₀ h a b : ℝ} (hh : 0 < h)
    (ha : a ∈ Set.Icc (x₀ + (1 : ℤ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h))
    (hb : b ∈ Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
      (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h))
    {u_h u_exact b_h τ_h : Fin N → ℝ} {C_τ : ℝ} (hC_τ : 0 ≤ C_τ)
    (hsol : dirichletO2Matrix N h (phi1Node x₀ h 1 a) (phi1Node x₀ h 2 a)
      (phi1Node x₀ h ((N : ℤ) - 1) b) (phi1Node x₀ h (N : ℤ) b) *ᵥ u_h = b_h)
    (hexact : dirichletO2Matrix N h (phi1Node x₀ h 1 a) (phi1Node x₀ h 2 a)
      (phi1Node x₀ h ((N : ℤ) - 1) b) (phi1Node x₀ h (N : ℤ) b) *ᵥ u_exact = b_h + τ_h)
    (hτ : ∀ i : Fin N, |τ_h i| ≤ C_τ * h ^ 2) :
    ∀ i : Fin N,
      |u_h i - u_exact i| ≤
        ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * C_τ * h ^ 2 := by
  have hsum_a : phi1Node x₀ h 1 a + phi1Node x₀ h 2 a = 1 := phi1Node_partition x₀ hh 1 ha
  have hsum_b : phi1Node x₀ h ((N : ℤ) - 1) b + phi1Node x₀ h (N : ℤ) b = 1 := by
    simpa [sub_add_cancel] using phi1Node_partition x₀ hh ((N : ℤ) - 1) hb
  exact thm_O2_density_accuracy hN hh
    (phi1_nonneg h _) (phi1_nonneg h _) hsum_a
    (phi1_nonneg h _) (phi1_nonneg h _) hsum_b hC_τ hsol hexact hτ

/-- Remark (`theory.tex:391-393`): the Sherman–Morrison argument of `thm_O2_density_accuracy`
relies on the non-negativity of the O2 local basis functions `phi1`, which fails for the O4
piecewise-cubic local basis `phi3` (witnessed by `phi3_neg_witness`). -/
theorem o4_nonnegativity_failure : ∃ ξ : ℝ, phi3 1 ξ < 0 :=
  ⟨-3 / 2, phi3_neg_witness⟩

end ShermanMorrisonStability

/-! ### 2. Equivalence Between Coupled `BoundaryEqs1DO2` and `dirichletO2Matrix` -/

section BoundarySystemEquivalence

/-- Right-hand side vector `(u_a, f 2, ..., f (N - 1), u_b)` of the 1D O2 boundary system
(`theory.tex:304-306`). -/
def dirichletO2RHS (N : ℕ) (u_a u_b : ℝ) (f : ℤ → ℝ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 then u_a else if i.1 + 1 = N then u_b else f ((i.1 : ℤ) + 1)

theorem dirichletO2RHS_def (N : ℕ) (u_a u_b : ℝ) (f : ℤ → ℝ) :
    dirichletO2RHS N u_a u_b f =
      fun i ↦ if i.1 = 0 then u_a else if i.1 + 1 = N then u_b else f ((i.1 : ℤ) + 1) := by rfl

@[simp, grind =]
theorem dirichletO2RHS_apply (N : ℕ) (u_a u_b : ℝ) (f : ℤ → ℝ) (i : Fin N) :
    dirichletO2RHS N u_a u_b f i =
      if i.1 = 0 then u_a else if i.1 + 1 = N then u_b else f ((i.1 : ℤ) + 1) := by rfl

private lemma phi1_eq_zero_of_abs_ge {h ξ : ℝ} (hξ : h ≤ |ξ|) : phi1 h ξ = 0 := by
  rw [phi1_def]
  split_ifs with h1 h2
  · rw [abs_of_nonpos h1.2] at hξ; linarith [h1.1]
  · rcases eq_or_lt_of_le h2.2 with rfl | hlt
    · simp
    · rw [abs_of_pos h2.1] at hξ; linarith
  · rfl

private lemma phi1Node_eq_zero_of_abs_ge {x₀ h x : ℝ} {j : ℤ}
    (hx : h ≤ |x - (x₀ + (j : ℝ) * h)|) : phi1Node x₀ h j x = 0 := by
  rw [phi1Node_def]; exact phi1_eq_zero_of_abs_ge hx

private lemma gamma_uniform1DGrid_O2_eq {N : ℕ} (hN : 4 ≤ N) :
    gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) =
      ({1, 2, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ) := by
  have hstrip : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) =
      Finset.Icc 1 2 ∪ Finset.Icc ((N : ℤ) - 2 + 1) (N : ℤ) := by
    simpa using gamma_uniform1DGrid_strip (N := N) (n := 1) le_rfl (by omega)
  rw [hstrip]; ext z
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma gamma_O2_sum_four {N : ℕ} (hN : 4 ≤ N)
    (u_γ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ) (w : ℤ → ℝ) :
    let S := gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1))
    let h1 : (1 : ℤ) ∈ S := by simp [S, gamma_uniform1DGrid_O2_eq hN]
    let h2 : (2 : ℤ) ∈ S := by simp [S, gamma_uniform1DGrid_O2_eq hN]
    let hN1 : (N : ℤ) - 1 ∈ S := by simp [S, gamma_uniform1DGrid_O2_eq hN]
    let hN0 : (N : ℤ) ∈ S := by simp [S, gamma_uniform1DGrid_O2_eq hN]
    (∑ x : S, u_γ x * w x.1) =
      u_γ ⟨1, h1⟩ * w 1 + u_γ ⟨2, h2⟩ * w 2 +
        u_γ ⟨(N : ℤ) - 1, hN1⟩ * w ((N : ℤ) - 1) + u_γ ⟨(N : ℤ), hN0⟩ * w (N : ℤ) := by
  intro S h1 h2 hN1 hN0
  let g : ℤ → ℝ := fun z ↦ zeroExtOn S u_γ z * w z
  have hsub : (∑ x : S, u_γ x * w x.1) = ∑ z ∈ S, g z := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach S g]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp [g]; rw [zeroExtOn_coe]
  change (∑ x : S, u_γ x * w x.1) = _
  rw [hsub, show S = ({1, 2, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ) from gamma_uniform1DGrid_O2_eq hN,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
  dsimp only [g]
  rw [zeroExtOn_of_mem u_γ h1, zeroExtOn_of_mem u_γ h2,
    zeroExtOn_of_mem u_γ hN1, zeroExtOn_of_mem u_γ hN0]; ring

private lemma dirichletO2Matrix_mulVec {N : ℕ} (hN : 3 ≤ N)
    (h φ₁a φ₂a φN₁b φNb : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb *ᵥ v) i =
      if hi0 : i.1 = 0 then φ₁a * v ⟨0, by omega⟩ + φ₂a * v ⟨1, by omega⟩
      else if hiN : i.1 + 1 = N then φN₁b * v ⟨N - 2, by omega⟩ + φNb * v ⟨N - 1, by omega⟩
      else (v ⟨i.1 - 1, by omega⟩ - 2 * v i + v ⟨i.1 + 1, by omega⟩) / h ^ 2 := by
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_left hi0, Matrix.mulVec, dotProduct]
    have hcongr : (∑ j : Fin N, dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb i j * v j) =
        ∑ j : Fin N, (if j.1 = 0 then φ₁a else if j.1 = 1 then φ₂a else 0) * v j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [dirichletO2Matrix_apply, ite_eq_left hi0]
    rw [hcongr, sum_two_zero_one (by omega) φ₁a φ₂a v]
  · rw [dite_eq_right hi0]
    by_cases hiN : i.1 + 1 = N
    · rw [dite_eq_left hiN, Matrix.mulVec, dotProduct]
      have hcongr : (∑ j : Fin N, dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb i j * v j) =
          ∑ j : Fin N, (if j.1 + 2 = N then φN₁b else if j.1 + 1 = N then φNb else 0) * v j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [dirichletO2Matrix_apply, ite_eq_right hi0, ite_eq_left hiN]
      rw [hcongr, sum_two_last (by omega) φN₁b φNb v]
    · rw [dite_eq_right hiN]
      have hrow : (dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb *ᵥ v) i = (l1d2h N h 0 *ᵥ v) i := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [dirichletO2Matrix_apply, ite_eq_right hi0, ite_eq_right hiN]
      let jm : Fin N := ⟨i.1 - 1, by omega⟩
      let jp : Fin N := ⟨i.1 + 1, by omega⟩
      have hjm : (i.1 : ℤ) - 1 = (jm.1 : ℤ) := by dsimp [jm]; omega
      have hjp : (i.1 : ℤ) + 1 = (jp.1 : ℤ) := by dsimp [jp]
      rw [hrow, show l1d2h N h 0 = (1 / h ^ 2) • k1d2h N by rw [l1d2h_def, zero_smul, sub_zero],
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, k1d2h_mulVec, hjm, hjp,
        dirichletExt_cast, dirichletExt_cast]
      dsimp only [jm, jp]; ring

private lemma dirichletExt_shift_op1DO2 {N : ℕ} (hN : 4 ≤ N)
    {h φ₁a φ₂a φN₁b φNb u_a u_b : ℝ} {f : ℤ → ℝ} {v : Fin N → ℝ}
    (hMv : dirichletO2Matrix N h φ₁a φ₂a φN₁b φNb *ᵥ v = dirichletO2RHS N u_a u_b f)
    {x : ℤ} (hx : x ∈ Finset.Icc 2 ((N : ℤ) - 1)) :
    op1DO2 h (fun k ↦ dirichletExt v (k - 1)) x = f x := by
  rw [Finset.mem_Icc] at hx
  let idx : Fin N := ⟨(x - 1).toNat, by omega⟩
  have hi0 : idx.1 ≠ 0 := by dsimp [idx]; omega
  have hiN : idx.1 + 1 ≠ N := by dsimp [idx]; omega
  have hrow := congr_fun hMv idx
  rw [dirichletO2Matrix_mulVec (by omega), dirichletO2RHS_apply,
    dite_eq_right hi0, ite_eq_right hi0, dite_eq_right hiN, ite_eq_right hiN] at hrow
  let jm : Fin N := ⟨idx.1 - 1, by omega⟩
  let jp : Fin N := ⟨idx.1 + 1, by omega⟩
  have hxm : x - 1 - 1 = (jm.1 : ℤ) := by dsimp [jm, idx]; omega
  have hx0 : x - 1 = (idx.1 : ℤ) := by dsimp [idx]; omega
  have hxp : x + 1 - 1 = (jp.1 : ℤ) := by dsimp [jp, idx]; omega
  have hidx1 : (idx.1 : ℤ) + 1 = x := by dsimp [idx]; omega
  rw [op1DO2_apply, hxm, hx0, hxp, dirichletExt_cast, dirichletExt_cast, dirichletExt_cast]
  simpa only [jm, jp, hidx1] using hrow

private lemma gamma_idx_lt {N : ℕ} (hN : 4 ≤ N)
    (y : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1))) : (y.1 - 1).toNat < N := by
  have hy := gamma_subset_m0 (by
    simpa using (nPlus_uniform1DGrid_strip (N := N) (n := 1) (by omega)).subset) y.2
  rw [uniform1DGrid_m0, Finset.mem_Icc] at hy; omega

private lemma traceOn_gamma_dirichletExt_shift {N : ℕ} (hN : 4 ≤ N) {v : Fin N → ℝ}
    {u_γ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ}
    (hv_γ : ∀ y : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)),
      u_γ y = v ⟨(y.1 - 1).toNat, gamma_idx_lt hN y⟩) :
    traceOn (gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)))
      (fun k ↦ dirichletExt v (k - 1)) = u_γ := by
  ext y
  have hy_m0 := gamma_subset_m0 (by
    simpa using (nPlus_uniform1DGrid_strip (N := N) (n := 1) (by omega)).subset) y.2
  rw [uniform1DGrid_m0, Finset.mem_Icc] at hy_m0
  let idx : Fin N := ⟨(y.1 - 1).toNat, gamma_idx_lt hN y⟩
  have hy_eq : y.1 - 1 = (idx.1 : ℤ) := by dsimp [idx]; omega
  rw [traceOn_apply, hv_γ y]
  change dirichletExt v (y.1 - 1) = v idx
  rw [hy_eq, dirichletExt_cast]

/-- Equivalence between the coupled 1D O2 local-basis boundary equation system `BoundaryEqs1DO2`
(`schemes.tex:229-235`) and the tridiagonal-plus-collocation linear system `dirichletO2Matrix *ᵥ v =
dirichletO2RHS` (`theory.tex:301-320`). -/
theorem boundaryEqs1DO2_iff_dirichletO2Matrix {N : ℕ} (hN : 4 ≤ N) {x₀ h a b u_a u_b : ℝ}
    (hh : 0 < h)
    (ha : a ∈ Set.Icc (x₀ + (1 : ℤ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h))
    (hb : b ∈ Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
      (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h))
    (f : ℤ → ℝ) (u_γ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ) :
    BoundaryEqs1DO2 (auxProblem1DO2 N hh.ne') (Finset.Icc 2 ((N : ℤ) - 1)) x₀ h a b u_a u_b f u_γ ↔
      ∃ v : Fin N → ℝ,
        dirichletO2Matrix N h (phi1Node x₀ h 1 a) (phi1Node x₀ h 2 a)
          (phi1Node x₀ h ((N : ℤ) - 1) b) (phi1Node x₀ h (N : ℤ) b) *ᵥ v =
            dirichletO2RHS N u_a u_b f ∧
        ∀ y : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)),
          u_γ y = v ⟨(y.1 - 1).toNat, by
            have hy := gamma_subset_m0 (by
              simpa using (nPlus_uniform1DGrid_strip (N := N) (n := 1) (by omega)).subset) y.2
            rw [uniform1DGrid_m0, Finset.mem_Icc] at hy; omega⟩ := by
  let mPlus : Finset ℤ := Finset.Icc 2 ((N : ℤ) - 1)
  have hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0 := fun z hz ↦ by
    rw [uniform1DGrid_m0]; rw [Finset.mem_Icc] at hz ⊢; omega
  have hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0 := by
    simpa [mPlus] using (nPlus_uniform1DGrid_strip (N := N) (n := 1) (by omega)).subset
  have hN_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha2 : a ≤ x₀ + 2 * h := by simpa using ha.2
  have hb1 : x₀ + ((N : ℝ) - 1) * h ≤ b := by simpa using hb.1
  have ha_N1 : phi1Node x₀ h ((N : ℤ) - 1) a = 0 :=
    phi1Node_eq_zero_of_abs_ge (le_abs.mpr (Or.inr (by push_cast; nlinarith)))
  have ha_N0 : phi1Node x₀ h (N : ℤ) a = 0 :=
    phi1Node_eq_zero_of_abs_ge (le_abs.mpr (Or.inr (by push_cast; nlinarith)))
  have hb_1 : phi1Node x₀ h 1 b = 0 :=
    phi1Node_eq_zero_of_abs_ge (le_abs.mpr (Or.inl (by push_cast; nlinarith)))
  have hb_2 : phi1Node x₀ h 2 b = 0 :=
    phi1Node_eq_zero_of_abs_ge (le_abs.mpr (Or.inl (by push_cast; nlinarith)))
  let S := gamma (uniform1DGrid N 1) mPlus
  have h1_mem : (1 : ℤ) ∈ S := by simp [S, mPlus, gamma_uniform1DGrid_O2_eq hN]
  have h2_mem : (2 : ℤ) ∈ S := by simp [S, mPlus, gamma_uniform1DGrid_O2_eq hN]
  have hN1_mem : (N : ℤ) - 1 ∈ S := by simp [S, mPlus, gamma_uniform1DGrid_O2_eq hN]
  have hN0_mem : (N : ℤ) ∈ S := by simp [S, mPlus, gamma_uniform1DGrid_O2_eq hN]
  rw [boundaryEqs1DO2_1dO2_iff_exists_sol hh.ne' hmPlus hnPlus x₀ a b u_a u_b f u_γ]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu_op, hu_tr⟩, hua, hub⟩
    refine ⟨fun i ↦ u ((i.1 : ℤ) + 1), ?_, ?_⟩
    · ext i; rw [dirichletO2Matrix_mulVec (by omega), dirichletO2RHS_apply]
      by_cases hi0 : i.1 = 0
      · rw [dite_eq_left hi0, ite_eq_left hi0]
        have hsum := gamma_O2_sum_four hN u_γ (fun z ↦ phi1Node x₀ h z a)
        dsimp only at hsum ⊢; rw [ha_N1, ha_N0, mul_zero, mul_zero, add_zero, add_zero] at hsum
        have hu1 : u_γ ⟨1, h1_mem⟩ = u (((0 : ℕ) : ℤ) + 1) := by
          rw [← hu_tr, traceOn_apply]; norm_num
        have hu2 : u_γ ⟨2, h2_mem⟩ = u (((1 : ℕ) : ℤ) + 1) := by
          rw [← hu_tr, traceOn_apply]; norm_num
        rw [← hua, hsum, hu1, hu2]; ring
      · rw [dite_eq_right hi0, ite_eq_right hi0]
        by_cases hiN : i.1 + 1 = N
        · rw [dite_eq_left hiN, ite_eq_left hiN]
          have hsum := gamma_O2_sum_four hN u_γ (fun z ↦ phi1Node x₀ h z b)
          dsimp only at hsum ⊢; rw [hb_1, hb_2, mul_zero, mul_zero, zero_add, zero_add] at hsum
          have huN1 : u_γ ⟨(N : ℤ) - 1, hN1_mem⟩ = u (((N - 2 : ℕ) : ℤ) + 1) := by
            rw [← hu_tr, traceOn_apply]; dsimp; congr 1; omega
          have huN0 : u_γ ⟨(N : ℤ), hN0_mem⟩ = u (((N - 1 : ℕ) : ℤ) + 1) := by
            rw [← hu_tr, traceOn_apply]; dsimp; congr 1; omega
          rw [← hub, hsum, huN1, huN0]; ring
        · rw [dite_eq_right hiN, ite_eq_right hiN]
          have hop := hu_op ((i.1 : ℤ) + 1) (by rw [Finset.mem_Icc]; omega)
          rw [op1DO2_apply] at hop
          have hm1 : (((i.1 - 1 : ℕ) : ℤ) + 1) = (i.1 : ℤ) + 1 - 1 := by omega
          have hp1 : (((i.1 + 1 : ℕ) : ℤ) + 1) = (i.1 : ℤ) + 1 + 1 := by omega
          dsimp only; rw [hm1, hp1, hop]
    · intro y; have hy_m0 := gamma_subset_m0 hnPlus y.2
      rw [uniform1DGrid_m0, Finset.mem_Icc] at hy_m0
      rw [← hu_tr, traceOn_apply]; congr 1; dsimp; omega
  · rintro ⟨v, hMv, hv_γ⟩
    refine ⟨⟨fun k ↦ dirichletExt v (k - 1), fun x hx ↦ dirichletExt_shift_op1DO2 hN hMv hx,
      traceOn_gamma_dirichletExt_shift hN hv_γ⟩, ?_, ?_⟩
    · have hrow0 := congr_fun hMv ⟨0, by omega⟩
      rw [dirichletO2Matrix_mulVec (by omega), dirichletO2RHS_apply,
        dite_eq_left rfl, ite_eq_left rfl] at hrow0
      have hsum := gamma_O2_sum_four hN u_γ (fun z ↦ phi1Node x₀ h z a)
      dsimp only at hsum
      rw [hsum, ha_N1, ha_N0, hv_γ ⟨1, h1_mem⟩, hv_γ ⟨2, h2_mem⟩]
      have hv0 : v ⟨((1 : ℤ) - 1).toNat, by omega⟩ = v ⟨0, by omega⟩ := rfl
      have hv1 : v ⟨((2 : ℤ) - 1).toNat, by omega⟩ = v ⟨1, by omega⟩ := rfl
      rw [hv0, hv1, ← hrow0]; ring
    · have hrowN := congr_fun hMv ⟨N - 1, by omega⟩
      have hne0 : (⟨N - 1, by omega⟩ : Fin N).1 ≠ 0 := by dsimp; omega
      have heqN : (⟨N - 1, by omega⟩ : Fin N).1 + 1 = N := by dsimp; omega
      rw [dirichletO2Matrix_mulVec (by omega), dirichletO2RHS_apply,
        dite_eq_right hne0, ite_eq_right hne0, dite_eq_left heqN, ite_eq_left heqN] at hrowN
      have hsum := gamma_O2_sum_four hN u_γ (fun z ↦ phi1Node x₀ h z b)
      dsimp only at hsum
      rw [hsum, hb_1, hb_2, hv_γ ⟨(N : ℤ) - 1, hN1_mem⟩, hv_γ ⟨(N : ℤ), hN0_mem⟩]
      have hvN2 : v ⟨((N : ℤ) - 1 - 1).toNat, by omega⟩ = v ⟨N - 2, by omega⟩ := by
        congr 1; ext; dsimp; omega
      have hvN1 : v ⟨((N : ℤ) - 1).toNat, by omega⟩ = v ⟨N - 1, by omega⟩ := by
        congr 1; ext; dsimp; omega
      rw [hvN2, hvN1, ← hrowN]; ring

/-- Unique solvability of the coupled 1D O2 local-basis boundary equation system `BoundaryEqs1DO2`
for `4 ≤ N`, `0 < h`, `a ∈ [x₁, x₂]`, and `b ∈ [x_{N-1}, x_N]`. -/
theorem existsUnique_boundaryEqs1DO2 {N : ℕ} (hN : 4 ≤ N) {x₀ h a b u_a u_b : ℝ} (hh : 0 < h)
    (ha : a ∈ Set.Icc (x₀ + (1 : ℤ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h))
    (hb : b ∈ Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
      (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h))
    (f : ℤ → ℝ) :
    ∃! u_γ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ,
      BoundaryEqs1DO2 (auxProblem1DO2 N hh.ne') (Finset.Icc 2 ((N : ℤ) - 1))
        x₀ h a b u_a u_b f u_γ := by
  let M := dirichletO2Matrix N h (phi1Node x₀ h 1 a) (phi1Node x₀ h 2 a)
    (phi1Node x₀ h ((N : ℤ) - 1) b) (phi1Node x₀ h (N : ℤ) b)
  let rhs := dirichletO2RHS N u_a u_b f
  have hsum_a : phi1Node x₀ h 1 a + phi1Node x₀ h 2 a = 1 := phi1Node_partition x₀ hh 1 ha
  have hsum_b : phi1Node x₀ h ((N : ℤ) - 1) b + phi1Node x₀ h (N : ℤ) b = 1 := by
    simpa [sub_add_cancel] using phi1Node_partition x₀ hh ((N : ℤ) - 1) hb
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (isUnit_dirichletO2Matrix hN hh (phi1_nonneg h _) hsum_a (phi1_nonneg h _) hsum_b)
  let v₀ : Fin N → ℝ := M⁻¹ *ᵥ rhs
  have hv₀ : M *ᵥ v₀ = rhs := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  let u_γ₀ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ :=
    fun y ↦ v₀ ⟨(y.1 - 1).toNat, gamma_idx_lt hN y⟩
  refine ⟨u_γ₀, (boundaryEqs1DO2_iff_dirichletO2Matrix hN hh ha hb f u_γ₀).mpr
    ⟨v₀, hv₀, fun _ ↦ rfl⟩, fun u_γ' hsol' ↦ ?_⟩
  obtain ⟨v', hv', hu'⟩ := (boundaryEqs1DO2_iff_dirichletO2Matrix hN hh ha hb f u_γ').mp hsol'
  have hv_eq : v' = v₀ := by
    rw [← Matrix.one_mulVec v', ← Matrix.nonsing_inv_mul M hdet, ← Matrix.mulVec_mulVec, hv']
  ext y; rw [hu' y, hv_eq]

end BoundarySystemEquivalence

/-! ### 3. End-to-End `O(h²)` Accuracy on Smooth `C⁴` Solutions -/

section ContinuousDensityAccuracy

private lemma taylorWithinEval_univ_three (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 3 Set.univ x y =
      f x + iteratedDeriv 1 f x * (y - x) + iteratedDeriv 2 f x * (y - x) ^ 2 / 2 +
        iteratedDeriv 3 f x * (y - x) ^ 3 / 6 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    Nat.factorial_zero, Nat.factorial_succ, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    smul_eq_mul]; ring

private lemma abs_op1DO2_sub_iteratedDeriv_two_le_aux {x_c h M₄ : ℝ} (hh : 0 < h) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc (x_c - h) (x_c + h)))
    (hM₄ : ∀ t ∈ Set.Icc (x_c - h) (x_c + h), |iteratedDeriv 4 u t| ≤ M₄) :
    |(u (x_c - h) - 2 * u x_c + u (x_c + h)) / h ^ 2 - iteratedDeriv 2 u x_c| ≤
      (M₄ / 12) * h ^ 2 := by
  have hx_p : x_c ≠ x_c + h := by linarith
  have hx_m : x_c ≠ x_c - h := by linarith
  have hsub_p : Set.uIcc x_c (x_c + h) ⊆ Set.Icc (x_c - h) (x_c + h) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hsub_m : Set.uIcc x_c (x_c - h) ⊆ Set.Icc (x_c - h) (x_c + h) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  have hu_at : ContDiffAt ℝ 3 u x_c :=
    (hu.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)
  obtain ⟨ξ₁, hξ₁, hT₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hx_p
    (hu.mono hsub_p)
  obtain ⟨ξ₂, hξ₂, hT₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hx_m
    (hu.mono hsub_m)
  rw [TauCeti.taylorWithinEval_uIcc_eq_univ hx_p hu_at, taylorWithinEval_univ_three] at hT₁
  rw [TauCeti.taylorWithinEval_uIcc_eq_univ hx_m hu_at, taylorWithinEval_univ_three] at hT₂
  have hfac : ((Nat.factorial (3 + 1) : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at hT₁ hT₂
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have herr : (u (x_c - h) - 2 * u x_c + u (x_c + h)) / h ^ 2 - iteratedDeriv 2 u x_c =
      (iteratedDeriv 4 u ξ₁ + iteratedDeriv 4 u ξ₂) / 24 * h ^ 2 := by
    have hsum : u (x_c - h) - 2 * u x_c + u (x_c + h) =
        iteratedDeriv 2 u x_c * h ^ 2 +
          (iteratedDeriv 4 u ξ₁ + iteratedDeriv 4 u ξ₂) * h ^ 4 / 24 := by
      linear_combination hT₁ + hT₂
    rw [hsum]; field_simp; ring
  have hξ₁_mem : ξ₁ ∈ Set.Icc (x_c - h) (x_c + h) := hsub_p (Set.uIoo_subset_uIcc_self hξ₁)
  have hξ₂_mem : ξ₂ ∈ Set.Icc (x_c - h) (x_c + h) := hsub_m (Set.uIoo_subset_uIcc_self hξ₂)
  rw [herr, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos (pow_pos hh 2)]
  have htri : |iteratedDeriv 4 u ξ₁ + iteratedDeriv 4 u ξ₂| ≤ 2 * M₄ :=
    (abs_add_le _ _).trans (by linarith [hM₄ ξ₁ hξ₁_mem, hM₄ ξ₂ hξ₂_mem])
  exact (by gcongr : _ ≤ (2 * M₄) / 24 * h ^ 2).trans_eq (by ring)

private lemma o2_dirichlet_grid_error_le {N : ℕ} (hN : 4 ≤ N) {x₀ h a b M₂ M₄ : ℝ} (hh : 0 < h)
    (ha : a ∈ Set.Icc (x₀ + (1 : ℤ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h))
    (hb : b ∈ Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
      (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h)))
    (hM₂ : ∀ t ∈ Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h), |iteratedDeriv 2 u t| ≤ M₂)
    (hM₄ : ∀ t ∈ Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h), |iteratedDeriv 4 u t| ≤ M₄)
    {v : Fin N → ℝ}
    (hv : dirichletO2Matrix N h (phi1Node x₀ h 1 a) (phi1Node x₀ h 2 a)
      (phi1Node x₀ h ((N : ℤ) - 1) b) (phi1Node x₀ h (N : ℤ) b) *ᵥ v =
        dirichletO2RHS N (u a) (u b) (fun j ↦ iteratedDeriv 2 u (x₀ + (j : ℝ) * h))) :
    ∀ i : Fin N, |v i - u (x₀ + (((i.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤
      ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * max (M₂ / 8) (M₄ / 12) * h ^ 2 := by
  let M := dirichletO2Matrix N h (phi1Node x₀ h 1 a) (phi1Node x₀ h 2 a)
    (phi1Node x₀ h ((N : ℤ) - 1) b) (phi1Node x₀ h (N : ℤ) b)
  let b_h := dirichletO2RHS N (u a) (u b) (fun j ↦ iteratedDeriv 2 u (x₀ + (j : ℝ) * h))
  let u_exact : Fin N → ℝ := fun i ↦ u (x₀ + (((i.1 : ℤ) + 1 : ℤ) : ℝ) * h)
  let τ_h : Fin N → ℝ := M *ᵥ u_exact - b_h
  let C_τ : ℝ := max (M₂ / 8) (M₄ / 12)
  have hN_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (x₀ + 1 * h) ⟨le_rfl, by nlinarith⟩)
  have hC_τ : 0 ≤ C_τ := le_trans (by positivity : (0 : ℝ) ≤ M₂ / 8) (le_max_left _ _)
  have hexact : M *ᵥ u_exact = b_h + τ_h := by ext i; simp [τ_h]
  have hτ : ∀ i : Fin N, |τ_h i| ≤ C_τ * h ^ 2 := fun i ↦ by
    dsimp only [τ_h, M, b_h]
    rw [Pi.sub_apply, dirichletO2Matrix_mulVec (by omega), dirichletO2RHS_apply]
    by_cases hi0 : i.1 = 0
    · rw [dite_eq_left hi0, ite_eq_left hi0]
      have hsub_a : Set.Icc (x₀ + ((1 : ℤ) : ℝ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h) ⊆
          Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h) := fun t ht ↦
        ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; nlinarith [ht.2]⟩
      have hbd := abs_phi1_interp_sub_le x₀ hh 1 ((hu.mono hsub_a).of_le (by norm_num))
        (fun t ht ↦ hM₂ t (hsub_a ht)) ha
      have heq : phi1Node x₀ h 1 a * u_exact ⟨0, by omega⟩ +
          phi1Node x₀ h 2 a * u_exact ⟨1, by omega⟩ - u a =
          u (x₀ + ((1 : ℤ) : ℝ) * h) * phi1Node x₀ h 1 a +
            u (x₀ + ((1 + 1 : ℤ) : ℝ) * h) * phi1Node x₀ h (1 + 1) a - u a := by
        dsimp only [u_exact]; norm_num; ring
      rw [heq]; exact hbd.trans (by nlinarith [le_max_left (M₂ / 8) (M₄ / 12), sq_nonneg h])
    · rw [dite_eq_right hi0, ite_eq_right hi0]
      by_cases hiN : i.1 + 1 = N
      · rw [dite_eq_left hiN, ite_eq_left hiN]
        have hsub_b : Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
            (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h) ⊆
            Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h) := fun t ht ↦
          ⟨by push_cast at ht; nlinarith [ht.1], by push_cast at ht; nlinarith [ht.2]⟩
        have hbd := abs_phi1_interp_sub_le x₀ hh ((N : ℤ) - 1)
          ((hu.mono hsub_b).of_le (by norm_num)) (fun t ht ↦ hM₂ t (hsub_b ht)) hb
        have heq1 : (((((N - 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) = (((N : ℤ) - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : ((N - 2 : ℕ) : ℤ) + 1 = (N : ℤ) - 1)
        have heq2 : (((((N - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) = ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) - 1 + 1)
        have hphiN : phi1Node x₀ h (N : ℤ) b = phi1Node x₀ h ((N : ℤ) - 1 + 1) b := by
          congr 1; ring
        have heq : phi1Node x₀ h ((N : ℤ) - 1) b * u_exact ⟨N - 2, by omega⟩ +
            phi1Node x₀ h (N : ℤ) b * u_exact ⟨N - 1, by omega⟩ - u b =
            u (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h) * phi1Node x₀ h ((N : ℤ) - 1) b +
              u (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h) *
                phi1Node x₀ h ((N : ℤ) - 1 + 1) b - u b := by
          dsimp only [u_exact]; rw [heq1, heq2, hphiN]; ring
        rw [heq]; exact hbd.trans (by nlinarith [le_max_left (M₂ / 8) (M₄ / 12), sq_nonneg h])
      · rw [dite_eq_right hiN, ite_eq_right hiN]
        have hi_ge1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1)
        have hi_leN2 : (i.1 : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : i.1 + 2 ≤ N)
        let x_c : ℝ := x₀ + (((i.1 : ℤ) + 1 : ℤ) : ℝ) * h
        have hsub_c : Set.Icc (x_c - h) (x_c + h) ⊆
            Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h) := fun t ht ↦ by
          simp only [Set.mem_Icc, x_c] at ht ⊢
          exact ⟨by push_cast at ht; nlinarith, by push_cast at ht; nlinarith⟩
        have hbd := abs_op1DO2_sub_iteratedDeriv_two_le_aux hh (hu.mono hsub_c)
          (fun t ht ↦ hM₄ t (hsub_c ht))
        have hm1 : x₀ + (((((i.1 - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * h = x_c - h := by
          have hcast : ((((i.1 - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (i.1 : ℝ) := by
            exact_mod_cast (by omega : ((i.1 - 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ))
          dsimp only [x_c]; rw [hcast]; push_cast; ring
        have hp1 : x₀ + (((((i.1 + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * h = x_c + h := by
          dsimp only [x_c]; push_cast; ring
        dsimp only [u_exact]; rw [hm1, hp1]
        exact hbd.trans (by nlinarith [le_max_right (M₂ / 8) (M₄ / 12), sq_nonneg h])
  exact thm_O2_density_accuracy_phi1Node hN hh ha hb hC_τ hv hexact hτ

/-- End-to-end second-order accuracy (, `theory.tex:248-254`) of
the boundary density `u_γ` solving the coupled 1D O2 local-basis Dirichlet boundary equations
`BoundaryEqs1DO2` for any `C⁴` function `u` on `[x₁, x_N]`. -/
theorem thm_O2_density_accuracy_continuous {N : ℕ} (hN : 4 ≤ N) {x₀ h a b M₂ M₄ : ℝ} (hh : 0 < h)
    (ha : a ∈ Set.Icc (x₀ + (1 : ℤ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h))
    (hb : b ∈ Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
      (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h)))
    (hM₂ : ∀ t ∈ Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h), |iteratedDeriv 2 u t| ≤ M₂)
    (hM₄ : ∀ t ∈ Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h), |iteratedDeriv 4 u t| ≤ M₄)
    {u_γ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ}
    (hsol : BoundaryEqs1DO2 (auxProblem1DO2 N hh.ne') (Finset.Icc 2 ((N : ℤ) - 1))
      x₀ h a b (u a) (u b) (fun j ↦ iteratedDeriv 2 u (x₀ + (j : ℝ) * h)) u_γ) :
    ∀ y : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)),
      |u_γ y - u (x₀ + (y.1 : ℝ) * h)| ≤
        ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * max (M₂ / 8) (M₄ / 12) * h ^ 2 := by
  obtain ⟨v, hv, hu_γ⟩ := (boundaryEqs1DO2_iff_dirichletO2Matrix hN hh ha hb
    (fun j ↦ iteratedDeriv 2 u (x₀ + (j : ℝ) * h)) u_γ).mp hsol
  intro y
  have hy_m0 := gamma_subset_m0 (by
    simpa using (nPlus_uniform1DGrid_strip (N := N) (n := 1) (by omega)).subset) y.2
  rw [uniform1DGrid_m0, Finset.mem_Icc] at hy_m0
  let idx : Fin N := ⟨(y.1 - 1).toNat, gamma_idx_lt hN y⟩
  have hy_cast : (((idx.1 : ℤ) + 1 : ℤ) : ℝ) = (y.1 : ℝ) := by
    exact_mod_cast (by dsimp [idx]; omega : (idx.1 : ℤ) + 1 = y.1)
  rw [hu_γ y, ← hy_cast]
  exact o2_dirichlet_grid_error_le hN hh ha hb hu hM₂ hM₄ hv idx

/-- End-to-end `O(h²)` max-norm error bound across all of `N⁺ = {1, ..., N}` for the reconstructed
discrete Green solution `discreteGreen (auxProblem1DO2 N hh.ne') (Finset.Icc 2 (N - 1)) u_γ f`
associated to the coupled 1D O2 local-basis Dirichlet boundary equations (`schemes.tex:238-240`,
`theory.tex:248-254`). -/
theorem localDpm_1dO2_dirichlet_error_le {N : ℕ} (hN : 4 ≤ N) {x₀ h a b M₂ M₄ : ℝ} (hh : 0 < h)
    (ha : a ∈ Set.Icc (x₀ + (1 : ℤ) * h) (x₀ + ((1 + 1 : ℤ) : ℝ) * h))
    (hb : b ∈ Set.Icc (x₀ + (((N : ℤ) - 1 : ℤ) : ℝ) * h)
      (x₀ + ((((N : ℤ) - 1) + 1 : ℤ) : ℝ) * h))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h)))
    (hM₂ : ∀ t ∈ Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h), |iteratedDeriv 2 u t| ≤ M₂)
    (hM₄ : ∀ t ∈ Set.Icc (x₀ + 1 * h) (x₀ + (N : ℝ) * h), |iteratedDeriv 4 u t| ≤ M₄)
    {u_γ : gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1)) → ℝ}
    (hsol : BoundaryEqs1DO2 (auxProblem1DO2 N hh.ne') (Finset.Icc 2 ((N : ℤ) - 1))
      x₀ h a b (u a) (u b) (fun j ↦ iteratedDeriv 2 u (x₀ + (j : ℝ) * h)) u_γ) :
    ∀ j ∈ Finset.Icc 1 (N : ℤ),
      |discreteGreen (auxProblem1DO2 N hh.ne') (Finset.Icc 2 ((N : ℤ) - 1)) u_γ
          (fun k ↦ iteratedDeriv 2 u (x₀ + (k : ℝ) * h)) j - u (x₀ + (j : ℝ) * h)| ≤
        ((3 / 2 : ℝ) * (((N : ℝ) + 1) * h) ^ 2 + 11) * max (M₂ / 8) (M₄ / 12) * h ^ 2 := by
  let mPlus : Finset ℤ := Finset.Icc 2 ((N : ℤ) - 1)
  let f : ℤ → ℝ := fun k ↦ iteratedDeriv 2 u (x₀ + (k : ℝ) * h)
  have hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0 := fun z hz ↦ by
    rw [uniform1DGrid_m0]; rw [Finset.mem_Icc] at hz ⊢; omega
  have hnPlus_eq : nPlus (uniform1DGrid N 1) mPlus = Finset.Icc 1 (N : ℤ) := by
    simpa [mPlus, uniform1DGrid_m0] using nPlus_uniform1DGrid_strip (N := N) (n := 1) (by omega)
  have hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0 := by
    rw [hnPlus_eq, uniform1DGrid_m0]
  obtain ⟨v, hv, hu_γ⟩ := (boundaryEqs1DO2_iff_dirichletO2Matrix hN hh ha hb f u_γ).mp hsol
  let w : ℤ → ℝ := fun k ↦ dirichletExt v (k - 1)
  have hw_op : ∀ x ∈ mPlus, (auxProblem1DO2 N hh.ne').op w x = f x := fun x hx ↦ by
    rw [auxProblem1DO2_op]; exact dirichletExt_shift_op1DO2 hN hv hx
  have hw_tr : traceOn (gamma (uniform1DGrid N 1) mPlus) w = u_γ :=
    traceOn_gamma_dirichletExt_shift hN hu_γ
  intro j hj
  have hj_np : j ∈ nPlus (uniform1DGrid N 1) mPlus := by rwa [hnPlus_eq]
  have hgreen := discreteGreen_eq_on_nPlus (auxProblem1DO2 N hh.ne') hmPlus hnPlus hw_op hj_np
  rw [hw_tr] at hgreen; rw [Finset.mem_Icc] at hj
  let idx : Fin N := ⟨(j - 1).toNat, by omega⟩
  have hj_eq : j - 1 = (idx.1 : ℤ) := by dsimp [idx]; omega
  have hj_cast : (((idx.1 : ℤ) + 1 : ℤ) : ℝ) = (j : ℝ) := by
    exact_mod_cast (by dsimp [idx]; omega : (idx.1 : ℤ) + 1 = j)
  have hwj : w j = v idx := by dsimp only [w]; rw [hj_eq, dirichletExt_cast]
  rw [hgreen, hwj, ← hj_cast]
  exact o2_dirichlet_grid_error_le hN hh ha hb hu hM₂ hM₄ hv idx

end ContinuousDensityAccuracy

end Papers.arxiv_2211_06133
