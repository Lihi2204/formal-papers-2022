module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2203_02950.DiskBoundLip

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Scaled Secondary Distance and Perturbation Expansion for $n$-Ejection-Collision Orbits

Formalizes the scaled secondary distance $r_2$, the exact RTBP perturbation vector field
$\bm{\mathcal{F}}_1$ and leading Hill perturbation $\bm{\mathcal{F}}_1^{\mathrm{lead}}$, and
uniform pointwise and Lipschitz remainder bounds for all $\mu \in (0, 1)$ and $n \ge 1$
(Section 7 and Appendices B.1–B.2 of `arXiv:2203.02950v1`).

## Main declarations

- `Papers.arxiv_2203_02950.scaledR2Sq`, `Papers.arxiv_2203_02950.scaledR2`,
  `Papers.arxiv_2203_02950.scaledR2Sq_ge_quarter`,
  `Papers.arxiv_2203_02950.scaledR2Sq_ge_half`,
  `Papers.arxiv_2203_02950.scaledR2Sq_ge_half_of_abs_le_inv_six`,
  `Papers.arxiv_2203_02950.scaledR2_ge_half`, `Papers.arxiv_2203_02950.scaledR2_pos`,
  `Papers.arxiv_2203_02950.hasDerivAt_scaledR2Sq_comp`.
- `Papers.arxiv_2203_02950.scaledF1`, `Papers.arxiv_2203_02950.leadF1`,
  `Papers.arxiv_2203_02950.inv_scaledR2_sub_one_approx`,
  `Papers.arxiv_2203_02950.inv_scaledR2_cube_approx`,
  `Papers.arxiv_2203_02950.abs_scaledF1_sub_leadF1_le`,
  `Papers.arxiv_2203_02950.abs_scaledF1_sub_leadF1_le_of_xi`,
  `Papers.arxiv_2203_02950.abs_scaledF1_sub_leadF1_lip`,
  `Papers.arxiv_2203_02950.abs_leadF1_sub_leadF1_le`,
  `Papers.arxiv_2203_02950.abs_scaledF1_sub_scaledF1_le`,
  `Papers.arxiv_2203_02950.abs_leadF1_le`, `Papers.arxiv_2203_02950.abs_scaledF1_le`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Equations `\eqref{eq:r2nou}` and `\eqref{eq:F01}` (`main.tex:1128–1174`): `scaledR2Sq`,
  `scaledR2`, `scaledF1`, `leadF1`.
- Equations `\eqref{eq:F1}` and `\eqref{eq:F1ordre}` (`main.tex:2140–2160`) and Lemma 10
  (, `main.tex:2395–2497`): `inv_scaledR2_sub_one_approx`,
  `inv_scaledR2_cube_approx`, `abs_scaledF1_sub_leadF1_le`, `abs_scaledF1_sub_leadF1_lip`,
  `abs_scaledF1_sub_scaledF1_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

noncomputable section

/-! ### Scaled secondary distance and perturbation vector fields -/

/-- Squared scaled distance to the second primary in rotating Levi-Civita coordinates. -/
@[expose] def scaledR2Sq (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  1 + 4 * (1 - μ) ^ (1 / 3 : ℝ) * (u ^ 2 - v ^ 2) / (n : ℝ) ^ (2 / 3 : ℝ) * ξ ^ 2 +
    4 * (1 - μ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) * ξ ^ 4

theorem scaledR2Sq_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : scaledR2Sq μ n ξ u v =
    1 + 4 * (1 - μ) ^ (1 / 3 : ℝ) * (u ^ 2 - v ^ 2) / (n : ℝ) ^ (2 / 3 : ℝ) * ξ ^ 2 +
      4 * (1 - μ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) * ξ ^ 4 := rfl
@[simp, grind =] theorem scaledR2Sq_zero_xi (μ : ℝ) (n : ℕ) (u v : ℝ) :
    scaledR2Sq μ n 0 u v = 1 := by simp [scaledR2Sq]
@[simp, grind =] theorem scaledR2Sq_zero_coords (μ : ℝ) (n : ℕ) (ξ : ℝ) :
    scaledR2Sq μ n ξ 0 0 = 1 := by simp [scaledR2Sq]
@[simp, grind =] theorem scaledR2Sq_neg_xi (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2Sq μ n (-ξ) u v = scaledR2Sq μ n ξ u v := by simp only [scaledR2Sq]; ring
@[simp, grind =] theorem scaledR2Sq_neg_u (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2Sq μ n ξ (-u) v = scaledR2Sq μ n ξ u v := by simp [scaledR2Sq]
@[simp, grind =] theorem scaledR2Sq_neg_v (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2Sq μ n ξ u (-v) = scaledR2Sq μ n ξ u v := by simp [scaledR2Sq]

/-- Continuity of `scaledR2Sq` composed with continuous coordinate curves. -/
theorem continuous_scaledR2Sq_comp {X : Type*} [TopologicalSpace X] (μ : ℝ) (n : ℕ) (ξ : ℝ)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ scaledR2Sq μ n ξ (f x) (g x)) := by unfold scaledR2Sq; fun_prop

/-- Scaled distance to the second primary in rotating Levi-Civita coordinates. -/
@[expose] def scaledR2 (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ := √(scaledR2Sq μ n ξ u v)

theorem scaledR2_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2 μ n ξ u v = √(scaledR2Sq μ n ξ u v) := rfl
@[simp, grind =] theorem scaledR2_zero_xi (μ : ℝ) (n : ℕ) (u v : ℝ) :
    scaledR2 μ n 0 u v = 1 := by simp [scaledR2]
@[simp, grind =] theorem scaledR2_zero_coords (μ : ℝ) (n : ℕ) (ξ : ℝ) :
    scaledR2 μ n ξ 0 0 = 1 := by simp [scaledR2]
@[simp, grind =] theorem scaledR2_neg_xi (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2 μ n (-ξ) u v = scaledR2 μ n ξ u v := by simp [scaledR2]
@[simp, grind =] theorem scaledR2_neg_u (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2 μ n ξ (-u) v = scaledR2 μ n ξ u v := by simp [scaledR2]
@[simp, grind =] theorem scaledR2_neg_v (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledR2 μ n ξ u (-v) = scaledR2 μ n ξ u v := by simp [scaledR2]

/-- Scaled RTBP perturbation vector field in rotating Levi-Civita coordinates. -/
@[expose] def scaledF1 (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : Fin 4 → ℝ :=
  ![0, 0,
    2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) * ((scaledR2 μ n ξ u v)⁻¹ - 1) * ξ ^ 2 -
      4 * (u ^ 2 + v ^ 2) ^ 2 / (scaledR2 μ n ξ u v) ^ 3 * ξ ^ 6 -
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) * ξ ^ 4 +
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * u ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * u,
    2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) * ((scaledR2 μ n ξ u v)⁻¹ - 1) * ξ ^ 2 -
      4 * (u ^ 2 + v ^ 2) ^ 2 / (scaledR2 μ n ξ u v) ^ 3 * ξ ^ 6 +
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) * ξ ^ 4 -
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * v ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * v]

theorem scaledF1_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : scaledF1 μ n ξ u v = ![0, 0,
    2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) * ((scaledR2 μ n ξ u v)⁻¹ - 1) * ξ ^ 2 -
      4 * (u ^ 2 + v ^ 2) ^ 2 / (scaledR2 μ n ξ u v) ^ 3 * ξ ^ 6 -
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) * ξ ^ 4 +
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * u ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * u,
    2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) * ((scaledR2 μ n ξ u v)⁻¹ - 1) * ξ ^ 2 -
      4 * (u ^ 2 + v ^ 2) ^ 2 / (scaledR2 μ n ξ u v) ^ 3 * ξ ^ 6 +
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) * ξ ^ 4 -
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * v ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * v] := rfl
@[simp, grind =] theorem scaledF1_apply_zero (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledF1 μ n ξ u v 0 = 0 := rfl
@[simp, grind =] theorem scaledF1_apply_one (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledF1 μ n ξ u v 1 = 0 := rfl
@[simp, grind =] theorem scaledF1_apply_two (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledF1 μ n ξ u v 2 = 2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) *
        ((scaledR2 μ n ξ u v)⁻¹ - 1) * ξ ^ 2 -
      4 * (u ^ 2 + v ^ 2) ^ 2 / (scaledR2 μ n ξ u v) ^ 3 * ξ ^ 6 -
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) * ξ ^ 4 +
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * u ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * u := rfl
@[simp, grind =] theorem scaledF1_apply_three (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledF1 μ n ξ u v 3 = 2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) *
        ((scaledR2 μ n ξ u v)⁻¹ - 1) * ξ ^ 2 -
      4 * (u ^ 2 + v ^ 2) ^ 2 / (scaledR2 μ n ξ u v) ^ 3 * ξ ^ 6 +
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) * ξ ^ 4 -
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * v ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * v := rfl

/-- Leading order-$6$ perturbation vector field, coinciding with the exact Hill perturbation. -/
@[expose] def leadF1 (ξ u v : ℝ) : Fin 4 → ℝ :=
  ![0, 0, 24 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) * u * ξ ^ 6,
    24 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) * v * ξ ^ 6]

theorem leadF1_def (ξ u v : ℝ) : leadF1 ξ u v = ![0, 0,
    24 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) * u * ξ ^ 6,
    24 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) * v * ξ ^ 6] := rfl
@[simp, grind =] theorem leadF1_apply_zero (ξ u v : ℝ) : leadF1 ξ u v 0 = 0 := rfl
@[simp, grind =] theorem leadF1_apply_one (ξ u v : ℝ) : leadF1 ξ u v 1 = 0 := rfl
@[simp, grind =] theorem leadF1_apply_two (ξ u v : ℝ) :
    leadF1 ξ u v 2 = 24 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) * u * ξ ^ 6 := rfl
@[simp, grind =] theorem leadF1_apply_three (ξ u v : ℝ) :
    leadF1 ξ u v 3 = 24 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) * v * ξ ^ 6 := rfl

/-! ### Scaling ratio `pertKappa` and positivity of `scaledR2` -/

/-- Dimensionless secondary-expansion ratio $(1 - \mu)^{1/3} / n^{2/3}$. -/
@[expose] def pertKappa (μ : ℝ) (n : ℕ) : ℝ := (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)

theorem pertKappa_def (μ : ℝ) (n : ℕ) :
    pertKappa μ n = (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) := rfl

private lemma one_sub_mu_rpow_two_thirds {μ : ℝ} (hμ : μ < 1) :
    (1 - μ) ^ (2 / 3 : ℝ) = ((1 - μ) ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast ((1 - μ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by linarith)]; norm_num
private lemma nat_rpow_four_thirds (n : ℕ) :
    (n : ℝ) ^ (4 / 3 : ℝ) = ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- Strict positivity of `pertKappa μ n` for `μ ∈ (0, 1)` and `1 ≤ n`. -/
theorem pertKappa_pos {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) : 0 < pertKappa μ n :=
  div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) _)
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) _)

/-- Upper bound `pertKappa μ n < 1` for `μ ∈ (0, 1)` and `1 ≤ n`. -/
theorem pertKappa_lt_one {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) :
    pertKappa μ n < 1 :=
  (div_le_self (Real.rpow_nonneg (by linarith [hμ.2]) _)
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))).trans_lt
    (Real.rpow_lt_one (by linarith [hμ.2]) (by linarith [hμ.1]) (by norm_num))

private lemma xi_sq_le_inv_25 {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) : ξ ^ 2 ≤ 1 / 25 := by
  have h1 : |ξ| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hξ)
  rw [sq_abs] at h1; linarith
private lemma scaledR2Sq_ge_of_sq_sum {μ ξ u v R xiSq : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (huv : u ^ 2 + v ^ 2 ≤ R) (hξ : ξ ^ 2 ≤ xiSq) (hprod : 2 * R * xiSq ≤ 1) :
    (1 - 2 * R * xiSq) ^ 2 ≤ scaledR2Sq μ n ξ u v := by
  rw [show scaledR2Sq μ n ξ u v = (1 + 2 * pertKappa μ n * (u ^ 2 - v ^ 2) * ξ ^ 2) ^ 2 +
      (4 * pertKappa μ n * u * v * ξ ^ 2) ^ 2 by
    rw [scaledR2Sq, one_sub_mu_rpow_two_thirds hμ.2, nat_rpow_four_thirds, pertKappa]; ring]
  have hk0 := pertKappa_pos hμ hn; have hk1 := pertKappa_lt_one hμ hn
  have hkx : pertKappa μ n * ξ ^ 2 ≤ xiSq := by nlinarith [sq_nonneg ξ]
  have h1 : -R * xiSq ≤ (u ^ 2 - v ^ 2) * (pertKappa μ n * ξ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right (show -R ≤ u ^ 2 - v ^ 2 by nlinarith [sq_nonneg u])
      (show 0 ≤ pertKappa μ n * ξ ^ 2 by positivity)]
  have hsq : (1 - 2 * R * xiSq) ^ 2 ≤ (1 + 2 * pertKappa μ n * (u ^ 2 - v ^ 2) * ξ ^ 2) ^ 2 := by
    nlinarith [show 0 ≤ 1 - 2 * R * xiSq by linarith,
      show 1 - 2 * R * xiSq ≤ 1 + 2 * pertKappa μ n * (u ^ 2 - v ^ 2) * ξ ^ 2 by linarith]
  linarith [sq_nonneg (4 * pertKappa μ n * u * v * ξ ^ 2)]

/-- Uniform lower bound `1 / 4 ≤ scaledR2Sq μ n ξ u v` on `u ^ 2 + v ^ 2 ≤ 4`, `|ξ| ≤ 1 / 5`. -/
theorem scaledR2Sq_ge_quarter {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) : 1 / 4 ≤ scaledR2Sq μ n ξ u v :=
  (scaledR2Sq_ge_of_sq_sum hμ hn huv (xi_sq_le_inv_25 hξ) (by norm_num)).trans' (by norm_num)

/-- Uniform lower bound `1 / 2 ≤ scaledR2Sq μ n ξ u v` on `u ^ 2 + v ^ 2 ≤ 3`, `|ξ| ≤ 1 / 5`. -/
theorem scaledR2Sq_ge_half {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 3) (hξ : |ξ| ≤ 1 / 5) : 1 / 2 ≤ scaledR2Sq μ n ξ u v :=
  (scaledR2Sq_ge_of_sq_sum hμ hn huv (xi_sq_le_inv_25 hξ) (by norm_num)).trans' (by norm_num)

/-- Uniform lower bound `1 / 2 ≤ scaledR2Sq μ n ξ u v` on `u ^ 2 + v ^ 2 ≤ 4`, `|ξ| ≤ 1 / 6`. -/
theorem scaledR2Sq_ge_half_of_abs_le_inv_six {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 6) : 1 / 2 ≤ scaledR2Sq μ n ξ u v := by
  have h1 : |ξ| ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hξ); rw [sq_abs] at h1
  exact (scaledR2Sq_ge_of_sq_sum hμ hn huv (by linarith : ξ ^ 2 ≤ 1 / 36) (by norm_num)).trans'
    (by norm_num)

/-- Uniform lower bound `1 / 2 ≤ scaledR2 μ n ξ u v` on `u ^ 2 + v ^ 2 ≤ 4`, `|ξ| ≤ 1 / 5`. -/
theorem scaledR2_ge_half {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) : 1 / 2 ≤ scaledR2 μ n ξ u v := by
  rw [scaledR2, Real.le_sqrt (by norm_num) (by linarith [scaledR2Sq_ge_quarter hμ hn huv hξ])]
  linarith [scaledR2Sq_ge_quarter hμ hn huv hξ]

/-- Strict positivity of `scaledR2 μ n ξ u v` on `u ^ 2 + v ^ 2 ≤ 4`, `|ξ| ≤ 1 / 5`. -/
theorem scaledR2_pos {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) : 0 < scaledR2 μ n ξ u v :=
  lt_of_lt_of_le (by norm_num) (scaledR2_ge_half hμ hn huv hξ)

/-- Directional derivative of `scaledR2Sq` along a smooth planar curve. -/
theorem hasDerivAt_scaledR2Sq_comp {μ ξ t u' v' : ℝ} {n : ℕ} (hμ : μ < 1) {u v : ℝ → ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ scaledR2Sq μ n ξ (u s) (v s))
      (pertKappa μ n * ξ ^ 2 *
        ((8 * u t + 16 * pertKappa μ n * ξ ^ 2 * u t * (u t ^ 2 + v t ^ 2)) * u' +
          (-8 * v t + 16 * pertKappa μ n * ξ ^ 2 * v t * (u t ^ 2 + v t ^ 2)) * v')) t := by
  have heq : (fun s ↦ scaledR2Sq μ n ξ (u s) (v s)) = fun s ↦
      1 + 4 * pertKappa μ n * ((u s) ^ 2 - (v s) ^ 2) * ξ ^ 2 +
        4 * (pertKappa μ n) ^ 2 * ((u s) ^ 2 + (v s) ^ 2) ^ 2 * ξ ^ 4 := by
    ext s; rw [scaledR2Sq, one_sub_mu_rpow_two_thirds hμ, nat_rpow_four_thirds, pertKappa]; ring
  rw [heq]
  have hdiff := (hu.pow 2).sub (hv.pow 2)
  have hsum := (hu.pow 2).add (hv.pow 2)
  have h1 := ((hdiff.const_mul (4 * pertKappa μ n)).mul_const (ξ ^ 2)).const_add 1
  have h2 := ((hsum.pow 2).const_mul (4 * (pertKappa μ n) ^ 2)).mul_const (ξ ^ 4)
  convert h1.add h2 using 1; simp only [Pi.add_apply, Pi.pow_apply]; ring

/-! ### Exact remainder factorizations and uniform Taylor / Lipschitz bounds -/

private def yFactor (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  4 * (u ^ 2 - v ^ 2) + 4 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 2
private def xArg (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  pertKappa μ n * ξ ^ 2 * yFactor μ n ξ u v

/-- Remainder bracket in the asymptotic expansion of `((scaledR2 μ n ξ u v)⁻¹) ^ 3`. -/
def wRemBracket (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  -6 * (u ^ 2 + v ^ 2) ^ 2 + (yFactor μ n ξ u v) ^ 2 * psi2Aux (xArg μ n ξ u v)

private def remShared (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  -(yFactor μ n ξ u v) ^ 3 * phi2Aux (xArg μ n ξ u v) + 36 * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) ^ 2 +
    6 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 4 -
    4 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 2 * wRemBracket μ n ξ u v
private def remFlip (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  2 * (u ^ 2 + v ^ 2) * wRemBracket μ n ξ u v
private def remFactorU (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  2 * u * (remShared μ n ξ u v - remFlip μ n ξ u v)
private def remFactorV (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  2 * v * (remShared μ n ξ u v + remFlip μ n ξ u v)

private lemma scaledR2Sq_eq_one_add_xArg {μ : ℝ} {n : ℕ} (hμ : μ < 1) (ξ u v : ℝ) :
    scaledR2Sq μ n ξ u v = 1 + xArg μ n ξ u v := by
  rw [scaledR2Sq, one_sub_mu_rpow_two_thirds hμ, nat_rpow_four_thirds, xArg, yFactor, pertKappa]
  ring
private lemma isDiskBoundLip_yFactor {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip (75 / 4) 22 (yFactor μ n ξ) := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := pertKappa_lt_one hμ hn
  have hξ2 := xi_sq_le_inv_25 hξ
  have hc : |4 * pertKappa μ n * ξ ^ 2| ≤ 4 / 25 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ξ]
  exact ((isDiskBoundLip_diff_sq.const_mul 4).add
    ((isDiskBoundLip_sum_sq_pow_two.const_mul (4 * pertKappa μ n * ξ ^ 2)).mono
      (mul_le_mul_of_nonneg_right hc (by norm_num))
      (mul_le_mul_of_nonneg_right hc (by norm_num)))).congr (by norm_num) (by norm_num)
    (fun _ _ ↦ by simp [yFactor])
private lemma isDiskBoundLip_xArg {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip (3 / 4) 1 (xArg μ n ξ) := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := pertKappa_lt_one hμ hn
  have hξ2 := xi_sq_le_inv_25 hξ
  have hc : |pertKappa μ n * ξ ^ 2| ≤ 1 / 25 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ξ]
  exact ((isDiskBoundLip_yFactor hμ hn hξ).const_mul (pertKappa μ n * ξ ^ 2)).congr
    ((mul_le_mul_of_nonneg_right hc (by norm_num)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_right hc (by norm_num)).trans (by norm_num)) (fun _ _ ↦ rfl)

lemma isDiskBoundLip_scaledR2 {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip (3 / 2) 1 (scaledR2 μ n ξ) := by
  have hr2sq : IsDiskBoundLip (7 / 4) 1 (scaledR2Sq μ n ξ) :=
    ((IsDiskBoundLip.const 1).add (isDiskBoundLip_xArg hμ hn hξ)).congr (by norm_num) (by norm_num)
      (fun u v ↦ (scaledR2Sq_eq_one_add_xArg hμ.2 ξ u v).symm)
  refine (hr2sq.sqrt (c := 1 / 4) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun huv ↦ scaledR2Sq_ge_quarter hμ hn huv hξ)).mono ?_ (by norm_num)
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

private lemma isDiskBoundLip_phi1 {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip 2 25 (fun u v ↦ phi1Aux (xArg μ n ξ u v)) := by
  have hx := isDiskBoundLip_xArg hμ hn hξ; have hr2 := isDiskBoundLip_scaledR2 hμ hn hξ
  have homh : IsDiskBoundLip (11 / 8) (1 / 2) (fun u v ↦ 1 - xArg μ n ξ u v / 2) :=
    ((IsDiskBoundLip.const 1).sub (hx.const_mul (1 / 2))).congr (by norm_num) (by norm_num)
      (fun _ _ ↦ by ring)
  have hden := hr2.mul ((IsDiskBoundLip.const 1).add (homh.mul hr2))
  have hden_lo : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 ≤ 4 →
      1 / 2 ≤ scaledR2 μ n ξ u v * (1 + (1 - xArg μ n ξ u v / 2) * scaledR2 μ n ξ u v) := by
    intro u v huv; have hxb := abs_le.mp (hx.bound huv); have hr := scaledR2_ge_half hμ hn huv hξ
    nlinarith [show 5 / 16 ≤ (1 - xArg μ n ξ u v / 2) * scaledR2 μ n ξ u v by
      nlinarith [show 5 / 8 ≤ 1 - xArg μ n ξ u v / 2 by linarith]]
  exact (((IsDiskBoundLip.const (3 / 4)).sub (hx.const_mul (1 / 4))).mul
    (hden.inv (by norm_num) hden_lo)).congr (by norm_num) (by norm_num)
    (fun u v ↦ by rw [phi1Aux_def, ← scaledR2Sq_eq_one_add_xArg hμ.2, ← scaledR2]; ring)
private lemma isDiskBoundLip_phi2 {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip 2 35 (fun u v ↦ phi2Aux (xArg μ n ξ u v)) := by
  have hx := isDiskBoundLip_xArg hμ hn hξ; have hr2 := isDiskBoundLip_scaledR2 hμ hn hξ
  have hx2 : IsDiskBoundLip (9 / 16) (3 / 2) (fun u v ↦ (xArg μ n ξ u v) ^ 2) :=
    (hx.mul hx).congr (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hp2 : IsDiskBoundLip 2 (19 / 16)
      (fun u v ↦ 1 - xArg μ n ξ u v / 2 + 3 / 8 * (xArg μ n ξ u v) ^ 2) :=
    (((IsDiskBoundLip.const 1).sub (hx.const_mul (1 / 2))).add (hx2.const_mul (3 / 8))).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hden := hr2.mul ((IsDiskBoundLip.const 1).add (hp2.mul hr2))
  have hden_lo : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 ≤ 4 →
      1 / 2 ≤ scaledR2 μ n ξ u v *
        (1 + (1 - xArg μ n ξ u v / 2 + 3 / 8 * (xArg μ n ξ u v) ^ 2) * scaledR2 μ n ξ u v) := by
    intro u v huv; have hr := scaledR2_ge_half hμ hn huv hξ
    nlinarith [show 5 / 12 ≤ (1 - xArg μ n ξ u v / 2 + 3 / 8 * (xArg μ n ξ u v) ^ 2) *
      scaledR2 μ n ξ u v by nlinarith [sq_nonneg (xArg μ n ξ u v - 2 / 3)]]
  exact ((((IsDiskBoundLip.const (5 / 8)).sub (hx.const_mul (15 / 64))).add
    (hx2.const_mul (9 / 64))).mul (hden.inv (by norm_num) hden_lo)).congr
    (by norm_num) (by norm_num)
    (fun u v ↦ by rw [phi2Aux_def, ← scaledR2Sq_eq_one_add_xArg hμ.2, ← scaledR2]; ring)
private lemma isDiskBoundLip_psi2 {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip 24 520 (fun u v ↦ psi2Aux (xArg μ n ξ u v)) := by
  have hx := isDiskBoundLip_xArg hμ hn hξ; have hp1 := isDiskBoundLip_phi1 hμ hn hξ
  have hx2 : IsDiskBoundLip (9 / 16) (3 / 2) (fun u v ↦ (xArg μ n ξ u v) ^ 2) :=
    (hx.mul hx).congr (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hx4 : IsDiskBoundLip (81 / 256) (27 / 16) (fun u v ↦ (xArg μ n ξ u v) ^ 4) :=
    (hx2.mul hx2).congr (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have homh : IsDiskBoundLip (11 / 8) (1 / 2) (fun u v ↦ 1 - xArg μ n ξ u v / 2) :=
    ((IsDiskBoundLip.const 1).sub (hx.const_mul (1 / 2))).congr (by norm_num) (by norm_num)
      (fun _ _ ↦ by ring)
  exact (((IsDiskBoundLip.const (3 / 4)).sub (hx.const_mul (1 / 8))).add
    ((((homh.mul homh).mul hp1).const_mul 3).add
      ((((homh.mul hx2).mul (hp1.mul hp1)).const_mul 3).add
        (hx4.mul ((hp1.mul hp1).mul hp1))))).congr (by norm_num) (by norm_num)
    (fun u v ↦ by rw [psi2Aux_def]; ring)
private lemma inv_scaledR2_sub_one_eq {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    (scaledR2 μ n ξ u v)⁻¹ - 1 -
      (-2 * (1 - μ) ^ (1 / 3 : ℝ) * (u ^ 2 - v ^ 2) / (n : ℝ) ^ (2 / 3 : ℝ) * ξ ^ 2 +
        4 * (1 - μ) ^ (2 / 3 : ℝ) * (u ^ 4 - 4 * u ^ 2 * v ^ 2 + v ^ 4) /
          (n : ℝ) ^ (4 / 3 : ℝ) * ξ ^ 4) =
      (pertKappa μ n) ^ 3 * ξ ^ 6 * (12 * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) ^ 2 +
        6 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 4 -
        (yFactor μ n ξ u v) ^ 3 * phi2Aux (xArg μ n ξ u v)) := by
  have hxb := abs_le.mp ((isDiskBoundLip_xArg hμ hn hξ).bound huv)
  have hz : (√(1 + xArg μ n ξ u v))⁻¹ = 1 - xArg μ n ξ u v / 2 + 3 / 8 * (xArg μ n ξ u v) ^ 2 -
      (xArg μ n ξ u v) ^ 3 * phi2Aux (xArg μ n ξ u v) := by
    linarith [inv_sqrt_sub_quad_eq (x := xArg μ n ξ u v) (by linarith)]
  rw [scaledR2, scaledR2Sq_eq_one_add_xArg hμ.2, hz, one_sub_mu_rpow_two_thirds hμ.2,
    nat_rpow_four_thirds]; simp only [xArg, yFactor, pertKappa]; ring

/-- Exact factorization of `((scaledR2 μ n ξ u v)⁻¹) ^ 3` into linear term plus `wRemBracket`. -/
lemma inv_scaledR2_cube_eq {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    ((scaledR2 μ n ξ u v)⁻¹) ^ 3 -
      (1 - 6 * (1 - μ) ^ (1 / 3 : ℝ) * (u ^ 2 - v ^ 2) / (n : ℝ) ^ (2 / 3 : ℝ) * ξ ^ 2) =
      (pertKappa μ n) ^ 2 * ξ ^ 4 * wRemBracket μ n ξ u v := by
  have hxb := abs_le.mp ((isDiskBoundLip_xArg hμ hn hξ).bound huv)
  have hz3 : ((√(1 + xArg μ n ξ u v))⁻¹) ^ 3 =
      1 - 3 / 2 * xArg μ n ξ u v + (xArg μ n ξ u v) ^ 2 * psi2Aux (xArg μ n ξ u v) := by
    linarith [inv_sqrt_cube_sub_linear_eq (x := xArg μ n ξ u v) (by linarith) (by linarith)]
  rw [scaledR2, scaledR2Sq_eq_one_add_xArg hμ.2, hz3, wRemBracket]
  simp only [xArg, yFactor, pertKappa]; ring

/-- Uniform asymptotic expansion of `(scaledR2 μ n ξ u v)⁻¹ - 1` up to order `ξ ^ 4` with
`O((1 - μ) / n ^ 2 * |ξ| ^ 6)` remainder. -/
theorem inv_scaledR2_sub_one_approx {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    |(scaledR2 μ n ξ u v)⁻¹ - 1 -
      (-2 * (1 - μ) ^ (1 / 3 : ℝ) * (u ^ 2 - v ^ 2) / (n : ℝ) ^ (2 / 3 : ℝ) * ξ ^ 2 +
        4 * (1 - μ) ^ (2 / 3 : ℝ) * (u ^ 4 - 4 * u ^ 2 * v ^ 2 + v ^ 4) /
          (n : ℝ) ^ (4 / 3 : ℝ) * ξ ^ 4)| ≤ 15000 * (1 - μ) / (n : ℝ) ^ 2 * |ξ| ^ 6 := by
  rw [inv_scaledR2_sub_one_eq hμ hn huv hξ]
  have hk0 := pertKappa_pos hμ hn; have hk1 := pertKappa_lt_one hμ hn
  have hξ2 := xi_sq_le_inv_25 hξ
  have hk3 : (pertKappa μ n) ^ 3 = (1 - μ) / (n : ℝ) ^ 2 := by
    rw [pertKappa, div_pow, ← Real.rpow_natCast ((1 - μ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (sub_nonneg.mpr hμ.2.le),
      ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hy := (isDiskBoundLip_yFactor hμ hn hξ).mono (by norm_num : (75 / 4 : ℝ) ≤ 19) le_rfl
  have hs2 := isDiskBoundLip_sum_sq_pow_two
  have ht1 : |12 * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) ^ 2| ≤ 768 := by
    have h := ((isDiskBoundLip_diff_sq.mul hs2).const_mul 12).bound huv
    norm_num at h; simpa [mul_assoc] using h
  have ht2 : |6 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 4| ≤ 70 := by
    have hs4 : (u ^ 2 + v ^ 2) ^ 4 ≤ 256 := by
      have h := (hs2.mul hs2).bound huv; norm_num at h
      rw [show (u ^ 2 + v ^ 2) ^ 4 = (u ^ 2 + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring]; exact h
    have hkx : 6 * pertKappa μ n * ξ ^ 2 ≤ 6 / 25 := by nlinarith [sq_nonneg ξ]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hkx hs4 (by positivity) (by positivity)).trans (by norm_num)
  have ht3 : |yFactor μ n ξ u v ^ 3 * phi2Aux (xArg μ n ξ u v)| ≤ 13718 := by
    have h := ((((hy.mul hy).mul hy).mul (isDiskBoundLip_phi2 hμ hn hξ)).congr le_rfl le_rfl
      (fun _ _ ↦ by ring : ∀ u v, yFactor μ n ξ u v * yFactor μ n ξ u v *
        yFactor μ n ξ u v * phi2Aux (xArg μ n ξ u v) = yFactor μ n ξ u v ^ 3 *
        phi2Aux (xArg μ n ξ u v))).bound huv
    norm_num [abs_mul, abs_pow] at h ⊢; exact h
  have hbr : |12 * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) ^ 2 +
      6 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 4 -
      (yFactor μ n ξ u v) ^ 3 * phi2Aux (xArg μ n ξ u v)| ≤ 15000 :=
    (abs_sub _ _).trans <| (add_le_add (abs_add_le _ _) le_rfl).trans (by linarith)
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hk0 3), abs_pow, hk3]
  exact (mul_le_mul_of_nonneg_left hbr (by positivity [sub_pos.mpr hμ.2])).trans_eq (by ring)

lemma isDiskBoundLip_wRemBracket {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip 9000 210000 (wRemBracket μ n ξ) :=
  have hy := (isDiskBoundLip_yFactor hμ hn hξ).mono (by norm_num : (75 / 4 : ℝ) ≤ 19) le_rfl
  ((isDiskBoundLip_sum_sq_pow_two.const_mul (-6)).add
    ((hy.mul hy).mul (isDiskBoundLip_psi2 hμ hn hξ))).congr (by norm_num) (by norm_num)
    (fun _ _ ↦ by simp only [wRemBracket, sq])

/-- Uniform asymptotic expansion of `((scaledR2 μ n ξ u v)⁻¹) ^ 3` up to order `ξ ^ 2` with
`O((1 - μ) ^ (2 / 3) / n ^ (4 / 3) * ξ ^ 4)` remainder. -/
theorem inv_scaledR2_cube_approx {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    |((scaledR2 μ n ξ u v)⁻¹) ^ 3 -
      (1 - 6 * (1 - μ) ^ (1 / 3 : ℝ) * (u ^ 2 - v ^ 2) / (n : ℝ) ^ (2 / 3 : ℝ) * ξ ^ 2)| ≤
      9000 * (1 - μ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ) * ξ ^ 4 := by
  rw [inv_scaledR2_cube_eq hμ hn huv hξ]; have hk0 := pertKappa_pos hμ hn
  have hk2 : (pertKappa μ n) ^ 2 = (1 - μ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ) := by
    rw [pertKappa, div_pow, ← one_sub_mu_rpow_two_thirds hμ.2, ← nat_rpow_four_thirds]
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hk0 2), abs_of_nonneg (by positivity : 0 ≤ ξ ^ 4), hk2]
  exact (mul_le_mul_of_nonneg_left ((isDiskBoundLip_wRemBracket hμ hn hξ).bound huv)
    (by rw [← hk2]; positivity)).trans_eq (by ring)

private lemma scaledF1_comp_sub_leadF1_eq {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    (scaledF1 μ n ξ u v 2 - leadF1 ξ u v 2 = pertKappa μ n * ξ ^ 8 * remFactorU μ n ξ u v) ∧
      (scaledF1 μ n ξ u v 3 - leadF1 ξ u v 3 = pertKappa μ n * ξ ^ 8 * remFactorV μ n ξ u v) := by
  have h1μ : (1 - μ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) _).ne'
  have hn0 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) _).ne'
  have hz1 := inv_scaledR2_sub_one_eq hμ hn huv hξ; have hz3 := inv_scaledR2_cube_eq hμ hn huv hξ
  rw [one_sub_mu_rpow_two_thirds hμ.2, nat_rpow_four_thirds] at hz1
  have h1 : (scaledR2 μ n ξ u v)⁻¹ - 1 = -2 * pertKappa μ n * (u ^ 2 - v ^ 2) * ξ ^ 2 +
      4 * (pertKappa μ n) ^ 2 * (u ^ 4 - 4 * u ^ 2 * v ^ 2 + v ^ 4) * ξ ^ 4 +
      (pertKappa μ n) ^ 3 * ξ ^ 6 * (12 * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) ^ 2 +
        6 * pertKappa μ n * ξ ^ 2 * (u ^ 2 + v ^ 2) ^ 4 -
        (yFactor μ n ξ u v) ^ 3 * phi2Aux (xArg μ n ξ u v)) := by
    simp only [pertKappa] at hz1 ⊢; linear_combination hz1
  have h3 : ((scaledR2 μ n ξ u v)⁻¹) ^ 3 = 1 - 6 * pertKappa μ n * (u ^ 2 - v ^ 2) * ξ ^ 2 +
      (pertKappa μ n) ^ 2 * ξ ^ 4 * wRemBracket μ n ξ u v := by
    simp only [pertKappa] at hz3 ⊢; linear_combination hz3
  have hr3 : ∀ a : ℝ, a / (scaledR2 μ n ξ u v) ^ 3 = a * ((scaledR2 μ n ξ u v)⁻¹) ^ 3 :=
    fun a ↦ by rw [div_eq_mul_inv, inv_pow]
  have hkr3 : ∀ a : ℝ, a / ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ u v) ^ 3) =
      a / (1 - μ) ^ (1 / 3 : ℝ) * ((scaledR2 μ n ξ u v)⁻¹) ^ 3 :=
    fun a ↦ by rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
  constructor <;> [rw [scaledF1_apply_two, leadF1_apply_two, remFactorU];
    rw [scaledF1_apply_three, leadF1_apply_three, remFactorV]] <;>
  · rw [remShared, remFlip, one_sub_mu_rpow_two_thirds hμ.2, nat_rpow_four_thirds, hr3, hkr3, h1,
      h3]; simp only [pertKappa]; field_simp [h1μ, hn0]; ring

private lemma isDiskBoundLip_remFactors {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) :
    IsDiskBoundLip 450000 12000000 (remFactorU μ n ξ) ∧
      IsDiskBoundLip 450000 12000000 (remFactorV μ n ξ) := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := pertKappa_lt_one hμ hn
  have hξ2 := xi_sq_le_inv_25 hξ
  have hy := (isDiskBoundLip_yFactor hμ hn hξ).mono (by norm_num : (75 / 4 : ℝ) ≤ 19) le_rfl
  have hs2 := isDiskBoundLip_sum_sq_pow_two; have hw := isDiskBoundLip_wRemBracket hμ hn hξ
  have hc6 : |6 * pertKappa μ n * ξ ^ 2| ≤ 6 / 25 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ξ]
  have hc4 : |4 * pertKappa μ n * ξ ^ 2| ≤ 4 / 25 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ξ]
  have ht2 := ((isDiskBoundLip_diff_sq.mul hs2).const_mul 36).add
    (((hs2.mul hs2).const_mul (6 * pertKappa μ n * ξ ^ 2)).mono
      (mul_le_mul_of_nonneg_right hc6 (by norm_num)) (mul_le_mul_of_nonneg_right hc6 (by norm_num)))
  have ht4 := ((hs2.mul hw).const_mul (4 * pertKappa μ n * ξ ^ 2)).mono
    (mul_le_mul_of_nonneg_right hc4 (by norm_num)) (mul_le_mul_of_nonneg_right hc4 (by norm_num))
  have hshared : IsDiskBoundLip 40000 1100000 (remShared μ n ξ) :=
    (((((hy.mul hy).mul hy).mul (isDiskBoundLip_phi2 hμ hn hξ)).neg.add ht2).sub ht4).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by simp [remShared]; ring)
  have hflip : IsDiskBoundLip 72000 1800000 (remFlip μ n ξ) :=
    ((isDiskBoundLip_sum_sq.mul hw).const_mul 2).congr (by norm_num) (by norm_num)
      (fun _ _ ↦ by simp [remFlip]; ring)
  exact ⟨((IsDiskBoundLip.coord_u.mul (hshared.sub hflip)).const_mul 2).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by simp [remFactorU]; ring),
    ((IsDiskBoundLip.coord_u.swap.mul (hshared.add hflip)).const_mul 2).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by simp [remFactorV]; ring)⟩

private lemma isDiskBoundLip_leadPoly :
    IsDiskBoundLip 768 5000 (fun u v ↦ 24 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) * u) ∧
      IsDiskBoundLip 768 5000 (fun u v ↦ 24 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) * v) := by
  have hu2 : IsDiskBoundLip 4 4 (fun u _ ↦ u ^ 2) :=
    (IsDiskBoundLip.coord_u.mul IsDiskBoundLip.coord_u).congr (by norm_num) (by norm_num)
      (fun _ _ ↦ by ring)
  have huv_lip : IsDiskBoundLip 48 96 (fun u v ↦ (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) -
      2 * (u ^ 2 * v ^ 2)) :=
    ((isDiskBoundLip_diff_sq.mul isDiskBoundLip_sum_sq).sub ((hu2.mul hu2.swap).const_mul 2)).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hpU : IsDiskBoundLip 16 96 (fun u v ↦ u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) :=
    ⟨by norm_num, by norm_num, fun {u v} huv ↦ by
        rw [abs_le]
        constructor <;> nlinarith [huv, sq_nonneg u, sq_nonneg v, sq_nonneg (u ^ 2 + v ^ 2)],
      fun {u₁ v₁ u₂ v₂} h1 h2 ↦ by
        have heq : ∀ u v : ℝ, u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4 =
            (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) - 2 * (u ^ 2 * v ^ 2) := fun _ _ ↦ by ring
        simpa [heq] using huv_lip.lip h1 h2⟩
  have hL : IsDiskBoundLip 768 5000 (fun u v ↦ 24 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) * u) :=
    ((hpU.mul IsDiskBoundLip.coord_u).const_mul 24).congr (by norm_num) (by norm_num)
      (fun _ _ ↦ by ring)
  exact ⟨hL, hL.swap.congr le_rfl le_rfl (fun _ _ ↦ by ring)⟩

/-- Uniform leading-order approximation of `scaledF1` by `leadF1` with explicit
`(1 - μ) ^ (1 / 3) / n ^ (2 / 3) * |ξ| ^ 8` remainder bound. -/
theorem abs_scaledF1_sub_leadF1_le {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) (i : Fin 4) :
    |scaledF1 μ n ξ u v i - leadF1 ξ u v i| ≤
      450000 * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) * |ξ| ^ 8 := by
  have hk0 := pertKappa_pos hμ hn; have hrem := isDiskBoundLip_remFactors hμ hn hξ
  have heq := scaledF1_comp_sub_leadF1_eq hμ hn huv hξ
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, scaledF1_apply_zero, leadF1_apply_zero, sub_self,
      abs_zero]; positivity [sub_pos.mpr hμ.2]
  · simp only [Fin.mk_one, Fin.isValue, scaledF1_apply_one, leadF1_apply_one, sub_self, abs_zero]
    positivity [sub_pos.mpr hμ.2]
  · change |scaledF1 μ n ξ u v 2 - leadF1 ξ u v 2| ≤ _
    rw [heq.1, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
    exact (mul_le_mul_of_nonneg_left (hrem.1.bound huv) (by positivity)).trans_eq
      (by rw [pertKappa]; ring)
  · change |scaledF1 μ n ξ u v 3 - leadF1 ξ u v 3| ≤ _
    rw [heq.2, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
    exact (mul_le_mul_of_nonneg_left (hrem.2.bound huv) (by positivity)).trans_eq
      (by rw [pertKappa]; ring)

/-- Parameter-uniform `O(|ξ| ^ 8)` bound on `scaledF1 - leadF1`. -/
theorem abs_scaledF1_sub_leadF1_le_of_xi {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) (i : Fin 4) :
    |scaledF1 μ n ξ u v i - leadF1 ξ u v i| ≤ 450000 * |ξ| ^ 8 :=
  (abs_scaledF1_sub_leadF1_le hμ hn huv hξ i).trans <| by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (pertKappa_lt_one hμ hn).le) (by positivity)

/-- Pointwise `O(|ξ| ^ 8)` Lipschitz bound on the perturbation remainder `scaledF1 - leadF1`. -/
theorem abs_scaledF1_sub_leadF1_lip {μ ξ u₁ v₁ u₂ v₂ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5)
    (i : Fin 4) :
    |(scaledF1 μ n ξ u₁ v₁ i - leadF1 ξ u₁ v₁ i) -
        (scaledF1 μ n ξ u₂ v₂ i - leadF1 ξ u₂ v₂ i)| ≤
      12000000 * |ξ| ^ 8 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := (pertKappa_lt_one hμ hn).le
  have hrem := isDiskBoundLip_remFactors hμ hn hξ
  have heq1 := scaledF1_comp_sub_leadF1_eq hμ hn h₁ hξ
  have heq2 := scaledF1_comp_sub_leadF1_eq hμ hn h₂ hξ
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, scaledF1_apply_zero, leadF1_apply_zero, sub_self,
      abs_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, scaledF1_apply_one, leadF1_apply_one, sub_self, abs_zero]
    positivity
  · change |(scaledF1 μ n ξ u₁ v₁ 2 - leadF1 ξ u₁ v₁ 2) -
        (scaledF1 μ n ξ u₂ v₂ 2 - leadF1 ξ u₂ v₂ 2)| ≤ _
    rw [heq1.1, heq2.1, ← mul_sub, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hk1 (by positivity)) (hrem.1.lip h₁ h₂)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · change |(scaledF1 μ n ξ u₁ v₁ 3 - leadF1 ξ u₁ v₁ 3) -
        (scaledF1 μ n ξ u₂ v₂ 3 - leadF1 ξ u₂ v₂ 3)| ≤ _
    rw [heq1.2, heq2.2, ← mul_sub, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hk1 (by positivity)) (hrem.2.lip h₁ h₂)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_leadF1_sub_leadF1_le_tight (ξ : ℝ) {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4)
    (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (i : Fin 4) :
    |leadF1 ξ u₁ v₁ i - leadF1 ξ u₂ v₂ i| ≤ 5000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have hlp := isDiskBoundLip_leadPoly; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, leadF1_apply_zero, sub_self, abs_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, leadF1_apply_one, sub_self, abs_zero]; positivity
  · change |leadF1 ξ u₁ v₁ 2 - leadF1 ξ u₂ v₂ 2| ≤ _
    simp only [leadF1_apply_two]; rw [← sub_mul, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_right (hlp.1.lip h₁ h₂) (by positivity)).trans_eq (by ring)
  · change |leadF1 ξ u₁ v₁ 3 - leadF1 ξ u₂ v₂ 3| ≤ _
    simp only [leadF1_apply_three]; rw [← sub_mul, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_right (hlp.2.lip h₁ h₂) (by positivity)).trans_eq (by ring)

/-- Pointwise `O(|ξ| ^ 6)` Lipschitz bound on the leading perturbation field `leadF1`. -/
theorem abs_leadF1_sub_leadF1_le {ξ u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4)
    (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (i : Fin 4) :
    |leadF1 ξ u₁ v₁ i - leadF1 ξ u₂ v₂ i| ≤ 500000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have h5000 := abs_leadF1_sub_leadF1_le_tight ξ h₁ h₂ i
  have hnonneg : 0 ≤ |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by positivity
  linarith

/-- Pointwise `O(|ξ| ^ 6)` Lipschitz bound on the RTBP perturbation field `scaledF1`. -/
theorem abs_scaledF1_sub_scaledF1_le {μ ξ u₁ v₁ u₂ v₂ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5)
    (i : Fin 4) :
    |scaledF1 μ n ξ u₁ v₁ i - scaledF1 μ n ξ u₂ v₂ i| ≤
      500000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  rw [show scaledF1 μ n ξ u₁ v₁ i - scaledF1 μ n ξ u₂ v₂ i =
    (leadF1 ξ u₁ v₁ i - leadF1 ξ u₂ v₂ i) +
      ((scaledF1 μ n ξ u₁ v₁ i - leadF1 ξ u₁ v₁ i) -
        (scaledF1 μ n ξ u₂ v₂ i - leadF1 ξ u₂ v₂ i)) by ring]
  exact lip_combine_six_eight ξ u₁ v₁ u₂ v₂ hξ (by norm_num)
    (abs_leadF1_sub_leadF1_le_tight ξ h₁ h₂ i) (abs_scaledF1_sub_leadF1_lip hμ hn h₁ h₂ hξ i)
    (by norm_num)

/-- Pointwise `O(|ξ| ^ 6)` bound on `leadF1` on `u ^ 2 + v ^ 2 ≤ 4`. -/
theorem abs_leadF1_le {ξ u v : ℝ} (huv : u ^ 2 + v ^ 2 ≤ 4) (i : Fin 4) :
    |leadF1 ξ u v i| ≤ 768 * |ξ| ^ 6 := by
  have hlp := isDiskBoundLip_leadPoly; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, leadF1_apply_zero, abs_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, leadF1_apply_one, abs_zero]; positivity
  · change |leadF1 ξ u v 2| ≤ _; simp only [leadF1_apply_two]; rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hlp.1.bound huv) (by positivity)
  · change |leadF1 ξ u v 3| ≤ _; simp only [leadF1_apply_three]; rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hlp.2.bound huv) (by positivity)

/-- Uniform pointwise `O(|ξ| ^ 6)` bound on `scaledF1` for `μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ 1 / 5`. -/
theorem abs_scaledF1_le {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) (i : Fin 4) :
    |scaledF1 μ n ξ u v i| ≤ 20000 * |ξ| ^ 6 := by
  have hlead := abs_leadF1_le (ξ := ξ) huv i
  have hrem := abs_scaledF1_sub_leadF1_le_of_xi hμ hn huv hξ i
  have hξ8 : |ξ| ^ 8 ≤ (1 / 25) * |ξ| ^ 6 := by
    calc |ξ| ^ 8 = |ξ| ^ 2 * |ξ| ^ 6 := by ring
      _ ≤ (1 / 25) * |ξ| ^ 6 :=
          mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg ξ]) (by positivity)
  have htri := abs_add_le (scaledF1 μ n ξ u v i - leadF1 ξ u v i) (leadF1 ξ u v i)
  rw [sub_add_cancel] at htri
  linarith [pow_nonneg (abs_nonneg ξ) 6]

end

end Papers.arxiv_2203_02950
