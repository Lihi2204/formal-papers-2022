module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.DrugRegimen
public import PaperLib.Analysis.ODE.Caratheodory

import PaperLib.Optimization.Control.BoxControl
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pointwise Hamiltonian Minimization and Backward Adjoint Theory (`Sec 7.3 & 7.5`)

Pointwise Hamiltonian minimization (for both quadratic and cubic $D_{23}$ running-cost
formulations) and backward linear adjoint ODE existence, uniqueness, and exact co-state
representation for Multi-Drug Therapy (MDT) and delayed MDT plus corticosteroid optimal control in
Nayak et al. (`arXiv:2208.01980v1`).

## Main declarations

- `Papers.arxiv_2208_01980.isMinOn_mdtHamiltonian`,
  `Papers.arxiv_2208_01980.eq_mdtOptimalControl_of_isMinOn_mdtHamiltonian`: pointwise minimization
  of the quadratic-$D_{23}$ MDT Pontryagin Hamiltonian `(11)` over the admissible control box.
- `Papers.arxiv_2208_01980.isMinOn_mdtCubicHamiltonian`,
  `Papers.arxiv_2208_01980.eq_mdtCubicOptimalControl_of_isMinOn`: unique pointwise minimization
  of the cubic-$D_{23}^3$ MDT Pontryagin Hamiltonian over the admissible control box.
- `Papers.arxiv_2208_01980.isMinOn_steroidHamiltonian`,
  `Papers.arxiv_2208_01980.eq_steroidOptimalControl_of_isMinOn`: unique pointwise minimization of
  the delayed MDT plus corticosteroid Hamiltonian `(19)` over the admissible control box.
- `Papers.arxiv_2208_01980.existsUnique_mdtAdjointSolution`,
  `Papers.arxiv_2208_01980.existsUnique_steroidAdjointSolution`: backward Carathéodory existence
  and uniqueness of the terminal-zero co-state trajectories `(13)` and `(21)`.

## Source correspondence

- Section 7.3 (`main.tex` L913–951): `isMinOn_mdtHamiltonian`, `isMinOn_mdtCubicHamiltonian`,
  `existsUnique_mdtAdjointSolution`.
- Section 7.5 (`main.tex` L1159–1196): `isMinOn_steroidHamiltonian`,
  `existsUnique_steroidAdjointSolution`.

## Formalization notes

- Both quadratic and cubic $D_{23}$ formulations and the repaired feedback laws $D_{13}^*$,
  $D_{23}^*$, $D_{33}^*$, $C^*$ and delayed adjoint equations are proved here; counterexamples to
  the literal printed expressions appear in
  `Papers.arxiv_2208_01980.OptimalControlCharacterization`.
-/

public section

namespace Papers.arxiv_2208_01980

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Pointwise Hamiltonian minimization over control boxes -/

section PointwiseMinimization

private lemma projIcc_zero_eq_min_max {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    (Set.projIcc 0 M hM x : ℝ) = min (max x 0) M := by
  rcases le_total x 0 with hx0 | hx0
  · rw [Set.projIcc_of_le_left hM hx0, max_eq_right hx0, min_eq_left hM]
  · rcases le_total x M with hxM | hxM
    · rw [Set.projIcc_of_mem hM ⟨hx0, hxM⟩, max_eq_left hx0, min_eq_left hxM]
    · rw [Set.projIcc_of_right_le hM hxM, max_eq_left (hM.trans hxM), min_eq_right hxM]

private lemma quad_box_min_le_and_unique {B a M v : ℝ} (hB : 0 < B) (hM : 0 ≤ M)
    (hv : v ∈ Icc 0 M) :
    let vStar := min (max (a / (2 * B)) 0) M
    vStar ∈ Icc 0 M ∧
      B * vStar ^ 2 - a * vStar ≤ B * v ^ 2 - a * v ∧
      (B * v ^ 2 - a * v = B * vStar ^ 2 - a * vStar → v = vStar) := by
  intro vStar
  have hvStar_eq : vStar = Dynamics.quadControlMinimizer hM B a := by
    rw [Dynamics.quadControlMinimizer_apply, projIcc_zero_eq_min_max hM]
  have hmem : vStar ∈ Icc 0 M := hvStar_eq ▸ Dynamics.quadControlMinimizer_mem_Icc hM B a
  have hgap := Dynamics.quadControlObjective_minimizer_add_sq_le hM (a := a) (c := 0) hB hv
  simp only [Dynamics.quadControlObjective_apply, add_zero, ← hvStar_eq] at hgap
  refine ⟨hmem, by linarith [mul_nonneg hB.le (sq_nonneg (v - vStar))], fun heq ↦ ?_⟩
  have hsq : B * (v - vStar) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hsq hB) (sq_nonneg _)))

private lemma cubic_box_min_le_and_unique {P a M v : ℝ} (hP : 0 < P) (hM : 0 ≤ M)
    (hv : v ∈ Icc 0 M) :
    let vStar := min (max ((2 * a) / (3 * P)) 0) M
    vStar ∈ Icc 0 M ∧
      P * vStar ^ 3 - a * vStar ^ 2 ≤ P * v ^ 3 - a * v ^ 2 ∧
      (P * v ^ 3 - a * v ^ 2 = P * vStar ^ 3 - a * vStar ^ 2 → v = vStar) := by
  intro vStar
  have hmem : vStar ∈ Icc 0 M :=
    ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩
  refine ⟨hmem, ?_⟩
  rcases le_or_gt a 0 with ha | ha
  · have hvStar0 : vStar = 0 := by
      have hle0 : (2 * a) / (3 * P) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [show vStar = min (max ((2 * a) / (3 * P)) 0) M from rfl,
        max_eq_right hle0, min_eq_left hM]
    rw [hvStar0]
    have hge : 0 ≤ P * v ^ 3 - a * v ^ 2 := by
      have h1 : 0 ≤ P * v ^ 3 := mul_nonneg hP.le (pow_nonneg hv.1 3)
      have h2 : 0 ≤ -a * v ^ 2 := mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg v)
      linarith
    refine ⟨by simpa using hge, fun heq ↦ ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at heq
    have hPv3 : P * v ^ 3 = 0 := by
      have h1 : 0 ≤ P * v ^ 3 := mul_nonneg hP.le (pow_nonneg hv.1 3)
      have h2 : 0 ≤ -a * v ^ 2 := mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg v)
      linarith
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · rfl
    · have : 0 < P * v ^ 3 := by positivity
      linarith
  · set r : ℝ := (2 * a) / (3 * P)
    have hr_pos : 0 < r := div_pos (by linarith) (by positivity)
    rcases le_or_gt r M with hrM | hrM
    · have hvStar_eq : vStar = r := by
        dsimp only [vStar]
        rw [max_eq_left hr_pos.le, min_eq_left hrM]
      have ha_eq : a = (3 / 2) * P * r := by
        dsimp only [r]; field_simp [hP.ne']
      have hdiff : P * v ^ 3 - a * v ^ 2 - (P * r ^ 3 - a * r ^ 2) =
          (v - r) ^ 2 * (P * v + a / 3) := by
        rw [ha_eq]; ring
      have hfac_pos : 0 < P * v + a / 3 := by
        have : 0 ≤ P * v := mul_nonneg hP.le hv.1
        linarith
      rw [hvStar_eq]
      refine ⟨by linarith [mul_nonneg (sq_nonneg (v - r)) hfac_pos.le], fun heq ↦ ?_⟩
      have hmul0 : (v - r) ^ 2 * (P * v + a / 3) = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right hfac_pos.ne'))
    · have hvStar_eq : vStar = M := by
        dsimp only [vStar]
        rw [max_eq_left hr_pos.le, min_eq_right hrM.le]
      have ha_gt : (3 / 2) * P * M < a := by
        have hlt : M * (3 * P) < 2 * a := (lt_div_iff₀ (by positivity : 0 < 3 * P)).mp hrM
        linarith
      have hdiff : P * v ^ 3 - a * v ^ 2 - (P * M ^ 3 - a * M ^ 2) =
          (M - v) * ((a - (3 / 2) * P * M) * (M + v) + (P / 2) * (M - v) * (M + 2 * v)) := by
        ring
      have hMv_nn : 0 ≤ M - v := sub_nonneg.mpr hv.2
      have hMp_nn : 0 ≤ M + v := add_nonneg hM hv.1
      have hMp2_nn : 0 ≤ M + 2 * v := add_nonneg hM (mul_nonneg zero_le_two hv.1)
      have hpos1 : 0 ≤ (a - (3 / 2) * P * M) * (M + v) :=
        mul_nonneg (sub_nonneg.mpr ha_gt.le) hMp_nn
      have hpos2 : 0 ≤ (P / 2) * (M - v) * (M + 2 * v) :=
        mul_nonneg (mul_nonneg (half_pos hP).le hMv_nn) hMp2_nn
      rw [hvStar_eq]
      refine ⟨by linarith [mul_nonneg hMv_nn (add_nonneg hpos1 hpos2)], fun heq ↦ ?_⟩
      by_contra hne
      have hv_lt : v < M := lt_of_le_of_ne hv.2 hne
      have hMv_pos : 0 < M - v := sub_pos.mpr hv_lt
      have hM_pos : 0 < M := lt_of_le_of_lt hv.1 hv_lt
      have hMp_pos : 0 < M + v := by linarith [hv.1]
      have hstrict : 0 < (M - v) *
          ((a - (3 / 2) * P * M) * (M + v) + (P / 2) * (M - v) * (M + 2 * v)) :=
        mul_pos hMv_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha_gt) hMp_pos) hpos2)
      linarith

private lemma quad_switch_min_le_and_unique {Q b M v : ℝ} (hM : 0 ≤ M) (hv : v ∈ Icc 0 M) :
    let vStar := if Q < b then M else 0
    vStar ∈ Icc 0 M ∧
      (Q - b) * vStar ^ 2 ≤ (Q - b) * v ^ 2 ∧
      (b ≠ Q → (Q - b) * v ^ 2 = (Q - b) * vStar ^ 2 → v = vStar) := by
  intro vStar
  by_cases hQb : Q < b
  · have hvStar : vStar = M := by dsimp only [vStar]; split_ifs; rfl
    rw [hvStar]
    have hsq : v ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [hv.1, hM]) hv.2
    have hQb_neg : Q - b < 0 := sub_neg.mpr hQb
    refine ⟨⟨hM, le_rfl⟩, mul_le_mul_of_nonpos_left hsq hQb_neg.le, fun _ heq ↦ ?_⟩
    have hsq_eq : v ^ 2 = M ^ 2 := mul_left_cancel₀ hQb_neg.ne heq
    nlinarith [hv.1, hv.2, hM]
  · have hvStar : vStar = 0 := by dsimp only [vStar]; split_ifs; rfl
    rw [hvStar]
    have hbQ : b ≤ Q := not_lt.mp hQb
    have hQb_nn : 0 ≤ Q - b := sub_nonneg.mpr hbQ
    refine ⟨⟨le_rfl, hM⟩, by simpa using mul_nonneg hQb_nn (sq_nonneg v), fun hne heq ↦ ?_⟩
    have hQb_pos : 0 < Q - b := sub_pos.mpr (lt_of_le_of_ne hbQ hne)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at heq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left hQb_pos.ne')

private lemma inner_fin3_expand (lam v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ lam v = v 0 * lam 0 + v 1 * lam 1 + v 2 * lam 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, add_assoc]

private lemma mdtHamiltonian_decomp (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
    (x lam d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ =
      (x 1 + x 2 +
        (ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0) * lam 0 +
        (β * x 0 * x 2 - δ * x 1 - μ₁ * x 1) * lam 1 +
        (α * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2) * lam 2) +
      (P * (d₁ 0) ^ 2 - (x 0 * lam 0) * (d₁ 0)) +
      (P * (d₁ 1) ^ 2 - (x 1 * lam 1) * (d₁ 1)) +
      (P * (d₁ 2) ^ 3 - (x 2 * lam 2) * (d₁ 2) ^ 2) +
      (Q * (d₂ 0) ^ 2 - (x 0 * lam 0) * (d₂ 0)) +
      (Q * (d₂ 1) ^ 2 - (x 1 * lam 1) * (d₂ 1)) +
      ((Q - x 1 * lam 2) * (d₂ 2) ^ 2) +
      (R * (d₃ 0) ^ 2 - (-(x 0 * lam 0)) * (d₃ 0)) +
      (R * (d₃ 1) ^ 2 - (x 1 * lam 2) * (d₃ 1)) := by
  rw [mdtHamiltonian_def, mdtLagrangian_def, inner_fin3_expand,
    mdtControlledField_apply_zero, mdtControlledField_apply_one, mdtControlledField_apply_two,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

private lemma mdtCubicHamiltonian_decomp (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
    (x lam d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ =
      (x 1 + x 2 +
        (ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0) * lam 0 +
        (β * x 0 * x 2 - δ * x 1 - μ₁ * x 1) * lam 1 +
        (α * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2) * lam 2) +
      (P * (d₁ 0) ^ 2 - (x 0 * lam 0) * (d₁ 0)) +
      (P * (d₁ 1) ^ 2 - (x 1 * lam 1) * (d₁ 1)) +
      (P * (d₁ 2) ^ 3 - (x 2 * lam 2) * (d₁ 2) ^ 2) +
      (Q * (d₂ 0) ^ 2 - (x 0 * lam 0) * (d₂ 0)) +
      (Q * (d₂ 1) ^ 2 - (x 1 * lam 1) * (d₂ 1)) +
      (Q * (d₂ 2) ^ 3 - (x 1 * lam 2) * (d₂ 2) ^ 2) +
      (R * (d₃ 0) ^ 2 - (-(x 0 * lam 0)) * (d₃ 0)) +
      (R * (d₃ 1) ^ 2 - (x 1 * lam 2) * (d₃ 1)) := by
  rw [mdtCubicHamiltonian_def, mdtCubicLagrangian_def, inner_fin3_expand,
    mdtControlledField_apply_zero, mdtControlledField_apply_one, mdtControlledField_apply_two,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

private lemma steroidHamiltonian_eq_mdtCubic_add (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q R W_C : ℝ) (x lam d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (c : ℝ) :
    steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C x lam d₁ d₂ d₃ c =
      mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ +
        (W_C * c ^ 2 - (-(x 0 * lam 0)) * c) := by
  rw [steroidHamiltonian_def, steroidLagrangian_def, mdtCubicHamiltonian_def,
    inner_fin3_expand, inner_fin3_expand,
    steroidControlledField_apply_zero, steroidControlledField_apply_one,
    steroidControlledField_apply_two,
    mdtControlledField_apply_zero, mdtControlledField_apply_one, mdtControlledField_apply_two]
  ring

/-- Pointwise admissibility and global box minimization for the quadratic-$D_{23}$ MDT Pontryagin
Hamiltonian `(11)` (`main.tex` L921, L944–951). -/
theorem isMinOn_mdtHamiltonian
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    let d₁Star := mdtOptimalControlD1 P D₁_max x lam
    let d₂Star := mdtQuadOptimalControlD2 Q D₂_max x lam
    let d₃Star := mdtOptimalControlD3 R D₃_max x lam
    (∀ i : Fin 3, d₁Star i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i : Fin 3, d₂Star i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j : Fin 2, d₃Star j ∈ Icc 0 (D₃_max j)) ∧
      ∀ d₁ d₂ : EuclideanSpace ℝ (Fin 3), ∀ d₃ : EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 3, d₁ i ∈ Icc 0 (D₁_max i)) →
        (∀ i : Fin 3, d₂ i ∈ Icc 0 (D₂_max i)) →
        (∀ j : Fin 2, d₃ j ∈ Icc 0 (D₃_max j)) →
        mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁Star d₂Star d₃Star ≤
          mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ := by
  intro d₁Star d₂Star d₃Star
  have hd₁_mem : ∀ i : Fin 3, d₁Star i ∈ Icc 0 (D₁_max i) := fun i ↦ by
    fin_cases i
    · simpa [d₁Star, mdtOptimalControlD1_apply_zero] using
        (quad_box_min_le_and_unique (a := x 0 * lam 0) hP (hD₁ 0) (v := 0) ⟨le_rfl, hD₁ 0⟩).1
    · simpa [d₁Star, mdtOptimalControlD1_apply_one] using
        (quad_box_min_le_and_unique (a := x 1 * lam 1) hP (hD₁ 1) (v := 0) ⟨le_rfl, hD₁ 1⟩).1
    · simpa [d₁Star, mdtOptimalControlD1_apply_two, mul_assoc] using
        (cubic_box_min_le_and_unique (a := x 2 * lam 2) hP (hD₁ 2) (v := 0) ⟨le_rfl, hD₁ 2⟩).1
  have hd₂_mem : ∀ i : Fin 3, d₂Star i ∈ Icc 0 (D₂_max i) := fun i ↦ by
    fin_cases i
    · simpa [d₂Star, mdtQuadOptimalControlD2_apply_zero] using
        (quad_box_min_le_and_unique (a := x 0 * lam 0) hQ (hD₂ 0) (v := 0) ⟨le_rfl, hD₂ 0⟩).1
    · simpa [d₂Star, mdtQuadOptimalControlD2_apply_one] using
        (quad_box_min_le_and_unique (a := x 1 * lam 1) hQ (hD₂ 1) (v := 0) ⟨le_rfl, hD₂ 1⟩).1
    · simpa [d₂Star, mdtQuadOptimalControlD2_apply_two] using
        (quad_switch_min_le_and_unique (Q := Q) (b := x 1 * lam 2)
          (hD₂ 2) (v := 0) ⟨le_rfl, hD₂ 2⟩).1
  have hd₃_mem : ∀ j : Fin 2, d₃Star j ∈ Icc 0 (D₃_max j) := fun j ↦ by
    fin_cases j
    · simpa [d₃Star, mdtOptimalControlD3_apply_zero] using
        (quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hR (hD₃ 0) (v := 0) ⟨le_rfl, hD₃ 0⟩).1
    · simpa [d₃Star, mdtOptimalControlD3_apply_one] using
        (quad_box_min_le_and_unique (a := x 1 * lam 2) hR (hD₃ 1) (v := 0) ⟨le_rfl, hD₃ 1⟩).1
  refine ⟨hd₁_mem, hd₂_mem, hd₃_mem, fun d₁ d₂ d₃ hd₁ hd₂ hd₃ ↦ ?_⟩
  rw [mdtHamiltonian_decomp, mdtHamiltonian_decomp]
  have g10 := (quad_box_min_le_and_unique (a := x 0 * lam 0) hP (hD₁ 0) (hd₁ 0)).2.1
  have g11 := (quad_box_min_le_and_unique (a := x 1 * lam 1) hP (hD₁ 1) (hd₁ 1)).2.1
  have g12 := (cubic_box_min_le_and_unique (a := x 2 * lam 2) hP (hD₁ 2) (hd₁ 2)).2.1
  have g20 := (quad_box_min_le_and_unique (a := x 0 * lam 0) hQ (hD₂ 0) (hd₂ 0)).2.1
  have g21 := (quad_box_min_le_and_unique (a := x 1 * lam 1) hQ (hD₂ 1) (hd₂ 1)).2.1
  have g22 := (quad_switch_min_le_and_unique (Q := Q) (b := x 1 * lam 2) (hD₂ 2) (hd₂ 2)).2.1
  have g30 := (quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hR (hD₃ 0) (hd₃ 0)).2.1
  have g31 := (quad_box_min_le_and_unique (a := x 1 * lam 2) hR (hD₃ 1) (hd₃ 1)).2.1
  simp only [d₁Star, d₂Star, d₃Star, mdtOptimalControlD1_apply_zero, mdtOptimalControlD1_apply_one,
    mdtOptimalControlD1_apply_two, mdtQuadOptimalControlD2_apply_zero,
    mdtQuadOptimalControlD2_apply_one, mdtQuadOptimalControlD2_apply_two,
    mdtOptimalControlD3_apply_zero, mdtOptimalControlD3_apply_one]
  rw [show 2 * (x 2 * lam 2) / (3 * P) = 2 * x 2 * lam 2 / (3 * P) by ring] at g12
  linarith

private lemma eq_of_sum_eight_eq_of_le
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : ℝ}
    (h1 : b₁ ≤ a₁) (h2 : b₂ ≤ a₂) (h3 : b₃ ≤ a₃) (h4 : b₄ ≤ a₄)
    (h5 : b₅ ≤ a₅) (h6 : b₆ ≤ a₆) (h7 : b₇ ≤ a₇) (h8 : b₈ ≤ a₈)
    (heq : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ =
      b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧
      a₅ = b₅ ∧ a₆ = b₆ ∧ a₇ = b₇ ∧ a₈ = b₈ :=
  ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Uniqueness of pointwise minimizers of the quadratic-$D_{23}$ MDT Hamiltonian `(11)` across all
coordinates (and of $D_{23}$ off the singular switching surface $I \lambda_3 = Q$). -/
theorem eq_mdtOptimalControl_of_isMinOn_mdtHamiltonian
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j)
    {x lam d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)}
    (hd₁ : ∀ i : Fin 3, d₁ i ∈ Icc 0 (D₁_max i))
    (hd₂ : ∀ i : Fin 3, d₂ i ∈ Icc 0 (D₂_max i))
    (hd₃ : ∀ j : Fin 2, d₃ j ∈ Icc 0 (D₃_max j))
    (hmin : ∀ d₁' d₂' : EuclideanSpace ℝ (Fin 3), ∀ d₃' : EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 3, d₁' i ∈ Icc 0 (D₁_max i)) →
      (∀ i : Fin 3, d₂' i ∈ Icc 0 (D₂_max i)) →
      (∀ j : Fin 2, d₃' j ∈ Icc 0 (D₃_max j)) →
      mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ ≤
        mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁' d₂' d₃') :
    d₁ = mdtOptimalControlD1 P D₁_max x lam ∧
      d₂ 0 = mdtQuadOptimalControlD2 Q D₂_max x lam 0 ∧
      d₂ 1 = mdtQuadOptimalControlD2 Q D₂_max x lam 1 ∧
      (x 1 * lam 2 ≠ Q → d₂ 2 = mdtQuadOptimalControlD2 Q D₂_max x lam 2) ∧
      d₃ = mdtOptimalControlD3 R D₃_max x lam := by
  obtain ⟨h1m, h2m, h3m, hminStar⟩ :=
    isMinOn_mdtHamiltonian (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α) (μ₂ := μ₂)
      (d := d) hP hQ hR hD₁ hD₂ hD₃ x lam
  have heq : mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ =
      mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam
        (mdtOptimalControlD1 P D₁_max x lam)
        (mdtQuadOptimalControlD2 Q D₂_max x lam)
        (mdtOptimalControlD3 R D₃_max x lam) :=
    le_antisymm (hmin _ _ _ h1m h2m h3m) (hminStar d₁ d₂ d₃ hd₁ hd₂ hd₃)
  rw [mdtHamiltonian_decomp, mdtHamiltonian_decomp] at heq
  simp only [mdtOptimalControlD1_apply_zero, mdtOptimalControlD1_apply_one,
    mdtOptimalControlD1_apply_two, mdtQuadOptimalControlD2_apply_zero,
    mdtQuadOptimalControlD2_apply_one, mdtQuadOptimalControlD2_apply_two,
    mdtOptimalControlD3_apply_zero, mdtOptimalControlD3_apply_one] at heq
  rw [show 2 * x 2 * lam 2 / (3 * P) = 2 * (x 2 * lam 2) / (3 * P) by ring] at heq
  have g10 := quad_box_min_le_and_unique (a := x 0 * lam 0) hP (hD₁ 0) (hd₁ 0)
  have g11 := quad_box_min_le_and_unique (a := x 1 * lam 1) hP (hD₁ 1) (hd₁ 1)
  have g12 := cubic_box_min_le_and_unique (a := x 2 * lam 2) hP (hD₁ 2) (hd₁ 2)
  have g20 := quad_box_min_le_and_unique (a := x 0 * lam 0) hQ (hD₂ 0) (hd₂ 0)
  have g21 := quad_box_min_le_and_unique (a := x 1 * lam 1) hQ (hD₂ 1) (hd₂ 1)
  have g22 := quad_switch_min_le_and_unique (Q := Q) (b := x 1 * lam 2) (hD₂ 2) (hd₂ 2)
  have g30 := quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hR (hD₃ 0) (hd₃ 0)
  have g31 := quad_box_min_le_and_unique (a := x 1 * lam 2) hR (hD₃ 1) (hd₃ 1)
  have hsum :
      (P * d₁ 0 ^ 2 - x 0 * lam 0 * d₁ 0) + (P * d₁ 1 ^ 2 - x 1 * lam 1 * d₁ 1) +
        (P * d₁ 2 ^ 3 - x 2 * lam 2 * d₁ 2 ^ 2) + (Q * d₂ 0 ^ 2 - x 0 * lam 0 * d₂ 0) +
        (Q * d₂ 1 ^ 2 - x 1 * lam 1 * d₂ 1) + (Q - x 1 * lam 2) * d₂ 2 ^ 2 +
        (R * d₃ 0 ^ 2 - -(x 0 * lam 0) * d₃ 0) + (R * d₃ 1 ^ 2 - x 1 * lam 2 * d₃ 1) =
      (P * min (max (x 0 * lam 0 / (2 * P)) 0) (D₁_max 0) ^ 2 -
          x 0 * lam 0 * min (max (x 0 * lam 0 / (2 * P)) 0) (D₁_max 0)) +
        (P * min (max (x 1 * lam 1 / (2 * P)) 0) (D₁_max 1) ^ 2 -
          x 1 * lam 1 * min (max (x 1 * lam 1 / (2 * P)) 0) (D₁_max 1)) +
        (P * min (max (2 * (x 2 * lam 2) / (3 * P)) 0) (D₁_max 2) ^ 3 -
          x 2 * lam 2 * min (max (2 * (x 2 * lam 2) / (3 * P)) 0) (D₁_max 2) ^ 2) +
        (Q * min (max (x 0 * lam 0 / (2 * Q)) 0) (D₂_max 0) ^ 2 -
          x 0 * lam 0 * min (max (x 0 * lam 0 / (2 * Q)) 0) (D₂_max 0)) +
        (Q * min (max (x 1 * lam 1 / (2 * Q)) 0) (D₂_max 1) ^ 2 -
          x 1 * lam 1 * min (max (x 1 * lam 1 / (2 * Q)) 0) (D₂_max 1)) +
        (Q - x 1 * lam 2) * (if Q < x 1 * lam 2 then D₂_max 2 else 0) ^ 2 +
        (R * min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0) ^ 2 -
          -(x 0 * lam 0) * min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0)) +
        (R * min (max (x 1 * lam 2 / (2 * R)) 0) (D₃_max 1) ^ 2 -
          x 1 * lam 2 * min (max (x 1 * lam 2 / (2 * R)) 0) (D₃_max 1)) := by linarith
  obtain ⟨e10, e11, e12, e20, e21, e22, e30, e31⟩ :=
    eq_of_sum_eight_eq_of_le g10.2.1 g11.2.1 g12.2.1 g20.2.1 g21.2.1 g22.2.1 g30.2.1 g31.2.1 hsum
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine PiLp.ext fun i ↦ ?_
    match i with
    | 0 => rw [mdtOptimalControlD1_apply_zero]; exact g10.2.2 e10
    | 1 => rw [mdtOptimalControlD1_apply_one]; exact g11.2.2 e11
    | 2 =>
      rw [mdtOptimalControlD1_apply_two,
        show 2 * x 2 * lam 2 / (3 * P) = 2 * (x 2 * lam 2) / (3 * P) by ring]
      exact g12.2.2 e12
  · rw [mdtQuadOptimalControlD2_apply_zero]; exact g20.2.2 e20
  · rw [mdtQuadOptimalControlD2_apply_one]; exact g21.2.2 e21
  · intro hne; rw [mdtQuadOptimalControlD2_apply_two]; exact g22.2.2 hne e22
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [mdtOptimalControlD3_apply_zero]; exact g30.2.2 e30
    · rw [mdtOptimalControlD3_apply_one]; exact g31.2.2 e31

/-- Pointwise admissibility and global box minimization for the cubic-$D_{23}^3$ MDT Pontryagin
Hamiltonian (`main.tex` L898–899, L944–951). -/
theorem isMinOn_mdtCubicHamiltonian
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    let d₁Star := mdtOptimalControlD1 P D₁_max x lam
    let d₂Star := mdtCubicOptimalControlD2 Q D₂_max x lam
    let d₃Star := mdtOptimalControlD3 R D₃_max x lam
    (∀ i : Fin 3, d₁Star i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i : Fin 3, d₂Star i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j : Fin 2, d₃Star j ∈ Icc 0 (D₃_max j)) ∧
      ∀ d₁ d₂ : EuclideanSpace ℝ (Fin 3), ∀ d₃ : EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 3, d₁ i ∈ Icc 0 (D₁_max i)) →
        (∀ i : Fin 3, d₂ i ∈ Icc 0 (D₂_max i)) →
        (∀ j : Fin 2, d₃ j ∈ Icc 0 (D₃_max j)) →
        mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁Star d₂Star d₃Star ≤
          mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ := by
  intro d₁Star d₂Star d₃Star
  have hd₁_mem : ∀ i : Fin 3, d₁Star i ∈ Icc 0 (D₁_max i) := fun i ↦ by
    fin_cases i
    · simpa [d₁Star, mdtOptimalControlD1_apply_zero] using
        (quad_box_min_le_and_unique (a := x 0 * lam 0) hP (hD₁ 0) (v := 0) ⟨le_rfl, hD₁ 0⟩).1
    · simpa [d₁Star, mdtOptimalControlD1_apply_one] using
        (quad_box_min_le_and_unique (a := x 1 * lam 1) hP (hD₁ 1) (v := 0) ⟨le_rfl, hD₁ 1⟩).1
    · simpa [d₁Star, mdtOptimalControlD1_apply_two, mul_assoc] using
        (cubic_box_min_le_and_unique (a := x 2 * lam 2) hP (hD₁ 2) (v := 0) ⟨le_rfl, hD₁ 2⟩).1
  have hd₂_mem : ∀ i : Fin 3, d₂Star i ∈ Icc 0 (D₂_max i) := fun i ↦ by
    fin_cases i
    · simpa [d₂Star, mdtCubicOptimalControlD2_apply_zero] using
        (quad_box_min_le_and_unique (a := x 0 * lam 0) hQ (hD₂ 0) (v := 0) ⟨le_rfl, hD₂ 0⟩).1
    · simpa [d₂Star, mdtCubicOptimalControlD2_apply_one] using
        (quad_box_min_le_and_unique (a := x 1 * lam 1) hQ (hD₂ 1) (v := 0) ⟨le_rfl, hD₂ 1⟩).1
    · simpa [d₂Star, mdtCubicOptimalControlD2_apply_two, mul_assoc] using
        (cubic_box_min_le_and_unique (a := x 1 * lam 2) hQ (hD₂ 2) (v := 0) ⟨le_rfl, hD₂ 2⟩).1
  have hd₃_mem : ∀ j : Fin 2, d₃Star j ∈ Icc 0 (D₃_max j) := fun j ↦ by
    fin_cases j
    · simpa [d₃Star, mdtOptimalControlD3_apply_zero] using
        (quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hR (hD₃ 0) (v := 0) ⟨le_rfl, hD₃ 0⟩).1
    · simpa [d₃Star, mdtOptimalControlD3_apply_one] using
        (quad_box_min_le_and_unique (a := x 1 * lam 2) hR (hD₃ 1) (v := 0) ⟨le_rfl, hD₃ 1⟩).1
  refine ⟨hd₁_mem, hd₂_mem, hd₃_mem, fun d₁ d₂ d₃ hd₁ hd₂ hd₃ ↦ ?_⟩
  rw [mdtCubicHamiltonian_decomp, mdtCubicHamiltonian_decomp]
  have g10 := (quad_box_min_le_and_unique (a := x 0 * lam 0) hP (hD₁ 0) (hd₁ 0)).2.1
  have g11 := (quad_box_min_le_and_unique (a := x 1 * lam 1) hP (hD₁ 1) (hd₁ 1)).2.1
  have g12 := (cubic_box_min_le_and_unique (a := x 2 * lam 2) hP (hD₁ 2) (hd₁ 2)).2.1
  have g20 := (quad_box_min_le_and_unique (a := x 0 * lam 0) hQ (hD₂ 0) (hd₂ 0)).2.1
  have g21 := (quad_box_min_le_and_unique (a := x 1 * lam 1) hQ (hD₂ 1) (hd₂ 1)).2.1
  have g22 := (cubic_box_min_le_and_unique (a := x 1 * lam 2) hQ (hD₂ 2) (hd₂ 2)).2.1
  have g30 := (quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hR (hD₃ 0) (hd₃ 0)).2.1
  have g31 := (quad_box_min_le_and_unique (a := x 1 * lam 2) hR (hD₃ 1) (hd₃ 1)).2.1
  simp only [d₁Star, d₂Star, d₃Star, mdtOptimalControlD1_apply_zero, mdtOptimalControlD1_apply_one,
    mdtOptimalControlD1_apply_two, mdtCubicOptimalControlD2_apply_zero,
    mdtCubicOptimalControlD2_apply_one, mdtCubicOptimalControlD2_apply_two,
    mdtOptimalControlD3_apply_zero, mdtOptimalControlD3_apply_one]
  rw [show 2 * (x 2 * lam 2) / (3 * P) = 2 * x 2 * lam 2 / (3 * P) by ring] at g12
  rw [show 2 * (x 1 * lam 2) / (3 * Q) = 2 * x 1 * lam 2 / (3 * Q) by ring] at g22
  linarith

/-- Uniqueness of the pointwise minimizer of the cubic-$D_{23}^3$ MDT Hamiltonian across all 8
control coordinates. -/
theorem eq_mdtCubicOptimalControl_of_isMinOn
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j)
    {x lam d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)}
    (hd₁ : ∀ i : Fin 3, d₁ i ∈ Icc 0 (D₁_max i))
    (hd₂ : ∀ i : Fin 3, d₂ i ∈ Icc 0 (D₂_max i))
    (hd₃ : ∀ j : Fin 2, d₃ j ∈ Icc 0 (D₃_max j))
    (hmin : ∀ d₁' d₂' : EuclideanSpace ℝ (Fin 3), ∀ d₃' : EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 3, d₁' i ∈ Icc 0 (D₁_max i)) →
      (∀ i : Fin 3, d₂' i ∈ Icc 0 (D₂_max i)) →
      (∀ j : Fin 2, d₃' j ∈ Icc 0 (D₃_max j)) →
      mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ ≤
        mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁' d₂' d₃') :
    d₁ = mdtOptimalControlD1 P D₁_max x lam ∧
      d₂ = mdtCubicOptimalControlD2 Q D₂_max x lam ∧
      d₃ = mdtOptimalControlD3 R D₃_max x lam := by
  obtain ⟨h1m, h2m, h3m, hminStar⟩ :=
    isMinOn_mdtCubicHamiltonian (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
      (μ₂ := μ₂) (d := d) hP hQ hR hD₁ hD₂ hD₃ x lam
  have heq : mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ =
      mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam
        (mdtOptimalControlD1 P D₁_max x lam)
        (mdtCubicOptimalControlD2 Q D₂_max x lam)
        (mdtOptimalControlD3 R D₃_max x lam) :=
    le_antisymm (hmin _ _ _ h1m h2m h3m) (hminStar d₁ d₂ d₃ hd₁ hd₂ hd₃)
  rw [mdtCubicHamiltonian_decomp, mdtCubicHamiltonian_decomp] at heq
  simp only [mdtOptimalControlD1_apply_zero, mdtOptimalControlD1_apply_one,
    mdtOptimalControlD1_apply_two, mdtCubicOptimalControlD2_apply_zero,
    mdtCubicOptimalControlD2_apply_one, mdtCubicOptimalControlD2_apply_two,
    mdtOptimalControlD3_apply_zero, mdtOptimalControlD3_apply_one] at heq
  rw [show 2 * x 2 * lam 2 / (3 * P) = 2 * (x 2 * lam 2) / (3 * P) by ring] at heq
  rw [show 2 * x 1 * lam 2 / (3 * Q) = 2 * (x 1 * lam 2) / (3 * Q) by ring] at heq
  have g10 := quad_box_min_le_and_unique (a := x 0 * lam 0) hP (hD₁ 0) (hd₁ 0)
  have g11 := quad_box_min_le_and_unique (a := x 1 * lam 1) hP (hD₁ 1) (hd₁ 1)
  have g12 := cubic_box_min_le_and_unique (a := x 2 * lam 2) hP (hD₁ 2) (hd₁ 2)
  have g20 := quad_box_min_le_and_unique (a := x 0 * lam 0) hQ (hD₂ 0) (hd₂ 0)
  have g21 := quad_box_min_le_and_unique (a := x 1 * lam 1) hQ (hD₂ 1) (hd₂ 1)
  have g22 := cubic_box_min_le_and_unique (a := x 1 * lam 2) hQ (hD₂ 2) (hd₂ 2)
  have g30 := quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hR (hD₃ 0) (hd₃ 0)
  have g31 := quad_box_min_le_and_unique (a := x 1 * lam 2) hR (hD₃ 1) (hd₃ 1)
  have hsum :
      (P * d₁ 0 ^ 2 - x 0 * lam 0 * d₁ 0) + (P * d₁ 1 ^ 2 - x 1 * lam 1 * d₁ 1) +
        (P * d₁ 2 ^ 3 - x 2 * lam 2 * d₁ 2 ^ 2) + (Q * d₂ 0 ^ 2 - x 0 * lam 0 * d₂ 0) +
        (Q * d₂ 1 ^ 2 - x 1 * lam 1 * d₂ 1) + (Q * d₂ 2 ^ 3 - x 1 * lam 2 * d₂ 2 ^ 2) +
        (R * d₃ 0 ^ 2 - -(x 0 * lam 0) * d₃ 0) + (R * d₃ 1 ^ 2 - x 1 * lam 2 * d₃ 1) =
      (P * min (max (x 0 * lam 0 / (2 * P)) 0) (D₁_max 0) ^ 2 -
          x 0 * lam 0 * min (max (x 0 * lam 0 / (2 * P)) 0) (D₁_max 0)) +
        (P * min (max (x 1 * lam 1 / (2 * P)) 0) (D₁_max 1) ^ 2 -
          x 1 * lam 1 * min (max (x 1 * lam 1 / (2 * P)) 0) (D₁_max 1)) +
        (P * min (max (2 * (x 2 * lam 2) / (3 * P)) 0) (D₁_max 2) ^ 3 -
          x 2 * lam 2 * min (max (2 * (x 2 * lam 2) / (3 * P)) 0) (D₁_max 2) ^ 2) +
        (Q * min (max (x 0 * lam 0 / (2 * Q)) 0) (D₂_max 0) ^ 2 -
          x 0 * lam 0 * min (max (x 0 * lam 0 / (2 * Q)) 0) (D₂_max 0)) +
        (Q * min (max (x 1 * lam 1 / (2 * Q)) 0) (D₂_max 1) ^ 2 -
          x 1 * lam 1 * min (max (x 1 * lam 1 / (2 * Q)) 0) (D₂_max 1)) +
        (Q * min (max (2 * (x 1 * lam 2) / (3 * Q)) 0) (D₂_max 2) ^ 3 -
          x 1 * lam 2 * min (max (2 * (x 1 * lam 2) / (3 * Q)) 0) (D₂_max 2) ^ 2) +
        (R * min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0) ^ 2 -
          -(x 0 * lam 0) * min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0)) +
        (R * min (max (x 1 * lam 2 / (2 * R)) 0) (D₃_max 1) ^ 2 -
          x 1 * lam 2 * min (max (x 1 * lam 2 / (2 * R)) 0) (D₃_max 1)) := by linarith
  obtain ⟨e10, e11, e12, e20, e21, e22, e30, e31⟩ :=
    eq_of_sum_eight_eq_of_le g10.2.1 g11.2.1 g12.2.1 g20.2.1 g21.2.1 g22.2.1 g30.2.1 g31.2.1 hsum
  refine ⟨?_, ?_, ?_⟩
  · refine PiLp.ext fun i ↦ ?_
    match i with
    | 0 => rw [mdtOptimalControlD1_apply_zero]; exact g10.2.2 e10
    | 1 => rw [mdtOptimalControlD1_apply_one]; exact g11.2.2 e11
    | 2 =>
      rw [mdtOptimalControlD1_apply_two,
        show 2 * x 2 * lam 2 / (3 * P) = 2 * (x 2 * lam 2) / (3 * P) by ring]
      exact g12.2.2 e12
  · refine PiLp.ext fun i ↦ ?_
    match i with
    | 0 => rw [mdtCubicOptimalControlD2_apply_zero]; exact g20.2.2 e20
    | 1 => rw [mdtCubicOptimalControlD2_apply_one]; exact g21.2.2 e21
    | 2 =>
      rw [mdtCubicOptimalControlD2_apply_two,
        show 2 * x 1 * lam 2 / (3 * Q) = 2 * (x 1 * lam 2) / (3 * Q) by ring]
      exact g22.2.2 e22
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [mdtOptimalControlD3_apply_zero]; exact g30.2.2 e30
    · rw [mdtOptimalControlD3_apply_one]; exact g31.2.2 e31

/-- Pointwise admissibility and global box minimization for the delayed MDT plus corticosteroid
Pontryagin Hamiltonian `(19)` (`main.tex` L1162, L1188–1196). -/
theorem isMinOn_steroidHamiltonian
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R W_C : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hWC : 0 < W_C)
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max : ℝ}
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j) (hC : 0 ≤ C_max)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    let d₁Star := mdtOptimalControlD1 P D₁_max x lam
    let d₂Star := mdtCubicOptimalControlD2 Q D₂_max x lam
    let d₃Star := mdtOptimalControlD3 R D₃_max x lam
    let cStar := steroidOptimalControlC W_C C_max x lam
    (∀ i : Fin 3, d₁Star i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i : Fin 3, d₂Star i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j : Fin 2, d₃Star j ∈ Icc 0 (D₃_max j)) ∧
      cStar ∈ Icc 0 C_max ∧
      ∀ d₁ d₂ : EuclideanSpace ℝ (Fin 3), ∀ d₃ : EuclideanSpace ℝ (Fin 2), ∀ c : ℝ,
        (∀ i : Fin 3, d₁ i ∈ Icc 0 (D₁_max i)) →
        (∀ i : Fin 3, d₂ i ∈ Icc 0 (D₂_max i)) →
        (∀ j : Fin 2, d₃ j ∈ Icc 0 (D₃_max j)) →
        c ∈ Icc 0 C_max →
        steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C x lam d₁Star d₂Star d₃Star cStar ≤
          steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C x lam d₁ d₂ d₃ c := by
  intro d₁Star d₂Star d₃Star cStar
  obtain ⟨h1m, h2m, h3m, hcubic⟩ :=
    isMinOn_mdtCubicHamiltonian (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
      (μ₂ := μ₂) (d := d) hP hQ hR hD₁ hD₂ hD₃ x lam
  have hc_mem : cStar ∈ Icc 0 C_max := by
    simpa [cStar, steroidOptimalControlC_def] using
      (quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hWC hC (v := 0) ⟨le_rfl, hC⟩).1
  refine ⟨h1m, h2m, h3m, hc_mem, fun d₁ d₂ d₃ c hd₁ hd₂ hd₃ hc ↦ ?_⟩
  rw [steroidHamiltonian_eq_mdtCubic_add, steroidHamiltonian_eq_mdtCubic_add]
  have h1 := hcubic d₁ d₂ d₃ hd₁ hd₂ hd₃
  have h2 := (quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hWC hC hc).2.1
  rw [← steroidOptimalControlC_def] at h2
  exact add_le_add h1 h2

/-- Uniqueness of the pointwise minimizer of the delayed MDT plus corticosteroid Hamiltonian `(19)`
across all 9 control coordinates. -/
theorem eq_steroidOptimalControl_of_isMinOn
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R W_C : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hWC : 0 < W_C)
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max : ℝ}
    (hD₁ : ∀ i : Fin 3, 0 ≤ D₁_max i) (hD₂ : ∀ i : Fin 3, 0 ≤ D₂_max i)
    (hD₃ : ∀ j : Fin 2, 0 ≤ D₃_max j) (hC : 0 ≤ C_max)
    {x lam d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hd₁ : ∀ i : Fin 3, d₁ i ∈ Icc 0 (D₁_max i))
    (hd₂ : ∀ i : Fin 3, d₂ i ∈ Icc 0 (D₂_max i))
    (hd₃ : ∀ j : Fin 2, d₃ j ∈ Icc 0 (D₃_max j))
    (hc : c ∈ Icc 0 C_max)
    (hmin : ∀ d₁' d₂' : EuclideanSpace ℝ (Fin 3), ∀ d₃' : EuclideanSpace ℝ (Fin 2), ∀ c' : ℝ,
      (∀ i : Fin 3, d₁' i ∈ Icc 0 (D₁_max i)) →
      (∀ i : Fin 3, d₂' i ∈ Icc 0 (D₂_max i)) →
      (∀ j : Fin 2, d₃' j ∈ Icc 0 (D₃_max j)) →
      c' ∈ Icc 0 C_max →
      steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C x lam d₁ d₂ d₃ c ≤
        steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C x lam d₁' d₂' d₃' c') :
    d₁ = mdtOptimalControlD1 P D₁_max x lam ∧
      d₂ = mdtCubicOptimalControlD2 Q D₂_max x lam ∧
      d₃ = mdtOptimalControlD3 R D₃_max x lam ∧
      c = steroidOptimalControlC W_C C_max x lam := by
  obtain ⟨h1m, h2m, h3m, hcm, hminStar⟩ :=
    isMinOn_steroidHamiltonian (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
      (μ₂ := μ₂) (d := d) hP hQ hR hWC hD₁ hD₂ hD₃ hC x lam
  have h123 := eq_mdtCubicOptimalControl_of_isMinOn (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁)
    (δ := δ) (α := α) (μ₂ := μ₂) (d := d) hP hQ hR hD₁ hD₂ hD₃ hd₁ hd₂ hd₃
    fun d₁' d₂' d₃' hd₁' hd₂' hd₃' ↦ by
      have h := hmin d₁' d₂' d₃' c hd₁' hd₂' hd₃' hc
      rw [steroidHamiltonian_eq_mdtCubic_add, steroidHamiltonian_eq_mdtCubic_add] at h
      linarith
  have hc_min := hmin d₁ d₂ d₃ (steroidOptimalControlC W_C C_max x lam) hd₁ hd₂ hd₃ hcm
  rw [steroidHamiltonian_eq_mdtCubic_add, steroidHamiltonian_eq_mdtCubic_add] at hc_min
  have gc := quad_box_min_le_and_unique (a := -(x 0 * lam 0)) hWC hC hc
  rw [← steroidOptimalControlC_def] at gc
  exact ⟨h123.1, h123.2.1, h123.2.2, gc.2.2 (le_antisymm (by linarith) gc.2.1)⟩

end PointwiseMinimization

/-! ### Section 2: Backward adjoint ODE existence, uniqueness, and representation -/

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]
private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add3_le a b c]
private lemma abs_sub3_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  linarith [abs_sub (a - b) c, abs_sub a b]

section AdjointWellPosedness

private noncomputable def matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i, ∑ j, A i j • (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))

private lemma matCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : matCLM A v i = ∑ j : Fin n, A i j * v j := by
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) (matCLM A v) = _
  simp only [matCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sum,
    map_smul, smul_eq_mul, EuclideanSpace.coe_proj]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single i (fun _ _ h ↦ by
    simp [Ne.symm h]) (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (by simp [mul_comm])

private lemma matCLM_adjoint_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (matCLM A).adjoint u i = ∑ j : Fin n, A j i * u j := by
  have hi : (matCLM A).adjoint u i =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((matCLM A).adjoint u) := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hi, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, matCLM_apply, mul_comm]; congr 1
  exact (Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (by simp)

private lemma norm_matCLM_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖matCLM A‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  have hp (j : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (PiLp.norm_apply_le v j).trans_eq (one_mul _).symm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
    PiLp.norm_single, norm_one, mul_one]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp j)

private lemma aesm_matCLM {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, AEStronglyMeasurable (fun a ↦ M a i j) μ) :
    AEStronglyMeasurable (fun a ↦ matCLM (M a)) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    (hM i j).smul aestronglyMeasurable_const

private lemma qmp_add_Icc {a b c d t₀ : ℝ}
    (hmap : MapsTo (fun s : ℝ ↦ s + t₀) (Icc a b) (Icc c d)) :
    QuasiMeasurePreserving (fun s ↦ s + t₀) (volume.restrict (Icc a b))
      (volume.restrict (Icc c d)) := by
  have hm : Measurable (fun s : ℝ ↦ s + t₀) := measurable_id.add_const t₀
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hz ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA] at *
  exact measure_mono_null (t := (fun s : ℝ ↦ s + t₀) ⁻¹' (A ∩ Icc c d))
    (fun s (hs : s ∈ (fun s ↦ s + t₀) ⁻¹' A ∩ Icc a b) ↦ ⟨hs.1, hmap hs.2⟩)
    (((measurePreserving_add_right (volume : Measure ℝ) t₀).measure_preimage
      (hA.inter measurableSet_Icc).nullMeasurableSet).trans hz)

private noncomputable def steroidStateJacobian (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0 - c), 0, -(β * x 0);
     β * x 2, -(μ₁ + δ + d₁ 1 + d₂ 1), β * x 0;
     0, α - (d₂ 2) ^ 2 - d₃ 1, -(cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2)]

private lemma neg_adjoint_matCLM_sub (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    -(matCLM (steroidStateJacobian β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x)).adjoint lam -
        WithLp.toLp 2 ![0, 1, 1] =
      steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam ∧
    (matCLM (steroidStateJacobian β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x)).adjoint lam +
        WithLp.toLp 2 ![0, 1, 1] =
      -steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam := by
  have h1 : -(matCLM (steroidStateJacobian β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x)).adjoint lam -
      WithLp.toLp 2 ![0, 1, 1] = steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam := by
    refine PiLp.ext fun i ↦ ?_
    change -((matCLM _).adjoint lam i) - (![0, 1, 1] : Fin 3 → ℝ) i = _
    rw [matCLM_adjoint_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [steroidStateJacobian] <;> ring
  exact ⟨h1, by rw [← h1]; abel⟩

private lemma existsUnique_boxAdjointSolution {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max T : ℝ} (hT : 0 ≤ T) {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hD₁ : AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)))
    (hD₂ : AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)))
    (hD₃ : AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)))
    (hC : AEStronglyMeasurable C (volume.restrict (Icc 0 T)))
    (hbd : ∀ t ∈ Icc 0 T, (∀ i, D₁ t i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, D₂ t i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j, D₃ t j ∈ Icc 0 (D₃_max j)) ∧ C t ∈ Icc 0 C_max) (hx : ContinuousOn x (Icc 0 T)) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3), AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
        steroidAdjointField β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
        (steroidAdjointField β γ μ₁ δ α μ₂ d (D₁ t) (D₂ t) (D₃ t) (C t) (x t) (lam t)) t) ∧
      ∀ lam' : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn lam' (Icc 0 T) →
        (∀ t ∈ Icc 0 T, lam' t = -∫ s in t..T,
          steroidAdjointField β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) (lam' s)) →
        EqOn lam' lam (Icc 0 T) := by
  let M s := steroidStateJacobian β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s)
  let A s := matCLM (M s)
  have pr {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)}
      (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T))) (i : Fin m) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.comp_aestronglyMeasurable hf
  have px := pr (hx.aestronglyMeasurable measurableSet_Icc); have p1 := pr hD₁
  have p2 := pr hD₂; have p3 := pr hD₃
  let ca (c : ℝ) : AEStronglyMeasurable (fun _ : ℝ ↦ c) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_const
  have hM : ∀ i j : Fin 3, AEStronglyMeasurable (fun s ↦ M s i j) (volume.restrict (Icc 0 T)) := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [M, steroidStateJacobian]
    · exact ((((((ca β).mul (px 2)).add (ca μ₁)).add (ca γ)).add (p1 0)).add (p2 0)).sub
        (p3 0) |>.sub hC |>.neg
    · exact ca 0
    · exact ((ca β).mul (px 0)).neg
    · exact (ca β).mul (px 2)
    · exact ((((ca μ₁).add (ca δ)).add (p1 1)).add (p2 1)).neg
    · exact (ca β).mul (px 0)
    · exact ca 0
    · exact ((ca α).sub ((p2 2).pow 2)).sub (p3 1)
    · exact (((ca (cytokineRemovalSum d)).add (ca μ₂)).add ((p1 2).pow 2)).neg
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) := aesm_matCLM hM
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  let K₁ : ℝ := 4 * (|β| * max Rx 0) + |γ| + 2 * |μ₁| + |δ| + |α| + |cytokineRemovalSum d| +
    |μ₂| + D₁_max 0 + D₁_max 1 + (D₁_max 2) ^ 2 + D₂_max 0 + D₂_max 1 + (D₂_max 2) ^ 2 +
    D₃_max 0 + D₃_max 1 + C_max
  have hA_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc 0 T) := by
    refine (integrableOn_const (C := K₁) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]; have hc := hbd s hs
    have hb1 {u U : ℝ} (hu : u ∈ Icc 0 U) : |u| ≤ U := by rw [abs_of_nonneg hu.1]; exact hu.2
    have hb2 {u U : ℝ} (hu : u ∈ Icc 0 U) : |u ^ 2| ≤ U ^ 2 :=
      (abs_of_nonneg (sq_nonneg _)).trans_le (by nlinarith [hu.1, hu.2])
    have hbx (i : Fin 3) : |β * x s i| ≤ |β| * max Rx 0 := (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x s) i).trans
        ((hRx s hs).trans (le_max_left _ _))) (abs_nonneg _))
    have := abs_sub3_le (β * x s 2 + μ₁ + γ + D₁ s 0 + D₂ s 0) (D₃ s 0) (C s)
    have := abs_add4_le (β * x s 2 + μ₁) γ (D₁ s 0) (D₂ s 0); have := abs_add_le (β * x s 2) μ₁
    have := abs_add4_le μ₁ δ (D₁ s 1) (D₂ s 1); have := abs_sub3_le α ((D₂ s 2) ^ 2) (D₃ s 1)
    have := abs_add3_le (cytokineRemovalSum d) μ₂ ((D₁ s 2) ^ 2)
    refine (norm_matCLM_le (M s)).trans ?_
    rw [Fin.sum_univ_three]; simp_rw [Fin.sum_univ_three]
    simp only [M, steroidStateJacobian, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, abs_neg, abs_zero]
    dsimp only [K₁]; linarith [hbx 0, hbx 2, hb1 (hc.1 0), hb1 (hc.1 1), hb2 (hc.1 2),
      hb1 (hc.2.1 0), hb1 (hc.2.1 1), hb2 (hc.2.1 2), hb1 (hc.2.2.1 0), hb1 (hc.2.2.1 1),
      hb1 hc.2.2.2]
  obtain ⟨lam, hac, hterm, hint, hderiv, huniq⟩ := ODE.existsUnique_backwardAdjointSol hT
    hA_meas hA_int (integrableOn_const (C := WithLp.toLp 2 ![0, 1, 1])
      (hs := measure_Icc_lt_top.ne)) 0
  refine ⟨lam, hac, hterm, fun t ht ↦ ?_, hderiv.mono fun t ht ↦ ?_, fun lam' hlc hls ↦ ?_⟩
  · rw [hint t ht, zero_add, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ (neg_adjoint_matCLM_sub
      β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) (lam s)).2
  · dsimp only [A, M] at ht
    rwa [(neg_adjoint_matCLM_sub β γ μ₁ δ α μ₂ d (D₁ t) (D₂ t) (D₃ t) (C t) (x t) (lam t)).1]
      at ht
  · refine huniq lam' hlc fun t ht ↦ ?_; rw [zero_add, hls t ht, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ ((neg_adjoint_matCLM_sub
      β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) (lam' s)).2).symm

private lemma mdtAdjointField_eq_steroid (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x lam =
      steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ 0 x lam := by ext i; fin_cases i <;> simp

/-- Existence and uniqueness of the terminal-zero backward Carathéodory co-state solution `(13)`
for the MDT optimal control problem (`main.tex` L935–941). -/
theorem existsUnique_mdtAdjointSolution {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hT : 0 ≤ T) {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃)
    (hx : ContinuousOn x (Icc 0 T)) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
        mdtAdjointField β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (x s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
        (mdtAdjointField β γ μ₁ δ α μ₂ d (D₁ t) (D₂ t) (D₃ t) (x t) (lam t)) t) ∧
      ∀ lam' : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn lam' (Icc 0 T) →
        (∀ t ∈ Icc 0 T, lam' t = -∫ s in t..T,
          mdtAdjointField β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (x s) (lam' s)) →
        EqOn lam' lam (Icc 0 T) := by
  rcases isAdmissibleMDTControl_iff.mp hctrl with ⟨h1, h2, h3, h4⟩
  simp_rw [mdtAdjointField_eq_steroid]
  exact existsUnique_boxAdjointSolution hT h1 h2 h3 aestronglyMeasurable_zero
    (fun t ht ↦ ⟨(h4 t ht).1, (h4 t ht).2.1, (h4 t ht).2.2, ⟨le_rfl, le_rfl⟩⟩) hx

/-- Existence and uniqueness of the terminal-zero backward Carathéodory co-state solution `(21)`
for the delayed MDT plus corticosteroid optimal control problem (`main.tex` L1177–1182). -/
theorem existsUnique_steroidAdjointSolution {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C)
    (hx : ContinuousOn x (Icc 0 T)) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = 0 ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T, steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s) (x s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam (steroidAdjointField β γ μ₁ δ α μ₂ d
        (D₁ (t - τ)) (D₂ (t - τ)) (D₃ (t - τ)) (C t) (x t) (lam t)) t) ∧
      ∀ lam' : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn lam' (Icc 0 T) →
        (∀ t ∈ Icc 0 T, lam' t = -∫ s in t..T, steroidAdjointField β γ μ₁ δ α μ₂ d
          (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s) (x s) (lam' s)) →
        EqOn lam' lam (Icc 0 T) := by
  rcases isAdmissibleSteroidMDTControl_iff.mp hctrl with ⟨h1, h2, h3, h4, h5, h6⟩
  have hq : QuasiMeasurePreserving (fun t : ℝ ↦ t - τ)
      (volume.restrict (Icc 0 T)) (volume.restrict (Icc (-τ) T)) := by
    simpa only [sub_eq_add_neg] using
      qmp_add_Icc (t₀ := -τ) fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact existsUnique_boxAdjointSolution hT (h1.comp_quasiMeasurePreserving hq)
    (h2.comp_quasiMeasurePreserving hq) (h3.comp_quasiMeasurePreserving hq) h4
    (fun t ht ↦ let hm : t - τ ∈ Icc (-τ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨(h5 _ hm).1, (h5 _ hm).2.1, (h5 _ hm).2.2, h6 t ht⟩) hx

end AdjointWellPosedness

end Papers.arxiv_2208_01980
