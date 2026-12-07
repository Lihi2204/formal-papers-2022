module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wouter Kager, "A Short Simple Proof of Closedness of Convex Cones and Farkas' Lemma",
arXiv:2208.11678, https://arxiv.org/abs/2208.11678. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_11678.OptimalVector

/-!
# Farkas' Lemma and Unique Metric Projection onto a Finitely Generated Cone

Formalization of the proof of Farkas' lemma and the unique closest-point remark in Wouter Kager,
*A Short Simple Proof of Closedness of Convex Cones and Farkas' Lemma* (`arXiv:2208.11678v2`).

Given a real `m × n` matrix `A` with columns `colVec A 0, ..., colVec A (n - 1)`, the finitely
generated convex cone `matrixCone A = {A x | x ∈ nonnegOrthant n}`, and a target vector
`b : EuclideanSpace ℝ (Fin m)`, either:
- `b ∈ matrixCone A`, or
- there exists `y : EuclideanSpace ℝ (Fin m)` such that `∀ j, 0 ≤ ⟪colVec A j, y⟫` and
  `⟪b, y⟫ < 0`,
and not both.

When `b ∉ matrixCone A`, the distance `δ = sInf ((fun v ↦ ‖v - b‖) '' matrixCone A)` is attained
at a point `v ∈ matrixCone A` by closedness of `matrixCone A` (`mem_matrixCone_of_tendsto`). Taking
`y = v - b` and evaluating the right limit of `(‖y + lam • w‖ ^ 2 - ‖y‖ ^ 2) / (2 * lam)` as
`lam → 0⁺` for `w = colVec A j` and `w = -v` gives `0 ≤ ⟪colVec A j, y⟫` and
`-⟪b, y⟫ ≥ δ ^ 2 > 0`. Moreover, the closest point `v ∈ matrixCone A` to `b` is unique via the
parallelogram identity.

## Main declarations

- `Papers.arxiv_2208_11678.dist_matrixCone_nonempty`,
  `Papers.arxiv_2208_11678.dist_matrixCone_bddBelow`,
  `Papers.arxiv_2208_11678.exists_closest_in_matrixCone`: attainment of the infimal distance
  `δ = sInf ((fun v ↦ ‖v - b‖) '' matrixCone A)` inside `matrixCone A`.
- `Papers.arxiv_2208_11678.closest_in_matrixCone_sq_bound`,
  `Papers.arxiv_2208_11678.unique_closest_in_matrixCone`,
  `Papers.arxiv_2208_11678.existsUnique_closest_in_matrixCone`: quadratic parallelogram lower
  bound, uniqueness, and `∃!` characterization of the closest point `v` in `matrixCone A` to `b`.
- `Papers.arxiv_2208_11678.exists_separating_of_not_mem_matrixCone`: explicit separation witness
  `y = v - b` when `b ∉ matrixCone A`, satisfying `∀ j, 0 ≤ ⟪colVec A j, y⟫` and `⟪b, y⟫ < 0`.
- `Papers.arxiv_2208_11678.not_exists_separating_of_mem_matrixCone`: impossibility of a separating
  `y` when `b ∈ matrixCone A`.
- `Papers.arxiv_2208_11678.farkas_lemma`,
  `Papers.arxiv_2208_11678.mem_matrixCone_iff_forall_inner_nonneg`,
  `Papers.arxiv_2208_11678.exists_intended_domain_farkas_witness`: full XOR statement and dual
  membership equivalence of Farkas' lemma, plus a non-degenerate `2 × 2` witness realizing both
  alternatives.

## Source correspondence

- `main.tex` (lines 32–42): main theorem statement (`Farkas`).
- `main.tex` (lines 104–129): Proof of Farkas' lemma.
- `main.tex` (lines 131–142): Remark 1 (uniqueness of closest
  point `v ∈ K` to `b`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2208_11678

/-- The set of distances `{‖v - b‖ | v ∈ matrixCone A}` is nonempty. -/
lemma dist_matrixCone_nonempty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((fun v ↦ ‖v - b‖) '' matrixCone A).Nonempty :=
  ⟨‖(0 : EuclideanSpace ℝ (Fin m)) - b‖, 0, zero_mem_matrixCone A, rfl⟩

/-- The set of distances `{‖v - b‖ | v ∈ matrixCone A}` is bounded below by `0`. -/
lemma dist_matrixCone_bddBelow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun v ↦ ‖v - b‖) '' matrixCone A) :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩

/-- For any `A` and `b`, there exists `v ∈ matrixCone A` attaining the infimum distance
`δ = sInf ((fun v ↦ ‖v - b‖) '' matrixCone A)`. -/
theorem exists_closest_in_matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ∃ v ∈ matrixCone A, ‖v - b‖ = sInf ((fun w ↦ ‖w - b‖) '' matrixCone A) := by
  let δ : ℝ := sInf ((fun w ↦ ‖w - b‖) '' matrixCone A)
  have hS_ne : ((fun w ↦ ‖w - b‖) '' matrixCone A).Nonempty := dist_matrixCone_nonempty A b
  have hS_bdd : BddBelow ((fun w ↦ ‖w - b‖) '' matrixCone A) := dist_matrixCone_bddBelow A b
  have hseq : ∀ k : ℕ, ∃ v ∈ matrixCone A, ‖v - b‖ < δ + ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hlt : δ < δ + ((k : ℝ) + 1)⁻¹ := lt_add_of_pos_right δ (by positivity)
    obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨v, hv, hr⟩
  choose u hu_mem hu_dist using hseq
  have hbdd : ∀ k : ℕ, ‖u k‖ ≤ ‖b‖ + δ + 1 := fun k ↦ by
    have htri : ‖u k‖ ≤ ‖u k - b‖ + ‖b‖ := by
      calc
        ‖u k‖ = ‖(u k - b) + b‖ := by simp
        _ ≤ ‖u k - b‖ + ‖b‖ := norm_add_le _ _
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      exact inv_le_one_of_one_le₀ hk1
    linarith [hu_dist k]
  let R : ℝ := ‖b‖ + δ + 1
  have hu_ball : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbdd k
  obtain ⟨v, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).tendsto_subseq hu_ball
  have hv_mem : v ∈ matrixCone A :=
    mem_matrixCone_of_tendsto A (fun j ↦ hu_mem (φ j)) hφ_tend
  have hnorm_tend : Tendsto (fun j ↦ ‖u (φ j) - b‖) atTop (𝓝 ‖v - b‖) :=
    (hφ_tend.sub tendsto_const_nhds).norm
  have hupper : Tendsto (fun j ↦ δ + ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 δ) := by
    have hinv : Tendsto (fun j ↦ ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop |>.congr
        fun j ↦ by simp [one_div]
    simpa using tendsto_const_nhds.add hinv
  have hle : ‖v - b‖ ≤ δ :=
    le_of_tendsto_of_tendsto' hnorm_tend hupper fun j ↦ (hu_dist (φ j)).le
  have hge : δ ≤ ‖v - b‖ := csInf_le hS_bdd ⟨v, hv_mem, rfl⟩
  exact ⟨v, hv_mem, le_antisymm hle hge⟩

/-- Parallelogram lower bound for the closest point `v ∈ matrixCone A` to `b`: for every
`w ∈ matrixCone A`, `‖v - w‖ ^ 2 + 2 * ‖v - b‖ ^ 2 ≤ 2 * ‖w - b‖ ^ 2`. -/
theorem closest_in_matrixCone_sq_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b v w : EuclideanSpace ℝ (Fin m)} (hv : v ∈ matrixCone A) (hw : w ∈ matrixCone A)
    (hv_min : ‖v - b‖ = sInf ((fun u ↦ ‖u - b‖) '' matrixCone A)) :
    ‖v - w‖ ^ 2 + 2 * ‖v - b‖ ^ 2 ≤ 2 * ‖w - b‖ ^ 2 := by
  let δ : ℝ := sInf ((fun u ↦ ‖u - b‖) '' matrixCone A)
  let y : EuclideanSpace ℝ (Fin m) := v - b
  let z : EuclideanSpace ℝ (Fin m) := w - b
  have hmid : (2⁻¹ : ℝ) • (v + w) ∈ matrixCone A :=
    smul_mem_matrixCone (by positivity) (add_mem_matrixCone hv hw)
  have hmid_dist : δ ≤ ‖(2⁻¹ : ℝ) • (v + w) - b‖ :=
    csInf_le (dist_matrixCone_bddBelow A b) ⟨_, hmid, rfl⟩
  have hyz : y + z = (2 : ℝ) • ((2⁻¹ : ℝ) • (v + w) - b) := by
    simp only [y, z, smul_sub, smul_add, smul_smul]
    norm_num
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h2δ : 2 * δ ≤ ‖y + z‖ := by
    rw [hyz, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hmid_dist]
  have hδ_nn : 0 ≤ δ := by
    have hv_eq : ‖v - b‖ = δ := hv_min
    rw [← hv_eq]
    exact norm_nonneg _
  have hsq : (2 * δ) ^ 2 ≤ ‖y + z‖ ^ 2 := by nlinarith
  have hpar : ‖y + z‖ ^ 2 + ‖y - z‖ ^ 2 = 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) :=
    parallelogram_law_with_norm ℝ y z
  have hy_sub_z : y - z = v - w := by
    simp only [y, z]
    abel
  have hy_norm : ‖y‖ = δ := hv_min
  have hz_eq : z = w - b := rfl
  rw [hy_sub_z, hy_norm, hz_eq] at hpar
  have hv_eq : ‖v - b‖ = δ := hv_min
  rw [hv_eq]
  nlinarith

/-- The point `v ∈ matrixCone A` minimizing `‖v - b‖` is unique, with the strict inequality
`2 * ‖w - b‖ ^ 2 ≥ ‖v - w‖ ^ 2 + 2 * ‖v - b‖ ^ 2 > 2 * ‖v - b‖ ^ 2` for `w ≠ v`. -/
theorem unique_closest_in_matrixCone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b v w : EuclideanSpace ℝ (Fin m)} (hv : v ∈ matrixCone A) (hw : w ∈ matrixCone A)
    (hv_min : ‖v - b‖ = sInf ((fun u ↦ ‖u - b‖) '' matrixCone A))
    (hw_min : ‖w - b‖ = sInf ((fun u ↦ ‖u - b‖) '' matrixCone A)) :
    v = w := by
  by_contra hne
  have hbound := closest_in_matrixCone_sq_bound hv hw hv_min
  have hvw_pos : 0 < ‖v - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [hv_min, hw_min] at hbound
  linarith

/-- For every matrix `A` and target vector `b`, there exists a unique `v ∈ matrixCone A`
attaining the infimal distance `sInf ((fun u ↦ ‖u - b‖) '' matrixCone A)`. -/
theorem existsUnique_closest_in_matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ∃! v : EuclideanSpace ℝ (Fin m),
      v ∈ matrixCone A ∧ ‖v - b‖ = sInf ((fun u ↦ ‖u - b‖) '' matrixCone A) := by
  obtain ⟨v, hv, hv_min⟩ := exists_closest_in_matrixCone A b
  exact ⟨v, ⟨hv, hv_min⟩, fun w ⟨hw, hw_min⟩ ↦
    unique_closest_in_matrixCone hw hv hw_min hv_min⟩

/-- Variational inequality for `y = v - b`: if `v + lam • w ∈ matrixCone A` for all
`lam ∈ (0, 1)`, then `0 ≤ ⟪w, v - b⟫`. -/
private lemma nonneg_inner_of_ray_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b v w : EuclideanSpace ℝ (Fin m)}
    (hv_min : ‖v - b‖ = sInf ((fun u ↦ ‖u - b‖) '' matrixCone A))
    (hray : ∀ lam : ℝ, 0 < lam → lam < 1 → v + lam • w ∈ matrixCone A) :
    0 ≤ ⟪w, v - b⟫ := by
  let y : EuclideanSpace ℝ (Fin m) := v - b
  have hdiff : ∀ lam : ℝ, 0 < lam → lam < 1 →
      0 ≤ (lam / 2) * ‖w‖ ^ 2 + ⟪w, y⟫ := by
    intro lam hlam0 hlam1
    have hmem : v + lam • w ∈ matrixCone A := hray lam hlam0 hlam1
    have hδ : ‖y‖ ≤ ‖v + lam • w - b‖ := by
      rw [hv_min]
      exact csInf_le (dist_matrixCone_bddBelow A b) ⟨v + lam • w, hmem, rfl⟩
    have hyw : v + lam • w - b = y + lam • w := by
      simp only [y]
      abel
    rw [hyw] at hδ
    have hsq : ‖y‖ ^ 2 ≤ ‖y + lam • w‖ ^ 2 := by
      have hnn : 0 ≤ ‖y‖ := norm_nonneg _
      nlinarith
    have hexpand : ‖y + lam • w‖ ^ 2 - ‖y‖ ^ 2 =
        2 * lam * ((lam / 2) * ‖w‖ ^ 2 + ⟪w, y⟫) := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam0.le, inner_smul_right,
        real_inner_comm w y]
      ring
    have hprod_nn : 0 ≤ 2 * lam * ((lam / 2) * ‖w‖ ^ 2 + ⟪w, y⟫) := by
      linarith
    have h2lam_pos : 0 < 2 * lam := by linarith
    exact nonneg_of_mul_nonneg_right hprod_nn h2lam_pos
  have hlim : Tendsto (fun lam : ℝ ↦ (lam / 2) * ‖w‖ ^ 2 + ⟪w, y⟫) (𝓝[>] 0) (𝓝 ⟪w, y⟫) := by
    have hlin : Tendsto (fun lam : ℝ ↦ (lam / 2) * ‖w‖ ^ 2 + ⟪w, y⟫)
        (𝓝 0) (𝓝 ((0 / 2) * ‖w‖ ^ 2 + ⟪w, y⟫)) :=
      (((continuous_id.div_const 2).mul continuous_const).add continuous_const).continuousAt.tendsto
    have hsimp : (0 / 2 : ℝ) * ‖w‖ ^ 2 + ⟪w, y⟫ = ⟪w, y⟫ := by ring
    rw [hsimp] at hlin
    exact hlin.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with lam hlam
  exact hdiff lam hlam.1 hlam.2

/-- Separating hyperplane witness when `b ∉ matrixCone A`: there exists `y` with
`0 ≤ ⟪colVec A j, y⟫` for every column `j` and `⟪b, y⟫ < 0`. -/
theorem exists_separating_of_not_mem_matrixCone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∉ matrixCone A) :
    ∃ y : EuclideanSpace ℝ (Fin m), (∀ j : Fin n, 0 ≤ ⟪colVec A j, y⟫) ∧ ⟪b, y⟫ < 0 := by
  obtain ⟨v, hv_mem, hv_min⟩ := exists_closest_in_matrixCone A b
  let y : EuclideanSpace ℝ (Fin m) := v - b
  have hy_ne : y ≠ 0 := by
    intro hzero
    apply hb
    have hvb : v = b := sub_eq_zero.mp hzero
    rwa [← hvb]
  have hδ_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  refine ⟨y, fun j ↦ ?_, ?_⟩
  · refine nonneg_inner_of_ray_mem hv_min fun lam hlam0 _ ↦ ?_
    exact add_mem_matrixCone hv_mem (smul_mem_matrixCone hlam0.le (colVec_mem_matrixCone A j))
  · have hneg_v : 0 ≤ ⟪-v, y⟫ := by
      refine nonneg_inner_of_ray_mem hv_min fun lam hlam0 hlam1 ↦ ?_
      have heq : v + lam • (-v) = (1 - lam) • v := by
        rw [smul_neg, sub_smul, one_smul]
        abel
      rw [heq]
      exact smul_mem_matrixCone (by linarith) hv_mem
    have hby : -⟪b, y⟫ = ⟪-v, y⟫ + ‖y‖ ^ 2 := by
      have hy_def : b = v - y := by simp [y]
      rw [hy_def, inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq]
      ring
    have hsq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hδ_pos
    linarith

/-- If `b ∈ matrixCone A`, no vector `y` can satisfy both `∀ j, 0 ≤ ⟪colVec A j, y⟫` and
`⟪b, y⟫ < 0`. -/
theorem not_exists_separating_of_mem_matrixCone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ matrixCone A) :
    ¬ ∃ y : EuclideanSpace ℝ (Fin m), (∀ j : Fin n, 0 ≤ ⟪colVec A j, y⟫) ∧ ⟪b, y⟫ < 0 := by
  rintro ⟨y, hy_cols, hy_b⟩
  obtain ⟨x, hx, rfl⟩ := mem_matrixCone_iff.mp hb
  rw [toEuclideanLin_eq_sum_colVec, sum_inner] at hy_b
  have hsum_nn : 0 ≤ ∑ j : Fin n, ⟪x j • colVec A j, y⟫ := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_nonneg (hx j) (hy_cols j)
  linarith

/-- General Farkas' lemma for arbitrary real matrices `A : Matrix (Fin m) (Fin n) ℝ` and
`b : EuclideanSpace ℝ (Fin m)`: either `b ∈ matrixCone A`, or there exists `y` with
`0 ≤ ⟪colVec A j, y⟫` for all `j` and `⟪b, y⟫ < 0`, and not both. -/
theorem farkas_lemma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Xor (b ∈ matrixCone A)
      (∃ y : EuclideanSpace ℝ (Fin m), (∀ j : Fin n, 0 ≤ ⟪colVec A j, y⟫) ∧ ⟪b, y⟫ < 0) := by
  by_cases hb : b ∈ matrixCone A
  · exact Or.inl ⟨hb, not_exists_separating_of_mem_matrixCone hb⟩
  · exact Or.inr ⟨exists_separating_of_not_mem_matrixCone hb, hb⟩

/-- Dual characterization of cone membership from Farkas' lemma: `b ∈ matrixCone A` if and only
if `0 ≤ ⟪b, y⟫` for every `y` satisfying `∀ j, 0 ≤ ⟪colVec A j, y⟫`. -/
theorem mem_matrixCone_iff_forall_inner_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} :
    b ∈ matrixCone A ↔
      ∀ y : EuclideanSpace ℝ (Fin m), (∀ j : Fin n, 0 ≤ ⟪colVec A j, y⟫) → 0 ≤ ⟪b, y⟫ := by
  constructor
  · intro hb y hy
    by_contra hlt
    exact not_exists_separating_of_mem_matrixCone hb ⟨y, hy, lt_of_not_ge hlt⟩
  · intro h
    by_contra hb
    obtain ⟨y, hy_cols, hy_neg⟩ := exists_separating_of_not_mem_matrixCone hb
    linarith [h y hy_cols]

/-- Intended-domain non-vacuity witness for Farkas' lemma: there exist a `2 × 2` matrix `A`
satisfying the non-degeneracy hypotheses `A ≠ 0` and `colVec A 0 ≠ 0`, together with target
vectors `b₁, b₂ : EuclideanSpace ℝ (Fin 2)` realizing both alternatives (`b₁ ∈ matrixCone A`,
and `b₂ ∉ matrixCone A` separated by an explicit hyperplane normal `y`). -/
theorem exists_intended_domain_farkas_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ colVec A 0 ≠ 0 ∧ b₁ ∈ matrixCone A ∧ b₂ ∉ matrixCone A ∧
        ∃ y : EuclideanSpace ℝ (Fin 2),
          (∀ j : Fin 2, 0 ≤ ⟪colVec A j, y⟫) ∧ ⟪b₂, y⟫ < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b₁ : EuclideanSpace ℝ (Fin 2) := colVec A 0
  let b₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hcol0 : colVec A 0 ≠ 0 := by
    intro hzero
    have h0 : colVec A 0 0 = 0 := by rw [hzero]; rfl
    simp [colVec_apply, A] at h0
  have hA_ne : A ≠ 0 := by
    intro hzero
    apply hcol0
    ext i
    simp [colVec_apply, hzero]
  have hsep : ∃ y : EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, 0 ≤ ⟪colVec A j, y⟫) ∧ ⟪b₂, y⟫ < 0 := by
    refine ⟨y, fun j ↦ ?_, ?_⟩
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases j <;> simp [dotProduct, Fin.sum_univ_two, colVec_apply, A, y]
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, b₂, y]
  exact ⟨A, b₁, b₂, hA_ne, hcol0, colVec_mem_matrixCone A 0,
    fun hb₂ ↦ not_exists_separating_of_mem_matrixCone hb₂ hsep, hsep⟩

end Papers.arxiv_2208_11678
