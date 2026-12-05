module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.Preliminaries

/-!
# Almost Everywhere Korovkin Theorems on Euclidean Domains and `ℛ(K)`

Formalization of Section 3 (Theorem 2, Corollary 1, and Remark 4) of Sorin G. Gal and
Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone operators*
(`arXiv:2206.14102v1`).

## Main declarations

- **Pointwise Korovkin engine (Section 3, Remark 4)**:
  `tendsto_scalar_of_isSublinear_of_monotone`, `tendsto_scalar_of_isTranslatable_shift`,
  `tendsto_apply_of_isSublinear_of_monotone_of_continuousAt`,
  `tendsto_apply_of_isWeaklyNonlinear_of_monotone_of_continuousAt`,
  `tendsto_apply_posCone_of_isSublinear_of_monotone_of_continuousAt`,
  `tendsto_apply_posCone_of_isWeaklyNonlinear_of_monotone_of_continuousAt`.
- **Almost everywhere Korovkin theorems (Section 3, Theorem 2)**:
  `tendsto_ae_of_isSublinear_of_monotone`, `tendsto_ae_of_isWeaklyNonlinear_of_monotone`,
  `tendsto_ae_posCone_of_isSublinear_of_monotone`,
  `tendsto_ae_posCone_of_isWeaklyNonlinear_of_monotone`.
- **Riemann-integrable specialization (Section 3, Corollary 1)**:
  `BoxIntegral.continuous_mem_euclidRiemannSublattice`,
  `BoxIntegral.one_mem_euclidRiemannSublattice`,
  `BoxIntegral.coordProj_mem_euclidRiemannSublattice`,
  `BoxIntegral.sumSqNorm_mem_euclidRiemannSublattice`,
  `tendsto_ae_euclidRiemannSublattice_of_isSublinear_of_monotone`,
  `tendsto_ae_euclidRiemannSublattice_of_isWeaklyNonlinear_of_monotone`,
  `tendsto_ae_euclidRiemannSublattice_posCone_of_isSublinear_of_monotone`,
  `tendsto_ae_euclidRiemannSublattice_posCone_of_isWeaklyNonlinear_of_monotone`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 3 (lines 410–565 and
  587–602): Theorem 2, Corollary 1, and Remark 4.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology Metric
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2206_14102

/-! ### 1. Section 3 — Pointwise Engine (Remark 4) and Theorem 2 -/

section PointwiseKorovkin

variable {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {E : VectorSublattice (X → ℝ)}

private lemma coe_add_apply (f g : E) (x : X) : (f + g).1 x = f.1 x + g.1 x := rfl

private lemma coe_smul_apply (c : ℝ) (f : E) (x : X) : (c • f).1 x = c * f.1 x := rfl

private lemma coe_finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → E) (x : X) :
    (∑ i ∈ s, g i).1 x = ∑ i ∈ s, (g i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add_apply, ih]

private lemma quad_bound_of_bdd_of_lt_delta {f : X → ℝ} {B : ℝ} (hB : ∀ x : X, |f x| ≤ B)
    {ω : X} {ε δ : ℝ} (hε : 0 ≤ ε) (hδpos : 0 < δ)
    (hδ : ∀ x : X, dist x ω < δ → |f x - f ω| < ε) (x : X) :
    |f x - f ω| ≤ ε + (2 * max B 0 / δ ^ 2) * ‖x.1 - ω.1‖ ^ 2 := by
  have hB0 : ∀ y : X, |f y| ≤ max B 0 := fun y ↦ (hB y).trans (le_max_left B 0)
  have hM0 : 0 ≤ max B 0 := le_max_right B 0
  by_cases hdist : dist x ω < δ
  · linarith [hδ x hdist, show 0 ≤ (2 * max B 0 / δ ^ 2) * ‖x.1 - ω.1‖ ^ 2 by positivity]
  · have hge : δ ≤ ‖x.1 - ω.1‖ := by rw [← dist_eq_norm]; exact not_lt.mp hdist
    have hsq_ge : 1 ≤ ‖x.1 - ω.1‖ ^ 2 / δ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hδpos)]; nlinarith [hδpos]
    have habs : |f x - f ω| ≤ 2 * max B 0 :=
      (abs_sub _ _).trans ((add_le_add (hB0 x) (hB0 ω)).trans_eq (two_mul _).symm)
    have hmul : 2 * max B 0 ≤ (2 * max B 0 / δ ^ 2) * ‖x.1 - ω.1‖ ^ 2 := by
      calc
        2 * max B 0 = (2 * max B 0) * 1 := (mul_one _).symm
        _ ≤ (2 * max B 0) * (‖x.1 - ω.1‖ ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_ge (by linarith)
        _ = (2 * max B 0 / δ ^ 2) * ‖x.1 - ω.1‖ ^ 2 := by ring
    linarith

/-- Quantitative pointwise upper bound on `|φ f - f ω|` for any monotone sublinear functional
`φ : E → ℝ` in terms of the `(2N + 2)` Euclidean Korovkin test functions. -/
theorem scalar_abs_sub_le_test_comb (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {φ : E → ℝ} (hsub : IsSublinearOperator φ) (hmono : Monotone φ)
    {f : E} (hf0 : 0 ≤ f) {B : ℝ} (hB : ∀ x : X, |f.1 x| ≤ B)
    {ω : X} {ε δ : ℝ} (hε : 0 ≤ ε) (hδpos : 0 < δ)
    (hδ : ∀ x : X, dist x ω < δ → |f.1 x - f.1 ω| < ε)
    {M' : ℝ} (hM'_ge : ∀ k : Fin N, EuclideanSpace.coordProj X k ω ≤ M') (hM'_0 : 0 ≤ M') :
    |φ f - f.1 ω| ≤
      ε * φ ⟨1, h1⟩ + (2 * max B 0 / δ ^ 2) * (φ ⟨EuclideanSpace.sumSqNorm X, hsq⟩ +
        2 * (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) *
          φ ⟨EuclideanSpace.coordProj X k, hpr k⟩) +
        (2 * M') * (∑ k : Fin N, φ ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩) +
        ‖ω.1‖ ^ 2 * φ ⟨1, h1⟩) +
      f.1 ω * |φ ⟨1, h1⟩ - 1| := by
  let u1 : E := ⟨1, h1⟩
  let upr : Fin N → E := fun k ↦ ⟨EuclideanSpace.coordProj X k, hpr k⟩
  let unpr : Fin N → E := fun k ↦ ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩
  let usq : E := ⟨EuclideanSpace.sumSqNorm X, hsq⟩
  let q : E := usq + (2 : ℝ) • (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) • upr k) +
    (2 * M') • (∑ k : Fin N, unpr k) + ‖ω.1‖ ^ 2 • u1
  have hC0 : 0 ≤ 2 * max B 0 / δ ^ 2 := by have := le_max_right B 0; positivity
  have hstep1 : |φ f - f.1 ω| ≤ φ |f - f.1 ω • u1| + f.1 ω * |φ u1 - 1| := by
    have htri := abs_sub_le (φ f) (φ (f.1 ω • u1)) (f.1 ω)
    have hlip := hsub.abs_sub_le_of_monotone hmono f (f.1 ω • u1)
    have hhom : |φ (f.1 ω • u1) - f.1 ω| = f.1 ω * |φ u1 - 1| := by
      rw [hsub.map_smul_of_nonneg (hf0 ω) u1, smul_eq_mul,
        show f.1 ω * φ u1 - f.1 ω = f.1 ω * (φ u1 - 1) by ring, abs_mul, abs_of_nonneg (hf0 ω)]
    linarith
  have hdom : |f - f.1 ω • u1| ≤ ε • u1 + (2 * max B 0 / δ ^ 2) • q := fun x ↦ by
    change |f.1 x - f.1 ω * 1| ≤ _
    rw [mul_one]
    refine (quad_bound_of_bdd_of_lt_delta hB hε hδpos hδ x).trans_eq ?_
    rw [EuclideanSpace.norm_sub_sq_eq_test_combination x ω M']
    simp only [q, u1, upr, unpr, usq, coe_add_apply, coe_smul_apply, coe_finset_sum_apply,
      Pi.one_apply, mul_one, Pi.neg_apply, EuclideanSpace.coordProj_apply,
      EuclideanSpace.sumSqNorm_apply]
  have hq : φ q ≤ φ usq + 2 * (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) * φ (upr k)) +
      (2 * M') * (∑ k : Fin N, φ (unpr k)) + ‖ω.1‖ ^ 2 * φ u1 := by
    have ha1 := hsub.map_add_le
      (usq + (2 : ℝ) • (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) • upr k) +
        (2 * M') • (∑ k : Fin N, unpr k)) (‖ω.1‖ ^ 2 • u1)
    have ha2 := hsub.map_add_le
      (usq + (2 : ℝ) • (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) • upr k))
      ((2 * M') • (∑ k : Fin N, unpr k))
    have ha3 := hsub.map_add_le usq
      ((2 : ℝ) • (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) • upr k))
    have hs1 : φ ((2 : ℝ) • (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) • upr k)) ≤
        2 * ∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) * φ (upr k) := by
      rw [hsub.map_smul_of_nonneg (by norm_num), smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ((hsub.sum_le Finset.univ _).trans_eq ?_) (by norm_num)
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hsub.map_smul_of_nonneg (sub_nonneg.mpr (hM'_ge k)), smul_eq_mul]
    have hs2 : φ ((2 * M') • (∑ k : Fin N, unpr k)) ≤ (2 * M') * ∑ k : Fin N, φ (unpr k) := by
      rw [hsub.map_smul_of_nonneg (by linarith), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hsub.sum_le Finset.univ _) (by linarith)
    have hs3 : φ (‖ω.1‖ ^ 2 • u1) = ‖ω.1‖ ^ 2 * φ u1 := by
      rw [hsub.map_smul_of_nonneg (sq_nonneg _), smul_eq_mul]
    linarith
  have h1' := (hmono hdom).trans (hsub.map_convex_le hε hC0 u1 q)
  simp only [smul_eq_mul] at h1'
  linarith [mul_le_mul_of_nonneg_left hq hC0]

private lemma scalar_abs_sub_le_posCone_comb (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    (hpos : ∀ (x : X) (k : Fin N), 0 ≤ x.1.ofLp k)
    {φ : E → ℝ} (hsub : IsSublinearOperator φ) (hmono : Monotone φ)
    {f : E} (hf0 : 0 ≤ f) {B : ℝ} (hB : ∀ x : X, |f.1 x| ≤ B)
    {ω : X} {ε δ : ℝ} (hε : 0 ≤ ε) (hδpos : 0 < δ)
    (hδ : ∀ x : X, dist x ω < δ → |f.1 x - f.1 ω| < ε) :
    |φ f - f.1 ω| ≤
      ε * φ ⟨1, h1⟩ + (2 * max B 0 / δ ^ 2) * (φ ⟨EuclideanSpace.sumSqNorm X, hsq⟩ +
        2 * (∑ k : Fin N, EuclideanSpace.coordProj X k ω *
          φ ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩) +
        ‖ω.1‖ ^ 2 * φ ⟨1, h1⟩) +
      f.1 ω * |φ ⟨1, h1⟩ - 1| := by
  let u1 : E := ⟨1, h1⟩
  let unpr : Fin N → E := fun k ↦ ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩
  let usq : E := ⟨EuclideanSpace.sumSqNorm X, hsq⟩
  let q : E := usq + (2 : ℝ) • (∑ k : Fin N, EuclideanSpace.coordProj X k ω • unpr k) +
    ‖ω.1‖ ^ 2 • u1
  have hC0 : 0 ≤ 2 * max B 0 / δ ^ 2 := by have := le_max_right B 0; positivity
  have hstep1 : |φ f - f.1 ω| ≤ φ |f - f.1 ω • u1| + f.1 ω * |φ u1 - 1| := by
    have htri := abs_sub_le (φ f) (φ (f.1 ω • u1)) (f.1 ω)
    have hlip := hsub.abs_sub_le_of_monotone hmono f (f.1 ω • u1)
    have hhom : |φ (f.1 ω • u1) - f.1 ω| = f.1 ω * |φ u1 - 1| := by
      rw [hsub.map_smul_of_nonneg (hf0 ω) u1, smul_eq_mul,
        show f.1 ω * φ u1 - f.1 ω = f.1 ω * (φ u1 - 1) by ring, abs_mul, abs_of_nonneg (hf0 ω)]
    linarith
  have hdom : |f - f.1 ω • u1| ≤ ε • u1 + (2 * max B 0 / δ ^ 2) • q := fun x ↦ by
    change |f.1 x - f.1 ω * 1| ≤ _
    rw [mul_one]
    refine (quad_bound_of_bdd_of_lt_delta hB hε hδpos hδ x).trans_eq ?_
    rw [EuclideanSpace.norm_sub_sq_eq_posCone_test_combination x ω]
    simp only [q, u1, unpr, usq, coe_add_apply, coe_smul_apply, coe_finset_sum_apply,
      Pi.one_apply, mul_one, Pi.neg_apply, EuclideanSpace.coordProj_apply,
      EuclideanSpace.sumSqNorm_apply]
  have hq : φ q ≤ φ usq + 2 * (∑ k : Fin N, EuclideanSpace.coordProj X k ω * φ (unpr k)) +
      ‖ω.1‖ ^ 2 * φ u1 := by
    have ha1 := hsub.map_add_le
      (usq + (2 : ℝ) • (∑ k : Fin N, EuclideanSpace.coordProj X k ω • unpr k)) (‖ω.1‖ ^ 2 • u1)
    have ha2 := hsub.map_add_le usq
      ((2 : ℝ) • (∑ k : Fin N, EuclideanSpace.coordProj X k ω • unpr k))
    have hs1 : φ ((2 : ℝ) • (∑ k : Fin N, EuclideanSpace.coordProj X k ω • unpr k)) ≤
        2 * ∑ k : Fin N, EuclideanSpace.coordProj X k ω * φ (unpr k) := by
      rw [hsub.map_smul_of_nonneg (by norm_num), smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ((hsub.sum_le Finset.univ _).trans_eq ?_) (by norm_num)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.coordProj_apply, hsub.map_smul_of_nonneg (hpos ω k), smul_eq_mul]
    have hs2 : φ (‖ω.1‖ ^ 2 • u1) = ‖ω.1‖ ^ 2 * φ u1 := by
      rw [hsub.map_smul_of_nonneg (sq_nonneg _), smul_eq_mul]
    linarith
  have h1' := (hmono hdom).trans (hsub.map_convex_le hε hC0 u1 q)
  simp only [smul_eq_mul] at h1'
  linarith [mul_le_mul_of_nonneg_left hq hC0]

/-- Scalar functional convergence at a continuity point `ω` for monotone sublinear functionals
(nonnegative `f`). -/
theorem tendsto_scalar_of_isSublinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {φ : ℕ → E → ℝ} (hsub : ∀ n, IsSublinearOperator (φ n)) (hmono : ∀ n, Monotone (φ n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ φ n h) atTop (𝓝 (h.1 ω)))
    {f : E} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ φ n f) atTop (𝓝 (f.1 ω)) := by
  obtain ⟨B, hB⟩ := hbdd
  have ht1 : Tendsto (fun n ↦ φ n ⟨1, h1⟩) atTop (𝓝 1) := by simpa using htest ⟨1, h1⟩ (Or.inl rfl)
  have htpr : ∀ k, Tendsto (fun n ↦ φ n ⟨EuclideanSpace.coordProj X k, hpr k⟩) atTop
      (𝓝 (EuclideanSpace.coordProj X k ω)) :=
    fun k ↦ htest ⟨EuclideanSpace.coordProj X k, hpr k⟩ (Or.inr (Or.inl ⟨k, rfl⟩))
  have htnpr : ∀ k, Tendsto (fun n ↦ φ n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩) atTop
      (𝓝 (-EuclideanSpace.coordProj X k ω)) := fun k ↦ by
    have h := htest ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩
      (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
    simpa only [Pi.neg_apply] using h
  have htsq : Tendsto (fun n ↦ φ n ⟨EuclideanSpace.sumSqNorm X, hsq⟩) atTop
      (𝓝 (EuclideanSpace.sumSqNorm X ω)) :=
    htest ⟨EuclideanSpace.sumSqNorm X, hsq⟩ (Or.inr (Or.inr (Or.inr rfl)))
  let M' : ℝ := ∑ k : Fin N, |EuclideanSpace.coordProj X k ω|
  have hM'_0 : 0 ≤ M' := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hM'_ge : ∀ k : Fin N, EuclideanSpace.coordProj X k ω ≤ M' := fun k ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |EuclideanSpace.coordProj X j ω|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hδ' : ∀ x : X, dist x ω < δ → |f.1 x - f.1 ω| < ε / 2 := fun x hx ↦ by
    simpa only [Real.dist_eq] using hδ hx
  let R : ℕ → ℝ := fun n ↦
    (ε / 2) * φ n ⟨1, h1⟩ + (2 * max B 0 / δ ^ 2) * (φ n ⟨EuclideanSpace.sumSqNorm X, hsq⟩ +
      2 * (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) *
        φ n ⟨EuclideanSpace.coordProj X k, hpr k⟩) +
      (2 * M') * (∑ k : Fin N, φ n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩) +
      ‖ω.1‖ ^ 2 * φ n ⟨1, h1⟩) +
    f.1 ω * |φ n ⟨1, h1⟩ - 1|
  have hR_lim : Tendsto R atTop (𝓝 (ε / 2)) := by
    have hsum1 := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      (tendsto_const_nhds (x := M' - EuclideanSpace.coordProj X k ω)).mul (htpr k)
    have hsum2 := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ htnpr k
    have hquad_zero : EuclideanSpace.sumSqNorm X ω +
        2 * (∑ k : Fin N, (M' - EuclideanSpace.coordProj X k ω) * EuclideanSpace.coordProj X k ω) +
        (2 * M') * (∑ k : Fin N, (-EuclideanSpace.coordProj X k ω)) + ‖ω.1‖ ^ 2 * 1 = 0 := by
      have hcomb := EuclideanSpace.norm_sub_sq_eq_test_combination ω ω M'
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Pi.one_apply] at hcomb
      linarith
    have htail : Tendsto (fun n ↦ f.1 ω * |φ n ⟨1, h1⟩ - 1|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f.1 ω)).mul
        (ht1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    have hcomb_lim : Tendsto R atTop (𝓝
        ((ε / 2) * 1 + (2 * max B 0 / δ ^ 2) * (EuclideanSpace.sumSqNorm X ω +
          2 * (∑ k : Fin N,
            (M' - EuclideanSpace.coordProj X k ω) * EuclideanSpace.coordProj X k ω) +
          (2 * M') * (∑ k : Fin N, (-EuclideanSpace.coordProj X k ω)) + ‖ω.1‖ ^ 2 * 1) + 0)) :=
      ((tendsto_const_nhds.mul ht1).add
        ((tendsto_const_nhds (x := 2 * max B 0 / δ ^ 2)).mul
          (((htsq.add (tendsto_const_nhds.mul hsum1)).add
            (tendsto_const_nhds.mul hsum2)).add (tendsto_const_nhds.mul ht1)))).add htail
    rw [hquad_zero, mul_zero, add_zero, mul_one, add_zero] at hcomb_lim
    exact hcomb_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hR_lim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hRn : |R n - ε / 2| < ε / 2 := by simpa only [Real.dist_eq] using hN₀ n hn
  have hbound : |φ n f - f.1 ω| ≤ R n :=
    scalar_abs_sub_le_test_comb h1 hpr hsq (hsub n) (hmono n) hf0 hB (half_pos hε).le hδpos hδ'
      hM'_ge hM'_0
  linarith [(abs_lt.mp hRn).2]

private lemma tendsto_scalar_posCone_of_isSublinear_of_monotone_aux
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E) (hpos : ∀ (x : X) (k : Fin N), 0 ≤ x.1.ofLp k)
    {φ : ℕ → E → ℝ} (hsub : ∀ n, IsSublinearOperator (φ n)) (hmono : ∀ n, Monotone (φ n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ φ n h) atTop (𝓝 (h.1 ω)))
    {f : E} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ φ n f) atTop (𝓝 (f.1 ω)) := by
  obtain ⟨B, hB⟩ := hbdd
  have ht1 : Tendsto (fun n ↦ φ n ⟨1, h1⟩) atTop (𝓝 1) := by simpa using htest ⟨1, h1⟩ (Or.inl rfl)
  have htnpr : ∀ k, Tendsto (fun n ↦ φ n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩) atTop
      (𝓝 (-EuclideanSpace.coordProj X k ω)) := fun k ↦ by
    have h := htest ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ (Or.inr (Or.inl ⟨k, rfl⟩))
    simpa only [Pi.neg_apply] using h
  have htsq : Tendsto (fun n ↦ φ n ⟨EuclideanSpace.sumSqNorm X, hsq⟩) atTop
      (𝓝 (EuclideanSpace.sumSqNorm X ω)) :=
    htest ⟨EuclideanSpace.sumSqNorm X, hsq⟩ (Or.inr (Or.inr rfl))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hδ' : ∀ x : X, dist x ω < δ → |f.1 x - f.1 ω| < ε / 2 := fun x hx ↦ by
    simpa only [Real.dist_eq] using hδ hx
  let R : ℕ → ℝ := fun n ↦
    (ε / 2) * φ n ⟨1, h1⟩ + (2 * max B 0 / δ ^ 2) * (φ n ⟨EuclideanSpace.sumSqNorm X, hsq⟩ +
      2 * (∑ k : Fin N, EuclideanSpace.coordProj X k ω *
        φ n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩) +
      ‖ω.1‖ ^ 2 * φ n ⟨1, h1⟩) +
    f.1 ω * |φ n ⟨1, h1⟩ - 1|
  have hR_lim : Tendsto R atTop (𝓝 (ε / 2)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      (tendsto_const_nhds (x := EuclideanSpace.coordProj X k ω)).mul (htnpr k)
    have hquad_zero : EuclideanSpace.sumSqNorm X ω +
        2 * (∑ k : Fin N, EuclideanSpace.coordProj X k ω * (-EuclideanSpace.coordProj X k ω)) +
        ‖ω.1‖ ^ 2 * 1 = 0 := by
      have hcomb := EuclideanSpace.norm_sub_sq_eq_posCone_test_combination ω ω
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Pi.one_apply] at hcomb
      linarith
    have htail : Tendsto (fun n ↦ f.1 ω * |φ n ⟨1, h1⟩ - 1|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f.1 ω)).mul
        (ht1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    have hcomb_lim : Tendsto R atTop (𝓝
        ((ε / 2) * 1 + (2 * max B 0 / δ ^ 2) * (EuclideanSpace.sumSqNorm X ω +
          2 * (∑ k : Fin N, EuclideanSpace.coordProj X k ω * (-EuclideanSpace.coordProj X k ω)) +
          ‖ω.1‖ ^ 2 * 1) + 0)) :=
      ((tendsto_const_nhds.mul ht1).add
        ((tendsto_const_nhds (x := 2 * max B 0 / δ ^ 2)).mul
          ((htsq.add (tendsto_const_nhds.mul hsum)).add (tendsto_const_nhds.mul ht1)))).add htail
    rw [hquad_zero, mul_zero, add_zero, mul_one, add_zero] at hcomb_lim
    exact hcomb_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hR_lim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hRn : |R n - ε / 2| < ε / 2 := by simpa only [Real.dist_eq] using hN₀ n hn
  have hbound : |φ n f - f.1 ω| ≤ R n :=
    scalar_abs_sub_le_posCone_comb h1 hpr hsq hpos (hsub n) (hmono n) hf0 hB (half_pos hε).le
      hδpos hδ'
  linarith [(abs_lt.mp hRn).2]

/-- Translatability lift removing `0 ≤ f` for bounded functions continuous at `ω`. -/
theorem tendsto_scalar_of_isTranslatable_shift (h1 : (1 : X → ℝ) ∈ E)
    {φ : ℕ → E → ℝ} (htr : ∀ n, IsTranslatable (⟨1, h1⟩ : E) (φ n)) {ω : X}
    (ht1 : Tendsto (fun n ↦ φ n ⟨1, h1⟩) atTop (𝓝 1))
    (hnonneg : ∀ g : E, 0 ≤ g → (∃ B : ℝ, ∀ x : X, |g.1 x| ≤ B) → ContinuousAt g.1 ω →
      Tendsto (fun n ↦ φ n g) atTop (𝓝 (g.1 ω)))
    {f : E} (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ φ n f) atTop (𝓝 (f.1 ω)) := by
  obtain ⟨B, hB⟩ := hbdd
  let u1 : E := ⟨1, h1⟩
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  let g : E := f + M • u1
  have hg0 : 0 ≤ g := fun x ↦ by
    change 0 ≤ f.1 x + M * 1
    linarith [(abs_le.mp ((hB x).trans (le_max_left B 0))).1]
  have hgbdd : ∃ B' : ℝ, ∀ x : X, |g.1 x| ≤ B' :=
    ⟨M + M, fun x ↦ by
      change |f.1 x + M * 1| ≤ M + M; rw [mul_one]
      exact (abs_add_le _ _).trans (add_le_add ((hB x).trans (le_max_left B 0))
        (by rw [abs_of_nonneg hM0]))⟩
  have hlim_g := hnonneg g hg0 hgbdd (hcont.add continuousAt_const)
  have hsub_eq : (fun n ↦ φ n f) = fun n ↦ φ n g - M * φ n u1 := by
    ext n
    have hshift : φ n g = φ n f + M * φ n u1 := by
      simpa only [smul_eq_mul] using htr n f M hM0
    linarith
  rw [hsub_eq]
  have hlim := hlim_g.sub ((tendsto_const_nhds (x := M)).mul ht1)
  have hval : g.1 ω - M * 1 = f.1 ω := by change f.1 ω + M * 1 - M * 1 = f.1 ω; ring
  rwa [hval] at hlim

private lemma isSublinear_eval {T : E → E} (hT : IsSublinearOperator T) (ω : X) :
    IsSublinearOperator (fun f : E ↦ (T f).1 ω) :=
  ⟨fun f g ↦ hT.map_add_le f g ω, fun _ hα f ↦ congr_fun (congr_arg Subtype.val
    (hT.map_smul_of_nonneg hα f)) ω⟩

private lemma monotone_eval {T : E → E} (hT : Monotone T) (ω : X) :
    Monotone (fun f : E ↦ (T f).1 ω) := fun _ _ hfg ↦ hT hfg ω

private lemma isTranslatable_eval (u : E) {T : E → E} (hT : IsTranslatable u T) (ω : X) :
    IsTranslatable u (fun f : E ↦ (T f).1 ω) :=
  fun f α hα ↦ congr_fun (congr_arg Subtype.val (hT f α hα)) ω

/-- **Pointwise Korovkin theorem for sublinear monotone operators** (nonnegative case). -/
theorem tendsto_apply_of_isSublinear_of_monotone_of_continuousAt
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ (T n h).1 ω) atTop (𝓝 (h.1 ω)))
    {f : E} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ (T n f).1 ω) atTop (𝓝 (f.1 ω)) :=
  tendsto_scalar_of_isSublinear_of_monotone h1 hpr hsq
    (fun n ↦ isSublinear_eval (hsub n) ω) (fun n ↦ monotone_eval (hmono n) ω)
    htest hf0 hbdd hcont

/-- **Pointwise Korovkin theorem for weakly nonlinear monotone operators**. -/
theorem tendsto_apply_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ (T n h).1 ω) atTop (𝓝 (h.1 ω)))
    {f : E} (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ (T n f).1 ω) atTop (𝓝 (f.1 ω)) :=
  tendsto_scalar_of_isTranslatable_shift h1 (fun n ↦ isTranslatable_eval ⟨1, h1⟩ (hwnl n).2 ω)
    (by simpa using htest ⟨1, h1⟩ (Or.inl rfl))
    (fun _ hg0 hgbdd hgcont ↦ tendsto_apply_of_isSublinear_of_monotone_of_continuousAt
      h1 hpr hsq (fun n ↦ (hwnl n).1) hmono htest hg0 hgbdd hgcont)
    hbdd hcont

/-- **Positive-cone pointwise Korovkin theorem for sublinear monotone operators** (nonnegative
case). -/
theorem tendsto_apply_posCone_of_isSublinear_of_monotone_of_continuousAt
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E) (hpos : ∀ (x : X) (k : Fin N), 0 ≤ x.1.ofLp k)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ (T n h).1 ω) atTop (𝓝 (h.1 ω)))
    {f : E} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ (T n f).1 ω) atTop (𝓝 (f.1 ω)) :=
  tendsto_scalar_posCone_of_isSublinear_of_monotone_aux h1 hpr hsq hpos
    (fun n ↦ isSublinear_eval (hsub n) ω) (fun n ↦ monotone_eval (hmono n) ω)
    htest hf0 hbdd hcont

/-- **Positive-cone pointwise Korovkin theorem for weakly nonlinear monotone operators**. -/
theorem tendsto_apply_posCone_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E) (hpos : ∀ (x : X) (k : Fin N), 0 ≤ x.1.ofLp k)
    {T : ℕ → E → E}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ (T n h).1 ω) atTop (𝓝 (h.1 ω)))
    {f : E} (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ (T n f).1 ω) atTop (𝓝 (f.1 ω)) :=
  tendsto_scalar_of_isTranslatable_shift h1 (fun n ↦ isTranslatable_eval ⟨1, h1⟩ (hwnl n).2 ω)
    (by simpa using htest ⟨1, h1⟩ (Or.inl rfl))
    (fun _ hg0 hgbdd hgcont ↦ tendsto_apply_posCone_of_isSublinear_of_monotone_of_continuousAt
      h1 hpr hsq hpos (fun n ↦ (hwnl n).1) hmono htest hg0 hgbdd hgcont)
    hbdd hcont

end PointwiseKorovkin

section AlmostEverywhereKorovkin

variable {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace X] {μ : Measure X}
  {E : VectorSublattice (X → ℝ)}

private lemma ae_forall_korovkinTestSet (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E}
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x))) :
    ∀ᵐ x ∂μ, ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)) := by
  have h_one := htest ⟨1, h1⟩ (Or.inl rfl)
  have h_pr := ae_all_iff.mpr fun k : Fin N ↦
    htest ⟨EuclideanSpace.coordProj X k, hpr k⟩ (Or.inr (Or.inl ⟨k, rfl⟩))
  have h_npr := ae_all_iff.mpr fun k : Fin N ↦
    htest ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
  have h_sq := htest ⟨EuclideanSpace.sumSqNorm X, hsq⟩ (Or.inr (Or.inr (Or.inr rfl)))
  filter_upwards [h_one, h_pr, h_npr, h_sq] with x hx1 hxpr hxnpr hxsq h hh
  rcases hh with hh | ⟨k, hh⟩ | ⟨k, hh⟩ | hh
  · obtain rfl : h = ⟨1, h1⟩ := Subtype.ext hh; exact hx1
  · obtain rfl : h = ⟨EuclideanSpace.coordProj X k, hpr k⟩ := Subtype.ext hh; exact hxpr k
  · obtain rfl : h = ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ := Subtype.ext hh
    exact hxnpr k
  · obtain rfl : h = ⟨EuclideanSpace.sumSqNorm X, hsq⟩ := Subtype.ext hh; exact hxsq

private lemma ae_forall_posConeKorovkinTestSet (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E}
    (htest : ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x))) :
    ∀ᵐ x ∂μ, ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)) := by
  have h_one := htest ⟨1, h1⟩ (Or.inl rfl)
  have h_npr := ae_all_iff.mpr fun k : Fin N ↦
    htest ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ (Or.inr (Or.inl ⟨k, rfl⟩))
  have h_sq := htest ⟨EuclideanSpace.sumSqNorm X, hsq⟩ (Or.inr (Or.inr rfl))
  filter_upwards [h_one, h_npr, h_sq] with x hx1 hxnpr hxsq h hh
  rcases hh with hh | ⟨k, hh⟩ | hh
  · obtain rfl : h = ⟨1, h1⟩ := Subtype.ext hh; exact hx1
  · obtain rfl : h = ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ := Subtype.ext hh
    exact hxnpr k
  · obtain rfl : h = ⟨EuclideanSpace.sumSqNorm X, hsq⟩ := Subtype.ext hh; exact hxsq

/-- **Almost everywhere Korovkin theorem for sublinear monotone operators** (nonnegative case). -/
theorem tendsto_ae_of_isSublinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf0 : 0 ≤ f) (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := by
  filter_upwards [ae_forall_korovkinTestSet h1 hpr hsq htest, hf.2] with ω hωtest hωcont
  exact tendsto_apply_of_isSublinear_of_monotone_of_continuousAt h1 hpr hsq
    hsub hmono hωtest hf0 hf.1 hωcont

/-- **Almost everywhere Korovkin theorem for weakly nonlinear monotone operators**. -/
theorem tendsto_ae_of_isWeaklyNonlinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := by
  filter_upwards [ae_forall_korovkinTestSet h1 hpr hsq htest, hf.2] with ω hωtest hωcont
  exact tendsto_apply_of_isWeaklyNonlinear_of_monotone_of_continuousAt h1 hpr hsq
    hwnl hmono hωtest hf.1 hωcont

/-- **Positive-cone almost everywhere Korovkin theorem for sublinear monotone operators**
(nonnegative case). -/
theorem tendsto_ae_posCone_of_isSublinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E) (hpos : ∀ (x : X) (k : Fin N), 0 ≤ x.1.ofLp k)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf0 : 0 ≤ f) (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := by
  filter_upwards [ae_forall_posConeKorovkinTestSet h1 hpr hsq htest, hf.2] with ω hωtest hωcont
  exact tendsto_apply_posCone_of_isSublinear_of_monotone_of_continuousAt h1 hpr hsq hpos
    hsub hmono hωtest hf0 hf.1 hωcont

/-- **Positive-cone almost everywhere Korovkin theorem for weakly nonlinear monotone operators**. -/
theorem tendsto_ae_posCone_of_isWeaklyNonlinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E) (hpos : ∀ (x : X) (k : Fin N), 0 ≤ x.1.ofLp k)
    {T : ℕ → E → E}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemPosConeKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := by
  filter_upwards [ae_forall_posConeKorovkinTestSet h1 hpr hsq htest, hf.2] with ω hωtest hωcont
  exact tendsto_apply_posCone_of_isWeaklyNonlinear_of_monotone_of_continuousAt h1 hpr hsq hpos
    hwnl hmono hωtest hf.1 hωcont

end AlmostEverywhereKorovkin

/-! ### 2. Section 3 — Riemann Integrable Functions (Corollary 1) -/

section BoxIntegral

open _root_.BoxIntegral Papers.arxiv_2206_14102.BoxIntegral

variable {N : ℕ} (I : Box (Fin N))

/-- Every continuous function on `euclidBoxSet I` belongs to `euclidRiemannSublattice I`. -/
theorem continuous_mem_euclidRiemannSublattice {f : euclidBoxSet I → ℝ} (hf : Continuous f) :
    f ∈ euclidRiemannSublattice I := by
  rw [mem_euclidRiemannSublattice_iff_isBoundedAEContinuous]
  have : CompactSpace (euclidBoxSet I) := isCompact_iff_compactSpace.mp (isCompact_euclidBoxSet I)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ (f := f) hf.continuousOn
  exact ⟨⟨C, fun x ↦ by simpa only [Real.norm_eq_abs] using hC x (mem_univ x)⟩,
    Eventually.of_forall fun _ ↦ hf.continuousAt⟩

/-- The constant-`1` function belongs to `euclidRiemannSublattice I`. -/
theorem one_mem_euclidRiemannSublattice :
    (1 : euclidBoxSet I → ℝ) ∈ euclidRiemannSublattice I :=
  continuous_mem_euclidRiemannSublattice I continuous_const

/-- Each coordinate projection `pr_k` belongs to `euclidRiemannSublattice I`. -/
theorem coordProj_mem_euclidRiemannSublattice (k : Fin N) :
    EuclideanSpace.coordProj (euclidBoxSet I) k ∈ euclidRiemannSublattice I :=
  continuous_mem_euclidRiemannSublattice I (EuclideanSpace.continuous_coordProj _ k)

/-- The sum of squared coordinates `∑ pr_k^2` belongs to `euclidRiemannSublattice I`. -/
theorem sumSqNorm_mem_euclidRiemannSublattice :
    EuclideanSpace.sumSqNorm (euclidBoxSet I) ∈ euclidRiemannSublattice I :=
  continuous_mem_euclidRiemannSublattice I (EuclideanSpace.continuous_sumSqNorm _)

end BoxIntegral

section RiemannCorollary

variable {N : ℕ} (I : BoxIntegral.Box (Fin N))

/-- **Korovkin theorem on `ℛ(K)` for sublinear monotone operators** (nonnegative case). -/
theorem tendsto_ae_euclidRiemannSublattice_of_isSublinear_of_monotone
    {T : ℕ → BoxIntegral.euclidRiemannSublattice I → BoxIntegral.euclidRiemannSublattice I}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : BoxIntegral.euclidRiemannSublattice I,
      EuclideanSpace.MemKorovkinTestSet (BoxIntegral.euclidBoxSet I) h.1 →
        ∀ᵐ x ∂(volume.comap
          (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
          Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : BoxIntegral.euclidRiemannSublattice I} (hf0 : 0 ≤ f) :
    ∀ᵐ x ∂(volume.comap
      (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
      Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) :=
  tendsto_ae_of_isSublinear_of_monotone (one_mem_euclidRiemannSublattice I)
    (coordProj_mem_euclidRiemannSublattice I)
    (sumSqNorm_mem_euclidRiemannSublattice I) hsub hmono htest hf0
    (BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp f.2)

/-- **Korovkin theorem on `ℛ(K)` for weakly nonlinear monotone operators**. -/
theorem tendsto_ae_euclidRiemannSublattice_of_isWeaklyNonlinear_of_monotone
    {T : ℕ → BoxIntegral.euclidRiemannSublattice I → BoxIntegral.euclidRiemannSublattice I}
    (hwnl : ∀ n, IsWeaklyNonlinear
      (⟨1, one_mem_euclidRiemannSublattice I⟩ :
        BoxIntegral.euclidRiemannSublattice I) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : BoxIntegral.euclidRiemannSublattice I,
      EuclideanSpace.MemKorovkinTestSet (BoxIntegral.euclidBoxSet I) h.1 →
        ∀ᵐ x ∂(volume.comap
          (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
          Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    (f : BoxIntegral.euclidRiemannSublattice I) :
    ∀ᵐ x ∂(volume.comap
      (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
      Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) :=
  tendsto_ae_of_isWeaklyNonlinear_of_monotone (one_mem_euclidRiemannSublattice I)
    (coordProj_mem_euclidRiemannSublattice I)
    (sumSqNorm_mem_euclidRiemannSublattice I) hwnl hmono htest
    (BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp f.2)

/-- **Positive-cone Korovkin theorem on `ℛ(K)` for sublinear monotone operators** (nonnegative
case). -/
theorem tendsto_ae_euclidRiemannSublattice_posCone_of_isSublinear_of_monotone
    (hpos : ∀ (x : BoxIntegral.euclidBoxSet I) (k : Fin N), 0 ≤ x.1.ofLp k)
    {T : ℕ → BoxIntegral.euclidRiemannSublattice I → BoxIntegral.euclidRiemannSublattice I}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : BoxIntegral.euclidRiemannSublattice I,
      EuclideanSpace.MemPosConeKorovkinTestSet (BoxIntegral.euclidBoxSet I) h.1 →
        ∀ᵐ x ∂(volume.comap
          (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
          Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : BoxIntegral.euclidRiemannSublattice I} (hf0 : 0 ≤ f) :
    ∀ᵐ x ∂(volume.comap
      (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
      Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) :=
  tendsto_ae_posCone_of_isSublinear_of_monotone (one_mem_euclidRiemannSublattice I)
    (coordProj_mem_euclidRiemannSublattice I)
    (sumSqNorm_mem_euclidRiemannSublattice I) hpos hsub hmono htest hf0
    (BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp f.2)

/-- **Positive-cone Korovkin theorem on `ℛ(K)` for weakly nonlinear monotone operators**. -/
theorem tendsto_ae_euclidRiemannSublattice_posCone_of_isWeaklyNonlinear_of_monotone
    (hpos : ∀ (x : BoxIntegral.euclidBoxSet I) (k : Fin N), 0 ≤ x.1.ofLp k)
    {T : ℕ → BoxIntegral.euclidRiemannSublattice I → BoxIntegral.euclidRiemannSublattice I}
    (hwnl : ∀ n, IsWeaklyNonlinear
      (⟨1, one_mem_euclidRiemannSublattice I⟩ :
        BoxIntegral.euclidRiemannSublattice I) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : BoxIntegral.euclidRiemannSublattice I,
      EuclideanSpace.MemPosConeKorovkinTestSet (BoxIntegral.euclidBoxSet I) h.1 →
        ∀ᵐ x ∂(volume.comap
          (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
          Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    (f : BoxIntegral.euclidRiemannSublattice I) :
    ∀ᵐ x ∂(volume.comap
      (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))),
      Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) :=
  tendsto_ae_posCone_of_isWeaklyNonlinear_of_monotone
    (one_mem_euclidRiemannSublattice I)
    (coordProj_mem_euclidRiemannSublattice I)
    (sumSqNorm_mem_euclidRiemannSublattice I) hpos hwnl hmono htest
    (BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp f.2)

end RiemannCorollary

end arxiv_2206_14102

end Papers
