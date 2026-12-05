module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09090.ManifoldGeometry

import Mathlib.Tactic

/-!
# Orthogonal Tangent Projections and Metric Retractions on the Product Manifold

Formalizes Definitions 1–2 and Lemmas 3–4 (Eqs. (15)–(17), (26)–(27)) of Wu–Kim–Shim
(`arXiv:2203.09090v1`), together with projection norm contractions and global retraction
non-expansiveness bounds needed for Lipschitz smoothness and Zoutendijk convergence:

1. **Orthogonal tangent projections (Def. 1 Eq. (15), Lemma 3 Eq. (26))**:
   - `circleProj`, `obliqueProj`, and `prodProj`, proved to land in `circleTangentSet`,
     `obliqueTangentSet`, and `prodTangentSet` and satisfy orthogonal characterization and
     uniqueness (`circleProj_unique`, `obliqueProj_unique`, `prodProj_mem_and_orthogonal`).
   - Linearity (`circleProj_add`, `circleProj_smul`, `obliqueProj_add`, `obliqueProj_smul`,
     `prodProj_add`, `prodProj_smul`) and Hilbert projection contractions
     (`circleProj_normSq_le`, `obliqueProj_normSq_le`, `prodProj_normSq_le`, `prodProj_norm_le`).
2. **Metric retractions (Def. 2 Eqs. (16)–(17), Lemma 4 Eq. (27))**:
   - `circleRetract` (Eq. (27a)) and repaired columnwise `obliqueRetract` (together with
     source-literal `paperObliqueRetractExpr`), and product retraction `prodRetract`.
   - Distance minimization optimality (`circleRetract_minimizes_dist`,
     `obliqueRetract_minimizes_dist`, `prodRetract_minimizes_dist`) and global contraction
     (`circleRetract_sub_normSq_le`, `obliqueRetract_sub_normSq_le`, `prodNorm_prodRetract_sub_le`).

## Main declarations

- `circleProj`, `obliqueProj`, `prodProj`, `circleProj_mem`, `circleProj_orthogonal`,
  `circleProj_unique`, `obliqueProj_mem`, `obliqueProj_orthogonal`, `obliqueProj_unique`,
  `prodProj_mem_and_orthogonal`, `prodProj_normSq_le`, `prodProj_norm_le`.
- `circleRetract`, `circleRetract_mem`, `circleRetract_zero`, `circleRetract_minimizes_dist`,
  `paperObliqueRetractExpr`, `obliqueRetract`, `obliqueRetract_mem`, `obliqueRetract_zero`,
  `obliqueRetract_minimizes_dist`, `prodRetract`, `prodRetract_mem`, `prodRetract_zero`,
  `prodRetract_minimizes_dist`, `prodNorm_prodRetract_sub_le`.

## Source correspondence

- `bare_jrnl.tex`: Section III-A (Def. 1 Eq. (15), Def. 2 Eq. (16)–(17)),
  Section III-B (Lemma 3 Eq. (26), Lemma 4 Eq. (27)).

## Formalization Notes

- Lemma 4 / Eq. (27) (`bare_jrnl.tex:520`): the scalar-normalized formula
  `paperObliqueRetractExpr` does not land in `ComplexObliqueManifold` when `K ≥ 2` or `V ≠ 0`;
  the metric projection solving Definition 2 Eq. (16) is columnwise normalization
  `obliqueRetract`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_09090

open Complex Finset Matrix Metric
open scoped ComplexConjugate Matrix.Norms.Frobenius

noncomputable section

/-! ### 1. Orthogonal Projections onto Tangent Spaces (Def. 1 Eq. (15), Lemma 3 Eq. (26)) -/

section Projections

/-- Orthogonal projection `P_{T_θ M_θ}(u) = u - Re(θ^* ⊙ u) ⊙ θ` onto `circleTangentSet θ`
(Lemma 3 Eq. (26a)). -/
def circleProj {N : ℕ} (θ u : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ u n - (((starRingEnd ℂ (θ n) * u n).re : ℝ) : ℂ) * θ n

/-- Definition of `circleProj`. -/
theorem circleProj_def {N : ℕ} (θ u : Fin N → ℂ) :
    circleProj θ u =
      fun n ↦ u n - (((starRingEnd ℂ (θ n) * u n).re : ℝ) : ℂ) * θ n := by
  ext n
  rw [circleProj]

@[simp]
theorem circleProj_apply {N : ℕ} (θ u : Fin N → ℂ) (n : Fin N) :
    circleProj θ u n = u n - (((starRingEnd ℂ (θ n) * u n).re : ℝ) : ℂ) * θ n := by
  rw [circleProj]

/-- Orthogonal projection `P_{T_W M_W}(U) = U - W * ddiag(Re(Wᴴ U))` onto `obliqueTangentSet W`
(Lemma 3 Eq. (26b)). -/
def obliqueProj {M K : ℕ} (W U : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  U - W * (ddiag ((Wᴴ * U).map Complex.re)).map Complex.ofReal

/-- Definition of `obliqueProj`. -/
theorem obliqueProj_def {M K : ℕ} (W U : Matrix (Fin M) (Fin K) ℂ) :
    obliqueProj W U = U - W * (ddiag ((Wᴴ * U).map Complex.re)).map Complex.ofReal := by
  rw [obliqueProj]

/-- Entrywise expansion of `obliqueProj`: subtracts the column-projection of `U` onto `W`. -/
@[simp]
theorem obliqueProj_apply {M K : ℕ} (W U : Matrix (Fin M) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    obliqueProj W U m k =
      U m k - W m k * ((∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re : ℝ) : ℂ) := by
  simp only [obliqueProj_def, Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply, ddiag_def]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
  · intro j _ hj
    simp [hj]
  · simp

/-- Product orthogonal projection `P_{T_Σ M}(u, U) = (P_{T_θ M_θ}(u), P_{T_W M_W}(U))`
(Def. 1 Eq. (15) & Lemma 3 Eq. (26)). -/
def prodProj {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
  (circleProj θ u.1, obliqueProj W u.2)

/-- Definition of `prodProj`. -/
theorem prodProj_def {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodProj θ W u = (circleProj θ u.1, obliqueProj W u.2) := by
  rw [prodProj]

@[simp]
theorem prodProj_fst {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (prodProj θ W u).1 = circleProj θ u.1 := by
  rw [prodProj]

@[simp]
theorem prodProj_snd {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (prodProj θ W u).2 = obliqueProj W u.2 := by
  rw [prodProj]

/-- For `θ ∈ M_θ`, `circleProj θ u ∈ circleTangentSet θ` (Lemma 3). -/
theorem circleProj_mem {N : ℕ} {θ : Fin N → ℂ} (hθ : θ ∈ ComplexCircleManifold N)
    (u : Fin N → ℂ) :
    circleProj θ u ∈ circleTangentSet θ := by
  rw [circleTangentSet_iff]
  intro n
  have h1 : starRingEnd ℂ (θ n) * θ n = 1 := by
    rw [Complex.conj_mul', hθ n, Complex.ofReal_one, one_pow]
  simp only [circleProj_apply, mul_sub, Complex.sub_re]
  have hmul : starRingEnd ℂ (θ n) * ((((starRingEnd ℂ (θ n) * u n).re : ℝ) : ℂ) * θ n) =
      (((starRingEnd ℂ (θ n) * u n).re : ℝ) : ℂ) * (starRingEnd ℂ (θ n) * θ n) := by ring
  rw [hmul, h1, mul_one, Complex.ofReal_re, sub_self]

/-- Orthogonality property of Definition 1 (Eq. (15)) on `M_θ`:
`g_θ(u - P_{T_θ M_θ}(u), v) = 0` for all `v ∈ circleTangentSet θ`. -/
theorem circleProj_orthogonal {N : ℕ} (θ u : Fin N → ℂ) {v : Fin N → ℂ}
    (hv : v ∈ circleTangentSet θ) :
    phaseInner (u - circleProj θ u) v = 0 := by
  rw [circleTangentSet_iff] at hv
  rw [phaseInner_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  simp only [Pi.sub_apply, circleProj_apply, sub_sub_cancel, map_mul, Complex.conj_ofReal,
    mul_assoc, Complex.re_ofReal_mul]
  rw [hv n, mul_zero]

/-- Uniqueness of the orthogonal projection onto `circleTangentSet θ` (Definition 1). -/
theorem circleProj_unique {N : ℕ} {θ : Fin N → ℂ} (hθ : θ ∈ ComplexCircleManifold N)
    (u p : Fin N → ℂ) (hp : p ∈ circleTangentSet θ)
    (horth : ∀ v ∈ circleTangentSet θ, phaseInner (u - p) v = 0) :
    p = circleProj θ u := by
  have hdiff : p - circleProj θ u ∈ circleTangentSet θ := by
    rw [circleTangentSet_iff] at hp ⊢
    have hcp := (circleTangentSet_iff θ (circleProj θ u)).mp (circleProj_mem hθ u)
    intro n
    simp only [Pi.sub_apply, mul_sub, Complex.sub_re, hp n, hcp n, sub_zero]
  have h1 := horth (p - circleProj θ u) hdiff
  have h2 := circleProj_orthogonal θ u hdiff
  have hnorm : phaseInner (p - circleProj θ u) (p - circleProj θ u) = 0 := by
    simp only [phaseInner_def] at h1 h2 ⊢
    have hsum : ∑ n : Fin N, (starRingEnd ℂ ((p - circleProj θ u) n) *
        (p - circleProj θ u) n).re =
        ∑ n : Fin N, (starRingEnd ℂ ((u - circleProj θ u) n) *
          (p - circleProj θ u) n).re -
        ∑ n : Fin N, (starRingEnd ℂ ((u - p) n) * (p - circleProj θ u) n).re := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Pi.sub_apply, map_sub, sub_mul, Complex.sub_re]
      ring
    linarith [h1, h2]
  rw [phaseInner_self] at hnorm
  ext n
  have hns : Complex.normSq (p n - circleProj θ u n) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg _) |>.mp hnorm n
      (Finset.mem_univ n)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hns)

/-- For `W ∈ M_W`, `obliqueProj W U ∈ obliqueTangentSet W` (Lemma 3). -/
theorem obliqueProj_mem {M K : ℕ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (U : Matrix (Fin M) (Fin K) ℂ) :
    obliqueProj W U ∈ obliqueTangentSet W := by
  rw [mem_obliqueTangentSet_iff]
  intro k
  have hk_sum := (mem_complexObliqueManifold_iff W).mp hW k
  simp_rw [obliqueProj_apply, mul_sub, Complex.sub_re, Finset.sum_sub_distrib]
  have hfactor : ∑ m : Fin M, (starRingEnd ℂ (W m k) *
      (W m k * ((∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re : ℝ) : ℂ))).re =
      (∑ m : Fin M, Complex.normSq (W m k)) *
        (∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : starRingEnd ℂ (W m k) * (W m k *
        ((∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re : ℝ) : ℂ)) =
        (Complex.normSq (W m k) : ℂ) *
          ((∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [hm, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hfactor, hk_sum, one_mul, sub_self]

/-- Orthogonality property of Definition 1 (Eq. (15)) on `M_W`:
`g_W(U - P_{T_W M_W}(U), V) = 0` for all `V ∈ obliqueTangentSet W`. -/
theorem obliqueProj_orthogonal {M K : ℕ} (W U : Matrix (Fin M) (Fin K) ℂ)
    {V : Matrix (Fin M) (Fin K) ℂ} (hV : V ∈ obliqueTangentSet W) :
    beamInner (U - obliqueProj W U) V = 0 := by
  rw [mem_obliqueTangentSet_iff] at hV
  rw [beamInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hrow : ∑ m : Fin M, (starRingEnd ℂ ((U - obliqueProj W U) m k) * V m k).re =
      (∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re) *
        ∑ m : Fin M, (starRingEnd ℂ (W m k) * V m k).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.sub_apply, obliqueProj_apply, sub_sub_cancel, map_mul, Complex.conj_ofReal]
    rw [show starRingEnd ℂ (W m k) *
        ((∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re : ℝ) : ℂ) * V m k =
        ((∑ m' : Fin M, (starRingEnd ℂ (W m' k) * U m' k).re : ℝ) : ℂ) *
          (starRingEnd ℂ (W m k) * V m k) by ring,
      Complex.re_ofReal_mul, mul_comm]
  rw [hrow, hV k, mul_zero]

/-- Uniqueness of the orthogonal projection onto `obliqueTangentSet W` (Definition 1). -/
theorem obliqueProj_unique {M K : ℕ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (U P : Matrix (Fin M) (Fin K) ℂ)
    (hP : P ∈ obliqueTangentSet W)
    (horth : ∀ V ∈ obliqueTangentSet W, beamInner (U - P) V = 0) :
    P = obliqueProj W U := by
  have hdiff : P - obliqueProj W U ∈ obliqueTangentSet W := by
    rw [mem_obliqueTangentSet_iff] at hP ⊢
    have hproj := (mem_obliqueTangentSet_iff W (obliqueProj W U)).mp (obliqueProj_mem hW U)
    intro k
    simp only [Matrix.sub_apply, mul_sub, Complex.sub_re, Finset.sum_sub_distrib, hP k, hproj k,
      sub_zero]
  have h1 := horth (P - obliqueProj W U) hdiff
  have h2 := obliqueProj_orthogonal W U hdiff
  have hnorm : beamInner (P - obliqueProj W U) (P - obliqueProj W U) = 0 := by
    simp only [beamInner_eq_sum] at h1 h2 ⊢
    have hsum : ∑ m : Fin M, ∑ k : Fin K, (starRingEnd ℂ ((P - obliqueProj W U) m k) *
        (P - obliqueProj W U) m k).re =
        ∑ m : Fin M, ∑ k : Fin K, (starRingEnd ℂ ((U - obliqueProj W U) m k) *
          (P - obliqueProj W U) m k).re -
        ∑ m : Fin M, ∑ k : Fin K, (starRingEnd ℂ ((U - P) m k) *
          (P - obliqueProj W U) m k).re := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.sub_apply, map_sub, sub_mul, Complex.sub_re]
      ring
    linarith [h1, h2]
  rw [beamInner_self, Matrix.frobenius_norm_sq_eq_sum_normSq] at hnorm
  ext m k
  have hsum_k : ∑ k' : Fin K, Complex.normSq ((P - obliqueProj W U) m k') = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _) |>.mp hnorm m (Finset.mem_univ m)
  have hns : Complex.normSq ((P - obliqueProj W U) m k) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _) |>.mp hsum_k k
      (Finset.mem_univ k)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hns)

/-- Product projection orthogonality and membership (Def. 1 Eq. (15), Lemma 3 Eq. (26)). -/
theorem prodProj_mem_and_orthogonal {N M K : ℕ}
    {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodProj θ W u ∈ prodTangentSet θ W ∧
      ∀ v ∈ prodTangentSet θ W, prodInner (u - prodProj θ W u) v = 0 := by
  refine ⟨⟨circleProj_mem hθ u.1, obliqueProj_mem hW u.2⟩, fun v hv ↦ ?_⟩
  rw [prodInner_def]
  have hc : phaseInner (u - prodProj θ W u).1 v.1 = 0 :=
    circleProj_orthogonal θ u.1 hv.1
  have ho : beamInner (u - prodProj θ W u).2 v.2 = 0 :=
    obliqueProj_orthogonal W u.2 hv.2
  rw [hc, ho, add_zero]

/-- Additivity of `circleProj`. -/
theorem circleProj_add {N : ℕ} (θ u₁ u₂ : Fin N → ℂ) :
    circleProj θ (u₁ + u₂) = circleProj θ u₁ + circleProj θ u₂ := by
  ext n
  simp only [circleProj_apply, Pi.add_apply, mul_add, Complex.add_re, Complex.ofReal_add]
  ring

/-- Real linearity of `circleProj`. -/
theorem circleProj_smul {N : ℕ} (θ : Fin N → ℂ) (c : ℝ) (u : Fin N → ℂ) :
    circleProj θ (c • u) = c • circleProj θ u := by
  ext n
  simp only [circleProj_apply, Pi.smul_apply, Complex.real_smul,
    show ∀ a b : ℂ, a * ((c : ℂ) * b) = (c : ℂ) * (a * b) from fun a b ↦ by ring,
    Complex.re_ofReal_mul, Complex.ofReal_mul]
  ring

/-- Additivity of `obliqueProj`. -/
theorem obliqueProj_add {M K : ℕ} (W U₁ U₂ : Matrix (Fin M) (Fin K) ℂ) :
    obliqueProj W (U₁ + U₂) = obliqueProj W U₁ + obliqueProj W U₂ := by
  ext m k
  simp only [obliqueProj_apply, Matrix.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib, Complex.ofReal_add]
  ring

/-- Real linearity of `obliqueProj`. -/
theorem obliqueProj_smul {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) (c : ℝ)
    (U : Matrix (Fin M) (Fin K) ℂ) :
    obliqueProj W (c • U) = c • obliqueProj W U := by
  ext m k
  simp only [obliqueProj_apply, Matrix.smul_apply, Complex.real_smul,
    show ∀ a b : ℂ, a * ((c : ℂ) * b) = (c : ℂ) * (a * b) from fun a b ↦ by ring,
    Complex.re_ofReal_mul, ← Finset.mul_sum, Complex.ofReal_mul]
  ring

/-- Additivity of `prodProj`. -/
theorem prodProj_add {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (u₁ u₂ : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodProj θ W (u₁ + u₂) = prodProj θ W u₁ + prodProj θ W u₂ := by
  ext1
  · exact circleProj_add θ u₁.1 u₂.1
  · exact obliqueProj_add W u₁.2 u₂.2

/-- Real linearity of `prodProj`. -/
theorem prodProj_smul {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (c : ℝ) (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodProj θ W (c • u) = c • prodProj θ W u := by
  ext1
  · exact circleProj_smul θ c u.1
  · exact obliqueProj_smul W c u.2

/-- Projection contraction on `M_θ`: `g_θ(P u, P u) ≤ g_θ(u, u)` (for `θ ∈ M_θ`). -/
theorem circleProj_normSq_le {N : ℕ} {θ : Fin N → ℂ} (hθ : θ ∈ ComplexCircleManifold N)
    (u : Fin N → ℂ) :
    phaseInner (circleProj θ u) (circleProj θ u) ≤ phaseInner u u := by
  rw [phaseInner_self, phaseInner_self]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  set c : ℝ := (starRingEnd ℂ (θ n) * u n).re
  have h1 : Complex.normSq (θ n) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hθ n, one_pow]
  have hns : Complex.normSq (circleProj θ u n) = Complex.normSq (u n) - c ^ 2 := by
    rw [circleProj_apply, sub_eq_add_neg, Complex.normSq_add]
    have hneg : Complex.normSq (-((c : ℂ) * θ n)) = c ^ 2 := by
      rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal, h1, mul_one, sq]
    have hcross : 2 * (u n * starRingEnd ℂ (-((c : ℂ) * θ n))).re = -2 * c ^ 2 := by
      rw [map_neg, map_mul, Complex.conj_ofReal, mul_neg, neg_mul, Complex.neg_re]
      have hre : (u n * ((c : ℂ) * starRingEnd ℂ (θ n))).re = c * c := by
        rw [show u n * ((c : ℂ) * starRingEnd ℂ (θ n)) =
            (c : ℂ) * (u n * starRingEnd ℂ (θ n)) by ring, Complex.re_ofReal_mul]
        have hconj : (u n * starRingEnd ℂ (θ n)).re = c := by
          rw [mul_comm]
        rw [hconj]
      rw [hre]; ring
    linarith [hneg, hcross]
  linarith [sq_nonneg c]

/-- Projection contraction on `M_W`: `g_W(P U, P U) ≤ g_W(U, U)` (for `W ∈ M_W`). -/
theorem obliqueProj_normSq_le {M K : ℕ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (U : Matrix (Fin M) (Fin K) ℂ) :
    beamInner (obliqueProj W U) (obliqueProj W U) ≤ beamInner U U := by
  have horth := obliqueProj_orthogonal W U (obliqueProj_mem hW U)
  have hrem_nonneg : 0 ≤ beamInner (U - obliqueProj W U) (U - obliqueProj W U) := by
    rw [beamInner_self]; exact sq_nonneg _
  have hid : beamInner U U =
      beamInner (U - obliqueProj W U) (U - obliqueProj W U) +
        beamInner (obliqueProj W U) (obliqueProj W U) := by
    simp only [beamInner_eq_sum] at horth ⊢
    have hsum : ∑ m : Fin M, ∑ k : Fin K, (starRingEnd ℂ (U m k) * U m k).re =
        ∑ m : Fin M, ∑ k : Fin K,
          (starRingEnd ℂ ((U - obliqueProj W U) m k) * (U - obliqueProj W U) m k).re +
        ∑ m : Fin M, ∑ k : Fin K,
          (starRingEnd ℂ (obliqueProj W U m k) * obliqueProj W U m k).re +
        2 * ∑ m : Fin M, ∑ k : Fin K,
          (starRingEnd ℂ ((U - obliqueProj W U) m k) * obliqueProj W U m k).re := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.sub_apply, map_sub, sub_mul, mul_sub, Complex.sub_re]
      have hsym : (starRingEnd ℂ (obliqueProj W U m k) * U m k).re =
          (starRingEnd ℂ (U m k) * obliqueProj W U m k).re := by
        rw [← Complex.conj_re (starRingEnd ℂ (obliqueProj W U m k) * U m k), map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      linarith [hsym]
    linarith [hsum, horth]
  linarith [hrem_nonneg]

/-- Product projection contraction in `prodNormSq` (used in Appendix D Eq. (85)). -/
theorem prodProj_normSq_le {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq (prodProj θ W u) ≤ prodNormSq u := by
  rw [prodNormSq_def, prodNormSq_def, prodInner_def, prodInner_def]
  exact add_le_add (circleProj_normSq_le hθ u.1) (obliqueProj_normSq_le hW u.2)

/-- Product projection contraction in `prodNorm`. -/
theorem prodProj_norm_le {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNorm (prodProj θ W u) ≤ prodNorm u := by
  rw [prodNorm_def, prodNorm_def]
  exact Real.sqrt_le_sqrt (prodProj_normSq_le hθ hW u)

end Projections

/-! ### 2. Metric Retractions (Def. 2 Eqs. (16)–(17), Lemma 4 Eq. (27)) -/

section Retractions

/-- Metric retraction on `ComplexCircleManifold N` (Lemma 4 Eq. (27a)):
`R_θ(v)_n = (θ_n + v_n) / ‖θ_n + v_n‖`. Note for `θ ∈ M_θ` and `v ∈ circleTangentSet θ`,
`‖θ_n + v_n‖² = 1 + ‖v_n‖² ≥ 1 > 0` so division is never by zero. -/
def circleRetract {N : ℕ} (θ v : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (θ n + v n) / (‖θ n + v n‖ : ℂ)

/-- Definition of `circleRetract`. -/
theorem circleRetract_def {N : ℕ} (θ v : Fin N → ℂ) :
    circleRetract θ v = fun n ↦ (θ n + v n) / (‖θ n + v n‖ : ℂ) := by
  ext n
  rw [circleRetract]

@[simp]
theorem circleRetract_apply {N : ℕ} (θ v : Fin N → ℂ) (n : Fin N) :
    circleRetract θ v n = (θ n + v n) / (‖θ n + v n‖ : ℂ) := by
  rw [circleRetract]

/-- Pythagoras on the circle tangent space: if `θ ∈ M_θ` and `v ∈ T_θ M_θ`, then
`‖θ_n + v_n‖ ^ 2 = 1 + ‖v_n‖ ^ 2 ≥ 1`. -/
theorem norm_sq_add_tangent_circle {N : ℕ} {θ v : Fin N → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hv : v ∈ circleTangentSet θ) (n : Fin N) :
    ‖θ n + v n‖ ^ 2 = 1 + ‖v n‖ ^ 2 := by
  have hre : inner ℝ (θ n) (v n) = 0 := by
    rw [Complex.inner, mul_comm (v n)]
    simpa using (circleTangentSet_iff θ v).mp hv n
  have hre' : inner ℝ (v n) (θ n) = 0 := by rw [real_inner_comm, hre]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    hre, hre', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hθ n, one_pow]
  ring

/-- `circleRetract θ v` lies in `ComplexCircleManifold N` whenever `θ ∈ M_θ` and `v ∈ T_θ M_θ`
(Lemma 4 Eq. (27a)). -/
theorem circleRetract_mem {N : ℕ} {θ v : Fin N → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hv : v ∈ circleTangentSet θ) :
    circleRetract θ v ∈ ComplexCircleManifold N := by
  intro n
  have hsq : 1 ≤ ‖θ n + v n‖ ^ 2 := by
    rw [norm_sq_add_tangent_circle hθ hv n]; linarith [sq_nonneg ‖v n‖]
  have hne : ‖θ n + v n‖ ≠ 0 := by
    intro h0; rw [h0] at hsq; norm_num at hsq
  rw [circleRetract_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self hne]

/-- At `v = 0`, `circleRetract θ 0 = θ` for `θ ∈ M_θ`. -/
theorem circleRetract_zero {N : ℕ} {θ : Fin N → ℂ} (hθ : θ ∈ ComplexCircleManifold N) :
    circleRetract θ 0 = θ := by
  ext n
  simp [circleRetract_apply, hθ n]

/-- **Definition 2 optimality for `circleRetract` (Eq. (16))**: for every `θ ∈ M_θ`,
`v ∈ T_θ M_θ`, and every `z ∈ ComplexCircleManifold N`,
`∑ n, ‖θ n + v n - circleRetract θ v n‖ ^ 2 ≤ ∑ n, ‖θ n + v n - z n‖ ^ 2`
(i.e. `circleRetract θ v` minimizes the Euclidean/Frobenius distance). -/
theorem circleRetract_minimizes_dist {N : ℕ} {θ v z : Fin N → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hv : v ∈ circleTangentSet θ)
    (hz : z ∈ ComplexCircleManifold N) :
    ∑ n : Fin N, ‖θ n + v n - circleRetract θ v n‖ ^ 2 ≤
      ∑ n : Fin N, ‖θ n + v n - z n‖ ^ 2 := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hsq : 1 ≤ ‖θ n + v n‖ ^ 2 := by
    rw [norm_sq_add_tangent_circle hθ hv n]; linarith [sq_nonneg ‖v n‖]
  have hpos : 0 < ‖θ n + v n‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ by rw [h0] at hsq; norm_num at hsq)
  have hge1 : 1 ≤ ‖θ n + v n‖ := by nlinarith [norm_nonneg (θ n + v n)]
  have heq : ‖θ n + v n - circleRetract θ v n‖ = ‖θ n + v n‖ - 1 := by
    have hx : θ n + v n - circleRetract θ v n =
        (((‖θ n + v n‖ - 1) / ‖θ n + v n‖ : ℝ) : ℂ) * (θ n + v n) := by
      rw [circleRetract_apply]
      have hne : (‖θ n + v n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast
      field_simp [hne]
    have hcoef_nonneg : 0 ≤ (‖θ n + v n‖ - 1) / ‖θ n + v n‖ :=
      div_nonneg (sub_nonneg.mpr hge1) hpos.le
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nonneg,
      div_mul_cancel₀ _ hpos.ne']
  have hrev := abs_norm_sub_norm_le (θ n + v n) (z n)
  have hle : ‖θ n + v n‖ - 1 ≤ ‖θ n + v n - z n‖ :=
    (le_abs_self _).trans (by simpa [hz n] using hrev)
  rw [heq]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hge1) hle 2

/-- Source-literal expression from Lemma 4 Eq. (27b) (`bare_jrnl.tex:520`):
`R_W^{src}(V) = (W + V) / ‖ddiag((W + V)ᴴ (W + V))‖_F`.
See `README.md#formalization-notes` and `ErrataAndWitnesses.lean` for counterexamples showing this
scalar normalization
does not generally land in `ComplexObliqueManifold M K`. -/
def paperObliqueRetractExpr {M K : ℕ} (W V : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  (‖ddiag ((W + V)ᴴ * (W + V))‖ : ℂ)⁻¹ • (W + V)

/-- Definition of `paperObliqueRetractExpr`. -/
theorem paperObliqueRetractExpr_def {M K : ℕ} (W V : Matrix (Fin M) (Fin K) ℂ) :
    paperObliqueRetractExpr W V = (‖ddiag ((W + V)ᴴ * (W + V))‖ : ℂ)⁻¹ • (W + V) := by
  rw [paperObliqueRetractExpr]

/-- Repaired columnwise metric retraction on `ComplexObliqueManifold M K`:
`R_W(V)_{m,k} = (W_{m,k} + V_{m,k}) / ‖(W + V)_k‖_2`, i.e., `(W + V) ddiag((W+V)ᴴ(W+V))^{-1/2}`.
This solves Definition 2 Eq. (16) and stays in `ComplexObliqueManifold M K`. -/
def obliqueRetract {M K : ℕ} (W V : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦
    (W m k + V m k) / (Real.sqrt (∑ m' : Fin M, Complex.normSq (W m' k + V m' k)) : ℂ)

/-- Definition of `obliqueRetract`. -/
theorem obliqueRetract_def {M K : ℕ} (W V : Matrix (Fin M) (Fin K) ℂ) :
    obliqueRetract W V = Matrix.of fun m k ↦
      (W m k + V m k) / (Real.sqrt (∑ m' : Fin M, Complex.normSq (W m' k + V m' k)) : ℂ) := by
  rw [obliqueRetract]

@[simp]
theorem obliqueRetract_apply {M K : ℕ} (W V : Matrix (Fin M) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    obliqueRetract W V m k =
      (W m k + V m k) / (Real.sqrt (∑ m' : Fin M, Complex.normSq (W m' k + V m' k)) : ℂ) := by
  rw [obliqueRetract, Matrix.of_apply]

/-- Columnwise Pythagorean norm identity on `ComplexObliqueManifold M K`:
for `W ∈ M_W` and `V ∈ T_W M_W`, each column `k` satisfies
`∑ m, normSq (W m k + V m k) = 1 + ∑ m, normSq (V m k) ≥ 1`. -/
theorem sum_normSq_col_add_tangent_oblique {M K : ℕ} {W V : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (hV : V ∈ obliqueTangentSet W) (k : Fin K) :
    ∑ m : Fin M, Complex.normSq (W m k + V m k) =
      1 + ∑ m : Fin M, Complex.normSq (V m k) := by
  have hW_k := (mem_complexObliqueManifold_iff W).mp hW k
  have hV_k := (mem_obliqueTangentSet_iff W V).mp hV k
  have hre : ∑ m : Fin M, 2 * (starRingEnd ℂ (W m k) * V m k).re = 0 := by
    rw [← Finset.mul_sum, hV_k, mul_zero]
  have hsq (m : Fin M) : Complex.normSq (W m k + V m k) =
      Complex.normSq (W m k) + 2 * (starRingEnd ℂ (W m k) * V m k).re + Complex.normSq (V m k) := by
    have hns := Complex.normSq_add (W m k) (V m k)
    have hcross : (W m k * starRingEnd ℂ (V m k)).re = (starRingEnd ℂ (W m k) * V m k).re := by
      rw [← Complex.conj_re (W m k * starRingEnd ℂ (V m k)), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    linarith [hns, hcross]
  simp_rw [hsq, Finset.sum_add_distrib]
  linarith [hW_k, hre]

/-- The repaired columnwise retraction `obliqueRetract W V` lands in `ComplexObliqueManifold M K`
whenever `W ∈ M_W` and `V ∈ T_W M_W`. -/
theorem obliqueRetract_mem {M K : ℕ} {W V : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (hV : V ∈ obliqueTangentSet W) :
    obliqueRetract W V ∈ ComplexObliqueManifold M K := by
  rw [mem_complexObliqueManifold_iff]
  intro k
  set s : ℝ := ∑ m' : Fin M, Complex.normSq (W m' k + V m' k)
  have hs_ge : 1 ≤ s := by
    rw [show s = ∑ m' : Fin M, Complex.normSq (W m' k + V m' k) from rfl,
      sum_normSq_col_add_tangent_oblique hW hV k]
    linarith [Finset.sum_nonneg (fun m' (_ : m' ∈ Finset.univ) ↦ Complex.normSq_nonneg (V m' k))]
  have hs_pos : 0 < s := by linarith
  have hsqrt_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  simp only [obliqueRetract_apply, Complex.normSq_div, Complex.normSq_ofReal]
  rw [← sq, hsqrt_sq, ← Finset.sum_div, div_self hs_pos.ne']

/-- At `V = 0`, `obliqueRetract W 0 = W` for `W ∈ ComplexObliqueManifold M K`. -/
theorem obliqueRetract_zero {M K : ℕ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) :
    obliqueRetract W 0 = W := by
  ext m k
  have hk := (mem_complexObliqueManifold_iff W).mp hW k
  simp [obliqueRetract_apply, hk]

/-- **Definition 2 optimality for `obliqueRetract` (Eq. (16))**: for `W ∈ M_W`, `V ∈ T_W M_W`,
and every `Z ∈ ComplexObliqueManifold M K`, `obliqueRetract W V` minimizes Frobenius distance
`‖W + V - Z‖` over `Z ∈ M_W`. -/
theorem obliqueRetract_minimizes_dist {M K : ℕ} {W V Z : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (hV : V ∈ obliqueTangentSet W)
    (hZ : Z ∈ ComplexObliqueManifold M K) :
    ‖W + V - obliqueRetract W V‖ ≤ ‖W + V - Z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let colA : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun m ↦ W m k + V m k)
  let colR : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun m ↦ obliqueRetract W V m k)
  let colZ : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun m ↦ Z m k)
  have hnorm_colA_sq : ‖colA‖ ^ 2 = ∑ m : Fin M, Complex.normSq (W m k + V m k) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [colA, Complex.normSq_eq_norm_sq]
  have hcolA_ge : 1 ≤ ‖colA‖ ^ 2 := by
    rw [hnorm_colA_sq, sum_normSq_col_add_tangent_oblique hW hV k]
    linarith [Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) ↦ Complex.normSq_nonneg (V m k))]
  have hcolA_pos : 0 < ‖colA‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ by rw [h0] at hcolA_ge; norm_num at hcolA_ge)
  have hcolA_ge1 : 1 ≤ ‖colA‖ := by nlinarith [norm_nonneg colA]
  have hnorm_colZ : ‖colZ‖ = 1 := by
    have hsq : ‖colZ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hZk := (mem_complexObliqueManifold_iff Z).mp hZ k
      simpa [colZ, Complex.normSq_eq_norm_sq] using hZk
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg colZ])
  have hcolR_eq : colR = (‖colA‖⁻¹ : ℝ) • colA := by
    ext m
    simp only [colR, colA, obliqueRetract_apply, ← hnorm_colA_sq,
      Real.sqrt_sq hcolA_pos.le, PiLp.smul_apply, Complex.real_smul, div_eq_mul_inv,
      Complex.ofReal_inv]
    ring
  have hLHS : ∑ m : Fin M, Complex.normSq ((W + V - obliqueRetract W V) m k) =
      (‖colA‖ - 1) ^ 2 := by
    have hnorm_diff : ∑ m : Fin M, Complex.normSq ((W + V - obliqueRetract W V) m k) =
        ‖colA - colR‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [colA, colR, Complex.normSq_eq_norm_sq]
    rw [hnorm_diff, hcolR_eq]
    have hsub : colA - (‖colA‖⁻¹ : ℝ) • colA = ((1 - ‖colA‖⁻¹ : ℝ)) • colA := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hcolA_ge1)),
      mul_pow]
    have hmul : (1 - ‖colA‖⁻¹) * ‖colA‖ = ‖colA‖ - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hcolA_pos.ne']
    rw [← mul_pow, hmul]
  have hRHS : (‖colA‖ - 1) ^ 2 ≤
      ∑ m : Fin M, Complex.normSq ((W + V - Z) m k) := by
    have hnorm_diff : ∑ m : Fin M, Complex.normSq ((W + V - Z) m k) = ‖colA - colZ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [colA, colZ, Complex.normSq_eq_norm_sq]
    rw [hnorm_diff]
    have hrev := abs_norm_sub_norm_le colA colZ
    rw [hnorm_colZ] at hrev
    have h0 : 0 ≤ ‖colA‖ - 1 := sub_nonneg.mpr hcolA_ge1
    exact pow_le_pow_left₀ h0 ((le_abs_self _).trans hrev) 2
  linarith

/-- Product retraction `(R_θ(v), R_W(V))` on `ComplexCircleManifold N × ComplexObliqueManifold M K`
(Def. 2 Eq. (17) & Lemma 4 Eq. (27)). -/
def prodRetract {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
  (circleRetract θ v.1, obliqueRetract W v.2)

/-- Definition of `prodRetract`. -/
theorem prodRetract_def {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodRetract θ W v = (circleRetract θ v.1, obliqueRetract W v.2) := by
  rw [prodRetract]

@[simp]
theorem prodRetract_fst {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (prodRetract θ W v).1 = circleRetract θ v.1 := by
  rw [prodRetract]

@[simp]
theorem prodRetract_snd {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (prodRetract θ W v).2 = obliqueRetract W v.2 := by
  rw [prodRetract]

/-- Product retraction stays in `ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K`. -/
theorem prodRetract_mem {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    {v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} (hv : v ∈ prodTangentSet θ W) :
    prodRetract θ W v ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K :=
  ⟨circleRetract_mem hθ hv.1, obliqueRetract_mem hW hv.2⟩

/-- At `v = 0`, `prodRetract θ W 0 = (θ, W)` for `(θ, W) ∈ M`. -/
theorem prodRetract_zero {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K) :
    prodRetract θ W 0 = (θ, W) := by
  ext1
  · exact circleRetract_zero hθ
  · exact obliqueRetract_zero hW

/-- **Definition 2 optimality for `prodRetract` (Eq. (16)–(17))**: for `(θ, W) ∈ M`,
`v ∈ T_{(θ, W)} M`, and any `Z ∈ M`, `prodRetract θ W v` minimizes squared product distance. -/
theorem prodRetract_minimizes_dist {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    {v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} (hv : v ∈ prodTangentSet θ W)
    {Z : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hZ : Z ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K) :
    prodNormSq ((θ, W) + v - prodRetract θ W v) ≤ prodNormSq ((θ, W) + v - Z) := by
  rw [prodNormSq_eq_sum, prodNormSq_eq_sum]
  have h1 : ∑ n : Fin N, Complex.normSq (((θ, W) + v - prodRetract θ W v).1 n) ≤
      ∑ n : Fin N, Complex.normSq (((θ, W) + v - Z).1 n) := by
    simp only [Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply, prodRetract_fst,
      Complex.normSq_eq_norm_sq]
    exact circleRetract_minimizes_dist hθ hv.1 hZ.1
  have h2 : ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (((θ, W) + v - prodRetract θ W v).2 m k) ≤
      ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (((θ, W) + v - Z).2 m k) := by
    have hnorm := obliqueRetract_minimizes_dist hW hv.2 hZ.2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq] at hsq
    change ∑ m : Fin M, ∑ k : Fin K, Complex.normSq ((W + v.2 - obliqueRetract W v.2) m k) ≤
      ∑ m : Fin M, ∑ k : Fin K, Complex.normSq ((W + v.2 - Z.2) m k)
    exact hsq
  exact add_le_add h1 h2

private lemma scalar_retract_normSq_le {r v_sq : ℝ} (hr : 1 ≤ r) (hr_sq : r ^ 2 = 1 + v_sq) :
    (r⁻¹ - 1) ^ 2 + r⁻¹ ^ 2 * v_sq ≤ v_sq := by
  have hr_pos : 0 < r := by linarith
  have hv : v_sq = r ^ 2 - 1 := by linarith
  rw [hv]
  have hdiff : (r ^ 2 - 1) - ((r⁻¹ - 1) ^ 2 + r⁻¹ ^ 2 * (r ^ 2 - 1)) =
      ((r - 1) ^ 2 * (r + 2)) / r := by
    field_simp [hr_pos.ne']
    ring
  have hnonneg : 0 ≤ ((r - 1) ^ 2 * (r + 2)) / r :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hr_pos.le
  linarith

/-- Global retraction contraction on `M_θ`: for `θ ∈ M_θ` and `v ∈ T_θ M_θ`,
`∑ n, ‖circleRetract θ v n - θ n‖^2 ≤ ∑ n, ‖v n‖^2`. -/
theorem circleRetract_sub_normSq_le {N : ℕ} {θ v : Fin N → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hv : v ∈ circleTangentSet θ) :
    ∑ n : Fin N, Complex.normSq (circleRetract θ v n - θ n) ≤
      ∑ n : Fin N, Complex.normSq (v n) := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  set r : ℝ := ‖θ n + v n‖
  have hr_sq : r ^ 2 = 1 + Complex.normSq (v n) := by
    rw [show r = ‖θ n + v n‖ from rfl, norm_sq_add_tangent_circle hθ hv n,
      Complex.normSq_eq_norm_sq]
  have hr1 : 1 ≤ r := by
    have hsq : 1 ≤ r ^ 2 := by rw [hr_sq]; linarith [Complex.normSq_nonneg (v n)]
    nlinarith [norm_nonneg (θ n + v n)]
  have hr_pos : 0 < r := by linarith
  have hdecomp : circleRetract θ v n - θ n =
      ((r⁻¹ - 1 : ℝ) : ℂ) * θ n + ((r⁻¹ : ℝ) : ℂ) * v n := by
    rw [circleRetract_apply]
    change (θ n + v n) / (r : ℂ) - θ n = _
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast
    field_simp [hne]
    ring
  have hθ1 : Complex.normSq (θ n) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hθ n, one_pow]
  have hcross : (((r⁻¹ - 1 : ℝ) : ℂ) * θ n * starRingEnd ℂ (((r⁻¹ : ℝ) : ℂ) * v n)).re = 0 := by
    have hmul : ((r⁻¹ - 1 : ℝ) : ℂ) * θ n * (((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (v n)) =
        (((r⁻¹ - 1) * r⁻¹ : ℝ) : ℂ) * (θ n * starRingEnd ℂ (v n)) := by
      push_cast; ring
    rw [map_mul, Complex.conj_ofReal, hmul, Complex.re_ofReal_mul]
    have hre : (θ n * starRingEnd ℂ (v n)).re = 0 := by
      rw [← Complex.conj_re (θ n * starRingEnd ℂ (v n)), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      exact (circleTangentSet_iff θ v).mp hv n
    rw [hre, mul_zero]
  rw [hdecomp, Complex.normSq_add, hcross, mul_zero, add_zero, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, hθ1, mul_one, ← sq, ← sq]
  exact scalar_retract_normSq_le hr1 hr_sq

/-- Global retraction contraction on `M_W`: for `W ∈ M_W` and `V ∈ T_W M_W`,
`‖obliqueRetract W V - W‖^2 ≤ ‖V‖^2`. -/
theorem obliqueRetract_sub_normSq_le {M K : ℕ} {W V : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (hV : V ∈ obliqueTangentSet W) :
    ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (obliqueRetract W V m k - W m k) ≤
      ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (V m k) := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set v_sq : ℝ := ∑ m : Fin M, Complex.normSq (V m k)
  set r : ℝ := Real.sqrt (∑ m' : Fin M, Complex.normSq (W m' k + V m' k))
  have hr_sq : r ^ 2 = 1 + v_sq := by
    have hs : ∑ m' : Fin M, Complex.normSq (W m' k + V m' k) = 1 + v_sq :=
      sum_normSq_col_add_tangent_oblique hW hV k
    have hs_nonneg : 0 ≤ ∑ m' : Fin M, Complex.normSq (W m' k + V m' k) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    rw [show r = Real.sqrt (∑ m' : Fin M, Complex.normSq (W m' k + V m' k)) from rfl,
      Real.sq_sqrt hs_nonneg, hs]
  have hr1 : 1 ≤ r := by
    have hs_ge : 1 ≤ ∑ m' : Fin M, Complex.normSq (W m' k + V m' k) := by
      rw [sum_normSq_col_add_tangent_oblique hW hV k]
      linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ Complex.normSq_nonneg (V m k)]
    exact Real.one_le_sqrt.mpr hs_ge
  have hr_pos : 0 < r := by linarith
  have hW_k := (mem_complexObliqueManifold_iff W).mp hW k
  have hV_k := (mem_obliqueTangentSet_iff W V).mp hV k
  have hterm (m : Fin M) : Complex.normSq (obliqueRetract W V m k - W m k) =
      (r⁻¹ - 1) ^ 2 * Complex.normSq (W m k) + r⁻¹ ^ 2 * Complex.normSq (V m k) +
        2 * (r⁻¹ - 1) * r⁻¹ * (starRingEnd ℂ (W m k) * V m k).re := by
    have hdecomp : obliqueRetract W V m k - W m k =
        ((r⁻¹ - 1 : ℝ) : ℂ) * W m k + ((r⁻¹ : ℝ) : ℂ) * V m k := by
      rw [obliqueRetract_apply]
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      change (W m k + V m k) / (r : ℂ) - W m k = _
      push_cast
      field_simp [hne]
      ring
    rw [hdecomp, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq]
    have hcross : (((r⁻¹ - 1 : ℝ) : ℂ) * W m k * starRingEnd ℂ (((r⁻¹ : ℝ) : ℂ) * V m k)).re =
        (r⁻¹ - 1) * r⁻¹ * (starRingEnd ℂ (W m k) * V m k).re := by
      have hmul : ((r⁻¹ - 1 : ℝ) : ℂ) * W m k * (((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (V m k)) =
          (((r⁻¹ - 1) * r⁻¹ : ℝ) : ℂ) * (W m k * starRingEnd ℂ (V m k)) := by
        push_cast; ring
      rw [map_mul, Complex.conj_ofReal, hmul, Complex.re_ofReal_mul]
      have hre : (W m k * starRingEnd ℂ (V m k)).re = (starRingEnd ℂ (W m k) * V m k).re := by
        rw [← Complex.conj_re (W m k * starRingEnd ℂ (V m k)), map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hre]
    rw [hcross]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hW_k, hV_k, mul_one, mul_zero, add_zero]
  exact scalar_retract_normSq_le hr1 hr_sq

/-- Global product-manifold retraction displacement bound:
`prodNorm (prodRetract θ W v - (θ, W)) ≤ prodNorm v`. -/
theorem prodNorm_prodRetract_sub_le {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    {v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} (hv : v ∈ prodTangentSet θ W) :
    prodNorm (prodRetract θ W v - (θ, W)) ≤ prodNorm v := by
  rw [prodNorm_def, prodNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [prodNormSq_eq_sum, prodNormSq_eq_sum]
  exact add_le_add (circleRetract_sub_normSq_le hθ hv.1) (obliqueRetract_sub_normSq_le hW hv.2)

end Retractions

end

end Papers.arxiv_2203_09090
