module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura De Carli, Pierluigi Vellucci,
   "Applications of Lax-Milgram theorem to problems in frame theory", arXiv:2212.01102,
   https://arxiv.org/abs/2212.01102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01102.ScalableCharacterization

/-!
# Inverse Frame Operator Approximation via Orthogonal Projections and Vigier's Theorem

This module formalizes Section 4.1 (*Approximations with projections*) of Laura De Carli and
Pierluigi Vellucci, *Applications of Lax-Milgram theorem to problems in frame theory*
(`arXiv:2212.01102v1`), in Lean with standard axioms.

It proves the generalized Cauchy–Schwarz inequality for positive self-adjoint operators,
Vigier's theorem on strong convergence of monotone bounded sequences of self-adjoint operators
(increasing bounded above and decreasing bounded below), the strong-convergence corollary for
increasing sequences of orthogonal projections whose ranges have dense union, Céa's quasi-optimality
estimate for compressed frame inversion, and norm and frame-coefficient convergence of the
projected frame approximants `v_N = (P_N S P_N)⁻¹ P_N f` to `v = S⁻¹ f`. It also includes an
explicit `ℓ²(ℕ, ℝ)` counterexample showing that strong convergence of orthogonal projections to
the identity holds pointwise rather than in operator norm.

## Main declarations

* `Papers.arxiv_2212_01102.norm_apply_sq_le_of_isSelfAdjoint_nonneg`: generalized Cauchy–Schwarz
  inequality `‖T x‖ ^ 2 ≤ C * ⟪T x, x⟫_ℝ` for positive self-adjoint operators.
* `Papers.arxiv_2212_01102.vigier_tendsto_of_monotone_bddAbove`,
  `Papers.arxiv_2212_01102.vigier_tendsto_of_antitone_bddBelow`: Theorem 4.2,
  Vigier's strong convergence theorem for monotone bounded sequences of self-adjoint operators.
* `Papers.arxiv_2212_01102.exists_monotone_projection_not_norm_tendsto`: counterexample on
  `lp (fun _ : ℕ ↦ ℝ) 2` using `coordProjL2 n` and `lp.single 2 n 1` showing strong convergence
  does not imply uniform convergence on the unit sphere.
* `Papers.arxiv_2212_01102.monotone_starProjection_of_range_le`,
  `Papers.arxiv_2212_01102.starProjection_tendsto_id_of_iSup_range_eq_top`,
  `starProjection_tendsto_id_of_iUnion_range_eq_univ`: Corollary 4.3, monotonicity and strong
  convergence to the identity of nested orthogonal
  projections.
* `Papers.arxiv_2212_01102.projFrameApprox`, `Papers.arxiv_2212_01102.projFrameApprox_def`,
  `Papers.arxiv_2212_01102.projFrameApprox_mem_range`,
  `Papers.arxiv_2212_01102.projFrameApprox_min_iff`,
  `Papers.arxiv_2212_01102.projFrameApprox_existsUnique_min`: variational formulation of
  Problems `\mathcal{P}` and `\mathcal{P}_N` (`\eqref{eq:problemP}`, `\eqref{eq:problemPN}`).
* `Papers.arxiv_2212_01102.cea_frame_error_le`,
  `Papers.arxiv_2212_01102.cea_frame_error_le_sInf`: Lemma 4.4 (`\label{l:new}`, `\eqref{dC}`),
  Céa's quasi-optimality bound `‖v - v_N‖ ≤ (B / A) * inf_{u ∈ H_N} ‖u - v‖`.
* `Papers.arxiv_2212_01102.projFrameApprox_tendsto`,
  `Papers.arxiv_2212_01102.projFrameApprox_tendsto_of_iUnion_range_eq_univ`,
  `Papers.arxiv_2212_01102.projFrameApprox_frameCoeff_tendsto`: Theorem 4.1 (`\label{V2}`,
  `\eqref{projf}`) and convergence of approximate frame coefficients
  `⟪v_N, x_j⟫_ℝ → ⟪f, S⁻¹ x_j⟫_ℝ`.

## Source correspondence

* `main.tex`, Section 4.1 (lines 736–861):
  * Problems `\mathcal{P}` and `\mathcal{P}_N` (`\eqref{eq:problemP}`, `\eqref{eq:problemPN}`,
    lines 743–766): `projFrameApprox`, `projFrameApprox_def`, `projFrameApprox_mem_range`,
    `projFrameApprox_min_iff`, `projFrameApprox_existsUnique_min`.
  * Theorem 4.1 (`\label{V2}`, `\eqref{projf}`, lines 769–776 and 831–836):
    `projFrameApprox_tendsto`, `projFrameApprox_tendsto_of_iUnion_range_eq_univ`.
  * Frame-coefficient convergence (lines 778–780): `projFrameApprox_frameCoeff_tendsto`.
  * Theorem 4.2 (`\label{T-v}`, lines 784–791): `norm_apply_sq_le_of_isSelfAdjoint_nonneg`,
    `vigier_tendsto_of_monotone_bddAbove`, `vigier_tendsto_of_antitone_bddBelow`.
  * Corollary 4.3 (`\label{C-vig}`, lines 795–805): `monotone_starProjection_of_range_le`,
    `starProjection_tendsto_id_of_iSup_range_eq_top`,
    `starProjection_tendsto_id_of_iUnion_range_eq_univ`.
  * Lemma 4.4 (`\label{l:new}`, `\eqref{dC}`, lines 808–829): `cea_frame_error_le`,
    `cea_frame_error_le_sInf`.

## Formalization Notes

* **Strong convergence definition (Section 4.1, line 788 of `arXiv:2212.01102v1`)**: The text
  defines strong convergence of bounded operators `A_n → A` as
  `lim_{n → ∞} sup_{‖u‖ = 1} ‖A_n u - A u‖ = 0`, which is uniform operator-norm convergence
  rather than pointwise strong operator topology convergence `∀ u, lim_{n → ∞} A_n u = A u`.
  Theorem 4.2 and Corollary 4.3 hold in the strong operator topology (pointwise convergence on
  every vector `u ∈ H`), whereas uniform convergence on the unit sphere fails for the nested
  orthogonal projections `coordProjL2 n` on `ℓ²(ℕ, ℝ)`
  (`exists_monotone_projection_not_norm_tendsto`), where `sup_{‖u‖ = 1} ‖coordProjL2 n u - u‖ = 1`
  for every `n`.
-/

public noncomputable section

namespace Papers.arxiv_2212_01102

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### Generalized Cauchy–Schwarz and Vigier's Theorem (Theorem 4.2) -/

section VigierTheorem

private lemma isSelfAdjoint_inner_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) x y

private lemma polarization_real_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    4 * ⟪T x, y⟫_ℝ = ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ := by
  have hsymm : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
    rw [isSelfAdjoint_inner_symm hT y x, real_inner_comm]
  have hadd : ⟪T (x + y), x + y⟫_ℝ =
      ⟪T x, x⟫_ℝ + ⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ + ⟪T y, y⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  have hsub : ⟪T (x - y), x - y⟫_ℝ =
      ⟪T x, x⟫_ℝ - ⟪T x, y⟫_ℝ - ⟪T y, x⟫_ℝ + ⟪T y, y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  linarith

private lemma opNorm_bound_of_isSelfAdjoint_quad_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    {K : ℝ} (hK : 0 ≤ K) (hquad : ∀ z : H, |⟪T z, z⟫_ℝ| ≤ K * ‖z‖ ^ 2) (x : H) :
    ‖T x‖ ≤ 2 * K * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  let u : H := ‖x‖⁻¹ • x
  let v : H := ‖T x‖⁻¹ • T x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTx_pos), inv_mul_cancel₀ hTx_pos.ne']
  have hinner_uv : ⟪T u, v⟫_ℝ = ‖x‖⁻¹ * ‖T x‖ := by
    simp only [u, v, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp [hx_pos.ne', hTx_pos.ne']
  have hsum_sq : ‖u + v‖ ^ 2 ≤ 4 := by
    have h1 : ‖u + v‖ ≤ 2 := by
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ = 2 := by rw [hu, hv]; norm_num
    nlinarith [norm_nonneg (u + v)]
  have hsub_sq : ‖u - v‖ ^ 2 ≤ 4 := by
    have h1 : ‖u - v‖ ≤ 2 := by
      calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
        _ = 2 := by rw [hu, hv]; norm_num
    nlinarith [norm_nonneg (u - v)]
  have hpol := polarization_real_selfAdjoint hT u v
  have habs_uv : |⟪T u, v⟫_ℝ| ≤ 2 * K := by
    have h1 : 4 * |⟪T u, v⟫_ℝ| ≤ |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| := by
      have : |4 * ⟪T u, v⟫_ℝ| = 4 * |⟪T u, v⟫_ℝ| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [← this, hpol]
      exact abs_sub _ _
    have h2 : |⟪T (u + v), u + v⟫_ℝ| ≤ 4 * K :=
      (hquad (u + v)).trans (by nlinarith)
    have h3 : |⟪T (u - v), u - v⟫_ℝ| ≤ 4 * K :=
      (hquad (u - v)).trans (by nlinarith)
    linarith
  have hle : ‖x‖⁻¹ * ‖T x‖ ≤ 2 * K := by
    rw [← hinner_uv]
    exact (le_abs_self _).trans habs_uv
  have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at hmul
  linarith

/-- Generalized Cauchy–Schwarz inequality for a positive self-adjoint bounded operator `T` on a
real Hilbert space: if `0 ≤ ⟪T x, x⟫_ℝ ≤ C * ‖x‖ ^ 2` for all `x`, then
`‖T x‖ ^ 2 ≤ C * ⟪T x, x⟫_ℝ` for all `x`. -/
theorem norm_apply_sq_le_of_isSelfAdjoint_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ ⟪T x, x⟫_ℝ) {C : ℝ} (hub : ∀ x : H, ⟪T x, x⟫_ℝ ≤ C * ‖x‖ ^ 2)
    (x : H) :
    ‖T x‖ ^ 2 ≤ C * ⟪T x, x⟫_ℝ := by
  by_cases hTx : T x = 0
  · simp [hTx]
  have hTx_sq_pos : 0 < ‖T x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTx)
  have hquad : ∀ t : ℝ, 0 ≤ ⟪T x, x⟫_ℝ - 2 * t * ‖T x‖ ^ 2 + t ^ 2 * C * ‖T x‖ ^ 2 := by
    intro t
    have h0 : 0 ≤ ⟪T (x - t • T x), x - t • T x⟫_ℝ := hpos (x - t • T x)
    have hexp : ⟪T (x - t • T x), x - t • T x⟫_ℝ =
        ⟪T x, x⟫_ℝ - 2 * t * ‖T x‖ ^ 2 + t ^ 2 * ⟪T (T x), T x⟫_ℝ := by
      have hsym : ⟪T (T x), x⟫_ℝ = ⟪T x, T x⟫_ℝ := by
        rw [isSelfAdjoint_inner_symm hT (T x) x, real_inner_comm]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsym, real_inner_self_eq_norm_sq]
      ring
    have hub_Tx : ⟪T (T x), T x⟫_ℝ ≤ C * ‖T x‖ ^ 2 := hub (T x)
    have hmul : t ^ 2 * ⟪T (T x), T x⟫_ℝ ≤ t ^ 2 * (C * ‖T x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hub_Tx (sq_nonneg t)
    linarith
  have hC_pos : 0 < C := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have : ⟪T (T x), T x⟫_ℝ < 0 :=
        lt_of_le_of_lt (hub (T x)) (mul_neg_of_neg_of_pos hlt hTx_sq_pos)
      linarith [hpos (T x)]
    · have hlin := hquad ((⟪T x, x⟫_ℝ + 1) / (2 * ‖T x‖ ^ 2))
      have hne : (2 * ‖T x‖ ^ 2) ≠ 0 := by positivity
      have hsimp : 2 * ((⟪T x, x⟫_ℝ + 1) / (2 * ‖T x‖ ^ 2)) * ‖T x‖ ^ 2 = ⟪T x, x⟫_ℝ + 1 := by
        field_simp [hne]
      linarith
  have hinst := hquad C⁻¹
  have hsimp : ⟪T x, x⟫_ℝ - 2 * C⁻¹ * ‖T x‖ ^ 2 + C⁻¹ ^ 2 * C * ‖T x‖ ^ 2 =
      ⟪T x, x⟫_ℝ - C⁻¹ * ‖T x‖ ^ 2 := by
    field_simp [hC_pos.ne']
    ring
  rw [hsimp] at hinst
  have hmul := mul_le_mul_of_nonneg_left hinst hC_pos.le
  have hcancel : C * (⟪T x, x⟫_ℝ - C⁻¹ * ‖T x‖ ^ 2) = C * ⟪T x, x⟫_ℝ - ‖T x‖ ^ 2 := by
    field_simp [hC_pos.ne']
  linarith

/-- Theorem 4.2 (`\label{T-v}`, Vigier's theorem, increasing case): a monotone increasing
sequence of bounded self-adjoint operators `A : ℕ → H →L[ℝ] H` that is bounded above in the
quadratic form order converges strongly (`∀ u, Tendsto (fun n ↦ A n u) atTop (nhds (A_lim u))`)
to a unique bounded self-adjoint operator `A_lim : H →L[ℝ] H`. -/
theorem vigier_tendsto_of_monotone_bddAbove {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ℕ → H →L[ℝ] H)
    (hSA : ∀ n, IsSelfAdjoint (A n))
    (hmono : ∀ m n u, m ≤ n → ⟪A m u, u⟫_ℝ ≤ ⟪A n u, u⟫_ℝ)
    (hbdd : ∃ M : ℝ, ∀ n u, ⟪A n u, u⟫_ℝ ≤ M * ‖u‖ ^ 2) :
    ∃! A_lim : H →L[ℝ] H,
      IsSelfAdjoint A_lim ∧ ∀ u : H, Tendsto (fun n ↦ A n u) atTop (nhds (A_lim u)) := by
  obtain ⟨M, hM⟩ := hbdd
  let K : ℝ := max ‖A 0‖ |M|
  have hK_nonneg : 0 ≤ K := le_max_of_le_left (norm_nonneg (A 0))
  have hquad : ∀ n u, |⟪A n u, u⟫_ℝ| ≤ K * ‖u‖ ^ 2 := by
    intro n u
    have hlow : -K * ‖u‖ ^ 2 ≤ ⟪A n u, u⟫_ℝ := by
      have h0 : ⟪A 0 u, u⟫_ℝ ≤ ⟪A n u, u⟫_ℝ := hmono 0 n u (Nat.zero_le n)
      have habs0 : |⟪A 0 u, u⟫_ℝ| ≤ ‖A 0‖ * ‖u‖ ^ 2 := by
        calc |⟪A 0 u, u⟫_ℝ| ≤ ‖A 0 u‖ * ‖u‖ := abs_real_inner_le_norm (A 0 u) u
          _ ≤ (‖A 0‖ * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right ((A 0).le_opNorm u) (norm_nonneg u)
          _ = ‖A 0‖ * ‖u‖ ^ 2 := by ring
      have h0_ge : -‖A 0‖ * ‖u‖ ^ 2 ≤ ⟪A 0 u, u⟫_ℝ := by
        linarith [neg_abs_le ⟪A 0 u, u⟫_ℝ]
      have hK0 : ‖A 0‖ ≤ K := le_max_left _ _
      nlinarith [sq_nonneg ‖u‖]
    have hhigh : ⟪A n u, u⟫_ℝ ≤ K * ‖u‖ ^ 2 := by
      have hKM : M ≤ K := (le_abs_self M).trans (le_max_right _ _)
      exact (hM n u).trans (mul_le_mul_of_nonneg_right hKM (sq_nonneg ‖u‖))
    exact abs_le.mpr ⟨by linarith, hhigh⟩
  have hnorm_bound : ∀ n u, ‖A n u‖ ≤ 2 * K * ‖u‖ := fun n u ↦
    opNorm_bound_of_isSelfAdjoint_quad_bound (hSA n) hK_nonneg (hquad n) u
  have hdiff_sq : ∀ m n u, n ≤ m →
      ‖A m u - A n u‖ ^ 2 ≤ (2 * K) * (⟪A m u, u⟫_ℝ - ⟪A n u, u⟫_ℝ) := by
    intro m n u hnm
    have hT_sa : IsSelfAdjoint (A m - A n) := (hSA m).sub (hSA n)
    have hT_pos : ∀ x : H, 0 ≤ ⟪(A m - A n) x, x⟫_ℝ := by
      intro x
      rw [sub_apply, inner_sub_left]
      exact sub_nonneg.mpr (hmono n m x hnm)
    have hT_ub : ∀ x : H, ⟪(A m - A n) x, x⟫_ℝ ≤ (2 * K) * ‖x‖ ^ 2 := by
      intro x
      rw [sub_apply, inner_sub_left]
      have hm := (le_abs_self _).trans (hquad m x)
      have hn := neg_le_of_abs_le (hquad n x)
      linarith
    have hcs := norm_apply_sq_le_of_isSelfAdjoint_nonneg hT_sa hT_pos hT_ub u
    simpa only [sub_apply, inner_sub_left] using hcs
  have hconv : ∀ u : H, ∃ y : H, Tendsto (fun n ↦ A n u) atTop (nhds y) := by
    intro u
    refine cauchySeq_tendsto_of_complete ?_
    let a : ℕ → ℝ := fun n ↦ ⟪A n u, u⟫_ℝ
    have ha_mono : Monotone a := fun m n hmn ↦ hmono m n u hmn
    have ha_bdd : BddAbove (Set.range a) := ⟨M * ‖u‖ ^ 2, by rintro _ ⟨n, rfl⟩; exact hM n u⟩
    have ha_cauchy : CauchySeq a := (tendsto_atTop_ciSup ha_mono ha_bdd).cauchySeq
    rcases eq_or_lt_of_le hK_nonneg with hK0 | hKpos
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      refine ⟨0, fun m _ n _ ↦ ?_⟩
      rcases le_total n m with hnm | hmn
      · have h0 : ‖A m u - A n u‖ ^ 2 ≤ 0 := by
          have := hdiff_sq m n u hnm
          rw [← hK0] at this
          linarith
        have hnorm0 : ‖A m u - A n u‖ = 0 := by nlinarith [norm_nonneg (A m u - A n u)]
        rw [dist_eq_norm, hnorm0]
        exact hε
      · have h0 : ‖A n u - A m u‖ ^ 2 ≤ 0 := by
          have := hdiff_sq n m u hmn
          rw [← hK0] at this
          linarith
        have hnorm0 : ‖A n u - A m u‖ = 0 := by nlinarith [norm_nonneg (A n u - A m u)]
        rw [dist_eq_norm, norm_sub_rev, hnorm0]
        exact hε
    · rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
      intro ε hε
      have hδ : 0 < ε ^ 2 / (2 * K) := by positivity
      obtain ⟨N, hN⟩ := ha_cauchy (ε ^ 2 / (2 * K)) hδ
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have habs : |a m - a n| < ε ^ 2 / (2 * K) := by
        simpa [Real.dist_eq] using hN m hm n hn
      have hsq_lt : ‖A m u - A n u‖ ^ 2 < ε ^ 2 := by
        rcases le_total n m with hnm | hmn
        · have hle := hdiff_sq m n u hnm
          have hsub_le : a m - a n ≤ |a m - a n| := le_abs_self _
          have h1 : (2 * K) * (a m - a n) < (2 * K) * (ε ^ 2 / (2 * K)) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_lt hsub_le habs) (by positivity)
          have h2 : (2 * K) * (ε ^ 2 / (2 * K)) = ε ^ 2 := by field_simp [hKpos.ne']
          linarith
        · have hle := hdiff_sq n m u hmn
          have hsub_le : a n - a m ≤ |a m - a n| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          have h1 : (2 * K) * (a n - a m) < (2 * K) * (ε ^ 2 / (2 * K)) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_lt hsub_le habs) (by positivity)
          have h2 : (2 * K) * (ε ^ 2 / (2 * K)) = ε ^ 2 := by field_simp [hKpos.ne']
          rw [norm_sub_rev]
          linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (A m u - A n u)]
  choose f hf using hconv
  let fLin : H →ₗ[ℝ] H :=
    { toFun := f
      map_add' := fun u v ↦ by
        have h1 : Tendsto (fun n ↦ A n (u + v)) atTop (nhds (f u + f v)) := by
          simpa only [map_add] using (hf u).add (hf v)
        exact tendsto_nhds_unique (hf (u + v)) h1
      map_smul' := fun c u ↦ by
        have h1 : Tendsto (fun n ↦ A n (c • u)) atTop (nhds (c • f u)) := by
          simpa only [map_smul] using (hf u).const_smul c
        exact tendsto_nhds_unique (hf (c • u)) h1 }
  let A_lim : H →L[ℝ] H :=
    fLin.mkContinuous (2 * K) fun u ↦ by
      exact le_of_tendsto' (hf u).norm fun n ↦ hnorm_bound n u
  have hA_lim_sa : IsSelfAdjoint A_lim := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_
    have h1 : Tendsto (fun n ↦ ⟪A n u, v⟫_ℝ) atTop (nhds ⟪A_lim u, v⟫_ℝ) :=
      (hf u).inner tendsto_const_nhds
    have h2 : Tendsto (fun n ↦ ⟪u, A n v⟫_ℝ) atTop (nhds ⟪u, A_lim v⟫_ℝ) :=
      tendsto_const_nhds.inner (hf v)
    have heq : (fun n ↦ ⟪A n u, v⟫_ℝ) = (fun n ↦ ⟪u, A n v⟫_ℝ) :=
      funext fun n ↦ isSelfAdjoint_inner_symm (hSA n) u v
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨A_lim, ⟨hA_lim_sa, hf⟩, fun B ⟨_, hB⟩ ↦ ?_⟩
  ext u
  exact tendsto_nhds_unique (hB u) (hf u)

/-- Theorem 4.2 (`\label{T-v}`, Vigier's theorem, decreasing case): a monotone decreasing
sequence of bounded self-adjoint operators `A : ℕ → H →L[ℝ] H` that is bounded below in the
quadratic form order converges strongly (`∀ u, Tendsto (fun n ↦ A n u) atTop (nhds (A_lim u))`)
to a unique bounded self-adjoint operator `A_lim : H →L[ℝ] H`. -/
theorem vigier_tendsto_of_antitone_bddBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ℕ → H →L[ℝ] H)
    (hSA : ∀ n, IsSelfAdjoint (A n))
    (hantitone : ∀ m n u, m ≤ n → ⟪A n u, u⟫_ℝ ≤ ⟪A m u, u⟫_ℝ)
    (hbdd : ∃ m : ℝ, ∀ n u, m * ‖u‖ ^ 2 ≤ ⟪A n u, u⟫_ℝ) :
    ∃! A_lim : H →L[ℝ] H,
      IsSelfAdjoint A_lim ∧ ∀ u : H, Tendsto (fun n ↦ A n u) atTop (nhds (A_lim u)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hneg : ∃ B_lim : H →L[ℝ] H,
      IsSelfAdjoint B_lim ∧ ∀ u : H, Tendsto (fun n ↦ (-A n) u) atTop (nhds (B_lim u)) := by
    obtain ⟨B_lim, hB, _⟩ := vigier_tendsto_of_monotone_bddAbove (fun n ↦ -A n)
      (fun n ↦ (hSA n).neg)
      (fun p q u hpq ↦ by
        simp only [neg_apply, inner_neg_left]
        exact neg_le_neg (hantitone p q u hpq))
      ⟨-m, fun n u ↦ by
        simp only [neg_apply, inner_neg_left]
        linarith [hm n u]⟩
    exact ⟨B_lim, hB⟩
  obtain ⟨B_lim, hB_sa, hB_conv⟩ := hneg
  refine ⟨-B_lim, ⟨hB_sa.neg, fun u ↦ ?_⟩, fun C ⟨_, hC⟩ ↦ ?_⟩
  · have h1 : Tendsto (fun n ↦ -((-A n) u)) atTop (nhds (-B_lim u)) := (hB_conv u).neg
    simpa only [neg_apply, neg_neg] using h1
  · have hnegC : ∀ u : H, Tendsto (fun n ↦ (-A n) u) atTop (nhds ((-C) u)) := fun u ↦ by
      simpa only [neg_apply] using (hC u).neg
    have hBC : -C = B_lim := by
      ext u
      exact tendsto_nhds_unique (hnegC u) (hB_conv u)
    calc C = -(-C) := (neg_neg C).symm
      _ = -B_lim := by rw [hBC]

end VigierTheorem

/-! ### Corollary 4.3: Nested Orthogonal Projections and `ℓ²(ℕ, ℝ)` Counterexample -/

section NestedProjections

/-- Corollary 4.3 (`\label{C-vig}`, quadratic-form monotonicity and upper bound): if
`P : ℕ → H →L[ℝ] H` is a family of orthogonal projections (`IsStarProjection`) with nested
ranges `LinearMap.range (P n).toLinearMap ≤ LinearMap.range (P (n + 1)).toLinearMap`, then
`n ↦ ⟪P n u, u⟫_ℝ` is monotone increasing and bounded above by `‖u‖ ^ 2`. -/
theorem monotone_starProjection_of_range_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : ℕ → H →L[ℝ] H)
    (hP : ∀ n, IsStarProjection (P n))
    (hmono : ∀ n, LinearMap.range (P n).toLinearMap ≤ LinearMap.range (P (n + 1)).toLinearMap) :
    (∀ m n u, m ≤ n → ⟪P m u, u⟫_ℝ ≤ ⟪P n u, u⟫_ℝ) ∧
      ∀ n u, ⟪P n u, u⟫_ℝ ≤ ‖u‖ ^ 2 := by
  have hinner_eq : ∀ n u, ⟪P n u, u⟫_ℝ = ‖P n u‖ ^ 2 := by
    intro n u
    have hidem : P n (P n u) = P n u := DFunLike.congr_fun (hP n).isIdempotentElem.eq u
    calc ⟪P n u, u⟫_ℝ = ⟪P n (P n u), u⟫_ℝ := by rw [hidem]
      _ = ⟪P n u, P n u⟫_ℝ := isSelfAdjoint_inner_symm (hP n).isSelfAdjoint (P n u) u
      _ = ‖P n u‖ ^ 2 := real_inner_self_eq_norm_sq (P n u)
  have hnorm_le : ∀ n u, ‖P n u‖ ≤ ‖u‖ := by
    intro n u
    have horth : ⟪P n u, (ContinuousLinearMap.id ℝ H - P n) u⟫_ℝ = 0 := by
      have hidem : P n (P n u) = P n u := DFunLike.congr_fun (hP n).isIdempotentElem.eq u
      rw [isSelfAdjoint_inner_symm (hP n).isSelfAdjoint u _, sub_apply,
        ContinuousLinearMap.id_apply, map_sub, hidem, sub_self, inner_zero_right]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P n u)
      ((ContinuousLinearMap.id ℝ H - P n) u) horth
    have hsum : P n u + (ContinuousLinearMap.id ℝ H - P n) u = u := by simp
    rw [hsum] at hpyth
    have hsq : ‖P n u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(ContinuousLinearMap.id ℝ H - P n) u‖]
    nlinarith [norm_nonneg (P n u), norm_nonneg u]
  have hrange_mono : Monotone fun n ↦ LinearMap.range (P n).toLinearMap :=
    monotone_nat_of_le_succ hmono
  refine ⟨fun m n u hmn ↦ ?_, fun n u ↦ ?_⟩
  · have hmem : ∀ y : H, P m y ∈ LinearMap.range (P n).toLinearMap := fun y ↦
      hrange_mono hmn (LinearMap.mem_range_self (P m).toLinearMap y)
    have hPnPm : ∀ y : H, P n (P m y) = P m y := by
      intro y
      obtain ⟨z, hz⟩ := hmem y
      calc P n (P m y) = P n (P n z) := by rw [← hz]; rfl
        _ = P n z := DFunLike.congr_fun (hP n).isIdempotentElem.eq z
        _ = P m y := hz
    have hPmPn : P m (P n u) = P m u := by
      refine ext_inner_right ℝ fun y ↦ ?_
      calc ⟪P m (P n u), y⟫_ℝ = ⟪P n u, P m y⟫_ℝ :=
            isSelfAdjoint_inner_symm (hP m).isSelfAdjoint (P n u) y
        _ = ⟪u, P n (P m y)⟫_ℝ := isSelfAdjoint_inner_symm (hP n).isSelfAdjoint u (P m y)
        _ = ⟪u, P m y⟫_ℝ := by rw [hPnPm y]
        _ = ⟪P m u, y⟫_ℝ := (isSelfAdjoint_inner_symm (hP m).isSelfAdjoint u y).symm
    rw [hinner_eq m u, hinner_eq n u, ← hPmPn]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hnorm_le m (P n u))
  · rw [hinner_eq n u]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hnorm_le n u)

private lemma iSup_range_topologicalClosure_eq_top_of_iUnion_eq_univ {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : ℕ → H →L[ℝ] H)
    (hunion : (⋃ n, (LinearMap.range (P n).toLinearMap : Set H)) = Set.univ) :
    (⨆ n, LinearMap.range (P n).toLinearMap).topologicalClosure = ⊤ := by
  have hsup : (⨆ n, LinearMap.range (P n).toLinearMap) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⋃ n, (LinearMap.range (P n).toLinearMap : Set H) := by
      rw [hunion]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
    exact Submodule.mem_iSup_of_mem n hxn
  rw [hsup]
  exact le_antisymm le_top (Submodule.le_topologicalClosure (⊤ : Submodule ℝ H))

/-- Corollary 4.3 (`\label{C-vig}`, density formulation): if `P : ℕ → H →L[ℝ] H` is a nested
increasing sequence of orthogonal projections whose union of ranges is dense in `H`
(`(⨆ n, LinearMap.range (P n).toLinearMap).topologicalClosure = ⊤`), then `P n u → u` for
every `u : H`. -/
theorem starProjection_tendsto_id_of_iSup_range_eq_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : ℕ → H →L[ℝ] H)
    (hP : ∀ n, IsStarProjection (P n))
    (hmono : ∀ n, LinearMap.range (P n).toLinearMap ≤ LinearMap.range (P (n + 1)).toLinearMap)
    (hdense : (⨆ n, LinearMap.range (P n).toLinearMap).topologicalClosure = ⊤) (u : H) :
    Tendsto (fun n ↦ P n u) atTop (nhds u) := by
  obtain ⟨hquad_mono, hquad_ub⟩ := monotone_starProjection_of_range_le P hP hmono
  obtain ⟨A_lim, ⟨_, hA_conv⟩, _⟩ := vigier_tendsto_of_monotone_bddAbove P
    (fun n ↦ (hP n).isSelfAdjoint) hquad_mono ⟨1, fun n x ↦ by simpa using hquad_ub n x⟩
  have hrange_mono : Monotone fun n ↦ LinearMap.range (P n).toLinearMap :=
    monotone_nat_of_le_succ hmono
  let S : Submodule ℝ H := LinearMap.ker (A_lim - ContinuousLinearMap.id ℝ H).toLinearMap
  have hrange_le_S : ∀ m : ℕ, LinearMap.range (P m).toLinearMap ≤ S := by
    intro m y hy
    have hev : Tendsto (fun n ↦ P n y) atTop (nhds y) := by
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hmn ↦ ?_
      obtain ⟨z, hz⟩ := hrange_mono hmn hy
      calc P n y = P n (P n z) := by rw [← hz]; rfl
        _ = P n z := DFunLike.congr_fun (hP n).isIdempotentElem.eq z
        _ = y := hz
    have hlim_y : A_lim y = y := tendsto_nhds_unique (hA_conv y) hev
    change A_lim y - y = 0
    exact sub_eq_zero.mpr hlim_y
  have hS_closed : IsClosed (S : Set H) := by
    have hset : (S : Set H) = {x : H | A_lim x = x} := by
      ext x
      change A_lim x - x = 0 ↔ A_lim x = x
      exact sub_eq_zero
    rw [hset]
    exact isClosed_eq A_lim.continuous continuous_id
  have htop_le : ⊤ ≤ S := by
    rw [← hdense]
    exact Submodule.topologicalClosure_minimal
      (⨆ m, LinearMap.range (P m).toLinearMap) (iSup_le hrange_le_S) hS_closed
  have hu_mem : u ∈ S := htop_le trivial
  have hAu : A_lim u = u := sub_eq_zero.mp hu_mem
  simpa only [hAu] using hA_conv u

/-- Corollary 4.3 (`\label{C-vig}`, literal union formulation): if `P : ℕ → H →L[ℝ] H` is a
nested increasing sequence of orthogonal projections whose union of ranges equals `Set.univ`,
then `P n u → u` for every `u : H`. -/
theorem starProjection_tendsto_id_of_iUnion_range_eq_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : ℕ → H →L[ℝ] H)
    (hP : ∀ n, IsStarProjection (P n))
    (hmono : ∀ n, LinearMap.range (P n).toLinearMap ≤ LinearMap.range (P (n + 1)).toLinearMap)
    (hunion : (⋃ n, (LinearMap.range (P n).toLinearMap : Set H)) = Set.univ) (u : H) :
    Tendsto (fun n ↦ P n u) atTop (nhds u) :=
  starProjection_tendsto_id_of_iSup_range_eq_top P hP hmono
    (iSup_range_topologicalClosure_eq_top_of_iUnion_eq_univ P hunion) u

/-- Source erratum witness (`Section 4.1`, line 788 of `arXiv:2212.01102v1`): on
`lp (fun _ : ℕ ↦ ℝ) 2`, the coordinate projections `coordProjL2 n` are self-adjoint, monotone
increasing, bounded above by `‖u‖ ^ 2`, and converge strongly (`∀ u, coordProjL2 n u → u`), yet
for every `n : ℕ` there exists a unit vector `u` (`u = lp.single 2 n 1`) with
`‖coordProjL2 n u - u‖ = 1`, refuting uniform operator-norm convergence on the unit sphere. -/
theorem exists_monotone_projection_not_norm_tendsto :
    (∀ n, IsSelfAdjoint (coordProjL2 n)) ∧
    (∀ m n (u : lp (fun _ : ℕ ↦ ℝ) 2), m ≤ n →
      ⟪coordProjL2 m u, u⟫_ℝ ≤ ⟪coordProjL2 n u, u⟫_ℝ) ∧
    (∀ n (u : lp (fun _ : ℕ ↦ ℝ) 2), ⟪coordProjL2 n u, u⟫_ℝ ≤ ‖u‖ ^ 2) ∧
    (∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      Tendsto (fun n ↦ coordProjL2 n u) atTop
        (nhds (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) u))) ∧
    (∀ n : ℕ, ∃ u : lp (fun _ : ℕ ↦ ℝ) 2, ‖u‖ = 1 ∧ ‖coordProjL2 n u - u‖ = 1) := by
  have hmono_range : ∀ n : ℕ,
      LinearMap.range (coordProjL2 n).toLinearMap ≤
        LinearMap.range (coordProjL2 (n + 1)).toLinearMap := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨coordProjL2 n x, ?_⟩
    ext k
    change coordProjL2 (n + 1) (coordProjL2 n x) k = coordProjL2 n x k
    simp only [coordProjL2_apply]
    split_ifs with hk1 hk2 <;> first | rfl | omega
  obtain ⟨hquad_mono, hquad_ub⟩ :=
    monotone_starProjection_of_range_le coordProjL2 isStarProjection_coordProjL2 hmono_range
  have hstrong : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, Tendsto (fun n ↦ coordProjL2 n u) atTop (nhds u) := by
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum_u : Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
      have hs := (lp.memℓp u).summable (by rw [h2]; positivity)
      simpa only [h2, Real.rpow_two] using hs
    have hnorm_sq : ∀ n : ℕ, ‖coordProjL2 n u - u‖ ^ 2 =
        (∑' k : ℕ, ‖u k‖ ^ 2) - ∑ k ∈ Finset.range n, ‖u k‖ ^ 2 := by
      intro n
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (coordProjL2 n u - u)
      rw [h2] at hlp
      simp only [Real.rpow_two] at hlp
      have hterm : (fun k : ℕ ↦ ‖(coordProjL2 n u - u) k‖ ^ 2) =
          fun k : ℕ ↦ if k ∈ Finset.range n then 0 else ‖u k‖ ^ 2 := by
        ext k
        simp only [Finset.mem_range]
        change ‖coordProjL2 n u k - u k‖ ^ 2 = if k < n then 0 else ‖u k‖ ^ 2
        rw [coordProjL2_apply]
        split_ifs <;> simp
      rw [hlp, hterm]
      have hsplit := hsum_u.sum_add_tsum_compl (s := Finset.range n)
      have hsub_compl : (∑' x : ((Finset.range n : Set ℕ)ᶜ : Set ℕ), ‖u x.1‖ ^ 2) =
          ∑' k : ℕ, if k ∈ Finset.range n then 0 else ‖u k‖ ^ 2 := by
        have h1 : (∑' x : ((Finset.range n : Set ℕ)ᶜ : Set ℕ), ‖u x.1‖ ^ 2) =
            ∑' x : ((Finset.range n : Set ℕ)ᶜ : Set ℕ),
              if x.1 ∈ Finset.range n then 0 else ‖u x.1‖ ^ 2 := by
          refine tsum_congr fun x ↦ ?_
          have hx : x.1 ∉ Finset.range n := x.2
          simp [hx]
        rw [h1]
        exact tsum_subtype_eq_of_support_subset (s := (Finset.range n : Set ℕ)ᶜ)
          (f := fun k : ℕ ↦ if k ∈ Finset.range n then 0 else ‖u k‖ ^ 2)
          fun k hk ↦ by
            by_contra hmem
            rw [Set.mem_compl_iff, not_not, Finset.mem_coe, Finset.mem_range] at hmem
            simp at hk
            omega
      linarith
    have hlim_sq : Tendsto (fun n ↦ ‖coordProjL2 n u - u‖ ^ 2) atTop (nhds 0) := by
      simp_rw [hnorm_sq]
      have hconst : Tendsto (fun _ : ℕ ↦ ∑' k : ℕ, ‖u k‖ ^ 2) atTop
          (nhds (∑' k : ℕ, ‖u k‖ ^ 2)) := tendsto_const_nhds
      have hpart := hsum_u.hasSum.tendsto_sum_nat
      simpa only [sub_self] using hconst.sub hpart
    have hlim_sqrt : Tendsto (fun n ↦ Real.sqrt (‖coordProjL2 n u - u‖ ^ 2)) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero] using hlim_sq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hlim_sqrt
  refine ⟨fun n ↦ (isStarProjection_coordProjL2 n).isSelfAdjoint,
    hquad_mono, hquad_ub, fun u ↦ by simpa using hstrong u, fun n ↦ ?_⟩
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, lp.norm_single]
  have hPu_zero : coordProjL2 n u = 0 := by
    ext k
    change coordProjL2 n u k = 0
    simp only [u, coordProjL2_apply, lp.single_apply]
    split_ifs with hkn
    · by_cases hkeq : k = n
      · subst hkeq
        exact absurd hkn (lt_irrefl _)
      · simp [hkeq]
    · rfl
  refine ⟨u, hu_norm, ?_⟩
  rw [hPu_zero, zero_sub, norm_neg, hu_norm]

end NestedProjections

/-! ### Problems `\mathcal{P}`, `\mathcal{P}_N`, Céa's Lemma (Lemma 4.4), and Theorem 4.1 -/

section ProjectedFrameInversion

/-- The Galerkin / compressed-projection approximant `v_N = (P_N S P_N)⁻¹ P_N f` solving
Problem `\mathcal{P}_N` on `LinearMap.range P.toLinearMap`. -/
@[expose] def projFrameApprox {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) : H :=
  ((compressedFrameEquiv hP hf).symm ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H)

/-- Definitional equation for `projFrameApprox`. -/
theorem projFrameApprox_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) :
    projFrameApprox hP hf f =
      ((compressedFrameEquiv hP hf).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H) :=
  rfl

/-- `projFrameApprox hP hf f` lies in `LinearMap.range P.toLinearMap`. -/
theorem projFrameApprox_mem_range {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) :
    projFrameApprox hP hf f ∈ LinearMap.range P.toLinearMap :=
  ((compressedFrameEquiv hP hf).symm ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩).2

/-- Variational equation for `projFrameApprox hP hf f`:
`⟪S v_N, u⟫_ℝ = ⟪f, u⟫_ℝ` for all `u ∈ LinearMap.range P.toLinearMap`. -/
theorem inner_frameCLM_projFrameApprox_eq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H)
    {u : H} (hu : u ∈ LinearMap.range P.toLinearMap) :
    ⟪hf.isBesselFamily.frameCLM (projFrameApprox hP hf f), u⟫_ℝ = ⟪f, u⟫_ℝ :=
  (compressedFrameEquiv_symm_eq_subspace_sol hP hf f).1.2 u hu

/-- Problem `\mathcal{P}_N` (`\eqref{eq:problemPN}`): `w ∈ LinearMap.range P.toLinearMap` minimizes
`frameEnergy hf.isBesselFamily f` on `LinearMap.range P.toLinearMap` if and only if
`w = projFrameApprox hP hf f`. -/
theorem projFrameApprox_min_iff {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f w : H) :
    (w ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap,
        frameEnergy hf.isBesselFamily f w ≤ frameEnergy hf.isBesselFamily f u) ↔
      w = projFrameApprox hP hf f :=
  compressedFrameEquiv_symm_min_iff hP hf f w

/-- Existence and uniqueness of the solution to Problem `\mathcal{P}_N` (`\eqref{eq:problemPN}`):
`projFrameApprox hP hf f` is the unique minimizer of `frameEnergy hf.isBesselFamily f` on
`LinearMap.range P.toLinearMap`. -/
theorem projFrameApprox_existsUnique_min {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) :
    ∃! w : H, w ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap,
        frameEnergy hf.isBesselFamily f w ≤ frameEnergy hf.isBesselFamily f u := by
  refine ⟨projFrameApprox hP hf f, (projFrameApprox_min_iff hP hf f _).mpr rfl, fun w hw ↦ ?_⟩
  exact (projFrameApprox_min_iff hP hf f w).mp hw

/-- Lemma 4.4 (`\label{l:new}`, Céa's lemma, pointwise quasi-optimality): for any orthogonal
projection `P`, `f : H`, and `y ∈ LinearMap.range P.toLinearMap`, the exact solution
`v = hf.frameEquiv.symm f` of Problem `\mathcal{P}` and the projected solution
`v_N = projFrameApprox hP hf f` of Problem `\mathcal{P}_N` satisfy
`‖v - v_N‖ ≤ (B / A) * ‖v - y‖`. -/
theorem cea_frame_error_le {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H)
    {y : H} (hy : y ∈ LinearMap.range P.toLinearMap) :
    ‖hf.frameEquiv.symm f - projFrameApprox hP hf f‖ ≤
      (B / A) * ‖hf.frameEquiv.symm f - y‖ := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB_nonneg : 0 ≤ B := le_trans (le_of_lt hA) hAB
  let v₀ : H := hf.frameEquiv.symm f
  let v_N : H := projFrameApprox hP hf f
  let S : H →L[ℝ] H := hf.isBesselFamily.frameCLM
  have horth : ∀ u ∈ LinearMap.range P.toLinearMap, ⟪S (v₀ - v_N), u⟫_ℝ = 0 := by
    intro u hu
    rw [map_sub, inner_sub_left, hf.frameCLM_frameEquiv_symm f,
      inner_frameCLM_projFrameApprox_eq hP hf f hu, sub_self]
  have hw_mem : y - v_N ∈ LinearMap.range P.toLinearMap :=
    Submodule.sub_mem _ hy (projFrameApprox_mem_range hP hf f)
  have hgal : ⟪S (v₀ - v_N), v₀ - v_N⟫_ℝ = ⟪S (v₀ - v_N), v₀ - y⟫_ℝ := by
    have hsplit : v₀ - v_N = (v₀ - y) + (y - v_N) := by abel
    calc ⟪S (v₀ - v_N), v₀ - v_N⟫_ℝ
        = ⟪S (v₀ - v_N), (v₀ - y) + (y - v_N)⟫_ℝ := by rw [← hsplit]
      _ = ⟪S (v₀ - v_N), v₀ - y⟫_ℝ + ⟪S (v₀ - v_N), y - v_N⟫_ℝ := inner_add_right _ _ _
      _ = ⟪S (v₀ - v_N), v₀ - y⟫_ℝ := by rw [horth (y - v_N) hw_mem, add_zero]
  have hS_norm : ∀ x : H, ‖S x‖ ≤ B * ‖x‖ := by
    intro x
    have hpos : ∀ z : H, 0 ≤ ⟪S z, z⟫_ℝ := fun z ↦
      le_trans (mul_nonneg (le_of_lt hA) (sq_nonneg ‖z‖))
        (frame_inner_eq_tsum_and_bounds hf z).1
    have hub : ∀ z : H, ⟪S z, z⟫_ℝ ≤ B * ‖z‖ ^ 2 := fun z ↦ by
      obtain ⟨_, h1, h2, h3⟩ := frame_inner_eq_tsum_and_bounds hf z
      linarith
    have hcs := norm_apply_sq_le_of_isSelfAdjoint_nonneg
      (isSelfAdjoint_frameCLM hf.isBesselFamily) hpos hub x
    have hsq : ‖S x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
      have hx_ub := hub x
      have hmul := mul_le_mul_of_nonneg_left hx_ub hB_nonneg
      linarith [show B * (B * ‖x‖ ^ 2) = (B * ‖x‖) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB_nonneg (norm_nonneg _))).mp hsq
  have hlow : A * ‖v₀ - v_N‖ ^ 2 ≤ ⟪S (v₀ - v_N), v₀ - v_N⟫_ℝ :=
    (frame_inner_eq_tsum_and_bounds hf (v₀ - v_N)).1
  have hup : ⟪S (v₀ - v_N), v₀ - y⟫_ℝ ≤ (B * ‖v₀ - v_N‖) * ‖v₀ - y‖ := by
    calc ⟪S (v₀ - v_N), v₀ - y⟫_ℝ
        ≤ ‖S (v₀ - v_N)‖ * ‖v₀ - y‖ := real_inner_le_norm _ _
      _ ≤ (B * ‖v₀ - v_N‖) * ‖v₀ - y‖ :=
          mul_le_mul_of_nonneg_right (hS_norm (v₀ - v_N)) (norm_nonneg _)
  have hquad : A * ‖v₀ - v_N‖ ^ 2 ≤ (B * ‖v₀ - v_N‖) * ‖v₀ - y‖ := by linarith
  by_cases herr : v₀ - v_N = 0
  · change ‖v₀ - v_N‖ ≤ (B / A) * ‖v₀ - y‖
    rw [herr, norm_zero]
    exact mul_nonneg (div_nonneg hB_nonneg (le_of_lt hA)) (norm_nonneg _)
  · have herr_pos : 0 < ‖v₀ - v_N‖ := norm_pos_iff.mpr herr
    have hlin : A * ‖v₀ - v_N‖ ≤ B * ‖v₀ - y‖ := by
      have hmul : (A * ‖v₀ - v_N‖) * ‖v₀ - v_N‖ ≤ (B * ‖v₀ - y‖) * ‖v₀ - v_N‖ := by
        linarith [show (A * ‖v₀ - v_N‖) * ‖v₀ - v_N‖ = A * ‖v₀ - v_N‖ ^ 2 by ring,
          show (B * ‖v₀ - y‖) * ‖v₀ - v_N‖ = (B * ‖v₀ - v_N‖) * ‖v₀ - y‖ by ring]
      exact le_of_mul_le_mul_right hmul herr_pos
    change ‖v₀ - v_N‖ ≤ (B / A) * ‖v₀ - y‖
    have hdiv := div_le_div_of_nonneg_right hlin (le_of_lt hA)
    have hcancel : (A * ‖v₀ - v_N‖) / A = ‖v₀ - v_N‖ := mul_div_cancel_left₀ _ hA.ne'
    have hassoc : (B * ‖v₀ - y‖) / A = (B / A) * ‖v₀ - y‖ := mul_div_right_comm B _ A
    linarith

/-- Lemma 4.4 (`\label{l:new}`, `\eqref{dC}`, infimum formulation):
`‖v - v_N‖ ≤ (B / A) * sInf {‖u - v‖ | u ∈ LinearMap.range P.toLinearMap}`. -/
theorem cea_frame_error_le_sInf {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) :
    ‖hf.frameEquiv.symm f - projFrameApprox hP hf f‖ ≤
      (B / A) * sInf ((fun u ↦ ‖u - hf.frameEquiv.symm f‖) ''
        (LinearMap.range P.toLinearMap : Set H)) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB_pos : 0 < B := lt_of_lt_of_le hA hAB
  have hc_pos : 0 < B / A := div_pos hB_pos hA
  let E : Set ℝ :=
    (fun u ↦ ‖u - hf.frameEquiv.symm f‖) '' (LinearMap.range P.toLinearMap : Set H)
  have hE_ne : E.Nonempty := ⟨‖0 - hf.frameEquiv.symm f‖, ⟨0, Submodule.zero_mem _, rfl⟩⟩
  have hinf : (B / A)⁻¹ * ‖hf.frameEquiv.symm f - projFrameApprox hP hf f‖ ≤ sInf E := by
    refine le_csInf hE_ne ?_
    rintro _ ⟨u, hu, rfl⟩
    have hcea : ‖hf.frameEquiv.symm f - projFrameApprox hP hf f‖ ≤
        (B / A) * ‖u - hf.frameEquiv.symm f‖ := by
      simpa only [norm_sub_rev (hf.frameEquiv.symm f) u] using cea_frame_error_le hP hf f hu
    have hmul := mul_le_mul_of_nonneg_left hcea (inv_nonneg.mpr hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
  have hmul := mul_le_mul_of_nonneg_left hinf hc_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Theorem 4.1 (`\label{V2}`, `\eqref{projf}`, density formulation): for a nested increasing
sequence of orthogonal projections `P : ℕ → H →L[ℝ] H` whose ranges have dense union in `H`, the
projected frame approximants `v_N = projFrameApprox (hP N) hf f` converge in norm to
`v = hf.frameEquiv.symm f` for every `f : H`. -/
theorem projFrameApprox_tendsto {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : ℕ → H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : ∀ N, IsStarProjection (P N))
    (hmono : ∀ N, LinearMap.range (P N).toLinearMap ≤ LinearMap.range (P (N + 1)).toLinearMap)
    (hdense : (⨆ N, LinearMap.range (P N).toLinearMap).topologicalClosure = ⊤)
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    Tendsto (fun N ↦ projFrameApprox (hP N) hf f) atTop (nhds (hf.frameEquiv.symm f)) ∧
      Tendsto (fun N ↦ ‖projFrameApprox (hP N) hf f - hf.frameEquiv.symm f‖) atTop (nhds 0) := by
  have hPv₀ : Tendsto (fun N ↦ ‖P N (hf.frameEquiv.symm f) - hf.frameEquiv.symm f‖)
      atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (starProjection_tendsto_id_of_iSup_range_eq_top P hP hmono hdense (hf.frameEquiv.symm f))
  have hbound : ∀ N : ℕ,
      ‖projFrameApprox (hP N) hf f - hf.frameEquiv.symm f‖ ≤
        (B / A) * ‖P N (hf.frameEquiv.symm f) - hf.frameEquiv.symm f‖ := by
    intro N
    have hcea := cea_frame_error_le (hP N) hf f (⟨hf.frameEquiv.symm f, rfl⟩ :
      P N (hf.frameEquiv.symm f) ∈ LinearMap.range (P N).toLinearMap)
    rw [norm_sub_rev (hf.frameEquiv.symm f) (projFrameApprox (hP N) hf f),
      norm_sub_rev (hf.frameEquiv.symm f) (P N (hf.frameEquiv.symm f))] at hcea
    exact hcea
  have hupper : Tendsto
      (fun N ↦ (B / A) * ‖P N (hf.frameEquiv.symm f) - hf.frameEquiv.symm f‖) atTop (nhds 0) := by
    simpa only [mul_zero] using hPv₀.const_mul (B / A)
  have hnorm_tendsto : Tendsto (fun N ↦ ‖projFrameApprox (hP N) hf f - hf.frameEquiv.symm f‖)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun N ↦ norm_nonneg _) hbound
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto, hnorm_tendsto⟩

/-- Theorem 4.1 (`\label{V2}`, `\eqref{projf}`, literal union formulation): if the union of
the ranges of the nested orthogonal projections `P N` equals `Set.univ`, then
`projFrameApprox (hP N) hf f → hf.frameEquiv.symm f` in norm for every `f : H`. -/
theorem projFrameApprox_tendsto_of_iUnion_range_eq_univ {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : ℕ → H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : ∀ N, IsStarProjection (P N))
    (hmono : ∀ N, LinearMap.range (P N).toLinearMap ≤ LinearMap.range (P (N + 1)).toLinearMap)
    (hunion : (⋃ N, (LinearMap.range (P N).toLinearMap : Set H)) = Set.univ)
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    Tendsto (fun N ↦ projFrameApprox (hP N) hf f) atTop (nhds (hf.frameEquiv.symm f)) ∧
      Tendsto (fun N ↦ ‖projFrameApprox (hP N) hf f - hf.frameEquiv.symm f‖) atTop (nhds 0) :=
  projFrameApprox_tendsto hP hmono
    (iSup_range_topologicalClosure_eq_top_of_iUnion_eq_univ P hunion) hf f

/-- Frame-coefficient convergence (Section 4.1, lines 778–780): for every `f : H` and `j : J`,
the approximate frame coefficients `⟪projFrameApprox (hP N) hf f, v j⟫_ℝ` converge to the
exact frame coefficient `frameCoeff hf f j = ⟪f, S⁻¹ (v j)⟫_ℝ`. -/
theorem projFrameApprox_frameCoeff_tendsto {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : ℕ → H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : ∀ N, IsStarProjection (P N))
    (hmono : ∀ N, LinearMap.range (P N).toLinearMap ≤ LinearMap.range (P (N + 1)).toLinearMap)
    (hdense : (⨆ N, LinearMap.range (P N).toLinearMap).topologicalClosure = ⊤)
    (hf : IsHilbertFrame ℝ v A B) (f : H) (j : J) :
    Tendsto (fun N ↦ ⟪projFrameApprox (hP N) hf f, v j⟫_ℝ) atTop (nhds (frameCoeff hf f j)) := by
  have hconv := (projFrameApprox_tendsto hP hmono hdense hf f).1
  have hlim : ⟪hf.frameEquiv.symm f, v j⟫_ℝ = frameCoeff hf f j := by
    let u : H := hf.frameEquiv.symm f
    let w : H := hf.frameEquiv.symm (v j)
    have hu : hf.isBesselFamily.frameCLM u = f := hf.frameCLM_frameEquiv_symm f
    have hw : hf.isBesselFamily.frameCLM w = v j := hf.frameCLM_frameEquiv_symm (v j)
    rw [frameCoeff_eq]
    change ⟪u, v j⟫_ℝ = ⟪f, w⟫_ℝ
    rw [← hw, ← hu]
    exact (isSelfAdjoint_inner_symm (isSelfAdjoint_frameCLM hf.isBesselFamily) u w).symm
  rw [← hlim]
  exact hconv.inner tendsto_const_nhds

end ProjectedFrameInversion

end Papers.arxiv_2212_01102
