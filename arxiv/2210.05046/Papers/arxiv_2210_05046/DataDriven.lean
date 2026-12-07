module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v2), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05046.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Data-Driven Feedback Linearization and Single-Step Least-Squares Recovery

This module formalizes the inverse control parameterization, orthogonal Brunovsky decomposition,
closed-form Moore–Penrose least-squares estimators, and exact recovery under complete dictionaries
for `arXiv:2210.05046v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05046.invCtrl_roundTrip_control`,
  `Papers.arxiv_2210_05046.recCtrl_roundTrip_control_iff`,
  `Papers.arxiv_2210_05046.ioflCost_eq_orthProj_add_leastSquares`: inverse control round-trip
  identities and orthogonal Brunovsky decomposition of the input-output least-squares cost.
* `Papers.arxiv_2210_05046.singleStepIOFLG`, `Papers.arxiv_2210_05046.singleStepIOFLJ`,
  `Papers.arxiv_2210_05046.singleStepFullStateG`,
  `Papers.arxiv_2210_05046.singleStepFullStateJ`,
  `Papers.arxiv_2210_05046.ioflCost_singleStepIOFL_le`,
  `Papers.arxiv_2210_05046.existsUnique_ioflCost_minimizer_minNorm`,
  `Papers.arxiv_2210_05046.fullStateDerivCost_singleStepFullState_le`,
  `Papers.arxiv_2210_05046.existsUnique_fullStateDerivCost_minimizer_minNorm`,
  `Papers.arxiv_2210_05046.fullStateFiniteDiffCost_zero_at_zero`: global and
  unique minimum-norm Euclidean least-squares optimality of the single-step Moore–Penrose
  estimators for input-output and fixed-`K` full-state feedback linearization, and trivial zero
  minimum under unconstrained joint `(K, G, J)` minimization.
* `Papers.arxiv_2210_05046.obsDerivDict`,
  `Papers.arxiv_2210_05046.obsDerivDict_mulVec_eq_stateTransform`,
  `Papers.arxiv_2210_05046.exact_recovery_singleStepIOFL`,
  `Papers.arxiv_2210_05046.exact_recovery_singleStepFullState`,
  `Papers.arxiv_2210_05046.exact_recovery_singleStepFullState_witness`: dictionary of iterated Lie
  derivatives and exact recovery of true feedback parameters under complete dictionaries and
  persistent excitation.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v2`):
  - Subsection III-B (Eqs. (4)–(5), lines 861–952): `invCtrl_roundTrip_control`,
    `recCtrl_roundTrip_control_iff`, `ioflCost_eq_orthProj_add_leastSquares`, `obsDerivDict`,
    `obsDerivDict_mulVec_eq_stateTransform`.
  - Subsection III-B.2 & Appendix B (Theorem 3.2, Eqs. (6)–(7), lines 992–1058, 1375–1383):
    `singleStepIOFLG`, `singleStepIOFLJ`, `singleStepFullStateG`, `singleStepFullStateJ`,
    `ioflCost_singleStepIOFL_le`, `existsUnique_ioflCost_minimizer_minNorm`,
    `fullStateDerivCost_singleStepFullState_le`,
    `existsUnique_fullStateDerivCost_minimizer_minNorm`, `exact_recovery_singleStepIOFL`,
    `exact_recovery_singleStepFullState`.

## Formalization notes

* Subsection III-B prose after Eq. (4) (line 925): setting `K = 0` and `G = 0` with an
  arbitrary nonzero `J` does not minimize the objective when `(J ⬝ᵥ γ(x_t)) u_t ≠ 0`, while the
  unconstrained joint minimum over `(K, G, J)` is `0` at `(0, 0, 0)`; see
  `fullStateFiniteDiffCost_zero_at_zero`, `fullStateFiniteDiffCost_zero_KG_eq`,
  `fullStateFiniteDiffCost_pos_of_exists_mul_ne_zero`,
  `fullStateFiniteDiffCost_pos_of_zero_KG_nonzero_J`, `exact_recovery_singleStepFullState_witness`,
  and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_05046

open Set Matrix

/-! ### 1. Inverse control parameterization and orthogonal Brunovsky decomposition -/

section InverseControlAndDecomposition

/-- When `β x ≠ 0`, the inverse control law `v = invCtrlZeta α β x + invCtrlEta β x * u`
recovers the forward control law `u = α x + β x * v`. -/
theorem invCtrl_roundTrip_control {X₀ : Type*} {α β : X₀ → ℝ} {x : X₀} {u v : ℝ}
    (hβ : β x ≠ 0) (hv : v = invCtrlZeta α β x + invCtrlEta β x * u) :
    u = α x + β x * v := by
  rw [invCtrlZeta_apply, invCtrlEta_apply] at hv
  have hmul : β x * v = -α x + u := by rw [hv]; field_simp [hβ]
  linarith

/-- Equivalence between the inverse control relation `v = ζ(x) + η(x) u` defined from `(α, β)`
and the forward control relation `u = α(x) + β(x) v` whenever `β x ≠ 0`. -/
theorem invCtrl_roundTrip_control_iff {X₀ : Type*} {α β : X₀ → ℝ} {x : X₀} {u v : ℝ}
    (hβ : β x ≠ 0) :
    v = invCtrlZeta α β x + invCtrlEta β x * u ↔ u = α x + β x * v := by
  refine ⟨invCtrl_roundTrip_control hβ, fun hu ↦ ?_⟩
  rw [invCtrlZeta_apply, invCtrlEta_apply, hu]
  field_simp [hβ]; ring

/-- Exact round-trip recovery of `ζ(x)` from `(recCtrlAlpha ζ η, recCtrlBeta η)` when
`η x ≠ 0`. -/
theorem invCtrlZeta_recCtrl {X₀ : Type*} {ζ η : X₀ → ℝ} {x : X₀} (hη : η x ≠ 0) :
    invCtrlZeta (recCtrlAlpha ζ η) (recCtrlBeta η) x = ζ x := by
  simp [div_eq_mul_inv, hη]

/-- Exact round-trip recovery of `η(x)` from `recCtrlBeta η`. -/
theorem invCtrlEta_recCtrl {X₀ : Type*} (η : X₀ → ℝ) (x : X₀) :
    invCtrlEta (recCtrlBeta η) x = η x := by simp

/-- When `η x ≠ 0`, the recovered control parameterization
`u = recCtrlAlpha ζ η x + recCtrlBeta η x * v` is equivalent to `v = ζ x + η x * u`. -/
theorem recCtrl_roundTrip_control_iff {X₀ : Type*} {ζ η : X₀ → ℝ} {x : X₀} {u v : ℝ}
    (hη : η x ≠ 0) :
    u = recCtrlAlpha ζ η x + recCtrlBeta η x * v ↔ v = ζ x + η x * u := by
  rw [recCtrlAlpha_apply, recCtrlBeta_apply]
  constructor <;> intro h
  · have hmul : η x * u = -ζ x + v := by rw [h]; field_simp [hη]
    linarith
  · rw [h]; field_simp [hη]; ring

private lemma brunovskyB_transpose_mul_apply {r N : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin N) ℝ) (t : Fin N) :
    ((brunovskyB r)ᵀ * M) 0 t = M ⟨r - 1, by omega⟩ t := by
  let iLast : Fin r := ⟨r - 1, by omega⟩
  have hiLast : (iLast : ℕ) = r - 1 := rfl
  change ((brunovskyB r)ᵀ * M) 0 t = M iLast t
  rw [Matrix.mul_apply, Finset.sum_eq_single iLast]
  · have hlast : (iLast : ℕ) + 1 = r := by rw [hiLast]; omega
    simp [Matrix.transpose_apply, brunovskyB_apply, hlast]
  · intro i _ hne
    have hval : (i : ℕ) + 1 ≠ r := fun heq ↦ hne (Fin.ext (by rw [hiLast]; omega))
    simp [Matrix.transpose_apply, brunovskyB_apply, hval]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

private lemma ioflRegressor_transpose_toEuclideanLin_apply {k N : ℕ}
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (G J : Fin k → ℝ) (t : Fin N) :
    ((ioflRegressor Θ Γ u)ᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim G J))) t =
      G ⬝ᵥ (fun i ↦ Θ i t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t := by
  change ((ioflRegressor Θ Γ u)ᵀ *ᵥ Sum.elim G J) t = _
  simp only [mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ioflRegressor_inl, ioflRegressor_inr, Finset.sum_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- For `1 ≤ r`, the input-output feedback linearization objective splits orthogonally into a
parameter-independent kinematic residual on the first `r - 1` Brunovsky rows plus the squared
Euclidean least-squares residual for `(G, J)` on the `r`-th row. -/
theorem ioflCost_eq_orthProj_add_leastSquares {r k N : ℕ} (hr : 1 ≤ r)
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (G J : Fin k → ℝ) :
    ioflCost Z dZ Θ Γ u G J =
      (∑ t : Fin N, ∑ i : Fin r,
        if (i : ℕ) + 1 = r then 0 else (dZ i t - (brunovskyA r *ᵥ fun j ↦ Z j t) i) ^ 2) +
      ‖(ioflRegressor Θ Γ u)ᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim G J)) -
        WithLp.toLp 2 (fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t)‖ ^ 2 := by
  have hnorm :
      ‖(ioflRegressor Θ Γ u)ᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim G J)) -
          WithLp.toLp 2 (fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t)‖ ^ 2 =
        ∑ t : Fin N,
          (dZ ⟨r - 1, by omega⟩ t - (brunovskyA r *ᵥ fun j ↦ Z j t) ⟨r - 1, by omega⟩ -
            (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2 := by
    have hsub :
        (ioflRegressor Θ Γ u)ᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim G J)) -
          WithLp.toLp 2 (fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t) =
        WithLp.toLp 2 (fun t ↦
          ((ioflRegressor Θ Γ u)ᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim G J))) t -
            ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t) := rfl
    rw [hsub, euclideanSpace_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ioflRegressor_transpose_toEuclideanLin_apply, brunovskyB_transpose_mul_apply hr,
      Matrix.sub_apply]
    have hmul : (brunovskyA r * Z) ⟨r - 1, by omega⟩ t =
        (brunovskyA r *ᵥ fun j ↦ Z j t) ⟨r - 1, by omega⟩ := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hmul]
    ring
  rw [ioflCost_apply, hnorm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let iLast : Fin r := ⟨r - 1, by omega⟩
  have hiLast : (iLast : ℕ) = r - 1 := rfl
  have hsplit : ∀ f : Fin r → ℝ,
      ∑ i : Fin r, f i = (∑ i : Fin r, if (i : ℕ) + 1 = r then 0 else f i) + f iLast := by
    intro f
    have hlast : f iLast = ∑ i : Fin r, if (i : ℕ) + 1 = r then f i else 0 := by
      rw [Finset.sum_eq_single iLast]
      · have hi : (iLast : ℕ) + 1 = r := by rw [hiLast]; omega
        simp [hi]
      · intro i _ hne
        have hval : (i : ℕ) + 1 ≠ r := fun heq ↦ hne (Fin.ext (by rw [hiLast]; omega))
        simp [hval]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    rw [hlast, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · split_ifs with hi
    · rfl
    · simp [brunovskyBVec_apply, hi]
  · have hi : (iLast : ℕ) + 1 = r := by rw [hiLast]; omega
    simp [iLast, brunovskyBVec_apply, hi]

end InverseControlAndDecomposition

/-! ### 2. Single-step Moore–Penrose optimality and finite-difference counterexample -/

section SingleStepOptimality

/-- First `k`-block `G` extracted from `singleStepIOFL Z dZ Θ Γ u`. -/
noncomputable def singleStepIOFLG {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) : Fin k → ℝ :=
  fun i ↦ singleStepIOFL Z dZ Θ Γ u 0 (Sum.inl i)

theorem singleStepIOFLG_def {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    singleStepIOFLG Z dZ Θ Γ u = fun i ↦ singleStepIOFL Z dZ Θ Γ u 0 (Sum.inl i) := by rfl

@[simp, grind =]
theorem singleStepIOFLG_apply {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (i : Fin k) :
    singleStepIOFLG Z dZ Θ Γ u i = singleStepIOFL Z dZ Θ Γ u 0 (Sum.inl i) := by rfl

/-- Second `k`-block `J` extracted from `singleStepIOFL Z dZ Θ Γ u`. -/
noncomputable def singleStepIOFLJ {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) : Fin k → ℝ :=
  fun j ↦ singleStepIOFL Z dZ Θ Γ u 0 (Sum.inr j)

theorem singleStepIOFLJ_def {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    singleStepIOFLJ Z dZ Θ Γ u = fun j ↦ singleStepIOFL Z dZ Θ Γ u 0 (Sum.inr j) := by rfl

@[simp, grind =]
theorem singleStepIOFLJ_apply {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (j : Fin k) :
    singleStepIOFLJ Z dZ Θ Γ u j = singleStepIOFL Z dZ Θ Γ u 0 (Sum.inr j) := by rfl

/-- First `k`-block `G` extracted from `singleStepFullState D dD K Θ Γ u`. -/
noncomputable def singleStepFullStateG {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) : Fin k → ℝ :=
  fun i ↦ singleStepFullState D dD K Θ Γ u 0 (Sum.inl i)

theorem singleStepFullStateG_def {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    singleStepFullStateG D dD K Θ Γ u =
      fun i ↦ singleStepFullState D dD K Θ Γ u 0 (Sum.inl i) := by rfl

@[simp, grind =]
theorem singleStepFullStateG_apply {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (i : Fin k) :
    singleStepFullStateG D dD K Θ Γ u i =
      singleStepFullState D dD K Θ Γ u 0 (Sum.inl i) := by rfl

/-- Second `k`-block `J` extracted from `singleStepFullState D dD K Θ Γ u`. -/
noncomputable def singleStepFullStateJ {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) : Fin k → ℝ :=
  fun j ↦ singleStepFullState D dD K Θ Γ u 0 (Sum.inr j)

theorem singleStepFullStateJ_def {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    singleStepFullStateJ D dD K Θ Γ u =
      fun j ↦ singleStepFullState D dD K Θ Γ u 0 (Sum.inr j) := by rfl

@[simp, grind =]
theorem singleStepFullStateJ_apply {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (j : Fin k) :
    singleStepFullStateJ D dD K Θ Γ u j =
      singleStepFullState D dD K Θ Γ u 0 (Sum.inr j) := by rfl

private lemma toLp_sumElim_singleStepIOFL {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    (WithLp.toLp 2 (Sum.elim (singleStepIOFLG Z dZ Θ Γ u) (singleStepIOFLJ Z dZ Θ Γ u)) :
        EuclideanSpace ℝ (Fin k ⊕ Fin k)) =
      (ioflRegressor Θ Γ u)ᵀ.pinv.toEuclideanLin
        (WithLp.toLp 2 fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t) := by
  have htr : (ioflRegressor Θ Γ u)ᵀ.pinv = ((ioflRegressor Θ Γ u).pinv)ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_conjTranspose (ioflRegressor Θ Γ u)
  ext ij
  rw [htr]
  change Sum.elim (singleStepIOFLG Z dZ Θ Γ u) (singleStepIOFLJ Z dZ Θ Γ u) ij =
    (((ioflRegressor Θ Γ u).pinv)ᵀ *ᵥ
      fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t) ij
  have hlhs : Sum.elim (singleStepIOFLG Z dZ Θ Γ u) (singleStepIOFLJ Z dZ Θ Γ u) ij =
      singleStepIOFL Z dZ Θ Γ u 0 ij := by cases ij <;> simp
  rw [hlhs, singleStepIOFL_apply]
  simp only [Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For `1 ≤ r`, global minimization of `ioflCost Z dZ Θ Γ u` over `(G, J)` is equivalent to
`Matrix.IsLeastSquaresSol` for `(ioflRegressor Θ Γ u)ᵀ`. -/
theorem ioflCost_le_forall_iff_isLeastSquaresSol {r k N : ℕ} (hr : 1 ≤ r)
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (G J : Fin k → ℝ) :
    (∀ G' J' : Fin k → ℝ, ioflCost Z dZ Θ Γ u G J ≤ ioflCost Z dZ Θ Γ u G' J') ↔
      (ioflRegressor Θ Γ u)ᵀ.IsLeastSquaresSol
        (WithLp.toLp 2 fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t)
        (WithLp.toLp 2 (Sum.elim G J)) := by
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro hmin y
    let Gy : Fin k → ℝ := fun i ↦ y.ofLp (Sum.inl i)
    let Jy : Fin k → ℝ := fun j ↦ y.ofLp (Sum.inr j)
    have hy : WithLp.toLp 2 (Sum.elim Gy Jy) = y := by ext ij; cases ij <;> rfl
    have hle := hmin Gy Jy
    rw [ioflCost_eq_orthProj_add_leastSquares hr Z dZ Θ Γ u G J,
      ioflCost_eq_orthProj_add_leastSquares hr Z dZ Θ Γ u Gy Jy, hy] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · intro hls G' J'
    rw [ioflCost_eq_orthProj_add_leastSquares hr Z dZ Θ Γ u G J,
      ioflCost_eq_orthProj_add_leastSquares hr Z dZ Θ Γ u G' J']
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hls (WithLp.toLp 2 (Sum.elim G' J'))) 2
    linarith

/-- Global least-squares optimality of the single-step Moore–Penrose estimator
`(singleStepIOFLG Z dZ Θ Γ u, singleStepIOFLJ Z dZ Θ Γ u)` for input-output feedback
linearization. -/
theorem ioflCost_singleStepIOFL_le {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (G J : Fin k → ℝ) :
    ioflCost Z dZ Θ Γ u (singleStepIOFLG Z dZ Θ Γ u) (singleStepIOFLJ Z dZ Θ Γ u) ≤
      ioflCost Z dZ Θ Γ u G J := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ioflCost_apply]
  · refine ((ioflCost_le_forall_iff_isLeastSquaresSol hr Z dZ Θ Γ u _ _).mpr ?_) G J
    rw [toLp_sumElim_singleStepIOFL]
    exact Matrix.isLeastSquaresSol_pinv _ _

/-- Exact characterization of `(singleStepIOFLG Z dZ Θ Γ u, singleStepIOFLJ Z dZ Θ Γ u)` as
the minimum-norm global minimizer of `ioflCost Z dZ Θ Γ u`. -/
theorem ioflCost_minimizer_minNorm_iff {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (G₀ J₀ : Fin k → ℝ) :
    ((∀ G J : Fin k → ℝ, ioflCost Z dZ Θ Γ u G₀ J₀ ≤ ioflCost Z dZ Θ Γ u G J) ∧
      ∀ G J : Fin k → ℝ,
        (∀ G' J' : Fin k → ℝ, ioflCost Z dZ Θ Γ u G J ≤ ioflCost Z dZ Θ Γ u G' J') →
        ‖(WithLp.toLp 2 (Sum.elim G₀ J₀) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤
          ‖(WithLp.toLp 2 (Sum.elim G J) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖) ↔
      G₀ = singleStepIOFLG Z dZ Θ Γ u ∧ J₀ = singleStepIOFLJ Z dZ Θ Γ u := by
  have hsum_inj : ∀ {G₁ J₁ G₂ J₂ : Fin k → ℝ},
      (WithLp.toLp 2 (Sum.elim G₁ J₁) : EuclideanSpace ℝ (Fin k ⊕ Fin k)) =
        WithLp.toLp 2 (Sum.elim G₂ J₂) → G₁ = G₂ ∧ J₁ = J₂ := fun h ↦
    ⟨funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v.ofLp (Sum.inl i)) h,
     funext fun j ↦ congrArg (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v.ofLp (Sum.inr j)) h⟩
  have hzero_vec : (WithLp.toLp 2 (Sum.elim (0 : Fin k → ℝ) (0 : Fin k → ℝ)) :
      EuclideanSpace ℝ (Fin k ⊕ Fin k)) = 0 := by ext ij; cases ij <;> rfl
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hG0 : singleStepIOFLG Z dZ Θ Γ u = 0 := by
      ext i; simp [singleStepIOFLG_apply, singleStepIOFL_apply, Matrix.mul_apply]
    have hJ0 : singleStepIOFLJ Z dZ Θ Γ u = 0 := by
      ext j; simp [singleStepIOFLJ_apply, singleStepIOFL_apply, Matrix.mul_apply]
    rw [hG0, hJ0]
    constructor
    · rintro ⟨_, hnorm⟩
      have h0 : ‖(WithLp.toLp 2 (Sum.elim G₀ J₀) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤ 0 := by
        simpa [hzero_vec] using
          hnorm (0 : Fin k → ℝ) (0 : Fin k → ℝ) (fun _ _ ↦ by simp [ioflCost_apply])
      have heq0 : (WithLp.toLp 2 (Sum.elim G₀ J₀) : EuclideanSpace ℝ (Fin k ⊕ Fin k)) =
          WithLp.toLp 2 (Sum.elim (0 : Fin k → ℝ) (0 : Fin k → ℝ)) := by
        rw [hzero_vec]
        exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
      exact hsum_inj heq0
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun _ _ ↦ by simp [ioflCost_apply], fun _ _ _ ↦ ?_⟩
      rw [hzero_vec, norm_zero]; positivity
  · let A := (ioflRegressor Θ Γ u)ᵀ
    let b : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun t ↦ ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z)) 0 t
    obtain ⟨x_star, _, hx_uniq⟩ := Matrix.existsUnique_isLeastSquaresSol_norm_eq A b
    have hx_eq : x_star = A.pinv.toEuclideanLin b :=
      (hx_uniq (A.pinv.toEuclideanLin b)
        ⟨Matrix.isLeastSquaresSol_pinv A b, fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩).symm
    constructor
    · rintro ⟨hmin, hnorm⟩
      have hls₀ : A.IsLeastSquaresSol b (WithLp.toLp 2 (Sum.elim G₀ J₀)) :=
        (ioflCost_le_forall_iff_isLeastSquaresSol hr Z dZ Θ Γ u G₀ J₀).mp hmin
      have hmin₀ : ∀ y : EuclideanSpace ℝ (Fin k ⊕ Fin k), A.IsLeastSquaresSol b y →
          ‖(WithLp.toLp 2 (Sum.elim G₀ J₀) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤ ‖y‖ := by
        intro y hy
        let Gy : Fin k → ℝ := fun i ↦ y.ofLp (Sum.inl i)
        let Jy : Fin k → ℝ := fun j ↦ y.ofLp (Sum.inr j)
        have hy_eq : WithLp.toLp 2 (Sum.elim Gy Jy) = y := by ext ij; cases ij <;> rfl
        rw [← hy_eq]
        exact hnorm Gy Jy
          ((ioflCost_le_forall_iff_isLeastSquaresSol hr Z dZ Θ Γ u Gy Jy).mpr (hy_eq.symm ▸ hy))
      have heq : (WithLp.toLp 2 (Sum.elim G₀ J₀) : EuclideanSpace ℝ (Fin k ⊕ Fin k)) =
          WithLp.toLp 2 (Sum.elim (singleStepIOFLG Z dZ Θ Γ u) (singleStepIOFLJ Z dZ Θ Γ u)) := by
        rw [toLp_sumElim_singleStepIOFL]
        exact (hx_uniq _ ⟨hls₀, hmin₀⟩).trans hx_eq
      exact hsum_inj heq
    · rintro ⟨rfl, rfl⟩
      refine ⟨ioflCost_singleStepIOFL_le Z dZ Θ Γ u, fun G J hGJ ↦ ?_⟩
      rw [toLp_sumElim_singleStepIOFL]
      exact Matrix.norm_pinv_toEuclideanLin_le
        ((ioflCost_le_forall_iff_isLeastSquaresSol hr Z dZ Θ Γ u G J).mp hGJ)

/-- Existence and uniqueness of the minimum-norm global minimizer of `ioflCost Z dZ Θ Γ u`,
attained by `(singleStepIOFLG Z dZ Θ Γ u, singleStepIOFLJ Z dZ Θ Γ u)`. -/
theorem existsUnique_ioflCost_minimizer_minNorm {r k N : ℕ}
    (Z dZ : Matrix (Fin r) (Fin N) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    ∃! GJ : (Fin k → ℝ) × (Fin k → ℝ),
      (∀ G J : Fin k → ℝ, ioflCost Z dZ Θ Γ u GJ.1 GJ.2 ≤ ioflCost Z dZ Θ Γ u G J) ∧
      ∀ G J : Fin k → ℝ,
        (∀ G' J' : Fin k → ℝ, ioflCost Z dZ Θ Γ u G J ≤ ioflCost Z dZ Θ Γ u G' J') →
        ‖(WithLp.toLp 2 (Sum.elim GJ.1 GJ.2) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤
          ‖(WithLp.toLp 2 (Sum.elim G J) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ := by
  refine ⟨(singleStepIOFLG Z dZ Θ Γ u, singleStepIOFLJ Z dZ Θ Γ u),
    (ioflCost_minimizer_minNorm_iff Z dZ Θ Γ u _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨G₀, J₀⟩ hGJ₀
  obtain ⟨rfl, rfl⟩ := (ioflCost_minimizer_minNorm_iff Z dZ Θ Γ u G₀ J₀).mp hGJ₀
  rfl

/-- Fixed-`K` global least-squares optimality of
`(singleStepFullStateG D dD K Θ Γ u, singleStepFullStateJ D dD K Θ Γ u)` for
`fullStateDerivCost D dD Θ Γ u K`. -/
theorem fullStateDerivCost_singleStepFullState_le {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateDerivCost D dD Θ Γ u K
        (singleStepFullStateG D dD K Θ Γ u) (singleStepFullStateJ D dD K Θ Γ u) ≤
      fullStateDerivCost D dD Θ Γ u K G J := by
  rw [fullStateDerivCost_eq_ioflCost, fullStateDerivCost_eq_ioflCost,
    singleStepFullStateG_def, singleStepFullStateJ_def, singleStepFullState_def]
  exact ioflCost_singleStepIOFL_le _ _ Θ Γ u G J

/-- Exact characterization of
`(singleStepFullStateG D dD K Θ Γ u, singleStepFullStateJ D dD K Θ Γ u)` as the minimum-norm
global minimizer of `fullStateDerivCost D dD Θ Γ u K` over `(G, J)`. -/
theorem fullStateDerivCost_minimizer_minNorm_iff {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G₀ J₀ : Fin k → ℝ) :
    ((∀ G J : Fin k → ℝ,
        fullStateDerivCost D dD Θ Γ u K G₀ J₀ ≤ fullStateDerivCost D dD Θ Γ u K G J) ∧
      ∀ G J : Fin k → ℝ,
        (∀ G' J' : Fin k → ℝ,
          fullStateDerivCost D dD Θ Γ u K G J ≤ fullStateDerivCost D dD Θ Γ u K G' J') →
        ‖(WithLp.toLp 2 (Sum.elim G₀ J₀) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤
          ‖(WithLp.toLp 2 (Sum.elim G J) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖) ↔
      G₀ = singleStepFullStateG D dD K Θ Γ u ∧ J₀ = singleStepFullStateJ D dD K Θ Γ u := by
  simp only [fullStateDerivCost_eq_ioflCost, singleStepFullStateG_def,
    singleStepFullStateJ_def, singleStepFullState_def]
  exact ioflCost_minimizer_minNorm_iff _ _ Θ Γ u G₀ J₀

/-- Existence and uniqueness of the minimum-norm global minimizer of
`fullStateDerivCost D dD Θ Γ u K` over `(G, J)` for every fixed `K : Fin M → ℝ`. -/
theorem existsUnique_fullStateDerivCost_minimizer_minNorm {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) :
    ∃! GJ : (Fin k → ℝ) × (Fin k → ℝ),
      (∀ G J : Fin k → ℝ,
        fullStateDerivCost D dD Θ Γ u K GJ.1 GJ.2 ≤ fullStateDerivCost D dD Θ Γ u K G J) ∧
      ∀ G J : Fin k → ℝ,
        (∀ G' J' : Fin k → ℝ,
          fullStateDerivCost D dD Θ Γ u K G J ≤ fullStateDerivCost D dD Θ Γ u K G' J') →
        ‖(WithLp.toLp 2 (Sum.elim GJ.1 GJ.2) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤
          ‖(WithLp.toLp 2 (Sum.elim G J) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ := by
  simp only [fullStateDerivCost_eq_ioflCost]
  exact existsUnique_ioflCost_minimizer_minNorm _ _ Θ Γ u

/-- Fixed-`K` global optimality of the single-step Moore–Penrose estimator specialized to
`fullStateFiniteDiffCost`. -/
theorem fullStateFiniteDiffCost_singleStepFullState_le {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    let D₀ := fun t : Fin N ↦ D t.castSucc
    let dD₀ := fun t : Fin N ↦ τ⁻¹ • (D t.succ - D t.castSucc)
    let Θ := Matrix.of fun j t ↦ θ t j
    let Γ := Matrix.of fun j t ↦ γ t j
    fullStateFiniteDiffCost D τ θ γ u K
        (singleStepFullStateG D₀ dD₀ K Θ Γ u) (singleStepFullStateJ D₀ dD₀ K Θ Γ u) ≤
      fullStateFiniteDiffCost D τ θ γ u K G J := by
  intro D₀ dD₀ Θ Γ
  rw [fullStateFiniteDiffCost_eq_fullStateDerivCost, fullStateFiniteDiffCost_eq_fullStateDerivCost]
  exact fullStateDerivCost_singleStepFullState_le D₀ dD₀ Θ Γ u K G J

/-- Existence and uniqueness of the minimum-norm global minimizer of
`fullStateFiniteDiffCost D τ θ γ u K` over `(G, J)` for every fixed `K : Fin M → ℝ`. -/
theorem existsUnique_fullStateFiniteDiffCost_minimizer_minNorm {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) :
    ∃! GJ : (Fin k → ℝ) × (Fin k → ℝ),
      (∀ G J : Fin k → ℝ,
        fullStateFiniteDiffCost D τ θ γ u K GJ.1 GJ.2 ≤
          fullStateFiniteDiffCost D τ θ γ u K G J) ∧
      ∀ G J : Fin k → ℝ,
        (∀ G' J' : Fin k → ℝ,
          fullStateFiniteDiffCost D τ θ γ u K G J ≤
            fullStateFiniteDiffCost D τ θ γ u K G' J') →
        ‖(WithLp.toLp 2 (Sum.elim GJ.1 GJ.2) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ ≤
          ‖(WithLp.toLp 2 (Sum.elim G J) : EuclideanSpace ℝ (Fin k ⊕ Fin k))‖ := by
  simp only [fullStateFiniteDiffCost_eq_fullStateDerivCost]
  exact existsUnique_fullStateDerivCost_minimizer_minNorm _ _ _ _ u K

/-- At `K = 0` and `G = 0`, for any `1 ≤ r`, any state dictionary sequence `D`, any sampling step
`τ`, and any drift dictionary `θ`, `fullStateFiniteDiffCost` reduces to the squared gain residual
`∑ t, ((J ⬝ᵥ γ t) * u t) ^ 2`. -/
theorem fullStateFiniteDiffCost_zero_KG_eq {r M k N : ℕ} (hr : 1 ≤ r)
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (J : Fin k → ℝ) :
    fullStateFiniteDiffCost D τ θ γ u 0 0 J = ∑ t : Fin N, ((J ⬝ᵥ γ t) * u t) ^ 2 := by
  rw [fullStateFiniteDiffCost_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let iLast : Fin r := ⟨r - 1, by omega⟩
  rw [Finset.sum_eq_single iLast]
  · have hlast : (iLast : ℕ) + 1 = r := by dsimp [iLast]; omega
    simp [mulVec_zero, zero_dotProduct, brunovskyBVec_apply, hlast]
  · intro i _ hne
    have hval : (i : ℕ) + 1 ≠ r := fun heq ↦ hne (Fin.ext (by dsimp [iLast]; omega))
    simp [mulVec_zero, zero_dotProduct, brunovskyBVec_apply, hval]
  · intro habs
    exact absurd (Finset.mem_univ iLast) habs

/-- For any `1 ≤ r`, any state dictionary sequence `D`, any sampling step `τ`, and any drift
dictionary `θ`, setting `K = 0` and `G = 0` yields zero cost at `J = 0` and strictly positive cost
whenever `(J ⬝ᵥ γ t) * u t ≠ 0` at some sample `t`. -/
theorem fullStateFiniteDiffCost_pos_of_exists_mul_ne_zero {r M k N : ℕ} (hr : 1 ≤ r)
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (J : Fin k → ℝ) (ht : ∃ t : Fin N, (J ⬝ᵥ γ t) * u t ≠ 0) :
    fullStateFiniteDiffCost D τ θ γ u 0 0 0 = 0 ∧
      0 < fullStateFiniteDiffCost D τ θ γ u 0 0 J := by
  refine ⟨?_, ?_⟩
  · rw [fullStateFiniteDiffCost_zero_KG_eq hr]
    simp
  · obtain ⟨t₀, ht₀⟩ := ht
    rw [fullStateFiniteDiffCost_zero_KG_eq hr]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero ht₀)
      (Finset.single_le_sum (f := fun t ↦ ((J ⬝ᵥ γ t) * u t) ^ 2)
        (fun t _ ↦ sq_nonneg _) (Finset.mem_univ t₀))

/-- Non-degenerate `r = M = k = N = 2` counterexample showing that setting `K = 0` and `G = 0`
with a nonzero `J` fails to minimize `fullStateFiniteDiffCost` on nonzero dictionaries `D ≠ 0` and
`θ ≠ 0` with positive step `τ = 1 / 10 > 0`. -/
theorem fullStateFiniteDiffCost_pos_of_zero_KG_nonzero_J :
    let D : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Matrix.of ![![1 + (t : ℝ), 2], ![3, 1 - (t : ℝ)]]
    let τ : ℝ := 1 / 10
    let θ : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![-1, 3]]
    let γ : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, -1]]
    let u : Fin 2 → ℝ := ![1, -2]
    let J : Fin 2 → ℝ := ![1, 2]
    D ≠ 0 ∧ θ ≠ 0 ∧ 0 < τ ∧ J ≠ 0 ∧
      fullStateFiniteDiffCost D τ θ γ u 0 0 0 = 0 ∧
      fullStateFiniteDiffCost D τ θ γ u 0 0 0 < fullStateFiniteDiffCost D τ θ γ u 0 0 J := by
  intro D τ θ γ u J
  have hD : D ≠ 0 := fun h ↦ by
    have h00 : D 0 0 0 = 0 := by simp [h]
    norm_num [D] at h00
  have hθ : θ ≠ 0 := fun h ↦ by
    have h00 : θ 0 0 = 0 := by simp [h]
    norm_num [θ] at h00
  have hτ : 0 < τ := by norm_num [τ]
  have hJ : J ≠ 0 := fun h ↦ by
    have h0 : J 0 = 0 := congrFun h 0
    norm_num [J] at h0
  have hex : ∃ t : Fin 2, (J ⬝ᵥ γ t) * u t ≠ 0 := by
    refine ⟨0, ?_⟩
    simp [J, γ, u, dotProduct, Fin.sum_univ_two]
    norm_num
  obtain ⟨h0, hpos⟩ :=
    fullStateFiniteDiffCost_pos_of_exists_mul_ne_zero (by omega) D τ θ γ u J hex
  exact ⟨hD, hθ, hτ, hJ, h0, h0 ▸ hpos⟩

/-- In the unconstrained joint minimization over `(K, G, J)` of `fullStateFiniteDiffCost` (Eq. (4),
`main_2.tex:907-915`), `(0, 0, 0)` always achieves cost `0` and is therefore a global minimizer,
explaining why Theorem 3.2(a) treats `K` as fixed (or constrained nonzero). -/
theorem fullStateFiniteDiffCost_zero_at_zero {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) :
    fullStateFiniteDiffCost D τ θ γ u 0 0 0 = 0 ∧
      ∀ (K : Fin M → ℝ) (G J : Fin k → ℝ),
        fullStateFiniteDiffCost D τ θ γ u 0 0 0 ≤ fullStateFiniteDiffCost D τ θ γ u K G J := by
  have hzero : fullStateFiniteDiffCost D τ θ γ u 0 0 0 = 0 := by
    rw [fullStateFiniteDiffCost_apply]
    simp [mulVec_zero, zero_dotProduct]
  refine ⟨hzero, fun K G J ↦ ?_⟩
  rw [hzero, fullStateFiniteDiffCost_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end SingleStepOptimality

/-! ### 3. Exact model-based recovery under complete dictionaries -/

section CompleteDictionaryRecovery

/-- Dictionary matrix `D(x) : Matrix (Fin r) (Fin M) ℝ` whose `(i, m)` entry is the `i`-th
iterated Lie derivative `(L_f)^i φ_m(x)` of dictionary observable `φ_m` along drift `f`. -/
noncomputable def obsDerivDict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) {M : ℕ} (φ : Fin M → E → ℝ) (x : E) : Matrix (Fin r) (Fin M) ℝ :=
  Matrix.of fun i m ↦ (lieDeriv f)^[(i : ℕ)] (φ m) x

theorem obsDerivDict_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) {M : ℕ} (φ : Fin M → E → ℝ) (x : E) :
    obsDerivDict f r φ x =
      Matrix.of fun (i : Fin r) (m : Fin M) ↦ (lieDeriv f)^[(i : ℕ)] (φ m) x := by rfl

@[simp, grind =]
theorem obsDerivDict_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) {M : ℕ} (φ : Fin M → E → ℝ) (x : E) (i : Fin r) (m : Fin M) :
    obsDerivDict f r φ x i m = (lieDeriv f)^[(i : ℕ)] (φ m) x := by rfl

/-- On an open domain `X` where `f` is `C^{r-1}` and each dictionary function `φ m` is `C^r`,
multiplying `obsDerivDict f r φ x` by `K` yields the exact model-based state transformation
`stateTransform f r (fun y ↦ ∑ m, K m * φ m y) x`. -/
theorem obsDerivDict_mulVec_eq_stateTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : IsOpen X) {f : E → E} {r M : ℕ} {φ : Fin M → E → ℝ}
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f X) (hφ : ∀ m : Fin M, ContDiffOn ℝ (r : ℕ) (φ m) X)
    (K : Fin M → ℝ) {x : E} (hx : x ∈ X) :
    obsDerivDict f r φ x *ᵥ K = stateTransform f r (fun y ↦ ∑ m : Fin M, K m * φ m y) x := by
  let h : E → ℝ := fun y ↦ ∑ m : Fin M, K m * φ m y
  have hh_smooth : ContDiffOn ℝ (r : ℕ) h X :=
    ContDiffOn.sum fun m _ ↦ contDiffOn_const.mul (hφ m)
  have hdom : X.domRestrict h = ∑ m : Fin M, K m • X.domRestrict (φ m) := by
    ext y; simp [h, Set.domRestrict, Finset.sum_apply]
  funext i
  have hf_i : ContDiffOn ℝ ((i : ℕ) - 1 : ℕ) f X := hf.of_le (by norm_cast; omega)
  have hh_i : ContDiffOn ℝ ((i : ℕ) : ℕ) h X := hh_smooth.of_le (by norm_cast; omega)
  have heval := congrFun (koopmanGenOn_pow_restrict_of_contDiffOn f hX hf_i hh_i) ⟨x, hx⟩
  rw [hdom, map_sum] at heval
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Set.domRestrict] at heval
  have hsum_eq :
      (∑ m : Fin M, K m * (((koopmanGenOn f X) ^ (i : ℕ)) (X.domRestrict (φ m))) ⟨x, hx⟩) =
        ∑ m : Fin M, (lieDeriv f)^[(i : ℕ)] (φ m) x * K m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hφ_i : ContDiffOn ℝ ((i : ℕ) : ℕ) (φ m) X := (hφ m).of_le (by norm_cast; omega)
    rw [koopmanGenOn_pow_restrict_of_contDiffOn f hX hf_i hφ_i]
    simp [Set.domRestrict, mul_comm]
  rw [stateTransform_apply, mulVec, dotProduct, ← heval, hsum_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [obsDerivDict_apply]

/-- Under a complete dictionary satisfying the zero-residual Brunovsky data equation and full
row rank (injective `vecMul`, i.e. persistent excitation) of `ioflRegressor Θ Γ u`, the true
parameter pair `(G_star, J_star)` achieves zero least-squares cost and is recovered uniquely
and exactly by `(singleStepIOFLG Z dZ Θ Γ u, singleStepIOFLJ Z dZ Θ Γ u)`. -/
theorem exact_recovery_singleStepIOFL {r k N : ℕ} (hr : 1 ≤ r)
    {Z dZ : Matrix (Fin r) (Fin N) ℝ} {Θ Γ : Matrix (Fin k) (Fin N) ℝ}
    {u : Fin N → ℝ} {G_star J_star : Fin k → ℝ}
    (hdata : dZ - brunovskyA r * Z =
      brunovskyB r * Matrix.of (fun _ t ↦
        G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t))
    (hPE : Function.Injective (ioflRegressor Θ Γ u).vecMul) :
    ioflCost Z dZ Θ Γ u G_star J_star = 0 ∧
      singleStepIOFLG Z dZ Θ Γ u = G_star ∧ singleStepIOFLJ Z dZ Θ Γ u = J_star := by
  have hcost : ioflCost Z dZ Θ Γ u G_star J_star = 0 := by
    rw [ioflCost_apply]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hentry := congrArg (fun M : Matrix (Fin r) (Fin N) ℝ ↦ M i t) hdata
    have hAZ : (brunovskyA r * Z) i t = (brunovskyA r *ᵥ fun j ↦ Z j t) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    simp only [Matrix.sub_apply, hAZ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      ← brunovskyBVec_eq_brunovskyB] at hentry
    rw [sub_eq_zero.mpr hentry, zero_pow two_ne_zero]
  let R := ioflRegressor Θ Γ u
  let W : Matrix (Fin 1) (Fin k ⊕ Fin k) ℝ := Matrix.of fun _ ij ↦ Sum.elim G_star J_star ij
  have hWR : Matrix.of (fun (_ : Fin 1) t ↦
      G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t) = W * R := by
    ext l t; fin_cases l
    simp only [Matrix.of_apply, Matrix.mul_apply, W, R, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, ioflRegressor_inl, ioflRegressor_inr, dotProduct,
      Finset.sum_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hBB : (brunovskyB r)ᵀ * brunovskyB r = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.one_apply_eq]
    let iLast : Fin r := ⟨r - 1, by omega⟩
    have hiLast : (iLast : ℕ) = r - 1 := rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single iLast]
    · have hlast : (iLast : ℕ) + 1 = r := by rw [hiLast]; omega
      simp [Matrix.transpose_apply, brunovskyB_apply, hlast]
    · intro i _ hne
      have hval : (i : ℕ) + 1 ≠ r := fun heq ↦ hne (Fin.ext (by rw [hiLast]; omega))
      simp [Matrix.transpose_apply, brunovskyB_apply, hval]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have hRR : R * R.pinv = 1 := by
    have hunit : IsUnit (R * Rᴴ) :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective R).mpr hPE
    rw [Matrix.pinv_eq_of_vecMul_injective hPE, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)]
  have hsol : singleStepIOFL Z dZ Θ Γ u = W := by
    calc singleStepIOFL Z dZ Θ Γ u
        = (brunovskyB r)ᵀ * (brunovskyB r * (W * R)) * R.pinv := by
            rw [singleStepIOFL_def, hdata, hWR]
      _ = ((brunovskyB r)ᵀ * brunovskyB r) * W * (R * R.pinv) := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hBB, hRR, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hcost, ?_, ?_⟩
  · ext i; simpa [W] using congrArg (fun M ↦ M 0 (Sum.inl i)) hsol
  · ext j; simpa [W] using congrArg (fun M ↦ M 0 (Sum.inr j)) hsol

/-- Exact full-state recovery of `(G_star, J_star)` for fixed `K` under complete dictionaries
and persistent excitation. -/
theorem exact_recovery_singleStepFullState {r M k N : ℕ} (hr : 1 ≤ r)
    {D dD : Fin N → Matrix (Fin r) (Fin M) ℝ} {Θ Γ : Matrix (Fin k) (Fin N) ℝ}
    {u : Fin N → ℝ} {K : Fin M → ℝ} {G_star J_star : Fin k → ℝ}
    (hdata : ∀ t : Fin N,
      dD t *ᵥ K - brunovskyA r *ᵥ (D t *ᵥ K) =
        (G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t) • brunovskyBVec r)
    (hPE : Function.Injective (ioflRegressor Θ Γ u).vecMul) :
    fullStateDerivCost D dD Θ Γ u K G_star J_star = 0 ∧
      singleStepFullStateG D dD K Θ Γ u = G_star ∧ singleStepFullStateJ D dD K Θ Γ u = J_star := by
  let Z : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun i t ↦ (D t *ᵥ K) i
  let dZ : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun i t ↦ (dD t *ᵥ K) i
  have hmat : dZ - brunovskyA r * Z =
      brunovskyB r * Matrix.of (fun _ t ↦
        G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t) := by
    ext i t
    have ht := congrFun (hdata t) i
    have hAZ : (brunovskyA r * Z) i t = (brunovskyA r *ᵥ (D t *ᵥ K)) i := by
      simp [Z, Matrix.mul_apply, mulVec, dotProduct]
    simp only [dZ, Matrix.sub_apply, Matrix.of_apply, hAZ, Matrix.mul_apply, Fin.sum_univ_one,
      ← brunovskyBVec_eq_brunovskyB]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht
    linarith
  rw [fullStateDerivCost_eq_ioflCost, singleStepFullStateG_def, singleStepFullStateJ_def,
    singleStepFullState_def]
  exact exact_recovery_singleStepIOFL hr hmat hPE

/-- Non-degenerate `r = 2, M = 2, k = 2, N = 4` witness satisfying every hypothesis of
`exact_recovery_singleStepFullState` with nonzero `K`, `G_star`, `J_star`, `D`, `Θ`, `Γ`, and
`u`. -/
theorem exact_recovery_singleStepFullState_witness :
    let D : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Θ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    let Γ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1]]
    let u : Fin 4 → ℝ := ![1, 2, -1, 2]
    let K : Fin 2 → ℝ := ![1, -1]
    let G_star : Fin 2 → ℝ := ![2, 3]
    let J_star : Fin 2 → ℝ := ![-1, 4]
    let dD : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of ![![-1, 0], ![G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t, 0]]
    K ≠ 0 ∧ G_star ≠ 0 ∧ J_star ≠ 0 ∧
      (∀ t : Fin 4, dD t *ᵥ K - brunovskyA 2 *ᵥ (D t *ᵥ K) =
        (G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t) • brunovskyBVec 2) ∧
      Function.Injective (ioflRegressor Θ Γ u).vecMul ∧
      fullStateDerivCost D dD Θ Γ u K G_star J_star = 0 ∧
      singleStepFullStateG D dD K Θ Γ u = G_star ∧
      singleStepFullStateJ D dD K Θ Γ u = J_star := by
  intro D Θ Γ u K G_star J_star dD
  have hK : K ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [K] at h0
  have hG : G_star ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [G_star] at h0
  have hJ : J_star ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [J_star] at h0
  have hdata : ∀ t : Fin 4, dD t *ᵥ K - brunovskyA 2 *ᵥ (D t *ᵥ K) =
      (G_star ⬝ᵥ (fun i ↦ Θ i t) + (J_star ⬝ᵥ fun j ↦ Γ j t) * u t) • brunovskyBVec 2 := by
    intro t
    ext i
    fin_cases i
    · simp [dD, D, K, mulVec, dotProduct, brunovskyA_apply, brunovskyBVec_apply]
    · simp [dD, D, K, mulVec, dotProduct, brunovskyA_apply, brunovskyBVec_apply]
  have hPE : Function.Injective (ioflRegressor Θ Γ u).vecMul := by
    intro v₁ v₂ hv
    have heval (t : Fin 4) : (v₁ ᵥ* ioflRegressor Θ Γ u) t = (v₂ ᵥ* ioflRegressor Θ Γ u) t :=
      congrFun hv t
    have h0 : v₁ (Sum.inl 0) = v₂ (Sum.inl 0) := by
      simpa [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Θ, Γ, u] using heval 0
    have h1 : v₁ (Sum.inl 1) = v₂ (Sum.inl 1) := by
      simpa [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Θ, Γ, u] using heval 1
    have h2 : v₁ (Sum.inr 0) = v₂ (Sum.inr 0) := by
      simpa [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Θ, Γ, u] using heval 2
    have h3 : v₁ (Sum.inr 1) = v₂ (Sum.inr 1) := by
      simpa [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Θ, Γ, u] using heval 3
    ext x
    rcases x with i | j
    · fin_cases i
      · exact h0
      · exact h1
    · fin_cases j
      · exact h2
      · exact h3
  obtain ⟨hc, hg, hj⟩ := exact_recovery_singleStepFullState (by decide : 1 ≤ 2) hdata hPE
  exact ⟨hK, hG, hJ, hdata, hPE, hc, hg, hj⟩

end CompleteDictionaryRecovery

end Papers.arxiv_2210_05046
