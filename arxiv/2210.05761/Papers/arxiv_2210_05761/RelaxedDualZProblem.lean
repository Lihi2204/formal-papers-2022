module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.GeneralizedBanachiewiczHodge
public import Papers.arxiv_2210_05761.RelaxedZProblem

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Generalized Dual Z-Problems and Generalized Thomson Minimization

Finite-dimensional generalized dual `Z`-problem `(H, U, J, E, pinv σ)`, `(U ⊕⊥ J) ⊕⊥ E` `2 × 2`
block representation and `σ / σ₁₁`, Moore–Penrose effective-operator duality `(σ⁺)_{*'} = (σ_*)⁺`
with its sharpness witness, the generalized Thomson minimization principle with upper-bound
counterexample and sharp repair under `0 ≤ σ₁₁`, the `0 ≤ σ` corollary, and a singular coupled
non-vacuity witness, formalized under standard Lean axioms.

## Main declarations

* `IsGenDualZSolution`, `IsGenDualEffectiveOp`, `dualRelaxedEffectiveOp`,
  `dualRelaxedEffectiveOp_eq_sub`, `zBlock02Mat`, `zCol02_1`, `zRow1_02`, `ker_zCol02_1`,
  `equivWithLp02_1`, `conj_equivWithLp02_1_eq_blockOp`, `relaxedZSchurComp11`,
  `relaxedZSchurComp11_eq_sub`, `relaxedZSchurComp11_eq_blockOp`.
* `isGenDualZSolution_iff_relaxed`, `exists_genDualZSolution_of_ker_le_ker`,
  `isGenDualEffectiveOp_dualRelaxedEffectiveOp`, `existsUnique_genDualEffectiveOp`,
  `pinv_block02_1_eq_opSchurInv22_iff`, `zBlock02Mat_pinv_eq_pinv_relaxedZSchurComp11`,
  `dualRelaxedEffectiveOp_eq_pinv`, `propEqPseudEffOp`,
  `exists_propEqPseudEffOp_counterexample_ker_schurComp`.
* `starProjection_range_relaxedEffectiveOp`, `isLeast_inner_pinv_relaxedEffectiveOp`,
  `isLeast_re_inner_pinv_relaxedEffectiveOp`, `isSelfAdjoint_and_unique_genThomsonMin`,
  `inner_add_eq_pinv_relaxedEffectiveOp_iff`, `re_inner_add_eq_pinv_relaxedEffectiveOp_iff`,
  `pinv_relaxedEffectiveOp_le_zBlock00_pinv`, `pinv_conj_zBlock00_pinv_nonneg_and_le`,
  `genThomMinPrin_twoSided_bounds`, `exists_genThomMinPrin_upperBound_counterexample`.
* `zBlock22_pinv_nonneg_and_hyps_of_nonneg`, `genThomMinPrin_of_nonneg`,
  `exists_singular_nonneg_genThomMinPrin_witness`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `\label{DefGenDualZProb}` (lines 1276--1300): dual `Z`-problem and `dualRelaxedEffectiveOp`.
* `\label{PropEqPseudEffOpBlockDecompSigma}`--`\label{PropEqPseudEffOp}` (lines 1453--1586):
  `(U ⊕⊥ J) ⊕⊥ E` blocks, `relaxedZSchurComp11`, `propEqPseudEffOp`, and `Fin 2` witness.
* `\label{ThmGenThomMinPrin}` and PSD corollary (lines 1603--1654): generalized Thomson principle,
  bounds, `genThomMinPrin_of_nonneg`, and `Fin 3`/`Fin 4` witnesses.

## Formalization Notes

* `\label{ThmGenThomMinPrin}` (`\label{ThmGenThomMinPrinUpperAndLowerBounds1}`, `aipsamp.tex`,
  line 1626) states `σ_* ≤ σ₀₀` under `(σ⁺)₂₂ ≥ 0`, `(a)`--`(e)`, and `σ_* ≥ 0` without assuming
  `σ₁₁ ≥ 0`. On `EuclideanSpace ℝ (Fin 3)` with `U = span {e₀}`, `E = span {e₁}`, `J = span {e₂}`
  and `σ = [[0, 1, 0], [1, -1, 0], [0, 0, 1]]`, `exists_genThomMinPrin_upperBound_counterexample`
  shows all stated hypotheses hold with `σ_* = 1 ≥ 0` and `σ₀₀ = 0`, so `¬ (σ_* ≤ σ₀₀)`.
  `0 ≤ [Γ_{ran σ_*} (σ⁺)₀₀ Γ_{ran σ_*}]⁺ ≤ σ_*` holds unconditionally
  (`pinv_conj_zBlock00_pinv_nonneg_and_le`), adding `0 ≤ σ₁₁` gives the sharp repair
  (`genThomMinPrin_twoSided_bounds`), and in `genThomMinPrin_of_nonneg` (`0 ≤ σ`, lines 1641--1654)
  `0 ≤ σ₁₁` holds automatically.
-/

public section
noncomputable section

open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule

section BlockBridge02_1
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {U E J : Submodule 𝕜 H}

private lemma orthoTo_swap23 (hH : IsOrthogonalTriple U E J) :
    hH.swap23.orthoTo₀ = hH.orthoTo₀ ∧ hH.swap23.orthoTo₁ = hH.orthoTo₂ ∧
      hH.swap23.orthoTo₂ = hH.orthoTo₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    simp [IsOrthogonalTriple.orthoProj₀_def, IsOrthogonalTriple.orthoProj₁_def,
      IsOrthogonalTriple.orthoProj₂_def]

private lemma zBlocks_swap23 (hH : IsOrthogonalTriple U E J) (T : H →L[𝕜] H) :
    zBlock00 hH.swap23 T = zBlock00 hH T ∧ zBlock01 hH.swap23 T = zBlock02 hH T ∧
      zBlock10 hH.swap23 T = zBlock20 hH T ∧ zBlock11 hH.swap23 T = zBlock22 hH T ∧
      zBlock20 hH.swap23 T = zBlock10 hH T ∧ zBlock21 hH.swap23 T = zBlock12 hH T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [IsOrthogonalTriple.orthoProj₀_def, IsOrthogonalTriple.orthoProj₁_def,
      IsOrthogonalTriple.orthoProj₂_def]

/-! ### Section 1: `(U ⊕⊥ J) ⊕⊥ E` Block Representation -/

/-- The `2 × 2` block operator `[[σ₀₀, σ₀₂], [σ₂₀, σ₂₂]]` on `WithLp 2 (↥U × ↥J)`. -/
def zBlock02Mat (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    WithLp 2 (↥U × ↥J) →L[𝕜] WithLp 2 (↥U × ↥J) :=
  blockOp (zBlock00 hH σ) (zBlock02 hH σ) (zBlock20 hH σ) (zBlock22 hH σ)

theorem zBlock02Mat_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock02Mat hH σ = blockOp (zBlock00 hH σ) (zBlock02 hH σ) (zBlock20 hH σ) (zBlock22 hH σ) := by
  rw [zBlock02Mat]

@[simp, grind =] theorem zBlock02Mat_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (p : WithLp 2 (↥U × ↥J)) :
    zBlock02Mat hH σ p = WithLp.toLp 2 (zBlock00 hH σ p.fst + zBlock02 hH σ p.snd,
      zBlock20 hH σ p.fst + zBlock22 hH σ p.snd) := by rw [zBlock02Mat_def, blockOp_apply]

private lemma zBlockUpperLeft_swap23_eq (hH : IsOrthogonalTriple U E J) (T : H →L[𝕜] H) :
    zBlockUpperLeft hH.swap23 T = zBlock02Mat hH T := by
  obtain ⟨h00, h01, h10, h11, _, _⟩ := zBlocks_swap23 hH T
  rw [zBlockUpperLeft_def, zBlock02Mat_def, h00, h01, h10, h11]

/-- Off-diagonal column operator `[σ₀₁; σ₂₁] : ↥E →L[𝕜] WithLp 2 (↥U × ↥J)`. -/
def zCol02_1 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥E →L[𝕜] WithLp 2 (↥U × ↥J) :=
  WithLp.inlL 2 𝕜 ↥U ↥J ∘L zBlock01 hH σ + WithLp.inrL 2 𝕜 ↥U ↥J ∘L zBlock21 hH σ

theorem zCol02_1_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zCol02_1 hH σ =
      WithLp.inlL 2 𝕜 ↥U ↥J ∘L zBlock01 hH σ + WithLp.inrL 2 𝕜 ↥U ↥J ∘L zBlock21 hH σ := by
  rw [zCol02_1]

@[simp, grind =] theorem zCol02_1_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (e : ↥E) :
    zCol02_1 hH σ e = WithLp.toLp 2 (zBlock01 hH σ e, zBlock21 hH σ e) := by
  rw [zCol02_1_def]; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

/-- Kernel identity `ker [σ₀₁; σ₂₁] = ker σ₀₁ ⊓ ker σ₂₁`. -/
theorem ker_zCol02_1 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    LinearMap.ker (zCol02_1 hH σ).toLinearMap =
      LinearMap.ker (zBlock01 hH σ).toLinearMap ⊓ LinearMap.ker (zBlock21 hH σ).toLinearMap := by
  ext e; simp only [LinearMap.mem_ker, Submodule.mem_inf, coe_coe, zCol02_1_apply]
  exact ⟨fun h ↦ Prod.mk.inj (congrArg WithLp.ofLp h),
    fun ⟨h1, h2⟩ ↦ WithLp.ofLp_injective 2 (Prod.ext h1 h2)⟩

/-- Kernel inclusion `ker σ₁₁ ≤ ker [σ₀₁; σ₂₁]` implies `ker σ₁₁ ≤ ker σ₀₁`. -/
theorem ker_zBlock11_le_ker_zBlock01_of_ker_le_zCol02_1 (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H}
    (hb : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap) :
    LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zBlock01 hH σ).toLinearMap := by
  rw [ker_zCol02_1] at hb; exact hb.trans inf_le_left

/-- Off-diagonal row operator `[σ₁₀, σ₁₂] : WithLp 2 (↥U × ↥J) →L[𝕜] ↥E`. -/
def zRow1_02 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : WithLp 2 (↥U × ↥J) →L[𝕜] ↥E :=
  zBlock10 hH σ ∘L WithLp.fstL 2 𝕜 ↥U ↥J + zBlock12 hH σ ∘L WithLp.sndL 2 𝕜 ↥U ↥J

theorem zRow1_02_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zRow1_02 hH σ =
      zBlock10 hH σ ∘L WithLp.fstL 2 𝕜 ↥U ↥J + zBlock12 hH σ ∘L WithLp.sndL 2 𝕜 ↥U ↥J := by
  rw [zRow1_02]

@[simp, grind =] theorem zRow1_02_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (p : WithLp 2 (↥U × ↥J)) :
    zRow1_02 hH σ p = zBlock10 hH σ p.fst + zBlock12 hH σ p.snd := by rw [zRow1_02_def]; rfl

private def withLpAssoc02_1 :
    WithLp 2 (↥U × WithLp 2 (↥J × ↥E)) ≃ₗᵢ[𝕜] WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.fst), p.snd.snd)
  invFun q := WithLp.toLp 2 (q.fst.fst, WithLp.toLp 2 (q.fst.snd, q.snd))
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 rfl) rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 rfl) rfl)
  left_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 rfl))
  right_inv _ := WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 rfl) rfl)
  norm_map' p := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.fst‖ ^ 2 + ‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 =
      ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2); ring

/-- Unitary equivalence `H ≃ₗᵢ[𝕜] WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E)` for `H = (U ⊕⊥ J) ⊕⊥ E`. -/
def equivWithLp02_1 (hH : IsOrthogonalTriple U E J) :
    H ≃ₗᵢ[𝕜] WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E) :=
  hH.swap23.equivWithLp.trans withLpAssoc02_1

@[simp, grind =] theorem equivWithLp02_1_apply (hH : IsOrthogonalTriple U E J) (x : H) :
    equivWithLp02_1 hH x =
      WithLp.toLp 2 (WithLp.toLp 2 (hH.orthoTo₀ x, hH.orthoTo₂ x), hH.orthoTo₁ x) := by
  obtain ⟨h0, h1, h2⟩ := orthoTo_swap23 hH
  rw [equivWithLp02_1, LinearIsometryEquiv.trans_apply, IsOrthogonalTriple.equivWithLp_def,
    h0, h1, h2]; rfl

@[simp, grind =] theorem equivWithLp02_1_symm_apply (hH : IsOrthogonalTriple U E J)
    (q : WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E)) :
    (equivWithLp02_1 hH).symm q = (q.fst.fst : H) + (q.fst.snd : H) + (q.snd : H) := by
  rw [equivWithLp02_1]; rfl

/-- Unitary conjugation of `σ` by `equivWithLp02_1 hH` yields the `(U ⊕⊥ J) ⊕⊥ E` block operator. -/
theorem conj_equivWithLp02_1_eq_blockOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (equivWithLp02_1 hH : H →L[𝕜] WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E)) ∘L σ ∘L
        ((equivWithLp02_1 hH).symm : WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E) →L[𝕜] H) =
      blockOp (zBlock02Mat hH σ) (zCol02_1 hH σ) (zRow1_02 hH σ) (zBlock11 hH σ) := by
  ext q; refine WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_) ?_
  · change (((equivWithLp02_1 hH) (σ ((equivWithLp02_1 hH).symm q))).fst).fst = _; simp [map_add]
  · change (((equivWithLp02_1 hH) (σ ((equivWithLp02_1 hH).symm q))).fst).snd = _; simp [map_add]
  · change ((equivWithLp02_1 hH) (σ ((equivWithLp02_1 hH).symm q))).snd = _; simp [map_add]

end BlockBridge02_1

/-! ### Section 2: Generalized Dual `Z`-Problem and Schur Complement `σ / σ₁₁` -/

section GenDualZProblem
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] {U E J : Submodule 𝕜 H}

/-- Solution predicate for the generalized dual `Z`-problem `(H, U, J, E, pinv σ)` at `J₀ ∈ ↥U`. -/
def IsGenDualZSolution (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) : Prop := IsZSolution hH.swap23 (pinv σ) J₀ sol

theorem isGenDualZSolution_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsGenDualZSolution hH σ J₀ sol = IsZSolution hH.swap23 (pinv σ) J₀ sol := by
  rw [IsGenDualZSolution]

@[simp, grind =] theorem isGenDualZSolution_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsGenDualZSolution hH σ J₀ sol ↔
      (sol.1 : H) + (sol.2.2 : H) = pinv σ ((J₀ : H) + (sol.2.1 : H)) := by
  rw [IsGenDualZSolution, isZSolution_iff]

/-- Block-system characterization of `IsGenDualZSolution` in terms of `pinv σ`. -/
theorem isGenDualZSolution_iff_blocks (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsGenDualZSolution hH σ J₀ sol ↔
      zBlock00 hH (pinv σ) J₀ + zBlock02 hH (pinv σ) sol.2.1 = sol.1 ∧
      zBlock20 hH (pinv σ) J₀ + zBlock22 hH (pinv σ) sol.2.1 = 0 ∧
      zBlock10 hH (pinv σ) J₀ + zBlock12 hH (pinv σ) sol.2.1 = sol.2.2 := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := zBlocks_swap23 hH (pinv σ)
  rw [IsGenDualZSolution, isZSolution_iff_blocks, h00, h01, h10, h11, h20, h21]

/-- Effective operator predicate `(σ⁺)_{*'} : ↥U →L[𝕜] ↥U` for `(H, U, J, E, pinv σ)`. -/
def IsGenDualEffectiveOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (σ_dual_star : ↥U →L[𝕜] ↥U) : Prop := IsEffectiveOp hH.swap23 (pinv σ) σ_dual_star

theorem isGenDualEffectiveOp_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (σ_dual_star : ↥U →L[𝕜] ↥U) :
    IsGenDualEffectiveOp hH σ σ_dual_star = IsEffectiveOp hH.swap23 (pinv σ) σ_dual_star := by
  rw [IsGenDualEffectiveOp]

@[simp, grind =] theorem isGenDualEffectiveOp_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (σ_dual_star : ↥U →L[𝕜] ↥U) :
    IsGenDualEffectiveOp hH σ σ_dual_star ↔
      ∀ (J₀ E₀ : ↥U) (J' : ↥J) (E' : ↥E),
        IsGenDualZSolution hH σ J₀ (E₀, J', E') → E₀ = σ_dual_star J₀ := by
  rw [IsGenDualEffectiveOp, isEffectiveOp_iff]; simp_rw [isGenDualZSolution_def]

/-- Generalized Schur-complement effective operator `(σ⁺)_{*'}` on `↥U`. -/
def dualRelaxedEffectiveOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥U :=
  relaxedEffectiveOp hH.swap23 (pinv σ)

theorem dualRelaxedEffectiveOp_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    dualRelaxedEffectiveOp hH σ = relaxedEffectiveOp hH.swap23 (pinv σ) := by
  rw [dualRelaxedEffectiveOp]

/-- Explicit Schur-complement formula `(σ⁺)₀₀ - (σ⁺)₀₂ ∘L pinv ((σ⁺)₂₂) ∘L (σ⁺)₂₀`. -/
theorem dualRelaxedEffectiveOp_eq_sub (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    dualRelaxedEffectiveOp hH σ = zBlock00 hH (pinv σ) -
      zBlock02 hH (pinv σ) ∘L pinv (zBlock22 hH (pinv σ)) ∘L zBlock20 hH (pinv σ) := by
  obtain ⟨h00, h01, h10, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  rw [dualRelaxedEffectiveOp_def, relaxedEffectiveOp_eq_sub, h00, h01, h11, h10]

@[simp, grind =] theorem dualRelaxedEffectiveOp_apply (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) (J₀ : ↥U) :
    dualRelaxedEffectiveOp hH σ J₀ = zBlock00 hH (pinv σ) J₀ -
      zBlock02 hH (pinv σ) (pinv (zBlock22 hH (pinv σ)) (zBlock20 hH (pinv σ) J₀)) := by
  rw [dualRelaxedEffectiveOp_eq_sub]; rfl

/-- Generalized Schur complement `σ / σ₁₁` on `WithLp 2 (↥U × ↥J)` for `H = (U ⊕⊥ J) ⊕⊥ E`. -/
def relaxedZSchurComp11 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    WithLp 2 (↥U × ↥J) →L[𝕜] WithLp 2 (↥U × ↥J) :=
  genSchurComp11 (blockOp (zBlock02Mat hH σ) (zCol02_1 hH σ) (zRow1_02 hH σ) (zBlock11 hH σ))

theorem relaxedZSchurComp11_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    relaxedZSchurComp11 hH σ =
      genSchurComp11
        (blockOp (zBlock02Mat hH σ) (zCol02_1 hH σ) (zRow1_02 hH σ) (zBlock11 hH σ)) := by
  rw [relaxedZSchurComp11]

/-- Subtraction formula `zBlock02Mat hH σ - zCol02_1 hH σ ∘L pinv σ₁₁ ∘L zRow1_02 hH σ`. -/
theorem relaxedZSchurComp11_eq_sub (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    relaxedZSchurComp11 hH σ =
      zBlock02Mat hH σ - zCol02_1 hH σ ∘L pinv (zBlock11 hH σ) ∘L zRow1_02 hH σ := by
  rw [relaxedZSchurComp11_def, genSchurComp11_blockOp]

/-- Explicit `2 × 2` block formula on `WithLp 2 (↥U × ↥J)` for `relaxedZSchurComp11 hH σ`. -/
theorem relaxedZSchurComp11_eq_blockOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    relaxedZSchurComp11 hH σ = blockOp (relaxedEffectiveOp hH σ)
      (zBlock02 hH σ - zBlock01 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock12 hH σ)
      (zBlock20 hH σ - zBlock21 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock10 hH σ)
      (zBlock22 hH σ - zBlock21 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock12 hH σ) := by
  rw [relaxedZSchurComp11_eq_sub]; ext p; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · change ((zBlock02Mat hH σ - zCol02_1 hH σ ∘L pinv (zBlock11 hH σ) ∘L zRow1_02 hH σ) p).fst =
      (blockOp (relaxedEffectiveOp hH σ)
        (zBlock02 hH σ - zBlock01 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock12 hH σ)
        (zBlock20 hH σ - zBlock21 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock10 hH σ)
        (zBlock22 hH σ - zBlock21 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock12 hH σ) p).fst
    simp only [sub_apply, comp_apply, zBlock02Mat_apply, zCol02_1_apply, zRow1_02_apply,
      blockOp_apply, relaxedEffectiveOp_apply, WithLp.sub_fst, WithLp.add_fst, WithLp.toLp_fst,
      map_add]; abel
  · change ((zBlock02Mat hH σ - zCol02_1 hH σ ∘L pinv (zBlock11 hH σ) ∘L zRow1_02 hH σ) p).snd =
      (blockOp (relaxedEffectiveOp hH σ)
        (zBlock02 hH σ - zBlock01 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock12 hH σ)
        (zBlock20 hH σ - zBlock21 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock10 hH σ)
        (zBlock22 hH σ - zBlock21 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock12 hH σ) p).snd
    simp only [sub_apply, comp_apply, zBlock02Mat_apply, zCol02_1_apply, zRow1_02_apply,
      blockOp_apply, WithLp.sub_snd, WithLp.add_snd, WithLp.toLp_snd, map_add]; abel

@[simp, grind =] theorem blockEntry11_relaxedZSchurComp11 (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) :
    (relaxedZSchurComp11 hH σ).blockEntry11 = relaxedEffectiveOp hH σ := by
  rw [relaxedZSchurComp11_eq_blockOp, blockEntry11_blockOp]

/-! ### Section 3: Pseudoinverse Duality `(σ⁺)_{*'} = (σ_*)⁺` -/

private lemma adjoint_lie {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace 𝕜 K₂] [CompleteSpace K₂]
    (e : K₁ ≃ₗᵢ[𝕜] K₂) :
    adjoint (e : K₁ →L[𝕜] K₂) = (e.symm : K₂ →L[𝕜] K₁) := by
  rw [eq_comm, eq_adjoint_iff]; intro y x; exact e.symm.inner_map_eq_flip y x

private lemma pinv_conj_lie {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [CompleteSpace K₁] [FiniteDimensional 𝕜 K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace 𝕜 K₂] [CompleteSpace K₂] [FiniteDimensional 𝕜 K₂]
    (e : K₁ ≃ₗᵢ[𝕜] K₂) (T : K₁ →L[𝕜] K₁) :
    pinv ((e : K₁ →L[𝕜] K₂) ∘L T ∘L (e.symm : K₂ →L[𝕜] K₁)) =
      (e : K₁ →L[𝕜] K₂) ∘L pinv T ∘L (e.symm : K₂ →L[𝕜] K₁) := by
  let U₁ : K₁ →L[𝕜] K₂ := e; let U₂ : K₂ →L[𝕜] K₁ := e.symm
  have hU₂₁ : U₂ ∘L U₁ = 1 := by ext x; exact e.symm_apply_apply x
  have hc (A B : K₁ →L[𝕜] K₁) : (U₁ ∘L A ∘L U₂) ∘L (U₁ ∘L B ∘L U₂) = U₁ ∘L (A ∘L B) ∘L U₂ := by
    calc (U₁ ∘L A ∘L U₂) ∘L (U₁ ∘L B ∘L U₂) = U₁ ∘L (A ∘L ((U₂ ∘L U₁) ∘L B)) ∘L U₂ := by
          simp only [comp_assoc]
      _ = U₁ ∘L (A ∘L B) ∘L U₂ := by rw [hU₂₁, one_def, id_comp, comp_assoc]
  have hsa (P : K₁ →L[𝕜] K₁) (hP : IsSelfAdjoint P) : IsSelfAdjoint (U₁ ∘L P ∘L U₂) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_lie e, adjoint_lie e.symm,
      LinearIsometryEquiv.symm_symm, hP.adjoint_eq, comp_assoc]
  set X := U₁ ∘L T ∘L U₂; set Y := U₁ ∘L pinv T ∘L U₂
  have hXYX : X ∘L Y ∘L X = X := by
    simp only [X, Y]; rw [← comp_assoc, hc, hc]; simp only [comp_assoc, comp_pinv_comp]
  have hYXY : Y ∘L X ∘L Y = Y := by
    simp only [X, Y]; rw [← comp_assoc, hc, hc]; simp only [comp_assoc, pinv_comp_pinv]
  symm; refine (eq_pinv_iff_isMoorePenroseInverse X Y).mp
    ⟨congrArg toLinearMap hXYX, congrArg toLinearMap hYXY,
      (hc _ _ ▸ comp_pinv_eq_starProjection_range T ▸
        hsa _ (isSelfAdjoint_starProjection _)).isSymmetric,
      (hc _ _ ▸ pinv_comp_eq_starProjection_range_adjoint T ▸
        hsa _ (isSelfAdjoint_starProjection _)).isSymmetric⟩

private lemma hsa_ul_dir (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (ha : IsSelfAdjoint σ) :
    IsSelfAdjoint (zBlockUpperLeft hH σ) :=
  isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH ha)

private lemma hsa_ul_swap23_pinv (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (ha : IsSelfAdjoint σ) : IsSelfAdjoint (zBlockUpperLeft hH.swap23 (pinv σ)) :=
  hsa_ul_dir hH.swap23 (isSelfAdjoint_pinv_of_isSelfAdjoint ha)

private lemma ker_swap23_pinv (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hd : LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
      LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap) :
    LinearMap.ker (zBlock11 hH.swap23 (pinv σ)).toLinearMap ≤
      LinearMap.ker (zBlock01 hH.swap23 (pinv σ)).toLinearMap := by
  obtain ⟨_, h01, _, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ); rwa [h11, h01]

section DualZProbSol
variable (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (ha : IsSelfAdjoint σ)
  (hd : LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
    LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap)
include ha hd

/-- Complete affine solution parametrization for `(H, U, J, E, pinv σ)`. -/
theorem isGenDualZSolution_iff_relaxed (J₀ E₀ : ↥U) (J' : ↥J) (E' : ↥E) :
    IsGenDualZSolution hH σ J₀ (E₀, J', E') ↔
      E₀ = dualRelaxedEffectiveOp hH σ J₀ ∧
      (∃ L ∈ LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap,
        J' = -pinv (zBlock22 hH (pinv σ)) (zBlock20 hH (pinv σ) J₀) + L) ∧
      E' = zBlock10 hH (pinv σ) J₀ + zBlock12 hH (pinv σ) J' := by
  obtain ⟨_, _, h10, h11, h20, h21⟩ := zBlocks_swap23 hH (pinv σ)
  rw [isGenDualZSolution_def, isZSolution_iff_relaxed hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd),
    ← dualRelaxedEffectiveOp_def, h11, h10, h20, h21]

/-- Solvability of `(H, U, J, E, pinv σ)` at every `J₀ ∈ ↥U`. -/
theorem exists_genDualZSolution_of_ker_le_ker (J₀ : ↥U) :
    ∃ sol : ↥U × ↥J × ↥E, IsGenDualZSolution hH σ J₀ sol := by
  simpa only [isGenDualZSolution_def] using exists_zSolution_of_ker_le_ker hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd) J₀

/-- `dualRelaxedEffectiveOp hH σ` is an effective operator of `(H, U, J, E, pinv σ)`. -/
theorem isGenDualEffectiveOp_dualRelaxedEffectiveOp :
    IsGenDualEffectiveOp hH σ (dualRelaxedEffectiveOp hH σ) := by
  rw [isGenDualEffectiveOp_def, dualRelaxedEffectiveOp_def]
  exact isEffectiveOp_relaxedEffectiveOp hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd)

/-- Uniqueness characterization of `dualRelaxedEffectiveOp hH σ`. -/
theorem isGenDualEffectiveOp_iff_eq_dualRelaxedEffectiveOp (σ_dual_star : ↥U →L[𝕜] ↥U) :
    IsGenDualEffectiveOp hH σ σ_dual_star ↔ σ_dual_star = dualRelaxedEffectiveOp hH σ := by
  rw [isGenDualEffectiveOp_def, dualRelaxedEffectiveOp_def]
  exact isEffectiveOp_iff_eq_relaxedEffectiveOp hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd) σ_dual_star

/-- Existence and uniqueness of the effective operator for `(H, U, J, E, pinv σ)`. -/
theorem existsUnique_genDualEffectiveOp :
    ∃! σ_dual_star : ↥U →L[𝕜] ↥U, IsGenDualEffectiveOp hH σ σ_dual_star :=
  ⟨dualRelaxedEffectiveOp hH σ, isGenDualEffectiveOp_dualRelaxedEffectiveOp hH ha hd,
    fun σ' h ↦ (isGenDualEffectiveOp_iff_eq_dualRelaxedEffectiveOp hH ha hd σ').mp h⟩

end DualZProbSol

/-- Generalized Banachiewicz equivalence for the `(U ⊕⊥ J) ⊕⊥ E` block form of `σ`. -/
theorem pinv_block02_1_eq_opSchurInv22_iff (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (ha : IsSelfAdjoint σ) :
    blockOp (zBlock02Mat hH (pinv σ)) (zCol02_1 hH (pinv σ))
        (zRow1_02 hH (pinv σ)) (zBlock11 hH (pinv σ)) =
      opSchurInv22 (zCol02_1 hH σ) (zRow1_02 hH σ)
        (pinv (zBlock11 hH σ)) (pinv (relaxedZSchurComp11 hH σ)) ↔
      LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap ∧
        LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
          LinearMap.ker (zRow1_02 hH σ).toLinearMap := by
  have hsa1 : IsSelfAdjoint
      (blockOp (zBlock02Mat hH σ) (zCol02_1 hH σ) (zRow1_02 hH σ) (zBlock11 hH σ)) := by
    rw [← conj_equivWithLp02_1_eq_blockOp hH σ, isSelfAdjoint_iff', adjoint_comp, adjoint_comp,
      adjoint_lie (equivWithLp02_1 hH), adjoint_lie (equivWithLp02_1 hH).symm,
      LinearIsometryEquiv.symm_symm, ha.adjoint_eq, comp_assoc]
  have hconj : blockOp (zBlock02Mat hH (pinv σ)) (zCol02_1 hH (pinv σ))
      (zRow1_02 hH (pinv σ)) (zBlock11 hH (pinv σ)) =
      pinv (blockOp (zBlock02Mat hH σ) (zCol02_1 hH σ) (zRow1_02 hH σ) (zBlock11 hH σ)) := by
    rw [← conj_equivWithLp02_1_eq_blockOp hH σ, pinv_conj_lie (equivWithLp02_1 hH) σ,
      conj_equivWithLp02_1_eq_blockOp hH (pinv σ)]
  rw [hconj, relaxedZSchurComp11_def]
  simpa only [blockEntry12_blockOp, blockEntry21_blockOp, blockEntry22_blockOp] using
    pinv_eq_genBanachiewicz_iff hsa1

/-- Generalized Banachiewicz identity `zBlock02Mat hH (pinv σ) = pinv (σ / σ₁₁)`. -/
theorem zBlock02Mat_pinv_eq_pinv_relaxedZSchurComp11 (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (ha : IsSelfAdjoint σ)
    (hb : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap)
    (hc : LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
      LinearMap.ker (zRow1_02 hH σ).toLinearMap) :
    zBlock02Mat hH (pinv σ) = pinv (relaxedZSchurComp11 hH σ) ∧
      relaxedZSchurComp11 hH σ = pinv (zBlock02Mat hH (pinv σ)) := by
  have h11 : zBlock02Mat hH (pinv σ) = pinv (relaxedZSchurComp11 hH σ) := by
    simpa only [opSchurInv22_def, blockEntry11_blockOp] using
      congrArg blockEntry11 ((pinv_block02_1_eq_opSchurInv22_iff hH ha).mpr ⟨hb, hc⟩)
  exact ⟨h11, by rw [h11, pinv_pinv]⟩

section PropEqPseudEffOpSection
variable (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (ha : IsSelfAdjoint σ)
  (hb : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap)
  (hc : LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
    LinearMap.ker (zRow1_02 hH σ).toLinearMap)
  (hd : LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
    LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap)
  (he : LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
    LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap)
include ha hb hc hd he

/-- Pseudoinverse duality `(σ⁺)_{*'} = (σ_*)⁺` under hypotheses `(a)`–`(e)`. -/
theorem dualRelaxedEffectiveOp_eq_pinv :
    dualRelaxedEffectiveOp hH σ = pinv (relaxedEffectiveOp hH σ) := by
  obtain ⟨_, hschur⟩ := zBlock02Mat_pinv_eq_pinv_relaxedZSchurComp11 hH ha hb hc
  have hX₂_sa : IsSelfAdjoint (zBlock02Mat hH (pinv σ)) := by
    rw [← zBlockUpperLeft_swap23_eq hH]; exact hsa_ul_swap23_pinv hH ha
  have hX₂_gsc : genSchurComp11 (zBlock02Mat hH (pinv σ)) = dualRelaxedEffectiveOp hH σ := by
    rw [zBlock02Mat_def, genSchurComp11_blockOp, dualRelaxedEffectiveOp_eq_sub]
  obtain ⟨h2_11, _⟩ := blockEntry11_pinv_eq_genSchurComp11_pinv hX₂_sa
    (by simpa only [zBlock02Mat_def, blockEntry22_blockOp, blockEntry12_blockOp] using hd)
    (by rw [hX₂_gsc]; simpa only [zBlock02Mat_def, blockEntry21_blockOp] using he)
  rw [hX₂_gsc, ← hschur, blockEntry11_relaxedZSchurComp11] at h2_11
  rw [← pinv_pinv (dualRelaxedEffectiveOp hH σ), ← h2_11]

/-- Direct and dual solvability, unique effective operators, and `(σ⁺)_{*'} = (σ_*)⁺`. -/
theorem propEqPseudEffOp :
    (∀ E₀ : ↥U, ∃ sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol) ∧
      (IsEffectiveOp hH σ (relaxedEffectiveOp hH σ) ∧
        ∃! σ_star : ↥U →L[𝕜] ↥U, IsEffectiveOp hH σ σ_star) ∧
      (∀ J₀ : ↥U, ∃ sol : ↥U × ↥J × ↥E, IsGenDualZSolution hH σ J₀ sol) ∧
      (IsGenDualEffectiveOp hH σ (dualRelaxedEffectiveOp hH σ) ∧
        ∃! σ_dual_star : ↥U →L[𝕜] ↥U, IsGenDualEffectiveOp hH σ σ_dual_star) ∧
      dualRelaxedEffectiveOp hH σ = pinv (relaxedEffectiveOp hH σ) := by
  have hker01 := ker_zBlock11_le_ker_zBlock01_of_ker_le_zCol02_1 hH hb
  exact ⟨exists_zSolution_of_ker_le_ker hH (hsa_ul_dir hH ha) hker01,
    ⟨isEffectiveOp_relaxedEffectiveOp hH (hsa_ul_dir hH ha) hker01,
      existsUnique_effectiveOp_relaxed hH (hsa_ul_dir hH ha) hker01⟩,
    exists_genDualZSolution_of_ker_le_ker hH ha hd,
    ⟨isGenDualEffectiveOp_dualRelaxedEffectiveOp hH ha hd,
      existsUnique_genDualEffectiveOp hH ha hd⟩,
    dualRelaxedEffectiveOp_eq_pinv hH ha hb hc hd he⟩

end PropEqPseudEffOpSection

/-! ### Section 4: Generalized Thomson Minimization Principle & Bounds -/

/-- Under `IsSelfAdjoint σ`, `Γ_{ran σ_*} = σ_* ∘L pinv σ_* = pinv σ_* ∘L σ_*`. -/
theorem starProjection_range_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (ha : IsSelfAdjoint σ) :
    (LinearMap.range (relaxedEffectiveOp hH σ).toLinearMap).starProjection =
        relaxedEffectiveOp hH σ ∘L pinv (relaxedEffectiveOp hH σ) ∧
      (LinearMap.range (relaxedEffectiveOp hH σ).toLinearMap).starProjection =
        pinv (relaxedEffectiveOp hH σ) ∘L relaxedEffectiveOp hH σ := by
  refine ⟨(comp_pinv_eq_starProjection_range _).symm, ?_⟩
  rw [pinv_comp_eq_comp_pinv_of_isSelfAdjoint
      (isSelfAdjoint_relaxedEffectiveOp hH (hsa_ul_dir hH ha)),
    comp_pinv_eq_starProjection_range]

section GenThomsonMin
variable (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
  (h22 : 0 ≤ zBlock22 hH (pinv σ)) (ha : IsSelfAdjoint σ)
  (hb : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap)
  (hc : LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
    LinearMap.ker (zRow1_02 hH σ).toLinearMap)
  (hd : LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
    LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap)
  (he : LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
    LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap)
include h22 ha hb hc hd he

/-- Generalized Thomson minimization principle in `ComplexOrder`. -/
theorem isLeast_inner_pinv_relaxedEffectiveOp (J₀ : ↥U) :
    IsLeast (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜)
      ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜 := by
  obtain ⟨_, _, _, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  rw [← dualRelaxedEffectiveOp_eq_pinv hH ha hb hc hd he, dualRelaxedEffectiveOp_def]
  exact isLeast_inner_relaxedEffectiveOp hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd) (h11 ▸ h22) J₀

/-- Real-part (`RCLike.re`) generalized Thomson minimization principle. -/
theorem isLeast_re_inner_pinv_relaxedEffectiveOp (J₀ : ↥U) :
    IsLeast
      (Set.range fun J' : ↥J ↦ RCLike.re ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜)
      (RCLike.re ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜) := by
  obtain ⟨_, _, _, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  rw [← dualRelaxedEffectiveOp_eq_pinv hH ha hb hc hd he, dualRelaxedEffectiveOp_def]
  exact isLeast_re_inner_relaxedEffectiveOp hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd) (h11 ▸ h22) J₀

/-- `pinv (relaxedEffectiveOp hH σ)` is the unique self-adjoint minimizer on `↥U`. -/
theorem isSelfAdjoint_and_unique_genThomsonMin :
    IsSelfAdjoint (pinv (relaxedEffectiveOp hH σ)) ∧
      (∀ J₀ : ↥U,
        IsLeast (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜)
          ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜) ∧
      ∀ T : ↥U →L[𝕜] ↥U,
        (IsSelfAdjoint T ∧ ∀ J₀ : ↥U,
          IsLeast (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜)
            ⟪J₀, T J₀⟫_𝕜) →
        T = pinv (relaxedEffectiveOp hH σ) := by
  have hpinv_sa :=
    isSelfAdjoint_pinv_of_isSelfAdjoint (isSelfAdjoint_relaxedEffectiveOp hH (hsa_ul_dir hH ha))
  have hmin := isLeast_inner_pinv_relaxedEffectiveOp hH h22 ha hb hc hd he
  exact ⟨hpinv_sa, hmin, fun T ⟨hTsa, hTmin⟩ ↦
    eq_of_isSelfAdjoint_of_forall_inner_eq hTsa hpinv_sa fun J₀ ↦ (hTmin J₀).unique (hmin J₀)⟩

/-- Exact characterization of the minimizer affine subspace in `ComplexOrder`. -/
theorem inner_add_eq_pinv_relaxedEffectiveOp_iff (J₀ : ↥U) (J' : ↥J) :
    ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜 =
        ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜 ↔
      ∃ L ∈ LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap,
        J' = -pinv (zBlock22 hH (pinv σ)) (zBlock20 hH (pinv σ) J₀) + L := by
  obtain ⟨_, _, h10, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  rw [← dualRelaxedEffectiveOp_eq_pinv hH ha hb hc hd he, dualRelaxedEffectiveOp_def,
    inner_add_eq_relaxedEffectiveOp_iff hH.swap23 (hsa_ul_swap23_pinv hH ha)
      (ker_swap23_pinv hH hd) (h11 ▸ h22) J₀ J', h11, h10]

/-- Real-part (`RCLike.re`) characterization of the minimizer affine subspace. -/
theorem re_inner_add_eq_pinv_relaxedEffectiveOp_iff (J₀ : ↥U) (J' : ↥J) :
    RCLike.re ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜 =
        RCLike.re ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜 ↔
      ∃ L ∈ LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap,
        J' = -pinv (zBlock22 hH (pinv σ)) (zBlock20 hH (pinv σ) J₀) + L := by
  obtain ⟨_, _, h10, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  rw [← dualRelaxedEffectiveOp_eq_pinv hH ha hb hc hd he, dualRelaxedEffectiveOp_def,
    re_inner_add_eq_relaxedEffectiveOp_iff hH.swap23
      (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd) (h11 ▸ h22) J₀ J', h11, h10]

/-- Dual Loewner upper bound `pinv (relaxedEffectiveOp hH σ) ≤ zBlock00 hH (pinv σ)`. -/
theorem pinv_relaxedEffectiveOp_le_zBlock00_pinv :
    pinv (relaxedEffectiveOp hH σ) ≤ zBlock00 hH (pinv σ) := by
  obtain ⟨h00, _, _, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  rw [← dualRelaxedEffectiveOp_eq_pinv hH ha hb hc hd he, dualRelaxedEffectiveOp_def, ← h00]
  exact relaxedEffectiveOp_le_zBlock00 hH.swap23
    (hsa_ul_swap23_pinv hH ha) (ker_swap23_pinv hH hd) (h11 ▸ h22)

/-- Unconditional lower Loewner bound `0 ≤ pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ≤ σ_*`. -/
theorem pinv_conj_zBlock00_pinv_nonneg_and_le (h_eff : 0 ≤ relaxedEffectiveOp hH σ) :
    let Γ := (LinearMap.range (relaxedEffectiveOp hH σ).toLinearMap).starProjection
    0 ≤ pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ∧
      pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ≤ relaxedEffectiveOp hH σ := by
  intro Γ; obtain ⟨hΓ1, hΓ2⟩ := starProjection_range_relaxedEffectiveOp hH ha
  set S := relaxedEffectiveOp hH σ
  have hS_pinv_nonneg : 0 ≤ pinv S := pinv_nonneg_of_nonneg h_eff
  have hΓ_pinv_Γ : Γ ∘L pinv S ∘L Γ = pinv S := ContinuousLinearMap.ext fun u ↦ by
    have hmp := DFunLike.congr_fun (pinv_comp_pinv S) u; simp only [comp_apply] at hmp ⊢
    rw [show Γ u = S (pinv S u) from DFunLike.congr_fun hΓ1 u, hmp,
      show Γ (pinv S u) = pinv S (S (pinv S u)) from DFunLike.congr_fun hΓ2 (pinv S u), hmp]
  have hXY : pinv S ≤ Γ ∘L zBlock00 hH (pinv σ) ∘L Γ := by
    have hconj :=
      conj_le_conj_of_le (pinv_relaxedEffectiveOp_le_zBlock00_pinv hH h22 ha hb hc hd he) Γ
    rwa [(isSelfAdjoint_starProjection _).adjoint_eq, hΓ_pinv_Γ] at hconj
  refine ⟨pinv_nonneg_of_nonneg (hS_pinv_nonneg.trans hXY), ?_⟩
  rw [show S = pinv (pinv S) from (pinv_pinv S).symm,
    pinv_le_pinv_iff_ker_eq_of_nonneg_of_le hS_pinv_nonneg hXY]
  refine le_antisymm (ker_le_ker_of_nonneg_of_le hS_pinv_nonneg hXY) fun u hu ↦ ?_
  rw [LinearMap.mem_ker, coe_coe] at hu ⊢
  change Γ = S ∘L pinv S at hΓ1
  have hΓu : Γ u = 0 := by rw [hΓ1, comp_apply, hu, map_zero]
  simp only [comp_apply, hΓu, map_zero]

/-- Sharp repaired two-sided Loewner bounds adding `0 ≤ zBlock11 hH σ`. -/
theorem genThomMinPrin_twoSided_bounds (h_eff : 0 ≤ relaxedEffectiveOp hH σ)
    (h11 : 0 ≤ zBlock11 hH σ) :
    let Γ := (LinearMap.range (relaxedEffectiveOp hH σ).toLinearMap).starProjection
    0 ≤ pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ∧
      pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ≤ relaxedEffectiveOp hH σ ∧
      relaxedEffectiveOp hH σ ≤ zBlock00 hH σ := by
  intro Γ; obtain ⟨h0, hlow⟩ := pinv_conj_zBlock00_pinv_nonneg_and_le hH h22 ha hb hc hd he h_eff
  exact ⟨h0, hlow, relaxedEffectiveOp_le_zBlock00 hH (hsa_ul_dir hH ha)
    (ker_zBlock11_le_ker_zBlock01_of_ker_le_zCol02_1 hH hb) h11⟩

end GenThomsonMin

/-! ### Section 5: Positive Semidefinite Corollary (`0 ≤ σ`) -/

/-- Under `0 ≤ σ`, `(pinv σ)₂₂ ≥ 0`, `(a)`, `(b)`, `(d)`, `IsSelfAdjoint σ_*`, and `0 ≤ σ_*`. -/
theorem zBlock22_pinv_nonneg_and_hyps_of_nonneg (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    0 ≤ zBlock22 hH (pinv σ) ∧ IsSelfAdjoint σ ∧
      LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap ∧
      LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
        LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap ∧
      IsSelfAdjoint (relaxedEffectiveOp hH σ) ∧ 0 ≤ relaxedEffectiveOp hH σ := by
  have hpinv_nonneg : 0 ≤ pinv σ := pinv_nonneg_of_nonneg hσ
  let W : WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E) →L[𝕜] H := (equivWithLp02_1 hH).symm
  have hWadj : adjoint W = (equivWithLp02_1 hH : H →L[𝕜] _) := by
    simpa [W] using adjoint_lie (equivWithLp02_1 hH).symm
  have hX₁_nonneg : 0 ≤
      blockOp (zBlock02Mat hH σ) (zCol02_1 hH σ) (zRow1_02 hH σ) (zBlock11 hH σ) := by
    rw [← conj_equivWithLp02_1_eq_blockOp hH σ, ← hWadj]
    exact nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hσ).adjoint_conj W)
  have hb : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zCol02_1 hH σ).toLinearMap := by
    simpa only [blockEntry22_blockOp, blockEntry12_blockOp] using
      ker_blockEntry22_le_ker_blockEntry12_of_nonneg hX₁_nonneg
  obtain ⟨_, h01, _, h11, _, _⟩ := zBlocks_swap23 hH (pinv σ)
  have hd : LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
      LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap := by
    rw [← h11, ← h01]; exact ker_zBlock11_le_ker_zBlock01_of_nonneg hH.swap23 hpinv_nonneg
  obtain ⟨_, hSsa, _, hS0, _⟩ := relaxedEffectiveOp_nonneg_and_le_of_nonneg hH hσ
  exact ⟨zBlock22_nonneg hH hpinv_nonneg, (nonneg_iff_isPositive.mp hσ).isSelfAdjoint,
    hb, hd, hSsa, hS0⟩

/-- Positive semidefinite specialization: under `0 ≤ σ` together with `(c)` and `(e)`, all
conclusions of generalized Thomson minimization including `0 ≤ [Γ (σ⁺)₀₀ Γ]⁺ ≤ σ_* ≤ σ₀₀` hold. -/
theorem genThomMinPrin_of_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (hσ : 0 ≤ σ)
    (hc : LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
      LinearMap.ker (zRow1_02 hH σ).toLinearMap)
    (he : LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
      LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap) :
    let Γ := (LinearMap.range (relaxedEffectiveOp hH σ).toLinearMap).starProjection
    IsEffectiveOp hH σ (relaxedEffectiveOp hH σ) ∧
      IsGenDualEffectiveOp hH σ (dualRelaxedEffectiveOp hH σ) ∧
      dualRelaxedEffectiveOp hH σ = pinv (relaxedEffectiveOp hH σ) ∧
      IsSelfAdjoint (pinv (relaxedEffectiveOp hH σ)) ∧
      (∀ J₀ : ↥U,
        IsLeast (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜)
          ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜) ∧
      (∀ T : ↥U →L[𝕜] ↥U,
        (IsSelfAdjoint T ∧ ∀ J₀ : ↥U,
          IsLeast (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜)
            ⟪J₀, T J₀⟫_𝕜) → T = pinv (relaxedEffectiveOp hH σ)) ∧
      (∀ (J₀ : ↥U) (J' : ↥J),
        ⟪(J₀ : H) + (J' : H), pinv σ ((J₀ : H) + (J' : H))⟫_𝕜 =
            ⟪J₀, pinv (relaxedEffectiveOp hH σ) J₀⟫_𝕜 ↔
          ∃ L ∈ LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap,
            J' = -pinv (zBlock22 hH (pinv σ)) (zBlock20 hH (pinv σ) J₀) + L) ∧
      Γ = relaxedEffectiveOp hH σ ∘L pinv (relaxedEffectiveOp hH σ) ∧
      Γ = pinv (relaxedEffectiveOp hH σ) ∘L relaxedEffectiveOp hH σ ∧
      pinv (relaxedEffectiveOp hH σ) ≤ zBlock00 hH (pinv σ) ∧
      0 ≤ pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ∧
      pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ≤ relaxedEffectiveOp hH σ ∧
      relaxedEffectiveOp hH σ ≤ zBlock00 hH σ := by
  intro Γ; obtain ⟨h22, ha, hb, hd, _, h_eff⟩ := zBlock22_pinv_nonneg_and_hyps_of_nonneg hH hσ
  obtain ⟨_, ⟨hdir, _⟩, _, ⟨hdual, _⟩, heq⟩ := propEqPseudEffOp hH ha hb hc hd he
  obtain ⟨hpinv_sa, hmin, huniq⟩ := isSelfAdjoint_and_unique_genThomsonMin hH h22 ha hb hc hd he
  obtain ⟨hΓ1, hΓ2⟩ := starProjection_range_relaxedEffectiveOp hH ha
  obtain ⟨h0, hlow, hup⟩ :=
    genThomMinPrin_twoSided_bounds hH h22 ha hb hc hd he h_eff (zBlock11_nonneg hH hσ)
  exact ⟨hdir, hdual, heq, hpinv_sa, hmin, huniq,
    inner_add_eq_pinv_relaxedEffectiveOp_iff hH h22 ha hb hc hd he, hΓ1, hΓ2,
    pinv_relaxedEffectiveOp_le_zBlock00_pinv hH h22 ha hb hc hd he, h0, hlow, hup⟩

end GenDualZProblem

/-! ### Section 6: Hypothesis Sharpness, Upper-Bound Counterexample, and Singular Witness -/

section WitnessHelpers

private lemma nonneg_one_clm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] :
    0 ≤ (1 : K →L[ℝ] K) :=
  nonneg_iff_isPositive.mpr (isPositive_one (E := K))

private lemma pinv_eq_of_mp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] {X Y Q : K →L[ℝ] K}
    (hXY : X ∘L Y = Q) (hYX : Y ∘L X = Q) (hQX : Q ∘L X = X) (hQY : Q ∘L Y = Y)
    (hQ : IsSelfAdjoint Q) : pinv X = Y := by
  have h1 : X ∘L Y ∘L X = X := by rw [← comp_assoc, hXY, hQX]
  have h2 : Y ∘L X ∘L Y = Y := by rw [← comp_assoc, hYX, hQY]
  exact ((eq_pinv_iff_isMoorePenroseInverse X Y).mp
    ⟨congrArg toLinearMap h1, congrArg toLinearMap h2,
      (hXY ▸ hQ).isSymmetric, (hYX ▸ hQ).isSymmetric⟩).symm

private def coordSub {n : ℕ} (S : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := { x | ∀ i ∉ S, x.ofLp i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i hi := by simp [hx i hi]

private lemma coordSub_empty (n : ℕ) : coordSub (∅ : Finset (Fin n)) = ⊥ := by
  ext x; simp only [coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (funext h), fun h i ↦ by simp [h]⟩

private lemma coordSub_singleton {n : ℕ} (i : Fin n) :
    coordSub ({i} : Finset (Fin n)) = ℝ ∙ EuclideanSpace.basisFun (Fin n) ℝ i := by
  refine le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.mpr ⟨x.ofLp i, by
    ext k; by_cases hk : k = i
    · subst hk; simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, hk, hx k (Finset.notMem_singleton.mpr hk)]⟩) ?_
  rw [Submodule.span_singleton_le_iff_mem]; intro k hk
  simp [EuclideanSpace.basisFun_apply, Finset.notMem_singleton.mp hk]

private def coordBasis {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : ↥(coordSub S) :=
  ⟨EuclideanSpace.basisFun (Fin n) ℝ i, fun k hk ↦ by
    simp [EuclideanSpace.basisFun_apply, show i ≠ k from fun h ↦ hk (h ▸ hi)]⟩

private lemma coordBasis_ne_zero {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    coordBasis hi ≠ 0 := fun h ↦ by
  have := congrArg (fun x : ↥(coordSub S) ↦ x.1.ofLp i) h
  simp [coordBasis, EuclideanSpace.basisFun_apply] at this

private lemma coordSub_ne_bot {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    coordSub S ≠ ⊥ := fun h ↦ coordBasis_ne_zero hi <| Subtype.ext <|
  (Submodule.mem_bot ℝ).mp (h ▸ (coordBasis hi).2)

private lemma coordSub_mem_singleton_eq {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hS : S = {i})
    (x : ↥(coordSub S)) :
    x = (x : EuclideanSpace ℝ (Fin n)).ofLp i • coordBasis (hS ▸ Finset.mem_singleton_self i) :=
  Subtype.ext <| by
    ext k; by_cases hk : k = i
    · subst hk; simp [coordBasis, EuclideanSpace.basisFun_apply]
    · simp [coordBasis, EuclideanSpace.basisFun_apply, hk,
        x.2 k (hS ▸ Finset.notMem_singleton.mpr hk)]

private lemma coordSub_ext_smul {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hS : S = {i})
    {T : ↥(coordSub S) →L[ℝ] ↥(coordSub S)} (c : ℝ)
    (hT : T (coordBasis (hS ▸ Finset.mem_singleton_self i)) =
      c • coordBasis (hS ▸ Finset.mem_singleton_self i)) : T = c • 1 := by
  ext x; conv_lhs => rw [coordSub_mem_singleton_eq hS x, map_smul, hT, smul_smul]
  conv_rhs => rw [smul_apply, one_apply_eq_self, coordSub_mem_singleton_eq hS x, smul_smul,
    mul_comm]

private lemma coordSub_ext_one {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hS : S = {i})
    {T : ↥(coordSub S) →L[ℝ] ↥(coordSub S)}
    (hT : T (coordBasis (hS ▸ Finset.mem_singleton_self i)) =
      coordBasis (hS ▸ Finset.mem_singleton_self i)) : T = 1 := by
  rw [← one_smul ℝ (1 : ↥(coordSub S) →L[ℝ] ↥(coordSub S))]
  exact coordSub_ext_smul hS 1 (by rwa [one_smul])

private lemma clm_eq_zero_of_singleton {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hS : S = {i})
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T : ↥(coordSub S) →L[ℝ] K}
    (hT : T (coordBasis (hS ▸ Finset.mem_singleton_self i)) = 0) : T = 0 := by
  ext x; rw [coordSub_mem_singleton_eq hS x, map_smul, hT, smul_zero, zero_apply]

private lemma isOrthogonalTriple_coordSub {n : ℕ} {S₀ S₁ S₂ : Finset (Fin n)}
    (h01 : Disjoint S₀ S₁) (h02 : Disjoint S₀ S₂) (h12 : Disjoint S₁ S₂)
    (huniv : S₀ ∪ S₁ ∪ S₂ = Finset.univ) :
    IsOrthogonalTriple (coordSub S₀) (coordSub S₁) (coordSub S₂) := by
  have hortho {A B : Finset (Fin n)} (hAB : Disjoint A B) : coordSub A ⟂ coordSub B := by
    rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy; rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ A <;> [simp [hy i (Finset.disjoint_left.mp hAB hi)]; simp [hx i hi]]
  refine ⟨(coordSub S₀).isClosed_of_finiteDimensional, (coordSub S₁).isClosed_of_finiteDimensional,
    (coordSub S₂).isClosed_of_finiteDimensional, hortho h01, hortho h02, hortho h12,
    eq_top_iff.mpr fun x _ ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hpart (A : Finset (Fin n)) : (∑ i ∈ A, x.ofLp i • b i) ∈ coordSub A :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (coordBasis hi).2
  have hsum : (∑ i ∈ S₀, x.ofLp i • b i) + (∑ i ∈ S₁, x.ofLp i • b i) +
      (∑ i ∈ S₂, x.ofLp i • b i) = x := by
    rw [← Finset.sum_union h01, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      huniv]; ext k; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [← hsum]; exact Submodule.add_mem_sup (Submodule.add_mem_sup (hpart S₀) (hpart S₁)) (hpart S₂)

private def matCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

private lemma matCLM_comp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matCLM M ∘L matCLM N = matCLM (M * N) := by
  ext x i; change ((Matrix.toLpLin 2 2 M) ((Matrix.toLpLin 2 2 N) x)).ofLp i =
    ((Matrix.toLpLin 2 2 (M * N)) x).ofLp i; rw [Matrix.toLpLin_mul 2 2 2 M N]; rfl

private lemma matCLM_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (c • M) = c • matCLM M := by ext x i; simp [matCLM, Matrix.toEuclideanLin]

private lemma matCLM_one {n : ℕ} : matCLM (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext x i; change ((Matrix.toLpLin 2 2 (1 : Matrix (Fin n) (Fin n) ℝ)) x).ofLp i = x.ofLp i
  rw [Matrix.toLpLin_one]; rfl

private lemma isSelfAdjoint_matCLM {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : IsSelfAdjoint (matCLM M) :=
  isSelfAdjoint_iff_isSymmetric.mpr (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)

private lemma matCLM_apply_coordBasis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin n)} {i j : Fin n} (hj : j ∈ S) :
    (matCLM M (coordBasis hj : EuclideanSpace ℝ (Fin n))).ofLp i = M i j := by
  simp [coordBasis, matCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.basisFun_apply]

end WitnessHelpers

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` with `σ = [[1, 1], [1, 1]]`:
`0 ≤ σ`, `(a)`, `(b)`, `(d)`, `(e)`, and direct/dual `ThmZProbSol` hold, while `(c)` fails and
`dualRelaxedEffectiveOp hH σ ≠ pinv (relaxedEffectiveOp hH σ)`. -/
theorem exists_propEqPseudEffOp_counterexample_ker_schurComp :
    ∃ (U E J : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (hH : IsOrthogonalTriple U E J)
      (σ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      U = ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
      E = ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 1 ∧ J = ⊥ ∧ 0 ≤ σ ∧ IsSelfAdjoint σ ∧
      LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap ∧
      ¬ (LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
          LinearMap.ker (zRow1_02 hH σ).toLinearMap) ∧
      LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
        LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap ∧
      LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
        LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap ∧
      (∀ E₀ : ↥U, ∃ sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol) ∧
      IsEffectiveOp hH σ (relaxedEffectiveOp hH σ) ∧
      (∀ J₀ : ↥U, ∃ sol : ↥U × ↥J × ↥E, IsGenDualZSolution hH σ J₀ sol) ∧
      IsGenDualEffectiveOp hH σ (dualRelaxedEffectiveOp hH σ) ∧
      relaxedEffectiveOp hH σ = 0 ∧ dualRelaxedEffectiveOp hH σ = (4 : ℝ)⁻¹ • 1 ∧
      dualRelaxedEffectiveOp hH σ ≠ pinv (relaxedEffectiveOp hH σ) := by
  let S₀ : Finset (Fin 2) := {0}; let S₁ : Finset (Fin 2) := {1}; let S₂ : Finset (Fin 2) := ∅
  have hH : IsOrthogonalTriple (coordSub S₀) (coordSub S₁) (coordSub S₂) :=
    isOrthogonalTriple_coordSub (by decide) (by decide) (by decide) (by decide)
  have hJ : Subsingleton ↥(coordSub S₂) := ⟨fun x y ↦ Subtype.ext <| WithLp.ofLp_injective 2 <|
    funext fun i ↦ (x.2 i (Finset.notMem_empty i)).trans (y.2 i (Finset.notMem_empty i)).symm⟩
  let h0 : (0 : Fin 2) ∈ S₀ := Finset.mem_singleton_self 0
  let h1 : (1 : Fin 2) ∈ S₁ := Finset.mem_singleton_self 1
  let u₀ := coordBasis h0; let e₁ := coordBasis h1
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]; let σ := matCLM M
  have hσ0 : 0 ≤ σ := nonneg_iff_isPositive.mpr <| isPositive_def'.mpr
    ⟨isSelfAdjoint_matCLM (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun x ↦ by
      rw [reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two]
      have h_app (i : Fin 2) : (σ x).ofLp i = x.ofLp 0 + x.ofLp 1 := by
        fin_cases i <;> simp [σ, matCLM, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [h_app, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]⟩
  have hσ2 : σ ∘L σ = (2 : ℝ) • σ := by
    rw [matCLM_comp, show M * M = (2 : ℝ) • M from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num, matCLM_smul]
  have hQ_sa : IsSelfAdjoint ((2 : ℝ)⁻¹ • σ) := by
    rw [isSelfAdjoint_iff', map_smulₛₗ, starRingEnd_apply, star_inv₀, star_ofNat,
      (nonneg_iff_isPositive.mp hσ0).isSelfAdjoint.adjoint_eq]
  have hpinv : pinv σ = (4 : ℝ)⁻¹ • σ := pinv_eq_of_mp (Q := (2 : ℝ)⁻¹ • σ)
    (by rw [comp_smul, hσ2, smul_smul]; norm_num) (by rw [smul_comp, hσ2, smul_smul]; norm_num)
    (by rw [smul_comp, hσ2, smul_smul]; norm_num)
    (by rw [smul_comp, comp_smul, hσ2, smul_smul, smul_smul]; norm_num) hQ_sa
  have hσ_u0 : σ (u₀ : EuclideanSpace ℝ (Fin 2)) = (u₀ : _) + (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hσ_e1 : σ (e₁ : EuclideanSpace ℝ (Fin 2)) = (u₀ : _) + (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have h00 : zBlock00 hH σ = 1 := coordSub_ext_one (rfl : S₀ = {0}) <| by
    rw [zBlock00_apply, hσ_u0, map_add, hH.orthoTo₀_apply_coe₀, hH.orthoTo₀_apply_coe₁, add_zero]
  have h11 : zBlock11 hH σ = 1 := coordSub_ext_one (rfl : S₁ = {1}) <| by
    rw [zBlock11_apply, hσ_e1, map_add, hH.orthoTo₁_apply_coe₀, hH.orthoTo₁_apply_coe₁, zero_add]
  have h01_e1 : zBlock01 hH σ e₁ = u₀ := by
    rw [zBlock01_apply, hσ_e1, map_add, hH.orthoTo₀_apply_coe₀, hH.orthoTo₀_apply_coe₁, add_zero]
  have h10_u0 : zBlock10 hH σ u₀ = e₁ := by
    rw [zBlock10_apply, hσ_u0, map_add, hH.orthoTo₁_apply_coe₀, hH.orthoTo₁_apply_coe₁, zero_add]
  have h01_10 : zBlock01 hH σ ∘L zBlock10 hH σ = 1 := coordSub_ext_one (rfl : S₀ = {0}) <| by
    rw [comp_apply, h10_u0, h01_e1]
  have h_eff : relaxedEffectiveOp hH σ = 0 := by
    rw [relaxedEffectiveOp_eq_sub, h00, h11, pinv_one,
      show (1 : ↥(coordSub S₁) →L[ℝ] ↥(coordSub S₁)) ∘L zBlock10 hH σ = zBlock10 hH σ from
        by ext x; rfl,
      h01_10, sub_self]
  have hdual_eq : dualRelaxedEffectiveOp hH σ = (4 : ℝ)⁻¹ • 1 := by
    have hz22 : zBlock22 hH (pinv σ) = 0 := Subsingleton.elim _ _
    rw [dualRelaxedEffectiveOp_eq_sub, hz22, pinv_zero, zero_comp, comp_zero, sub_zero]
    exact coordSub_ext_smul (rfl : S₀ = {0}) (4 : ℝ)⁻¹ <| by
      rw [zBlock00_apply, hpinv, smul_apply, map_smul, hσ_u0, map_add, hH.orthoTo₀_apply_coe₀,
        hH.orthoTo₀_apply_coe₁, add_zero]
  have hdual_ne : dualRelaxedEffectiveOp hH σ ≠ pinv (relaxedEffectiveOp hH σ) := fun heq ↦ by
    rw [hdual_eq, h_eff, pinv_zero] at heq
    have hu := DFunLike.congr_fun heq u₀
    rw [smul_apply, one_apply_eq_self, zero_apply, smul_eq_zero] at hu
    exact coordBasis_ne_zero h0 (hu.resolve_left (by norm_num))
  obtain ⟨_, ha, hb, hd, _, _⟩ := zBlock22_pinv_nonneg_and_hyps_of_nonneg hH hσ0
  have he : LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
      LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap := fun _ _ ↦ hJ.elim _ 0
  have hnotc : ¬ (LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
      LinearMap.ker (zRow1_02 hH σ).toLinearMap) := fun hle ↦ by
    have hmem : WithLp.toLp 2 (u₀, (0 : ↥(coordSub S₂))) ∈
        LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap := by
      rw [LinearMap.mem_ker, coe_coe, relaxedZSchurComp11_eq_blockOp, h_eff, blockOp_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, map_zero, add_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl (hJ.elim _ _))
    have hp := hle hmem
    rw [LinearMap.mem_ker, coe_coe, zRow1_02_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero,
      add_zero, h10_u0] at hp
    exact coordBasis_ne_zero h1 hp
  have hker01 := ker_zBlock11_le_ker_zBlock01_of_ker_le_zCol02_1 hH hb
  exact ⟨_, _, _, hH, σ, coordSub_singleton 0, coordSub_singleton 1, coordSub_empty 2, hσ0, ha, hb,
    hnotc, hd, he, exists_zSolution_of_ker_le_ker hH (hsa_ul_dir hH ha) hker01,
    isEffectiveOp_relaxedEffectiveOp hH (hsa_ul_dir hH ha) hker01,
    exists_genDualZSolution_of_ker_le_ker hH ha hd,
    isGenDualEffectiveOp_dualRelaxedEffectiveOp hH ha hd, h_eff, hdual_eq, hdual_ne⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 3)` with `σ = [[0, 1, 0], [1, -1, 0], [0, 0, 1]]`:
all stated hypotheses of `ThmGenThomMinPrin` and `0 ≤ σ_*` hold, yet `¬ (σ_* ≤ σ₀₀)`. -/
theorem exists_genThomMinPrin_upperBound_counterexample :
    ∃ (U E J : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (hH : IsOrthogonalTriple U E J)
      (σ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      U = ℝ ∙ EuclideanSpace.basisFun (Fin 3) ℝ 0 ∧
      E = ℝ ∙ EuclideanSpace.basisFun (Fin 3) ℝ 1 ∧
      J = ℝ ∙ EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧ U ≠ ⊥ ∧ E ≠ ⊥ ∧ J ≠ ⊥ ∧
      0 ≤ zBlock22 hH (pinv σ) ∧ IsSelfAdjoint σ ∧
      LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zCol02_1 hH σ).toLinearMap ∧
      LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
        LinearMap.ker (zRow1_02 hH σ).toLinearMap ∧
      LinearMap.ker (zBlock22 hH (pinv σ)).toLinearMap ≤
        LinearMap.ker (zBlock02 hH (pinv σ)).toLinearMap ∧
      LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
        LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap ∧
      relaxedEffectiveOp hH σ = 1 ∧ zBlock00 hH σ = 0 ∧
      0 ≤ relaxedEffectiveOp hH σ ∧ ¬ (relaxedEffectiveOp hH σ ≤ zBlock00 hH σ) := by
  let S₀ : Finset (Fin 3) := {0}; let S₁ : Finset (Fin 3) := {1}; let S₂ : Finset (Fin 3) := {2}
  have hH : IsOrthogonalTriple (coordSub S₀) (coordSub S₁) (coordSub S₂) :=
    isOrthogonalTriple_coordSub (by decide) (by decide) (by decide) (by decide)
  let h0 : (0 : Fin 3) ∈ S₀ := Finset.mem_singleton_self 0
  let h1 : (1 : Fin 3) ∈ S₁ := Finset.mem_singleton_self 1
  let h2 : (2 : Fin 3) ∈ S₂ := Finset.mem_singleton_self 2
  let u₀ := coordBasis h0; let e₁ := coordBasis h1; let j₂ := coordBasis h2
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, -1, 0; 0, 0, 1]
  let N : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 0, 0; 0, 0, 1]
  let σ := matCLM M; let σinv := matCLM N
  have hpinv : pinv σ = σinv := pinv_eq_of_mp (Q := 1)
    (by rw [matCLM_comp, show M * N = 1 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, N], matCLM_one])
    (by rw [matCLM_comp, show N * M = 1 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, N], matCLM_one])
    (by ext; simp) (by ext; simp) (IsSelfAdjoint.one _)
  have ha : IsSelfAdjoint σ :=
    isSelfAdjoint_matCLM (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hσ_u0 : σ (u₀ : EuclideanSpace ℝ (Fin 3)) = (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hσ_e1 : σ (e₁ : EuclideanSpace ℝ (Fin 3)) = (u₀ : _) - (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hσ_j2 : σ (j₂ : EuclideanSpace ℝ (Fin 3)) = (j₂ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, j₂, coordBasis, EuclideanSpace.basisFun_apply]
  have hσinv_u0 : σinv (u₀ : EuclideanSpace ℝ (Fin 3)) = (u₀ : _) + (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [N, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hσinv_j2 : σinv (j₂ : EuclideanSpace ℝ (Fin 3)) = (j₂ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [N, j₂, coordBasis, EuclideanSpace.basisFun_apply]
  have h00 : zBlock00 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₀ = {0}) <| by
    rw [zBlock00_apply, hσ_u0, hH.orthoTo₀_apply_coe₁]
  have h11 : zBlock11 hH σ = -1 := by
    rw [← neg_one_smul ℝ (1 : ↥(coordSub S₁) →L[ℝ] ↥(coordSub S₁))]
    exact coordSub_ext_smul (rfl : S₁ = {1}) (-1) <| by
      rw [zBlock11_apply, hσ_e1, map_sub, hH.orthoTo₁_apply_coe₀, hH.orthoTo₁_apply_coe₁, zero_sub,
        neg_one_smul]
  have h22 : zBlock22 hH σ = 1 := coordSub_ext_one (rfl : S₂ = {2}) <| by
    rw [zBlock22_apply, hσ_j2, hH.orthoTo₂_apply_coe₂]
  have h01_e1 : zBlock01 hH σ e₁ = u₀ := by
    rw [zBlock01_apply, hσ_e1, map_sub, hH.orthoTo₀_apply_coe₀, hH.orthoTo₀_apply_coe₁, sub_zero]
  have h10_u0 : zBlock10 hH σ u₀ = e₁ := by rw [zBlock10_apply, hσ_u0, hH.orthoTo₁_apply_coe₁]
  have h12 : zBlock12 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₂ = {2}) <| by
    rw [zBlock12_apply, hσ_j2, hH.orthoTo₁_apply_coe₂]
  have h21 : zBlock21 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₁ = {1}) <| by
    rw [zBlock21_apply, hσ_e1, map_sub, hH.orthoTo₂_apply_coe₀, hH.orthoTo₂_apply_coe₁, sub_zero]
  have h20 : zBlock20 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₀ = {0}) <| by
    rw [zBlock20_apply, hσ_u0, hH.orthoTo₂_apply_coe₁]
  have h02 : zBlock02 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₂ = {2}) <| by
    rw [zBlock02_apply, hσ_j2, hH.orthoTo₀_apply_coe₂]
  have hpinv_neg1 : pinv (-(1 : ↥(coordSub S₁) →L[ℝ] ↥(coordSub S₁))) = -1 :=
    pinv_eq_of_mp (Q := 1) (by ext x; simp) (by ext x; simp) (by ext; simp) (by ext; simp)
      (IsSelfAdjoint.one _)
  have h_eff : relaxedEffectiveOp hH σ = 1 := by
    rw [relaxedEffectiveOp_eq_sub, h00, h11, hpinv_neg1, zero_sub, neg_comp, comp_neg, neg_neg]
    exact coordSub_ext_one (rfl : S₀ = {0}) <| by
      rw [comp_apply, comp_apply, one_apply_eq_self, h10_u0, h01_e1]
  have hschur : relaxedZSchurComp11 hH σ = 1 := by
    rw [relaxedZSchurComp11_eq_blockOp, h_eff, h02, h12, h20, h21, h22]
    simp only [zero_comp, comp_zero, sub_zero, blockOp_one]
  have hp22 : zBlock22 hH (pinv σ) = 1 := coordSub_ext_one (rfl : S₂ = {2}) <| by
    rw [zBlock22_apply, hpinv, hσinv_j2, hH.orthoTo₂_apply_coe₂]
  have hp02 : zBlock02 hH (pinv σ) = 0 := clm_eq_zero_of_singleton (rfl : S₂ = {2}) <| by
    rw [zBlock02_apply, hpinv, hσinv_j2, hH.orthoTo₀_apply_coe₂]
  have hp20 : zBlock20 hH (pinv σ) = 0 := clm_eq_zero_of_singleton (rfl : S₀ = {0}) <| by
    rw [zBlock20_apply, hpinv, hσinv_u0, map_add, hH.orthoTo₂_apply_coe₀, hH.orthoTo₂_apply_coe₁,
      add_zero]
  have hnot_le : ¬ (relaxedEffectiveOp hH σ ≤ zBlock00 hH σ) := fun hle ↦ by
    rw [h_eff, h00] at hle; have hre := re_inner_right_le_of_le hle u₀
    simp only [one_apply_eq_self, zero_apply, inner_zero_right, map_zero,
      inner_self_eq_norm_sq] at hre
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (coordBasis_ne_zero h0))]
  exact ⟨_, _, _, hH, σ, coordSub_singleton 0, coordSub_singleton 1, coordSub_singleton 2,
    coordSub_ne_bot h0, coordSub_ne_bot h1, coordSub_ne_bot h2, hp22 ▸ nonneg_one_clm, ha,
    fun e he ↦ by rw [h11, LinearMap.mem_ker, coe_coe, neg_apply, one_apply_eq_self,
      neg_eq_zero] at he; simp [he],
    fun p hp ↦ by rw [hschur, LinearMap.mem_ker, coe_coe, one_apply_eq_self] at hp; simp [hp],
    fun _ _ ↦ by simp [hp02], fun _ _ ↦ by simp [hp20], h_eff, h00,
    h_eff ▸ nonneg_one_clm, hnot_le⟩

/-- Singular coupled PSD witness on `EuclideanSpace ℝ (Fin 4)` with `U, E, J ≠ ⊥`, `0 ≤ σ`,
`¬ IsUnit σ`, `zBlock01 ≠ 0`, `zBlock11 ≠ 0`, `ker zBlock11 ≠ ⊥`, `(c)`, `(e)`, and `σ_* ≠ 0`. -/
theorem exists_singular_nonneg_genThomMinPrin_witness :
    ∃ (U E J : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) (hH : IsOrthogonalTriple U E J)
      (σ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      U ≠ ⊥ ∧ E ≠ ⊥ ∧ J ≠ ⊥ ∧ 0 ≤ σ ∧ ¬ IsUnit σ ∧ zBlock01 hH σ ≠ 0 ∧ zBlock11 hH σ ≠ 0 ∧
      LinearMap.ker (zBlock11 hH σ).toLinearMap ≠ ⊥ ∧
      LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
        LinearMap.ker (zRow1_02 hH σ).toLinearMap ∧
      LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
        LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap ∧
      relaxedEffectiveOp hH σ ≠ 0 ∧
      dualRelaxedEffectiveOp hH σ = pinv (relaxedEffectiveOp hH σ) := by
  let S₀ : Finset (Fin 4) := {0}; let S₁ : Finset (Fin 4) := {1, 2}; let S₂ : Finset (Fin 4) := {3}
  have hH : IsOrthogonalTriple (coordSub S₀) (coordSub S₁) (coordSub S₂) :=
    isOrthogonalTriple_coordSub (by decide) (by decide) (by decide) (by decide)
  let h0 : (0 : Fin 4) ∈ S₀ := Finset.mem_singleton_self 0
  let h1 : (1 : Fin 4) ∈ S₁ := Finset.mem_insert_self 1 {2}
  let h2 : (2 : Fin 4) ∈ S₁ := Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)
  let h3 : (3 : Fin 4) ∈ S₂ := Finset.mem_singleton_self 3
  let u₀ := coordBasis h0; let e₁ := coordBasis h1; let e₂ := coordBasis h2; let j₃ := coordBasis h3
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![2, 1, 0, 0; 1, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  let N : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1, 0, 0; -1, 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  let Qm : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  let σ := matCLM M; let σp := matCLM N
  have hσ0 : 0 ≤ σ := nonneg_iff_isPositive.mpr <| isPositive_def'.mpr
    ⟨isSelfAdjoint_matCLM (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun x ↦ by
      rw [reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_four]
      have h_app : ((σ x).ofLp 0 = 2 * x.ofLp 0 + x.ofLp 1) ∧
          ((σ x).ofLp 1 = x.ofLp 0 + x.ofLp 1) ∧ ((σ x).ofLp 2 = 0) ∧
          ((σ x).ofLp 3 = x.ofLp 3) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [σ, matCLM, M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp only [h_app, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 3)]⟩
  have hpinv : pinv σ = σp := pinv_eq_of_mp
    (by rw [matCLM_comp, show M * N = Qm from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Qm] <;> norm_num])
    (by rw [matCLM_comp, show N * M = Qm from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Qm] <;> norm_num])
    (by rw [matCLM_comp, show Qm * M = M from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Qm]])
    (by rw [matCLM_comp, show Qm * N = N from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, Qm]])
    (isSelfAdjoint_matCLM (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  have hσ_u0 : σ (u₀ : EuclideanSpace ℝ (Fin 4)) = (2 : ℝ) • (u₀ : _) + (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hσ_e1 : σ (e₁ : EuclideanSpace ℝ (Fin 4)) = (u₀ : _) + (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hσ_e2 : σ (e₂ : EuclideanSpace ℝ (Fin 4)) = 0 := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;> simp [M]
  have hσ_j3 : σ (j₃ : EuclideanSpace ℝ (Fin 4)) = (j₃ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [M, j₃, coordBasis, EuclideanSpace.basisFun_apply]
  have h00 : zBlock00 hH σ = (2 : ℝ) • 1 := coordSub_ext_smul (rfl : S₀ = {0}) 2 <| by
    rw [zBlock00_apply, hσ_u0, map_add, map_smul, hH.orthoTo₀_apply_coe₀,
      hH.orthoTo₀_apply_coe₁, add_zero]
  have h01_e1 : zBlock01 hH σ e₁ = u₀ := by
    rw [zBlock01_apply, hσ_e1, map_add, hH.orthoTo₀_apply_coe₀, hH.orthoTo₀_apply_coe₁, add_zero]
  have h11_e1 : zBlock11 hH σ e₁ = e₁ := by
    rw [zBlock11_apply, hσ_e1, map_add, hH.orthoTo₁_apply_coe₀, hH.orthoTo₁_apply_coe₁, zero_add]
  have h11_e2 : zBlock11 hH σ e₂ = 0 := by rw [zBlock11_apply, hσ_e2, map_zero]
  have h10_u0 : zBlock10 hH σ u₀ = e₁ := by
    rw [zBlock10_apply, hσ_u0, map_add, map_smul, hH.orthoTo₁_apply_coe₀,
      hH.orthoTo₁_apply_coe₁, smul_zero, zero_add]
  have he_decomp (e : ↥(coordSub S₁)) :
      e = (e : EuclideanSpace ℝ (Fin 4)).ofLp 1 • e₁ + (e : EuclideanSpace ℝ (Fin 4)).ofLp 2 • e₂ :=
    Subtype.ext <| by ext i; fin_cases i <;> simp [e₁, e₂, coordBasis,
      EuclideanSpace.basisFun_apply, e.2 0 (by decide), e.2 3 (by decide)]
  have h11_idem : zBlock11 hH σ ∘L zBlock11 hH σ = zBlock11 hH σ := by
    refine ContinuousLinearMap.ext fun e ↦ ?_
    conv_lhs => rw [comp_apply, he_decomp e]; simp [map_add, map_smul, h11_e1, h11_e2]
    conv_rhs => rw [he_decomp e]; simp [map_add, map_smul, h11_e1, h11_e2]
  have h11_sa : IsSelfAdjoint (zBlock11 hH σ) := by
    rw [isSelfAdjoint_iff', ← zBlock11_adjoint hH,
      (nonneg_iff_isPositive.mp hσ0).isSelfAdjoint.adjoint_eq]
  have hpinv_11 : pinv (zBlock11 hH σ) = zBlock11 hH σ :=
    pinv_eq_of_mp h11_idem h11_idem h11_idem h11_idem h11_sa
  have h_eff : relaxedEffectiveOp hH σ = 1 := by
    rw [relaxedEffectiveOp_eq_sub, h00, hpinv_11]
    exact coordSub_ext_one (rfl : S₀ = {0}) <| by
      rw [sub_apply, smul_apply, one_apply_eq_self, comp_apply, comp_apply, h10_u0, h11_e1,
        h01_e1, two_smul, add_sub_cancel_right]
  have h12 : zBlock12 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₂ = {3}) <| by
    rw [zBlock12_apply, hσ_j3, hH.orthoTo₁_apply_coe₂]
  have h21 : zBlock21 hH σ = 0 := by
    ext e; conv_lhs => rw [he_decomp e]
    simp [zBlock21_apply, hσ_e1, hσ_e2, hH.orthoTo₂_apply_coe₀, hH.orthoTo₂_apply_coe₁]
  have h20 : zBlock20 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₀ = {0}) <| by
    rw [zBlock20_apply, hσ_u0, map_add, map_smul, hH.orthoTo₂_apply_coe₀,
      hH.orthoTo₂_apply_coe₁, smul_zero, add_zero]
  have h02 : zBlock02 hH σ = 0 := clm_eq_zero_of_singleton (rfl : S₂ = {3}) <| by
    rw [zBlock02_apply, hσ_j3, hH.orthoTo₀_apply_coe₂]
  have h22 : zBlock22 hH σ = 1 := coordSub_ext_one (rfl : S₂ = {3}) <| by
    rw [zBlock22_apply, hσ_j3, hH.orthoTo₂_apply_coe₂]
  have hschur : relaxedZSchurComp11 hH σ = 1 := by
    rw [relaxedZSchurComp11_eq_blockOp, h_eff, h02, h12, h20, h21, h22]
    simp only [zero_comp, comp_zero, sub_zero, blockOp_one]
  have hNu : σp (u₀ : EuclideanSpace ℝ (Fin 4)) = (u₀ : _) - (e₁ : _) := by
    ext i; rw [matCLM_apply_coordBasis]; fin_cases i <;>
      simp [N, u₀, e₁, coordBasis, EuclideanSpace.basisFun_apply]
  have hp20 : zBlock20 hH (pinv σ) = 0 := clm_eq_zero_of_singleton (rfl : S₀ = {0}) <| by
    rw [zBlock20_apply, hpinv, hNu, map_sub, hH.orthoTo₂_apply_coe₀, hH.orthoTo₂_apply_coe₁,
      sub_zero]
  have hc : LinearMap.ker (relaxedZSchurComp11 hH σ).toLinearMap ≤
      LinearMap.ker (zRow1_02 hH σ).toLinearMap := fun p hp ↦ by
    rw [hschur, LinearMap.mem_ker, coe_coe, one_apply_eq_self] at hp; simp [hp]
  have he : LinearMap.ker (dualRelaxedEffectiveOp hH σ).toLinearMap ≤
      LinearMap.ker (zBlock20 hH (pinv σ)).toLinearMap := fun _ _ ↦ by simp [hp20]
  have hnot_unit : ¬ IsUnit σ := fun hu ↦ by
    obtain ⟨inv, hinv⟩ := hu.exists_left_inv
    have hv := DFunLike.congr_fun hinv (e₂ : EuclideanSpace ℝ (Fin 4))
    rw [ContinuousLinearMap.mul_def, comp_apply, hσ_e2, map_zero, one_apply_eq_self] at hv
    exact coordBasis_ne_zero h2 (Subtype.ext hv.symm)
  exact ⟨_, _, _, hH, σ, coordSub_ne_bot h0, coordSub_ne_bot h1, coordSub_ne_bot h3, hσ0,
    hnot_unit, fun h0_eq ↦ coordBasis_ne_zero h0 (by simpa [h0_eq] using h01_e1.symm),
    fun h0_eq ↦ coordBasis_ne_zero h1 (by simpa [h0_eq] using h11_e1.symm),
    fun hbot ↦ coordBasis_ne_zero h2 ((Submodule.mem_bot ℝ).mp (hbot ▸ h11_e2)),
    hc, he, fun h0_eq ↦ coordBasis_ne_zero h0 (by
      have hv := DFunLike.congr_fun (h_eff ▸ h0_eq) u₀
      rwa [one_apply_eq_self, zero_apply] at hv),
    (genThomMinPrin_of_nonneg hH hσ0 hc he).2.2.1⟩

end Papers.arxiv_2210_05761
