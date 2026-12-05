module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10680.SeparationProjection
public import Papers.arxiv_2208_10680.SeparatorBounds

/-!
# Separation-Projection Reduction, Iterate Boundedness, and Asymptotic Regularity

Embedding of the projective splitting algorithm with backward, half-forward, and proximal-Newton
steps into the generic linear separation-projection framework on $\boldsymbol{\mathcal{H}}$,
boundedness of all primal-dual and inner-loop sequences, uniform quadratic separator lower bounds,
and asymptotic regularity under standard Lean axioms.

## Main declarations

* **Separation-projection reduction and iterate boundedness**:
  `AlgMainTrace.affineGrad_separator_eq`, `AlgMainTrace.norm_affineGrad_separator_sq`,
  `AlgMainTrace.iterP_succ_eq_ite`, `AlgMainTrace.iterP_succ_eq_sepProjStep`,
  `AlgMainTrace.toSepProjTrace`, `AlgMainTrace.toSepProjTrace_p`,
  `AlgMainTrace.toSepProjTrace_φ`, `AlgMainTrace.toSepProjTrace_τ`,
  `AlgMainTrace.isBounded_range_iterP`, `AlgMainTrace.isBounded_range_z`,
  `AlgMainTrace.isBounded_range_w`, `AlgMainTrace.isBounded_range_blockW`.
* **Step-size bounds and inner-loop boundedness**:
  `AlgMainTrace.isBounded_range_ρ`, `AlgMainTrace.isBounded_range_x`,
  `AlgMainTrace.exists_pos_ρ_bounds`, `AlgMainTrace.isBounded_range_y`.
* **Uniform quadratic separator lower bounds**:
  `AlgMainTrace.exists_pos_delta_lower_bound`, `AlgMainTrace.exists_pos_phiVal_lower_bound`.
* **Bounded separator gradients and asymptotic regularity**:
  `AlgMainTrace.exists_pos_norm_affineGrad_le`, `AlgMainTrace.limsup_ereal_phiVal_le_zero`,
  `AlgMainTrace.tendsto_blockG_sub_x_zero`, `AlgMainTrace.tendsto_x_sub_blockG_zero`,
  `AlgMainTrace.tendsto_blockW_sub_y_zero`, `AlgMainTrace.tendsto_y_sub_blockW_zero`,
  `AlgMainTrace.tendsto_sum_adjoint_y_zero`, `AlgMainTrace.tendsto_vecV_zero`,
  `AlgMainTrace.tendsto_x_sub_G_x_none_zero`, `AlgMainTrace.tendsto_vecU_zero`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`, Section 4):
* , , :
  `AlgMainTrace.affineGrad_separator_eq`, `AlgMainTrace.norm_affineGrad_separator_sq`,
  `AlgMainTrace.iterP_succ_eq_ite`, `AlgMainTrace.iterP_succ_eq_sepProjStep`,
  `AlgMainTrace.toSepProjTrace`, `AlgMainTrace.isBounded_range_iterP`,
  `AlgMainTrace.isBounded_range_z`, `AlgMainTrace.isBounded_range_w`,
  `AlgMainTrace.isBounded_range_blockW`.
* , , :
  `AlgMainTrace.isBounded_range_ρ`, `AlgMainTrace.isBounded_range_x`,
  `AlgMainTrace.exists_pos_ρ_bounds`, `AlgMainTrace.isBounded_range_y`.
* , , :
  `AlgMainTrace.exists_pos_delta_lower_bound`, `AlgMainTrace.exists_pos_phiVal_lower_bound`.
* , , :
  `AlgMainTrace.exists_pos_norm_affineGrad_le`, `AlgMainTrace.limsup_ereal_phiVal_le_zero`,
  `AlgMainTrace.tendsto_blockG_sub_x_zero`, `AlgMainTrace.tendsto_x_sub_blockG_zero`,
  `AlgMainTrace.tendsto_blockW_sub_y_zero`, `AlgMainTrace.tendsto_y_sub_blockW_zero`,
  `AlgMainTrace.tendsto_sum_adjoint_y_zero`, `AlgMainTrace.tendsto_vecV_zero`,
  `AlgMainTrace.tendsto_x_sub_G_x_none_zero`, `AlgMainTrace.tendsto_vecU_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

namespace AlgMainTrace

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
  {P : CompositeInclusion H₀ H} {cfg : SplittingThresholds}

/-! ### 1. Separation-Projection Reduction and Iterate Boundedness -/

/-- Riesz gradient $\nabla \varphi_k = (\gamma^{-1} v^k, u^k)$ of the continuous affine separator
$\varphi_k$ with respect to the $\gamma$-weighted inner product on $\boldsymbol{\mathcal{H}}$. -/
theorem affineGrad_separator_eq (tr : AlgMainTrace P cfg) (k : ℕ) :
    affineGrad (tr.separator k) = ⟨cfg.γ⁻¹ • tr.vecV k, tr.vecU k⟩ := by
  apply ext_inner_right ℝ
  intro p
  rw [inner_affineGrad_left, tr.separator_contLinear, tr.separatorCLM_apply,
    inner_weightedHilbertProd_apply, real_inner_smul_left, ← mul_assoc,
    mul_inv_cancel₀ cfg.γ_pos.ne', one_mul, real_inner_comm (tr.vecV k) p.fst, PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm (tr.vecU k i) (p.snd i)

/-- The squared $\gamma$-weighted norm of the Riesz gradient $\nabla \varphi_k$ equals $\pi_k$. -/
theorem norm_affineGrad_separator_sq (tr : AlgMainTrace P cfg) (k : ℕ) :
    ‖affineGrad (tr.separator k)‖ ^ 2 = tr.piVal k := by
  rw [tr.affineGrad_separator_eq k, norm_weightedHilbertProd_sq, tr.piVal_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr cfg.γ_pos.le), mul_pow, PiLp.norm_sq_eq_of_L2]
  have h1 : cfg.γ * ((cfg.γ⁻¹) ^ 2 * ‖tr.vecV k‖ ^ 2) = cfg.γ⁻¹ * ‖tr.vecV k‖ ^ 2 := by
    field_simp [cfg.γ_pos.ne']
  rw [h1]

/-- Conditional half-space projection formula for $p^{k+1}$ in terms of $\varphi_k$ and
$\nabla \varphi_k$. -/
theorem iterP_succ_eq_ite (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.iterP (k + 1) =
      if 0 < tr.separator k (tr.iterP k) then
        tr.iterP k -
          (tr.τ k * (tr.separator k (tr.iterP k) / ‖affineGrad (tr.separator k)‖ ^ 2)) •
            affineGrad (tr.separator k)
      else
        tr.iterP k := by
  rw [tr.separator_iterP_eq_phiVal k, tr.norm_affineGrad_separator_sq k,
    tr.affineGrad_separator_eq k]
  split_ifs with hφ
  · refine WeightedHilbertProd.ext ?_ ?_
    · rw [tr.iterP_fst, tr.z_succ_eq k, ite_eq_left_iff.mpr fun h ↦ (h hφ).elim,
        WeightedHilbertProd.fst_sub, tr.iterP_fst, WeightedHilbertProd.fst_smul, smul_smul,
        mul_comm]
    · rw [tr.iterP_snd, tr.w_succ_eq k, ite_eq_left_iff.mpr fun h ↦ (h hφ).elim,
        WeightedHilbertProd.snd_sub, tr.iterP_snd, WeightedHilbertProd.snd_smul]
  · refine WeightedHilbertProd.ext ?_ ?_
    · rw [tr.iterP_fst, tr.z_succ_eq k, ite_eq_right_iff.mpr fun h ↦ (hφ h).elim, tr.iterP_fst]
    · rw [tr.iterP_snd, tr.w_succ_eq k, ite_eq_right_iff.mpr fun h ↦ (hφ h).elim, tr.iterP_snd]

/-- Every combined primal-dual update $p^{k+1}$ coincides with `sepProjStep`. -/
theorem iterP_succ_eq_sepProjStep (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.iterP (k + 1) = sepProjStep (tr.separator k) (tr.τ k) (tr.iterP k) := by
  rw [sepProjStep_def]
  exact tr.iterP_succ_eq_ite k

/-- Canonical embedding of `AlgMainTrace P cfg` (when the composite zero set is nonempty) into
`SepProjTrace` targeting $\mathcal{S} = P.\mathrm{extendedSolutionSet}(\gamma)$. -/
noncomputable def toSepProjTrace (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) :
    SepProjTrace (P.extendedSolutionSet cfg.γ) cfg.τLow cfg.τHigh where
  p := tr.iterP
  φ := tr.separator
  τ := tr.τ
  S_nonempty := P.extendedSolutionSet_nonempty_of_compositeZeroSet_nonempty cfg.γ hSol
  S_closed := P.isClosed_extendedSolutionSet cfg.γ
  S_convex := P.convex_extendedSolutionSet cfg.γ
  τLow_pos := cfg.τLow_pos
  τLow_lt_high := cfg.τLow_lt_high
  τHigh_lt_two := cfg.τHigh_lt_two
  sep_le_zero k _ hs := tr.separator_le_zero_of_mem_extendedSolutionSet k hs
  τ_mem := tr.τ_mem
  p_succ := tr.iterP_succ_eq_sepProjStep

/-- Iterate projection of `AlgMainTrace.toSepProjTrace`. -/
@[simp]
theorem toSepProjTrace_p (tr : AlgMainTrace P cfg) (hSol : P.compositeZeroSet.Nonempty) :
    (tr.toSepProjTrace hSol).p = tr.iterP := by
  rfl

/-- Separator sequence projection of `AlgMainTrace.toSepProjTrace`. -/
@[simp]
theorem toSepProjTrace_φ (tr : AlgMainTrace P cfg) (hSol : P.compositeZeroSet.Nonempty) :
    (tr.toSepProjTrace hSol).φ = tr.separator := by
  rfl

/-- Relaxation factor sequence projection of `AlgMainTrace.toSepProjTrace`. -/
@[simp]
theorem toSepProjTrace_τ (tr : AlgMainTrace P cfg) (hSol : P.compositeZeroSet.Nonempty) :
    (tr.toSepProjTrace hSol).τ = tr.τ := by
  rfl

/-- Boundedness of $(p^k)_{k \in \mathbb{N}}$ when the composite zero set is nonempty. -/
theorem isBounded_range_iterP (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) :
    IsBounded (range tr.iterP) := by
  rw [← tr.toSepProjTrace_p hSol]
  exact (tr.toSepProjTrace hSol).isBounded_range

/-- Boundedness of $(z^k)_{k \in \mathbb{N}}$ when the composite zero set is nonempty. -/
theorem isBounded_range_z (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) :
    IsBounded (range tr.z) :=
  (isBounded_range_weightedHilbertProd_iff.mp (tr.isBounded_range_iterP hSol)).1

/-- Boundedness of $(w^k)_{k \in \mathbb{N}}$ when the composite zero set is nonempty. -/
theorem isBounded_range_w (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) :
    IsBounded (range tr.w) :=
  (isBounded_range_weightedHilbertProd_iff.mp (tr.isBounded_range_iterP hSol)).2

/-- Boundedness of every block dual sequence $(w_b^k)_{k \in \mathbb{N}}$ ($b \in \mathrm{Option}\,
\iota$) when the composite zero set is nonempty. -/
theorem isBounded_range_blockW (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (b : Option ι) :
    IsBounded (range fun k ↦ tr.blockW k b) := by
  cases b with
  | some i =>
    have h := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := H) i).lipschitzWith.isBounded_image
      (tr.isBounded_range_w hSol)
    rwa [← range_comp, Function.comp_def] at h
  | none =>
    have h := (-P.couplingCLM.adjoint).lipschitzWith.isBounded_image (tr.isBounded_range_w hSol)
    rw [← range_comp, Function.comp_def] at h
    have heq : (fun k ↦ tr.blockW k none) = fun k ↦ (-P.couplingCLM.adjoint) (tr.w k) :=
      funext fun k ↦ by
        rw [tr.blockW_none, P.lastDual_eq_neg_adjoint_couplingCLM, neg_apply]
    rwa [heq]

/-! ### 2. Step-Size Bounds and Boundedness of Inner-Loop Sequences -/

private theorem ρ_le_block_upper (tr : AlgMainTrace P cfg) (hStep : StepBounds tr)
    (k : ℕ) (b : Option ι) :
    tr.ρ k b ≤ max cfg.ρHat (max (cfg.θHigh / cfg.δHat) (hStep.ρHigh b)) := by
  rcases tr.block_step k b with ⟨_, hρ, _, _⟩ | ⟨_, _, hρ, _, _, _, hθHigh⟩ | ⟨hnmem, hb, _, _, _⟩
  · exact hρ.le.trans (le_max_left _ _)
  · have ht1 : 0 ≤ 4 * (P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 := by positivity
    have ht2 : 0 ≤ invBeta (P.β b) * tr.ρ k b := mul_nonneg (invBeta_nonneg (P.β b)) hρ.le
    have ht3 : 0 ≤ ((P.m b : ℝ) * tr.ρ k b * ‖tr.x k b - P.blockG b (tr.z k)‖) ^ 2 := sq_nonneg _
    have hdiv : tr.ρ k b ≤ cfg.θHigh / cfg.δHat :=
      (le_div_iff₀' cfg.δHat_pos).mpr (by linarith)
    exact hdiv.trans (le_max_of_le_right (le_max_left _ _))
  · have hnmem' : tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) := by rwa [tr.blockW_def]
    exact (hStep.step_le_ρHigh k b hb hnmem').trans (le_max_of_le_right (le_max_right _ _))

/-- Boundedness of $(\rho_b^k)_{k \in \mathbb{N}}$ for each $b \in \mathrm{Option}\,\iota$ under
`StepBounds`. -/
theorem isBounded_range_ρ (tr : AlgMainTrace P cfg) (hStep : StepBounds tr) (b : Option ι) :
    IsBounded (range fun k ↦ tr.ρ k b) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max cfg.ρHat (max (cfg.θHigh / cfg.δHat) (hStep.ρHigh b)), ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (tr.ρ_pos k b).le]
  exact tr.ρ_le_block_upper hStep k b

/-- Boundedness of $(x_b^k)_{k \in \mathbb{N}}$ for each $b \in \mathrm{Option}\,\iota$ when the
composite zero set is nonempty and `StepBounds` holds. -/
theorem isBounded_range_x (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    IsBounded (range fun k ↦ tr.x k b) := by
  let u : ℕ → BlockSpace H₀ H b := fun k ↦ P.blockG b (tr.z k)
  let s : ℕ → BlockSpace H₀ H b := fun k ↦
    u k + tr.ρ k b • tr.blockW k b - tr.ρ k b • (P.B b (u k) + P.C b (u k))
  have hu : IsBounded (range u) := by
    have h := (P.blockG b).lipschitzWith.isBounded_image (tr.isBounded_range_z hSol)
    rwa [← range_comp, Function.comp_def] at h
  obtain ⟨Cu, _, hCu⟩ := hu.exists_pos_norm_le
  obtain ⟨Cw, _, hCw⟩ := (tr.isBounded_range_blockW hSol b).exists_pos_norm_le
  obtain ⟨Cρ, hCρ_pos, hCρ⟩ := (tr.isBounded_range_ρ hStep b).exists_pos_norm_le
  have hs : IsBounded (range s) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Cu + Cρ * Cw + Cρ *
        (‖P.B b 0‖ + (P.ℓ b : ℝ) * Cu + ‖P.C b 0‖ + invBeta (P.β b) * Cu), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [s]
    have huk : ‖u k‖ ≤ Cu := hCu (u k) (mem_range_self k)
    have hwk : ‖tr.blockW k b‖ ≤ Cw := hCw (tr.blockW k b) (mem_range_self k)
    have hρ_pos : 0 < tr.ρ k b := tr.ρ_pos k b
    have hρk : tr.ρ k b ≤ Cρ := by
      have h := hCρ (tr.ρ k b) (mem_range_self k)
      rwa [Real.norm_of_nonneg hρ_pos.le] at h
    have hB_uk : ‖P.B b (u k)‖ ≤ ‖P.B b 0‖ + (P.ℓ b : ℝ) * Cu := by
      have hlip : ‖P.B b (u k) - P.B b 0‖ ≤ (P.ℓ b : ℝ) * ‖u k‖ := by
        simpa [dist_eq_norm] using (P.lipschitz_B b).dist_le_mul (u k) 0
      have htri : ‖P.B b (u k)‖ ≤ ‖P.B b 0‖ + ‖P.B b (u k) - P.B b 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (P.B b 0) (P.B b (u k) - P.B b 0)
      linarith [mul_le_mul_of_nonneg_left huk (NNReal.coe_nonneg (P.ℓ b))]
    have hC_uk : ‖P.C b (u k)‖ ≤ ‖P.C b 0‖ + invBeta (P.β b) * Cu := by
      have hlip : ‖P.C b (u k) - P.C b 0‖ ≤ invBeta (P.β b) * ‖u k‖ := by
        simpa [dist_eq_norm] using
          ((P.isCocoercive_C b).lipschitzWith (P.β_pos b)).dist_le_mul (u k) 0
      have htri : ‖P.C b (u k)‖ ≤ ‖P.C b 0‖ + ‖P.C b (u k) - P.C b 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (P.C b 0) (P.C b (u k) - P.C b 0)
      linarith [mul_le_mul_of_nonneg_left huk (invBeta_nonneg (P.β b))]
    have h1 := norm_sub_le (u k + tr.ρ k b • tr.blockW k b)
      (tr.ρ k b • (P.B b (u k) + P.C b (u k)))
    have h2 := norm_add_le (u k) (tr.ρ k b • tr.blockW k b)
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (norm_add_le (P.B b (u k)) (P.C b (u k))) hρ_pos.le
    have h4 : tr.ρ k b * ‖tr.blockW k b‖ ≤ Cρ * Cw :=
      mul_le_mul hρk hwk (norm_nonneg _) hCρ_pos.le
    have h5 : tr.ρ k b * (‖P.B b (u k)‖ + ‖P.C b (u k)‖) ≤
        Cρ * (‖P.B b 0‖ + (P.ℓ b : ℝ) * Cu + ‖P.C b 0‖ + invBeta (P.β b) * Cu) :=
      mul_le_mul hρk (by linarith) (by positivity) hCρ_pos.le
    linarith
  let xRes : ℕ → BlockSpace H₀ H b := fun k ↦
    MonotoneOperator.resolvent
      (MonotoneOperator.opAdd (P.A b)
        (MonotoneOperator.ofFun (MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) (u k))))
      (tr.ρ k b) (s k)
  have hxRes : IsBounded (range xRes) :=
    isBounded_range_resolvent_opAdd_linearization (P.isMaximalMonotone_A b) (P.contDiff_D b)
      (P.isMonotone_D b) (P.lipschitz_fderiv_D b) hs hu (fun k ↦ tr.ρ_pos k b)
      (tr.isBounded_range_ρ hStep b)
  obtain ⟨CxRes, _, hCxRes⟩ := hxRes.exists_pos_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨max Cu CxRes, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rcases tr.block_step k b with ⟨_, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨_, hb, _, hx, _⟩
  · rw [hx]
    exact (hCu (u k) (mem_range_self k)).trans (le_max_left _ _)
  · have hx_eq : tr.x k b = xRes k := by rw [hx]; rfl
    rw [hx_eq]
    exact (hCxRes (xRes k) (mem_range_self k)).trans (le_max_right _ _)
  · have hD0 : P.D b = 0 := P.D_eq_zero_of_notMem b hb
    have hlin0 : MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) (u k) = 0 := by
      ext v
      rw [MonotoneOperator.linearization_def, hD0]
      simp
    have hop : MonotoneOperator.opAdd (P.A b)
        (MonotoneOperator.ofFun
          (MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) (u k))) = P.A b := by
      rw [hlin0]
      ext z y
      simp [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
    have hx_eq : tr.x k b = xRes k := by
      dsimp only [xRes]
      rw [hop, hx]
      rfl
    rw [hx_eq]
    exact (hCxRes (xRes k) (mem_range_self k)).trans (le_max_right _ _)

private theorem exists_pos_norm_blockDiff_le (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ k : ℕ, ‖tr.x k b - P.blockG b (tr.z k)‖ ≤ Cd := by
  obtain ⟨Cx, hCx_pos, hCx⟩ := (tr.isBounded_range_x hSol hStep b).exists_pos_norm_le
  obtain ⟨Cz, hCz_pos, hCz⟩ := (tr.isBounded_range_z hSol).exists_pos_norm_le
  refine ⟨Cx + ‖P.blockG b‖ * Cz, by positivity, fun k ↦ ?_⟩
  have h1 : ‖tr.x k b‖ ≤ Cx := hCx _ (mem_range_self k)
  have h2 : ‖P.blockG b (tr.z k)‖ ≤ ‖P.blockG b‖ * Cz :=
    ((P.blockG b).le_opNorm (tr.z k)).trans
      (mul_le_mul_of_nonneg_left (hCz _ (mem_range_self k)) (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private theorem pos_quad_lower_bound {A B θ ρ : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hineq : θ ≤ A * ρ ^ 2 + B * ρ) :
    2 * θ / (B + √(B ^ 2 + 4 * A * θ)) ≤ ρ := by
  let S := √(B ^ 2 + 4 * A * θ)
  have hS_sq : S ^ 2 = B ^ 2 + 4 * A * θ := Real.sq_sqrt (by positivity)
  have hBS_pos : 0 < B + S := add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg _)
  let r := 2 * θ / (B + S)
  have hr_eq : A * r ^ 2 + B * r = θ := by
    have hmul : (B + S) ^ 2 * (A * r ^ 2 + B * r) = (B + S) ^ 2 * θ := by
      have hBS_ne : B + S ≠ 0 := hBS_pos.ne'
      dsimp only [r]
      calc (B + S) ^ 2 * (A * (2 * θ / (B + S)) ^ 2 + B * (2 * θ / (B + S)))
          = 4 * A * θ ^ 2 + 2 * B * θ * (B + S) := by field_simp [hBS_ne]; ring
        _ = (B ^ 2 + 4 * A * θ + B ^ 2 + 2 * B * S) * θ := by ring
        _ = (S ^ 2 + B ^ 2 + 2 * B * S) * θ := by rw [← hS_sq]
        _ = (B + S) ^ 2 * θ := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hBS_pos.ne') hmul
  by_contra hlt
  push Not at hlt
  have h1 : A * ρ ^ 2 ≤ A * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hlt.le 2) hA
  have h2 : B * ρ < B * r := mul_lt_mul_of_pos_left hlt hB
  linarith

/-- Existence of uniform strictly positive bounds $0 < \rho_{\min} \le \rho_b^k \le \rho_{\max}$
across all $k \in \mathbb{N}$ and $b \in \mathrm{Option}\,\iota$. -/
theorem exists_pos_ρ_bounds (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    ∃ ρMin ρMax : ℝ, 0 < ρMin ∧ ρMin ≤ ρMax ∧
      ∀ k : ℕ, ∀ b : Option ι, ρMin ≤ tr.ρ k b ∧ tr.ρ k b ≤ ρMax := by
  classical
  have hper : ∀ b : Option ι, ∃ lb ub : ℝ, 0 < lb ∧ lb ≤ ub ∧
      ∀ k : ℕ, lb ≤ tr.ρ k b ∧ tr.ρ k b ≤ ub := fun b ↦ by
    obtain ⟨Cd, hCd_pos, hCd⟩ := tr.exists_pos_norm_blockDiff_le hSol hStep b
    let Ab : ℝ := 4 * (P.ℓ b : ℝ) ^ 2 + ((P.m b : ℝ) * Cd) ^ 2
    let Bb : ℝ := invBeta (P.β b) + cfg.δHat
    let rSmooth : ℝ := 2 * cfg.θLow / (Bb + √(Bb ^ 2 + 4 * Ab * cfg.θLow))
    have hBb_pos : 0 < Bb := add_pos_of_nonneg_of_pos (invBeta_nonneg (P.β b)) cfg.δHat_pos
    have hrSmooth_pos : 0 < rSmooth :=
      div_pos (mul_pos zero_lt_two cfg.θLow_pos)
        (add_pos_of_pos_of_nonneg hBb_pos (Real.sqrt_nonneg _))
    let lb : ℝ := if b ∈ P.smoothSet then min cfg.ρHat rSmooth else min cfg.ρHat (hStep.ρLow b)
    let ub : ℝ := max cfg.ρHat (max (cfg.θHigh / cfg.δHat) (hStep.ρHigh b))
    have hlb_pos : 0 < lb := by
      dsimp only [lb]
      split_ifs with hb
      · exact lt_min cfg.ρHat_pos hrSmooth_pos
      · exact lt_min cfg.ρHat_pos (hStep.ρLow_pos b hb)
    have hbounds : ∀ k : ℕ, lb ≤ tr.ρ k b ∧ tr.ρ k b ≤ ub := fun k ↦ by
      refine ⟨?_, tr.ρ_le_block_upper hStep k b⟩
      rcases tr.block_step k b with
        ⟨_, hρ, _, _⟩ | ⟨_, hb, hρ, _, _, hθLow, _⟩ | ⟨hnmem, hb, _, _, _⟩
      · dsimp only [lb]
        split_ifs <;> exact (min_le_left _ _).trans hρ.symm.le
      · dsimp only [lb]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim]
        have hm_le : ((P.m b : ℝ) * tr.ρ k b * ‖tr.x k b - P.blockG b (tr.z k)‖) ^ 2 ≤
            ((P.m b : ℝ) * Cd) ^ 2 * (tr.ρ k b) ^ 2 := by
          have hbase : (P.m b : ℝ) * tr.ρ k b * ‖tr.x k b - P.blockG b (tr.z k)‖ ≤
              (P.m b : ℝ) * Cd * tr.ρ k b := by
            have h1 := mul_le_mul_of_nonneg_left (hCd k) (NNReal.coe_nonneg (P.m b))
            have h2 := mul_le_mul_of_nonneg_right h1 hρ.le
            linarith
          exact (pow_le_pow_left₀ (by positivity) hbase 2).trans_eq (mul_pow _ _ 2)
        have hquad : cfg.θLow ≤ Ab * (tr.ρ k b) ^ 2 + Bb * tr.ρ k b := by
          dsimp only [Ab, Bb]; linarith
        exact (min_le_right _ _).trans
          (pos_quad_lower_bound (by positivity) hBb_pos cfg.θLow_pos hρ hquad)
      · dsimp only [lb]
        rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim]
        have hnmem' : tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) := by rwa [tr.blockW_def]
        exact (min_le_right _ _).trans (hStep.ρLow_le_step k b hb hnmem')
    exact ⟨lb, ub, hlb_pos, (hbounds 0).1.trans (hbounds 0).2, hbounds⟩
  choose lb ub hlb_pos hlb_le_ub hbounds using hper
  have hne : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ none⟩
  refine ⟨Finset.univ.inf' hne lb, Finset.univ.sup' hne ub,
    (Finset.lt_inf'_iff hne).mpr fun b _ ↦ hlb_pos b,
    (Finset.inf'_le lb (Finset.mem_univ none)).trans
      ((hlb_le_ub none).trans (Finset.le_sup' ub (Finset.mem_univ none))),
    fun k b ↦ ⟨(Finset.inf'_le lb (Finset.mem_univ b)).trans (hbounds b k).1,
      (hbounds b k).2.trans (Finset.le_sup' ub (Finset.mem_univ b))⟩⟩

/-- Boundedness of $(y_b^k)_{k \in \mathbb{N}}$ for each $b \in \mathrm{Option}\,\iota$ when the
composite zero set is nonempty and `StepBounds` holds. -/
theorem isBounded_range_y (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    IsBounded (range fun k ↦ tr.y k b) := by
  obtain ⟨ρMin, _, hρMin_pos, _, hρBounds⟩ := tr.exists_pos_ρ_bounds hSol hStep
  obtain ⟨Cd, hCd_pos, hCd⟩ := tr.exists_pos_norm_blockDiff_le hSol hStep b
  obtain ⟨Cw, _, hCw⟩ := (tr.isBounded_range_blockW hSol b).exists_pos_norm_le
  refine isBounded_iff_forall_norm_le.mpr
    ⟨ρMin⁻¹ * Cd + Cw + (P.ℓ b : ℝ) * Cd + (P.m b : ℝ) / 2 * Cd ^ 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hwk : ‖tr.blockW k b‖ ≤ Cw := hCw _ (mem_range_self k)
  have hdk : ‖tr.x k b - P.blockG b (tr.z k)‖ ≤ Cd := hCd k
  have hinv_le : (tr.ρ k b)⁻¹ ≤ ρMin⁻¹ := inv_anti₀ hρMin_pos (hρBounds k b).1
  have hρ_pos : 0 < tr.ρ k b := tr.ρ_pos k b
  have hB_le : ‖P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))‖ ≤ (P.ℓ b : ℝ) * Cd := by
    have hlip : ‖P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))‖ ≤
        (P.ℓ b : ℝ) * ‖tr.x k b - P.blockG b (tr.z k)‖ := by
      simpa [dist_eq_norm] using (P.lipschitz_B b).dist_le_mul (tr.x k b) (P.blockG b (tr.z k))
    exact hlip.trans (mul_le_mul_of_nonneg_left hdk (NNReal.coe_nonneg _))
  have hsmul_le : ‖(tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b)‖ ≤ ρMin⁻¹ * Cd := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), norm_sub_rev]
    exact mul_le_mul hinv_le hdk (norm_nonneg _) (inv_nonneg.mpr hρMin_pos.le)
  have hm_nn : 0 ≤ (P.m b : ℝ) / 2 * Cd ^ 2 := by positivity
  have hℓ_nn : 0 ≤ (P.ℓ b : ℝ) * Cd := by positivity
  have hρCd_nn : 0 ≤ ρMin⁻¹ * Cd := by positivity
  rcases tr.block_step k b with ⟨_, _, _, hy⟩ | ⟨_, _, _, _, hy, _, _⟩ | ⟨_, _, _, _, hy⟩
  · have hy' : tr.y k b = tr.blockW k b := hy
    rw [hy']
    linarith
  · have hD_le : ‖P.D b (tr.x k b) -
        MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b))
          (P.blockG b (tr.z k)) (tr.x k b)‖ ≤ (P.m b : ℝ) / 2 * Cd ^ 2 := by
      have hrem := norm_sub_fderiv_linearization_le_of_lipschitzWith (P.contDiff_D b)
        (P.lipschitz_fderiv_D b) (tr.x k b) (P.blockG b (tr.z k))
      exact hrem.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdk 2) (by positivity))
    rw [hy]
    change ‖(tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b +
        (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))) +
        (P.D b (tr.x k b) -
          MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b))
            (P.blockG b (tr.z k)) (tr.x k b))‖ ≤ _
    have htri1 := norm_add_le
      ((tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b +
        (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))))
      (P.D b (tr.x k b) -
        MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b))
          (P.blockG b (tr.z k)) (tr.x k b))
    have htri2 := norm_add_le
      ((tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b)
      (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k)))
    have htri3 := norm_add_le
      ((tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b)) (tr.blockW k b)
    linarith
  · rw [hy]
    change ‖(tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b +
        (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k)))‖ ≤ _
    have htri1 := norm_add_le
      ((tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b)
      (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k)))
    have htri2 := norm_add_le
      ((tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b)) (tr.blockW k b)
    linarith

/-! ### 3. Uniform Quadratic Separator Lower Bounds -/

/-- Existence of uniform constants $c_1, c_2 > 0$ such that
$c_1 \|x_b^k - G_b z^k\|^2 + c_2 \|y_b^k - w_b^k\|^2 \le \Delta_b^k$ for all $k \in \mathbb{N}$
and $b \in \mathrm{Option}\,\iota$. -/
theorem exists_pos_delta_lower_bound (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, ∀ b : Option ι,
      c₁ * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
        c₂ * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤ tr.delta k b := by
  classical
  obtain ⟨ρMin, ρMax, hρMin_pos, hρMin_le_Max, hρBounds⟩ := tr.exists_pos_ρ_bounds hSol hStep
  have hρMax_pos : 0 < ρMax := hρMin_pos.trans_le hρMin_le_Max
  have h2_pos : 0 < 2 - cfg.θHigh := sub_pos.mpr cfg.θHigh_lt_two
  have hper : ∀ b : Option ι, ∃ c₁b c₂b : ℝ, 0 < c₁b ∧ 0 < c₂b ∧ ∀ k : ℕ,
      c₁b * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
        c₂b * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤ tr.delta k b := fun b ↦ by
    by_cases hb : b ∈ P.smoothSet
    · refine ⟨(2 - cfg.θHigh) / (4 * ρMax), ρMin / 2, by positivity, by positivity, fun k ↦
        tr.delta_ge_of_mem_smoothSet k hb (hρBounds k b).1 (hρBounds k b).2⟩
    · have h0 := tr.delta_ge_of_notMem_smoothSet_of_bounds 0 hb (hStep.ρLow_pos b hb)
        (hStep.ρLow_le_high b hb)
        (fun hnot ↦ ⟨hStep.ρLow_le_step 0 b hb hnot, hStep.step_le_ρHigh 0 b hb hnot⟩)
        (hStep.ρHigh_lt b hb)
      let α : ℝ := (2 : ℝ)⁻¹ * ((hStep.ρHigh b)⁻¹ - ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)))
      let γb : ℝ := (hStep.ρLow b / (1 + hStep.ρHigh b * (P.ℓ b : ℝ))) ^ 2
      have hα_pos : 0 < α := mul_pos (by positivity) h0.1
      have hρLow_pos : 0 < hStep.ρLow b := hStep.ρLow_pos b hb
      have hρHigh_pos : 0 < hStep.ρHigh b := hρLow_pos.trans_le (hStep.ρLow_le_high b hb)
      have hγb_pos : 0 < γb := sq_pos_of_pos (div_pos hρLow_pos (by positivity))
      refine ⟨α, α * γb, hα_pos, mul_pos hα_pos hγb_pos, fun k ↦ ?_⟩
      have hk := (tr.delta_ge_of_notMem_smoothSet_of_bounds k hb hρLow_pos
        (hStep.ρLow_le_high b hb)
        (fun hnot ↦ ⟨hStep.ρLow_le_step k b hb hnot, hStep.step_le_ρHigh k b hb hnot⟩)
        (hStep.ρHigh_lt b hb)).2
      calc α * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
            (α * γb) * ‖tr.y k b - tr.blockW k b‖ ^ 2
          = α * (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
              γb * ‖tr.y k b - tr.blockW k b‖ ^ 2) := by ring
        _ ≤ tr.delta k b := hk
  choose c₁f c₂f hc₁_pos hc₂_pos hdelta using hper
  have hne : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ none⟩
  refine ⟨Finset.univ.inf' hne c₁f, (Finset.lt_inf'_iff hne).mpr fun b _ ↦ hc₁_pos b,
    Finset.univ.inf' hne c₂f, (Finset.lt_inf'_iff hne).mpr fun b _ ↦ hc₂_pos b, fun k b ↦ ?_⟩
  have h1 : Finset.univ.inf' hne c₁f * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 ≤
      c₁f b * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (Finset.inf'_le c₁f (Finset.mem_univ b)) (sq_nonneg _)
  have h2 : Finset.univ.inf' hne c₂f * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤
      c₂f b * ‖tr.y k b - tr.blockW k b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (Finset.inf'_le c₂f (Finset.mem_univ b)) (sq_nonneg _)
  exact (add_le_add h1 h2).trans (hdelta b k)

/-- Existence of $c > 0$ such that
$c \sum_b (\|x_b^k - G_b z^k\|^2 + \|y_b^k - w_b^k\|^2) \le \varphi_k(p^k)$ for all
$k \in \mathbb{N}$. -/
theorem exists_pos_phiVal_lower_bound (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    ∃ c > 0, ∀ k : ℕ,
      c * ∑ b : Option ι,
        (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 + ‖tr.y k b - tr.blockW k b‖ ^ 2) ≤
        tr.phiVal k := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hdelta⟩ := tr.exists_pos_delta_lower_bound hSol hStep
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun k ↦ ?_⟩
  rw [tr.phiVal_eq_sum_delta k, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [mul_add]
  have h1 : min c₁ c₂ * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 ≤
      c₁ * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min c₁ c₂ * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤
      c₂ * ‖tr.y k b - tr.blockW k b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  exact (add_le_add h1 h2).trans (hdelta k b)

/-! ### 4. Bounded Separator Gradients and Asymptotic Regularity -/

/-- Existence of $\xi > 0$ such that $\|\nabla \varphi_k\|_\gamma \le \xi$ for all
$k \in \mathbb{N}$. -/
theorem exists_pos_norm_affineGrad_le (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    ∃ ξ > 0, ∀ k : ℕ, ‖affineGrad (tr.separator k)‖ ≤ ξ := by
  have hx_per : ∀ b : Option ι, ∃ Cx : ℝ, 0 < Cx ∧ ∀ k : ℕ, ‖tr.x k b‖ ≤ Cx := fun b ↦ by
    obtain ⟨Cx, hCx_pos, hCx⟩ := (tr.isBounded_range_x hSol hStep b).exists_pos_norm_le
    exact ⟨Cx, hCx_pos, fun k ↦ hCx _ (mem_range_self k)⟩
  have hy_per : ∀ b : Option ι, ∃ Cy : ℝ, 0 < Cy ∧ ∀ k : ℕ, ‖tr.y k b‖ ≤ Cy := fun b ↦ by
    obtain ⟨Cy, hCy_pos, hCy⟩ := (tr.isBounded_range_y hSol hStep b).exists_pos_norm_le
    exact ⟨Cy, hCy_pos, fun k ↦ hCy _ (mem_range_self k)⟩
  choose Cx _ hCx using hx_per
  choose Cy _ hCy using hy_per
  let Mv : ℝ := ∑ i : ι, ‖(P.G i).adjoint‖ * Cy (some i) + Cy none
  let Mu : ι → ℝ := fun i ↦ Cx (some i) + ‖P.G i‖ * Cx none
  let R : ℝ := cfg.γ⁻¹ * Mv ^ 2 + ∑ i : ι, (Mu i) ^ 2 + 1
  have hγ_inv_nn : 0 ≤ cfg.γ⁻¹ := inv_nonneg.mpr cfg.γ_pos.le
  have hR_pos : 0 < R := by
    dsimp only [R]
    have hsum_nn : 0 ≤ ∑ i : ι, (Mu i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith [mul_nonneg hγ_inv_nn (sq_nonneg Mv)]
  refine ⟨√R, Real.sqrt_pos.mpr hR_pos, fun k ↦ ?_⟩
  have hv_le : ‖tr.vecV k‖ ≤ Mv := by
    rw [tr.vecV_def]
    calc ‖∑ i : ι, (P.G i).adjoint (tr.y k (some i)) + tr.y k none‖
        ≤ ‖∑ i : ι, (P.G i).adjoint (tr.y k (some i))‖ + ‖tr.y k none‖ := norm_add_le _ _
      _ ≤ ∑ i : ι, ‖(P.G i).adjoint (tr.y k (some i))‖ + Cy none :=
          add_le_add (norm_sum_le _ _) (hCy none k)
      _ ≤ ∑ i : ι, ‖(P.G i).adjoint‖ * Cy (some i) + Cy none :=
          add_le_add_left (Finset.sum_le_sum fun i _ ↦
            ((P.G i).adjoint.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hCy (some i) k) (norm_nonneg _))) _
  have hu_sq_le : ∑ i : ι, ‖tr.vecU k i‖ ^ 2 ≤ ∑ i : ι, (Mu i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      have hui : ‖tr.vecU k i‖ ≤ Mu i := by
        rw [tr.vecU_apply]
        exact (norm_sub_le _ _).trans (add_le_add (hCx (some i) k)
          (((P.G i).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hCx none k) (norm_nonneg _))))
      exact pow_le_pow_left₀ (norm_nonneg _) hui 2
  have hpi_le : ‖affineGrad (tr.separator k)‖ ^ 2 ≤ R := by
    rw [tr.norm_affineGrad_separator_sq k, tr.piVal_def]
    have hv_sq : cfg.γ⁻¹ * ‖tr.vecV k‖ ^ 2 ≤ cfg.γ⁻¹ * Mv ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) hγ_inv_nn
    dsimp only [R]; linarith
  exact (Real.le_sqrt (norm_nonneg _) hR_pos.le).mpr hpi_le

/-- Extended-real limit superior bound $\limsup_{k \to \infty} \varphi_k(p^k) \le 0$. -/
theorem limsup_ereal_phiVal_le_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    Filter.limsup (fun k ↦ ((tr.phiVal k : ℝ) : EReal)) atTop ≤ 0 := by
  obtain ⟨ξ, hξ, hgrad⟩ := tr.exists_pos_norm_affineGrad_le hSol hStep
  have h := (tr.toSepProjTrace hSol).limsup_ereal_phi_le_zero hξ (by simpa using hgrad)
  simpa [tr.separator_iterP_eq_phiVal] using h

private theorem tendsto_block_residual_sq_sum_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    Tendsto (fun k ↦
      ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 + ‖tr.y k b - tr.blockW k b‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨ξ, hξ, hgrad⟩ := tr.exists_pos_norm_affineGrad_le hSol hStep
  have hmax : Tendsto (fun k ↦ max (tr.phiVal k) 0) atTop (𝓝 0) := by
    have h := (tr.toSepProjTrace hSol).tendsto_max_phi_zero hξ (by simpa using hgrad)
    simpa [tr.separator_iterP_eq_phiVal] using h
  obtain ⟨c, hc_pos, hphi_lb⟩ := tr.exists_pos_phiVal_lower_bound hSol hStep
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    (by simpa using hmax.const_mul c⁻¹)
  let g : Option ι → ℝ := fun j ↦
    ‖tr.x k j - P.blockG j (tr.z k)‖ ^ 2 + ‖tr.y k j - tr.blockW k j‖ ^ 2
  have hsingle : g b ≤ ∑ j : Option ι, g j :=
    Finset.single_le_sum (f := g) (fun j _ ↦ by dsimp only [g]; positivity) (Finset.mem_univ b)
  have hmul : c * g b ≤ max (tr.phiVal k) 0 :=
    ((mul_le_mul_of_nonneg_left hsingle hc_pos.le).trans (hphi_lb k)).trans (le_max_left _ _)
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
  rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hdiv

/-- Asymptotic primal residual regularity $x_b^k - G_b z^k \to 0$ as $k \to \infty$. -/
theorem tendsto_x_sub_blockG_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    Tendsto (fun k ↦ tr.x k b - P.blockG b (tr.z k)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
      (tr.tendsto_block_residual_sq_sum_zero hSol hStep b)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

/-- Asymptotic primal residual regularity $G_b z^k - x_b^k \to 0$ as $k \to \infty$. -/
theorem tendsto_blockG_sub_x_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    Tendsto (fun k ↦ P.blockG b (tr.z k) - tr.x k b) atTop (𝓝 0) := by
  have h := (tr.tendsto_x_sub_blockG_zero hSol hStep b).neg
  rw [neg_zero] at h
  exact h.congr fun _ ↦ neg_sub _ _

/-- Asymptotic dual residual regularity $y_b^k - w_b^k \to 0$ as $k \to \infty$. -/
theorem tendsto_y_sub_blockW_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    Tendsto (fun k ↦ tr.y k b - tr.blockW k b) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖tr.y k b - tr.blockW k b‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
      (tr.tendsto_block_residual_sq_sum_zero hSol hStep b)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

/-- Asymptotic dual residual regularity $w_b^k - y_b^k \to 0$ as $k \to \infty$. -/
theorem tendsto_blockW_sub_y_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (b : Option ι) :
    Tendsto (fun k ↦ tr.blockW k b - tr.y k b) atTop (𝓝 0) := by
  have h := (tr.tendsto_y_sub_blockW_zero hSol hStep b).neg
  rw [neg_zero] at h
  exact h.congr fun _ ↦ neg_sub _ _

private theorem tendsto_finset_sum_zero {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {f : α → ℕ → E}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Strong convergence to zero $\sum_{b \in \mathrm{Option}\,\iota} G_b^* y_b^k \to 0$ as
$k \to \infty$. -/
theorem tendsto_sum_adjoint_y_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    Tendsto (fun k ↦ ∑ b : Option ι, (P.blockG b).adjoint (tr.y k b)) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun k ↦ ∑ b : Option ι, (P.blockG b).adjoint (tr.y k b - tr.blockW k b))
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun b _ ↦ by
      have hc := ((P.blockG b).adjoint.continuous.tendsto 0).comp
        (tr.tendsto_y_sub_blockW_zero hSol hStep b)
      rwa [map_zero] at hc
  refine hsum.congr fun k ↦ ?_
  simp_rw [map_sub, Finset.sum_sub_distrib, tr.blockW_def,
    P.sum_adjoint_blockDual_eq_zero (tr.w k), sub_zero]

/-- Strong convergence to zero $v^k = \sum_{i \in \iota} G_i^* y_i^k + y_n^k \to 0$ as
$k \to \infty$. -/
theorem tendsto_vecV_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    Tendsto (fun k ↦ tr.vecV k) atTop (𝓝 0) := by
  refine (tr.tendsto_sum_adjoint_y_zero hSol hStep).congr fun k ↦ ?_
  rw [Fintype.sum_option, CompositeInclusion.blockG_none, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, tr.vecV_def, add_comm]
  rfl

/-- Strong convergence to zero $x_i^k - G_i x_n^k \to 0$ as $k \to \infty$ for every $i \in \iota$.
-/
theorem tendsto_x_sub_G_x_none_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) (i : ι) :
    Tendsto (fun k ↦ tr.x k (some i) - P.G i (tr.x k none)) atTop (𝓝 0) := by
  have h1 := tr.tendsto_x_sub_blockG_zero hSol hStep (some i)
  have h2 : Tendsto (fun k ↦ P.G i (P.blockG none (tr.z k) - tr.x k none)) atTop (𝓝 0) := by
    have hc := ((P.G i).continuous.tendsto 0).comp
      (tr.tendsto_blockG_sub_x_zero hSol hStep none)
    rwa [map_zero] at hc
  have hadd := h1.add h2
  rw [add_zero] at hadd
  refine hadd.congr fun k ↦ ?_
  rw [CompositeInclusion.blockG_some, CompositeInclusion.blockG_none,
    ContinuousLinearMap.id_apply, map_sub]
  abel

/-- Strong convergence to zero $u^k = (x_i^k - G_i x_n^k)_{i \in \iota} \to 0$ in
$\prod_{i \in \iota} H_i$ as $k \to \infty$. -/
theorem tendsto_vecU_zero (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    Tendsto (fun k ↦ tr.vecU k) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsq_sum : Tendsto (fun k ↦ ∑ i : ι, ‖tr.vecU k i‖ ^ 2) atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      have hn : Tendsto (fun k ↦ ‖tr.vecU k i‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tr.tendsto_x_sub_G_x_none_zero hSol hStep i)
      simpa using hn.pow 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_sum
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  change √(∑ i : ι, ‖(tr.vecU k).ofLp i‖ ^ 2) = ‖tr.vecU k‖
  rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]

end AlgMainTrace

end Papers.arxiv_2208_10680
