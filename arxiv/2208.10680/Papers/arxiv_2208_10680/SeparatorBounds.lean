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

public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Papers.arxiv_2208_10680.ExtendedSolutionSet

/-!
# Continuous Affine Separator Functionals and Per-Block Lower Bounds

Continuous affine hyperplane separators on the weighted extended space $\boldsymbol{\mathcal{H}}$,
blockwise inner-product decomposition, and quadratic per-block lower bounds on $\Delta_b^k$ for
backward, half-forward, and proximal-Newton steps under standard Lean axioms:

1. **Continuous affine separator functional**: continuous linear part `separatorCLM` and affine
   functional `separator` on $\boldsymbol{\mathcal{H}}$, blockwise sum decomposition, identity
   $\varphi_k = \sum_b \Delta_b^k$, and half-space separation $\varphi_k(p) \le 0$ for all
   $p \in \mathcal{S}$.
2. **Two-sided Lipschitz step bounds and $\Delta_b^k$ lower bounds**: two-sided norm bounds on
   $\rho_b^k (y_b^k - w_b^k)$ for non-smooth blocks $b \notin \mathcal{I}_{\mathcal{D}}$, and
   quadratic lower bounds on $\Delta_b^k$ across both $b \notin \mathcal{I}_{\mathcal{D}}$ and
   $b \in \mathcal{I}_{\mathcal{D}}$.

## Main declarations

* `AlgMainTrace.separatorCLM`, `AlgMainTrace.separatorCLM_def`, `AlgMainTrace.separatorCLM_apply`,
  `AlgMainTrace.separator`, `AlgMainTrace.separator_def`, `AlgMainTrace.separator_contLinear`,
  `AlgMainTrace.separator_apply`, `AlgMainTrace.separator_iterP_eq_phiVal`,
  `AlgMainTrace.separator_eq_sum_block`, `AlgMainTrace.phiVal_eq_sum_delta`,
  `AlgMainTrace.separator_le_zero_of_mem_extendedSolutionSet`
* `AlgMainTrace.norm_rho_smul_sub_bounds`,
  `AlgMainTrace.delta_ge_of_notMem_smoothSet_of_bounds`,
  `AlgMainTrace.delta_ge_of_notMem_smoothSet`,
  `AlgMainTrace.delta_ge_of_mem_smoothSet_of_bounds`,
  `AlgMainTrace.delta_ge_of_mem_smoothSet`

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`, Section 4):
* , , :
  `AlgMainTrace.separatorCLM`, `AlgMainTrace.separator`, `AlgMainTrace.separator_eq_sum_block`,
  `AlgMainTrace.phiVal_eq_sum_delta`,
  `AlgMainTrace.separator_le_zero_of_mem_extendedSolutionSet`.
* , : `AlgMainTrace.norm_rho_smul_sub_bounds`.
* , , :
  `AlgMainTrace.delta_ge_of_notMem_smoothSet_of_bounds`,
  `AlgMainTrace.delta_ge_of_notMem_smoothSet`,
  `AlgMainTrace.delta_ge_of_mem_smoothSet_of_bounds`,
  `AlgMainTrace.delta_ge_of_mem_smoothSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

namespace AlgMainTrace

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
  {P : CompositeInclusion H₀ H} {cfg : SplittingThresholds}

/-! ### 1. Continuous Affine Separator Functional and Blockwise Decomposition -/

/-- Continuous linear functional $p \mapsto \langle z, v^k \rangle + \sum_{i \in \iota}
\langle w_i, u_i^k \rangle$ representing the linear part of the separator $\varphi_k$. -/
noncomputable def separatorCLM (tr : AlgMainTrace P cfg) (k : ℕ) :
    ExtendedSpace cfg.γ H₀ H →L[ℝ] ℝ :=
  (innerSL ℝ (tr.vecV k)).comp (WeightedHilbertProd.fstCLM cfg.γ H₀ (PrimalSpace H)) +
    (innerSL ℝ (tr.vecU k)).comp (WeightedHilbertProd.sndCLM cfg.γ H₀ (PrimalSpace H))

/-- Definitional unfolding of `AlgMainTrace.separatorCLM`. -/
theorem separatorCLM_def (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.separatorCLM k =
      (innerSL ℝ (tr.vecV k)).comp (WeightedHilbertProd.fstCLM cfg.γ H₀ (PrimalSpace H)) +
        (innerSL ℝ (tr.vecU k)).comp (WeightedHilbertProd.sndCLM cfg.γ H₀ (PrimalSpace H)) :=
  rfl

/-- Evaluation of `AlgMainTrace.separatorCLM` at $p = (z, w) \in \boldsymbol{\mathcal{H}}$. -/
@[simp]
theorem separatorCLM_apply (tr : AlgMainTrace P cfg) (k : ℕ) (p : ExtendedSpace cfg.γ H₀ H) :
    tr.separatorCLM k p = ⟪p.fst, tr.vecV k⟫_ℝ + ∑ i : ι, ⟪p.snd i, tr.vecU k i⟫_ℝ := by
  rw [separatorCLM_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, WeightedHilbertProd.fstCLM_apply,
    WeightedHilbertProd.sndCLM_apply, innerSL_apply_apply, innerSL_apply_apply,
    real_inner_comm (tr.vecV k) p.fst, PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm (p.snd i) (tr.vecU k i)

/-- Continuous affine separator functional $\varphi_k : \boldsymbol{\mathcal{H}} \to \mathbb{R}$
generated at iteration $k$. -/
noncomputable def separator (tr : AlgMainTrace P cfg) (k : ℕ) :
    ExtendedSpace cfg.γ H₀ H →ᴬ[ℝ] ℝ :=
  (tr.separatorCLM k).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ExtendedSpace cfg.γ H₀ H)
      (-∑ b : Option ι, (⟪tr.x k b, tr.y k b⟫_ℝ +
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2))

/-- Definitional unfolding of `AlgMainTrace.separator`. -/
theorem separator_def (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.separator k =
      (tr.separatorCLM k).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (ExtendedSpace cfg.γ H₀ H)
          (-∑ b : Option ι, (⟪tr.x k b, tr.y k b⟫_ℝ +
            (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2)) :=
  rfl

/-- The continuous linear part of `AlgMainTrace.separator` is `AlgMainTrace.separatorCLM`. -/
@[simp]
theorem separator_contLinear (tr : AlgMainTrace P cfg) (k : ℕ) :
    (tr.separator k).contLinear = tr.separatorCLM k := by
  rw [separator_def]
  ext p
  simp

/-- Pointwise evaluation of the continuous affine separator $\varphi_k(p)$. -/
@[simp]
theorem separator_apply (tr : AlgMainTrace P cfg) (k : ℕ) (p : ExtendedSpace cfg.γ H₀ H) :
    tr.separator k p =
      ⟪p.fst, tr.vecV k⟫_ℝ + ∑ i : ι, ⟪p.snd i, tr.vecU k i⟫_ℝ -
        ∑ b : Option ι, (⟪tr.x k b, tr.y k b⟫_ℝ +
          (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2) := by
  rw [separator_def]
  change tr.separatorCLM k p +
      (-∑ b : Option ι, (⟪tr.x k b, tr.y k b⟫_ℝ +
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2)) = _
  rw [tr.separatorCLM_apply, sub_eq_add_neg]

/-- Evaluating the affine separator $\varphi_k$ at the current iterate $p^k = (z^k, w^k)$ recovers
the scalar quantity `phiVal k`. -/
theorem separator_iterP_eq_phiVal (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.separator k (tr.iterP k) = tr.phiVal k := by
  rw [tr.separator_apply, tr.phiVal_def, tr.iterP_fst, tr.iterP_snd]

/-- Blockwise sum representation
$\varphi_k(p) = \sum_b \bigl[\langle G_b z - x_b^k, y_b^k - w_b \rangle -
\frac{1}{4\beta_b} \|x_b^k - G_b z^k\|^2\bigr]$ for every $p = (z, w) \in
\boldsymbol{\mathcal{H}}$. -/
theorem separator_eq_sum_block (tr : AlgMainTrace P cfg) (k : ℕ)
    (p : ExtendedSpace cfg.γ H₀ H) :
    tr.separator k p =
      ∑ b : Option ι, (⟪P.blockG b p.fst - tr.x k b, tr.y k b - P.blockDual p.snd b⟫_ℝ -
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2) := by
  rw [tr.separator_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  suffices hinner :
      ⟪p.fst, tr.vecV k⟫_ℝ + ∑ i : ι, ⟪p.snd i, tr.vecU k i⟫_ℝ -
        ∑ b : Option ι, ⟪tr.x k b, tr.y k b⟫_ℝ =
      ∑ b : Option ι, ⟪P.blockG b p.fst - tr.x k b, tr.y k b - P.blockDual p.snd b⟫_ℝ by
    linarith
  rw [Fintype.sum_option (fun b ↦ ⟪tr.x k b, tr.y k b⟫_ℝ),
    Fintype.sum_option (fun b ↦ ⟪P.blockG b p.fst - tr.x k b, tr.y k b - P.blockDual p.snd b⟫_ℝ)]
  simp only [CompositeInclusion.blockG_none, ContinuousLinearMap.id_apply,
    CompositeInclusion.blockDual_none, CompositeInclusion.blockG_some,
    CompositeInclusion.blockDual_some]
  rw [P.lastDual_def, sub_neg_eq_add, tr.vecV_def]
  have hnone :
      ⟪p.fst - tr.x k none, tr.y k none + ∑ i : ι, (P.G i).adjoint (p.snd i)⟫_ℝ =
        ⟪p.fst, tr.y k none⟫_ℝ + ∑ i : ι, ⟪P.G i p.fst, p.snd i⟫_ℝ -
          ⟪tr.x k none, tr.y k none⟫_ℝ - ∑ i : ι, ⟪p.snd i, P.G i (tr.x k none)⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_sum, inner_sum]
    have hs1 : ∑ i : ι, ⟪p.fst, (P.G i).adjoint (p.snd i)⟫_ℝ =
        ∑ i : ι, ⟪P.G i p.fst, p.snd i⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦
        ContinuousLinearMap.adjoint_inner_right (P.G i) p.fst (p.snd i)
    have hs2 : ∑ i : ι, ⟪tr.x k none, (P.G i).adjoint (p.snd i)⟫_ℝ =
        ∑ i : ι, ⟪p.snd i, P.G i (tr.x k none)⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [hs1, hs2]
    ring
  have hsome :
      ∑ i : ι, ⟪P.G i p.fst - tr.x k (some i), tr.y k (some i) - p.snd i⟫_ℝ =
        ∑ i : ι, ⟪p.fst, (P.G i).adjoint (tr.y k (some i))⟫_ℝ -
          ∑ i : ι, ⟪P.G i p.fst, p.snd i⟫_ℝ -
          ∑ i : ι, ⟪tr.x k (some i), tr.y k (some i)⟫_ℝ +
          ∑ i : ι, ⟪p.snd i, tr.x k (some i)⟫_ℝ := by
    have hpt : ∀ i : ι,
        ⟪P.G i p.fst - tr.x k (some i), tr.y k (some i) - p.snd i⟫_ℝ =
          ((⟪p.fst, (P.G i).adjoint (tr.y k (some i))⟫_ℝ - ⟪P.G i p.fst, p.snd i⟫_ℝ) -
            ⟪tr.x k (some i), tr.y k (some i)⟫_ℝ) +
            ⟪p.snd i, tr.x k (some i)⟫_ℝ := fun i ↦ by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        ← ContinuousLinearMap.adjoint_inner_right (P.G i) p.fst (tr.y k (some i)),
        real_inner_comm (tr.x k (some i)) (p.snd i)]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hvecV :
      ⟪p.fst, ∑ i : ι, (P.G i).adjoint (tr.y k (some i)) + tr.y k none⟫_ℝ =
        ∑ i : ι, ⟪p.fst, (P.G i).adjoint (tr.y k (some i))⟫_ℝ + ⟪p.fst, tr.y k none⟫_ℝ := by
    rw [inner_add_right, inner_sum]
  have hvecU :
      ∑ i : ι, ⟪p.snd i, tr.vecU k i⟫_ℝ =
        ∑ i : ι, ⟪p.snd i, tr.x k (some i)⟫_ℝ - ∑ i : ι, ⟪p.snd i, P.G i (tr.x k none)⟫_ℝ := by
    simp_rw [tr.vecU_apply, inner_sub_right, Finset.sum_sub_distrib]
  rw [hnone, hsome, hvecV, hvecU]
  ring

/-- The iterate separator evaluation $\varphi_k = \varphi_k(p^k)$ equals the sum of the per-block
contributions $\sum_b \Delta_b^k$. -/
theorem phiVal_eq_sum_delta (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.phiVal k = ∑ b : Option ι, tr.delta k b := by
  rw [← tr.separator_iterP_eq_phiVal k, tr.separator_eq_sum_block k (tr.iterP k)]
  rfl

/-- Every point $p \in \mathcal{S}$ in the extended solution set satisfies the half-space
inequality $\varphi_k(p) \le 0$. -/
theorem separator_le_zero_of_mem_extendedSolutionSet (tr : AlgMainTrace P cfg) (k : ℕ)
    {p : ExtendedSpace cfg.γ H₀ H} (hp : p ∈ P.extendedSolutionSet cfg.γ) :
    tr.separator k p ≤ 0 := by
  rw [tr.separator_eq_sum_block k p]
  refine Finset.sum_nonpos fun b _ ↦ ?_
  have hb : P.blockDual p.snd b -
      (P.B b (P.blockG b p.fst) + P.C b (P.blockG b p.fst) + P.D b (P.blockG b p.fst)) ∈
      P.A b (P.blockG b p.fst) :=
    P.mem_blockT_iff.mp ((P.mem_extendedSolutionSet_iff.mp hp) b)
  have hle := tr.inner_sub_le_quarter_invBeta_of_mem_A k b hb
  have heq :
      tr.y k b -
        (P.B b (P.blockG b p.fst) + P.C b (P.blockG b p.fst) + P.D b (P.blockG b p.fst)) -
        (P.blockDual p.snd b -
          (P.B b (P.blockG b p.fst) + P.C b (P.blockG b p.fst) + P.D b (P.blockG b p.fst))) =
      tr.y k b - P.blockDual p.snd b := by abel
  rw [heq] at hle
  linarith

/-! ### 2. Step Norm Bounds and Per-Block $\Delta_b^k$ Lower Bounds -/

private theorem nonsmooth_step_sum_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) {u x wb yb bDiff : E}
    (hy : yb = ρ⁻¹ • (u - x) + wb + bDiff) :
    (x - u) + ρ • (yb - wb) = ρ • bDiff := by
  have hy_sub : yb - wb = ρ⁻¹ • (u - x) + bDiff := by
    rw [hy]
    abel
  rw [hy_sub, smul_add, smul_inv_smul₀ hρ]
  abel

/-- Two-sided Lipschitz norm bounds on $\rho_b^k (y_b^k - w_b^k)$ for non-smooth blocks
$b \notin \mathcal{I}_{\mathcal{D}}$:
$(1 - \rho_b^k \ell_b) \|x_b^k - G_b z^k\| \le \|\rho_b^k (y_b^k - w_b^k)\| \le
(1 + \rho_b^k \ell_b) \|x_b^k - G_b z^k\|$. -/
theorem norm_rho_smul_sub_bounds (tr : AlgMainTrace P cfg) (k : ℕ)
    {b : Option ι} (hb : b ∉ P.smoothSet) :
    (1 - tr.ρ k b * (P.ℓ b : ℝ)) * ‖tr.x k b - P.blockG b (tr.z k)‖ ≤
        ‖tr.ρ k b • (tr.y k b - tr.blockW k b)‖ ∧
      ‖tr.ρ k b • (tr.y k b - tr.blockW k b)‖ ≤
        (1 + tr.ρ k b * (P.ℓ b : ℝ)) * ‖tr.x k b - P.blockG b (tr.z k)‖ := by
  rcases tr.block_step k b with ⟨_, _, hx, hy⟩ | ⟨_, hb_mem, -⟩ | ⟨_, _, hρ, _, hy⟩
  · have hy' : tr.y k b = tr.blockW k b := hy
    rw [hx, hy', sub_self, sub_self, norm_zero, mul_zero, mul_zero, smul_zero, norm_zero]
    exact ⟨le_rfl, le_rfl⟩
  · exact (hb hb_mem).elim
  · let a := tr.x k b - P.blockG b (tr.z k)
    let d := tr.ρ k b • (tr.y k b - tr.blockW k b)
    have hsum : a + d = tr.ρ k b • (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))) :=
      nonsmooth_step_sum_eq hρ.ne' hy
    have hB_lip : ‖P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))‖ ≤ (P.ℓ b : ℝ) * ‖a‖ := by
      simpa [a, dist_eq_norm] using (P.lipschitz_B b).dist_le_mul (tr.x k b) (P.blockG b (tr.z k))
    have hsum_le : ‖a + d‖ ≤ tr.ρ k b * (P.ℓ b : ℝ) * ‖a‖ := by
      rw [hsum, norm_smul, Real.norm_of_nonneg hρ.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hB_lip hρ.le
    have htri1 : ‖a‖ ≤ ‖a + d‖ + ‖d‖ := by
      simpa using norm_sub_le (a + d) d
    have htri2 : ‖d‖ ≤ ‖a + d‖ + ‖a‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (a + d) a
    refine ⟨?_, ?_⟩ <;> linarith

private theorem neg_rho_mul_delta_eq (tr : AlgMainTrace P cfg) (k : ℕ) (b : Option ι) :
    -tr.ρ k b * tr.delta k b =
      (2 : ℝ)⁻¹ * ‖(tr.x k b - P.blockG b (tr.z k)) +
          tr.ρ k b • (tr.y k b - tr.blockW k b)‖ ^ 2 +
        (tr.ρ k b * (4 : ℝ)⁻¹ * invBeta (P.β b) - (2 : ℝ)⁻¹) *
          ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 -
        (2 : ℝ)⁻¹ * ‖tr.ρ k b • (tr.y k b - tr.blockW k b)‖ ^ 2 := by
  let a := tr.x k b - P.blockG b (tr.z k)
  let d := tr.ρ k b • (tr.y k b - tr.blockW k b)
  have hpol : ⟪a, d⟫_ℝ = (2 : ℝ)⁻¹ * ‖a + d‖ ^ 2 - (2 : ℝ)⁻¹ * ‖a‖ ^ 2 - (2 : ℝ)⁻¹ * ‖d‖ ^ 2 := by
    have hsq := norm_add_sq_real a d
    linarith
  have hin : -tr.ρ k b * ⟪P.blockG b (tr.z k) - tr.x k b, tr.y k b - tr.blockW k b⟫_ℝ =
      ⟪a, d⟫_ℝ := by
    have hneg : P.blockG b (tr.z k) - tr.x k b = -a := by dsimp only [a]; abel
    rw [hneg, inner_neg_left, neg_mul_neg, ← real_inner_smul_right]
  rw [tr.delta_def]
  change -tr.ρ k b *
      (⟪P.blockG b (tr.z k) - tr.x k b, tr.y k b - tr.blockW k b⟫_ℝ -
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖a‖ ^ 2) =
    (2 : ℝ)⁻¹ * ‖a + d‖ ^ 2 +
      (tr.ρ k b * (4 : ℝ)⁻¹ * invBeta (P.β b) - (2 : ℝ)⁻¹) * ‖a‖ ^ 2 -
      (2 : ℝ)⁻¹ * ‖d‖ ^ 2
  rw [mul_sub, hin, hpol]
  ring

private theorem inv_rho_sub_mul_norm_sq_le_delta (tr : AlgMainTrace P cfg) (k : ℕ)
    {b : Option ι} (hb : b ∉ P.smoothSet)
    (hnmem : tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)))
    (hprod_lt : tr.ρ k b * ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)) < 1) :
    ((tr.ρ k b)⁻¹ - ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ))) *
      ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 ≤ tr.delta k b := by
  rcases tr.block_step k b with ⟨hmem, -⟩ | ⟨_, hb_mem, -⟩ | ⟨_, _, hρ, _, hy⟩
  · exact (hnmem hmem).elim
  · exact (hb hb_mem).elim
  · set a := tr.x k b - P.blockG b (tr.z k)
    set d := tr.ρ k b • (tr.y k b - tr.blockW k b)
    set q := (4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)
    have hsum : a + d = tr.ρ k b • (P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))) :=
      nonsmooth_step_sum_eq hρ.ne' hy
    have hB_lip : ‖P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))‖ ≤ (P.ℓ b : ℝ) * ‖a‖ := by
      simpa [a, dist_eq_norm] using (P.lipschitz_B b).dist_le_mul (tr.x k b) (P.blockG b (tr.z k))
    have hsum_le : ‖a + d‖ ≤ tr.ρ k b * (P.ℓ b : ℝ) * ‖a‖ := by
      rw [hsum, norm_smul, Real.norm_of_nonneg hρ.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hB_lip hρ.le
    have hsum_sq : ‖a + d‖ ^ 2 ≤ (tr.ρ k b * (P.ℓ b : ℝ)) ^ 2 * ‖a‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      rwa [mul_pow] at hsq
    have h1_sub_nn : 0 ≤ 1 - tr.ρ k b * (P.ℓ b : ℝ) := by
      have hinv_nn : 0 ≤ (4 : ℝ)⁻¹ * invBeta (P.β b) :=
        mul_nonneg (by positivity) (invBeta_nonneg (P.β b))
      have hle : tr.ρ k b * (P.ℓ b : ℝ) ≤ tr.ρ k b * q :=
        mul_le_mul_of_nonneg_left (by dsimp only [q]; linarith) hρ.le
      linarith
    have hd_lb := (tr.norm_rho_smul_sub_bounds k hb).1
    change (1 - tr.ρ k b * (P.ℓ b : ℝ)) * ‖a‖ ≤ ‖d‖ at hd_lb
    have hd_sq : (1 - tr.ρ k b * (P.ℓ b : ℝ)) ^ 2 * ‖a‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg h1_sub_nn (norm_nonneg a)) hd_lb 2
      rwa [mul_pow] at hsq
    have hneg_delta : -tr.ρ k b * tr.delta k b ≤ (tr.ρ k b * q - 1) * ‖a‖ ^ 2 := by
      have hid := tr.neg_rho_mul_delta_eq k b
      change -tr.ρ k b * tr.delta k b =
        (2 : ℝ)⁻¹ * ‖a + d‖ ^ 2 +
          (tr.ρ k b * (4 : ℝ)⁻¹ * invBeta (P.β b) - (2 : ℝ)⁻¹) * ‖a‖ ^ 2 -
          (2 : ℝ)⁻¹ * ‖d‖ ^ 2 at hid
      have hcoef :
          (2 : ℝ)⁻¹ * ((tr.ρ k b * (P.ℓ b : ℝ)) ^ 2 * ‖a‖ ^ 2) +
            (tr.ρ k b * (4 : ℝ)⁻¹ * invBeta (P.β b) - (2 : ℝ)⁻¹) * ‖a‖ ^ 2 -
            (2 : ℝ)⁻¹ * ((1 - tr.ρ k b * (P.ℓ b : ℝ)) ^ 2 * ‖a‖ ^ 2) =
          (tr.ρ k b * q - 1) * ‖a‖ ^ 2 := by
        dsimp only [q]
        ring
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hneg_delta (inv_nonneg.mpr hρ.le)
    have h_lhs : (tr.ρ k b)⁻¹ * (-tr.ρ k b * tr.delta k b) = -tr.delta k b := by
      field_simp [hρ.ne']
    have h_rhs : (tr.ρ k b)⁻¹ * ((tr.ρ k b * q - 1) * ‖a‖ ^ 2) =
        (q - (tr.ρ k b)⁻¹) * ‖a‖ ^ 2 := by
      field_simp [hρ.ne']
    rw [h_lhs, h_rhs] at hdiv
    linarith

/-- Per-block quadratic lower bound on $\Delta_b^k$ for a non-smooth block
$b \notin \mathcal{I}_{\mathcal{D}}$ whose non-lucky step size lies in
$[\underline{\rho}_b, \overline{\rho}_b]$ with
$\overline{\rho}_b < ((4\beta_b)^{-1} + \ell_b)^{-1}$. -/
theorem delta_ge_of_notMem_smoothSet_of_bounds (tr : AlgMainTrace P cfg)
    (k : ℕ) {b : Option ι} (hb : b ∉ P.smoothSet) {ρLowb ρHighb : ℝ}
    (hρLow_pos : 0 < ρLowb) (hρLow_le : ρLowb ≤ ρHighb)
    (hstep_mem : tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) →
      ρLowb ≤ tr.ρ k b ∧ tr.ρ k b ≤ ρHighb)
    (hρHigh_lt : (ENNReal.ofReal ρHighb : ℝ≥0∞) <
      (ENNReal.ofReal ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)))⁻¹) :
    0 < ρHighb⁻¹ - ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)) ∧
      (2 : ℝ)⁻¹ * (ρHighb⁻¹ - ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ))) *
        (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
          (ρLowb / (1 + ρHighb * (P.ℓ b : ℝ))) ^ 2 *
            ‖tr.y k b - tr.blockW k b‖ ^ 2) ≤ tr.delta k b := by
  set q := (4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)
  have hρHigh_pos : 0 < ρHighb := hρLow_pos.trans_le hρLow_le
  have hq_nn : 0 ≤ q :=
    add_nonneg (mul_nonneg (by positivity) (invBeta_nonneg (P.β b))) (NNReal.coe_nonneg _)
  have hq_lt : q < ρHighb⁻¹ := (ennreal_ofReal_lt_inv_ofReal_iff hρHigh_pos hq_nn).mp hρHigh_lt
  have hc_pos : 0 < ρHighb⁻¹ - q := sub_pos.mpr hq_lt
  refine ⟨hc_pos, ?_⟩
  by_cases hlucky : tr.blockW k b ∈ P.blockT b (P.blockG b (tr.z k))
  · rcases tr.block_step k b with ⟨_, _, hx, hy⟩ | ⟨hnmem, -⟩ | ⟨hnmem, -⟩
    · have hy' : tr.y k b = tr.blockW k b := hy
      rw [tr.delta_def, hx, hy', sub_self, norm_zero, zero_pow two_ne_zero]
      simp
    · exact (hnmem hlucky).elim
    · exact (hnmem hlucky).elim
  · obtain ⟨hlow, hhigh⟩ := hstep_mem hlucky
    have hρ_pos : 0 < tr.ρ k b := tr.ρ_pos k b
    have hmul_lt1 : tr.ρ k b * q < 1 := by
      have hhigh_mul : ρHighb * q < 1 :=
        (ennreal_ofReal_lt_inv_ofReal_iff_mul_lt_one hρHigh_pos hq_nn).mp hρHigh_lt
      exact (mul_le_mul_of_nonneg_right hhigh hq_nn).trans_lt hhigh_mul
    have hmin1_step := tr.inv_rho_sub_mul_norm_sq_le_delta k hb hlucky hmul_lt1
    have hinv_le : ρHighb⁻¹ ≤ (tr.ρ k b)⁻¹ := inv_anti₀ hρ_pos hhigh
    have hminion1 : (ρHighb⁻¹ - q) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 ≤ tr.delta k b :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hinv_le q) (sq_nonneg _)).trans hmin1_step
    have hd_ub := (tr.norm_rho_smul_sub_bounds k hb).2
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at hd_ub
    have hdenom_pos : 0 < 1 + ρHighb * (P.ℓ b : ℝ) := by positivity
    have hy_le :
        ρLowb / (1 + ρHighb * (P.ℓ b : ℝ)) * ‖tr.y k b - tr.blockW k b‖ ≤
          ‖tr.x k b - P.blockG b (tr.z k)‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
      calc ρLowb * ‖tr.y k b - tr.blockW k b‖
          ≤ tr.ρ k b * ‖tr.y k b - tr.blockW k b‖ :=
            mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
        _ ≤ (1 + tr.ρ k b * (P.ℓ b : ℝ)) * ‖tr.x k b - P.blockG b (tr.z k)‖ := hd_ub
        _ ≤ (1 + ρHighb * (P.ℓ b : ℝ)) * ‖tr.x k b - P.blockG b (tr.z k)‖ :=
            mul_le_mul_of_nonneg_right
              (add_le_add_right (mul_le_mul_of_nonneg_right hhigh (NNReal.coe_nonneg _)) 1)
              (norm_nonneg _)
        _ = ‖tr.x k b - P.blockG b (tr.z k)‖ * (1 + ρHighb * (P.ℓ b : ℝ)) := mul_comm _ _
    have hy_sq :
        (ρLowb / (1 + ρHighb * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤
          ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hy_le 2
      rwa [mul_pow] at hsq
    have hminion2 :
        (ρHighb⁻¹ - q) *
          ((ρLowb / (1 + ρHighb * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2) ≤
          tr.delta k b :=
      (mul_le_mul_of_nonneg_left hy_sq hc_pos.le).trans hminion1
    have hhalf_add :
        (2 : ℝ)⁻¹ * (ρHighb⁻¹ - q) *
          (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
            (ρLowb / (1 + ρHighb * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2) =
        (2 : ℝ)⁻¹ * ((ρHighb⁻¹ - q) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
          (ρHighb⁻¹ - q) *
            ((ρLowb / (1 + ρHighb * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2)) := by
      ring
    rw [hhalf_add]
    linarith

/-- Global extrema lower bound on $\Delta_b^k$ for $b \notin \mathcal{I}_{\mathcal{D}}$ under
uniform `StepBounds`, expressed in terms of
$\underline{\rho} = \min_{j \notin \mathcal{I}_{\mathcal{D}}} \underline{\rho}_j$ and
$\overline{\rho} = \max_{j \notin \mathcal{I}_{\mathcal{D}}} \overline{\rho}_j$. -/
theorem delta_ge_of_notMem_smoothSet (tr : AlgMainTrace P cfg) (hStep : StepBounds tr)
    (k : ℕ) {b : Option ι} (hb : b ∉ P.smoothSet) :
    let ρLowMin := sInf (hStep.ρLow '' {j : Option ι | j ∉ P.smoothSet})
    let ρHighMax := sSup (hStep.ρHigh '' {j : Option ι | j ∉ P.smoothSet})
    (2 : ℝ)⁻¹ * (ρHighMax⁻¹ - ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ))) *
      (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
        (ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 *
          ‖tr.y k b - tr.blockW k b‖ ^ 2) ≤ tr.delta k b := by
  intro ρLowMin ρHighMax
  set q := (4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)
  have hper := tr.delta_ge_of_notMem_smoothSet_of_bounds k hb
    (hStep.ρLow_pos b hb) (hStep.ρLow_le_high b hb)
    (fun hnot ↦ ⟨hStep.ρLow_le_step k b hb hnot, hStep.step_le_ρHigh k b hb hnot⟩)
    (hStep.ρHigh_lt b hb)
  have hdelta_nn : 0 ≤ tr.delta k b := by
    have hpos := hper.1
    have hsum_nn :
        0 ≤ ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
          (hStep.ρLow b / (1 + hStep.ρHigh b * (P.ℓ b : ℝ))) ^ 2 *
            ‖tr.y k b - tr.blockW k b‖ ^ 2 := by positivity
    exact (mul_nonneg (mul_nonneg (by positivity) hpos.le) hsum_nn).trans hper.2
  rcases lt_or_ge (ρHighMax⁻¹ - q) 0 with hc_neg | hc_nn
  · have hsum_nn :
        0 ≤ ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
          (ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 *
            ‖tr.y k b - tr.blockW k b‖ ^ 2 := by positivity
    have hlhs_np :
        (2 : ℝ)⁻¹ * (ρHighMax⁻¹ - q) *
          (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
            (ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 *
              ‖tr.y k b - tr.blockW k b‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_neg.le) hsum_nn
    exact hlhs_np.trans hdelta_nn
  · by_cases hlucky : tr.blockW k b ∈ P.blockT b (P.blockG b (tr.z k))
    · rcases tr.block_step k b with ⟨_, _, hx, hy⟩ | ⟨hnmem, -⟩ | ⟨hnmem, -⟩
      · have hy' : tr.y k b = tr.blockW k b := hy
        rw [tr.delta_def, hx, hy', sub_self, norm_zero, zero_pow two_ne_zero]
        simp
      · exact (hnmem hlucky).elim
      · exact (hnmem hlucky).elim
    · have hlow_b : hStep.ρLow b ≤ tr.ρ k b := hStep.ρLow_le_step k b hb hlucky
      have hhigh_b : tr.ρ k b ≤ hStep.ρHigh b := hStep.step_le_ρHigh k b hb hlucky
      have hρ_pos : 0 < tr.ρ k b := tr.ρ_pos k b
      have hq_nn : 0 ≤ q :=
        add_nonneg (mul_nonneg (by positivity) (invBeta_nonneg (P.β b))) (NNReal.coe_nonneg _)
      have hmul_lt1 : tr.ρ k b * q < 1 := by
        have hρHighb_pos : 0 < hStep.ρHigh b :=
          (hStep.ρLow_pos b hb).trans_le (hStep.ρLow_le_high b hb)
        have hhigh_mul : hStep.ρHigh b * q < 1 :=
          (ennreal_ofReal_lt_inv_ofReal_iff_mul_lt_one hρHighb_pos hq_nn).mp (hStep.ρHigh_lt b hb)
        exact (mul_le_mul_of_nonneg_right hhigh_b hq_nn).trans_lt hhigh_mul
      have hmin1_step := tr.inv_rho_sub_mul_norm_sq_le_delta k hb hlucky hmul_lt1
      have hS_high_fin : Set.Finite (hStep.ρHigh '' {j : Option ι | j ∉ P.smoothSet}) :=
        Set.toFinite _
      have hS_low_fin : Set.Finite (hStep.ρLow '' {j : Option ι | j ∉ P.smoothSet}) :=
        Set.toFinite _
      have hle_max : tr.ρ k b ≤ ρHighMax :=
        hhigh_b.trans (le_csSup hS_high_fin.bddAbove ⟨b, hb, rfl⟩)
      have hinv_le : ρHighMax⁻¹ ≤ (tr.ρ k b)⁻¹ := inv_anti₀ hρ_pos hle_max
      have hminion1 : (ρHighMax⁻¹ - q) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 ≤ tr.delta k b :=
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hinv_le q) (sq_nonneg _)).trans hmin1_step
      have hρLowMin_pos : 0 < ρLowMin := by
        have hmem_inf : ρLowMin ∈ hStep.ρLow '' {j : Option ι | j ∉ P.smoothSet} :=
          Set.Nonempty.csInf_mem ⟨hStep.ρLow b, ⟨b, hb, rfl⟩⟩ hS_low_fin
        obtain ⟨j, hj_nmem, hj_eq⟩ := hmem_inf
        rw [← hj_eq]
        exact hStep.ρLow_pos j hj_nmem
      have hmin_le : ρLowMin ≤ tr.ρ k b :=
        (csInf_le hS_low_fin.bddBelow ⟨b, hb, rfl⟩).trans hlow_b
      have hρHighMax_pos : 0 < ρHighMax := hρ_pos.trans_le hle_max
      have hdenom_pos : 0 < 1 + ρHighMax * (P.ℓ b : ℝ) := by positivity
      have hd_ub := (tr.norm_rho_smul_sub_bounds k hb).2
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at hd_ub
      have hy_le :
          ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ)) * ‖tr.y k b - tr.blockW k b‖ ≤
            ‖tr.x k b - P.blockG b (tr.z k)‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
        calc ρLowMin * ‖tr.y k b - tr.blockW k b‖
            ≤ tr.ρ k b * ‖tr.y k b - tr.blockW k b‖ :=
              mul_le_mul_of_nonneg_right hmin_le (norm_nonneg _)
          _ ≤ (1 + tr.ρ k b * (P.ℓ b : ℝ)) * ‖tr.x k b - P.blockG b (tr.z k)‖ := hd_ub
          _ ≤ (1 + ρHighMax * (P.ℓ b : ℝ)) * ‖tr.x k b - P.blockG b (tr.z k)‖ :=
              mul_le_mul_of_nonneg_right
                (add_le_add_right (mul_le_mul_of_nonneg_right hle_max (NNReal.coe_nonneg _)) 1)
                (norm_nonneg _)
          _ = ‖tr.x k b - P.blockG b (tr.z k)‖ * (1 + ρHighMax * (P.ℓ b : ℝ)) := mul_comm _ _
      have hy_sq :
          (ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤
            ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hy_le 2
        rwa [mul_pow] at hsq
      have hminion2 :
          (ρHighMax⁻¹ - q) *
            ((ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2) ≤
            tr.delta k b :=
        (mul_le_mul_of_nonneg_left hy_sq hc_nn).trans hminion1
      have hhalf_add :
          (2 : ℝ)⁻¹ * (ρHighMax⁻¹ - q) *
            (‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
              (ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2) =
          (2 : ℝ)⁻¹ * ((ρHighMax⁻¹ - q) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
            (ρHighMax⁻¹ - q) *
              ((ρLowMin / (1 + ρHighMax * (P.ℓ b : ℝ))) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2)) := by
        ring
      rw [hhalf_add]
      linarith

/-- Per-block quadratic lower bound on $\Delta_b^k$ for an active smooth block
$b \in \mathcal{I}_{\mathcal{D}}$ whose non-lucky step size lies in $[\rho_{\min}, \rho_{\max}]$:
$\frac{2 - \overline{\theta}}{4 \rho_{\max}} \|x_b^k - G_b z^k\|^2 +
\frac{\rho_{\min}}{2} \|y_b^k - w_b^k\|^2 \le \Delta_b^k$. -/
theorem delta_ge_of_mem_smoothSet_of_bounds (tr : AlgMainTrace P cfg)
    (k : ℕ) {b : Option ι} (hb : b ∈ P.smoothSet) {ρMin ρMax : ℝ}
    (hstep_mem : tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) →
      ρMin ≤ tr.ρ k b ∧ tr.ρ k b ≤ ρMax) :
    (2 - cfg.θHigh) / (4 * ρMax) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
      ρMin / 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤ tr.delta k b := by
  rcases tr.block_step k b with
    ⟨_, _, hx, hy⟩ | ⟨hnmem, _, hρ, _, hy, _, hθHigh⟩ | ⟨_, hb_nmem, -⟩
  · have hy' : tr.y k b = tr.blockW k b := hy
    rw [tr.delta_def, hx, hy', sub_self, norm_zero, zero_pow two_ne_zero]
    simp
  · obtain ⟨hlow, hhigh⟩ := hstep_mem hnmem
    have hρMax_pos : 0 < ρMax := hρ.trans_le hhigh
    let a := tr.x k b - P.blockG b (tr.z k)
    let d := tr.ρ k b • (tr.y k b - tr.blockW k b)
    let bTerm := P.B b (tr.x k b) - P.B b (P.blockG b (tr.z k))
    let dTerm := P.D b (tr.x k b) -
      MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) (P.blockG b (tr.z k)) (tr.x k b)
    have hy_assoc :
        tr.y k b = (tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b +
          (bTerm + dTerm) := by
      rw [hy]
      change (tr.ρ k b)⁻¹ • (P.blockG b (tr.z k) - tr.x k b) + tr.blockW k b + bTerm + dTerm = _
      abel
    have hsum : a + d = tr.ρ k b • (bTerm + dTerm) :=
      nonsmooth_step_sum_eq hρ.ne' hy_assoc
    have hB_sq : ‖bTerm‖ ^ 2 ≤ (P.ℓ b : ℝ) ^ 2 * ‖a‖ ^ 2 := by
      have hlip : ‖bTerm‖ ≤ (P.ℓ b : ℝ) * ‖a‖ := by
        simpa [bTerm, a, dist_eq_norm] using
          (P.lipschitz_B b).dist_le_mul (tr.x k b) (P.blockG b (tr.z k))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rwa [mul_pow] at hsq
    have hD_sq : ‖dTerm‖ ^ 2 ≤ (P.m b : ℝ) ^ 2 / 4 * ‖a‖ ^ 4 := by
      have hrem : ‖dTerm‖ ≤ (P.m b : ℝ) / 2 * ‖a‖ ^ 2 :=
        norm_sub_fderiv_linearization_le_of_lipschitzWith (P.contDiff_D b) (P.lipschitz_fderiv_D b)
          (tr.x k b) (P.blockG b (tr.z k))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hrem 2
      calc ‖dTerm‖ ^ 2 ≤ ((P.m b : ℝ) / 2 * ‖a‖ ^ 2) ^ 2 := hsq
        _ = (P.m b : ℝ) ^ 2 / 4 * ‖a‖ ^ 4 := by ring
    have hhalf_sum :
        (2 : ℝ)⁻¹ * ‖a + d‖ ^ 2 ≤
          ((P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 +
            (P.m b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 / 4 * ‖a‖ ^ 2) * ‖a‖ ^ 2 := by
      have htri : ‖bTerm + dTerm‖ ^ 2 ≤ 2 * (‖bTerm‖ ^ 2 + ‖dTerm‖ ^ 2) := by
        have h1 : ‖bTerm + dTerm‖ ^ 2 ≤ (‖bTerm‖ + ‖dTerm‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        nlinarith [sq_nonneg (‖bTerm‖ - ‖dTerm‖)]
      have hnorm_ad : ‖a + d‖ ^ 2 = (tr.ρ k b) ^ 2 * ‖bTerm + dTerm‖ ^ 2 := by
        rw [hsum, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
      rw [hnorm_ad]
      have h1 :
          (2 : ℝ)⁻¹ * ((tr.ρ k b) ^ 2 * ‖bTerm + dTerm‖ ^ 2) ≤
            (tr.ρ k b) ^ 2 * (‖bTerm‖ ^ 2 + ‖dTerm‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left htri (sq_nonneg (tr.ρ k b))]
      have h2 :
          (tr.ρ k b) ^ 2 * (‖bTerm‖ ^ 2 + ‖dTerm‖ ^ 2) ≤
            (tr.ρ k b) ^ 2 * ((P.ℓ b : ℝ) ^ 2 * ‖a‖ ^ 2 + (P.m b : ℝ) ^ 2 / 4 * ‖a‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add hB_sq hD_sq) (sq_nonneg _)
      calc (2 : ℝ)⁻¹ * ((tr.ρ k b) ^ 2 * ‖bTerm + dTerm‖ ^ 2)
          ≤ (tr.ρ k b) ^ 2 * ((P.ℓ b : ℝ) ^ 2 * ‖a‖ ^ 2 + (P.m b : ℝ) ^ 2 / 4 * ‖a‖ ^ 4) :=
            h1.trans h2
        _ = ((P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 +
              (P.m b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 / 4 * ‖a‖ ^ 2) * ‖a‖ ^ 2 := by ring
    have hg_le :
        4 * (P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 + invBeta (P.β b) * tr.ρ k b +
          ((P.m b : ℝ) * tr.ρ k b * ‖a‖) ^ 2 ≤ cfg.θHigh := by
      have hδ_pos : 0 < cfg.δHat * tr.ρ k b := mul_pos cfg.δHat_pos hρ
      change 4 * (P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 + (invBeta (P.β b) + cfg.δHat) * tr.ρ k b +
        ((P.m b : ℝ) * tr.ρ k b * ‖a‖) ^ 2 ≤ cfg.θHigh at hθHigh
      linarith
    have hneg_delta :
        -tr.ρ k b * tr.delta k b ≤
          -((2 - cfg.θHigh) / 4) * ‖a‖ ^ 2 -
            (2 : ℝ)⁻¹ * (tr.ρ k b) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 := by
      have hid := tr.neg_rho_mul_delta_eq k b
      change -tr.ρ k b * tr.delta k b =
        (2 : ℝ)⁻¹ * ‖a + d‖ ^ 2 +
          (tr.ρ k b * (4 : ℝ)⁻¹ * invBeta (P.β b) - (2 : ℝ)⁻¹) * ‖a‖ ^ 2 -
          (2 : ℝ)⁻¹ * ‖d‖ ^ 2 at hid
      have hd_norm : ‖d‖ ^ 2 = (tr.ρ k b) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 := by
        dsimp only [d]
        rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
      have halg :
          ((P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 +
            (P.m b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 / 4 * ‖a‖ ^ 2) * ‖a‖ ^ 2 +
            (tr.ρ k b * (4 : ℝ)⁻¹ * invBeta (P.β b) - (2 : ℝ)⁻¹) * ‖a‖ ^ 2 =
          (4 : ℝ)⁻¹ *
            (4 * (P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 + invBeta (P.β b) * tr.ρ k b +
              ((P.m b : ℝ) * tr.ρ k b * ‖a‖) ^ 2 - 2) * ‖a‖ ^ 2 := by ring
      have hcoef_le :
          (4 : ℝ)⁻¹ *
            (4 * (P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 + invBeta (P.β b) * tr.ρ k b +
              ((P.m b : ℝ) * tr.ρ k b * ‖a‖) ^ 2 - 2) * ‖a‖ ^ 2 ≤
          -((2 - cfg.θHigh) / 4) * ‖a‖ ^ 2 := by
        have h1 :
            (4 : ℝ)⁻¹ *
              (4 * (P.ℓ b : ℝ) ^ 2 * (tr.ρ k b) ^ 2 + invBeta (P.β b) * tr.ρ k b +
                ((P.m b : ℝ) * tr.ρ k b * ‖a‖) ^ 2 - 2) ≤ -((2 - cfg.θHigh) / 4) := by
          linarith
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a‖)
      rw [hid, hd_norm]
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hneg_delta (inv_nonneg.mpr hρ.le)
    have h_lhs : (tr.ρ k b)⁻¹ * (-tr.ρ k b * tr.delta k b) = -tr.delta k b := by
      field_simp [hρ.ne']
    have h_rhs :
        (tr.ρ k b)⁻¹ *
          (-((2 - cfg.θHigh) / 4) * ‖a‖ ^ 2 -
            (2 : ℝ)⁻¹ * (tr.ρ k b) ^ 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2) =
        -((2 - cfg.θHigh) / (4 * tr.ρ k b) * ‖a‖ ^ 2 +
          tr.ρ k b / 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2) := by
      field_simp [hρ.ne']
      ring
    rw [h_lhs, h_rhs] at hdiv
    have hstep_lb :
        (2 - cfg.θHigh) / (4 * tr.ρ k b) * ‖a‖ ^ 2 +
          tr.ρ k b / 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤ tr.delta k b := by linarith
    have h2_pos : 0 < 2 - cfg.θHigh := sub_pos.mpr cfg.θHigh_lt_two
    have ht1 :
        (2 - cfg.θHigh) / (4 * ρMax) * ‖a‖ ^ 2 ≤
          (2 - cfg.θHigh) / (4 * tr.ρ k b) * ‖a‖ ^ 2 := by
      have hdiv_le : (2 - cfg.θHigh) / (4 * ρMax) ≤ (2 - cfg.θHigh) / (4 * tr.ρ k b) :=
        div_le_div_of_nonneg_left h2_pos.le (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg ‖a‖)
    have ht2 :
        ρMin / 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤
          tr.ρ k b / 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · exact (hb_nmem hb).elim

/-- Pointwise quadratic lower bound on $\Delta_b^k$ for an active smooth block
$b \in \mathcal{I}_{\mathcal{D}}$ when $\rho_{\min} \le \rho_b^k \le \rho_{\max}$. -/
theorem delta_ge_of_mem_smoothSet (tr : AlgMainTrace P cfg)
    (k : ℕ) {b : Option ι} (hb : b ∈ P.smoothSet) {ρMin ρMax : ℝ}
    (hlow : ρMin ≤ tr.ρ k b) (hhigh : tr.ρ k b ≤ ρMax) :
    (2 - cfg.θHigh) / (4 * ρMax) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 +
      ρMin / 2 * ‖tr.y k b - tr.blockW k b‖ ^ 2 ≤ tr.delta k b :=
  tr.delta_ge_of_mem_smoothSet_of_bounds k hb fun _ ↦ ⟨hlow, hhigh⟩

end AlgMainTrace

end Papers.arxiv_2208_10680
