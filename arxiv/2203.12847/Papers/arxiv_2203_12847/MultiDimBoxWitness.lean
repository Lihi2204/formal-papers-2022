module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12847.ObserverDesign

/-!
# Intended-Domain Witness with Degenerate Unstable Eigenvalues

This module constructs an explicit, non-degenerate `MixedLaplacianControlSystem` on
$H = U = \ell^2(\mathbb{N}, \mathbb{R})$ modeling the mixed Dirichlet–Neumann Laplacian on a
multi-dimensional domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) whose leading unstable
eigenvalue has geometric multiplicity $2$ ($\lambda_0 = \lambda_1 = -5/2 > \lambda_2 = -4 > \cdots
\to -\infty$), with destabilizing reaction coefficient $\mu = 3$ and unstable mode count $N = 2$.

This directly inhabits the multi-dimensional regime emphasized in Section 1 of Yusen Meng and
Hongyinping Feng, *"Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat
Equation"* (`unstable_heat.tex`, `arXiv:2203.12847`), where the
algebraic simplicity assumption of earlier work is dropped and both Theorem 3.2
and Theorem 5.1 (–) yield exponentially stable feedback and
observer semigroups.

## Main declarations

- `boxDegenerateEigval`: spectral sequence $\lambda_0 = \lambda_1 = -5/2$ and
  $\lambda_k = -(k + 2)$ for $k \ge 2$.
- `multiDimDegenerateSystem`: explicit `MixedLaplacianControlSystem` with repeated leading
  eigenvalue $\lambda_0 = \lambda_1 = -5/2$.
- `multiDimDegenerateSystem_unstableModesAssumption`: proof of `UnstableModesAssumption` for
  $\mu = 3$ and $N = 2$.
- `exists_degenerate_multiDim_stabilizer_and_observer`: joint non-vacuity theorem instantiating
  both Theorem 3.2 (`stateFeedback_exp_stable`) and Theorem 5.1
  (`observer_existsUnique_solution_and_exp_decay`) on `multiDimDegenerateSystem`.

## Source correspondence

Corresponds to Section 1, Section 3, and Section 5
(–) of `unstable_heat.tex`
(`arXiv:2203.12847`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2203_12847

/-- Spectral sequence with a repeated leading eigenvalue $\lambda_0 = \lambda_1 = -5/2$ and
strictly decreasing tail $\lambda_k = -(k + 2)$ for $k \ge 2$, modeling a multi-dimensional mixed
Dirichlet–Neumann Laplacian with degenerate unstable spectrum. -/
def boxDegenerateEigval (k : ℕ) : ℝ :=
  if k < 2 then -(5 / 2 : ℝ) else -((k : ℝ) + 2)

lemma boxDegenerateEigval_def (k : ℕ) :
    boxDegenerateEigval k = if k < 2 then -(5 / 2 : ℝ) else -((k : ℝ) + 2) := rfl

lemma boxDegenerateEigval_zero : boxDegenerateEigval 0 = -(5 / 2 : ℝ) := by
  simp [boxDegenerateEigval]

lemma boxDegenerateEigval_one : boxDegenerateEigval 1 = -(5 / 2 : ℝ) := by
  simp [boxDegenerateEigval]

lemma boxDegenerateEigval_two : boxDegenerateEigval 2 = -4 := by
  norm_num [boxDegenerateEigval]

lemma boxDegenerateEigval_neg (k : ℕ) : boxDegenerateEigval k < 0 := by
  dsimp [boxDegenerateEigval]
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k]

lemma boxDegenerateEigval_antitone : Antitone boxDegenerateEigval := by
  intro a b hab
  dsimp [boxDegenerateEigval]
  by_cases ha : a < 2 <;> by_cases hb : b < 2 <;> simp only [ha, hb, ↓reduceIte]
  · exact le_rfl
  · have hb2 : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr (Nat.not_lt.mp hb)
    linarith
  · exact absurd (hab.trans_lt hb) ha
  · have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith

lemma boxDegenerateEigval_tendsto_atBot : Tendsto boxDegenerateEigval atTop atBot := by
  simp only [Filter.tendsto_atBot, Filter.eventually_atTop]
  intro M
  obtain ⟨K, hK⟩ := exists_nat_ge (|M| + 3)
  refine ⟨max 2 K, fun k hk ↦ ?_⟩
  have hk2 : ¬ k < 2 := not_lt.mpr ((le_max_left 2 K).trans hk)
  have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_right 2 K).trans hk)
  simp only [boxDegenerateEigval, hk2, ↓reduceIte]
  linarith [neg_abs_le M]

/-- Positive spectral weights $\sigma_k = -\lambda_k > 0$ for `boxDegenerateEigval`. -/
def boxPosEigval (k : ℕ) : ℝ := -boxDegenerateEigval k

lemma boxPosEigval_pos (k : ℕ) : 0 < boxPosEigval k :=
  neg_pos.mpr (boxDegenerateEigval_neg k)

lemma boxPosEigval_ge_zero (k : ℕ) : boxPosEigval 0 ≤ boxPosEigval k :=
  neg_le_neg (boxDegenerateEigval_antitone (Nat.zero_le k))

/-- Diagonal Neumann-to-interior lifting $\Upsilon \in \mathcal{L}(\ell^2, \mathbb{H}^{1/2})$
mapping $e_k \mapsto \sigma_k^{-1} e_k$. -/
def boxNeumannMap :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ]
      HilbertBasis.stdL2Basis.HilbertScale boxPosEigval boxPosEigval_pos (1 / 2) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨HilbertBasis.stdL2Basis.repr.symm
          ⟨fun k ↦ (boxPosEigval k)⁻¹ * g k, by
            change Memℓp (fun k ↦ (boxPosEigval k)⁻¹ * g k) 2
            rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
            have hg2 : Summable fun k : ℕ ↦ (g k) ^ 2 := by
              have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp g.mem
              simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
              (hg2.mul_left (((boxPosEigval 0)⁻¹) ^ 2))
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
            have hinv : (boxPosEigval k)⁻¹ ≤ (boxPosEigval 0)⁻¹ :=
              inv_anti₀ (boxPosEigval_pos 0) (boxPosEigval_ge_zero k)
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.mpr (boxPosEigval_pos k).le) hinv 2)
              (sq_nonneg _)⟩,
          by
            rw [HilbertBasis.memHilbertScale_def]
            have hg2 : Summable fun k : ℕ ↦ (g k) ^ 2 := by
              have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp g.mem
              simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
            refine Summable.of_nonneg_of_le
              (fun k ↦ mul_nonneg (Real.rpow_nonneg (boxPosEigval_pos k).le _) (sq_nonneg _))
              (fun k ↦ ?_) (hg2.mul_left (boxPosEigval 0)⁻¹)
            simp only [HilbertBasis.stdL2Basis_repr_apply]
            change (boxPosEigval k) ^ (2 * (1 / 2 : ℝ)) * ((boxPosEigval k)⁻¹ * g k) ^ 2 ≤
              (boxPosEigval 0)⁻¹ * (g k) ^ 2
            have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
            have hσk : 0 < boxPosEigval k := boxPosEigval_pos k
            rw [hexp, Real.rpow_one]
            have hterm : boxPosEigval k * ((boxPosEigval k)⁻¹ * g k) ^ 2 =
                (boxPosEigval k)⁻¹ * (g k) ^ 2 := by
              field_simp [hσk.ne']
            rw [hterm]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ (boxPosEigval_pos 0) (boxPosEigval_ge_zero k)) (sq_nonneg _)⟩
      map_add' := fun g₁ g₂ ↦ by
        ext1
        apply HilbertBasis.stdL2Basis.repr.injective
        ext k
        simp only [HilbertBasis.HilbertScale.val_add, map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply]
        ring
      map_smul' := fun r g ↦ by
        ext1
        apply HilbertBasis.stdL2Basis.repr.injective
        ext k
        simp only [HilbertBasis.HilbertScale.val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, LinearIsometryEquiv.apply_symm_apply]
        ring }
    ((boxPosEigval 0)⁻¹ ^ (1 / 2 : ℝ))
    fun g ↦ by
      rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ∀ (hp : (fun k ↦ (boxPosEigval k)⁻¹ * g k) ∈ lp (fun _ : ℕ ↦ ℝ) 2),
          (HilbertBasis.stdL2Basis.hilbertScaleNorm boxPosEigval (1 / 2)
            (HilbertBasis.stdL2Basis.repr.symm
              ⟨fun k ↦ (boxPosEigval k)⁻¹ * g k, hp⟩)) ^ 2 ≤
          (((boxPosEigval 0)⁻¹ ^ (1 / 2 : ℝ)) * ‖g‖) ^ 2 := fun hp ↦ by
        rw [HilbertBasis.stdL2Basis.hilbertScaleNorm_sq (fun k ↦ (boxPosEigval_pos k).le)]
        have hg2 : Summable fun k : ℕ ↦ (g k) ^ 2 := by
          have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp g.mem
          simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
        have htsum_le : (∑' k : ℕ, (boxPosEigval k) ^ (2 * (1 / 2 : ℝ)) *
            (HilbertBasis.stdL2Basis.repr (HilbertBasis.stdL2Basis.repr.symm
              ⟨fun k ↦ (boxPosEigval k)⁻¹ * g k, hp⟩) k) ^ 2) ≤
            (boxPosEigval 0)⁻¹ * ∑' k : ℕ, (g k) ^ 2 := by
          rw [← tsum_mul_left]
          refine ((HilbertBasis.stdL2Basis.memHilbertScale_def boxPosEigval (1 / 2) _).mp
            (by rw [HilbertBasis.memHilbertScale_def]
                refine Summable.of_nonneg_of_le
                  (fun k ↦ mul_nonneg (Real.rpow_nonneg (boxPosEigval_pos k).le _) (sq_nonneg _))
                  (fun k ↦ ?_) (hg2.mul_left (boxPosEigval 0)⁻¹)
                simp only [HilbertBasis.stdL2Basis_repr_apply]
                change (boxPosEigval k) ^ (2 * (1 / 2 : ℝ)) * ((boxPosEigval k)⁻¹ * g k) ^ 2 ≤
                  (boxPosEigval 0)⁻¹ * (g k) ^ 2
                have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
                have hσk : 0 < boxPosEigval k := boxPosEigval_pos k
                rw [hexp, Real.rpow_one]
                have hterm : boxPosEigval k * ((boxPosEigval k)⁻¹ * g k) ^ 2 =
                    (boxPosEigval k)⁻¹ * (g k) ^ 2 := by
                  field_simp [hσk.ne']
                rw [hterm]
                exact mul_le_mul_of_nonneg_right
                  (inv_anti₀ (boxPosEigval_pos 0) (boxPosEigval_ge_zero k))
                  (sq_nonneg _))).tsum_le_tsum
            (fun k ↦ ?_) (hg2.mul_left (boxPosEigval 0)⁻¹)
          simp only [HilbertBasis.stdL2Basis_repr_apply]
          change (boxPosEigval k) ^ (2 * (1 / 2 : ℝ)) * ((boxPosEigval k)⁻¹ * g k) ^ 2 ≤
            (boxPosEigval 0)⁻¹ * (g k) ^ 2
          have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
          have hσk : 0 < boxPosEigval k := boxPosEigval_pos k
          rw [hexp, Real.rpow_one]
          have hterm : boxPosEigval k * ((boxPosEigval k)⁻¹ * g k) ^ 2 =
              (boxPosEigval k)⁻¹ * (g k) ^ 2 := by
            field_simp [hσk.ne']
          rw [hterm]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (boxPosEigval_pos 0) (boxPosEigval_ge_zero k)) (sq_nonneg _)
        have hparseval : ∑' k : ℕ, (g k) ^ 2 = ‖g‖ ^ 2 := by
          have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) g
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
          exact hlp.symm
        have hpow_half : ((boxPosEigval 0)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (boxPosEigval 0)⁻¹ := by
          rw [← Real.rpow_two, ← Real.rpow_mul (inv_nonneg.mpr (boxPosEigval_pos 0).le)]
          norm_num
        calc (∑' k : ℕ, (boxPosEigval k) ^ (2 * (1 / 2 : ℝ)) *
                (HilbertBasis.stdL2Basis.repr (HilbertBasis.stdL2Basis.repr.symm
                  ⟨fun k ↦ (boxPosEigval k)⁻¹ * g k, hp⟩) k) ^ 2)
            ≤ (boxPosEigval 0)⁻¹ * ∑' k : ℕ, (g k) ^ 2 := htsum_le
          _ = (((boxPosEigval 0)⁻¹ ^ (1 / 2 : ℝ)) * ‖g‖) ^ 2 := by
              rw [hparseval, mul_pow, hpow_half]
      have hle (v : lp (fun _ : ℕ ↦ ℝ) 2)
          (hv : HilbertBasis.stdL2Basis.hilbertScaleNorm boxPosEigval (1 / 2) v ^ 2 ≤
            (((boxPosEigval 0)⁻¹ ^ (1 / 2 : ℝ)) * ‖g‖) ^ 2) :
          HilbertBasis.stdL2Basis.hilbertScaleNorm boxPosEigval (1 / 2) v ≤
            ((boxPosEigval 0)⁻¹ ^ (1 / 2 : ℝ)) * ‖g‖ := by
        nlinarith [HilbertBasis.stdL2Basis.hilbertScaleNorm_nonneg boxPosEigval (1 / 2) v,
          mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (boxPosEigval_pos 0).le) (1 / 2 : ℝ))
            (norm_nonneg g)]
      exact hle _ (hsq _)

/-- Canonical embedding trace map $B^* \in \mathcal{L}(\mathbb{H}^{1/2}, \ell^2)$ for
`multiDimDegenerateSystem`. -/
def boxBoundaryTrace :
    HilbertBasis.stdL2Basis.HilbertScale boxPosEigval boxPosEigval_pos (1 / 2) →L[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2 :=
  (HilbertBasis.HilbertScale.zeroEquiv HilbertBasis.stdL2Basis boxPosEigval
      boxPosEigval_pos).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (HilbertBasis.HilbertScale.inclusionCLM HilbertBasis.stdL2Basis boxPosEigval boxPosEigval_pos
      (boxPosEigval_pos 0) boxPosEigval_ge_zero (by norm_num))

/-- Explicit `MixedLaplacianControlSystem` on $H = U = \ell^2(\mathbb{N}, \mathbb{R})$ with a
multiplicity-$2$ leading eigenvalue $\lambda_0 = \lambda_1 = -5/2$. -/
def multiDimDegenerateSystem :
    MixedLaplacianControlSystem (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) where
  φ := HilbertBasis.stdL2Basis
  eigval := boxDegenerateEigval
  eigval_neg := boxDegenerateEigval_neg
  eigval_antitone := boxDegenerateEigval_antitone
  eigval_tendsto_atBot := boxDegenerateEigval_tendsto_atBot
  neumannMap := boxNeumannMap
  boundaryTrace := boxBoundaryTrace
  green_identity g z := by
    rw [HilbertBasis.HilbertScale.inner_def, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [HilbertBasis.stdL2Basis_repr_apply, RCLike.inner_apply, conj_trivial]
    have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    have hσk : 0 < boxPosEigval k := boxPosEigval_pos k
    have hneu_k : (boxNeumannMap g).val k = (boxPosEigval k)⁻¹ * g k := by
      rw [← HilbertBasis.stdL2Basis_repr_apply]
      dsimp only [boxNeumannMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [HilbertBasis.stdL2Basis.repr.apply_symm_apply _]
    rw [hexp, Real.rpow_one]
    have hbox : -boxDegenerateEigval k = boxPosEigval k := rfl
    calc -boxDegenerateEigval k * (boxNeumannMap g).val k * z.val k
        = -boxDegenerateEigval k * ((boxPosEigval k)⁻¹ * g k) * z.val k :=
            congrArg (fun x ↦ -boxDegenerateEigval k * x * z.val k) hneu_k
      _ = (-boxDegenerateEigval k) * (boxPosEigval k)⁻¹ * (z.val k * g k) := by ring
      _ = boxPosEigval k * (boxPosEigval k)⁻¹ * (z.val k * g k) := by rw [hbox]
      _ = 1 * (z.val k * g k) := by rw [mul_inv_cancel₀ hσk.ne']
      _ = (boxBoundaryTrace z) k * g k := one_mul _
  unique_continuation_eigenspace _ u _ _ htr := by
    ext k
    exact congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x k) htr

@[simp]
lemma multiDimDegenerateSystem_φ :
    multiDimDegenerateSystem.φ = HilbertBasis.stdL2Basis := rfl

@[simp]
lemma multiDimDegenerateSystem_eigval :
    multiDimDegenerateSystem.eigval = boxDegenerateEigval := rfl

lemma multiDimDegenerateSystem_boundaryTrace (z) :
    multiDimDegenerateSystem.boundaryTrace z = boxBoundaryTrace z := rfl

/-- The leading unstable eigenvalue of `multiDimDegenerateSystem` has multiplicity at least $2$:
$\lambda_0 = \lambda_1 = -5/2$. -/
theorem multiDimDegenerateSystem_repeated_leading_eigval :
    multiDimDegenerateSystem.eigval 0 = multiDimDegenerateSystem.eigval 1 ∧
      multiDimDegenerateSystem.eigval 0 = -(5 / 2 : ℝ) := by
  simp only [multiDimDegenerateSystem_eigval]
  exact ⟨boxDegenerateEigval_zero.trans boxDegenerateEigval_one.symm, boxDegenerateEigval_zero⟩

/-- `multiDimDegenerateSystem` satisfies Assumption 1.1 with
$\mu = 3$ and $N = 2$ ($\lambda_0 + 3 = \lambda_1 + 3 = 1/2 > 0 > -1 = \lambda_2 + 3$). -/
theorem multiDimDegenerateSystem_unstableModesAssumption :
    MixedLaplacianControlSystem.UnstableModesAssumption multiDimDegenerateSystem 3 2 where
  μ_pos := by norm_num
  N_pos := by norm_num
  unstable_threshold := by
    change boxDegenerateEigval 1 + 3 ≥ 0
    rw [boxDegenerateEigval_one]
    norm_num
  stable_threshold := by
    change boxDegenerateEigval 2 + 3 < 0
    rw [boxDegenerateEigval_two]
    norm_num

/-- **Joint intended-domain non-vacuity witness**:
On `multiDimDegenerateSystem` with repeated unstable eigenvalue $\lambda_0 = \lambda_1 = -5/2$,
$\mu = 3$, $N = 2$, and $\alpha = 1/2$, both Theorem 3.2 (`stateFeedback_exp_stable`) and
Theorem 5.1 (`observer_existsUnique_solution_and_exp_decay`) hold simultaneously, yielding
exponentially stable state-feedback and observer semigroups on $H \times U$. -/
theorem exists_degenerate_multiDim_stabilizer_and_observer :
    ∃ (_L_N : Matrix (Fin 2) (Fin 2) ℝ)
      (T_fb T_obs : StronglyContinuousSemigroup
        (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2))
      (ω_fb ω_obs M_fb M_obs : ℝ),
      0 < ω_fb ∧ 1 ≤ M_fb ∧ T_fb.HasGrowthBound (-ω_fb) M_fb ∧
      0 < ω_obs ∧ 1 ≤ M_obs ∧ T_obs.HasGrowthBound (-ω_obs) M_obs := by
  have hass := multiDimDegenerateSystem_unstableModesAssumption
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ : ∀ k : ℕ, (1 / 2 : ℝ) + 3 + multiDimDegenerateSystem.eigval k ≠ 0 := by
    intro k
    rw [multiDimDegenerateSystem_eigval]
    dsimp only [boxDegenerateEigval]
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]; norm_num
    · simp only [hk, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (Nat.not_lt.mp hk)
      linarith
  obtain ⟨L_N, T_fb, ω_fb, M_fb, hhurw, hω_fb, hM_fb, hb_fb, _⟩ :=
    multiDimDegenerateSystem.stateFeedback_exp_stable hass hα hθ
  have hθ' : ∀ k : ℕ, -(1 / 2 : ℝ) - 3 ≠ multiDimDegenerateSystem.eigval k :=
    multiDimDegenerateSystem.neg_add_eigval_ne_of_add_add_ne_zero hθ
  obtain ⟨T_obs, ω_obs, M_obs, hω_obs, hM_obs, hb_obs, _⟩ :=
    multiDimDegenerateSystem.observer_exp_stable hass hα hθ' L_N hhurw
  exact ⟨L_N, T_fb, T_obs, ω_fb, ω_obs, M_fb, M_obs,
    hω_fb, hM_fb, hb_fb, hω_obs, hM_obs, hb_obs⟩

end Papers.arxiv_2203_12847
