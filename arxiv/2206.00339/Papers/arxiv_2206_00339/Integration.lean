module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v1), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_00339.AdaptiveStepping
public import Papers.arxiv_2206_00339.BackwardEuler
public import Papers.arxiv_2206_00339.JacobianSpectral
public import Papers.arxiv_2206_00339.Model
public import Papers.arxiv_2206_00339.RowMaskInterlacing

import Mathlib.Analysis.Matrix.PosDef

/-!
# End-to-End Center-Based Model Bridges, Algorithms, and Direct Instantiations

Connects the center-based model (`systemForce`, `systemPotential`, `cbmJacobian`,
`cbmFixedJacobian`, `subJacobian`, `forceAntisymMatrix`) to the analytical, spectral, and
numerical results of Lötstedt–Mathias (`arXiv:2206.00339v1`).

## Main declarations

- Jacobian assembly & linearization (`eq:dxeq`, `eq:Jacobian`, `eq:JacobianF`, `eq:subJacobian`):
  `cbmPairSubJacobian`, `cbmPairSubJacobian_1D_eq`, `cbmAllCoord`, `cbmAllBlocks`,
  `isSymm_cbmJacobian_of_systemForce`, `continuousAt_systemForce`, `hasFDerivAt_systemForce`,
  `hasFDerivAt_systemForce_joint`.
- Proposition 1 identity (`eq:poteqi2`): `indVec`, `indCoordVec`,
  `forceAntisymMatrix_mulVec_indVec`, `indCoordVec_dotProduct_forceAntisymMatrix`.
- Proliferation expansion & sign discrepancy (`eq:coordplus2`):
  `proliferation_neighbor_force_hasDerivAt`, `exists_eq_coordplus2_sign_discrepancy`.
- Algorithms I–II (`alg:SRFE`, `alg:SRFES`), multirate propagation (`eq:multistab`), displacement
  limit (`eq:limdisp`), exponential profile (`eq:k1`), Poisson comparison (Section 4.2.3), and
  CBM Theorems 1–3, Corollary 1, and witnesses: `srfeStep`, `srfeStep_dt_pos`,
  `srfeStep_localError_est`, `srfeStep_tendsto_localError_approx`, `srfeStep_rigidTransform`,
  `srfeStep_centerOfGravity`, `srfesStep`, `srfesStep_dt_pos`, `srfesStep_localError_est`,
  `srfesStep_dt_le_gershgorin_stab`, `srfesStep_dt_le_spectral_stab`,
  `srfesStep_stable_on_nonposEigenspace`, `mrfeLinearStep`, `mrfeLinearStep_eq_mul_pow`,
  `limdisp_vs_srfe_counterexamples`, `mrfe_k0_exact_of_exp_profile`,
  `poisson_work_le_deterministic_work`, `cbm_theorem1_potential_decay`,
  `cbm_theorem1_no_nonconstant_periodic`, `cbm_theorem1_eq_const_of_equilibrium`,
  `cbm_theorem1_tendsto_of_isolated_omegaLimit`, `witness_cbm_theorem1_twoCell3D`,
  `cbm_theorem2_adaptive_globalError`, `cbm_theorem3_dissipation`, `cbm_corollary1_convergence`,
  `cbm_corollary1_tendsto_of_neg_oneSidedLip`, `cbm_corollary1_tendsto_of_isolated_cluster_point`,
  `counterexample_eq_Dtbound2_global_nonunique`.

## Source correspondence

- `arXiv:2206.00339v1`: Section 2.3 (–), Section 2.4, Section 2.5, Section 3.1.1, Section 3.1.2,
  Section 3.2.2
  (, Theorem 2), Section 3.2.3,
  Section 3.3 (Theorem 3, Corollary 1, ), and Section 4.2.3.

## Formalization Notes

-  writes `+ A^{ij} δr = - A^{ij} r̂_{i,N+1} δr` for cell `i` and
  `- A^{ij} δr = + A^{ij} r̂_{i,N+1} δr` for cell `N+1`; `proliferation_neighbor_force_hasDerivAt`
  and `cbmPairSubJacobian` give opposite signs (`exists_eq_coordplus2_sign_discrepancy`).
- Corollary 1 asserts `x^{n+1} = x^n` from `x^n ∈ D` and
  `Δt λ_max(A(x^n)) < 1`; the implicit function theorem yields local uniqueness only, and global
  non-uniqueness occurs in a 2-cell 1D cubic CBM (`counterexample_eq_Dtbound2_global_nonunique`).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2206_00339

/-! ### 1. Full CBM Jacobian Assembly and Joint `(x, x₀)` Linearization -/

section FullJacobianAssembly

variable {d N N₀ : ℕ}

/-- Pairwise `d × d` Jacobian block `A^{ij}` between cell centers `u` and `v`. -/
noncomputable def cbmPairSubJacobian (g gp : ℝ → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  subJacobian (fun l ↦ relDir u v l) (gp (relDist u v)) (g (relDist u v) / relDist u v)

theorem cbmPairSubJacobian_def (g gp : ℝ → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    cbmPairSubJacobian g gp u v = subJacobian (fun l ↦ relDir u v l) (gp (relDist u v))
      (g (relDist u v) / relDist u v) := rfl

/-- Symmetry of `cbmPairSubJacobian` under swapping `u` and `v`. -/
theorem cbmPairSubJacobian_swap (g gp : ℝ → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    cbmPairSubJacobian g gp v u = cbmPairSubJacobian g gp u v := by
  rw [cbmPairSubJacobian_def, cbmPairSubJacobian_def, relDist_comm]
  rw [show (fun l ↦ relDir v u l) = -fun l ↦ relDir u v l by ext l; rw [relDir_swap]; rfl,
    subJacobian_neg_dir]

private lemma relDist_finOne_eq (a b : EuclideanSpace ℝ (Fin 1)) :
    relDist a b = |b 0 - a 0| := by
  rw [relDist_def, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- In 1D, the pairwise Jacobian block entry `cbmPairSubJacobian g gp' u v 0 0` equals `0`
when `u = v` and `gp' (relDist u v)` when `u ≠ v`. -/
theorem cbmPairSubJacobian_1D_eq {g gp' : ℝ → ℝ} (u v : EuclideanSpace ℝ (Fin 1)) :
    cbmPairSubJacobian g gp' u v 0 0 = if u = v then 0 else gp' (relDist u v) := by
  rw [cbmPairSubJacobian_def, subJacobian_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hsq := congrArg (· ^ 2) (norm_relDir_of_ne huv)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
    have hdir : relDir u v 0 * relDir u v 0 = 1 := by
      simpa [Finset.univ_unique, Real.norm_eq_abs, sq_abs, sq] using hsq
    simp [huv, hdir]

/-- Combined free-and-fixed coordinate lookup on `Fin (N + N₀)`. -/
noncomputable def cbmAllCoord (x : EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (j : Fin (N + N₀)) : EuclideanSpace ℝ (Fin d) :=
  if h : j.1 < N then cellCoord x ⟨j.1, h⟩ else x₀ ⟨j.1 - N, by omega⟩

theorem cbmAllCoord_def (x : EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (j : Fin (N + N₀)) :
    cbmAllCoord x x₀ j =
      if h : j.1 < N then cellCoord x ⟨j.1, h⟩ else x₀ ⟨j.1 - N, by omega⟩ := rfl

@[simp, grind =] theorem cbmAllCoord_castAdd (x : EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    cbmAllCoord x x₀ (Fin.castAdd N₀ j) = cellCoord x j := by
  rw [cbmAllCoord_def, dite_eq_left (by simp : (Fin.castAdd N₀ j).1 < N)]; rfl

@[simp, grind =] theorem cbmAllCoord_natAdd (x : EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (m : Fin N₀) :
    cbmAllCoord x x₀ (Fin.natAdd N m) = x₀ m := by
  rw [cbmAllCoord_def, dite_eq_right (by simp : ¬(Fin.natAdd N m).1 < N)]; congr 1; ext; simp

/-- All pairwise Jacobian blocks `A^{ij}` (`i : Fin N`, `j : Fin (N + N₀)`) at `(x, x₀)`. -/
noncomputable def cbmAllBlocks (g gp : ℝ → ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) (j : Fin (N + N₀)) :
    Matrix (Fin d) (Fin d) ℝ :=
  cbmPairSubJacobian g gp (cellCoord x i) (cbmAllCoord x x₀ j)

theorem cbmAllBlocks_def (g gp : ℝ → ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) (j : Fin (N + N₀)) :
    cbmAllBlocks g gp x₀ x i j =
      cbmPairSubJacobian g gp (cellCoord x i) (cbmAllCoord x x₀ j) := rfl

/-- `cbmJacobian (cbmAllBlocks g gp x₀ x)` is symmetric for all `g, gp, x₀, x`. -/
theorem isSymm_cbmJacobian_of_systemForce (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    (cbmJacobian (cbmAllBlocks g gp x₀ x)).IsSymm :=
  isSymm_cbmJacobian (fun _ _ ↦ isSymm_subJacobian _ _ _) fun i j _ ↦ by
    rw [cbmAllBlocks_def, cbmAllBlocks_def, cbmAllCoord_castAdd, cbmAllCoord_castAdd,
      cbmPairSubJacobian_swap]

private lemma pairForce_eq_radialForce (g : ℝ → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    pairForce g u v = (g ‖v - u‖ / ‖v - u‖) • (v - u) := by
  rw [pairForce_def, relDir_def, relDist_def, relPos_def, smul_smul, div_eq_mul_inv]

private lemma hasFDerivAt_radialForce_diff {g : ℝ → ℝ} {gp : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₁ φ₂ : E → EuclideanSpace ℝ (Fin d)} {D₁ D₂ : E →L[ℝ] EuclideanSpace ℝ (Fin d)} {p : E}
    (hne : φ₁ p ≠ φ₂ p) (h1 : HasFDerivAt φ₁ D₁ p) (h2 : HasFDerivAt φ₂ D₂ p)
    (hg : HasDerivAt g gp (relDist (φ₁ p) (φ₂ p))) :
    HasFDerivAt (fun z ↦ pairForce g (φ₁ z) (φ₂ z))
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (cbmPairSubJacobian g (fun _ ↦ gp) (φ₁ p) (φ₂ p))).comp (D₂ - D₁)) p := by
  rw [show (fun z ↦ pairForce g (φ₁ z) (φ₂ z)) =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (g ‖w‖ / ‖w‖) • w) ∘ fun z ↦ φ₂ z - φ₁ z from
    funext fun z ↦ pairForce_eq_radialForce g (φ₁ z) (φ₂ z), cbmPairSubJacobian_def]
  have hdist : ‖φ₂ p - φ₁ p‖ = relDist (φ₁ p) (φ₂ p) := by rw [relDist_def]
  have hrad := hasFDerivAt_radialForce (sub_ne_zero.mpr hne.symm) (hdist ▸ hg)
  rw [show (fun l ↦ (‖φ₂ p - φ₁ p‖⁻¹ • (φ₂ p - φ₁ p)) l) = fun l ↦ relDir (φ₁ p) (φ₂ p) l from
    funext fun l ↦ by simp [relDir_def, relDist_def, relPos_def], hdist] at hrad
  exact hrad.comp p (h2.sub h1)

/-- Fréchet derivative of `z ↦ pairForce g u z` at `v ≠ u`. -/
theorem hasFDerivAt_pairForce_right {g : ℝ → ℝ} {gp : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (huv : u ≠ v) (hg : HasDerivAt g gp (relDist u v)) :
    HasFDerivAt (fun z ↦ pairForce g u z)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (cbmPairSubJacobian g (fun _ ↦ gp) u v)) v := by
  simpa using hasFDerivAt_radialForce_diff (φ₁ := fun _ ↦ u) (φ₂ := id) huv
    (hasFDerivAt_const u v) (hasFDerivAt_id v) hg

/-- Fréchet derivative of `z ↦ pairForce g z v` at `u ≠ v`. -/
theorem hasFDerivAt_pairForce_left {g : ℝ → ℝ} {gp : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (huv : u ≠ v) (hg : HasDerivAt g gp (relDist u v)) :
    HasFDerivAt (fun z ↦ pairForce g z v)
      (-Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (cbmPairSubJacobian g (fun _ ↦ gp) u v)) u := by
  simpa [ContinuousLinearMap.comp_neg] using
    hasFDerivAt_radialForce_diff (φ₁ := id) (φ₂ := fun _ ↦ v) huv
      (hasFDerivAt_id u) (hasFDerivAt_const v u) hg

private lemma hasFDerivAt_of_cellCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → EuclideanSpace ℝ (Fin N × Fin d)} {D : Fin N → E →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {p : E} (hcell : ∀ i : Fin N, HasFDerivAt (fun z ↦ cellCoord (Φ z) i) (D i) p) :
    HasFDerivAt Φ
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin d ↦ ℝ)).symm.toContinuousLinearMap
        |>.comp (ContinuousLinearMap.pi fun q : Fin N × Fin d ↦
          (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) q.2).comp (D q.1))) p := by
  have hpi : HasFDerivAt (fun z (q : Fin N × Fin d) ↦ (cellCoord (Φ z) q.1).ofLp q.2)
      (ContinuousLinearMap.pi fun q ↦
        (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) q.2).comp (D q.1)) p :=
    hasFDerivAt_pi.mpr fun q ↦ by
      simpa [Function.comp_def] using
        (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) q.2).hasFDerivAt.comp p (hcell q.1)
  have htot :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin d ↦ ℝ)).symm.hasFDerivAt.comp p hpi
  rwa [show (⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin d ↦ ℝ)).symm ∘
      fun z q ↦ (cellCoord (Φ z) q.1).ofLp q.2) = Φ from
    funext fun z ↦ by ext ⟨i, k⟩; rfl] at htot

private lemma cbmJacobian_cellCoord_eq (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (Matrix.toEuclideanCLM (n := Fin N × Fin d) (𝕜 := ℝ) (cbmJacobian Aij) v) i =
      (∑ j ∈ Finset.univ.erase i,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Aij i (Fin.castAdd N₀ j)))
          (cellCoord v j - cellCoord v i)) +
      ∑ m : Fin N₀, -(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (Aij i (Fin.natAdd N m))) (cellCoord v i) := by
  ext k
  rw [cellCoord_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [cbmJacobian_apply, ↓reduceIte]
  have hdiag : (∑ l : Fin d, (-(∑ j : Fin (N + N₀),
      if j.1 = i.1 then 0 else Aij i j k l)) * v (i, l)) =
      -(∑ j ∈ Finset.univ.erase i, ∑ l : Fin d, Aij i (Fin.castAdd N₀ j) k l * v (i, l)) -
        ∑ m : Fin N₀, ∑ l : Fin d, Aij i (Fin.natAdd N m) k l * v (i, l) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, Fin.sum_univ_add, neg_add, sub_eq_add_neg]; congr 1
    · rw [neg_inj, ← Finset.add_sum_erase (s := Finset.univ) _ (Finset.mem_univ i)]
      simp only [Fin.val_castAdd, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l _ ↦ by
        simp [Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1]
    · rw [neg_inj]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        simp [Fin.val_natAdd, show N + m.1 ≠ i.1 by omega]
  have hoff : (∑ j ∈ Finset.univ.erase i, ∑ l : Fin d,
      (if i = j then -(∑ m : Fin (N + N₀), if m.1 = i.1 then 0 else Aij i m k l)
       else Aij i (Fin.castAdd N₀ j) k l) * v (j, l)) =
      ∑ j ∈ Finset.univ.erase i, ∑ l : Fin d, Aij i (Fin.castAdd N₀ j) k l * v (j, l) :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp [(Finset.mem_erase.mp hj).1.symm]
  rw [hdiag, hoff]; simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, map_sub,
    PiLp.sub_apply, Finset.sum_sub_distrib, PiLp.neg_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, cellCoord_apply, Finset.sum_neg_distrib]; ring

/-- **Full CBM Jacobian identity** (`eq:Jacobian`, `eq:subJacobian`): at any configuration `x`
with distinct free-free and free-fixed centers where `g` is differentiable at every pair distance,
the Fréchet derivative of `systemForce g x₀` at `x` is
`Matrix.toEuclideanCLM (cbmJacobian (cbmAllBlocks g gp x₀ x))`. -/
theorem hasFDerivAt_systemForce {g gp : ℝ → ℝ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hfree : ∀ i j : Fin N, i ≠ j → cellCoord x i ≠ cellCoord x j)
    (hfixed : ∀ (i : Fin N) (m : Fin N₀), cellCoord x i ≠ x₀ m)
    (hg_free : ∀ i j : Fin N, i ≠ j →
      HasDerivAt g (gp (relDist (cellCoord x i) (cellCoord x j)))
        (relDist (cellCoord x i) (cellCoord x j)))
    (hg_fixed : ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord x i) (x₀ m))) (relDist (cellCoord x i) (x₀ m))) :
    HasFDerivAt (systemForce g x₀)
      (Matrix.toEuclideanCLM (n := Fin N × Fin d) (𝕜 := ℝ)
        (cbmJacobian (cbmAllBlocks g gp x₀ x))) x := by
  let Aij := cbmAllBlocks g gp x₀ x
  have hcell : ∀ i : Fin N, HasFDerivAt (fun z ↦ cellCoord (systemForce g x₀ z) i)
      ((∑ j ∈ Finset.univ.erase i,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Aij i (Fin.castAdd N₀ j))).comp
            (cellCoordCLM N d j - cellCoordCLM N d i)) +
        ∑ m : Fin N₀,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Aij i (Fin.natAdd N m))).comp
            (-cellCoordCLM N d i)) x := fun i ↦ by
    rw [show (fun z ↦ cellCoord (systemForce g x₀ z) i) = fun z ↦
        (∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord z i) (cellCoord z j)) +
          ∑ m : Fin N₀, pairForce g (cellCoord z i) (x₀ m) from
      funext fun z ↦ cellCoord_systemForce g x₀ z i]
    refine (HasFDerivAt.fun_sum fun j hj ↦ ?_).add (HasFDerivAt.fun_sum fun m _ ↦ ?_)
    · have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simpa only [Aij, cbmAllBlocks_def, cbmAllCoord_castAdd, cbmPairSubJacobian_def,
        ContinuousLinearMap.comp_sub] using hasFDerivAt_radialForce_diff (hfree i j hij)
        (hasFDerivAt_cellCoord x i) (hasFDerivAt_cellCoord x j) (hg_free i j hij)
    · simpa only [Aij, cbmAllBlocks_def, cbmAllCoord_natAdd, cbmPairSubJacobian_def,
        zero_sub] using hasFDerivAt_radialForce_diff (hfixed i m)
        (hasFDerivAt_cellCoord x i) (hasFDerivAt_const (x₀ m) x) (hg_fixed i m)
  refine (hasFDerivAt_of_cellCoord hcell).congr_fderiv ?_
  ext v ⟨i, k⟩
  simpa [cellCoord_apply, map_neg] using
    (congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) (cbmJacobian_cellCoord_eq Aij v i)).symm

/-- **Joint `(x, x₀)` CBM linearization** (`eq:dxeq`, `eq:Jacobian`, `eq:JacobianF`): the Fréchet
derivative of `(x, x₀) ↦ systemForce g (cellCoord x₀) x` at `(x, x₀Vec)` applied to `(δx, δx₀)`
is `A * δx + A_F * δx₀` where `A = cbmJacobian Aij` and `A_F = cbmFixedJacobian Aij`. -/
theorem hasFDerivAt_systemForce_joint {g gp : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N × Fin d)} {x₀Vec : EuclideanSpace ℝ (Fin N₀ × Fin d)}
    (hfree : ∀ i j : Fin N, i ≠ j → cellCoord x i ≠ cellCoord x j)
    (hfixed : ∀ (i : Fin N) (m : Fin N₀), cellCoord x i ≠ cellCoord x₀Vec m)
    (hg_free : ∀ i j : Fin N, i ≠ j →
      HasDerivAt g (gp (relDist (cellCoord x i) (cellCoord x j)))
        (relDist (cellCoord x i) (cellCoord x j)))
    (hg_fixed : ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord x i) (cellCoord x₀Vec m)))
        (relDist (cellCoord x i) (cellCoord x₀Vec m))) :
    let Aij := cbmAllBlocks g gp (cellCoord x₀Vec) x
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N₀ × Fin d) ↦
        systemForce g (cellCoord p.2) p.1)
      ((Matrix.toEuclideanCLM (n := Fin N × Fin d) (𝕜 := ℝ) (cbmJacobian Aij)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun δx₀ ↦ WithLp.toLp 2 (cbmFixedJacobian Aij *ᵥ δx₀.ofLp)
             map_add' := fun u v ↦ by ext q; simp [Matrix.mulVec_add]
             map_smul' := fun (a : ℝ) u ↦ by ext q; simp [Matrix.mulVec_smul] } :
            EuclideanSpace ℝ (Fin N₀ × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin d))).comp
          (ContinuousLinearMap.snd ℝ _ _))
      (x, x₀Vec) := by
  intro Aij
  let E := EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N₀ × Fin d)
  let fstL : E →L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) := ContinuousLinearMap.fst ℝ _ _
  let sndL : E →L[ℝ] EuclideanSpace ℝ (Fin N₀ × Fin d) := ContinuousLinearMap.snd ℝ _ _
  have hcell : ∀ i : Fin N, HasFDerivAt
      (fun p : E ↦ cellCoord (systemForce g (cellCoord p.2) p.1) i)
      ((∑ j ∈ Finset.univ.erase i,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Aij i (Fin.castAdd N₀ j))).comp
            ((cellCoordCLM N d j).comp fstL - (cellCoordCLM N d i).comp fstL)) +
        ∑ m : Fin N₀,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Aij i (Fin.natAdd N m))).comp
            ((cellCoordCLM N₀ d m).comp sndL - (cellCoordCLM N d i).comp fstL))
      (x, x₀Vec) := fun i ↦ by
    rw [show (fun p : E ↦ cellCoord (systemForce g (cellCoord p.2) p.1) i) = fun p ↦
        (∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord p.1 i) (cellCoord p.1 j)) +
          ∑ m : Fin N₀, pairForce g (cellCoord p.1 i) (cellCoord p.2 m) from
      funext fun p ↦ cellCoord_systemForce g (cellCoord p.2) p.1 i]
    have hf1 : ∀ j : Fin N, HasFDerivAt (fun p : E ↦ cellCoord p.1 j)
        ((cellCoordCLM N d j).comp fstL) (x, x₀Vec) := fun j ↦
      ((cellCoordCLM N d j).comp fstL).hasFDerivAt
    have hf2 : ∀ m : Fin N₀, HasFDerivAt (fun p : E ↦ cellCoord p.2 m)
        ((cellCoordCLM N₀ d m).comp sndL) (x, x₀Vec) := fun m ↦
      ((cellCoordCLM N₀ d m).comp sndL).hasFDerivAt
    refine (HasFDerivAt.fun_sum fun j hj ↦ ?_).add (HasFDerivAt.fun_sum fun m _ ↦ ?_)
    · have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simpa only [cbmPairSubJacobian_def, Aij, cbmAllBlocks_def, cbmAllCoord_castAdd] using
        hasFDerivAt_radialForce_diff (hfree i j hij) (hf1 i) (hf1 j) (hg_free i j hij)
    · simpa only [cbmPairSubJacobian_def, Aij, cbmAllBlocks_def, cbmAllCoord_natAdd] using
        hasFDerivAt_radialForce_diff (hfixed i m) (hf1 i) (hf2 m) (hg_fixed i m)
  refine (hasFDerivAt_of_cellCoord hcell).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨δx, δx₀⟩ ↦ PiLp.ext fun ⟨i, k⟩ ↦ ?_
  have hjac := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w k)
    (cbmJacobian_cellCoord_eq Aij δx i)
  have hfix : (cbmFixedJacobian Aij *ᵥ δx₀.ofLp) (i, k) =
      ∑ m : Fin N₀, ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (Aij i (Fin.natAdd N m))) (cellCoord δx₀ m)).ofLp k := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cbmFixedJacobian_apply,
      cellCoord_apply]
  have hfst0 : fstL (δx, δx₀) = δx := rfl; have hsnd0 : sndL (δx, δx₀) = δx₀ := rfl
  dsimp only [fstL, sndL] at *
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.coe_pi', WithLp.ofLp_toLp,
    PiLp.proj_apply, add_apply, sum_apply, sub_apply, cellCoordCLM_apply, hfst0, hsnd0,
    PiLp.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hfix]
  simp only [cellCoord_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.neg_apply] at hjac
  rw [hjac]
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, map_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]; ring

private lemma continuousAt_pairForce {g : ℝ → ℝ} (hcont : ContinuousOn g (Ici 0))
    {E : Type*} [TopologicalSpace E] {φ₁ φ₂ : E → EuclideanSpace ℝ (Fin d)} {p : E}
    (h1 : ContinuousAt φ₁ p) (h2 : ContinuousAt φ₂ p) (hne : φ₁ p ≠ φ₂ p) :
    ContinuousAt (fun z ↦ pairForce g (φ₁ z) (φ₂ z)) p := by
  rw [show (fun z ↦ pairForce g (φ₁ z) (φ₂ z)) =
      fun z ↦ (g ‖φ₂ z - φ₁ z‖ / ‖φ₂ z - φ₁ z‖) • (φ₂ z - φ₁ z) from
    funext fun z ↦ pairForce_eq_radialForce g (φ₁ z) (φ₂ z)]
  have hdiff : ContinuousAt (fun z ↦ φ₂ z - φ₁ z) p := h2.sub h1
  have hpos : 0 < ‖φ₂ p - φ₁ p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  exact ((ContinuousAt.comp (f := fun z ↦ ‖φ₂ z - φ₁ z‖)
    ((hcont _ hpos.le).continuousAt (Ici_mem_nhds hpos)) hdiff.norm).div
    hdiff.norm hpos.ne').smul hdiff

private lemma continuousAt_sum {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `systemForce g x₀` at any configuration `x` with distinct free-free and
free-fixed centers whenever `ContinuousOn g (Ici 0)`. -/
theorem continuousAt_systemForce {g : ℝ → ℝ} (hcont : ContinuousOn g (Ici 0))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hfree : ∀ i j : Fin N, i ≠ j → cellCoord x i ≠ cellCoord x j)
    (hfixed : ∀ (i : Fin N) (m : Fin N₀), cellCoord x i ≠ x₀ m) :
    ContinuousAt (systemForce g x₀) x := by
  have hcell : ∀ i : Fin N, ContinuousAt (fun z ↦ cellCoord (systemForce g x₀ z) i) x :=
    fun i ↦ by
      rw [show (fun z ↦ cellCoord (systemForce g x₀ z) i) = fun z ↦
          (∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord z i) (cellCoord z j)) +
            ∑ m : Fin N₀, pairForce g (cellCoord z i) (x₀ m) from
        funext fun z ↦ cellCoord_systemForce g x₀ z i]
      exact (continuousAt_sum _ fun j hj ↦
        continuousAt_pairForce hcont (cellCoordCLM N d i).continuous.continuousAt
          (cellCoordCLM N d j).continuous.continuousAt
          (hfree i j (Finset.mem_erase.mp hj).1.symm)).fun_add
        (continuousAt_sum _ fun m _ ↦
          continuousAt_pairForce hcont (cellCoordCLM N d i).continuous.continuousAt
            continuousAt_const (hfixed i m))
  have hcomp : ContinuousAt (fun z (q : Fin N × Fin d) ↦ (cellCoord (systemForce g x₀ z) q.1) q.2)
      x :=
    continuousAt_pi.mpr fun q ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q.2).continuousAt.comp (hcell q.1)
  rw [show systemForce g x₀ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin d ↦ ℝ)).symm ∘
        fun z (q : Fin N × Fin d) ↦ (cellCoord (systemForce g x₀ z) q.1) q.2 from
      funext fun z ↦ by ext ⟨i, k⟩; rfl]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N × Fin d ↦ ℝ)).symm.continuous.continuousAt.comp hcomp

end FullJacobianAssembly

/-! ### 2. Proposition 1 Matrix Identity (`eq:poteqi2`) -/

section Prop1MatrixIdentity

variable {d N : ℕ}

/-- Cluster indicator vector `1_C ∈ ℝ^{d N}` (`eq:poteqi2`). -/
def indVec (C : Finset (Fin N)) : Fin N × Fin d → ℝ := fun p ↦ if p.1 ∈ C then 1 else 0

theorem indVec_def (C : Finset (Fin N)) :
    indVec (d := d) C = fun p ↦ if p.1 ∈ C then 1 else 0 := rfl

@[simp, grind =] theorem indVec_apply (C : Finset (Fin N)) (p : Fin N × Fin d) :
    indVec C p = if p.1 ∈ C then 1 else 0 := rfl

/-- Coordinate-projected cluster indicator `1_C^l ∈ ℝ^{d N}` (Proposition 1 proof). -/
def indCoordVec (C : Finset (Fin N)) (l : Fin d) : Fin N × Fin d → ℝ :=
  fun p ↦ if p.1 ∈ C ∧ p.2 = l then 1 else 0

theorem indCoordVec_def (C : Finset (Fin N)) (l : Fin d) :
    indCoordVec C l = fun p ↦ if p.1 ∈ C ∧ p.2 = l then 1 else 0 := rfl

@[simp, grind =] theorem indCoordVec_apply (C : Finset (Fin N)) (l : Fin d) (p : Fin N × Fin d) :
    indCoordVec C l p = if p.1 ∈ C ∧ p.2 = l then 1 else 0 := rfl

/-- Matrix-vector action `(H *ᵥ 1_C)_{i,l} = ∑_{j ∈ C \ {i}} f_{ij,l}` (`eq:poteqi2`). -/
theorem forceAntisymMatrix_mulVec_indVec (f : Fin N → Fin N → EuclideanSpace ℝ (Fin d))
    (C : Finset (Fin N)) (i : Fin N) (l : Fin d) :
    (forceAntisymMatrix f *ᵥ indVec C) (i, l) = ∑ j ∈ C.erase i, f i j l := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, forceAntisymMatrix_def,
    indVec_apply]
  rw [show (∑ j : Fin N, ∑ m : Fin d, (if i = j then (0 : ℝ) else
        if l = m then f i j l else 0) * (if j ∈ C then 1 else 0)) =
      ∑ j : Fin N, if j ∈ C.erase i then f i j l else 0 from Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm.symm]) (by simp)]
    by_cases hij : i = j <;> by_cases hjC : j ∈ C <;> simp [hij, hjC, Ne.symm]]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Coordinate-sum cancellation `(1_C^l)ᵀ H 1_C^l = 0` from skew-symmetry of `H`. -/
theorem indCoordVec_dotProduct_forceAntisymMatrix {f : Fin N → Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i j, f j i = -f i j) (C : Finset (Fin N)) (l : Fin d) :
    indCoordVec C l ⬝ᵥ (forceAntisymMatrix f *ᵥ indCoordVec C l) = 0 ∧
      ∑ i ∈ C, ∑ j ∈ C.erase i, f i j l = 0 := by
  refine ⟨dotProduct_forceAntisymMatrix_mulVec hf (indCoordVec C l), ?_⟩
  have hsum : indCoordVec C l ⬝ᵥ (forceAntisymMatrix f *ᵥ indCoordVec C l) =
      ∑ i ∈ C, ∑ j ∈ C.erase i, f i j l := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, forceAntisymMatrix_def,
      indCoordVec_apply]
    rw [show (∑ i : Fin N, ∑ m : Fin d, (if i ∈ C ∧ m = l then (1 : ℝ) else 0) *
          ∑ j : Fin N, ∑ n : Fin d, (if i = j then 0 else if m = n then f i j m else 0) *
            (if j ∈ C ∧ n = l then 1 else 0)) =
        ∑ i : Fin N, if i ∈ C then ∑ j ∈ C.erase i, f i j l else 0 from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm]) (by simp)]
        by_cases hiC : i ∈ C
        · simp only [hiC, and_self, ↓reduceIte, one_mul]
          rw [show (∑ j : Fin N, ∑ n : Fin d, (if i = j then (0 : ℝ) else
                if l = n then f i j l else 0) * (if j ∈ C ∧ n = l then 1 else 0)) =
              ∑ j : Fin N, if j ∈ C.erase i then f i j l else 0 from
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_eq_single l (fun n _ hn ↦ by simp [hn]) (by simp)]
              by_cases hij : i = j <;> by_cases hjC : j ∈ C <;> simp [hij, hjC, Ne.symm]]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        · simp [hiC]]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  linarith [dotProduct_forceAntisymMatrix_mulVec hf (indCoordVec C l)]

end Prop1MatrixIdentity

/-! ### 3. Proliferation First-Order Expansion (`eq:coordplus2`) and Sign Discrepancy -/

section ProliferationExpansion

variable {d : ℕ}

/-- **Exact first-order neighbor-force expansion after proliferation**:
if `x_i(dr) = x_i - dr • n` and `x_{N+1}(dr) = x_i + dr • n` (with `n = r̂_{i,N+1}` so
`x_{N+1}(dr) - x_i(dr) = 2 dr • n` and `δr = -dr • n`), then the derivative at `dr = 0` of the
neighbor-force sum on cell `i` is `+ ∑_{j ∈ J} A^{ij} n` and on cell `N+1` is
`- ∑_{j ∈ J} A^{ij} n`. -/
theorem proliferation_neighbor_force_hasDerivAt {g gp : ℝ → ℝ}
    {J : Type*} [Fintype J] {x_i : EuclideanSpace ℝ (Fin d)}
    {x_j : J → EuclideanSpace ℝ (Fin d)} (n : EuclideanSpace ℝ (Fin d))
    (hne : ∀ j : J, x_i ≠ x_j j)
    (hg : ∀ j : J, HasDerivAt g (gp (relDist x_i (x_j j))) (relDist x_i (x_j j))) :
    let sumA := ∑ j : J,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (cbmPairSubJacobian g gp x_i (x_j j))) n
    HasDerivAt (fun dr : ℝ ↦ ∑ j : J, pairForce g (x_i - dr • n) (x_j j)) sumA 0 ∧
      HasDerivAt (fun dr : ℝ ↦ ∑ j : J, pairForce g (x_i + dr • n) (x_j j)) (-sumA) 0 := by
  intro sumA
  have hsmul : HasDerivAt (fun dr : ℝ ↦ dr • n) n 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const n
  have hf : ∀ j : J, HasFDerivAt (fun z ↦ pairForce g z (x_j j))
      (-Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (cbmPairSubJacobian g gp x_i (x_j j))) x_i :=
    fun j ↦ hasFDerivAt_pairForce_left (hne j) (hg j)
  have hsub : ∀ j : J, HasDerivAt (fun dr : ℝ ↦ pairForce g (x_i - dr • n) (x_j j))
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (cbmPairSubJacobian g gp x_i (x_j j))) n) 0 := fun j ↦ by
    have hlin : HasDerivAt (fun dr : ℝ ↦ x_i - dr • n) (-n) 0 := by
      simpa [sub_eq_add_neg] using hsmul.neg.const_add x_i
    have hf0 : HasFDerivAt (fun z ↦ pairForce g z (x_j j))
        (-Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (cbmPairSubJacobian g gp x_i (x_j j))) (x_i - (0 : ℝ) • n) := by
      simpa only [zero_smul, sub_zero] using hf j
    refine (hf0.comp_hasDerivAt 0 hlin).congr_deriv ?_; simp
  have hadd : ∀ j : J, HasDerivAt (fun dr : ℝ ↦ pairForce g (x_i + dr • n) (x_j j))
      (-((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (cbmPairSubJacobian g gp x_i (x_j j))) n)) 0 := fun j ↦ by
    have hf0 : HasFDerivAt (fun z ↦ pairForce g z (x_j j))
        (-Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (cbmPairSubJacobian g gp x_i (x_j j))) (x_i + (0 : ℝ) • n) := by
      simpa only [zero_smul, add_zero] using hf j
    refine (hf0.comp_hasDerivAt 0 (hsmul.const_add x_i)).congr_deriv ?_; simp
  exact ⟨HasDerivAt.fun_sum fun j _ ↦ hsub j,
    (by simp [sumA] : -sumA = ∑ j : J, -((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (cbmPairSubJacobian g gp x_i (x_j j))) n)) ▸ HasDerivAt.fun_sum fun j _ ↦ hadd j⟩

/-- **Sign-discrepancy witness for `eq:coordplus2`**: in the 1D cubic CBM (`μ = 5.7, s = 1,
r_A = 1.5`) with resting neighbor `x_j = 1`, `x_i = 0`, unit direction `n = r̂_{i,N+1} = -1`,
and proliferation displacement `δr = 1/10` (`x_i^+ = x_i - δr • n`, `x_{N+1}^+ = x_i + δr • n`),
evaluating `A^{ij} = cbmPairSubJacobian g gp x_i x_j` from `gp` and differentiating at `δr = 0`
via `proliferation_neighbor_force_hasDerivAt` gives `A^{ij}_{0,0} = 57 / 40`, exact neighbor force
signs `< 0` on cell `i` and `> 0` on cell `N+1`, matching `+(A^{ij} r̂_{i,N+1}) δr < 0` and
`-(A^{ij} r̂_{i,N+1}) δr > 0`, whereas `eq:coordplus2` has the opposite signs. -/
theorem exists_eq_coordplus2_sign_discrepancy :
    let g := cubicForce (57 / 10) 1 (3 / 2)
    let gp : ℝ → ℝ := fun r ↦ (57 / 10) * (r - 3 / 2) * (3 * r - 3 / 2 - 2 * 1)
    let xi : EuclideanSpace ℝ (Fin 1) := 0
    let xj : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let n : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let dr : ℝ := 1 / 10
    let Aij := cbmPairSubJacobian g gp xi xj
    HasDerivAt g (gp (relDist xi xj)) (relDist xi xj) ∧
      HasDerivAt (fun d : ℝ ↦ pairForce g (xi - d • n) xj)
        (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Aij n) 0 ∧
      HasDerivAt (fun d : ℝ ↦ pairForce g (xi + d • n) xj)
        (-(Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Aij n)) 0 ∧
      Aij 0 0 = 57 / 40 ∧
      pairForce g (xi - dr • n) xj 0 < 0 ∧
      0 < pairForce g (xi + dr • n) xj 0 ∧
      (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Aij n) 0 * dr < 0 ∧
      0 < -((Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Aij n) 0 * dr) := by
  intro g gp xi xj n dr Aij
  have hdist : relDist xi xj = 1 := by rw [relDist_finOne_eq]; simp [xi, xj]
  have hne : xi ≠ xj := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp [xi, xj] at h0
  have hg : HasDerivAt g (gp (relDist xi xj)) (relDist xi xj) := by
    rw [hdist]; exact hasDerivAt_cubicForce_of_mem_Ioo ⟨by norm_num, by norm_num⟩
  have hderiv := proliferation_neighbor_force_hasDerivAt (J := Fin 1) (x_i := xi)
    (x_j := fun _ ↦ xj) n (fun _ ↦ hne) (fun _ ↦ hg)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hderiv
  have hA00 : Aij 0 0 = 57 / 40 := by
    dsimp [Aij]; rw [cbmPairSubJacobian_1D_eq, ite_eq_right hne, hdist]; dsimp [gp]; norm_num
  have hAn0 : (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Aij n) 0 = -(57 / 40) := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hA00]; simp [n]
  refine ⟨hg, hderiv.1, hderiv.2, hA00, ?_, ?_, by rw [hAn0]; norm_num [dr],
    by rw [hAn0]; norm_num [dr]⟩
  · have hd_i : relDist (xi - dr • n) xj = 9 / 10 := by
      rw [relDist_finOne_eq]; simp [xi, xj, n, dr]; norm_num
    simp only [pairForce_def, relDir_def, hd_i, PiLp.smul_apply, smul_eq_mul, relPos_def,
      PiLp.sub_apply, PiLp.zero_apply, xi, xj, n, dr]
    rw [show (1 : ℝ) - (0 - (1 / 10 : ℝ) * -1) = 9 / 10 by norm_num]
    dsimp [g]; rw [cubicForce_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
  · have hd_new : relDist (xi + dr • n) xj = 11 / 10 := by
      rw [relDist_finOne_eq]; simp [xi, xj, n, dr]; norm_num
    simp only [pairForce_def, relDir_def, hd_new, PiLp.smul_apply, smul_eq_mul, relPos_def,
      PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, xi, xj, n, dr]
    rw [show (1 : ℝ) - (0 + (1 / 10 : ℝ) * -1) = 11 / 10 by norm_num]
    dsimp [g]; rw [cubicForce_of_mem_Icc (by norm_num) (by norm_num)]; norm_num

end ProliferationExpansion

/-! ### 4. Algorithms I–II, Multirate Propagation, Inversion, and Direct CBM Instantiations -/

section AlgorithmsAndInstantiations

section SRFE
variable {ι : Type*} [Fintype ι]

/-- Algorithm I (SRFE) one-step update with finite-difference `AF` and step size
`√(2ε / ‖AF‖)`. -/
noncomputable def srfeStep (F : (ι → ℝ) → (ι → ℝ)) (ε ε_fd : ℝ) (x : ι → ℝ) : ℝ × (ι → ℝ) :=
  let AF := ε_fd⁻¹ • (F (x + ε_fd • F x) - F x)
  let Δt := Real.sqrt (2 * ε / ‖AF‖)
  (Δt, forwardEulerStep F Δt x)

theorem srfeStep_def (F : (ι → ℝ) → (ι → ℝ)) (ε ε_fd : ℝ) (x : ι → ℝ) :
    srfeStep F ε ε_fd x = (Real.sqrt (2 * ε / ‖ε_fd⁻¹ • (F (x + ε_fd • F x) - F x)‖),
      forwardEulerStep F (Real.sqrt (2 * ε / ‖ε_fd⁻¹ • (F (x + ε_fd • F x) - F x)‖)) x) := rfl

@[simp, grind =] theorem srfeStep_fst (F : (ι → ℝ) → (ι → ℝ)) (ε ε_fd : ℝ) (x : ι → ℝ) :
    (srfeStep F ε ε_fd x).1 = Real.sqrt (2 * ε / (|ε_fd|⁻¹ * ‖F (x + ε_fd • F x) - F x‖)) := by
  simp [srfeStep, norm_smul]

@[simp, grind =] theorem srfeStep_snd (F : (ι → ℝ) → (ι → ℝ)) (ε ε_fd : ℝ) (x : ι → ℝ) :
    (srfeStep F ε ε_fd x).2 =
      x + Real.sqrt (2 * ε / (|ε_fd|⁻¹ * ‖F (x + ε_fd • F x) - F x‖)) • F x := by
  simp [srfeStep, norm_smul]

theorem srfeStep_snd_eq_forwardEulerStep (F : (ι → ℝ) → (ι → ℝ)) (ε ε_fd : ℝ) (x : ι → ℝ) :
    (srfeStep F ε ε_fd x).2 = forwardEulerStep F (srfeStep F ε ε_fd x).1 x := rfl

/-- Positivity of the SRFE step size when `0 < ε` and `AF ≠ 0`. -/
theorem srfeStep_dt_pos {F : (ι → ℝ) → (ι → ℝ)} {ε ε_fd : ℝ} {x : ι → ℝ} (hε : 0 < ε)
    (hAF : ε_fd⁻¹ • (F (x + ε_fd • F x) - F x) ≠ 0) : 0 < (srfeStep F ε ε_fd x).1 :=
  Real.sqrt_pos.mpr (div_pos (by positivity) (norm_pos_iff.mpr hAF))

/-- Exact SRFE local error estimate `(1 / 2) * Δt ^ 2 * ‖AF‖ = ε` when `0 < ε` and `AF ≠ 0`. -/
theorem srfeStep_localError_est {F : (ι → ℝ) → (ι → ℝ)} {ε ε_fd : ℝ} {x : ι → ℝ} (hε : 0 < ε)
    (hAF : ε_fd⁻¹ • (F (x + ε_fd • F x) - F x) ≠ 0) :
    (1 / 2 : ℝ) * (srfeStep F ε ε_fd x).1 ^ 2 * ‖ε_fd⁻¹ • (F (x + ε_fd • F x) - F x)‖ = ε := by
  let AF := ε_fd⁻¹ • (F (x + ε_fd • F x) - F x)
  change (1 / 2 : ℝ) * Real.sqrt (2 * ε / ‖AF‖) ^ 2 * ‖AF‖ = ε
  rw [Real.sq_sqrt (div_nonneg (by positivity) (norm_nonneg AF)),
    mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hAF)]; ring

/-- Convergence of the SRFE finite-difference directional derivative and local error approximation
as `ε_fd → 0`, `ε_fd ≠ 0`. -/
theorem srfeStep_tendsto_localError_approx {F : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} {x : ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hAF : A *ᵥ F x ≠ 0)
    (hF : HasFDerivAt F A.mulVecLin.toContinuousLinearMap x) :
    Tendsto (fun ε_fd : ℝ ↦ ε_fd⁻¹ • (F (x + ε_fd • F x) - F x)) (𝓝[≠] 0) (𝓝 (A *ᵥ F x)) ∧
      Tendsto (fun ε_fd : ℝ ↦ (srfeStep F ε ε_fd x).1) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (2 * ε / ‖A *ᵥ F x‖))) ∧
      Tendsto (fun ε_fd : ℝ ↦ (1 / 2 : ℝ) * (srfeStep F ε ε_fd x).1 ^ 2 * ‖A *ᵥ F x‖)
        (𝓝[≠] 0) (𝓝 ε) := by
  have hdiff := jacobianForce_diffQuot_tendsto hF
  have hnorm_ne : ‖A *ᵥ F x‖ ≠ 0 := (norm_pos_iff.mpr hAF).ne'
  have hdt : Tendsto (fun ε_fd : ℝ ↦ (srfeStep F ε ε_fd x).1) (𝓝[≠] 0)
      (𝓝 (Real.sqrt (2 * ε / ‖A *ᵥ F x‖))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_const_nhds.div hdiff.norm hnorm_ne)
  have hloc := ((hdt.pow 2).const_mul (1 / 2 : ℝ)).mul_const ‖A *ᵥ F x‖
  rw [show (1 / 2 : ℝ) * Real.sqrt (2 * ε / ‖A *ᵥ F x‖) ^ 2 * ‖A *ᵥ F x‖ = ε by
    rw [Real.sq_sqrt (div_nonneg (by positivity) (norm_nonneg _)),
      mul_assoc, div_mul_cancel₀ _ hnorm_ne]; ring] at hloc
  exact ⟨hdiff, hdt, hloc⟩

end SRFE

/-- Coordinate-space view of `systemForce` on `(Fin N × Fin d → ℝ)`. -/
noncomputable def systemForcePi {N N₀ d : ℕ} (g : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (v : Fin N × Fin d → ℝ) : Fin N × Fin d → ℝ :=
  (systemForce g x₀ (WithLp.toLp 2 v)).ofLp

theorem systemForcePi_def {N N₀ d : ℕ} (g : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (v : Fin N × Fin d → ℝ) :
    systemForcePi g x₀ v = (systemForce g x₀ (WithLp.toLp 2 v)).ofLp := rfl

private noncomputable def blockMulVec {N d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin N × Fin d → ℝ) : Fin N × Fin d → ℝ :=
  fun p ↦ (Q *ᵥ fun k ↦ w (p.1, k)) p.2

private lemma blockOrthogonal_ofLp {N d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin d)) :
    (blockOrthogonal Q w).ofLp = blockMulVec Q w.ofLp := by
  ext ⟨i, k⟩
  exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp k) (cellCoord_blockOrthogonal Q w i)

private lemma norm_blockMulVec {N d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ_inf : ∀ w : Fin d → ℝ, ‖Q *ᵥ w‖ = ‖w‖) (v : Fin N × Fin d → ℝ) :
    ‖blockMulVec Q v‖ = ‖v‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun ⟨i, k⟩ ↦
      (norm_le_pi_norm _ k).trans <| (hQ_inf _).le.trans <|
        (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun l ↦ norm_le_pi_norm v (i, l))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨i, k⟩ ↦
      (norm_le_pi_norm (fun l : Fin d ↦ v (i, l)) k).trans <| (hQ_inf _).symm.le.trans <|
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦
          norm_le_pi_norm (blockMulVec Q v) (i, l))

/-- Rigid-motion equivariance of `srfeStep` for `systemForcePi` under an orthogonal matrix `Q`
preserving the `ℓ∞` norm on `Fin d → ℝ` (e.g., signed permutation matrices). -/
theorem srfeStep_rigidTransform {N N₀ d : ℕ} (g : ℝ → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hQ_inf : ∀ w : Fin d → ℝ, ‖Q *ᵥ w‖ = ‖w‖) (c : EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (ε ε_fd : ℝ) (x : Fin N × Fin d → ℝ) :
    let x₀' := fun m ↦ Q.toEuclideanLin (x₀ m) + c
    let x' := (rigidTransform Q c (WithLp.toLp 2 x)).ofLp
    (srfeStep (systemForcePi g x₀') ε ε_fd x').1 =
        (srfeStep (systemForcePi g x₀) ε ε_fd x).1 ∧
      WithLp.toLp 2 (srfeStep (systemForcePi g x₀') ε ε_fd x').2 =
        rigidTransform Q c (WithLp.toLp 2 (srfeStep (systemForcePi g x₀) ε ε_fd x).2) := by
  intro x₀' x'
  have hblock_lin : ∀ (a : ℝ) (u v : Fin N × Fin d → ℝ),
      a • (blockMulVec Q u - blockMulVec Q v) = blockMulVec Q (a • (u - v)) := fun a u v ↦ by
    ext ⟨i, k⟩
    simp only [blockMulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hadd : ∀ (a : ℝ) (v : Fin N × Fin d → ℝ),
      x' + a • blockMulVec Q v = (rigidTransform Q c (WithLp.toLp 2 (x + a • v))).ofLp :=
    fun a v ↦ by
      have hrt : rigidTransform Q c (WithLp.toLp 2 (x + a • v)) =
          rigidTransform Q c (WithLp.toLp 2 x) + a • blockOrthogonal Q (WithLp.toLp 2 v) := by
        ext ⟨i, k⟩; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
          (show cellCoord (rigidTransform Q c (WithLp.toLp 2 (x + a • v))) i =
              cellCoord (rigidTransform Q c (WithLp.toLp 2 x) +
                a • blockOrthogonal Q (WithLp.toLp 2 v)) i by
            simp only [show WithLp.toLp 2 (x + a • v) =
              WithLp.toLp 2 x + a • WithLp.toLp 2 v from rfl, cellCoord_rigidTransform,
              cellCoord_add, cellCoord_smul, map_add, map_smul, cellCoord_blockOrthogonal]; abel)
      simpa [x', blockOrthogonal_ofLp] using (congrArg WithLp.ofLp hrt).symm
  have hforce : ∀ z : Fin N × Fin d → ℝ,
      systemForcePi g x₀' ((rigidTransform Q c (WithLp.toLp 2 z)).ofLp) =
        blockMulVec Q (systemForcePi g x₀ z) := fun z ↦ by
    rw [systemForcePi_def, WithLp.toLp_ofLp, systemForce_rigidTransform g hQ,
      blockOrthogonal_ofLp]; rfl
  have hF0 : systemForcePi g x₀' x' = blockMulVec Q (systemForcePi g x₀ x) := hforce x
  have hdt : (srfeStep (systemForcePi g x₀') ε ε_fd x').1 =
      (srfeStep (systemForcePi g x₀) ε ε_fd x).1 := by
    change Real.sqrt (2 * ε / ‖_‖) = Real.sqrt (2 * ε / ‖_‖)
    rw [hF0, hadd, hforce, hblock_lin, norm_blockMulVec hQ_inf]
  refine ⟨hdt, ?_⟩
  change WithLp.toLp 2 (x' + (srfeStep (systemForcePi g x₀') ε ε_fd x').1 •
      systemForcePi g x₀' x') = rigidTransform Q c (WithLp.toLp 2
        (x + (srfeStep (systemForcePi g x₀) ε ε_fd x).1 • systemForcePi g x₀ x))
  rw [hdt, hF0, hadd]

/-- Conservation of coordinate sum and center of gravity by `srfeStep` for a free CBM. -/
theorem srfeStep_centerOfGravity {N d : ℕ} (g : ℝ → ℝ) (ε ε_fd : ℝ) (x : Fin N × Fin d → ℝ) :
    let x' : EuclideanSpace ℝ (Fin N × Fin d) :=
      WithLp.toLp 2 (srfeStep (systemForcePi g Fin.elim0) ε ε_fd x).2
    (∑ i : Fin N, cellCoord x' i = ∑ i : Fin N, cellCoord (WithLp.toLp 2 x) i) ∧
      centerOfGravity x' = centerOfGravity (WithLp.toLp 2 x) :=
  forwardEuler_centerOfGravity g (srfeStep (systemForcePi g Fin.elim0) ε ε_fd x).1
    (WithLp.toLp 2 x)

section SRFES
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Algorithm II (SRFES) one-step update with stability step `2 / |λ_min|`. -/
noncomputable def srfesStep (F : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) : ℝ × (ι → ℝ) :=
  let Δt := min (Real.sqrt (2 * ε / ‖A x *ᵥ F x‖)) (2 / |gershgorinMin (A x)|)
  (Δt, forwardEulerStep F Δt x)

theorem srfesStep_def (F : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) : srfesStep F A ε x =
      let Δt := min (Real.sqrt (2 * ε / ‖A x *ᵥ F x‖)) (2 / |gershgorinMin (A x)|)
      (Δt, forwardEulerStep F Δt x) := rfl

@[simp, grind =] theorem srfesStep_fst (F : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) : (srfesStep F A ε x).1 =
      min (Real.sqrt (2 * ε / ‖A x *ᵥ F x‖)) (2 / |gershgorinMin (A x)|) := rfl

@[simp, grind =] theorem srfesStep_snd (F : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) : (srfesStep F A ε x).2 =
      x + min (Real.sqrt (2 * ε / ‖A x *ᵥ F x‖)) (2 / |gershgorinMin (A x)|) • F x := rfl

theorem srfesStep_snd_eq_forwardEulerStep (F : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) :
    (srfesStep F A ε x).2 = forwardEulerStep F (srfesStep F A ε x).1 x := rfl

/-- Positivity of the SRFES step size when `0 < ε`, `A x *ᵥ F x ≠ 0`, and
`gershgorinMin (A x) < 0`. -/
theorem srfesStep_dt_pos {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {x : ι → ℝ} (hε : 0 < ε) (hAF : A x *ᵥ F x ≠ 0) (hgmin : gershgorinMin (A x) < 0) :
    0 < (srfesStep F A ε x).1 :=
  lt_min (Real.sqrt_pos.mpr (div_pos (by positivity) (norm_pos_iff.mpr hAF)))
    (div_pos two_pos (abs_pos.mpr hgmin.ne))

/-- SRFES local error bound `(1 / 2) * Δt ^ 2 * ‖A x *ᵥ F x‖ ≤ ε` when `0 < ε` and
`A x *ᵥ F x ≠ 0`. -/
theorem srfesStep_localError_est {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {x : ι → ℝ} (hε : 0 < ε) (hAF : A x *ᵥ F x ≠ 0) :
    (1 / 2 : ℝ) * (srfesStep F A ε x).1 ^ 2 * ‖A x *ᵥ F x‖ ≤ ε :=
  srfe_step_accuracy hε (norm_pos_iff.mpr hAF)
    (le_min (Real.sqrt_nonneg _) (div_nonneg two_pos.le (abs_nonneg _))) (min_le_left _ _)

/-- SRFES step size satisfies the Gershgorin stability bound `Δt ≤ 2 / |gershgorinMin (A x)|`. -/
theorem srfesStep_dt_le_gershgorin_stab (F : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) : (srfesStep F A ε x).1 ≤ 2 / |gershgorinMin (A x)| := min_le_right _ _

/-- SRFES step size satisfies the spectral stability bound `Δt ≤ 2 / |λ_min(A x)|` whenever
`A x` is Hermitian with `λ_min(A x) < 0`. -/
theorem srfesStep_dt_le_spectral_stab (F : (ι → ℝ) → (ι → ℝ)) {A : (ι → ℝ) → Matrix ι ι ℝ}
    (ε : ℝ) (x : ι → ℝ) (hA : (A x).IsHermitian) (hneg : hA.isSymm.minEigenvalue < 0) :
    (srfesStep F A ε x).1 ≤ 2 / |hA.isSymm.minEigenvalue| :=
  (srfesStep_dt_le_gershgorin_stab F A ε x).trans
    (gershgorin_timestep_le_spectral_timestep hA hneg).2

/-- Euclidean stability of `1 + Δt A(x)` on `nonposEigenspace hA` for the SRFES step size. -/
theorem srfesStep_stable_on_nonposEigenspace (F : (ι → ℝ) → (ι → ℝ)) {A : (ι → ℝ) → Matrix ι ι ℝ}
    (ε : ℝ) (x : ι → ℝ) (hA : (A x).IsHermitian) (hneg : hA.isSymm.minEigenvalue < 0)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ nonposEigenspace hA) :
    ‖(1 + (srfesStep F A ε x).1 • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A x)) v‖ ≤ ‖v‖ :=
  forwardEuler_stable_of_gershgorin_timestep hA hneg
    (le_min (Real.sqrt_nonneg _) (div_nonneg two_pos.le (abs_nonneg _)))
    (srfesStep_dt_le_gershgorin_stab F A ε x) hv

end SRFES

section MRFE
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One macro-step of linearized multirate propagation (`eq:multistab`): `m` fine steps of size
`Δτ₀` on `K₀`, followed by one coarse step of size `Δτ₁` on `K₁`. -/
def mrfeLinearStep (A : Matrix ι ι ℝ) (K₀ K₁ : Finset ι) (m : ℕ) (Δτ₀ Δτ₁ : ℝ)
    (v : ι → ℝ) : ι → ℝ :=
  (1 + Δτ₁ • rowMaskMatrix A K₁) *ᵥ ((fun u ↦ (1 + Δτ₀ • rowMaskMatrix A K₀) *ᵥ u)^[m] v)

theorem mrfeLinearStep_def (A : Matrix ι ι ℝ) (K₀ K₁ : Finset ι) (m : ℕ) (Δτ₀ Δτ₁ : ℝ)
    (v : ι → ℝ) : mrfeLinearStep A K₀ K₁ m Δτ₀ Δτ₁ v =
      (1 + Δτ₁ • rowMaskMatrix A K₁) *ᵥ
        ((fun u ↦ (1 + Δτ₀ • rowMaskMatrix A K₀) *ᵥ u)^[m] v) := rfl

/-- Exact matrix-power formula (`eq:multistab`):
`mrfeLinearStep A K₀ K₁ m Δτ₀ Δτ₁ v = ((1 + Δτ₁ A₁) * (1 + Δτ₀ A₀)^m) *ᵥ v`. -/
theorem mrfeLinearStep_eq_mul_pow (A : Matrix ι ι ℝ) (K₀ K₁ : Finset ι) (m : ℕ)
    (Δτ₀ Δτ₁ : ℝ) (v : ι → ℝ) :
    mrfeLinearStep A K₀ K₁ m Δτ₀ Δτ₁ v =
      ((1 + Δτ₁ • rowMaskMatrix A K₁) * (1 + Δτ₀ • rowMaskMatrix A K₀) ^ m) *ᵥ v := by
  rw [mrfeLinearStep_def, ← Matrix.mulVec_mulVec]; congr 1
  induction m generalizing v with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec]

end MRFE

/-- **Displacement limit vs. acceleration control** (`eq:limdisp`, Section 3.1.1):
(1) small velocity `‖F‖ = 1/10` with large `‖A F‖ = 10` makes `Δt = ε / ‖F‖` violate `(1/2) Δt²
‖A F‖ ≤ ε` for `ε = 1/10`;
(2) large velocity `‖F‖ = 10` with small `‖A F‖ = 1/10` makes `ε / ‖F‖ < √(2ε / ‖A F‖)`. -/
theorem limdisp_vs_srfe_counterexamples :
    let ε : ℝ := 1 / 10
    (∃ F AF : ℝ, 0 < |F| ∧ (ε / |F|) ^ 2 * |AF| / 2 > ε) ∧
      (∃ F AF : ℝ, 0 < |F| ∧ 0 < |AF| ∧ ε / |F| < Real.sqrt (2 * ε / |AF|)) := by
  intro ε
  refine ⟨⟨1 / 10, 10, by norm_num, by norm_num [ε]⟩, ⟨10, 1 / 10, by norm_num, by norm_num, ?_⟩⟩
  rw [Real.lt_sqrt (by norm_num [ε])]; norm_num [ε]

/-- **Exponential acceleration profile inversion** (`eq:etaeq` → `eq:k1`): if `(χ₀ - χ_inf) *
exp(-(k₀ - 1) / k_e) + χ_inf = χ₀ / m`, then
`k₀ = 1 + k_e * log ((χ₀ - χ_inf) / (χ₀ / m - χ_inf))`, and when `χ_inf = 0` this reduces to
`k₀ = 1 + k_e * log m`. -/
theorem mrfe_k0_exact_of_exp_profile {χ₀ χ_inf k₀ k_e m : ℝ}
    (hk : k_e ≠ 0) (hdiff1 : χ₀ - χ_inf ≠ 0)
    (heq : (χ₀ - χ_inf) * Real.exp (-(k₀ - 1) / k_e) + χ_inf = χ₀ / m) :
    k₀ = 1 + k_e * Real.log ((χ₀ - χ_inf) / (χ₀ / m - χ_inf)) ∧
      (χ_inf = 0 → χ₀ ≠ 0 → k₀ = 1 + k_e * Real.log m) := by
  have hexp : Real.exp (-(k₀ - 1) / k_e) = (χ₀ / m - χ_inf) / (χ₀ - χ_inf) := by
    rw [eq_div_iff hdiff1]; linarith
  have hlog := congrArg (fun r ↦ -Real.log r) hexp
  rw [Real.log_exp, ← Real.log_inv, inv_div] at hlog
  have hk0 : k₀ = 1 + k_e * Real.log ((χ₀ - χ_inf) / (χ₀ / m - χ_inf)) := by
    nlinarith [congrArg (· * k_e) hlog,
      show -(-(k₀ - 1) / k_e) * k_e = k₀ - 1 by field_simp [hk]]
  exact ⟨hk0, fun h0 hχ₀ ↦ by
    subst h0; rw [hk0, sub_zero, sub_zero, div_div_eq_mul_div, mul_div_cancel_left₀ _ hχ₀]⟩

/-- **Poisson vs. deterministic total proliferation work comparison** (Section 4.2.3): for all
`ν, T, τ > 0` and `W₀ ≥ 0`, the stochastic expected work `ν W₀ / (1 + ν τ / T) + W₁ T` is bounded
above by the deterministic total work `ν W₀ (1 - exp(-T / (ν τ))) + W₁ T`. -/
theorem poisson_work_le_deterministic_work {ν T τ W₀ W₁ : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hτ : 0 < τ) (hW₀ : 0 ≤ W₀) :
    ν * W₀ / (1 + ν * τ / T) + W₁ * T ≤
      ν * W₀ * (1 - Real.exp (-T / (ν * τ))) + W₁ * T := by
  set x : ℝ := T / (ν * τ); have hx : 0 < x := by positivity
  have hexp : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  have hfrac : 1 / (1 + ν * τ / T) ≤ 1 - Real.exp (-T / (ν * τ)) := by
    rw [show 1 / (1 + ν * τ / T) = 1 - 1 / (1 + x) by
        dsimp [x]; field_simp [hν.ne', hT.ne', hτ.ne']; ring,
      show Real.exp (-T / (ν * τ)) = Real.exp (-x) by dsimp [x]; congr 1; ring]; linarith
  linarith [mul_le_mul_of_nonneg_left hfrac (mul_nonneg hν.le hW₀),
    show ν * W₀ * (1 / (1 + ν * τ / T)) = ν * W₀ / (1 + ν * τ / T) by ring]

/-- **Direct CBM Theorem 1 instantiation**: along any CBM trajectory `x'(t) = F(x(t))` having
distinct cell centers for `t ≥ 0`, `V(x(t))` is antitone on `[0, ∞)` and converges to
`V_inf ≥ 0`. -/
theorem cbm_theorem1_potential_decay {N N₀ d : ℕ} {g : ℝ → ℝ} {s rA : ℝ}
    (hg : IsCBMForce g s rA) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    (hfree : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → cellCoord (x t) i ≠ cellCoord (x t) j)
    (hfixed : ∀ t ≥ 0, ∀ (i : Fin N) (m : Fin N₀), cellCoord (x t) i ≠ x₀ m)
    (hx : ∀ t ≥ 0, HasDerivAt x (systemForce g x₀ (x t)) t) :
    AntitoneOn (systemPotential g s x₀ ∘ x) (Ici 0) ∧
      ∃ V_inf ≥ 0, Tendsto (systemPotential g s x₀ ∘ x) atTop (𝓝 V_inf) := by
  have hgrad : ∀ t ≥ 0, HasGradientAt (systemPotential g s x₀) (-systemForce g x₀ (x t)) (x t) :=
    fun t ht ↦ hasGradientAt_systemPotential hg.1 hg.2.1.le x₀ (hfree t ht) (hfixed t ht)
  have hx' : ∀ t ≥ 0, HasDerivAt x (-(-systemForce g x₀ (x t))) t :=
    fun t ht ↦ (hx t ht).congr_deriv (neg_neg _).symm
  exact ⟨gradientFlow_antitoneOn_potential (gradV := fun y ↦ -systemForce g x₀ y) hgrad hx',
    gradientFlow_tendsto_potential (gradV := fun y ↦ -systemForce g x₀ y) hgrad hx'
      fun t _ ↦ systemPotential_nonneg hg x₀ (x t)⟩

/-- **CBM Theorem 1 (no nonconstant periodic orbits)**: any periodic CBM trajectory with
distinct free-free and free-fixed centers is constant. -/
theorem cbm_theorem1_no_nonconstant_periodic {N N₀ d : ℕ} {g : ℝ → ℝ} {s rA T : ℝ}
    (hg : IsCBMForce g s rA) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    (hfree : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → cellCoord (x t) i ≠ cellCoord (x t) j)
    (hfixed : ∀ t ≥ 0, ∀ (i : Fin N) (m : Fin N₀), cellCoord (x t) i ≠ x₀ m)
    (hx : ∀ t ≥ 0, HasDerivAt x (systemForce g x₀ (x t)) t)
    (hT : 0 < T) (hper : ∀ t ≥ 0, x (t + T) = x t) : ∀ t ≥ 0, x t = x 0 :=
  gradientFlow_no_nonconstant_periodic (gradV := fun y ↦ -systemForce g x₀ y)
    (fun t ht ↦ hasGradientAt_systemPotential hg.1 hg.2.1.le x₀ (hfree t ht) (hfixed t ht))
    (by rintro _ ⟨t, ht, rfl⟩
        exact (continuousAt_systemForce hg.1 x₀
          (hfree t ht.1) (hfixed t ht.1)).neg.continuousWithinAt)
    (fun t ht ↦ (hx t ht).congr_deriv (neg_neg _).symm) hT hper

/-- **CBM Theorem 1 (equilibrium constancy)**: under `LocallyLipschitzOn (systemForce g x₀) B`
with `B ∈ 𝓝 (x 0)`, a CBM trajectory starting at an equilibrium remains constant for `t ≥ 0`. -/
theorem cbm_theorem1_eq_const_of_equilibrium {N N₀ d : ℕ} {g : ℝ → ℝ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin N × Fin d))} {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    (hB : B ∈ 𝓝 (x 0)) (hlip : LocallyLipschitzOn B (systemForce g x₀))
    (hx : ∀ t ≥ 0, HasDerivAt x (systemForce g x₀ (x t)) t)
    (h0 : systemForce g x₀ (x 0) = 0) : ∀ t ≥ 0, x t = x 0 := by
  obtain ⟨K, t, ht, hK⟩ := hlip (mem_of_mem_nhds hB)
  rw [nhdsWithin_eq_nhds.mpr hB, Metric.mem_nhds_iff] at ht; obtain ⟨r, hr, hball⟩ := ht
  exact gradientFlow_eq_const_of_locallyLipschitz (gradV := fun y ↦ -systemForce g x₀ y)
    (fun s hs ↦ (hx s hs).congr_deriv (neg_neg _).symm) (neg_eq_zero.mpr h0)
    ⟨r, hr, K, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      simpa [dist_neg_neg] using (hK.mono hball).dist_le_mul a ha b hb⟩

/-- **CBM Theorem 1 (asymptotic convergence and isolated ω-limit point)**: for a precompact CBM
trajectory with distinct centers on `closure (x '' Ici 0)`, `systemForce g x₀ (x t) → 0`,
`infDist (x t) (ODE.omegaLimitSet x) → 0`, and any isolated point `x_star ∈ ODE.omegaLimitSet x`
attracts `x t → x_star` with `systemForce g x₀ x_star = 0`. -/
theorem cbm_theorem1_tendsto_of_isolated_omegaLimit {N N₀ d : ℕ} {g : ℝ → ℝ} {s rA : ℝ}
    (hg : IsCBMForce g s rA) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    (hfree : ∀ w ∈ closure (x '' Ici 0), ∀ i j : Fin N, i ≠ j → cellCoord w i ≠ cellCoord w j)
    (hfixed : ∀ w ∈ closure (x '' Ici 0), ∀ (i : Fin N) (m : Fin N₀), cellCoord w i ≠ x₀ m)
    (hx : ∀ t ≥ 0, HasDerivAt x (systemForce g x₀ (x t)) t)
    (hcomp : IsCompact (closure (x '' Ici 0))) :
    Tendsto (fun t ↦ systemForce g x₀ (x t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (ODE.omegaLimitSet x)) atTop (𝓝 0) ∧
      (∀ x_star ∈ ODE.omegaLimitSet x,
        (∃ r > 0, Metric.ball x_star r ∩ ODE.omegaLimitSet x ⊆ {x_star}) →
        Tendsto x atTop (𝓝 x_star) ∧ systemForce g x₀ x_star = 0) := by
  have hF_zero : Tendsto (fun t ↦ systemForce g x₀ (x t)) atTop (𝓝 0) := by
    simpa using (gradientFlow_tendsto_grad_zero_of_isCompact_closure
      (fun t ht ↦ hasGradientAt_systemPotential hg.1 hg.2.1.le x₀
        (hfree _ (subset_closure ⟨t, ht, rfl⟩)) (hfixed _ (subset_closure ⟨t, ht, rfl⟩)))
      (fun w hw ↦
        (continuousAt_systemForce hg.1 x₀ (hfree w hw) (hfixed w hw)).neg.continuousWithinAt)
      (fun t ht ↦ (hx t ht).congr_deriv (neg_neg _).symm)
      (fun t _ ↦ systemPotential_nonneg hg x₀ (x t)) hcomp).1.neg
  have hinf := ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp
  refine ⟨hF_zero, hinf, fun x_star hx_mem ⟨r, hr, hisol⟩ ↦ ?_⟩
  have hΩ_eq : ODE.omegaLimitSet x = {x_star} := by
    classical
    refine Subset.antisymm (fun y hy ↦ by_contra fun hy_ne ↦ ?_)
      (Set.singleton_subset_iff.mpr hx_mem)
    obtain ⟨_, hzΩ, hzB, hzne⟩ := (ODE.isConnected_omegaLimitSet_of_isCompact_closure
        (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt) hcomp).2 (Metric.ball x_star r)
      ({x_star}ᶜ) Metric.isOpen_ball isOpen_compl_singleton
      (fun z _ ↦ if h : z = x_star then Or.inl (h ▸ Metric.mem_ball_self hr) else Or.inr h)
      ⟨x_star, hx_mem, Metric.mem_ball_self hr⟩ ⟨y, hy, hy_ne⟩
    exact hzne (hisol ⟨hzB, hzΩ⟩)
  obtain ⟨t, ht0, ht_top, hx_sub⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hx_mem
  have hx_cl : x_star ∈ closure (x '' Ici 0) :=
    mem_closure_of_tendsto hx_sub (Eventually.of_forall fun k ↦ ⟨t k, ht0 k, rfl⟩)
  exact ⟨tendsto_iff_dist_tendsto_zero.mpr
      ((hΩ_eq ▸ hinf).congr fun _ ↦ Metric.infDist_singleton),
    tendsto_nhds_unique ((continuousAt_systemForce hg.1 x₀ (hfree x_star hx_cl)
      (hfixed x_star hx_cl)).tendsto.comp hx_sub) (hF_zero.comp ht_top)⟩

/-- **Non-vacuous 3D two-cell instantiation of `cbm_theorem1_potential_decay`**: for the
piecewise-linear CBM force `g(r) = min (r - 1) (max (3/2 - r) 0)` (`s = 1`, `rA = 3/2`) and two
free 3D cells relaxing symmetrically along the first coordinate axis, `x` solves `x'(t) = F(x(t))`
for all `t ≥ 0`, `x 1 ≠ x 0`, `x t → (1/2) • v₀`, `F ((1/2) • v₀) = 0`, and potential convergence
holds. -/
theorem witness_cbm_theorem1_twoCell3D :
    let g : ℝ → ℝ := fun r ↦ min (r - 1) (max (3 / 2 - r) 0)
    let v₀ : EuclideanSpace ℝ (Fin 2 × Fin 3) :=
      WithLp.toLp 2 fun p ↦ if p.2 = 0 then (if p.1 = 0 then -1 else 1) else 0
    let x : ℝ → EuclideanSpace ℝ (Fin 2 × Fin 3) :=
      fun t ↦ (1 / 2 + (1 / 8 : ℝ) * Real.exp (-(2 * t))) • v₀
    IsCBMForce g 1 (3 / 2) ∧ x 1 ≠ x 0 ∧
      AntitoneOn (systemPotential g 1 Fin.elim0 ∘ x) (Ici 0) ∧
      (∃ V_inf ≥ 0, Tendsto (systemPotential g 1 Fin.elim0 ∘ x) atTop (𝓝 V_inf)) ∧
      Tendsto x atTop (𝓝 ((1 / 2 : ℝ) • v₀)) ∧
      systemForce g Fin.elim0 ((1 / 2 : ℝ) • v₀) = 0 := by
  intro g v₀ x; let u : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 8 : ℝ) * Real.exp (-(2 * t))
  have hg : IsCBMForce g 1 (3 / 2) :=
    ⟨(by dsimp [g]; fun_prop : Continuous g).continuousOn, by norm_num, by norm_num,
      fun r hr ↦ (min_le_left _ _).trans (by linarith [hr.2]),
      fun r hr ↦ lt_min (by linarith [hr.1]) (lt_max_of_lt_left (by linarith [hr.2])),
      fun r hr ↦ by dsimp [g]; rw [max_eq_right (by linarith)]; exact min_eq_right (by linarith)⟩
  have hdist_smul : ∀ c : ℝ, 0 < c →
      relDist (cellCoord (c • v₀) 0) (cellCoord (c • v₀) 1) = 2 * c := fun c hc ↦ by
    have hsq : relDist (cellCoord (c • v₀) 0) (cellCoord (c • v₀) 1) ^ 2 = (2 * c) ^ 2 := by
      rw [relDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [cellCoord_apply, v₀]
      ring
    nlinarith [relDist_nonneg (cellCoord (c • v₀) 0) (cellCoord (c • v₀) 1)]
  have hF_smul : ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 5 / 8 →
      systemForce g Fin.elim0 (c • v₀) = (1 - 2 * c) • v₀ := fun c hc1 hc2 ↦ by
    have hg_val : g (2 * c) = 2 * c - 1 := by
      dsimp [g]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hc_ne : 2 * c ≠ 0 := by linarith
    ext ⟨i, k⟩; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k)
      (cellCoord_systemForce g Fin.elim0 (c • v₀) i)
    simp only [cellCoord_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc
    rw [hc, PiLp.smul_apply, smul_eq_mul]
    have hsum : ∀ (a b : Fin 2), (Finset.univ.erase a : Finset (Fin 2)) = {b} →
        (∑ j ∈ Finset.univ.erase a,
          pairForce g (cellCoord (c • v₀) a) (cellCoord (c • v₀) j)).ofLp k =
          (pairForce g (cellCoord (c • v₀) a) (cellCoord (c • v₀) b)).ofLp k :=
      fun a b h ↦ by rw [h, Finset.sum_singleton]
    fin_cases i <;>
      (dsimp
       first | rw [hsum 0 1 (by decide), pairForce_def, relDir_def] |
         rw [hsum 1 0 (by decide), pairForce_def, relDir_def, relDist_comm]
       rw [hdist_smul c (by linarith), hg_val]
       fin_cases k <;> simp [v₀, cellCoord_apply, relPos_def]; field_simp; ring)
  have hfree : ∀ t ≥ 0, ∀ i j : Fin 2, i ≠ j → cellCoord (x t) i ≠ cellCoord (x t) j :=
    fun t _ i j hij heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
      have hval : ∀ k : Fin 2, (cellCoord (x t) k).ofLp 0 =
          (if k = 0 then -1 else 1) * (1 / 2 + 1 / 8 * Real.exp (-(2 * t))) := fun k ↦ by
        fin_cases k <;> simp [x, v₀, cellCoord_apply]
      rw [hval i, hval j] at h0
      fin_cases i <;> fin_cases j <;> simp at hij h0 <;> linarith [Real.exp_pos (-(2 * t))]
  have hx : ∀ t ≥ 0, HasDerivAt x (systemForce g Fin.elim0 (x t)) t := fun t ht ↦ by
    rw [show x t = u t • v₀ from rfl, hF_smul (u t)
      (by dsimp [u]; linarith [Real.exp_pos (-(2 * t))])
      (by dsimp [u]; linarith [Real.exp_le_one_iff.mpr (by linarith : -(2 * t) ≤ 0)])]
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * s)) (-2) t :=
      (((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg).congr_deriv (by ring)
    have hu : HasDerivAt u (-((1 / 4 : ℝ) * Real.exp (-(2 * t)))) t :=
      ((h1.exp.const_mul (1 / 8 : ℝ)).const_add (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (hu.smul_const v₀).congr_deriv (by dsimp [u]; congr 1; ring)
  obtain ⟨hanti, hlim⟩ :=
    cbm_theorem1_potential_decay hg Fin.elim0 hfree (fun _ _ _ m ↦ m.elim0) hx
  have hu : Tendsto u atTop (𝓝 (1 / 2)) := by
    simpa [u] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_const_nhds.pos_mul_atTop two_pos tendsto_id)).const_mul (1 / 8 : ℝ)).const_add
        (1 / 2 : ℝ)
  exact ⟨hg, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦ v (0, 0)) h
      simp [x, v₀] at h0,
    hanti, hlim, hu.smul_const v₀, by rw [hF_smul (1 / 2) le_rfl (by norm_num)]; norm_num⟩

/-- **Direct CBM Theorem 2 instantiation**: adaptive global error bound for `systemForcePi`
using `Matrix.lpLogNorm ⊤ (cbmJacobian (cbmAllBlocks g gp x₀ (WithLp.toLp 2 w)))`. -/
theorem cbm_theorem2_adaptive_globalError {N N₀ d : ℕ} [NeZero N] [NeZero d]
    {g gp : ℝ → ℝ} (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {U : Set (Fin N × Fin d → ℝ)} (hU : Convex ℝ U) {L : ℝ}
    (hfree : ∀ w ∈ U, ∀ i j : Fin N, i ≠ j →
      cellCoord (WithLp.toLp 2 w) i ≠ cellCoord (WithLp.toLp 2 w) j)
    (hfixed : ∀ w ∈ U, ∀ (i : Fin N) (m : Fin N₀), cellCoord (WithLp.toLp 2 w) i ≠ x₀ m)
    (hg_free : ∀ w ∈ U, ∀ i j : Fin N, i ≠ j →
      HasDerivAt g (gp (relDist (cellCoord (WithLp.toLp 2 w) i) (cellCoord (WithLp.toLp 2 w) j)))
        (relDist (cellCoord (WithLp.toLp 2 w) i) (cellCoord (WithLp.toLp 2 w) j)))
    (hg_fixed : ∀ w ∈ U, ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord (WithLp.toLp 2 w) i) (x₀ m)))
        (relDist (cellCoord (WithLp.toLp 2 w) i) (x₀ m)))
    (hA_cont : ContinuousOn (fun w ↦ cbmJacobian (cbmAllBlocks g gp x₀ (WithLp.toLp 2 w))) U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (cbmJacobian (cbmAllBlocks g gp x₀ (WithLp.toLp 2 w))) ≤ L)
    {n p : ℕ} {t : ℕ → ℝ} {ε C_min C_max : ℝ} {C : ℕ → ℝ}
    {x_num : ℕ → Fin N × Fin d → ℝ} {y : ℕ → ℝ → Fin N × Fin d → ℝ}
    (hε : 0 < ε) (hC_min_pos : 0 < C_min) (hC_min_le_max : C_min ≤ C_max)
    (ht0 : t 0 = 0) (hdt_pos : ∀ i < n, 0 < t (i + 1) - t i)
    (hC_bounds : ∀ i < n, C_min ≤ C i ∧ C i ≤ C_max)
    (hadapt : ∀ i < n, C i * (t (i + 1) - t i) ^ (p + 1) = ε)
    (hy_init : ∀ i ≤ n, y i (t i) = x_num i)
    (hy_mem : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), y i s ∈ U)
    (hy_ode : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), HasDerivAt (y i) (systemForcePi g x₀ (y i s)) s)
    (hloc : ∀ i < n, ‖y i (t (i + 1)) - x_num (i + 1)‖ ≤ C i * (t (i + 1) - t i) ^ (p + 1)) :
    (∀ i < n, t (i + 1) - t i ≤ (ε / C_min) ^ (1 / ((p : ℝ) + 1))) ∧
    ‖y 0 (t n) - x_num n‖ ≤
      ε ^ ((p : ℝ) / ((p : ℝ) + 1)) * (C_max / C_min ^ ((p : ℝ) / ((p : ℝ) + 1))) *
        (if 0 ≤ L then 1 else Real.exp (-L * (ε / C_min) ^ (1 / ((p : ℝ) + 1)))) *
        gronwallEnvelope L (t n) := by
  have : Nonempty (Fin N × Fin d) := ⟨(⟨0, NeZero.pos N⟩, ⟨0, NeZero.pos d⟩)⟩
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin d ↦ ℝ)
  have hF : ∀ w ∈ U, HasFDerivAt (systemForcePi g x₀)
      (cbmJacobian (cbmAllBlocks g gp x₀ (WithLp.toLp 2 w))).mulVecLin.toContinuousLinearMap w :=
    fun w hw ↦ ((e.hasFDerivAt.comp (WithLp.toLp 2 w) (hasFDerivAt_systemForce x₀ (hfree w hw)
      (hfixed w hw) (hg_free w hw) (hg_fixed w hw))).comp w e.symm.hasFDerivAt).congr_fderiv
      (by ext v q; rfl)
  exact theorem2_adaptive_globalError hU hF hA_cont hL hε hC_min_pos hC_min_le_max
    ht0 hdt_pos hC_bounds hadapt hy_init hy_mem hy_ode hloc

private lemma cbm_backwardEuler_data {N N₀ d : ℕ} [NeZero N] [NeZero d]
    {g gp : ℝ → ℝ} {s rA c : ℝ} (hg : IsCBMForce g s rA) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin N × Fin d))} (hB : Convex ℝ B)
    (hfree : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → cellCoord w i ≠ cellCoord w j)
    (hfixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀), cellCoord w i ≠ x₀ m)
    (hg_free : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → HasDerivAt g
      (gp (relDist (cellCoord w i) (cellCoord w j))) (relDist (cellCoord w i) (cellCoord w j)))
    (hg_fixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord w i) (x₀ m))) (relDist (cellCoord w i) (x₀ m)))
    (hA_cont : ContinuousOn (fun w ↦ cbmJacobian (cbmAllBlocks g gp x₀ w)) B)
    (hspec : ∀ w ∈ B, (Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmPart (cbmJacobian (cbmAllBlocks g gp x₀ w)))).eigenvalues) ≤ c) :
    (∀ w ∈ B, HasFDerivAt (systemForce g x₀)
      (cbmJacobian (cbmAllBlocks g gp x₀ w)).toEuclideanLin.toContinuousLinearMap w) ∧
    ODE.IsOneSidedLipschitzOn (systemForce g x₀) c B ∧
    (∀ w ∈ B, HasGradientAt (systemPotential g s x₀) (-systemForce g x₀ w) w) ∧
    ContinuousOn (systemForce g x₀) B := by
  have : Nonempty (Fin N × Fin d) := ⟨(⟨0, NeZero.pos N⟩, ⟨0, NeZero.pos d⟩)⟩
  have hF : ∀ w ∈ B, HasFDerivAt (systemForce g x₀)
      (cbmJacobian (cbmAllBlocks g gp x₀ w)).toEuclideanLin.toContinuousLinearMap w := fun w hw ↦
    hasFDerivAt_systemForce x₀ (hfree w hw) (hfixed w hw) (hg_free w hw) (hg_fixed w hw)
  exact ⟨hF, isOneSidedLipschitzOn_of_symmPart_eigenvalue_le hB hF hA_cont hspec,
    fun w hw ↦ hasGradientAt_systemPotential hg.1 hg.2.1.le x₀ (hfree w hw) (hfixed w hw),
    fun w hw ↦ (hF w hw).continuousAt.continuousWithinAt⟩

/-- **Direct CBM Theorem 3 instantiation**: backward Euler dissipation for `systemPotential`
and `systemForce` on a convex domain `B` with symmetric-Jacobian eigenvalue bound `c`. -/
theorem cbm_theorem3_dissipation {N N₀ d : ℕ} [NeZero N] [NeZero d]
    {g gp : ℝ → ℝ} {s rA c Δt : ℝ} (hg : IsCBMForce g s rA)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin N × Fin d))}
    (hB : Convex ℝ B) (hΔt : 0 < Δt)
    (hfree : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → cellCoord w i ≠ cellCoord w j)
    (hfixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀), cellCoord w i ≠ x₀ m)
    (hg_free : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → HasDerivAt g
      (gp (relDist (cellCoord w i) (cellCoord w j))) (relDist (cellCoord w i) (cellCoord w j)))
    (hg_fixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord w i) (x₀ m))) (relDist (cellCoord w i) (x₀ m)))
    (hA_cont : ContinuousOn (fun w ↦ cbmJacobian (cbmAllBlocks g gp x₀ w)) B)
    (hspec : ∀ w ∈ B, (Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmPart (cbmJacobian (cbmAllBlocks g gp x₀ w)))).eigenvalues) ≤ c)
    {x_curr x_next : EuclideanSpace ℝ (Fin N × Fin d)} (hcurr : x_curr ∈ B) (hnext : x_next ∈ B)
    (hstep : x_next = x_curr + Δt • systemForce g x₀ x_next) :
    systemPotential g s x₀ x_next - systemPotential g s x₀ x_curr ≤
      (c / 2 - 1 / Δt) * ‖x_next - x_curr‖ ^ 2 := by
  obtain ⟨_, hlip, hgrad, hcont⟩ :=
    cbm_backwardEuler_data hg x₀ hB hfree hfixed hg_free hg_fixed hA_cont hspec
  exact theorem3_backwardEuler_dissipation hB hgrad hcont hlip hΔt hcurr hnext hstep

/-- **Direct CBM Corollary 1 instantiation**: potential convergence and square-summable steps for
backward Euler iterates of `systemForce g x₀`. -/
theorem cbm_corollary1_convergence {N N₀ d : ℕ} [NeZero N] [NeZero d]
    {g gp : ℝ → ℝ} {s rA c Δt : ℝ} (hg : IsCBMForce g s rA)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin N × Fin d))}
    (hB : Convex ℝ B) (hΔt : 0 < Δt) (hdt_bound : 0 < c → Δt < 1 / c)
    (hfree : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → cellCoord w i ≠ cellCoord w j)
    (hfixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀), cellCoord w i ≠ x₀ m)
    (hg_free : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → HasDerivAt g
      (gp (relDist (cellCoord w i) (cellCoord w j))) (relDist (cellCoord w i) (cellCoord w j)))
    (hg_fixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord w i) (x₀ m))) (relDist (cellCoord w i) (x₀ m)))
    (hA_cont : ContinuousOn (fun w ↦ cbmJacobian (cbmAllBlocks g gp x₀ w)) B)
    (hspec : ∀ w ∈ B, (Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmPart (cbmJacobian (cbmAllBlocks g gp x₀ w)))).eigenvalues) ≤ c)
    {x : ℕ → EuclideanSpace ℝ (Fin N × Fin d)} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • systemForce g x₀ (x (n + 1))) :
    Antitone (systemPotential g s x₀ ∘ x) ∧
      (∃ V_inf ≥ 0, Tendsto (systemPotential g s x₀ ∘ x) atTop (𝓝 V_inf)) ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ systemForce g x₀ (x (n + 1))) atTop (𝓝 0) := by
  obtain ⟨_, hlip, hgrad, hcont⟩ :=
    cbm_backwardEuler_data hg x₀ hB hfree hfixed hg_free hg_fixed hA_cont hspec
  exact corollary1_potential_tendsto_of_dt_lt_inv hB hgrad hcont hlip hΔt hdt_bound
    hxB hstep (fun n ↦ systemPotential_nonneg hg x₀ (x n))

/-- **CBM Corollary 1 (exponential convergence when `c < 0`)**: backward Euler iterates staying in
`B` with `closure (Set.range x) ⊆ B` form a Cauchy sequence converging exponentially to an
equilibrium `x_inf ∈ B` with `systemPotential g s x₀ (x n) → systemPotential g s x₀ x_inf`. -/
theorem cbm_corollary1_tendsto_of_neg_oneSidedLip {N N₀ d : ℕ} [NeZero N] [NeZero d]
    {g gp : ℝ → ℝ} {s rA c Δt : ℝ} (hg : IsCBMForce g s rA)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin N × Fin d))}
    (hB : Convex ℝ B) (hc : c < 0) (hΔt : 0 < Δt)
    (hfree : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → cellCoord w i ≠ cellCoord w j)
    (hfixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀), cellCoord w i ≠ x₀ m)
    (hg_free : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → HasDerivAt g
      (gp (relDist (cellCoord w i) (cellCoord w j))) (relDist (cellCoord w i) (cellCoord w j)))
    (hg_fixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord w i) (x₀ m))) (relDist (cellCoord w i) (x₀ m)))
    (hA_cont : ContinuousOn (fun w ↦ cbmJacobian (cbmAllBlocks g gp x₀ w)) B)
    (hspec : ∀ w ∈ B, (Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmPart (cbmJacobian (cbmAllBlocks g gp x₀ w)))).eigenvalues) ≤ c)
    {x : ℕ → EuclideanSpace ℝ (Fin N × Fin d)} (hxB : ∀ n, x n ∈ B)
    (hsub : closure (Set.range x) ⊆ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • systemForce g x₀ (x (n + 1))) :
    ∃ x_inf ∈ B, systemForce g x₀ x_inf = 0 ∧
      (∀ n, ‖x n - x_inf‖ ≤ (1 - c * Δt)⁻¹ ^ n * ‖x 0 - x_inf‖) ∧
      Tendsto x atTop (𝓝 x_inf) ∧
      Tendsto (systemPotential g s x₀ ∘ x) atTop (𝓝 (systemPotential g s x₀ x_inf)) := by
  obtain ⟨hF, hlip, hgrad, _⟩ :=
    cbm_backwardEuler_data hg x₀ hB hfree hfixed hg_free hg_fixed hA_cont hspec
  have hden : 1 < 1 - c * Δt := by nlinarith
  have hden_pos : 0 < 1 - c * Δt := by linarith
  have hstep_con : ∀ n, ‖x (n + 2) - x (n + 1)‖ ≤ (1 - c * Δt)⁻¹ * ‖x (n + 1) - x n‖ :=
    fun n ↦ by
      have hlip_n := hlip (x (n + 2)) (hxB (n + 2)) (x (n + 1)) (hxB (n + 1))
      rw [real_inner_comm] at hlip_n
      have hinner : inner ℝ (x (n + 2) - x (n + 1)) (x (n + 2) - x (n + 1)) -
          inner ℝ (x (n + 2) - x (n + 1)) (x (n + 1) - x n) =
          Δt * inner ℝ (x (n + 2) - x (n + 1))
            (systemForce g x₀ (x (n + 2)) - systemForce g x₀ (x (n + 1))) := by
        rw [← inner_sub_right, ← eq_sub_of_add_eq' (hstep (n + 1)).symm,
          ← eq_sub_of_add_eq' (hstep n).symm, ← smul_sub, inner_smul_right]
      rcases eq_or_lt_of_le (norm_nonneg (x (n + 2) - x (n + 1))) with h0 | hpos
      · rw [← h0]; positivity
      · rw [mul_comm (1 - c * Δt)⁻¹, le_mul_inv_iff₀ hden_pos, mul_comm]
        exact le_of_mul_le_mul_left (by
          nlinarith [mul_le_mul_of_nonneg_left hlip_n hΔt.le,
            real_inner_le_norm (x (n + 2) - x (n + 1)) (x (n + 1) - x n),
            real_inner_self_eq_norm_sq (x (n + 2) - x (n + 1))]) hpos
  have hgeom : ∀ n, dist (x n) (x (n + 1)) ≤ ‖x 1 - x 0‖ * (1 - c * Δt)⁻¹ ^ n := fun n ↦ by
    rw [dist_eq_norm, norm_sub_rev]; induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_left_comm]; exact (hstep_con k).trans
        (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hden_pos.le))
  obtain ⟨x_inf, hx_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (inv_lt_one_of_one_lt₀ hden) hgeom)
  have hxinfB : x_inf ∈ B :=
    hsub (mem_closure_of_tendsto hx_lim (Eventually.of_forall fun n ↦ ⟨n, rfl⟩))
  have hFeq : systemForce g x₀ x_inf = 0 := tendsto_nhds_unique
    ((hF x_inf hxinfB).continuousAt.tendsto.comp ((tendsto_add_atTop_iff_nat 1).mpr hx_lim))
    (cbm_corollary1_convergence hg x₀ hB hΔt (fun h ↦ absurd h hc.not_gt)
      hfree hfixed hg_free hg_fixed hA_cont hspec hxB hstep).2.2.2.2
  exact ⟨x_inf, hxinfB, hFeq, corollary1_tendsto_of_neg_oneSidedLip hlip hc hΔt hxB hstep
    hxinfB hFeq ((hgrad x_inf hxinfB).differentiableAt.continuousAt)⟩

/-- **CBM Corollary 1 (cluster points and isolated-cluster-point convergence)**: for bounded CBM
backward Euler iterates staying in `B` with `closure (Set.range x) ⊆ B`, cluster points exist and
are equilibria, and any isolated cluster point `x_inf` attracts `x n → x_inf` with
`systemForce g x₀ x_inf = 0` and `systemPotential g s x₀ (x n) → systemPotential g s x₀ x_inf`. -/
theorem cbm_corollary1_tendsto_of_isolated_cluster_point {N N₀ d : ℕ} [NeZero N] [NeZero d]
    {g gp : ℝ → ℝ} {s rA c Δt : ℝ} (hg : IsCBMForce g s rA)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin N × Fin d))}
    (hB : Convex ℝ B) (hΔt : 0 < Δt) (hdt_bound : 0 < c → Δt < 1 / c)
    (hfree : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → cellCoord w i ≠ cellCoord w j)
    (hfixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀), cellCoord w i ≠ x₀ m)
    (hg_free : ∀ w ∈ B, ∀ i j : Fin N, i ≠ j → HasDerivAt g
      (gp (relDist (cellCoord w i) (cellCoord w j))) (relDist (cellCoord w i) (cellCoord w j)))
    (hg_fixed : ∀ w ∈ B, ∀ (i : Fin N) (m : Fin N₀),
      HasDerivAt g (gp (relDist (cellCoord w i) (x₀ m))) (relDist (cellCoord w i) (x₀ m)))
    (hA_cont : ContinuousOn (fun w ↦ cbmJacobian (cbmAllBlocks g gp x₀ w)) B)
    (hspec : ∀ w ∈ B, (Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmPart (cbmJacobian (cbmAllBlocks g gp x₀ w)))).eigenvalues) ≤ c)
    {x : ℕ → EuclideanSpace ℝ (Fin N × Fin d)} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • systemForce g x₀ (x (n + 1)))
    (hbdd : Bornology.IsBounded (Set.range x)) (hsub : closure (Set.range x) ⊆ B) :
    (∃ x_star, MapClusterPt x_star atTop x) ∧
      (∀ x_star, MapClusterPt x_star atTop x → systemForce g x₀ x_star = 0) ∧
      (∀ x_inf, MapClusterPt x_inf atTop x →
        (∃ r > 0, Metric.ball x_inf r ∩ {y | MapClusterPt y atTop x} ⊆ {x_inf}) →
        Tendsto x atTop (𝓝 x_inf) ∧ systemForce g x₀ x_inf = 0 ∧
          Tendsto (systemPotential g s x₀ ∘ x) atTop (𝓝 (systemPotential g s x₀ x_inf))) := by
  obtain ⟨_, hlip, hgrad, hcont⟩ :=
    cbm_backwardEuler_data hg x₀ hB hfree hfixed hg_free hg_fixed hA_cont hspec
  have hcΔt : c / 2 - 1 / Δt < 0 := by
    by_cases hc : 0 < c
    · linarith [(lt_div_iff₀ hΔt).mpr ((lt_div_iff₀' hc).mp (hdt_bound hc))]
    · linarith [one_div_pos.mpr hΔt]
  obtain ⟨V_inf, _, hV_tend, hcl_ex, hcluster, _⟩ := corollary1_cluster_points_finiteDimensional
    hB hgrad hcont hlip hΔt hcΔt hxB hstep (fun n ↦ systemPotential_nonneg hg x₀ (x n)) hbdd hsub
  obtain ⟨_, _, _, hstep_zero, _⟩ := cbm_corollary1_convergence hg x₀ hB hΔt hdt_bound
    hfree hfixed hg_free hg_fixed hA_cont hspec hxB hstep
  refine ⟨hcl_ex, fun x_star hcl ↦ (hcluster x_star hcl).1,
    fun x_inf hcl ⟨r, hr_pos, hr_iso⟩ ↦ ?_⟩
  have hx_tend : Tendsto x atTop (𝓝 x_inf) := by
    rw [Metric.tendsto_atTop]; intro ε hε; let δ : ℝ := min ε (r / 2)
    have hhalf : 0 < δ / 2 := half_pos (lt_min hε (half_pos hr_pos))
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hstep_zero) (δ / 2) hhalf
    by_contra hnot; push Not at hnot
    have hfreq_ann : ∃ᶠ n in atTop, x n ∈
        closure (Set.range x) ∩ (Metric.closedBall x_inf δ \ Metric.ball x_inf (δ / 2)) := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨a, ha_ge, ha_in⟩ := (Filter.frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds x_inf hhalf))) (max N N₀)
      obtain ⟨b, hb_ge, hb_out⟩ := hnot a
      have hex : ∃ m, a ≤ m ∧ δ / 2 ≤ dist (x m) x_inf :=
        ⟨b, hb_ge, (by linarith [min_le_left ε (r / 2)] : δ / 2 ≤ ε).trans hb_out⟩
      classical
      let m := Nat.find hex; have hm := Nat.find_spec hex
      have hma : a < m := lt_of_le_of_ne hm.1 fun h ↦ (Metric.mem_ball.mp ha_in).not_ge (h ▸ hm.2)
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le a) hma
      have hprev : dist (x (m - 1)) x_inf < δ / 2 := by_contra fun hge ↦
        Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos) ⟨Nat.le_sub_one_of_lt hma, not_lt.mp hge⟩
      have hstep_m : dist (x m) (x (m - 1)) < δ / 2 := by
        have hs := hN₀ _ ((le_max_right N N₀).trans (ha_ge.trans (Nat.le_sub_one_of_lt hma)))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm,
          Nat.sub_add_cancel hm_pos] at hs
      exact ⟨m, (le_max_left N N₀).trans (ha_ge.trans hm.1), subset_closure ⟨m, rfl⟩,
        Metric.mem_closedBall.mpr (by linarith [dist_triangle (x m) (x (m - 1)) x_inf]),
        fun hlt ↦ (Metric.mem_ball.mp hlt).not_ge hm.2⟩
    obtain ⟨y, hy_mem, hy_cl⟩ :=
      (hbdd.isCompact_closure.inter_right (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball))
        |>.exists_mapClusterPt_of_frequently hfreq_ann
    exact hy_mem.2.2 (hr_iso ⟨Metric.closedBall_subset_ball
      (by linarith [min_le_right ε (r / 2)]) hy_mem.2.1, hy_cl⟩ ▸ Metric.mem_ball_self hhalf)
  exact ⟨hx_tend, (hcluster x_inf hcl).1, (hcluster x_inf hcl).2 ▸ hV_tend⟩

/-- **Global non-uniqueness witness for `eq:Dtbound2` on a 2-cell 1D cubic CBM**:
with `μ = 5.7, s = 1, r_A = 1.5`, at the resting configuration `x^n = (0, 8/5)` (`r = 1.6 > r_A`),
we have `F(x^n) = 0` and `A(x^n) = 0` (so `Δt * λ_max(A(x^n)) = 0 < 1` for `Δt = 125/57`), yet
`x' = (3/20, 29/20) ≠ x^n` also satisfies `x' = x^n + Δt • F(x')`. -/
theorem counterexample_eq_Dtbound2_global_nonunique :
    let g := cubicForce (57 / 10) 1 (3 / 2)
    let xn : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else (8 / 5 : ℝ)
    let x' : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then (3 / 20 : ℝ) else (29 / 20 : ℝ)
    let Δt : ℝ := 125 / 57
    let A := cbmJacobian (cbmAllBlocks g (fun _ ↦ (0 : ℝ)) Fin.elim0 xn)
    IsCBMForce g 1 (3 / 2) ∧ 0 < Δt ∧ systemForce g Fin.elim0 xn = 0 ∧
      HasFDerivAt (systemForce g Fin.elim0)
        (Matrix.toEuclideanCLM (n := Fin 2 × Fin 1) (𝕜 := ℝ) A) xn ∧
      A = 0 ∧
      Δt * (isSymm_cbmJacobian_of_systemForce g (fun _ ↦ 0) Fin.elim0 xn).maxEigenvalue < 1 ∧
      x' ≠ xn ∧ x' = xn + Δt • systemForce g Fin.elim0 x' := by
  intro g xn x' Δt A
  have hg : IsCBMForce g 1 (3 / 2) :=
    cubicForce_isCBMForce (by norm_num) (by norm_num) (by norm_num)
  have hdn : relDist (cellCoord xn 0) (cellCoord xn 1) = 8 / 5 := by
    rw [relDist_finOne_eq]; simp [xn, cellCoord_apply]; norm_num
  have hpair : ∀ (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) (a b : Fin 2),
      (Finset.univ.erase a : Finset (Fin 2)) = {b} → (systemForce g Fin.elim0 z).ofLp (a, 0) =
        (pairForce g (cellCoord z a) (cellCoord z b)).ofLp 0 := fun z a b her ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (cellCoord_systemForce g Fin.elim0 z a)
    simp only [cellCoord_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
    rw [h0, her, Finset.sum_singleton]
  have hFn : systemForce g Fin.elim0 xn = 0 := by
    have hg0 : g (8 / 5) = 0 := by dsimp [g]; rw [cubicForce_of_ge (by norm_num)]
    ext ⟨i, k⟩; cases Subsingleton.elim k 0; fin_cases i <;> dsimp
    · rw [hpair xn 0 1 (by decide), pairForce_def, hdn, hg0, zero_smul]; rfl
    · rw [hpair xn 1 0 (by decide), pairForce_def, relDist_comm, hdn, hg0, zero_smul]; rfl
  have hfree : ∀ i j : Fin 2, i ≠ j → cellCoord xn i ≠ cellCoord xn j := fun i j hij h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    have hval : ∀ k : Fin 2, (cellCoord xn k).ofLp 0 = if k = 0 then 0 else 8 / 5 := fun k ↦ by
      fin_cases k <;> simp [xn, cellCoord_apply]
    rw [hval i, hval j] at h0
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num at h0
  have hg_free : ∀ i j : Fin 2, i ≠ j →
      HasDerivAt g 0 (relDist (cellCoord xn i) (cellCoord xn j)) := fun i j hij ↦ by
    have h01 : HasDerivAt g 0 (relDist (cellCoord xn 0) (cellCoord xn 1)) :=
      hdn ▸ hasDerivAt_cubicForce_of_ge (by norm_num) (by norm_num)
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact h01 | (rw [relDist_comm]; exact h01)
  have hA0 : A = 0 := by
    ext ⟨i, k⟩ ⟨j, l⟩; cases Subsingleton.elim k 0; cases Subsingleton.elim l 0
    fin_cases i <;> fin_cases j <;>
      simp [A, cbmJacobian_apply, cbmAllBlocks_def, cbmPairSubJacobian_1D_eq]
  have hmax0 :
      (isSymm_cbmJacobian_of_systemForce g (fun _ ↦ 0) Fin.elim0 xn).maxEigenvalue = 0 := by
    obtain ⟨v, hv1, heig⟩ := (isSymm_cbmJacobian_of_systemForce g (fun _ ↦ 0) Fin.elim0
      xn).exists_unit_eigenvector_maxEigenvalue
    exact (smul_eq_zero.mp (by change A *ᵥ v = _ at heig; rw [← heig, hA0, Matrix.zero_mulVec]))
      |>.resolve_right fun h0 ↦ by simp [h0] at hv1
  have hdx' : relDist (cellCoord x' 0) (cellCoord x' 1) = 13 / 10 := by
    rw [relDist_finOne_eq]; simp [x', cellCoord_apply]; norm_num
  have hstep : x' = xn + Δt • systemForce g Fin.elim0 x' := by
    ext ⟨i, k⟩; cases Subsingleton.elim k 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;>
      (dsimp
       first | rw [hpair x' 0 1 (by decide), pairForce_def, relDir_def, hdx'] |
         rw [hpair x' 1 0 (by decide), pairForce_def, relDir_def, relDist_comm, hdx']
       simp only [PiLp.smul_apply, smul_eq_mul, relPos_def, PiLp.sub_apply, cellCoord_apply, x']
       dsimp only [xn, Δt, g]; rw [cubicForce_of_mem_Icc (by norm_num) (by norm_num)]; norm_num)
  exact ⟨hg, by norm_num [Δt], hFn, hasFDerivAt_systemForce (g := g) (gp := fun _ ↦ 0) Fin.elim0
    hfree (fun _ m ↦ m.elim0) hg_free (fun _ m ↦ m.elim0), hA0,
    by rw [hmax0, mul_zero]; norm_num, fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ v (0, 0)) heq
      simp [x', xn] at h0, hstep⟩

end AlgorithmsAndInstantiations

end Papers.arxiv_2206_00339
