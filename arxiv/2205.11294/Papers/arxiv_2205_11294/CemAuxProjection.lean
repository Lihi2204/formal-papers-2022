module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemAuxiliary
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Multi-Continuum $L^2$ Zero-Extensions, Auxiliary Spaces, and Projections

Formalizes coordinatewise $[L^2(D)]^N \to [L^2(\Omega)]^N$ zero-extension, compatibility with
restriction and sample-weighted mass forms, $[L^2(D)]^N$-density of $\mathbf{V}_0(D)$, auxiliary
subspaces $\mathbf{V}_{\mathrm{aux}}^{(j)}$, $\mathbf{V}_{\mathrm{aux}}$,
$\mathbf{V}_{\mathrm{aux}}(K_{j,m})$, $\phi$-orthogonality, projections $\pi_j, \pi$, and
feasible lifts (`arXiv:2205.11294v1`, Section 4.1  and Section 4.3 )
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Multi-Continuum $L^2$ Zero-Extension, Compatibility, and Value Density -/

section L2ZeroExtension

private def mapPiLp2L {N : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    PiLp 2 (fun _ : Fin N ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ f (v i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add f (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul f c (u i) } 1 fun v ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, one_mul, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf (v i)) 2)
      (mul_nonneg zero_le_one (norm_nonneg v))

variable {d N : ℕ} {D U Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coordinatewise $L^2$ zero-extension $[L^2(D)]^N \to [L^2(\Omega)]^N$ on $D \le \Omega$. -/
def extendMultiContinuumL2ByZeroL (hD : D ≤ Ω) : MultiContinuumL2 N D →L[ℝ] MultiContinuumL2 N Ω :=
  mapPiLp2L (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure (EuclideanSpace ℝ (Fin d)))
    D.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hD)).toContinuousLinearMap
    fun x ↦ (LinearIsometry.norm_map _ x).le

/-- Definitional unfolding of `extendMultiContinuumL2ByZeroL`. -/
theorem extendMultiContinuumL2ByZeroL_def (hD : D ≤ Ω) (v : MultiContinuumL2 N D) :
    extendMultiContinuumL2ByZeroL hD v = WithLp.toLp 2 (fun i ↦ TauCeti.extendByZeroLpₗᵢ ℝ
      (volume : Measure (EuclideanSpace ℝ (Fin d))) D.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hD) (v i)) := by rfl

/-- Coordinatewise evaluation of `extendMultiContinuumL2ByZeroL`. -/
@[simp, grind =]
theorem extendMultiContinuumL2ByZeroL_apply (hD : D ≤ Ω) (v : MultiContinuumL2 N D) (i : Fin N) :
    extendMultiContinuumL2ByZeroL hD v i = TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure
      (EuclideanSpace ℝ (Fin d))) D.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hD) (v i) :=
  by rfl

/-- Isometric property of `extendMultiContinuumL2ByZeroL`. -/
@[simp, grind =]
theorem norm_extendMultiContinuumL2ByZeroL (hD : D ≤ Ω) (v : MultiContinuumL2 N D) :
    ‖extendMultiContinuumL2ByZeroL hD v‖ = ‖v‖ :=
  sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Restricting a zero-extended $L^2$ field back to its own subdomain recovers it. -/
@[grind =]
theorem restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_self (hD : D ≤ Ω)
    (v : MultiContinuumL2 N D) :
    restrictMultiContinuumL2L hD (extendMultiContinuumL2ByZeroL hD v) = v := by
  ext i : 1; apply Lp.ext
  refine (restrictMultiContinuumL2L_coeFn_ae hD (extendMultiContinuumL2ByZeroL hD v) i).trans ?_
  rw [extendMultiContinuumL2ByZeroL_apply]
  exact TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ D.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hD) (v i)

/-- Restricting an $L^2$ zero-extension from $D$ to a disjoint open set $U \le \Omega$ vanishes. -/
theorem restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_eq_zero_of_disjoint
    (hD : D ≤ Ω) (hU : U ≤ Ω) (hdisj : Disjoint U D) (v : MultiContinuumL2 N D) :
    restrictMultiContinuumL2L hU (extendMultiContinuumL2ByZeroL hD v) = 0 := by
  ext i : 1; simp only [PiLp.zero_apply]; apply Lp.ext
  filter_upwards [restrictMultiContinuumL2L_coeFn_ae hU _ i,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
      (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ D.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hD) (v i)), ae_restrict_mem U.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2 hxU h0
  rw [h1, extendMultiContinuumL2ByZeroL_apply, h2 ((Set.disjoint_left.mpr fun _ hxU hxD ↦
    hdisj.le_bot ⟨hxU, hxD⟩).notMem_of_mem_left hxU), h0, Pi.zero_apply]

/-- Functoriality of $L^2$ zero-extension across nested open subdomains $D \le U \le \Omega$. -/
theorem extendMultiContinuumL2ByZeroL_extendMultiContinuumL2ByZeroL (hDU : D ≤ U) (hUΩ : U ≤ Ω)
    (v : MultiContinuumL2 N D) : extendMultiContinuumL2ByZeroL hUΩ
      (extendMultiContinuumL2ByZeroL hDU v) = extendMultiContinuumL2ByZeroL (hDU.trans hUΩ) v := by
  ext i : 1; simp only [extendMultiContinuumL2ByZeroL_apply,
    TauCeti.extendByZeroLpₗᵢ_extendByZeroLpₗᵢ]

/-- Injectivity of `extendMultiContinuumL2ByZeroL`. -/
theorem extendMultiContinuumL2ByZeroL_injective (hD : D ≤ Ω) :
    Function.Injective (extendMultiContinuumL2ByZeroL (N := N) hD) := fun _ _ huv ↦ by
  simpa only [restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_self] using
    congrArg (restrictMultiContinuumL2L hD) huv

/-- Functoriality of Sobolev zero-extension across nested open subdomains $D \le U \le \Omega$. -/
theorem extendMultiContinuumByZeroL_extendMultiContinuumByZeroL (hDU : D ≤ U) (hUΩ : U ≤ Ω)
    (u : MultiContinuumSpace N D) : extendMultiContinuumByZeroL hUΩ
      (extendMultiContinuumByZeroL hDU u) = extendMultiContinuumByZeroL (hDU.trans hUΩ) u := by
  ext i : 1; simp only [extendMultiContinuumByZeroL_apply, TauCeti.W1p0.extendByZeroL_extendByZeroL]

/-- Compatibility between `multiContinuumValueL` and `extendMultiContinuumByZeroL`. -/
theorem multiContinuumValueL_extendMultiContinuumByZeroL (hD : D ≤ Ω)
    (u : MultiContinuumSpace N D) : multiContinuumValueL N Ω (extendMultiContinuumByZeroL hD u) =
      extendMultiContinuumL2ByZeroL hD (multiContinuumValueL N D u) := by
  ext i : 1; simp [TauCeti.W1p0.value_extendByZeroL]

/-- Density of `multiContinuumValueL N D` in `MultiContinuumL2 N D`. -/
theorem denseRange_multiContinuumValueL (N : ℕ) (D : Opens (EuclideanSpace ℝ (Fin d))) :
    DenseRange (multiContinuumValueL N D) := by
  let e₁ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ RichardsSpace D)).symm
  let e₂ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D))).symm
  have hc := e₂.surjective.denseRange.comp (DenseRange.piMap fun _ : Fin N ↦
    TauCeti.W1p0.denseRange_valueL_two (Omega := D)) e₂.continuous
  rw [show (e₂ ∘ Pi.map fun _ : Fin N ↦ (TauCeti.W1p0.valueL : RichardsSpace D → _)) =
    multiContinuumValueL N D ∘ e₁ from funext fun w ↦ PiLp.ext fun i ↦ by simp [e₁, e₂]] at hc
  exact hc.mono (Set.range_comp_subset_range e₁ (multiContinuumValueL N D))

end L2ZeroExtension

/-! ### 2. Compatibility of Sample-Weighted Mass Forms with Zero-Extensions -/

section MassFormCompatibility

variable {d N B : ℕ} {a b : Fin d → ℝ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
variable (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)

/-- Right compatibility of `sampleGlobalMassForm` with cellwise $L^2$ zero-extension. -/
theorem sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right (j : G.CellIndex)
    (p : MultiContinuumL2 N (FiniteElement.openBox a b)) (v : MultiContinuumL2 N (G.cellBox j)) :
    sampleGlobalMassForm hκ G samples weights p (extendMultiContinuumL2ByZeroL
      (G.cellBox_le_openBox j) v) = sampleLocalMassForm hκ G j samples weights
      (restrictMultiContinuumL2L (G.cellBox_le_openBox j) p) v := by
  rw [sampleGlobalMassForm_eq_sum_local, Finset.sum_eq_single j (fun j' _ hj' ↦ by
      rw [restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_eq_zero_of_disjoint
        (G.cellBox_le_openBox j) (G.cellBox_le_openBox j') (G.pairwise_disjoint_cellBox hj'),
        map_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
    restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_self]

/-- Left compatibility of `sampleGlobalMassForm` with cellwise $L^2$ zero-extension. -/
theorem sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_left (j : G.CellIndex)
    (u : MultiContinuumL2 N (G.cellBox j)) (q : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    sampleGlobalMassForm hκ G samples weights (extendMultiContinuumL2ByZeroL
      (G.cellBox_le_openBox j) u) q = sampleLocalMassForm hκ G j samples weights u
      (restrictMultiContinuumL2L (G.cellBox_le_openBox j) q) := by
  rw [sampleGlobalMassForm_symm, sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right,
    sampleLocalMassForm_symm]

/-- Self-cell pairing of two cellwise $L^2$ zero-extensions under `sampleGlobalMassForm`. -/
theorem sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_self (j : G.CellIndex)
    (u v : MultiContinuumL2 N (G.cellBox j)) : sampleGlobalMassForm hκ G samples weights
      (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j) u) (extendMultiContinuumL2ByZeroL
        (G.cellBox_le_openBox j) v) = sampleLocalMassForm hκ G j samples weights u v := by
  rw [sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right,
    restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_self]

/-- Cross-cell orthogonality of cellwise $L^2$ zero-extensions under `sampleGlobalMassForm`. -/
theorem sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_eq_zero_of_ne {j j' : G.CellIndex}
    (hne : j ≠ j') (u : MultiContinuumL2 N (G.cellBox j))
    (v : MultiContinuumL2 N (G.cellBox j')) : sampleGlobalMassForm hκ G samples weights
      (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j) u) (extendMultiContinuumL2ByZeroL
        (G.cellBox_le_openBox j') v) = 0 := by
  rw [sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right,
    restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_eq_zero_of_disjoint
      (G.cellBox_le_openBox j) (G.cellBox_le_openBox j') (G.pairwise_disjoint_cellBox hne.symm),
    map_zero, zero_apply]

/-- Orthogonality of an oversampled $L^2$ zero-extension against cells outside
`oversampledIndices`. -/
theorem sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_oversampled_eq_zero_of_not_mem
    {j z : G.CellIndex} {m : ℕ} (hz : z ∉ G.oversampledIndices j m)
    (v : MultiContinuumL2 N (G.oversampledBox j m)) (w : MultiContinuumL2 N (G.cellBox z)) :
    sampleGlobalMassForm hκ G samples weights (extendMultiContinuumL2ByZeroL
      (G.oversampledBox_le_openBox j m) v) (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox z)
        w) = 0 := by
  rw [sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right,
    restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_eq_zero_of_disjoint
      (G.oversampledBox_le_openBox j m) (G.cellBox_le_openBox z)
      (G.disjoint_cellBox_oversampledBox_of_not_mem hz), map_zero, zero_apply]

end MassFormCompatibility

/-! ### 3. Auxiliary Subspaces, $\phi$-Orthogonality, Projections $\pi_j$ & $\pi$, and Lifting -/

variable {d N B : ℕ} {a b : Fin d → ℝ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

section SpectralBasis

variable (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
variable (G : CartesianBoxGrid d a b)
variable (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)

/-- Bundle stating that `φ` forms an $R^{(j)}$-orthonormal family of local generalized spectral
eigenfunctions in `S j` (`\eqref{eq:spectral_prob}`--`\eqref{normalize}`). -/
def IsOrthonormalLocalBasis (S : ∀ j : G.CellIndex, Submodule ℝ (LocalContinuumSpace N
    (G.cellBox j))) (L_aux : G.CellIndex → ℕ) (eigval : ∀ j : G.CellIndex, Fin (L_aux j) → ℝ)
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)) : Prop :=
  (∀ j k l, sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) =
      if k = l then 1 else 0) ∧
    ∀ j k, IsLocalSpectralEigenpair hκ hQ G j samples weights (S j) (eigval j k) (φ j k)

/-- Definitional characterization of `IsOrthonormalLocalBasis`. -/
@[simp, grind =]
theorem isOrthonormalLocalBasis_iff (S : ∀ j : G.CellIndex, Submodule ℝ (LocalContinuumSpace N
    (G.cellBox j))) (L_aux : G.CellIndex → ℕ) (eigval : ∀ j : G.CellIndex, Fin (L_aux j) → ℝ)
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)) :
    IsOrthonormalLocalBasis hκ hQ G samples weights S L_aux eigval φ ↔ (∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0) ∧
        ∀ j k, IsLocalSpectralEigenpair hκ hQ G j samples weights (S j) (eigval j k) (φ j k) :=
  Iff.rfl

/-- Existence of an $R^{(j)}$-orthonormal local generalized eigenbasis truncated to
`L_aux j ≤ dim(S j)` modes on each coarse block under `IsSymmetricExchange Q`. -/
theorem exists_orthonormalLocalBasis (hd : 0 < d) (hB : 0 < B) (hQ_symm : IsSymmetricExchange Q)
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) (S : ∀ j : G.CellIndex, Submodule ℝ
      (LocalContinuumSpace N (G.cellBox j))) [∀ j, FiniteDimensional ℝ (S j)]
    (L_aux : G.CellIndex → ℕ) (hL : ∀ j, L_aux j ≤ Module.finrank ℝ (S j)) :
    ∃ (eigval : ∀ j : G.CellIndex, Fin (L_aux j) → ℝ) (φ : ∀ j : G.CellIndex, Fin (L_aux j) →
      LocalContinuumSpace N (G.cellBox j)), (∀ j, Monotone (eigval j)) ∧ (∀ j k, 0 ≤ eigval j k) ∧
        IsOrthonormalLocalBasis hκ hQ G samples weights S L_aux eigval φ := by
  choose b eigval hmono hnn hortho heig using fun j : G.CellIndex ↦
    exists_localSpectralBasis hd hB hκ hQ hQ_symm G j samples hw (S j)
  refine ⟨fun j k ↦ eigval j (Fin.castLE (hL j) k), fun j k ↦ (b j (Fin.castLE (hL j) k)).1,
    fun j _ _ hk ↦ hmono j hk, fun j _ ↦ hnn j _, ?_⟩
  rw [isOrthonormalLocalBasis_iff]
  exact ⟨fun j k l ↦ by simp [hortho j _ _], fun j _ ↦ heig j _⟩

end SpectralBasis

section AuxSubmodules

variable (G : CartesianBoxGrid d a b) {L_aux : G.CellIndex → ℕ}
variable (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))

/-- Global $[L^2(\Omega)]^N$ zero-extension of the $k$-th local auxiliary mode on cell $j$. -/
def globalAuxBasisL2 (j : G.CellIndex) (k : Fin (L_aux j)) :
    MultiContinuumL2 N (FiniteElement.openBox a b) :=
  extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j) (localMultiContinuumValueL (φ j k))

/-- Definitional unfolding of `globalAuxBasisL2`. -/
theorem globalAuxBasisL2_def (j : G.CellIndex) (k : Fin (L_aux j)) : globalAuxBasisL2 G φ j k =
    extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j) (localMultiContinuumValueL (φ j k)) :=
  by rfl

/-- Local auxiliary space $\mathbf{V}_{\mathrm{aux}}^{(j)} \le [L^2(K_j)]^N$. -/
def cellAuxL2Submodule (j : G.CellIndex) : Submodule ℝ (MultiContinuumL2 N (G.cellBox j)) :=
  Submodule.span ℝ (Set.range fun k ↦ localMultiContinuumValueL (φ j k))

/-- Definitional unfolding of `cellAuxL2Submodule`. -/
theorem cellAuxL2Submodule_def (j : G.CellIndex) : cellAuxL2Submodule G φ j =
    Submodule.span ℝ (Set.range fun k ↦ localMultiContinuumValueL (φ j k)) := by rfl

/-- Global auxiliary space $\mathbf{V}_{\mathrm{aux}} \le [L^2(\Omega)]^N$. -/
def globalAuxSubmodule : Submodule ℝ (MultiContinuumL2 N (FiniteElement.openBox a b)) :=
  Submodule.span ℝ {v | ∃ j k, v = globalAuxBasisL2 G φ j k}

/-- Definitional unfolding of `globalAuxSubmodule`. -/
theorem globalAuxSubmodule_def : globalAuxSubmodule G φ =
    Submodule.span ℝ {v | ∃ j k, v = globalAuxBasisL2 G φ j k} := by rfl

/-- Oversampled auxiliary space $\mathbf{V}_{\mathrm{aux}}(K_{j,m}) \le [L^2(\Omega)]^N$. -/
def oversampledAuxSubmodule (m : ℕ) (j : G.CellIndex) :
    Submodule ℝ (MultiContinuumL2 N (FiniteElement.openBox a b)) :=
  Submodule.span ℝ {v | ∃ z ∈ G.oversampledIndices j m, ∃ k, v = globalAuxBasisL2 G φ z k}

/-- Definitional unfolding of `oversampledAuxSubmodule`. -/
theorem oversampledAuxSubmodule_def (m : ℕ) (j : G.CellIndex) : oversampledAuxSubmodule G φ m j =
    Submodule.span ℝ {v | ∃ z ∈ G.oversampledIndices j m, ∃ k, v = globalAuxBasisL2 G φ z k} :=
  by rfl

/-- Inclusion $\mathbf{V}_{\mathrm{aux}}(K_{j,m}) \le \mathbf{V}_{\mathrm{aux}}$. -/
theorem oversampledAuxSubmodule_le_globalAuxSubmodule (m : ℕ) (j : G.CellIndex) :
    oversampledAuxSubmodule G φ m j ≤ globalAuxSubmodule G φ := by
  rw [oversampledAuxSubmodule_def, globalAuxSubmodule_def]
  exact Submodule.span_mono fun _ ⟨z, _, k, h⟩ ↦ ⟨z, k, h⟩

private theorem globalAux_set_eq_range : {v | ∃ j k, v = globalAuxBasisL2 G φ j k} = Set.range
    (fun p : (Σ j : G.CellIndex, Fin (L_aux j)) ↦ globalAuxBasisL2 G φ p.1 p.2) := by
  ext v; simp [eq_comm]

/-- Finite-dimensionality of `cellAuxL2Submodule`. -/
instance instFiniteDimensionalCellAuxL2Submodule (j : G.CellIndex) :
    FiniteDimensional ℝ (cellAuxL2Submodule G φ j) := by
  rw [cellAuxL2Submodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Finite-dimensionality of `globalAuxSubmodule`. -/
instance instFiniteDimensionalGlobalAuxSubmodule : FiniteDimensional ℝ (globalAuxSubmodule G φ) :=
  by rw [globalAuxSubmodule_def, globalAux_set_eq_range]
     exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Finite-dimensionality of `oversampledAuxSubmodule`. -/
instance instFiniteDimensionalOversampledAuxSubmodule (m : ℕ) (j : G.CellIndex) :
    FiniteDimensional ℝ (oversampledAuxSubmodule G φ m j) :=
  Submodule.finiteDimensional_of_le (oversampledAuxSubmodule_le_globalAuxSubmodule G φ m j)

/-- Completeness of `globalAuxSubmodule`. -/
instance instCompleteSpaceGlobalAuxSubmodule : CompleteSpace (globalAuxSubmodule G φ) :=
  (Submodule.isClosed_of_finiteDimensional (globalAuxSubmodule G φ)).completeSpace_coe

/-- Completeness of `oversampledAuxSubmodule`. -/
instance instCompleteSpaceOversampledAuxSubmodule (m : ℕ) (j : G.CellIndex) :
    CompleteSpace (oversampledAuxSubmodule G φ m j) :=
  (Submodule.isClosed_of_finiteDimensional (oversampledAuxSubmodule G φ m j)).completeSpace_coe

private theorem sigma_mk_eq_iff {α : Type*} {n : α → ℕ} {j' j : α} {k' : Fin (n j')}
    {k : Fin (n j)} : (⟨j', k'⟩ : Σ z, Fin (n z)) = ⟨j, k⟩ ↔ j' = j ∧ (k' : ℕ) = (k : ℕ) :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩,
    fun ⟨hj, hk⟩ ↦ by subst hj; exact congrArg (Sigma.mk j') (Fin.ext hk)⟩

/-- Finite-sum characterization of membership in `cellAuxL2Submodule`. -/
theorem mem_cellAuxL2Submodule_iff (j : G.CellIndex) {ν : MultiContinuumL2 N (G.cellBox j)} :
    ν ∈ cellAuxL2Submodule G φ j ↔
      ∃ c : Fin (L_aux j) → ℝ, ν = ∑ k, c k • localMultiContinuumValueL (φ j k) := by
  rw [cellAuxL2Submodule_def, Submodule.mem_span_range_iff_exists_fun]; simp_rw [eq_comm]

/-- Finite-sum characterization of membership in `globalAuxSubmodule`. -/
theorem mem_globalAuxSubmodule_iff {ν : MultiContinuumL2 N (FiniteElement.openBox a b)} :
    ν ∈ globalAuxSubmodule G φ ↔ ∃ c : ∀ j : G.CellIndex, Fin (L_aux j) → ℝ,
      ν = ∑ j : G.CellIndex, ∑ k : Fin (L_aux j), c j k • globalAuxBasisL2 G φ j k := by
  rw [globalAuxSubmodule_def, globalAux_set_eq_range, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun j k ↦ c ⟨j, k⟩, hc.symm.trans (by rw [Fintype.sum_sigma])⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun p ↦ c p.1 p.2, by rw [Fintype.sum_sigma]; exact hc.symm⟩⟩

/-- Finite-sum characterization of membership in `oversampledAuxSubmodule`. -/
theorem mem_oversampledAuxSubmodule_iff (m : ℕ) (j : G.CellIndex)
    {ν : MultiContinuumL2 N (FiniteElement.openBox a b)} : ν ∈ oversampledAuxSubmodule G φ m j ↔
      ∃ c : ∀ z : G.CellIndex, Fin (L_aux z) → ℝ, ν = ∑ z ∈ G.oversampledIndices j m,
        ∑ k : Fin (L_aux z), c z k • globalAuxBasisL2 G φ z k := by
  classical
  rw [oversampledAuxSubmodule_def, show {v | ∃ z ∈ G.oversampledIndices j m, ∃ k,
    v = globalAuxBasisL2 G φ z k} = Set.range (fun p : (Σ z : G.oversampledIndices j m,
      Fin (L_aux z.1)) ↦ globalAuxBasisL2 G φ p.1.1 p.2) from by ext v; simp [eq_comm],
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun z k ↦ if hz : z ∈ G.oversampledIndices j m then c ⟨⟨z, hz⟩, k⟩
    else 0, hc.symm.trans (by
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (G.oversampledIndices j m)]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        dsimp only; split_ifs <;> [rfl; exact absurd z.2 ‹_›])⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun p ↦ c p.1.1 p.2, by rw [hc, Fintype.sum_sigma, Finset.sum_coe_sort
      (G.oversampledIndices j m) (fun z ↦ ∑ k, c z k • globalAuxBasisL2 G φ z k)]⟩⟩

end AuxSubmodules

section ProjDefs

variable (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
variable (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
variable (L_aux : G.CellIndex → ℕ)
variable (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))

/-- Predicate stating that `ψ ∈ V` is $\phi_k^{(j)}$-orthogonal. -/
def IsPhiOrthogonal (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) : Prop :=
  ∀ (j' : G.CellIndex) (k' : Fin (L_aux j')), sampleGlobalMassForm hκ G samples weights
    (multiContinuumValueL N (FiniteElement.openBox a b) ψ) (globalAuxBasisL2 G φ j' k') =
      if (⟨j', k'⟩ : Σ z : G.CellIndex, Fin (L_aux z)) = ⟨j, k⟩ then 1 else 0

/-- Definitional characterization of `IsPhiOrthogonal`. -/
@[simp, grind =]
theorem isPhiOrthogonal_iff (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    IsPhiOrthogonal hκ G samples weights L_aux φ j k ψ ↔
      ∀ (j' : G.CellIndex) (k' : Fin (L_aux j')), sampleGlobalMassForm hκ G samples weights
        (multiContinuumValueL N (FiniteElement.openBox a b) ψ) (globalAuxBasisL2 G φ j' k') =
          if (⟨j', k'⟩ : Σ z : G.CellIndex, Fin (L_aux z)) = ⟨j, k⟩ then 1 else 0 := Iff.rfl

/-- Equivalent Kronecker-delta formulation of `IsPhiOrthogonal`. -/
theorem isPhiOrthogonal_iff_eq_one_and_zero (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    IsPhiOrthogonal hκ G samples weights L_aux φ j k ψ ↔
      sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N
        (FiniteElement.openBox a b) ψ) (globalAuxBasisL2 G φ j k) = 1 ∧
      ∀ (j' : G.CellIndex) (k' : Fin (L_aux j')), j' ≠ j ∨ (k' : ℕ) ≠ (k : ℕ) →
        sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N
          (FiniteElement.openBox a b) ψ) (globalAuxBasisL2 G φ j' k') = 0 := by
  rw [isPhiOrthogonal_iff]
  refine ⟨fun h ↦ ⟨by simpa using h j k, fun j' k' hne ↦ by
    simpa [show (⟨j', k'⟩ : Σ z, Fin (L_aux z)) ≠ ⟨j, k⟩ from fun heq ↦
      hne.elim (· (sigma_mk_eq_iff.mp heq).1) (· (sigma_mk_eq_iff.mp heq).2)] using h j' k'⟩,
    fun ⟨h1, h0⟩ j' k' ↦ ?_⟩
  by_cases heq : (⟨j', k'⟩ : Σ z, Fin (L_aux z)) = ⟨j, k⟩
  · cases heq; simpa using h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    exact h0 j' k' (by by_contra hn; push Not at hn; exact heq (sigma_mk_eq_iff.mpr hn))

/-- Local $R^{(j)}$-orthogonal projection $\pi_j$ on $[L^2(K_j)]^N$. -/
def localAuxProj (j : G.CellIndex) :
    MultiContinuumL2 N (G.cellBox j) →L[ℝ] MultiContinuumL2 N (G.cellBox j) :=
  ∑ k : Fin (L_aux j), (1 / sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j k)) •
    ((sampleLocalMassForm hκ G j samples weights).flip
      (localMultiContinuumValueL (φ j k))).smulRight (localMultiContinuumValueL (φ j k))

/-- Definitional unfolding of `localAuxProj`. -/
theorem localAuxProj_def (j : G.CellIndex) : localAuxProj hκ G samples weights L_aux φ j =
    ∑ k : Fin (L_aux j), (1 / sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j k)) •
      ((sampleLocalMassForm hκ G j samples weights).flip (localMultiContinuumValueL
        (φ j k))).smulRight (localMultiContinuumValueL (φ j k)) := by rfl

/-- Evaluation of `localAuxProj`. -/
@[simp, grind =]
theorem localAuxProj_apply (j : G.CellIndex) (v : MultiContinuumL2 N (G.cellBox j)) :
    localAuxProj hκ G samples weights L_aux φ j v = ∑ k : Fin (L_aux j),
      (sampleLocalMassForm hκ G j samples weights v (localMultiContinuumValueL (φ j k)) /
        sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j k)) •
          localMultiContinuumValueL (φ j k) := by
  rw [localAuxProj_def]; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, smul_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_div, mul_comm, ← div_eq_mul_inv]

/-- Global $R$-orthogonal projection $\pi = \sum_{j=1}^{N_c} \pi_j$ on $[L^2(\Omega)]^N$. -/
def globalAuxProj : MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ]
    MultiContinuumL2 N (FiniteElement.openBox a b) := ∑ j : G.CellIndex,
  (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j)).comp ((localAuxProj hκ G samples weights
    L_aux φ j).comp (restrictMultiContinuumL2L (G.cellBox_le_openBox j)))

/-- Definitional unfolding of `globalAuxProj`. -/
theorem globalAuxProj_def : globalAuxProj hκ G samples weights L_aux φ = ∑ j : G.CellIndex,
    (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j)).comp ((localAuxProj hκ G samples
      weights L_aux φ j).comp (restrictMultiContinuumL2L (G.cellBox_le_openBox j))) := by rfl

/-- Evaluation of `globalAuxProj`. -/
@[simp, grind =]
theorem globalAuxProj_apply (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    globalAuxProj hκ G samples weights L_aux φ v = ∑ j : G.CellIndex,
      extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox j) (localAuxProj hκ G samples weights
        L_aux φ j (restrictMultiContinuumL2L (G.cellBox_le_openBox j) v)) := by
  rw [globalAuxProj_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]

/-- Oversampled $R$-orthogonal projection $\pi_{j,m} = \sum_{z \in Z_j} \pi_z$. -/
def oversampledAuxProj (m : ℕ) (j : G.CellIndex) : MultiContinuumL2 N (FiniteElement.openBox a b)
    →L[ℝ] MultiContinuumL2 N (FiniteElement.openBox a b) := ∑ z ∈ G.oversampledIndices j m,
  (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox z)).comp ((localAuxProj hκ G samples weights
    L_aux φ z).comp (restrictMultiContinuumL2L (G.cellBox_le_openBox z)))

/-- Definitional unfolding of `oversampledAuxProj`. -/
theorem oversampledAuxProj_def (m : ℕ) (j : G.CellIndex) : oversampledAuxProj hκ G samples weights
    L_aux φ m j = ∑ z ∈ G.oversampledIndices j m, (extendMultiContinuumL2ByZeroL
      (G.cellBox_le_openBox z)).comp ((localAuxProj hκ G samples weights L_aux φ z).comp
        (restrictMultiContinuumL2L (G.cellBox_le_openBox z))) := by rfl

/-- Evaluation of `oversampledAuxProj`. -/
@[simp, grind =]
theorem oversampledAuxProj_apply (m : ℕ) (j : G.CellIndex)
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    oversampledAuxProj hκ G samples weights L_aux φ m j v = ∑ z ∈ G.oversampledIndices j m,
      extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox z) (localAuxProj hκ G samples weights
        L_aux φ z (restrictMultiContinuumL2L (G.cellBox_le_openBox z) v)) := by
  rw [oversampledAuxProj_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]

end ProjDefs

section ProjProps

variable (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
variable (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
variable {L_aux : G.CellIndex → ℕ}
variable {φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)}

private theorem sampleLocalMassForm_localMultiContinuumValueL (j : G.CellIndex)
    (u v : LocalContinuumSpace N (G.cellBox j)) :
    sampleLocalMassForm hκ G j samples weights (localMultiContinuumValueL u)
      (localMultiContinuumValueL v) = sampleLocalMassH1Form hκ G j samples weights u v := by
  simp only [sampleLocalMassH1Form_apply, sampleLocalMassForm_apply, localCoupledWeightForm_apply,
    localCoupledWeightL2Form_apply, localSpectralWeightForm_apply, localMultiContinuumValueL_apply]

private theorem sum_cell_localAuxProj_extend_cellBox (S : Finset G.CellIndex) {z : G.CellIndex}
    (hz : z ∈ S) (v : MultiContinuumL2 N (G.cellBox z)) :
    ∑ w ∈ S, extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox w) (localAuxProj hκ G samples
      weights L_aux φ w (restrictMultiContinuumL2L (G.cellBox_le_openBox w)
        (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox z) v))) = extendMultiContinuumL2ByZeroL
      (G.cellBox_le_openBox z) (localAuxProj hκ G samples weights L_aux φ z v) := by
  rw [Finset.sum_eq_single z (fun w _ hw ↦ by
    rw [restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_eq_zero_of_disjoint
      (G.cellBox_le_openBox z) (G.cellBox_le_openBox w) (G.pairwise_disjoint_cellBox hw),
      map_zero, map_zero]) (fun hnz ↦ absurd hz hnz),
    restrictMultiContinuumL2L_extendMultiContinuumL2ByZeroL_self]

variable (hortho : ∀ j k l,
  sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
include hortho

/-- Global $R$-orthonormality of `globalAuxBasisL2` under local $R^{(j)}$-orthonormality of `φ`. -/
theorem sampleGlobalMassForm_globalAuxBasisL2 (j₁ : G.CellIndex) (k₁ : Fin (L_aux j₁))
    (j₂ : G.CellIndex) (k₂ : Fin (L_aux j₂)) :
    sampleGlobalMassForm hκ G samples weights (globalAuxBasisL2 G φ j₁ k₁)
      (globalAuxBasisL2 G φ j₂ k₂) =
      if (⟨j₁, k₁⟩ : Σ z : G.CellIndex, Fin (L_aux z)) = ⟨j₂, k₂⟩ then 1 else 0 := by
  by_cases hj : j₁ = j₂
  · subst hj; rw [globalAuxBasisL2_def, globalAuxBasisL2_def,
      sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_self,
      sampleLocalMassForm_localMultiContinuumValueL, hortho j₁ k₁ k₂]
    by_cases hk : k₁ = k₂ <;> simp [hk, show ∀ hk' : k₁ ≠ k₂, (⟨j₁, k₁⟩ : Σ z, Fin (L_aux z)) ≠
      ⟨j₁, k₂⟩ from fun hk' h ↦ hk' (Fin.ext (sigma_mk_eq_iff.mp h).2)]
  · rw [globalAuxBasisL2_def, globalAuxBasisL2_def,
      sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_eq_zero_of_ne hκ G samples weights hj]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) hj).symm

private theorem localAuxProj_apply_of_ortho (j : G.CellIndex)
    (v : MultiContinuumL2 N (G.cellBox j)) : localAuxProj hκ G samples weights L_aux φ j v =
      ∑ k : Fin (L_aux j), sampleLocalMassForm hκ G j samples weights v
        (localMultiContinuumValueL (φ j k)) • localMultiContinuumValueL (φ j k) := by
  rw [localAuxProj_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j k) = 1 from by
      simpa using hortho j k k, div_one]

/-- Range membership of `localAuxProj` in `cellAuxL2Submodule`. -/
theorem localAuxProj_mem (j : G.CellIndex) (v : MultiContinuumL2 N (G.cellBox j)) :
    localAuxProj hκ G samples weights L_aux φ j v ∈ cellAuxL2Submodule G φ j :=
  (mem_cellAuxL2Submodule_iff G φ j).mpr ⟨_, localAuxProj_apply_of_ortho hκ G samples weights
    hortho j v⟩

/-- Reproduction of basis modes under `localAuxProj`. -/
theorem localAuxProj_basis (j : G.CellIndex) (l : Fin (L_aux j)) :
    localAuxProj hκ G samples weights L_aux φ j (localMultiContinuumValueL (φ j l)) =
      localMultiContinuumValueL (φ j l) := by
  rw [localAuxProj_apply_of_ortho hκ G samples weights hortho, Finset.sum_eq_single l
    (fun k _ hkl ↦ by rw [sampleLocalMassForm_localMultiContinuumValueL, hortho j l k,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkl, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ l) h), sampleLocalMassForm_localMultiContinuumValueL,
    hortho j l l, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]

/-- Reproduction of `cellAuxL2Submodule` elements under `localAuxProj`. -/
theorem localAuxProj_eq_self_of_mem (j : G.CellIndex) {ν : MultiContinuumL2 N (G.cellBox j)}
    (hν : ν ∈ cellAuxL2Submodule G φ j) : localAuxProj hκ G samples weights L_aux φ j ν = ν := by
  obtain ⟨c, rfl⟩ := (mem_cellAuxL2Submodule_iff G φ j).mp hν
  simp only [map_sum, map_smul, localAuxProj_basis hκ G samples weights hortho]

private theorem sum_localAuxProj_eq_double_sum (S : Finset G.CellIndex)
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    ∑ z ∈ S, extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox z) (localAuxProj hκ G samples
      weights L_aux φ z (restrictMultiContinuumL2L (G.cellBox_le_openBox z) v)) = ∑ z ∈ S,
      ∑ k : Fin (L_aux z), sampleLocalMassForm hκ G z samples weights (restrictMultiContinuumL2L
          (G.cellBox_le_openBox z) v) (localMultiContinuumValueL (φ z k)) •
        globalAuxBasisL2 G φ z k :=
  Finset.sum_congr rfl fun z _ ↦ by
    rw [localAuxProj_apply_of_ortho hκ G samples weights hortho, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, globalAuxBasisL2_def]

/-- Range membership of `globalAuxProj` in `globalAuxSubmodule`. -/
theorem globalAuxProj_mem (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    globalAuxProj hκ G samples weights L_aux φ v ∈ globalAuxSubmodule G φ :=
  (mem_globalAuxSubmodule_iff G φ).mpr ⟨_, by
    rw [globalAuxProj_apply, sum_localAuxProj_eq_double_sum hκ G samples weights hortho]⟩

/-- Range membership of `oversampledAuxProj` in `oversampledAuxSubmodule`. -/
theorem oversampledAuxProj_mem (m : ℕ) (j : G.CellIndex)
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    oversampledAuxProj hκ G samples weights L_aux φ m j v ∈ oversampledAuxSubmodule G φ m j :=
  (mem_oversampledAuxSubmodule_iff G φ m j).mpr ⟨_, by
    rw [oversampledAuxProj_apply, sum_localAuxProj_eq_double_sum hκ G samples weights hortho]⟩

private theorem sum_cell_localAuxProj_basis_comb (S : Finset G.CellIndex)
    (c : ∀ z : G.CellIndex, Fin (L_aux z) → ℝ) :
    ∑ w ∈ S, extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox w) (localAuxProj hκ G samples
      weights L_aux φ w (restrictMultiContinuumL2L (G.cellBox_le_openBox w)
        (∑ z ∈ S, ∑ k : Fin (L_aux z), c z k • globalAuxBasisL2 G φ z k))) =
      ∑ z ∈ S, ∑ k : Fin (L_aux z), c z k • globalAuxBasisL2 G φ z k := by
  simp only [map_sum, map_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.smul_sum, globalAuxBasisL2_def,
    sum_cell_localAuxProj_extend_cellBox hκ G samples weights S hz,
    localAuxProj_basis hκ G samples weights hortho]

/-- Reproduction of `globalAuxSubmodule` elements under `globalAuxProj`. -/
theorem globalAuxProj_eq_self_of_mem {ν : MultiContinuumL2 N (FiniteElement.openBox a b)}
    (hν : ν ∈ globalAuxSubmodule G φ) : globalAuxProj hκ G samples weights L_aux φ ν = ν := by
  obtain ⟨c, rfl⟩ := (mem_globalAuxSubmodule_iff G φ).mp hν
  rw [globalAuxProj_apply, sum_cell_localAuxProj_basis_comb hκ G samples weights hortho]

/-- Reproduction of `oversampledAuxSubmodule` elements under `oversampledAuxProj`. -/
theorem oversampledAuxProj_eq_self_of_mem (m : ℕ) (j : G.CellIndex)
    {ν : MultiContinuumL2 N (FiniteElement.openBox a b)}
    (hν : ν ∈ oversampledAuxSubmodule G φ m j) :
    oversampledAuxProj hκ G samples weights L_aux φ m j ν = ν := by
  obtain ⟨c, rfl⟩ := (mem_oversampledAuxSubmodule_iff G φ m j).mp hν
  rw [oversampledAuxProj_apply, sum_cell_localAuxProj_basis_comb hκ G samples weights hortho]

/-- Idempotency of `globalAuxProj`. -/
theorem globalAuxProj_idem (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    globalAuxProj hκ G samples weights L_aux φ (globalAuxProj hκ G samples weights L_aux φ v) =
      globalAuxProj hκ G samples weights L_aux φ v :=
  globalAuxProj_eq_self_of_mem hκ G samples weights hortho (globalAuxProj_mem hκ G samples weights
    hortho v)

private theorem sampleGlobalMassForm_sub_sum_localAuxProj_eq_zero (S : Finset G.CellIndex)
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) (c : ∀ z, Fin (L_aux z) → ℝ) :
    sampleGlobalMassForm hκ G samples weights (v - ∑ w ∈ S, extendMultiContinuumL2ByZeroL
      (G.cellBox_le_openBox w) (localAuxProj hκ G samples weights L_aux φ w
        (restrictMultiContinuumL2L (G.cellBox_le_openBox w) v)))
      (∑ z ∈ S, ∑ k : Fin (L_aux z), c z k • globalAuxBasisL2 G φ z k) = 0 := by
  rw [map_sub, sub_apply, sub_eq_zero]; simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun k _ ↦ congrArg (c z k * ·) ?_
  symm; simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single z (fun w _ hw ↦ by rw [globalAuxBasisL2_def]; exact
      sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_eq_zero_of_ne hκ G samples weights hw _ _)
    (fun h ↦ absurd hz h), globalAuxBasisL2_def,
    sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_self,
    localAuxProj_apply_of_ortho hκ G samples weights hortho]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by rw [sampleLocalMassForm_localMultiContinuumValueL,
      hortho z k' k, ite_eq_right_iff.mpr fun h ↦ absurd h hk', mul_zero]) (fun h ↦ absurd
      (Finset.mem_univ k) h), sampleLocalMassForm_localMultiContinuumValueL, hortho z k k,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
    sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right]

/-- $R$-orthogonality $R(v - \pi v, \nu) = 0$ for all $\nu \in \mathbf{V}_{\mathrm{aux}}$. -/
theorem sampleGlobalMassForm_sub_globalAuxProj_eq_zero
    (v : MultiContinuumL2 N (FiniteElement.openBox a b))
    {ν : MultiContinuumL2 N (FiniteElement.openBox a b)} (hν : ν ∈ globalAuxSubmodule G φ) :
    sampleGlobalMassForm hκ G samples weights (v - globalAuxProj hκ G samples weights L_aux φ v) ν
      = 0 := by
  obtain ⟨c, rfl⟩ := (mem_globalAuxSubmodule_iff G φ).mp hν; rw [globalAuxProj_apply]
  exact sampleGlobalMassForm_sub_sum_localAuxProj_eq_zero hκ G samples weights hortho _ v c

/-- $R$-orthogonality $R(v - \pi_{j,m} v, \nu) = 0$ for all
$\nu \in \mathbf{V}_{\mathrm{aux}}(K_{j,m})$. -/
theorem sampleGlobalMassForm_sub_oversampledAuxProj_eq_zero (m : ℕ) (j : G.CellIndex)
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) {ν : MultiContinuumL2 N
      (FiniteElement.openBox a b)} (hν : ν ∈ oversampledAuxSubmodule G φ m j) :
    sampleGlobalMassForm hκ G samples weights
      (v - oversampledAuxProj hκ G samples weights L_aux φ m j v) ν = 0 := by
  obtain ⟨c, rfl⟩ := (mem_oversampledAuxSubmodule_iff G φ m j).mp hν; rw [oversampledAuxProj_apply]
  exact sampleGlobalMassForm_sub_sum_localAuxProj_eq_zero hκ G samples weights hortho _ v c

private theorem isPhi_of_sub_basis_eq_zero (j : G.CellIndex) (k : Fin (L_aux j))
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) (j' : G.CellIndex) (k' : Fin (L_aux j'))
    (h0 : sampleGlobalMassForm hκ G samples weights (v - globalAuxBasisL2 G φ j k)
      (globalAuxBasisL2 G φ j' k') = 0) : sampleGlobalMassForm hκ G samples weights v
      (globalAuxBasisL2 G φ j' k') = if (⟨j', k'⟩ : Σ z, Fin (L_aux z)) = ⟨j, k⟩ then 1 else 0 :=
  by rw [map_sub, sub_apply, sub_eq_zero] at h0; rw [h0]
     exact (sampleGlobalMassForm_globalAuxBasisL2 hκ G samples weights hortho j k j' k').trans
       (by by_cases h : (⟨j, k⟩ : Σ z, Fin (L_aux z)) = ⟨j', k'⟩ <;> simp [h, eq_comm])

/-- Projection characterization of `IsPhiOrthogonal`: `ψ` is $\phi_k^{(j)}$-orthogonal iff
$\pi(\psi) = \phi_k^{(j)}$. -/
theorem isPhiOrthogonal_iff_globalAuxProj_eq (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    IsPhiOrthogonal hκ G samples weights L_aux φ j k ψ ↔ globalAuxProj hκ G samples weights L_aux
      φ (multiContinuumValueL N (FiniteElement.openBox a b) ψ) = globalAuxBasisL2 G φ j k := by
  refine ⟨fun h ↦ ?_, fun heq j' k' ↦ isPhi_of_sub_basis_eq_zero hκ G samples weights hortho j k _
    j' k' ?_⟩
  · have hR (z : G.CellIndex) (k' : Fin (L_aux z)) : sampleLocalMassForm hκ G z samples weights
        (restrictMultiContinuumL2L (G.cellBox_le_openBox z) (multiContinuumValueL N _ ψ))
        (localMultiContinuumValueL (φ z k')) = if (⟨z, k'⟩ : Σ w, Fin (L_aux w)) = ⟨j, k⟩ then 1
        else 0 := (sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right
          hκ G samples weights z _ _).symm.trans (by rw [← globalAuxBasisL2_def]; exact h z k')
    rw [globalAuxProj_apply, sum_localAuxProj_eq_double_sum hκ G samples weights hortho,
      Finset.sum_eq_single j (fun z _ hz ↦ Finset.sum_eq_zero fun k' _ ↦ by rw [hR z k',
        ite_eq_right_iff.mpr fun h' ↦ absurd (congrArg Sigma.fst h') hz, zero_smul])
        (fun h' ↦ absurd (Finset.mem_univ j) h'), Finset.sum_eq_single k (fun k' _ hk' ↦ by
        rw [hR j k', ite_eq_right_iff.mpr fun h' ↦ absurd (Fin.ext (sigma_mk_eq_iff.mp h').2) hk',
          zero_smul]) (fun h' ↦ absurd (Finset.mem_univ k) h'), hR j k,
      ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', one_smul]
  · have hs := sampleGlobalMassForm_sub_globalAuxProj_eq_zero hκ G samples weights hortho
      (multiContinuumValueL N _ ψ) (Submodule.subset_span ⟨j', k', rfl⟩)
    rwa [heq] at hs

/-- Orthogonality against `globalAuxSubmodule` equivalence for `IsPhiOrthogonal`. -/
theorem isPhiOrthogonal_iff_forall_aux (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    IsPhiOrthogonal hκ G samples weights L_aux φ j k ψ ↔ ∀ ν ∈ globalAuxSubmodule G φ,
      sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N (FiniteElement.openBox a b)
        ψ - globalAuxBasisL2 G φ j k) ν = 0 :=
  ⟨fun h _ hν ↦ (isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k ψ).mp h ▸
      sampleGlobalMassForm_sub_globalAuxProj_eq_zero hκ G samples weights hortho _ hν,
    fun h j' k' ↦ isPhi_of_sub_basis_eq_zero hκ G samples weights hortho j k _ j' k'
      (h (globalAuxBasisL2 G φ j' k') (Submodule.subset_span ⟨j', k', rfl⟩))⟩

/-- Equivalence between `oversampledAuxSubmodule`-orthogonality and global `IsPhiOrthogonal` for
functions supported in `G.oversampledBox j m`. -/
theorem oversampled_aux_ortho_iff_isPhiOrthogonal (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) : (∀ ν ∈ oversampledAuxSubmodule G φ m j,
      sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N (FiniteElement.openBox a b)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) -
          globalAuxBasisL2 G φ j k) ν = 0) ↔ IsPhiOrthogonal hκ G samples weights L_aux φ j k
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) := by
  refine ⟨fun h j' k' ↦ ?_, fun h ν hν ↦ (isPhiOrthogonal_iff_forall_aux hκ G samples weights
    hortho j k _).mp h ν (oversampledAuxSubmodule_le_globalAuxSubmodule G φ m j hν)⟩
  by_cases hz : j' ∈ G.oversampledIndices j m
  · exact isPhi_of_sub_basis_eq_zero hκ G samples weights hortho j k _ j' k'
      (h (globalAuxBasisL2 G φ j' k') (Submodule.subset_span ⟨j', hz, k', rfl⟩))
  · rw [ite_eq_right_iff.mpr fun h' ↦ by
        cases h'; exact absurd (G.mem_oversampledIndices_self j m) hz,
      multiContinuumValueL_extendMultiContinuumByZeroL, globalAuxBasisL2_def]
    exact sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_oversampled_eq_zero_of_not_mem
      hκ G samples weights hz _ _

/-- Surjectivity of $\pi_j \circ \mathrm{val}_j : \mathbf{V}_0(K_j) \to
\mathbf{V}_{\mathrm{aux}}^{(j)}$. -/
theorem localAuxProj_comp_valueL_surjective (j : G.CellIndex) :
    Function.Surjective fun u : MultiContinuumSpace N (G.cellBox j) ↦
      (⟨localAuxProj hκ G samples weights L_aux φ j (multiContinuumValueL N (G.cellBox j) u),
        localAuxProj_mem hκ G samples weights hortho j _⟩ : cellAuxL2Submodule G φ j) := by
  let projSub := (localAuxProj hκ G samples weights L_aux φ j).codRestrict
    (cellAuxL2Submodule G φ j) (fun v ↦ localAuxProj_mem hκ G samples weights hortho j v)
  let T := projSub.comp (multiContinuumValueL N (G.cellBox j))
  have hps : Function.Surjective projSub :=
    fun y ↦ ⟨y.1, Subtype.ext (localAuxProj_eq_self_of_mem hκ G samples weights hortho j y.2)⟩
  have _ : FiniteDimensional ℝ (LinearMap.range T.toLinearMap) :=
    FiniteDimensional.of_injective (LinearMap.range T.toLinearMap).subtype Subtype.val_injective
  exact Set.range_eq_univ.mp ((Submodule.isClosed_of_finiteDimensional
    (LinearMap.range T.toLinearMap)).closure_eq.symm.trans (hps.denseRange.comp
      (denseRange_multiContinuumValueL N (G.cellBox j)) projSub.continuous).closure_eq)

/-- Existence of a $\phi_k^{(j)}$-orthogonal function supported in the single coarse cell $K_j$. -/
theorem exists_phiOrthogonal_supported_in_cellBox (j : G.CellIndex) (k : Fin (L_aux j)) :
    ∃ u : MultiContinuumSpace N (G.cellBox j), IsPhiOrthogonal hκ G samples weights L_aux φ j k
      (extendMultiContinuumByZeroL (G.cellBox_le_openBox j) u) := by
  obtain ⟨u, hu⟩ := localAuxProj_comp_valueL_surjective hκ G samples weights hortho j
    ⟨localMultiContinuumValueL (φ j k), Submodule.subset_span ⟨k, rfl⟩⟩
  have hu' : localAuxProj hκ G samples weights L_aux φ j (multiContinuumValueL N (G.cellBox j) u) =
      localMultiContinuumValueL (φ j k) := congrArg Subtype.val hu
  refine ⟨u, (isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k _).mpr ?_⟩
  rw [multiContinuumValueL_extendMultiContinuumByZeroL, globalAuxProj_apply,
    sum_cell_localAuxProj_extend_cellBox hκ G samples weights Finset.univ (Finset.mem_univ j),
    hu', globalAuxBasisL2_def]

/-- Existence of a $\phi_k^{(j)}$-orthogonal function supported in $K_{j,m}$. -/
theorem exists_phiOrthogonal_supported_in_oversampledBox (m : ℕ) (j : G.CellIndex)
    (k : Fin (L_aux j)) : ∃ ψ : MultiContinuumSpace N (G.oversampledBox j m),
      IsPhiOrthogonal hκ G samples weights L_aux φ j k (extendMultiContinuumByZeroL
        (G.oversampledBox_le_openBox j m) ψ) := by
  obtain ⟨u, hu⟩ := exists_phiOrthogonal_supported_in_cellBox hκ G samples weights hortho j k
  exact ⟨extendMultiContinuumByZeroL ((G.cellBox_le_oversampledBox_iff j j m).mpr
    (G.mem_oversampledIndices_self j m)) u,
    by rwa [extendMultiContinuumByZeroL_extendMultiContinuumByZeroL]⟩

/-- Surjectivity of $\pi \circ \mathrm{val} : \mathbf{V} \to \mathbf{V}_{\mathrm{aux}}$. -/
theorem globalAuxProj_comp_valueL_surjective :
    Function.Surjective fun ψ : MultiContinuumSpace N (FiniteElement.openBox a b) ↦
      (⟨globalAuxProj hκ G samples weights L_aux φ (multiContinuumValueL N
        (FiniteElement.openBox a b) ψ), globalAuxProj_mem hκ G samples weights hortho _⟩ :
          globalAuxSubmodule G φ) := by
  intro ⟨ν, hν⟩; obtain ⟨c, rfl⟩ := (mem_globalAuxSubmodule_iff G φ).mp hν
  choose u hu using fun (j : G.CellIndex) (k : Fin (L_aux j)) ↦
    exists_phiOrthogonal_supported_in_cellBox hκ G samples weights hortho j k
  refine ⟨∑ j : G.CellIndex, ∑ k : Fin (L_aux j), c j k • extendMultiContinuumByZeroL
    (G.cellBox_le_openBox j) (u j k), Subtype.ext ?_⟩
  simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _
    ↦ congrArg (c j k • ·) ((isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k
      _).mp (hu j k))

/-- Surjectivity of $\pi_{j,m} \circ \mathrm{val} \circ E_{j,m} : \mathbf{V}_0(K_{j,m}) \to
\mathbf{V}_{\mathrm{aux}}(K_{j,m})$. -/
theorem oversampledAuxProj_comp_extend_valueL_surjective (m : ℕ) (j : G.CellIndex) :
    Function.Surjective fun ψ : MultiContinuumSpace N (G.oversampledBox j m) ↦
      (⟨oversampledAuxProj hκ G samples weights L_aux φ m j (multiContinuumValueL N
        (FiniteElement.openBox a b) (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m)
          ψ)), oversampledAuxProj_mem hκ G samples weights hortho m j _⟩ :
        oversampledAuxSubmodule G φ m j) := by
  intro ⟨ν, hν⟩; obtain ⟨c, rfl⟩ := (mem_oversampledAuxSubmodule_iff G φ m j).mp hν
  choose u hu using fun (z : G.CellIndex) (k : Fin (L_aux z)) ↦
    exists_phiOrthogonal_supported_in_cellBox hκ G samples weights hortho z k
  refine ⟨∑ z ∈ G.oversampledIndices j m, ∑ k : Fin (L_aux z), if hz : z ∈ G.oversampledIndices
    j m then c z k • extendMultiContinuumByZeroL ((G.cellBox_le_oversampledBox_iff j z m).mpr hz)
      (u z k) else 0, Subtype.ext ?_⟩
  simp only [map_sum]; refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs; rw [map_smul, map_smul, map_smul,
    extendMultiContinuumByZeroL_extendMultiContinuumByZeroL,
    multiContinuumValueL_extendMultiContinuumByZeroL, oversampledAuxProj_apply,
    sum_cell_localAuxProj_extend_cellBox hκ G samples weights _ hz]
  have hglob := (isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho z k _).mp (hu z k)
  rw [multiContinuumValueL_extendMultiContinuumByZeroL, globalAuxProj_apply,
    sum_cell_localAuxProj_extend_cellBox hκ G samples weights Finset.univ
      (Finset.mem_univ z)] at hglob
  exact congrArg (c z k • ·) hglob

end ProjProps

end Papers.arxiv_2205_11294
