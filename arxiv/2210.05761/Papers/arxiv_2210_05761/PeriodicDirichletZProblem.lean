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

public import Papers.arxiv_2210_05761.PeriodicConductivity

/-!
# Periodic Dirichlet Z-Problem, Hodge Decomposition, and Effective-Operator Compression

Formalization of the periodic Dirichlet Hodge decomposition
$\mathcal{F}_\#(E, \mathbb{K}) = \mathcal{U}_\# \oplus^\perp \mathcal{E}_\# \oplus^\perp
\mathcal{J}_\#$, the periodic Dirichlet `Z`-problem, and the compression relation
$\sigma_* = \Gamma_0 \sigma_{*_\#} \Gamma_0|_{\mathcal{U}}$ in Section VI.D of Beard, Stefan,
Viator Jr., and Welters (2023), *Effective operators and their variational principles for discrete
electrical network problems* (`arXiv:2210.05761`), under standard Lean axioms.

## Main declarations

* `latUPound`, `latEPound`, `latJPound`: periodic Dirichlet Hodge subspaces
  $\mathcal{U}_\# = \{Du \in \mathcal{F}_\#(E, \mathbb{K}) : D^\bullet D u = 0\}$,
  $\mathcal{E}_\# = \{Du : u \in \mathcal{F}_\#(\mathbb{Z}^d, \mathbb{K})\}$, and
  $\mathcal{J}_\# = (\mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K}))^\perp$.
* `latEPound_eq_latE`, `latUPound_eq_latU_sup_inf`, `latJPound_eq_latJ_inf_orthogonal`,
  `latUPound_sup_latEPound`, `latUPound_sup_latJPound`,
  `isOrthogonalTriple_perDir`, `perDir_hodge_decomposition`: full periodic Dirichlet Hodge
  decomposition theorem.
* `IsPerDirZSolution`, `IsPerDirEffectiveOp`, `perDirEffectiveOp`, `latUInclusion`,
  `perEdgeAvgToUFromPound`, `adjoint_latUInclusion`, `latticeEffectiveOp_eq_compression`,
  `coe_latticeEffectiveOp_eq_perEdgeAvg_perDirEffectiveOp`: periodic Dirichlet `Z`-problem and
  compression theorem $\sigma_* = \Gamma_0 \sigma_{*_\#} \Gamma_0|_{\mathcal{U}}$.
* `latU_twoByTwo_lt_latUPound`, `perDir_compression_twoByTwo_nonvacuous`: strict inclusion
  $\mathcal{U} \subsetneq \mathcal{U}_\#$ and joint non-vacuity witness on $\mathbb{Z}^2$ with
  $\tau = (2, 2)$.

## Source correspondence

* `aipsamp.tex` (`arXiv:2210.05761`), Section VI.D
  (lines 2924--2991):
  * `\label{ThmPerDirHodgeDecomp}`: `latUPound`, `latEPound`, `latJPound`,
    `isOrthogonalTriple_perDir`, `perDir_hodge_decomposition`.
  * `\label{ThmEffOpInTermsOfEffOpPound}`:
    `perDirEffectiveOp`, `latUInclusion`, `perEdgeAvgToUFromPound`,
    `latticeEffectiveOp_eq_compression`, `isLatticeEffectiveOp_eq_compression`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule
open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

/-! ### 1. Periodic Dirichlet Hodge Subspaces and Decomposition (`ThmPerDirHodgeDecomp`) -/

section PerDirSubspaces

variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (τ : Fin d → ℕ+)

/-- Harmonic full-lattice periodic gradient subspace $\mathcal{U}_\# =
\{Du \in \mathcal{F}_\#(E, \mathbb{K}) : u \in \mathcal{F}(\mathbb{Z}^d, \mathbb{K}),\;
D^\bullet D u = 0\}$. -/
def latUPound : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {W | ∃ u : (Fin d → ℤ) → 𝕜,
    latticeGrad 𝕜 d u = ⇑W ∧ latticeDiv 𝕜 d (latticeGrad 𝕜 d u) = 0}
  zero_mem' := ⟨0, map_zero (latticeGrad 𝕜 d), by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro W₁ W₂ ⟨u₁, hu₁, hd₁⟩ ⟨u₂, hu₂, hd₂⟩
    refine ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]; rfl, ?_⟩
    rw [map_add, map_add, hd₁, hd₂, add_zero]
  smul_mem' := by
    rintro c W ⟨u, hu, hd⟩
    refine ⟨c • u, by rw [map_smul, hu]; rfl, ?_⟩
    rw [map_smul, map_smul, hd, smul_zero]

/-- Periodic potential gradient subspace $\mathcal{E}_\# = \{D u : u \in
\mathcal{F}_\#(\mathbb{Z}^d, \mathbb{K})\}$. -/
def latEPound : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {W | ∃ u : PeriodicNodeSpace 𝕜 τ, perGrad 𝕜 τ u = W}
  zero_mem' := ⟨0, map_zero (perGrad 𝕜 τ)⟩
  add_mem' := by
    rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    exact ⟨u₁ + u₂, map_add (perGrad 𝕜 τ) u₁ u₂⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    exact ⟨c • u, ContinuousLinearMap.map_smul (perGrad 𝕜 τ) c u⟩

/-- Orthogonal complement $\mathcal{J}_\# = (\mathrm{ran}\,D \cap \mathcal{F}_\#(E,
\mathbb{K}))^\perp$ inside $\mathcal{F}_\#(E, \mathbb{K})$. -/
def latJPound : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) :=
  (periodicGradRangeSubmodule 𝕜 τ)ᗮ

end PerDirSubspaces

section PerDirSubspacesAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {τ : Fin d → ℕ+}

theorem latUPound_def :
    (latUPound 𝕜 τ : Set (PeriodicEdgeSpace 𝕜 τ)) =
      {W : PeriodicEdgeSpace 𝕜 τ | ∃ u : (Fin d → ℤ) → 𝕜,
        latticeGrad 𝕜 d u = ⇑W ∧ latticeDiv 𝕜 d (latticeGrad 𝕜 d u) = 0} := by
  rw [latUPound]; rfl

theorem latEPound_def :
    (latEPound 𝕜 τ : Set (PeriodicEdgeSpace 𝕜 τ)) =
      {W | ∃ u : PeriodicNodeSpace 𝕜 τ, perGrad 𝕜 τ u = W} := by
  rw [latEPound]; rfl

theorem latJPound_def :
    latJPound 𝕜 τ = (periodicGradRangeSubmodule 𝕜 τ)ᗮ := by rw [latJPound]

@[simp, grind =]
theorem mem_latUPound {W : PeriodicEdgeSpace 𝕜 τ} :
    W ∈ latUPound 𝕜 τ ↔
      ∃ u : (Fin d → ℤ) → 𝕜, latticeGrad 𝕜 d u = ⇑W ∧ latticeDiv 𝕜 d (latticeGrad 𝕜 d u) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_latEPound {W : PeriodicEdgeSpace 𝕜 τ} :
    W ∈ latEPound 𝕜 τ ↔ ∃ u : PeriodicNodeSpace 𝕜 τ, perGrad 𝕜 τ u = W := Iff.rfl

@[simp, grind =]
theorem mem_latJPound {W : PeriodicEdgeSpace 𝕜 τ} :
    W ∈ latJPound 𝕜 τ ↔ W ∈ (periodicGradRangeSubmodule 𝕜 τ)ᗮ := Iff.rfl

end PerDirSubspacesAPI

section PerDirHodgeDecomp

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} [NeZero d] {τ : Fin d → ℕ+}

omit [NeZero d] in
variable (𝕜 τ) in
/-- Intersection characterization $\mathcal{U}_\# =
(\mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})) \cap (\ker D^\bullet \cap
\mathcal{F}_\#(E, \mathbb{K}))$. -/
theorem latUPound_eq_inf :
    latUPound 𝕜 τ = periodicGradRangeSubmodule 𝕜 τ ⊓ periodicDivFreeSubmodule 𝕜 τ := by
  ext W
  rw [mem_latUPound, Submodule.mem_inf, mem_periodicGradRangeSubmodule,
    mem_periodicDivFreeSubmodule]
  exact ⟨fun ⟨u, hu, hd⟩ ↦ ⟨⟨u, hu⟩, hu ▸ hd⟩,
    fun ⟨⟨u, hu⟩, hd⟩ ↦ ⟨u, hu, hu.symm ▸ hd⟩⟩

variable (𝕜 τ) in
/-- Identity $\mathcal{E}_\# = \mathcal{E} = \mathrm{ran}\,D_\#$. -/
theorem latEPound_eq_latE : latEPound 𝕜 τ = latE 𝕜 τ := by
  rw [latE_eq_range_perGrad]
  ext W
  simp [mem_latEPound, LinearMap.mem_range]

variable (𝕜 τ) in
/-- Identity $\mathcal{E}_\# = \mathrm{ran}\,D_\#$. -/
theorem latEPound_eq_range_perGrad :
    latEPound 𝕜 τ = LinearMap.range (perGrad 𝕜 τ).toLinearMap :=
  (latEPound_eq_latE 𝕜 τ).trans (latE_eq_range_perGrad 𝕜 τ)

variable (𝕜 τ) in
/-- Orthogonal sum decomposition $\mathcal{U}_\# = \mathcal{U} \oplus^\perp
(\mathcal{J} \cap \mathrm{ran}\,D)$. -/
theorem latUPound_eq_latU_sup_inf :
    latUPound 𝕜 τ = latU 𝕜 τ ⊔ (latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ) := by
  rw [latUPound_eq_inf]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro V ⟨hVgrad, hVdiv⟩
    rw [periodicDivFreeSubmodule_eq_latU_sup_latJ] at hVdiv
    obtain ⟨I₀, hI₀, I, hI, rfl⟩ := Submodule.mem_sup.mp hVdiv
    have hIgrad : I ∈ periodicGradRangeSubmodule 𝕜 τ := by
      simpa only [add_sub_cancel_left] using (periodicGradRangeSubmodule 𝕜 τ).sub_mem
        hVgrad (latU_le_periodicGradRangeSubmodule 𝕜 τ hI₀)
    exact Submodule.add_mem_sup hI₀ ⟨hI, hIgrad⟩
  · refine le_inf (latU_le_periodicGradRangeSubmodule 𝕜 τ) ?_
    rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]; exact le_sup_left
  · refine le_inf inf_le_right ?_
    rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]; exact inf_le_left.trans le_sup_right

variable (𝕜 τ) in
/-- Inclusion $\mathcal{U} \le \mathcal{U}_\#$. -/
theorem latU_le_latUPound : latU 𝕜 τ ≤ latUPound 𝕜 τ := by
  rw [latUPound_eq_latU_sup_inf]; exact le_sup_left

omit [NeZero d] in
variable (𝕜 τ) in
/-- Inclusion $\mathcal{U}_\# \le \mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})$. -/
theorem latUPound_le_periodicGradRangeSubmodule :
    latUPound 𝕜 τ ≤ periodicGradRangeSubmodule 𝕜 τ := by
  rw [latUPound_eq_inf]; exact inf_le_left

omit [NeZero d] in
variable (𝕜 τ) in
/-- Inclusion $\mathcal{U}_\# \le \ker D^\bullet \cap \mathcal{F}_\#(E, \mathbb{K})$. -/
theorem latUPound_le_periodicDivFreeSubmodule :
    latUPound 𝕜 τ ≤ periodicDivFreeSubmodule 𝕜 τ := by
  rw [latUPound_eq_inf]; exact inf_le_right

variable (𝕜 τ) in
/-- Orthogonality $\mathcal{U}_\# \perp \mathcal{E}_\#$. -/
theorem isOrtho_latUPound_latEPound : latUPound 𝕜 τ ⟂ latEPound 𝕜 τ := by
  rw [latEPound_eq_latE]
  have hle : latUPound 𝕜 τ ≤ latU 𝕜 τ ⊔ latJ 𝕜 τ :=
    (latUPound_le_periodicDivFreeSubmodule 𝕜 τ).trans
      (periodicDivFreeSubmodule_eq_latU_sup_latJ 𝕜 τ).le
  have horth : (latU 𝕜 τ ⊔ latJ 𝕜 τ) ⟂ latE 𝕜 τ :=
    (isOrthogonalTriple_lattice 𝕜 τ).isOrtho_one_sup₀₂.symm
  exact Submodule.isOrtho_iff_le.mpr (hle.trans (Submodule.isOrtho_iff_le.mp horth))

omit [NeZero d] in
variable (𝕜 τ) in
/-- Orthogonality $\mathcal{U}_\# \perp \mathcal{J}_\#$. -/
theorem isOrtho_latUPound_latJPound : latUPound 𝕜 τ ⟂ latJPound 𝕜 τ := by
  rw [latJPound_def]
  exact Submodule.isOrtho_iff_le.mpr
    ((latUPound_le_periodicGradRangeSubmodule 𝕜 τ).trans
      (periodicGradRangeSubmodule 𝕜 τ).le_orthogonal_orthogonal)

variable (𝕜 τ) in
/-- Orthogonality $\mathcal{E}_\# \perp \mathcal{J}_\#$. -/
theorem isOrtho_latEPound_latJPound : latEPound 𝕜 τ ⟂ latJPound 𝕜 τ := by
  rw [latEPound_eq_latE, latJPound_def]
  exact Submodule.isOrtho_iff_le.mpr
    ((le_sup_right.trans (latU_sup_latE_le_periodicGradRangeSubmodule 𝕜 τ)).trans
      (periodicGradRangeSubmodule 𝕜 τ).le_orthogonal_orthogonal)

variable (𝕜 τ) in
/-- Identity $\mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K}) =
\mathcal{U}_\# \oplus^\perp \mathcal{E}_\#$. -/
theorem latUPound_sup_latEPound :
    latUPound 𝕜 τ ⊔ latEPound 𝕜 τ = periodicGradRangeSubmodule 𝕜 τ := by
  refine le_antisymm (sup_le (latUPound_le_periodicGradRangeSubmodule 𝕜 τ) ?_) ?_
  · rw [latEPound_eq_latE]
    exact le_sup_right.trans (latU_sup_latE_le_periodicGradRangeSubmodule 𝕜 τ)
  · intro x hx
    have hxtop : x ∈ (latU 𝕜 τ ⊔ latE 𝕜 τ) ⊔ latJ 𝕜 τ :=
      (isOrthogonalTriple_lattice 𝕜 τ).sup_eq_top.symm ▸ trivial
    obtain ⟨uv, huv, i, hi, rfl⟩ := Submodule.mem_sup.mp hxtop
    obtain ⟨v₀, hv₀, v, hv, rfl⟩ := Submodule.mem_sup.mp huv
    have hi_grad : i ∈ periodicGradRangeSubmodule 𝕜 τ := by
      simpa only [add_sub_cancel_left] using (periodicGradRangeSubmodule 𝕜 τ).sub_mem
        hx (latU_sup_latE_le_periodicGradRangeSubmodule 𝕜 τ (Submodule.add_mem_sup hv₀ hv))
    have hsum_U : v₀ + i ∈ latUPound 𝕜 τ := by
      rw [latUPound_eq_latU_sup_inf]; exact Submodule.add_mem_sup hv₀ ⟨hi, hi_grad⟩
    have hv_E : v ∈ latEPound 𝕜 τ := (latEPound_eq_latE 𝕜 τ).symm ▸ hv
    rw [show v₀ + v + i = (v₀ + i) + v from add_right_comm v₀ v i]
    exact Submodule.add_mem_sup hsum_U hv_E

variable (𝕜 τ) in
/-- Full periodic Dirichlet Hodge span identity
$\mathcal{U}_\# \oplus^\perp \mathcal{E}_\# \oplus^\perp \mathcal{J}_\# =
\mathcal{F}_\#(E, \mathbb{K})$. -/
theorem latUPound_sup_latEPound_sup_latJPound :
    latUPound 𝕜 τ ⊔ latEPound 𝕜 τ ⊔ latJPound 𝕜 τ = ⊤ := by
  rw [latUPound_sup_latEPound, latJPound_def]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

variable (𝕜 τ) in
/-- Orthogonal triple decomposition $\mathcal{F}_\#(E, \mathbb{K}) = \mathcal{U}_\#
\oplus^\perp \mathcal{E}_\# \oplus^\perp \mathcal{J}_\#$ for the periodic Dirichlet
`Z`-problem. -/
theorem isOrthogonalTriple_perDir :
    IsOrthogonalTriple (latUPound 𝕜 τ) (latEPound 𝕜 τ) (latJPound 𝕜 τ) :=
  ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _,
    Submodule.isClosed_of_finiteDimensional _, isOrtho_latUPound_latEPound 𝕜 τ,
    isOrtho_latUPound_latJPound 𝕜 τ, isOrtho_latEPound_latJPound 𝕜 τ,
    latUPound_sup_latEPound_sup_latJPound 𝕜 τ⟩

variable (𝕜 τ) in
/-- Identity $\mathcal{U}_\# \oplus^\perp \mathcal{J}_\# = \ker (D^\bullet)_\# =
\ker D^\bullet \cap \mathcal{F}_\#(E, \mathbb{K})$. -/
theorem latUPound_sup_latJPound :
    latUPound 𝕜 τ ⊔ latJPound 𝕜 τ = LinearMap.ker (perDiv 𝕜 τ).toLinearMap := by
  have horth : (latUPound 𝕜 τ ⊔ latJPound 𝕜 τ)ᗮ = latEPound 𝕜 τ :=
    (isOrthogonalTriple_perDir 𝕜 τ).orthogonal_sup₀₂
  rw [← (latUPound 𝕜 τ ⊔ latJPound 𝕜 τ).orthogonal_orthogonal, horth, latEPound_eq_latE,
    latE_orthogonal_eq_ker_perDiv]

variable (𝕜 τ) in
/-- Orthogonal-difference identity $\mathcal{J}_\# =
\mathcal{J} \overset{\perp}{\ominus} (\mathcal{J} \cap \mathrm{ran}\,D) =
\mathcal{J} \cap (\mathcal{J} \cap \mathrm{ran}\,D)^\perp$. -/
theorem latJPound_eq_latJ_inf_orthogonal :
    latJPound 𝕜 τ = latJ 𝕜 τ ⊓ (latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ)ᗮ := by
  have hsup :
      ((latU 𝕜 τ ⊔ latE 𝕜 τ) ⊔ (latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ))ᗮ =
        (latU 𝕜 τ ⊔ latE 𝕜 τ)ᗮ ⊓ (latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ)ᗮ := by
    ext x
    simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
    refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun k hk ↦ h k (Submodule.mem_sup_right hk)⟩, fun ⟨h₁, h₂⟩ z hz ↦ ?_⟩
    obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_left, h₁ u hu, h₂ k hk, add_zero]
  conv_lhs =>
    rw [latJPound_def, ← latUPound_sup_latEPound, latUPound_eq_latU_sup_inf, latEPound_eq_latE,
      sup_right_comm, hsup, (isOrthogonalTriple_lattice 𝕜 τ).orthogonal_sup₀₁]

variable (𝕜 τ) in
/-- Bundled formalization of Theorem `\label{ThmPerDirHodgeDecomp}` combining all six identities
(\ref{orthotriplePerDirZproblem})--(\ref{ReprOfJPound}) and mutual orthogonality. -/
theorem perDir_hodge_decomposition :
    (latUPound 𝕜 τ ⟂ latEPound 𝕜 τ) ∧
      (latUPound 𝕜 τ ⟂ latJPound 𝕜 τ) ∧
      (latEPound 𝕜 τ ⟂ latJPound 𝕜 τ) ∧
      latUPound 𝕜 τ ⊔ latEPound 𝕜 τ ⊔ latJPound 𝕜 τ = ⊤ ∧
      latUPound 𝕜 τ ⊔ latEPound 𝕜 τ = periodicGradRangeSubmodule 𝕜 τ ∧
      latUPound 𝕜 τ ⊔ latJPound 𝕜 τ = LinearMap.ker (perDiv 𝕜 τ).toLinearMap ∧
      latUPound 𝕜 τ = latU 𝕜 τ ⊔ (latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ) ∧
      latEPound 𝕜 τ = latE 𝕜 τ ∧
      latJPound 𝕜 τ = latJ 𝕜 τ ⊓ (latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ)ᗮ :=
  ⟨isOrtho_latUPound_latEPound 𝕜 τ, isOrtho_latUPound_latJPound 𝕜 τ,
    isOrtho_latEPound_latJPound 𝕜 τ, latUPound_sup_latEPound_sup_latJPound 𝕜 τ,
    latUPound_sup_latEPound 𝕜 τ, latUPound_sup_latJPound 𝕜 τ, latUPound_eq_latU_sup_inf 𝕜 τ,
    latEPound_eq_latE 𝕜 τ, latJPound_eq_latJ_inf_orthogonal 𝕜 τ⟩

end PerDirHodgeDecomp

/-! ### 2. Periodic Dirichlet `Z`-Problem and Compression Theorem (`ThmEffOpInTermsOfEffOpPound`) -/

section PerDirZProblem

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} [NeZero d] {τ : Fin d → ℕ+}

/-- Solution predicate for the periodic Dirichlet `Z`-problem on
$(\mathcal{F}_\#(E, \mathbb{K}), \mathcal{U}_\#, \mathcal{E}_\#, \mathcal{J}_\#, \sigma)$. -/
def IsPerDirZSolution (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latUPound 𝕜 τ))
    (sol : ↥(latUPound 𝕜 τ) × ↥(latEPound 𝕜 τ) × ↥(latJPound 𝕜 τ)) : Prop :=
  IsZSolution (isOrthogonalTriple_perDir 𝕜 τ) σ V₀ sol

theorem isPerDirZSolution_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latUPound 𝕜 τ))
    (sol : ↥(latUPound 𝕜 τ) × ↥(latEPound 𝕜 τ) × ↥(latJPound 𝕜 τ)) :
    IsPerDirZSolution σ V₀ sol = IsZSolution (isOrthogonalTriple_perDir 𝕜 τ) σ V₀ sol := by
  rw [IsPerDirZSolution]

@[grind =]
theorem isPerDirZSolution_iff (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latUPound 𝕜 τ))
    (sol : ↥(latUPound 𝕜 τ) × ↥(latEPound 𝕜 τ) × ↥(latJPound 𝕜 τ)) :
    IsPerDirZSolution σ V₀ sol ↔
      (sol.1 : PeriodicEdgeSpace 𝕜 τ) + (sol.2.2 : PeriodicEdgeSpace 𝕜 τ) =
        σ ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (sol.2.1 : PeriodicEdgeSpace 𝕜 τ)) :=
  isZSolution_iff (isOrthogonalTriple_perDir 𝕜 τ) σ V₀ sol

/-- Effective operator predicate $\sigma_{*_\#} \in \mathcal{L}(\mathcal{U}_\#)$ for the periodic
Dirichlet `Z`-problem. -/
def IsPerDirEffectiveOp (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_pound : ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ)) : Prop :=
  IsEffectiveOp (isOrthogonalTriple_perDir 𝕜 τ) σ σ_pound

theorem isPerDirEffectiveOp_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_pound : ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ)) :
    IsPerDirEffectiveOp σ σ_pound =
      IsEffectiveOp (isOrthogonalTriple_perDir 𝕜 τ) σ σ_pound := by
  rw [IsPerDirEffectiveOp]

@[grind =]
theorem isPerDirEffectiveOp_iff (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_pound : ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ)) :
    IsPerDirEffectiveOp σ σ_pound ↔
      ∀ (V₀ I₀ : ↥(latUPound 𝕜 τ)) (V : ↥(latEPound 𝕜 τ)) (I : ↥(latJPound 𝕜 τ)),
        IsPerDirZSolution σ V₀ (I₀, V, I) → I₀ = σ_pound V₀ := Iff.rfl

/-- Generalized Schur-complement effective operator $\sigma_{*_\#} \in \mathcal{L}(\mathcal{U}_\#)$
for the periodic Dirichlet `Z`-problem. -/
def perDirEffectiveOp (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ) :=
  relaxedEffectiveOp (isOrthogonalTriple_perDir 𝕜 τ) σ

theorem perDirEffectiveOp_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    perDirEffectiveOp σ = relaxedEffectiveOp (isOrthogonalTriple_perDir 𝕜 τ) σ := by
  rw [perDirEffectiveOp]

theorem isPerDirEffectiveOp_perDirEffectiveOp
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ) :
    IsPerDirEffectiveOp σ (perDirEffectiveOp σ) := by
  rw [isPerDirEffectiveOp_def, perDirEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_perDir 𝕜 τ) hσ).1

theorem existsUnique_perDirEffectiveOp
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ) :
    ∃! σ_pound : ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ), IsPerDirEffectiveOp σ σ_pound := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_perDir 𝕜 τ) hσ
  exact existsUnique_effectiveOp_relaxed (isOrthogonalTriple_perDir 𝕜 τ)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL)

variable (𝕜 τ) in
/-- Isometric inclusion $\Gamma_0|_{\mathcal{U}} : \mathcal{U} \to \mathcal{U}_\#$. -/
def latUInclusion : ↥(latU 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ) :=
  LinearMap.toContinuousLinearMap (Submodule.inclusion (latU_le_latUPound 𝕜 τ))

variable (𝕜 τ) in
/-- Restriction of the edge cell average $\Gamma_0 : \mathcal{U}_\# \to \mathcal{U}$. -/
def perEdgeAvgToUFromPound : ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ) :=
  perEdgeAvgToU 𝕜 τ ∘L (latUPound 𝕜 τ).subtypeL

theorem latUInclusion_def :
    latUInclusion 𝕜 τ =
      LinearMap.toContinuousLinearMap (Submodule.inclusion (latU_le_latUPound 𝕜 τ)) := by
  rw [latUInclusion]

theorem perEdgeAvgToUFromPound_def :
    perEdgeAvgToUFromPound 𝕜 τ = perEdgeAvgToU 𝕜 τ ∘L (latUPound 𝕜 τ).subtypeL := by
  rw [perEdgeAvgToUFromPound]

@[simp, grind =]
theorem coe_latUInclusion_apply (V₀ : ↥(latU 𝕜 τ)) :
    ((latUInclusion 𝕜 τ V₀ : ↥(latUPound 𝕜 τ)) : PeriodicEdgeSpace 𝕜 τ) =
      (V₀ : PeriodicEdgeSpace 𝕜 τ) := by
  rw [latUInclusion_def]; rfl

@[simp, grind =]
theorem coe_perEdgeAvgToUFromPound_apply (W : ↥(latUPound 𝕜 τ)) :
    (perEdgeAvgToUFromPound 𝕜 τ W : PeriodicEdgeSpace 𝕜 τ) =
      perEdgeAvg 𝕜 τ (W : PeriodicEdgeSpace 𝕜 τ) := by
  rw [perEdgeAvgToUFromPound_def, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    coe_perEdgeAvgToU_apply]

@[simp]
theorem perEdgeAvgToUFromPound_comp_latUInclusion :
    perEdgeAvgToUFromPound 𝕜 τ ∘L latUInclusion 𝕜 τ = 1 := by
  refine ContinuousLinearMap.ext fun V₀ ↦ Subtype.ext ?_
  rw [comp_apply, one_apply_eq_self, coe_perEdgeAvgToUFromPound_apply, coe_latUInclusion_apply,
    perEdgeAvg_eq_self_of_mem_latU V₀.2]

variable (𝕜 τ) in
/-- Adjoint duality $(\Gamma_0|_{\mathcal{U}})^* = \Gamma_0|_{\mathcal{U}_\# \to \mathcal{U}}$.
-/
@[simp]
theorem adjoint_latUInclusion :
    have := (isOrthogonalTriple_lattice 𝕜 τ).completeSpace₀
    have := (isOrthogonalTriple_perDir 𝕜 τ).completeSpace₀
    ContinuousLinearMap.adjoint (latUInclusion 𝕜 τ) = perEdgeAvgToUFromPound 𝕜 τ := by
  have := (isOrthogonalTriple_lattice 𝕜 τ).completeSpace₀
  have := (isOrthogonalTriple_perDir 𝕜 τ).completeSpace₀
  dsimp only
  symm
  rw [eq_adjoint_iff]; intro W V₀
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_perEdgeAvgToUFromPound_apply,
    coe_latUInclusion_apply, inner_perEdgeAvg_left, perEdgeAvg_eq_self_of_mem_latU V₀.2]

/-- General compression theorem `\label{ThmEffOpInTermsOfEffOpPound}`: under $0 \le \sigma$, any
lattice effective operator $\sigma_*$ and periodic Dirichlet effective operator $\sigma_{*_\#}$
satisfy $\sigma_* = \Gamma_0 \sigma_{*_\#} \Gamma_0|_{\mathcal{U}}$. -/
theorem isLatticeEffectiveOp_eq_compression
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ)
    {σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ)} (hstar : IsLatticeEffectiveOp σ σ_star)
    {σ_pound : ↥(latUPound 𝕜 τ) →L[𝕜] ↥(latUPound 𝕜 τ)} (hpound : IsPerDirEffectiveOp σ σ_pound) :
    σ_star = perEdgeAvgToUFromPound 𝕜 τ ∘L σ_pound ∘L latUInclusion 𝕜 τ := by
  refine ContinuousLinearMap.ext fun V₀ ↦ ?_
  obtain ⟨⟨I₀, V, I⟩, hZ⟩ := exists_latticeZSolution hσ V₀
  have hI₀ : I₀ = σ_star V₀ := (isLatticeEffectiveOp_iff σ σ_star).mp hstar V₀ I₀ V I hZ
  have hP := isOrthogonalTriple_perDir 𝕜 τ
  have hI_mem : (I : PeriodicEdgeSpace 𝕜 τ) ∈ latUPound 𝕜 τ ⊔ latJPound 𝕜 τ := by
    rw [latUPound_sup_latJPound, ← periodicDivFreeSubmodule_eq_ker_perDiv,
      periodicDivFreeSubmodule_eq_latU_sup_latJ]
    exact Submodule.mem_sup_right I.2
  obtain ⟨I_rem, hI_rem, I_J, hI_J, hI_eq⟩ := Submodule.mem_sup.mp hI_mem
  have hI_J_latJ : I_J ∈ latJ 𝕜 τ := by
    rw [latJPound_eq_latJ_inf_orthogonal] at hI_J; exact hI_J.1
  have hI_rem_avg : perEdgeAvgToU 𝕜 τ I_rem = 0 := by
    have hsum := congrArg (perEdgeAvgToU 𝕜 τ) hI_eq
    rw [map_add, perEdgeAvgToU_apply_coe_latJ I,
      perEdgeAvgToU_apply_coe_latJ ⟨I_J, hI_J_latJ⟩, add_zero] at hsum
    exact hsum
  let I₀_pound : ↥(latUPound 𝕜 τ) :=
    ⟨(I₀ : PeriodicEdgeSpace 𝕜 τ) + I_rem, Submodule.add_mem _ (latU_le_latUPound 𝕜 τ I₀.2) hI_rem⟩
  let V_pound : ↥(latEPound 𝕜 τ) :=
    ⟨(V : PeriodicEdgeSpace 𝕜 τ), (latEPound_eq_latE 𝕜 τ).symm ▸ V.2⟩
  let J_pound : ↥(latJPound 𝕜 τ) := ⟨I_J, hI_J⟩
  have hZ_pound : IsPerDirZSolution σ (latUInclusion 𝕜 τ V₀) (I₀_pound, V_pound, J_pound) := by
    rw [isPerDirZSolution_iff]
    change (I₀ : PeriodicEdgeSpace 𝕜 τ) + I_rem + I_J =
      σ ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (V : PeriodicEdgeSpace 𝕜 τ))
    rw [add_assoc, hI_eq]
    exact (isLatticeZSolution_iff σ V₀ (I₀, V, I)).mp hZ
  have hI₀_pound_eq : I₀_pound = σ_pound (latUInclusion 𝕜 τ V₀) :=
    hpound (latUInclusion 𝕜 τ V₀) I₀_pound V_pound J_pound hZ_pound
  have hcomp : (perEdgeAvgToUFromPound 𝕜 τ ∘L σ_pound ∘L latUInclusion 𝕜 τ) V₀ = I₀ := by
    rw [comp_apply, comp_apply, ← hI₀_pound_eq]
    apply Subtype.ext
    rw [coe_perEdgeAvgToUFromPound_apply, ← coe_perEdgeAvgToU_apply]
    change (perEdgeAvgToU 𝕜 τ ((I₀ : PeriodicEdgeSpace 𝕜 τ) + I_rem) : PeriodicEdgeSpace 𝕜 τ) = _
    rw [map_add, perEdgeAvgToU_apply_coe, hI_rem_avg, add_zero]
  rw [hcomp, hI₀]

/-- Compression identity `\label{ThmEffOpInTermsOfEffOpPound}` for the canonical Schur effective
operators under $0 \le \sigma$: `latticeEffectiveOp σ = Γ₀ ∘L perDirEffectiveOp σ ∘L Γ₀|_U`. -/
theorem latticeEffectiveOp_eq_compression
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ) :
    latticeEffectiveOp σ =
      perEdgeAvgToUFromPound 𝕜 τ ∘L perDirEffectiveOp σ ∘L latUInclusion 𝕜 τ :=
  isLatticeEffectiveOp_eq_compression hσ (isLatticeEffectiveOp_latticeEffectiveOp hσ)
    (isPerDirEffectiveOp_perDirEffectiveOp hσ)

/-- Pointwise ambient cell-average identity for `latticeEffectiveOp` in terms of
`perDirEffectiveOp`. -/
theorem coe_latticeEffectiveOp_eq_perEdgeAvg_perDirEffectiveOp
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ)
    (V₀ : ↥(latU 𝕜 τ)) :
    (latticeEffectiveOp σ V₀ : PeriodicEdgeSpace 𝕜 τ) =
      perEdgeAvg 𝕜 τ (perDirEffectiveOp σ (latUInclusion 𝕜 τ V₀) : PeriodicEdgeSpace 𝕜 τ) := by
  have h := congrArg (fun f : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ) ↦ (f V₀ : PeriodicEdgeSpace 𝕜 τ))
    (latticeEffectiveOp_eq_compression hσ)
  simpa only [comp_apply, coe_perEdgeAvgToUFromPound_apply] using h

end PerDirZProblem

/-! ### 3. Strict Separation $\mathcal{U} \subsetneq \mathcal{U}_\#$ and Joint Witness -/

section Witness

/-- On the $2 \times 2$ square lattice, `diagGradEdge` separates $\mathcal{U}$ strictly from
$\mathcal{U}_\#$: $\mathcal{U} < \mathcal{U}_\#$. -/
theorem latU_twoByTwo_lt_latUPound (𝕜 : Type*) [RCLike 𝕜] :
    latU 𝕜 twoByTwoPeriod < latUPound 𝕜 twoByTwoPeriod := by
  refine lt_of_le_of_ne (latU_le_latUPound 𝕜 twoByTwoPeriod) fun heq ↦ ?_
  obtain ⟨hJ, hgrad⟩ := diagGradEdge_mem_latJ_inf_periodicGradRangeSubmodule 𝕜 twoByTwoPeriod
  have hmem_pound : diagGradEdge 𝕜 twoByTwoPeriod ∈ latUPound 𝕜 twoByTwoPeriod := by
    rw [latUPound_eq_latU_sup_inf]; exact Submodule.mem_sup_right ⟨hJ, hgrad⟩
  have hmem_U : diagGradEdge 𝕜 twoByTwoPeriod ∈ latU 𝕜 twoByTwoPeriod := heq ▸ hmem_pound
  exact diagGradEdge_ne_zero 𝕜 twoByTwoPeriod
    (inner_self_eq_zero.mp ((isOrtho_latU_latJ 𝕜 twoByTwoPeriod).inner_eq hmem_U hJ))

/-- Joint non-vacuity witness for the periodic Dirichlet `Z`-problem on $(d = 2, \tau = (2, 2))$
with $\sigma = 1$: $\mathcal{U} < \mathcal{U}_\#$, $\mathcal{E}_\# \ne \bot$, $\mathcal{J}_\#$
is well-defined, both effective operators are nonzero, and the compression identity holds. -/
theorem perDir_compression_twoByTwo_nonvacuous (𝕜 : Type*) [RCLike 𝕜] :
    let oneOp : PeriodicEdgeSpace 𝕜 twoByTwoPeriod →L[𝕜] PeriodicEdgeSpace 𝕜 twoByTwoPeriod := 1
    latU 𝕜 twoByTwoPeriod < latUPound 𝕜 twoByTwoPeriod ∧
      latEPound 𝕜 twoByTwoPeriod ≠ ⊥ ∧
      0 ≤ oneOp ∧
      latticeEffectiveOp oneOp ≠ 0 ∧
      perDirEffectiveOp oneOp ≠ 0 ∧
      latticeEffectiveOp oneOp =
        perEdgeAvgToUFromPound 𝕜 twoByTwoPeriod ∘L perDirEffectiveOp oneOp ∘L
          latUInclusion 𝕜 twoByTwoPeriod := by
  let oneOp : PeriodicEdgeSpace 𝕜 twoByTwoPeriod →L[𝕜] PeriodicEdgeSpace 𝕜 twoByTwoPeriod := 1
  have hpos : 0 ≤ oneOp :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hEP : latEPound 𝕜 twoByTwoPeriod ≠ ⊥ := by
    rw [latEPound_eq_latE]; exact latE_twoByTwo_ne_bot 𝕜
  have hL_ne : latticeEffectiveOp oneOp ≠ 0 := by
    intro h0
    let U₀ : ↥(latU 𝕜 twoByTwoPeriod) :=
      ⟨PeriodicEdgeSpace.constOne 𝕜 twoByTwoPeriod, constOne_mem_latU⟩
    have hsol : IsLatticeZSolution oneOp U₀ (U₀, 0, 0) := by
      rw [isLatticeZSolution_iff]; simp [oneOp]
    have hU := (isLatticeEffectiveOp_iff oneOp (latticeEffectiveOp oneOp)).mp
      (isLatticeEffectiveOp_latticeEffectiveOp hpos) U₀ U₀ 0 0 hsol
    rw [h0, zero_apply] at hU
    exact PeriodicEdgeSpace.constOne_ne_zero (congrArg Subtype.val hU)
  have hP_ne : perDirEffectiveOp oneOp ≠ 0 := fun h0 ↦ hL_ne <| by
    rw [latticeEffectiveOp_eq_compression hpos, h0]; simp
  exact ⟨latU_twoByTwo_lt_latUPound 𝕜, hEP, hpos, hL_ne, hP_ne,
    latticeEffectiveOp_eq_compression hpos⟩

end Witness

end Papers.arxiv_2210_05761
