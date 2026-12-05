module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06133.PointSets
public import Papers.arxiv_2211_06133.LocalBasis
public import Papers.arxiv_2211_06133.FastPoisson

/-!
# Difference Potentials, Boundary Equations with Projections, and Reconstruction

Formalization of the discrete difference potentials framework, boundary equations with projections
(BEP), cut-cell augmented boundary equations, matrix assembly via unit densities, and discrete
Green's formula reconstruction from Qing Xia, *Local-basis Difference Potentials Method for
elliptic PDEs in complex geometry* (`arXiv:2211.06133v1`, `schemes.tex` and `theory.tex`), proved
under standard Lean axioms.

## Main declarations

- **Grid restriction, extension, and unit densities**:
  `Papers.arxiv_2211_06133.indicatorOn`, `Papers.arxiv_2211_06133.zeroExtOn`,
  `Papers.arxiv_2211_06133.traceOn`, `Papers.arxiv_2211_06133.unitDensityOn`.
- **Particular solution, difference potentials, projections, and discrete Green's formula**:
  `Papers.arxiv_2211_06133.particularSol`, `Papers.arxiv_2211_06133.diffPotential`,
  `Papers.arxiv_2211_06133.diffPotentialOn`, `Papers.arxiv_2211_06133.projGamma`,
  `Papers.arxiv_2211_06133.projGammaPlus`, `Papers.arxiv_2211_06133.projZetaPlus`,
  `Papers.arxiv_2211_06133.discreteGreen`,
  `Papers.arxiv_2211_06133.diffPotential_eq_zeroExt_sub`,
  `Papers.arxiv_2211_06133.diffPotential_eq_sub_solve_on_nPlus`,
  `Papers.arxiv_2211_06133.discreteGreen_eq_on_nPlus`.
- **Boundary equations with projections**:
  `Papers.arxiv_2211_06133.bep_iff`, `Papers.arxiv_2211_06133.bep_reduced_iff`,
  `Papers.arxiv_2211_06133.bep_reduced_full_iff`,
  `Papers.arxiv_2211_06133.ExteriorUnique`,
  `Papers.arxiv_2211_06133.bep_reduced_exteriorUnique_iff`,
  `Papers.arxiv_2211_06133.projZetaPlus_zeroExt_omegaPoints_eq_zero`,
  `Papers.arxiv_2211_06133.projZetaPlus_zeroExt_etaPoints_eq_zero`,
  `Papers.arxiv_2211_06133.new_bep_iff`,
  `Papers.arxiv_2211_06133.new_bep_exists_sol_iff`.
- **Unit-density projection matrices and DPM reconstruction**:
  `Papers.arxiv_2211_06133.projGammaMatrix`,
  `Papers.arxiv_2211_06133.projZetaPlusMatrix`,
  `Papers.arxiv_2211_06133.localDpmReconstruct`,
  `Papers.arxiv_2211_06133.localDpmReconstruct_spec`.

## Source correspondence

- `schemes.tex:110-130`: `particularSol`,
  `diffPotential`, `diffPotentialOn`.
- `schemes.tex:134-164`: `bep_iff`, `unitDensityOn`,
  `projGammaMatrix`, `bep_reduced_iff`, `bep_reduced_full_iff`, `bep_reduced_exteriorUnique_iff`.
- `schemes.tex:238-240`: `discreteGreen`, `discreteGreen_eq_on_nPlus`.
- `schemes.tex:674-693`:
  `projZetaPlus_zeroExt_omegaPoints_eq_zero`, `projZetaPlus_zeroExt_etaPoints_eq_zero`,
  `new_bep_iff`, `new_bep_exists_sol_iff`.
- `schemes.tex:984-1000`: `projZetaPlusMatrix`, `localDpmReconstruct`,
  `localDpmReconstruct_spec`.
- `theory.tex:51-70, 190-198`:
  `diffPotential_eq_zeroExt_sub`, `diffPotential_eq_sub_solve_on_nPlus`.

## Formalization Notes

- `schemes.tex:158-164`: for general auxiliary operators `Δ u - σ u`
  including indefinite Helmholtz (`σ < 0`), equivalence of the reduced BEP on `γ⁺` with existence of
  an interior solution matching the full trace `u_γ` on `γ` requires uniqueness of the homogeneous
  exterior Dirichlet problem on `M⁻` (`ExteriorUnique`, proved unconditionally for `σ ≥ 0` and
  shown necessary when `σ < 0` in `BoundarySystems.lean`).
- `schemes.tex:692` ( proof conclusion): after showing `P_{ζ⁺} u_ω = 0` and
  `P_{ζ⁺} u_η = 0`, the prose summarizes the `ω`-component of `u_{ζ⁺} - P_{ζ⁺} u_ζ = G_{2h} f_{ζ⁺}`
  as `u_ω = G_{2h} f_ω`, omitting `Tr_ω (P_{N⁺ γ} u_γ)` from the `γ`-columns of `P_{ζ⁺}`. The exact
  `ω`-component is `u_ω = Tr_ω (P_{N⁺ γ} u_γ + G_{2h} f)` (`new_bep_iff`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_06133

/-! ### 1. Grid Indicator, Zero Extension, Trace, and Unit Densities -/

section GridOperators

/-- Characteristic function of a finite grid subset `S : Finset G`, equal to `1` on `S` and `0`
outside `S`. -/
def indicatorOn {G : Type*} [DecidableEq G] (S : Finset G) (x : G) : ℝ :=
  if x ∈ S then 1 else 0

theorem indicatorOn_def {G : Type*} [DecidableEq G] (S : Finset G) :
    indicatorOn S = fun x ↦ if x ∈ S then 1 else 0 := by rfl

@[simp, grind =]
theorem indicatorOn_apply {G : Type*} [DecidableEq G] (S : Finset G) (x : G) :
    indicatorOn S x = if x ∈ S then 1 else 0 := by rfl

theorem indicatorOn_of_mem {G : Type*} [DecidableEq G] {S : Finset G} {x : G} (hx : x ∈ S) :
    indicatorOn S x = 1 := by
  rw [indicatorOn_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem indicatorOn_of_notMem {G : Type*} [DecidableEq G] {S : Finset G} {x : G} (hx : x ∉ S) :
    indicatorOn S x = 0 := by
  rw [indicatorOn_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

theorem indicatorOn_mPlus_add_mMinus {G : Type*} [DecidableEq G] (grid : StencilGrid G)
    (mPlus : Finset G) {x : G} (hx : x ∈ grid.m0) :
    indicatorOn mPlus x + indicatorOn (mMinus grid mPlus) x = 1 := by
  by_cases hxp : x ∈ mPlus
  · rw [indicatorOn_of_mem hxp,
      indicatorOn_of_notMem (fun h ↦ (mem_mMinus.mp h).2 hxp), add_zero]
  · rw [indicatorOn_of_notMem hxp,
      indicatorOn_of_mem (mem_mMinus.mpr ⟨hx, hxp⟩), zero_add]

/-- Zero extension of a boundary or subdomain grid function `v : S → ℝ` to all of `G`. -/
def zeroExtOn {G : Type*} [DecidableEq G] (S : Finset G) (v : S → ℝ) (x : G) : ℝ :=
  if hx : x ∈ S then v ⟨x, hx⟩ else 0

theorem zeroExtOn_def {G : Type*} [DecidableEq G] (S : Finset G) (v : S → ℝ) :
    zeroExtOn S v = fun x ↦ if hx : x ∈ S then v ⟨x, hx⟩ else 0 := by rfl

@[simp, grind =]
theorem zeroExtOn_apply {G : Type*} [DecidableEq G] (S : Finset G) (v : S → ℝ) (x : G) :
    zeroExtOn S v x = if hx : x ∈ S then v ⟨x, hx⟩ else 0 := by rfl

@[grind =]
theorem zeroExtOn_coe {G : Type*} [DecidableEq G] (S : Finset G) (v : S → ℝ) (x : S) :
    zeroExtOn S v x.1 = v x := by
  rw [zeroExtOn_apply]; split_ifs with hx
  · rfl
  · exact absurd x.2 hx

theorem zeroExtOn_of_mem {G : Type*} [DecidableEq G] {S : Finset G} (v : S → ℝ) {x : G}
    (hx : x ∈ S) : zeroExtOn S v x = v ⟨x, hx⟩ := by
  rw [zeroExtOn_apply]; split_ifs; rfl

theorem zeroExtOn_of_notMem {G : Type*} [DecidableEq G] {S : Finset G} (v : S → ℝ) {x : G}
    (hx : x ∉ S) : zeroExtOn S v x = 0 := by
  rw [zeroExtOn_apply]; split_ifs; rfl

@[simp]
theorem zeroExtOn_zero {G : Type*} [DecidableEq G] (S : Finset G) :
    zeroExtOn S (0 : S → ℝ) = 0 := by
  ext x; simp [zeroExtOn_apply]

theorem zeroExtOn_add {G : Type*} [DecidableEq G] (S : Finset G) (u v : S → ℝ) :
    zeroExtOn S (u + v) = zeroExtOn S u + zeroExtOn S v := by
  ext x; by_cases hx : x ∈ S <;> simp [zeroExtOn_apply, hx]

theorem zeroExtOn_sub {G : Type*} [DecidableEq G] (S : Finset G) (u v : S → ℝ) :
    zeroExtOn S (u - v) = zeroExtOn S u - zeroExtOn S v := by
  ext x; by_cases hx : x ∈ S <;> simp [zeroExtOn_apply, hx]

theorem zeroExtOn_smul {G : Type*} [DecidableEq G] (S : Finset G) (c : ℝ) (v : S → ℝ) :
    zeroExtOn S (c • v) = c • zeroExtOn S v := by
  ext x; by_cases hx : x ∈ S <;> simp [zeroExtOn_apply, hx]

theorem zeroExtOn_sum {G : Type*} [DecidableEq G] {ι : Type*} (I : Finset ι) (S : Finset G)
    (f : ι → S → ℝ) :
    zeroExtOn S (∑ i ∈ I, f i) = ∑ i ∈ I, zeroExtOn S (f i) := by
  ext x
  by_cases hx : x ∈ S
  · simp [zeroExtOn_apply, hx, Finset.sum_apply]
  · simp [zeroExtOn_apply, hx]

/-- Restriction (trace) operator `Tr_S` restricting a grid function `u : G → ℝ` to `S`. -/
def traceOn {G : Type*} (S : Finset G) (u : G → ℝ) : S → ℝ :=
  fun x ↦ u x.1

theorem traceOn_def {G : Type*} (S : Finset G) (u : G → ℝ) :
    traceOn S u = fun x ↦ u x.1 := by rfl

@[simp, grind =]
theorem traceOn_apply {G : Type*} (S : Finset G) (u : G → ℝ) (x : S) :
    traceOn S u x = u x.1 := by rfl

@[simp, grind =]
theorem traceOn_zeroExtOn {G : Type*} [DecidableEq G] (S : Finset G) (v : S → ℝ) :
    traceOn S (zeroExtOn S v) = v := by
  ext x; simp

@[simp]
theorem traceOn_zero {G : Type*} (S : Finset G) :
    traceOn S (0 : G → ℝ) = 0 := by rfl

theorem traceOn_add {G : Type*} (S : Finset G) (u v : G → ℝ) :
    traceOn S (u + v) = traceOn S u + traceOn S v := by rfl

theorem traceOn_sub {G : Type*} (S : Finset G) (u v : G → ℝ) :
    traceOn S (u - v) = traceOn S u - traceOn S v := by rfl

theorem traceOn_smul {G : Type*} (S : Finset G) (c : ℝ) (u : G → ℝ) :
    traceOn S (c • u) = c • traceOn S u := by rfl

/-- Kronecker unit density `e_j` supported at a single node `j : S` of a finite point set `S`. -/
def unitDensityOn {G : Type*} [DecidableEq G] (S : Finset G) (j : S) : S → ℝ :=
  fun k ↦ if k = j then 1 else 0

theorem unitDensityOn_def {G : Type*} [DecidableEq G] (S : Finset G) (j : S) :
    unitDensityOn S j = fun k ↦ if k = j then 1 else 0 := by rfl

@[simp, grind =]
theorem unitDensityOn_apply {G : Type*} [DecidableEq G] (S : Finset G) (j k : S) :
    unitDensityOn S j k = if k = j then 1 else 0 := by rfl

/-- Basis expansion of any density `v : S → ℝ` in terms of unit densities `unitDensityOn S j`. -/
theorem sum_smul_unitDensityOn {G : Type*} [DecidableEq G] (S : Finset G) (v : S → ℝ) :
    (∑ j : S, v j • unitDensityOn S j) = v := by
  ext k
  simp [Finset.sum_apply, unitDensityOn_apply]

end GridOperators

/-! ### 2. Particular Solution, Difference Potentials, Projections, and Discrete Green's Formula -/

section PotentialsAndProjections

variable {G : Type*} [DecidableEq G] {grid : StencilGrid G}

/-- Particular solution `G_{nh} f = G_{nh} (X_{M⁺} f)` solving the auxiliary problem with
right-hand side `f` on `M⁺` and `0` on `M⁻`. -/
def particularSol (aux : AuxProblem grid) (mPlus : Finset G) (f : G → ℝ) : G → ℝ :=
  aux.solve (fun x ↦ indicatorOn mPlus x * f x)

theorem particularSol_def (aux : AuxProblem grid) (mPlus : Finset G) (f : G → ℝ) :
    particularSol aux mPlus f = aux.solve (fun x ↦ indicatorOn mPlus x * f x) := by rfl

@[simp, grind =]
theorem particularSol_apply (aux : AuxProblem grid) (mPlus : Finset G) (f : G → ℝ) (x : G) :
    particularSol aux mPlus f x = aux.solve (fun y ↦ indicatorOn mPlus y * f y) x := by rfl

theorem op_particularSol_of_mem_mPlus (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (f : G → ℝ) {x : G} (hx : x ∈ mPlus) :
    aux.op (particularSol aux mPlus f) x = f x := by
  rw [particularSol_def, aux.op_solve _ x (hmPlus hx), indicatorOn_of_mem hx, one_mul]

theorem op_particularSol_of_mem_mMinus (aux : AuxProblem grid) (mPlus : Finset G)
    (f : G → ℝ) {x : G} (hx : x ∈ mMinus grid mPlus) :
    aux.op (particularSol aux mPlus f) x = 0 := by
  rcases mem_mMinus.mp hx with ⟨hxm0, hxn⟩
  rw [particularSol_def, aux.op_solve _ x hxm0, indicatorOn_of_notMem hxn, zero_mul]

theorem homBC_particularSol (aux : AuxProblem grid) (mPlus : Finset G) (f : G → ℝ) :
    aux.homBC (particularSol aux mPlus f) :=
  aux.homBC_solve _

/-- Difference potential `P_{N⁺ γ} v_γ = G_{nh} (X_{M⁻} L_{nh} (E_γ v_γ))` associated with a
density `v_γ` on the discrete grid boundary `γ`. -/
def diffPotential (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) : G → ℝ :=
  aux.solve (fun x ↦ indicatorOn (mMinus grid mPlus) x *
    aux.op (zeroExtOn (gamma grid mPlus) v_γ) x)

theorem diffPotential_def (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) :
    diffPotential aux mPlus v_γ =
      aux.solve (fun x ↦ indicatorOn (mMinus grid mPlus) x *
        aux.op (zeroExtOn (gamma grid mPlus) v_γ) x) := by rfl

@[simp, grind =]
theorem diffPotential_apply (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) (x : G) :
    diffPotential aux mPlus v_γ x =
      aux.solve (fun y ↦ indicatorOn (mMinus grid mPlus) y *
        aux.op (zeroExtOn (gamma grid mPlus) v_γ) y) x := by rfl

/-- Generalized difference potential `P_{N⁺ S} v_S = G_{nh} (X_{M⁻} L_{nh} (E_S v_S))` for a
density `v_S` defined on an arbitrary finite grid subset `S : Finset G`. -/
def diffPotentialOn (aux : AuxProblem grid) (mPlus S : Finset G) (v_S : S → ℝ) : G → ℝ :=
  aux.solve (fun x ↦ indicatorOn (mMinus grid mPlus) x * aux.op (zeroExtOn S v_S) x)

theorem diffPotentialOn_def (aux : AuxProblem grid) (mPlus S : Finset G) (v_S : S → ℝ) :
    diffPotentialOn aux mPlus S v_S =
      aux.solve (fun x ↦ indicatorOn (mMinus grid mPlus) x * aux.op (zeroExtOn S v_S) x) := by rfl

@[simp, grind =]
theorem diffPotentialOn_apply (aux : AuxProblem grid) (mPlus S : Finset G) (v_S : S → ℝ) (x : G) :
    diffPotentialOn aux mPlus S v_S x =
      aux.solve (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S v_S) y) x := by rfl

theorem diffPotential_eq_diffPotentialOn (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) :
    diffPotential aux mPlus v_γ = diffPotentialOn aux mPlus (gamma grid mPlus) v_γ := by rfl

theorem op_diffPotentialOn_of_mem_mPlus (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (v_S : S → ℝ) {x : G} (hx : x ∈ mPlus) :
    aux.op (diffPotentialOn aux mPlus S v_S) x = 0 := by
  have hxm : x ∉ mMinus grid mPlus := fun h ↦ (mem_mMinus.mp h).2 hx
  rw [diffPotentialOn_def, aux.op_solve _ x (hmPlus hx), indicatorOn_of_notMem hxm, zero_mul]

theorem op_diffPotentialOn_of_mem_mMinus (aux : AuxProblem grid) (mPlus S : Finset G)
    (v_S : S → ℝ) {x : G} (hx : x ∈ mMinus grid mPlus) :
    aux.op (diffPotentialOn aux mPlus S v_S) x = aux.op (zeroExtOn S v_S) x := by
  rw [diffPotentialOn_def, aux.op_solve _ x (mMinus_subset_m0 grid mPlus hx),
    indicatorOn_of_mem hx, one_mul]

theorem op_diffPotential_of_mem_mPlus (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (v_γ : gamma grid mPlus → ℝ) {x : G} (hx : x ∈ mPlus) :
    aux.op (diffPotential aux mPlus v_γ) x = 0 :=
  op_diffPotentialOn_of_mem_mPlus aux hmPlus (gamma grid mPlus) v_γ hx

theorem op_diffPotential_of_mem_mMinus (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) {x : G} (hx : x ∈ mMinus grid mPlus) :
    aux.op (diffPotential aux mPlus v_γ) x = aux.op (zeroExtOn (gamma grid mPlus) v_γ) x :=
  op_diffPotentialOn_of_mem_mMinus aux mPlus (gamma grid mPlus) v_γ hx

theorem homBC_diffPotentialOn (aux : AuxProblem grid) (mPlus S : Finset G) (v_S : S → ℝ) :
    aux.homBC (diffPotentialOn aux mPlus S v_S) :=
  aux.homBC_solve _

theorem homBC_diffPotential (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) :
    aux.homBC (diffPotential aux mPlus v_γ) :=
  aux.homBC_solve _

/-- Boundary projection operator `P_γ v_γ = Tr_γ (P_{N⁺ γ} v_γ)` onto `γ`. -/
def projGamma (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) : gamma grid mPlus → ℝ :=
  traceOn (gamma grid mPlus) (diffPotential aux mPlus v_γ)

theorem projGamma_def (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) :
    projGamma aux mPlus v_γ = traceOn (gamma grid mPlus) (diffPotential aux mPlus v_γ) := by rfl

@[simp, grind =]
theorem projGamma_apply (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) (x : gamma grid mPlus) :
    projGamma aux mPlus v_γ x = diffPotential aux mPlus v_γ x.1 := by rfl

/-- Reduced boundary projection operator `P_{γ⁺} v_γ = Tr_{γ⁺} (P_{N⁺ γ} v_γ)` onto `γ⁺`. -/
def projGammaPlus (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) : gammaPlus grid mPlus → ℝ :=
  traceOn (gammaPlus grid mPlus) (diffPotential aux mPlus v_γ)

theorem projGammaPlus_def (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) :
    projGammaPlus aux mPlus v_γ =
      traceOn (gammaPlus grid mPlus) (diffPotential aux mPlus v_γ) := by rfl

@[simp, grind =]
theorem projGammaPlus_apply (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) (x : gammaPlus grid mPlus) :
    projGammaPlus aux mPlus v_γ x = diffPotential aux mPlus v_γ x.1 := by rfl

/-- Augmented boundary projection operator `P_{ζ⁺} u_ζ = Tr_{ζ⁺} (P_{N⁺ ζ} u_ζ)` onto `ζ⁺`. -/
def projZetaPlus (aux : AuxProblem grid) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) : zetaPlus grid mPlus S → ℝ :=
  traceOn (zetaPlus grid mPlus S) (diffPotentialOn aux mPlus (zetaPoints grid mPlus S) u_ζ)

theorem projZetaPlus_def (aux : AuxProblem grid) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) :
    projZetaPlus aux mPlus S u_ζ =
      traceOn (zetaPlus grid mPlus S)
        (diffPotentialOn aux mPlus (zetaPoints grid mPlus S) u_ζ) := by rfl

@[simp, grind =]
theorem projZetaPlus_apply (aux : AuxProblem grid) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (x : zetaPlus grid mPlus S) :
    projZetaPlus aux mPlus S u_ζ x =
      diffPotentialOn aux mPlus (zetaPoints grid mPlus S) u_ζ x.1 := by rfl

/-- Discrete generalized Green's formula `P_{N⁺ γ} u_γ + G_{nh} f`. -/
def discreteGreen (aux : AuxProblem grid) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) : G → ℝ :=
  diffPotential aux mPlus u_γ + particularSol aux mPlus f

theorem discreteGreen_def (aux : AuxProblem grid) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) :
    discreteGreen aux mPlus u_γ f =
      diffPotential aux mPlus u_γ + particularSol aux mPlus f := by rfl

@[simp, grind =]
theorem discreteGreen_apply (aux : AuxProblem grid) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) (x : G) :
    discreteGreen aux mPlus u_γ f x =
      diffPotential aux mPlus u_γ x + particularSol aux mPlus f x := by rfl

theorem op_discreteGreen_of_mem_mPlus (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) {x : G}
    (hx : x ∈ mPlus) :
    aux.op (discreteGreen aux mPlus u_γ f) x = f x := by
  rw [discreteGreen_def, aux.op_add, op_diffPotential_of_mem_mPlus aux hmPlus u_γ hx,
    op_particularSol_of_mem_mPlus aux hmPlus f hx, zero_add]

theorem op_discreteGreen_of_mem_mMinus (aux : AuxProblem grid) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) {x : G} (hx : x ∈ mMinus grid mPlus) :
    aux.op (discreteGreen aux mPlus u_γ f) x =
      aux.op (zeroExtOn (gamma grid mPlus) u_γ) x := by
  rw [discreteGreen_def, aux.op_add, op_diffPotential_of_mem_mMinus aux mPlus u_γ hx,
    op_particularSol_of_mem_mMinus aux mPlus f hx, add_zero]

theorem homBC_discreteGreen (aux : AuxProblem grid) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) :
    aux.homBC (discreteGreen aux mPlus u_γ f) :=
  aux.homBC_add _ _ (homBC_diffPotential aux mPlus u_γ) (homBC_particularSol aux mPlus f)

private lemma op_zero (aux : AuxProblem grid) (x : G) : aux.op 0 x = 0 := by
  have h0 : (0 : G → ℝ) = (0 : ℝ) • (0 : G → ℝ) := by simp
  rw [h0, aux.op_smul, zero_mul]

private lemma op_sub (aux : AuxProblem grid) (u v : G → ℝ) (x : G) :
    aux.op (u - v) x = aux.op u x - aux.op v x := by
  have hsub : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
  rw [hsub, aux.op_add, aux.op_smul]; ring

private lemma homBC_sub (aux : AuxProblem grid) {u v : G → ℝ}
    (hu : aux.homBC u) (hv : aux.homBC v) : aux.homBC (u - v) := by
  have hsub : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
  rw [hsub]
  exact aux.homBC_add u ((-1 : ℝ) • v) hu (aux.homBC_smul (-1) v hv)

private lemma solve_sub_on_nZero (aux : AuxProblem grid) (q₁ q₂ : G → ℝ) {x : G}
    (hx : x ∈ nZero grid) :
    aux.solve (q₁ - q₂) x = aux.solve q₁ x - aux.solve q₂ x := by
  have hsub : q₁ - q₂ = q₁ + (-1 : ℝ) • q₂ := by ext y; simp [sub_eq_add_neg]
  rw [nZero_def] at hx
  rw [hsub, aux.solve_add_on_nZero q₁ ((-1 : ℝ) • q₂) x hx, Pi.add_apply,
    aux.solve_smul_on_nZero (-1) q₂ x hx, Pi.smul_apply]
  ring

theorem diffPotentialOn_zero_on_nZero (aux : AuxProblem grid) (mPlus S : Finset G) {x : G}
    (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus S 0 x = 0 := by
  rw [nZero_def] at hx
  refine aux.solve_eq_zero_on_nZero_of_eq_zero (fun y _ ↦ ?_) x hx
  rw [zeroExtOn_zero, op_zero, mul_zero]

theorem diffPotentialOn_add_on_nZero (aux : AuxProblem grid) (mPlus S : Finset G)
    (u v : S → ℝ) {x : G} (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus S (u + v) x =
      diffPotentialOn aux mPlus S u x + diffPotentialOn aux mPlus S v x := by
  have hrhs : (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S (u + v)) y) =
      (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S u) y) +
        (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S v) y) := by
    ext y; rw [zeroExtOn_add, aux.op_add]; simp [mul_add]
  rw [nZero_def] at hx
  rw [diffPotentialOn_apply, hrhs, aux.solve_add_on_nZero _ _ x hx]; rfl

theorem diffPotentialOn_sub_on_nZero (aux : AuxProblem grid) (mPlus S : Finset G)
    (u v : S → ℝ) {x : G} (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus S (u - v) x =
      diffPotentialOn aux mPlus S u x - diffPotentialOn aux mPlus S v x := by
  have hrhs : (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S (u - v)) y) =
      (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S u) y) -
        (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S v) y) := by
    ext y; rw [zeroExtOn_sub, op_sub]; simp [mul_sub]
  rw [diffPotentialOn_apply, hrhs, solve_sub_on_nZero aux _ _ hx]; rfl

theorem diffPotentialOn_smul_on_nZero (aux : AuxProblem grid) (mPlus S : Finset G)
    (c : ℝ) (v : S → ℝ) {x : G} (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus S (c • v) x = c * diffPotentialOn aux mPlus S v x := by
  have hrhs : (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S (c • v)) y) =
      c • (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn S v) y) := by
    ext y; rw [zeroExtOn_smul, aux.op_smul]; simp [mul_left_comm]
  rw [nZero_def] at hx
  rw [diffPotentialOn_apply, hrhs, aux.solve_smul_on_nZero c _ x hx]; rfl

theorem diffPotentialOn_sum_on_nZero {ι : Type*} (I : Finset ι) (aux : AuxProblem grid)
    (mPlus S : Finset G) (f : ι → S → ℝ) {x : G} (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus S (∑ i ∈ I, f i) x =
      ∑ i ∈ I, diffPotentialOn aux mPlus S (f i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact diffPotentialOn_zero_on_nZero aux mPlus S hx
  | insert i J hi ih =>
    rw [Finset.sum_insert hi, diffPotentialOn_add_on_nZero aux mPlus S _ _ hx, ih,
      Finset.sum_insert hi]

/-- Column expansion of `diffPotential` via unit densities `unitDensityOn (gamma grid mPlus) j`. -/
theorem diffPotential_eq_sum_unitDensityOn (aux : AuxProblem grid) (mPlus : Finset G)
    (v_γ : gamma grid mPlus → ℝ) {x : G} (hx : x ∈ nZero grid) :
    diffPotential aux mPlus v_γ x =
      ∑ j : gamma grid mPlus,
        v_γ j * diffPotential aux mPlus (unitDensityOn (gamma grid mPlus) j) x := by
  conv_lhs => rw [← sum_smul_unitDensityOn (gamma grid mPlus) v_γ]
  rw [diffPotential_eq_diffPotentialOn,
    diffPotentialOn_sum_on_nZero Finset.univ aux mPlus (gamma grid mPlus) _ hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diffPotentialOn_smul_on_nZero aux mPlus (gamma grid mPlus) (v_γ j) _ hx,
    diffPotential_eq_diffPotentialOn]

private lemma solve_mMinus_op_eq_sub_on_nZero (aux : AuxProblem grid) (mPlus : Finset G)
    {v : G → ℝ} (hv : aux.homBC v) {x : G} (hx : x ∈ nZero grid) :
    aux.solve (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op v y) x =
      v x - aux.solve (fun y ↦ indicatorOn mPlus y * aux.op v y) x := by
  rw [nZero_def] at hx
  change _ = (v - aux.solve (fun y ↦ indicatorOn mPlus y * aux.op v y)) x
  refine aux.eq_on_nZero_of_isSolution (aux.isSolution_solve _) ⟨?_, ?_⟩ x hx
  · intro y hy
    rw [op_sub, aux.op_solve _ y hy]
    have hpart := indicatorOn_mPlus_add_mMinus grid mPlus hy
    calc aux.op v y - indicatorOn mPlus y * aux.op v y
        = (1 - indicatorOn mPlus y) * aux.op v y := by ring
      _ = indicatorOn (mMinus grid mPlus) y * aux.op v y := by
          have hm : 1 - indicatorOn mPlus y = indicatorOn (mMinus grid mPlus) y := by linarith
          rw [hm]
  · exact homBC_sub aux hv (aux.homBC_solve _)

/-- Complementary interior-solver representation of the difference potential on `N⁰` under the
buffer condition `N⁺ ⊆ M⁰`: `P_{N⁺ γ} v_γ = E_γ v_γ - G_{nh} (X_{M⁺} L_{nh} (E_γ v_γ))`. -/
theorem diffPotential_eq_zeroExt_sub (aux : AuxProblem grid) {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) (v_γ : gamma grid mPlus → ℝ) {x : G}
    (hx : x ∈ nZero grid) :
    diffPotential aux mPlus v_γ x =
      zeroExtOn (gamma grid mPlus) v_γ x -
        aux.solve (fun y ↦ indicatorOn mPlus y *
          aux.op (zeroExtOn (gamma grid mPlus) v_γ) y) x := by
  have hv_bc : aux.homBC (zeroExtOn (gamma grid mPlus) v_γ) :=
    aux.homBC_of_eq_zero_outside_m0 _ fun y hy ↦
      zeroExtOn_of_notMem v_γ fun hyg ↦ hy (gamma_subset_m0 hnPlus hyg)
  exact solve_mMinus_op_eq_sub_on_nZero aux mPlus hv_bc hx

/-- Extension-invariance identity on `N⁺`: for *any* grid function `u : G → ℝ` whose trace on `γ`
is `v_γ`, `diffPotential aux mPlus v_γ` agrees on `N⁺` with
`u - G_{nh} (X_{M⁺} L_{nh} u)`. -/
theorem diffPotential_eq_sub_solve_on_nPlus (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (v_γ : gamma grid mPlus → ℝ) {u : G → ℝ}
    (hu_tr : traceOn (gamma grid mPlus) u = v_γ) {x : G} (hx : x ∈ nPlus grid mPlus) :
    diffPotential aux mPlus v_γ x =
      u x - aux.solve (fun y ↦ indicatorOn mPlus y * aux.op u y) x := by
  let w := zeroExtOn (nPlus grid mPlus) (traceOn (nPlus grid mPlus) u)
  let v₀ := zeroExtOn (gamma grid mPlus) v_γ
  have hw_bc : aux.homBC w :=
    aux.homBC_of_eq_zero_outside_m0 _ fun z hz ↦
      zeroExtOn_of_notMem _ fun hzn ↦ hz (hnPlus hzn)
  have hw_eq_v₀_on_nMinus : ∀ z ∈ nMinus grid mPlus, w z = v₀ z := fun z hznm ↦ by
    dsimp only [w, v₀]
    by_cases hznp : z ∈ nPlus grid mPlus
    · have hzg : z ∈ gamma grid mPlus := mem_gamma.mpr ⟨hznp, hznm⟩
      rw [zeroExtOn_of_mem _ hznp, traceOn_apply, zeroExtOn_of_mem _ hzg, ← hu_tr, traceOn_apply]
    · have hzg : z ∉ gamma grid mPlus := fun h ↦ hznp (gamma_subset_nPlus grid mPlus h)
      rw [zeroExtOn_of_notMem _ hznp, zeroExtOn_of_notMem _ hzg]
  have hrhs_minus :
      (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op v₀ y) =
        fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op w y := by
    ext y
    by_cases hym : y ∈ mMinus grid mPlus
    · rw [indicatorOn_of_mem hym, one_mul, one_mul,
        aux.op_local y (mMinus_subset_m0 grid mPlus hym) v₀ w fun z hzy ↦
          (hw_eq_v₀_on_nMinus z (mem_nMinus.mpr ⟨y, hym, hzy⟩)).symm]
    · rw [indicatorOn_of_notMem hym, zero_mul, zero_mul]
  have hrhs_plus :
      (fun y ↦ indicatorOn mPlus y * aux.op w y) =
        fun y ↦ indicatorOn mPlus y * aux.op u y := by
    ext y
    by_cases hyp : y ∈ mPlus
    · rw [indicatorOn_of_mem hyp, one_mul, one_mul,
        aux.op_local y (hmPlus hyp) w u fun z hzy ↦ by
          have hzn : z ∈ nPlus grid mPlus := mem_nPlus.mpr ⟨y, hyp, hzy⟩
          exact zeroExtOn_of_mem (traceOn (nPlus grid mPlus) u) hzn]
    · rw [indicatorOn_of_notMem hyp, zero_mul, zero_mul]
  have hxz : x ∈ nZero grid := nPlus_subset_nZero hmPlus hx
  rw [diffPotential_apply, hrhs_minus, solve_mMinus_op_eq_sub_on_nZero aux mPlus hw_bc hxz,
    hrhs_plus, show w x = u x from zeroExtOn_of_mem (traceOn (nPlus grid mPlus) u) hx]

/-- Discrete generalized Green's representation on `N⁺`: any grid function `u : G → ℝ` solving
`aux.op u x = f x` on `M⁺` coincides on all of `N⁺` with
`discreteGreen aux mPlus (traceOn (gamma grid mPlus) u) f`. -/
theorem discreteGreen_eq_on_nPlus (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    {u f : G → ℝ} (hu : ∀ x ∈ mPlus, aux.op u x = f x) {x : G}
    (hx : x ∈ nPlus grid mPlus) :
    discreteGreen aux mPlus (traceOn (gamma grid mPlus) u) f x = u x := by
  have hrhs : (fun y ↦ indicatorOn mPlus y * aux.op u y) =
      fun y ↦ indicatorOn mPlus y * f y := by
    ext y
    by_cases hyp : y ∈ mPlus
    · rw [indicatorOn_of_mem hyp, hu y hyp]
    · rw [indicatorOn_of_notMem hyp, zero_mul, zero_mul]
  rw [discreteGreen_apply, diffPotential_eq_sub_solve_on_nPlus aux hmPlus hnPlus _ rfl hx,
    hrhs, particularSol_apply, sub_add_cancel]

end PotentialsAndProjections

/-! ### 3. Boundary Equations with Projections (`thm:bep`, `thm:bep_reduced`, `prop:new_bep`) -/

section BoundaryEquationsWithProjections

variable {G : Type*} [DecidableEq G] {grid : StencilGrid G}

/-- Restriction of a boundary density `u_γ : gamma grid mPlus → ℝ` to the interior discrete
boundary `γ⁺ ⊆ γ`. -/
def gammaToGammaPlus (grid : StencilGrid G) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) : gammaPlus grid mPlus → ℝ :=
  fun x ↦ u_γ ⟨x.1, gammaPlus_subset_gamma grid mPlus x.2⟩

theorem gammaToGammaPlus_def (grid : StencilGrid G) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) :
    gammaToGammaPlus grid mPlus u_γ =
      fun x ↦ u_γ ⟨x.1, gammaPlus_subset_gamma grid mPlus x.2⟩ := by rfl

@[simp, grind =]
theorem gammaToGammaPlus_apply (grid : StencilGrid G) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) (x : gammaPlus grid mPlus) :
    gammaToGammaPlus grid mPlus u_γ x = u_γ ⟨x.1, gammaPlus_subset_gamma grid mPlus x.2⟩ := by rfl

@[simp]
theorem traceOn_gammaPlus_zeroExtOn_gamma (grid : StencilGrid G) (mPlus : Finset G)
    (u_γ : gamma grid mPlus → ℝ) :
    traceOn (gammaPlus grid mPlus) (zeroExtOn (gamma grid mPlus) u_γ) =
      gammaToGammaPlus grid mPlus u_γ := by
  ext x
  rw [traceOn_apply, gammaToGammaPlus_apply,
    zeroExtOn_of_mem u_γ (gammaPlus_subset_gamma grid mPlus x.2)]

/-- Equivalence between the boundary equations with projections
`u_γ - P_γ u_γ = Tr_γ (G_{nh} f)` on `γ` and existence of an interior solution `u` on `M⁺` with
boundary trace `Tr_γ u = u_γ`. -/
theorem bep_iff (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) :
    u_γ - projGamma aux mPlus u_γ =
        traceOn (gamma grid mPlus) (particularSol aux mPlus f) ↔
      ∃ u : G → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
        traceOn (gamma grid mPlus) u = u_γ := by
  refine ⟨fun hbep ↦ ⟨discreteGreen aux mPlus u_γ f,
      fun x hx ↦ op_discreteGreen_of_mem_mPlus aux hmPlus u_γ f hx, ?_⟩,
    fun ⟨u, hu_op, hu_tr⟩ ↦ ?_⟩
  · ext x
    have hx_eq := congr_fun hbep x
    simp only [Pi.sub_apply, projGamma_apply, traceOn_apply] at hx_eq ⊢
    rw [discreteGreen_apply]; linarith
  · ext x
    simp only [Pi.sub_apply, projGamma_apply, traceOn_apply]
    have hgreen := discreteGreen_eq_on_nPlus aux hmPlus hnPlus hu_op
      (gamma_subset_nPlus grid mPlus x.2)
    rw [hu_tr, discreteGreen_apply] at hgreen
    have hu_x : u_γ x = u x.1 := by rw [← hu_tr, traceOn_apply]
    linarith

/-- Every solution of the interior discrete equation on `M⁺` with full boundary trace `u_γ` on `γ`
satisfies the reduced boundary equations with projections on `γ⁺`. -/
theorem reduced_bep_of_exists_sol (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    {u_γ : gamma grid mPlus → ℝ} {f : G → ℝ}
    (hsol : ∃ u : G → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
      traceOn (gamma grid mPlus) u = u_γ) :
    gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
      traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f) := by
  have hbep := (bep_iff aux hmPlus hnPlus u_γ f).mpr hsol
  ext x
  have hx := congr_fun hbep ⟨x.1, gammaPlus_subset_gamma grid mPlus x.2⟩
  simpa [Pi.sub_apply] using hx

/-- Unconditional equivalence of the reduced boundary equations with projections
`u_{γ⁺} - P_{γ⁺} u_γ = Tr_{γ⁺} (G_{nh} f)` on `γ⁺` with existence of a solution `u` to the coupled
interior/exterior auxiliary system matching `u_γ` on `γ⁺`. -/
theorem bep_reduced_iff (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) :
    gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
        traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f) ↔
      ∃ u : G → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
        (∀ x ∈ mMinus grid mPlus, aux.op u x = aux.op (zeroExtOn (gamma grid mPlus) u_γ) x) ∧
        aux.homBC u ∧
        traceOn (gammaPlus grid mPlus) u = gammaToGammaPlus grid mPlus u_γ := by
  refine ⟨fun hred ↦ ⟨discreteGreen aux mPlus u_γ f,
      fun x hx ↦ op_discreteGreen_of_mem_mPlus aux hmPlus u_γ f hx,
      fun x hx ↦ op_discreteGreen_of_mem_mMinus aux mPlus u_γ f hx,
      homBC_discreteGreen aux mPlus u_γ f, ?_⟩,
    fun ⟨u, hu_plus, hu_minus, hu_bc, hu_tr⟩ ↦ ?_⟩
  · ext x
    have hx := congr_fun hred x
    simp only [Pi.sub_apply, gammaToGammaPlus_apply, projGammaPlus_apply, traceOn_apply,
      discreteGreen_apply] at hx ⊢
    linarith
  · let q : G → ℝ := fun x ↦
      if x ∈ mPlus then f x else aux.op (zeroExtOn (gamma grid mPlus) u_γ) x
    have hu_sol : aux.IsSolution q u := ⟨fun x hx ↦ by
      by_cases hxp : x ∈ mPlus
      · simp [q, hxp, hu_plus x hxp]
      · simp [q, hxp, hu_minus x (mem_mMinus.mpr ⟨hx, hxp⟩)], hu_bc⟩
    have hg_sol : aux.IsSolution q (discreteGreen aux mPlus u_γ f) := ⟨fun x hx ↦ by
      by_cases hxp : x ∈ mPlus
      · simp [q, hxp, op_discreteGreen_of_mem_mPlus aux hmPlus u_γ f hxp]
      · simp [q, hxp, op_discreteGreen_of_mem_mMinus aux mPlus u_γ f (mem_mMinus.mpr ⟨hx, hxp⟩)],
      homBC_discreteGreen aux mPlus u_γ f⟩
    ext x
    have hx_n0 : x.1 ∈ grid.m0.biUnion grid.stencil := by
      rw [← nZero_def]
      exact nPlus_subset_nZero hmPlus
        (mPlus_subset_nPlus hmPlus (gammaPlus_subset_mPlus grid mPlus x.2))
    have heq := aux.eq_on_nZero_of_isSolution hu_sol hg_sol x.1 hx_n0
    have htr := congr_fun hu_tr x
    simp only [Pi.sub_apply, gammaToGammaPlus_apply, projGammaPlus_apply, traceOn_apply,
      discreteGreen_apply] at htr heq ⊢
    linarith

/-- Full-trace reduced BEP equivalence under injectivity of the exterior-to-interior boundary
projection `v_{γ⁻} ↦ P_{γ⁺} (Tr_γ (E_{γ⁻} v_{γ⁻}))`. -/
theorem bep_reduced_full_iff (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (hinj : Function.Injective (fun v_gm : gammaMinus grid mPlus → ℝ ↦
      projGammaPlus aux mPlus
        (traceOn (gamma grid mPlus) (zeroExtOn (gammaMinus grid mPlus) v_gm))))
    (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) :
    gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
        traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f) ↔
      ∃ u : G → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
        traceOn (gamma grid mPlus) u = u_γ := by
  refine ⟨fun hred ↦ ?_, reduced_bep_of_exists_sol aux hmPlus hnPlus⟩
  let u := discreteGreen aux mPlus u_γ f
  have hu_op : ∀ x ∈ mPlus, aux.op u x = f x :=
    fun x hx ↦ op_discreteGreen_of_mem_mPlus aux hmPlus u_γ f hx
  let u'_γ := traceOn (gamma grid mPlus) u
  have hred' : gammaToGammaPlus grid mPlus u'_γ - projGammaPlus aux mPlus u'_γ =
      traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f) :=
    reduced_bep_of_exists_sol aux hmPlus hnPlus ⟨u, hu_op, rfl⟩
  have hgp_eq : gammaToGammaPlus grid mPlus u_γ = gammaToGammaPlus grid mPlus u'_γ := by
    ext x
    have hx := congr_fun hred x
    simp only [Pi.sub_apply, gammaToGammaPlus_apply, projGammaPlus_apply, traceOn_apply,
      u'_γ, u, discreteGreen_apply] at hx ⊢
    linarith
  let δ_gm : gammaMinus grid mPlus → ℝ :=
    fun x ↦ (u_γ - u'_γ) ⟨x.1, gammaMinus_subset_gamma grid mPlus x.2⟩
  have hδ_eq : u_γ - u'_γ =
      traceOn (gamma grid mPlus) (zeroExtOn (gammaMinus grid mPlus) δ_gm) := by
    ext x
    have hx_union : x.1 ∈ gammaPlus grid mPlus ∪ gammaMinus grid mPlus := by
      rw [← gamma_eq_gammaPlus_union_gammaMinus hnPlus]; exact x.2
    rcases Finset.mem_union.mp hx_union with hxgp | hxgm
    · have hnot : x.1 ∉ gammaMinus grid mPlus :=
        Finset.disjoint_left.mp (gammaPlus_disjoint_gammaMinus grid mPlus) hxgp
      have h0 := congr_fun hgp_eq ⟨x.1, hxgp⟩
      simp only [gammaToGammaPlus_apply] at h0
      rw [Pi.sub_apply, traceOn_apply, zeroExtOn_of_notMem _ hnot, h0, sub_self]
    · rw [traceOn_apply, zeroExtOn_of_mem _ hxgm]
  have hproj_zero :
      projGammaPlus aux mPlus
        (traceOn (gamma grid mPlus) (zeroExtOn (gammaMinus grid mPlus) δ_gm)) =
      projGammaPlus aux mPlus
        (traceOn (gamma grid mPlus) (zeroExtOn (gammaMinus grid mPlus) 0)) := by
    ext x
    have hx_n0 : x.1 ∈ nZero grid :=
      nPlus_subset_nZero hmPlus
        (mPlus_subset_nPlus hmPlus (gammaPlus_subset_mPlus grid mPlus x.2))
    rw [← hδ_eq, projGammaPlus_apply, diffPotential_eq_diffPotentialOn,
      diffPotentialOn_sub_on_nZero aux mPlus _ _ _ hx_n0, zeroExtOn_zero, traceOn_zero,
      projGammaPlus_apply, diffPotential_eq_diffPotentialOn,
      diffPotentialOn_zero_on_nZero aux mPlus _ hx_n0]
    have h1 := congr_fun hred x
    have h2 := congr_fun hred' x
    have h3 := congr_fun hgp_eq x
    simp only [Pi.sub_apply, projGammaPlus_apply, diffPotential_eq_diffPotentialOn] at h1 h2
    linarith
  have hδ0 : δ_gm = 0 := hinj hproj_zero
  have hu_tr : u'_γ = u_γ := by
    symm; apply sub_eq_zero.mp
    rw [hδ_eq, hδ0, zeroExtOn_zero, traceOn_zero]
  exact ⟨u, hu_op, hu_tr⟩

/-- Uniqueness of the homogeneous exterior Dirichlet auxiliary problem on `M⁻`: any grid function
`w` vanishing on `M⁺`, satisfying `aux.op w = 0` on `M⁻`, and satisfying `aux.homBC w` vanishes on
`γ⁻`. -/
def ExteriorUnique (aux : AuxProblem grid) (mPlus : Finset G) : Prop :=
  ∀ w : G → ℝ, (∀ x ∈ mMinus grid mPlus, aux.op w x = 0) →
    (∀ x ∈ mPlus, w x = 0) → aux.homBC w →
    ∀ x ∈ gammaMinus grid mPlus, w x = 0

theorem exteriorUnique_iff (aux : AuxProblem grid) (mPlus : Finset G) :
    ExteriorUnique aux mPlus ↔
      ∀ w : G → ℝ, (∀ x ∈ mMinus grid mPlus, aux.op w x = 0) →
        (∀ x ∈ mPlus, w x = 0) → aux.homBC w →
        ∀ x ∈ gammaMinus grid mPlus, w x = 0 := by rfl

/-- Full-trace reduced BEP equivalence under exterior Dirichlet uniqueness `ExteriorUnique`
(applicable in arbitrary dimension even when `|γ⁻| > |γ⁺|`). -/
theorem bep_reduced_exteriorUnique_iff (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (hext : ExteriorUnique aux mPlus) (u_γ : gamma grid mPlus → ℝ) (f : G → ℝ) :
    gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
        traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f) ↔
      ∃ u : G → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
        traceOn (gamma grid mPlus) u = u_γ := by
  refine ⟨fun hred ↦ ?_, reduced_bep_of_exists_sol aux hmPlus hnPlus⟩
  let v₀ := zeroExtOn (gamma grid mPlus) u_γ
  let w := aux.solve (fun y ↦ indicatorOn mPlus y * (aux.op v₀ y - f y))
  have hgreen_eq : ∀ z ∈ nZero grid, discreteGreen aux mPlus u_γ f z = v₀ z - w z := fun z hz ↦ by
    have hrhs : (fun y ↦ indicatorOn mPlus y * (aux.op v₀ y - f y)) =
        (fun y ↦ indicatorOn mPlus y * aux.op v₀ y) -
          (fun y ↦ indicatorOn mPlus y * f y) := by
      ext y; simp [mul_sub]
    have hw_sub : w z =
        aux.solve (fun y ↦ indicatorOn mPlus y * aux.op v₀ y) z -
          aux.solve (fun y ↦ indicatorOn mPlus y * f y) z := by
      dsimp only [w]; rw [hrhs, solve_sub_on_nZero aux _ _ hz]
    rw [discreteGreen_apply, diffPotential_eq_zeroExt_sub aux hnPlus u_γ hz,
      particularSol_apply, hw_sub]
    dsimp only [v₀]; ring
  have hw_gp : ∀ z ∈ gammaPlus grid mPlus, w z = 0 := fun z hz ↦ by
    have hzn0 : z ∈ nZero grid :=
      nPlus_subset_nZero hmPlus (gamma_subset_nPlus grid mPlus (gammaPlus_subset_gamma _ _ hz))
    have h1 := hgreen_eq z hzn0
    have h2 := congr_fun hred ⟨z, hz⟩
    simp only [Pi.sub_apply, gammaToGammaPlus_apply, projGammaPlus_apply, traceOn_apply,
      discreteGreen_apply] at h1 h2
    have hv₀_z : v₀ z = u_γ ⟨z, gammaPlus_subset_gamma grid mPlus hz⟩ :=
      zeroExtOn_of_mem u_γ (gammaPlus_subset_gamma grid mPlus hz)
    linarith
  let w_ext : G → ℝ := fun z ↦ if z ∈ mPlus then 0 else w z
  have hw_ext_op : ∀ y ∈ mMinus grid mPlus, aux.op w_ext y = 0 := fun y hym ↦ by
    have hloc : aux.op w_ext y = aux.op w y :=
      aux.op_local y (mMinus_subset_m0 grid mPlus hym) w_ext w fun z hzy ↦ by
        dsimp only [w_ext]
        by_cases hzp : z ∈ mPlus
        · have hzgp : z ∈ gammaPlus grid mPlus := by
            rw [← nMinus_inter_mPlus_eq_gammaPlus hmPlus]
            exact Finset.mem_inter.mpr ⟨mem_nMinus.mpr ⟨y, hym, hzy⟩, hzp⟩
          simp [hzp, hw_gp z hzgp]
        · simp [hzp]
    have hw_op : aux.op w y = 0 := by
      dsimp only [w]
      rw [aux.op_solve _ y (mMinus_subset_m0 grid mPlus hym),
        indicatorOn_of_notMem (mem_mMinus.mp hym).2, zero_mul]
    rw [hloc, hw_op]
  have hw_ext_bc : aux.homBC w_ext := by
    have hdiff : aux.homBC (w - w_ext) :=
      aux.homBC_of_eq_zero_outside_m0 _ fun z hz ↦ by
        have hzp : z ∉ mPlus := fun h ↦ hz (hmPlus h)
        simp [w_ext, hzp]
    have heq : w_ext = w - (w - w_ext) := by ext z; simp
    rw [heq]; exact homBC_sub aux (aux.homBC_solve _) hdiff
  have hw_gm : ∀ z ∈ gammaMinus grid mPlus, w z = 0 := fun z hz ↦ by
    have h0 := hext w_ext hw_ext_op (fun y hy ↦ by simp [w_ext, hy]) hw_ext_bc z hz
    have hzp : z ∉ mPlus := (mem_mMinus.mp (gammaMinus_subset_mMinus grid mPlus hz)).2
    simpa [w_ext, hzp] using h0
  refine ⟨discreteGreen aux mPlus u_γ f,
    fun x hx ↦ op_discreteGreen_of_mem_mPlus aux hmPlus u_γ f hx, ?_⟩
  ext x
  have hxn0 : x.1 ∈ nZero grid := nPlus_subset_nZero hmPlus (gamma_subset_nPlus grid mPlus x.2)
  rw [traceOn_apply, hgreen_eq x.1 hxn0]
  have hv₀_x : v₀ x.1 = u_γ x := zeroExtOn_coe (gamma grid mPlus) u_γ x
  have hx_union : x.1 ∈ gammaPlus grid mPlus ∪ gammaMinus grid mPlus := by
    rw [← gamma_eq_gammaPlus_union_gammaMinus hnPlus]; exact x.2
  rcases Finset.mem_union.mp hx_union with hxgp | hxgm
  · rw [hv₀_x, hw_gp x.1 hxgp, sub_zero]
  · rw [hv₀_x, hw_gm x.1 hxgm, sub_zero]

/-- Restriction of an augmented density `u_ζ : zetaPoints grid mPlus S → ℝ` to `ζ⁺ ⊆ ζ`. -/
def zetaToZetaPlus (grid : StencilGrid G) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) : zetaPlus grid mPlus S → ℝ :=
  fun x ↦ u_ζ ⟨x.1, (mem_zetaPlus.mp x.2).2⟩

theorem zetaToZetaPlus_def (grid : StencilGrid G) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) :
    zetaToZetaPlus grid mPlus S u_ζ = fun x ↦ u_ζ ⟨x.1, (mem_zetaPlus.mp x.2).2⟩ := by rfl

@[simp, grind =]
theorem zetaToZetaPlus_apply (grid : StencilGrid G) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (x : zetaPlus grid mPlus S) :
    zetaToZetaPlus grid mPlus S u_ζ x = u_ζ ⟨x.1, (mem_zetaPlus.mp x.2).2⟩ := by rfl

/-- Restriction of an augmented density `u_ζ : zetaPoints grid mPlus S → ℝ` to `γ ⊆ ζ`. -/
def zetaToGamma (grid : StencilGrid G) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) : gamma grid mPlus → ℝ :=
  fun x ↦ u_ζ ⟨x.1, mem_zetaPoints.mpr (Or.inl x.2)⟩

theorem zetaToGamma_def (grid : StencilGrid G) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) :
    zetaToGamma grid mPlus S u_ζ = fun x ↦ u_ζ ⟨x.1, mem_zetaPoints.mpr (Or.inl x.2)⟩ := by rfl

@[simp, grind =]
theorem zetaToGamma_apply (grid : StencilGrid G) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (x : gamma grid mPlus) :
    zetaToGamma grid mPlus S u_ζ x = u_ζ ⟨x.1, mem_zetaPoints.mpr (Or.inl x.2)⟩ := by rfl

/-- Difference potential of any density supported on `ω` vanishes identically on `N⁰`. -/
theorem diffPotentialOn_omegaPoints_eq_zero (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (v_ω : omegaPoints grid mPlus S → ℝ)
    {x : G} (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus (omegaPoints grid mPlus S) v_ω x = 0 := by
  rw [nZero_def] at hx
  refine aux.solve_eq_zero_on_nZero_of_eq_zero (fun y hy ↦ ?_) x hx
  by_cases hym : y ∈ mMinus grid mPlus
  · rw [indicatorOn_of_mem hym, one_mul,
      aux.op_local y hy _ 0 (fun z hzy ↦ ?_), op_zero]
    exact zeroExtOn_of_notMem v_ω
      (Finset.disjoint_right.mp (omegaPoints_disjoint_nMinus hmPlus S)
        (mem_nMinus.mpr ⟨y, hym, hzy⟩))
  · rw [indicatorOn_of_notMem hym, zero_mul]

/-- Difference potential of any density supported on `η` equals its zero extension on `N⁰`. -/
theorem diffPotentialOn_etaPoints_eq_zeroExt (aux : AuxProblem grid) (mPlus S : Finset G)
    (v_η : etaPoints grid mPlus S → ℝ) {x : G} (hx : x ∈ nZero grid) :
    diffPotentialOn aux mPlus (etaPoints grid mPlus S) v_η x =
      zeroExtOn (etaPoints grid mPlus S) v_η x := by
  rw [nZero_def] at hx
  have hv_bc : aux.homBC (zeroExtOn (etaPoints grid mPlus S) v_η) :=
    aux.homBC_of_eq_zero_outside_m0 _ fun y hy ↦
      zeroExtOn_of_notMem v_η fun hye ↦
        hy (mMinus_subset_m0 grid mPlus (mem_etaPoints.mp hye).1)
  refine aux.eq_on_nZero_of_isSolution (aux.isSolution_solve _) ⟨fun y hy ↦ ?_, hv_bc⟩ x hx
  by_cases hym : y ∈ mMinus grid mPlus
  · rw [indicatorOn_of_mem hym, one_mul]
  · have hyp : y ∈ mPlus := by
      by_contra hnp; exact hym (mem_mMinus.mpr ⟨hy, hnp⟩)
    rw [indicatorOn_of_notMem hym, zero_mul,
      aux.op_local y hy _ 0 (fun z hzy ↦ ?_), op_zero]
    exact zeroExtOn_of_notMem v_η
      (Finset.disjoint_right.mp (etaPoints_disjoint_nPlus grid mPlus S)
        (mem_nPlus.mpr ⟨y, hyp, hzy⟩))

private lemma zeroExtOn_zeta_trace_sub {mPlus S T : Finset G}
    (hsub : T ⊆ zetaPoints grid mPlus S) (v : T → ℝ) :
    zeroExtOn (zetaPoints grid mPlus S)
      (traceOn (zetaPoints grid mPlus S) (zeroExtOn T v)) = zeroExtOn T v := by
  ext z
  by_cases hzt : z ∈ T
  · rw [zeroExtOn_of_mem _ (hsub hzt), traceOn_apply, zeroExtOn_of_mem v hzt]
  · by_cases hzz : z ∈ zetaPoints grid mPlus S
    · rw [zeroExtOn_of_mem _ hzz, traceOn_apply, zeroExtOn_of_notMem v hzt]
    · rw [zeroExtOn_of_notMem _ hzz, zeroExtOn_of_notMem v hzt]

/-- Augmented projection `P_{ζ⁺}` vanishes on densities zero-extended from `ω`. -/
theorem projZetaPlus_zeroExt_omegaPoints_eq_zero (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (v_ω : omegaPoints grid mPlus S → ℝ) :
    projZetaPlus aux mPlus S
      (traceOn (zetaPoints grid mPlus S) (zeroExtOn (omegaPoints grid mPlus S) v_ω)) = 0 := by
  have hsub : omegaPoints grid mPlus S ⊆ zetaPoints grid mPlus S :=
    fun _ hz ↦ mem_zetaPoints.mpr (Or.inr (Or.inr hz))
  ext x
  have hxn0 : x.1 ∈ nZero grid :=
    nPlus_subset_nZero hmPlus (mPlus_subset_nPlus hmPlus (mem_zetaPlus.mp x.2).1)
  rw [projZetaPlus_apply, diffPotentialOn_apply, zeroExtOn_zeta_trace_sub hsub,
    ← diffPotentialOn_apply, diffPotentialOn_omegaPoints_eq_zero aux hmPlus S v_ω hxn0,
    Pi.zero_apply]

/-- Augmented projection `P_{ζ⁺}` vanishes on densities zero-extended from `η`. -/
theorem projZetaPlus_zeroExt_etaPoints_eq_zero (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (v_η : etaPoints grid mPlus S → ℝ) :
    projZetaPlus aux mPlus S
      (traceOn (zetaPoints grid mPlus S) (zeroExtOn (etaPoints grid mPlus S) v_η)) = 0 := by
  have hsub : etaPoints grid mPlus S ⊆ zetaPoints grid mPlus S :=
    fun _ hz ↦ mem_zetaPoints.mpr (Or.inr (Or.inl hz))
  ext x
  have hxp : x.1 ∈ mPlus := (mem_zetaPlus.mp x.2).1
  have hxn0 : x.1 ∈ nZero grid := nPlus_subset_nZero hmPlus (mPlus_subset_nPlus hmPlus hxp)
  have hxne : x.1 ∉ etaPoints grid mPlus S := fun hxe ↦
    (mem_mMinus.mp (mem_etaPoints.mp hxe).1).2 hxp
  rw [projZetaPlus_apply, diffPotentialOn_apply, zeroExtOn_zeta_trace_sub hsub,
    ← diffPotentialOn_apply, diffPotentialOn_etaPoints_eq_zeroExt aux mPlus S v_η hxn0,
    zeroExtOn_of_notMem v_η hxne, Pi.zero_apply]

/-- Because `P_{ζ⁺}` annihilates both `η`- and `ω`-components, `projZetaPlus aux mPlus S u_ζ`
depends only on the `γ`-restriction `zetaToGamma grid mPlus S u_ζ`. -/
theorem projZetaPlus_eq_traceOn_diffPotential (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (u_ζ : zetaPoints grid mPlus S → ℝ) :
    projZetaPlus aux mPlus S u_ζ =
      traceOn (zetaPlus grid mPlus S)
        (diffPotential aux mPlus (zetaToGamma grid mPlus S u_ζ)) := by
  let u_γ := zetaToGamma grid mPlus S u_ζ
  let u_η : etaPoints grid mPlus S → ℝ :=
    fun z ↦ u_ζ ⟨z.1, mem_zetaPoints.mpr (Or.inr (Or.inl z.2))⟩
  let u_ω : omegaPoints grid mPlus S → ℝ :=
    fun z ↦ u_ζ ⟨z.1, mem_zetaPoints.mpr (Or.inr (Or.inr z.2))⟩
  have hdecomp : u_ζ =
      traceOn (zetaPoints grid mPlus S) (zeroExtOn (gamma grid mPlus) u_γ) +
      traceOn (zetaPoints grid mPlus S) (zeroExtOn (etaPoints grid mPlus S) u_η) +
      traceOn (zetaPoints grid mPlus S) (zeroExtOn (omegaPoints grid mPlus S) u_ω) := by
    ext z
    rw [Pi.add_apply, Pi.add_apply, traceOn_apply, traceOn_apply, traceOn_apply]
    rcases mem_zetaPoints.mp z.2 with hzg | hze | hzo
    · have hne : z.1 ∉ etaPoints grid mPlus S :=
        Finset.disjoint_right.mp (etaPoints_disjoint_gamma grid mPlus S) hzg
      have hno : z.1 ∉ omegaPoints grid mPlus S :=
        Finset.disjoint_right.mp (omegaPoints_disjoint_gamma grid mPlus S) hzg
      rw [zeroExtOn_of_mem _ hzg, zeroExtOn_of_notMem _ hne, zeroExtOn_of_notMem _ hno,
        add_zero, add_zero]; rfl
    · have hng : z.1 ∉ gamma grid mPlus :=
        Finset.disjoint_left.mp (etaPoints_disjoint_gamma grid mPlus S) hze
      have hno : z.1 ∉ omegaPoints grid mPlus S :=
        Finset.disjoint_left.mp (etaPoints_disjoint_omegaPoints grid mPlus S) hze
      rw [zeroExtOn_of_notMem _ hng, zeroExtOn_of_mem _ hze, zeroExtOn_of_notMem _ hno,
        zero_add, add_zero]
    · have hng : z.1 ∉ gamma grid mPlus :=
        Finset.disjoint_left.mp (omegaPoints_disjoint_gamma grid mPlus S) hzo
      have hne : z.1 ∉ etaPoints grid mPlus S :=
        Finset.disjoint_right.mp (etaPoints_disjoint_omegaPoints grid mPlus S) hzo
      rw [zeroExtOn_of_notMem _ hng, zeroExtOn_of_notMem _ hne, zeroExtOn_of_mem _ hzo,
        zero_add, zero_add]
  ext x
  have hxn0 : x.1 ∈ nZero grid :=
    nPlus_subset_nZero hmPlus (mPlus_subset_nPlus hmPlus (mem_zetaPlus.mp x.2).1)
  have hsub_g : gamma grid mPlus ⊆ zetaPoints grid mPlus S :=
    fun _ hz ↦ mem_zetaPoints.mpr (Or.inl hz)
  have heta0 := congr_fun (projZetaPlus_zeroExt_etaPoints_eq_zero aux hmPlus S u_η) x
  have homega0 := congr_fun (projZetaPlus_zeroExt_omegaPoints_eq_zero aux hmPlus S u_ω) x
  simp only [projZetaPlus_apply, Pi.zero_apply] at heta0 homega0
  conv_lhs =>
    rw [projZetaPlus_apply, hdecomp,
      diffPotentialOn_add_on_nZero aux mPlus _ _ _ hxn0,
      diffPotentialOn_add_on_nZero aux mPlus _ _ _ hxn0,
      heta0, homega0, add_zero, add_zero, diffPotentialOn_apply,
      zeroExtOn_zeta_trace_sub hsub_g, ← diffPotential_apply]
  rw [traceOn_apply]

/-- Augmented boundary equations equivalence: the augmented BEP
`u_{ζ⁺} - P_{ζ⁺} u_ζ = Tr_{ζ⁺} (G_{nh} f)` holds if and only if the `γ`-component satisfies the
reduced BEP on `γ⁺` and the `ω`-component equals the interior Green's reconstruction
`discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) f` on `ω`. -/
theorem new_bep_iff (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (f : G → ℝ) :
    zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
        traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f) ↔
      (gammaToGammaPlus grid mPlus (zetaToGamma grid mPlus S u_ζ) -
          projGammaPlus aux mPlus (zetaToGamma grid mPlus S u_ζ) =
        traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f)) ∧
      (∀ x (hx : x ∈ omegaPoints grid mPlus S),
        u_ζ ⟨x, mem_zetaPoints.mpr (Or.inr (Or.inr hx))⟩ =
          discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) f x) := by
  rw [projZetaPlus_eq_traceOn_diffPotential aux hmPlus S u_ζ]
  refine ⟨fun hnew ↦ ⟨?_, ?_⟩, fun ⟨hred, homega⟩ ↦ ?_⟩
  · ext x
    have hxz : x.1 ∈ zetaPlus grid mPlus S := by
      rw [zetaPlus_eq]; exact Finset.mem_union_left _ x.2
    have hx := congr_fun hnew ⟨x.1, hxz⟩
    simp only [Pi.sub_apply, zetaToZetaPlus_apply, traceOn_apply, gammaToGammaPlus_apply,
      zetaToGamma_apply, projGammaPlus_apply] at hx ⊢
    exact hx
  · intro x hx
    have hxz : x ∈ zetaPlus grid mPlus S := by
      rw [zetaPlus_eq]; exact Finset.mem_union_right _ hx
    have h1 := congr_fun hnew ⟨x, hxz⟩
    simp only [Pi.sub_apply, zetaToZetaPlus_apply, traceOn_apply, discreteGreen_apply] at h1 ⊢
    linarith
  · ext x
    have hxu : x.1 ∈ gammaPlus grid mPlus ∪ omegaPoints grid mPlus S := by
      rw [← zetaPlus_eq]; exact x.2
    rcases Finset.mem_union.mp hxu with hxgp | hxo
    · have h1 := congr_fun hred ⟨x.1, hxgp⟩
      simp only [Pi.sub_apply, gammaToGammaPlus_apply, zetaToGamma_apply, projGammaPlus_apply,
        traceOn_apply, zetaToZetaPlus_apply] at h1 ⊢
      exact h1
    · have h1 := homega x.1 hxo
      simp only [Pi.sub_apply, zetaToZetaPlus_apply, traceOn_apply, discreteGreen_apply] at h1 ⊢
      linarith

/-- Full-solution characterization of the augmented BEP under `ExteriorUnique`: `u_ζ` satisfies
`u_{ζ⁺} - P_{ζ⁺} u_ζ = Tr_{ζ⁺} (G_{nh} f)` iff `zetaToGamma u_ζ` is the `γ`-trace of an interior
solution `u` on `M⁺` and `u_ζ` agrees with that solution (`discreteGreen`) on `ω`. -/
theorem new_bep_exists_sol_iff (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (hext : ExteriorUnique aux mPlus) (S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (f : G → ℝ) :
    zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
        traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f) ↔
      (∃ u : G → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
        traceOn (gamma grid mPlus) u = zetaToGamma grid mPlus S u_ζ) ∧
      (∀ x (hx : x ∈ omegaPoints grid mPlus S),
        u_ζ ⟨x, mem_zetaPoints.mpr (Or.inr (Or.inr hx))⟩ =
          discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) f x) := by
  rw [new_bep_iff aux hmPlus S u_ζ f,
    bep_reduced_exteriorUnique_iff aux hmPlus hnPlus hext (zetaToGamma grid mPlus S u_ζ) f]

end BoundaryEquationsWithProjections

/-! ### 4. Unit-Density Projection Matrices and Local-Basis DPM Reconstruction (`alg:local_dpm`) -/

section Reconstruction

variable {G : Type*} [DecidableEq G] {grid : StencilGrid G}

/-- Matrix representation of `P_γ` (`|γ| × |γ|`) assembled column-by-column from unit densities on
`γ` (`schemes.tex:144-155`, ). -/
def projGammaMatrix (aux : AuxProblem grid) (mPlus : Finset G) :
    Matrix (gamma grid mPlus) (gamma grid mPlus) ℝ :=
  Matrix.of fun i j ↦
    diffPotential aux mPlus (unitDensityOn (gamma grid mPlus) j) i.1

theorem projGammaMatrix_def (aux : AuxProblem grid) (mPlus : Finset G) :
    projGammaMatrix aux mPlus =
      Matrix.of fun i j ↦
        diffPotential aux mPlus (unitDensityOn (gamma grid mPlus) j) i.1 := by rfl

@[simp, grind =]
theorem projGammaMatrix_apply (aux : AuxProblem grid) (mPlus : Finset G)
    (i j : gamma grid mPlus) :
    projGammaMatrix aux mPlus i j =
      diffPotential aux mPlus (unitDensityOn (gamma grid mPlus) j) i.1 := by rfl

/-- Matrix-vector action of `projGammaMatrix` reproduces `projGamma`. -/
theorem projGammaMatrix_mulVec (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (u_γ : gamma grid mPlus → ℝ) :
    projGammaMatrix aux mPlus *ᵥ u_γ = projGamma aux mPlus u_γ := by
  ext i
  have hin0 : i.1 ∈ nZero grid :=
    nPlus_subset_nZero hmPlus (gamma_subset_nPlus grid mPlus i.2)
  rw [projGamma_apply, diffPotential_eq_sum_unitDensityOn aux mPlus u_γ hin0,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [projGammaMatrix_apply, mul_comm]

/-- Matrix representation of `P_{ζ⁺}` assembled column-by-column from unit densities on `ζ`
(`schemes.tex:984-1000`, ). -/
def projZetaPlusMatrix (aux : AuxProblem grid) (mPlus S : Finset G) :
    Matrix (zetaPlus grid mPlus S) (zetaPoints grid mPlus S) ℝ :=
  Matrix.of fun i j ↦
    diffPotentialOn aux mPlus (zetaPoints grid mPlus S)
      (unitDensityOn (zetaPoints grid mPlus S) j) i.1

theorem projZetaPlusMatrix_def (aux : AuxProblem grid) (mPlus S : Finset G) :
    projZetaPlusMatrix aux mPlus S =
      Matrix.of fun i j ↦
        diffPotentialOn aux mPlus (zetaPoints grid mPlus S)
          (unitDensityOn (zetaPoints grid mPlus S) j) i.1 := by rfl

@[simp, grind =]
theorem projZetaPlusMatrix_apply (aux : AuxProblem grid) (mPlus S : Finset G)
    (i : zetaPlus grid mPlus S) (j : zetaPoints grid mPlus S) :
    projZetaPlusMatrix aux mPlus S i j =
      diffPotentialOn aux mPlus (zetaPoints grid mPlus S)
        (unitDensityOn (zetaPoints grid mPlus S) j) i.1 := by rfl

/-- Matrix-vector action of `projZetaPlusMatrix` reproduces `projZetaPlus`. -/
theorem projZetaPlusMatrix_mulVec (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (u_ζ : zetaPoints grid mPlus S → ℝ) :
    projZetaPlusMatrix aux mPlus S *ᵥ u_ζ = projZetaPlus aux mPlus S u_ζ := by
  ext i
  have hin0 : i.1 ∈ nZero grid :=
    nPlus_subset_nZero hmPlus (mPlus_subset_nPlus hmPlus (mem_zetaPlus.mp i.2).1)
  rw [projZetaPlus_apply]
  conv_rhs => rw [← sum_smul_unitDensityOn (zetaPoints grid mPlus S) u_ζ]
  rw [diffPotentialOn_sum_on_nZero Finset.univ aux mPlus (zetaPoints grid mPlus S) _ hin0,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [projZetaPlusMatrix_apply,
    diffPotentialOn_smul_on_nZero aux mPlus (zetaPoints grid mPlus S) (u_ζ j) _ hin0, mul_comm]

/-- Columns of `projZetaPlusMatrix` indexed by `η` vanish identically (`0` block of `(2.22)`). -/
theorem projZetaPlusMatrix_col_eta_eq_zero (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (i : zetaPlus grid mPlus S)
    (j : zetaPoints grid mPlus S) (hj : j.1 ∈ etaPoints grid mPlus S) :
    projZetaPlusMatrix aux mPlus S i j = 0 := by
  have heq : unitDensityOn (zetaPoints grid mPlus S) j =
      traceOn (zetaPoints grid mPlus S)
        (zeroExtOn (etaPoints grid mPlus S)
          (unitDensityOn (etaPoints grid mPlus S) ⟨j.1, hj⟩)) := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      rw [unitDensityOn_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, traceOn_apply,
        zeroExtOn_of_mem _ hj, unitDensityOn_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hkval : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      rw [unitDensityOn_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, traceOn_apply]
      by_cases hke : k.1 ∈ etaPoints grid mPlus S
      · rw [zeroExtOn_of_mem _ hke, unitDensityOn_apply]
        symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) hkval
      · rw [zeroExtOn_of_notMem _ hke]
  rw [projZetaPlusMatrix_apply, heq, ← projZetaPlus_apply,
    projZetaPlus_zeroExt_etaPoints_eq_zero aux hmPlus S _, Pi.zero_apply]

/-- Columns of `projZetaPlusMatrix` indexed by `ω` vanish identically. -/
theorem projZetaPlusMatrix_col_omega_eq_zero (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) (i : zetaPlus grid mPlus S)
    (j : zetaPoints grid mPlus S) (hj : j.1 ∈ omegaPoints grid mPlus S) :
    projZetaPlusMatrix aux mPlus S i j = 0 := by
  have heq : unitDensityOn (zetaPoints grid mPlus S) j =
      traceOn (zetaPoints grid mPlus S)
        (zeroExtOn (omegaPoints grid mPlus S)
          (unitDensityOn (omegaPoints grid mPlus S) ⟨j.1, hj⟩)) := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      rw [unitDensityOn_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, traceOn_apply,
        zeroExtOn_of_mem _ hj, unitDensityOn_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hkval : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      rw [unitDensityOn_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, traceOn_apply]
      by_cases hko : k.1 ∈ omegaPoints grid mPlus S
      · rw [zeroExtOn_of_mem _ hko, unitDensityOn_apply]
        symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) hkval
      · rw [zeroExtOn_of_notMem _ hko]
  rw [projZetaPlusMatrix_apply, heq, ← projZetaPlus_apply,
    projZetaPlus_zeroExt_omegaPoints_eq_zero aux hmPlus S _, Pi.zero_apply]

/-- Local-basis DPM solution reconstruction from an augmented boundary density `u_ζ` via the
discrete generalized Green's formula (`schemes.tex:984-1000`, ). -/
def localDpmReconstruct (aux : AuxProblem grid) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (f : G → ℝ) : G → ℝ :=
  discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) f

theorem localDpmReconstruct_def (aux : AuxProblem grid) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (f : G → ℝ) :
    localDpmReconstruct aux mPlus S u_ζ f =
      discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) f := by rfl

@[simp, grind =]
theorem localDpmReconstruct_apply (aux : AuxProblem grid) (mPlus S : Finset G)
    (u_ζ : zetaPoints grid mPlus S → ℝ) (f : G → ℝ) (x : G) :
    localDpmReconstruct aux mPlus S u_ζ f x =
      discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) f x := by rfl

/-- The reconstructed solution `localDpmReconstruct aux mPlus S u_ζ f` solves the interior discrete
PDE on `M⁺` and, whenever `u_ζ` satisfies the augmented BEP, agrees with `u_ζ` on `ζ⁺` (and on all
of `γ` under `ExteriorUnique`). -/
theorem localDpmReconstruct_spec (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (hext : ExteriorUnique aux mPlus) (S : Finset G)
    {u_ζ : zetaPoints grid mPlus S → ℝ} {f : G → ℝ}
    (hbep : zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
      traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) :
    (∀ x ∈ mPlus, aux.op (localDpmReconstruct aux mPlus S u_ζ f) x = f x) ∧
      traceOn (zetaPlus grid mPlus S) (localDpmReconstruct aux mPlus S u_ζ f) =
        zetaToZetaPlus grid mPlus S u_ζ ∧
      traceOn (gamma grid mPlus) (localDpmReconstruct aux mPlus S u_ζ f) =
        zetaToGamma grid mPlus S u_ζ := by
  rcases (new_bep_iff aux hmPlus S u_ζ f).mp hbep with ⟨hred, homega⟩
  refine ⟨fun x hx ↦ op_discreteGreen_of_mem_mPlus aux hmPlus _ f hx, ?_, ?_⟩
  · ext x
    have hxu : x.1 ∈ gammaPlus grid mPlus ∪ omegaPoints grid mPlus S := by
      rw [← zetaPlus_eq]; exact x.2
    rcases Finset.mem_union.mp hxu with hxgp | hxo
    · have h1 := congr_fun hred ⟨x.1, hxgp⟩
      simp only [Pi.sub_apply, gammaToGammaPlus_apply, zetaToGamma_apply, projGammaPlus_apply,
        traceOn_apply, localDpmReconstruct_apply, discreteGreen_apply,
        zetaToZetaPlus_apply] at h1 ⊢
      linarith
    · simpa [traceOn_apply, localDpmReconstruct_apply, zetaToZetaPlus_apply] using
        (homega x.1 hxo).symm
  · obtain ⟨u, hu_op, hu_tr⟩ :=
      (bep_reduced_exteriorUnique_iff aux hmPlus hnPlus hext
        (zetaToGamma grid mPlus S u_ζ) f).mp hred
    ext x
    rw [traceOn_apply, localDpmReconstruct_apply, ← hu_tr,
      discreteGreen_eq_on_nPlus aux hmPlus hnPlus hu_op (gamma_subset_nPlus grid mPlus x.2),
      traceOn_apply]

end Reconstruction

end Papers.arxiv_2211_06133
