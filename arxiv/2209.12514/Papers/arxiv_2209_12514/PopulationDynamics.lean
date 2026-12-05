module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Multidimensional population modeling with transition structures",
arXiv:2209.12514 (2022), https://arxiv.org/abs/2209.12514, Applicationes Mathematicae 49(2)
(2022) 165-174. Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.KolmogorovNormalForm
public import PaperLib.LinearAlgebra.Matrix.KolmogorovSemigroup
public import Papers.arxiv_2209_12514.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Population Dynamics Interpretations and Model Solutions (`arXiv:2209.12514`, §1.1 & §3)

Formalization of the physical interpretations and population-dynamics consequences in Section 1.1
and Section 3 of Amartya Goswami, *Multidimensional population modeling with transition structures*
(`main.tex`, `arXiv:2209.12514`):

1. **Fast-migration ODE dynamics**: explicit matrix-exponential solution
   `u(t) = NormedSpace.exp ((t / ε) • C) *ᵥ u₀` of `IsMigrationTrajectory C ε u₀ u`, uniqueness on
   `[0, ∞)`, total-population conservation, and nonnegativity preservation.
2. **Irreducible stable patch distribution (Section 3.1)**: convergence of `u(t)` to
   `(∑ i, u₀ i) • k` as `t → +∞` and as `ε → 0⁺`, and asymptotic patch proportions
   `u_i(t) / ∑_j u_j(t) → k_i`.
3. **Reducible transient extinction (Section 3.2)**: exponential decay to `0` on all transient
   patches `j` (`IsTransientState C j`) both as `t → +∞` and as `ε → 0⁺`.
4. **Coupled age-structured PDE solutions and intended-domain witnesses**: explicit separable
   age-structured population solution `u(a, t) = exp(-μ a) • (exp((t / ε) • C) *ᵥ v₀)` solving
   the full Section 1.1 PDE, renewal boundary condition, and initial condition, instantiated on
   concrete `Fin 2` irreducible and `Fin 3` reducible non-block-diagonal Kolmogorov transition
   matrices.

## Main declarations

* `Papers.arxiv_2209_12514.isMigrationTrajectory_exp`
* `Papers.arxiv_2209_12514.eq_exp_of_isMigrationTrajectory`
* `Papers.arxiv_2209_12514.isNonnegVec_exp_migration`
* `Papers.arxiv_2209_12514.sum_exp_migration_eq`
* `Papers.arxiv_2209_12514.irreducible_stable_patch_distribution`
* `Papers.arxiv_2209_12514.reducible_transient_extinction`
* `Papers.arxiv_2209_12514.closedSet_invariant_exp_migration`
* `Papers.arxiv_2209_12514.exp_age_migration_isAgeStructuredPopulationSolution`
* `Papers.arxiv_2209_12514.fin_two_irreducible_population_witness`
* `Papers.arxiv_2209_12514.fin_three_reducible_population_witness`

## Source correspondence

* Section 1.1 (`main.tex`, lines 104–113): `exp_age_migration_isAgeStructuredPopulationSolution`.
* Section 3.1 (`main.tex`, lines 294–296): `isMigrationTrajectory_exp`,
  `eq_exp_of_isMigrationTrajectory`, `isNonnegVec_exp_migration`, `sum_exp_migration_eq`,
  `irreducible_stable_patch_distribution`.
* Section 3.2 (`main.tex`, lines 298–301): `reducible_transient_extinction`,
  `closedSet_invariant_exp_migration`.

## Formalization notes

None in Section 3's population dynamics interpretations; for the underlying normal-form and
Theorem `\ref{800}` statements, see `Errata.lean` and `Papers/arxiv_2209_12514/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix BigOperators

namespace Papers.arxiv_2209_12514

section ExponentialMigration

private noncomputable def toEndCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ ≃ₐ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]
    rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix ι ι ℝ) c) x) i =
      (algebraMap ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private lemma toEndCLM_symm_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (toEndCLM (ι := ι)).symm := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ (toEndCLM (ι := ι)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i := by
    funext T
    have h1 : (toEndCLM (toEndCLM.symm T)) (Pi.single j 1) i = (toEndCLM.symm T) i j := by
      change ((toEndCLM.symm T) *ᵥ Pi.single j 1) i = (toEndCLM.symm T) i j
      rw [Matrix.mulVec_single_one]
      rfl
    rw [← h1, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1)).continuous

private lemma toEndCLM_map_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    toEndCLM (NormedSpace.exp A) = NormedSpace.exp (toEndCLM A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM A)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      ((toEndCLM (ι := ι)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k)) := by
    have h :=
      hsum_end.hasSum.map (toEndCLM (ι := ι)).symm.toAddMonoidHom toEndCLM_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

private lemma toEndCLM_exp_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (ε s : ℝ) :
    toEndCLM (NormedSpace.exp ((s / ε) • C)) =
      NormedSpace.exp (s • toEndCLM (ε⁻¹ • C)) := by
  rw [toEndCLM_map_exp, map_smul]
  congr 1
  rw [map_smul, smul_smul, div_eq_mul_inv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix-exponential curve `t ↦ NormedSpace.exp ((t / ε) • C) *ᵥ u₀` solves the pure
fast-migration ODE `IsMigrationTrajectory C ε u₀` for any `ε > 0`. -/
theorem isMigrationTrajectory_exp (C : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) (u₀ : ι → ℝ) :
    IsMigrationTrajectory C ε u₀ (fun t ↦ NormedSpace.exp ((t / ε) • C) *ᵥ u₀) := by
  refine ⟨hε, fun t ↦ ?_, by simp⟩
  let φ := (toEndCLM (ι := ι)).toAlgHom
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := φ (ε⁻¹ • C)
  let : NormedAlgebra ℚ ((ι → ℝ) →L[ℝ] (ι → ℝ)) := .restrictScalars ℚ ℝ _
  have hexp := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t u₀)
  have hfun : (fun s : ℝ ↦ (NormedSpace.exp (s • L)) u₀) =
      fun s : ℝ ↦ NormedSpace.exp ((s / ε) • C) *ᵥ u₀ := by
    funext s
    have h1 : toEndCLM (NormedSpace.exp ((s / ε) • C)) = NormedSpace.exp (s • L) :=
      toEndCLM_exp_div C ε s
    change (NormedSpace.exp (s • L)) u₀ = (toEndCLM (NormedSpace.exp ((s / ε) • C))) u₀
    rw [h1]
  have hderiv : (L * NormedSpace.exp (t • L)) u₀ + (NormedSpace.exp (t • L)) 0 =
      ε⁻¹ • (C *ᵥ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀)) := by
    have hval := congrArg (fun f : (ι → ℝ) ↦ f) (congrFun hfun t)
    rw [map_zero, add_zero]
    change L (NormedSpace.exp (t • L) u₀) = _
    rw [hval]
    change (toEndCLM (ε⁻¹ • C)) (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) = _
    change (ε⁻¹ • C) *ᵥ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) = _
    rw [Matrix.smul_mulVec]
  rw [hfun] at hexp
  exact hexp.congr_deriv hderiv

/-- Uniqueness of solutions to the fast-migration ODE `IsMigrationTrajectory C ε u₀` for
`t ≥ 0`: every solution equals `NormedSpace.exp ((t / ε) • C) *ᵥ u₀`. -/
theorem eq_exp_of_isMigrationTrajectory {C : Matrix ι ι ℝ} {ε : ℝ} {u₀ : ι → ℝ} {u : ℝ → ι → ℝ}
    (hu : IsMigrationTrajectory C ε u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    u t = NormedSpace.exp ((t / ε) • C) *ᵥ u₀ := by
  let φ := (toEndCLM (ι := ι)).toAlgHom
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := φ (ε⁻¹ • C)
  have hu_L : ∀ s : ℝ, HasDerivAt u (L (u s)) s := fun s ↦ by
    have hs := hu.2.1 s
    rwa [← Matrix.smul_mulVec] at hs
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu_L s).continuousAt
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    hu_cont.continuousOn (fun s _ ↦ (hu_L s).hasDerivWithinAt) ht
  have h1 : toEndCLM (NormedSpace.exp ((t / ε) • C)) = NormedSpace.exp (t • L) :=
    toEndCLM_exp_div C ε t
  rw [hu.2.2] at heq
  change u t = (NormedSpace.exp (t • L)) u₀ at heq
  rw [← h1] at heq
  exact heq

/-- **Nonnegativity preservation**: if `C` is a Kolmogorov matrix, `0 < ε`, and `u₀ ≥ 0`, then
`NormedSpace.exp ((t / ε) • C) *ᵥ u₀ ≥ 0` for all `t ≥ 0`. -/
theorem isNonnegVec_exp_migration {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) {ε : ℝ} (hε : 0 < ε)
    {u₀ : ι → ℝ} (hu₀ : IsNonnegVec u₀) {t : ℝ} (ht : 0 ≤ t) :
    IsNonnegVec (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) := by
  have hexp_nn := hC.exp_smul_isEntrywiseNonneg (div_nonneg ht hε.le)
  intro i
  exact hexp_nn.mulVec_nonneg hu₀ i

/-- **Conservation of total population**: for every Kolmogorov matrix `C`, `ε > 0`, `u₀ : ι → ℝ`,
and `t : ℝ`, `∑ i, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i = ∑ i, u₀ i`. -/
theorem sum_exp_migration_eq {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) (ε : ℝ) (u₀ : ι → ℝ)
    (t : ℝ) : ∑ i : ι, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i = ∑ i : ι, u₀ i :=
  hC.sum_exp_smul_mulVec (t / ε) u₀

/-! ### 2. Irreducible stable patch distribution (Section 3.1) -/

/-- **Stable patch structure for irreducible transitions**: if `C` is a block-irreducible
Kolmogorov matrix with unique normalized strictly positive Perron vector `k > 0` (`C *ᵥ k = 0`,
`∑ i, k i = 1`) and `0 < ε`, then for any initial distribution `u₀`:
1. `NormedSpace.exp ((t / ε) • C) *ᵥ u₀ → (∑ i, u₀ i) • k` as `t → +∞`;
2. for every fixed `t > 0`, `NormedSpace.exp ((t / ε) • C) *ᵥ u₀ → (∑ i, u₀ i) • k` as
   `ε → 0⁺`;
3. when total population `u := ∑ j, u₀ j` is nonzero, the patch proportions `u_i(t) / u` converge
   to `k_i` both as `t → +∞` and as `ε → 0⁺`. -/
theorem irreducible_stable_patch_distribution {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (hirr : C.IsBlockIrreducible) {k : ι → ℝ} (hCk : C *ᵥ k = 0) (hksum : ∑ i, k i = 1)
    (u₀ : ι → ℝ) :
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t / ε) • C) *ᵥ u₀) atTop
        (𝓝 ((∑ i, u₀ i) • k))) ∧
    (∀ {t : ℝ}, 0 < t →
      Tendsto (fun ε : ℝ ↦ NormedSpace.exp ((t / ε) • C) *ᵥ u₀) (𝓝[>] 0)
        (𝓝 ((∑ i, u₀ i) • k))) ∧
    (∑ i, u₀ i ≠ 0 →
      (∀ {ε : ℝ}, 0 < ε → ∀ i : ι,
        Tendsto (fun t : ℝ ↦ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i /
          (∑ j, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j)) atTop (𝓝 (k i))) ∧
      (∀ {t : ℝ}, 0 < t → ∀ i : ι,
        Tendsto (fun ε : ℝ ↦ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i /
          (∑ j, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j)) (𝓝[>] 0) (𝓝 (k i)))) := by
  obtain ⟨hT, hEps⟩ :=
    hC.tendsto_exp_smul_mulVec_of_isBlockIrreducible hirr hCk hksum u₀
  have hT_eps : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t / ε) • C) *ᵥ u₀) atTop
        (𝓝 ((∑ i, u₀ i) • k)) := fun {ε} hε ↦ by
    refine hT.comp ?_
    exact (tendsto_id.atTop_mul_const (inv_pos.mpr hε)).congr fun t ↦ (div_eq_mul_inv t ε).symm
  refine ⟨hT_eps, fun {t} ht ↦ hEps t ht, fun hsum_ne ↦ ⟨fun {ε} hε i ↦ ?_, fun {t} ht i ↦ ?_⟩⟩
  · have hcoord := (continuous_apply i).continuousAt.tendsto.comp (hT_eps hε)
    have hdiv := hcoord.div_const (∑ j, u₀ j)
    have hsimp : ((∑ j, u₀ j) * k i) / (∑ j, u₀ j) = k i := by
      field_simp [hsum_ne]
    simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, hsimp] at hdiv
    refine hdiv.congr fun t ↦ ?_
    rw [sum_exp_migration_eq hC ε u₀ t]
  · have hcoord := (continuous_apply i).continuousAt.tendsto.comp (hEps t ht)
    have hdiv := hcoord.div_const (∑ j, u₀ j)
    have hsimp : ((∑ j, u₀ j) * k i) / (∑ j, u₀ j) = k i := by
      field_simp [hsum_ne]
    simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, hsimp] at hdiv
    refine hdiv.congr fun ε ↦ ?_
    rw [sum_exp_migration_eq hC ε u₀ t]

/-! ### 3. Reducible transient extinction (Section 3.2) -/

/-- **Extinction on transient patches for reducible transitions**: for any Kolmogorov matrix `C`,
any initial distribution `u₀`, and every transient state `j` (`Matrix.IsTransientState C j`):
1. for every `ε > 0`, `|(NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j| → 0` exponentially as
   `t → +∞`;
2. for every fixed `t > 0`, `(NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j → 0` as `ε → 0⁺`. -/
theorem reducible_transient_extinction {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (u₀ : ι → ℝ) {j : ι} (hj : Matrix.IsTransientState C j) :
    (∀ {ε : ℝ}, 0 < ε →
      ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
        |(NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j| ≤ K * Real.exp (-α * t) * ‖u₀‖) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun t : ℝ ↦ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j) atTop (𝓝 0)) ∧
    (∀ {t : ℝ}, 0 < t →
      Tendsto (fun ε : ℝ ↦ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hC.exists_exp_decay_transient
  obtain ⟨hT, hEps⟩ := hC.tendsto_exp_smul_mulVec_transient_zero u₀ hj
  refine ⟨fun {ε} hε ↦ ⟨K, α / ε, hK, div_pos hα hε, fun t ht ↦ ?_⟩, fun {ε} hε ↦ ?_,
    fun {t} ht ↦ hEps t ht⟩
  · have hstep := hdecay u₀ (t / ε) (div_nonneg ht hε.le) j hj
    have hexp : -(α / ε) * t = -α * (t / ε) := by ring
    rwa [hexp]
  · refine hT.comp ?_
    exact (tendsto_id.atTop_mul_const (inv_pos.mpr hε)).congr fun t ↦ (div_eq_mul_inv t ε).symm

/-- **Confinement to closed communicating classes (Section 3.2)**: for any Kolmogorov matrix `C`
with normal form `nf` and any closed class `a : Fin nf.numClosed`, no probability mass escapes from
`nf.closedSet a` to its complement under `NormedSpace.exp (t • C)`. Consequently, any initial
population `u₀` supported in `nf.closedSet a` remains confined to `nf.closedSet a` and preserves
its total mass inside `nf.closedSet a`. -/
theorem closedSet_invariant_exp_migration {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (nf : C.KolmogorovNormalForm) (a : Fin nf.numClosed) :
    (∀ (t : ℝ) (i j : ι), i ∉ nf.closedSet a → j ∈ nf.closedSet a →
      NormedSpace.exp (t • C) i j = 0) ∧
    (∀ {u₀ : ι → ℝ}, (∀ j ∉ nf.closedSet a, u₀ j = 0) →
      ∀ (ε t : ℝ), (∀ i ∉ nf.closedSet a,
        (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i = 0) ∧
      ∑ i ∈ nf.closedSet a, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i =
        ∑ j ∈ nf.closedSet a, u₀ j) := by
  have hpow : ∀ (t : ℝ) (k : ℕ) (i j : ι),
      i ∉ nf.closedSet a → j ∈ nf.closedSet a → ((t • C) ^ k) i j = 0 := by
    intro t k
    induction k with
    | zero =>
      intro i j hi hj
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [Matrix.one_apply_ne hij]
    | succ k ih =>
      intro i j hi hj
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m ∈ nf.closedSet a
      · have hCim : C i m = 0 := nf.apply_eq_zero_of_notMem_closedSet a hi hm
        simp [hCim]
      · simp [ih m j hm hj]
  have hexp_zero : ∀ (t : ℝ) (i j : ι),
      i ∉ nf.closedSet a → j ∈ nf.closedSet a → NormedSpace.exp (t • C) i j = 0 := by
    intro t i j hi hj
    have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM (t • C)) ^ k) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM (t • C))
    have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • C) ^ k)
        (NormedSpace.exp (t • C)) := by
      have h :=
        hsum_end.hasSum.map (toEndCLM (ι := ι)).symm.toAddMonoidHom toEndCLM_symm_continuous
      have h1 : (toEndCLM (ι := ι)).symm.toAddMonoidHom
          (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM (t • C)) ^ k) =
          NormedSpace.exp (t • C) := by
        change (toEndCLM (ι := ι)).symm
            (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM (t • C)) ^ k) =
            NormedSpace.exp (t • C)
        have hts : (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM (t • C)) ^ k) =
            NormedSpace.exp (toEndCLM (t • C)) := by
          rw [NormedSpace.exp_eq_tsum ℝ]
        rw [hts, ← toEndCLM_map_exp, AlgEquiv.symm_apply_apply]
      rw [h1] at h
      simpa [Function.comp_def, map_smul, map_pow] using h
    let evalIJ : Matrix ι ι ℝ →+ ℝ :=
      { toFun := fun M ↦ M i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have heval_cont : Continuous evalIJ :=
      (continuous_apply j).comp (continuous_apply i)
    have hhas_ij : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * ((t • C) ^ k) i j)
        ((NormedSpace.exp (t • C)) i j) := by
      have h := hhas_mat.map evalIJ heval_cont
      change HasSum (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • (t • C) ^ k) i j)
        ((NormedSpace.exp (t • C)) i j) at h
      simpa only [Matrix.smul_apply, smul_eq_mul] using h
    have hzero : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * ((t • C) ^ k) i j) = 0 := by
      funext k
      rw [hpow t k i j hi hj, mul_zero]
      rfl
    rw [hzero] at hhas_ij
    exact hhas_ij.unique hasSum_zero
  refine ⟨hexp_zero, fun {u₀} hu₀ ε t ↦ ?_⟩
  have hvanish : ∀ i ∉ nf.closedSet a,
      (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i = 0 := by
    intro i hi
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ nf.closedSet a
    · rw [hexp_zero (t / ε) i j hi hj, zero_mul]
    · rw [hu₀ j hj, mul_zero]
  refine ⟨hvanish, ?_⟩
  have hL : ∑ i ∈ nf.closedSet a, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i =
      ∑ i : ι, (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hvanish i hi
  have hR : ∑ j ∈ nf.closedSet a, u₀ j = ∑ j : ι, u₀ j :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hu₀ j hj
  rw [hL, hR, sum_exp_migration_eq hC ε u₀ t]

/-! ### 4. Coupled age-structured PDE solutions and intended-domain witnesses -/

/-- **Explicit separable solution to the age-structured multiregional PDE**: for any square real
matrix `C : Matrix ι ι ℝ`, constant positive mortality/fertility rate `μ > 0`, fast-migration scale
`ε > 0`, and initial patch profile `v₀ : ι → ℝ`, the density
`u a t := Real.exp (-μ * a) • (NormedSpace.exp ((t / ε) • C) *ᵥ v₀)`
solves the full system `IsAgeStructuredPopulationSolution (mortalityMatrix (fun _ _ ↦ μ))
(fertilityMatrix (fun _ _ ↦ μ)) C ε (fun a ↦ Real.exp (-μ * a) • v₀) u`. -/
theorem exp_age_migration_isAgeStructuredPopulationSolution (C : Matrix ι ι ℝ)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (v₀ : ι → ℝ) :
    IsAgeStructuredPopulationSolution
      (mortalityMatrix (fun _ _ ↦ μ)) (fertilityMatrix (fun _ _ ↦ μ)) C ε
      (fun a ↦ Real.exp (-μ * a) • v₀)
      (fun a t ↦ Real.exp (-μ * a) • (NormedSpace.exp ((t / ε) • C) *ᵥ v₀)) := by
  refine ⟨hε, fun a _ t _ ↦ ?_, fun t _ ↦ ?_, fun a _ ↦ ?_⟩
  · let w : ι → ℝ := NormedSpace.exp ((t / ε) • C) *ᵥ v₀
    have ha_scalar : HasDerivAt (fun α : ℝ ↦ Real.exp (-μ * α)) (-μ * Real.exp (-μ * a)) a := by
      have hlin : HasDerivAt (fun α : ℝ ↦ -μ * α) (-μ) a := by
        simpa using (hasDerivAt_id a).const_mul (-μ)
      simpa [mul_comm] using hlin.exp
    have ha_vec : HasDerivAt (fun α : ℝ ↦ Real.exp (-μ * α) • w)
        ((-μ * Real.exp (-μ * a)) • w) a := ha_scalar.smul_const w
    have ht_mig := (isMigrationTrajectory_exp C hε v₀).2.1 t
    have ht_vec : HasDerivAt
        (fun τ : ℝ ↦ Real.exp (-μ * a) • (NormedSpace.exp ((τ / ε) • C) *ᵥ v₀))
        (Real.exp (-μ * a) • (ε⁻¹ • (C *ᵥ w))) t :=
      ht_mig.const_smul (Real.exp (-μ * a))
    have hmatch : Real.exp (-μ * a) • (ε⁻¹ • (C *ᵥ w)) =
        -((-μ * Real.exp (-μ * a)) • w) -
          mortalityMatrix (fun _ _ ↦ μ) a *ᵥ (Real.exp (-μ * a) • w) +
          ε⁻¹ • (C *ᵥ (Real.exp (-μ * a) • w)) := by
      rw [mortalityMatrix_mulVec, Matrix.mulVec_smul, smul_comm]
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨(-μ * Real.exp (-μ * a)) • w, ha_vec, ht_vec.congr_deriv hmatch⟩
  · let w : ι → ℝ := NormedSpace.exp ((t / ε) • C) *ᵥ v₀
    have hB : (fun s : ℝ ↦ fertilityMatrix (fun _ _ ↦ μ) s *ᵥ (Real.exp (-μ * s) • w)) =
        fun s : ℝ ↦ (μ * Real.exp (-μ * s)) • w := by
      funext s
      ext i
      simp [fertilityMatrix_mulVec, mul_assoc]
    have hint_scalar : IntegrableOn (fun s : ℝ ↦ μ * Real.exp (-μ * s)) (Set.Ici 0) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        ((integrableOn_exp_mul_Ioi (a := -μ) (neg_lt_zero.mpr hμ) 0).const_mul μ)
    have hint_vec : IntegrableOn
        (fun s : ℝ ↦ fertilityMatrix (fun _ _ ↦ μ) s *ᵥ (Real.exp (-μ * s) • w))
        (Set.Ici 0) := by
      rw [hB]
      exact hint_scalar.smul_const w
    refine ⟨hint_vec, ?_⟩
    rw [hB, integral_smul_const, integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0]
    have hnorm : μ * (-Real.exp (-μ * 0) / -μ) = 1 := by
      simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg]
      exact mul_div_cancel₀ 1 hμ.ne'
    rw [hnorm, one_smul]
    simp [w]
  · simp

/-- **Concrete `2 × 2` irreducible intended-domain witness**: constructs an explicit irreducible
`2`-patch Kolmogorov transition matrix via `kolmogorovOfRates`, verifies irreducibility, coupled
age-structured PDE solvability, and asymptotic convergence simultaneously, exhibits its positive
normalized Perron vector `k = ![2/3, 1/3]`, and confirms convergence of the fast-migration flow
to `k`. -/
theorem fin_two_irreducible_population_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2 → ℝ),
      C.IsKolmogorov ∧ C.IsBlockIrreducible ∧
      IsPosVec k ∧ C *ᵥ k = 0 ∧ ∑ i, k i = 1 ∧
      IsAgeStructuredPopulationSolution
        (mortalityMatrix (fun _ _ ↦ (1 : ℝ)))
        (fertilityMatrix (fun _ _ ↦ (1 : ℝ)))
        C (1 / 10) (fun a ↦ Real.exp (-1 * a) • ![1, 2])
        (fun a t ↦ Real.exp (-1 * a) • (NormedSpace.exp ((t / (1 / 10)) • C) *ᵥ ![1, 2])) ∧
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t / (1 / 10)) • C) *ᵥ ![1, 2])
        atTop (𝓝 ((3 : ℝ) • k)) := by
  let r : Fin 2 → Fin 2 → ℝ := fun i j ↦
    match i, j with
    | 0, 1 => 2
    | 1, 0 => 1
    | _, _ => 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := kolmogorovOfRates r
  have hr : ∀ i j : Fin 2, i ≠ j → 0 ≤ r i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [r]
  have hKol : C.IsKolmogorov := isKolmogorov_kolmogorovOfRates hr
  have hIrr : C.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, ⟨x, hx⟩, hs_ne, hcut⟩ ↦ ?_⟩
    have ⟨y, hy⟩ : ∃ y : Fin 2, y ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    have hzero := hcut y hy x hx
    fin_cases x <;> fin_cases y
    · exact hy hx
    · simp [C, kolmogorovOfRates_apply_ne, r] at hzero
    · simp [C, kolmogorovOfRates_apply_ne, r] at hzero
    · exact hy hx
  let k : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hk_pos : IsPosVec k := fun i ↦ by fin_cases i <;> norm_num [k]
  have hCk : C *ᵥ k = 0 := by
    ext i
    fin_cases i <;>
      simp [C, kolmogorovOfRates_def, r, k, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hk_sum : ∑ i : Fin 2, k i = 1 := by
    simp only [Fin.sum_univ_two, k]
    norm_num
  have hpde := exp_age_migration_isAgeStructuredPopulationSolution C
    (zero_lt_one : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 10) ![1, 2]
  have hconv := (irreducible_stable_patch_distribution hKol hIrr hCk hk_sum ![1, 2]).1
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hsum3 : (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) = 3 := by
    simp [Fin.sum_univ_two]; norm_num
  rw [hsum3] at hconv
  exact ⟨C, k, hKol, hIrr, hk_pos, hCk, hk_sum, hpde, hconv⟩

/-- **Concrete `3 × 3` reducible non-block-diagonal intended-domain witness**: constructs an
explicit `3`-patch Kolmogorov transition matrix via `kolmogorovOfRates` with closed patches `0, 1`
and transient patch `2`, verifying reducibility, non-block-diagonal structure, closed/transient
state classification, coupled age-structured PDE solvability, and transient extinction
simultaneously. -/
theorem fin_three_reducible_population_witness :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ,
      C.IsKolmogorov ∧ C.IsBlockReducible ∧ ¬ C.IsBlockDiagonal ∧
      Matrix.IsClosedState C 0 ∧ Matrix.IsClosedState C 1 ∧ Matrix.IsTransientState C 2 ∧
      IsAgeStructuredPopulationSolution
        (mortalityMatrix (fun _ _ ↦ (1 : ℝ)))
        (fertilityMatrix (fun _ _ ↦ (1 : ℝ)))
        C (1 / 10) (fun a ↦ Real.exp (-1 * a) • ![1, 1, 4])
        (fun a t ↦ Real.exp (-1 * a) • (NormedSpace.exp ((t / (1 / 10)) • C) *ᵥ ![1, 1, 4])) ∧
      Tendsto (fun t : ℝ ↦ (NormedSpace.exp ((t / (1 / 10)) • C) *ᵥ ![1, 1, 4]) 2)
        atTop (𝓝 0) := by
  let r : Fin 3 → Fin 3 → ℝ := fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 2 => 1
    | _, _ => 0
  let C : Matrix (Fin 3) (Fin 3) ℝ := kolmogorovOfRates r
  have hr : ∀ i j : Fin 3, i ≠ j → 0 ≤ r i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [r]
  have hKol : C.IsKolmogorov := isKolmogorov_kolmogorovOfRates hr
  have hMetz : C.IsMetzler := hKol.isMetzler
  have hRed : C.IsBlockReducible := by
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun i hi j hj ↦ ?_⟩
    · intro huniv
      have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ 1
      simp at h1
    · rw [Finset.mem_singleton] at hj
      subst hj
      fin_cases i
      · simp at hi
      · simp [C, kolmogorovOfRates_apply_ne, r]
      · simp [C, kolmogorovOfRates_apply_ne, r]
  have hNBD : ¬ C.IsBlockDiagonal := by
    rintro ⟨s, ⟨x, hx⟩, hs_ne, h21, h12⟩
    have ⟨y, hy⟩ : ∃ y : Fin 3, y ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    by_cases h2 : (2 : Fin 3) ∈ s
    · have hy0 := h21 y hy 2 h2
      fin_cases y
      · simp [C, kolmogorovOfRates_apply_ne, r] at hy0
      · simp [C, kolmogorovOfRates_apply_ne, r] at hy0
      · exact hy h2
    · have hx0 := h12 x hx 2 h2
      fin_cases x
      · simp [C, kolmogorovOfRates_apply_ne, r] at hx0
      · simp [C, kolmogorovOfRates_apply_ne, r] at hx0
      · exact h2 hx
  have hreach0 : ∀ z : Fin 3, Matrix.TransitionReaches C 0 z → z = 0 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · exact absurd rfl hba.1
      · simp [C, kolmogorovOfRates_apply_ne, r] at hba
      · simp [C, kolmogorovOfRates_apply_ne, r] at hba
  have hreach1 : ∀ z : Fin 3, Matrix.TransitionReaches C 1 z → z = 1 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · simp [C, kolmogorovOfRates_apply_ne, r] at hba
      · exact absurd rfl hba.1
      · simp [C, kolmogorovOfRates_apply_ne, r] at hba
  have hcl0 : Matrix.IsClosedState C 0 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h0i
    rw [hreach0 i h0i]
  have hcl1 : Matrix.IsClosedState C 1 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h1i
    rw [hreach1 i h1i]
  have htr2 : Matrix.IsTransientState C 2 := by
    rw [Matrix.isTransientState_def, hMetz.isClosedState_iff_forall_reaches]
    push Not
    exact ⟨0, Matrix.TransitionReaches.single (by decide)
      (by simp [C, kolmogorovOfRates_apply_ne, r]),
      fun h02 ↦ absurd (hreach0 2 h02) (by decide)⟩
  have hpde := exp_age_migration_isAgeStructuredPopulationSolution C
    (zero_lt_one : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 10) ![1, 1, 4]
  have hext := (reducible_transient_extinction hKol ![1, 1, 4] htr2).2.1
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨C, hKol, hRed, hNBD, hcl0, hcl1, htr2, hpde, hext⟩

end ExponentialMigration

end Papers.arxiv_2209_12514
