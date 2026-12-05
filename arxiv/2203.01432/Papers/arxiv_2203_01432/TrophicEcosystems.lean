module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2203_01432.Defs
public import Papers.arxiv_2203_01432.DieOutTeam
public import Papers.arxiv_2203_01432.TrappingRegion

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bipartite Trophic Ecosystems, the 4-Species Table 1 Model, and the 14-Species Ecosystem

This module formalizes the unified bridge between trophic Lotka-Volterra trapping regions
(Theorem 1) and simultaneous exponential die-out (Theorem 2), together with the concrete
4-species Table 1 predator-prey model and the 14-species trophic ecosystem of Naghmeh Akhavan
and James A. Yorke, *"Extinction of multiple populations and a team of Die-out Lyapunov
functions"* (`arXiv:2203.01432`, *SIAM J. Appl. Dyn. Syst.* 2023), using standard Lean axioms:

- **Part 1 — Bipartite trophic + die-out bridge**: rank-nullity lower bound
  `d - d' ≤ finrank ℝ (nullSpace S)`, uniform forward boundedness of every trajectory of a trophic
  Lotka-Volterra system (`lvTrajectory_isBounded_of_trophic`), and both deterministic
  (`trophic_bipartite_subsystem_dieOut`) and almost-everywhere
  (`trophic_bipartite_subsystem_dieOut_ae`) simultaneous exponential die-out for any `d`-species
  focal subsystem interacting only with `d' < d` resource species.
- **Part 2 — Concrete 4-species Table 1 model** (`fg:4-troph c`, `table:Symbol2`): exact rational
  parameter matrix `table1Matrix`, growth vector `table1Growth`, and initial state `table1Init`,
  joint trophic + global bounded positive trajectory + 2-species die-out witness
  (`table1_trophic_and_dieOut_joint_witness`), and explicit identification that predators `1`
  (`x₂`) and `3` (`x₄`) both decay exponentially to `0` along every positive trajectory
  (`table1_predators_1_and_3_dieOut`).
- **Part 3 — 14-species trophic ecosystem** (`ex:26D` / `sec:example 3`, Fig. `fg:14-trophic`):
  general graph theorem (`ecosystem14_general_trophic_dieOut`) for the 8 blue focal nodes
  (`blueIdx14`) interacting only with the 5 red nodes (`redIdx14`), a concrete non-degenerate
  14-species intended-domain trophic witness (`ecosystem14Matrix`, `ecosystem14Growth`,
  `ecosystem14_concrete_joint_witness`) realizing every edge and trophic sign of Figure 1 with
  exact 3-dimensional focal null space and non-orthogonality to the full team, and the generic
  minimal-support team count `Nat.choose d (d' + 1)` specializing to `Nat.choose 8 6 = 28`
  (`ecosystem14_generic_28_team_supports`).

## Main declarations

- `Papers.arxiv_2203_01432.finrank_nullSpace_ge_sub`
- `Papers.arxiv_2203_01432.lvTrajectory_isBounded_of_trophic`
- `Papers.arxiv_2203_01432.trophic_bipartite_subsystem_dieOut`
- `Papers.arxiv_2203_01432.trophic_bipartite_subsystem_dieOut_ae`
- `Papers.arxiv_2203_01432.table1Matrix`, `Papers.arxiv_2203_01432.table1Growth`,
  `Papers.arxiv_2203_01432.table1Init`, `Papers.arxiv_2203_01432.table1_isTrophic`,
  `Papers.arxiv_2203_01432.table1Init_mem_posOrthant`,
  `Papers.arxiv_2203_01432.table1_trophic_and_dieOut_joint_witness`,
  `Papers.arxiv_2203_01432.table1_predator_ratio_ordering`,
  `Papers.arxiv_2203_01432.table1_predators_1_and_3_dieOut`
- `Papers.arxiv_2203_01432.blueIdx14`, `Papers.arxiv_2203_01432.redIdx14`,
  `Papers.arxiv_2203_01432.injective_redIdx14`,
  `Papers.arxiv_2203_01432.ecosystem14_general_trophic_dieOut`,
  `Papers.arxiv_2203_01432.ecosystem14SubMag`, `Papers.arxiv_2203_01432.ecosystem14Lower`,
  `Papers.arxiv_2203_01432.ecosystem14Matrix`, `Papers.arxiv_2203_01432.ecosystem14Growth`,
  `Papers.arxiv_2203_01432.ecosystem14_isTrophic`,
  `Papers.arxiv_2203_01432.ecosystem14Matrix_blue_zero`,
  `Papers.arxiv_2203_01432.ecosystem14_finrank_nullSpace_eq_three`,
  `Papers.arxiv_2203_01432.ecosystem14_team_nonOrthogonal`,
  `Papers.arxiv_2203_01432.ecosystem14_concrete_joint_witness`,
  `Papers.arxiv_2203_01432.ncard_support_image_team_of_generic`,
  `Papers.arxiv_2203_01432.ecosystem14_generic_28_team_supports`

## Source correspondence

`main.tex` (`arXiv:2203.01432`):
- Sections 1, 4, 6 bridge (`thm:trap` + `thm:DieOut1`): `finrank_nullSpace_ge_sub`,
  `lvTrajectory_isBounded_of_trophic`, `trophic_bipartite_subsystem_dieOut`,
  `trophic_bipartite_subsystem_dieOut_ae`.
- Figure `fg:4-troph c`, Figure `fig:3preds1prey-dynamics`, Appendix Table `table:Symbol2`
  (lines 639-690, 1860-1899): `table1Matrix`, `table1Growth`, `table1Init`,
  `table1_trophic_and_dieOut_joint_witness`, `table1_predators_1_and_3_dieOut`.
- Figure `fg:14-trophic` and Example 4 (`ex:26D` / `sec:example 3`, lines 410-531, 1571-1589):
  `blueIdx14`, `redIdx14`, `ecosystem14_general_trophic_dieOut`, `ecosystem14Matrix`,
  `ecosystem14Growth`, `ecosystem14_concrete_joint_witness`,
  `ncard_support_image_team_of_generic`, `ecosystem14_generic_28_team_supports`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2203_01432

/-! ### Part 1: General Bipartite Trophic + Die-Out Ecosystem Bridge -/

section BipartiteBridge

/-- Rank-nullity lower bound for the left null space of a `d × d'` real matrix:
`d - d' ≤ Module.finrank ℝ (nullSpace S)`. -/
theorem finrank_nullSpace_ge_sub {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    d - d' ≤ Module.finrank ℝ (nullSpace S) := by
  rw [nullSpace_def]
  have hrank := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
  have hdom : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hrange : Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) ≤ d' := by
    calc Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin)
        ≤ Module.finrank ℝ (Fin d' → ℝ) := Submodule.finrank_le (LinearMap.range Sᵀ.mulVecLin)
      _ = d' := Module.finrank_fin_fun ℝ
  omega

/-- Every forward Lotka-Volterra trajectory of a trophic system on `[0, ∞)` is uniformly bounded
above across all coordinates. -/
theorem lvTrajectory_isBounded_of_trophic {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {C : Fin N → ℝ}
    (hT : IsTrophic S C) {X : ℝ → Fin N → ℝ} (hX : IsLVTrajectory S C 0 X) :
    ∃ β : ℝ, ∀ t ≥ 0, ∀ i : Fin N, X t i ≤ β := by
  obtain ⟨ε, hε, A, hA, B, hB, hineq⟩ := trophic_trapping_lyapunov_ineq hT
  have hmem : ∀ t ≥ 0, X t ∈ nonnegOrthant N := fun t ht ↦ ((isLVTrajectory_iff.mp hX) t ht).1
  have hderiv : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ trappingLyapunov N ε (X s))
        (ODE.orbitalDeriv (trappingLyapunov N ε) (lvVectorField S C) (X t)) (Ici 0) t := by
    intro t ht
    have hX' : ODE.IsForwardTrajectoryOn (lvVectorField S C) (nonnegOrthant N) 0 X :=
      isLVTrajectory_def S C 0 X ▸ hX
    simpa [Function.comp_def] using
      (hX'.mono_set (subset_univ _)).hasDerivWithinAt_comp_orbitalDeriv isOpen_univ
        (differentiable_trappingLyapunov N ε).differentiableOn ht
  have hgron := gronwall_affine_upper_bound hB hderiv (fun t ht ↦ hineq (X t) (hmem t ht))
  let M : ℝ := max (A / B) (trappingLyapunov N ε (X 0))
  have hεN_pos : 0 < ε ^ N := pow_pos hε.1 N
  refine ⟨M / ε ^ N, fun t ht i ↦ ?_⟩
  have hθ_nonneg : 0 ≤ Real.exp (-B * (t - 0)) := (Real.exp_pos _).le
  have hθ_le : Real.exp (-B * (t - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hV_le : trappingLyapunov N ε (X t) ≤ M := by
    have hdecay :
        A / B + Real.exp (-B * (t - 0)) * (trappingLyapunov N ε (X 0) - A / B) ≤ M := by
      dsimp only [M]
      nlinarith [le_max_left (A / B) (trappingLyapunov N ε (X 0)),
        le_max_right (A / B) (trappingLyapunov N ε (X 0))]
    exact (hgron t ht).trans hdecay
  have hXi_nonneg : 0 ≤ X t i := mem_nonnegOrthant_iff.mp (hmem t ht) i
  have hpow : ε ^ N ≤ ε ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one hε.1.le hε.2.le i.isLt
  have hterm : ε ^ ((i : ℕ) + 1) * X t i ≤ trappingLyapunov N ε (X t) := by
    rw [trappingLyapunov_apply]
    exact Finset.single_le_sum (f := fun m : Fin N ↦ ε ^ ((m : ℕ) + 1) * X t m)
      (fun m _ ↦ mul_nonneg (pow_nonneg hε.1.le _) (mem_nonnegOrthant_iff.mp (hmem t ht) m))
      (Finset.mem_univ i)
  have hmul : ε ^ N * X t i ≤ M :=
    (mul_le_mul_of_nonneg_right hpow hXi_nonneg).trans (hterm.trans hV_le)
  exact (le_div_iff₀ hεN_pos).mpr (by linarith)

/-- Unified bipartite trophic and die-out ecosystem theorem: in any trophic `N`-species
Lotka-Volterra system `(S, C)` containing `d` focal species `rowIdx` that interact directly only
with `d' < d` resource species `colIdx`, the focal submatrix `S.submatrix rowIdx colIdx` has left
nullity at least `d - d' > 0`, every nonnegative or positive initial state admits a global forward
trajectory, and whenever the focal growth vector `C ∘ rowIdx` is non-orthogonal to every minimal-
support null vector, every forward trajectory exhibits simultaneous exponential die-out of at
least `finrank ℝ (nullSpace (S.submatrix rowIdx colIdx))` (hence at least `d - d'`) focal
species. -/
theorem trophic_bipartite_subsystem_dieOut {N d d' : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {C : Fin N → ℝ}
    (hT : IsTrophic S C)
    (rowIdx : Fin d → Fin N) (colIdx : Fin d' → Fin N)
    (hcol_inj : Function.Injective colIdx) (hd : d' < d)
    (hzero : ∀ (i : Fin d) (k : Fin N), k ∉ Set.range colIdx → S (rowIdx i) k = 0) :
    (0 < d - d' ∧ d - d' ≤ Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx))) ∧
    (∀ x₀ ∈ nonnegOrthant N, ∃ X : ℝ → Fin N → ℝ, X 0 = x₀ ∧ IsLVTrajectory S C 0 X) ∧
    (∀ x₀ ∈ posOrthant N, ∃ X : ℝ → Fin N → ℝ,
      X 0 = x₀ ∧ IsLVTrajectory S C 0 X ∧ ∀ t ≥ 0, X t ∈ posOrthant N) ∧
    ((∀ ν ∈ team (S.submatrix rowIdx colIdx), dotProduct ν (C ∘ rowIdx) ≠ 0) →
      ∀ X : ℝ → Fin N → ℝ, IsLVTrajectory S C 0 X →
        DiesOutExponentially (Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx)))
          (fun t i ↦ X t (rowIdx i)) ∧
        DiesOutExponentially (d - d') (fun t i ↦ X t (rowIdx i))) := by
  have hsub_pos : 0 < d - d' := Nat.sub_pos_of_lt hd
  have hdim : d - d' ≤ Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx)) :=
    finrank_nullSpace_ge_sub (S.submatrix rowIdx colIdx)
  have hfin : 0 < Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx)) :=
    lt_of_lt_of_le hsub_pos hdim
  refine ⟨⟨hsub_pos, hdim⟩,
    fun x₀ hx₀ ↦ trophic_exists_global_lvTrajectory hT hx₀,
    fun x₀ hx₀ ↦ trophic_exists_global_pos_lvTrajectory hT hx₀,
    fun hC X hX ↦ ?_⟩
  obtain ⟨β, hβ⟩ := lvTrajectory_isBounded_of_trophic hT hX
  have hres :
      IsNonnegResourceSolution (S.submatrix rowIdx colIdx) (C ∘ rowIdx)
        (fun t j ↦ X t (colIdx j)) (fun t i ↦ X t (rowIdx i)) :=
    hX.submatrix_toNonnegResourceSolution rowIdx colIdx hcol_inj hzero
  have hbdd :
      IsBoundedNonnegResourceSolution (S.submatrix rowIdx colIdx) (C ∘ rowIdx)
        (fun t j ↦ X t (colIdx j)) (fun t i ↦ X t (rowIdx i)) β :=
    isBoundedNonnegResourceSolution_iff.mpr ⟨hres, fun t ht i ↦ hβ t ht (rowIdx i)⟩
  have hdie := thm_dieOut_nonnegOrthant_of_nonOrthogonal hfin hC hbdd
  exact ⟨hdie, hdie.mono hdim⟩

/-- Almost-everywhere bipartite subsystem die-out theorem: for any `N × N` interaction matrix `S`
whose `d` focal rows `rowIdx` interact only with `d' < d` columns `colIdx`, for Lebesgue-almost
every focal growth vector `C_Z : Fin d → ℝ`, every bounded nonnegative Lotka-Volterra trajectory
whose focal growth vector equals `C_Z` has at least `finrank ℝ (nullSpace (S.submatrix rowIdx
colIdx))` (and hence at least `d - d'`) focal species dying out exponentially fast. -/
theorem trophic_bipartite_subsystem_dieOut_ae {N d d' : ℕ}
    (S : Matrix (Fin N) (Fin N) ℝ)
    (rowIdx : Fin d → Fin N) (colIdx : Fin d' → Fin N)
    (hcol_inj : Function.Injective colIdx) (hd : d' < d)
    (hzero : ∀ (i : Fin d) (k : Fin N), k ∉ Set.range colIdx → S (rowIdx i) k = 0) :
    ∀ᵐ C_Z ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
      ∀ (C : Fin N → ℝ), C ∘ rowIdx = C_Z →
        ∀ (X : ℝ → Fin N → ℝ) (β : ℝ),
          IsLVTrajectory S C 0 X →
          (∀ t ≥ 0, ∀ i : Fin N, X t i ≤ β) →
            DiesOutExponentially (Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx)))
              (fun t i ↦ X t (rowIdx i)) ∧
            DiesOutExponentially (d - d') (fun t i ↦ X t (rowIdx i)) := by
  have hdim : d - d' ≤ Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx)) :=
    finrank_nullSpace_ge_sub (S.submatrix rowIdx colIdx)
  have hfin : 0 < Module.finrank ℝ (nullSpace (S.submatrix rowIdx colIdx)) :=
    lt_of_lt_of_le (Nat.sub_pos_of_lt hd) hdim
  refine (ae_forall_team_dotProduct_ne_zero (S.submatrix rowIdx colIdx)).mono ?_
  intro C_Z hC_Z C hCeq X β hX hβ
  have hres :
      IsNonnegResourceSolution (S.submatrix rowIdx colIdx) C_Z
        (fun t j ↦ X t (colIdx j)) (fun t i ↦ X t (rowIdx i)) := by
    simpa [hCeq] using hX.submatrix_toNonnegResourceSolution rowIdx colIdx hcol_inj hzero
  have hbdd :
      IsBoundedNonnegResourceSolution (S.submatrix rowIdx colIdx) C_Z
        (fun t j ↦ X t (colIdx j)) (fun t i ↦ X t (rowIdx i)) β :=
    isBoundedNonnegResourceSolution_iff.mpr ⟨hres, fun t ht i ↦ hβ t ht (rowIdx i)⟩
  have hdie := thm_dieOut_nonnegOrthant_of_nonOrthogonal hfin hC_Z hbdd
  exact ⟨hdie, hdie.mono hdim⟩

end BipartiteBridge

/-! ### Part 2: Concrete 4-Species Three-Predator One-Prey Trophic Model -/

section Table1Model

/-- Interaction matrix for the concrete four-species three-predator one-prey trophic
Lotka-Volterra model with prey self-limitation and predator-prey couplings. -/
noncomputable def table1Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => -(2 : ℝ) / 1000
    | 0, 1 => -(8 : ℝ) / 1000
    | 0, 2 => -(75 : ℝ) / 10000
    | 0, 3 => -(6 : ℝ) / 1000
    | 1, 0 => (23 : ℝ) / 10000
    | 2, 0 => (35 : ℝ) / 10000
    | 3, 0 => (3 : ℝ) / 1000
    | _, _ => 0

/-- Definitional unfolding of `table1Matrix`. -/
theorem table1Matrix_def :
    table1Matrix = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => -(2 : ℝ) / 1000
      | 0, 1 => -(8 : ℝ) / 1000
      | 0, 2 => -(75 : ℝ) / 10000
      | 0, 3 => -(6 : ℝ) / 1000
      | 1, 0 => (23 : ℝ) / 10000
      | 2, 0 => (35 : ℝ) / 10000
      | 3, 0 => (3 : ℝ) / 1000
      | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem table1Matrix_apply (i j : Fin 4) :
    table1Matrix i j = match i.1, j.1 with
      | 0, 0 => -(2 : ℝ) / 1000
      | 0, 1 => -(8 : ℝ) / 1000
      | 0, 2 => -(75 : ℝ) / 10000
      | 0, 3 => -(6 : ℝ) / 1000
      | 1, 0 => (23 : ℝ) / 10000
      | 2, 0 => (35 : ℝ) / 10000
      | 3, 0 => (3 : ℝ) / 1000
      | _, _ => 0 := by
  rfl

/-- Intrinsic growth and death rates for the concrete four-species three-predator one-prey
trophic Lotka-Volterra model. -/
noncomputable def table1Growth : Fin 4 → ℝ :=
  ![(105 : ℝ) / 100, -(29 : ℝ) / 100, -(3 : ℝ) / 10, -(31 : ℝ) / 100]

/-- Definitional unfolding of `table1Growth`. -/
theorem table1Growth_def :
    table1Growth = ![(105 : ℝ) / 100, -(29 : ℝ) / 100, -(3 : ℝ) / 10, -(31 : ℝ) / 100] := by
  rfl

@[simp, grind =]
theorem table1Growth_apply (i : Fin 4) :
    table1Growth i =
      (![(105 : ℝ) / 100, -(29 : ℝ) / 100, -(3 : ℝ) / 10, -(31 : ℝ) / 100] : Fin 4 → ℝ) i := by
  rfl

/-- Initial population vector `![60, 40, 40, 40]` for the concrete four-species model. -/
def table1Init : Fin 4 → ℝ := ![60, 40, 40, 40]

/-- Definitional unfolding of `table1Init`. -/
theorem table1Init_def : table1Init = ![60, 40, 40, 40] := by
  rfl

@[simp, grind =]
theorem table1Init_apply (i : Fin 4) :
    table1Init i = (![60, 40, 40, 40] : Fin 4 → ℝ) i := by
  rfl

/-- The concrete four-species three-predator one-prey model satisfies the trophic conditions. -/
theorem table1_isTrophic : IsTrophic table1Matrix table1Growth := by
  rw [isTrophic_iff]
  constructor
  · intro n hc
    fin_cases n
    · norm_num [table1Matrix_apply]
    · exfalso; norm_num [table1Growth_apply] at hc
    · exfalso; norm_num [table1Growth_apply] at hc
    · exfalso; norm_num [table1Growth_apply] at hc
  · intro n m hpos
    fin_cases n <;> fin_cases m <;>
      first
      | (exfalso; norm_num [table1Matrix_apply] at hpos; done)
      | exact ⟨by decide, by norm_num [table1Matrix_apply]⟩

/-- The initial population vector `table1Init` lies in the open positive orthant. -/
theorem table1Init_mem_posOrthant : table1Init ∈ posOrthant 4 := by
  rw [mem_posOrthant_iff]
  intro i
  fin_cases i <;> norm_num [table1Init_apply]

/-- The three predator rows of `table1Matrix` interact exclusively with the single prey `0`. -/
private lemma table1Matrix_pred_zero (i : Fin 3) (k : Fin 4)
    (hk : k ∉ Set.range (![0] : Fin 1 → Fin 4)) :
    table1Matrix i.succ k = 0 := by
  have hk0 : k ≠ 0 := fun h0 ↦ hk ⟨0, h0.symm⟩
  fin_cases i <;> fin_cases k <;> simp_all [table1Matrix_apply]

private lemma table1_predSub_mem_nullSpace_iff {ν : Fin 3 → ℝ} :
    ν ∈ nullSpace (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4)) ↔
      23 * ν 0 + 35 * ν 1 + 30 * ν 2 = 0 := by
  rw [mem_nullSpace_iff]
  have heval :
      ((table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4))ᵀ *ᵥ ν) 0 =
        (23 : ℝ) / 10000 * ν 0 + (35 : ℝ) / 10000 * ν 1 + (3 : ℝ) / 1000 * ν 2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, table1Matrix_apply, Fin.val_succ, Fin.val_zero,
      Fin.val_one, Fin.val_two]
  constructor
  · intro h
    have h0 : ((table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4))ᵀ *ᵥ ν) 0 = 0 :=
      congrFun h 0
    rw [heval] at h0
    linarith
  · intro h
    ext j
    fin_cases j
    rw [Pi.zero_apply]
    change ((table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4))ᵀ *ᵥ ν) 0 = 0
    rw [heval]
    linarith

private lemma table1_predators_nonOrthogonal :
    ∀ ν ∈ team (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4)),
      dotProduct ν (table1Growth ∘ Fin.succ) ≠ 0 := by
  intro ν hν
  obtain ⟨hν_null, hν_ne, hν_min⟩ := mem_team_iff_minimal_support.mp hν
  have heq : 23 * ν 0 + 35 * ν 1 + 30 * ν 2 = 0 := table1_predSub_mem_nullSpace_iff.mp hν_null
  have hzero_coord : ν 0 = 0 ∨ ν 1 = 0 ∨ ν 2 = 0 := by
    by_contra h
    push Not at h
    let η : Fin 3 → ℝ := ![35, -23, 0]
    have hη_null : η ∈ nullSpace (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4)) := by
      rw [table1_predSub_mem_nullSpace_iff]
      norm_num [η]
    have hη_ne : η ≠ 0 := by
      intro h0
      have := congrFun h0 0
      norm_num [η] at this
    have hsub : Function.support η ⊆ Function.support ν := by
      intro i hi
      fin_cases i
      · exact Function.mem_support.mpr h.1
      · exact Function.mem_support.mpr h.2.1
      · simp [η] at hi
    have hsupp := hν_min η hη_null hη_ne hsub
    have h2 : (2 : Fin 3) ∈ Function.support η := hsupp.symm ▸ Function.mem_support.mpr h.2.2
    simp [η] at h2
  have hdot :
      dotProduct ν (table1Growth ∘ Fin.succ) =
        -(29 : ℝ) / 100 * ν 0 - (3 : ℝ) / 10 * ν 1 - (31 : ℝ) / 100 * ν 2 := by
    simp only [dotProduct, Function.comp_apply, Fin.sum_univ_three, table1Growth_apply]
    norm_num
    ring
  rw [hdot]
  rcases hzero_coord with h0 | h1 | h2
  · have h2ne : ν 2 ≠ 0 := by
      intro hz
      have h1z : ν 1 = 0 := by linarith
      exact hν_ne (funext fun i ↦ by fin_cases i <;> assumption)
    intro hd
    apply h2ne
    linarith
  · have h2ne : ν 2 ≠ 0 := by
      intro hz
      have h0z : ν 0 = 0 := by linarith
      exact hν_ne (funext fun i ↦ by fin_cases i <;> assumption)
    intro hd
    apply h2ne
    linarith
  · have h1ne : ν 1 ≠ 0 := by
      intro hz
      have h0z : ν 0 = 0 := by linarith
      exact hν_ne (funext fun i ↦ by fin_cases i <;> assumption)
    intro hd
    apply h1ne
    linarith

/-- Joint intended-domain witness for the concrete four-species three-predator one-prey trophic
model: the system is trophic, `table1Init` lies in `posOrthant 4`, and there exists a global
bounded positive Lotka-Volterra trajectory starting at `table1Init` along which at least two of
the three predator species die out exponentially fast. -/
theorem table1_trophic_and_dieOut_joint_witness :
    IsTrophic table1Matrix table1Growth ∧
    table1Init ∈ posOrthant 4 ∧
    ∃ X : ℝ → Fin 4 → ℝ,
      X 0 = table1Init ∧
      IsLVTrajectory table1Matrix table1Growth 0 X ∧
      (∀ t ≥ 0, X t ∈ posOrthant 4) ∧
      (∃ β : ℝ, ∀ t ≥ 0, ∀ i : Fin 4, X t i ≤ β) ∧
      DiesOutExponentially 2 (fun t (i : Fin 3) ↦ X t i.succ) := by
  have hcol_inj : Function.Injective (![0] : Fin 1 → Fin 4) := fun a b _ ↦ Subsingleton.elim a b
  obtain ⟨-, -, hpos_ex, hdie⟩ :=
    trophic_bipartite_subsystem_dieOut table1_isTrophic Fin.succ (![0] : Fin 1 → Fin 4)
      hcol_inj (by decide : 1 < 3) table1Matrix_pred_zero
  obtain ⟨X, hX0, hX_traj, hX_pos⟩ := hpos_ex table1Init table1Init_mem_posOrthant
  have hX_bdd := lvTrajectory_isBounded_of_trophic table1_isTrophic hX_traj
  have hX_die := (hdie table1_predators_nonOrthogonal X hX_traj).2
  exact ⟨table1_isTrophic, table1Init_mem_posOrthant, X, hX0, hX_traj, hX_pos, hX_bdd, hX_die⟩

/-- Strict efficiency ordering `c₂ / s₂₁ < c₄ / s₄₁ < c₃ / s₃₁` of the three predators in the
concrete four-species model, identifying predator `2` (species `x₃`) as the unique survivor. -/
theorem table1_predator_ratio_ordering :
    table1Growth 1 / table1Matrix 1 0 < table1Growth 3 / table1Matrix 3 0 ∧
    table1Growth 3 / table1Matrix 3 0 < table1Growth 2 / table1Matrix 2 0 := by
  norm_num [table1Growth_apply, table1Matrix_apply]

/-- Along any positive forward Lotka-Volterra trajectory of the concrete four-species model,
predators `1` (`x₂`) and `3` (`x₄`) both die out exponentially fast and converge to `0`. -/
theorem table1_predators_1_and_3_dieOut {X : ℝ → Fin 4 → ℝ}
    (hX : IsLVTrajectory table1Matrix table1Growth 0 X)
    (hpos : ∀ t ≥ 0, X t ∈ posOrthant 4) :
    ∃ (a b : ℝ), 0 < b ∧
      (∀ t ≥ 0, X t 1 ≤ Real.exp (a - b * t) ∧ X t 3 ≤ Real.exp (a - b * t)) ∧
      Tendsto (fun t ↦ X t 1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ X t 3) atTop (𝓝 0) := by
  classical
  have hcol_inj : Function.Injective (![0] : Fin 1 → Fin 4) := fun a b _ ↦ Subsingleton.elim a b
  obtain ⟨β, hβ⟩ := lvTrajectory_isBounded_of_trophic table1_isTrophic hX
  have hres_nonneg := hX.submatrix_toNonnegResourceSolution Fin.succ (![0] : Fin 1 → Fin 4)
    hcol_inj table1Matrix_pred_zero
  have hres_pos :
      IsPosResourceSolution (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4))
        (table1Growth ∘ Fin.succ) (fun t j ↦ X t ((![0] : Fin 1 → Fin 4) j))
        (fun t i ↦ X t i.succ) := by
    have hsol := isResourceSolutionOn_iff.mp (isNonnegResourceSolution_iff.mp hres_nonneg)
    exact isPosResourceSolution_iff.mpr (isResourceSolutionOn_iff.mpr
      ⟨hsol.1, fun t ht ↦ mem_posOrthant_iff.mpr fun i ↦ mem_posOrthant_iff.mp (hpos t ht) i.succ,
        hsol.2.2⟩)
  have hbdd :
      IsBoundedPosResourceSolution (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4))
        (table1Growth ∘ Fin.succ) (fun t j ↦ X t ((![0] : Fin 1 → Fin 4) j))
        (fun t i ↦ X t i.succ) β :=
    isBoundedPosResourceSolution_iff.mpr ⟨hres_pos, fun t ht i ↦ hβ t ht i.succ⟩
  let ν₁ : Fin 3 → ℝ := ![35, -23, 0]
  let ν₃ : Fin 3 → ℝ := ![0, -30, 35]
  have hν₁_null : ν₁ ∈ nullSpace (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4)) := by
    rw [table1_predSub_mem_nullSpace_iff]; norm_num [ν₁]
  have hν₃_null : ν₃ ∈ nullSpace (table1Matrix.submatrix Fin.succ (![0] : Fin 1 → Fin 4)) := by
    rw [table1_predSub_mem_nullSpace_iff]; norm_num [ν₃]
  have hν₁_dot : dotProduct ν₁ (table1Growth ∘ Fin.succ) < 0 := by
    simp only [dotProduct, Function.comp_apply, Fin.sum_univ_three, ν₁, table1Growth_apply]
    norm_num
  have hν₃_dot : dotProduct ν₃ (table1Growth ∘ Fin.succ) < 0 := by
    simp only [dotProduct, Function.comp_apply, Fin.sum_univ_three, ν₃, table1Growth_apply]
    norm_num
  obtain ⟨hP₁, hb₁_pos, hdec₁⟩ := lemma_dieOut_lyapunov hbdd hν₁_null hν₁_dot
  obtain ⟨hP₃, hb₃_pos, hdec₃⟩ := lemma_dieOut_lyapunov hbdd hν₃_null hν₃_dot
  have hP₁_eq : posSupport ν₁ = {0} := by
    ext i
    rw [mem_posSupport_iff, Finset.mem_singleton]
    fin_cases i <;> norm_num [ν₁]
  have hP₃_eq : posSupport ν₃ = {2} := by
    ext i
    rw [mem_posSupport_iff, Finset.mem_singleton]
    fin_cases i <;> norm_num [ν₃]
  let a₁ : ℝ := dieOutA ν₁ (fun i : Fin 3 ↦ X 0 i.succ) β
  let b₁ : ℝ := dieOutB ν₁ (table1Growth ∘ Fin.succ)
  let a₃ : ℝ := dieOutA ν₃ (fun i : Fin 3 ↦ X 0 i.succ) β
  let b₃ : ℝ := dieOutB ν₃ (table1Growth ∘ Fin.succ)
  let a : ℝ := max a₁ a₃
  let b : ℝ := min b₁ b₃
  have hb_pos : 0 < b := lt_min hb₁_pos hb₃_pos
  have hbound : ∀ t ≥ 0, X t 1 ≤ Real.exp (a - b * t) ∧ X t 3 ≤ Real.exp (a - b * t) := by
    intro t ht
    have h1 : X t 1 ≤ Real.exp (a₁ - b₁ * t) := by
      have h := hdec₁ t ht
      have hinf : (posSupport ν₁).inf' hP₁ (fun i : Fin 3 ↦ X t i.succ) = X t 1 := by
        simp [hP₁_eq]
      simpa [hinf, a₁, b₁] using h
    have h3 : X t 3 ≤ Real.exp (a₃ - b₃ * t) := by
      have h := hdec₃ t ht
      have hinf : (posSupport ν₃).inf' hP₃ (fun i : Fin 3 ↦ X t i.succ) = X t 3 := by
        simp [hP₃_eq]
      simpa [hinf, a₃, b₃] using h
    have ha₁ : a₁ - b₁ * t ≤ a - b * t := by
      have hm : b * t ≤ b₁ * t := mul_le_mul_of_nonneg_right (min_le_left b₁ b₃) ht
      linarith [le_max_left a₁ a₃]
    have ha₃ : a₃ - b₃ * t ≤ a - b * t := by
      have hm : b * t ≤ b₃ * t := mul_le_mul_of_nonneg_right (min_le_right b₁ b₃) ht
      linarith [le_max_right a₁ a₃]
    exact ⟨h1.trans (Real.exp_le_exp.mpr ha₁), h3.trans (Real.exp_le_exp.mpr ha₃)⟩
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (a - b * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -b * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb_pos) tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ a + -b * t) atTop atBot :=
      tendsto_atBot_add_const_left atTop a h1
    convert Real.tendsto_exp_atBot.comp h2 using 1
    ext t
    simp only [Function.comp_apply]
    ring_nf
  refine ⟨a, b, hb_pos, hbound, ?_, ?_⟩
  · exact squeeze_zero'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (mem_posOrthant_iff.mp (hpos t ht) 1).le)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hbound t ht).1)
      hexp_zero
  · exact squeeze_zero'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (mem_posOrthant_iff.mp (hpos t ht) 3).le)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hbound t ht).2)
      hexp_zero

end Table1Model

/-! ### Part 3: The 14-Species Trophic Ecosystem and Generic Team Count -/

section Ecosystem14

/-- Embedding of the eight focal blue species (`3..10` in 0-based indexing, species `4..11` in
1-based indexing) into `Fin 14`. -/
def blueIdx14 : Fin 8 → Fin 14 := fun i ↦ ⟨(i : ℕ) + 3, by omega⟩

/-- Definitional unfolding of `blueIdx14`. -/
theorem blueIdx14_def : blueIdx14 = fun i : Fin 8 ↦ ⟨(i : ℕ) + 3, by omega⟩ := by
  rfl

@[simp, grind =]
theorem blueIdx14_apply (i : Fin 8) : blueIdx14 i = ⟨(i : ℕ) + 3, by omega⟩ := by
  rfl

/-- Embedding of the five red resource/predator species (`0, 1, 2, 11, 12` in 0-based indexing,
species `1, 2, 3, 12, 13` in 1-based indexing) into `Fin 14`. -/
def redIdx14 : Fin 5 → Fin 14 := ![0, 1, 2, 11, 12]

/-- Definitional unfolding of `redIdx14`. -/
theorem redIdx14_def : redIdx14 = ![0, 1, 2, 11, 12] := by
  rfl

@[simp, grind =]
theorem redIdx14_apply (j : Fin 5) : redIdx14 j = (![0, 1, 2, 11, 12] : Fin 5 → Fin 14) j := by
  rfl

/-- `redIdx14` is injective. -/
theorem injective_redIdx14 : Function.Injective redIdx14 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [redIdx14_apply]

/-- General graph theorem for the 14-species trophic ecosystem: for any trophic `14 × 14`
Lotka-Volterra system `(S, C)` in which the eight blue nodes interact only with the five red
nodes, the focal `8 × 5` submatrix has left nullity at least `3`, the system admits a bounded
globally attracting trapping region, every positive initial state has a global bounded positive
trajectory, and whenever the blue growth rates are non-orthogonal to the focal team, at least `3`
of the `8` blue species die out exponentially fast along every forward trajectory. -/
theorem ecosystem14_general_trophic_dieOut
    {S : Matrix (Fin 14) (Fin 14) ℝ} {C : Fin 14 → ℝ}
    (hT : IsTrophic S C)
    (hzero : ∀ (i : Fin 8) (k : Fin 14), k ∉ Set.range redIdx14 →
      S (blueIdx14 i) k = 0) :
    3 ≤ Module.finrank ℝ (nullSpace (S.submatrix blueIdx14 redIdx14)) ∧
    (∃ Γ : Set (Fin 14 → ℝ), IsGloballyAttractingTrappingRegion S C Γ) ∧
    (∀ x₀ ∈ posOrthant 14, ∃ X : ℝ → Fin 14 → ℝ,
      X 0 = x₀ ∧ IsLVTrajectory S C 0 X ∧ (∀ t ≥ 0, X t ∈ posOrthant 14) ∧
      (∃ β : ℝ, ∀ t ≥ 0, ∀ i : Fin 14, X t i ≤ β)) ∧
    ((∀ ν ∈ team (S.submatrix blueIdx14 redIdx14),
        dotProduct ν (C ∘ blueIdx14) ≠ 0) →
      ∀ X : ℝ → Fin 14 → ℝ, IsLVTrajectory S C 0 X →
        DiesOutExponentially 3 (fun t (i : Fin 8) ↦ X t (blueIdx14 i))) := by
  obtain ⟨⟨_, hdim⟩, -, hpos_ex, hdie⟩ :=
    trophic_bipartite_subsystem_dieOut hT blueIdx14 redIdx14 injective_redIdx14
      (by decide : 5 < 8) hzero
  refine ⟨hdim, trophic_exists_globallyAttractingTrappingRegion hT, ?_, ?_⟩
  · intro x₀ hx₀
    obtain ⟨X, h0, htraj, hpos⟩ := hpos_ex x₀ hx₀
    exact ⟨X, h0, htraj, hpos, lvTrajectory_isBounded_of_trophic hT htraj⟩
  · intro hC X hX
    exact (hdie hC X hX).2

/-- Positive interaction magnitudes for the `8 × 5` blue-red submatrix of the concrete 14-species
trophic ecosystem. -/
def ecosystem14SubMag (r : Fin 8) (c : Fin 5) : ℝ :=
  if r.1 < 5 then (if r.1 = c.1 then 2 else 1)
  else if r.1 = 5 then (if c.1 < 2 then 3 else 2)
  else if r.1 = 6 then (if c.1 = 1 ∨ c.1 = 2 then 3 else 2)
  else (if c.1 < 3 then 2 else 3)

/-- Definitional unfolding of `ecosystem14SubMag`. -/
theorem ecosystem14SubMag_def :
    ecosystem14SubMag = fun r c ↦
      if r.1 < 5 then (if r.1 = c.1 then (2 : ℝ) else 1)
      else if r.1 = 5 then (if c.1 < 2 then 3 else 2)
      else if r.1 = 6 then (if c.1 = 1 ∨ c.1 = 2 then 3 else 2)
      else (if c.1 < 3 then 2 else 3) := by
  rfl

@[simp, grind =]
theorem ecosystem14SubMag_apply (r : Fin 8) (c : Fin 5) :
    ecosystem14SubMag r c =
      if r.1 < 5 then (if r.1 = c.1 then (2 : ℝ) else 1)
      else if r.1 = 5 then (if c.1 < 2 then 3 else 2)
      else if r.1 = 6 then (if c.1 = 1 ∨ c.1 = 2 then 3 else 2)
      else (if c.1 < 3 then 2 else 3) := by
  rfl

private lemma ecosystem14SubMag_pos (r : Fin 8) (c : Fin 5) : 0 < ecosystem14SubMag r c := by
  rw [ecosystem14SubMag_apply]
  split_ifs <;> norm_num

/-- Strict lower-triangular predator-gain coefficients (`j < i`) of the concrete 14-species
trophic ecosystem. -/
def ecosystem14Lower (i j : Fin 14) : ℝ :=
  if i.1 = 1 ∧ j.1 = 0 then 1
  else if i.1 = 2 ∧ j.1 = 1 then 1
  else if hi : 3 ≤ i.1 ∧ i.1 ≤ 10 then
    if hj : j.1 < 3 then ecosystem14SubMag ⟨i.1 - 3, by omega⟩ ⟨j.1, by omega⟩ else 0
  else if hi : i.1 = 11 ∨ i.1 = 12 then
    if j.1 < 3 then 1
    else if hj : 3 ≤ j.1 ∧ j.1 ≤ 10 then
      ecosystem14SubMag ⟨j.1 - 3, by omega⟩ ⟨i.1 - 8, by omega⟩
    else if i.1 = 12 ∧ j.1 = 11 then 1
    else 0
  else if i.1 = 13 ∧ (j.1 = 11 ∨ j.1 = 12) then 1
  else 0

/-- Definitional unfolding of `ecosystem14Lower`. -/
theorem ecosystem14Lower_def :
    ecosystem14Lower = fun i j : Fin 14 ↦
      if i.1 = 1 ∧ j.1 = 0 then 1
      else if i.1 = 2 ∧ j.1 = 1 then 1
      else if hi : 3 ≤ i.1 ∧ i.1 ≤ 10 then
        if hj : j.1 < 3 then ecosystem14SubMag ⟨i.1 - 3, by omega⟩ ⟨j.1, by omega⟩ else 0
      else if hi : i.1 = 11 ∨ i.1 = 12 then
        if j.1 < 3 then 1
        else if hj : 3 ≤ j.1 ∧ j.1 ≤ 10 then
          ecosystem14SubMag ⟨j.1 - 3, by omega⟩ ⟨i.1 - 8, by omega⟩
        else if i.1 = 12 ∧ j.1 = 11 then 1
        else 0
      else if i.1 = 13 ∧ (j.1 = 11 ∨ j.1 = 12) then 1
      else 0 := by
  rfl

@[simp, grind =]
theorem ecosystem14Lower_apply (i j : Fin 14) :
    ecosystem14Lower i j =
      if i.1 = 1 ∧ j.1 = 0 then 1
      else if i.1 = 2 ∧ j.1 = 1 then 1
      else if hi : 3 ≤ i.1 ∧ i.1 ≤ 10 then
        if hj : j.1 < 3 then ecosystem14SubMag ⟨i.1 - 3, by omega⟩ ⟨j.1, by omega⟩ else 0
      else if hi : i.1 = 11 ∨ i.1 = 12 then
        if j.1 < 3 then 1
        else if hj : 3 ≤ j.1 ∧ j.1 ≤ 10 then
          ecosystem14SubMag ⟨j.1 - 3, by omega⟩ ⟨i.1 - 8, by omega⟩
        else if i.1 = 12 ∧ j.1 = 11 then 1
        else 0
      else if i.1 = 13 ∧ (j.1 = 11 ∨ j.1 = 12) then 1
      else 0 := by
  rfl

private lemma ecosystem14Lower_nonneg (i j : Fin 14) : 0 ≤ ecosystem14Lower i j := by
  rw [ecosystem14Lower_apply]
  split_ifs
  · norm_num
  · norm_num
  · exact (ecosystem14SubMag_pos _ _).le
  · exact le_rfl
  · norm_num
  · exact (ecosystem14SubMag_pos _ _).le
  · norm_num
  · exact le_rfl
  · norm_num
  · exact le_rfl

/-- Concrete non-degenerate `14 × 14` trophic interaction matrix matching every directed edge,
self-loop, and trophic level sign of the 14-species ecosystem graph. -/
def ecosystem14Matrix : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if 3 ≤ i.1 ∧ i.1 ≤ 10 then 0 else -1)
    else if j < i then ecosystem14Lower i j
    else -ecosystem14Lower j i

/-- Definitional unfolding of `ecosystem14Matrix`. -/
theorem ecosystem14Matrix_def :
    ecosystem14Matrix = Matrix.of fun i j ↦
      if i = j then (if 3 ≤ i.1 ∧ i.1 ≤ 10 then 0 else -1)
      else if j < i then ecosystem14Lower i j
      else -ecosystem14Lower j i := by
  rfl

@[simp, grind =]
theorem ecosystem14Matrix_apply (i j : Fin 14) :
    ecosystem14Matrix i j =
      if i = j then (if 3 ≤ i.1 ∧ i.1 ≤ 10 then 0 else -1)
      else if j < i then ecosystem14Lower i j
      else -ecosystem14Lower j i := by
  rfl

/-- Concrete intrinsic growth-rate vector for the 14-species trophic ecosystem: positive (`1`) on
the three lower red prey `{0, 1, 2}`, strictly negative on the eight blue species `{3..10}`, and
negative (`-1`) on the upper predators `{11, 12, 13}`. -/
def ecosystem14Growth : Fin 14 → ℝ :=
  ![1, 1, 1, -1, -2, -4, -1, -2, -10, -10, -10, -1, -1, -1]

/-- Definitional unfolding of `ecosystem14Growth`. -/
theorem ecosystem14Growth_def :
    ecosystem14Growth = ![1, 1, 1, -1, -2, -4, -1, -2, -10, -10, -10, -1, -1, -1] := by
  rfl

@[simp, grind =]
theorem ecosystem14Growth_apply (i : Fin 14) :
    ecosystem14Growth i =
      (![1, 1, 1, -1, -2, -4, -1, -2, -10, -10, -10, -1, -1, -1] : Fin 14 → ℝ) i := by
  rfl

/-- The concrete 14-species ecosystem satisfies the trophic conditions `(T1)` and `(T2)`. -/
theorem ecosystem14_isTrophic : IsTrophic ecosystem14Matrix ecosystem14Growth := by
  rw [isTrophic_iff]
  constructor
  · intro n hc
    rw [ecosystem14Matrix_apply]
    simp only [↓reduceIte]
    fin_cases n <;>
      first
      | (exfalso; norm_num [ecosystem14Growth_apply] at hc; done)
      | norm_num
  · intro n m hpos
    rw [ecosystem14Matrix_apply] at hpos
    by_cases hnm : n = m
    · simp only [hnm, ↓reduceIte] at hpos
      split_ifs at hpos <;> norm_num at hpos
    · simp only [hnm, ↓reduceIte] at hpos
      by_cases hlt : m < n
      · simp only [hlt, ↓reduceIte] at hpos
        refine ⟨hlt, ?_⟩
        rw [ecosystem14Matrix_apply]
        have hmn_ne : m ≠ n := ne_comm.mp hnm
        have hnot_lt : ¬ n < m := not_lt.mpr hlt.le
        simp only [hmn_ne, hnot_lt, ↓reduceIte]
        linarith
      · simp only [hlt, ↓reduceIte] at hpos
        linarith [ecosystem14Lower_nonneg m n]

/-- In `ecosystem14Matrix`, the eight blue species interact exclusively with the five red
nodes. -/
theorem ecosystem14Matrix_blue_zero (i : Fin 8) (k : Fin 14)
    (hk : k ∉ Set.range redIdx14) :
    ecosystem14Matrix (blueIdx14 i) k = 0 := by
  have hk_ne : k.1 ≠ 0 ∧ k.1 ≠ 1 ∧ k.1 ≠ 2 ∧ k.1 ≠ 11 ∧ k.1 ≠ 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hk ⟨0, Fin.ext h.symm⟩
    · intro h; exact hk ⟨1, Fin.ext h.symm⟩
    · intro h; exact hk ⟨2, Fin.ext h.symm⟩
    · intro h; exact hk ⟨3, Fin.ext h.symm⟩
    · intro h; exact hk ⟨4, Fin.ext h.symm⟩
  have hbi : 3 ≤ (blueIdx14 i).1 ∧ (blueIdx14 i).1 ≤ 10 := by
    simp only [blueIdx14_apply]; omega
  rw [ecosystem14Matrix_apply]
  by_cases h1 : blueIdx14 i = k
  · simp only [h1, ↓reduceIte]
    have hki : 3 ≤ k.1 ∧ k.1 ≤ 10 := h1 ▸ hbi
    simp only [hki, and_self, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < blueIdx14 i
    · simp only [h2, ↓reduceIte, ecosystem14Lower_apply]
      split_ifs <;> first | rfl | omega
    · simp only [h2, ↓reduceIte, ecosystem14Lower_apply, neg_eq_zero]
      split_ifs <;> first | rfl | omega

private lemma ecosystem14_submatrix_apply (r : Fin 8) (c : Fin 5) :
    (ecosystem14Matrix.submatrix blueIdx14 redIdx14) r c =
      if c.1 < 3 then ecosystem14SubMag r c else -ecosystem14SubMag r c := by
  rw [Matrix.submatrix_apply, ecosystem14Matrix_apply]
  have hbr_val : (blueIdx14 r).1 = r.1 + 3 := by simp [blueIdx14_apply]
  by_cases hc : c.1 < 3
  · have hrc_val : (redIdx14 c).1 = c.1 := by
      fin_cases c <;> simp [redIdx14_apply] at hc ⊢
    have hne : blueIdx14 r ≠ redIdx14 c := by
      intro h; have := congrArg Fin.val h; omega
    have hlt : redIdx14 c < blueIdx14 r := by
      change (redIdx14 c).1 < (blueIdx14 r).1; omega
    simp only [hne, hlt, hc, ↓reduceIte]
    rw [ecosystem14Lower_apply]
    split_ifs <;> first | omega | exact (congrArg₂ ecosystem14SubMag
      (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · have hrc_val : (redIdx14 c).1 = c.1 + 8 := by
      fin_cases c <;> simp [redIdx14_apply] at hc ⊢
    have hne : blueIdx14 r ≠ redIdx14 c := by
      intro h; have := congrArg Fin.val h; omega
    have hlt : ¬ redIdx14 c < blueIdx14 r := by
      change ¬ (redIdx14 c).1 < (blueIdx14 r).1; omega
    simp only [hne, hlt, hc, ↓reduceIte, neg_inj]
    rw [ecosystem14Lower_apply]
    split_ifs <;> first | omega | exact (congrArg₂ ecosystem14SubMag
      (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

private lemma ecosystem14_nullSpace_mem_iff {ν : Fin 8 → ℝ} :
    ν ∈ nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14) ↔
      ν 0 = -ν 5 ∧ ν 1 = -ν 5 - ν 6 ∧ ν 2 = -ν 6 ∧ ν 3 = -ν 7 ∧ ν 4 = -ν 7 := by
  rw [mem_nullSpace_iff]
  have hcol : ∀ c : Fin 5,
      ((ecosystem14Matrix.submatrix blueIdx14 redIdx14)ᵀ *ᵥ ν) c =
        ∑ r : Fin 8,
          (if c.1 < 3 then ecosystem14SubMag r c else -ecosystem14SubMag r c) * ν r := by
    intro c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ecosystem14_submatrix_apply]
  have heval : ∀ c : Fin 5,
      ((ecosystem14Matrix.submatrix blueIdx14 redIdx14)ᵀ *ᵥ ν) c =
        (![2 * ν 0 + ν 1 + ν 2 + ν 3 + ν 4 + 3 * ν 5 + 2 * ν 6 + 2 * ν 7,
           ν 0 + 2 * ν 1 + ν 2 + ν 3 + ν 4 + 3 * ν 5 + 3 * ν 6 + 2 * ν 7,
           ν 0 + ν 1 + 2 * ν 2 + ν 3 + ν 4 + 2 * ν 5 + 3 * ν 6 + 2 * ν 7,
           -ν 0 - ν 1 - ν 2 - 2 * ν 3 - ν 4 - 2 * ν 5 - 2 * ν 6 - 3 * ν 7,
           -ν 0 - ν 1 - ν 2 - ν 3 - 2 * ν 4 - 2 * ν 5 - 2 * ν 6 - 3 * ν 7] : Fin 5 → ℝ) c := by
    intro c
    rw [hcol, Fin.sum_univ_eight]
    fin_cases c <;> simp [ecosystem14SubMag_apply] <;> ring
  constructor
  · intro h
    have h0 := congrFun h 0; rw [heval, Pi.zero_apply] at h0; simp at h0
    have h1 := congrFun h 1; rw [heval, Pi.zero_apply] at h1; simp at h1
    have h2 := congrFun h 2; rw [heval, Pi.zero_apply] at h2; simp at h2
    have h3 := congrFun h 3; rw [heval, Pi.zero_apply] at h3; simp at h3
    have h4 := congrFun h 4; rw [heval, Pi.zero_apply] at h4; simp at h4
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨e0, e1, e2, e3, e4⟩
    ext c
    rw [heval, Pi.zero_apply]
    fin_cases c <;> (simp; linarith)

/-- The focal `8 × 5` submatrix of `ecosystem14Matrix` has left null space of exact dimension
`3`. -/
theorem ecosystem14_finrank_nullSpace_eq_three :
    Module.finrank ℝ (nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14)) = 3 := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14) :=
    { toFun := fun v ↦
        ⟨![v 0, v 0 + v 1, v 1, v 2, v 2, -v 0, -v 1, -v 2], by
          rw [ecosystem14_nullSpace_mem_iff]
          simp⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [mul_add]
      invFun := fun ν ↦ ![ν.1 0, ν.1 2, ν.1 3]
      left_inv := fun v ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun ν ↦ by
        obtain ⟨e0, e1, e2, e3, e4⟩ := ecosystem14_nullSpace_mem_iff.mp ν.2
        apply Subtype.ext
        ext i
        fin_cases i <;> simp <;> linarith }
  calc Module.finrank ℝ (nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14))
      = Module.finrank ℝ (Fin 3 → ℝ) := e.symm.finrank_eq
    _ = 3 := Module.finrank_fin_fun ℝ

/-- Every minimal-support null vector in the focal team of `ecosystem14Matrix` is non-orthogonal
to the focal blue growth vector `ecosystem14Growth ∘ blueIdx14`. -/
theorem ecosystem14_team_nonOrthogonal :
    ∀ ν ∈ team (ecosystem14Matrix.submatrix blueIdx14 redIdx14),
      dotProduct ν (ecosystem14Growth ∘ blueIdx14) ≠ 0 := by
  intro ν hν
  obtain ⟨hν_null, hν_ne, hν_min⟩ := mem_team_iff_minimal_support.mp hν
  obtain ⟨e0, e1, e2, e3, e4⟩ := ecosystem14_nullSpace_mem_iff.mp hν_null
  have hdot :
      dotProduct ν (ecosystem14Growth ∘ blueIdx14) =
        -ν 0 - 2 * ν 1 - 4 * ν 2 - ν 3 - 2 * ν 4 - 10 * ν 5 - 10 * ν 6 - 10 * ν 7 := by
    simp only [dotProduct, Function.comp_apply, Fin.sum_univ_eight, blueIdx14_apply,
      ecosystem14Growth_apply]
    norm_num
    ring
  rw [hdot]
  by_cases hc : ν 3 ≠ 0
  · let η : Fin 8 → ℝ := ![0, 0, 0, ν 3, ν 3, 0, 0, -ν 3]
    have hη_null : η ∈ nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14) := by
      rw [ecosystem14_nullSpace_mem_iff]
      simp [η]
    have hη_ne : η ≠ 0 := by
      intro h0
      exact hc (by simpa [η] using congrFun h0 3)
    have hsub : Function.support η ⊆ Function.support ν := by
      intro i hi
      rw [Function.mem_support]
      fin_cases i
      · simp [η] at hi
      · simp [η] at hi
      · simp [η] at hi
      · exact hc
      · change ν 4 ≠ 0; intro h4; exact hc (by linarith)
      · simp [η] at hi
      · simp [η] at hi
      · change ν 7 ≠ 0; intro h7; exact hc (by linarith)
    have hsupp := hν_min η hη_null hη_ne hsub
    have hν0 : ν 0 = 0 := by
      by_contra h0
      have : (0 : Fin 8) ∈ Function.support η := hsupp.symm ▸ Function.mem_support.mpr h0
      simp [η] at this
    have hν2 : ν 2 = 0 := by
      by_contra h2
      have : (2 : Fin 8) ∈ Function.support η := hsupp.symm ▸ Function.mem_support.mpr h2
      simp [η] at this
    intro hd
    apply hc
    linarith
  · push Not at hc
    by_cases ha : ν 0 = 0
    · have hb : ν 2 ≠ 0 := by
        intro hb0
        have h1 : ν 1 = 0 := by linarith
        have h4 : ν 4 = 0 := by linarith
        have h5 : ν 5 = 0 := by linarith
        have h6 : ν 6 = 0 := by linarith
        have h7 : ν 7 = 0 := by linarith
        apply hν_ne
        ext i
        rw [Pi.zero_apply]
        fin_cases i <;> assumption
      intro hd
      apply hb
      linarith
    · by_cases hb : ν 2 = 0
      · intro hd
        apply ha
        linarith
      · by_cases hab : ν 1 = 0
        · intro hd
          apply ha
          linarith
        · let η : Fin 8 → ℝ := ![ν 0, ν 0, 0, 0, 0, -ν 0, 0, 0]
          have hη_null : η ∈ nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14) := by
            rw [ecosystem14_nullSpace_mem_iff]
            simp [η]
          have hη_ne : η ≠ 0 := by
            intro h0
            exact ha (by simpa [η] using congrFun h0 0)
          have hsub : Function.support η ⊆ Function.support ν := by
            intro i hi
            rw [Function.mem_support]
            fin_cases i
            · exact ha
            · exact hab
            · simp [η] at hi
            · simp [η] at hi
            · simp [η] at hi
            · change ν 5 ≠ 0; intro h5; exact ha (by linarith)
            · simp [η] at hi
            · simp [η] at hi
          have hsupp := hν_min η hη_null hη_ne hsub
          have h2 : (2 : Fin 8) ∈ Function.support η := hsupp.symm ▸ Function.mem_support.mpr hb
          simp [η] at h2

/-- Concrete non-degenerate intended-domain witness for the 14-species trophic ecosystem:
`ecosystem14Matrix` and `ecosystem14Growth` satisfy the trophic conditions, restrict the eight
blue nodes to the five red nodes, have exact focal nullity `3` with non-orthogonality across the
entire minimal-support team, possess a bounded globally attracting trapping region, and guarantee
that every positive initial state yields a global bounded positive trajectory in which at least
`3` of the `8` blue species die out exponentially fast. -/
theorem ecosystem14_concrete_joint_witness :
    IsTrophic ecosystem14Matrix ecosystem14Growth ∧
    (∀ (i : Fin 8) (k : Fin 14), k ∉ Set.range redIdx14 →
      ecosystem14Matrix (blueIdx14 i) k = 0) ∧
    Module.finrank ℝ (nullSpace (ecosystem14Matrix.submatrix blueIdx14 redIdx14)) = 3 ∧
    (∀ ν ∈ team (ecosystem14Matrix.submatrix blueIdx14 redIdx14),
      dotProduct ν (ecosystem14Growth ∘ blueIdx14) ≠ 0) ∧
    (∃ Γ : Set (Fin 14 → ℝ),
      IsGloballyAttractingTrappingRegion ecosystem14Matrix ecosystem14Growth Γ) ∧
    ∀ x₀ ∈ posOrthant 14, ∃ X : ℝ → Fin 14 → ℝ,
      X 0 = x₀ ∧
      IsLVTrajectory ecosystem14Matrix ecosystem14Growth 0 X ∧
      (∀ t ≥ 0, X t ∈ posOrthant 14) ∧
      (∃ β : ℝ, ∀ t ≥ 0, ∀ i : Fin 14, X t i ≤ β) ∧
      DiesOutExponentially 3 (fun t (i : Fin 8) ↦ X t (blueIdx14 i)) := by
  obtain ⟨-, htrap, hpos_ex, hdie⟩ :=
    ecosystem14_general_trophic_dieOut ecosystem14_isTrophic ecosystem14Matrix_blue_zero
  refine ⟨ecosystem14_isTrophic, ecosystem14Matrix_blue_zero,
    ecosystem14_finrank_nullSpace_eq_three, ecosystem14_team_nonOrthogonal, htrap, ?_⟩
  intro x₀ hx₀
  obtain ⟨X, h0, htraj, hpos, hbdd⟩ := hpos_ex x₀ hx₀
  exact ⟨X, h0, htraj, hpos, hbdd, hdie ecosystem14_team_nonOrthogonal X htraj⟩

/-! ### Generic Minimal-Support Team Cardinality -/

private lemma mem_nullSpace_iff_sum_smul {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {ν : Fin d → ℝ} :
    ν ∈ nullSpace S ↔ ∑ i : Fin d, ν i • S i = 0 := by
  rw [mem_nullSpace_iff_vecMul]
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  · intro h
    ext j
    have hj := congrFun h j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj

/-- Under the generic-position condition that every `d'` rows of a `d × d'` matrix `S` (`d' < d`)
are linearly independent, the minimal-support team `team S` realizes `Nat.choose d (d' + 1)`
distinct supports (one for each `(d' + 1)`-element subset of `Fin d`). -/
theorem ncard_support_image_team_of_generic {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    (hd : d' < d)
    (hgen : ∀ I : Finset (Fin d), I.card = d' → LinearIndependent ℝ (fun i : I ↦ S i.1)) :
    (Function.support '' team S).ncard = Nat.choose d (d' + 1) := by
  classical
  have hcard_ge : ∀ {ν : Fin d → ℝ}, ν ∈ nullSpace S → ν ≠ 0 →
      d' + 1 ≤ (Function.support ν).toFinset.card := by
    intro ν hν hne
    by_contra hlt
    have hle : (Function.support ν).toFinset.card ≤ d' := by omega
    have hd_le : d' ≤ Fintype.card (Fin d) := by
      simp [Fintype.card_fin]
      omega
    obtain ⟨I, hsubI, hIcard⟩ := Finset.exists_superset_card_eq hle hd_le
    have hsum : ∑ i : I, ν i.1 • S i.1 = 0 := by
      have h1 : ∑ i : I, ν i.1 • S i.1 = ∑ i ∈ I, ν i • S i :=
        Finset.sum_coe_sort I (fun i ↦ ν i • S i)
      rw [h1]
      have h2 : ∑ i ∈ I, ν i • S i = ∑ i : Fin d, ν i • S i := by
        refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
        have hi0 : ν i = 0 := by
          by_contra hni
          exact hiI (hsubI (Set.mem_toFinset.mpr (Function.mem_support.mpr hni)))
        simp [hi0]
      rw [h2]
      exact mem_nullSpace_iff_sum_smul.mp hν
    have hallI := Fintype.linearIndependent_iff.mp (hgen I hIcard) (fun i : I ↦ ν i.1) hsum
    apply hne
    ext i
    by_cases hi : i ∈ I
    · exact hallI ⟨i, hi⟩
    · by_contra hni
      exact hi (hsubI (Set.mem_toFinset.mpr (Function.mem_support.mpr hni)))
  have hex_team : ∀ J : Finset (Fin d), J.card = d' + 1 →
      ∃ ν ∈ team S, (Function.support ν).toFinset = J := by
    intro J hJcard
    let ψ : (J → ℝ) →ₗ[ℝ] (Fin d' → ℝ) :=
      { toFun := fun w ↦ ∑ j : J, w j • S j.1
        map_add' := fun u v ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hrank := LinearMap.finrank_range_add_finrank_ker ψ
    have hdom : Module.finrank ℝ (J → ℝ) = d' + 1 := by
      rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_coe, hJcard]
    have hrange : Module.finrank ℝ (LinearMap.range ψ) ≤ d' := by
      calc Module.finrank ℝ (LinearMap.range ψ)
          ≤ Module.finrank ℝ (Fin d' → ℝ) := Submodule.finrank_le (LinearMap.range ψ)
        _ = d' := Module.finrank_fin_fun ℝ
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ψ) := by omega
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let ν : Fin d → ℝ := fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else 0
    have hν_ne : ν ≠ 0 := by
      intro h0
      apply hw_ne
      ext ⟨i, hi⟩
      have := congrFun h0 i
      simpa [ν, hi] using this
    have hν_null : ν ∈ nullSpace S := by
      rw [mem_nullSpace_iff_sum_smul]
      have h1 : ∑ i : Fin d, ν i • S i = ∑ i ∈ J, ν i • S i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_
        simp [ν, hiJ]
      rw [h1, ← Finset.sum_coe_sort J (fun i ↦ ν i • S i)]
      have h2 : ∑ j : J, ν j.1 • S j.1 = ψ w := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [ν, j.2]
      rw [h2]
      exact LinearMap.mem_ker.mp hw_ker
    have hsubJ : (Function.support ν).toFinset ⊆ J := by
      intro i hi
      by_contra hiJ
      have : ν i = 0 := by simp [ν, hiJ]
      exact (Set.mem_toFinset.mp hi) this
    have hsupp_eq : (Function.support ν).toFinset = J :=
      Finset.eq_of_subset_of_card_le hsubJ (by linarith [hcard_ge hν_null hν_ne])
    refine ⟨ν, mem_team_iff_minimal_support.mpr ⟨hν_null, hν_ne, fun η hη hη_ne hη_sub ↦ ?_⟩,
      hsupp_eq⟩
    have hη_fin : (Function.support η).toFinset ⊆ J := by
      rw [← hsupp_eq]
      exact Set.toFinset_subset_toFinset.mpr hη_sub
    have hη_eq : (Function.support η).toFinset = J :=
      Finset.eq_of_subset_of_card_le hη_fin (by linarith [hcard_ge hη hη_ne])
    rw [← Set.toFinset_inj, hη_eq, hsupp_eq]
  let P : Finset (Set (Fin d)) :=
    ((Finset.univ : Finset (Fin d)).powersetCard (d' + 1)).image (fun J : Finset (Fin d) ↦
      (J : Set (Fin d)))
  have himg_eq : Function.support '' team S = (P : Set (Set (Fin d))) := by
    ext s
    constructor
    · rintro ⟨ν, hν, rfl⟩
      have hν' := mem_team_iff_minimal_support.mp hν
      have hge : d' + 1 ≤ (Function.support ν).toFinset.card := hcard_ge hν'.1 hν'.2.1
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨η, hη_team, hη_supp⟩ := hex_team J hJcard
      have hη_sub : Function.support η ⊆ Function.support ν := by
        rw [← Set.toFinset_subset_toFinset, hη_supp]
        exact hJsub
      have hη' := mem_team_iff_minimal_support.mp hη_team
      have heq := hν'.2.2 η hη'.1 hη'.2.1 hη_sub
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨J,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
      rw [← heq, ← hη_supp, Set.coe_toFinset]
    · intro hs
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨ν, hν_team, hν_supp⟩ := hex_team J (Finset.mem_powersetCard.mp hJ).2
      refine ⟨ν, hν_team, ?_⟩
      rw [← hν_supp, Set.coe_toFinset]
  rw [himg_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For a generic `8 × 5` focal interaction matrix (every five rows linearly independent), the
minimal-support team realizes exactly `Nat.choose 8 6 = 28` distinct 6-species die-out Lyapunov
supports. -/
theorem ecosystem14_generic_28_team_supports {S_Z : Matrix (Fin 8) (Fin 5) ℝ}
    (hgen : ∀ I : Finset (Fin 8), I.card = 5 → LinearIndependent ℝ (fun i : I ↦ S_Z i.1)) :
    (Function.support '' team S_Z).ncard = 28 := by
  rw [ncard_support_image_team_of_generic (by decide : 5 < 8) hgen]
  decide

end Ecosystem14

end Papers.arxiv_2203_01432
