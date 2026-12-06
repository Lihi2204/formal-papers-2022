module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04413.SymmetryAndExamples

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Degenerate Joint-Satisfiability Witnesses

Explicit non-degenerate joint-satisfiability instantiations of `Proposition 4` and symmetry
pinning for `arXiv:2207.04413v1`:
1. **Witness 1**: two equal primary masses `m2Eq = (1/2, 1/2)` in the collinear configuration
   `q0Pair = [(-1, 0), (1, 0)]` with Lagrange equilateral equilibrium `q0L4 = (0, √3)` and the
   exact closed-form `(2+1)` equilateral analytic continuation branch `(qEq, qNextEq)`.
2. **Witness 2**: anisotropic balanced configuration `S = diag(1, 3/10)` for `(m2Eq, q0Pair)` with
   both the origin restricted equilibrium `0` ($L_1$) and the anisotropic `L₄`-type equilibrium
   `q0AnisoL4`.
3. **Witness 3**: three equal primary masses `m3Eq = (1/3, 1/3, 1/3)` in the equilateral triangle
   `q0Tri` with origin restricted equilibrium `0`, where $\mathbb{Z}/3\mathbb{Z}$ rotational
   symmetry pins $q_4(m_4) = 0$ identically near $m_4 = 0$.

## Main declarations

- `planarVec_norm_sq`, `planarVec_sub_norm`: coordinate Euclidean norm helpers.
- `m2Eq`, `m2Eq_pos`, `q0Pair`, `q0L4`, `q0AnisoL4`, `m3Eq`, `m3Eq_pos`, `q0Tri`.
- `rEq`, `qEq`, `qNextEq`, `triConfig`, `triNext`.
- `witness1_primary_nondegenerate`, `witness1_restricted_nondegenerate`,
  `witness1_equilateral_branch`.
- `witness2_primary_nondegenerate`, `witness2_origin_restricted_nondegenerate`,
  `witness2_anisoL4_restricted_nondegenerate`.
- `witness3_primary_nondegenerate`, `witness3_origin_restricted_nondegenerate`,
  `witness3_branch_last_body_eq_zero`, `witness3_last_body_identically_zero`.

## Source correspondence

Concrete non-degenerate joint-satisfiability instantiations of `Proposition 4` (compiled
counter Proposition 6) and the symmetry inheritance results from `AlgorithmNmasZeroFinal.tex`.

## Formalization Notes

None (all discrepancy counterexamples reside in `ErrataCounterexamples.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_04413

open Filter
open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

/-! ### Concrete non-degenerate joint-satisfiability witnesses -/

section ConcreteWitnesses

lemma planarVec_norm_sq (a b : ℝ) : ‖(!₂[a, b] : PlanarVec)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

lemma planarVec_sub_norm {a₁ b₁ a₂ b₂ r : ℝ} (hr : 0 ≤ r)
    (h : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = r ^ 2) :
    ‖(!₂[a₁, b₁] : PlanarVec) - !₂[a₂, b₂]‖ = r := by
  have hsub : (!₂[a₁, b₁] : PlanarVec) - !₂[a₂, b₂] = !₂[a₁ - a₂, b₁ - b₂] := by
    ext i; fin_cases i <;> rfl
  rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) hr, planarVec_norm_sq, h]

private lemma invCubeKernelFDeriv_explicit (a b vx vy : ℝ) :
    invCubeKernelFDeriv (!₂[a, b] : PlanarVec) !₂[vx, vy] =
      !₂[(‖(!₂[a, b] : PlanarVec)‖ ^ 3)⁻¹ * vx -
          3 * (‖(!₂[a, b] : PlanarVec)‖ ^ 5)⁻¹ * (a * vx + b * vy) * a,
        (‖(!₂[a, b] : PlanarVec)‖ ^ 3)⁻¹ * vy -
          3 * (‖(!₂[a, b] : PlanarVec)‖ ^ 5)⁻¹ * (a * vx + b * vy) * b] := by
  have hin : ⟪(!₂[a, b] : PlanarVec), !₂[vx, vy]⟫_ℝ = a * vx + b * vy := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  ext i; fin_cases i <;> simp [invCubeKernelFDeriv_apply, hin]

private lemma planarVec_eta (v : PlanarVec) : v = !₂[v 0, v 1] := by
  ext i; fin_cases i <;> rfl

private lemma univ_erase_fin2_0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
private lemma univ_erase_fin2_1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
private lemma univ_erase_fin3_1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
private lemma univ_erase_fin3_2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Equal primary masses `(1/2, 1/2)` for the $n = 2$ witnesses. -/
noncomputable def m2Eq : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)

lemma m2Eq_def : m2Eq = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

lemma m2Eq_pos (i : Fin 2) : 0 < m2Eq i := by norm_num [m2Eq]

/-- Normalized collinear two-body primary configuration `[(-1, 0), (1, 0)]`. -/
noncomputable def q0Pair : PlanarConfig 2 := ![!₂[-1, 0], !₂[1, 0]]

lemma q0Pair_def : q0Pair = ![(!₂[-1, 0] : PlanarVec), !₂[1, 0]] := by rfl

private lemma q0Pair_0 : q0Pair 0 = !₂[-1, 0] := by rfl
private lemma q0Pair_1 : q0Pair 1 = !₂[1, 0] := by rfl

/-- Restricted equilibrium point $L_4 = (0, \sqrt{3})$ above `q0Pair`. -/
noncomputable def q0L4 : PlanarVec := !₂[0, √3]

lemma q0L4_def : q0L4 = !₂[0, √3] := by rfl

private lemma q0Pair_norm_sub_zero_one : ‖q0Pair 1 - q0Pair 0‖ = 2 :=
  planarVec_sub_norm (by norm_num) (by norm_num)

lemma q0Pair_isCollisionFree : Dynamics.IsCollisionFree q0Pair := by
  rw [Dynamics.isCollisionFree_iff]
  intro a b hab h
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals
    have h0 := congr_arg (· (0 : Fin 2)) h
    norm_num [q0Pair] at h0

lemma q0Pair_newtonianPotential : Dynamics.newtonianPotential m2Eq q0Pair = 1 / 8 := by
  have h10 : ‖q0Pair 0 - q0Pair 1‖ = 2 := by rw [norm_sub_rev, q0Pair_norm_sub_zero_one]
  rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, h10]
  simp [m2Eq]; norm_num

lemma q0Pair_isNormalizedBalancedConfig {σy : ℝ} (hσy : 0 < σy) :
    IsNormalizedBalancedConfig (diagMat2 1 σy) m2Eq q0Pair := by
  have hS : (diagMat2 1 σy).PosDef := (diagMat2_posDef_iff 1 σy).mpr ⟨zero_lt_one, hσy⟩
  rw [isNormalizedBalancedConfig_iff_relEqVec_of_isCollisionFree hS m2Eq_pos (by decide)
    q0Pair_isCollisionFree]
  have h10 : ‖q0Pair 0 - q0Pair 1‖ = 2 := by rw [norm_sub_rev, q0Pair_norm_sub_zero_one]
  rw [Fin.forall_fin_two]
  refine ⟨PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
    PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · simp only [relEqVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero, PiLp.zero_apply]
    rw [univ_erase_fin2_0, Finset.sum_singleton, q0Pair_norm_sub_zero_one, q0Pair_0, q0Pair_1]
    simp [m2Eq]; norm_num
  · simp only [relEqVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      q0Pair_newtonianPotential, diagMat2_toEuclideanLin_one, PiLp.zero_apply]
    rw [univ_erase_fin2_0, Finset.sum_singleton, q0Pair_0, q0Pair_1]
    simp [m2Eq]
  · simp only [relEqVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero, PiLp.zero_apply]
    rw [univ_erase_fin2_1, Finset.sum_singleton, h10, q0Pair_0, q0Pair_1]
    simp [m2Eq]; norm_num
  · simp only [relEqVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      q0Pair_newtonianPotential, diagMat2_toEuclideanLin_one, PiLp.zero_apply]
    rw [univ_erase_fin2_1, Finset.sum_singleton, q0Pair_0, q0Pair_1]
    simp [m2Eq]

private lemma q0Pair_bcHessianLin_apply (σy : ℝ) (u : PlanarConfig 2) :
    bcHessianLin (diagMat2 1 σy) m2Eq q0Pair u =
      ![!₂[(2 * u 0 0 - u 1 0) / 8, (u 1 1 + (2 * σy - 1) * u 0 1) / 16],
        !₂[(2 * u 1 0 - u 0 0) / 8, (u 0 1 + (2 * σy - 1) * u 1 1) / 16]] := by
  have h01 : q0Pair 1 - q0Pair 0 = !₂[2, 0] := by
    rw [q0Pair_0, q0Pair_1]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp; norm_num, by simp⟩)
  have h10 : q0Pair 0 - q0Pair 1 = !₂[-2, 0] := by
    rw [q0Pair_0, q0Pair_1]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp; norm_num, by simp⟩)
  have hn2 : ‖(!₂[2, 0] : PlanarVec)‖ = 2 := by rw [← h01, q0Pair_norm_sub_zero_one]
  have hn2m : ‖(!₂[-2, 0] : PlanarVec)‖ = 2 := by
    rw [← h10, norm_sub_rev, q0Pair_norm_sub_zero_one]
  refine funext (Fin.forall_fin_two.mpr
    ⟨PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
      PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩)
  · simp only [bcHessianLin_apply, Pi.add_apply, Pi.smul_apply, newtonianGradFDeriv_apply,
      matMulConfig_apply, q0Pair_newtonianPotential, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMat2_toEuclideanLin_zero]
    rw [univ_erase_fin2_0, Finset.sum_singleton, h01,
      show u 1 - u 0 = !₂[u 1 0 - u 0 0, u 1 1 - u 0 1] from by ext j; fin_cases j <;> rfl,
      invCubeKernelFDeriv_explicit, hn2]
    simp [m2Eq]; ring
  · simp only [bcHessianLin_apply, Pi.add_apply, Pi.smul_apply, newtonianGradFDeriv_apply,
      matMulConfig_apply, q0Pair_newtonianPotential, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMat2_toEuclideanLin_one]
    rw [univ_erase_fin2_0, Finset.sum_singleton, h01,
      show u 1 - u 0 = !₂[u 1 0 - u 0 0, u 1 1 - u 0 1] from by ext j; fin_cases j <;> rfl,
      invCubeKernelFDeriv_explicit, hn2]
    simp [m2Eq]; ring
  · simp only [bcHessianLin_apply, Pi.add_apply, Pi.smul_apply, newtonianGradFDeriv_apply,
      matMulConfig_apply, q0Pair_newtonianPotential, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMat2_toEuclideanLin_zero]
    rw [univ_erase_fin2_1, Finset.sum_singleton, h10,
      show u 0 - u 1 = !₂[u 0 0 - u 1 0, u 0 1 - u 1 1] from by ext j; fin_cases j <;> rfl,
      invCubeKernelFDeriv_explicit, hn2m]
    simp [m2Eq]; ring
  · simp only [bcHessianLin_apply, Pi.add_apply, Pi.smul_apply, newtonianGradFDeriv_apply,
      matMulConfig_apply, q0Pair_newtonianPotential, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMat2_toEuclideanLin_one]
    rw [univ_erase_fin2_1, Finset.sum_singleton, h10,
      show u 0 - u 1 = !₂[u 0 0 - u 1 0, u 0 1 - u 1 1] from by ext j; fin_cases j <;> rfl,
      invCubeKernelFDeriv_explicit, hn2m]
    simp [m2Eq]; ring

/-- **Witness 1 (primary)**: `q0Pair` is a non-degenerate normalized central configuration for
equal masses `(1/2, 1/2)`. -/
theorem witness1_primary_nondegenerate : IsNondegenerateNormalizedBC 1 1 m2Eq q0Pair := by
  have hbal := q0Pair_isNormalizedBalancedConfig zero_lt_one
  rw [rem_moczurad_cc_lin zero_lt_one m2Eq_pos hbal]
  have hker : LinearMap.ker (bcHessianLin (diagMat2 1 1) m2Eq q0Pair :
      PlanarConfig 2 →ₗ[ℝ] PlanarConfig 2) = ℝ ∙ rotConfig q0Pair := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (rotConfig_mem_ker_bcHessianLin zero_lt_one m2Eq_pos hbal)))
    intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, q0Pair_bcHessianLin_apply] at hu
    have h00 := congr_arg (fun f : PlanarConfig 2 ↦ f 0 0) hu
    have h10 := congr_arg (fun f : PlanarConfig 2 ↦ f 1 0) hu
    have h01 := congr_arg (fun f : PlanarConfig 2 ↦ f 0 1) hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue,
      Pi.zero_apply, PiLp.zero_apply] at h00 h10 h01
    rw [Submodule.mem_span_singleton]
    refine ⟨-u 0 1, ?_⟩
    ext i c
    fin_cases i <;> fin_cases c <;> simp [rotConfig_apply, q0Pair] <;> linarith
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (bcHessianLin (diagMat2 1 1) m2Eq q0Pair : PlanarConfig 2 →ₗ[ℝ] PlanarConfig 2)
  have hfr_ker : Module.finrank ℝ (LinearMap.ker (bcHessianLin (diagMat2 1 1) m2Eq q0Pair :
      PlanarConfig 2 →ₗ[ℝ] PlanarConfig 2)) = 1 := by
    rw [hker]
    exact finrank_span_singleton (rotConfig_ne_zero_of_normalized hbal.mem_normalizedConfigSet)
  rw [finrank_planarConfig, hfr_ker] at hrank
  omega

lemma q0Pair_sub_q0L4_norm (j : Fin 2) : ‖q0Pair j - q0L4‖ = 2 := by
  fin_cases j <;> apply planarVec_sub_norm (by norm_num)
  · change ((-1 : ℝ) - 0) ^ 2 + (0 - √3) ^ 2 = 2 ^ 2
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [h3]
  · change ((1 : ℝ) - 0) ^ 2 + (0 - √3) ^ 2 = 2 ^ 2
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [h3]

lemma q0Pair_sep_q0L4 (j : Fin 2) : q0Pair j ≠ q0L4 := fun h ↦ by
  have hn := q0Pair_sub_q0L4_norm j
  rw [h, sub_self, norm_zero] at hn
  norm_num at hn

private lemma q0L4_restrictedHessianLin_apply (v : PlanarVec) :
    restrictedHessianLin (diagMat2 1 1) m2Eq q0Pair q0L4 v =
      !₂[(3 / 32) * v 0, (9 / 32) * v 1] := by
  have hd0 : q0Pair 0 - q0L4 = !₂[-1, -√3] := by
    rw [q0Pair_0, q0L4_def]; ext i; fin_cases i <;> simp
  have hd1 : q0Pair 1 - q0L4 = !₂[1, -√3] := by
    rw [q0Pair_1, q0L4_def]; ext i; fin_cases i <;> simp
  have hn0 : ‖(!₂[-1, -√3] : PlanarVec)‖ = 2 := by rw [← hd0]; exact q0Pair_sub_q0L4_norm 0
  have hn1 : ‖(!₂[1, -√3] : PlanarVec)‖ = 2 := by rw [← hd1]; exact q0Pair_sub_q0L4_norm 1
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      Fin.sum_univ_two, smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero]
    rw [hd0, hd1, planarVec_eta v, invCubeKernelFDeriv_explicit, invCubeKernelFDeriv_explicit,
      hn0, hn1]
    simp [m2Eq]; ring
  · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      Fin.sum_univ_two, smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_one]
    rw [hd0, hd1, planarVec_eta v, invCubeKernelFDeriv_explicit, invCubeKernelFDeriv_explicit,
      hn0, hn1]
    simp [m2Eq]
    ring_nf
    rw [h3]
    ring

/-- **Witness 1 (restricted)**: $L_4 = (0, \sqrt{3})$ is a non-degenerate restricted equilibrium
of `q0Pair`. -/
theorem witness1_restricted_nondegenerate :
    IsNondegenerateRestrictedBC (diagMat2 1 1) m2Eq q0Pair q0L4 := by
  rw [isNondegenerateRestrictedBC_iff_ker_eq_bot, isRestrictedBC_iff]
  refine ⟨⟨q0Pair_sep_q0L4, ?_⟩, ?_⟩
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
        smul_eq_mul, q0Pair_sub_q0L4_norm, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero,
        PiLp.zero_apply]
      rw [q0Pair_0, q0Pair_1, q0L4_def]
      simp [m2Eq]
    · simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
        smul_eq_mul, q0Pair_sub_q0L4_norm, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_one,
        PiLp.zero_apply]
      rw [q0Pair_0, q0Pair_1, q0L4_def]
      simp [m2Eq]; ring
  · rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, q0L4_restrictedHessianLin_apply] at hv
    have hv0 := congr_arg (· (0 : Fin 2)) hv
    have hv1 := congr_arg (· (1 : Fin 2)) hv
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hv0 hv1
    ext c; fin_cases c <;> simp <;> linarith

/-- Parameterized equilateral $(2+1)$-body primary configuration of side length `2 * r` and
third mass ratio `t`. -/
noncomputable def triConfig (r t : ℝ) : PlanarConfig 2 :=
  ![!₂[-r, -√3 * t * r / (1 + t)], !₂[r, -√3 * t * r / (1 + t)]]

/-- Parameterized third-body position completing `triConfig r t` to an equilateral triangle. -/
noncomputable def triNext (r t : ℝ) : PlanarVec :=
  !₂[0, √3 * r / (1 + t)]

lemma triConfig_def (r t : ℝ) :
    triConfig r t = ![(!₂[-r, -√3 * t * r / (1 + t)] : PlanarVec), !₂[r, -√3 * t * r / (1 + t)]] :=
  by rfl

lemma triNext_def (r t : ℝ) : triNext r t = !₂[0, √3 * r / (1 + t)] := by rfl

private lemma tri_append_at_0 (r t : ℝ) :
    appendConfig (triConfig r t) (triNext r t) 0 = !₂[-r, -√3 * t * r / (1 + t)] :=
  appendConfig_castSucc _ _ 0

private lemma tri_append_at_1 (r t : ℝ) :
    appendConfig (triConfig r t) (triNext r t) 1 = !₂[r, -√3 * t * r / (1 + t)] :=
  appendConfig_castSucc _ _ 1

private lemma tri_append_at_2 (r t : ℝ) :
    appendConfig (triConfig r t) (triNext r t) 2 = !₂[0, √3 * r / (1 + t)] :=
  appendConfig_last _ _

private lemma appendMass_m2Eq_at (t : ℝ) :
    appendMass m2Eq t 0 = 1 / 2 ∧ appendMass m2Eq t 1 = 1 / 2 ∧ appendMass m2Eq t 2 = t :=
  ⟨appendMass_castSucc _ _ 0, appendMass_castSucc _ _ 1, appendMass_last _ _⟩

lemma tri_append_dist {r t : ℝ} (hr : 0 < r) (ht : 1 + t ≠ 0) (a b : Fin 3) (hab : a ≠ b) :
    ‖appendConfig (triConfig r t) (triNext r t) a -
      appendConfig (triConfig r t) (triNext r t) b‖ = 2 * r := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h01 : ‖appendConfig (triConfig r t) (triNext r t) 0 -
      appendConfig (triConfig r t) (triNext r t) 1‖ = 2 * r := by
    rw [tri_append_at_0, tri_append_at_1]
    apply planarVec_sub_norm (by linarith)
    ring
  have h02 : ‖appendConfig (triConfig r t) (triNext r t) 0 -
      appendConfig (triConfig r t) (triNext r t) 2‖ = 2 * r := by
    rw [tri_append_at_0, tri_append_at_2]
    apply planarVec_sub_norm (by linarith)
    field_simp [ht]; ring_nf; rw [h3]; ring
  have h12 : ‖appendConfig (triConfig r t) (triNext r t) 1 -
      appendConfig (triConfig r t) (triNext r t) 2‖ = 2 * r := by
    rw [tri_append_at_1, tri_append_at_2]
    apply planarVec_sub_norm (by linarith)
    field_simp [ht]; ring_nf; rw [h3]; ring
  revert a b hab
  rw [forall_fin_three]
  exact ⟨forall_fin_three.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ h01, fun _ ↦ h02⟩,
    forall_fin_three.mpr
      ⟨fun _ ↦ by rw [norm_sub_rev]; exact h01, fun h ↦ absurd rfl h, fun _ ↦ h12⟩,
    forall_fin_three.mpr
      ⟨fun _ ↦ by rw [norm_sub_rev]; exact h02,
        fun _ ↦ by rw [norm_sub_rev]; exact h12, fun h ↦ absurd rfl h⟩⟩

lemma tri_append_isCollisionFree {r t : ℝ} (hr : 0 < r) (ht : 1 + t ≠ 0) :
    Dynamics.IsCollisionFree (appendConfig (triConfig r t) (triNext r t)) := by
  rw [Dynamics.isCollisionFree_iff]
  intro a b hab h
  have hd := tri_append_dist hr ht a b hab
  rw [h, sub_self, norm_zero] at hd
  linarith

lemma tri_append_sum_mass (r t : ℝ) (ht : 1 + t ≠ 0) :
    ∑ k : Fin 3, appendMass m2Eq t k • appendConfig (triConfig r t) (triNext r t) k = 0 := by
  obtain ⟨hm0, hm1, hm2⟩ := appendMass_m2Eq_at t
  rw [Fin.sum_univ_three]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0, hm1, hm2, tri_append_at_0,
      tri_append_at_1, tri_append_at_2, PiLp.zero_apply]
    simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0, hm1, hm2, tri_append_at_0,
      tri_append_at_1, tri_append_at_2, PiLp.zero_apply]
    simp; field_simp [ht]; ring

lemma tri_append_totalMass (t : ℝ) :
    Dynamics.totalMass (appendMass m2Eq t) = 1 + t := by
  obtain ⟨hm0, hm1, hm2⟩ := appendMass_m2Eq_at t
  rw [Dynamics.totalMass_def, Fin.sum_univ_three, hm0, hm1, hm2]
  ring

lemma tri_append_newtonianPotential {r t : ℝ} (hr : 0 < r) (ht : 1 + t ≠ 0) :
    Dynamics.newtonianPotential (appendMass m2Eq t) (appendConfig (triConfig r t) (triNext r t)) =
      (1 + 4 * t) / (8 * r) := by
  obtain ⟨hm0, hm1, hm2⟩ := appendMass_m2Eq_at t
  have hd01 := tri_append_dist hr ht 0 1 (by decide)
  have hd02 := tri_append_dist hr ht 0 2 (by decide)
  have hd12 := tri_append_dist hr ht 1 2 (by decide)
  rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type]
  change ∑ i : Fin 3, ∑ j : Fin 3, (if i < j then
    appendMass m2Eq t i * appendMass m2Eq t j /
      ‖appendConfig (triConfig r t) (triNext r t) i -
        appendConfig (triConfig r t) (triNext r t) j‖ else 0) = (1 + 4 * t) / (8 * r)
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [hd01, hd02, hd12, hm0, hm1, hm2]
  field_simp [hr.ne']; ring

lemma tri_primary_newtonianPotential {r t : ℝ} (hr : 0 < r) (ht : 1 + t ≠ 0) :
    Dynamics.newtonianPotential m2Eq (triConfig r t) = 1 / (8 * r) := by
  have hd01 : ‖triConfig r t 0 - triConfig r t 1‖ = 2 * r := by
    rw [← appendConfig_castSucc (triConfig r t) (triNext r t) 0,
      ← appendConfig_castSucc (triConfig r t) (triNext r t) 1]
    exact tri_append_dist hr ht 0 1 (by decide)
  rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  simp [m2Eq, hd01]; field_simp [hr.ne']; ring

lemma tri_append_matInertiaOrigin (r t : ℝ) (ht : 1 + t ≠ 0) :
    matInertiaOrigin (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (triConfig r t) (triNext r t)) =
      r ^ 2 * (1 + 4 * t) / (1 + t) := by
  obtain ⟨hm0, hm1, hm2⟩ := appendMass_m2Eq_at t
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [matInertiaOrigin_diagMat2, Fin.sum_univ_three, hm0, hm1, hm2,
    tri_append_at_0, tri_append_at_1, tri_append_at_2]
  simp only [one_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ht]; rw [h3]; ring

lemma tri_append_force_eq {r t : ℝ} (hr : 0 < r) (ht : 1 + t ≠ 0) (lam : ℝ) (k : Fin 3) :
    let m' := appendMass m2Eq t
    let Q := appendConfig (triConfig r t) (triNext r t)
    (∑ j ∈ Finset.univ.erase k, (m' j / ‖Q j - Q k‖ ^ 3) • (Q j - Q k)) +
        lam • (diagMat2 1 1).toEuclideanLin (Q k) =
      (lam - (1 + t) / (8 * r ^ 3)) • Q k := by
  intro m' Q
  have hdist : ∀ j ∈ Finset.univ.erase k, ‖Q j - Q k‖ = 2 * r := fun j hj ↦
    tri_append_dist hr ht j k (Finset.ne_of_mem_erase hj)
  have hsum_vec : ∑ j ∈ Finset.univ.erase k, (m' j / ‖Q j - Q k‖ ^ 3) • (Q j - Q k) =
      (8 * r ^ 3)⁻¹ • ∑ j ∈ Finset.univ.erase k, (m' j • Q j - m' j • Q k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hdist j hj, show (2 * r) ^ 3 = 8 * r ^ 3 by ring, div_eq_mul_inv, mul_comm, ← smul_smul,
      smul_sub]
  have hsum_j : ∑ j ∈ Finset.univ.erase k, m' j • Q j = -(m' k • Q k) := by
    have h0 := tri_append_sum_mass r t ht
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ m' j • Q j) (Finset.mem_univ k)] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hsum_m : ∑ j ∈ Finset.univ.erase k, m' j = 1 + t - m' k := by
    have hM := tri_append_totalMass t
    rw [Dynamics.totalMass_def, ← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ k)] at hM
    linarith
  have hS : (diagMat2 1 1).toEuclideanLin (Q k) = Q k := by
    rw [diagMat2_one_one, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hsum_vec, Finset.sum_sub_distrib, hsum_j, ← Finset.sum_smul, hsum_m, sub_smul,
    show -(m' k • Q k) - ((1 + t) • Q k - m' k • Q k) = (-(1 + t)) • Q k by module,
    smul_smul, hS, ← add_smul]
  congr 1; ring

private lemma tri_mem_rotSlice (r t : ℝ) :
    triConfig r t - q0Pair ∈ rotSliceSubmodule m2Eq q0Pair := by
  rw [mem_rotSliceSubmodule_iff, Dynamics.massInner_def, Fin.sum_univ_two]
  simp only [m2Eq, rotConfig_apply, rot90_apply, q0Pair, triConfig, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  norm_num

private lemma tri_analyticAt {rfn : ℝ → ℝ} (hr : AnalyticAt ℝ rfn 0) :
    AnalyticAt ℝ (fun t ↦ triConfig (rfn t) t) 0 ∧
      AnalyticAt ℝ (fun t ↦ triNext (rfn t) t) 0 := by
  have h1t : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t)⁻¹) 0 :=
    (analyticAt_const.add analyticAt_id).inv (by norm_num)
  have hlin : ∀ (f g : ℝ → ℝ), AnalyticAt ℝ f 0 → AnalyticAt ℝ g 0 →
      AnalyticAt ℝ (fun t ↦ (!₂[f t, g t] : PlanarVec)) 0 := fun f g hf hg ↦ by
    have heq : (fun t ↦ (!₂[f t, g t] : PlanarVec)) =
        fun t ↦ f t • !₂[1, 0] + g t • !₂[0, 1] := by
      funext t; ext c; fin_cases c <;> simp
    rw [heq]
    exact (hf.smul analyticAt_const).add (hg.smul analyticAt_const)
  have hy0 : AnalyticAt ℝ (fun t ↦ -√3 * t * rfn t / (1 + t)) 0 := by
    simp_rw [div_eq_mul_inv]
    exact (((analyticAt_const.mul analyticAt_id).mul hr)).mul h1t
  have hyN : AnalyticAt ℝ (fun t ↦ √3 * rfn t / (1 + t)) 0 := by
    simp_rw [div_eq_mul_inv]
    exact (analyticAt_const.mul hr).mul h1t
  have hq : AnalyticAt ℝ (fun t ↦ triConfig (rfn t) t) 0 := by
    refine AnalyticAt.pi fun i ↦ ?_
    fin_cases i
    · exact hlin _ _ hr.neg hy0
    · exact hlin _ _ hr hy0
  exact ⟨hq, hlin _ _ analyticAt_const hyN⟩

/-- Closed-form radius $r_{\mathrm{eq}}(t) = \sqrt{(1 + t)/(1 + 4t)}$ for the $(2+1)$ equilateral
family. -/
noncomputable def rEq (t : ℝ) : ℝ := Real.sqrt ((1 + t) / (1 + 4 * t))

/-- Closed-form primary configuration along the $(2+1)$ equilateral continuation branch. -/
noncomputable def qEq (t : ℝ) : PlanarConfig 2 := triConfig (rEq t) t

/-- Closed-form $(n+1)$-th position along the $(2+1)$ equilateral continuation branch. -/
noncomputable def qNextEq (t : ℝ) : PlanarVec := triNext (rEq t) t

lemma rEq_def (t : ℝ) : rEq t = Real.sqrt ((1 + t) / (1 + 4 * t)) := by rfl
lemma qEq_def (t : ℝ) : qEq t = triConfig (rEq t) t := by rfl
lemma qNextEq_def (t : ℝ) : qNextEq t = triNext (rEq t) t := by rfl

lemma rEq_pos {t : ℝ} (ht : -1 / 4 < t) : 0 < rEq t :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

private lemma rEq_analyticAt : AnalyticAt ℝ rEq 0 := by
  have hrat : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) / (1 + 4 * t)) 0 := by
    simp_rw [div_eq_mul_inv]
    exact (analyticAt_const.add analyticAt_id).mul
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).inv (by norm_num))
  have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < (1 + t) / (1 + 4 * t) :=
    hrat.continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have heq : (fun t ↦ Real.exp ((1 / 2 : ℝ) * Real.log ((1 + t) / (1 + 4 * t)))) =ᶠ[nhds 0]
      rEq := hpos.mono fun t ht ↦ by
    dsimp only [rEq]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
  exact ((analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_log zero_lt_one))).comp_of_eq
    hrat (by norm_num)).congr heq

/-- **Witness 1 (exact equilateral branch)**: `qEq, qNextEq` is real-analytic at `0`, satisfies
the normalized central-configuration system in the rotational slice for all `t > -1/4`, and agrees
near `0` with every rotational-slice analytic continuation branch of `(q0Pair, q0L4)`. -/
theorem witness1_equilateral_branch :
    AnalyticAt ℝ qEq 0 ∧ AnalyticAt ℝ qNextEq 0 ∧ qEq 0 = q0Pair ∧ qNextEq 0 = q0L4 ∧
    (∀ t : ℝ, -1 / 4 < t → qEq t - q0Pair ∈ rotSliceSubmodule m2Eq q0Pair ∧
      IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (qEq t) (qNextEq t))) ∧
    (∀ {q : ℝ → PlanarConfig 2} {qNext : ℝ → PlanarVec},
      AnalyticAt ℝ q 0 → AnalyticAt ℝ qNext 0 → q 0 = q0Pair → qNext 0 = q0L4 →
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), q t - q0Pair ∈ rotSliceSubmodule m2Eq q0Pair) →
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t)
          (appendConfig (q t) (qNext t))) →
      ∀ᶠ t in nhds (0 : ℝ), q t = qEq t ∧ qNext t = qNextEq t) := by
  have han := tri_analyticAt rEq_analyticAt
  have hr0 : rEq 0 = 1 := by simp [rEq]
  have hq0 : qEq 0 = q0Pair := by
    ext i c; fin_cases i <;> fin_cases c <;> simp [qEq, triConfig, q0Pair, hr0]
  have hqN0 : qNextEq 0 = q0L4 := by
    ext c; fin_cases c <;> simp [qNextEq, triNext, q0L4, hr0]
  have hmem : ∀ t : ℝ, -1 / 4 < t → qEq t - q0Pair ∈ rotSliceSubmodule m2Eq q0Pair ∧
      IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (qEq t) (qNextEq t)) := fun t ht ↦ by
    refine ⟨tri_mem_rotSlice _ _, ?_⟩
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    have hr := rEq_pos ht
    have hcf := tri_append_isCollisionFree hr h1t (r := rEq t) (t := t)
    have hr2 : rEq t ^ 2 = (1 + t) / (1 + 4 * t) := Real.sq_sqrt (div_pos (by linarith)
      (by linarith)).le
    have hU : Dynamics.newtonianPotential (appendMass m2Eq t)
        (appendConfig (qEq t) (qNextEq t)) = (1 + t) / (8 * rEq t ^ 3) := by
      rw [qEq_def, qNextEq_def, tri_append_newtonianPotential hr h1t]
      have h4 : 1 + 4 * t ≠ 0 := by linarith
      calc (1 + 4 * t) / (8 * rEq t) = (1 + 4 * t) * rEq t ^ 2 / (8 * rEq t ^ 3) := by
            field_simp [hr.ne']
        _ = (1 + t) / (8 * rEq t ^ 3) := by rw [hr2]; field_simp [h4]
    have hrel : ∀ k : Fin 3, relEqVec (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (qEq t) (qNextEq t)) k = 0 := fun k ↦ by
      rw [relEqVec_def, qEq_def, qNextEq_def, ← qEq_def, ← qNextEq_def, hU, qEq_def, qNextEq_def,
        tri_append_force_eq hr h1t ((1 + t) / (8 * rEq t ^ 3)) k, sub_self, zero_smul]
    have hS : (diagMat2 (1 : ℝ) 1).PosDef :=
      (diagMat2_posDef_iff 1 1).mpr ⟨zero_lt_one, zero_lt_one⟩
    have hUpos : 0 < Dynamics.newtonianPotential (appendMass m2Eq t)
        (appendConfig (qEq t) (qNextEq t)) := by
      rw [hU]
      exact div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hr 3))
    exact isNormalizedBalancedConfig_append_of_relEq_eq_zero hS m2Eq t hcf hUpos hrel
  refine ⟨han.1, han.2, hq0, hqN0, hmem, ?_⟩
  intro q qNext hqa hqNa hq0' hqN0' hslice hbal
  obtain ⟨qStar, qNextStar, _, _, _, _, _, _, huniq⟩ := prop4_analyticContinuation_unique
    zero_lt_one zero_lt_one m2Eq_pos
    witness1_primary_nondegenerate witness1_restricted_nondegenerate
  have hS : (diagMat2 (1 : ℝ) 1).PosDef :=
    (diagMat2_posDef_iff 1 1).mpr ⟨zero_lt_one, zero_lt_one⟩
  have hbranch : ∀ {f : ℝ → PlanarConfig 2} {fN : ℝ → PlanarVec},
      AnalyticAt ℝ f 0 → AnalyticAt ℝ fN 0 → f 0 = q0Pair → fN 0 = q0L4 →
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t - q0Pair ∈ rotSliceSubmodule m2Eq q0Pair) →
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t) (appendConfig (f t) (fN t))) →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t = qStar t ∧ fN t = qNextStar t :=
    fun {f fN} hfa hfNa hf0 hfN0 hfs hfb ↦ by
      have htend : Tendsto (fun t ↦ (t, (f t, fN t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0, (q0Pair, q0L4))) := by
        have ht1 : Tendsto f (nhds 0) (nhds q0Pair) := by
          simpa [hf0] using hfa.continuousAt.tendsto
        have ht2 : Tendsto fN (nhds 0) (nhds q0L4) := by
          simpa [hfN0] using hfNa.continuousAt.tendsto
        exact ((tendsto_id.prodMk (ht1.prodMk ht2)).mono_left nhdsWithin_le_nhds).trans_eq
          (by simp [nhds_prod_eq])
      filter_upwards [htend.eventually huniq, hfs, hfb, self_mem_nhdsWithin] with t hu hs hb ht
      refine hu (fun _ ↦ hs) ?_
      exact ((isNormalizedBalancedConfig_iff_relEqVec hS (appendMass_pos_iff.mpr ⟨m2Eq_pos, ht⟩)
        (by decide) _).mp hb).2.2
  have hb1 := hbranch hqa hqNa hq0' hqN0' hslice hbal
  have hmem_gt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), -1 / 4 < t :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0))
  have hb2 := hbranch han.1 han.2 hq0 hqN0 (hmem_gt.mono fun t ht ↦ (hmem t ht).1)
    (hmem_gt.mono fun t ht ↦ (hmem t ht).2)
  have hgt_q : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), q t = qEq t := by
    filter_upwards [hb1, hb2] with t h1 h2; exact h1.1.trans h2.1.symm
  have hgt_qN : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), qNext t = qNextEq t := by
    filter_upwards [hb1, hb2] with t h1 h2; exact h1.2.trans h2.2.symm
  have hfreq : ∃ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ), q t = qEq t :=
    hgt_q.frequently.filter_mono (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hfreqN : ∃ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ), qNext t = qNextEq t :=
    hgt_qN.frequently.filter_mono (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  exact ((hqa.frequently_eq_iff_eventually_eq han.1).mp hfreq).and
    ((hqNa.frequently_eq_iff_eventually_eq han.2).mp hfreqN)

/-- **Witness 2 (primary)**: `q0Pair` is a non-degenerate anisotropic normalized balanced
configuration for $\mathrm{diag}(1, 3/10)$ and masses `(1/2, 1/2)`. -/
theorem witness2_primary_nondegenerate :
    IsNondegenerateNormalizedBC 1 (3 / 10) m2Eq q0Pair := by
  have hbal := q0Pair_isNormalizedBalancedConfig (by norm_num : (0 : ℝ) < 3 / 10)
  rw [rem_moczurad_bc_lin zero_lt_one (by norm_num) (by norm_num) m2Eq_pos hbal]
  have hker : LinearMap.ker (bcHessianLin (diagMat2 1 (3 / 10)) m2Eq q0Pair :
      PlanarConfig 2 →ₗ[ℝ] PlanarConfig 2) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, q0Pair_bcHessianLin_apply] at hu
    have h00 := congr_arg (fun f : PlanarConfig 2 ↦ f 0 0) hu
    have h10 := congr_arg (fun f : PlanarConfig 2 ↦ f 1 0) hu
    have h01 := congr_arg (fun f : PlanarConfig 2 ↦ f 0 1) hu
    have h11 := congr_arg (fun f : PlanarConfig 2 ↦ f 1 1) hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue,
      Pi.zero_apply, PiLp.zero_apply] at h00 h10 h01 h11
    ext i c
    fin_cases i <;> fin_cases c <;> simp <;> linarith
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (bcHessianLin (diagMat2 1 (3 / 10)) m2Eq q0Pair : PlanarConfig 2 →ₗ[ℝ] PlanarConfig 2)
  rw [hker, finrank_bot, add_zero, finrank_planarConfig] at hrank
  exact hrank

lemma q0Pair_sep_zero (j : Fin 2) : q0Pair j ≠ 0 := by
  fin_cases j <;> intro h <;> have h0 := congr_arg (· (0 : Fin 2)) h <;> norm_num [q0Pair] at h0

lemma q0Pair_origin_restrictedGrad (σy : ℝ) :
    restrictedGrad (diagMat2 1 σy) m2Eq q0Pair 0 = 0 := by
  have hn0 : ‖(!₂[-1, 0] : PlanarVec)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
  have hn1 : ‖(!₂[1, 0] : PlanarVec)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul, sub_zero, map_zero, smul_zero, add_zero, PiLp.zero_apply]
    rw [q0Pair_0, q0Pair_1, hn0, hn1]
    norm_num [m2Eq]
  · simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul, sub_zero, map_zero, smul_zero, add_zero, PiLp.zero_apply]
    rw [q0Pair_0, q0Pair_1, hn0, hn1]
    norm_num [m2Eq]

/-- **Witness 2a (restricted origin)**: $q_{0,3} = 0$ ($L_1$) is a non-degenerate restricted
equilibrium of `q0Pair` under $\mathrm{diag}(1, 3/10)$. -/
theorem witness2_origin_restricted_nondegenerate :
    IsNondegenerateRestrictedBC (diagMat2 1 (3 / 10)) m2Eq q0Pair 0 := by
  rw [isNondegenerateRestrictedBC_iff_ker_eq_bot, isRestrictedBC_iff]
  refine ⟨⟨q0Pair_sep_zero, q0Pair_origin_restrictedGrad _⟩, ?_⟩
  have hhes : ∀ v : PlanarVec,
      restrictedHessianLin (diagMat2 1 (3 / 10)) m2Eq q0Pair 0 v =
        !₂[(17 / 8) * v 0, -(77 / 80) * v 1] := fun v ↦ by
    have hd0 : q0Pair 0 - 0 = !₂[-1, 0] := by
      rw [q0Pair_0]; ext i; fin_cases i <;> simp
    have hd1 : q0Pair 1 - 0 = !₂[1, 0] := by
      rw [q0Pair_1]; ext i; fin_cases i <;> simp
    have hn0 : ‖(!₂[-1, 0] : PlanarVec)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
    have hn1 : ‖(!₂[1, 0] : PlanarVec)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        Fin.sum_univ_two, smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero]
      rw [hd0, hd1, planarVec_eta v, invCubeKernelFDeriv_explicit, invCubeKernelFDeriv_explicit,
        hn0, hn1]
      simp [m2Eq]; ring
    · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        Fin.sum_univ_two, smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_one]
      rw [hd0, hd1, planarVec_eta v, invCubeKernelFDeriv_explicit, invCubeKernelFDeriv_explicit,
        hn0, hn1]
      simp [m2Eq]; ring
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hhes] at hv
  have hv0 := congr_arg (· (0 : Fin 2)) hv
  have hv1 := congr_arg (· (1 : Fin 2)) hv
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hv0 hv1
  ext c; fin_cases c <;> simp <;> linarith

/-- Anisotropic restricted equilibrium $L_4 = (0, \sqrt{(80/3)^{2/3} - 1})$ above `q0Pair` for
$\mathrm{diag}(1, 3/10)$. -/
noncomputable def q0AnisoL4 : PlanarVec :=
  !₂[0, Real.sqrt (((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1)]

lemma q0AnisoL4_def :
    q0AnisoL4 = !₂[0, Real.sqrt (((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1)] := by rfl

private lemma aniso_a_gt_one : (1 : ℝ) < (80 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 : ((1 : ℝ) : ℝ) ^ (1 / 3 : ℝ) < (80 / 3 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow zero_le_one (by norm_num) (by norm_num)
  simpa using h1

private lemma aniso_a_cube : ((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 80 / 3 := by
  have h0 : (0 : ℝ) ≤ 80 / 3 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

private lemma aniso_y_sq :
    Real.sqrt (((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1) ^ 2 = ((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith [aniso_a_gt_one])

private lemma q0Pair_sub_q0AnisoL4_norm (j : Fin 2) :
    ‖q0Pair j - q0AnisoL4‖ = (80 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
  have ha := aniso_a_gt_one
  fin_cases j <;> apply planarVec_sub_norm (by linarith) <;>
    · change (_ : ℝ) ^ 2 + (0 - Real.sqrt (((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1)) ^ 2 =
        ((80 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2
      linarith [aniso_y_sq]

/-- **Witness 2b (restricted anisotropic $L_4$)**: `q0AnisoL4` is a non-degenerate restricted
equilibrium of `q0Pair` under $\mathrm{diag}(1, 3/10)$. -/
theorem witness2_anisoL4_restricted_nondegenerate :
    IsNondegenerateRestrictedBC (diagMat2 1 (3 / 10)) m2Eq q0Pair q0AnisoL4 := by
  set a : ℝ := (80 / 3 : ℝ) ^ (1 / 3 : ℝ)
  set y : ℝ := Real.sqrt (a ^ 2 - 1)
  have ha : 1 < a := aniso_a_gt_one
  have ha0 : a ≠ 0 := by linarith
  have ha3 : a ^ 3 = 80 / 3 := aniso_a_cube
  have hy2 : y ^ 2 = a ^ 2 - 1 := aniso_y_sq
  have hsep : ∀ j, q0Pair j ≠ q0AnisoL4 := fun j h ↦ by
    have hn := q0Pair_sub_q0AnisoL4_norm j
    rw [h, sub_self, norm_zero] at hn; linarith
  have hq0y : q0AnisoL4 1 = y := rfl
  have hq0x : q0AnisoL4 0 = 0 := rfl
  rw [isNondegenerateRestrictedBC_iff_ker_eq_bot, isRestrictedBC_iff]
  refine ⟨⟨hsep, ?_⟩, ?_⟩
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, q0Pair_sub_q0AnisoL4_norm, q0Pair_newtonianPotential,
        diagMat2_toEuclideanLin_zero, PiLp.zero_apply]
      rw [q0Pair_0, q0Pair_1, hq0x]
      dsimp only [m2Eq]
      simp only [Fin.isValue, Matrix.cons_val_zero]; ring
    · simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, q0Pair_sub_q0AnisoL4_norm, q0Pair_newtonianPotential,
        diagMat2_toEuclideanLin_one, PiLp.zero_apply]
      rw [q0Pair_0, q0Pair_1, hq0y]
      dsimp only [m2Eq]
      simp only [Fin.isValue, one_div, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub,
        mul_neg]
      have ha3' : ((80 / 3 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 80 / 3 := by
        simpa only [one_div] using aniso_a_cube
      rw [ha3']; ring
  · have hhes : ∀ v : PlanarVec,
        restrictedHessianLin (diagMat2 1 (3 / 10)) m2Eq q0Pair q0AnisoL4 v =
          !₂[(7 / 80 + 9 / (80 * a ^ 2)) * v 0, (9 * (a ^ 2 - 1) / (80 * a ^ 2)) * v 1] :=
      fun v ↦ by
        have hd0 : q0Pair 0 - q0AnisoL4 = !₂[-1, -y] := by
          rw [q0Pair_0]; ext i; fin_cases i <;> simp [hq0x, hq0y]
        have hd1 : q0Pair 1 - q0AnisoL4 = !₂[1, -y] := by
          rw [q0Pair_1]; ext i; fin_cases i <;> simp [hq0x, hq0y]
        have hn0 : ‖(!₂[-1, -y] : PlanarVec)‖ = a := by
          rw [← hd0]; exact q0Pair_sub_q0AnisoL4_norm 0
        have hn1 : ‖(!₂[1, -y] : PlanarVec)‖ = a := by
          rw [← hd1]; exact q0Pair_sub_q0AnisoL4_norm 1
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
            Fin.sum_univ_two, smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero]
          rw [hd0, hd1, planarVec_eta v, invCubeKernelFDeriv_explicit,
            invCubeKernelFDeriv_explicit, hn0, hn1]
          dsimp only [m2Eq]
          simp only [Fin.isValue, neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add,
            Matrix.cons_val_zero, neg_add_rev, one_div, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [show a ^ 5 = (80 / 3) * a ^ 2 by calc a ^ 5 = a ^ 3 * a ^ 2 := by ring
            _ = 80 / 3 * a ^ 2 := by rw [ha3], ha3]
          field_simp [ha0]; ring
        · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
            Fin.sum_univ_two, smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_one]
          rw [hd0, hd1, planarVec_eta v, invCubeKernelFDeriv_explicit,
            invCubeKernelFDeriv_explicit, hn0, hn1]
          dsimp only [m2Eq]
          simp only [Fin.isValue, neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_add_rev, one_div,
            Matrix.cons_val_zero]
          rw [show a ^ 5 = (80 / 3) * a ^ 2 by calc a ^ 5 = a ^ 3 * a ^ 2 := by ring
            _ = 80 / 3 * a ^ 2 := by rw [ha3], ha3]
          field_simp [ha0]
          ring_nf
          rw [hy2]
          ring
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hhes] at hv
    have hv0 := congr_arg (· (0 : Fin 2)) hv
    have hv1 := congr_arg (· (1 : Fin 2)) hv
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hv0 hv1
    have hc0 : 0 < 7 / 80 + 9 / (80 * a ^ 2) := by positivity
    have hc1 : 0 < 9 * (a ^ 2 - 1) / (80 * a ^ 2) :=
      div_pos (mul_pos (by norm_num) (by nlinarith [ha])) (by positivity)
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · exact (mul_eq_zero.mp hv0).resolve_left hc0.ne'
    · exact (mul_eq_zero.mp hv1).resolve_left hc1.ne'

/-- Equal primary masses `(1/3, 1/3, 1/3)` for the $n = 3$ equilateral witness. -/
noncomputable def m3Eq : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)

lemma m3Eq_pos (i : Fin 3) : 0 < m3Eq i := by norm_num [m3Eq]

/-- Normalized equilateral triangle configuration for $n = 3$ unit-radius bodies. -/
noncomputable def q0Tri : PlanarConfig 3 :=
  ![!₂[1, 0], !₂[-1 / 2, √3 / 2], !₂[-1 / 2, -√3 / 2]]

private lemma q0Tri_0 : q0Tri 0 = !₂[1, 0] := by rfl
private lemma q0Tri_1 : q0Tri 1 = !₂[-1 / 2, √3 / 2] := by rfl
private lemma q0Tri_2 : q0Tri 2 = !₂[-1 / 2, -√3 / 2] := by rfl

private lemma q0Tri_dist {a b : Fin 3} (hab : a ≠ b) : ‖q0Tri a - q0Tri b‖ = √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals
    apply planarVec_sub_norm (Real.sqrt_nonneg _)
    nlinarith [h3]

private lemma q0Tri_norm (i : Fin 3) : ‖q0Tri i‖ = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  revert i
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, q0Tri_0, planarVec_norm_sq]; norm_num
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, q0Tri_1, planarVec_norm_sq]
    nlinarith [h3]
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, q0Tri_2, planarVec_norm_sq]
    nlinarith [h3]

private lemma q0Tri_sum : q0Tri 0 + q0Tri 1 + q0Tri 2 = 0 := by
  ext c; fin_cases c <;> simp [q0Tri] <;> ring

private lemma q0Tri_isCollisionFree : Dynamics.IsCollisionFree q0Tri := by
  rw [Dynamics.isCollisionFree_iff]
  intro a b hab h
  have hd := q0Tri_dist hab
  rw [h, sub_self, norm_zero] at hd
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' hd.symm

private lemma q0Tri_newtonianPotential : Dynamics.newtonianPotential m3Eq q0Tri = 1 / (3 * √3) := by
  have hd01 : ‖q0Tri 0 - q0Tri 1‖ = √3 := q0Tri_dist (by decide)
  have hd02 : ‖q0Tri 0 - q0Tri 2‖ = √3 := q0Tri_dist (by decide)
  have hd12 : ‖q0Tri 1 - q0Tri 2‖ = √3 := q0Tri_dist (by decide)
  rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [hd01, hd02, hd12]
  simp [m3Eq]; ring

private lemma q0Tri_isNormalizedBalancedConfig :
    IsNormalizedBalancedConfig (diagMat2 1 1) m3Eq q0Tri := by
  have hS : (diagMat2 (1 : ℝ) 1).PosDef := (diagMat2_posDef_iff 1 1).mpr ⟨zero_lt_one, zero_lt_one⟩
  rw [isNormalizedBalancedConfig_iff_relEqVec_of_isCollisionFree hS m3Eq_pos (by decide)
    q0Tri_isCollisionFree]
  intro i
  rw [relEqVec_def, q0Tri_newtonianPotential, diagMat2_one_one, Matrix.toLpLin_one,
    LinearMap.id_apply]
  have hsum : ∑ j ∈ Finset.univ.erase i, (m3Eq j / ‖q0Tri j - q0Tri i‖ ^ 3) •
      (q0Tri j - q0Tri i) = (1 / (9 * √3)) • ((-3 : ℝ) • q0Tri i) := by
    have hcoeff : ∀ j ∈ Finset.univ.erase i, (m3Eq j / ‖q0Tri j - q0Tri i‖ ^ 3) •
        (q0Tri j - q0Tri i) = (1 / (9 * √3)) • (q0Tri j - q0Tri i) := fun j hj ↦ by
      rw [q0Tri_dist (Finset.ne_of_mem_erase hj), m3Eq]
      congr 1
      have h3 : √3 ^ 3 = 3 * √3 := by calc √3 ^ 3 = √3 ^ 2 * √3 := by ring
        _ = 3 * √3 := by rw [Real.sq_sqrt (by norm_num)]
      rw [h3]; ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.smul_sum]
    congr 1
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, q0Tri j = -q0Tri i := by
      have hs : ∑ j : Fin 3, q0Tri j = 0 := by rw [Fin.sum_univ_three]; exact q0Tri_sum
      rw [← Finset.add_sum_erase Finset.univ q0Tri (Finset.mem_univ i)] at hs
      exact eq_neg_of_add_eq_zero_right hs
    have hcard : (Finset.univ.erase i).card = 2 := by simp
    rw [Finset.sum_sub_distrib, hsum_erase, Finset.sum_const, hcard]
    module
  rw [hsum, smul_smul, ← add_smul]
  have hsq : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [show (1 / (9 * √3)) * (-3 : ℝ) + 1 / (3 * √3) = 0 by field_simp [hsq]; ring, zero_smul]

private lemma invCubeKernelFDeriv_norm_sqrt3 {x v : PlanarVec} (hx : ‖x‖ = √3) :
    invCubeKernelFDeriv x v = (1 / (3 * √3)) • v - ((1 / (3 * √3)) * ⟪x, v⟫_ℝ) • x := by
  have hsq : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have h3 : √3 ^ 3 = 3 * √3 := by calc √3 ^ 3 = √3 ^ 2 * √3 := by ring
    _ = 3 * √3 := by rw [Real.sq_sqrt (by norm_num)]
  have h5 : √3 ^ 5 = 9 * √3 := by calc √3 ^ 5 = (√3 ^ 2) ^ 2 * √3 := by ring
    _ = 9 * √3 := by rw [Real.sq_sqrt (by norm_num)]; ring
  rw [invCubeKernelFDeriv_apply, hx, h3, h5]
  congr 1
  · congr 1; ring
  · congr 1; field_simp [hsq]; ring

/-- **Witness 3 (primary)**: `q0Tri` is a non-degenerate normalized central configuration for
equal masses `(1/3, 1/3, 1/3)`. -/
theorem witness3_primary_nondegenerate : IsNondegenerateNormalizedBC 1 1 m3Eq q0Tri := by
  have hbal := q0Tri_isNormalizedBalancedConfig
  have hS : (diagMat2 (1 : ℝ) 1).PosDef := (diagMat2_posDef_iff 1 1).mpr ⟨zero_lt_one, zero_lt_one⟩
  rw [rem_moczurad_cc_lin zero_lt_one m3Eq_pos hbal]
  have hker : LinearMap.ker (bcHessianLin (diagMat2 1 1) m3Eq q0Tri :
      PlanarConfig 3 →ₗ[ℝ] PlanarConfig 3) = ℝ ∙ rotConfig q0Tri := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (rotConfig_mem_ker_bcHessianLin zero_lt_one m3Eq_pos hbal)))
    intro u hu
    have huT := ker_bcHessianLin_le_tangentNormalized hS m3Eq_pos hbal hu
    rw [mem_tangentNormalized_iff] at huT
    have hu_sum : u 0 + u 1 + u 2 = 0 := by
      have h1 := congr_arg ((3 : ℝ) • ·) huT.1
      rw [Fin.sum_univ_three, smul_add, smul_add] at h1
      simpa [m3Eq] using h1
    have hu_orth : ⟪q0Tri 0, u 0⟫_ℝ + ⟪q0Tri 1, u 1⟫_ℝ + ⟪q0Tri 2, u 2⟫_ℝ = 0 := by
      have h2 := congr_arg (3 * ·) huT.2
      rw [Dynamics.massInner_def, Fin.sum_univ_three, mul_add, mul_add] at h2
      simp only [m3Eq, matMulConfig_apply, diagMat2_one_one, Matrix.toLpLin_one,
        LinearMap.id_apply] at h2
      linarith
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have hrad : ∀ i : Fin 3,
        ∑ j ∈ Finset.univ.erase i, ⟪q0Tri j - q0Tri i, u j - u i⟫_ℝ • (q0Tri j - q0Tri i) = 0 :=
      fun i ↦ by
        have hi := congr_fun hu i
        rw [bcHessianLin_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          newtonianGradFDeriv_apply, matMulConfig_apply, q0Tri_newtonianPotential, diagMat2_one_one,
          Matrix.toLpLin_one, LinearMap.id_apply] at hi
        have hsum_er : ∑ j ∈ Finset.univ.erase i,
            m3Eq j • invCubeKernelFDeriv (q0Tri j - q0Tri i) (u j - u i) =
            (1 / (9 * √3)) • ∑ j ∈ Finset.univ.erase i, (u j - u i) -
              (1 / (9 * √3)) • ∑ j ∈ Finset.univ.erase i,
                ⟪q0Tri j - q0Tri i, u j - u i⟫_ℝ • (q0Tri j - q0Tri i) := by
          have hterm : ∀ j ∈ Finset.univ.erase i,
              m3Eq j • invCubeKernelFDeriv (q0Tri j - q0Tri i) (u j - u i) =
                (1 / (9 * √3)) • (u j - u i) -
                  (1 / (9 * √3)) • (⟪q0Tri j - q0Tri i, u j - u i⟫_ℝ • (q0Tri j - q0Tri i)) :=
            fun j hj ↦ by
              rw [invCubeKernelFDeriv_norm_sqrt3 (q0Tri_dist (Finset.ne_of_mem_erase hj)),
                m3Eq, smul_sub, smul_smul, smul_smul, smul_smul]
              congr 1
              · congr 1; ring
              · congr 1; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum,
            ← Finset.smul_sum]
        have hu_er : ∑ j ∈ Finset.univ.erase i, (u j - u i) = (-(3 : ℝ)) • u i := by
          have hs : ∑ j : Fin 3, u j = 0 := by rw [Fin.sum_univ_three]; exact hu_sum
          rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)] at hs
          have hcard : (Finset.univ.erase i).card = 2 := by simp
          rw [Finset.sum_sub_distrib, eq_neg_of_add_eq_zero_right hs, Finset.sum_const, hcard]
          module
        rw [hsum_er, hu_er, sub_eq_add_neg, add_assoc] at hi
        have hcancel : (1 / (9 * √3)) • ((-(3 : ℝ)) • u i) + (1 / (3 * √3)) • u i = 0 := by
          have hsq : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
          rw [smul_smul, ← add_smul,
            show (1 / (9 * √3)) * (-3 : ℝ) + 1 / (3 * √3) = 0 by field_simp [hsq]; ring,
            zero_smul]
        rw [add_left_comm, hcancel, add_zero, neg_eq_zero, smul_eq_zero] at hi
        have hsq : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
        exact hi.resolve_left (by positivity)
    set c02 : ℝ := ⟪q0Tri 0 - q0Tri 2, u 0 - u 2⟫_ℝ
    set c12 : ℝ := ⟪q0Tri 1 - q0Tri 2, u 1 - u 2⟫_ℝ
    set c01 : ℝ := ⟪q0Tri 0 - q0Tri 1, u 0 - u 1⟫_ℝ
    have hr2 := hrad 2
    rw [univ_erase_fin3_2, Finset.sum_pair (by decide)] at hr2
    have hx2 := congr_arg (· (0 : Fin 2)) hr2
    have hy2 := congr_arg (· (1 : Fin 2)) hr2
    change c02 • (q0Tri 0 - q0Tri 2) + c12 • (q0Tri 1 - q0Tri 2) = 0 at hr2
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      PiLp.sub_apply] at hx2 hy2
    change c02 * (q0Tri 0 0 - q0Tri 2 0) + c12 * (q0Tri 1 0 - q0Tri 2 0) = 0 at hx2
    change c02 * (q0Tri 0 1 - q0Tri 2 1) + c12 * (q0Tri 1 1 - q0Tri 2 1) = 0 at hy2
    rw [q0Tri_0, q0Tri_1, q0Tri_2] at hx2 hy2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hx2 hy2
    have hc02 : c02 = 0 := by linarith
    have hc12 : c12 = 0 := by
      rw [hc02] at hy2
      have hlin : √3 * c12 = 0 := by linarith
      exact (mul_eq_zero.mp hlin).resolve_left
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hr1 := hrad 1
    rw [univ_erase_fin3_1, Finset.sum_pair (by decide)] at hr1
    have hx1 := congr_arg (· (0 : Fin 2)) hr1
    have hsym12 : ⟪q0Tri 2 - q0Tri 1, u 2 - u 1⟫_ℝ = 0 := by
      rw [← neg_sub (q0Tri 1) (q0Tri 2), ← neg_sub (u 1) (u 2), inner_neg_neg]; exact hc12
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      PiLp.sub_apply] at hx1
    change c01 * (q0Tri 0 0 - q0Tri 1 0) +
      ⟪q0Tri 2 - q0Tri 1, u 2 - u 1⟫_ℝ * (q0Tri 2 0 - q0Tri 1 0) = 0 at hx1
    rw [hsym12, q0Tri_0, q0Tri_1, q0Tri_2] at hx1
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, add_zero] at hx1
    have hc01 : c01 = 0 := by linarith
    have hc12_exp : u 1 1 - u 2 1 = 0 := by
      have h12' : c12 = √3 * (u 1 1 - u 2 1) := by
        dsimp only [c12]
        rw [PiLp.inner_apply, Fin.sum_univ_two, q0Tri_1, q0Tri_2]
        simp; ring
      rw [hc12] at h12'
      exact (mul_eq_zero.mp h12'.symm).resolve_left
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hc01_exp : (3 / 2 : ℝ) * (u 0 0 - u 1 0) - (√3 / 2) * (u 0 1 - u 1 1) = 0 := by
      dsimp only [c01] at hc01
      rw [PiLp.inner_apply, Fin.sum_univ_two, q0Tri_0, q0Tri_1] at hc01
      simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial] at hc01
      linarith
    have horth_exp : u 0 0 - (1 / 2 : ℝ) * (u 1 0 + u 2 0) +
        (√3 / 2) * (u 1 1 - u 2 1) = 0 := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two, q0Tri_0, q0Tri_1, q0Tri_2] at hu_orth
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial] at hu_orth
      linarith
    have hsx : u 0 0 + u 1 0 + u 2 0 = 0 := by
      simpa using congr_arg (· (0 : Fin 2)) hu_sum
    have hsy : u 0 1 + u 1 1 + u 2 1 = 0 := by
      simpa using congr_arg (· (1 : Fin 2)) hu_sum
    have hu21 : u 2 1 = u 1 1 := by linarith
    have hu01 : u 0 1 = -2 * u 1 1 := by linarith
    have horth_exp' : u 0 0 - (1 / 2 : ℝ) * (u 1 0 + u 2 0) = 0 := by
      rw [hu21, sub_self, mul_zero, add_zero] at horth_exp
      exact horth_exp
    have hu00 : u 0 0 = 0 := by linarith
    have hc01_exp' : -(3 / 2 : ℝ) * u 1 0 + (3 / 2 : ℝ) * (√3 * u 1 1) = 0 := by
      rw [hu00, hu01] at hc01_exp
      linarith
    have hu10 : u 1 0 = √3 * u 1 1 := by linarith
    have hu20 : u 2 0 = -√3 * u 1 1 := by linarith
    rw [Submodule.mem_span_singleton]
    refine ⟨-2 * u 1 1, ?_⟩
    refine funext (forall_fin_three.mpr
      ⟨PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
       PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
       PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩)
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, rotConfig_apply, rot90_apply_zero,
        q0Tri_0, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hu00]; ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, rotConfig_apply, rot90_apply_one,
        q0Tri_0, Matrix.cons_val_zero]
      rw [hu01]; ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, rotConfig_apply, rot90_apply_zero,
        q0Tri_1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hu10]; ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, rotConfig_apply, rot90_apply_one,
        q0Tri_1, Matrix.cons_val_zero]
      ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, rotConfig_apply, rot90_apply_zero,
        q0Tri_2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hu20]; ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, rotConfig_apply, rot90_apply_one,
        q0Tri_2, Matrix.cons_val_zero]
      rw [hu21]; ring
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (bcHessianLin (diagMat2 1 1) m3Eq q0Tri : PlanarConfig 3 →ₗ[ℝ] PlanarConfig 3)
  have hfr_ker : Module.finrank ℝ (LinearMap.ker (bcHessianLin (diagMat2 1 1) m3Eq q0Tri :
      PlanarConfig 3 →ₗ[ℝ] PlanarConfig 3)) = 1 := by
    rw [hker]
    exact finrank_span_singleton (rotConfig_ne_zero_of_normalized hbal.mem_normalizedConfigSet)
  rw [finrank_planarConfig, hfr_ker] at hrank
  omega

/-- **Witness 3 (restricted origin)**: `0` is a non-degenerate restricted equilibrium of `q0Tri`.
-/
theorem witness3_origin_restricted_nondegenerate :
    IsNondegenerateRestrictedBC (diagMat2 1 1) m3Eq q0Tri 0 := by
  have hsep : ∀ j : Fin 3, q0Tri j ≠ 0 := fun j h ↦ by
    have hn := q0Tri_norm j; rw [h, norm_zero] at hn; norm_num at hn
  rw [isNondegenerateRestrictedBC_iff_ker_eq_bot, isRestrictedBC_iff]
  refine ⟨⟨hsep, ?_⟩, ?_⟩
  · have hterm : ∀ j : Fin 3, (m3Eq j / ‖q0Tri j - 0‖ ^ 3) • (q0Tri j - 0) =
        (1 / 3 : ℝ) • q0Tri j := fun j ↦ by
      rw [sub_zero, q0Tri_norm j, one_pow, div_one, m3Eq]
    rw [restrictedGrad_def, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.smul_sum,
      Fin.sum_univ_three, q0Tri_sum, smul_zero, map_zero, smul_zero, add_zero]
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hhes : ∀ v : PlanarVec,
        restrictedHessianLin (diagMat2 1 1) m3Eq q0Tri 0 v = (1 / 2 + 1 / (3 * √3)) • v :=
      fun v ↦ by
        have hn0 : ‖!₂[q0Tri 0 0, q0Tri 0 1]‖ = 1 := by
          rw [← planarVec_eta (q0Tri 0)]; exact q0Tri_norm 0
        have hn1 : ‖!₂[q0Tri 1 0, q0Tri 1 1]‖ = 1 := by
          rw [← planarVec_eta (q0Tri 1)]; exact q0Tri_norm 1
        have hn2 : ‖!₂[q0Tri 2 0, q0Tri 2 1]‖ = 1 := by
          rw [← planarVec_eta (q0Tri 2)]; exact q0Tri_norm 2
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
            Fin.sum_univ_three, smul_eq_mul, q0Tri_newtonianPotential, diagMat2_one_one,
            Matrix.toLpLin_one, LinearMap.id_apply, sub_zero]
          rw [planarVec_eta v, planarVec_eta (q0Tri 0), planarVec_eta (q0Tri 1),
            planarVec_eta (q0Tri 2), invCubeKernelFDeriv_explicit, invCubeKernelFDeriv_explicit,
            invCubeKernelFDeriv_explicit, hn0, hn1, hn2, q0Tri_0, q0Tri_1, q0Tri_2]
          simp [m3Eq]; ring
        · simp only [restrictedHessianLin_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
            Fin.sum_univ_three, smul_eq_mul, q0Tri_newtonianPotential, diagMat2_one_one,
            Matrix.toLpLin_one, LinearMap.id_apply, sub_zero]
          rw [planarVec_eta v, planarVec_eta (q0Tri 0), planarVec_eta (q0Tri 1),
            planarVec_eta (q0Tri 2), invCubeKernelFDeriv_explicit, invCubeKernelFDeriv_explicit,
            invCubeKernelFDeriv_explicit, hn0, hn1, hn2, q0Tri_0, q0Tri_1, q0Tri_2]
          simp [m3Eq]
          ring_nf
          rw [h3]
          ring
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hhes, smul_eq_zero] at hv
    have hc : 0 < 1 / 2 + 1 / (3 * √3) := by positivity
    exact hv.resolve_left hc.ne'

private noncomputable def rot120Orth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![-(1 / 2 : ℝ), -(√3 / 2)], ![√3 / 2, -(1 / 2)]], by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h3]⟩

private noncomputable def cycle3 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Universal symmetry pinning for any rotational-slice analytic branch from `(q0Tri, 0)`:
$\mathbb{Z}/3\mathbb{Z}$ equivariance forces $q_4(m_4) = 0$ identically near $m_4 = 0$. -/
theorem witness3_branch_last_body_eq_zero {q : ℝ → PlanarConfig 3} {qNext : ℝ → PlanarVec}
    (hq_an : AnalyticAt ℝ q 0) (hqNext_an : AnalyticAt ℝ qNext 0)
    (hq0 : q 0 = q0Tri) (hqNext0 : qNext 0 = 0)
    (hslice : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q mNext - q0Tri ∈ rotSliceSubmodule m3Eq q0Tri)
    (hbal : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m3Eq mNext)
        (appendConfig (q mNext) (qNext mNext))) :
    ∀ᶠ mNext in nhds (0 : ℝ), qNext mNext = 0 := by
  have hq0_sym : orthoConfig rot120Orth q0Tri = permuteConfig cycle3 q0Tri := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i c
    fin_cases i <;> fin_cases c <;>
      simp [orthoConfig_apply, permuteConfig_apply, cycle3, q0Tri, rot120Orth,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;>
      nlinarith [h3]
  have hOO : rot120Orth.1 * rot120Orth.1ᵀ = 1 := by
    have h := rot120Orth.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
  have hsym := symm_inheritance_of_analytic_branch zero_lt_one zero_lt_one m3Eq_pos
    witness3_primary_nondegenerate witness3_origin_restricted_nondegenerate rot120Orth
    (by simp [diagMat2_one_one, hOO])
    cycle3 (fun _ ↦ rfl) hq0_sym (map_zero _) hq_an hqNext_an hq0 hqNext0 (fun _ ↦ hslice) hbal
  filter_upwards [hsym] with mNext ⟨_, hfix⟩
  have h0 := congr_arg (· (0 : Fin 2)) hfix
  have h1 := congr_arg (· (1 : Fin 2)) hfix
  simp only [rot120Orth, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    PiLp.toLp_apply] at h0 h1
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx0 : 3 * qNext mNext 0 + √3 * qNext mNext 1 = 0 := by linarith
  have hy0 : √3 * qNext mNext 0 - 3 * qNext mNext 1 = 0 := by linarith
  have h12x : (9 + √3 ^ 2) * qNext mNext 0 =
      3 * (3 * qNext mNext 0 + √3 * qNext mNext 1) +
        √3 * (√3 * qNext mNext 0 - 3 * qNext mNext 1) := by ring
  rw [hx0, hy0, mul_zero, mul_zero, add_zero, h3] at h12x
  have hx : qNext mNext 0 = 0 := by linarith
  have hy : qNext mNext 1 = 0 := by
    rw [hx, mul_zero, zero_add, mul_eq_zero] at hx0
    exact hx0.resolve_left (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [hx], by simp [hy]⟩)

/-- **Witness 3 (zero last body)**: the $n = 3$ equilateral triangle + origin continuation
exists and satisfies $q_4(m_4) = 0$ identically in a neighborhood of $m_4 = 0$. -/
theorem witness3_last_body_identically_zero :
    ∃ (q : ℝ → PlanarConfig 3) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q0Tri ∧ qNext 0 = 0 ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m3Eq mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ), qNext mNext = 0) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hslice, hbal, _⟩ :=
    prop4_analyticContinuation_unique zero_lt_one zero_lt_one m3Eq_pos
      witness3_primary_nondegenerate witness3_origin_restricted_nondegenerate
  refine ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal.mono fun _ h ↦ h.1, ?_⟩
  exact witness3_branch_last_body_eq_zero hqa hqNa hq0 hqN0
    ((hslice rfl).filter_mono nhdsWithin_le_nhds)
    ((hbal.mono fun _ h ↦ h.1).filter_mono nhdsWithin_le_nhds)

end ConcreteWitnesses

end Papers.arxiv_2207_04413
