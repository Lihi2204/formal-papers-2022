module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded
public import Papers.arxiv_2208_08633.PisierSpace
public import Papers.arxiv_2208_08633.StepProjections

import Papers.arxiv_2208_08633.InductiveLimit
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Counterexample to Unconstrained Generalization in Remark 3.8

This module provides a compiling counterexample on genuine building-block carriers showing that
the generalized construction stated in Remark 3.8 of `main.tex`
(`arXiv:2208.08633v1`, lines 557–559) requires either full off-diagonal disjointness
`∀ m k, α m ∘ p ≠ α k` (beyond the stated diagonal condition `α m ∘ p ≠ α m`) or idempotence of
`p|_{S_i}` (under which the stated hypotheses imply full disjointness).

Specifically, on $E = \mathbb{C}$ and block $i = 1$ ($B_2 = L^1(\mathbb{T})$,
$S_2 = H^1(\mathbb{T})$), we construct $p \in \mathcal{B}(B_2, S_2)$ and an injective norm-bounded
sequence $\{\alpha_m\}_{m \in \mathbb{N}} \subset F(S_2, \mathbb{C})$ satisfying
$\alpha_m \circ p \neq 0$, $\alpha_m \circ p \neq \alpha_m$ for all $m$, and
$\alpha_m \circ p \neq \alpha_n \circ p$ for all $m \neq n$, yet $\alpha_1 \circ p = \alpha_0$.
As a result, `pisierGeneralBProj` fails to form an increasing sequence of projections (even failing
idempotence at stage $n = 1$), and both branch-priority disambiguations of the piecewise formula
in `main.tex:502-506` also fail `ContinuousLinearMap.IsIncreasingProjSeq`.

## Main declarations

- `remark38CounterexampleP`: continuous linear operator $B_2 \to_L S_2$ sending $f$ to
  $\hat{f}(0) e_1 + \hat{f}(1) e_2$.
- `remark38CounterexampleAlpha`: sequence of rank-$1$ functionals in $F(S_2, \mathbb{C})$ with
  $\|\alpha_m\| \le 2$, pairwise distinct $\alpha_m$, nonzero pairwise distinct $\alpha_m \circ p$,
  and $\alpha_m \circ p \neq \alpha_m$, but $\alpha_1 \circ p = \alpha_0$.
- `not_isIncreasingProjSeq_remark38Counterexample`: disproof of `IsIncreasingProjSeq` for
  `pisierGeneralBProj`.
- `not_isIncreasingProjSeq_remark38Counterexample_piecewise`: disproof of `IsIncreasingProjSeq`
  under both branch-precedence interpretations of the piecewise coordinate formula.

## Source correspondence

- `main.tex` (`arXiv:2208.08633v1`), Section 3.2, Remark 3.8
  (`main.tex:557-559`).

## Formalization Notes

Documents the missing off-diagonal disjointness (`∀ m k, α m ∘ p ≠ α k`) or idempotence of
`p|_{S_i}` in Remark 3.8 (`main.tex:557-559`), proved sharply repaired in `StepProjections.lean`
(`isIncreasingProjSeq_pisierGeneralBProj` and
`isIncreasingProjSeq_pisierGeneralBProj_of_idempotent`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2208_08633

section Remark38Counterexample

private noncomputable def block1ModeS (k : ℕ) : pisierBlockS 1 :=
  pisierBlockS1Equiv.symm (fourierModeInS2 k)

private noncomputable def block1ModeB (k : ℕ) : pisierBlockB 1 :=
  (block1ModeS k : pisierBlockB 1)

private theorem norm_block1ModeS (k : ℕ) : ‖block1ModeS k‖ = 1 := by
  change ‖pisierBlockS1Equiv.symm (fourierModeInS2 k)‖ = 1
  rw [LinearIsometryEquiv.norm_map, norm_fourierModeInS2]

private theorem block1ModeB_ne_zero (k : ℕ) : block1ModeB k ≠ 0 := by
  intro h0
  have h1 : ‖block1ModeS k‖ = 0 := by
    rw [← Submodule.norm_coe]
    change ‖block1ModeB k‖ = 0
    rw [h0, norm_zero]
  rw [norm_block1ModeS] at h1
  exact one_ne_zero h1

private noncomputable def block1FourierB (k : ℤ) : pisierBlockB 1 →L[ℂ] ℂ :=
  (circleFourierCLM k).comp pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap

private noncomputable def block1FourierS (k : ℕ) : pisierBlockS 1 →L[ℂ] ℂ :=
  (block1FourierB (k : ℤ)).comp (pisierBlockS 1).subtypeL

private theorem norm_block1FourierS_le (k : ℕ) : ‖block1FourierS k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
  change ‖circleFourierCLM (k : ℤ) (pisierBlockB1Equiv (s : pisierBlockB 1))‖ ≤ 1 * ‖s‖
  calc
    ‖circleFourierCLM (k : ℤ) (pisierBlockB1Equiv (s : pisierBlockB 1))‖
      ≤ ‖circleFourierCLM (k : ℤ)‖ * ‖pisierBlockB1Equiv (s : pisierBlockB 1)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖pisierBlockB1Equiv (s : pisierBlockB 1)‖ :=
        mul_le_mul_of_nonneg_right (norm_circleFourierCLM_le _) (norm_nonneg _)
    _ = 1 * ‖s‖ := by rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe]

private theorem block1FourierB_modeB (k : ℤ) (n : ℕ) :
    block1FourierB k (block1ModeB n) = if k = (n : ℤ) then 1 else 0 := by
  dsimp only [block1FourierB, block1ModeB, block1ModeS]
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, pisierBlockB1Equiv_coe_symm, coe_fourierModeInS2,
    circleFourierCLM_fourierLp]

private theorem block1FourierS_modeS (k n : ℕ) :
    block1FourierS k (block1ModeS n) = if k = n then 1 else 0 := by
  dsimp only [block1FourierS]
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  change block1FourierB (k : ℤ) (block1ModeB n) = if k = n then 1 else 0
  rw [block1FourierB_modeB]
  by_cases hkn : k = n
  · subst hkn; simp
  · have hne : (k : ℤ) ≠ (n : ℤ) := by omega
    simp [hkn, hne]

/-- Non-idempotent building-block operator $p : B_2 \to_L S_2$ sending $f$ to
$\hat{f}(0)\, e_1 + \hat{f}(1)\, e_2$. -/
noncomputable def remark38CounterexampleP : pisierBlockB 1 →L[ℂ] pisierBlockS 1 :=
  (block1FourierB 0).smulRight (block1ModeS 1) + (block1FourierB 1).smulRight (block1ModeS 2)

private theorem remark38CounterexampleP_modeB (k : ℕ) :
    remark38CounterexampleP (block1ModeB k) =
      (if k = 0 then block1ModeS 1 else 0) + (if k = 1 then block1ModeS 2 else 0) := by
  rcases k with _ | _ | k
  · simp [remark38CounterexampleP, block1FourierB_modeB]
  · simp [remark38CounterexampleP, block1FourierB_modeB]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
      ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
    simp only [remark38CounterexampleP, add_apply, ContinuousLinearMap.smulRight_apply,
      block1FourierB_modeB]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
      ite_eq_right_iff.mpr fun h ↦ False.elim (by omega), zero_smul, zero_smul, add_zero]

private noncomputable def remark38CounterexampleOp : ℕ → pisierBlockS 1 →L[ℂ] ℂ
  | 0 => block1FourierS 1
  | 1 => block1FourierS 2
  | m + 2 => block1FourierS 1 + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) • block1FourierS 2

private theorem norm_remark38CounterexampleOp_zero : ‖remark38CounterexampleOp 0‖ = 1 := by
  refine le_antisymm (norm_block1FourierS_le 1) ?_
  have h1 := ContinuousLinearMap.le_opNorm (remark38CounterexampleOp 0) (block1ModeS 1)
  have hval : remark38CounterexampleOp 0 (block1ModeS 1) = 1 := by
    simp [remark38CounterexampleOp, block1FourierS_modeS]
  rw [hval, norm_one, norm_block1ModeS, mul_one] at h1
  exact h1

private theorem norm_remark38CounterexampleOp_one : ‖remark38CounterexampleOp 1‖ = 1 := by
  refine le_antisymm (norm_block1FourierS_le 2) ?_
  have h1 := ContinuousLinearMap.le_opNorm (remark38CounterexampleOp 1) (block1ModeS 2)
  have hval : remark38CounterexampleOp 1 (block1ModeS 2) = 1 := by
    simp [remark38CounterexampleOp, block1FourierS_modeS]
  rw [hval, norm_one, norm_block1ModeS, mul_one] at h1
  exact h1

private theorem norm_remark38CounterexampleOp_le_two (m : ℕ) :
    ‖remark38CounterexampleOp m‖ ≤ 2 := by
  rcases m with _ | _ | m
  · exact norm_remark38CounterexampleOp_zero.le.trans (by norm_num)
  · exact norm_remark38CounterexampleOp_one.le.trans (by norm_num)
  · calc
      ‖remark38CounterexampleOp (m + 2)‖
        ≤ ‖block1FourierS 1‖ + ‖(((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) • block1FourierS 2‖ :=
          norm_add_le _ _
      _ ≤ 1 + (1 / 2 : ℝ) ^ (m + 2) * 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact add_le_add (norm_block1FourierS_le 1)
            (mul_le_mul_of_nonneg_left (norm_block1FourierS_le 2) (by positivity))
      _ ≤ 1 + 1 := by
          have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
      _ = 2 := by norm_num

private theorem remark38CounterexampleOp_ne_zero (m : ℕ) :
    remark38CounterexampleOp m ≠ 0 := by
  rcases m with _ | _ | m
  · intro h0
    have hval := DFunLike.congr_fun h0 (block1ModeS 1)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at hval
  · intro h0
    have hval := DFunLike.congr_fun h0 (block1ModeS 2)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at hval
  · intro h0
    have hval := DFunLike.congr_fun h0 (block1ModeS 1)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at hval

/-- Sequence of nonzero rank-1 functionals $\alpha_m \in F(S_2, \mathbb{C})$ satisfying every
explicit condition of Remark 3.8 while colliding off-diagonally at $\alpha_1 \circ p = \alpha_0$. -/
noncomputable def remark38CounterexampleAlpha (m : ℕ) : PisierBlockIndex 1 ℂ :=
  ⟨remark38CounterexampleOp m, remark38CounterexampleOp_ne_zero m, inferInstance⟩

private theorem remark38CounterexampleAlpha_comp_zero :
    (remark38CounterexampleAlpha 0).1.comp
        (remark38CounterexampleP.comp (pisierBlockS 1).subtypeL) =
      block1FourierS 0 := by
  ext s : 1
  change (block1FourierS 1) (remark38CounterexampleP (s : pisierBlockB 1)) = block1FourierS 0 s
  simp only [remark38CounterexampleP, add_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, block1FourierS_modeS]
  change block1FourierB 0 (s : pisierBlockB 1) * 1 +
      block1FourierB 1 (s : pisierBlockB 1) * 0 =
    block1FourierB 0 (s : pisierBlockB 1)
  ring

private theorem remark38CounterexampleAlpha_comp_one :
    (remark38CounterexampleAlpha 1).1.comp
        (remark38CounterexampleP.comp (pisierBlockS 1).subtypeL) =
      (remark38CounterexampleAlpha 0).1 := by
  ext s : 1
  change (block1FourierS 2) (remark38CounterexampleP (s : pisierBlockB 1)) = block1FourierS 1 s
  simp only [remark38CounterexampleP, add_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, block1FourierS_modeS]
  change block1FourierB 0 (s : pisierBlockB 1) * 0 +
      block1FourierB 1 (s : pisierBlockB 1) * 1 =
    block1FourierB 1 (s : pisierBlockB 1)
  ring

private theorem remark38CounterexampleAlpha_comp_succ_succ (m : ℕ) :
    (remark38CounterexampleAlpha (m + 2)).1.comp
        (remark38CounterexampleP.comp (pisierBlockS 1).subtypeL) =
      block1FourierS 0 + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) • block1FourierS 1 := by
  ext s : 1
  change (block1FourierS 1 + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) • block1FourierS 2)
      (remark38CounterexampleP (s : pisierBlockB 1)) =
    block1FourierS 0 s + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) * block1FourierS 1 s
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  simp only [remark38CounterexampleP, add_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_apply, smul_eq_mul, block1FourierS_modeS, h12, h21, ↓reduceIte]
  change block1FourierB 0 (s : pisierBlockB 1) * (1 + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) * 0) +
      block1FourierB 1 (s : pisierBlockB 1) * (0 + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) * 1) =
    block1FourierB 0 (s : pisierBlockB 1) +
      (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : ℂ) * block1FourierB 1 (s : pisierBlockB 1)
  ring

theorem remark38Counterexample_comp_ne_zero (m : ℕ) :
    (remark38CounterexampleAlpha m).1.comp
      (remark38CounterexampleP.comp (pisierBlockS 1).subtypeL) ≠ 0 := by
  rcases m with _ | _ | m
  · rw [remark38CounterexampleAlpha_comp_zero]
    intro h0
    have hval := DFunLike.congr_fun h0 (block1ModeS 0)
    simp [block1FourierS_modeS] at hval
  · rw [remark38CounterexampleAlpha_comp_one]
    exact remark38CounterexampleOp_ne_zero 0
  · rw [remark38CounterexampleAlpha_comp_succ_succ]
    intro h0
    have hval := DFunLike.congr_fun h0 (block1ModeS 0)
    simp [block1FourierS_modeS] at hval

theorem remark38Counterexample_bddAbove :
    BddAbove (Set.range fun m ↦ ‖(remark38CounterexampleAlpha m).1‖) :=
  ⟨2, by rintro _ ⟨m, rfl⟩; exact norm_remark38CounterexampleOp_le_two m⟩

theorem remark38Counterexample_alpha_injective :
    Function.Injective remark38CounterexampleAlpha := by
  intro m k heq
  have hop : remark38CounterexampleOp m = remark38CounterexampleOp k :=
    congrArg Subtype.val heq
  have h12 : (1 : ℕ) ≠ 2 := by decide
  rcases m with _ | _ | m <;> rcases k with _ | _ | k
  · rfl
  · have h1 := DFunLike.congr_fun hop (block1ModeS 1)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at h1
  · have h2 := DFunLike.congr_fun hop (block1ModeS 2)
    simp only [remark38CounterexampleOp, add_apply, smul_apply, smul_eq_mul,
      block1FourierS_modeS, h12, ↓reduceIte, mul_one, zero_add] at h2
    have hne : ((1 / 2 : ℝ) ^ (k + 2) : ℝ) ≠ 0 := by positivity
    exact absurd (Complex.ofReal_eq_zero.mp h2.symm) hne
  · have h1 := DFunLike.congr_fun hop (block1ModeS 1)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at h1
  · rfl
  · have h1 := DFunLike.congr_fun hop (block1ModeS 1)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at h1
  · have h2 := DFunLike.congr_fun hop (block1ModeS 2)
    simp only [remark38CounterexampleOp, add_apply, smul_apply, smul_eq_mul,
      block1FourierS_modeS, h12, ↓reduceIte, mul_one, zero_add] at h2
    have hne : ((1 / 2 : ℝ) ^ (m + 2) : ℝ) ≠ 0 := by positivity
    exact absurd (Complex.ofReal_eq_zero.mp h2) hne
  · have h1 := DFunLike.congr_fun hop (block1ModeS 1)
    simp [remark38CounterexampleOp, block1FourierS_modeS] at h1
  · have h2 := DFunLike.congr_fun hop (block1ModeS 2)
    simp only [remark38CounterexampleOp, add_apply, smul_apply, smul_eq_mul,
      block1FourierS_modeS, h12, ↓reduceIte, mul_one, zero_add] at h2
    have hreal : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (k + 2) :=
      Complex.ofReal_injective h2
    have hm : m + 2 = k + 2 :=
      (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).injective hreal
    omega

theorem remark38Counterexample_comp_ne_self (m : ℕ) :
    (remark38CounterexampleAlpha m).1.comp
        (remark38CounterexampleP.comp (pisierBlockS 1).subtypeL) ≠
      (remark38CounterexampleAlpha m).1 := by
  intro heq
  rcases m with _ | _ | m
  · rw [remark38CounterexampleAlpha_comp_zero] at heq
    have h0 := DFunLike.congr_fun heq (block1ModeS 0)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0
  · rw [remark38CounterexampleAlpha_comp_one] at heq
    have h1 := DFunLike.congr_fun heq (block1ModeS 1)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h1
  · rw [remark38CounterexampleAlpha_comp_succ_succ] at heq
    have h0 := DFunLike.congr_fun heq (block1ModeS 0)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0

theorem remark38Counterexample_comp_injective :
    Function.Injective fun m ↦
      (remark38CounterexampleAlpha m).1.comp
        (remark38CounterexampleP.comp (pisierBlockS 1).subtypeL) := by
  intro m k heq
  dsimp only at heq
  have h01 : (0 : ℕ) ≠ 1 := by decide
  rcases m with _ | _ | m <;> rcases k with _ | _ | k
  · rfl
  · rw [remark38CounterexampleAlpha_comp_zero, remark38CounterexampleAlpha_comp_one] at heq
    have h0 := DFunLike.congr_fun heq (block1ModeS 0)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0
  · rw [remark38CounterexampleAlpha_comp_zero, remark38CounterexampleAlpha_comp_succ_succ] at heq
    have h1 := DFunLike.congr_fun heq (block1ModeS 1)
    simp only [add_apply, smul_apply, smul_eq_mul, block1FourierS_modeS,
      h01, ↓reduceIte, mul_one, zero_add] at h1
    have hne : ((1 / 2 : ℝ) ^ (k + 2) : ℝ) ≠ 0 := by positivity
    exact absurd (Complex.ofReal_eq_zero.mp h1.symm) hne
  · rw [remark38CounterexampleAlpha_comp_one, remark38CounterexampleAlpha_comp_zero] at heq
    have h0 := DFunLike.congr_fun heq (block1ModeS 0)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0
  · rfl
  · rw [remark38CounterexampleAlpha_comp_one, remark38CounterexampleAlpha_comp_succ_succ] at heq
    have h0 := DFunLike.congr_fun heq (block1ModeS 0)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0
  · rw [remark38CounterexampleAlpha_comp_succ_succ, remark38CounterexampleAlpha_comp_zero] at heq
    have h1 := DFunLike.congr_fun heq (block1ModeS 1)
    simp only [add_apply, smul_apply, smul_eq_mul, block1FourierS_modeS,
      h01, ↓reduceIte, mul_one, zero_add] at h1
    have hne : ((1 / 2 : ℝ) ^ (m + 2) : ℝ) ≠ 0 := by positivity
    exact absurd (Complex.ofReal_eq_zero.mp h1) hne
  · rw [remark38CounterexampleAlpha_comp_succ_succ, remark38CounterexampleAlpha_comp_one] at heq
    have h0 := DFunLike.congr_fun heq (block1ModeS 0)
    simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0
  · rw [remark38CounterexampleAlpha_comp_succ_succ,
      remark38CounterexampleAlpha_comp_succ_succ] at heq
    have h1 := DFunLike.congr_fun heq (block1ModeS 1)
    simp only [add_apply, smul_apply, smul_eq_mul, block1FourierS_modeS,
      h01, ↓reduceIte, mul_one, zero_add] at h1
    have hreal : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (k + 2) :=
      Complex.ofReal_injective h1
    have hm : m + 2 = k + 2 :=
      (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).injective hreal
    omega

private noncomputable def cexComposedIdx (m : ℕ) : PisierBlockIndex 1 ℂ :=
  pisierComposedBlockIndex 1 remark38CounterexampleP (remark38CounterexampleAlpha m)
    (remark38Counterexample_comp_ne_zero m)

private theorem cexComposedIdx_one_eq_alpha_zero :
    cexComposedIdx 1 = remark38CounterexampleAlpha 0 :=
  Subtype.ext (by simp [cexComposedIdx, remark38CounterexampleAlpha_comp_one])

private theorem cexComposedIdx_zero_ne_alpha_zero :
    cexComposedIdx 0 ≠ remark38CounterexampleAlpha 0 := by
  intro h
  have hval : (cexComposedIdx 0).1 = (remark38CounterexampleAlpha 0).1 := congrArg Subtype.val h
  simp only [cexComposedIdx, pisierComposedBlockIndex_val] at hval
  exact remark38Counterexample_comp_ne_self 0 hval

private theorem cexComposedIdx_zero_ne_alpha_one :
    cexComposedIdx 0 ≠ remark38CounterexampleAlpha 1 := by
  intro h
  have hval := congrArg Subtype.val h
  rw [cexComposedIdx, pisierComposedBlockIndex_val, remark38CounterexampleAlpha_comp_zero] at hval
  have h0 := DFunLike.congr_fun hval (block1ModeS 0)
  simp [remark38CounterexampleAlpha, remark38CounterexampleOp, block1FourierS_modeS] at h0

private theorem cex_alpha_zero_ne_one :
    remark38CounterexampleAlpha 0 ≠ remark38CounterexampleAlpha 1 :=
  remark38Counterexample_alpha_injective.ne (by omega)

private theorem lp_singleLI_sigma_congr {a₁ a₂ : PisierBlockIndex 1 ℂ} (ha : a₁ = a₂)
    (v : pisierBlockB 1) :
    lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) ⟨1, a₁⟩ v =
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) ⟨1, a₂⟩ v := by
  subst ha; rfl

private theorem lp_eval_sigma_congr (x : PisierBSpace ℂ) {a₁ a₂ : PisierBlockIndex 1 ℂ}
    (ha : a₁ = a₂) :
    x ⟨1, a₁⟩ = x ⟨1, a₂⟩ := by
  subst ha; rfl

private noncomputable abbrev cexBeta0p : PisierIndex ℂ := ⟨1, cexComposedIdx 0⟩
private noncomputable abbrev cexBeta0 : PisierIndex ℂ := ⟨1, remark38CounterexampleAlpha 0⟩
private noncomputable abbrev cexBeta1 : PisierIndex ℂ := ⟨1, remark38CounterexampleAlpha 1⟩
private noncomputable abbrev cexB0 : pisierBlockB 1 := block1ModeB 0
private noncomputable abbrev cexB1 : pisierBlockB 1 := block1ModeB 1
private noncomputable abbrev cexB2 : pisierBlockB 1 := block1ModeB 2

private noncomputable def cexX0 : PisierBSpace ℂ :=
  lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0

private theorem cexBeta0_ne_cexBeta0p : cexBeta0 ≠ cexBeta0p := fun h ↦
  cexComposedIdx_zero_ne_alpha_zero (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)

private theorem cexBeta1_ne_cexBeta0p : cexBeta1 ≠ cexBeta0p := fun h ↦
  cexComposedIdx_zero_ne_alpha_one (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)

private theorem cexBeta1_ne_cexBeta0 : cexBeta1 ≠ cexBeta0 := fun h ↦
  cex_alpha_zero_ne_one (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)

private theorem cexX0_beta0 : cexX0 cexBeta0 = (0 : pisierBlockB 1) :=
  lp.singleLI_apply_ne (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 cexBeta0_ne_cexBeta0p

private theorem cexX0_beta1 : cexX0 cexBeta1 = (0 : pisierBlockB 1) :=
  lp.singleLI_apply_ne (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 cexBeta1_ne_cexBeta0p

private theorem cexX0_beta0p : cexX0 cexBeta0p = cexB0 :=
  lp.singleLI_apply_self (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0

private theorem cexP_cexB0 :
    (remark38CounterexampleP cexB0 : pisierBlockB 1) = cexB1 := by
  change (remark38CounterexampleP (block1ModeB 0) : pisierBlockB 1) = block1ModeB 1
  rw [remark38CounterexampleP_modeB 0]
  simp [block1ModeB]

private theorem cexP_neg_cexB1 :
    (remark38CounterexampleP (-cexB1) : pisierBlockB 1) = -cexB2 := by
  change (remark38CounterexampleP (-block1ModeB 1) : pisierBlockB 1) = -block1ModeB 2
  rw [map_neg, Submodule.coe_neg, remark38CounterexampleP_modeB 1]
  simp [block1ModeB]

private theorem cex_single_beta0p_at_beta1 (v : pisierBlockB 1) :
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p v) cexBeta1 = 0 :=
  lp.singleLI_apply_ne (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p v cexBeta1_ne_cexBeta0p

private theorem cex_single_beta0_at_beta1 (v : pisierBlockB 1) :
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 v) cexBeta1 = 0 :=
  lp.singleLI_apply_ne (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 v cexBeta1_ne_cexBeta0

private theorem cex_single_beta1_at_beta1 (v : pisierBlockB 1) :
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1 v) cexBeta1 = v :=
  lp.singleLI_apply_self (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1 v

private theorem sum_eq_add_of_two {α M : Type*} [AddCommMonoid M]
    (s : Finset α) {a b : α} (hab : a ≠ b) (f : α → M)
    (hmem : ∀ x, x ∈ s ↔ x = a ∨ x = b) :
    ∑ x ∈ s, f x = f a + f b := by
  classical
  have hs : s = {a, b} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hmem x
  rw [hs, Finset.sum_pair hab]

private theorem pisierGeneralBProj_cex_one_apply (x : PisierBSpace ℂ) :
    pisierGeneralBProj 1 remark38CounterexampleP remark38CounterexampleAlpha
        remark38Counterexample_comp_ne_zero 1 x =
      (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (x cexBeta0p) +
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 (x cexBeta0)) -
      ((‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
          (remark38CounterexampleP (x cexBeta0p) : pisierBlockB 1) +
        (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
            (remark38CounterexampleP (x cexBeta0) : pisierBlockB 1)) := by
  rw [pisierGeneralBProj_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, lp.evalCLM_apply, smul_apply,
    Submodule.subtypeL_apply]
  have h1a : cexComposedIdx 1 = remark38CounterexampleAlpha 0 := cexComposedIdx_one_eq_alpha_zero
  change (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (x cexBeta0p) +
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) ⟨1, cexComposedIdx 1⟩
        (x ⟨1, cexComposedIdx 1⟩)) -
    ((‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
        (remark38CounterexampleP (x cexBeta0p) : pisierBlockB 1) +
      (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
          (remark38CounterexampleP (x ⟨1, cexComposedIdx 1⟩) : pisierBlockB 1)) = _
  rw [lp_singleLI_sigma_congr h1a, lp_eval_sigma_congr x h1a]

private theorem cex_eval_diff_beta0 :
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 -
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 cexB1) cexBeta0 = -cexB1 := by
  rw [lp.coeFn_sub, Pi.sub_apply,
    lp.singleLI_apply_ne (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 cexBeta0_ne_cexBeta0p,
    lp.singleLI_apply_self (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 cexB1, zero_sub]

private theorem cex_eval_diff_beta1 :
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 -
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 cexB1) cexBeta1 = 0 := by
  rw [lp.coeFn_sub, Pi.sub_apply, cex_single_beta0p_at_beta1, cex_single_beta0_at_beta1,
    sub_zero]

private theorem cex_eval_tail_beta1 (y : PisierBSpace ℂ) (hy : y cexBeta0 = -cexB1) :
    ((‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
          (remark38CounterexampleP (y cexBeta0p) : pisierBlockB 1) +
      (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
          (remark38CounterexampleP (y cexBeta0) : pisierBlockB 1)) cexBeta1 = -cexB2 := by
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
    cex_single_beta0_at_beta1, cex_single_beta1_at_beta1, smul_zero, zero_add, hy, cexP_neg_cexB1,
    show (remark38CounterexampleAlpha 1).1 = remark38CounterexampleOp 1 from rfl,
    norm_remark38CounterexampleOp_one, Complex.ofReal_one, one_smul]

private theorem cex_eval_two_stage_beta1 (y : PisierBSpace ℂ) (hy : y cexBeta0 = -cexB1) :
    ((lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (y cexBeta0p) +
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 (y cexBeta0)) -
      ((‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
          (remark38CounterexampleP (y cexBeta0p) : pisierBlockB 1) +
        (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
            (remark38CounterexampleP (y cexBeta0) : pisierBlockB 1))) cexBeta1 = cexB2 := by
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, cex_single_beta0p_at_beta1,
    cex_single_beta0_at_beta1, add_zero, cex_eval_tail_beta1 y hy, zero_sub, neg_neg]

private theorem cex_eval_one_stage_beta1 (y : PisierBSpace ℂ) (hy : y cexBeta0 = -cexB1) :
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (y cexBeta0p) -
      ((‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
          (remark38CounterexampleP (y cexBeta0p) : pisierBlockB 1) +
        (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
            (remark38CounterexampleP (y cexBeta0) : pisierBlockB 1))) cexBeta1 = cexB2 := by
  rw [lp.coeFn_sub, Pi.sub_apply, cex_single_beta0p_at_beta1, cex_eval_tail_beta1 y hy,
    zero_sub, neg_neg]

/-- The operator sequence `pisierGeneralBProj` fails idempotence at `n = 1` (and hence fails to be
an increasing sequence of projections) on `(remark38CounterexampleP, remark38CounterexampleAlpha)`,
even though every explicit condition of Remark 3.8 holds. -/
theorem not_isIncreasingProjSeq_remark38Counterexample :
    ¬ ContinuousLinearMap.IsIncreasingProjSeq
      (pisierGeneralBProj 1 remark38CounterexampleP remark38CounterexampleAlpha
        remark38Counterexample_comp_ne_zero) := by
  intro hinc
  let Q := pisierGeneralBProj 1 remark38CounterexampleP remark38CounterexampleAlpha
    remark38Counterexample_comp_ne_zero
  have hQ1_x0_eq :
      Q 1 cexX0 = lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 -
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 cexB1 := by
    change pisierGeneralBProj 1 remark38CounterexampleP remark38CounterexampleAlpha
      remark38Counterexample_comp_ne_zero 1 cexX0 = _
    rw [pisierGeneralBProj_cex_one_apply]
    have hp1 :
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
          (remark38CounterexampleP (cexX0 cexBeta0) : pisierBlockB 1) = 0 := by
      rw [cexX0_beta0, map_zero, Submodule.coe_zero, map_zero]
    rw [hp1, cexX0_beta0p, cexX0_beta0, map_zero, add_zero, cexP_cexB0, smul_zero, add_zero,
      show (remark38CounterexampleAlpha 0).1 = remark38CounterexampleOp 0 from rfl,
      norm_remark38CounterexampleOp_zero, Complex.ofReal_one, one_smul]
  have hQ1_x0_beta0 : Q 1 cexX0 cexBeta0 = -cexB1 := by
    rw [hQ1_x0_eq]; exact cex_eval_diff_beta0
  have hQ1_x0_beta1 : Q 1 cexX0 cexBeta1 = 0 := by
    rw [hQ1_x0_eq]; exact cex_eval_diff_beta1
  have hQ1_sq_beta1 : Q 1 (Q 1 cexX0) cexBeta1 = cexB2 := by
    change pisierGeneralBProj 1 remark38CounterexampleP remark38CounterexampleAlpha
      remark38Counterexample_comp_ne_zero 1 (Q 1 cexX0) cexBeta1 = cexB2
    rw [pisierGeneralBProj_cex_one_apply]
    exact cex_eval_two_stage_beta1 (Q 1 cexX0) hQ1_x0_beta0
  have hidem := DFunLike.congr_fun (hinc.isIdempotentElem 1).eq cexX0
  have h1 := congrArg (fun y : PisierBSpace ℂ ↦ y cexBeta1) hidem
  change Q 1 (Q 1 cexX0) cexBeta1 = Q 1 cexX0 cexBeta1 at h1
  rw [hQ1_sq_beta1, hQ1_x0_beta1] at h1
  exact block1ModeB_ne_zero 2 h1

private noncomputable def cexBranch1Op (β : PisierIndex ℂ) : PisierBSpace ℂ →L[ℂ] PisierBSpace ℂ :=
  (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) β).toContinuousLinearMap.comp
    (lp.evalCLM (𝕜 := ℂ) (E := pisierFiberB ℂ) (p := 1) β)

private noncomputable def cexBranch2Op (m : ℕ) : PisierBSpace ℂ →L[ℂ] PisierBSpace ℂ :=
  (‖(remark38CounterexampleAlpha m).1‖ : ℂ) •
    ((lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ)
        ⟨1, remark38CounterexampleAlpha m⟩).toContinuousLinearMap.comp
      (((pisierBlockS 1).subtypeL.comp remark38CounterexampleP).comp
        (lp.evalCLM (𝕜 := ℂ) (E := pisierFiberB ℂ) (p := 1) ⟨1, cexComposedIdx m⟩)))

private theorem cexBranch1Op_apply (β : PisierIndex ℂ) (x : PisierBSpace ℂ) :
    cexBranch1Op β x = lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) β (x β) := rfl

private theorem cexBranch2Op_zero_apply (x : PisierBSpace ℂ) :
    cexBranch2Op 0 x = (‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
        (remark38CounterexampleP (x cexBeta0p) : pisierBlockB 1) := rfl

private theorem cexBranch2Op_one_apply (x : PisierBSpace ℂ) :
    cexBranch2Op 1 x = (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
        (remark38CounterexampleP (x cexBeta0) : pisierBlockB 1) := by
  dsimp only [cexBranch2Op]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, lp.evalCLM_apply, Submodule.subtypeL_apply]
  change (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
        (remark38CounterexampleP (x ⟨1, cexComposedIdx 1⟩) : pisierBlockB 1) = _
  rw [lp_eval_sigma_congr x cexComposedIdx_one_eq_alpha_zero]

/-- Both branch-priority disambiguations (`branchTwoPriority = true` and `false`) of the
piecewise coordinate formula in `main.tex:502-506` for
`(remark38CounterexampleP, remark38CounterexampleAlpha)`. -/
noncomputable def remark38PiecewiseProj (branchTwoPriority : Bool) (n : ℕ) :
    PisierBSpace ℂ →L[ℂ] PisierBSpace ℂ := by
  classical
  let imgAlphaP : Finset (PisierIndex ℂ) :=
    (Finset.range (n + 1)).image (fun m ↦ ⟨1, cexComposedIdx m⟩)
  let imgAlpha : Finset (PisierIndex ℂ) :=
    (Finset.range (n + 1)).image (fun m ↦ ⟨1, remark38CounterexampleAlpha m⟩)
  let branch1Set : Finset (PisierIndex ℂ) :=
    if branchTwoPriority then imgAlphaP.filter (· ∉ imgAlpha) else imgAlphaP
  let branch2Idx : Finset ℕ :=
    if branchTwoPriority then Finset.range (n + 1)
    else (Finset.range (n + 1)).filter (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ :
      PisierIndex ℂ) ∉ imgAlphaP)
  exact (∑ β ∈ branch1Set, cexBranch1Op β) - ∑ m ∈ branch2Idx, cexBranch2Op m

private theorem remark38PiecewiseProj_zero_false_apply (x : PisierBSpace ℂ) :
    remark38PiecewiseProj false 0 x =
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (x cexBeta0p) -
        (‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
            (remark38CounterexampleP (x cexBeta0p) : pisierBlockB 1) := by
  classical
  change ((∑ β ∈ (Finset.range (0 + 1)).image (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ)),
      cexBranch1Op β) -
    ∑ m ∈ (Finset.range (0 + 1)).filter (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ :
        PisierIndex ℂ) ∉
        (Finset.range (0 + 1)).image (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ))),
      cexBranch2Op m) x = _
  rw [sub_apply, sum_apply, sum_apply]
  have hs1 : ∑ β ∈ (Finset.range (0 + 1)).image
      (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ)), cexBranch1Op β x =
      cexBranch1Op cexBeta0p x := by
    refine Finset.sum_eq_single cexBeta0p ?_ ?_
    · intro β hβ hne
      simp only [Finset.mem_image, Finset.mem_range] at hβ
      rcases hβ with ⟨m, hm, rfl⟩
      obtain rfl : m = 0 := by omega
      exact absurd rfl hne
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hs2 : ∑ m ∈ (Finset.range (0 + 1)).filter (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ :
        PisierIndex ℂ) ∉
        (Finset.range (0 + 1)).image (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ))),
      cexBranch2Op m x = cexBranch2Op 0 x := by
    refine Finset.sum_eq_single 0 ?_ ?_
    · intro m hm hne
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.mem_image]
      rintro ⟨m, hm, hm_eq⟩
      rw [Finset.mem_range] at hm
      obtain rfl : m = 0 := by omega
      exact cexBeta0_ne_cexBeta0p hm_eq.symm
  rw [hs1, hs2, cexBranch1Op_apply, cexBranch2Op_zero_apply]

private theorem remark38PiecewiseProj_one_false_apply (x : PisierBSpace ℂ) :
    remark38PiecewiseProj false 1 x =
      (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (x cexBeta0p) +
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 (x cexBeta0)) -
      (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
        lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
          (remark38CounterexampleP (x cexBeta0) : pisierBlockB 1) := by
  classical
  change ((∑ β ∈ (Finset.range (1 + 1)).image (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ)),
      cexBranch1Op β) -
    ∑ m ∈ (Finset.range (1 + 1)).filter (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ :
        PisierIndex ℂ) ∉
        (Finset.range (1 + 1)).image (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ))),
      cexBranch2Op m) x = _
  rw [sub_apply, sum_apply, sum_apply]
  have hβ1p : (⟨1, cexComposedIdx 1⟩ : PisierIndex ℂ) = cexBeta0 := by
    change (⟨1, cexComposedIdx 1⟩ : PisierIndex ℂ) = ⟨1, remark38CounterexampleAlpha 0⟩
    rw [cexComposedIdx_one_eq_alpha_zero]
  have hs1 : ∑ β ∈ (Finset.range (1 + 1)).image
      (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ)), cexBranch1Op β x =
      cexBranch1Op cexBeta0p x + cexBranch1Op cexBeta0 x := by
    refine sum_eq_add_of_two _ cexBeta0_ne_cexBeta0p.symm _ fun β ↦ ?_
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · left; rfl
      · right; exact hβ1p
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, hβ1p⟩
  have hs2 : ∑ m ∈ (Finset.range (1 + 1)).filter (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ :
        PisierIndex ℂ) ∉
        (Finset.range (1 + 1)).image (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ))),
      cexBranch2Op m x = cexBranch2Op 1 x := by
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro m hm hne
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact absurd (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hβ1p⟩) hm.2
      · exact absurd rfl hne
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.mem_image]
      rintro ⟨m, hm, hm_eq⟩
      rw [Finset.mem_range] at hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact cexBeta1_ne_cexBeta0p hm_eq.symm
      · exact cexBeta1_ne_cexBeta0 (hm_eq.symm.trans hβ1p)
  rw [hs1, hs2, cexBranch1Op_apply, cexBranch1Op_apply, cexBranch2Op_one_apply]

private theorem remark38PiecewiseProj_one_true_apply (x : PisierBSpace ℂ) :
    remark38PiecewiseProj true 1 x =
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p (x cexBeta0p) -
        ((‖(remark38CounterexampleAlpha 0).1‖ : ℂ) •
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0
            (remark38CounterexampleP (x cexBeta0p) : pisierBlockB 1) +
          (‖(remark38CounterexampleAlpha 1).1‖ : ℂ) •
            lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
              (remark38CounterexampleP (x cexBeta0) : pisierBlockB 1)) := by
  classical
  change ((∑ β ∈ ((Finset.range (1 + 1)).image
        (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ))).filter
        (· ∉ (Finset.range (1 + 1)).image
          (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ : PisierIndex ℂ))),
      cexBranch1Op β) -
    ∑ m ∈ Finset.range (1 + 1), cexBranch2Op m) x = _
  rw [sub_apply, sum_apply, sum_apply]
  have hβ1p : (⟨1, cexComposedIdx 1⟩ : PisierIndex ℂ) = cexBeta0 := by
    change (⟨1, cexComposedIdx 1⟩ : PisierIndex ℂ) = ⟨1, remark38CounterexampleAlpha 0⟩
    rw [cexComposedIdx_one_eq_alpha_zero]
  have hs1 : ∑ β ∈ ((Finset.range (1 + 1)).image
        (fun m ↦ (⟨1, cexComposedIdx m⟩ : PisierIndex ℂ))).filter
        (· ∉ (Finset.range (1 + 1)).image
          (fun m ↦ (⟨1, remark38CounterexampleAlpha m⟩ : PisierIndex ℂ))),
      cexBranch1Op β x = cexBranch1Op cexBeta0p x := by
    refine Finset.sum_eq_single cexBeta0p ?_ ?_
    · intro β hβ hne
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hβ
      rcases hβ.1 with ⟨m, hm, rfl⟩
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact absurd rfl hne
      · exact absurd ⟨0, by omega, hβ1p.symm⟩ hβ.2
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩,
        ?_⟩
      rw [Finset.mem_image]
      rintro ⟨m, hm, hm_eq⟩
      rw [Finset.mem_range] at hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact cexBeta0_ne_cexBeta0p hm_eq
      · exact cexBeta1_ne_cexBeta0p hm_eq
  have hs2 : ∑ m ∈ Finset.range (1 + 1), cexBranch2Op m x =
      cexBranch2Op 0 x + cexBranch2Op 1 x := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  rw [hs1, hs2, cexBranch1Op_apply, cexBranch2Op_zero_apply, cexBranch2Op_one_apply]

/-- Under either branch-priority convention for overlapping indices (`α_1 ∘ p = α_0`), the literal
piecewise formula of Remark 3.8 fails `ContinuousLinearMap.IsIncreasingProjSeq`. -/
theorem not_isIncreasingProjSeq_remark38Counterexample_piecewise (branchTwoPriority : Bool) :
    ¬ ContinuousLinearMap.IsIncreasingProjSeq (remark38PiecewiseProj branchTwoPriority) := by
  intro hinc
  let Q := remark38PiecewiseProj branchTwoPriority
  cases branchTwoPriority
  · have hQ0_x0 :
        Q 0 cexX0 = lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 -
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 cexB1 := by
      change remark38PiecewiseProj false 0 cexX0 = _
      rw [remark38PiecewiseProj_zero_false_apply, cexX0_beta0p, cexP_cexB0,
        show (remark38CounterexampleAlpha 0).1 = remark38CounterexampleOp 0 from rfl,
        norm_remark38CounterexampleOp_zero, Complex.ofReal_one, one_smul]
    have hQ0_x0_beta0 : Q 0 cexX0 cexBeta0 = -cexB1 := by
      rw [hQ0_x0]; exact cex_eval_diff_beta0
    have hQ0_x0_beta1 : Q 0 cexX0 cexBeta1 = 0 := by
      rw [hQ0_x0]; exact cex_eval_diff_beta1
    have hQ1_x0_eq :
        Q 1 cexX0 = lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 := by
      change remark38PiecewiseProj false 1 cexX0 = _
      rw [remark38PiecewiseProj_one_false_apply]
      have hp1 :
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
            (remark38CounterexampleP (cexX0 cexBeta0) : pisierBlockB 1) = 0 := by
        rw [cexX0_beta0, map_zero, Submodule.coe_zero, map_zero]
      rw [hp1, cexX0_beta0p, cexX0_beta0, map_zero, add_zero, smul_zero, sub_zero]
    have hQ1_Q0_beta1 : Q 1 (Q 0 cexX0) cexBeta1 = cexB2 := by
      change remark38PiecewiseProj false 1 (Q 0 cexX0) cexBeta1 = cexB2
      rw [remark38PiecewiseProj_one_false_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add,
        Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, cex_single_beta0p_at_beta1,
        cex_single_beta0_at_beta1, cex_single_beta1_at_beta1, hQ0_x0_beta0, cexP_neg_cexB1,
        show (remark38CounterexampleAlpha 1).1 = remark38CounterexampleOp 1 from rfl,
        norm_remark38CounterexampleOp_one, Complex.ofReal_one, one_smul, add_zero, zero_sub,
        neg_neg]
    have hQ0_Q1_beta1 : Q 0 (Q 1 cexX0) cexBeta1 = 0 := by
      rw [hQ1_x0_eq]
      exact hQ0_x0_beta1
    have h10 : (Q 1).comp (Q 0) = Q 0 :=
      (hinc.comp_eq_min 1 0).trans (congrArg Q (min_eq_right (Nat.zero_le 1)))
    have h01 : (Q 0).comp (Q 1) = Q 0 :=
      (hinc.comp_eq_min 0 1).trans (congrArg Q (min_eq_left (Nat.zero_le 1)))
    have hcomm := DFunLike.congr_fun (h10.trans h01.symm) cexX0
    have h1 := congrArg (fun y : PisierBSpace ℂ ↦ y cexBeta1) hcomm
    change Q 1 (Q 0 cexX0) cexBeta1 = Q 0 (Q 1 cexX0) cexBeta1 at h1
    rw [hQ1_Q0_beta1, hQ0_Q1_beta1] at h1
    exact block1ModeB_ne_zero 2 h1
  · have hQ1_x0_eq :
        Q 1 cexX0 = lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0p cexB0 -
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta0 cexB1 := by
      change remark38PiecewiseProj true 1 cexX0 = _
      rw [remark38PiecewiseProj_one_true_apply]
      have hp1 :
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB ℂ) cexBeta1
            (remark38CounterexampleP (cexX0 cexBeta0) : pisierBlockB 1) = 0 := by
        rw [cexX0_beta0, map_zero, Submodule.coe_zero, map_zero]
      rw [hp1, cexX0_beta0p, cexP_cexB0, smul_zero, add_zero,
        show (remark38CounterexampleAlpha 0).1 = remark38CounterexampleOp 0 from rfl,
        norm_remark38CounterexampleOp_zero, Complex.ofReal_one, one_smul]
    have hQ1_x0_beta0 : Q 1 cexX0 cexBeta0 = -cexB1 := by
      rw [hQ1_x0_eq]; exact cex_eval_diff_beta0
    have hQ1_x0_beta1 : Q 1 cexX0 cexBeta1 = 0 := by
      rw [hQ1_x0_eq]; exact cex_eval_diff_beta1
    have hQ1_sq_beta1 : Q 1 (Q 1 cexX0) cexBeta1 = cexB2 := by
      change remark38PiecewiseProj true 1 (Q 1 cexX0) cexBeta1 = cexB2
      rw [remark38PiecewiseProj_one_true_apply]
      exact cex_eval_one_stage_beta1 (Q 1 cexX0) hQ1_x0_beta0
    have hidem := DFunLike.congr_fun (hinc.isIdempotentElem 1).eq cexX0
    have h1 := congrArg (fun y : PisierBSpace ℂ ↦ y cexBeta1) hidem
    change Q 1 (Q 1 cexX0) cexBeta1 = Q 1 cexX0 cexBeta1 at h1
    rw [hQ1_sq_beta1, hQ1_x0_beta1] at h1
    exact block1ModeB_ne_zero 2 h1

end Remark38Counterexample

end Papers.arxiv_2208_08633
