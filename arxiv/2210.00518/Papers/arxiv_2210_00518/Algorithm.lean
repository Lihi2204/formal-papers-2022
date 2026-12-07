module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v2. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.TaylorJet.Basic
public import PaperLib.Analysis.Calculus.TaylorJet.CauchyKovalevskaya

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear PDE Differentiation Algorithm, Time-Shift Reduction, and Low-Order Jets
Formalizes Sections 3.1–3.3 of Marat S. Mukhametzhanov, *High Precision Differentiation Techniques
for Data-Driven Solution of Nonlinear PDEs by Physics-Informed Neural Networks*
(`arXiv:2210.00518v2`, lines 101–181): PDE formulation and time-shift reduction (`t₀ ↦ 0`),
second-order system equivalence, low-order Taylor approximations (`u₁, u₂, u₃`) with stage-RHS
Lie-derivative identities, and printed vs. stateful repaired Algorithm 1.
## Main declarations (`Papers.arxiv_2210_00518.*`)
- **PDE & time-shift**: `IsFirstOrderPDESolutionOn`, `IsScalarFirstOrderPDESolutionOn`,
  `isScalarFirstOrderPDESolutionOn_iff`, `timeShiftSolution`, `timeShiftRHS`,
  `isFirstOrderPDESolutionOn_timeShift_iff`, `isFirstOrderPDESolutionOn_Icc_timeShift_iff`,
  `isFirstOrderPDESolutionOn_Ioo_timeShift_iff`, `isFirstOrderPDESolutionOn_timeShift_witness`,
  `IsSecondOrderPDESolutionOn`, `secondOrderPDESystemEquiv`,
  `secondOrderPDESystemEquiv_wave_witness`.
- **Jets & Lie derivatives**: `firstTimeDeriv`, `firstTimeDeriv_eq_partialFst`, `firstOrderJet`,
  `coeff_firstOrderJet`, `firstStageRHS`, `secondOrderJet`, `coeff_secondOrderJet`,
  `coeff_secondOrderJet_eq_firstOrderJet_of_le_one`, `secondStageRHS`, `repairedThirdOrderJet`,
  `printedThirdOrderJet`, `firstOrderJet_eq_ckJetIter`, `secondOrderJet_eq_ckJetIter`,
  `repairedThirdOrderJet_eq_ckJetIter`, `jetEvalRHS_eq_taylorJet`,
  `coeff_jetEvalRHS_ckJetIter_eq_of_le`, `secondStageRHS_coeff_zero_eq`,
  `secondStageRHS_coeff_one_eq`, `firstStageRHS_coeff_one_eq_secondTimeDeriv`,
  `two_mul_secondStageRHS_coeff_two_eq_thirdTimeDeriv`, `printedThirdOrderJet_counterexample`,
  `printedThirdOrderJet_eq_repairedThirdOrderJet_of_le_one`.
- **Algorithm 1**: `printedAlg1UpdateDeriv`, `printedAlg1Step`, `printedAlg1Iter`,
  `printedAlg1Deriv`, `repairedAlg1UpdateDeriv`, `repairedAlg1Step`, `repairedAlg1Iter`,
  `repairedAlg1Deriv`, `paperAlgJet`, `paperAlgDeriv`, `printedAlg1Deriv_eq_paperAlgDeriv_one`,
  `repairedAlg1Iter_succ_eq_ckJetIter`, `repairedAlg1Deriv_eq_paperAlgDeriv`.
## Source correspondence & formalization notes
`pde_diff.tex` (`arXiv:2210.00518v2`, lines 101–181): Eqs. (7)–(8)
(103–116), Eqs. (9)–(13) (120–155), Algorithm 1 (156–181).
- **Line 152 ($u_3$ missing $h^3$)**: `printedThirdOrderJet_counterexample` proves for `K ≥ 3` on
  $U_t = U, U(0, x) = 1$ that `coeff 0` becomes `7 / 6 ≠ 1` and `coeff 3` stays `0 ≠ 1 / 6`.
- **Lines 172–173 (Algorithm 1 shift degree $\varepsilon^i \mapsto \varepsilon^{i-1}$)**:
  `repairedAlg1Deriv_eq_paperAlgDeriv` proves replacing $\varepsilon^i$
  (`printedAlg1UpdateDeriv`) with $\varepsilon^{i-1}$ (`repairedAlg1UpdateDeriv`) restores exact
  agreement with `paperAlgDeriv`.
-/

public section

namespace Papers.arxiv_2210_00518

open Filter PaperLib Set TaylorJet
open scoped ContDiff Nat Topology
open TruncatedPolynomial (coeff eps truncMap coeff_add coeff_smul coeff_eps coeff_eps_pow
  coeff_algebraMap coeff_one coeff_eps_of_pos coeff_of_lt coeff_truncMap_of_le
  eps_pow_eq_zero_of_lt)

local notation:max "TP" K:max => TruncatedPolynomial ℝ K
local notation:max "PDERHS" M:max =>
  (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ
local notation:max "JetField" M:max K:max => ℝ → Fin M → TruncatedPolynomial ℝ K
local notation:max "AlgState" M:max K:max =>
  (ℝ → Fin M → TruncatedPolynomial ℝ K) × (ℝ → Fin M → TruncatedPolynomial ℝ K) ×
    (ℝ → Fin M → TruncatedPolynomial ℝ K)
local notation:max "JetTuple" M:max =>
  (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × ℝ × ℝ
local notation:max "constJet" K:max h:max =>
  fun x j ↦ algebraMap ℝ (TruncatedPolynomial ℝ K) (h x j)

/-! ### 1. PDE Problem, Time-Shift Reduction, and Second-Order Equivalence -/

section PDEProblem
section FirstOrderPDE

/-- A map `Y : ℝ × ℝ → Fin M → ℝ` solves `Y_t = F(Y, Y_x, Y_{xx}, t, x)` on `Ω` with initial
condition `Y(t₀, x) = g x` for `x ∈ D`. -/
def IsFirstOrderPDESolutionOn {M : ℕ} (F : PDERHS M) (g : ℝ → Fin M → ℝ) (t₀ : ℝ)
    (D : Set ℝ) (Ω : Set (ℝ × ℝ)) (Y : ℝ × ℝ → Fin M → ℝ) : Prop :=
  (∀ x ∈ D, Y (t₀, x) = g x) ∧
  (∀ p ∈ Ω, partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2)
/-- Definitional characterization of `Papers.arxiv_2210_00518.IsFirstOrderPDESolutionOn`. -/
theorem isFirstOrderPDESolutionOn_def {M : ℕ} (F : PDERHS M) (g : ℝ → Fin M → ℝ) (t₀ : ℝ)
    (D : Set ℝ) (Ω : Set (ℝ × ℝ)) (Y : ℝ × ℝ → Fin M → ℝ) :
    IsFirstOrderPDESolutionOn F g t₀ D Ω Y ↔ (∀ x ∈ D, Y (t₀, x) = g x) ∧ (∀ p ∈ Ω,
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2) := Iff.rfl
/-- Time-shifted space-time field `(s, x) ↦ Y (s + t₀, x)` reducing `t₀` to `0`. -/
@[expose] def timeShiftSolution {M : ℕ} (t₀ : ℝ) (Y : ℝ × ℝ → Fin M → ℝ) (p : ℝ × ℝ) : Fin M → ℝ :=
  Y (p.1 + t₀, p.2)
/-- Definitional characterization of `Papers.arxiv_2210_00518.timeShiftSolution`. -/
theorem timeShiftSolution_def {M : ℕ} (t₀ : ℝ) (Y : ℝ × ℝ → Fin M → ℝ) (p : ℝ × ℝ) :
    timeShiftSolution t₀ Y p = Y (p.1 + t₀, p.2) := rfl
/-- Time-shifted PDE right-hand side `(v, vx, vxx, s, x) ↦ F v vx vxx (s + t₀) x`. -/
@[expose] def timeShiftRHS {M : ℕ} (t₀ : ℝ) (F : PDERHS M) : PDERHS M :=
  fun v vx vxx s x ↦ F v vx vxx (s + t₀) x
/-- Definitional characterization of `Papers.arxiv_2210_00518.timeShiftRHS`. -/
theorem timeShiftRHS_def {M : ℕ} (t₀ : ℝ) (F : PDERHS M) (v vx vxx : Fin M → ℝ) (s x : ℝ) :
    timeShiftRHS t₀ F v vx vxx s x = F v vx vxx (s + t₀) x := rfl
@[simp, grind =] theorem partialFst_timeShiftSolution {M : ℕ} (t₀ : ℝ) (Y : ℝ × ℝ → Fin M → ℝ)
    (p : ℝ × ℝ) : partialFst (timeShiftSolution t₀ Y) p = partialFst Y (p.1 + t₀, p.2) := by
  rw [partialFst_def, partialFst_def]; exact deriv_comp_add_const (fun s ↦ Y (s, p.2)) t₀ p.1
@[simp, grind =] theorem partialSnd_timeShiftSolution {M : ℕ} (t₀ : ℝ) (Y : ℝ × ℝ → Fin M → ℝ)
    (p : ℝ × ℝ) : partialSnd (timeShiftSolution t₀ Y) p = partialSnd Y (p.1 + t₀, p.2) := rfl
variable {M : ℕ} (F : PDERHS M) (g : ℝ → Fin M → ℝ)
/-- General time-shift reduction: `Y` solves the PDE with initial time `t₀` on `Ω` iff
`timeShiftSolution t₀ Y` solves the shifted PDE with initial time `0` on the shifted domain. -/
theorem isFirstOrderPDESolutionOn_timeShift_iff (t₀ : ℝ) (D : Set ℝ) (Ω : Set (ℝ × ℝ))
    (Y : ℝ × ℝ → Fin M → ℝ) :
    IsFirstOrderPDESolutionOn F g t₀ D Ω Y ↔ IsFirstOrderPDESolutionOn (timeShiftRHS t₀ F) g 0 D
      ((fun p : ℝ × ℝ ↦ (p.1 + t₀, p.2)) ⁻¹' Ω) (timeShiftSolution t₀ Y) := by
  have hSnd : partialSnd (timeShiftSolution t₀ Y) = timeShiftSolution t₀ (partialSnd Y) := rfl
  rw [isFirstOrderPDESolutionOn_def, isFirstOrderPDESolutionOn_def]; constructor
  · rintro ⟨hg, hpde⟩
    refine ⟨fun x hx ↦ by simpa only [timeShiftSolution_def, zero_add] using hg x hx,
      fun p hp ↦ ?_⟩
    rw [partialFst_timeShiftSolution, partialSnd_timeShiftSolution, hSnd,
      partialSnd_timeShiftSolution, timeShiftSolution_def, timeShiftRHS_def]
    exact hpde (p.1 + t₀, p.2) hp
  · rintro ⟨hg, hpde⟩
    refine ⟨fun x hx ↦ by simpa only [timeShiftSolution_def, zero_add] using hg x hx,
      fun q hq ↦ ?_⟩
    have hq' := hpde (q.1 - t₀, q.2) (by simpa only [mem_preimage, sub_add_cancel] using hq)
    rwa [partialFst_timeShiftSolution, partialSnd_timeShiftSolution, hSnd,
      partialSnd_timeShiftSolution, timeShiftSolution_def, timeShiftRHS_def, sub_add_cancel] at hq'
private lemma preimage_add_prod (t₀ : ℝ) (S D : Set ℝ) :
    (fun p : ℝ × ℝ ↦ (p.1 + t₀, p.2)) ⁻¹' (S ×ˢ D) = ((· + t₀) ⁻¹' S) ×ˢ D := rfl
private lemma preimage_interval_add_const (t₀ tEnd : ℝ) :
    Icc 0 (tEnd - t₀) = (· + t₀) ⁻¹' Icc t₀ tEnd ∧
      Ioo 0 (tEnd - t₀) = (· + t₀) ⁻¹' Ioo t₀ tEnd := by
  constructor <;> ext s <;> simp only [mem_preimage, mem_Icc, mem_Ioo] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
/-- Time-shift reduction on `[t₀, tEnd] × D`, justifying WLOG `t₀ = 0` on `[0, tEnd - t₀] × D`. -/
theorem isFirstOrderPDESolutionOn_Icc_timeShift_iff (t₀ tEnd : ℝ) (D : Set ℝ)
    (Y : ℝ × ℝ → Fin M → ℝ) :
    IsFirstOrderPDESolutionOn F g t₀ D (Icc t₀ tEnd ×ˢ D) Y ↔ IsFirstOrderPDESolutionOn
      (timeShiftRHS t₀ F) g 0 D (Icc 0 (tEnd - t₀) ×ˢ D) (timeShiftSolution t₀ Y) := by
  rw [(preimage_interval_add_const t₀ tEnd).1, ← preimage_add_prod]
  exact isFirstOrderPDESolutionOn_timeShift_iff F g t₀ D (Icc t₀ tEnd ×ˢ D) Y
/-- Time-shift reduction on `(t₀, tEnd) × D`. -/
theorem isFirstOrderPDESolutionOn_Ioo_timeShift_iff (t₀ tEnd : ℝ) (D : Set ℝ)
    (Y : ℝ × ℝ → Fin M → ℝ) :
    IsFirstOrderPDESolutionOn F g t₀ D (Ioo t₀ tEnd ×ˢ D) Y ↔ IsFirstOrderPDESolutionOn
      (timeShiftRHS t₀ F) g 0 D (Ioo 0 (tEnd - t₀) ×ˢ D) (timeShiftSolution t₀ Y) := by
  rw [(preimage_interval_add_const t₀ tEnd).2, ← preimage_add_prod]
  exact isFirstOrderPDESolutionOn_timeShift_iff F g t₀ D (Ioo t₀ tEnd ×ˢ D) Y

end FirstOrderPDE
private lemma deriv_const_fin1 (f : ℝ → ℝ) (t : ℝ) (_ : Fin 1) :
    deriv (fun s (_ : Fin 1) ↦ f s) t 0 = deriv f t := by
  classical
  by_cases hf : DifferentiableAt ℝ f t
  · rw [deriv_pi (fun _ ↦ hf)]
  · have hpi : ¬ DifferentiableAt ℝ (fun s (_ : Fin 1) ↦ f s) t := fun hd ↦ hf
      (((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).differentiableAt).comp t hd)
    rw [deriv_zero_of_not_differentiableAt hpi, deriv_zero_of_not_differentiableAt hf]; rfl
private lemma partialFst_const_fin1 (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j : Fin 1) :
    partialFst (fun q (_ : Fin 1) ↦ U q) p j = partialFst U p := by
  fin_cases j; exact deriv_const_fin1 (fun s ↦ U (s, p.2)) p.1 0
private lemma partialSnd_const_fin1 (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j : Fin 1) :
    partialSnd (fun q (_ : Fin 1) ↦ U q) p j = partialSnd U p := by
  fin_cases j; exact deriv_const_fin1 (fun ξ ↦ U (p.1, ξ)) p.2 0
private lemma partialSnd_partialSnd_const_fin1 (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j : Fin 1) :
    partialSnd (partialSnd (fun q (_ : Fin 1) ↦ U q)) p j = partialSnd (partialSnd U) p := by
  rw [show partialSnd (fun q (_ : Fin 1) ↦ U q) = fun q (_ : Fin 1) ↦ partialSnd U q from
    funext fun q ↦ funext fun i ↦ partialSnd_const_fin1 U q i]
  exact partialSnd_const_fin1 (partialSnd U) p j
/-- Non-vacuity witness for nonzero initial time `t₀ = 1` on `[1, 2] × ℝ` and its time-shift
reduction to `t₀ = 0` on `[0, 1] × ℝ` via `isFirstOrderPDESolutionOn_Icc_timeShift_iff`
(Section 3.1, Eqs. (7)–(8)). -/
theorem isFirstOrderPDESolutionOn_timeShift_witness :
    let F : PDERHS 1 := fun u _ uxx t _ j ↦ uxx j + (2 * t - 1) * u j
    let g : ℝ → Fin 1 → ℝ := fun x _ ↦ Real.sin x
    let Y : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ Real.exp ((p.1 - 1) ^ 2) * Real.sin p.2
    IsFirstOrderPDESolutionOn F g 1 univ (Icc 1 2 ×ˢ univ) Y ∧
      IsFirstOrderPDESolutionOn (timeShiftRHS 1 F) g 0 univ (Icc 0 (2 - 1) ×ˢ univ)
        (timeShiftSolution 1 Y) := by
  intro F g Y
  have hsol : IsFirstOrderPDESolutionOn F g 1 univ (Icc 1 2 ×ˢ univ) Y :=
    ⟨fun x _ ↦ by simp [Y, g], fun p _ ↦ funext fun j ↦ by
      dsimp only [F]; rw [partialFst_const_fin1, partialFst_def]; dsimp only
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) * (s - 1))
          (1 * (p.1 - 1) + (p.1 - 1) * 1) p.1 :=
        ((hasDerivAt_id' p.1).sub_const 1).mul ((hasDerivAt_id' p.1).sub_const 1)
      have hexp := (hsq.exp.mul_const (Real.sin p.2)).deriv; simp_rw [← sq] at hexp
      rw [hexp, show partialSnd Y = fun q (_ : Fin 1) ↦ Real.exp ((q.1 - 1) ^ 2) * Real.cos q.2
          from funext fun q ↦ funext fun _ ↦ by
            rw [partialSnd_const_fin1, partialSnd_def]
            dsimp only; rw [((hasDerivAt_id' q.2).sin.const_mul _).deriv]; simp only [mul_one],
        partialSnd_const_fin1, partialSnd_def]
      dsimp only; rw [((hasDerivAt_id' p.2).cos.const_mul _).deriv]
      dsimp only [Y]; simp only [mul_one]; ring⟩
  exact ⟨hsol, (isFirstOrderPDESolutionOn_Icc_timeShift_iff F g 1 2 univ Y).mp hsol⟩
/-- Scalar specialization (`M = 1`) of `IsFirstOrderPDESolutionOn` using `Fin 1 → ℝ`. -/
@[expose]
def IsScalarFirstOrderPDESolutionOn (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t₀ : ℝ)
    (D : Set ℝ) (Ω : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) : Prop :=
  IsFirstOrderPDESolutionOn (fun (v vx vxx : Fin 1 → ℝ) t x _ ↦ F (v 0) (vx 0) (vxx 0) t x)
    (fun x _ ↦ g x) t₀ D Ω (fun p _ ↦ U p)
@[simp, grind =]
theorem isScalarFirstOrderPDESolutionOn_iff (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t₀ : ℝ)
    (D : Set ℝ) (Ω : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) :
    IsScalarFirstOrderPDESolutionOn F g t₀ D Ω U ↔ (∀ x ∈ D, U (t₀, x) = g x) ∧ (∀ p ∈ Ω,
      partialFst U p = F (U p) (partialSnd U p) (partialSnd (partialSnd U) p) p.1 p.2) := by
  change IsFirstOrderPDESolutionOn _ _ _ _ _ _ ↔ _; rw [isFirstOrderPDESolutionOn_def]; constructor
  · rintro ⟨hg, hpde⟩; refine ⟨fun x hx ↦ congrFun (hg x hx) 0, fun p hp ↦ ?_⟩
    have h0 := congrFun (hpde p hp) 0
    rwa [partialFst_const_fin1, partialSnd_const_fin1, partialSnd_partialSnd_const_fin1] at h0
  · rintro ⟨hg, hpde⟩; refine ⟨fun x hx ↦ funext fun _ ↦ hg x hx, fun p hp ↦ funext fun j ↦ ?_⟩
    rw [partialFst_const_fin1, partialSnd_const_fin1, partialSnd_partialSnd_const_fin1]
    exact hpde p hp
/-- A map `U : ℝ × ℝ → Fin M → ℝ` solves `U_{tt} = G(U, U_t, U_x, U_{tx}, U_{xx}, t, x)` on `Ω`
with `U(t₀, x) = g₀ x` and `U_t(t₀, x) = g₁ x` for `x ∈ D`. -/
def IsSecondOrderPDESolutionOn {M : ℕ} (G : (Fin M → ℝ) → (Fin M → ℝ) → PDERHS M)
    (g₀ g₁ : ℝ → Fin M → ℝ) (t₀ : ℝ) (D : Set ℝ) (Ω : Set (ℝ × ℝ))
    (U : ℝ × ℝ → Fin M → ℝ) : Prop :=
  (∀ x ∈ D, U (t₀, x) = g₀ x) ∧ (∀ x ∈ D, partialFst U (t₀, x) = g₁ x) ∧ (∀ p ∈ Ω,
    partialFst (partialFst U) p = G (U p) (partialFst U p) (partialSnd U p)
      (partialFst (partialSnd U) p) (partialSnd (partialSnd U) p) p.1 p.2)
/-- Definitional characterization of `Papers.arxiv_2210_00518.IsSecondOrderPDESolutionOn`. -/
theorem isSecondOrderPDESolutionOn_def {M : ℕ} (G : (Fin M → ℝ) → (Fin M → ℝ) → PDERHS M)
    (g₀ g₁ : ℝ → Fin M → ℝ) (t₀ : ℝ) (D : Set ℝ) (Ω : Set (ℝ × ℝ)) (U : ℝ × ℝ → Fin M → ℝ) :
    IsSecondOrderPDESolutionOn G g₀ g₁ t₀ D Ω U ↔ (∀ x ∈ D, U (t₀, x) = g₀ x) ∧
      (∀ x ∈ D, partialFst U (t₀, x) = g₁ x) ∧ (∀ p ∈ Ω, partialFst (partialFst U) p = G (U p)
        (partialFst U p) (partialSnd U p) (partialFst (partialSnd U) p)
        (partialSnd (partialSnd U) p) p.1 p.2) := Iff.rfl
/-- Exact equivalence between a `C^3` second-order-in-time PDE solution `U` and the doubled
first-order PDE system `(U, U_t)` via `TaylorJet.secondOrder_solves_firstOrder_iff`. -/
theorem secondOrderPDESystemEquiv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {M : ℕ}
    (G : (Fin M → ℝ) → (Fin M → ℝ) → PDERHS M) (g₀ g₁ : ℝ → Fin M → ℝ) (t₀ : ℝ) (D : Set ℝ)
    {U : ℝ × ℝ → Fin M → ℝ} (hU : ContDiffOn ℝ 3 U Ω) :
    IsSecondOrderPDESolutionOn G g₀ g₁ t₀ D Ω U ↔
      IsFirstOrderPDESolutionOn (secondOrderToFirstOrderRHS G)
        (fun x ↦ joinPair (g₀ x) (g₁ x)) t₀ D Ω (fun q ↦ joinPair (U q) (partialFst U q)) := by
  rw [isSecondOrderPDESolutionOn_def, isFirstOrderPDESolutionOn_def,
    secondOrder_solves_firstOrder_iff hΩ G hU]
  exact ⟨fun ⟨h0, h1, hpde⟩ ↦ ⟨fun x hx ↦ by rw [h0 x hx, h1 x hx], hpde⟩, fun ⟨hic, hpde⟩ ↦
    ⟨fun x hx ↦ by simpa using congrArg splitPairFst (hic x hx),
     fun x hx ↦ by simpa using congrArg splitPairSnd (hic x hx), hpde⟩⟩
/-- Non-vacuity witness for `IsSecondOrderPDESolutionOn` and `secondOrderPDESystemEquiv` on the
wave equation $U_{tt} = C^2 U_{xx}$ with $U(t, x) = \sin(\pi x)\cos(C\pi t)$. -/
theorem secondOrderPDESystemEquiv_wave_witness (C : ℝ) :
    let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → PDERHS 1 := fun _ _ _ _ uxx _ _ j ↦ C ^ 2 * uxx j
    let g₀ : ℝ → Fin 1 → ℝ := fun x _ ↦ Real.sin (Real.pi * x)
    let g₁ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let U : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ Real.sin (Real.pi * p.2) * Real.cos (C * Real.pi * p.1)
    IsSecondOrderPDESolutionOn G g₀ g₁ 0 univ univ U ∧
      IsFirstOrderPDESolutionOn (secondOrderToFirstOrderRHS G)
        (fun x ↦ joinPair (g₀ x) (g₁ x)) 0 univ univ
        (fun q ↦ joinPair (U q) (partialFst U q)) := by
  intro G g₀ g₁ U
  have hU_cd : ContDiffOn ℝ 3 U univ := contDiffOn_pi.mpr fun _ ↦
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).contDiffOn
  have hUt : ∀ p : ℝ × ℝ, partialFst U p = fun _ ↦ -(C * Real.pi) * Real.sin (Real.pi * p.2) *
      Real.sin (C * Real.pi * p.1) := fun p ↦ funext fun _ ↦ by
    rw [partialFst_const_fin1, partialFst_def]; dsimp only
    rw [(((hasDerivAt_id' p.1).const_mul (C * Real.pi) |>.cos).const_mul _).deriv]
    simp only [mul_one]; ring
  have hUx : ∀ p : ℝ × ℝ, partialSnd U p = fun _ ↦ Real.pi * Real.cos (Real.pi * p.2) *
      Real.cos (C * Real.pi * p.1) := fun p ↦ funext fun _ ↦ by
    rw [partialSnd_const_fin1, partialSnd_def]; dsimp only
    rw [(((hasDerivAt_id' p.2).const_mul Real.pi |>.sin).mul_const _).deriv]
    simp only [mul_one]; ring
  have hsol : IsSecondOrderPDESolutionOn G g₀ g₁ 0 univ univ U :=
    ⟨fun x _ ↦ by simp [U, g₀], fun x _ ↦ by simp [hUt, g₁], fun p _ ↦ funext fun j ↦ by
      dsimp only [G]
      rw [partialFst_pi_apply isOpen_univ ((hU_cd.of_le (by norm_num)).partialFst isOpen_univ)
          (mem_univ p) j, partialFst_def, show (fun s ↦ partialFst U (s, p.2) j) = _
          from funext fun s ↦ congrFun (hUt (s, p.2)) j]
      dsimp only; rw [(((hasDerivAt_id' p.1).const_mul (C * Real.pi) |>.sin).const_mul _).deriv,
        partialSnd_pi_apply isOpen_univ ((hU_cd.of_le (by norm_num)).partialSnd isOpen_univ)
          (mem_univ p) j, partialSnd_def, show (fun ξ ↦ partialSnd U (p.1, ξ) j) = _
          from funext fun ξ ↦ congrFun (hUx (p.1, ξ)) j]
      dsimp only; rw [((((hasDerivAt_id' p.2).const_mul Real.pi |>.cos).const_mul Real.pi).mul_const
        _).deriv]; simp only [mul_one]; ring⟩
  exact ⟨hsol, (secondOrderPDESystemEquiv isOpen_univ G g₀ g₁ 0 univ hU_cd).mp hsol⟩

end PDEProblem

/-! ### 2. Low-Order Approximations, Lie Derivatives, and Third-Order Discrepancy -/

section LowOrderApproximations

variable {M : ℕ} (F : PDERHS M) (g : ℝ → Fin M → ℝ)
/-- First-order time derivative at `t = 0`: `F(g(x), g'(x), g''(x), 0, x)`. -/
@[expose]
noncomputable def firstTimeDeriv (x : ℝ) : Fin M → ℝ := F (g x) (deriv g x) (deriv (deriv g) x) 0 x
/-- Definitional characterization of `Papers.arxiv_2210_00518.firstTimeDeriv`. -/
theorem firstTimeDeriv_def (x : ℝ) :
    firstTimeDeriv F g x = F (g x) (deriv g x) (deriv (deriv g) x) 0 x := rfl
/-- On any PDE solution `Y` with `Y(0, ξ) = g ξ` near `x`, `firstTimeDeriv F g x = Y_t(0, x)`. -/
theorem firstTimeDeriv_eq_partialFst {F g} {D : Set ℝ} {Ω : Set (ℝ × ℝ)}
    {Y : ℝ × ℝ → Fin M → ℝ} {x : ℝ} (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y)
    (hxΩ : (0, x) ∈ Ω) (hxD : D ∈ 𝓝 x) : firstTimeDeriv F g x = partialFst Y (0, x) := by
  obtain ⟨u, huD, huo, hxu⟩ := mem_nhds_iff.mp hxD
  have hev0 : (fun ξ ↦ Y (0, ξ)) =ᶠ[𝓝 x] g :=
    eventually_nhds_iff.mpr ⟨u, fun ξ hξ ↦ hsol.1 ξ (huD hξ), huo, hxu⟩
  have hev1 : (fun ξ ↦ partialSnd Y (0, ξ)) =ᶠ[𝓝 x] deriv g := by
    filter_upwards [huo.mem_nhds hxu] with ξ hξ; rw [partialSnd_def]
    exact EventuallyEq.deriv_eq
      (eventually_nhds_iff.mpr ⟨u, fun η hη ↦ hsol.1 η (huD hη), huo, hξ⟩)
  rw [firstTimeDeriv_def, hsol.2 (0, x) hxΩ, hsol.1 x (huD hxu), show partialSnd (partialSnd Y)
    (0, x) = deriv (deriv g) x by rw [partialSnd_def]; exact hev1.deriv_eq, partialSnd_def,
    hev0.deriv_eq]
/-- First-order Taylor jet `u₁ = g(x) + F(g(x), g'(x), g''(x), 0, x) · ε`. -/
@[expose] noncomputable def firstOrderJet (K : ℕ) (x : ℝ) (j : Fin M) : TP K :=
  algebraMap ℝ (TP K) (g x j) + firstTimeDeriv F g x j • eps ℝ K
/-- Definitional characterization of `Papers.arxiv_2210_00518.firstOrderJet`. -/
theorem firstOrderJet_def (K : ℕ) (x : ℝ) (j : Fin M) :
    firstOrderJet F g K x j = algebraMap ℝ (TP K) (g x j) + firstTimeDeriv F g x j • eps ℝ K := rfl
/-- Coordinate-vector coefficients `[g(x), F(g(x), g'(x), g''(x), 0, x), 0, ...]` (line 135). -/
@[simp, grind =]
theorem coeff_firstOrderJet (k K : ℕ) (x : ℝ) (j : Fin M) : coeff k (firstOrderJet F g K x j) =
      if k = 0 then g x j else if k = 1 ∧ 1 ≤ K then firstTimeDeriv F g x j else 0 := by
  rw [firstOrderJet_def, coeff_add, coeff_algebraMap, coeff_smul, coeff_eps]
  rcases eq_or_ne k 0 with rfl | hk0 <;> [simp; rcases eq_or_ne k 1 with rfl | hk1 <;> simp [*]]
/-- Stage-1 PDE evaluation `F(u₁, u₁', u₁'', h, x)`. -/
@[expose] noncomputable def firstStageRHS (K : ℕ) (x : ℝ) : Fin M → TP K :=
  jetEvalRHS K F (firstOrderJet F g K x) (ckSpatialDeriv K (firstOrderJet F g K) x)
    (ckSpatialDeriv K (ckSpatialDeriv K (firstOrderJet F g K)) x) x
/-- Definitional characterization of `Papers.arxiv_2210_00518.firstStageRHS`. -/
theorem firstStageRHS_def (K : ℕ) (x : ℝ) : firstStageRHS F g K x =
    jetEvalRHS K F (firstOrderJet F g K x) (ckSpatialDeriv K (firstOrderJet F g K) x)
      (ckSpatialDeriv K (ckSpatialDeriv K (firstOrderJet F g K)) x) x := rfl
/-- Second-order Taylor jet `u₂ = u₁ + (1/2) · F_{1,1} · ε²`. -/
@[expose] noncomputable def secondOrderJet (K : ℕ) (x : ℝ) (j : Fin M) : TP K :=
  firstOrderJet F g K x j + ((1 / 2 : ℝ) • coeff 1 (firstStageRHS F g K x j)) • (eps ℝ K ^ 2)
/-- Definitional characterization of `Papers.arxiv_2210_00518.secondOrderJet`. -/
theorem secondOrderJet_def (K : ℕ) (x : ℝ) (j : Fin M) : secondOrderJet F g K x j =
    firstOrderJet F g K x j + ((1 / 2 : ℝ) • coeff 1 (firstStageRHS F g K x j)) • (eps ℝ K ^ 2) :=
  rfl
/-- Explicit coordinate-vector coefficients
`[g(x), F(g(x), g'(x), g''(x), 0, x), F_{1,1} / 2, 0, ..., 0]` of `secondOrderJet` (line 145). -/
@[simp, grind =]
theorem coeff_secondOrderJet (k K : ℕ) (x : ℝ) (j : Fin M) : coeff k (secondOrderJet F g K x j) =
      if k = 0 then g x j else if k = 1 ∧ 1 ≤ K then firstTimeDeriv F g x j
      else if k = 2 ∧ 2 ≤ K then coeff 1 (firstStageRHS F g K x j) / 2 else 0 := by
  rw [secondOrderJet_def, coeff_add, coeff_firstOrderJet, coeff_smul, coeff_eps_pow, smul_eq_mul]
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  rcases eq_or_ne k 1 with rfl | hk1; · simp
  rcases eq_or_ne k 2 with rfl | hk2
  · simp only [hk0, hk1, ↓reduceIte, false_and, true_and, zero_add]; split_ifs <;> ring
  · simp [hk0, hk1, hk2]
/-- Agreement of the first two coefficients (`k ≤ 1`) between `secondOrderJet` and
`firstOrderJet` (line 145). -/
theorem coeff_secondOrderJet_eq_firstOrderJet_of_le_one (K : ℕ) {k : ℕ} (hk : k ≤ 1) (x : ℝ)
    (j : Fin M) : coeff k (secondOrderJet F g K x j) = coeff k (firstOrderJet F g K x j) := by
  rw [coeff_secondOrderJet, coeff_firstOrderJet]; split_ifs <;> first | rfl | omega
/-- Stage-2 PDE evaluation `F(u₂, u₂', u₂'', h, x)`. -/
@[expose] noncomputable def secondStageRHS (K : ℕ) (x : ℝ) : Fin M → TP K :=
  jetEvalRHS K F (secondOrderJet F g K x) (ckSpatialDeriv K (secondOrderJet F g K) x)
    (ckSpatialDeriv K (ckSpatialDeriv K (secondOrderJet F g K)) x) x
/-- Definitional characterization of `Papers.arxiv_2210_00518.secondStageRHS`. -/
theorem secondStageRHS_def (K : ℕ) (x : ℝ) : secondStageRHS F g K x =
    jetEvalRHS K F (secondOrderJet F g K x) (ckSpatialDeriv K (secondOrderJet F g K) x)
      (ckSpatialDeriv K (ckSpatialDeriv K (secondOrderJet F g K)) x) x := rfl
/-- Repaired third-order Taylor jet `u₃ = u₂ + (1/3) · F_{2,2} · ε³`. -/
@[expose] noncomputable def repairedThirdOrderJet (K : ℕ) (x : ℝ) (j : Fin M) : TP K :=
  secondOrderJet F g K x j + ((1 / 3 : ℝ) • coeff 2 (secondStageRHS F g K x j)) • (eps ℝ K ^ 3)
/-- Definitional characterization of `Papers.arxiv_2210_00518.repairedThirdOrderJet`. -/
theorem repairedThirdOrderJet_def (K : ℕ) (x : ℝ) (j : Fin M) : repairedThirdOrderJet F g K x j =
    secondOrderJet F g K x j + ((1 / 3 : ℝ) • coeff 2 (secondStageRHS F g K x j)) • (eps ℝ K ^ 3) :=
  rfl
/-- Literal printed third-order expression from line 152 of `pde_diff.tex` without `h³` (`ε³`). -/
@[expose] noncomputable def printedThirdOrderJet (K : ℕ) (x : ℝ) (j : Fin M) : TP K :=
  secondOrderJet F g K x j + algebraMap ℝ (TP K) ((1 / 3 : ℝ) * coeff 2 (secondStageRHS F g K x j))
/-- Definitional characterization of `Papers.arxiv_2210_00518.printedThirdOrderJet`. -/
theorem printedThirdOrderJet_def (K : ℕ) (x : ℝ) (j : Fin M) : printedThirdOrderJet F g K x j =
    secondOrderJet F g K x j +
      algebraMap ℝ (TP K) ((1 / 3 : ℝ) * coeff 2 (secondStageRHS F g K x j)) := rfl
omit F g in
private lemma coeff_ckSpatialDeriv_congrOn {K₁ K₂ r : ℕ} (hrK₁ : r ≤ K₁) (hrK₂ : r ≤ K₂)
    {V : Set ℝ} (hVo : IsOpen V) {u₁ : JetField M K₁} {u₂ : JetField M K₂}
    (hu : ∀ ξ ∈ V, ∀ m ≤ r, ∀ i, coeff m (u₁ ξ i) = coeff m (u₂ ξ i)) : ∀ ξ ∈ V, ∀ m ≤ r, ∀ i,
    coeff m (ckSpatialDeriv K₁ u₁ ξ i) = coeff m (ckSpatialDeriv K₂ u₂ ξ i) := fun ξ hξ m hm i ↦ by
  rw [coeff_ckSpatialDeriv, coeff_ckSpatialDeriv, ite_eq_left (hm.trans hrK₁),
    ite_eq_left (hm.trans hrK₂)]
  exact EventuallyEq.deriv_eq (eventually_nhds_iff.mpr ⟨V, fun η hη ↦ hu η hη m hm i, hVo, hξ⟩)
private lemma ckSpatialDeriv_congr_eventuallyEq {K : ℕ} {u v : JetField M K} {x : ℝ}
    (huv : u =ᶠ[𝓝 x] v) : ckSpatialDeriv K u =ᶠ[𝓝 x] ckSpatialDeriv K v := by
  obtain ⟨U, hUeq, hUopen, hxU⟩ := eventually_nhds_iff.mp huv
  exact eventually_nhds_iff.mpr ⟨U, fun ξ hξ ↦ funext fun j ↦ TruncatedPolynomial.ext
    fun k hk ↦ coeff_ckSpatialDeriv_congrOn (le_refl K) (le_refl K) hUopen
      (fun η hη m _ i ↦ congrArg (fun w ↦ coeff m (w i)) (hUeq η hη)) ξ hξ k hk j, hUopen, hxU⟩
private lemma deriv_component_eventuallyEq_of_contDiffAt {g : ℝ → Fin M → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) : (fun ξ (j : Fin M) ↦ deriv (fun η ↦ g η j) ξ) =ᶠ[𝓝 x] deriv g ∧
      (fun ξ (j : Fin M) ↦ deriv (fun η ↦ deriv (fun ζ ↦ g ζ j) η) ξ) =ᶠ[𝓝 x]
        deriv (deriv g) := by
  obtain ⟨U, hUo, hxU, hgu⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [mem_univ, insert_eq_of_mem, univ_inter] at hgu
  have h1 : ∀ ξ ∈ U, (fun j : Fin M ↦ deriv (fun η ↦ g η j) ξ) = deriv g ξ := fun ξ hξ ↦ by
    ext j; exact (hasDerivAt_pi.mp ((hgu.contDiffAt (hUo.mem_nhds hξ)).differentiableAt
      (by norm_num)).hasDerivAt j).deriv
  refine ⟨eventually_nhds_iff.mpr ⟨U, h1, hUo, hxU⟩, eventually_nhds_iff.mpr ⟨U, fun ξ hξ ↦ ?_,
    hUo, hxU⟩⟩
  have hd2 : DifferentiableAt ℝ (deriv g) ξ :=
    ((((hgu.fderiv_of_isOpen hUo le_rfl).clm_apply (contDiffOn_const (c := (1 : ℝ)))).congr
      fun _ _ ↦ rfl).contDiffAt (hUo.mem_nhds hξ)).differentiableAt one_ne_zero
  ext j; exact (EventuallyEq.deriv_eq (eventually_nhds_iff.mpr
    ⟨U, fun η hη ↦ congrFun (h1 η hη) j, hUo, hξ⟩)).trans (hasDerivAt_pi.mp hd2.hasDerivAt j).deriv
omit F g in
private lemma basePt_coeff_zero_eq (K : ℕ) {g : ℝ → Fin M → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (u : JetField M K) (hu0 : ∀ ξ i, coeff 0 (u ξ i) = g ξ i) :
    ((fun i ↦ coeff 0 (u x i)), (fun i ↦ coeff 0 (ckSpatialDeriv K u x i)),
      (fun i ↦ coeff 0 (ckSpatialDeriv K (ckSpatialDeriv K u) x i)), (0 : ℝ), x) =
    (g x, deriv g x, deriv (deriv g) x, (0 : ℝ), x) := by
  obtain ⟨h1, h2⟩ := deriv_component_eventuallyEq_of_contDiffAt hg
  have h1' : (fun i ↦ coeff 0 (ckSpatialDeriv K u x i)) = deriv g x := funext fun i ↦ by
    rw [coeff_ckSpatialDeriv, ite_eq_left (Nat.zero_le K)]
    simpa [hu0] using congrFun h1.eq_of_nhds i
  have h2' : (fun i ↦ coeff 0 (ckSpatialDeriv K (ckSpatialDeriv K u) x i)) = deriv (deriv g) x := by
    ext i; rw [coeff_ckSpatialDeriv, ite_eq_left (Nat.zero_le K), show (fun ξ ↦ coeff 0
        (ckSpatialDeriv K u ξ i)) = fun ξ ↦ deriv (fun η ↦ g η i) ξ from funext fun ξ ↦ by
      rw [coeff_ckSpatialDeriv, ite_eq_left (Nat.zero_le K)]; simp [hu0]]
    exact congrFun h2.eq_of_nhds i
  rw [funext (hu0 x), h1', h2']
omit g in
private lemma contDiffAt_basePt {K r : ℕ} {g : ℝ → Fin M → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (u : JetField M K) (hu0 : ∀ ξ i, coeff 0 (u ξ i) = g ξ i)
    (hF : ContDiffAt ℝ r (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (g x, deriv g x, deriv (deriv g) x, 0, x)) :
    ContDiffAt ℝ r (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((fun i ↦ coeff 0 (u x i)), (fun i ↦ coeff 0 (ckSpatialDeriv K u x i)),
        (fun i ↦ coeff 0 (ckSpatialDeriv K (ckSpatialDeriv K u) x i)), 0, x) := by
  rw [basePt_coeff_zero_eq K hg u hu0]; exact hF
private lemma coeff_zero_jetEvalRHS_init (K : ℕ) {ξ : ℝ}
    (h1 : (fun j : Fin M ↦ deriv (fun η ↦ g η j) ξ) = deriv g ξ)
    (h2 : (fun j : Fin M ↦ deriv (fun η ↦ deriv (fun ζ ↦ g ζ j) η) ξ) = deriv (deriv g) ξ)
    (j : Fin M) :
    coeff 0 (jetEvalRHS K F (ckJetIter F g K 0 ξ) (ckSpatialDeriv K (ckJetIter F g K 0) ξ)
      (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K 0)) ξ) ξ j) =
      firstTimeDeriv F g ξ j := by
  rw [jetEvalRHS_def, coeff_zero_vecSmoothJetLift,
    show (fun idx ↦ coeff 0 (packJet (ckJetIter F g K 0 ξ) (ckSpatialDeriv K (ckJetIter F g K 0) ξ)
        (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K 0)) ξ) (eps ℝ K) idx)) =
      packJet (g ξ) (deriv g ξ) (deriv (deriv g) ξ) 0 from funext fun idx ↦ by
    rw [packJet_def, packJet_def]; dsimp only; split_ifs
    · simp
    · simpa [coeff_ckSpatialDeriv, ckJetIter_zero, coeff_algebraMap] using
        congrFun h1 ⟨(idx : ℕ) - M, by omega⟩
    · simpa [coeff_ckSpatialDeriv, ckJetIter_zero, coeff_algebraMap] using
        congrFun h2 ⟨(idx : ℕ) - 2 * M, by omega⟩
    · simp, packedRHS_packJet, firstTimeDeriv_def]
private lemma firstOrderJet_eventuallyEq_ckJetIter (K : ℕ) {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    firstOrderJet F g K =ᶠ[𝓝 x] ckJetIter F g K 1 := by
  obtain ⟨h1, h2⟩ := deriv_component_eventuallyEq_of_contDiffAt hg
  filter_upwards [h1, h2] with ξ hξ1 hξ2; ext j
  rw [firstOrderJet_def, ckJetIter_succ, ckJetIter_zero,
    coeff_zero_jetEvalRHS_init F g K hξ1 hξ2 j]; norm_num [pow_one]
/-- When `g` is `C²` at `x`, `firstOrderJet F g K x` matches `TaylorJet.ckJetIter F g K 1 x`. -/
theorem firstOrderJet_eq_ckJetIter (K : ℕ) {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    firstOrderJet F g K x = ckJetIter F g K 1 x :=
  (firstOrderJet_eventuallyEq_ckJetIter F g K hg).eq_of_nhds
private lemma secondOrderJet_eventuallyEq_ckJetIter (K : ℕ) {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    secondOrderJet F g K =ᶠ[𝓝 x] ckJetIter F g K 2 := by
  have hev0 := firstOrderJet_eventuallyEq_ckJetIter F g K hg
  have hev1 := ckSpatialDeriv_congr_eventuallyEq hev0
  filter_upwards [hev0, hev1, ckSpatialDeriv_congr_eventuallyEq hev1] with ξ hξ0 hξ1 hξ2; ext j
  rw [secondOrderJet_def, firstStageRHS_def, ckJetIter_succ, hξ0, hξ1, hξ2]; norm_num
/-- When `g` is `C²` at `x`, `secondOrderJet F g K x` matches `TaylorJet.ckJetIter F g K 2 x`. -/
theorem secondOrderJet_eq_ckJetIter (K : ℕ) {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    secondOrderJet F g K x = ckJetIter F g K 2 x :=
  (secondOrderJet_eventuallyEq_ckJetIter F g K hg).eq_of_nhds
/-- When `g` is `C²` at `x`, `repairedThirdOrderJet F g K x` matches
`TaylorJet.ckJetIter F g K 3 x`. -/
theorem repairedThirdOrderJet_eq_ckJetIter (K : ℕ) {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    repairedThirdOrderJet F g K x = ckJetIter F g K 3 x := by
  have hev0 := secondOrderJet_eventuallyEq_ckJetIter F g K hg
  have hev1 := ckSpatialDeriv_congr_eventuallyEq hev0
  ext j; rw [repairedThirdOrderJet_def, secondStageRHS_def, ckJetIter_succ, hev0.eq_of_nhds,
    hev1.eq_of_nhds, (ckSpatialDeriv_congr_eventuallyEq hev1).eq_of_nhds]; norm_num
omit F g in
private lemma eval_packJet {K : ℕ} (u ux uxx : Fin M → TP K) (e : TP K) (t : ℝ) :
    (fun idx ↦ (packJet u ux uxx e idx).eval t) =
      packJet (fun j ↦ (u j).eval t) (fun j ↦ (ux j).eval t)
        (fun j ↦ (uxx j).eval t) (e.eval t) := by
  ext idx; rw [packJet_def, packJet_def]; dsimp only; split_ifs <;> rfl
omit g in
/-- Expresses `TaylorJet.jetEvalRHS K F u ux uxx x j` as the univariate Taylor jet at `t = 0`
of `t ↦ F (eval u t) (eval ux t) (eval uxx t) (eval eps t) x j`. -/
theorem jetEvalRHS_eq_taylorJet (K : ℕ) (u ux uxx : Fin M → TP K) (x : ℝ) (j : Fin M) :
    jetEvalRHS K F u ux uxx x j = taylorJet K (fun t ↦ F (fun i ↦ (u i).eval t)
      (fun i ↦ (ux i).eval t) (fun i ↦ (uxx i).eval t) ((eps ℝ K).eval t) x j) 0 := by
  rw [jetEvalRHS_def, vecSmoothJetLift_def, smoothJetLift_def]
  congr 1; ext t; rw [eval_packJet, packedRHS_packJet]
omit F g in
private lemma iteratedDeriv_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {k : ℕ} {f : ℝ → E₁} {g' : ℝ → E₂} {t₀ : ℝ}
    (hf : ContDiffAt ℝ k f t₀) (hg : ContDiffAt ℝ k g' t₀) :
    iteratedDeriv k (fun t ↦ (f t, g' t)) t₀ = (iteratedDeriv k f t₀, iteratedDeriv k g' t₀) := by
  have hfst := congrArg (fun T : ℝ [×k]→L[ℝ] E₁ ↦ T fun _ : Fin k ↦ (1 : ℝ))
    ((ContinuousLinearMap.fst ℝ E₁ E₂).iteratedFDeriv_comp_left (hf.prodMk hg) le_rfl)
  have hsnd := congrArg (fun T : ℝ [×k]→L[ℝ] E₂ ↦ T fun _ : Fin k ↦ (1 : ℝ))
    ((ContinuousLinearMap.snd ℝ E₁ E₂).iteratedFDeriv_comp_left (hf.prodMk hg) le_rfl)
  simp only [← iteratedDeriv_eq_iteratedFDeriv] at hfst hsnd
  ext1; · exact hfst.symm
  · exact hsnd.symm
omit F g in
private lemma iteratedDeriv_jetTuple {k r : ℕ} (hk : k ≤ r) {u ux uxx : ℝ → Fin M → ℝ}
    {e : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ r u 0) (hux : ContDiffAt ℝ r ux 0)
    (huxx : ContDiffAt ℝ r uxx 0) (he : ContDiffAt ℝ r e 0) :
    iteratedDeriv k (fun t ↦ (u t, ux t, uxx t, e t, x)) 0 =
      (iteratedDeriv k u 0, iteratedDeriv k ux 0, iteratedDeriv k uxx 0, iteratedDeriv k e 0,
        iteratedDeriv k (fun _ : ℝ ↦ x) 0) := by
  have hk' : (k : WithTop ℕ∞) ≤ r := mod_cast hk
  rw [iteratedDeriv_prodMk (hu.of_le hk') ((hux.of_le hk').prodMk ((huxx.of_le hk').prodMk
      ((he.of_le hk').prodMk contDiffAt_const))),
    iteratedDeriv_prodMk (hux.of_le hk') ((huxx.of_le hk').prodMk
      ((he.of_le hk').prodMk contDiffAt_const)),
    iteratedDeriv_prodMk (huxx.of_le hk') ((he.of_le hk').prodMk contDiffAt_const),
    iteratedDeriv_prodMk (he.of_le hk') contDiffAt_const]
omit F g in
private lemma contDiff_eval_tp {K : ℕ} (z : TP K) : ContDiff ℝ ⊤ (fun t ↦ z.eval t) := by
  rw [funext (TruncatedPolynomial.eval_def z)]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)
omit F g in
private lemma iteratedDeriv_eval_tp {K m : ℕ} (hm : m ≤ K) (z : TP K) :
    iteratedDeriv m (fun t ↦ z.eval t) 0 = (m ! : ℝ) * coeff m z := by
  have h := congrArg (coeff m) (taylorJet_eval K z)
  rw [coeff_taylorJet_of_le hm] at h
  exact ((div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mp h).trans (mul_comm _ _)
omit g in
private lemma coeff_jetEvalRHS_eq_of_coeff_eq {K₁ K₂ r : ℕ} (hrK₁ : r ≤ K₁) (hrK₂ : r ≤ K₂)
    {u₁ ux₁ uxx₁ : Fin M → TP K₁} {u₂ ux₂ uxx₂ : Fin M → TP K₂} {x : ℝ}
    (hu : ∀ m ≤ r, ∀ j, coeff m (u₁ j) = coeff m (u₂ j))
    (hux : ∀ m ≤ r, ∀ j, coeff m (ux₁ j) = coeff m (ux₂ j))
    (huxx : ∀ m ≤ r, ∀ j, coeff m (uxx₁ j) = coeff m (uxx₂ j))
    (hF : ContDiffAt ℝ r (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((fun j ↦ coeff 0 (u₁ j)), (fun j ↦ coeff 0 (ux₁ j)), (fun j ↦ coeff 0 (uxx₁ j)), 0, x))
    {m : ℕ} (hm : m ≤ r) (j : Fin M) :
    coeff m (jetEvalRHS K₁ F u₁ ux₁ uxx₁ x j) = coeff m (jetEvalRHS K₂ F u₂ ux₂ uxx₂ x j) := by
  let y₁ : ℝ → JetTuple M := fun t ↦ (fun i ↦ (u₁ i).eval t, fun i ↦ (ux₁ i).eval t,
    fun i ↦ (uxx₁ i).eval t, (eps ℝ K₁).eval t, x)
  let y₂ : ℝ → JetTuple M := fun t ↦ (fun i ↦ (u₂ i).eval t, fun i ↦ (ux₂ i).eval t,
    fun i ↦ (uxx₂ i).eval t, (eps ℝ K₂).eval t, x)
  have hcd : ∀ {K} (w : Fin M → TP K), ContDiffAt ℝ r (fun t i ↦ (w i).eval t) 0 := fun w ↦
    contDiffAt_pi.mpr fun i ↦ ((contDiff_eval_tp (w i)).of_le le_top).contDiffAt
  have hecd : ∀ K, ContDiffAt ℝ r (fun t ↦ (eps ℝ K).eval t) 0 := fun K ↦
    ((contDiff_eval_tp _).of_le le_top).contDiffAt
  have hy₁ : ContDiffAt ℝ r y₁ 0 :=
    (hcd u₁).prodMk ((hcd ux₁).prodMk ((hcd uxx₁).prodMk ((hecd K₁).prodMk contDiffAt_const)))
  have hy₂ : ContDiffAt ℝ r y₂ 0 :=
    (hcd u₂).prodMk ((hcd ux₂).prodMk ((hcd uxx₂).prodMk ((hecd K₂).prodMk contDiffAt_const)))
  have hy0 : y₁ 0 = ((fun j ↦ coeff 0 (u₁ j)), (fun j ↦ coeff 0 (ux₁ j)),
      (fun j ↦ coeff 0 (uxx₁ j)), 0, x) := by simp [y₁]
  have hjet : ∀ k ≤ r, iteratedDeriv k y₁ 0 = iteratedDeriv k y₂ 0 := fun k hk ↦ by
    have hpi : ∀ {w₁ : Fin M → TP K₁} {w₂ : Fin M → TP K₂}, (∀ i, coeff k (w₁ i) = coeff k (w₂ i)) →
        iteratedDeriv k (fun t i ↦ (w₁ i).eval t) 0 = iteratedDeriv k (fun t i ↦ (w₂ i).eval t) 0 :=
      fun {w₁ w₂} hw ↦ funext fun i ↦ by
        rw [iteratedDeriv_pi_apply (hcd w₁) hk i, iteratedDeriv_pi_apply (hcd w₂) hk i,
          iteratedDeriv_eval_tp (hk.trans hrK₁), iteratedDeriv_eval_tp (hk.trans hrK₂), hw i]
    have heps : iteratedDeriv k (fun t ↦ (eps ℝ K₁).eval t) 0 =
        iteratedDeriv k (fun t ↦ (eps ℝ K₂).eval t) 0 := by
      rw [iteratedDeriv_eval_tp (hk.trans hrK₁), iteratedDeriv_eval_tp (hk.trans hrK₂),
        coeff_eps, coeff_eps]; simp only [hk.trans hrK₁, hk.trans hrK₂, and_true]
    simp only [y₁, y₂]
    rw [iteratedDeriv_jetTuple hk (hcd u₁) (hcd ux₁) (hcd uxx₁) (hecd K₁),
      iteratedDeriv_jetTuple hk (hcd u₂) (hcd ux₂) (hcd uxx₂) (hecd K₂),
      hpi (hu k hk), hpi (hux k hk), hpi (huxx k hk), heps]
  have hFj : ContDiffAt ℝ r (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 j)
      (y₁ 0) := by rw [hy0]; exact (contDiffAt_pi.mp hF) j
  rw [jetEvalRHS_eq_taylorJet, jetEvalRHS_eq_taylorJet, coeff_taylorJet_of_le (hm.trans hrK₁),
    coeff_taylorJet_of_le (hm.trans hrK₂)]
  exact congrArg (fun z ↦ z / (m ! : ℝ)) (iteratedDeriv_comp_eq_of_eq_jet hy₁ hy₂ hjet hFj m hm)
private lemma ckJetIter_coeff_eq_of_le (K : ℕ) {m i l : ℕ} (hmi : m ≤ i) (hil : i ≤ l)
    (x : ℝ) (j : Fin M) : coeff m (ckJetIter F g K l x j) = coeff m (ckJetIter F g K i x j) := by
  induction l with
  | zero => obtain rfl := Nat.le_zero.mp hil; rfl
  | succ l ih =>
    exact if h : i = l + 1 then (by subst h; rfl) else
      have hil' : i ≤ l := Nat.lt_succ_iff.mp (lt_of_le_of_ne hil h)
      (by rw [ckJetIter_succ, coeff_add, coeff_smul, coeff_eps_pow,
        ite_eq_right (fun hc ↦ by omega), mul_zero, add_zero] :
        coeff m (ckJetIter F g K (l + 1) x j) = coeff m (ckJetIter F g K l x j)).trans (ih hil')
private lemma ckJetIter_coeff_eq_zero_of_lt (K : ℕ) : ∀ {i m : ℕ}, i < m → ∀ (x : ℝ) (j : Fin M),
    coeff m (ckJetIter F g K i x j) = 0
  | 0, _, hm, _, _ => by rw [ckJetIter_zero, coeff_algebraMap, ite_eq_right (by omega)]
  | i + 1, _, hm, x, j => by
    rw [ckJetIter_succ, coeff_add, coeff_smul, coeff_eps_pow,
      ite_eq_right (fun h ↦ by omega), mul_zero, add_zero]
    exact ckJetIter_coeff_eq_zero_of_lt K (by omega) x j
/-- Stage stability of the RHS jet coefficients: for `r ≤ i` and `r ≤ K`, whenever `g` is `C²`
at `x` and `F` is `C^r` at `(g x, g'(x), g''(x), 0, x)`, the `r`-th coefficient of `jetEvalRHS`
at stage `i` coincides with its `r`-th coefficient at stage `r`. -/
theorem coeff_jetEvalRHS_ckJetIter_eq_of_le (K : ℕ) {r i : ℕ} (hri : r ≤ i) (hrK : r ≤ K) {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x)
    (hF : ContDiffAt ℝ r (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (g x, deriv g x, deriv (deriv g) x, 0, x)) (j : Fin M) :
    coeff r (jetEvalRHS K F (ckJetIter F g K i x) (ckSpatialDeriv K (ckJetIter F g K i) x)
      (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K i)) x) x j) =
    coeff r (jetEvalRHS K F (ckJetIter F g K r x) (ckSpatialDeriv K (ckJetIter F g K r) x)
      (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K r)) x) x j) := by
  let uᵢ := ckJetIter F g K i; let uᵣ := ckJetIter F g K r
  have hu : ∀ ξ ∈ univ, ∀ m ≤ r, ∀ j', coeff m (uᵢ ξ j') = coeff m (uᵣ ξ j') :=
    fun ξ _ m hm j' ↦ ckJetIter_coeff_eq_of_le F g K hm hri ξ j'
  have hux := coeff_ckSpatialDeriv_congrOn hrK hrK isOpen_univ hu
  have huxx := coeff_ckSpatialDeriv_congrOn hrK hrK isOpen_univ hux x (mem_univ x)
  have hF' := contDiffAt_basePt F hg uᵢ (fun ξ j' ↦ by
    rw [ckJetIter_coeff_eq_of_le F g K (le_refl 0) (Nat.zero_le i) ξ j',
      ckJetIter_zero, coeff_algebraMap, ite_eq_left rfl]) hF
  exact coeff_jetEvalRHS_eq_of_coeff_eq F hrK hrK (hu x (mem_univ x)) (hux x (mem_univ x))
    huxx hF' (le_refl r) j
/-- Stage-2 RHS constant coefficient coincides unconditionally with stage-1 (`F_{2,0} = F_{1,0}`,
line 154). -/
theorem secondStageRHS_coeff_zero_eq (K : ℕ) (x : ℝ) (j : Fin M) :
    coeff 0 (secondStageRHS F g K x j) = coeff 0 (firstStageRHS F g K x j) := by
  have h0 : ∀ ξ ∈ univ, ∀ m ≤ 0, ∀ i,
      coeff m (secondOrderJet F g K ξ i) = coeff m (firstOrderJet F g K ξ i) := fun ξ _ m hm i ↦ by
    obtain rfl := Nat.le_zero.mp hm; simp
  have hx0 := coeff_ckSpatialDeriv_congrOn (Nat.zero_le K) (Nat.zero_le K) isOpen_univ h0
  have hxx0 := coeff_ckSpatialDeriv_congrOn (Nat.zero_le K) (Nat.zero_le K) isOpen_univ hx0
  rw [secondStageRHS_def, firstStageRHS_def, jetEvalRHS_def, jetEvalRHS_def,
    coeff_zero_vecSmoothJetLift, coeff_zero_vecSmoothJetLift]
  congr 1; ext idx; rw [packJet_def, packJet_def]; dsimp only; split_ifs
  · exact h0 x (mem_univ x) 0 (le_refl 0) _
  · exact hx0 x (mem_univ x) 0 (le_refl 0) _
  · exact hxx0 x (mem_univ x) 0 (le_refl 0) _
  · rfl
/-- Stage-2 RHS first-order coefficient coincides with stage-1 (`F_{2,1} = F_{1,1}`, line 154)
for `1 ≤ K` when `g` is `C²` at `x` and `F` is `C¹` at `(g x, g'(x), g''(x), 0, x)`. -/
theorem secondStageRHS_coeff_one_eq {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hF : ContDiffAt ℝ 1 (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (g x, deriv g x, deriv (deriv g) x, 0, x)) (j : Fin M) :
    coeff 1 (secondStageRHS F g K x j) = coeff 1 (firstStageRHS F g K x j) := by
  have hev1 := firstOrderJet_eventuallyEq_ckJetIter F g K hg
  have hev1' := ckSpatialDeriv_congr_eventuallyEq hev1
  have hev2 := secondOrderJet_eventuallyEq_ckJetIter F g K hg
  have hev2' := ckSpatialDeriv_congr_eventuallyEq hev2
  rw [secondStageRHS_def, firstStageRHS_def, hev1.eq_of_nhds, hev1'.eq_of_nhds,
    (ckSpatialDeriv_congr_eventuallyEq hev1').eq_of_nhds, hev2.eq_of_nhds, hev2'.eq_of_nhds,
    (ckSpatialDeriv_congr_eventuallyEq hev2').eq_of_nhds]
  exact coeff_jetEvalRHS_ckJetIter_eq_of_le F g K (by omega : 1 ≤ 2) hK hg hF j
private lemma coeff_firstStageRHS_one_trunc_eq {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    {x : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hF : ContDiffAt ℝ 1 (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (g x, deriv g x, deriv (deriv g) x, 0, x)) (j : Fin M) :
    coeff 1 (firstStageRHS F g K₁ x j) = coeff 1 (firstStageRHS F g K₂ x j) := by
  have hu : ∀ ξ ∈ univ, ∀ m ≤ 1, ∀ i,
      coeff m (firstOrderJet F g K₁ ξ i) = coeff m (firstOrderJet F g K₂ ξ i) := by
    intro ξ _ m hm i; rw [coeff_firstOrderJet, coeff_firstOrderJet]
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    obtain rfl : m = 1 := by omega
    simp [hK₁, hK₂]
  have hux := coeff_ckSpatialDeriv_congrOn hK₁ hK₂ isOpen_univ hu
  exact coeff_jetEvalRHS_eq_of_coeff_eq F hK₁ hK₂ (hu x (mem_univ x)) (hux x (mem_univ x))
    (coeff_ckSpatialDeriv_congrOn hK₁ hK₂ isOpen_univ hux x (mem_univ x))
    (contDiffAt_basePt F hg (firstOrderJet F g K₁) (fun _ _ ↦ by simp) hF) le_rfl j
private lemma contDiffAt_g_and_derivs_of_sol {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : PDERHS M} {g : ℝ → Fin M → ℝ} {D : Set ℝ} {Y : ℝ × ℝ → Fin M → ℝ} {n : ℕ}
    (hD : ∀ ξ, (0, ξ) ∈ Ω → ξ ∈ D) (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y)
    (hY : ContDiffOn ℝ n Y Ω) {ξ : ℝ} (hξ : (0, ξ) ∈ Ω) :
    ContDiffAt ℝ n g ξ ∧ g ξ = Y (0, ξ) ∧ deriv g ξ = partialSnd Y (0, ξ) ∧
      deriv (deriv g) ξ = partialSnd (partialSnd Y) (0, ξ) := by
  have hUo : IsOpen {η : ℝ | (0, η) ∈ Ω} := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hev : (fun η ↦ Y (0, η)) =ᶠ[𝓝 ξ] g := eventually_nhds_iff.mpr ⟨{η | (0, η) ∈ Ω},
    fun η hη ↦ ((isFirstOrderPDESolutionOn_def _ _ _ _ _ _).mp hsol).1 η (hD η hη), hUo, hξ⟩
  have hev1 : (fun η ↦ partialSnd Y (0, η)) =ᶠ[𝓝 ξ] deriv g := by
    filter_upwards [hUo.mem_nhds hξ] with η hη; rw [partialSnd_def]
    exact EventuallyEq.deriv_eq (eventually_nhds_iff.mpr ⟨{ζ | (0, ζ) ∈ Ω}, fun ζ hζ ↦
      ((isFirstOrderPDESolutionOn_def _ _ _ _ _ _).mp hsol).1 ζ (hD ζ hζ), hUo, hη⟩)
  refine ⟨((hY.contDiffAt (hΩ.mem_nhds hξ)).comp ξ
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq hev.symm,
    (((isFirstOrderPDESolutionOn_def _ _ _ _ _ _).mp hsol).1 ξ (hD ξ hξ)).symm,
    by rw [partialSnd_def]; exact hev.deriv_eq.symm,
    by rw [partialSnd_def]; exact hev1.deriv_eq.symm⟩
private lemma ckJetIter_coeff_eq_iteratedDeriv_div {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K' : ℕ}
    {F : PDERHS M} {g : ℝ → Fin M → ℝ} {D : Set ℝ} {Y : ℝ × ℝ → Fin M → ℝ} {x : ℝ}
    (hx : (0, x) ∈ Ω) (hD : ∀ ξ, (0, ξ) ∈ Ω → ξ ∈ D)
    (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y) (hY : ContDiffOn ℝ (K' + 2 : ℕ) Y Ω)
    (hF : ContDiffAt ℝ K' (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x), partialSnd Y (0, x), partialSnd (partialSnd Y) (0, x), 0, x)) (j : Fin M) :
    coeff K' (ckJetIter F g K' K' x j) = iteratedDeriv K' (fun t ↦ Y (t, x) j) 0 / (K' ! : ℝ) := by
  have hcoeff := congrArg (coeff K') (ckJetIter_eq_taylorJet hΩ F g Y x hx hY
    (fun ξ hξ ↦ ((isFirstOrderPDESolutionOn_def _ _ _ _ _ _).mp hsol).1 ξ (hD ξ hξ))
    ((isFirstOrderPDESolutionOn_def _ _ _ _ _ _).mp hsol).2 hF K' (le_refl K') j).1
  rwa [coeff_truncMap_of_le (le_refl K') (le_refl K'),
    coeff_truncMap_of_le (le_refl K') (le_refl K'), coeff_taylorJet_of_le (le_refl K')] at hcoeff
/-- Explicit stage-1 Lie-derivative identity (Section 3.2, Eq. (12)): for `K ≥ 2`, the
`ε¹` coefficient `F_{1,1}` of `firstStageRHS F g K x j` equals `∂_t² Y(0, x)_j`. -/
theorem firstStageRHS_coeff_one_eq_secondTimeDeriv {Ω : Set (ℝ × ℝ)} {K : ℕ}
    {F : PDERHS M} {g : ℝ → Fin M → ℝ} {D : Set ℝ} {Y : ℝ × ℝ → Fin M → ℝ}
    (hΩ : IsOpen Ω) {x : ℝ} (hx : (0, x) ∈ Ω) (hD : ∀ ξ, (0, ξ) ∈ Ω → ξ ∈ D)
    (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y) (hY : ContDiffOn ℝ 4 Y Ω)
    (hF : ContDiffAt ℝ 2 (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x), partialSnd Y (0, x), partialSnd (partialSnd Y) (0, x), 0, x))
    (hK : 2 ≤ K) (j : Fin M) :
    coeff 1 (firstStageRHS F g K x j) = iteratedDeriv 2 (fun t ↦ Y (t, x) j) 0 := by
  obtain ⟨hg4, hg0, hg1, hg2⟩ := contDiffAt_g_and_derivs_of_sol hΩ hD hsol hY hx
  have hg2' : ContDiffAt ℝ 2 g x := hg4.of_le (by norm_num)
  have hF2 : ContDiffAt ℝ 1 (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (g x, deriv g x, deriv (deriv g) x, 0, x) := by
    rw [hg0, hg1, hg2]; exact hF.of_le (by norm_num)
  rw [coeff_firstStageRHS_one_trunc_eq F g (by omega : 1 ≤ K) (by omega : 1 ≤ 2) hg2' hF2 j]
  have hc2 := coeff_secondOrderJet F g 2 2 x j
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, le_refl, and_self] at hc2
  have hcoeff := ckJetIter_coeff_eq_iteratedDeriv_div hΩ hx hD hsol hY hF j
  rw [← congrFun (secondOrderJet_eq_ckJetIter F g 2 hg2') j, hc2] at hcoeff
  norm_num at hcoeff; linarith
/-- Explicit stage-2 Lie-derivative identity (Section 3.2, Eq. (13)): for `K ≥ 3`,
`2 * F_{2,2}` equals `∂_t³ Y(0, x)_j`. -/
theorem two_mul_secondStageRHS_coeff_two_eq_thirdTimeDeriv {Ω : Set (ℝ × ℝ)} {K : ℕ}
    {F : PDERHS M} {g : ℝ → Fin M → ℝ} {D : Set ℝ} {Y : ℝ × ℝ → Fin M → ℝ}
    (hΩ : IsOpen Ω) {x : ℝ} (hx : (0, x) ∈ Ω) (hD : ∀ ξ, (0, ξ) ∈ Ω → ξ ∈ D)
    (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y) (hY : ContDiffOn ℝ 5 Y Ω)
    (hF : ContDiffAt ℝ 3 (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x), partialSnd Y (0, x), partialSnd (partialSnd Y) (0, x), 0, x))
    (hK : 3 ≤ K) (j : Fin M) :
    2 * coeff 2 (secondStageRHS F g K x j) = iteratedDeriv 3 (fun t ↦ Y (t, x) j) 0 := by
  obtain ⟨hg5, hg0, hg1, hg2⟩ := contDiffAt_g_and_derivs_of_sol hΩ hD hsol hY hx
  obtain ⟨U, hUo, hp₀U, hFU⟩ := hF.contDiffOn' le_rfl (by simp)
  simp only [mem_univ, insert_eq_of_mem, univ_inter] at hFU
  have hslice : ContinuousAt (fun ξ : ℝ ↦ ((0 : ℝ), ξ)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hY1 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) Y Ω := hY.of_le (by norm_num)
  have hY2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (partialSnd Y) Ω :=
    (hY.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1 + 1) ≤ 5)).partialSnd hΩ
  have hbase : ContinuousAt (fun ξ : ℝ ↦
      (Y (0, ξ), partialSnd Y (0, ξ), partialSnd (partialSnd Y) (0, ξ), (0 : ℝ), ξ)) x :=
    (hY.continuousOn.continuousAt (hΩ.mem_nhds hx) |>.comp hslice).prodMk
      (((hY1.partialSnd hΩ).continuousOn.continuousAt (hΩ.mem_nhds hx) |>.comp hslice).prodMk
      (((hY2.partialSnd hΩ).continuousOn.continuousAt (hΩ.mem_nhds hx) |>.comp hslice).prodMk
      (continuousAt_const.prodMk continuousAt_id)))
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp (inter_mem
    (hslice.preimage_mem_nhds (hΩ.mem_nhds hx)) (hbase.preimage_mem_nhds (hUo.mem_nhds hp₀U)))
  have hu2 : ∀ ξ ∈ V, ∀ m ≤ 2, ∀ i,
      coeff m (secondOrderJet F g K ξ i) = coeff m (secondOrderJet F g 3 ξ i) :=
    fun ξ hξ m hm i ↦ by
      obtain ⟨hg5ξ, hg0ξ, hg1ξ, hg2ξ⟩ := contDiffAt_g_and_derivs_of_sol hΩ hD hsol hY (hVsub hξ).1
      have hFξ : ContDiffAt ℝ 1 (fun q : JetTuple M ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
          (g ξ, deriv g ξ, deriv (deriv g) ξ, 0, ξ) := by
        rw [hg0ξ, hg1ξ,
          hg2ξ]; exact (hFU.contDiffAt (hUo.mem_nhds (hVsub hξ).2)).of_le (by norm_num)
      rw [coeff_secondOrderJet, coeff_secondOrderJet]
      rcases eq_or_ne m 0 with rfl | hm0; · simp
      rcases eq_or_ne m 1 with rfl | hm1; · simp [show 1 ≤ K by omega]
      obtain rfl : m = 2 := by omega
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, false_and, show 2 ≤ K by omega,
        show (2 : ℕ) ≤ 3 by omega, and_self, coeff_firstStageRHS_one_trunc_eq F g
          (by omega : 1 ≤ K) (by omega : 1 ≤ 3) (hg5ξ.of_le (by norm_num)) hFξ i]
  have hux2 := coeff_ckSpatialDeriv_congrOn (by omega : 2 ≤ K) (by omega : 2 ≤ 3) hVo hu2
  have hstage := coeff_jetEvalRHS_eq_of_coeff_eq F (by omega : 2 ≤ K) (by omega : 2 ≤ 3)
    (hu2 x hxV) (hux2 x hxV)
    (coeff_ckSpatialDeriv_congrOn (by omega : 2 ≤ K) (by omega : 2 ≤ 3) hVo hux2 x hxV)
    (contDiffAt_basePt F (hg5.of_le (by norm_num)) (secondOrderJet F g K) (fun _ _ ↦ by simp)
      (by rw [hg0, hg1, hg2]; exact hF.of_le (by norm_num))) le_rfl j
  change coeff 2 (secondStageRHS F g K x j) = coeff 2 (secondStageRHS F g 3 x j) at hstage
  have hc3 := congrArg (coeff 3) (repairedThirdOrderJet_def F g 3 x j)
  rw [coeff_add, coeff_smul, coeff_eps_pow, coeff_secondOrderJet] at hc3
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, le_refl, and_self, mul_one,
    smul_eq_mul] at hc3
  have hcoeff := ckJetIter_coeff_eq_iteratedDeriv_div hΩ hx hD hsol hY hF j
  rw [← congrFun (repairedThirdOrderJet_eq_ckJetIter F g 3 (hg5.of_le (by norm_num))) j,
    hc3] at hcoeff
  norm_num at hcoeff; linarith
omit F g in
/-- Counterexample refuting line 152 (`printedThirdOrderJet`) on $U_t = U, U(0, x) = 1$: for
`K ≥ 3`, `printedThirdOrderJet` yields `7/6 ≠ 1` at $\varepsilon^0$ and `0 ≠ 1/6` at
$\varepsilon^3$, whereas `repairedThirdOrderJet` matches `TaylorJet.ckJetIter F g K 3`. -/
theorem printedThirdOrderJet_counterexample {K : ℕ} (hK : 3 ≤ K) (x : ℝ) :
    let F : PDERHS 1 := fun u _ _ _ _ ↦ u
    let g : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    IsFirstOrderPDESolutionOn F g 0 univ univ (fun p _ ↦ Real.exp p.1) ∧
      repairedThirdOrderJet F g K x 0 = ckJetIter F g K 3 x 0 ∧
      coeff 0 (repairedThirdOrderJet F g K x 0) = 1 ∧
      coeff 3 (repairedThirdOrderJet F g K x 0) = 1 / 6 ∧
      coeff 0 (printedThirdOrderJet F g K x 0) = 7 / 6 ∧
      coeff 3 (printedThirdOrderJet F g K x 0) = 0 ∧
      coeff 0 (printedThirdOrderJet F g K x 0) ≠ 1 ∧
      coeff 3 (printedThirdOrderJet F g K x 0) ≠ 1 / 6 := by
  intro F g
  have hsol : IsFirstOrderPDESolutionOn F g 0 univ univ (fun p _ ↦ Real.exp p.1) :=
    ⟨fun _ _ ↦ by simp [g], fun p _ ↦ funext fun _ ↦ by
      rw [partialFst_const_fin1, partialFst_def]; simp [F, (Real.hasDerivAt_exp p.1).deriv]⟩
  have hu1 : ∀ ξ, firstOrderJet F g K ξ 0 = 1 + eps ℝ K := fun ξ ↦ by
    rw [firstOrderJet_def, firstTimeDeriv_def]; simp [F, g]
  have hu2 : ∀ ξ, secondOrderJet F g K ξ 0 = 1 + eps ℝ K + (1 / 2 : ℝ) • (eps ℝ K ^ 2) :=
    fun ξ ↦ by
      rw [secondOrderJet_def, hu1 ξ, firstStageRHS_def, jetEvalRHS_eq_taylorJet]; dsimp only [F]
      rw [taylorJet_eval, hu1 ξ, coeff_add, coeff_one, coeff_eps_of_pos (by omega)]
      simp [add_assoc]
  have hc2 : coeff 2 (secondStageRHS F g K x 0) = 1 / 2 := by
    rw [secondStageRHS_def, jetEvalRHS_eq_taylorJet]; dsimp only [F]
    rw [taylorJet_eval, hu2 x, coeff_add, coeff_add, coeff_one, coeff_eps, coeff_smul,
      coeff_eps_pow]; simp [show (2 : ℕ) ≤ K by omega]
  have hc0_u2 : coeff 0 (secondOrderJet F g K x 0) = 1 := by rw [hu2 x]; simp
  have hc3_u2 : coeff 3 (secondOrderJet F g K x 0) = 0 := by rw [hu2 x]; simp
  have hc0_prn : coeff 0 (printedThirdOrderJet F g K x 0) = 7 / 6 := by
    rw [printedThirdOrderJet_def, coeff_add, hc0_u2, coeff_algebraMap, ite_eq_left rfl, hc2]
    norm_num
  refine ⟨hsol, congrFun (repairedThirdOrderJet_eq_ckJetIter F g K contDiffAt_const) 0,
    by rw [repairedThirdOrderJet_def, coeff_add, hc0_u2]; simp,
    by rw [repairedThirdOrderJet_def, coeff_add, hc3_u2, zero_add, coeff_smul, coeff_eps_pow,
      ite_eq_left ⟨rfl, hK⟩, mul_one, hc2, smul_eq_mul]; norm_num, hc0_prn,
    by rw [printedThirdOrderJet_def, coeff_add, hc3_u2, coeff_algebraMap]; simp,
    by rw [hc0_prn]; norm_num,
    by rw [printedThirdOrderJet_def, coeff_add, hc3_u2, coeff_algebraMap]; simp⟩
/-- Sharpness for line 152 discrepancy: for `K ≤ 1`, `coeff 2` vanishes so
`printedThirdOrderJet` and `repairedThirdOrderJet` coincide only when `K ≤ 1`. -/
theorem printedThirdOrderJet_eq_repairedThirdOrderJet_of_le_one {K : ℕ} (hK : K ≤ 1) (x : ℝ)
    (j : Fin M) : printedThirdOrderJet F g K x j = repairedThirdOrderJet F g K x j := by
  simp [printedThirdOrderJet_def, repairedThirdOrderJet_def, coeff_of_lt (show K < 2 by omega)]

end LowOrderApproximations

/-! ### 3. Printed vs. Repaired Algorithm 1 -/

section AlgorithmOne

variable {M : ℕ} (F : PDERHS M) (g : ℝ → Fin M → ℝ)
omit F g in
/-- Literal printed spatial-derivative update (lines 171–173): adds `(u_i', u_i'')` of the
`ε^(i-1)` coefficient of `u` at degree `ε^i` instead of `ε^(i-1)`. -/
@[expose] noncomputable def printedAlg1UpdateDeriv (K i : ℕ) (u u' u'' : JetField M K) :
    JetField M K × JetField M K :=
  (fun x j ↦ u' x j + deriv (fun ξ ↦ coeff (i - 1) (u ξ j)) x • (eps ℝ K ^ i), fun x j ↦
    u'' x j + deriv (fun ξ ↦ deriv (fun η ↦ coeff (i - 1) (u η j)) ξ) x • (eps ℝ K ^ i))
omit F g in
/-- Definitional characterization of `Papers.arxiv_2210_00518.printedAlg1UpdateDeriv`. -/
theorem printedAlg1UpdateDeriv_def (K i : ℕ) (u u' u'' : JetField M K) :
    printedAlg1UpdateDeriv K i u u' u'' = (fun x j ↦ u' x j +
      deriv (fun ξ ↦ coeff (i - 1) (u ξ j)) x • (eps ℝ K ^ i), fun x j ↦ u'' x j +
      deriv (fun ξ ↦ deriv (fun η ↦ coeff (i - 1) (u η j)) ξ) x • (eps ℝ K ^ i)) := rfl
omit g in
/-- Single loop iteration `i ≥ 2` of the literal printed Algorithm 1. -/
@[expose] noncomputable def printedAlg1Step (K i : ℕ) (st : AlgState M K) : AlgState M K :=
  let upd := printedAlg1UpdateDeriv K i st.1 st.2.1 st.2.2
  (fun x j ↦ st.1 x j + ((1 / (i : ℝ)) * coeff (i - 1)
    (jetEvalRHS K F (st.1 x) (upd.1 x) (upd.2 x) x j)) • (eps ℝ K ^ i), upd.1, upd.2)
omit g in
/-- Definitional characterization of `Papers.arxiv_2210_00518.printedAlg1Step`. -/
theorem printedAlg1Step_def (K i : ℕ) (st : AlgState M K) : printedAlg1Step F K i st =
    let upd := printedAlg1UpdateDeriv K i st.1 st.2.1 st.2.2
    (fun x j ↦ st.1 x j + ((1 / (i : ℝ)) * coeff (i - 1)
      (jetEvalRHS K F (st.1 x) (upd.1 x) (upd.2 x) x j)) • (eps ℝ K ^ i), upd.1, upd.2) := rfl
/-- Iterated state `(u, u', u'')` produced by the literal printed Algorithm 1. -/
@[expose] noncomputable def printedAlg1Iter (K : ℕ) : ℕ → AlgState M K
  | 0 => (constJet K g, constJet K (deriv g), constJet K (deriv (deriv g)))
  | 1 => (firstOrderJet F g K, constJet K (deriv g), constJet K (deriv (deriv g)))
  | i + 2 => printedAlg1Step F K (i + 2) (printedAlg1Iter K (i + 1))
@[simp, grind =] theorem printedAlg1Iter_one (K : ℕ) : printedAlg1Iter F g K 1 =
    (firstOrderJet F g K, constJet K (deriv g), constJet K (deriv (deriv g))) := rfl
/-- Time derivatives saved by the literal printed Algorithm 1. -/
@[expose] noncomputable def printedAlg1Deriv (K : ℕ) : ℕ → ℝ → Fin M → ℝ
  | 0, x, j => g x j
  | 1, x, j => firstTimeDeriv F g x j
  | i + 2, x, j => let prev := printedAlg1Iter F g K (i + 1)
      let upd := printedAlg1UpdateDeriv K (i + 2) prev.1 prev.2.1 prev.2.2
      ((i + 1)! : ℝ) * coeff (i + 1) (jetEvalRHS K F (prev.1 x) (upd.1 x) (upd.2 x) x j)
@[simp, grind =] theorem printedAlg1Deriv_zero (K : ℕ) (x : ℝ) (j : Fin M) :
    printedAlg1Deriv F g K 0 x j = g x j := rfl
@[simp, grind =] theorem printedAlg1Deriv_one (K : ℕ) (x : ℝ) (j : Fin M) :
    printedAlg1Deriv F g K 1 x j = firstTimeDeriv F g x j := rfl
/-- Recursive step equation for `Papers.arxiv_2210_00518.printedAlg1Deriv` at `i + 2`. -/
theorem printedAlg1Deriv_succ_succ (K i : ℕ) (x : ℝ) (j : Fin M) :
    printedAlg1Deriv F g K (i + 2) x j = ((i + 1)! : ℝ) * coeff (i + 1) (jetEvalRHS K F
      ((printedAlg1Iter F g K (i + 1)).1 x) ((printedAlg1UpdateDeriv K (i + 2)
        (printedAlg1Iter F g K (i + 1)).1 (printedAlg1Iter F g K (i + 1)).2.1
        (printedAlg1Iter F g K (i + 1)).2.2).1 x) ((printedAlg1UpdateDeriv K (i + 2)
        (printedAlg1Iter F g K (i + 1)).1 (printedAlg1Iter F g K (i + 1)).2.1
        (printedAlg1Iter F g K (i + 1)).2.2).2 x) x j) := rfl
omit F g in
/-- Repaired spatial-derivative update for Algorithm 1 (lines 171–173): adds `(u_i', u_i'')` of
the `ε^(i-1)` coefficient of `u` at degree `ε^(i-1)` instead of `ε^i`. -/
@[expose] noncomputable def repairedAlg1UpdateDeriv (K i : ℕ) (u u' u'' : JetField M K) :
    JetField M K × JetField M K :=
  (fun x j ↦ u' x j + deriv (fun ξ ↦ coeff (i - 1) (u ξ j)) x • (eps ℝ K ^ (i - 1)), fun x j ↦
    u'' x j + deriv (fun ξ ↦ deriv (fun η ↦ coeff (i - 1) (u η j)) ξ) x • (eps ℝ K ^ (i - 1)))
omit F g in
/-- Definitional characterization of `Papers.arxiv_2210_00518.repairedAlg1UpdateDeriv`. -/
theorem repairedAlg1UpdateDeriv_def (K i : ℕ) (u u' u'' : JetField M K) :
    repairedAlg1UpdateDeriv K i u u' u'' = (fun x j ↦ u' x j +
      deriv (fun ξ ↦ coeff (i - 1) (u ξ j)) x • (eps ℝ K ^ (i - 1)), fun x j ↦ u'' x j +
      deriv (fun ξ ↦ deriv (fun η ↦ coeff (i - 1) (u η j)) ξ) x • (eps ℝ K ^ (i - 1))) := rfl
omit g in
/-- Single loop iteration `i ≥ 2` of the repaired stateful Algorithm 1. -/
@[expose] noncomputable def repairedAlg1Step (K i : ℕ) (st : AlgState M K) : AlgState M K :=
  let upd := repairedAlg1UpdateDeriv K i st.1 st.2.1 st.2.2
  (fun x j ↦ st.1 x j + ((1 / (i : ℝ)) * coeff (i - 1)
    (jetEvalRHS K F (st.1 x) (upd.1 x) (upd.2 x) x j)) • (eps ℝ K ^ i), upd.1, upd.2)
omit g in
/-- Definitional characterization of `Papers.arxiv_2210_00518.repairedAlg1Step`. -/
theorem repairedAlg1Step_def (K i : ℕ) (st : AlgState M K) : repairedAlg1Step F K i st =
    let upd := repairedAlg1UpdateDeriv K i st.1 st.2.1 st.2.2
    (fun x j ↦ st.1 x j + ((1 / (i : ℝ)) * coeff (i - 1)
      (jetEvalRHS K F (st.1 x) (upd.1 x) (upd.2 x) x j)) • (eps ℝ K ^ i), upd.1, upd.2) := rfl
/-- Iterated state `(u, u', u'')` produced by the repaired stateful Algorithm 1. -/
@[expose] noncomputable def repairedAlg1Iter (K : ℕ) : ℕ → AlgState M K
  | 0 => (constJet K g, constJet K (deriv g), constJet K (deriv (deriv g)))
  | 1 => (firstOrderJet F g K, constJet K (deriv g), constJet K (deriv (deriv g)))
  | i + 2 => repairedAlg1Step F K (i + 2) (repairedAlg1Iter K (i + 1))
@[simp, grind =] theorem repairedAlg1Iter_one (K : ℕ) : repairedAlg1Iter F g K 1 =
    (firstOrderJet F g K, constJet K (deriv g), constJet K (deriv (deriv g))) := rfl
/-- Time derivatives saved by the repaired stateful Algorithm 1. -/
@[expose] noncomputable def repairedAlg1Deriv (K : ℕ) : ℕ → ℝ → Fin M → ℝ
  | 0, x, j => g x j
  | 1, x, j => firstTimeDeriv F g x j
  | i + 2, x, j => let prev := repairedAlg1Iter F g K (i + 1)
      let upd := repairedAlg1UpdateDeriv K (i + 2) prev.1 prev.2.1 prev.2.2
      ((i + 1)! : ℝ) * coeff (i + 1) (jetEvalRHS K F (prev.1 x) (upd.1 x) (upd.2 x) x j)
@[simp, grind =] theorem repairedAlg1Deriv_zero (K : ℕ) (x : ℝ) (j : Fin M) :
    repairedAlg1Deriv F g K 0 x j = g x j := rfl
@[simp, grind =] theorem repairedAlg1Deriv_one (K : ℕ) (x : ℝ) (j : Fin M) :
    repairedAlg1Deriv F g K 1 x j = firstTimeDeriv F g x j := rfl
/-- Recursive step equation for `Papers.arxiv_2210_00518.repairedAlg1Deriv` at `i + 2`. -/
theorem repairedAlg1Deriv_succ_succ (K i : ℕ) (x : ℝ) (j : Fin M) :
    repairedAlg1Deriv F g K (i + 2) x j = ((i + 1)! : ℝ) * coeff (i + 1) (jetEvalRHS K F
      ((repairedAlg1Iter F g K (i + 1)).1 x) ((repairedAlg1UpdateDeriv K (i + 2)
        (repairedAlg1Iter F g K (i + 1)).1 (repairedAlg1Iter F g K (i + 1)).2.1
        (repairedAlg1Iter F g K (i + 1)).2.2).1 x) ((repairedAlg1UpdateDeriv K (i + 2)
        (repairedAlg1Iter F g K (i + 1)).1 (repairedAlg1Iter F g K (i + 1)).2.1
        (repairedAlg1Iter F g K (i + 1)).2.2).2 x) x j) := rfl
/-- Repaired Algorithm 1 jet sequence (`TaylorJet.ckJetIter`). -/
@[expose]
noncomputable def paperAlgJet (K i : ℕ) (x : ℝ) (j : Fin M) : TP K := ckJetIter F g K i x j
/-- Definitional characterization of `Papers.arxiv_2210_00518.paperAlgJet`. -/
theorem paperAlgJet_def (K i : ℕ) (x : ℝ) (j : Fin M) :
    paperAlgJet F g K i x j = ckJetIter F g K i x j := rfl
/-- Repaired Algorithm 1 time derivative sequence (`TaylorJet.ckTimeDeriv`). -/
@[expose]
noncomputable def paperAlgDeriv (K i : ℕ) (x : ℝ) (j : Fin M) : ℝ := ckTimeDeriv F g K i x j
/-- Definitional characterization of `Papers.arxiv_2210_00518.paperAlgDeriv`. -/
theorem paperAlgDeriv_def (K i : ℕ) (x : ℝ) (j : Fin M) :
    paperAlgDeriv F g K i x j = ckTimeDeriv F g K i x j := rfl
/-- Sharpness for lines 172–173 discrepancy: before the `for i = 2, ..., K` loop,
`printedAlg1Deriv` agrees with `paperAlgDeriv` at order `0` unconditionally and at order `1`
whenever `g` is `C²` at `x`. -/
theorem printedAlg1Deriv_eq_paperAlgDeriv_one (K : ℕ) {x : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (j : Fin M) : printedAlg1Deriv F g K 0 x j = paperAlgDeriv F g K 0 x j ∧
      printedAlg1Deriv F g K 1 x j = paperAlgDeriv F g K 1 x j := by
  refine ⟨rfl, ?_⟩; obtain ⟨h1, h2⟩ := deriv_component_eventuallyEq_of_contDiffAt hg
  rw [printedAlg1Deriv_one, paperAlgDeriv_def, ckTimeDeriv_succ, Nat.factorial_zero,
    Nat.cast_one, one_mul, coeff_zero_jetEvalRHS_init F g K h1.eq_of_nhds h2.eq_of_nhds j]
omit F g in
private lemma add_deriv_coeff_eps_pow_eq_ckSpatialDeriv {K m : ℕ} {uPrev uCurr : JetField M K}
    (hagree : ∀ ξ j, ∀ r < m, coeff r (uCurr ξ j) = coeff r (uPrev ξ j))
    (hvanish_prev : ∀ ξ j, ∀ r, m ≤ r → coeff r (uPrev ξ j) = 0)
    (hvanish_curr : ∀ ξ j, ∀ r, m < r → coeff r (uCurr ξ j) = 0) (x : ℝ) (j : Fin M) :
    ckSpatialDeriv K uPrev x j + deriv (fun ξ ↦ coeff m (uCurr ξ j)) x • (eps ℝ K ^ m) =
      ckSpatialDeriv K uCurr x j := by
  apply TruncatedPolynomial.ext; intro r hr
  rw [coeff_add, coeff_smul, coeff_eps_pow, coeff_ckSpatialDeriv, ite_eq_left hr,
    coeff_ckSpatialDeriv, ite_eq_left hr]
  rcases lt_trichotomy r m with hlt | rfl | hgt
  · rw [ite_eq_right (fun h ↦ Nat.ne_of_lt hlt h.1), mul_zero, add_zero,
      show (fun ξ ↦ coeff r (uPrev ξ j)) = _ from funext fun ξ ↦ (hagree ξ j r hlt).symm]
  · rw [show (fun ξ ↦ coeff r (uPrev ξ j)) = fun _ ↦ 0 from funext fun ξ ↦
      hvanish_prev ξ j r le_rfl, deriv_const, zero_add, ite_eq_left ⟨rfl, hr⟩, mul_one]
  · rw [show (fun ξ ↦ coeff r (uPrev ξ j)) = fun _ ↦ 0 from funext fun ξ ↦
        hvanish_prev ξ j r (Nat.le_of_lt hgt),
      show (fun ξ ↦ coeff r (uCurr ξ j)) = fun _ ↦ 0 from funext fun ξ ↦
        hvanish_curr ξ j r hgt, deriv_const, zero_add,
      ite_eq_right (fun h ↦ Nat.ne_of_gt hgt h.1), mul_zero]
private lemma repairedAlg1UpdateDeriv_ckJetIter (K n : ℕ) :
    repairedAlg1UpdateDeriv K (n + 2) (ckJetIter F g K (n + 1))
      (ckSpatialDeriv K (ckJetIter F g K n))
      (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K n))) =
    (ckSpatialDeriv K (ckJetIter F g K (n + 1)),
      ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K (n + 1)))) := by
  rw [repairedAlg1UpdateDeriv_def, show n + 2 - 1 = n + 1 from rfl, Prod.mk.injEq]
  refine ⟨funext fun x ↦ funext fun j ↦ add_deriv_coeff_eps_pow_eq_ckSpatialDeriv
      (fun ξ j' r hr ↦ ckJetIter_coeff_eq_of_le F g K (Nat.lt_succ_iff.mp hr) (Nat.le_succ n) ξ j')
      (fun ξ j' r hr ↦ ckJetIter_coeff_eq_zero_of_lt F g K hr ξ j')
      (fun ξ j' r hr ↦ ckJetIter_coeff_eq_zero_of_lt F g K hr ξ j') x j,
    funext fun x ↦ funext fun j ↦ ?_⟩
  by_cases hnK : n + 1 ≤ K
  · rw [show (fun ξ ↦ deriv (fun η ↦ coeff (n + 1) (ckJetIter F g K (n + 1) η j)) ξ) =
      fun ξ ↦ coeff (n + 1) (ckSpatialDeriv K (ckJetIter F g K (n + 1)) ξ j) from
      funext fun ξ ↦ (by rw [coeff_ckSpatialDeriv, ite_eq_left hnK])]
    exact add_deriv_coeff_eps_pow_eq_ckSpatialDeriv
      (fun ξ j' r hr ↦ by rw [coeff_ckSpatialDeriv, coeff_ckSpatialDeriv]; split_ifs <;>
        first | rfl | simp_rw [ckJetIter_coeff_eq_of_le F g K (Nat.lt_succ_iff.mp hr)
          (Nat.le_succ n) _ j'])
      (fun ξ j' r hr ↦ by rw [coeff_ckSpatialDeriv]; split_ifs <;>
        first | rfl | simp_rw [ckJetIter_coeff_eq_zero_of_lt F g K hr _ j', deriv_const])
      (fun ξ j' r hr ↦ by rw [coeff_ckSpatialDeriv]; split_ifs <;>
        first | rfl | simp_rw [ckJetIter_coeff_eq_zero_of_lt F g K hr _ j', deriv_const]) x j
  · rw [eps_pow_eq_zero_of_lt (Nat.lt_of_not_le hnK), smul_zero, add_zero]
    apply TruncatedPolynomial.ext; intro r hr
    rw [coeff_ckSpatialDeriv, ite_eq_left hr, coeff_ckSpatialDeriv, ite_eq_left hr]
    congr 1; ext ξ; rw [coeff_ckSpatialDeriv, ite_eq_left hr, coeff_ckSpatialDeriv, ite_eq_left hr]
    congr 1; ext η
    exact (ckJetIter_coeff_eq_of_le F g K (by omega : r ≤ n) (Nat.le_succ n) η j).symm
/-- By induction on `m`, when `g` is `C²`, the repaired stateful Algorithm 1 iteration state
`(u, u', u'')` at step `m + 1` equals `(ckJetIter (m + 1), ckSpatialDeriv (ckJetIter m),
ckSpatialDeriv (ckSpatialDeriv (ckJetIter m)))` (Section 3.3, lines 171–177). -/
theorem repairedAlg1Iter_succ_eq_ckJetIter (K : ℕ) (hg : ContDiff ℝ 2 g) (m : ℕ) :
    (repairedAlg1Iter F g K (m + 1)).1 = ckJetIter F g K (m + 1) ∧
      (repairedAlg1Iter F g K (m + 1)).2.1 = ckSpatialDeriv K (ckJetIter F g K m) ∧
      (repairedAlg1Iter F g K (m + 1)).2.2 =
        ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K m)) := by
  induction m with
  | zero =>
    rw [zero_add, repairedAlg1Iter_one]
    refine ⟨funext fun x ↦ firstOrderJet_eq_ckJetIter F g K hg.contDiffAt,
      funext fun x ↦ funext fun j ↦ ?_, funext fun x ↦ funext fun j ↦ ?_⟩
    · obtain ⟨h1, _⟩ := deriv_component_eventuallyEq_of_contDiffAt (x := x) hg.contDiffAt
      apply TruncatedPolynomial.ext; intro r hr
      rw [coeff_ckSpatialDeriv, ite_eq_left hr, coeff_algebraMap]
      cases r with
      | zero => simpa using (congrFun h1.eq_of_nhds j).symm
      | succ r => simp
    · obtain ⟨_, h2⟩ := deriv_component_eventuallyEq_of_contDiffAt (x := x) hg.contDiffAt
      apply TruncatedPolynomial.ext; intro r hr
      rw [coeff_ckSpatialDeriv, ite_eq_left hr, coeff_algebraMap]
      cases r with
      | zero =>
        rw [show (fun ξ ↦ coeff 0 (ckSpatialDeriv K (ckJetIter F g K 0) ξ j)) =
            fun ξ ↦ deriv (fun η ↦ g η j) ξ from funext fun ξ ↦ by
              rw [coeff_ckSpatialDeriv, ite_eq_left (Nat.zero_le K)]; simp [ckJetIter_zero]]
        simpa using (congrFun h2.eq_of_nhds j).symm
      | succ r =>
        rw [show (fun ξ ↦ coeff (r + 1) (ckSpatialDeriv K (ckJetIter F g K 0) ξ j)) =
            fun _ ↦ 0 from funext fun ξ ↦ by rw [coeff_ckSpatialDeriv, ite_eq_left hr]; simp,
          deriv_const]; simp
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    change (repairedAlg1Step F K (n + 2) (repairedAlg1Iter F g K (n + 1))).1 = _ ∧
      (repairedAlg1Step F K (n + 2) (repairedAlg1Iter F g K (n + 1))).2.1 = _ ∧
      (repairedAlg1Step F K (n + 2) (repairedAlg1Iter F g K (n + 1))).2.2 = _
    rw [repairedAlg1Step_def, ih1, ih2, ih3, repairedAlg1UpdateDeriv_ckJetIter]
    refine ⟨funext fun x ↦ funext fun j ↦ ?_, rfl, rfl⟩
    dsimp only; rw [ckJetIter_succ, smul_eq_mul]; rfl
/-- For `g` of class `C²`, the repaired stateful Algorithm 1 produces the exact same time
derivatives as `paperAlgDeriv` at every order `i : ℕ` (Section 3.3, line 176). -/
theorem repairedAlg1Deriv_eq_paperAlgDeriv (K : ℕ) (hg : ContDiff ℝ 2 g) :
    ∀ i : ℕ, repairedAlg1Deriv F g K i = paperAlgDeriv F g K i
  | 0 => rfl
  | 1 => funext fun x ↦ funext fun j ↦ by
      obtain ⟨h1, h2⟩ := deriv_component_eventuallyEq_of_contDiffAt (x := x) hg.contDiffAt
      rw [repairedAlg1Deriv_one, paperAlgDeriv_def, ckTimeDeriv_succ, Nat.factorial_zero,
        Nat.cast_one, one_mul, coeff_zero_jetEvalRHS_init F g K h1.eq_of_nhds h2.eq_of_nhds j]
  | i + 2 => funext fun x ↦ funext fun j ↦ by
      obtain ⟨h1, h2, h3⟩ := repairedAlg1Iter_succ_eq_ckJetIter F g K hg i
      rw [repairedAlg1Deriv_succ_succ, h1, h2, h3, repairedAlg1UpdateDeriv_ckJetIter,
        paperAlgDeriv_def, ckTimeDeriv_succ]

end AlgorithmOne

end Papers.arxiv_2210_00518
