module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2211_16998.PauliAlgebra
public import Papers.arxiv_2211_16998.SymmetryTransform
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Simulation of Equivariant Dynamics via Classical Shadows (Theorem 3)

This module formalizes Theorem 3 (`thm:sym_dyn`, `main.tex:171-208`) of `arXiv:2211.16998`
unconditionally under standard Lean axioms, without any axiomatized shadow-tomography pillars:

* **Unconditional random Pauli classical shadows on `k` qubits**: Exact single-qubit Pauli
  projectors and shadow snapshots `3 P - I`, product measurement `PMF` `pauliShadowPMF`, exact
  unbiasedness `expect_pauliShadowEstimate`, and an elementary operator-algebraic proof of the
  variance bound `Var_ρ(Tr(M R)) ≤ 4^k ‖M‖²` via the 4-term unitary-Pauli channel decomposition
  `S_k(M) = ∑_t A_t(M)^2`.
* **Median-of-means concentration**: Combining Chebyshev's inequality on independent batch means
  with `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` yields exponential failure probability
  `≤ δ` in `R * K = O(‖O‖² ε⁻² n_λ² n_q² log(δ⁻¹))` quantum measurements.
* **Theorem 3 (`theorem3_sym_dyn`)**: Combines `SymmetryTransform` trace reduction with random
  Pauli classical shadows on the `(λ, q)` register.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace ComplexOrder ENNReal
open scoped Matrix.Norms.L2Operator
open Matrix Cslib.Quantum Cslib.Probability.PMF

section RandomPauliShadows

private theorem tensorMatrix_mul {k : ℕ} (A B : Fin k → Matrix Bool Bool ℂ) :
    (Matrix.of fun x y : Fin k → Bool => ∏ j : Fin k, A j (x j) (y j)) *
      (Matrix.of fun x y : Fin k → Bool => ∏ j : Fin k, B j (x j) (y j)) =
      Matrix.of fun x y : Fin k → Bool => ∏ j : Fin k, (A j * B j) (x j) (y j) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp_rw [Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (fun j b => A j (x j) b * B j b (y j))).symm]
  refine Finset.prod_congr rfl fun j _ => by rw [Matrix.mul_apply]

/-- Single-qubit Pauli measurement basis `{X, Y, Z}`. -/
inductive PauliAxis : Type
  | x
  | y
  | z
  deriving DecidableEq, Repr

instance instFintypePauliAxis : Fintype PauliAxis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> decide

/-- Embed `PauliAxis` into `PauliLabel`. -/
def PauliAxis.toLabel : PauliAxis → PauliLabel
  | .x => .x
  | .y => .y
  | .z => .z

private theorem sum_pauliAxis {M : Type*} [AddCommMonoid M] (f : PauliAxis → M) :
    ∑ b : PauliAxis, f b = f .x + f .y + f .z := by
  change (Finset.cons .x (Finset.cons .y (Finset.cons .z ∅ (by decide)) (by decide))
    (by decide)).sum f = _
  simp [add_assoc]

/-- Eigenstate `|s_b⟩` of Pauli axis `b ∈ {X, Y, Z}` with outcome `s ∈ {false, true}`
(`+1`/`-1`). -/
noncomputable def pauliEigenstate (b : PauliAxis) (s : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun x : Bool =>
    match b, s, x with
    | .z, false, false => 1
    | .z, false, true => 0
    | .z, true, false => 0
    | .z, true, true => 1
    | .x, false, false => ((Real.sqrt 2 : ℂ))⁻¹
    | .x, false, true => ((Real.sqrt 2 : ℂ))⁻¹
    | .x, true, false => ((Real.sqrt 2 : ℂ))⁻¹
    | .x, true, true => -((Real.sqrt 2 : ℂ))⁻¹
    | .y, false, false => ((Real.sqrt 2 : ℂ))⁻¹
    | .y, false, true => Complex.I * ((Real.sqrt 2 : ℂ))⁻¹
    | .y, true, false => ((Real.sqrt 2 : ℂ))⁻¹
    | .y, true, true => -Complex.I * ((Real.sqrt 2 : ℂ))⁻¹

/-- Single-qubit Pauli measurement projector `P_{b,s} = (I ± σ_b) / 2`. -/
noncomputable def pauliProj (b : PauliAxis) (s : Bool) : Matrix Bool Bool ℂ :=
  (2 : ℂ)⁻¹ • (1 + (if s then (-1 : ℂ) else 1) • pauliMat b.toLabel)

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

/-- `pauliProj b s` equals the rank-1 pure-state projector `|s_b⟩⟨s_b|`. -/
theorem pauliProj_eq_pureState (b : PauliAxis) (s : Bool) :
    pauliProj b s = pureState (pauliEigenstate b s) := by
  ext i j
  have hstar : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    simp
  have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, inv_sqrt_two_mul_self]
  cases b with
  | z =>
    cases s <;> cases i <;> cases j <;>
      simp [pauliProj, pureState_apply, pauliEigenstate, PauliAxis.toLabel,
        pauliMat_z, pauliZ_apply] <;> norm_num
  | x =>
    cases s <;> cases i <;> cases j <;>
      simp only [pauliProj, pureState_apply, pauliEigenstate, PauliAxis.toLabel,
        pauliMat_x, pauliX_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, star_neg, hstar] <;>
      ring_nf <;> simp only [hsq2] <;> ring
  | y =>
    cases s <;> cases i <;> cases j <;>
      simp only [pauliProj, pureState_apply, pauliEigenstate, PauliAxis.toLabel,
        pauliMat_y, pauliY_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, star_mul', star_neg, Complex.star_def, Complex.conj_I, hstar] <;>
      ring_nf <;> (try rw [Complex.I_sq]) <;> rw [hsq2] <;> ring

/-- Completeness of each Pauli measurement basis: `P_{b,0} + P_{b,1} = I`. -/
theorem pauliProj_sum_bool (b : PauliAxis) :
    ∑ s : Bool, pauliProj b s = 1 := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_bool]
  cases b <;> cases i <;> cases j <;>
    simp [pauliProj, PauliAxis.toLabel, pauliMat_x, pauliMat_y, pauliMat_z,
      pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

/-- Single-qubit classical shadow snapshot `R₁(b, s) = 3 P_{b,s} - I`. -/
noncomputable def pauliShadow1 (b : PauliAxis) (s : Bool) : Matrix Bool Bool ℂ :=
  (3 : ℂ) • pauliProj b s - 1

/-- Real Pauli expectation `Tr(σ_a R₁(b, s))` of a single-qubit shadow snapshot. -/
def shadowPauliCoeffR (a : PauliLabel) (b : PauliAxis) (s : Bool) : ℝ :=
  match a with
  | .id => 1
  | _ => if a = b.toLabel then (if s then -3 else 3) else 0

/-- Exact formula `Tr(σ_a R₁(b, s)) = shadowPauliCoeffR a b s`. -/
theorem trace_pauliMat_mul_pauliShadow1 (a : PauliLabel) (b : PauliAxis) (s : Bool) :
    (pauliMat a * pauliShadow1 b s).trace = (shadowPauliCoeffR a b s : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Matrix.mul_apply]
  cases a <;> cases b <;> cases s <;>
    simp [pauliShadow1, pauliProj, shadowPauliCoeffR, PauliAxis.toLabel,
      pauliMat_id, pauliMat_x, pauliMat_y, pauliMat_z, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;> ring_nf <;> simp [Complex.I_sq]

/-- Single-qubit unbiasedness of random Pauli shadows on every Pauli matrix `σ_a`. -/
theorem pauliShadow1_unbiased (a : PauliLabel) :
    (3 : ℂ)⁻¹ • ∑ b : PauliAxis, ∑ s : Bool,
        (shadowPauliCoeffR a b s : ℂ) • pauliProj b s =
      pauliMat a := by
  ext i j
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_pauliAxis, Fintype.sum_bool]
  cases a <;> cases i <;> cases j <;>
    simp [shadowPauliCoeffR, pauliProj, PauliAxis.toLabel, pauliMat_id, pauliMat_x,
      pauliMat_y, pauliMat_z, pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

/-- The 4-channel Pauli weights `g_t(a)` decomposing the single-qubit shadow second-moment
matrix `F(a, a') = ∑_{t : Fin 4} g_t(a) g_t(a')`. -/
def shadowChannelWeight (t : Fin 4) (a : PauliLabel) : ℝ :=
  match t.1, a with
  | 0, _ => 1
  | 1, .x => 1
  | 1, .y => -1
  | 2, .y => 1
  | 2, .z => -1
  | 3, .z => 1
  | 3, .x => -1
  | _, _ => 0

/-- Single-qubit second-moment identity:
`(1/3) ∑_{b,s} c(a,b,s) c(a',b,s) P_{b,s} = (∑_t g_t(a) g_t(a')) σ_a σ_{a'}`. -/
theorem pauliShadow1_second_moment (a a' : PauliLabel) :
    (3 : ℂ)⁻¹ • ∑ b : PauliAxis, ∑ s : Bool,
        ((shadowPauliCoeffR a b s * shadowPauliCoeffR a' b s : ℝ) : ℂ) • pauliProj b s =
      ((∑ t : Fin 4, shadowChannelWeight t a * shadowChannelWeight t a' : ℝ) : ℂ) •
        (pauliMat a * pauliMat a') := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_pauliAxis, Fintype.sum_bool,
    Fin.sum_univ_four, Matrix.mul_apply]
  cases a <;> cases a' <;> cases i <;> cases j <;>
    simp [shadowPauliCoeffR, shadowChannelWeight, pauliProj, PauliAxis.toLabel,
      pauliMat_id, pauliMat_x, pauliMat_y, pauliMat_z, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;> ring

/-- Pauli label used in the unitary-conjugation realization of channel `t : Fin 4`. -/
def shadowStepLabel (t : Fin 4) (b : Bool) : PauliLabel :=
  match t.1, b with
  | 0, _ => .id
  | 1, false => .x
  | 1, true => .y
  | 2, false => .y
  | 2, true => .z
  | 3, false => .z
  | 3, true => .x
  | _, _ => .id

/-- Real weight (`±1/2`) used in the unitary-conjugation realization of channel `t : Fin 4`. -/
noncomputable def shadowStepWeight (t : Fin 4) (b : Bool) : ℝ :=
  match t.1, b with
  | 0, _ => 1 / 2
  | _, false => 1 / 2
  | _, true => -(1 / 2)

/-- Each single-qubit channel `Φ_t(M) = ∑_b w(t,b) σ_{u(t,b)} M σ_{u(t,b)}` scales `σ_a` by
`shadowChannelWeight t a`. -/
theorem shadowStep_pauliMat (t : Fin 4) (a : PauliLabel) :
    ∑ b : Bool, (shadowStepWeight t b : ℂ) •
        (pauliMat (shadowStepLabel t b) * pauliMat a * pauliMat (shadowStepLabel t b)) =
      (shadowChannelWeight t a : ℂ) • pauliMat a := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool, Matrix.mul_apply]
  fin_cases t <;> cases a <;> cases i <;> cases j <;>
    simp [shadowStepWeight, shadowStepLabel, shadowChannelWeight,
      pauliMat_id, pauliMat_x, pauliMat_y, pauliMat_z, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;> ring

/-- The `ℓ¹` weight of each single-qubit channel `Φ_t` equals `1`. -/
theorem sum_abs_shadowStepWeight (t : Fin 4) :
    ∑ b : Bool, |shadowStepWeight t b| = 1 := by
  rw [Fintype.sum_bool]
  fin_cases t <;> simp [shadowStepWeight] <;> norm_num

private def prodArrowEquiv (ι α β : Type*) : ((ι → α) × (ι → β)) ≃ (ι → α × β) where
  toFun p j := (p.1 j, p.2 j)
  invFun f := (fun j => (f j).1, fun j => (f j).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `k`-qubit tensor product of single-qubit Pauli projectors `P_{b,s} = ⨂_j P_{b_j, s_j}`. -/
noncomputable def pauliProjWord {k : ℕ} (b : Fin k → PauliAxis) (s : Fin k → Bool) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun x y => ∏ j : Fin k, pauliProj (b j) (s j) (x j) (y j)

/-- `k`-qubit tensor product of single-qubit Pauli eigenstates `⨂_j |s_j, b_j⟩`. -/
noncomputable def pauliEigenstateWord {k : ℕ} (b : Fin k → PauliAxis) (s : Fin k → Bool) :
    EuclideanSpace ℂ (Fin k → Bool) :=
  WithLp.toLp 2 fun x => ∏ j : Fin k, (pauliEigenstate (b j) (s j)).ofLp (x j)

/-- `pauliProjWord b s` is the rank-1 pure state `pureState (pauliEigenstateWord b s)`. -/
theorem pauliProjWord_eq_pureState {k : ℕ} (b : Fin k → PauliAxis) (s : Fin k → Bool) :
    pauliProjWord b s = pureState (pauliEigenstateWord b s) := by
  ext x y
  rw [pauliProjWord, Matrix.of_apply, pureState_apply, pauliEigenstateWord]
  change (∏ j : Fin k, pauliProj (b j) (s j) (x j) (y j)) =
    (∏ j : Fin k, (pauliEigenstate (b j) (s j)).ofLp (x j)) *
      star (∏ j : Fin k, (pauliEigenstate (b j) (s j)).ofLp (y j))
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pauliProj_eq_pureState, pureState_apply]

/-- `k`-qubit classical shadow snapshot `R_{b,s} = ⨂_j (3 P_{b_j, s_j} - I)`. -/
noncomputable def pauliShadowWord {k : ℕ} (b : Fin k → PauliAxis) (s : Fin k → Bool) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun x y => ∏ j : Fin k, pauliShadow1 (b j) (s j) (x j) (y j)

/-- Trace of `pauliWord w * pauliShadowWord b s` factors as a product of real single-qubit
factors. -/
theorem trace_pauliWord_mul_pauliShadowWord {k : ℕ} (w : Fin k → PauliLabel)
    (b : Fin k → PauliAxis) (s : Fin k → Bool) :
    (pauliWord w * pauliShadowWord b s).trace =
      ((∏ j : Fin k, shadowPauliCoeffR (w j) (b j) (s j) : ℝ) : ℂ) := by
  have hprod :
      (pauliWord w * pauliShadowWord b s).trace =
        ∏ j : Fin k, (pauliMat (w j) * pauliShadow1 (b j) (s j)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [Matrix.mul_apply, pauliWord_apply, pauliShadowWord, Matrix.of_apply]
    calc
      (∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
          (∏ j : Fin k, pauliMat (w j) (x j) (y j)) *
            (∏ j : Fin k, pauliShadow1 (b j) (s j) (y j) (x j)))
          = ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
              ∏ j : Fin k, pauliMat (w j) (x j) (y j) * pauliShadow1 (b j) (s j) (y j) (x j) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.prod_mul_distrib]
      _ = ∑ xy : Fin k → Bool × Bool,
            ∏ j : Fin k,
              pauliMat (w j) (xy j).1 (xy j).2 * pauliShadow1 (b j) (s j) (xy j).2 (xy j).1 := by
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (prodArrowEquiv (Fin k) Bool Bool) _ _
              fun _ => rfl
      _ = ∏ j : Fin k, ∑ xy : Bool × Bool,
            pauliMat (w j) xy.1 xy.2 * pauliShadow1 (b j) (s j) xy.2 xy.1 :=
            (Fintype.prod_sum (fun j (xy : Bool × Bool) =>
              pauliMat (w j) xy.1 xy.2 * pauliShadow1 (b j) (s j) xy.2 xy.1)).symm
      _ = ∏ j : Fin k, (pauliMat (w j) * pauliShadow1 (b j) (s j)).trace := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Fintype.sum_prod_type]
            simp only [Matrix.trace, Matrix.diag_apply]
            refine Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_apply]
  rw [hprod]
  simp_rw [trace_pauliMat_mul_pauliShadow1, Complex.ofReal_prod]

/-- Born-rule probability of obtaining random Pauli basis `b` and outcome `s` on state `ρ`:
`p(b, s) = 3^{-k} Tr(P_{b,s} ρ)`. -/
noncomputable def pauliOutcomeProb {k : ℕ} (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (bs : (Fin k → PauliAxis) × (Fin k → Bool)) : ℝ :=
  ((3 : ℝ)⁻¹) ^ k * (pauliProjWord bs.1 bs.2 * ρ).trace.re

/-- `pauliOutcomeProb ρ bs` is nonnegative for any density matrix `ρ`. -/
theorem pauliOutcomeProb_nonneg {k : ℕ} {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (bs : (Fin k → PauliAxis) × (Fin k → Bool)) :
    0 ≤ pauliOutcomeProb ρ bs := by
  rw [pauliOutcomeProb, pauliProjWord_eq_pureState]
  exact mul_nonneg (by positivity) (trace_pureState_mul_density_re_nonneg hρ _)

/-- Sum of `pauliProjWord b s` over all bases `b` and outcomes `s` equals `3^k • 1`. -/
theorem sum_pauliProjWord (k : ℕ) :
    ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool), pauliProjWord bs.1 bs.2 =
      ((3 : ℂ) ^ k) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [pauliProjWord, Matrix.of_apply]
  have hfac :
      (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          ∏ j : Fin k, pauliProj (bs.1 j) (bs.2 j) (x j) (y j)) =
        ∏ j : Fin k, ∑ bs1 : PauliAxis × Bool, pauliProj bs1.1 bs1.2 (x j) (y j) := by
    calc
      (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          ∏ j : Fin k, pauliProj (bs.1 j) (bs.2 j) (x j) (y j))
          = ∑ f : Fin k → PauliAxis × Bool,
              ∏ j : Fin k, pauliProj (f j).1 (f j).2 (x j) (y j) :=
            Fintype.sum_equiv (prodArrowEquiv (Fin k) PauliAxis Bool) _ _
              fun _ => rfl
      _ = ∏ j : Fin k, ∑ bs1 : PauliAxis × Bool, pauliProj bs1.1 bs1.2 (x j) (y j) :=
            (Fintype.prod_sum (fun j (bs1 : PauliAxis × Bool) =>
              pauliProj bs1.1 bs1.2 (x j) (y j))).symm
  rw [hfac]
  have h1 : ∀ j : Fin k,
      (∑ bs1 : PauliAxis × Bool, pauliProj bs1.1 bs1.2 (x j) (y j)) =
        (3 : ℂ) * (if x j = y j then 1 else 0) := by
    intro j
    rw [Fintype.sum_prod_type]
    have hs : ∀ b : PauliAxis, (∑ s : Bool, pauliProj b s (x j) (y j)) =
        if x j = y j then 1 else 0 := by
      intro b
      have h := congrFun (congrFun (pauliProj_sum_bool b) (x j)) (y j)
      rw [Matrix.sum_apply, Matrix.one_apply] at h
      exact h
    simp_rw [hs, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card PauliAxis = 3 := rfl
    rw [hcard, nsmul_eq_mul]; norm_cast
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin k, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- The random Pauli measurement probabilities sum to `1`. -/
theorem pauliOutcomeProb_sum {k : ℕ} {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool), pauliOutcomeProb ρ bs = 1 := by
  simp_rw [pauliOutcomeProb, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.sum_mul, sum_pauliProjWord, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    hρ.trace_eq_one, smul_eq_mul, mul_one]
  have h3 : ((3 : ℂ) ^ k).re = (3 : ℝ) ^ k := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h3, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

/-- The random Pauli measurement `PMF` on `k` qubits for density matrix `ρ`. -/
noncomputable def pauliShadowPMF {k : ℕ} (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) :
    PMF ((Fin k → PauliAxis) × (Fin k → Bool)) :=
  PMF.ofFintype (fun bs => ENNReal.ofReal (pauliOutcomeProb ρ bs)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun bs _ => pauliOutcomeProb_nonneg hρ bs),
      pauliOutcomeProb_sum hρ, ENNReal.ofReal_one])

/-- Real-valued probability mass of `pauliShadowPMF`. -/
theorem pauliShadowPMF_toReal {k : ℕ} (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (bs : (Fin k → PauliAxis) × (Fin k → Bool)) :
    (pauliShadowPMF ρ hρ bs).toReal = pauliOutcomeProb ρ bs := by
  rw [pauliShadowPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (pauliOutcomeProb_nonneg hρ bs)]

/-- Single-shot random Pauli classical shadow estimator `Tr(M R_{b,s}).re`. -/
noncomputable def pauliShadowEstimate {k : ℕ} (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (bs : (Fin k → PauliAxis) × (Fin k → Bool)) : ℝ :=
  (M * pauliShadowWord bs.1 bs.2).trace.re

/-- Real Pauli coefficient `2^{-k} Tr(P_w M).re` of an operator `M` on `k` qubits. -/
noncomputable def pauliCoeff {k : ℕ} (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (w : Fin k → PauliLabel) : ℝ :=
  ((2 : ℝ)⁻¹) ^ k * (pauliWord w * M).trace.re

/-- Pauli expansion of a Hermitian `k`-qubit operator `M` with real coefficients `pauliCoeff M`. -/
theorem hermitian_eq_sum_pauliCoeff {k : ℕ} {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hM : M.IsHermitian) :
    M = ∑ w : Fin k → PauliLabel, (pauliCoeff M w : ℂ) • pauliWord w := by
  let b := pauliWordBasis k
  have hrepr : M = ∑ w : Fin k → PauliLabel, b.repr M w • pauliWord w := by
    simpa [b] using (b.sum_repr M).symm
  conv_lhs => rw [hrepr]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have htr : (pauliWord w * M).trace = b.repr M w * (2 : ℂ) ^ k := by
    conv_lhs => rw [hrepr]
    rw [Finset.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliWord_mul, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [Ne.symm hw']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have him : (pauliWord w * M).trace.im = 0 := by
    have hconj : star (pauliWord w * M).trace = (pauliWord w * M).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq,
        (pauliWord_isHermitian w).eq, Matrix.trace_mul_comm]
    have h1 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  have hreal : (pauliWord w * M).trace = ((pauliWord w * M).trace.re : ℂ) :=
    Complex.ext rfl (by simp [him])
  have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  apply mul_right_cancel₀ h2
  rw [← htr, hreal, pauliCoeff]
  push_cast
  rw [mul_assoc, mul_comm ((pauliWord w * M).trace.re : ℂ), ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

/-- Pauli expansion of the single-shot shadow estimator `pauliShadowEstimate M (b, s)`. -/
theorem pauliShadowEstimate_eq_sum {k : ℕ} {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hM : M.IsHermitian) (bs : (Fin k → PauliAxis) × (Fin k → Bool)) :
    pauliShadowEstimate M bs =
      ∑ w : Fin k → PauliLabel,
        pauliCoeff M w * ∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) := by
  rw [pauliShadowEstimate]
  conv_lhs => rw [hermitian_eq_sum_pauliCoeff hM]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul_pauliShadowWord,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Unbiasedness of random Pauli classical shadows**: for any Hermitian `M` and density matrix
`ρ` on `k` qubits, `E[pauliShadowEstimate M] = Tr(M ρ).re`. -/
theorem expect_pauliShadowEstimate {k : ℕ} {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hM : M.IsHermitian) :
    ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
        (pauliShadowPMF ρ hρ bs).toReal * pauliShadowEstimate M bs =
      (M * ρ).trace.re := by
  simp_rw [pauliShadowPMF_toReal, pauliOutcomeProb, pauliShadowEstimate_eq_sum hM]
  have hswap :
      (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          ((3 : ℝ)⁻¹) ^ k * (pauliProjWord bs.1 bs.2 * ρ).trace.re *
            ∑ w : Fin k → PauliLabel,
              pauliCoeff M w * ∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j)) =
        ∑ w : Fin k → PauliLabel, pauliCoeff M w *
          (((3 : ℂ)⁻¹ ^ k • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
              ((∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) •
                pauliProjWord bs.1 bs.2) * ρ).trace.re := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    have h3 : (((3 : ℂ)⁻¹ ^ k) * ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
        (((∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) •
          pauliProjWord bs.1 bs.2 * ρ).trace).re =
        ((3 : ℝ)⁻¹) ^ k * ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          (∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j)) *
            (pauliProjWord bs.1 bs.2 * ρ).trace.re := by
      have hcast : ((3 : ℂ)⁻¹ ^ k) = ((((3 : ℝ)⁻¹) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun bs _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [h3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bs _ => by ring
  rw [hswap]
  have hword : ∀ w : Fin k → PauliLabel,
      ((3 : ℂ)⁻¹ ^ k) • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          ((∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) •
            pauliProjWord bs.1 bs.2 =
        pauliWord w := by
    intro w
    ext x y
    rw [Matrix.smul_apply, Matrix.sum_apply, pauliWord_apply, smul_eq_mul]
    simp_rw [Matrix.smul_apply, smul_eq_mul, pauliProjWord, Matrix.of_apply, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    have hfac :
        (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
            ∏ j : Fin k, (shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) : ℂ) *
              pauliProj (bs.1 j) (bs.2 j) (x j) (y j)) =
          ∏ j : Fin k, ∑ bs1 : PauliAxis × Bool,
            (shadowPauliCoeffR (w j) bs1.1 bs1.2 : ℂ) * pauliProj bs1.1 bs1.2 (x j) (y j) := by
      calc
        (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
            ∏ j : Fin k, (shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) : ℂ) *
              pauliProj (bs.1 j) (bs.2 j) (x j) (y j))
            = ∑ f : Fin k → PauliAxis × Bool,
                ∏ j : Fin k, (shadowPauliCoeffR (w j) (f j).1 (f j).2 : ℂ) *
                  pauliProj (f j).1 (f j).2 (x j) (y j) :=
              Fintype.sum_equiv (prodArrowEquiv (Fin k) PauliAxis Bool) _ _
                fun _ => rfl
        _ = ∏ j : Fin k, ∑ bs1 : PauliAxis × Bool,
              (shadowPauliCoeffR (w j) bs1.1 bs1.2 : ℂ) * pauliProj bs1.1 bs1.2 (x j) (y j) :=
              (Fintype.prod_sum (fun j (bs1 : PauliAxis × Bool) =>
                (shadowPauliCoeffR (w j) bs1.1 bs1.2 : ℂ) *
                  pauliProj bs1.1 bs1.2 (x j) (y j))).symm
    rw [hfac, show (3 : ℂ)⁻¹ ^ k = ∏ _j : Fin k, (3 : ℂ)⁻¹ by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := congrFun (congrFun (pauliShadow1_unbiased (w j)) (x j)) (y j)
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h1
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [Fintype.sum_prod_type]
    exact h1
  simp_rw [hword]
  conv_rhs => rw [hermitian_eq_sum_pauliCoeff hM]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- The `t`-th unitary-Pauli channel operator `A_t(M)` (`t : Fin k → Fin 4`) decomposing the
random Pauli shadow second-moment operator as `S_k(M) = ∑_t A_t(M)^2`. -/
noncomputable def shadowChannelOp {k : ℕ} (t : Fin k → Fin 4)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  ∑ s : Fin k → Bool,
    ((∏ j : Fin k, shadowStepWeight (t j) (s j) : ℝ) : ℂ) •
      (pauliWord (fun j => shadowStepLabel (t j) (s j)) * M *
        pauliWord (fun j => shadowStepLabel (t j) (s j)))

/-- `shadowChannelOp t M` is Hermitian whenever `M` is Hermitian. -/
theorem shadowChannelOp_isHermitian {k : ℕ} (t : Fin k → Fin 4)
    {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hM : M.IsHermitian) :
    (shadowChannelOp t M).IsHermitian := by
  rw [Matrix.IsHermitian, shadowChannelOp, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (pauliWord_isHermitian _).eq, hM.eq, Matrix.mul_assoc]
  simp

/-- Each channel `shadowChannelOp t` is a contraction in operator norm:
`‖shadowChannelOp t M‖ ≤ ‖M‖`. -/
theorem opNorm_shadowChannelOp_le {k : ℕ} (t : Fin k → Fin 4)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    ‖shadowChannelOp t M‖ ≤ ‖M‖ := by
  have hunit_op : ∀ u : Fin k → PauliLabel,
      ‖pauliWord u * M * pauliWord u‖ ≤ ‖M‖ := by
    intro u
    have hPu_norm : ∀ v : EuclideanSpace ℂ (Fin k → Bool),
        ‖(pauliWord u).toEuclideanLin v‖ = ‖v‖ := by
      intro v
      have hinner : ⟪(pauliWord u).toEuclideanLin v, (pauliWord u).toEuclideanLin v⟫_ℂ =
          ⟪v, v⟫_ℂ := by
        have hadj : ⟪(pauliWord u).toEuclideanLin v, (pauliWord u).toEuclideanLin v⟫_ℂ =
            ⟪v, ((pauliWord u)ᴴ * pauliWord u).toEuclideanLin v⟫_ℂ := by
          rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right]
        rw [hadj, (pauliWord_isHermitian u).eq, pauliWord_mul_self, toEuclideanLin_one_apply]
      have hre := congrArg Complex.re hinner
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      nlinarith [norm_nonneg ((pauliWord u).toEuclideanLin v), norm_nonneg v]
    refine l2_opNorm_le_of_bound _ (norm_nonneg _) fun v => ?_
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hPu_norm]
    calc
      ‖M.toEuclideanLin ((pauliWord u).toEuclideanLin v)‖
          ≤ ‖M‖ * ‖(pauliWord u).toEuclideanLin v‖ := norm_toEuclideanLin_le _ _
      _ = ‖M‖ * ‖v‖ := by rw [hPu_norm]
  rw [shadowChannelOp]
  calc
    ‖∑ s : Fin k → Bool, ((∏ j : Fin k, shadowStepWeight (t j) (s j) : ℝ) : ℂ) •
        (pauliWord (fun j => shadowStepLabel (t j) (s j)) * M *
          pauliWord (fun j => shadowStepLabel (t j) (s j)))‖
        ≤ ∑ s : Fin k → Bool, ‖((∏ j : Fin k, shadowStepWeight (t j) (s j) : ℝ) : ℂ) •
            (pauliWord (fun j => shadowStepLabel (t j) (s j)) * M *
              pauliWord (fun j => shadowStepLabel (t j) (s j)))‖ := norm_sum_le _ _
    _ = ∑ s : Fin k → Bool, |∏ j : Fin k, shadowStepWeight (t j) (s j)| *
          ‖pauliWord (fun j => shadowStepLabel (t j) (s j)) * M *
            pauliWord (fun j => shadowStepLabel (t j) (s j))‖ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ s : Fin k → Bool, |∏ j : Fin k, shadowStepWeight (t j) (s j)| * ‖M‖ :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hunit_op _) (abs_nonneg _)
    _ = (∑ s : Fin k → Bool, ∏ j : Fin k, |shadowStepWeight (t j) (s j)|) * ‖M‖ := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.abs_prod _ _
    _ = (∏ j : Fin k, ∑ b : Bool, |shadowStepWeight (t j) b|) * ‖M‖ := by
          rw [Fintype.prod_sum]
    _ = ‖M‖ := by
          simp_rw [sum_abs_shadowStepWeight]
          simp

/-- Action of `shadowChannelOp t` on a `k`-qubit Pauli word `pauliWord w`. -/
theorem shadowChannelOp_pauliWord {k : ℕ} (t : Fin k → Fin 4) (w : Fin k → PauliLabel) :
    shadowChannelOp t (pauliWord w) =
      ((∏ j : Fin k, shadowChannelWeight (t j) (w j) : ℝ) : ℂ) • pauliWord w := by
  ext x y
  rw [shadowChannelOp, Matrix.sum_apply, Matrix.smul_apply, pauliWord_apply, smul_eq_mul,
    Complex.ofReal_prod]
  have hterm : ∀ s : Fin k → Bool,
      (pauliWord (fun j => shadowStepLabel (t j) (s j)) * pauliWord w *
        pauliWord (fun j => shadowStepLabel (t j) (s j))) x y =
        ∏ j : Fin k, (pauliMat (shadowStepLabel (t j) (s j)) * pauliMat (w j) *
          pauliMat (shadowStepLabel (t j) (s j))) (x j) (y j) := by
    intro s
    have hpw : ∀ u : Fin k → PauliLabel,
        pauliWord u = Matrix.of fun a b => ∏ j : Fin k, pauliMat (u j) (a j) (b j) :=
      fun u => by ext a b; rw [pauliWord_apply, Matrix.of_apply]
    rw [hpw, hpw w, tensorMatrix_mul, tensorMatrix_mul, Matrix.of_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, hterm, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (fun j b =>
    (shadowStepWeight (t j) b : ℂ) * (pauliMat (shadowStepLabel (t j) b) * pauliMat (w j) *
      pauliMat (shadowStepLabel (t j) b)) (x j) (y j))).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := congrFun (congrFun (shadowStep_pauliMat (t j) (w j)) (x j)) (y j)
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
  simpa [Matrix.smul_apply, smul_eq_mul] using h1

/-- Linearity of `shadowChannelOp t` on Hermitian Pauli expansions. -/
theorem shadowChannelOp_hermitian {k : ℕ} (t : Fin k → Fin 4)
    {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hM : M.IsHermitian) :
    shadowChannelOp t M =
      ∑ w : Fin k → PauliLabel,
        ((pauliCoeff M w * ∏ j : Fin k, shadowChannelWeight (t j) (w j) : ℝ) : ℂ) •
          pauliWord w := by
  conv_lhs => rw [hermitian_eq_sum_pauliCoeff hM]
  have hadd : ∀ (f : (Fin k → PauliLabel) → Matrix (Fin k → Bool) (Fin k → Bool) ℂ),
      shadowChannelOp t (∑ w : Fin k → PauliLabel, f w) =
        ∑ w : Fin k → PauliLabel, shadowChannelOp t (f w) := by
    intro f
    simp only [shadowChannelOp, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hsmul : ∀ (c : ℂ) (N : Matrix (Fin k → Bool) (Fin k → Bool) ℂ),
      shadowChannelOp t (c • N) = c • shadowChannelOp t N := by
    intro c N
    simp only [shadowChannelOp, Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c, Finset.smul_sum]
  rw [hadd]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hsmul, shadowChannelOp_pauliWord, smul_smul]
  congr 1; push_cast; rfl

/-- Exact operator-algebraic second-moment identity on `k` qubits:
`3^{-k} ∑_{b,s} (Tr(M R_{b,s}).re)^2 P_{b,s} = ∑_{t : Fin k → Fin 4} A_t(M)^2`. -/
theorem second_moment_matrix_eq_sum_sq {k : ℕ} {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hM : M.IsHermitian) :
    ((3 : ℂ)⁻¹ ^ k) • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
        ((pauliShadowEstimate M bs ^ 2 : ℝ) : ℂ) • pauliProjWord bs.1 bs.2 =
      ∑ t : Fin k → Fin 4, shadowChannelOp t M * shadowChannelOp t M := by
  have hLHS :
      ((3 : ℂ)⁻¹ ^ k) • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          ((pauliShadowEstimate M bs ^ 2 : ℝ) : ℂ) • pauliProjWord bs.1 bs.2 =
        ∑ w : Fin k → PauliLabel, ∑ w' : Fin k → PauliLabel,
          ((pauliCoeff M w * pauliCoeff M w' : ℝ) : ℂ) •
            (((3 : ℂ)⁻¹ ^ k) • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
              ((∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) *
                  shadowPauliCoeffR (w' j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) •
                pauliProjWord bs.1 bs.2) := by
    have hsq : ∀ bs : (Fin k → PauliAxis) × (Fin k → Bool),
        ((pauliShadowEstimate M bs ^ 2 : ℝ) : ℂ) • pauliProjWord bs.1 bs.2 =
          ∑ w : Fin k → PauliLabel, ∑ w' : Fin k → PauliLabel,
            ((pauliCoeff M w * pauliCoeff M w' : ℝ) : ℂ) •
              (((∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) *
                  shadowPauliCoeffR (w' j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) •
                pauliProjWord bs.1 bs.2) := by
      intro bs
      rw [pauliShadowEstimate_eq_sum hM bs, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, Finset.prod_mul_distrib]
      congr 1; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    refine Finset.sum_congr rfl fun bs _ => by rw [smul_comm]
  have hpair : ∀ w w' : Fin k → PauliLabel,
      ((3 : ℂ)⁻¹ ^ k) • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          ((∏ j : Fin k, shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) *
              shadowPauliCoeffR (w' j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) •
            pauliProjWord bs.1 bs.2 =
        ((∑ t : Fin k → Fin 4,
            (∏ j : Fin k, shadowChannelWeight (t j) (w j)) *
            (∏ j : Fin k, shadowChannelWeight (t j) (w' j)) : ℝ) : ℂ) •
          (pauliWord w * pauliWord w') := by
    intro w w'
    have hprod_t :
        (∑ t : Fin k → Fin 4,
            (∏ j : Fin k, shadowChannelWeight (t j) (w j)) *
            (∏ j : Fin k, shadowChannelWeight (t j) (w' j))) =
          ∏ j : Fin k, ∑ t1 : Fin 4,
            shadowChannelWeight t1 (w j) * shadowChannelWeight t1 (w' j) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun j t1 =>
        shadowChannelWeight t1 (w j) * shadowChannelWeight t1 (w' j))).symm
    rw [hprod_t]
    ext x y
    have hpw : ∀ u : Fin k → PauliLabel,
        pauliWord u = Matrix.of fun a b => ∏ j : Fin k, pauliMat (u j) (a j) (b j) :=
      fun u => by ext a b; rw [pauliWord_apply, Matrix.of_apply]
    rw [hpw w, hpw w', tensorMatrix_mul]
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, smul_eq_mul, Complex.ofReal_prod]
    simp_rw [Matrix.smul_apply, smul_eq_mul, pauliProjWord, Matrix.of_apply, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    have hfac :
        (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
            ∏ j : Fin k, ((shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) *
                shadowPauliCoeffR (w' j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) *
              pauliProj (bs.1 j) (bs.2 j) (x j) (y j)) =
          ∏ j : Fin k, ∑ bs1 : PauliAxis × Bool,
            ((shadowPauliCoeffR (w j) bs1.1 bs1.2 *
                shadowPauliCoeffR (w' j) bs1.1 bs1.2 : ℝ) : ℂ) *
              pauliProj bs1.1 bs1.2 (x j) (y j) := by
      calc
        (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
            ∏ j : Fin k, ((shadowPauliCoeffR (w j) (bs.1 j) (bs.2 j) *
                shadowPauliCoeffR (w' j) (bs.1 j) (bs.2 j) : ℝ) : ℂ) *
              pauliProj (bs.1 j) (bs.2 j) (x j) (y j))
            = ∑ f : Fin k → PauliAxis × Bool,
                ∏ j : Fin k, ((shadowPauliCoeffR (w j) (f j).1 (f j).2 *
                    shadowPauliCoeffR (w' j) (f j).1 (f j).2 : ℝ) : ℂ) *
                  pauliProj (f j).1 (f j).2 (x j) (y j) :=
              Fintype.sum_equiv (prodArrowEquiv (Fin k) PauliAxis Bool) _ _
                fun _ => rfl
        _ = ∏ j : Fin k, ∑ bs1 : PauliAxis × Bool,
              ((shadowPauliCoeffR (w j) bs1.1 bs1.2 *
                  shadowPauliCoeffR (w' j) bs1.1 bs1.2 : ℝ) : ℂ) *
                pauliProj bs1.1 bs1.2 (x j) (y j) :=
              (Fintype.prod_sum (fun j (bs1 : PauliAxis × Bool) =>
                ((shadowPauliCoeffR (w j) bs1.1 bs1.2 *
                    shadowPauliCoeffR (w' j) bs1.1 bs1.2 : ℝ) : ℂ) *
                  pauliProj bs1.1 bs1.2 (x j) (y j))).symm
    rw [hfac, show (3 : ℂ)⁻¹ ^ k = ∏ _j : Fin k, (3 : ℂ)⁻¹ by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := congrFun (congrFun (pauliShadow1_second_moment (w j) (w' j)) (x j)) (y j)
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, smul_eq_mul] at h1
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [Fintype.sum_prod_type]
    exact h1
  rw [hLHS]
  simp_rw [hpair, shadowChannelOp_hermitian _ hM, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  push_cast; ring

/-- **Unconditional Random Pauli Classical Shadow Variance Bound**: for any `k`-qubit density
matrix `ρ` and Hermitian observable `M`, `Var_ρ(Tr(M R)) ≤ 4^k · ‖M‖²`. -/
theorem variance_pauliShadowEstimate_le {k : ℕ} {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hM : M.IsHermitian) :
    ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
        (pauliShadowPMF ρ hρ bs).toReal *
          (pauliShadowEstimate M bs - (M * ρ).trace.re) ^ 2 ≤
      (4 : ℝ) ^ k * ‖M‖ ^ 2 := by
  set μ := (M * ρ).trace.re
  have hvar_le :
      (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs - μ) ^ 2) ≤
        ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs) ^ 2 := by
    have hexpand :
        (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
            (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs - μ) ^ 2) =
          (∑ bs, (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs) ^ 2) - μ ^ 2 := by
      have h1 : ∀ bs, (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs - μ) ^ 2 =
          (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs) ^ 2 -
            2 * μ * ((pauliShadowPMF ρ hρ bs).toReal * pauliShadowEstimate M bs) +
            μ ^ 2 * (pauliShadowPMF ρ hρ bs).toReal := fun bs => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [expect_pauliShadowEstimate hρ hM]
      have hsum1 : ∑ bs, (pauliShadowPMF ρ hρ bs).toReal = 1 := by
        simp_rw [pauliShadowPMF_toReal]
        exact pauliOutcomeProb_sum hρ
      rw [hsum1]; ring
    rw [hexpand]
    nlinarith [sq_nonneg μ]
  refine hvar_le.trans ?_
  have hm2 :
      (∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
          (pauliShadowPMF ρ hρ bs).toReal * (pauliShadowEstimate M bs) ^ 2) =
        (((3 : ℂ)⁻¹ ^ k • ∑ bs : (Fin k → PauliAxis) × (Fin k → Bool),
            ((pauliShadowEstimate M bs ^ 2 : ℝ) : ℂ) • pauliProjWord bs.1 bs.2) * ρ).trace.re := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    have hcast : ((3 : ℂ)⁻¹ ^ k) = ((((3 : ℝ)⁻¹) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bs _ => ?_
    rw [pauliShadowPMF_toReal, pauliOutcomeProb, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    ring
  rw [hm2, second_moment_matrix_eq_sum_sq hM, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  calc
    (∑ t : Fin k → Fin 4, (shadowChannelOp t M * shadowChannelOp t M * ρ).trace.re)
        ≤ ∑ t : Fin k → Fin 4, ‖shadowChannelOp t M‖ ^ 2 :=
          Finset.sum_le_sum fun t _ =>
            trace_sq_mul_density_le hρ (shadowChannelOp_isHermitian t hM)
    _ ≤ ∑ _t : Fin k → Fin 4, ‖M‖ ^ 2 :=
          Finset.sum_le_sum fun t _ =>
            pow_le_pow_left₀ (norm_nonneg _) (opNorm_shadowChannelOp_le t M) 2
    _ = (4 : ℝ) ^ k * ‖M‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl

end RandomPauliShadows

section MedianOfMeans

/-- Median of a finite family `x : Fin R → ℝ`, defined as the `⌊R / 2⌋`-th order statistic of
`List.ofFn x` sorted by `≤`. -/
noncomputable def medianOfFin {R : ℕ} (x : Fin R → ℝ) : ℝ :=
  ((List.ofFn x).insertionSort (· ≤ ·)).getD (R / 2) 0

private theorem list_countP_ofFn {R : ℕ} (x : Fin R → ℝ) (p : ℝ → Bool) :
    (List.ofFn x).countP p = (Finset.univ.filter fun r : Fin R => p (x r) = true).card := by
  induction R with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.univ_succ, Finset.filter_cons]
    by_cases h0 : p (x 0) = true
    · simp [h0, Finset.filter_map]
    · simp [h0, Finset.filter_map]

private theorem list_countP_eq_card_fin {s : List ℝ} (p : ℝ → Bool) :
    s.countP p = (Finset.univ.filter fun i : Fin s.length => p s[i.1] = true).card := by
  have hof : s = List.ofFn (fun i : Fin s.length => s[i.1]) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  conv_lhs => rw [hof]
  exact list_countP_ofFn (fun i : Fin s.length => s[i.1]) p

/-- If the median of `R ≥ 1` real numbers deviates from `μ` by at least `ε`, then at least `R / 2`
of the numbers deviate from `μ` by at least `ε`. -/
theorem half_le_bad_count_of_median_ge {R : ℕ} (hR : 1 ≤ R) (x : Fin R → ℝ) (μ ε : ℝ)
    (hdev : ε ≤ |medianOfFin x - μ|) :
    (R : ℝ) / 2 ≤ ∑ r : Fin R, if ε ≤ |x r - μ| then (1 : ℝ) else 0 := by
  classical
  let s := (List.ofFn x).insertionSort (· ≤ ·)
  have hlen : s.length = R := by simp [s]
  have hperm : s.Perm (List.ofFn x) := List.perm_insertionSort (· ≤ ·) (List.ofFn x)
  have hsort : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) (List.ofFn x)
  have hmid_lt : R / 2 < s.length := by omega
  have hmed : medianOfFin x = s[R / 2]'hmid_lt := by
    rw [medianOfFin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt]
    rfl
  let p : ℝ → Bool := fun v => decide (ε ≤ |v - μ|)
  have hcount :
      (Finset.univ.filter fun r : Fin R => ε ≤ |x r - μ|).card =
        (Finset.univ.filter fun i : Fin s.length => ε ≤ |s[i.1] - μ|).card := by
    have h1 :
        (Finset.univ.filter fun r : Fin R => ε ≤ |x r - μ|).card = (List.ofFn x).countP p := by
      rw [list_countP_ofFn]; simp [p]
    have h2 :
        (Finset.univ.filter fun i : Fin s.length => ε ≤ |s[i.1] - μ|).card = s.countP p := by
      rw [list_countP_eq_card_fin]; simp [p]
    rw [h1, h2, hperm.countP_eq]
  have hsum_eq :
      (∑ r : Fin R, if ε ≤ |x r - μ| then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun r : Fin R => ε ≤ |x r - μ|).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq, hcount]
  have hmono : ∀ i j : Fin s.length, i.1 ≤ j.1 → s[i.1] ≤ s[j.1] := by
    intro i j hij
    rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq
      subst this; exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i.1 j.1 i.2 j.2 hlt
  have hnat : R ≤ 2 * (Finset.univ.filter fun i : Fin s.length => ε ≤ |s[i.1] - μ|).card := by
    rw [hmed, le_abs] at hdev
    rcases hdev with hhi | hlo
    · have hsub : (Finset.univ.filter fun i : Fin s.length => R / 2 ≤ i.1) ⊆
          (Finset.univ.filter fun i : Fin s.length => ε ≤ |s[i.1] - μ|) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hle := hmono ⟨R / 2, hmid_lt⟩ i hi
        rw [le_abs]; left; linarith
      have hcard_ge :
          R - R / 2 ≤ (Finset.univ.filter fun i : Fin s.length => R / 2 ≤ i.1).card := by
        refine le_of_eq ?_
        symm
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (R - R / 2))))
          (fun i hi => ⟨i.1 - R / 2, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            have hv : i₁.1 - R / 2 = i₂.1 - R / 2 := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun k _ => ⟨⟨R / 2 + k.1, by omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by simp)⟩)).trans (by simp)
      have hle2 := Finset.card_le_card hsub
      omega
    · have hsub : (Finset.univ.filter fun i : Fin s.length => i.1 ≤ R / 2) ⊆
          (Finset.univ.filter fun i : Fin s.length => ε ≤ |s[i.1] - μ|) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hle := hmono i ⟨R / 2, hmid_lt⟩ hi
        rw [le_abs]; right; linarith
      have hcard_ge :
          R / 2 + 1 ≤ (Finset.univ.filter fun i : Fin s.length => i.1 ≤ R / 2).card := by
        refine le_of_eq ?_
        symm
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (R / 2 + 1))))
          (fun i hi => ⟨i.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => by
            have hv : i₁.1 = i₂.1 := congrArg (Fin.val (n := R / 2 + 1)) h
            exact Fin.ext hv)
          (fun k _ => ⟨⟨k.1, by omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext rfl⟩)).trans (by simp)
      have hle2 := Finset.card_le_card hsub
      omega
  have hreal : (R : ℝ) ≤
      2 * ((Finset.univ.filter fun i : Fin s.length => ε ≤ |s[i.1] - μ|).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Independence of two distinct coordinates in a product `PMF`:
`E[g₁(ω i₁) * g₂(ω i₂)] = E[g₁(ω i₁)] * E[g₂(ω i₂)]` for `i₁ ≠ i₂`. -/
theorem sum_pi_mul_pair_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (g₁ : α i₁ → ℝ) (g₂ : α i₂ → ℝ) :
    ∑ ω : ∀ i, α i, (pi p ω).toReal * (g₁ (ω i₁) * g₂ (ω i₂)) =
      (∑ a : α i₁, (p i₁ a).toReal * g₁ a) * (∑ b : α i₂, (p i₂ b).toReal * g₂ b) := by
  have hbind := pi_bind_update p i₁
  conv_lhs => rw [← hbind]
  rw [sum_bind_mul]
  have hinner : ∀ a : α i₁,
      (∑ ω : ∀ i, α i, (pi (Function.update p i₁ (PMF.pure a)) ω).toReal *
          (g₁ (ω i₁) * g₂ (ω i₂))) =
        g₁ a * ∑ b : α i₂, (p i₂ b).toReal * g₂ b := by
    intro a
    have hconst : ∀ ω : ∀ i, α i,
        (pi (Function.update p i₁ (PMF.pure a)) ω).toReal * (g₁ (ω i₁) * g₂ (ω i₂)) =
          (pi (Function.update p i₁ (PMF.pure a)) ω).toReal * (g₁ a * g₂ (ω i₂)) := by
      intro ω
      by_cases hω : ω i₁ = a
      · rw [hω]
      · have hzero : pi (Function.update p i₁ (PMF.pure a)) ω = 0 := by
          rw [pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
          simp [Function.update_self, PMF.pure_apply, hω]
        simp [hzero]
    simp_rw [hconst, ← mul_assoc, mul_comm _ (g₁ a), mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [sum_pi_mul_eval (Function.update p i₁ (PMF.pure a)) i₂ g₂]
    simp [Function.update_of_ne hne.symm]
  simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]

/-- Chebyshev inequality for the empirical average of `K ≥ 1` i.i.d. samples from any finite `PMF`:
`P(|(∑_j f(ω_j))/K - μ| ≥ ε) ≤ V / (K ε²)`. -/
theorem chebyshev_pi_avg {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {K : ℕ} (hK : 1 ≤ K) {V ε : ℝ} (hε : 0 < ε)
    (hvar : ∑ a : α, (p a).toReal * (f a - ∑ b : α, (p b).toReal * f b) ^ 2 ≤ V) :
    ((pi fun _ : Fin K => p).toOuterMeasure
        {ω | ε ≤ |(∑ j : Fin K, f (ω j)) / K - ∑ b : α, (p b).toReal * f b|}).toReal ≤
      V / ((K : ℝ) * ε ^ 2) := by
  classical
  set μ := ∑ b : α, (p b).toReal * f b
  set pK := pi fun _ : Fin K => p
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmean0 : ∑ a : α, (p a).toReal * (f a - μ) = 0 := by
    have hsum1 : ∑ a : α, (p a).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, μ, sub_self]
  have hvarK :
      ∑ ω : Fin K → α, (pK ω).toReal * ((∑ j : Fin K, f (ω j)) / K - μ) ^ 2 =
        (∑ a : α, (p a).toReal * (f a - μ) ^ 2) / K := by
    have hdiff : ∀ ω : Fin K → α,
        ((∑ j : Fin K, f (ω j)) / K - μ) ^ 2 =
          ((K : ℝ) ^ 2)⁻¹ * ∑ j₁ : Fin K, ∑ j₂ : Fin K, (f (ω j₁) - μ) * (f (ω j₂) - μ) := by
      intro ω
      have h1 : (∑ j : Fin K, f (ω j)) / K - μ = (∑ j : Fin K, (f (ω j) - μ)) / K := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hKpos)]
      rw [h1, div_pow, div_eq_inv_mul]
      congr 1
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hdiff, ← mul_assoc, mul_comm _ (((K : ℝ) ^ 2)⁻¹), mul_assoc]
    rw [← Finset.mul_sum]
    have hsum :
        (∑ ω : Fin K → α, (pK ω).toReal *
          ∑ j₁ : Fin K, ∑ j₂ : Fin K, (f (ω j₁) - μ) * (f (ω j₂) - μ)) =
          (K : ℝ) * ∑ a : α, (p a).toReal * (f a - μ) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j₁ : Fin K,
          (∑ ω : Fin K → α, ∑ j₂ : Fin K, (pK ω).toReal * ((f (ω j₁) - μ) * (f (ω j₂) - μ))) =
            ∑ a : α, (p a).toReal * (f a - μ) ^ 2 := by
        intro j₁
        rw [Finset.sum_comm, Finset.sum_eq_single j₁]
        · simp_rw [← sq]
          exact sum_pi_mul_eval (fun _ : Fin K => p) j₁ (fun a => (f a - μ) ^ 2)
        · intro j₂ _ hj₂
          rw [sum_pi_mul_pair_ne (fun _ : Fin K => p) (Ne.symm hj₂) (fun a => f a - μ)
            (fun a => f a - μ), hmean0, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [hsum]
    field_simp
  have hmarkov :
      ε ^ 2 * (pK.toOuterMeasure {ω | ε ≤ |(∑ j : Fin K, f (ω j)) / K - μ|}).toReal ≤
        ∑ ω : Fin K → α, (pK ω).toReal * ((∑ j : Fin K, f (ω j)) / K - μ) ^ 2 := by
    rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hp_nn : 0 ≤ (pK ω).toReal := ENNReal.toReal_nonneg
    by_cases hω : ω ∈ {ω | ε ≤ |(∑ j : Fin K, f (ω j)) / K - μ|}
    · have hle : ε ≤ |(∑ j : Fin K, f (ω j)) / K - μ| := hω
      simp only [hω, ↓reduceIte, mul_one]
      rw [mul_comm (ε ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ hp_nn
      calc
        ε ^ 2 ≤ |(∑ j : Fin K, f (ω j)) / K - μ| ^ 2 := pow_le_pow_left₀ (le_of_lt hε) hle 2
        _ = ((∑ j : Fin K, f (ω j)) / K - μ) ^ 2 := sq_abs _
    · simp only [hω, ↓reduceIte, mul_zero]
      exact mul_nonneg hp_nn (sq_nonneg _)
  rw [hvarK] at hmarkov
  have hden : 0 < (K : ℝ) * ε ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have h1 : ε ^ 2 * (pK.toOuterMeasure {ω | ε ≤ |(∑ j : Fin K, f (ω j)) / K - μ|}).toReal ≤
      V / K := hmarkov.trans (div_le_div_of_nonneg_right hvar (le_of_lt hKpos))
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hKpos)
  rw [mul_div_cancel₀ _ (ne_of_gt hKpos)] at h2
  linarith

/-- **Median-of-means concentration**: For any finite `PMF α`, real estimator `f : α → ℝ` with
variance `≤ V`, batch size `K ≥ 1` satisfying `4 V ≤ K ε²`, and number of batches `R ≥ 1`
satisfying `8 log(1 / δ) ≤ R`, the median of `R` independent batch means of size `K` deviates
from `E[f]` by at least `ε` with probability at most `δ`. -/
theorem medianOfMeans_fail_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {V ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hvar : ∑ a : α, (p a).toReal * (f a - ∑ b : α, (p b).toReal * f b) ^ 2 ≤ V)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hK_bound : 4 * V ≤ (K : ℝ) * ε ^ 2)
    (hR_bound : 8 * Real.log (1 / δ) ≤ (R : ℝ)) :
    ((pi fun _ : Fin R => pi fun _ : Fin K => p).toOuterMeasure
        {ω | ε ≤ |medianOfFin (fun r => (∑ j : Fin K, f (ω r j)) / K) -
            ∑ b : α, (p b).toReal * f b|}).toReal ≤ δ := by
  classical
  set μ := ∑ b : α, (p b).toReal * f b
  set pK := pi fun _ : Fin K => p
  set pRK := pi fun _ : Fin R => pK
  let score : Fin R → (Fin K → α) → ℝ := fun _ batch =>
    if ε ≤ |(∑ j : Fin K, f (batch j)) / K - μ| then 1 else 0
  have hbatch_fail : ∀ r : Fin R,
      (∑ batch : Fin K → α, (pK batch).toReal * score r batch) ≤ 1 / 4 := by
    intro r
    have hmean_eq :
        (∑ batch : Fin K → α, (pK batch).toReal * score r batch) =
          (pK.toOuterMeasure {batch | ε ≤ |(∑ j : Fin K, f (batch j)) / K - μ|}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
    rw [hmean_eq]
    have hcheb := chebyshev_pi_avg p f hK hε hvar
    refine hcheb.trans ?_
    have hden : 0 < (K : ℝ) * ε ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  have hsub :
      {ω : Fin R → Fin K → α |
        ε ≤ |medianOfFin (fun r => (∑ j : Fin K, f (ω r j)) / K) - μ|} ⊆
      {ω : Fin R → Fin K → α |
        (∑ r : Fin R, ∑ batch : Fin K → α, (pK batch).toReal * score r batch) +
          (Fintype.card (Fin R) : ℝ) * (1 / 4 : ℝ) ≤ ∑ r : Fin R, score r (ω r)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hhalf := half_le_bad_count_of_median_ge hR (fun r => (∑ j : Fin K, f (ω r j)) / K) μ ε hω
    have hsum_mean :
        (∑ r : Fin R, ∑ batch : Fin K → α, (pK batch).toReal * score r batch) ≤
          (R : ℝ) * (1 / 4 : ℝ) := by
      calc
        (∑ r : Fin R, ∑ batch : Fin K → α, (pK batch).toReal * score r batch)
            ≤ ∑ _r : Fin R, (1 / 4 : ℝ) := Finset.sum_le_sum fun r _ => hbatch_fail r
        _ = (R : ℝ) * (1 / 4 : ℝ) := by simp
    simp only [Fintype.card_fin]
    linarith
  have hmono :
      (pRK.toOuterMeasure
          {ω | ε ≤ |medianOfFin (fun r => (∑ j : Fin K, f (ω r j)) / K) - μ|}).toReal ≤
        (pRK.toOuterMeasure
          {ω | (∑ r : Fin R, ∑ batch : Fin K → α, (pK batch).toReal * score r batch) +
            (Fintype.card (Fin R) : ℝ) * (1 / 4 : ℝ) ≤ ∑ r : Fin R, score r (ω r)}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top pRK _) (pRK.toOuterMeasure.mono hsub)
  have hhoeff := pi_sum_ge_mean_add_card_mul (fun _ : Fin R => pK) score
    (fun r batch _ => by dsimp only [score]; split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine hmono.trans (hhoeff.trans ?_)
  have hexp : -2 * (Fintype.card (Fin R) : ℝ) * (1 / 4 : ℝ) ^ 2 ≤ Real.log δ := by
    simp only [Fintype.card_fin]
    have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    linarith
  calc
    Real.exp (-2 * (Fintype.card (Fin R) : ℝ) * (1 / 4 : ℝ) ^ 2)
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp
    _ = δ := Real.exp_log hδ

end MedianOfMeans

section Theorem3EquivariantDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem trace_reindex_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private theorem reindex_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

/-- Canonical equivalence reindexing `((Fin r₁ → Bool) × (Fin r₂ → Bool))` as
`Fin (r₁ + r₂) → Bool`. -/
def lqBitEquiv (r₁ r₂ : ℕ) : ((Fin r₁ → Bool) × (Fin r₂ → Bool)) ≃ (Fin (r₁ + r₂) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin r₁) (Fin r₂) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

/-- Reduced state `ρ̃` reindexed onto `S.rIrrep + S.rInternal` qubits. -/
noncomputable def SymmetryTransformOperator.reducedStateQubits
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) (ρ : Matrix V V ℂ) :
    Matrix (Fin (S.rIrrep + S.rInternal) → Bool) (Fin (S.rIrrep + S.rInternal) → Bool) ℂ :=
  Matrix.reindex (lqBitEquiv S.rIrrep S.rInternal) (lqBitEquiv S.rIrrep S.rInternal)
    (S.reducedState ρ)

/-- Heisenberg-evolved block operator `M_{p_0}` reindexed onto `S.rIrrep + S.rInternal` qubits. -/
noncomputable def SymmetryTransformOperator.heisenbergOpQubits
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) (O U : X) :
    Matrix (Fin (S.rIrrep + S.rInternal) → Bool) (Fin (S.rIrrep + S.rInternal) → Bool) ℂ :=
  Matrix.reindex (lqBitEquiv S.rIrrep S.rInternal) (lqBitEquiv S.rIrrep S.rInternal)
    (S.heisenbergOp O U)

private theorem isDensityMatrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.reindex_apply] using hρ.posSemidef.submatrix e.symm
  · rw [trace_reindex_eq, hρ.trace_eq_one]

/-- `S.reducedStateQubits ρ` is a density matrix whenever `ρ` is a density matrix. -/
theorem SymmetryTransformOperator.reducedStateQubits_isDensityMatrix
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (S.reducedStateQubits ρ) :=
  isDensityMatrix_reindex (lqBitEquiv S.rIrrep S.rInternal) (S.reducedState_isDensityMatrix hρ)

/-- `S.heisenbergOpQubits O U` is Hermitian whenever `O` is Hermitian. -/
theorem SymmetryTransformOperator.heisenbergOpQubits_isHermitian
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) {O U : X} (hO : (O : Matrix V V ℂ).IsHermitian) :
    (S.heisenbergOpQubits O U).IsHermitian := by
  rw [Matrix.IsHermitian, SymmetryTransformOperator.heisenbergOpQubits,
    Matrix.conjTranspose_reindex, (S.heisenbergOp_isHermitian hO).eq]

private theorem opNorm_reindex_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_bound _ (norm_nonneg _) fun v => ?_
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v.ofLp (e i))
  have hu : ‖u‖ = ‖v‖ := by
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hAv : ‖(Matrix.reindex e e A).toEuclideanLin v‖ = ‖A.toEuclideanLin u‖ := by
    have hsq : ‖(Matrix.reindex e e A).toEuclideanLin v‖ ^ 2 = ‖A.toEuclideanLin u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e.symm _ _ fun k => ?_
      congr 2
      change ((Matrix.reindex e e A) *ᵥ v.ofLp) k = (A *ᵥ u.ofLp) (e.symm k)
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      exact Fintype.sum_equiv e.symm _ _ fun k' => by simp [u, Matrix.reindex_apply]
    nlinarith [norm_nonneg ((Matrix.reindex e e A).toEuclideanLin v),
      norm_nonneg (A.toEuclideanLin u)]
  rw [hAv, ← hu]
  exact norm_toEuclideanLin_le A u

/-- Random Pauli classical shadow measurement `PMF` on the `(λ, q)` register produced by
`V_{STO}`. -/
noncomputable def stoPauliShadowPMF {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    (ρ : Matrix V V ℂ) (hρ : IsDensityMatrix ρ) :
    PMF ((Fin (S.rIrrep + S.rInternal) → PauliAxis) × (Fin (S.rIrrep + S.rInternal) → Bool)) :=
  pauliShadowPMF (S.reducedStateQubits ρ) (S.reducedStateQubits_isDensityMatrix hρ)

/-- Single-shot random Pauli shadow estimator for `ℓ(ρ) = Tr(O U ρ Uᴴ)` via `V_{STO}`. -/
noncomputable def stoPauliShadowEstimate {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (O U : X)
    (bs : (Fin (S.rIrrep + S.rInternal) → PauliAxis) ×
      (Fin (S.rIrrep + S.rInternal) → Bool)) : ℝ :=
  pauliShadowEstimate (S.heisenbergOpQubits O U) bs

/-- Exact unbiasedness of `stoPauliShadowEstimate`:
mean equals `(equivariantExpectation O U ρ).re`. -/
theorem expect_stoPauliShadowEstimate {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) {O U : X}
    (hO : (O : Matrix V V ℂ).IsHermitian) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ bs, (stoPauliShadowPMF S ρ hρ bs).toReal * stoPauliShadowEstimate S O U bs =
      (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re := by
  simp only [stoPauliShadowPMF, stoPauliShadowEstimate]
  rw [expect_pauliShadowEstimate (S.reducedStateQubits_isDensityMatrix hρ)
    (S.heisenbergOpQubits_isHermitian hO)]
  rw [equivariantExpectation_eq_heisenberg_trace S O U ρ,
    SymmetryTransformOperator.heisenbergOpQubits, SymmetryTransformOperator.reducedStateQubits,
    ← reindex_mul_eq, trace_reindex_eq]

/-- Variance bound for `stoPauliShadowEstimate` in terms of `4^(rIrrep + rInternal) ‖O‖²`. -/
theorem variance_stoPauliShadowEstimate_le {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) {O U : X}
    (hO : (O : Matrix V V ℂ).IsHermitian) (hU : (U : Matrix V V ℂ) ∈ Matrix.unitaryGroup V ℂ)
    {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ bs, (stoPauliShadowPMF S ρ hρ bs).toReal *
        (stoPauliShadowEstimate S O U bs -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re) ^ 2 ≤
      (4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖(O : Matrix V V ℂ)‖ ^ 2 := by
  have htr : (S.heisenbergOpQubits O U * S.reducedStateQubits ρ).trace.re =
      (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re := by
    rw [equivariantExpectation_eq_heisenberg_trace S O U ρ,
      SymmetryTransformOperator.heisenbergOpQubits, SymmetryTransformOperator.reducedStateQubits,
      ← reindex_mul_eq, trace_reindex_eq]
  rw [← htr]
  simp only [stoPauliShadowPMF, stoPauliShadowEstimate]
  refine (variance_pauliShadowEstimate_le (S.reducedStateQubits_isDensityMatrix hρ)
    (S.heisenbergOpQubits_isHermitian hO)).trans ?_
  gcongr
  exact (opNorm_reindex_le (lqBitEquiv S.rIrrep S.rInternal) (S.heisenbergOp O U)).trans
    (S.opNorm_heisenbergOp_le hU)

/-- **Theorem 3 (`thm:sym_dyn`, `main.tex:171-208`)**: Simulating equivariant dynamics via
classical shadows on the `(λ, q)` register of a symmetry transform operator `V_{STO}`.

For any Hermitian observable `O ∈ X` (in particular any projective measurement), unitary `U ∈ X`,
input density matrix `ρ`, compact symmetry transform `S` (`2^rIrrep ≤ 2 n_λ`,
`2^rInternal ≤ 2 n_q`), accuracy `ε > 0`, and failure probability `0 < δ ≤ 1`:
1. `ℓ(ρ) = Tr(O U ρ Uᴴ) = Tr(M_{p_0} ρ̃)` is real and coincides with the reduced-state trace.
2. With `K = max 1 ⌈64 ‖O‖² n_λ² n_q² / ε²⌉₊` and `R = max 1 ⌈8 log(1 / δ)⌉₊`, the
   median-of-means random Pauli classical shadow estimator achieves additive error `< ε` with
   probability at least `1 - δ`.
3. Total number of depth-`(v + 1)` quantum calls is
   `R * K ≤ (1 + 8 log(1 / δ)) * (1 + 64 ‖O‖² n_λ² n_q² / ε²)`.
4. Classical computation of `M_{p_0} = Ũ_{p_0}ᴴ Õ_{p_0} Ũ_{p_0}` consists of `n_λ` independent
   block matrix multiplications of size at most `n_q × n_q`, with total work
   `∑_λ |Q_λ|^ω ≤ n_λ n_q^ω` for any `ω ≥ 0`. -/
theorem theorem3_sym_dyn {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    (hIrrep : 2 ^ S.rIrrep ≤ 2 * B.numIrreps)
    (hInternal : 2 ^ S.rInternal ≤ 2 * B.maxIrrepDim)
    {O U : X} (hO : (O : Matrix V V ℂ).IsHermitian)
    (hU : (U : Matrix V V ℂ) ∈ Matrix.unitaryGroup V ℂ)
    {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let K : ℕ := max 1 ⌈64 * ‖(O : Matrix V V ℂ)‖ ^ 2 *
      (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2 / ε ^ 2⌉₊
    let R : ℕ := max 1 ⌈8 * Real.log (1 / δ)⌉₊
    equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ =
        (S.heisenbergOp O U * S.reducedState ρ).trace ∧
    (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).im = 0 ∧
    1 - δ ≤ ((pi fun _ : Fin R => pi fun _ : Fin K => stoPauliShadowPMF S ρ hρ).toOuterMeasure
        {ω | |medianOfFin (fun r => (∑ j : Fin K, stoPauliShadowEstimate S O U (ω r j)) / K) -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re| < ε}).toReal ∧
    ((R * K : ℕ) : ℝ) ≤ (1 + 8 * Real.log (1 / δ)) *
      (1 + 64 * ‖(O : Matrix V V ℂ)‖ ^ 2 *
        (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2 / ε ^ 2) ∧
    ∀ ω : ℝ, 0 ≤ ω →
      (∑ l : B.Irrep, (Fintype.card (B.Internal l) : ℝ) ^ ω) ≤
        (B.numIrreps : ℝ) * (B.maxIrrepDim : ℝ) ^ ω := by
  intro K R
  have hvar_compact :
      ∑ bs, (stoPauliShadowPMF S ρ hρ bs).toReal *
          (stoPauliShadowEstimate S O U bs -
            ∑ bs', (stoPauliShadowPMF S ρ hρ bs').toReal * stoPauliShadowEstimate S O U bs') ^ 2 ≤
        16 * ‖(O : Matrix V V ℂ)‖ ^ 2 *
          (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2 := by
    rw [expect_stoPauliShadowEstimate S hO hρ]
    refine (variance_stoPauliShadowEstimate_le S hO hU hρ).trans ?_
    have h4pow : (4 : ℝ) ^ (S.rIrrep + S.rInternal) ≤
        16 * (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2 := by
      have h1 : ((2 : ℝ) ^ S.rIrrep) ≤ 2 * (B.numIrreps : ℝ) := by exact_mod_cast hIrrep
      have h2 : ((2 : ℝ) ^ S.rInternal) ≤ 2 * (B.maxIrrepDim : ℝ) := by exact_mod_cast hInternal
      have h4eq : (4 : ℝ) ^ (S.rIrrep + S.rInternal) =
          ((2 : ℝ) ^ S.rIrrep) ^ 2 * ((2 : ℝ) ^ S.rInternal) ^ 2 := by
        rw [pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2,
          mul_comm 2, pow_mul, pow_mul]
      rw [h4eq]
      have h1sq : ((2 : ℝ) ^ S.rIrrep) ^ 2 ≤ (2 * (B.numIrreps : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h2sq : ((2 : ℝ) ^ S.rInternal) ^ 2 ≤ (2 * (B.maxIrrepDim : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [sq_nonneg ((2 : ℝ) ^ S.rIrrep), sq_nonneg ((2 : ℝ) ^ S.rInternal)]
    have hOnn : 0 ≤ ‖(O : Matrix V V ℂ)‖ ^ 2 := sq_nonneg _
    nlinarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_left _ _
  have hK_bound :
      4 * (16 * ‖(O : Matrix V V ℂ)‖ ^ 2 *
          (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2) ≤ (K : ℝ) * ε ^ 2 := by
    have hceil : 64 * ‖(O : Matrix V V ℂ)‖ ^ 2 *
        (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2 / ε ^ 2 ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg ε)
    rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hε))] at hmul
    linarith
  have hR_bound : 8 * Real.log (1 / δ) ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hfail :
      ((pi fun _ : Fin R => pi fun _ : Fin K => stoPauliShadowPMF S ρ hρ).toOuterMeasure
        {ω | ε ≤ |medianOfFin (fun r => (∑ j : Fin K, stoPauliShadowEstimate S O U (ω r j)) / K) -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re|}).toReal ≤ δ := by
    have h := medianOfMeans_fail_le (stoPauliShadowPMF S ρ hρ) (stoPauliShadowEstimate S O U)
      hε hδ0 hvar_compact hK1 hR1 hK_bound hR_bound
    rwa [expect_stoPauliShadowEstimate S hO hρ] at h
  have hcompl :
      {ω : Fin R → Fin K → _ |
        |medianOfFin (fun r => (∑ j : Fin K, stoPauliShadowEstimate S O U (ω r j)) / K) -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re| < ε} =
      {ω | ε ≤ |medianOfFin (fun r => (∑ j : Fin K, stoPauliShadowEstimate S O U (ω r j)) / K) -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re|}ᶜ := by
    ext ω; simp [not_le]
  have hsucc :
      1 - δ ≤ ((pi fun _ : Fin R => pi fun _ : Fin K => stoPauliShadowPMF S ρ hρ).toOuterMeasure
        {ω | |medianOfFin (fun r => (∑ j : Fin K, stoPauliShadowEstimate S O U (ω r j)) / K) -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re| < ε}).toReal := by
    rw [hcompl]
    have hadd := toOuterMeasure_toReal_add_compl
      (pi fun _ : Fin R => pi fun _ : Fin K => stoPauliShadowPMF S ρ hρ)
      {ω | ε ≤ |medianOfFin (fun r => (∑ j : Fin K, stoPauliShadowEstimate S O U (ω r j)) / K) -
          (equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ).re|}
    linarith
  have hmax_le : ∀ x : ℝ, 0 ≤ x → ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ 1 + x := by
    intro x hx
    rcases le_total 1 ⌈x⌉₊ with h | h
    · rw [max_eq_right h]
      exact le_of_lt ((Nat.ceil_lt_add_one hx).trans_eq (add_comm x 1))
    · rw [max_eq_left h]; push_cast; linarith
  have hlog_nn : 0 ≤ 8 * Real.log (1 / δ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))
  have hK_arg_nn : 0 ≤ 64 * ‖(O : Matrix V V ℂ)‖ ^ 2 *
      (B.numIrreps : ℝ) ^ 2 * (B.maxIrrepDim : ℝ) ^ 2 / ε ^ 2 := by positivity
  refine ⟨equivariantExpectation_eq_heisenberg_trace S O U ρ,
    equivariantExpectation_im_eq_zero hO hρ.posSemidef, hsucc, ?_, ?_⟩
  · push_cast
    exact mul_le_mul (hmax_le _ hlog_nn) (hmax_le _ hK_arg_nn) (Nat.cast_nonneg _)
      (by linarith)
  · intro ω hω
    calc
      (∑ l : B.Irrep, (Fintype.card (B.Internal l) : ℝ) ^ ω)
          ≤ ∑ _l : B.Irrep, (B.maxIrrepDim : ℝ) ^ ω :=
            Finset.sum_le_sum fun l _ =>
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (B.card_internal_le_maxIrrepDim l)) hω
      _ = (B.numIrreps : ℝ) * (B.maxIrrepDim : ℝ) ^ ω := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B.numIrreps_eq]

end Theorem3EquivariantDynamics

end Papers.arxiv_2211_16998
