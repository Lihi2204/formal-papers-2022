module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Escaping barren plateaus in approximate quantum compiling",
   arXiv:2210.09191, https://arxiv.org/abs/2210.09191. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2210_09191.Gates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cost Functions, Local Bit-Flip Expansion, and Hilbert-Schmidt Tests

Formalizes Section 2.2 (Equations (3)–(7)), Section 3 (Equations (8)–(14), Figures 4–5, and
Equation (30)), and Section 5.2 (Equation (35)) of Robertson, Akhriev, Vala, and Zhuk,
*"Escaping barren plateaus in approximate quantum compiling"* (`arXiv:2210.09191`).

## Main definitions

* `frobeniusCost`, `normalizedFrobeniusCost`: Frobenius cost `C_FN = (1/2)‖V - U‖_F²` (Eq. (5))
  and its `1/d`-normalized form repairing Equation (3).
* `hilbertSchmidtCost`: Hilbert-Schmidt test cost `C_HS = 1 - |Tr(V† U)|² / d²` (Eq. (4)).
* `gateFidelity`: average gate fidelity `f(U, V) = (1 + |Tr(V† U)|² / d) / (d + 1)` (Eq. (35)).
* `globalObservable`, `localObservable`, `expectationCost`: global and local cost observables
  `O_G, O_L` and trace expectations `C_G, C_L` (Eqs. (8)–(11)).
* `stateGlobalCost`, `stateLocalCost`, `stateBitFlipLocalCost`: state-preparation global cost
  `C_hs^state` (Eq. (12)), marginal local cost `C_local` (Eq. (13)), and explicit bit-flip
  expansion `C_lhs^state` (Eq. (14)).
* `hstGlobalCircuitProb`, `hstLocalPairProb`: `2n`-qubit global and local Hilbert-Schmidt test
  circuit probabilities (Figures 4–5).
* `circuitLocalBitFlipCost`: circuit bit-flip local cost `C_lhs^circuit` (Eq. (30)).

## Main results

* `frobeniusCost_eq_card_sub_re_trace`, `frobeniusCost_eq_zero_iff`: Equation (5) and global
  minimizer characterization.
* `eq3_literal_counterexample`, `normalizedFrobeniusCost_eq`: counterexample showing Equation (3)
  omits the `1/2^n` normalization factor on the LHS, together with its sharp repair.
* `one_sub_hilbertSchmidtCost_eq`, `one_sub_hilbertSchmidtCost_ge`: Equations (6)–(7).
* `gateFidelity_eq_one_sub`: exact relation between Equation (35) and `C_HS`.
* `expectationCost_globalObservable`, `expectationCost_localObservable`: Equations (8)–(13).
* `stateLocalCost_eq_bitFlipLocalCost`: Equation (14) exact bit-flip expansion of `C_local`.
* `hstGlobalCircuitProb_eq_one_sub_hilbertSchmidtCost`: Figure 4 circuit probability equals
  `1 - C_HS`.
* `circuitLocalBitFlipCost_nonneg`, `circuitLocalBitFlipCost_eq_zero_iff`: non-negativity and
  exact zero characterization of Equation (30).
-/

public section

namespace Papers.arxiv_2210_09191

open Complex Matrix Cslib.Quantum
open scoped Matrix Kronecker

/-! ### Frobenius norm, Hilbert-Schmidt cost, and gate fidelity (Eqs. (3)–(7), (33)) -/

/-- Equation (5): The Frobenius cost `C_FN(V, U) = (1/2) ‖V - U‖_F²` for `d × d` unitaries. -/
noncomputable def frobeniusCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ‖V.1 i j - U.1 i j‖ ^ 2

/-- The `1/d`-normalized Frobenius cost `(1 / (2d)) ‖V - U‖_F²`, repairing the missing `1 / 2^n`
factor in Equation (3). -/
noncomputable def normalizedFrobeniusCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  frobeniusCost V U / (Fintype.card ι : ℝ)

/-- Equation (4): The Hilbert-Schmidt test cost `C_HS(V, U) = 1 - |Tr(V† U)|² / d²`. -/
noncomputable def hilbertSchmidtCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  1 - ‖(V.1ᴴ * U.1).trace‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2

/-- Equation (35): Average gate fidelity `f(U, V) = (1 + |Tr(V† U)|² / d) / (d + 1)`. -/
noncomputable def gateFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) : ℝ :=
  (1 + ‖(V.1ᴴ * U.1).trace‖ ^ 2 / (Fintype.card ι : ℝ)) / ((Fintype.card ι : ℝ) + 1)

/-- `frobeniusCost V U` agrees with `(1/2) ‖V - U‖_F²` under Mathlib's Frobenius matrix norm. -/
theorem frobeniusCost_eq_half_frobeniusNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℂ)
    frobeniusCost V U = (1 / 2 : ℝ) * ‖V.1 - U.1‖ ^ 2 := by
  intro _
  rw [Matrix.frobenius_norm_def, frobeniusCost]
  congr 1
  have hnonneg : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, ‖(V.1 - U.1) i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Helper: trace of `Aᴴ * A` equals the sum of squared entry norms. -/
private theorem trace_conjTranspose_mul_self_re {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    ((Aᴴ * A).trace).re = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Helper: trace of `Aᴴ * A` for a unitary matrix `A` is `d`. -/
private theorem trace_unitary_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (U.1ᴴ * U.1).trace = (Fintype.card ι : ℂ) := by
  have hU : U.1ᴴ * U.1 = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using h
  rw [hU, Matrix.trace_one]

/-- Equation (5) (`frob_real`): For `d × d` unitaries `U, V`,
`C_FN(V, U) = (1/2) ‖V - U‖_F² = d - Re[Tr(V† U)]`. -/
theorem frobeniusCost_eq_card_sub_re_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    frobeniusCost V U = (Fintype.card ι : ℝ) - ((V.1ᴴ * U.1).trace).re := by
  rw [frobeniusCost]
  have hsub : ∑ i : ι, ∑ j : ι, ‖V.1 i j - U.1 i j‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖(V.1 - U.1) i j‖ ^ 2 := by rfl
  rw [hsub, ← trace_conjTranspose_mul_self_re (V.1 - U.1)]
  have hexp : (V.1 - U.1)ᴴ * (V.1 - U.1) =
      V.1ᴴ * V.1 - V.1ᴴ * U.1 - U.1ᴴ * V.1 + U.1ᴴ * U.1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_unitary_conjTranspose_mul_self V, trace_unitary_conjTranspose_mul_self U]
  have hconj : ((U.1ᴴ * V.1).trace).re = ((V.1ᴴ * U.1).trace).re := by
    have h1 : (U.1ᴴ * V.1).trace = star ((V.1ᴴ * U.1).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [h1, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, hconj]
  ring

/-- Non-negativity of `C_FN(V, U)`. -/
theorem frobeniusCost_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) : 0 ≤ frobeniusCost V U := by
  unfold frobeniusCost
  positivity

/-- Section 3 (line 221): `C_FN(V, U) = 0 ↔ V = U`. -/
theorem frobeniusCost_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    frobeniusCost V U = 0 ↔ V = U := by
  constructor
  · intro h
    unfold frobeniusCost at h
    have hsum : ∑ i : ι, ∑ j : ι, ‖V.1 i j - U.1 i j‖ ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      at hsum
    apply Subtype.ext
    ext i j
    have hi := hsum i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hi
    have hij := hi j (Finset.mem_univ j)
    have hnorm : ‖V.1 i j - U.1 i j‖ = 0 := by nlinarith [norm_nonneg (V.1 i j - U.1 i j)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    simp [frobeniusCost]

/-- Sharp repair of Equation (3): `(1 / (2d)) ‖V - U‖_F² = 1 - (1/d) Re[Tr(V† U)]`. -/
theorem normalizedFrobeniusCost_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    normalizedFrobeniusCost V U = 1 - ((V.1ᴴ * U.1).trace).re / (Fintype.card ι : ℝ) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalizedFrobeniusCost, frobeniusCost_eq_card_sub_re_trace, sub_div, div_self hd]

/-- Counterexample showing literal Equation (3) (`(1/2)‖V - U‖_F² = 1 - (1/2^n) Re[Tr(V† U)]`)
is false without the `1/2^n` normalization on the LHS: for `n = 1`, `V = -I`, `U = I`, the LHS
equals `4` while the RHS equals `2`. -/
theorem eq3_literal_counterexample :
    ∃ (V U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ),
      frobeniusCost V U ≠ 1 - (1 / (2 ^ 1 : ℝ)) * ((V.1ᴴ * U.1).trace).re := by
  let negOne : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
    ⟨-(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      simp⟩
  refine ⟨negOne, 1, ?_⟩
  rw [frobeniusCost_eq_card_sub_re_trace]
  have htr : ((negOne.1ᴴ * (1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ).1).trace).re = -2 := by
    simp [negOne, Matrix.trace_one]
  rw [htr]
  have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by simp
  rw [hcard]
  norm_num

/-- Equation (6): Exact relation between `C_HS` and `C_FN`:
`1 - C_HS = (1 - C_FN / d)² + (Im(Tr(V† U)))² / d²`. -/
theorem one_sub_hilbertSchmidtCost_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    1 - hilbertSchmidtCost V U =
      (1 - frobeniusCost V U / (Fintype.card ι : ℝ)) ^ 2 +
        (((V.1ᴴ * U.1).trace).im) ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hilbertSchmidtCost, frobeniusCost_eq_card_sub_re_trace]
  set z : ℂ := (V.1ᴴ * U.1).trace
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm]
  field_simp [hd]
  ring

/-- Equation (7): `1 - C_HS ≥ (1 - C_FN / d)²`. -/
theorem one_sub_hilbertSchmidtCost_ge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    (1 - frobeniusCost V U / (Fintype.card ι : ℝ)) ^ 2 ≤ 1 - hilbertSchmidtCost V U := by
  rw [one_sub_hilbertSchmidtCost_eq]
  have hnonneg : 0 ≤ (((V.1ᴴ * U.1).trace).im) ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by
    positivity
  linarith

/-- Cauchy-Schwarz bound on the Hilbert-Schmidt inner product of two unitaries:
`|Tr(V† U)|² ≤ d²`. -/
theorem norm_trace_conjTranspose_mul_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) :
    ‖(V.1ᴴ * U.1).trace‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
  let v : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι ↦ V.1 p.1 p.2)
  let u : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι ↦ U.1 p.1 p.2)
  have htr : (V.1ᴴ * U.1).trace = inner ℂ v u := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [v, u, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.inner_apply, Complex.star_def]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hV : ‖v‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsum : ∑ i : ι, ∑ j : ι, ‖v.ofLp (i, j)‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖V.1 i j‖ ^ 2 := rfl
    rw [hsum, ← trace_conjTranspose_mul_self_re, trace_unitary_conjTranspose_mul_self V]
    simp
  have hU : ‖u‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsum : ∑ i : ι, ∑ j : ι, ‖u.ofLp (i, j)‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖U.1 i j‖ ^ 2 := rfl
    rw [hsum, ← trace_conjTranspose_mul_self_re, trace_unitary_conjTranspose_mul_self U]
    simp
  rw [htr]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) v u
  have hsq : ‖inner ℂ v u‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ‖inner ℂ v u‖ ^ 2 ≤ (‖v‖ * ‖u‖) ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  rw [hV, hU, ← sq] at hsq
  exact hsq

/-- Non-negativity of `C_HS(V, U)`. -/
theorem hilbertSchmidtCost_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) : 0 ≤ hilbertSchmidtCost V U := by
  unfold hilbertSchmidtCost
  by_cases hcard : Fintype.card ι = 0
  · simp [hcard]
  · have hd : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by positivity
    rw [sub_nonneg, div_le_one hd]
    exact norm_trace_conjTranspose_mul_sq_le V U

/-- Upper bound `C_HS(V, U) ≤ 1`. -/
theorem hilbertSchmidtCost_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) : hilbertSchmidtCost V U ≤ 1 := by
  unfold hilbertSchmidtCost
  have hnonneg : 0 ≤ ‖(V.1ᴴ * U.1).trace‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by positivity
  linarith

/-- Minimizing `C_FN` to `0` automatically minimizes `C_HS` to `0` (Section 2.2). -/
theorem hilbertSchmidtCost_eq_zero_of_frobeniusCost_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {V U : Matrix.unitaryGroup ι ℂ}
    (h : frobeniusCost V U = 0) : hilbertSchmidtCost V U = 0 := by
  have hge := one_sub_hilbertSchmidtCost_ge V U
  rw [h, zero_div, sub_zero, one_pow] at hge
  linarith [hilbertSchmidtCost_nonneg V U]

/-- Exact relation between average gate fidelity (Eq. (35)) and `C_HS` (Eq. (4)):
`f(U, V) = 1 - (d / (d + 1)) C_HS(V, U)`. -/
theorem gateFidelity_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    gateFidelity U V =
      1 - (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) * hilbertSchmidtCost V U := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  rw [gateFidelity, hilbertSchmidtCost]
  field_simp [hd, hd1]
  ring

/-- Bounds `1 / (d + 1) ≤ f(U, V) ≤ 1` for the average gate fidelity (Eq. (35)). -/
theorem gateFidelity_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    1 / ((Fintype.card ι : ℝ) + 1) ≤ gateFidelity U V ∧ gateFidelity U V ≤ 1 := by
  rw [gateFidelity_eq_one_sub]
  have hd : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd1 : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by linarith
  have h0 := hilbertSchmidtCost_nonneg V U
  have h1 := hilbertSchmidtCost_le_one V U
  constructor
  · have hmul : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) * hilbertSchmidtCost V U ≤
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
      simpa using mul_le_mul_of_nonneg_left h1 (div_nonneg hd.le hd1.le)
    have heq : 1 - (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) =
        1 / ((Fintype.card ι : ℝ) + 1) := by
      field_simp [hd1.ne']; ring
    linarith
  · have hmul : 0 ≤ (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) *
        hilbertSchmidtCost V U :=
      mul_nonneg (div_nonneg hd.le hd1.le) h0
    linarith

/-- Symmetry `f(U, V) = f(V, U)` of the average gate fidelity. -/
theorem gateFidelity_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    gateFidelity U V = gateFidelity V U := by
  unfold gateFidelity
  have htr : (V.1ᴴ * U.1).trace = star ((U.1ᴴ * V.1).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [htr, norm_star]

/-- `f(U, V) = 1 ↔ C_HS(V, U) = 0`. -/
theorem gateFidelity_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    gateFidelity U V = 1 ↔ hilbertSchmidtCost V U = 0 := by
  rw [gateFidelity_eq_one_sub]
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by positivity
  constructor
  · intro h
    have hmul : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) * hilbertSchmidtCost V U = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  · intro h
    rw [h, mul_zero, sub_zero]

/-! ### Global and local cost observables and bit-flip expansion (Eqs. (8)–(14)) -/

/-- Equation (9): Global cost observable `O_G = 1 - |0⟩⟨0|`. -/
noncomputable def globalObservable (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  1 - pureState (ketZero n)

/-- Single-qubit zero projector `|0⟩⟨0|_j ⊗ 1_{j̄}` on qubit `j`. -/
noncomputable def localProjAt {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x j = false then 1 else 0

/-- Equation (11): Local cost observable `O_L = 1 - (1/n) ∑_j |0⟩⟨0|_j ⊗ 1_{j̄}`. -/
noncomputable def localObservable (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  1 - ((n : ℂ)⁻¹) • ∑ j : Fin n, localProjAt j

/-- Equations (8) & (10): Trace expectation `Re Tr[O V |ψ₀⟩⟨ψ₀| V†]`. -/
noncomputable def expectationCost {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  ((O * pureState (unitaryEquiv V ψ₀)).trace).re

/-- Equation (12): State-preparation global cost `C_hs^state = 1 - |⟨0| V† |ψ₀⟩|²`. -/
noncomputable def stateGlobalCost {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  1 - ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2

/-- Marginal probability `p_0^j` of measuring `0` on qubit `j` in state `V† |ψ₀⟩`. -/
noncomputable def qubitZeroProb {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) (j : Fin n) : ℝ :=
  measureProb (unitaryEquiv (star V) ψ₀) (Finset.univ.filter fun x : Fin n → Bool ↦ x j = false)

/-- Equation (13): State-preparation local cost `C_local = 1 - (1/n) ∑_j p_0^j`. -/
noncomputable def stateLocalCost {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  1 - (1 / (n : ℝ)) * ∑ j : Fin n, qubitZeroProb V ψ₀ j

/-- Equation (14): Explicit bit-flip expansion of the local state-preparation cost `C_lhs^state`. -/
noncomputable def stateBitFlipLocalCost {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  1 - ∑ m ∈ Finset.range n,
    ((n - m : ℝ) / (n : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S * star V) ψ₀)‖ ^ 2

/-- Semantic formula for `stateGlobalCost` (Equation (12)). -/
theorem stateGlobalCost_eq_one_sub_inner_sq {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    stateGlobalCost V ψ₀ = 1 - ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 := by
  rfl

/-- Semantic formula for `qubitZeroProb`. -/
theorem qubitZeroProb_eq_measureProb {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) (j : Fin n) :
    qubitZeroProb V ψ₀ j =
      measureProb (unitaryEquiv (star V) ψ₀)
        (Finset.univ.filter fun x : Fin n → Bool ↦ x j = false) := by
  rfl

/-- Semantic formula for `stateLocalCost` (Equation (13)). -/
theorem stateLocalCost_eq_one_sub_avg {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    stateLocalCost V ψ₀ = 1 - (1 / (n : ℝ)) * ∑ j : Fin n, qubitZeroProb V ψ₀ j := by
  rfl

/-- Semantic formula for `stateBitFlipLocalCost` (Equation (14)). -/
theorem stateBitFlipLocalCost_eq_one_sub_sum {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    stateBitFlipLocalCost V ψ₀ =
      1 - ∑ m ∈ Finset.range n,
        ((n - m : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S * star V) ψ₀)‖ ^ 2 := by
  rfl

/-- Equations (8)–(9) equal Equation (12): for any unit state `ψ₀`,
`Tr[O_G V† |ψ₀⟩⟨ψ₀| V] = 1 - |⟨0| V† |ψ₀⟩|²`. -/
theorem expectationCost_globalObservable {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    expectationCost (globalObservable n) (star V) ψ₀ = stateGlobalCost V ψ₀ := by
  set φ : Qubits n := unitaryEquiv (star V) ψ₀
  have hφ : ‖φ‖ = 1 := by simp [φ, hψ]
  unfold expectationCost globalObservable stateGlobalCost
  change (((1 - pureState (ketZero n)) * pureState φ).trace).re =
    1 - ‖inner ℂ (ketZero n) φ‖ ^ 2
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_pureState, hφ]
  have hproj : ((pureState (ketZero n) * pureState φ).trace).re =
      ‖inner ℂ (ketZero n) φ‖ ^ 2 := by
    have htr : (pureState (ketZero n) * pureState φ).trace =
        ((‖φ.ofLp (fun _ ↦ false)‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, ketZero_apply,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htr, inner_ketZero_eq, Complex.ofReal_re]
  rw [Complex.sub_re, hproj]
  simp

/-- Equations (10)–(11) equal Equation (13): for `n > 0` and any unit state `ψ₀`,
`Tr[O_L V† |ψ₀⟩⟨ψ₀| V] = 1 - (1/n) ∑_j p_0^j`. -/
theorem expectationCost_localObservable {n : ℕ} (hn : 0 < n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    expectationCost (localObservable n) (star V) ψ₀ = stateLocalCost V ψ₀ := by
  set φ : Qubits n := unitaryEquiv (star V) ψ₀
  have hφ : ‖φ‖ = 1 := by simp [φ, hψ]
  unfold expectationCost localObservable stateLocalCost qubitZeroProb
  change (((1 - ((n : ℂ)⁻¹) • ∑ j : Fin n, localProjAt j) * pureState φ).trace).re =
    1 - (1 / (n : ℝ)) * ∑ j : Fin n, measureProb φ (Finset.univ.filter fun x ↦ x j = false)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_sum, trace_pureState, hφ]
  have hterm : ∀ j : Fin n, (localProjAt j * pureState φ).trace =
      ((measureProb φ (Finset.univ.filter fun x : Fin n → Bool ↦ x j = false) : ℝ) : ℂ) := by
    intro j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, localProjAt, Matrix.diagonal_apply,
      pureState_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, measureProb, Complex.ofReal_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · rfl
  simp_rw [hterm, ← Complex.ofReal_sum]
  have hcast : ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [smul_eq_mul, hcast, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [one_div]

/-- Bijection between subsets `S : Finset (Fin n)` and bit strings `Fin n → Bool` via
`indicatorBits`. -/
def subsetEquivBits (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := indicatorBits
  invFun x := Finset.univ.filter fun j ↦ x j = true
  left_inv S := by
    ext j
    simp [indicatorBits_apply]
  right_inv x := by
    ext j
    simp [indicatorBits_apply]

@[simp] theorem subsetEquivBits_apply (n : ℕ) (S : Finset (Fin n)) :
    subsetEquivBits n S = indicatorBits S := by
  rfl

/-- **Equation (14) (`localcost`)**: For every `n`, unitary `V`, and state `ψ₀`, the marginal
local cost `C_local = 1 - (1/n) ∑_j p_0^j` equals the explicit bit-flip expansion
`C_lhs^state = 1 - ∑_{m=0}^{n-1} ((n - m)/n) ∑_{|S|=m} |⟨0| X_S V† |ψ₀⟩|²`. -/
theorem stateLocalCost_eq_bitFlipLocalCost {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    stateLocalCost V ψ₀ = stateBitFlipLocalCost V ψ₀ := by
  set φ : Qubits n := unitaryEquiv (star V) ψ₀
  unfold stateLocalCost stateBitFlipLocalCost qubitZeroProb
  congr 1
  have hlhs : (1 / (n : ℝ)) * ∑ j : Fin n,
      measureProb φ (Finset.univ.filter fun x : Fin n → Bool ↦ x j = false) =
      ∑ S : Finset (Fin n),
        ((n - S.card : ℝ) / (n : ℝ)) * ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
    simp only [measureProb, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [← Equiv.sum_comp (subsetEquivBits n)]
    apply Finset.sum_congr rfl
    intro S _
    simp only [subsetEquivBits_apply]
    have hcount : (∑ j : Fin n, if indicatorBits S j = false then ‖φ.ofLp (indicatorBits S)‖ ^ 2
        else 0) = ((n - S.card : ℕ) : ℝ) * ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ indicatorBits S j = false) = Sᶜ := by
        ext j; simp [indicatorBits_apply]
      rw [hfilt, Finset.card_compl, Fintype.card_fin]
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    rw [hcount, Nat.cast_sub hle]
    ring
  rw [hlhs]
  have hpart : ∀ S : Finset (Fin n),
      ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S * star V) ψ₀)‖ ^ 2 =
        ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
    intro S
    rw [unitaryEquiv_mul, inner_ketZero_pauliXSubset]
  simp_rw [hpart]
  have hfiber : (∑ S : Finset (Fin n),
      ((n - S.card : ℝ) / (n : ℝ)) * ‖φ.ofLp (indicatorBits S)‖ ^ 2) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = m),
          ((n - S.card : ℝ) / (n : ℝ)) * ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
    intro S _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using S.card_le_univ)
  rw [hfiber, Finset.sum_range_succ]
  have hlast : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = n),
      ((n - S.card : ℝ) / (n : ℝ)) * ‖φ.ofLp (indicatorBits S)‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hcard : S.card = n := (Finset.mem_filter.mp hS).2
    simp [hcard]
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro m _
  have hset : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = m) =
      (Finset.univ : Finset (Fin n)).powersetCard m := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hset, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

/-- Bounds `0 ≤ C_local ≤ C_hs^state ≤ 1` for unit states `ψ₀` and `n > 0`. -/
theorem stateLocalCost_bounds {n : ℕ} (hn : 0 < n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    0 ≤ stateLocalCost V ψ₀ ∧ stateLocalCost V ψ₀ ≤ stateGlobalCost V ψ₀ ∧
      stateGlobalCost V ψ₀ ≤ 1 := by
  set φ : Qubits n := unitaryEquiv (star V) ψ₀
  have hφ : ‖φ‖ = 1 := by simp [φ, hψ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprob_le : ∀ j : Fin n, qubitZeroProb V ψ₀ j ≤ 1 := by
    intro j
    calc qubitZeroProb V ψ₀ j
        ≤ measureProb φ Finset.univ := measureProb_le_measureProb_univ φ _
      _ = 1 := by rw [measureProb_univ, hφ, one_pow]
  have hprob_ge : ∀ j : Fin n, ‖inner ℂ (ketZero n) φ‖ ^ 2 ≤ qubitZeroProb V ψ₀ j := by
    intro j
    rw [inner_ketZero_eq, qubitZeroProb, measureProb]
    have hmem : (fun _ : Fin n ↦ false) ∈
        Finset.univ.filter (fun x : Fin n → Bool ↦ x j = false) := by
      simp
    exact Finset.single_le_sum (f := fun x ↦ ‖φ.ofLp x‖ ^ 2) (fun _ _ ↦ by positivity) hmem
  refine ⟨?_, ?_, ?_⟩
  · unfold stateLocalCost
    have hsum : ∑ j : Fin n, qubitZeroProb V ψ₀ j ≤ (n : ℝ) := by
      calc ∑ j : Fin n, qubitZeroProb V ψ₀ j
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hprob_le j
        _ = (n : ℝ) := by simp
    have hdiv : (1 / (n : ℝ)) * ∑ j : Fin n, qubitZeroProb V ψ₀ j ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hn_pos, mul_one]
      exact hsum
    linarith
  · unfold stateLocalCost stateGlobalCost
    have hsum : (n : ℝ) * ‖inner ℂ (ketZero n) φ‖ ^ 2 ≤ ∑ j : Fin n, qubitZeroProb V ψ₀ j := by
      calc (n : ℝ) * ‖inner ℂ (ketZero n) φ‖ ^ 2
          = ∑ _j : Fin n, ‖inner ℂ (ketZero n) φ‖ ^ 2 := by simp
        _ ≤ ∑ j : Fin n, qubitZeroProb V ψ₀ j := Finset.sum_le_sum fun j _ ↦ hprob_ge j
    have hdiv : ‖inner ℂ (ketZero n) φ‖ ^ 2 ≤
        (1 / (n : ℝ)) * ∑ j : Fin n, qubitZeroProb V ψ₀ j := by
      rw [one_div, le_inv_mul_iff₀ hn_pos]
      exact hsum
    linarith
  · unfold stateGlobalCost
    have hnonneg : 0 ≤ ‖inner ℂ (ketZero n) φ‖ ^ 2 := by positivity
    linarith

/-- For `n > 0` and unit `ψ₀`, `C_local = 0 ↔ C_hs^state = 0`. -/
theorem stateLocalCost_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    stateLocalCost V ψ₀ = 0 ↔ stateGlobalCost V ψ₀ = 0 := by
  set φ : Qubits n := unitaryEquiv (star V) ψ₀
  have hφ : ‖φ‖ = 1 := by simp [φ, hψ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro hzero
    unfold stateLocalCost at hzero
    have havg : ∑ j : Fin n, qubitZeroProb V ψ₀ j = (n : ℝ) := by
      have h1 : (1 / (n : ℝ)) * ∑ j : Fin n, qubitZeroProb V ψ₀ j = 1 := by linarith
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hn_pos.ne'] at h1
      linarith
    have hall : ∀ j : Fin n, qubitZeroProb V ψ₀ j = 1 := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), qubitZeroProb V ψ₀ j ≤ 1 := by
        intro j _
        calc qubitZeroProb V ψ₀ j ≤ measureProb φ Finset.univ := measureProb_le_measureProb_univ φ _
          _ = 1 := by rw [measureProb_univ, hφ, one_pow]
      have hsum_eq : ∑ j ∈ (Finset.univ : Finset (Fin n)), qubitZeroProb V ψ₀ j =
          ∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) := by
        simpa using havg
      intro j
      exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq j (Finset.mem_univ j)
    have hvanish : ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) → φ.ofLp x = 0 := by
      intro x hx
      have hex : ∃ j : Fin n, x j = true := by
        by_contra h
        push Not at h
        apply hx
        ext j
        cases hx' : x j
        · rfl
        · exact absurd hx' (h j)
      obtain ⟨j, hj⟩ := hex
      exact ofLp_eq_zero_of_measureProb_eq_one hφ (hall j) (by simp [hj])
    have hnorm1 : ‖φ.ofLp (fun _ ↦ false)‖ ^ 2 = 1 := by
      have hsum : ∑ x : Fin n → Bool, ‖φ.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      rw [← hsum]
      symm
      apply Finset.sum_eq_single (fun _ : Fin n ↦ false)
      · intro x _ hx; simp [hvanish x hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold stateGlobalCost
    change 1 - ‖inner ℂ (ketZero n) φ‖ ^ 2 = 0
    rw [inner_ketZero_eq, hnorm1, sub_self]
  · intro hglob
    have ⟨h0, hle, _⟩ := stateLocalCost_bounds hn V hψ
    linarith

/-! ### Hilbert-Schmidt test circuits (Figures 4–5) and circuit bit-flip cost (Eq. (30)) -/

/-- Figure 4 (`global`): Probability of observing all zeros at the end of the `2n`-qubit global
Hilbert-Schmidt test circuit, equal to `|⟨Φ+| (U ⊗ V*) |Φ+⟩|²`. -/
noncomputable def hstGlobalCircuitProb {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
  ‖star (maxEntangled (Fin n → Bool)).ofLp ⬝ᵥ
    ((U.1 ⊗ₖ V.1.map star) *ᵥ (maxEntangled (Fin n → Bool)).ofLp)‖ ^ 2

/-- Figure 4: The `2n`-qubit global Hilbert-Schmidt test circuit outputs all zeros with probability
`(1 / d²) |Tr(V† U)|² = 1 - C_HS(V, U)`. -/
theorem hstGlobalCircuitProb_eq_one_sub_hilbertSchmidtCost {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    hstGlobalCircuitProb U V = 1 - hilbertSchmidtCost V U := by
  unfold hstGlobalCircuitProb hilbertSchmidtCost
  rw [star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
  have htr : (U.1ᵀ * V.1.map star).trace = (V.1ᴴ * U.1).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rfl
  rw [htr, norm_div, div_pow, Complex.norm_natCast]
  ring

/-- Figure 5 (`local`): Probability `p_0^j` of observing `(0, 0)` on qubit pair `(j, j+n)` in the
local Hilbert-Schmidt test circuit, expressed via the partial trace of `U V†` over qubit `j`. -/
noncomputable def hstLocalPairProb {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (j : Fin n) : ℝ :=
  let W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1 * V.1ᴴ
  (1 / (2 * (2 ^ n : ℝ))) *
    ∑ y : {i : Fin n // i ≠ j} → Bool, ∑ z : {i : Fin n // i ≠ j} → Bool,
      let ext0 := fun (f : {i : Fin n // i ≠ j} → Bool) (i : Fin n) ↦
        if h : i = j then false else f ⟨i, h⟩
      let ext1 := fun (f : {i : Fin n // i ≠ j} → Bool) (i : Fin n) ↦
        if h : i = j then true else f ⟨i, h⟩
      ‖W (ext0 y) (ext0 z) + W (ext1 y) (ext1 z)‖ ^ 2

/-- Figure 5: When `U = V`, every local Hilbert-Schmidt pair measurement observes `(0, 0)` with
probability `1`. -/
theorem hstLocalPairProb_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (j : Fin n) :
    hstLocalPairProb U U j = 1 := by
  unfold hstLocalPairProb
  have hUU : U.1 * U.1ᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using h
  simp only [hUU, Matrix.one_apply]
  have hterm : ∀ y z : {i : Fin n // i ≠ j} → Bool,
      ‖(if (fun i ↦ if h : i = j then false else y ⟨i, h⟩) =
          (fun i ↦ if h : i = j then false else z ⟨i, h⟩) then (1 : ℂ) else 0) +
        (if (fun i ↦ if h : i = j then true else y ⟨i, h⟩) =
          (fun i ↦ if h : i = j then true else z ⟨i, h⟩) then (1 : ℂ) else 0)‖ ^ 2 =
        if y = z then 4 else 0 := by
    intro y z
    have hiff0 : ((fun i ↦ if h : i = j then false else y ⟨i, h⟩) =
        (fun i ↦ if h : i = j then false else z ⟨i, h⟩)) ↔ y = z := by
      constructor
      · intro h; ext ⟨i, hi⟩
        have h1 := congrFun h i
        simpa [hi] using h1
      · rintro rfl; rfl
    have hiff1 : ((fun i ↦ if h : i = j then true else y ⟨i, h⟩) =
        (fun i ↦ if h : i = j then true else z ⟨i, h⟩)) ↔ y = z := by
      constructor
      · intro h; ext ⟨i, hi⟩
        have h1 := congrFun h i
        simpa [hi] using h1
      · rintro rfl; rfl
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte]
      norm_num
    · have h0 : ¬((fun i ↦ if h : i = j then false else y ⟨i, h⟩) =
          (fun i ↦ if h : i = j then false else z ⟨i, h⟩)) := fun h ↦ hyz (hiff0.mp h)
      have h1 : ¬((fun i ↦ if h : i = j then true else y ⟨i, h⟩) =
          (fun i ↦ if h : i = j then true else z ⟨i, h⟩)) := fun h ↦ hyz (hiff1.mp h)
      simp [h0, h1, hyz]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card ({i : Fin n // i ≠ j} → Bool) = 2 ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne'
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  rw [hpow]
  have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Equation (30) (`localcostmat`): Circuit-level bit-flip local cost `C_lhs^circuit(V, U)`. -/
noncomputable def circuitLocalBitFlipCost {n : ℕ}
    (V U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
  1 - (1 / ((2 ^ n : ℝ) ^ 2)) *
    ∑ m ∈ Finset.range n,
      ((n - m : ℝ) / (n : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2

/-- Bessel inequality for the orthonormal Hilbert-Schmidt basis subset `{2^{-n/2} X_S}`:
`∑_S |Tr(X_S V† U)|² ≤ (2^n)²`. -/
theorem sum_norm_sq_trace_pauliXSubset_le {n : ℕ}
    (V U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∑ S : Finset (Fin n), ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 ≤ ((2 ^ n : ℝ) ^ 2) := by
  let ι := (Fin n → Bool) × (Fin n → Bool)
  let W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := V.1ᴴ * U.1
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 fun p : ι ↦ W p.1 p.2
  let e : Finset (Fin n) → EuclideanSpace ℂ ι := fun S ↦
    ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹) •
      WithLp.toLp 2 fun p : ι ↦ (pauliXSubset S).1 p.1 p.2
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro S T
    simp only [e, inner_smul_left, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply]
    rw [Fintype.sum_prod_type]
    have hsum : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (pauliXSubset T).1 x y * (starRingEnd ℂ) ((pauliXSubset S).1 x y)) =
        ((pauliXSubset S).1ᴴ * (pauliXSubset T).1).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hsum, trace_pauliXSubset_mul]
    have hsqrt : (Real.sqrt (2 ^ n : ℝ) : ℂ) * (Real.sqrt (2 ^ n : ℝ) : ℂ) = (2 ^ n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      norm_cast
    by_cases hST : S = T
    · simp only [hST, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
      rw [← mul_assoc, ← mul_inv, hsqrt, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]
    · simp [hST]
  have hbessel := horth.sum_inner_products_le (s := Finset.univ) w
  have hw_norm : ‖w‖ ^ 2 = (2 ^ n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hW_mem : W ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      Submonoid.mul_mem _ (by
        rw [Matrix.mem_unitaryGroup_iff]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2) U.2
    have hW := trace_unitary_conjTranspose_mul_self ⟨W, hW_mem⟩
    have hre := trace_conjTranspose_mul_self_re W
    rw [hW] at hre
    have hsum : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ‖w.ofLp (x, y)‖ ^ 2 =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ‖W x y‖ ^ 2 := rfl
    rw [hsum, ← hre, Complex.natCast_re]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hinner : ∀ S : Finset (Fin n),
      ‖inner ℂ (e S) w‖ ^ 2 = ‖((pauliXSubset S).1 * W).trace‖ ^ 2 / (2 ^ n : ℝ) := by
    intro S
    have h1 : inner ℂ (e S) w =
        ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹) * ((pauliXSubset S).1 * W).trace := by
      simp only [e, w, inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, map_inv₀,
        Complex.conj_ofReal]
      congr 1
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [← pauliXSubset_conjTranspose S]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_eq_div]
  simp_rw [hinner, ← Finset.sum_div] at hbessel
  rw [hw_norm] at hbessel
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [div_le_iff₀ hpos] at hbessel
  simpa [W, Matrix.mul_assoc, sq] using hbessel

/-- Equation (30) is always non-negative (`0 ≤ C_lhs^circuit(V, U)`). -/
theorem circuitLocalBitFlipCost_nonneg {n : ℕ}
    (V U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    0 ≤ circuitLocalBitFlipCost V U := by
  unfold circuitLocalBitFlipCost
  have hsum_le :
      ∑ m ∈ Finset.range n,
        ((n - m : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 ≤
      ∑ S : Finset (Fin n), ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
    have hcoeff : ∀ m ∈ Finset.range n, (n - m : ℝ) / (n : ℝ) ≤ 1 := by
      intro m hm
      have hn : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      rw [div_le_one hn]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    calc ∑ m ∈ Finset.range n,
            ((n - m : ℝ) / (n : ℝ)) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2
        ≤ ∑ m ∈ Finset.range n,
            1 * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro m hm
          exact mul_le_mul_of_nonneg_right (hcoeff m hm)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ ≤ ∑ m ∈ Finset.range (n + 1),
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
          simp only [one_mul]
          rw [Finset.sum_range_succ]
          have hnonneg : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard n,
              ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      _ = ∑ S : Finset (Fin n), ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
          · apply Finset.sum_congr rfl
            intro m _
            apply Finset.sum_congr _ (fun _ _ ↦ rfl)
            ext S; simp [Finset.mem_powersetCard]
          · intro S _
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  have hbessel := sum_norm_sq_trace_pauliXSubset_le V U
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
  have hdiv : (1 / ((2 ^ n : ℝ) ^ 2)) *
      ∑ m ∈ Finset.range n,
        ((n - m : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
    exact hsum_le.trans hbessel
  linarith

/-- Equation (30) is bounded above by the global Hilbert-Schmidt cost `C_HS(V, U)` when `n > 0`. -/
theorem circuitLocalBitFlipCost_le_hilbertSchmidtCost {n : ℕ} (hn : 0 < n)
    (V U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    circuitLocalBitFlipCost V U ≤ hilbertSchmidtCost V U := by
  unfold circuitLocalBitFlipCost hilbertSchmidtCost
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by simp
  rw [hcard]
  have h0 : ‖(V.1ᴴ * U.1).trace‖ ^ 2 ≤
      ∑ m ∈ Finset.range n,
        ((n - m : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
    have hmem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
    have hsingle := Finset.single_le_sum
      (f := fun m : ℕ ↦ ((n - m : ℝ) / (n : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2)
      (fun m hm ↦ by
        have hlt : m < n := Finset.mem_range.mp hm
        have hnm : (0 : ℝ) ≤ (n - m : ℝ) := by
          have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlt.le
          linarith
        exact mul_nonneg (div_nonneg hnm (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
      hmem
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow0 : ((Finset.univ : Finset (Fin n)).powersetCard 0) = {∅} := by
      ext S; simp
    simpa [hpow0, div_self hn0] using hsingle
  have hpos : (0 : ℝ) ≤ 1 / ((2 ^ n : ℝ) ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h0 hpos
  rw [one_div_mul_eq_div] at hmul
  linarith

/-- For `n > 0`, `C_lhs^circuit(V, U) = 0 ↔ C_HS(V, U) = 0`: the bit-flip local cost shares the
exact global minimizers of the Hilbert-Schmidt test. -/
theorem circuitLocalBitFlipCost_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (V U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    circuitLocalBitFlipCost V U = 0 ↔ hilbertSchmidtCost V U = 0 := by
  constructor
  · intro hzero
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by simp
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    unfold circuitLocalBitFlipCost at hzero
    have hsum_eq :
        ∑ m ∈ Finset.range n,
          ((n - m : ℝ) / (n : ℝ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 = (2 ^ n : ℝ) ^ 2 := by
      have h1 : (1 / ((2 ^ n : ℝ) ^ 2)) *
          ∑ m ∈ Finset.range n,
            ((n - m : ℝ) / (n : ℝ)) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 = 1 := by
        linarith
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hpos.ne'] at h1
      linarith
    have hbessel := sum_norm_sq_trace_pauliXSubset_le V U
    have hsplit : ∑ S : Finset (Fin n), ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 =
        ∑ m ∈ Finset.range n,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 +
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard n,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
      rw [← Finset.sum_range_succ]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
      · apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr _ (fun _ _ ↦ rfl)
        ext S; simp [Finset.mem_powersetCard]
      · intro S _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
    have hdiff_le : ∑ m ∈ Finset.range n,
        ((m : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 ≤ 0 := by
      have hsub : ∑ m ∈ Finset.range n,
          ((m : ℝ) / (n : ℝ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 =
          ∑ m ∈ Finset.range n,
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 -
          ∑ m ∈ Finset.range n,
            ((n - m : ℝ) / (n : ℝ)) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        have h1 : 1 - (n - m : ℝ) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [← h1]
        ring
      have hlast_nonneg : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard n,
          ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hdiff_eq : ∑ m ∈ Finset.range n,
        ((m : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 = 0 :=
      le_antisymm hdiff_le
        (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hall_zero : ∀ m ∈ Finset.range n, m ≠ 0 →
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ‖((pauliXSubset S).1 * V.1ᴴ * U.1).trace‖ ^ 2 = 0 := by
      intro m hm hm0
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))).mp hdiff_eq m hm
      have hpos_m : (m : ℝ) / (n : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hm0) hn_pos.ne'
      exact (mul_eq_zero.mp hterm0).resolve_left hpos_m
    have hm0 : ‖(V.1ᴴ * U.1).trace‖ ^ 2 = (2 ^ n : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single 0] at hsum_eq
      · have hpow0 : ((Finset.univ : Finset (Fin n)).powersetCard 0) = {∅} := by
          ext S; simp
        simpa [hpow0, div_self hn_pos.ne'] using hsum_eq
      · intro m hm hm0
        rw [hall_zero m hm hm0, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    unfold hilbertSchmidtCost
    rw [hcard, hm0, div_self hpos.ne', sub_self]
  · intro hhs
    have h0 := circuitLocalBitFlipCost_nonneg V U
    have hle := circuitLocalBitFlipCost_le_hilbertSchmidtCost hn V U
    linarith

end Papers.arxiv_2210_09191
