module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2212_04462.Hamiltonians
public import Papers.arxiv_2212_04462.Realisation

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hamiltonian Exponentiation in ZXW Calculus (Sections 7.1, 7.2.1, 7.2.2)

This module formalizes Section 7 of
Shaikh–Wang–Yeung (`arXiv:2212.04462`), covering:

- **Section 7.1**: One-parameter unitary groups
  `Φ_H(t) = exp((-i t / 2) H)` (Stone's theorem properties: group law, unitarity for Hermitian
  `H`, commutativity with `H`, and time differentiation recovering `(-i / 2) H` at `t = 0`),
  ZXW phase gadgets `phaseGadgetDiag` / `pauliExpDiag` with legs strictly on active qubits,
  commuting Pauli Hamiltonian exponentiation `commutingExpDiag`, and the paper's commuting
  examples (`ZZZ + 2 XZX`, `Z`, `ZXY`, and `3 XZY - ZZX`).
- **Section 7.2.1**: Exact exponential diagram via the Cayley–Hamilton theorem:
  `exp((-i t / 2) H) = ∑_{k < 2^m} c_k(t) H^k`, realized in ZXW via `exactExpDiag`.
- **Section 7.2.2**: Finite-order Taylor expansion diagrams `taylorExpDiag`, convergence to
  `exp((-i t / 2) H)` as the truncation order `N → ∞`, and the third-order example
  `H = a Z₁Z₂ + b Z₁X₂`.

## Main definitions

- `ZXWDiag.opug`: one-parameter exponential `NormedSpace.exp ((-(Complex.I * t / 2)) • H)`.
- `ZXWDiag.zPhaseGadgetDiag`, `ZXWDiag.phaseGadgetDiag`, `ZXWDiag.pauliExpDiag`: ZXW phase gadgets
  realizing `exp((-i θ / 2) P)` for any `m`-qubit Pauli string `P`.
- `ZXWDiag.commutingExpDiag`: sequential composition of phase gadgets for a commuting Pauli sum.
- `ZXWDiag.ctrlPowerDiag`, `ZXWDiag.exactExpDiag`: controlled powers and exact Cayley–Hamilton
  exponential diagram.
- `ZXWDiag.taylorCoeff`, `ZXWDiag.taylorExpDiag`: `N`-th order Taylor expansion ZXW diagram.

## Main results

- `ZXWDiag.opug_zero`, `ZXWDiag.opug_add`, `ZXWDiag.opug_unitary`, `ZXWDiag.opug_commute`,
  `ZXWDiag.hasDerivAt_opug_apply`, `ZXWDiag.hasDerivAt_opug_apply_zero`: Stone's OPUG properties.
- `ZXWDiag.interp_pauliExpDiag`, `ZXWDiag.interp_commutingExpDiag`: exact semantics of phase
  gadgets and commuting Pauli Hamiltonian exponentials.
- `ZXWDiag.exists_exp_eq_poly`, `ZXWDiag.exists_exactExpDiag`,
  `ZXWDiag.exists_exactExpDiag_of_ctrl`: Section 7.2.1 exact exponential via Cayley–Hamilton.
- `ZXWDiag.interp_taylorExpDiag`, `ZXWDiag.tendsto_taylorExpDiag`: Section 7.2.2 Taylor expansion
  and convergence.
-/

public section

namespace Papers.arxiv_2212_04462

namespace ZXWDiag

open scoped Matrix

/-! ### Section 7.1: One-Parameter Unitary Group (`Φ_H(t) = e^{-iHt/2}`) -/

/-- Time-evolution operator `Φ_H(t) = exp((-i t / 2) H)` associated with a Hamiltonian
`H : QMatrix m m`. -/
noncomputable def opug {m : ℕ} (H : QMatrix m m) (t : ℝ) : QMatrix m m :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ) / 2)) • H)

/-- Exponential formula for `opug`. -/
theorem opug_eq_exp {m : ℕ} (H : QMatrix m m) (t : ℝ) :
    opug H t = NormedSpace.exp ((-(Complex.I * (t : ℂ) / 2)) • H) := by rfl

/-- Zero Hamiltonian gives the identity time-evolution operator `Φ_0(t) = I`. -/
theorem opug_zero_ham {m : ℕ} (t : ℝ) : opug (0 : QMatrix m m) t = (1 : QMatrix m m) := by
  rw [opug_eq_exp, smul_zero, NormedSpace.exp_zero]

/-- Real rescaling of the Hamiltonian scales time: `Φ_{a H}(t) = Φ_H(a t)`. -/
theorem opug_real_smul {m : ℕ} (a : ℝ) (H : QMatrix m m) (t : ℝ) :
    opug ((a : ℂ) • H) t = opug H (a * t) := by
  rw [opug_eq_exp, opug_eq_exp, smul_smul]
  congr 2
  push_cast
  ring

/-- At `t = 0`, `Φ_H(0) = I`. -/
theorem opug_zero {m : ℕ} (H : QMatrix m m) : opug H 0 = (1 : QMatrix m m) := by
  simp only [opug, Complex.ofReal_zero, mul_zero, zero_div, neg_zero, zero_smul,
    NormedSpace.exp_zero]

/-- Group law: `Φ_H(s + t) = Φ_H(s) Φ_H(t)`. -/
theorem opug_add {m : ℕ} (H : QMatrix m m) (s t : ℝ) :
    opug H (s + t) = opug H s * opug H t := by
  simp only [opug]
  have hadd : (-(Complex.I * ((s + t : ℝ) : ℂ) / 2)) • H =
      (-(Complex.I * (s : ℂ) / 2)) • H + (-(Complex.I * (t : ℂ) / 2)) • H := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [hadd]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _)

/-- Unitarity (`Φ_H(t)† Φ_H(t) = I`) for any Hermitian Hamiltonian `H† = H`. -/
theorem opug_unitary {m : ℕ} {H : QMatrix m m} (hH : Hᴴ = H) (t : ℝ) :
    (opug H t)ᴴ * opug H t = (1 : QMatrix m m) := by
  rw [opug, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH]
  have hstar : star (-(Complex.I * (t : ℂ) / 2)) = Complex.I * (t : ℂ) / 2 := by
    simp only [star_neg, star_div₀, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [hstar, ← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Right unitarity (`Φ_H(t) Φ_H(t)† = I`) for any Hermitian Hamiltonian `H† = H`. -/
theorem opug_unitary_right {m : ℕ} {H : QMatrix m m} (hH : Hᴴ = H) (t : ℝ) :
    opug H t * (opug H t)ᴴ = (1 : QMatrix m m) := by
  rw [opug, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH]
  have hstar : star (-(Complex.I * (t : ℂ) / 2)) = Complex.I * (t : ℂ) / 2 := by
    simp only [star_neg, star_div₀, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [hstar, ← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _),
    ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- Any Hamiltonian commutes with its exponential: `H Φ_H(t) = Φ_H(t) H`. -/
theorem opug_commute {m : ℕ} (H : QMatrix m m) (t : ℝ) : Commute H (opug H t) := by
  rw [opug]
  exact ((Commute.refl H).smul_right _).exp_right

/-- Every real-weighted sum of Pauli strings is Hermitian (`H† = H`). -/
theorem isHermitian_pauliHamiltonian {n m : ℕ} (α : Fin n → ℝ) (P : Fin n → Fin m → PauliOp) :
    (∑ i : Fin n, (α i : ℂ) • pauliStringMatrix (P i))ᴴ =
      ∑ i : Fin n, (α i : ℂ) • pauliStringMatrix (P i) := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, pauliStringMatrix_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]

/-- Entrywise time derivative of `Φ_H(t) = exp((-i t / 2) H)`:
`d/dt (Φ_H(t))_{y,x} = ((-i / 2) H Φ_H(t))_{y,x}`. -/
theorem hasDerivAt_opug_apply {m : ℕ} (H : QMatrix m m) (t : ℝ) (y x : Fin m → Bool) :
    HasDerivAt (fun s : ℝ ↦ opug H s y x) (((-(Complex.I / 2)) • H * opug H t) y x) t := by
  open scoped Matrix.Norms.Operator in
  let A : QMatrix m m := (-(Complex.I / 2)) • H
  have hsmul : ∀ s : ℝ, (-(Complex.I * (s : ℂ) / 2)) • H = s • A := fun s ↦ by
    ext y' x'
    simp only [A, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  let evalLM : QMatrix m m →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M y x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let evalCLM : QMatrix m m →L[ℝ] ℂ :=
    LinearMap.mkContinuous evalLM 1 (fun M ↦ by
      change ‖M y x‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M y x)
  have hcomp : HasDerivAt (fun s : ℝ ↦ evalCLM (NormedSpace.exp (s • A)))
      (evalCLM (A * NormedSpace.exp (t • A))) t :=
    evalCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hfun : (fun s : ℝ ↦ evalCLM (NormedSpace.exp (s • A))) = fun s : ℝ ↦ opug H s y x := by
    funext s
    change NormedSpace.exp (s • A) y x = opug H s y x
    rw [opug, hsmul]
  rw [hfun] at hcomp
  have hval : evalCLM (A * NormedSpace.exp (t • A)) =
      (((-(Complex.I / 2)) • H) * opug H t) y x := by
    change (A * NormedSpace.exp (t • A)) y x = _
    rw [opug, hsmul]
  rw [hval] at hcomp
  exact hcomp

/-- Recovering the Hamiltonian by differentiating the OPUG at `t = 0`:
`d/dt|_{t=0} (Φ_H(t))_{y,x} = ((-i / 2) H)_{y,x}`. -/
theorem hasDerivAt_opug_apply_zero {m : ℕ} (H : QMatrix m m) (y x : Fin m → Bool) :
    HasDerivAt (fun s : ℝ ↦ opug H s y x) (((-(Complex.I / 2)) • H) y x) 0 := by
  simpa only [opug_zero, mul_one] using hasDerivAt_opug_apply H 0 y x

/-! ### Section 7.1: ZXW Phase Gadgets and Commuting Pauli Exponentials -/

/-- `Z`-basis phase gadget on active mask `mask : Fin m → Bool` with angle `θ : ℝ`:
extracts active qubits via `extractActive`, computes parity via `pinkSpider k 1 false`, and applies
a `greenSpider 1 0 θ` phase node (`|0⟩ ↦ 1`, `|1⟩ ↦ e^{iθ}`). -/
noncomputable def zPhaseGadgetDiag {m : ℕ} (mask : Fin m → Bool) (θ : ℝ) : ZXWDiag m m :=
  let k := activeCount mask
  let phaseEffect : ZXWDiag k 0 := (greenSpider 1 0 θ).comp (pinkSpider k 1 false)
  (((idN m).tens phaseEffect).cast rfl (Nat.add_zero m)).comp (extractActive mask)

/-- Exact diagonal semantics of `zPhaseGadgetDiag mask θ`. -/
theorem interp_zPhaseGadgetDiag {m : ℕ} (mask : Fin m → Bool) (θ : ℝ) (y x : Fin m → Bool) :
    (zPhaseGadgetDiag mask θ).interp y x =
      if y = x then
        (if xorBits (fun r : Fin (activeCount mask) ↦ x (activeIdx mask r))
         then Complex.exp (Complex.I * θ) else 1)
      else 0 := by
  let k := activeCount mask
  let phaseEffect : ZXWDiag k 0 := (greenSpider 1 0 θ).comp (pinkSpider k 1 false)
  let actBits : Fin k → Bool := fun r ↦ x (activeIdx mask r)
  let w0 : Fin (m + k) → Bool := (splitBits m k).symm (x, actBits)
  rw [zPhaseGadgetDiag, interp_comp, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun w _ ↦ by rw [interp_extractActive mask w x]]
  have ht : ∀ w : Fin (m + k) → Bool,
      (((idN m).tens phaseEffect).cast rfl (Nat.add_zero m)).interp y w *
        (if w = w0 then 1 else 0) =
      if w = w0 then
        (((idN m).tens phaseEffect).cast rfl (Nat.add_zero m)).interp y w0
      else 0 := fun w ↦ by by_cases hw : w = w0 <;> simp [hw]
  rw [Finset.sum_congr rfl fun w _ ↦ ht w, Finset.sum_ite_eq' Finset.univ w0,
    ite_eq_left (Finset.mem_univ _), interp_cast, qCast_apply, interp_tens, qKron_apply,
    interp_idN, Matrix.one_apply]
  have hwL : (fun j : Fin m ↦ w0 (Fin.cast rfl (Fin.castAdd k j))) = x := by
    funext j; simp only [w0, Fin.cast_refl, id_eq, splitBits_symm_castAdd]
  have hwR : (fun r : Fin k ↦ w0 (Fin.cast rfl (Fin.natAdd m r))) = actBits := by
    funext r; simp only [w0, Fin.cast_refl, id_eq, splitBits_symm_natAdd]
  have hy_eq : (fun j : Fin m ↦ y (Fin.cast (Nat.add_zero m) (Fin.castAdd 0 j))) = y := by
    funext j; rfl
  rw [hwL, hwR, hy_eq]
  have hpe : phaseEffect.interp
      (fun i : Fin 0 ↦ y (Fin.cast (Nat.add_zero m) (Fin.natAdd m i))) actBits =
      if xorBits actBits then Complex.exp (Complex.I * θ) else 1 := by
    rw [show phaseEffect = (greenSpider 1 0 θ).comp (pinkSpider k 1 false) from rfl,
      interp_comp, Matrix.mul_apply, sum_fin1_bool]
    simp only [interp_greenSpider, interp_pinkSpider, IsEmpty.forall_iff, true_and,
      Fin.forall_fin_one, xorBits_one]
    cases xorBits actBits <;> simp
  rw [hpe]
  dsimp only [actBits, k]
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, one_mul, ite_eq_left hyx]
  · rw [ite_eq_right hyx, zero_mul, ite_eq_right hyx]

/-- Pauli phase gadget diagram (up to global phase `e^{-iθ/2}`) for an `m`-qubit Pauli string `P`
and angle `θ : ℝ`, having legs strictly on active qubits `{j | P j ≠ I}` conjugated by Clifford
gates `c_j = (P j).conjDiag` and `c_j† = (P j).conjDagDiag`. -/
noncomputable def phaseGadgetDiag {m : ℕ} (P : Fin m → PauliOp) (θ : ℝ) : ZXWDiag m m :=
  let c : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDiag)
  let cDag : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDagDiag)
  cDag.comp ((zPhaseGadgetDiag (fun j ↦ decide (P j ≠ .I)) θ).comp c)

/-- Exact Pauli exponential diagram `scaleDiag (exp (-i θ / 2)) (phaseGadgetDiag P θ)` realizing
`Φ_P(θ) = exp((-i θ / 2) P)` with exact global phase. -/
noncomputable def pauliExpDiag {m : ℕ} (P : Fin m → PauliOp) (θ : ℝ) : ZXWDiag m m :=
  scaleDiag (Complex.exp (-(Complex.I * (θ : ℂ) / 2))) (phaseGadgetDiag P θ)

/-- Exact semantics of `pauliExpDiag`: `(pauliExpDiag P θ).interp = exp((-i θ / 2) P)`. -/
theorem interp_pauliExpDiag {m : ℕ} (P : Fin m → PauliOp) (θ : ℝ) :
    (pauliExpDiag P θ).interp = opug (pauliStringMatrix P) θ := by
  let mask : Fin m → Bool := fun j ↦ decide (P j ≠ .I)
  let c : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDiag)
  let cDag : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDagDiag)
  let d : (Fin m → Bool) → ℂ := fun x ↦
    if xorBits (fun r : Fin (activeCount mask) ↦ x (activeIdx mask r)) then (-1 : ℂ) else 1
  have hinv1 : cDag.interp * c.interp = (1 : QMatrix m m) := by
    simp only [cDag, c, interp_tensPi, qTensorPi_mul, PauliOp.conjDag_mul_conj, qTensorPi_one]
  have hinv2 : c.interp * cDag.interp = (1 : QMatrix m m) := by
    simp only [cDag, c, interp_tensPi, qTensorPi_mul, PauliOp.conj_mul_conjDag, qTensorPi_one]
  have hZmask : qTensorPi (fun j : Fin m ↦ (ZXWDiag.zBox 1 1 (if P j = .I then 1 else -1)).interp) =
      Matrix.diagonal d := by
    ext y x
    rw [qTensorPi_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, d, xorBits_activeIdx_sign mask y]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [interp_zBox, zBoxMatrix_apply]
      cases hPj : P j <;> cases hyj : y j <;> simp [mask, hPj]
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ j, y j ≠ x j := by by_contra h; push Not at h; exact hyx (funext h)
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [interp_zBox, zBoxMatrix_apply]
      cases hPj : P j <;> cases hyj : y j <;> cases hxj : x j <;> simp_all
  have hPconj : pauliStringMatrix P = cDag.interp * Matrix.diagonal d * c.interp := by
    rw [← hZmask, pauliStringMatrix_eq_qTensorPi]
    simp only [cDag, c, interp_tensPi, qTensorPi_mul]
    congr 1; funext j
    exact (P j).conjDag_mul_diag_mul_conj.symm
  let U : (QMatrix m m)ˣ := ⟨cDag.interp, c.interp, hinv1, hinv2⟩
  have hU_conj : (-(Complex.I * (θ : ℂ) / 2)) • pauliStringMatrix P =
      (U : QMatrix m m) * ((-(Complex.I * (θ : ℂ) / 2)) • Matrix.diagonal d) *
        ((U⁻¹ : (QMatrix m m)ˣ) : QMatrix m m) := by
    rw [hPconj]
    change (-(Complex.I * (θ : ℂ) / 2)) • (cDag.interp * Matrix.diagonal d * c.interp) =
      cDag.interp * ((-(Complex.I * (θ : ℂ) / 2)) • Matrix.diagonal d) * c.interp
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have hdiag_exp :
      Complex.exp (-(Complex.I * (θ : ℂ) / 2)) • (zPhaseGadgetDiag mask θ).interp =
      NormedSpace.exp ((-(Complex.I * (θ : ℂ) / 2)) • Matrix.diagonal d) := by
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    ext y x
    rw [Matrix.smul_apply, smul_eq_mul, interp_zPhaseGadgetDiag, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [Pi.exp_def]
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
      dsimp only [d]
      cases hxor : xorBits (fun r : Fin (activeCount mask) ↦ y (activeIdx mask r))
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      · simp only [↓reduceIte, ← Complex.exp_add]
        congr 1; ring
    · simp only [hyx, ↓reduceIte, mul_zero]
  rw [opug, hU_conj, Matrix.exp_units_conj U, ← hdiag_exp]
  rw [pauliExpDiag, interp_scaleDiag, phaseGadgetDiag, interp_comp, interp_comp]
  change Complex.exp (-(Complex.I * (θ : ℂ) / 2)) •
      (cDag.interp * ((zPhaseGadgetDiag mask θ).interp * c.interp)) =
    cDag.interp * (Complex.exp (-(Complex.I * (θ : ℂ) / 2)) •
      (zPhaseGadgetDiag mask θ).interp) * c.interp
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Sequential composition of `n` Pauli phase gadgets for `H = ∑ i, α i • P i` at time `t`. -/
noncomputable def commutingExpDiag : {n m : ℕ} → (Fin n → ℝ) → (Fin n → Fin m → PauliOp) → ℝ →
    ZXWDiag m m
  | 0, m, _, _, _ => idN m
  | _ + 1, _, α, P, t =>
      (pauliExpDiag (P 0) (α 0 * t)).comp
        (commutingExpDiag (fun i ↦ α i.succ) (fun i ↦ P i.succ) t)

/-- Base case (`n = 0`) of `commutingExpDiag`. -/
theorem commutingExpDiag_zero {m : ℕ} (α : Fin 0 → ℝ) (P : Fin 0 → Fin m → PauliOp) (t : ℝ) :
    commutingExpDiag α P t = idN m := by rfl

/-- Recursive step (`n + 1`) of `commutingExpDiag`. -/
theorem commutingExpDiag_succ {n m : ℕ} (α : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → Fin m → PauliOp) (t : ℝ) :
    commutingExpDiag α P t =
      (pauliExpDiag (P 0) (α 0 * t)).comp
        (commutingExpDiag (fun i ↦ α i.succ) (fun i ↦ P i.succ) t) := by rfl

/-- Section 7.1: When all Pauli terms pairwise commute,
`commutingExpDiag α P t` exactly realizes the OPUG `Φ_H(t) = exp((-i t / 2) ∑_j α_j P_j)`. -/
theorem interp_commutingExpDiag {n m : ℕ} (α : Fin n → ℝ) (P : Fin n → Fin m → PauliOp) (t : ℝ)
    (hcomm : ∀ i j : Fin n, Commute (pauliStringMatrix (P i)) (pauliStringMatrix (P j))) :
    (commutingExpDiag α P t).interp =
      opug (∑ i : Fin n, (α i : ℂ) • pauliStringMatrix (P i)) t := by
  induction n with
  | zero =>
    rw [commutingExpDiag, interp_idN, Finset.univ_eq_empty, Finset.sum_empty, opug, smul_zero,
      NormedSpace.exp_zero]
  | succ n ih =>
    rw [commutingExpDiag, interp_comp, interp_pauliExpDiag,
      ih (fun i ↦ α i.succ) (fun i ↦ P i.succ) (fun i j ↦ hcomm i.succ j.succ)]
    rw [Fin.sum_univ_succ, opug, opug, opug, smul_add]
    have h0 : (-(Complex.I * ((α 0 * t : ℝ) : ℂ) / 2)) • pauliStringMatrix (P 0) =
        (-(Complex.I * (t : ℂ) / 2)) • ((α 0 : ℂ) • pauliStringMatrix (P 0)) := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [h0]
    have hcomm0 : Commute
        ((-(Complex.I * (t : ℂ) / 2)) • ((α 0 : ℂ) • pauliStringMatrix (P 0)))
        ((-(Complex.I * (t : ℂ) / 2)) •
          ∑ i : Fin n, (α i.succ : ℂ) • pauliStringMatrix (P i.succ)) := by
      refine ((Commute.sum_right _ _ _ fun i _ ↦ ?_).smul_left _).smul_right _
      exact ((hcomm 0 i.succ).smul_left _).smul_right _
    exact (Matrix.exp_add_of_commute _ _ hcomm0).symm

/-- Helper: two Pauli strings commute iff they commute entrywise at a product level; in particular,
if they agree or have `I` on all but an even number of qubits, they commute. Here we provide a
reusable criterion for checking commutation on concrete `m`-qubit Pauli strings. -/
private theorem pauliOp_mul_comm_or_anticomm (p q : PauliOp) :
    p.toMatrix * q.toMatrix =
      (if p = .I ∨ q = .I ∨ p = q then (1 : ℂ) else -1) • (q.toMatrix * p.toMatrix) := by
  by_cases hI : p = .I ∨ q = .I ∨ p = q
  · rw [ite_eq_left hI, one_smul]
    rcases hI with rfl | rfl | rfl <;> simp [PauliOp.toMatrix_I]
  · rw [ite_eq_right hI]
    push Not at hI
    rcases hI with ⟨hpI, hqI, hpq⟩
    ext y x
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool,
      sum_fin1_bool]
    cases p <;> cases q <;> (try exact absurd rfl hpI) <;> (try exact absurd rfl hqI) <;>
      (try exact absurd rfl hpq)
    all_goals
      simp only [PauliOp.toMatrix_X, PauliOp.toMatrix_Y, PauliOp.toMatrix_Z,
        interp_pauliXDiag, interp_pauliYDiag, interp_pauliZDiag]
      cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- Two `m`-qubit Pauli strings satisfy `P Q = (∏_j s(P_j, Q_j)) • (Q P)` where
`s(p, q) = 1` if `p = I ∨ q = I ∨ p = q` and `-1` otherwise. -/
theorem pauliStringMatrix_comm_sign {m : ℕ} (P Q : Fin m → PauliOp) :
    pauliStringMatrix P * pauliStringMatrix Q =
      (∏ j : Fin m, if P j = .I ∨ Q j = .I ∨ P j = Q j then (1 : ℂ) else -1) •
        (pauliStringMatrix Q * pauliStringMatrix P) := by
  rw [pauliStringMatrix_eq_qTensorPi, pauliStringMatrix_eq_qTensorPi, qTensorPi_mul, qTensorPi_mul]
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, qTensorPi_apply, qTensorPi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := congrFun (congrFun (pauliOp_mul_comm_or_anticomm (P j) (Q j)) (fun _ ↦ y j))
    (fun _ ↦ x j)
  simpa only [Matrix.smul_apply, smul_eq_mul] using h

/-- Section 7.1 Example (`H = ZZZ + 2 XZX`): `ZZZ` and `XZX` commute, so `commutingExpDiag`
faithfully realizes `Φ_{ZZZ + 2 XZX}(t)` with derivative at `t = 0` recovering `(-i/2) H`. -/
theorem example_commuting_ZZZ_2XZX (t : ℝ) :
    let α : Fin 2 → ℝ := ![1, 2]
    let P : Fin 2 → Fin 3 → PauliOp := ![![.Z, .Z, .Z], ![.X, .Z, .X]]
    let H : QMatrix 3 3 := pauliStringMatrix ![.Z, .Z, .Z] +
      (2 : ℂ) • pauliStringMatrix ![.X, .Z, .X]
    (commutingExpDiag α P t).interp = opug H t ∧
    (∀ y x, HasDerivAt (fun s : ℝ ↦ (commutingExpDiag α P s).interp y x)
      (((-(Complex.I / 2)) • H) y x) 0) := by
  intro α P H
  have hcomm : ∀ i j : Fin 2, Commute (pauliStringMatrix (P i)) (pauliStringMatrix (P j)) := by
    intro i j
    rw [Commute, SemiconjBy, pauliStringMatrix_comm_sign]
    fin_cases i <;> fin_cases j <;>
      simp [P, Fin.prod_univ_three]
  have hH : ∑ i : Fin 2, (α i : ℂ) • pauliStringMatrix (P i) = H := by
    rw [Fin.sum_univ_two]
    simp [α, P, H]
  have heq : ∀ s : ℝ, (commutingExpDiag α P s).interp = opug H s := fun s ↦ by
    rw [interp_commutingExpDiag α P s hcomm, hH]
  refine ⟨heq t, fun y x ↦ ?_⟩
  simpa only [heq] using hasDerivAt_opug_apply_zero H y x

/-- Section 7.1 Table Examples: `Z`, `ZXY`, and `3 (XZY) - (ZZX)` are exactly exponentiated by
their ZXW phase-gadget diagrams. -/
theorem example_commuting_table (t : ℝ) :
    (pauliExpDiag ![.Z] t).interp = opug (pauliStringMatrix ![.Z]) t ∧
    (pauliExpDiag ![.Z, .X, .Y] t).interp = opug (pauliStringMatrix ![.Z, .X, .Y]) t ∧
    (commutingExpDiag ![3, -1] ![![.X, .Z, .Y], ![.Z, .Z, .X]] t).interp =
      opug ((3 : ℂ) • pauliStringMatrix ![.X, .Z, .Y] -
        pauliStringMatrix ![.Z, .Z, .X]) t := by
  refine ⟨interp_pauliExpDiag ![.Z] t, interp_pauliExpDiag ![.Z, .X, .Y] t, ?_⟩
  let α : Fin 2 → ℝ := ![3, -1]
  let P : Fin 2 → Fin 3 → PauliOp := ![![.X, .Z, .Y], ![.Z, .Z, .X]]
  have hcomm : ∀ i j : Fin 2, Commute (pauliStringMatrix (P i)) (pauliStringMatrix (P j)) := by
    intro i j
    rw [Commute, SemiconjBy, pauliStringMatrix_comm_sign]
    fin_cases i <;> fin_cases j <;> simp [P, Fin.prod_univ_three]
  rw [interp_commutingExpDiag α P t hcomm]
  congr 1
  rw [Fin.sum_univ_two]
  simp only [α, P, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg]

/-! ### Section 7.2.1: Exact Exponential Diagram via Cayley–Hamilton -/

/-- Controlled `k`-th power diagram `widetilde{H^k}` built from `k` copies of `hCtrl` via
`ctrlMatrixProd`. -/
noncomputable def ctrlPowerDiag {m : ℕ} (hCtrl : ZXWDiag (1 + m) m) (k : ℕ) : ZXWDiag (1 + m) m :=
  ctrlMatrixProd (fun _ : Fin k ↦ hCtrl)

/-- `ctrlPowerDiag hCtrl k` is a controlled matrix for `H ^ k`. -/
theorem isControlledMatrix_ctrlPowerDiag {m : ℕ} {H : QMatrix m m} {hCtrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix H hCtrl) (k : ℕ) :
    IsControlledMatrix (H ^ k) (ctrlPowerDiag hCtrl k) := by
  have hprod : (List.ofFn (fun _ : Fin k ↦ H)).prod = H ^ k := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [ctrlPowerDiag]
  simpa only [hprod] using
    isControlledMatrix_ctrlMatrixProd (fun _ : Fin k ↦ H) (fun _ : Fin k ↦ hCtrl) (fun _ ↦ h)

/-- Section 7.2.1: Exact exponential ZXW diagram for `∑_{k < 2^m} c_k H^k` built from a controlled
diagram `hCtrl` for `H` and scalar coefficients `c : Fin (2^m) → ℂ`. -/
noncomputable def exactExpDiag {m : ℕ} (hCtrl : ZXWDiag (1 + m) m)
    (c : Fin (Fintype.card (Fin m → Bool)) → ℂ) : ZXWDiag m m :=
  applyCtrl1 (ctrlMatrixSum c (fun k ↦ ctrlPowerDiag hCtrl k.val))

/-- Exact semantics of `exactExpDiag`: evaluates to `∑_{k < 2^m} c_k H^k`. -/
theorem interp_exactExpDiag {m : ℕ} {H : QMatrix m m} {hCtrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix H hCtrl) (c : Fin (Fintype.card (Fin m → Bool)) → ℂ) :
    (exactExpDiag hCtrl c).interp =
      ∑ k : Fin (Fintype.card (Fin m → Bool)), c k • H ^ k.val :=
  (isControlledMatrix_ctrlMatrixSum c (fun k ↦ H ^ k.val) (fun k ↦ ctrlPowerDiag hCtrl k.val)
    (fun k ↦ isControlledMatrix_ctrlPowerDiag h k.val)).applyCtrl1

/-- Section 7.2.1 (Cayley–Hamilton representation of the matrix exponential):
for any `m`-qubit Hamiltonian `H : QMatrix m m` (`2^m × 2^m` matrix) and any `t : ℝ`, there exist
complex coefficients `c : Fin (2^m) → ℂ` such that `exp((-i t / 2) H) = ∑_{k < 2^m} c_k H^k`. -/
theorem exists_exp_eq_poly {m : ℕ} (H : QMatrix m m) (t : ℝ) :
    ∃ c : Fin (Fintype.card (Fin m → Bool)) → ℂ,
      opug H t = ∑ k : Fin (Fintype.card (Fin m → Bool)), c k • H ^ k.val := by
  let N : ℕ := Fintype.card (Fin m → Bool)
  let S : Submodule ℂ (QMatrix m m) :=
    Submodule.span ℂ (Set.range (fun k : Fin N ↦ H ^ k.val))
  have hpow_mem : ∀ n : ℕ, H ^ n ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < N
      · exact Submodule.subset_span ⟨⟨n, hlt⟩, rfl⟩
      · have hch : Polynomial.aeval H H.charpoly = 0 := Matrix.aeval_self_charpoly H
        have hdeg : H.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim H
        have hmon : H.charpoly.coeff N = 1 := by
          rw [← hdeg]
          exact Matrix.charpoly_monic H
        have hsum : Polynomial.aeval H H.charpoly =
            ∑ k ∈ Finset.range (N + 1), (H.charpoly.coeff k) • H ^ k := by
          rw [Polynomial.aeval_eq_sum_range, hdeg]
        rw [hsum, Finset.sum_range_succ, hmon, one_smul] at hch
        have hHN : H ^ N = -∑ k ∈ Finset.range N, (H.charpoly.coeff k) • H ^ k :=
          eq_neg_of_add_eq_zero_right hch
        let r := n - N
        have hnr : n = N + r := by omega
        rw [hnr, pow_add, hHN, neg_mul, Finset.sum_mul]
        refine Submodule.neg_mem S (Submodule.sum_mem S fun k hk ↦ ?_)
        rw [smul_mul_assoc, ← pow_add]
        have hkr : k + r < n := by
          have hklt : k < N := Finset.mem_range.mp hk
          omega
        exact Submodule.smul_mem S _ (ih (k + r) hkr)
  have hexp_mem : opug H t ∈ S := by
    open scoped Matrix.Norms.Operator in
    have hclosed : IsClosed (S : Set (QMatrix m m)) := Submodule.isClosed_of_finiteDimensional S
    have hhasSum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ •
        ((-(Complex.I * (t : ℂ) / 2)) • H) ^ n)) (opug H t) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(Complex.I * (t : ℂ) / 2)) • H)
    have htend := hhasSum.tendsto_sum_nat
    refine hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun M ↦ ?_)
    refine Submodule.sum_mem S fun k _ ↦ ?_
    rw [smul_pow, smul_smul]
    exact Submodule.smul_mem S _ (hpow_mem k)
  rcases (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hexp_mem with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Section 7.2.1: Given any controlled diagram `hCtrl` for `H : QMatrix m m`, there exist
coefficients `c : Fin (2^m) → ℂ` such that `exactExpDiag hCtrl c` exactly evaluates to
`Φ_H(t) = exp((-i t / 2) H)`. -/
theorem exists_exactExpDiag_of_ctrl {m : ℕ} {H : QMatrix m m} {hCtrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix H hCtrl) (t : ℝ) :
    ∃ c : Fin (Fintype.card (Fin m → Bool)) → ℂ, (exactExpDiag hCtrl c).interp = opug H t := by
  rcases exists_exp_eq_poly H t with ⟨c, hc⟩
  exact ⟨c, (interp_exactExpDiag h c).trans hc.symm⟩

/-- Section 7.2.1 (Universal exact Hamiltonian exponentiation in ZXW): for every `m`-qubit
Hamiltonian `H : QMatrix m m` and time `t : ℝ`, there exist a controlled diagram `hCtrl` for `H`
and polynomial coefficients `c` such that `exactExpDiag hCtrl c` equals `exp((-i t / 2) H)`. -/
theorem exists_exactExpDiag {m : ℕ} (H : QMatrix m m) (t : ℝ) :
    ∃ (hCtrl : ZXWDiag (1 + m) m) (c : Fin (Fintype.card (Fin m → Bool)) → ℂ),
      IsControlledMatrix H hCtrl ∧ (exactExpDiag hCtrl c).interp = opug H t := by
  rcases exists_controlledMatrix H with ⟨hCtrl, hctrl⟩
  rcases exists_exactExpDiag_of_ctrl hctrl t with ⟨c, hc⟩
  exact ⟨hCtrl, c, hctrl, hc⟩

/-! ### Section 7.2.2: Taylor Expansion Diagrams -/

/-- `k`-th Taylor coefficient `(-i t / 2)^k / k!` of `exp((-i t / 2) H)`. -/
noncomputable def taylorCoeff (t : ℝ) (k : ℕ) : ℂ :=
  (-(Complex.I * (t : ℂ) / 2)) ^ k / (Nat.factorial k : ℂ)

/-- Section 7.2.2: `N`-th order Taylor expansion ZXW diagram for `exp((-i t / 2) H)` built from a
controlled diagram `hCtrl` for `H`. -/
noncomputable def taylorExpDiag {m : ℕ} (hCtrl : ZXWDiag (1 + m) m) (t : ℝ) (N : ℕ) :
    ZXWDiag m m :=
  applyCtrl1 (ctrlMatrixSum (fun k : Fin (N + 1) ↦ taylorCoeff t k.val)
    (fun k ↦ ctrlPowerDiag hCtrl k.val))

/-- Exact semantics of the `N`-th order Taylor diagram `taylorExpDiag hCtrl t N`. -/
theorem interp_taylorExpDiag {m : ℕ} {H : QMatrix m m} {hCtrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix H hCtrl) (t : ℝ) (N : ℕ) :
    (taylorExpDiag hCtrl t N).interp =
      ∑ k ∈ Finset.range (N + 1), taylorCoeff t k • H ^ k := by
  have hsum := (isControlledMatrix_ctrlMatrixSum (fun k : Fin (N + 1) ↦ taylorCoeff t k.val)
    (fun k : Fin (N + 1) ↦ H ^ k.val) (fun k : Fin (N + 1) ↦ ctrlPowerDiag hCtrl k.val)
    (fun k ↦ isControlledMatrix_ctrlPowerDiag h k.val)).applyCtrl1
  rw [taylorExpDiag, hsum, Fin.sum_univ_eq_sum_range (fun k ↦ taylorCoeff t k • H ^ k)]

/-- Section 7.2.2 (Convergence of Taylor ZXW diagrams): as the truncation order `N → ∞`,
`(taylorExpDiag hCtrl t N).interp` converges to `exp((-i t / 2) H)`. -/
theorem tendsto_taylorExpDiag {m : ℕ} {H : QMatrix m m} {hCtrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix H hCtrl) (t : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (taylorExpDiag hCtrl t N).interp) Filter.atTop
      (nhds (opug H t)) := by
  open scoped Matrix.Norms.Operator in
  have hhasSum : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ •
      ((-(Complex.I * (t : ℂ) / 2)) • H) ^ k)) (opug H t) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(Complex.I * (t : ℂ) / 2)) • H)
  have htend := (hhasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine htend.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [interp_taylorExpDiag h t N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, smul_smul, taylorCoeff]
  congr 1
  ring

/-- Section 7.2.2 Example (`H = a Z₁Z₂ + b Z₁X₂`): third-order Taylor expansion diagram equals
`I + (-i t / 2) H + ((-i t / 2)² / 2!) H² + ((-i t / 2)³ / 3!) H³`. -/
theorem example_taylor_Z1Z2_Z1X2 (a b : ℂ) (t : ℝ) :
    let hCtrl : ZXWDiag (1 + 2) 2 := ctrlPauliSumDiag ![a, b] ![![.Z, .Z], ![.Z, .X]]
    let H : QMatrix 2 2 := a • pauliStringMatrix ![.Z, .Z] + b • pauliStringMatrix ![.Z, .X]
    (taylorExpDiag hCtrl t 3).interp =
      (1 : QMatrix 2 2) +
      (-(Complex.I * (t : ℂ) / 2)) • H +
      ((-(Complex.I * (t : ℂ) / 2)) ^ 2 / (2 : ℂ)) • H ^ 2 +
      ((-(Complex.I * (t : ℂ) / 2)) ^ 3 / (6 : ℂ)) • H ^ 3 := by
  intro hCtrl H
  have hH : ∑ i : Fin 2, ![a, b] i • pauliStringMatrix (![![.Z, .Z], ![.Z, .X]] i) = H := by
    rw [Fin.sum_univ_two]; rfl
  have hctrl : IsControlledMatrix H hCtrl := by
    rw [← hH]
    exact isControlledMatrix_ctrlPauliSumDiag ![a, b] ![![.Z, .Z], ![.Z, .X]]
  rw [interp_taylorExpDiag hctrl t 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, taylorCoeff,
    pow_zero, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one, one_smul]
  norm_num

end ZXWDiag

end Papers.arxiv_2212_04462
