module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10527.Defs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Complexification
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block

/-!
# XY Spin Chain, Kitaev Chain, Majorana Sublattices, and Tetranacci Eigenvectors

Jordan-Wigner transformation, Majorana Clifford realization, and BdG sublattice reduction linking
the XY spin-1/2 and Kitaev chains to boundary-perturbed Toeplitz matrices and symmetric
Tetranacci eigenvectors.

## Main declarations

- `KitaevAlg`, `majoranaA`, `majoranaB`, `fermiC`, `fermiCDag`, `jwString`, `spinX`, `spinY`,
  `spinZ`: complexified Clifford-algebra realization of Majorana, CAR, and Jordan-Wigner spin-1/2
  operators.
- `xyHamiltonian`, `kitaevHamiltonian`, `kitaevHamiltonianSource`,
  `xyHamiltonian_eq_kitaevHamiltonian`, `kitaevHamiltonian_eq_majorana`,
  `algStar_kitaevHamiltonianSource_ne`: XY/Kitaev/Majorana Hamiltonian equivalences and
  non-Hermiticity of the literal source pairing term.
- `kitaevSublatticeK`, `kitaevBdGMatrix`, `kitaevSublatticeSq`, `kitaevSublatticeRealSq`,
  `kitaevSublatticeSq_eq_map_boundaryPerturbedToeplitz`, `kitaevSublatticeSq_mulVec_eq_smul_iff`:
  BdG sublattice squaring, boundary-perturbed Toeplitz identity, and Tetranacci eigenvector bridge.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`, Section 5, L914–993,
  Fig. 6): eq. (60) (`xyHamiltonian`, `spinX/Y/Z`), eq. (61) (`kitaevHamiltonian`,
  `kitaevHamiltonianSource`, `xyHamiltonian_eq_kitaevHamiltonian`), eq. (62) (`majoranaA/B`,
  `majoranaA/B_eq_fermi`), eq. (63) (`kitaevHamiltonian_eq_majorana`,
  `algStar_kitaevHamiltonian`), Fig. 6 & eq. (64) (`kitaevSublatticeK`, `kitaevBdGMatrix`,
  `kitaevSublatticeSq_apply`, `kitaevSublatticeSq_eq_map_boundaryPerturbedToeplitz`), L969–970 &
  L990 (`kitaevSublatticeRealSq_mulVec_eq_smul_iff`, `kitaevSublatticeSq_mulVec_eq_smul_iff`).

## Formalization Notes

- `Tetranacci.tex:936` (eq. (60)) prints `S_j^2` for `S_j^z` (compare `z` direction at L970).
- `Tetranacci.tex:946` (eq. (61)) prints `c_{j+1}^† c_j^† + c_{j+1} c_j`, disagreeing with
  eq. (63); `kitaevHamiltonian` uses `c_j c_{j+1}`, whereas `kitaevHamiltonianSource` is
  non-Hermitian (`algStar_kitaevHamiltonianSource_ne`).
-/

public section
namespace Papers.arxiv_2208_10527
open scoped ComplexConjugate TensorProduct Matrix

private lemma I_mul_I : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
private lemma conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
private lemma inv_sqrt_two_sq :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma idx_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun e ↦ h (congrArg Fin.val e)

section CliffordAndMajorana
/-- Complexified Clifford algebra `Cℓ(ℂ^(2N), -∑ e_r^2)` for `N` fermionic modes. -/
abbrev KitaevAlg (N : ℕ) : Type :=
  CliffordAlgebra ((TauCeti.realCliffordForm 0 (2 * N)).baseChange ℂ)
/-- Conjugate-linear Hermitian star involution on `KitaevAlg N`. -/
noncomputable def algStar (N : ℕ) : KitaevAlg N →ₗ⋆[ℂ] KitaevAlg N :=
  CliffordAlgebra.conjStar (TauCeti.realCliffordForm 0 (2 * N))
theorem algStar_def (N : ℕ) :
    algStar N = CliffordAlgebra.conjStar (TauCeti.realCliffordForm 0 (2 * N)) := by rw [algStar]
@[simp] theorem algStar_mul (N : ℕ) (x y : KitaevAlg N) : algStar N (x * y) =
    algStar N y * algStar N x := by rw [algStar_def, CliffordAlgebra.conjStar_mul]
@[simp] theorem algStar_one (N : ℕ) : algStar N (1 : KitaevAlg N) = 1 := by
  rw [algStar_def, CliffordAlgebra.conjStar_one]
@[simp] theorem algStar_algStar (N : ℕ) (x : KitaevAlg N) : algStar N (algStar N x) = x := by
  rw [algStar_def, CliffordAlgebra.conjStar_conjStar]
/-- Unit-normalized self-adjoint Clifford generator `u_r = ι (i ⊗ₜ e_r)` for `r : Fin (2 * N)`. -/
noncomputable def majoranaUnit (N : ℕ) (r : Fin (2 * N)) : KitaevAlg N :=
  CliffordAlgebra.ι ((TauCeti.realCliffordForm 0 (2 * N)).baseChange ℂ)
    (Complex.I ⊗ₜ Pi.single (r.cast (Nat.zero_add (2 * N)).symm) (1 : ℝ))
theorem majoranaUnit_def (N : ℕ) (r : Fin (2 * N)) : majoranaUnit N r = CliffordAlgebra.ι
    ((TauCeti.realCliffordForm 0 (2 * N)).baseChange ℂ)
    (Complex.I ⊗ₜ Pi.single (r.cast (Nat.zero_add (2 * N)).symm) (1 : ℝ)) := by rw [majoranaUnit]
@[simp] theorem algStar_majoranaUnit (N : ℕ) (r : Fin (2 * N)) :
    algStar N (majoranaUnit N r) = majoranaUnit N r := by
  rw [algStar_def, majoranaUnit_def, CliffordAlgebra.conjStar_ι_tmul, Complex.conj_I,
    TensorProduct.neg_tmul, map_neg, neg_neg]
@[simp] theorem majoranaUnit_sq (N : ℕ) (r : Fin (2 * N)) :
    majoranaUnit N r * majoranaUnit N r = 1 := by
  rw [majoranaUnit_def, CliffordAlgebra.ι_sq_scalar, QuadraticForm.baseChange_tmul,
    TauCeti.realCliffordForm_apply_single, TauCeti.realCliffordWeight_of_le (Nat.zero_le _)]
  norm_num
/-- Off-diagonal anticommutation `u_r u_s + u_s u_r = 0` for distinct generators `r ≠ s`. -/
theorem majoranaUnit_anticomm {N : ℕ} {r s : Fin (2 * N)} (hrs : r ≠ s) :
    majoranaUnit N r * majoranaUnit N s + majoranaUnit N s * majoranaUnit N r = 0 := by
  rw [majoranaUnit_def, majoranaUnit_def]
  refine CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (QuadraticMap.isOrtho_def.mpr ?_)
  have hpol : QuadraticMap.polar ((TauCeti.realCliffordForm 0 (2 * N)).baseChange ℂ)
      (Complex.I ⊗ₜ Pi.single (r.cast (Nat.zero_add (2 * N)).symm) (1 : ℝ))
      (Complex.I ⊗ₜ Pi.single (s.cast (Nat.zero_add (2 * N)).symm) (1 : ℝ)) = 0 := by
    rw [QuadraticForm.polar_baseChange_tmul, (TauCeti.isOrtho_realCliffordForm_single
      ((Fin.cast_injective (Nat.zero_add (2 * N)).symm).ne hrs) 1 1).polar_eq_zero, zero_smul]
  rw [QuadraticMap.polar] at hpol; linear_combination hpol
/-- Majorana operator `γ^A_j = u_{2j} / √2` on site `j : Fin N`. -/
noncomputable def majoranaA (N : ℕ) (j : Fin N) : KitaevAlg N :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • majoranaUnit N ⟨2 * j.1, by omega⟩
/-- Majorana operator `γ^B_j = u_{2j + 1} / √2` on site `j : Fin N`. -/
noncomputable def majoranaB (N : ℕ) (j : Fin N) : KitaevAlg N :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • majoranaUnit N ⟨2 * j.1 + 1, by omega⟩
theorem majoranaA_def (N : ℕ) (j : Fin N) : majoranaA N j =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • majoranaUnit N ⟨2 * j.1, by omega⟩ := by rw [majoranaA]
theorem majoranaB_def (N : ℕ) (j : Fin N) : majoranaB N j =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • majoranaUnit N ⟨2 * j.1 + 1, by omega⟩ := by rw [majoranaB]
@[simp] theorem algStar_majoranaA (N : ℕ) (j : Fin N) : algStar N (majoranaA N j) =
    majoranaA N j := by rw [majoranaA_def, map_smulₛₗ, algStar_majoranaUnit, Complex.conj_ofReal]
@[simp] theorem algStar_majoranaB (N : ℕ) (j : Fin N) : algStar N (majoranaB N j) =
    majoranaB N j := by rw [majoranaB_def, map_smulₛₗ, algStar_majoranaUnit, Complex.conj_ofReal]
/-- Each sublattice-A Majorana operator squares to `(1 / 2 : ℂ) • 1`. -/
theorem majoranaA_sq (N : ℕ) (j : Fin N) : majoranaA N j * majoranaA N j = (1 / 2 : ℂ) • 1 := by
  rw [majoranaA_def, smul_mul_smul_comm, majoranaUnit_sq, inv_sqrt_two_sq]
/-- Each sublattice-B Majorana operator squares to `(1 / 2 : ℂ) • 1`. -/
theorem majoranaB_sq (N : ℕ) (j : Fin N) : majoranaB N j * majoranaB N j = (1 / 2 : ℂ) • 1 := by
  rw [majoranaB_def, smul_mul_smul_comm, majoranaUnit_sq, inv_sqrt_two_sq]
/-- Anticommutation relation `{a_j, a_l} = δ_{j,l}` on sublattice A. -/
theorem majoranaA_anticomm (N : ℕ) (j l : Fin N) : majoranaA N j * majoranaA N l +
    majoranaA N l * majoranaA N j = if j = l then 1 else 0 := by
  by_cases h : j = l; · subst h; rw [majoranaA_sq]; simp; module
  simp [h, majoranaA_def, ← smul_add,
    majoranaUnit_anticomm (idx_ne (by omega : 2 * j.1 ≠ 2 * l.1))]
/-- Anticommutation relation `{b_j, b_l} = δ_{j,l}` on sublattice B. -/
theorem majoranaB_anticomm (N : ℕ) (j l : Fin N) : majoranaB N j * majoranaB N l +
    majoranaB N l * majoranaB N j = if j = l then 1 else 0 := by
  by_cases h : j = l; · subst h; rw [majoranaB_sq]; simp; module
  simp [h, majoranaB_def, ← smul_add,
    majoranaUnit_anticomm (idx_ne (by omega : 2 * j.1 + 1 ≠ 2 * l.1 + 1))]
/-- Sublattice-A and sublattice-B Majorana operators anticommute: `a_j b_l + b_l a_j = 0`. -/
theorem majoranaA_majoranaB_anticomm (N : ℕ) (j l : Fin N) :
    majoranaA N j * majoranaB N l + majoranaB N l * majoranaA N j = 0 := by
  rw [majoranaA_def, majoranaB_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add,
    majoranaUnit_anticomm (idx_ne (by omega : 2 * j.1 ≠ 2 * l.1 + 1)), smul_zero]
/-- Anticommutation swap identity `a_j b_l = -(b_l a_j)` between sublattices A and B. -/
theorem majoranaA_mul_majoranaB_comm (N : ℕ) (j l : Fin N) : majoranaA N j * majoranaB N l =
    -(majoranaB N l * majoranaA N j) :=
  eq_neg_of_add_eq_zero_left (majoranaA_majoranaB_anticomm N j l)
private lemma majoranaB_mul_majoranaA_comm (N : ℕ) (j l : Fin N) : majoranaB N j * majoranaA N l =
    -(majoranaA N l * majoranaB N j) :=
  eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm N l j)
private lemma majoranaA_mul_comm_neg {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    majoranaA N j * majoranaA N l = -(majoranaA N l * majoranaA N j) :=
  eq_neg_of_add_eq_zero_left (by simpa [h] using majoranaA_anticomm N j l)
private lemma majoranaB_mul_comm_neg {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    majoranaB N j * majoranaB N l = -(majoranaB N l * majoranaB N j) :=
  eq_neg_of_add_eq_zero_left (by simpa [h] using majoranaB_anticomm N j l)
end CliffordAndMajorana

section FermionicCAR
/-- Spinless fermionic annihilation operator `c_j = (u_{2j} + i u_{2j+1}) / 2` on site `j`. -/
noncomputable def fermiC (N : ℕ) (j : Fin N) : KitaevAlg N := (1 / 2 : ℂ) •
  (majoranaUnit N ⟨2 * j.1, by omega⟩ + Complex.I • majoranaUnit N ⟨2 * j.1 + 1, by omega⟩)
/-- Spinless fermionic creation operator `c_j^† = (c_j)^†` on site `j`. -/
noncomputable def fermiCDag (N : ℕ) (j : Fin N) : KitaevAlg N := algStar N (fermiC N j)
theorem fermiC_def (N : ℕ) (j : Fin N) : fermiC N j = (1 / 2 : ℂ) • (majoranaUnit N
    ⟨2 * j.1, by omega⟩ + Complex.I • majoranaUnit N ⟨2 * j.1 + 1, by omega⟩) := by rw [fermiC]
theorem fermiCDag_def (N : ℕ) (j : Fin N) : fermiCDag N j = algStar N (fermiC N j) := by
  rw [fermiCDag]
/-- The creation operator `fermiCDag N j` is the star-adjoint of `fermiC N j`. -/
theorem fermiCDag_eq (N : ℕ) (j : Fin N) : fermiCDag N j = (1 / 2 : ℂ) • (majoranaUnit N
    ⟨2 * j.1, by omega⟩ - Complex.I • majoranaUnit N ⟨2 * j.1 + 1, by omega⟩) := by
  rw [fermiCDag_def, fermiC_def, map_smulₛₗ, map_add, map_smulₛₗ, algStar_majoranaUnit,
    algStar_majoranaUnit, Complex.conj_I, neg_smul, ← sub_eq_add_neg, conj_half]
@[simp] theorem algStar_fermiC (N : ℕ) (j : Fin N) : algStar N (fermiC N j) = fermiCDag N j := by
  rw [fermiCDag_def]
@[simp] theorem algStar_fermiCDag (N : ℕ) (j : Fin N) :
    algStar N (fermiCDag N j) = fermiC N j := by rw [fermiCDag_def, algStar_algStar]
/-- Expresses the annihilation operator `c_j` in terms of `a_j` and `b_j`. -/
theorem fermiC_eq_majorana (N : ℕ) (j : Fin N) : fermiC N j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (majoranaA N j + Complex.I • majoranaB N j) := by
  rw [fermiC_def, majoranaA_def, majoranaB_def, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_right_comm _ Complex.I, inv_sqrt_two_sq]
/-- Expresses the creation operator `c_j†` in terms of `a_j` and `b_j`. -/
theorem fermiCDag_eq_majorana (N : ℕ) (j : Fin N) : fermiCDag N j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (majoranaA N j - Complex.I • majoranaB N j) := by
  simpa [map_smulₛₗ, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg] using
    congrArg (algStar N) (fermiC_eq_majorana N j)
/-- Expresses the Majorana operator `a_j` in terms of `c_j` and `c_j†`. -/
theorem majoranaA_eq_fermi (N : ℕ) (j : Fin N) : majoranaA N j =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (fermiC N j + fermiCDag N j) := by
  rw [fermiC_eq_majorana, fermiCDag_eq_majorana, ← smul_add, smul_smul, inv_sqrt_two_sq]; module
/-- Expresses the Majorana operator `b_j` in terms of `c_j` and `c_j†`. -/
theorem majoranaB_eq_fermi (N : ℕ) (j : Fin N) : majoranaB N j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (-Complex.I • fermiC N j + Complex.I • fermiCDag N j) := by
  rw [fermiC_eq_majorana, fermiCDag_eq_majorana, smul_comm (-Complex.I), smul_comm Complex.I,
    ← smul_add, smul_smul, inv_sqrt_two_sq]
  simp only [smul_add, smul_sub, smul_smul, neg_mul, I_mul_I]; module
private lemma majorana_self_bilin (N : ℕ) (j : Fin N) (s₁ s₂ : ℂ) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majoranaA N j + s₁ • majoranaB N j)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majoranaA N j + s₂ • majoranaB N j)) =
      ((1 + s₁ * s₂) / 4 : ℂ) • 1 + ((s₂ - s₁) / 2 : ℂ) • (majoranaA N j * majoranaB N j) := by
  rw [smul_mul_smul_comm, inv_sqrt_two_sq]; simp only [add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul, majoranaA_sq, majoranaB_sq, majoranaB_mul_majoranaA_comm, smul_add,
    smul_neg]; module
private lemma majorana_ne_bilin_add {N : ℕ} {j l : Fin N} (h : j ≠ l) (s₁ s₂ t₁ t₂ : ℂ) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majoranaA N j + s₁ • majoranaB N j)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majoranaA N l + s₂ • majoranaB N l)) +
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majoranaA N l + t₁ • majoranaB N l)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majoranaA N j + t₂ • majoranaB N j)) =
      ((s₂ - t₁) / 2 : ℂ) • (majoranaA N j * majoranaB N l) + ((s₁ - t₂) / 2 : ℂ) •
      (majoranaB N j * majoranaA N l) + ((s₁ * s₂ - t₁ * t₂) / 2 : ℂ) •
      (majoranaB N j * majoranaB N l) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, inv_sqrt_two_sq, ← smul_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, majoranaA_mul_comm_neg h.symm,
    majoranaB_mul_comm_neg h.symm, majoranaA_mul_majoranaB_comm N l j,
    majoranaB_mul_majoranaA_comm N l j, smul_neg, smul_add, smul_smul]; module
private lemma fermiCDag_mul_fermiC_self (N : ℕ) (j : Fin N) : fermiCDag N j * fermiC N j =
    (1 / 2 : ℂ) • (1 : KitaevAlg N) + Complex.I • (majoranaA N j * majoranaB N j) := by
  simp only [fermiCDag_eq_majorana, fermiC_eq_majorana, sub_eq_add_neg, ← neg_smul]
  rw [majorana_self_bilin, neg_mul, I_mul_I]; module
/-- Canonical anticommutation relation `{c_j, c_l†} = δ_{j,l}`. -/
theorem fermiC_mul_fermiCDag_add (N : ℕ) (j l : Fin N) :
    fermiC N j * fermiCDag N l + fermiCDag N l * fermiC N j = if j = l then 1 else 0 := by
  simp only [fermiC_eq_majorana, fermiCDag_eq_majorana, sub_eq_add_neg, ← neg_smul]
  by_cases h : j = l
  · subst h; rw [majorana_self_bilin, majorana_self_bilin, mul_neg, neg_mul, I_mul_I]
    simp only [↓reduceIte]; module
  · rw [majorana_ne_bilin_add h]; simp [h]
@[simp] theorem fermiC_sq (N : ℕ) (j : Fin N) : fermiC N j * fermiC N j = 0 := by
  rw [fermiC_eq_majorana, majorana_self_bilin, I_mul_I]; simp
@[simp] theorem fermiCDag_sq (N : ℕ) (j : Fin N) : fermiCDag N j * fermiCDag N j = 0 := by
  simpa only [algStar_mul, algStar_fermiC, map_zero] using congrArg (algStar N) (fermiC_sq N j)
/-- Canonical anticommutation relation `{c_j, c_l} = 0`. -/
theorem fermiC_mul_fermiC_add (N : ℕ) (j l : Fin N) :
    fermiC N j * fermiC N l + fermiC N l * fermiC N j = 0 := by
  by_cases h : j = l; · subst h; rw [fermiC_sq, add_zero]
  simp only [fermiC_eq_majorana]; rw [majorana_ne_bilin_add h]; simp
/-- Canonical anticommutation relation `{c_j†, c_l†} = 0`. -/
theorem fermiCDag_mul_fermiCDag_add (N : ℕ) (j l : Fin N) : fermiCDag N j * fermiCDag N l +
    fermiCDag N l * fermiCDag N j = 0 := by
  simpa [add_comm] using congrArg (algStar N) (fermiC_mul_fermiC_add N l j)
end FermionicCAR

section SpinOperatorsAndJordanWigner
/-- Single-site parity factor `1 - 2 c_m^† c_m` in the Jordan-Wigner string. -/
noncomputable def jwFactor (N : ℕ) (m : Fin N) : KitaevAlg N :=
  1 - (2 : ℂ) • (fermiCDag N m * fermiC N m)
theorem jwFactor_def (N : ℕ) (m : Fin N) :
    jwFactor N m = 1 - (2 : ℂ) • (fermiCDag N m * fermiC N m) := by rw [jwFactor]
private lemma jwFactor_eq_majorana_pair (N : ℕ) (j : Fin N) : jwFactor N j =
    (-(2 * Complex.I)) • (majoranaA N j * majoranaB N j) := by
  rw [jwFactor_def, fermiCDag_mul_fermiC_self]; module
@[simp] theorem algStar_jwFactor (N : ℕ) (m : Fin N) :
    algStar N (jwFactor N m) = jwFactor N m := by
  rw [jwFactor_def, map_sub, algStar_one, map_smulₛₗ, algStar_mul, algStar_fermiC,
    algStar_fermiCDag, map_ofNat]
private lemma pair_comm_of_anticomm {R : Type*} [Ring R] {a b g : R} (hag : a * g = -(g * a))
    (hbg : b * g = -(g * b)) : a * b * g = g * (a * b) := by
  rw [mul_assoc, hbg, mul_neg, ← mul_assoc, hag, neg_mul, neg_neg, mul_assoc]
@[simp] theorem jwFactor_sq (N : ℕ) (m : Fin N) : jwFactor N m * jwFactor N m = 1 := by
  rw [jwFactor_eq_majorana_pair, smul_mul_smul_comm, mul_assoc (majoranaA N m),
    ← mul_assoc (majoranaB N m), majoranaB_mul_majoranaA_comm]
  simp only [neg_mul, mul_neg, mul_assoc (majoranaA N m), majoranaB_sq, mul_smul_comm, mul_one,
    majoranaA_sq, ← neg_smul, smul_smul, neg_neg]
  rw [show -(2 * Complex.I * (2 * Complex.I) * (1 / 2 * (1 / 2) : ℂ)) = 1 by
    linear_combination -I_mul_I, one_smul]
private lemma jwFactor_comm_majorana_of_ne {N : ℕ} {m l : Fin N} (h : m ≠ l) :
    jwFactor N m * majoranaA N l = majoranaA N l * jwFactor N m ∧
      jwFactor N m * majoranaB N l = majoranaB N l * jwFactor N m := by
  rw [jwFactor_eq_majorana_pair]; simp only [smul_mul_assoc, mul_smul_comm]
  exact ⟨congrArg _ (pair_comm_of_anticomm (majoranaA_mul_comm_neg h)
    (majoranaB_mul_majoranaA_comm N m l)), congrArg _ (pair_comm_of_anticomm
    (majoranaA_mul_majoranaB_comm N m l) (majoranaB_mul_comm_neg h))⟩
private lemma jwFactor_anticomm_majorana {N : ℕ} (m : Fin N) :
    jwFactor N m * majoranaA N m = -(majoranaA N m * jwFactor N m) ∧
      jwFactor N m * majoranaB N m = -(majoranaB N m * jwFactor N m) := by
  rw [jwFactor_eq_majorana_pair]; simp only [smul_mul_assoc, mul_smul_comm, ← smul_neg]
  refine ⟨congrArg _ (by rw [mul_assoc, majoranaB_mul_majoranaA_comm, mul_neg]), congrArg _ ?_⟩
  rw [mul_assoc, majoranaB_sq, ← mul_assoc, majoranaB_mul_majoranaA_comm, neg_mul, neg_neg,
    mul_assoc, majoranaB_sq]
/-- Jordan-Wigner on-site parity factors `1 - 2 c_m† c_m` pairwise commute. -/
theorem jwFactor_comm (N : ℕ) (m k : Fin N) :
    jwFactor N m * jwFactor N k = jwFactor N k * jwFactor N m := by
  by_cases h : m = k; · subst h; rfl
  rw [jwFactor_eq_majorana_pair N k, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    (jwFactor_comm_majorana_of_ne h).1, mul_assoc, (jwFactor_comm_majorana_of_ne h).2,
    ← mul_assoc]
private noncomputable def jwPrefix (N : ℕ) : ℕ → KitaevAlg N
  | 0 => 1
  | k + 1 => if hk : k < N then jwPrefix N k * jwFactor N ⟨k, hk⟩ else jwPrefix N k
/-- Jordan-Wigner string `∏_{m < j} (1 - 2 c_m^† c_m)` attached to site `j : Fin N`. -/
noncomputable def jwString (N : ℕ) (j : Fin N) : KitaevAlg N := jwPrefix N j.1
private lemma jwPrefix_comm_of {N k : ℕ} {x : KitaevAlg N}
    (h : ∀ m : Fin N, m.1 < k → jwFactor N m * x = x * jwFactor N m) :
    jwPrefix N k * x = x * jwPrefix N k := by
  induction k with | zero => simp [jwPrefix] | succ k ih =>
  have ih' := ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm); rw [jwPrefix]; split_ifs with hk
  · rw [mul_assoc, h ⟨k, hk⟩ (Nat.lt_succ_self k), ← mul_assoc, ih', mul_assoc]
  · exact ih'
private lemma jwPrefix_comm_jwFactor (N k : ℕ) (m : Fin N) : jwPrefix N k * jwFactor N m =
    jwFactor N m * jwPrefix N k := jwPrefix_comm_of fun k _ ↦ jwFactor_comm N k m
/-- Jordan-Wigner parity strings `K_j` pairwise commute. -/
theorem jwString_comm (N : ℕ) (j l : Fin N) : jwString N j * jwString N l =
    jwString N l * jwString N j :=
  (jwPrefix_comm_of fun m _ ↦ (jwPrefix_comm_jwFactor N j.1 m).symm).symm
@[simp] theorem algStar_jwString (N : ℕ) (j : Fin N) :
    algStar N (jwString N j) = jwString N j := by
  change algStar N (jwPrefix N j.1) = jwPrefix N j.1; induction j.1 with
  | zero => simp [jwPrefix] | succ k ih => rw [jwPrefix]; split_ifs <;>
    first | exact ih | rw [algStar_mul, algStar_jwFactor, ih, jwPrefix_comm_jwFactor]
@[simp] theorem jwString_sq (N : ℕ) (j : Fin N) : jwString N j * jwString N j = 1 := by
  change jwPrefix N j.1 * jwPrefix N j.1 = 1; induction j.1 with
  | zero => simp [jwPrefix] | succ k ih => rw [jwPrefix]; split_ifs <;> first | exact ih |
    rw [mul_assoc, ← mul_assoc (jwFactor N _), ← jwPrefix_comm_jwFactor, mul_assoc, jwFactor_sq,
      mul_one, ih]
/-- At site `0`, the Jordan-Wigner string `jwString` equals `1`. -/
theorem jwString_zero {N : ℕ} (h : 0 < N) : jwString N ⟨0, h⟩ = 1 := by rw [jwString, jwPrefix]
/-- Recurrence `K_{j+1} = K_j (1 - 2 c_j† c_j)` for the Jordan-Wigner string. -/
theorem jwString_succ {N : ℕ} (j : Fin (N - 1)) : jwString N ⟨j.1 + 1, by omega⟩ =
    jwString N ⟨j.1, by omega⟩ * jwFactor N ⟨j.1, by omega⟩ := by
  simp [jwString, jwPrefix, show j.1 < N by omega]
private lemma jwPrefix_sign {N : ℕ} (k : ℕ) (m : Fin N) {x : KitaevAlg N}
    (ha : jwFactor N m * x = -(x * jwFactor N m))
    (hc : ∀ n : Fin N, n ≠ m → jwFactor N n * x = x * jwFactor N n) :
    jwPrefix N k * x = (if m.1 < k then (-1 : ℂ) else 1) • (x * jwPrefix N k) := by
  induction k with | zero => simp [jwPrefix] | succ k ih =>
  rw [jwPrefix]; by_cases hkn : k < N
  · simp only [hkn, ↓reduceDIte]; by_cases hmk : m.1 = k
    · obtain rfl : (⟨k, hkn⟩ : Fin N) = m := Fin.ext hmk.symm
      rw [mul_assoc, ha, mul_neg, ← mul_assoc, ih]; simp [mul_assoc]
    · rw [mul_assoc, hc ⟨k, hkn⟩ (idx_ne (Ne.symm hmk)), ← mul_assoc, ih, smul_mul_assoc,
        mul_assoc]; simp only [show m.1 < k + 1 ↔ m.1 < k by omega]
  · simp only [hkn, ↓reduceDIte, ih, show m.1 < k + 1 ↔ m.1 < k by omega]
private lemma jwString_comm_majorana_of_le {N : ℕ} {j l : Fin N} (h : j.1 ≤ l.1) :
    jwString N j * majoranaA N l = majoranaA N l * jwString N j ∧
      jwString N j * majoranaB N l = majoranaB N l * jwString N j := by
  have ha := jwFactor_anticomm_majorana l; have hc (n) := @jwFactor_comm_majorana_of_ne N n l
  simp [jwString, jwPrefix_sign j.1 l ha.1 fun n hn ↦ (hc n hn).1,
    jwPrefix_sign j.1 l ha.2 fun n hn ↦ (hc n hn).2, show ¬l.1 < j.1 by omega]
private lemma jwString_anticomm_majorana_of_lt {N : ℕ} {j l : Fin N} (h : j.1 < l.1) :
    jwString N l * majoranaA N j = -(majoranaA N j * jwString N l) ∧
      jwString N l * majoranaB N j = -(majoranaB N j * jwString N l) := by
  have ha := jwFactor_anticomm_majorana j; have hc (n) := @jwFactor_comm_majorana_of_ne N n j
  simp [jwString, jwPrefix_sign l.1 j ha.1 fun n hn ↦ (hc n hn).1,
    jwPrefix_sign l.1 j ha.2 fun n hn ↦ (hc n hn).2, h]
/-- `K_j` commutes with `c_l` whenever `j ≤ l`. -/
theorem jwString_comm_fermiC_of_le {N : ℕ} {j l : Fin N} (hjl : j.1 ≤ l.1) :
    jwString N j * fermiC N l = fermiC N l * jwString N j := by
  have hc := jwString_comm_majorana_of_le hjl; rw [fermiC_eq_majorana]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hc.1, hc.2]
/-- `K_j` commutes with `c_l†` whenever `j ≤ l`. -/
theorem jwString_comm_fermiCDag_of_le {N : ℕ} {j l : Fin N} (hjl : j.1 ≤ l.1) :
    jwString N j * fermiCDag N l = fermiCDag N l * jwString N j := by
  simpa only [algStar_mul, algStar_jwString, algStar_fermiC] using
    (congrArg (algStar N) (jwString_comm_fermiC_of_le hjl)).symm
/-- `K_l` anticommutes with `c_j` whenever `j < l`. -/
theorem jwString_anticomm_fermiC_of_lt {N : ℕ} {j l : Fin N} (hjl : j.1 < l.1) :
    jwString N l * fermiC N j = -(fermiC N j * jwString N l) := by
  have hc := jwString_anticomm_majorana_of_lt hjl; rw [fermiC_eq_majorana]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hc.1, hc.2, smul_neg, ← neg_add]
/-- `K_l` anticommutes with `c_j†` whenever `j < l`. -/
theorem jwString_anticomm_fermiCDag_of_lt {N : ℕ} {j l : Fin N} (hjl : j.1 < l.1) :
    jwString N l * fermiCDag N j = -(fermiCDag N j * jwString N l) := by
  simpa only [algStar_mul, algStar_jwString, algStar_fermiC, map_neg, neg_neg] using
    (congrArg (fun x ↦ -(algStar N x)) (jwString_anticomm_fermiC_of_lt hjl)).symm
/-- Jordan-Wigner spin-1/2 operator `S^z_j = c_j^† c_j - 1/2`. -/
noncomputable def spinZ (N : ℕ) (j : Fin N) : KitaevAlg N :=
  fermiCDag N j * fermiC N j - (1 / 2 : ℂ) • 1
/-- Jordan-Wigner spin-1/2 operator `S^x_j = (1/2) K_j (c_j^† + c_j)`. -/
noncomputable def spinX (N : ℕ) (j : Fin N) : KitaevAlg N :=
  (1 / 2 : ℂ) • (jwString N j * (fermiCDag N j + fermiC N j))
/-- Jordan-Wigner spin-1/2 operator `S^y_j = (1/(2i)) K_j (c_j^† - c_j)`. -/
noncomputable def spinY (N : ℕ) (j : Fin N) : KitaevAlg N :=
  (1 / (2 * Complex.I)) • (jwString N j * (fermiCDag N j - fermiC N j))
theorem spinZ_def (N : ℕ) (j : Fin N) :
    spinZ N j = fermiCDag N j * fermiC N j - (1 / 2 : ℂ) • 1 := by rw [spinZ]
theorem spinX_def (N : ℕ) (j : Fin N) :
    spinX N j = (1 / 2 : ℂ) • (jwString N j * (fermiCDag N j + fermiC N j)) := by rw [spinX]
theorem spinY_def (N : ℕ) (j : Fin N) : spinY N j =
    (1 / (2 * Complex.I)) • (jwString N j * (fermiCDag N j - fermiC N j)) := by rw [spinY]
private lemma spinZ_eq_neg_half_jwFactor (N : ℕ) (j : Fin N) :
    spinZ N j = (-(1 / 2 : ℂ)) • jwFactor N j := by rw [spinZ_def, jwFactor_def]; module
private lemma spinZ_eq_majorana (N : ℕ) (j : Fin N) :
    spinZ N j = Complex.I • (majoranaA N j * majoranaB N j) := by
  rw [spinZ_def, fermiCDag_mul_fermiC_self]; module
private lemma spinX_eq_majorana (N : ℕ) (j : Fin N) : spinX N j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (jwString N j * majoranaA N j) := by rw [spinX_def, majoranaA_eq_fermi,
  add_comm (fermiCDag N j), mul_smul_comm, smul_smul, inv_sqrt_two_sq]
private lemma spinY_eq_majorana (N : ℕ) (j : Fin N) :
    spinY N j = (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • (jwString N j * majoranaB N j) := by
  rw [spinY_def, majoranaB_eq_fermi, show -Complex.I • fermiC N j + Complex.I • fermiCDag N j =
      Complex.I • (fermiCDag N j - fermiC N j) by module, mul_smul_comm, mul_smul_comm,
    smul_smul, smul_smul]; congr 1
  rw [neg_mul, inv_sqrt_two_sq]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
@[simp] theorem algStar_spinZ (N : ℕ) (j : Fin N) : algStar N (spinZ N j) = spinZ N j := by
  rw [spinZ_def, map_sub, algStar_mul, algStar_fermiC, algStar_fermiCDag, map_smulₛₗ,
    algStar_one, conj_half]
@[simp] theorem algStar_spinX (N : ℕ) (j : Fin N) : algStar N (spinX N j) = spinX N j := by
  rw [spinX_eq_majorana, map_smulₛₗ, Complex.conj_ofReal, algStar_mul, algStar_jwString,
    algStar_majoranaA, (jwString_comm_majorana_of_le le_rfl).1]
@[simp] theorem algStar_spinY (N : ℕ) (j : Fin N) : algStar N (spinY N j) = spinY N j := by
  rw [spinY_eq_majorana, map_smulₛₗ, map_neg, Complex.conj_ofReal, algStar_mul, algStar_jwString,
    algStar_majoranaB, (jwString_comm_majorana_of_le le_rfl).2]
private lemma jwSelf_mul {N : ℕ} (j : Fin N) {g h : KitaevAlg N}
    (hc : jwString N j * g = g * jwString N j) :
    (jwString N j * g) * (jwString N j * h) = g * h := by
  rw [mul_assoc, ← mul_assoc g, ← hc, mul_assoc, ← mul_assoc (jwString N j), jwString_sq, one_mul]
/-- Spin-1/2 normalization `(S_j^z)² = (1/4) • 1`. -/
theorem spinZ_sq (N : ℕ) (j : Fin N) : spinZ N j * spinZ N j = (1 / 4 : ℂ) • 1 := by
  rw [spinZ_eq_neg_half_jwFactor, smul_mul_smul_comm, jwFactor_sq]; norm_num
/-- Spin-1/2 normalization `(S_j^x)² = (1/4) • 1`. -/
theorem spinX_sq (N : ℕ) (j : Fin N) : spinX N j * spinX N j = (1 / 4 : ℂ) • 1 := by
  rw [spinX_eq_majorana, smul_mul_smul_comm, inv_sqrt_two_sq,
    jwSelf_mul j (jwString_comm_majorana_of_le le_rfl).1, majoranaA_sq, smul_smul]; norm_num
/-- Spin-1/2 normalization `(S_j^y)² = (1/4) • 1`. -/
theorem spinY_sq (N : ℕ) (j : Fin N) : spinY N j * spinY N j = (1 / 4 : ℂ) • 1 := by
  rw [spinY_eq_majorana, smul_mul_smul_comm, neg_mul_neg, inv_sqrt_two_sq,
    jwSelf_mul j (jwString_comm_majorana_of_le le_rfl).2, majoranaB_sq, smul_smul]; norm_num
private lemma su2_comm_of_mul {N : ℕ} {a b c : KitaevAlg N} (ha : algStar N a = a)
    (hb : algStar N b = b) (hc : algStar N c = c) (hab : a * b = (Complex.I / 2 : ℂ) • c) :
    a * b - b * a = Complex.I • c := by
  have hba : b * a = -(Complex.I / 2 : ℂ) • c := by
    simpa [ha, hb, hc, map_div₀, map_ofNat, neg_div] using congrArg (algStar N) hab
  rw [hab, hba]; module
private lemma su2_cyclic_of_mul {N : ℕ} {a b c : KitaevAlg N} (ha : algStar N a = a)
    (hb : algStar N b = b) (hc : algStar N c = c) (ha2 : a * a = (1 / 4 : ℂ) • 1)
    (hab : a * b = (Complex.I / 2 : ℂ) • c) : c * a = (Complex.I / 2 : ℂ) • b := by
  have h1 := congrArg (fun x ↦ (-2 * Complex.I) • (a * x)) hab
  rw [← mul_assoc, ha2, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, smul_smul,
    show (-2 * Complex.I) * (1 / 4 : ℂ) = -(Complex.I / 2) by ring,
    show (-2 * Complex.I) * (Complex.I / 2 : ℂ) = 1 by linear_combination -I_mul_I, one_smul]
    at h1
  simpa [ha, hb, hc, map_div₀, map_ofNat, neg_div] using congrArg (algStar N) h1.symm
/-- On-site Pauli product `S_j^x S_j^y = (i/2) S_j^z`. -/
theorem spinX_mul_spinY_self (N : ℕ) (j : Fin N) :
    spinX N j * spinY N j = (Complex.I / 2 : ℂ) • spinZ N j := by
  rw [spinX_eq_majorana, spinY_eq_majorana, spinZ_eq_majorana, smul_mul_smul_comm, mul_neg,
    inv_sqrt_two_sq, jwSelf_mul j (jwString_comm_majorana_of_le le_rfl).1, smul_smul]
  congr 1; linear_combination -I_mul_I / 2
/-- On-site `su(2)` commutator `[S_j^x, S_j^y] = i S_j^z`. -/
theorem spinX_comm_spinY_self (N : ℕ) (j : Fin N) :
    spinX N j * spinY N j - spinY N j * spinX N j = Complex.I • spinZ N j := su2_comm_of_mul
  (algStar_spinX N j) (algStar_spinY N j) (algStar_spinZ N j) (spinX_mul_spinY_self N j)
/-- On-site Pauli product `S_j^z S_j^x = (i/2) S_j^y`. -/
theorem spinZ_mul_spinX_self (N : ℕ) (j : Fin N) :
    spinZ N j * spinX N j = (Complex.I / 2 : ℂ) • spinY N j :=
  su2_cyclic_of_mul (algStar_spinX N j) (algStar_spinY N j) (algStar_spinZ N j)
    (spinX_sq N j) (spinX_mul_spinY_self N j)
/-- On-site `su(2)` commutator `[S_j^z, S_j^x] = i S_j^y`. -/
theorem spinZ_comm_spinX_self (N : ℕ) (j : Fin N) :
    spinZ N j * spinX N j - spinX N j * spinZ N j = Complex.I • spinY N j := su2_comm_of_mul
  (algStar_spinZ N j) (algStar_spinX N j) (algStar_spinY N j) (spinZ_mul_spinX_self N j)
/-- On-site Pauli product `S_j^y S_j^z = (i/2) S_j^x`. -/
theorem spinY_mul_spinZ_self (N : ℕ) (j : Fin N) :
    spinY N j * spinZ N j = (Complex.I / 2 : ℂ) • spinX N j :=
  su2_cyclic_of_mul (algStar_spinZ N j) (algStar_spinX N j) (algStar_spinY N j)
    (spinZ_sq N j) (spinZ_mul_spinX_self N j)
/-- On-site `su(2)` commutator `[S_j^y, S_j^z] = i S_j^x`. -/
theorem spinY_comm_spinZ_self (N : ℕ) (j : Fin N) :
    spinY N j * spinZ N j - spinZ N j * spinY N j = Complex.I • spinX N j := su2_comm_of_mul
  (algStar_spinY N j) (algStar_spinZ N j) (algStar_spinX N j) (spinY_mul_spinZ_self N j)
/-- Spin-`z` operators commute across all sites. -/
theorem spinZ_comm_spinZ (N : ℕ) (j l : Fin N) :
    spinZ N j * spinZ N l = spinZ N l * spinZ N j := by
  rw [spinZ_eq_neg_half_jwFactor, spinZ_eq_neg_half_jwFactor, smul_mul_smul_comm,
    smul_mul_smul_comm, jwFactor_comm N j l, mul_comm (-(1 / 2 : ℂ))]
/-- Spin-`z` and spin-`x` operators commute on distinct sites. -/
theorem spinZ_comm_spinX_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinZ N j * spinX N l = spinX N l * spinZ N j := by
  rw [spinZ_eq_neg_half_jwFactor, spinX_eq_majorana, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (-(1 / 2 : ℂ)), ← mul_assoc, jwString, ← jwPrefix_comm_jwFactor, mul_assoc,
    (jwFactor_comm_majorana_of_ne h).1, ← mul_assoc]
/-- Spin-`z` and spin-`y` operators commute on distinct sites. -/
theorem spinZ_comm_spinY_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinZ N j * spinY N l = spinY N l * spinZ N j := by
  rw [spinZ_eq_neg_half_jwFactor, spinY_eq_majorana, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (-(1 / 2 : ℂ)), ← mul_assoc, jwString, ← jwPrefix_comm_jwFactor, mul_assoc,
    (jwFactor_comm_majorana_of_ne h).2, ← mul_assoc]
private lemma jwSmulProd_comm_of_lt {N : ℕ} {j l : Fin N} {c₁ c₂ : ℂ} {x y : KitaevAlg N}
    (hax : jwString N l * x = -(x * jwString N l))
    (hcy : jwString N j * y = y * jwString N j) (hxy : x * y = -(y * x)) :
    c₁ • (jwString N j * x) * (c₂ • (jwString N l * y)) =
      c₂ • (jwString N l * y) * (c₁ • (jwString N j * x)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c₁ c₂]; congr 1
  rw [mul_assoc (jwString N j), ← mul_assoc x, neg_eq_iff_eq_neg.mp hax.symm, neg_mul, mul_neg,
    mul_assoc, ← mul_assoc (jwString N j), jwString_comm N j l, mul_assoc (jwString N l), hxy]
  simp only [mul_neg, neg_neg, ← mul_assoc (jwString N j), hcy, mul_assoc]
/-- Spin-`x` operators commute on distinct sites. -/
theorem spinX_comm_spinX_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinX N j * spinX N l = spinX N l * spinX N j := by
  wlog hlt : j.1 < l.1; · exact (this h.symm (by have := Fin.val_ne_of_ne h; omega)).symm
  rw [spinX_eq_majorana, spinX_eq_majorana]; exact jwSmulProd_comm_of_lt
    (jwString_anticomm_majorana_of_lt hlt).1 (jwString_comm_majorana_of_le hlt.le).1
    (majoranaA_mul_comm_neg h)
/-- Spin-`y` operators commute on distinct sites. -/
theorem spinY_comm_spinY_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinY N j * spinY N l = spinY N l * spinY N j := by
  wlog hlt : j.1 < l.1; · exact (this h.symm (by have := Fin.val_ne_of_ne h; omega)).symm
  rw [spinY_eq_majorana, spinY_eq_majorana]; exact jwSmulProd_comm_of_lt
    (jwString_anticomm_majorana_of_lt hlt).2 (jwString_comm_majorana_of_le hlt.le).2
    (majoranaB_mul_comm_neg h)
/-- Spin-`x` and spin-`y` operators commute on distinct sites. -/
theorem spinX_comm_spinY_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinX N j * spinY N l = spinY N l * spinX N j := by
  rw [spinX_eq_majorana, spinY_eq_majorana]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · exact jwSmulProd_comm_of_lt (jwString_anticomm_majorana_of_lt hlt).1
      (jwString_comm_majorana_of_le hlt.le).2 (majoranaA_mul_majoranaB_comm N j l)
  · exact (jwSmulProd_comm_of_lt (jwString_anticomm_majorana_of_lt hlt).2
      (jwString_comm_majorana_of_le hlt.le).1 (majoranaB_mul_majoranaA_comm N l j)).symm
/-- Spin-`x` and spin-`z` operators commute on distinct sites. -/
theorem spinX_comm_spinZ_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinX N j * spinZ N l = spinZ N l * spinX N j := (spinZ_comm_spinX_of_ne h.symm).symm
/-- Spin-`y` and spin-`z` operators commute on distinct sites. -/
theorem spinY_comm_spinZ_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinY N j * spinZ N l = spinZ N l * spinY N j := (spinZ_comm_spinY_of_ne h.symm).symm
/-- Spin-`y` and spin-`x` operators commute on distinct sites. -/
theorem spinY_comm_spinX_of_ne {N : ℕ} {j l : Fin N} (h : j ≠ l) :
    spinY N j * spinX N l = spinX N l * spinY N j := (spinX_comm_spinY_of_ne h.symm).symm
end SpinOperatorsAndJordanWigner

section Hamiltonians
/-- Transverse-field XY spin-1/2 chain Hamiltonian on `N` sites. -/
noncomputable def xyHamiltonian (N : ℕ) (h Jx Jy : ℝ) : KitaevAlg N :=
  -(h : ℂ) • ∑ j : Fin N, spinZ N j - ∑ j : Fin (N - 1),
    ((Jx : ℂ) • (spinX N ⟨j.1, by omega⟩ * spinX N ⟨j.1 + 1, by omega⟩) +
      (Jy : ℂ) • (spinY N ⟨j.1, by omega⟩ * spinY N ⟨j.1 + 1, by omega⟩))
theorem xyHamiltonian_def (N : ℕ) (h Jx Jy : ℝ) : xyHamiltonian N h Jx Jy =
    -(h : ℂ) • ∑ j : Fin N, spinZ N j - ∑ j : Fin (N - 1),
      ((Jx : ℂ) • (spinX N ⟨j.1, by omega⟩ * spinX N ⟨j.1 + 1, by omega⟩) +
        (Jy : ℂ) • (spinY N ⟨j.1, by omega⟩ * spinY N ⟨j.1 + 1, by omega⟩)) := by
  rw [xyHamiltonian]
/-- Repaired Hermitian Kitaev chain Hamiltonian on `N` sites with `c_j c_{j+1}` pairing. -/
noncomputable def kitaevHamiltonian (N : ℕ) (μ t Δ : ℝ) : KitaevAlg N :=
  -(μ : ℂ) • ∑ j : Fin N, (fermiCDag N j * fermiC N j - (1 / 2 : ℂ) • 1) -
    (t : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiC N ⟨j.1, by omega⟩ +
      fermiCDag N ⟨j.1, by omega⟩ * fermiC N ⟨j.1 + 1, by omega⟩) +
    (Δ : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiCDag N ⟨j.1, by omega⟩ +
      fermiC N ⟨j.1, by omega⟩ * fermiC N ⟨j.1 + 1, by omega⟩)
theorem kitaevHamiltonian_def (N : ℕ) (μ t Δ : ℝ) : kitaevHamiltonian N μ t Δ =
    -(μ : ℂ) • ∑ j : Fin N, (fermiCDag N j * fermiC N j - (1 / 2 : ℂ) • 1) -
      (t : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiC N ⟨j.1, by omega⟩ +
        fermiCDag N ⟨j.1, by omega⟩ * fermiC N ⟨j.1 + 1, by omega⟩) +
      (Δ : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiCDag N ⟨j.1, by omega⟩
        + fermiC N ⟨j.1, by omega⟩ * fermiC N ⟨j.1 + 1, by omega⟩) := by rw [kitaevHamiltonian]
/-- Literal source expression for the Kitaev pairing with `c_{j+1} c_j`. -/
noncomputable def kitaevHamiltonianSource (N : ℕ) (μ t Δ : ℝ) : KitaevAlg N :=
  -(μ : ℂ) • ∑ j : Fin N, (fermiCDag N j * fermiC N j - (1 / 2 : ℂ) • 1) -
    (t : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiC N ⟨j.1, by omega⟩ +
      fermiCDag N ⟨j.1, by omega⟩ * fermiC N ⟨j.1 + 1, by omega⟩) +
    (Δ : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiCDag N ⟨j.1, by omega⟩ +
      fermiC N ⟨j.1 + 1, by omega⟩ * fermiC N ⟨j.1, by omega⟩)
theorem kitaevHamiltonianSource_def (N : ℕ) (μ t Δ : ℝ) : kitaevHamiltonianSource N μ t Δ =
    -(μ : ℂ) • ∑ j : Fin N, (fermiCDag N j * fermiC N j - (1 / 2 : ℂ) • 1) -
      (t : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiC N ⟨j.1, by omega⟩ +
        fermiCDag N ⟨j.1, by omega⟩ * fermiC N ⟨j.1 + 1, by omega⟩) +
      (Δ : ℂ) • ∑ j : Fin (N - 1), (fermiCDag N ⟨j.1 + 1, by omega⟩ * fermiCDag N ⟨j.1, by omega⟩
        + fermiC N ⟨j.1 + 1, by omega⟩ * fermiC N ⟨j.1, by omega⟩) := by
  rw [kitaevHamiltonianSource]
private lemma jwSucc_mul {N : ℕ} (j : Fin (N - 1)) {g h : KitaevAlg N}
    (hc : jwString N ⟨j.1, by omega⟩ * g = g * jwString N ⟨j.1, by omega⟩) :
    (jwString N ⟨j.1, by omega⟩ * g) * (jwString N ⟨j.1 + 1, by omega⟩ * h) =
      (g * jwFactor N ⟨j.1, by omega⟩) * h := by
  rw [jwString_succ j]; simp only [mul_assoc]
  rw [← mul_assoc g, ← hc, ← mul_assoc (jwString N _), ← mul_assoc (jwString N _), jwString_sq,
    one_mul]
/-- Nearest-neighbor Jordan-Wigner product `S_j^x S_{j+1}^x` in Majorana operators. -/
theorem spinX_mul_spinX_succ {N : ℕ} (j : Fin (N - 1)) :
    spinX N ⟨j.1, by omega⟩ * spinX N ⟨j.1 + 1, by omega⟩ = (-(Complex.I / 2 : ℂ)) •
      (majoranaB N ⟨j.1, by omega⟩ * majoranaA N ⟨j.1 + 1, by omega⟩) := by
  rw [spinX_eq_majorana, spinX_eq_majorana, smul_mul_smul_comm, inv_sqrt_two_sq,
    jwSucc_mul j (jwString_comm_majorana_of_le le_rfl).1, jwFactor_eq_majorana_pair]
  simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc (majoranaA N _), majoranaA_sq, one_mul,
    smul_smul]; congr 1; ring
/-- Nearest-neighbor Jordan-Wigner product `S_j^y S_{j+1}^y` in Majorana operators. -/
theorem spinY_mul_spinY_succ {N : ℕ} (j : Fin (N - 1)) :
    spinY N ⟨j.1, by omega⟩ * spinY N ⟨j.1 + 1, by omega⟩ = (Complex.I / 2 : ℂ) •
      (majoranaA N ⟨j.1, by omega⟩ * majoranaB N ⟨j.1 + 1, by omega⟩) := by
  rw [spinY_eq_majorana, spinY_eq_majorana, smul_mul_smul_comm, neg_mul_neg, inv_sqrt_two_sq,
    jwSucc_mul j (jwString_comm_majorana_of_le le_rfl).2, jwFactor_eq_majorana_pair]
  simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc (majoranaB N _),
    majoranaB_mul_majoranaA_comm, neg_mul, mul_assoc (majoranaA N _), majoranaB_sq, mul_one,
    smul_smul, ← neg_smul]; congr 1; ring
private lemma fermi_hop_eq_majorana {N : ℕ} {j0 j1 : Fin N} (hne : j0 ≠ j1) :
    fermiCDag N j1 * fermiC N j0 + fermiCDag N j0 * fermiC N j1 =
      Complex.I • (majoranaA N j0 * majoranaB N j1 - majoranaB N j0 * majoranaA N j1) := by
  simp only [fermiCDag_eq_majorana, fermiC_eq_majorana, sub_eq_add_neg, ← neg_smul]
  rw [majorana_ne_bilin_add hne.symm, majoranaA_mul_majoranaB_comm N j1 j0,
    majoranaB_mul_majoranaA_comm N j1 j0]; module
private lemma fermi_pair_eq_majorana {N : ℕ} {j0 j1 : Fin N} (hne : j0 ≠ j1) :
    fermiCDag N j1 * fermiCDag N j0 + fermiC N j0 * fermiC N j1 =
      Complex.I • (majoranaA N j0 * majoranaB N j1 + majoranaB N j0 * majoranaA N j1) := by
  simp only [fermiCDag_eq_majorana, fermiC_eq_majorana, sub_eq_add_neg, ← neg_smul]
  rw [majorana_ne_bilin_add hne.symm, majoranaA_mul_majoranaB_comm N j1 j0,
    majoranaB_mul_majoranaA_comm N j1 j0]; module
/-- Rewrites the Hermitian Kitaev Hamiltonian `kitaevHamiltonian` in the Majorana basis. -/
theorem kitaevHamiltonian_eq_majorana (N : ℕ) (μ t Δ : ℝ) : kitaevHamiltonian N μ t Δ =
    -(Complex.I * (μ : ℂ)) • ∑ j : Fin N, majoranaA N j * majoranaB N j +
      (Complex.I * ((Δ : ℂ) - t)) • ∑ j : Fin (N - 1),
        majoranaA N ⟨j.1, by omega⟩ * majoranaB N ⟨j.1 + 1, by omega⟩ +
      (Complex.I * ((Δ : ℂ) + t)) • ∑ j : Fin (N - 1),
        majoranaB N ⟨j.1, by omega⟩ * majoranaA N ⟨j.1 + 1, by omega⟩ := by
  have hhop (j : Fin (N - 1)) := fermi_hop_eq_majorana (N := N)
    (j0 := ⟨j.1, by omega⟩) (j1 := ⟨j.1 + 1, by omega⟩) (idx_ne (by omega))
  have hpair (j : Fin (N - 1)) := fermi_pair_eq_majorana (N := N)
    (j0 := ⟨j.1, by omega⟩) (j1 := ⟨j.1 + 1, by omega⟩) (idx_ne (by omega))
  rw [kitaevHamiltonian_def]; simp_rw [← spinZ_def, spinZ_eq_majorana, hhop, hpair, smul_sub,
    smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]; module
/-- Exact Jordan-Wigner equivalence between `xyHamiltonian` and `kitaevHamiltonian`. -/
theorem xyHamiltonian_eq_kitaevHamiltonian (N : ℕ) (h Jx Jy : ℝ) :
    xyHamiltonian N h Jx Jy = kitaevHamiltonian N h ((Jx + Jy) / 4) ((Jx - Jy) / 4) := by
  rw [xyHamiltonian_def, kitaevHamiltonian_eq_majorana]
  simp_rw [spinZ_eq_majorana, spinX_mul_spinX_succ, spinY_mul_spinY_succ, Finset.sum_add_distrib,
    smul_smul, ← Finset.smul_sum]; push_cast; module
/-- Effective hopping parameters `(2th, t^2 - Δ^2)` induced by spin-1/2 couplings `h, Jx, Jy`. -/
theorem xyHamiltonian_effective_couplings (h Jx Jy : ℝ) :
    2 * ((Jx + Jy) / 4) * h = h * (Jx + Jy) / 2 ∧
      ((Jx + Jy) / 4) ^ 2 - ((Jx - Jy) / 4) ^ 2 = Jx * Jy / 4 := ⟨by ring, by ring⟩
@[simp] theorem algStar_kitaevHamiltonian (N : ℕ) (μ t Δ : ℝ) :
    algStar N (kitaevHamiltonian N μ t Δ) = kitaevHamiltonian N μ t Δ := by
  simp only [kitaevHamiltonian_def, map_add, map_sub, map_smulₛₗ, map_sum, map_neg, algStar_mul,
    algStar_one, algStar_fermiC, algStar_fermiCDag, Complex.conj_ofReal, map_div₀, map_one,
    map_ofNat]
  congr 1 <;> [congr 2; congr 1] <;> exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
/-- The literal un-conjugated pairing Hamiltonian at `N = 2, Δ = 1` is not self-adjoint. -/
theorem algStar_kitaevHamiltonianSource_ne :
    algStar 2 (kitaevHamiltonianSource 2 0 0 1) ≠ kitaevHamiltonianSource 2 0 0 1 := by
  intro heq
  have hdiff : kitaevHamiltonianSource 2 0 0 1 - kitaevHamiltonian 2 0 0 1 =
      (2 : ℂ) • (fermiC 2 1 * fermiC 2 0) := by
    rw [kitaevHamiltonianSource_def, kitaevHamiltonian_def, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib, Fin.sum_univ_one]
    rw [show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl, add_sub_add_left_eq_sub,
      eq_neg_of_add_eq_zero_right (fermiC_mul_fermiC_add 2 1 0), sub_neg_eq_add,
      Complex.ofReal_one, one_smul, ← two_smul ℂ]
  have hs := congrArg (fun x ↦ algStar 2 x - x) hdiff
  rw [map_sub, algStar_kitaevHamiltonian, sub_sub_sub_cancel_right, heq, sub_self, map_smulₛₗ,
    algStar_mul, algStar_fermiC, map_ofNat, ← smul_sub] at hs
  have hstar : fermiCDag 2 0 * fermiCDag 2 1 = fermiC 2 1 * fermiC 2 0 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hs.symm).resolve_left (by norm_num))
  have hc0 : fermiC 2 0 * (fermiCDag 2 0 * fermiCDag 2 1) = 0 := by
    rw [hstar, ← mul_assoc, eq_neg_of_add_eq_zero_left (fermiC_mul_fermiC_add 2 0 1), neg_mul,
      mul_assoc, fermiC_sq, mul_zero, neg_zero]
  have hc1 : fermiCDag 2 1 = fermiCDag 2 0 * (fermiC 2 0 * fermiCDag 2 1) := by
    have hcar : fermiC 2 0 * fermiCDag 2 0 + fermiCDag 2 0 * fermiC 2 0 = 1 := by
      simpa using fermiC_mul_fermiCDag_add 2 0 0
    rw [← mul_assoc, eq_sub_of_add_eq hcar, sub_mul, one_mul, mul_assoc] at hc0
    exact sub_eq_zero.mp hc0
  have h01 : fermiC 2 0 * fermiCDag 2 1 = 0 := by
    have ha' := eq_neg_of_add_eq_zero_right (by simpa using fermiC_mul_fermiCDag_add 2 0 1)
    have h2 := congrArg (· * fermiC 2 0) hc1
    rw [mul_assoc, mul_assoc, ha', mul_neg, mul_neg, ← mul_assoc (fermiC 2 0), fermiC_sq,
      zero_mul, mul_zero, neg_zero] at h2
    exact neg_eq_zero.mp h2
  rw [h01, mul_zero] at hc1
  have : Nontrivial (CliffordAlgebra (TauCeti.realCliffordForm 0 (2 * 2))) :=
    Module.nontrivial_of_finrank_pos
      (by rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm]; positivity)
  have : Nontrivial (KitaevAlg 2) := (CliffordAlgebra.ofBaseChangeAux_injective _).nontrivial
  have h10 : (1 : KitaevAlg 2) = 0 := by
    simpa [hc1] using (fermiC_mul_fermiCDag_add 2 1 1).symm
  exact one_ne_zero h10
end Hamiltonians

section SublatticeAndBdG
private lemma sum_ite_dite {M ι : Type*} [AddCommMonoid M] [Fintype ι] {P : ι → Prop}
    [DecidablePred P] {Q : Prop} [Decidable Q] (f : ι → M) (a : Q → ι)
    (h1 : ∀ h : Q, ∀ x, P x ↔ x = a h) (h2 : ¬Q → ∀ x, ¬P x) :
    (∑ x : ι, if P x then f x else 0) = if h : Q then f (a h) else 0 := by
  split_ifs with h
  · exact (Finset.sum_eq_single (a h) (fun x _ hx ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd ((h1 h x).mp hp) hx) (by simp)).trans
      (ite_eq_left_iff.mpr fun hp ↦ absurd ((h1 h (a h)).mpr rfl) hp)
  · exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (h2 h x)
private lemma sum_fin_ite_add {M : Type*} [AddCommMonoid M] (N d : ℕ) (i : Fin N)
    (f : Fin N → M) : (∑ k : Fin N, if i.1 + d = k.1 then f k else 0) =
      if h : i.1 + d < N then f ⟨i.1 + d, h⟩ else 0 := sum_ite_dite f (fun h ↦ ⟨i.1 + d, h⟩)
  (fun _ _ ↦ by simp [Fin.ext_iff, eq_comm]) fun h k e ↦ h (e ▸ k.isLt)
private lemma sum_fin_ite_sub {M : Type*} [AddCommMonoid M] (N d : ℕ) (i : Fin N)
    (f : Fin N → M) : (∑ k : Fin N, if k.1 + d = i.1 then f k else 0) = if d ≤ i.1 then
      f ⟨i.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0 := (sum_ite_dite f
  (fun _ ↦ ⟨i.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
  (fun _ _ ↦ by simp only [Fin.ext_iff]; omega) fun _ _ _ ↦ by omega).trans dite_eq_ite
private lemma sum_pred_ite_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (l : Fin N)
    (f : Fin (N - 1) → M) : (∑ j : Fin (N - 1), if (⟨j.1, by omega⟩ : Fin N) = l then f j
      else 0) = if h : l.1 + 1 < N then f ⟨l.1, by omega⟩ else 0 := sum_ite_dite f
  (fun _ ↦ ⟨l.1, by omega⟩) (fun _ _ ↦ by simp [Fin.ext_iff])
  fun _ b e ↦ by have : b.1 = l.1 := congrArg Fin.val e; omega
private lemma sum_succ_ite_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (l : Fin N)
    (f : Fin (N - 1) → M) : (∑ j : Fin (N - 1), if (⟨j.1 + 1, by omega⟩ : Fin N) = l then f j
      else 0) = if h : 1 ≤ l.1 then f ⟨l.1 - 1, by omega⟩ else 0 := sum_ite_dite f
  (fun _ ↦ ⟨l.1 - 1, by omega⟩) (fun _ _ ↦ by simp only [Fin.ext_iff]; omega)
  fun _ b e ↦ by have : b.1 + 1 = l.1 := congrArg Fin.val e; omega
/-- `N × N` Majorana sublattice coupling matrix `K` with diagonal `-iμ`, superdiagonal
`a = i(Δ - t)`, and subdiagonal `-b = -i(Δ + t)`. -/
def kitaevSublatticeK (N : ℕ) (μ t Δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j j' ↦ if j = j' then -(Complex.I * (μ : ℂ))
    else if j.1 + 1 = j'.1 then Complex.I * ((Δ : ℂ) - t)
    else if j'.1 + 1 = j.1 then -(Complex.I * ((Δ : ℂ) + t)) else 0
theorem kitaevSublatticeK_def (N : ℕ) (μ t Δ : ℝ) : kitaevSublatticeK N μ t Δ =
    Matrix.of fun j j' ↦ if j = j' then -(Complex.I * (μ : ℂ))
      else if j.1 + 1 = j'.1 then Complex.I * ((Δ : ℂ) - t)
      else if j'.1 + 1 = j.1 then -(Complex.I * ((Δ : ℂ) + t)) else 0 := by rw [kitaevSublatticeK]
/-- Entrywise formula for the Majorana sublattice coupling matrix `kitaevSublatticeK`. -/
theorem kitaevSublatticeK_apply (N : ℕ) (μ t Δ : ℝ) (j j' : Fin N) :
    kitaevSublatticeK N μ t Δ j j' = (if j = j' then -(Complex.I * (μ : ℂ)) else 0) +
      (if j.1 + 1 = j'.1 then Complex.I * ((Δ : ℂ) - t) else 0) +
      (if j'.1 + 1 = j.1 then -(Complex.I * ((Δ : ℂ) + t)) else 0) := by
  rw [kitaevSublatticeK_def, Matrix.of_apply]; by_cases h1 : j = j'; · subst h1; simp
  by_cases h2 : j.1 + 1 = j'.1 <;> by_cases h3 : j'.1 + 1 = j.1 <;>
    first | (exfalso; omega) | simp [h1, h2, h3]
/-- Entrywise formula for the conjugate transpose `kitaevSublatticeKᴴ`. -/
theorem kitaevSublatticeK_conjTranspose_apply (N : ℕ) (μ t Δ : ℝ) (j j' : Fin N) :
    (kitaevSublatticeK N μ t Δ)ᴴ j j' = (if j = j' then Complex.I * (μ : ℂ) else 0) +
      (if j.1 + 1 = j'.1 then Complex.I * ((Δ : ℂ) + t) else 0) +
      (if j'.1 + 1 = j.1 then -(Complex.I * ((Δ : ℂ) - t)) else 0) := by
  rw [Matrix.conjTranspose_apply, kitaevSublatticeK_apply]
  simp only [star_add, Complex.star_def, map_neg, map_mul, map_sub, map_add, Complex.conj_I,
    Complex.conj_ofReal, apply_ite (starRingEnd ℂ), map_zero, neg_mul, neg_neg,
    eq_comm (a := j')]; ring
/-- `2N × 2N` BdG matrix `!![0, K; Kᴴ, 0]` in the `(γ^A, γ^B)` Majorana sublattice basis. -/
def kitaevBdGMatrix (N : ℕ) (μ t Δ : ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 0 (kitaevSublatticeK N μ t Δ) (kitaevSublatticeK N μ t Δ)ᴴ 0
theorem kitaevBdGMatrix_def (N : ℕ) (μ t Δ : ℝ) : kitaevBdGMatrix N μ t Δ =
    Matrix.fromBlocks 0 (kitaevSublatticeK N μ t Δ) (kitaevSublatticeK N μ t Δ)ᴴ 0 := by
  rw [kitaevBdGMatrix]
/-- The block-off-diagonal BdG matrix `kitaevBdGMatrix` is Hermitian. -/
theorem kitaevBdGMatrix_isHermitian (N : ℕ) (μ t Δ : ℝ) :
    (kitaevBdGMatrix N μ t Δ).IsHermitian := by
  rw [Matrix.IsHermitian, kitaevBdGMatrix_def, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]
/-- Squared sublattice matrix `h = K * Kᴴ` acting on the `A` Majorana sublattice. -/
def kitaevSublatticeSq (N : ℕ) (μ t Δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  kitaevSublatticeK N μ t Δ * (kitaevSublatticeK N μ t Δ)ᴴ
theorem kitaevSublatticeSq_def (N : ℕ) (μ t Δ : ℝ) : kitaevSublatticeSq N μ t Δ =
    kitaevSublatticeK N μ t Δ * (kitaevSublatticeK N μ t Δ)ᴴ := by rw [kitaevSublatticeSq]
/-- Squaring `kitaevBdGMatrix` decouples the A and B Majorana sublattices. -/
theorem kitaevBdGMatrix_mul_self (N : ℕ) (μ t Δ : ℝ) :
    kitaevBdGMatrix N μ t Δ * kitaevBdGMatrix N μ t Δ = Matrix.fromBlocks
      (kitaevSublatticeSq N μ t Δ) 0 0
      ((kitaevSublatticeK N μ t Δ)ᴴ * kitaevSublatticeK N μ t Δ) := by
  rw [kitaevBdGMatrix_def, Matrix.fromBlocks_multiply]; simp [kitaevSublatticeSq_def]
private lemma comm_mul_of_anticomm {R : Type*} [Ring R] (a b c : R) :
    a * b * c - c * (a * b) = a * (b * c + c * b) - (a * c + c * a) * b := by noncomm_ring
private lemma majoranaB_majoranaA_anticomm (N : ℕ) (j l : Fin N) :
    majoranaB N j * majoranaA N l + majoranaA N l * majoranaB N j = 0 :=
  add_comm (majoranaB N j * majoranaA N l) _ ▸ majoranaA_majoranaB_anticomm N l j
/-- Heisenberg commutator `[H_Kitaev, a_l]` expressed via `kitaevSublatticeK`. -/
theorem kitaevHamiltonian_comm_majoranaA (N : ℕ) (μ t Δ : ℝ) (l : Fin N) :
    kitaevHamiltonian N μ t Δ * majoranaA N l - majoranaA N l * kitaevHamiltonian N μ t Δ =
      -∑ m : Fin N, kitaevSublatticeK N μ t Δ l m • majoranaB N m := by
  rw [kitaevHamiltonian_eq_majorana]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib,
    comm_mul_of_anticomm, majoranaA_anticomm, majoranaB_majoranaA_anticomm, mul_zero, zero_mul,
    sub_zero, zero_sub, ite_mul, mul_ite, one_mul, mul_one, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_pred_ite_eq, sum_succ_ite_eq]
  simp_rw [kitaevSublatticeK_apply, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_ite_add N 1 l ((Complex.I * ((Δ : ℂ) - t)) • majoranaB N ·),
    sum_fin_ite_sub N 1 l (-(Complex.I * ((Δ : ℂ) + t)) • majoranaB N ·)]; split_ifs <;> module
/-- Heisenberg commutator `[H_Kitaev, b_l]` expressed via `kitaevSublatticeKᴴ`. -/
theorem kitaevHamiltonian_comm_majoranaB (N : ℕ) (μ t Δ : ℝ) (l : Fin N) :
    kitaevHamiltonian N μ t Δ * majoranaB N l - majoranaB N l * kitaevHamiltonian N μ t Δ =
      -∑ m : Fin N, (kitaevSublatticeK N μ t Δ)ᴴ l m • majoranaA N m := by
  rw [kitaevHamiltonian_eq_majorana]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib,
    comm_mul_of_anticomm, majoranaB_anticomm, majoranaA_majoranaB_anticomm, mul_zero, zero_mul,
    sub_zero, zero_sub, ite_mul, mul_ite, one_mul, mul_one, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_succ_ite_eq, sum_pred_ite_eq]
  simp_rw [kitaevSublatticeK_conjTranspose_apply, add_smul, Finset.sum_add_distrib, ite_smul,
    zero_smul]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_ite_add N 1 l ((Complex.I * ((Δ : ℂ) + t)) • majoranaA N ·),
    sum_fin_ite_sub N 1 l (-(Complex.I * ((Δ : ℂ) - t)) • majoranaA N ·)]; split_ifs <;> module
/-- Double commutator `[H_Kitaev, [H_Kitaev, a_l]]` governed by `kitaevSublatticeSq`. -/
theorem kitaevHamiltonian_double_comm_majoranaA (N : ℕ) (μ t Δ : ℝ) (l : Fin N) :
    let C := kitaevHamiltonian N μ t Δ * majoranaA N l -
      majoranaA N l * kitaevHamiltonian N μ t Δ
    kitaevHamiltonian N μ t Δ * C - C * kitaevHamiltonian N μ t Δ =
      ∑ n : Fin N, kitaevSublatticeSq N μ t Δ l n • majoranaA N n := by
  dsimp only; rw [kitaevHamiltonian_comm_majoranaA]
  simp only [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
  have hb (m : Fin N) := congrArg (- ·) (kitaevHamiltonian_comm_majoranaB N μ t Δ m)
  simp only [neg_sub, neg_neg] at hb; simp_rw [hb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [kitaevSublatticeSq_def, Matrix.mul_apply, Finset.sum_smul]
/-- Explicit pentadiagonal entrywise formula for `kitaevSublatticeSq = K * Kᴴ`. -/
theorem kitaevSublatticeSq_apply (N : ℕ) (μ t Δ : ℝ) (j j' : Fin N) :
    let a : ℂ := Complex.I * ((Δ : ℂ) - t); let b : ℂ := Complex.I * ((Δ : ℂ) + t)
    kitaevSublatticeSq N μ t Δ j j' =
      (if j = j' then (μ : ℂ) ^ 2 - (if j.1 + 1 = N then 0 else a ^ 2) -
        (if j.1 = 0 then 0 else b ^ 2) else 0) + Complex.I * (μ : ℂ) * (a - b) *
        ((if j.1 = j'.1 + 1 then 1 else 0) + (if j.1 + 1 = j'.1 then 1 else 0)) +
      a * b * ((if j.1 = j'.1 + 2 then 1 else 0) + (if j.1 + 2 = j'.1 then 1 else 0)) := by
  dsimp only; set a : ℂ := Complex.I * ((Δ : ℂ) - t); set b : ℂ := Complex.I * ((Δ : ℂ) + t)
  have hjN := j.isLt; have hj'N := j'.isLt; rw [kitaevSublatticeSq_def, Matrix.mul_apply]
  simp_rw [kitaevSublatticeK_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_ite_add N 1 j (fun m ↦ a * (kitaevSublatticeK N μ t Δ)ᴴ m j'),
    sum_fin_ite_sub N 1 j (fun m ↦ -b * (kitaevSublatticeK N μ t Δ)ᴴ m j')]
  simp only [kitaevSublatticeK_conjTranspose_apply, Fin.ext_iff,
    show Complex.I * ((Δ : ℂ) - t) = a from rfl, show Complex.I * ((Δ : ℂ) + t) = b from rfl]
  have hd0 : -(Complex.I * (μ : ℂ)) * ((if j.1 = j'.1 then Complex.I * (μ : ℂ) else 0) +
      (if j.1 + 1 = j'.1 then b else 0) + (if j'.1 + 1 = j.1 then -a else 0)) =
      (if j.1 = j'.1 then (μ : ℂ) ^ 2 else 0) + (if j.1 + 1 = j'.1 then -(Complex.I * (μ : ℂ) * b)
      else 0) + (if j.1 = j'.1 + 1 then Complex.I * (μ : ℂ) * a else 0) := by
    split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination -((μ : ℂ) ^ 2) * I_mul_I
  have hd1 : (if h1 : j.1 + 1 < N then a * ((if j.1 + 1 = j'.1 then Complex.I * (μ : ℂ) else 0) +
      (if (j.1 + 1) + 1 = j'.1 then b else 0) + (if j'.1 + 1 = j.1 + 1 then -a else 0)) else 0) =
      (if j.1 = j'.1 then -(if j.1 + 1 = N then 0 else a ^ 2) else 0) + (if j.1 + 1 = j'.1 then
      Complex.I * (μ : ℂ) * a else 0) + (if j.1 + 2 = j'.1 then a * b else 0) := by
    by_cases h1 : j.1 + 1 < N <;> simp only [h1, ↓reduceDIte] <;>
      split_ifs <;> first | (exfalso; omega) | ring
  have hd2 : (if 1 ≤ j.1 then -b * ((if j.1 - 1 = j'.1 then Complex.I * (μ : ℂ) else 0) +
      (if (j.1 - 1) + 1 = j'.1 then b else 0) + (if j'.1 + 1 = j.1 - 1 then -a else 0)) else 0) =
      (if j.1 = j'.1 then -(if j.1 = 0 then 0 else b ^ 2) else 0) + (if j.1 = j'.1 + 1 then
      -(Complex.I * (μ : ℂ) * b) else 0) + (if j.1 = j'.1 + 2 then a * b else 0) := by
    by_cases h2 : 1 ≤ j.1 <;> simp only [h2, ↓reduceIte] <;>
      split_ifs <;> first | (exfalso; omega) | ring
  rw [hd0, hd1, hd2]; by_cases h0 : j.1 = j'.1 <;> simp only [h0, ↓reduceIte] <;>
    split_ifs <;> first | (exfalso; omega) | ring
/-- Real symmetric pentadiagonal matrix underlying `kitaevSublatticeSq`. -/
def kitaevSublatticeRealSq (N : ℕ) (μ t Δ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  boundaryPerturbedToeplitz N (t ^ 2 - Δ ^ 2) (2 * t * μ) (μ ^ 2 + 2 * t ^ 2 + 2 * Δ ^ 2)
    ((Δ + t) ^ 2) ((Δ - t) ^ 2)
theorem kitaevSublatticeRealSq_def (N : ℕ) (μ t Δ : ℝ) : kitaevSublatticeRealSq N μ t Δ =
    boundaryPerturbedToeplitz N (t ^ 2 - Δ ^ 2) (2 * t * μ) (μ ^ 2 + 2 * t ^ 2 + 2 * Δ ^ 2)
      ((Δ + t) ^ 2) ((Δ - t) ^ 2) := by rw [kitaevSublatticeRealSq]
/-- The real squared sublattice matrix `kitaevSublatticeRealSq` is symmetric. -/
theorem kitaevSublatticeRealSq_isSymm (N : ℕ) (μ t Δ : ℝ) :
    (kitaevSublatticeRealSq N μ t Δ).IsSymm := boundaryPerturbedToeplitz_isSymm N _ _ _ _ _
private lemma bandedToeplitz2_apply {R : Type*} [CommRing R] (N : ℕ) (a b c : R) (i j : Fin N) :
    Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] i j = (if j.1 + 2 = i.1 then a else 0) +
      (if j.1 + 1 = i.1 then b else 0) + (if i = j then c else 0) +
      (if i.1 + 1 = j.1 then b else 0) + (if i.1 + 2 = j.1 then a else 0) := by
  have hsub (k : ℕ) (hk : k = 0 ∨ k = 1) (hk2 : k < 2) :
      (![b, a] ⟨k, hk2⟩) = if k = 0 then b else a := by rcases hk with rfl | rfl <;> rfl
  rcases (by omega : i.1 = j.1 ∨ (i.1 < j.1 ∧ j.1 - i.1 ≤ 2) ∨ (j.1 < i.1 ∧ i.1 - j.1 ≤ 2) ∨
      (i.1 + 2 < j.1 ∨ j.1 + 2 < i.1)) with h | h | h | h
  · obtain rfl := Fin.ext h; simp [Matrix.bandedToeplitz_apply_self]
  · rw [Matrix.bandedToeplitz_apply_upper _ _ _ h.1 h.2, hsub _ (by omega)]
    simp only [Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | ring
  · rw [Matrix.bandedToeplitz_apply_lower _ _ _ h.1 h.2, hsub _ (by omega)]
    simp only [Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | ring
  · rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ h]
    simp only [Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | ring
/-- `kitaevSublatticeSq` is the complexification of `kitaevSublatticeRealSq`. -/
theorem kitaevSublatticeSq_eq_map_boundaryPerturbedToeplitz (N : ℕ) (μ t Δ : ℝ) :
    kitaevSublatticeSq N μ t Δ = (kitaevSublatticeRealSq N μ t Δ).map Complex.ofReal := by
  ext j j'; rw [Matrix.map_apply, kitaevSublatticeRealSq_def, boundaryPerturbedToeplitz_apply,
    bandedToeplitz2_apply, kitaevSublatticeSq_apply]
  have hI (x y : ℂ) : (Complex.I * x) * (Complex.I * y) = -(x * y) := by
    linear_combination (x * y) * Complex.I_sq
  simp only [sq, ← mul_sub, hI, Fin.ext_iff, eq_comm (a := j.1) (b := j'.1 + 1),
    eq_comm (a := j.1) (b := j'.1 + 2)]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
/-- The squared sublattice matrix `kitaevSublatticeSq` is Hermitian. -/
theorem kitaevSublatticeSq_isHermitian (N : ℕ) (μ t Δ : ℝ) :
    (kitaevSublatticeSq N μ t Δ).IsHermitian := by
  rw [Matrix.IsHermitian, kitaevSublatticeSq_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
end SublatticeAndBdG

section TetranacciEigenvectorBridge
private lemma boundaryPerturbedToeplitz_mulVec_row {R : Type*} [CommRing R] {N : ℕ}
    (a b c α β : R) {ξ : ℤ → R} (h0 : ξ 0 = 0) (hL : a * ξ (-1) = -α * ξ 1) (v : Fin N → R)
    (i : Fin N) (hi : ∀ m : Fin N, m.1 ≤ i.1 + 1 → v m = ξ ((m.1 : ℤ) + 1)) :
    (boundaryPerturbedToeplitz N a b c α β *ᵥ v) i = a * ξ ((i.1 : ℤ) - 1) + b * ξ (i.1 : ℤ) +
      c * ξ ((i.1 : ℤ) + 1) + (if i.1 + 1 = N then 0 else b * ξ ((i.1 : ℤ) + 2)) +
      (if h : i.1 + 2 < N then a * v ⟨i.1 + 2, h⟩
       else if i.1 + 1 = N then -(β * ξ (N : ℤ)) else 0) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [boundaryPerturbedToeplitz_apply, bandedToeplitz2_apply,
    sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_ite_add N 1 i (b * v ·), sum_fin_ite_sub N 1 i (b * v ·),
    sum_fin_ite_add N 2 i (a * v ·), sum_fin_ite_sub N 2 i (a * v ·), sum_ite_dite (α * v ·)
    (fun _ ↦ ⟨0, i.pos⟩) (fun h _ ↦ by simp [Fin.ext_iff, h]) (fun h _ hk ↦ h hk.1),
    sum_ite_dite (β * v ·) (fun _ ↦ ⟨N - 1, Nat.sub_lt i.pos Nat.one_pos⟩)
    (fun _ _ ↦ by simp only [Fin.ext_iff]; omega) (fun h _ hk ↦ h hk.1), hi i (by omega)]
  simp only [dite_eq_ite]
  have t1m : (if 1 ≤ i.1 then b * v ⟨i.1 - 1, by omega⟩ else 0) = b * ξ (i.1 : ℤ) := by
    split_ifs; · rw [hi _ (by dsimp; omega), show ((i.1 - 1 : ℕ) : ℤ) + 1 = i.1 by omega]
    · simp [show i.1 = 0 by omega, h0]
  have t1p : (if h : i.1 + 1 < N then b * v ⟨i.1 + 1, h⟩ else 0) =
      if i.1 + 1 = N then 0 else b * ξ ((i.1 : ℤ) + 2) := by
    split_ifs <;> first | (exfalso; omega) | rfl | (rw [hi _ (by dsimp; omega)]; congr 2)
  have t2L : (if 2 ≤ i.1 then a * v ⟨i.1 - 2, by omega⟩ else 0) -
      (if i.1 = 0 then α * v ⟨0, i.pos⟩ else 0) = a * ξ ((i.1 : ℤ) - 1) := by
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 2 ≤ i.1) with h0' | h1' | hi2
    · simp [h0', hi ⟨0, i.pos⟩ (by dsimp; omega), show (0 : ℤ) - 1 = -1 from rfl, hL]
    · simp [h1', h0]
    · simp only [hi2, show i.1 ≠ 0 by omega, ↓reduceIte, sub_zero]
      rw [hi _ (by dsimp; omega), show ((i.1 - 2 : ℕ) : ℤ) + 1 = i.1 - 1 by omega]
  have t2R : (if h : i.1 + 2 < N then a * v ⟨i.1 + 2, h⟩ else 0) - (if i.1 + 1 = N then
      β * v ⟨N - 1, Nat.sub_lt i.pos Nat.one_pos⟩ else 0) = if h : i.1 + 2 < N then
      a * v ⟨i.1 + 2, h⟩ else if i.1 + 1 = N then -(β * ξ (N : ℤ)) else 0 := by
    split_ifs <;> first | (exfalso; omega) | exact sub_zero _ |
      (rw [hi _ (by dsimp; omega), show ((N - 1 : ℕ) : ℤ) + 1 = N by omega]; ring)
  linear_combination t1m + t1p + t2L + t2R
private lemma tetranacci_row_step {K : Type*} [Field K] {a b c lam : K} (ha : a ≠ 0)
    {ξ : ℤ → K} (hrec : IsSymTetranacci ((lam - c) / a) (-b / a) ξ) (i : ℤ) :
    a * ξ (i - 1) + b * ξ i + c * ξ (i + 1) + b * ξ (i + 2) + a * ξ (i + 3) =
      lam * ξ (i + 1) := by
  have hs := congrArg (a * ·) ((isSymTetranacci_iff ((lam - c) / a) (-b / a) ξ).mp hrec (i + 1))
  rw [show i + 1 + 2 = i + 3 by ring, show i + 1 - 2 = i - 1 by ring, show i + 1 + 1 = i + 2
    by ring, show i + 1 - 1 = i by ring] at hs; field_simp [ha] at hs; linear_combination hs
/-- Exact equivalence between eigenvectors of `boundaryPerturbedToeplitz N a b c α β` (with
`a ≠ 0`) and two-sided symmetric Tetranacci sequences satisfying the four boundary conditions. -/
theorem boundaryPerturbedToeplitz_mulVec_eq_smul_iff {K : Type*} [Field K] {N : ℕ}
    {a b c α β lam : K} (ha : a ≠ 0) (v : Fin N → K) :
    boundaryPerturbedToeplitz N a b c α β *ᵥ v = lam • v ↔
      ∃ ξ : ℤ → K, IsSymTetranacci ((lam - c) / a) (-b / a) ξ ∧
        (∀ i : Fin N, ξ ((i.1 : ℤ) + 1) = v i) ∧ ξ 0 = 0 ∧ ξ ((N : ℤ) + 1) = 0 ∧
        a * ξ (-1) = -α * ξ 1 ∧ a * ξ ((N : ℤ) + 2) = -β * ξ (N : ℤ) := by
  constructor
  · intro hv; rcases eq_or_ne N 0 with rfl | hN
    · exact ⟨0, isSymTetranacci_zero _ _, fun i ↦ i.elim0, rfl, rfl, by simp, by simp⟩
    let ζ := (lam - c) / a; let η := -b / a; let g1 := v ⟨0, Nat.pos_of_ne_zero hN⟩
    let gNeg1 := (-α / a) * g1
    let gNeg2 := if hN2 : 1 < N then η * (g1 + gNeg1) - v ⟨1, hN2⟩ else η * (g1 + gNeg1)
    let ξ := symTetranacci ζ η gNeg2 gNeg1 0 g1
    have hξ_rec := symTetranacci_isSymTetranacci ζ η gNeg2 gNeg1 0 g1
    have hξ0 : ξ 0 = 0 := symTetranacci_zero _ _ _ _ _ _
    have hξ2 : ξ 2 = -gNeg2 + η * gNeg1 + ζ * 0 + η * g1 := symTetranacci_two _ _ _ _ _ _
    have hL : a * ξ (-1) = -α * ξ 1 := by simp [ξ, gNeg1, ← mul_assoc, mul_div_cancel₀ _ ha]
    have hv_all : ∀ i : Fin N, ξ ((i.1 : ℤ) + 1) = v i := fun ⟨k, hk⟩ ↦ by
      induction k using Nat.strong_induction_on with | ind k ih =>
      rcases k with _ | _ | k; · simp [ξ, g1]
      · rw [show ((1 : ℕ) : ℤ) + 1 = 2 from rfl, hξ2]; simp [gNeg2, hk]; ring
      · have hr := congrFun hv ⟨k, by omega⟩; have hih := ih k (by omega) (by omega)
        rw [Pi.smul_apply, smul_eq_mul, boundaryPerturbedToeplitz_mulVec_row a b c α β hξ0 hL v
          ⟨k, by omega⟩ fun m hm ↦ (ih m.1 (by dsimp at hm; omega) m.isLt).symm] at hr
        simp only [show k + 1 ≠ N by omega, hk, ↓reduceIte, ↓reduceDIte] at hr
        rw [show ((k + 2 : ℕ) : ℤ) + 1 = (k : ℤ) + 3 by push_cast; ring]
        have hstep := tetranacci_row_step ha hξ_rec k
        exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hr - hstep - lam * hih :
          a * (v ⟨k + 2, hk⟩ - ξ ((k : ℤ) + 3)) = 0)).resolve_left ha)).symm
    have htail (i : Fin N) (hge : ¬ i.1 + 2 < N) : a * ξ ((i.1 : ℤ) + 3) + b * ξ ((i.1 : ℤ) + 2) -
        (if i.1 + 1 = N then 0 else b * ξ ((i.1 : ℤ) + 2)) -
        (if i.1 + 1 = N then -(β * ξ (N : ℤ)) else 0) = 0 := by
      have hr := congrFun hv i; simp only [Pi.smul_apply, smul_eq_mul, ← funext hv_all] at hr
      have hb := boundaryPerturbedToeplitz_mulVec_row a b c α β hξ0 hL
        (fun k : Fin N ↦ ξ ((k.1 : ℤ) + 1)) i fun _ _ ↦ rfl
      simp only [hge, ↓reduceDIte] at hb
      linear_combination tetranacci_row_step ha hξ_rec (i.1 : ℤ) - hr + hb
    have hN1 : ξ ((N : ℤ) + 1) = 0 := by
      rcases eq_or_ne N 1 with rfl | hN1
      · rw [show ((1 : ℕ) : ℤ) + 1 = 2 from rfl, hξ2]; simp [gNeg2]; ring
      have ht := htail ⟨N - 2, by omega⟩ (by dsimp; omega)
      simp only [show N - 2 + 1 ≠ N by omega, ↓reduceIte,
        show ((N - 2 : ℕ) : ℤ) + 3 = (N : ℤ) + 1 by omega] at ht
      exact (mul_eq_zero.mp (by linear_combination ht)).resolve_left ha
    have hR : a * ξ ((N : ℤ) + 2) = -β * ξ (N : ℤ) := by
      have ht := htail ⟨N - 1, by omega⟩ (by dsimp; omega)
      simp only [show N - 1 + 1 = N by omega, ↓reduceIte, show ((N - 1 : ℕ) : ℤ) + 3 =
        (N : ℤ) + 2 by omega, show ((N - 1 : ℕ) : ℤ) + 2 = (N : ℤ) + 1 by omega, hN1,
        mul_zero] at ht; linear_combination ht
    exact ⟨ξ, hξ_rec, hv_all, hξ0, hN1, hL, hR⟩
  · rintro ⟨ξ, hrec, hv, h0, hN1, hL, hR⟩; ext i
    rw [Pi.smul_apply, smul_eq_mul, show v = fun k : Fin N ↦ ξ ((k.1 : ℤ) + 1) from
      funext fun k ↦ (hv k).symm, boundaryPerturbedToeplitz_mulVec_row a b c α β h0 hL _ i
      fun _ _ ↦ rfl]
    have hstep := tetranacci_row_step ha hrec (i.1 : ℤ); by_cases h1 : i.1 + 2 < N
    · simp only [h1, show i.1 + 1 ≠ N by omega, ↓reduceDIte, ↓reduceIte,
        show ((i.1 + 2 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 3 by push_cast; ring]; linear_combination hstep
    by_cases h2 : i.1 + 1 = N <;> simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    · rw [show (i.1 : ℤ) + 2 = (N : ℤ) + 1 by omega, hN1, mul_zero,
        show (i.1 : ℤ) + 3 = (N : ℤ) + 2 by omega, hR] at hstep; linear_combination hstep
    · rw [show (i.1 : ℤ) + 3 = (N : ℤ) + 1 by omega, hN1, mul_zero] at hstep
      linear_combination hstep
private lemma kitaev_toeplitz_mulVec_iff {K : Type*} [Field K] {N : ℕ} {μ t Δ E : K}
    (htd : t ^ 2 ≠ Δ ^ 2) (v : Fin N → K) :
    boundaryPerturbedToeplitz N (t ^ 2 - Δ ^ 2) (2 * t * μ) (μ ^ 2 + 2 * t ^ 2 + 2 * Δ ^ 2)
        ((Δ + t) ^ 2) ((Δ - t) ^ 2) *ᵥ v = (E ^ 2) • v ↔
      ∃ ξ : ℤ → K, IsSymTetranacci ((E ^ 2 - μ ^ 2 - 2 * t ^ 2 - 2 * Δ ^ 2) / (t ^ 2 - Δ ^ 2))
          (-(2 * t * μ) / (t ^ 2 - Δ ^ 2)) ξ ∧ (∀ i : Fin N, ξ ((i.1 : ℤ) + 1) = v i) ∧
        ξ 0 = 0 ∧ ξ ((N : ℤ) + 1) = 0 ∧ (Δ - t) * ξ (-1) = (Δ + t) * ξ 1 ∧
        (Δ + t) * ξ ((N : ℤ) + 2) = (Δ - t) * ξ (N : ℤ) := by
  have bdry (u w : K) (hu : u ≠ 0) (x y : K) : (-u * w) * x = -(u ^ 2) * y ↔ w * x = u * y :=
    ⟨fun h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hu) (by linear_combination h),
      fun h ↦ by linear_combination -u * h⟩
  rw [boundaryPerturbedToeplitz_mulVec_eq_smul_iff (sub_ne_zero.mpr htd) v]
  refine exists_congr fun ξ ↦ ?_
  rw [show (E ^ 2 - (μ ^ 2 + 2 * t ^ 2 + 2 * Δ ^ 2)) / (t ^ 2 - Δ ^ 2) = (E ^ 2 - μ ^ 2 -
      2 * t ^ 2 - 2 * Δ ^ 2) / (t ^ 2 - Δ ^ 2) by ring, show t ^ 2 - Δ ^ 2 = -(Δ + t) * (Δ - t)
      by ring, bdry (Δ + t) (Δ - t) (fun h ↦ htd (by rw [eq_neg_of_add_eq_zero_right h]; ring)),
    show -(Δ + t) * (Δ - t) = -(Δ - t) * (Δ + t) by ring,
    bdry (Δ - t) (Δ + t) (fun h ↦ htd (by rw [sub_eq_zero.mp h]))]
/-- Exact Tetranacci eigenvector bridge for `kitaevSublatticeRealSq` when `t^2 ≠ Δ^2`. -/
theorem kitaevSublatticeRealSq_mulVec_eq_smul_iff {N : ℕ} {μ t Δ E : ℝ}
    (htd : t ^ 2 ≠ Δ ^ 2) (v : Fin N → ℝ) :
    let ζ : ℝ := (E ^ 2 - μ ^ 2 - 2 * t ^ 2 - 2 * Δ ^ 2) / (t ^ 2 - Δ ^ 2)
    let η : ℝ := -(2 * t * μ) / (t ^ 2 - Δ ^ 2)
    kitaevSublatticeRealSq N μ t Δ *ᵥ v = (E ^ 2) • v ↔
      ∃ ξ : ℤ → ℝ, IsSymTetranacci ζ η ξ ∧ (∀ i : Fin N, ξ ((i.1 : ℤ) + 1) = v i) ∧
        ξ 0 = 0 ∧ ξ ((N : ℤ) + 1) = 0 ∧ (Δ - t) * ξ (-1) = (Δ + t) * ξ 1 ∧
        (Δ + t) * ξ ((N : ℤ) + 2) = (Δ - t) * ξ (N : ℤ) := by
  rw [kitaevSublatticeRealSq_def]; exact kitaev_toeplitz_mulVec_iff htd v
/-- Complex Tetranacci eigenvector bridge for `kitaevSublatticeSq = K * Kᴴ` when `t^2 ≠ Δ^2`. -/
theorem kitaevSublatticeSq_mulVec_eq_smul_iff {N : ℕ} {μ t Δ : ℝ} (E : ℂ)
    (htd : t ^ 2 ≠ Δ ^ 2) (v : Fin N → ℂ) :
    let ζ : ℂ := (E ^ 2 - (μ : ℂ) ^ 2 - 2 * (t : ℂ) ^ 2 - 2 * (Δ : ℂ) ^ 2) /
      ((t : ℂ) ^ 2 - (Δ : ℂ) ^ 2)
    let η : ℂ := -(2 * (t : ℂ) * (μ : ℂ)) / ((t : ℂ) ^ 2 - (Δ : ℂ) ^ 2)
    kitaevSublatticeSq N μ t Δ *ᵥ v = (E ^ 2) • v ↔
      ∃ ξ : ℤ → ℂ, IsSymTetranacci ζ η ξ ∧ (∀ i : Fin N, ξ ((i.1 : ℤ) + 1) = v i) ∧
        ξ 0 = 0 ∧ ξ ((N : ℤ) + 1) = 0 ∧ ((Δ : ℂ) - t) * ξ (-1) = ((Δ : ℂ) + t) * ξ 1 ∧
        ((Δ : ℂ) + t) * ξ ((N : ℤ) + 2) = ((Δ : ℂ) - t) * ξ (N : ℤ) := by
  have hmap : kitaevSublatticeSq N μ t Δ = boundaryPerturbedToeplitz N ((t : ℂ) ^ 2 - (Δ : ℂ) ^ 2)
      (2 * (t : ℂ) * (μ : ℂ)) ((μ : ℂ) ^ 2 + 2 * (t : ℂ) ^ 2 + 2 * (Δ : ℂ) ^ 2)
      (((Δ : ℂ) + t) ^ 2) (((Δ : ℂ) - t) ^ 2) := by
    rw [kitaevSublatticeSq_eq_map_boundaryPerturbedToeplitz, kitaevSublatticeRealSq_def]; ext i j
    simp only [Matrix.map_apply, boundaryPerturbedToeplitz_apply, bandedToeplitz2_apply,
      Complex.ofReal_sub, Complex.ofReal_add]; split_ifs <;> simp
  rw [hmap]; exact kitaev_toeplitz_mulVec_iff (fun h ↦ htd (by exact_mod_cast h)) v
/-- Any BdG eigenvector `(vA, vB)` of `kitaevBdGMatrix` with eigenvalue `E` yields an eigenvector
`vA` of `kitaevSublatticeSq = K * Kᴴ` with eigenvalue `E^2`. -/
theorem kitaevBdGMatrix_mulVec_sq {N : ℕ} {μ t Δ : ℝ} {E : ℂ} {vA vB : Fin N → ℂ}
    (hv : kitaevBdGMatrix N μ t Δ *ᵥ Sum.elim vA vB = E • Sum.elim vA vB) :
    kitaevSublatticeSq N μ t Δ *ᵥ vA = (E ^ 2) • vA := by
  have hsq : (kitaevBdGMatrix N μ t Δ * kitaevBdGMatrix N μ t Δ) *ᵥ Sum.elim vA vB =
      (E ^ 2) • Sum.elim vA vB := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, ← sq]
  rw [kitaevBdGMatrix_mul_self, Matrix.fromBlocks_mulVec] at hsq
  ext i; simpa [Matrix.zero_mulVec] using congrFun hsq (Sum.inl i)
end TetranacciEigenvectorBridge

end Papers.arxiv_2208_10527
