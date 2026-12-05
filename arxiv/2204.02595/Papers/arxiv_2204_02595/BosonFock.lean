module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Normal ordering of degenerate integral powers of number operator and its applications",
   arXiv:2204.02595 (arXiv:2204.02595v1), https://arxiv.org/abs/2204.02595.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bosonic Fock Space, Number States, Coherent States, and Degenerate Number-Operator Exponentials

Genuine Hilbert-space realization of the single-mode bosonic oscillator on
$\ell^2(\mathbb{N}, \mathbb{C})$, its dense invariant exponential-moment domain, unbounded creation
and annihilation operators, degenerate falling powers of the number operator, number and coherent
states, strong Hilbert-space power series for the degenerate exponential of the number operator,
and operator commutation relations.

## Main declarations

- `Papers.arxiv_2204_02595.BosonFockSpace`, `Papers.arxiv_2204_02595.bosonDomain`,
  `Papers.arxiv_2204_02595.topologicalClosure_bosonDomain`,
  `Papers.arxiv_2204_02595.bosonDomain_ne_top`,
  `Papers.arxiv_2204_02595.mem_bosonDomain_of_annihilate_rec`: $\ell^2(\mathbb{N}, \mathbb{C})$
  and its dense proper exponential-moment domain $\mathcal{D}$.
- `Papers.arxiv_2204_02595.bosonAnnihilate`, `Papers.arxiv_2204_02595.bosonCreate`,
  `Papers.arxiv_2204_02595.bosonNumber`, `Papers.arxiv_2204_02595.bosonAntiNumber`,
  `Papers.arxiv_2204_02595.bosonAnnihilate_mul_bosonCreate_sub`,
  `Papers.arxiv_2204_02595.inner_bosonCreate_right`,
  `Papers.arxiv_2204_02595.bosonDegPower`: ladder operators $a, a^\dagger$, number and
  anti-normal number operators $a^\dagger a, a a^\dagger$, canonical commutation relation
  $a a^\dagger - a^\dagger a = 1$, formal adjointness, and $(a^\dagger a)_{k, \lambda}$.
- `Papers.arxiv_2204_02595.numberStateVec`, `Papers.arxiv_2204_02595.numberState`,
  `Papers.arxiv_2204_02595.inner_numberStateVec`,
  `Papers.arxiv_2204_02595.hasSum_numberStateVec`,
  `Papers.arxiv_2204_02595.bosonCreate_pow_mul_bosonAnnihilate_pow_numberState`,
  `Papers.arxiv_2204_02595.bosonDegPower_numberState`: orthonormal occupation-number states
  $|m\rangle$, Hilbert-basis expansion, and ladder/degenerate-power actions.
- `Papers.arxiv_2204_02595.annihilate_eigen_iff_inner_create`,
  `Papers.arxiv_2204_02595.hasSum_bosonAnnihilate_numberState_series`,
  `Papers.arxiv_2204_02595.hasSum_bosonAnnihilate_numberStateVec`,
  `Papers.arxiv_2204_02595.hasSum_smul_numberStateVec_of_bosonAnnihilate_eq_smul`,
  `Papers.arxiv_2204_02595.coeff_succ_of_bosonAnnihilate_eq_smul`,
  `Papers.arxiv_2204_02595.coeff_of_bosonAnnihilate_eq_smul`,
  `Papers.arxiv_2204_02595.hasSum_of_bosonAnnihilate_eq_smul`,
  `Papers.arxiv_2204_02595.inner_self_of_bosonAnnihilate_eq_smul`,
  `Papers.arxiv_2204_02595.exists_phase_of_bosonAnnihilate_eq_smul`,
  `Papers.arxiv_2204_02595.exists_phase_eq_smul_coherentState`: classification of
  eigenstates $a|\psi\rangle = z|\psi\rangle$ in $\mathcal{D}$ up to a unit phase factor.
- `Papers.arxiv_2204_02595.coherentStateVec`, `Papers.arxiv_2204_02595.coherentState`,
  `Papers.arxiv_2204_02595.hasSum_coherentStateVec`,
  `Papers.arxiv_2204_02595.bosonAnnihilate_coherentState`,
  `Papers.arxiv_2204_02595.inner_coherentState_bosonCreate`,
  `Papers.arxiv_2204_02595.inner_coherentStateVec`,
  `Papers.arxiv_2204_02595.inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow`:
  normalized Glauber coherent states $|z\rangle$, eigenvalue equations, reproducing inner product,
  and normal-ordered moment expectations.
- `Papers.arxiv_2204_02595.bosonDegExp`, `Papers.arxiv_2204_02595.bosonNumberDegExp`,
  `Papers.arxiv_2204_02595.bosonAntiNumberDegExp`,
  `Papers.arxiv_2204_02595.hasSum_bosonDegPower_div_factorial`,
  `Papers.arxiv_2204_02595.bosonNumber_mul_bosonDegExp_neg_lam`,
  `Papers.arxiv_2204_02595.bosonDegExp_neg_lam_mul_bosonNumber`,
  `Papers.arxiv_2204_02595.bosonAntiNumberDegExp_neg_lam_eq`,
  `Papers.arxiv_2204_02595.bosonCreate_mul_bosonDegExp_one_sub_lam_mul_bosonAnnihilate`,
  `Papers.arxiv_2204_02595.inner_coherentState_bosonNumberDegExp`,
  `Papers.arxiv_2204_02595.hasSum_inner_coherentState_bosonNumberDegExp`,
  `Papers.arxiv_2204_02595.hasSum_inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam`:
  degenerate exponential operators $e_\lambda^{a^\dagger a + c}(t)$ on $\{1 + \lambda t > 0\}$,
  strong power-series expansion on $\{|\lambda t| < 1\}$, intertwining identities, and
  coherent-state expectations and occupation-number series.

## Source correspondence

Source file: `main.tex` (Section 1 lines 125--138 and Section 2
lines 141--226, 273--277):

- Bosonic commutation relation $[a, a^\dagger] = a a^\dagger - a^\dagger a = 1$ (line 127):
  `bosonAnnihilate_mul_bosonCreate_sub`, `bosonAntiNumber_eq_bosonNumber_add_one`.
- Number states $|m\rangle$, Eq. (11), $a^\dagger a |m\rangle = m |m\rangle$, and Kronecker
  orthonormality $\langle m | n \rangle = \delta_{m, n}$ (lines 133--138, 192--198):
  `numberStateVec`, `numberState`, `inner_numberStateVec`, `bosonAnnihilate_numberState_zero`,
  `bosonAnnihilate_numberState_succ`, `bosonAnnihilate_numberState`, `bosonCreate_numberState`,
  `bosonNumber_numberState`, `bosonCreate_pow_mul_bosonAnnihilate_pow_numberState`,
  `bosonDegPower_numberState`.
- Number-basis expansion and coherent-state eigenproblem, Eqs. (12)--(18) and reproducing inner
  product (lines 142--180, 205--208): `mem_bosonDomain_of_annihilate_rec`, `hasSum_numberStateVec`,
  `annihilate_eigen_iff_inner_create`, `hasSum_bosonAnnihilate_numberState_series`,
  `hasSum_bosonAnnihilate_numberStateVec`,
  `hasSum_smul_numberStateVec_of_bosonAnnihilate_eq_smul`,
  `coeff_succ_of_bosonAnnihilate_eq_smul`, `coeff_of_bosonAnnihilate_eq_smul`,
  `hasSum_of_bosonAnnihilate_eq_smul`, `inner_self_of_bosonAnnihilate_eq_smul`,
  `exists_phase_of_bosonAnnihilate_eq_smul`, `coherentStateVec`, `coherentState`,
  `exists_phase_eq_smul_coherentState`, `hasSum_coherentStateVec`, `bosonAnnihilate_coherentState`,
  `bosonAnnihilate_pow_coherentState`, `inner_coherentState_bosonCreate`, `inner_coherentStateVec`,
  `inner_coherentStateVec_self`, `inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow`.
- Degenerate exponential operator $e_\lambda^{a^\dagger a}(t)$, strong series expansion, and
  intertwining chain Eq. (26) (lines 210--226, 273--277): `bosonDegExp`, `bosonNumberDegExp`,
  `bosonAntiNumberDegExp`, `hasSum_bosonDegPower_div_factorial`,
  `hasSum_inner_bosonDegPower_div_factorial`, `bosonNumber_mul_bosonDegExp_neg_lam`,
  `bosonDegExp_neg_lam_mul_bosonNumber`, `bosonAntiNumberDegExp_neg_lam_eq`,
  `bosonCreate_mul_bosonDegExp_one_sub_lam_mul_bosonAnnihilate`,
  `inner_coherentState_bosonNumberDegExp`, `hasSum_inner_coherentState_bosonDegPower`,
  `hasSum_inner_coherentState_bosonNumberDegExp`,
  `hasSum_inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_02595

open Filter Finset Polynomial
open scoped ENNReal InnerProductSpace Topology

/-! ### Bosonic Fock space and invariant exponential-moment domain -/

/-- The single-mode bosonic Fock space $\ell^2(\mathbb{N}, \mathbb{C})$ of square-summable complex
occupation-number amplitudes. -/
abbrev BosonFockSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The dense invariant exponential-moment domain inside `BosonFockSpace`, consisting of vectors
$\psi \in \ell^2(\mathbb{N}, \mathbb{C})$ such that $\sum_{n=0}^{\infty} R^n \|\psi_n\|^2 < \infty$
for every $R > 0$. -/
def bosonDomain : Submodule ℂ BosonFockSpace where
  carrier := {ψ : BosonFockSpace | ∀ R : ℝ, 0 < R → Summable (fun n : ℕ ↦ R ^ n * ‖ψ n‖ ^ 2)}
  zero_mem' := by intro R _; simp
  add_mem' := by
    intro ψ φ hψ hφ R hR
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((hψ R hR).add (hφ R hR)).mul_left 2)
    have h1 : ‖(ψ + φ) n‖ ^ 2 ≤ (‖ψ n‖ + ‖φ n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (ψ n) (φ n)) 2
    have hsq : ‖(ψ + φ) n‖ ^ 2 ≤ 2 * (‖ψ n‖ ^ 2 + ‖φ n‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ψ n‖ - ‖φ n‖)]
    calc
      R ^ n * ‖(ψ + φ) n‖ ^ 2 ≤ R ^ n * (2 * (‖ψ n‖ ^ 2 + ‖φ n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * (R ^ n * ‖ψ n‖ ^ 2 + R ^ n * ‖φ n‖ ^ 2) := by ring
  smul_mem' := by
    intro c ψ hψ R hR
    refine ((hψ R hR).mul_left (‖c‖ ^ 2)).congr fun n ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]; ring

/-- Unfolding identity for the carrier of `bosonDomain`. -/
theorem bosonDomain_def :
    (bosonDomain : Set BosonFockSpace) =
      {ψ : BosonFockSpace | ∀ R : ℝ, 0 < R → Summable (fun n : ℕ ↦ R ^ n * ‖ψ n‖ ^ 2)} :=
  rfl

@[simp, grind =]
theorem mem_bosonDomain_iff (ψ : BosonFockSpace) :
    ψ ∈ bosonDomain ↔ ∀ R : ℝ, 0 < R → Summable (fun n : ℕ ↦ R ^ n * ‖ψ n‖ ^ 2) :=
  Iff.rfl

/-- Coordinatewise extensionality for vectors in `bosonDomain`. -/
@[ext]
theorem bosonDomain_ext {ψ φ : bosonDomain}
    (h : ∀ n : ℕ, (ψ : BosonFockSpace) n = (φ : BosonFockSpace) n) : ψ = φ :=
  Subtype.ext (lp.ext (funext h))

/-- Coordinatewise extensionality for linear endomorphisms of `bosonDomain`. -/
theorem bosonEnd_ext {S T : Module.End ℂ bosonDomain}
    (h : ∀ (ψ : bosonDomain) (n : ℕ), (S ψ : BosonFockSpace) n = (T ψ : BosonFockSpace) n) :
    S = T :=
  LinearMap.ext fun ψ ↦ bosonDomain_ext (h ψ)

/-- Coordinatewise scalar multiplication for vectors in `bosonDomain`. -/
@[simp]
theorem bosonDomain_smul_apply (c : ℂ) (ψ : bosonDomain) (n : ℕ) :
    ((c • ψ : bosonDomain) : BosonFockSpace) n = c * (ψ : BosonFockSpace) n := rfl

/-- Coordinatewise zero evaluation for `bosonDomain`. -/
@[simp]
theorem bosonDomain_zero_apply (n : ℕ) :
    (((0 : bosonDomain) : BosonFockSpace) n) = 0 := rfl

/-- Coordinatewise addition for vectors in `bosonDomain`. -/
@[simp]
theorem bosonDomain_add_apply (ψ φ : bosonDomain) (n : ℕ) :
    ((ψ + φ : bosonDomain) : BosonFockSpace) n =
      (ψ : BosonFockSpace) n + (φ : BosonFockSpace) n := rfl

/-- Coordinatewise subtraction for vectors in `bosonDomain`. -/
@[simp]
theorem bosonDomain_sub_apply (ψ φ : bosonDomain) (n : ℕ) :
    ((ψ - φ : bosonDomain) : BosonFockSpace) n =
      (ψ : BosonFockSpace) n - (φ : BosonFockSpace) n := rfl

private lemma memℓp_two_of_exp_moments {f : ℕ → ℂ}
    (hf : ∀ R : ℝ, 0 < R → Summable (fun n : ℕ ↦ R ^ n * ‖f n‖ ^ 2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (hf 1 zero_lt_one).congr fun n ↦ ?_
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, one_pow, one_mul]

private lemma norm_ofReal_sqrt_mul_sq {x : ℝ} (hx : 0 ≤ x) (w : ℂ) :
    ‖(Real.sqrt x : ℂ) * w‖ ^ 2 = x * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x), mul_pow,
    Real.sq_sqrt hx]

private lemma ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma nat_add_one_le_two_pow (n : ℕ) : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (n + 1) := by
  exact_mod_cast (n + 1).lt_two_pow_self.le

/-! ### Bosonic ladder, number, and degenerate falling-power operators -/

private lemma annihilate_exp_moments (ψ : bosonDomain) (R : ℝ) (hR : 0 < R) :
    Summable (fun n : ℕ ↦
      R ^ n * ‖(Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) (n + 1)‖ ^ 2) := by
  have hshift := ((summable_nat_add_iff 1).mpr (ψ.2 (2 * R) (by positivity))).mul_left R⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
  rw [norm_ofReal_sqrt_mul_sq (by positivity)]
  have hpow : R⁻¹ * (2 * R) ^ (n + 1) = R ^ n * (2 : ℝ) ^ (n + 1) := by
    rw [mul_pow, pow_succ R n]
    linear_combination (2 : ℝ) ^ (n + 1) * R ^ n * inv_mul_cancel₀ hR.ne'
  calc
    R ^ n * (((n : ℝ) + 1) * ‖(ψ : BosonFockSpace) (n + 1)‖ ^ 2)
      ≤ R ^ n * ((2 : ℝ) ^ (n + 1) * ‖(ψ : BosonFockSpace) (n + 1)‖ ^ 2) := by
        gcongr; exact nat_add_one_le_two_pow n
    _ = R⁻¹ * ((2 * R) ^ (n + 1) * ‖(ψ : BosonFockSpace) (n + 1)‖ ^ 2) := by
        rw [← mul_assoc, ← hpow, mul_assoc]

/-- The bosonic annihilation operator $a$ on `bosonDomain`, acting on occupation-number coordinates
by $(a \psi)_n = \sqrt{n + 1}\, \psi_{n + 1}$. -/
noncomputable def bosonAnnihilate : Module.End ℂ bosonDomain where
  toFun ψ :=
    ⟨⟨fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) (n + 1),
      by exact memℓp_two_of_exp_moments (annihilate_exp_moments ψ)⟩,
      by exact annihilate_exp_moments ψ⟩
  map_add' := by intro _ _; exact bosonDomain_ext fun _ ↦ mul_add _ _ _
  map_smul' := by intro c _; exact bosonDomain_ext fun _ ↦ mul_left_comm _ c _

/-- Coordinatewise defining formula for `bosonAnnihilate`. -/
theorem bosonAnnihilate_def (ψ : bosonDomain) (n : ℕ) :
    (bosonAnnihilate ψ : BosonFockSpace) n =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) (n + 1) := rfl

@[simp, grind =]
theorem bosonAnnihilate_apply_coe (ψ : bosonDomain) (n : ℕ) :
    (bosonAnnihilate ψ : BosonFockSpace) n =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) (n + 1) := rfl

private lemma create_exp_moments (ψ : bosonDomain) (R : ℝ) (hR : 0 < R) :
    Summable (fun k : ℕ ↦
      R ^ k *
        ‖(match k with
          | 0 => (0 : ℂ)
          | n + 1 => (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) n)‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((ψ.2 (2 * R) (by positivity)).mul_left (2 * R))
  dsimp only
  rw [norm_ofReal_sqrt_mul_sq (by positivity)]
  calc
    R ^ (n + 1) * (((n : ℝ) + 1) * ‖(ψ : BosonFockSpace) n‖ ^ 2)
      ≤ R ^ (n + 1) * ((2 : ℝ) ^ (n + 1) * ‖(ψ : BosonFockSpace) n‖ ^ 2) := by
        gcongr; exact nat_add_one_le_two_pow n
    _ = (2 * R) * ((2 * R) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2) := by ring

/-- The bosonic creation operator $a^\dagger$ on `bosonDomain`, acting on occupation-number
coordinates by $(a^\dagger \psi)_0 = 0$ and $(a^\dagger \psi)_{n + 1} = \sqrt{n + 1}\, \psi_n$. -/
noncomputable def bosonCreate : Module.End ℂ bosonDomain where
  toFun ψ :=
    ⟨⟨fun k : ℕ ↦
        match k with
        | 0 => 0
        | n + 1 => (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) n,
      by exact memℓp_two_of_exp_moments (create_exp_moments ψ)⟩,
      by exact create_exp_moments ψ⟩
  map_add' := by
    intro _ _; exact bosonDomain_ext fun k ↦ by cases k; exacts [(add_zero 0).symm, mul_add _ _ _]
  map_smul' := by
    intro c _
    exact bosonDomain_ext fun k ↦ by cases k; exacts [(mul_zero c).symm, mul_left_comm _ c _]

/-- Coordinatewise defining formula for `bosonCreate`. -/
theorem bosonCreate_def (ψ : bosonDomain) (k : ℕ) :
    (bosonCreate ψ : BosonFockSpace) k =
      match k with
      | 0 => 0
      | n + 1 => (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) n := rfl

@[simp, grind =]
theorem bosonCreate_apply_coe_zero (ψ : bosonDomain) :
    (bosonCreate ψ : BosonFockSpace) 0 = 0 := rfl

@[simp, grind =]
theorem bosonCreate_apply_coe_succ (ψ : bosonDomain) (n : ℕ) :
    (bosonCreate ψ : BosonFockSpace) (n + 1) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (ψ : BosonFockSpace) n := rfl

/-- The bosonic number operator $N = a^\dagger a$ on `bosonDomain`. -/
noncomputable def bosonNumber : Module.End ℂ bosonDomain := bosonCreate * bosonAnnihilate

/-- Unfolding identity for `bosonNumber`. -/
theorem bosonNumber_def : bosonNumber = bosonCreate * bosonAnnihilate := rfl

@[simp, grind =]
theorem bosonNumber_apply_coe (ψ : bosonDomain) (n : ℕ) :
    (bosonNumber ψ : BosonFockSpace) n = (n : ℂ) * (ψ : BosonFockSpace) n := by
  rw [bosonNumber_def, mul_apply_eq_comp]
  cases n with
  | zero => simp
  | succ m =>
    rw [bosonCreate_apply_coe_succ, bosonAnnihilate_apply_coe, ← mul_assoc,
      ofReal_sqrt_mul_self (by positivity)]
    push_cast; rfl

@[simp, grind =]
theorem bosonNumber_pow_apply_coe (k : ℕ) (ψ : bosonDomain) (n : ℕ) :
    ((bosonNumber ^ k) ψ : BosonFockSpace) n = (n : ℂ) ^ k * (ψ : BosonFockSpace) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, bosonNumber_apply_coe, ih, pow_succ', mul_assoc]

/-- The anti-normally ordered number operator $a a^\dagger$ on `bosonDomain`. -/
noncomputable def bosonAntiNumber : Module.End ℂ bosonDomain := bosonAnnihilate * bosonCreate

/-- Unfolding identity for `bosonAntiNumber`. -/
theorem bosonAntiNumber_def : bosonAntiNumber = bosonAnnihilate * bosonCreate := rfl

@[simp, grind =]
theorem bosonAntiNumber_apply_coe (ψ : bosonDomain) (n : ℕ) :
    (bosonAntiNumber ψ : BosonFockSpace) n = ((n : ℂ) + 1) * (ψ : BosonFockSpace) n := by
  rw [bosonAntiNumber_def, mul_apply_eq_comp, bosonAnnihilate_apply_coe,
    bosonCreate_apply_coe_succ, ← mul_assoc, ofReal_sqrt_mul_self (by positivity)]
  push_cast; rfl

/-- Operator identity $a a^\dagger = a^\dagger a + 1$ on `bosonDomain`. -/
theorem bosonAntiNumber_eq_bosonNumber_add_one : bosonAntiNumber = bosonNumber + 1 :=
  bosonEnd_ext fun ψ n ↦ by
    simp only [bosonAntiNumber_apply_coe, LinearMap.add_apply, Submodule.coe_add, lp.coeFn_add,
      Pi.add_apply, bosonNumber_apply_coe, one_apply_eq_self]
    ring

/-- Canonical bosonic commutation relation $a a^\dagger - a^\dagger a = 1$ on `bosonDomain`. -/
theorem bosonAnnihilate_mul_bosonCreate_sub :
    bosonAnnihilate * bosonCreate - bosonCreate * bosonAnnihilate = 1 := by
  rw [← bosonAntiNumber_def, ← bosonNumber_def, bosonAntiNumber_eq_bosonNumber_add_one,
    add_sub_cancel_left]

/-- Formal adjointness $\langle \psi, a^\dagger \varphi \rangle = \langle a \psi, \varphi \rangle$
for all $\psi, \varphi \in \mathcal{D}$. -/
theorem inner_bosonCreate_right (ψ φ : bosonDomain) :
    ⟪(ψ : BosonFockSpace), (bosonCreate φ : BosonFockSpace)⟫_ℂ =
      ⟪(bosonAnnihilate ψ : BosonFockSpace), (φ : BosonFockSpace)⟫_ℂ := by
  have hsumL := lp.hasSum_inner (𝕜 := ℂ) (ψ : BosonFockSpace) (bosonCreate φ : BosonFockSpace)
  have hzero : ⟪(ψ : BosonFockSpace) 0, (bosonCreate φ : BosonFockSpace) 0⟫_ℂ = 0 := by
    rw [bosonCreate_apply_coe_zero, inner_zero_right]
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      ⟪(ψ : BosonFockSpace) n, (bosonCreate φ : BosonFockSpace) n⟫_ℂ) 1).mpr hsumL
  rw [Finset.sum_range_one, hzero, sub_zero] at hshift
  refine hshift.unique ((lp.hasSum_inner (𝕜 := ℂ) (bosonAnnihilate ψ : BosonFockSpace)
    (φ : BosonFockSpace)).congr_fun fun n ↦ ?_)
  rw [bosonAnnihilate_apply_coe, bosonCreate_apply_coe_succ, RCLike.inner_apply',
    RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

/-- Symmetric formal adjointness
$\langle a^\dagger \psi, \varphi \rangle = \langle \psi, a \varphi \rangle$ for all
$\psi, \varphi \in \mathcal{D}$. -/
theorem inner_bosonCreate_left (ψ φ : bosonDomain) :
    ⟪(bosonCreate ψ : BosonFockSpace), (φ : BosonFockSpace)⟫_ℂ =
      ⟪(ψ : BosonFockSpace), (bosonAnnihilate φ : BosonFockSpace)⟫_ℂ := by
  rw [← inner_conj_symm (bosonCreate ψ : BosonFockSpace) (φ : BosonFockSpace),
    inner_bosonCreate_right, inner_conj_symm]

/-- Iterated formal adjointness $\langle \psi, (a^\dagger)^l \varphi \rangle =
\langle a^l \psi, \varphi \rangle$ for all $l \in \mathbb{N}$ and
$\psi, \varphi \in \mathcal{D}$. -/
theorem inner_bosonCreate_pow_right (l : ℕ) (ψ φ : bosonDomain) :
    ⟪(ψ : BosonFockSpace), ((bosonCreate ^ l) φ : BosonFockSpace)⟫_ℂ =
      ⟪((bosonAnnihilate ^ l) ψ : BosonFockSpace), (φ : BosonFockSpace)⟫_ℂ := by
  induction l generalizing ψ φ with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, inner_bosonCreate_right, ← mul_apply_eq_comp, ← pow_succ']

/-- Normal-ordered inner product identity
$\langle \psi, (a^\dagger)^l a^l \varphi \rangle = \langle a^l \psi, a^l \varphi \rangle$ on
`bosonDomain`. -/
theorem inner_bosonCreate_pow_mul_bosonAnnihilate_pow (l : ℕ) (ψ φ : bosonDomain) :
    ⟪(ψ : BosonFockSpace), ((bosonCreate ^ l * bosonAnnihilate ^ l) φ : BosonFockSpace)⟫_ℂ =
      ⟪((bosonAnnihilate ^ l) ψ : BosonFockSpace),
        ((bosonAnnihilate ^ l) φ : BosonFockSpace)⟫_ℂ := by
  rw [mul_apply_eq_comp, inner_bosonCreate_pow_right]

/-- Coordinate action of the normal-ordered monomial $(a^\dagger)^l a^l$ on `bosonDomain`. -/
@[grind =]
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_apply_coe (l : ℕ) (ψ : bosonDomain) (n : ℕ) :
    ((bosonCreate ^ l * bosonAnnihilate ^ l) ψ : BosonFockSpace) n =
      (n.descFactorial l : ℂ) * (ψ : BosonFockSpace) n := by
  induction l generalizing ψ n with
  | zero => simp
  | succ l ih =>
    have hmul : bosonCreate ^ (l + 1) * bosonAnnihilate ^ (l + 1) =
        bosonCreate * (bosonCreate ^ l * bosonAnnihilate ^ l) * bosonAnnihilate := by
      rw [pow_succ' bosonCreate l, pow_succ bosonAnnihilate l]; simp only [mul_assoc]
    rw [hmul, mul_apply_eq_comp, mul_apply_eq_comp]
    cases n with
    | zero => simp
    | succ m =>
      rw [bosonCreate_apply_coe_succ, ih (bosonAnnihilate ψ) m, bosonAnnihilate_apply_coe,
        Nat.succ_descFactorial_succ, Nat.cast_mul]
      have hsq := ofReal_sqrt_mul_self (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      push_cast at hsq ⊢
      linear_combination (m.descFactorial l : ℂ) * (ψ : BosonFockSpace) (m + 1) * hsq

/-- The degenerate $k$-th falling power $(a^\dagger a)_{k, \lambda}$ of the bosonic number operator
on `bosonDomain`, defined by evaluating the degenerate falling Pochhammer polynomial at
`bosonNumber`. -/
noncomputable def bosonDegPower (lam : ℝ) (k : ℕ) : Module.End ℂ bosonDomain :=
  Polynomial.aeval bosonNumber (degenerateDescPochhammer ℂ (lam : ℂ) k)

/-- Unfolding identity for `bosonDegPower`. -/
theorem bosonDegPower_def (lam : ℝ) (k : ℕ) :
    bosonDegPower lam k = Polynomial.aeval bosonNumber (degenerateDescPochhammer ℂ (lam : ℂ) k) :=
  rfl

/-- Classical specialization $(a^\dagger a)_{k, 0} = (a^\dagger a)^k$ at $\lambda = 0$. -/
theorem bosonDegPower_zero_left (k : ℕ) : bosonDegPower 0 k = bosonNumber ^ k := by
  rw [bosonDegPower_def, Complex.ofReal_zero, degenerateDescPochhammer_zero_left, map_pow,
    Polynomial.aeval_X]

@[simp, grind =]
theorem bosonDegPower_zero_right (lam : ℝ) : bosonDegPower lam 0 = 1 := by simp [bosonDegPower_def]

@[simp, grind =]
theorem bosonDegPower_one_right (lam : ℝ) : bosonDegPower lam 1 = bosonNumber := by
  simp [bosonDegPower_def]

private lemma aeval_bosonNumber_apply_coe (p : ℂ[X]) (ψ : bosonDomain) (n : ℕ) :
    (Polynomial.aeval bosonNumber p ψ : BosonFockSpace) n =
      p.eval (n : ℂ) * (ψ : BosonFockSpace) n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq, add_mul]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, bosonDomain_smul_apply,
      bosonNumber_pow_apply_coe, mul_assoc]

@[simp, grind =]
theorem bosonDegPower_apply_coe (lam : ℝ) (k : ℕ) (ψ : bosonDomain) (n : ℕ) :
    (bosonDegPower lam k ψ : BosonFockSpace) n =
      (degenerateDescFactorial lam (n : ℝ) k : ℂ) * (ψ : BosonFockSpace) n := by
  rw [bosonDegPower_def, aeval_bosonNumber_apply_coe, eval_degenerateDescPochhammer]
  rfl

/-! ### Occupation-number states $|m\rangle$ and Hilbert-basis expansion -/

/-- The $m$-th occupation-number basis vector $|m\rangle \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def numberStateVec (m : ℕ) : BosonFockSpace := lp.single 2 m (1 : ℂ)

/-- Unfolding identity for `numberStateVec`. -/
theorem numberStateVec_def (m : ℕ) : numberStateVec m = lp.single 2 m (1 : ℂ) := rfl

@[simp, grind =]
theorem numberStateVec_apply (m n : ℕ) :
    numberStateVec m n = if n = m then 1 else 0 := by
  rw [numberStateVec_def, lp.single_apply, Pi.single_apply]

/-- Every occupation-number vector $|m\rangle$ belongs to `bosonDomain`. -/
theorem numberStateVec_mem_bosonDomain (m : ℕ) : numberStateVec m ∈ bosonDomain := by
  intro R _
  refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
  rw [Finset.mem_singleton] at hn; simp [hn]

/-- The $m$-th occupation-number state $|m\rangle$ as an element of `bosonDomain`. -/
noncomputable def numberState (m : ℕ) : bosonDomain :=
  ⟨numberStateVec m, by exact numberStateVec_mem_bosonDomain m⟩

/-- Unfolding identity for `numberState`. -/
theorem numberState_def (m : ℕ) :
    numberState m = ⟨numberStateVec m, numberStateVec_mem_bosonDomain m⟩ := rfl

@[simp, grind =]
theorem numberState_coe (m : ℕ) : (numberState m : BosonFockSpace) = numberStateVec m := rfl

/-- Every occupation-number vector $|m\rangle$ in `BosonFockSpace` is nonzero. -/
theorem numberStateVec_ne_zero (m : ℕ) : numberStateVec m ≠ 0 := fun h ↦ by
  simpa using congrArg (fun f : BosonFockSpace ↦ f m) h

/-- Every occupation-number state $|m\rangle$ in `bosonDomain` is nonzero. -/
theorem numberState_ne_zero (m : ℕ) : numberState m ≠ 0 := fun h ↦
  numberStateVec_ne_zero m (congrArg Subtype.val h)

@[simp]
theorem norm_numberStateVec (m : ℕ) : ‖numberStateVec m‖ = 1 := by
  rw [numberStateVec_def]
  exact (lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) m (1 : ℂ)).trans norm_one

/-- Kronecker orthonormality $\langle m | n \rangle = \delta_{m, n}$ of the occupation-number
basis vectors. -/
theorem inner_numberStateVec (m n : ℕ) :
    ⟪numberStateVec m, numberStateVec n⟫_ℂ = if m = n then 1 else 0 := by
  rw [numberStateVec_def, lp.inner_single_left, numberStateVec_apply]
  by_cases h : m = n
  · subst h; simp
  · rw [ite_eq_right h, inner_zero_right]

/-- The vacuum state $|0\rangle$ is annihilated by $a$. -/
@[simp]
theorem bosonAnnihilate_numberState_zero : bosonAnnihilate (numberState 0) = 0 := by ext n; simp

/-- Annihilation action $a |m + 1\rangle = \sqrt{m + 1}\, |m\rangle$ on excited number states. -/
theorem bosonAnnihilate_numberState_succ (m : ℕ) :
    bosonAnnihilate (numberState (m + 1)) = (Real.sqrt ((m : ℝ) + 1) : ℂ) • numberState m := by
  ext n
  simp only [bosonAnnihilate_apply_coe, numberState_coe, numberStateVec_apply,
    Nat.add_right_cancel_iff, bosonDomain_smul_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Uniform annihilation formula $a |m\rangle = \sqrt{m}\, |m - 1\rangle$ for all $m \in \mathbb{N}$
(vanishing at $m = 0$ via $\sqrt{0} = 0$). -/
theorem bosonAnnihilate_numberState (m : ℕ) :
    bosonAnnihilate (numberState m) = (Real.sqrt (m : ℝ) : ℂ) • numberState (m - 1) := by
  cases m with
  | zero => simp
  | succ m => simpa [Nat.cast_add_one] using bosonAnnihilate_numberState_succ m

/-- Creation action $a^\dagger |m\rangle = \sqrt{m + 1}\, |m + 1\rangle$ for all
$m \in \mathbb{N}$. -/
theorem bosonCreate_numberState (m : ℕ) :
    bosonCreate (numberState m) = (Real.sqrt ((m : ℝ) + 1) : ℂ) • numberState (m + 1) := by
  ext k
  cases k with
  | zero =>
    rw [bosonCreate_apply_coe_zero, bosonDomain_smul_apply, numberState_coe, numberStateVec_apply]
    simp
  | succ n =>
    simp only [bosonCreate_apply_coe_succ, numberState_coe, numberStateVec_apply,
      bosonDomain_smul_apply, Nat.add_right_cancel_iff]
    split_ifs with h
    · subst h; rfl
    · simp

/-- Number-operator eigenvalue equation $a^\dagger a |m\rangle = m |m\rangle$ for all
$m \in \mathbb{N}$. -/
theorem bosonNumber_numberState (m : ℕ) :
    bosonNumber (numberState m) = (m : ℂ) • numberState m := by
  ext n
  simp only [bosonNumber_apply_coe, numberState_coe, numberStateVec_apply, bosonDomain_smul_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Normal-ordered power action $(a^\dagger)^l a^l |m\rangle = (m)_l\, |m\rangle$ on occupation
number states. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_numberState (l m : ℕ) :
    (bosonCreate ^ l * bosonAnnihilate ^ l) (numberState m) =
      (m.descFactorial l : ℂ) • numberState m := by
  ext n
  simp only [bosonCreate_pow_mul_bosonAnnihilate_pow_apply_coe, numberState_coe,
    numberStateVec_apply, bosonDomain_smul_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Degenerate falling-power eigenvalue equation
$(a^\dagger a)_{k, \lambda} |m\rangle = (m)_{k, \lambda}\, |m\rangle$ on occupation number
states. -/
theorem bosonDegPower_numberState (lam : ℝ) (k m : ℕ) :
    bosonDegPower lam k (numberState m) =
      (degenerateDescFactorial lam (m : ℝ) k : ℂ) • numberState m := by
  ext n
  simp only [bosonDegPower_apply_coe, numberState_coe, numberStateVec_apply,
    bosonDomain_smul_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Norm-convergent occupation-number expansion $\psi = \sum_{n=0}^{\infty} \psi_n |n\rangle$ for
every vector $\psi \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem hasSum_numberStateVec (ψ : BosonFockSpace) :
    HasSum (fun n : ℕ ↦ (ψ n) • numberStateVec n) ψ := by
  refine (lp.hasSum_single ENNReal.ofNat_ne_top ψ).congr_fun fun n ↦ ?_
  rw [numberStateVec_def, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The exponential-moment domain `bosonDomain` is norm-dense in `BosonFockSpace`. -/
theorem topologicalClosure_bosonDomain : bosonDomain.topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  rintro ψ -
  refine mem_closure_of_tendsto (hasSum_numberStateVec ψ) (Eventually.of_forall fun s ↦ ?_)
  exact bosonDomain.sum_mem fun n _ ↦ bosonDomain.smul_mem (ψ n) (numberStateVec_mem_bosonDomain n)

/-- The exponential-moment domain `bosonDomain` is a proper subspace of `BosonFockSpace`
(witnessed by $\psi_n = 2^{-n} \in \ell^2(\mathbb{N}, \mathbb{C})$, whose exponential moment
diverges at $R = 4$). -/
theorem bosonDomain_ne_top : bosonDomain ≠ ⊤ := by
  intro htop
  let f : ℕ → ℂ := fun n ↦ ((2 : ℝ)⁻¹ ^ n : ℂ)
  have hmem2 : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by positivity) (by norm_num)).congr
      fun n ↦ ?_
    dsimp only [f]
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  let ψ : BosonFockSpace := ⟨f, hmem2⟩
  have hψn : ∀ n : ℕ, ψ n = ((2 : ℝ)⁻¹ ^ n : ℂ) := fun _ ↦ rfl
  have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
    ((htop ▸ Submodule.mem_top : ψ ∈ bosonDomain) 4 (by norm_num)).congr fun n ↦ by
      rw [hψn n, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
        mul_comm n 2, pow_mul, ← mul_pow]
      norm_num
  have hlim := hconst.tendsto_atTop_zero
  rw [tendsto_const_nhds_iff] at hlim
  exact one_ne_zero hlim

private lemma sqrt_succ_factorial (n : ℕ) :
    (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Complex.ofReal_mul]

private lemma seq_eq_pow_div_sqrt_factorial_of_rec {f : ℕ → ℂ} {z : ℂ}
    (h : ∀ n : ℕ, (Real.sqrt ((n : ℝ) + 1) : ℂ) * f (n + 1) = z * f n) (n : ℕ) :
    f n = (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n
    have hsqrt_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfac_ne : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
    rw [ih] at hn
    rw [sqrt_succ_factorial n, pow_succ']
    apply mul_left_cancel₀ hsqrt_ne
    rw [hn]; field_simp [hsqrt_ne, hfac_ne]

/-- Any vector $\psi \in \ell^2(\mathbb{N}, \mathbb{C})$ satisfying the formal annihilation
eigenvalue recurrence $\sqrt{n + 1}\, \psi_{n + 1} = z \psi_n$ belongs to `bosonDomain`. -/
theorem mem_bosonDomain_of_annihilate_rec {ψ : BosonFockSpace} {z : ℂ}
    (h : ∀ n : ℕ, (Real.sqrt ((n : ℝ) + 1) : ℂ) * ψ (n + 1) = z * ψ n) :
    ψ ∈ bosonDomain := by
  intro R _
  refine ((NormedSpace.expSeries_div_hasSum_exp (R * ‖z‖ ^ 2)).summable.mul_left
    (‖ψ 0‖ ^ 2)).congr fun n ↦ ?_
  symm
  rw [seq_eq_pow_div_sqrt_factorial_of_rec h n, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← pow_mul ‖z‖ n 2, mul_comm n 2, pow_mul]
  ring

/-! ### Coherent-state eigenproblem classification and Glauber coherent states -/

/-- Duality characterization of annihilation eigenstates in `bosonDomain`:
$a \psi = z \psi$ if and only if
$\langle \psi, a^\dagger \varphi \rangle = \overline{z} \langle \psi, \varphi \rangle$ for all
$\varphi \in \mathcal{D}$. -/
theorem annihilate_eigen_iff_inner_create (ψ : bosonDomain) (z : ℂ) :
    bosonAnnihilate ψ = z • ψ ↔
      ∀ φ : bosonDomain,
        ⟪(ψ : BosonFockSpace), (bosonCreate φ : BosonFockSpace)⟫_ℂ =
          starRingEnd ℂ z * ⟪(ψ : BosonFockSpace), (φ : BosonFockSpace)⟫_ℂ := by
  refine ⟨fun h φ ↦ by rw [inner_bosonCreate_right, h, Submodule.coe_smul, inner_smul_left],
    fun h ↦ ?_⟩
  let w : bosonDomain := bosonAnnihilate ψ - z • ψ
  have hw_coe : (w : BosonFockSpace) =
      (bosonAnnihilate ψ : BosonFockSpace) - z • (ψ : BosonFockSpace) := rfl
  have hw : ⟪(w : BosonFockSpace), (w : BosonFockSpace)⟫_ℂ = 0 := by
    calc
      ⟪(w : BosonFockSpace), (w : BosonFockSpace)⟫_ℂ =
          ⟪(bosonAnnihilate ψ : BosonFockSpace) - z • (ψ : BosonFockSpace),
            (w : BosonFockSpace)⟫_ℂ := by rw [hw_coe]
      _ = ⟪(bosonAnnihilate ψ : BosonFockSpace), (w : BosonFockSpace)⟫_ℂ -
            starRingEnd ℂ z * ⟪(ψ : BosonFockSpace), (w : BosonFockSpace)⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left]
      _ = 0 := by rw [← inner_bosonCreate_right ψ w, h w, sub_self]
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hw))

/-- Occupation-number series expansion
$a \psi = \sum_{n=0}^{\infty} \psi_{n + 1} \sqrt{n + 1}\, |n\rangle$ for every vector
$\psi \in \mathcal{D}$. -/
theorem hasSum_bosonAnnihilate_numberStateVec (ψ : bosonDomain) :
    HasSum (fun n : ℕ ↦
        ((ψ : BosonFockSpace) (n + 1) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) • numberStateVec n)
      (bosonAnnihilate ψ : BosonFockSpace) :=
  (hasSum_numberStateVec (bosonAnnihilate ψ : BosonFockSpace)).congr_fun fun n ↦ by
    rw [bosonAnnihilate_apply_coe, mul_comm]

/-- Occupation-number operator series expansion
$a \psi = \sum_{n=0}^{\infty} \psi_n a |n\rangle$ for every vector $\psi \in \mathcal{D}$. -/
theorem hasSum_bosonAnnihilate_numberState_series (ψ : bosonDomain) :
    HasSum
      (fun n : ℕ ↦ (ψ : BosonFockSpace) n • (bosonAnnihilate (numberState n) : BosonFockSpace))
      (bosonAnnihilate ψ : BosonFockSpace) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have hzero :
      (ψ : BosonFockSpace) 0 • (bosonAnnihilate (numberState 0) : BosonFockSpace) = 0 := by
    rw [bosonAnnihilate_numberState_zero, Submodule.coe_zero, smul_zero]
  rw [Finset.sum_range_one, hzero, sub_zero]
  refine (hasSum_bosonAnnihilate_numberStateVec ψ).congr_fun fun n ↦ ?_
  rw [bosonAnnihilate_numberState_succ, Submodule.coe_smul, numberState_coe, smul_smul]

/-- Eigenvalue-shifted occupation-number series expansion
$a \psi = \sum_{n=0}^{\infty} z \psi_n |n\rangle$ for any annihilation eigenstate
$a \psi = z \psi$ in `bosonDomain`. -/
theorem hasSum_smul_numberStateVec_of_bosonAnnihilate_eq_smul {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ) :
    HasSum (fun n : ℕ ↦ (z * (ψ : BosonFockSpace) n) • numberStateVec n)
      (bosonAnnihilate ψ : BosonFockSpace) := by
  rw [h]
  exact (hasSum_numberStateVec ((z • ψ : bosonDomain) : BosonFockSpace)).congr_fun fun n ↦ by
    rw [bosonDomain_smul_apply]

/-- Single-step coordinate recurrence $\psi_{n + 1} = \frac{z}{\sqrt{n + 1}}\, \psi_n$ for any
annihilation eigenstate $a \psi = z \psi$ in `bosonDomain`. -/
theorem coeff_succ_of_bosonAnnihilate_eq_smul {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ) (n : ℕ) :
    (ψ : BosonFockSpace) (n + 1) =
      (z / (Real.sqrt ((n : ℝ) + 1) : ℂ)) * (ψ : BosonFockSpace) n := by
  have hn := congrArg (fun v : bosonDomain ↦ (v : BosonFockSpace) n) h
  simp only [bosonAnnihilate_apply_coe, bosonDomain_smul_apply] at hn
  have hsqrt_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  apply mul_left_cancel₀ hsqrt_ne
  rw [hn, ← mul_assoc, mul_div_cancel₀ _ hsqrt_ne]

/-- Coordinate recurrence $\psi_n = \frac{z^n}{\sqrt{n!}}\, \psi_0$ for any annihilation
eigenstate $a \psi = z \psi$ in `bosonDomain`. -/
theorem coeff_of_bosonAnnihilate_eq_smul {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ) (n : ℕ) :
    (ψ : BosonFockSpace) n =
      (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) * (ψ : BosonFockSpace) 0 := by
  refine seq_eq_pow_div_sqrt_factorial_of_rec (fun m ↦ ?_) n
  have hm := congrArg (fun v : bosonDomain ↦ (v : BosonFockSpace) m) h
  simp only [bosonAnnihilate_apply_coe, bosonDomain_smul_apply] at hm
  exact hm

/-- Number-state series expansion
$\psi = \sum_{n=0}^{\infty} \psi_0 \frac{z^n}{\sqrt{n!}} |n\rangle$ for any annihilation
eigenstate $a \psi = z \psi$ in `bosonDomain`. -/
theorem hasSum_of_bosonAnnihilate_eq_smul {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ) :
    HasSum (fun n : ℕ ↦
        ((ψ : BosonFockSpace) 0 * (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ))) • numberStateVec n)
      (ψ : BosonFockSpace) :=
  (hasSum_numberStateVec (ψ : BosonFockSpace)).congr_fun fun n ↦ by
    rw [coeff_of_bosonAnnihilate_eq_smul h n, mul_comm]

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x; rwa [← Real.exp_eq_exp_ℝ] at h

private lemma complex_hasSum_exp (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z; rwa [← Complex.exp_eq_exp_ℂ] at h

/-- Squared-norm identity $\langle \psi, \psi \rangle = |\psi_0|^2 e^{|z|^2}$ for any annihilation
eigenstate $a \psi = z \psi$ in `bosonDomain`. -/
theorem inner_self_of_bosonAnnihilate_eq_smul {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ) :
    ⟪(ψ : BosonFockSpace), (ψ : BosonFockSpace)⟫_ℂ =
      ((‖(ψ : BosonFockSpace) 0‖ ^ 2 * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) := by
  let c0 : ℂ := (ψ : BosonFockSpace) 0
  have hexpC := Complex.ofRealCLM.hasSum ((real_hasSum_exp (‖z‖ ^ 2)).mul_left (‖c0‖ ^ 2))
  refine (lp.hasSum_inner (𝕜 := ℂ) (ψ : BosonFockSpace) (ψ : BosonFockSpace)).unique
    (hexpC.congr_fun fun n ↦ ?_)
  have hc : (ψ : BosonFockSpace) n = (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) * c0 :=
    coeff_of_bosonAnnihilate_eq_smul h n
  rw [inner_self_eq_norm_sq_to_K, hc, Complex.ofRealCLM_apply]
  have hnorm : ‖(z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) * c0‖ ^ 2 =
      ‖c0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
    ring
  rw [RCLike.ofReal_alg, Complex.real_smul, mul_one, ← Complex.ofReal_pow, hnorm]

/-- Phase classification for normalized annihilation eigenstates: if $a \psi = z \psi$ and
$\langle \psi, \psi \rangle = 1$, then $\psi_0 = e^{-|z|^2 / 2} e^{i \theta}$ for some real phase
$\theta \in \mathbb{R}$. -/
theorem exists_phase_of_bosonAnnihilate_eq_smul {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ)
    (hnorm : ⟪(ψ : BosonFockSpace), (ψ : BosonFockSpace)⟫_ℂ = 1) :
    ∃ θ : ℝ, (ψ : BosonFockSpace) 0 =
      (Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  let c0 : ℂ := (ψ : BosonFockSpace) 0
  have hc0_eq : (ψ : BosonFockSpace) 0 = c0 := rfl
  have h1 : ‖c0‖ ^ 2 * Real.exp (‖z‖ ^ 2) = 1 := by
    have hc := (inner_self_of_bosonAnnihilate_eq_smul h).symm.trans hnorm
    rw [hc0_eq] at hc
    exact Complex.ofReal_inj.mp (by simpa using hc)
  let w : ℂ := c0 * (Real.exp (‖z‖ ^ 2 / 2) : ℂ)
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      sq (Real.exp _), ← Real.exp_add, add_halves]
    exact h1
  have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  refine ⟨Complex.arg w, ?_⟩
  have harg := Complex.norm_mul_exp_arg_mul_I w
  rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm (Complex.arg w : ℂ) Complex.I] at harg
  rw [hc0_eq, harg]
  dsimp only [w]
  calc
    c0 = c0 * ((Real.exp (-(‖z‖ ^ 2) / 2) * Real.exp (‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
      rw [← Real.exp_add, show -(‖z‖ ^ 2) / 2 + ‖z‖ ^ 2 / 2 = 0 by ring, Real.exp_zero,
        Complex.ofReal_one, mul_one]
    _ = (Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) * (c0 * (Real.exp (‖z‖ ^ 2 / 2) : ℂ)) := by
      push_cast; ring

private lemma coherent_exp_moments (z : ℂ) (R : ℝ) (_ : 0 < R) :
    Summable (fun n : ℕ ↦
      R ^ n *
        ‖(Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) *
          (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ))‖ ^ 2) := by
  refine ((real_hasSum_exp (R * ‖z‖ ^ 2)).summable.mul_left (Real.exp (-(‖z‖ ^ 2)))).congr
    fun n ↦ ?_
  symm
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), sq (Real.exp _), ← Real.exp_add,
    show -(‖z‖ ^ 2) / 2 + -(‖z‖ ^ 2) / 2 = -(‖z‖ ^ 2) by ring, mul_pow,
    ← pow_mul ‖z‖ n 2, mul_comm n 2, pow_mul]
  ring

/-- The normalized Glauber coherent-state vector
$|z\rangle = e^{-|z|^2 / 2} \sum_{n=0}^{\infty} \frac{z^n}{\sqrt{n!}} |n\rangle$ in
`BosonFockSpace`. -/
noncomputable def coherentStateVec (z : ℂ) : BosonFockSpace :=
  ⟨fun n : ℕ ↦
      (Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) * (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)),
    by exact memℓp_two_of_exp_moments (coherent_exp_moments z)⟩

/-- Coordinatewise defining formula for `coherentStateVec`. -/
theorem coherentStateVec_def (z : ℂ) (n : ℕ) :
    coherentStateVec z n =
      (Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) * (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem coherentStateVec_apply (z : ℂ) (n : ℕ) :
    coherentStateVec z n =
      (Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) * (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := rfl

/-- Every coherent-state vector $|z\rangle$ lies in `bosonDomain`. -/
theorem coherentStateVec_mem_bosonDomain (z : ℂ) : coherentStateVec z ∈ bosonDomain :=
  coherent_exp_moments z

/-- The normalized Glauber coherent state $|z\rangle$ as an element of `bosonDomain`. -/
noncomputable def coherentState (z : ℂ) : bosonDomain :=
  ⟨coherentStateVec z, by exact coherentStateVec_mem_bosonDomain z⟩

/-- Unfolding identity for `coherentState`. -/
theorem coherentState_def (z : ℂ) :
    coherentState z = ⟨coherentStateVec z, coherentStateVec_mem_bosonDomain z⟩ := rfl

@[simp, grind =]
theorem coherentState_coe (z : ℂ) : (coherentState z : BosonFockSpace) = coherentStateVec z := rfl

/-- At $z = 0$, the coherent state $|0\rangle$ coincides with the vacuum number state. -/
theorem coherentState_zero : coherentState 0 = numberState 0 := by ext n; cases n <;> simp

/-- Norm-convergent number-state series expansion
$|z\rangle = \sum_{n=0}^{\infty} e^{-|z|^2 / 2} \frac{z^n}{\sqrt{n!}} |n\rangle$ in
`BosonFockSpace`. -/
theorem hasSum_coherentStateVec (z : ℂ) :
    HasSum (fun n : ℕ ↦
        ((Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) *
          (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ))) • numberStateVec n)
      (coherentStateVec z) :=
  hasSum_numberStateVec (coherentStateVec z)

/-- Full phase-uniqueness classification of normalized coherent states: every normalized
annihilation eigenstate $a \psi = z \psi$ in `bosonDomain` equals $e^{i \theta} |z\rangle$ for
some real phase $\theta \in \mathbb{R}$. -/
theorem exists_phase_eq_smul_coherentState {ψ : bosonDomain} {z : ℂ}
    (h : bosonAnnihilate ψ = z • ψ)
    (hnorm : ⟪(ψ : BosonFockSpace), (ψ : BosonFockSpace)⟫_ℂ = 1) :
    ∃ θ : ℝ, ψ = Complex.exp (Complex.I * (θ : ℂ)) • coherentState z := by
  obtain ⟨θ, hθ⟩ := exists_phase_of_bosonAnnihilate_eq_smul h hnorm
  refine ⟨θ, bosonDomain_ext fun n ↦ ?_⟩
  rw [coeff_of_bosonAnnihilate_eq_smul h n, hθ, bosonDomain_smul_apply, coherentState_coe,
    coherentStateVec_apply]
  ring

/-- Coherent-state eigenvalue equation $a |z\rangle = z |z\rangle$ in `bosonDomain`. -/
@[simp]
theorem bosonAnnihilate_coherentState (z : ℂ) :
    bosonAnnihilate (coherentState z) = z • coherentState z := by
  ext n
  simp only [bosonAnnihilate_apply_coe, coherentState_coe, coherentStateVec_apply,
    bosonDomain_smul_apply]
  have hsqrt_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [sqrt_succ_factorial n, pow_succ']
  field_simp [hsqrt_ne]
  ring

/-- Bra eigenstate equation
$\langle z | a^\dagger \varphi \rangle = \overline{z} \langle z | \varphi \rangle$ for Glauber
coherent states $|z\rangle$ and all $\varphi \in \mathcal{D}$. -/
theorem inner_coherentState_bosonCreate (z : ℂ) (φ : bosonDomain) :
    ⟪coherentStateVec z, (bosonCreate φ : BosonFockSpace)⟫_ℂ =
      starRingEnd ℂ z * ⟪coherentStateVec z, (φ : BosonFockSpace)⟫_ℂ :=
  (annihilate_eigen_iff_inner_create (coherentState z) z).mp (bosonAnnihilate_coherentState z) φ

/-- Iterated eigenvalue equation $a^l |z\rangle = z^l |z\rangle$ in `bosonDomain`. -/
@[simp]
theorem bosonAnnihilate_pow_coherentState (z : ℂ) (l : ℕ) :
    (bosonAnnihilate ^ l) (coherentState z) = (z ^ l) • coherentState z := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, bosonAnnihilate_coherentState, smul_smul,
      pow_succ]

/-- Reproducing-kernel inner product
$\langle x | y \rangle = \exp\bigl(-\frac{1}{2}(|x|^2 + |y|^2) + \overline{x} y\bigr)$ between
any two coherent states $x, y \in \mathbb{C}$. -/
theorem inner_coherentStateVec (x y : ℂ) :
    ⟪coherentStateVec x, coherentStateVec y⟫_ℂ =
      Complex.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2) + starRingEnd ℂ x * y) := by
  have hexp : HasSum (fun n : ℕ ↦
      Complex.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2)) *
        ((starRingEnd ℂ x * y) ^ n / (n.factorial : ℂ)))
      (Complex.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2) + starRingEnd ℂ x * y)) := by
    rw [Complex.exp_add]; exact (complex_hasSum_exp (starRingEnd ℂ x * y)).mul_left _
  refine (lp.hasSum_inner (𝕜 := ℂ) (coherentStateVec x) (coherentStateVec y)).unique
    (hexp.congr_fun fun n ↦ ?_)
  rw [RCLike.inner_apply', coherentStateVec_apply, coherentStateVec_apply, map_mul, map_div₀,
    map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  have hpre : (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) * (Real.exp (-(‖y‖ ^ 2) / 2) : ℂ) =
      Complex.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hfac_sq : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
      (n.factorial : ℂ) := by
    rw [ofReal_sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hmul :
      (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) *
          ((starRingEnd ℂ x) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) *
        ((Real.exp (-(‖y‖ ^ 2) / 2) : ℂ) * (y ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ))) =
      ((Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) * (Real.exp (-(‖y‖ ^ 2) / 2) : ℂ)) *
        (((starRingEnd ℂ x) ^ n * y ^ n) /
          ((Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ))) := by ring
  rw [hmul, hpre, hfac_sq, mul_pow]

private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa using (RCLike.inner_apply' z z).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z)

/-- Normalization identity $\langle z | z \rangle = 1$ for Glauber coherent states. -/
theorem inner_coherentStateVec_self (z : ℂ) :
    ⟪coherentStateVec z, coherentStateVec z⟫_ℂ = 1 := by
  rw [inner_coherentStateVec, conj_mul_self_eq_norm_sq]
  rw [show -(((‖z‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) / 2) + ((‖z‖ ^ 2 : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero]

@[simp]
theorem norm_coherentStateVec (z : ℂ) : ‖coherentStateVec z‖ = 1 := by
  have hsq : ‖coherentStateVec z‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_coherentStateVec_self, RCLike.one_re]
  nlinarith [norm_nonneg (coherentStateVec z)]

/-- Unsimplified normal-ordered coherent-state expectation
$\langle z | (a^\dagger)^l a^l | z \rangle = \overline{z}^l z^l \langle z | z \rangle$. -/
theorem inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow_eq_mul (z : ℂ) (l : ℕ) :
    ⟪coherentStateVec z,
        ((bosonCreate ^ l * bosonAnnihilate ^ l) (coherentState z) : BosonFockSpace)⟫_ℂ =
      (starRingEnd ℂ z) ^ l * z ^ l * ⟪coherentStateVec z, coherentStateVec z⟫_ℂ := by
  rw [← coherentState_coe z, inner_bosonCreate_pow_mul_bosonAnnihilate_pow,
    bosonAnnihilate_pow_coherentState, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    coherentState_coe, map_pow, mul_assoc]

/-- Normal-ordered coherent-state moment identity
$\langle z | (a^\dagger)^l a^l | z \rangle = |z|^{2l}$ for all $z \in \mathbb{C}$ and
$l \in \mathbb{N}$. -/
theorem inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow (z : ℂ) (l : ℕ) :
    ⟪coherentStateVec z,
        ((bosonCreate ^ l * bosonAnnihilate ^ l) (coherentState z) : BosonFockSpace)⟫_ℂ =
      ((‖z‖ ^ 2) ^ l : ℂ) := by
  rw [inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow_eq_mul,
    inner_coherentStateVec_self, mul_one, ← mul_pow, conj_mul_self_eq_norm_sq]
  norm_cast

/-! ### Degenerate exponential operators, strong power series, and intertwining identities -/

private lemma degenerateExp_pos_of_pos {lam : ℝ} (x : ℝ) {t : ℝ} (hpos : 0 < 1 + lam * t) :
    0 < Real.degenerateExp lam x t := by
  by_cases hlam : lam = 0
  · subst hlam; simpa using Real.exp_pos (x * t)
  · rw [Real.degenerateExp_of_ne_zero hlam]; exact Real.rpow_pos_of_pos hpos (x / lam)

private lemma degenerateExp_natCast_eq_pow {lam t : ℝ} (hpos : 0 < 1 + lam * t) (n : ℕ) :
    Real.degenerateExp lam (n : ℝ) t = Real.degenerateExp lam 1 t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one, Real.degenerateExp_add (n : ℝ) 1 t hpos, ih, pow_succ]

private lemma bosonDegExp_exp_moments {lam : ℝ} (c : ℝ) {t : ℝ} (hpos : 0 < 1 + lam * t)
    (ψ : bosonDomain) (R : ℝ) (hR : 0 < R) :
    Summable (fun n : ℕ ↦
      R ^ n * ‖(Real.degenerateExp lam ((n : ℝ) + c) t : ℂ) * (ψ : BosonFockSpace) n‖ ^ 2) := by
  let q : ℝ := Real.degenerateExp lam 1 t
  let C : ℝ := Real.degenerateExp lam c t
  have hq : 0 < q := degenerateExp_pos_of_pos 1 hpos
  have hC : 0 < C := degenerateExp_pos_of_pos c hpos
  refine ((ψ.2 (R * q ^ 2) (by positivity)).mul_left (C ^ 2)).congr fun n ↦ ?_
  have hsplit : Real.degenerateExp lam ((n : ℝ) + c) t = C * q ^ n := by
    rw [Real.degenerateExp_add (n : ℝ) c t hpos, degenerateExp_natCast_eq_pow hpos n, mul_comm]
  rw [norm_mul, Complex.norm_real, hsplit, Real.norm_of_nonneg (by positivity), mul_pow]; ring

/-- The shifted degenerate exponential operator $e_\lambda^{a^\dagger a + c}(t)$ on `bosonDomain`,
multiplying the $n$-th occupation-number amplitude by $e_\lambda^{n + c}(t)$ on
$\{1 + \lambda t > 0\}$ and set to $0$ outside $\{1 + \lambda t > 0\}$. -/
noncomputable def bosonDegExp (lam c t : ℝ) : Module.End ℂ bosonDomain :=
  if hpos : 0 < 1 + lam * t then
    { toFun := fun ψ ↦
        ⟨⟨fun n : ℕ ↦ (Real.degenerateExp lam ((n : ℝ) + c) t : ℂ) * (ψ : BosonFockSpace) n,
          by exact memℓp_two_of_exp_moments (bosonDegExp_exp_moments c hpos ψ)⟩,
          by exact bosonDegExp_exp_moments c hpos ψ⟩
      map_add' := by intro _ _; exact bosonDomain_ext fun _ ↦ mul_add _ _ _
      map_smul' := by intro a _; exact bosonDomain_ext fun _ ↦ mul_left_comm _ a _ }
  else 0

/-- Coordinatewise characterization of `bosonDegExp` for all $\lambda, c, t \in \mathbb{R}$. -/
theorem bosonDegExp_def (lam c t : ℝ) (ψ : bosonDomain) (n : ℕ) :
    (bosonDegExp lam c t ψ : BosonFockSpace) n =
      if 0 < 1 + lam * t then
        (Real.degenerateExp lam ((n : ℝ) + c) t : ℂ) * (ψ : BosonFockSpace) n
      else 0 := by
  unfold bosonDegExp; split_ifs <;> rfl

@[simp, grind =]
theorem bosonDegExp_apply_coe_of_pos {lam c t : ℝ} (hpos : 0 < 1 + lam * t) (ψ : bosonDomain)
    (n : ℕ) :
    (bosonDegExp lam c t ψ : BosonFockSpace) n =
      (Real.degenerateExp lam ((n : ℝ) + c) t : ℂ) * (ψ : BosonFockSpace) n := by
  rw [bosonDegExp_def, ite_eq_left hpos]

/-- Outside the domain $\{1 + \lambda t > 0\}$, `bosonDegExp` vanishes. -/
theorem bosonDegExp_of_not_pos {lam c t : ℝ} (h : ¬ 0 < 1 + lam * t) :
    bosonDegExp lam c t = 0 := by unfold bosonDegExp; exact dite_eq_right h

/-- At $t = 0$, $e_\lambda^{a^\dagger a + c}(0) = 1$ on `bosonDomain`. -/
theorem bosonDegExp_zero_time (lam c : ℝ) : bosonDegExp lam c 0 = 1 :=
  bosonEnd_ext fun _ _ ↦ by
    rw [bosonDegExp_apply_coe_of_pos (by norm_num : (0 : ℝ) < 1 + lam * 0)]; simp

/-- Action of $e_\lambda^{a^\dagger a + c}(t)$ on occupation-number states $|n\rangle$ when
$1 + \lambda t > 0$. -/
theorem bosonDegExp_numberState {lam c t : ℝ} (hpos : 0 < 1 + lam * t) (n : ℕ) :
    bosonDegExp lam c t (numberState n) =
      (Real.degenerateExp lam ((n : ℝ) + c) t : ℂ) • numberState n := by
  ext m
  simp only [bosonDegExp_apply_coe_of_pos hpos, numberState_coe, numberStateVec_apply,
    bosonDomain_smul_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- The degenerate exponential $e_\lambda^{a^\dagger a}(t)$ of the bosonic number operator on
`bosonDomain`. -/
noncomputable def bosonNumberDegExp (lam t : ℝ) : Module.End ℂ bosonDomain := bosonDegExp lam 0 t

/-- Unfolding identity for `bosonNumberDegExp`. -/
theorem bosonNumberDegExp_def (lam t : ℝ) : bosonNumberDegExp lam t = bosonDegExp lam 0 t := rfl

@[simp, grind =]
theorem bosonNumberDegExp_apply_coe_of_pos {lam t : ℝ} (hpos : 0 < 1 + lam * t) (ψ : bosonDomain)
    (n : ℕ) :
    (bosonNumberDegExp lam t ψ : BosonFockSpace) n =
      (Real.degenerateExp lam (n : ℝ) t : ℂ) * (ψ : BosonFockSpace) n := by
  rw [bosonNumberDegExp_def, bosonDegExp_apply_coe_of_pos hpos, add_zero]

/-- At $t = 0$, $e_\lambda^{a^\dagger a}(0) = 1$ on `bosonDomain`. -/
theorem bosonNumberDegExp_zero_time (lam : ℝ) : bosonNumberDegExp lam 0 = 1 :=
  bosonDegExp_zero_time lam 0

/-- Action of $e_\lambda^{a^\dagger a}(t)$ on occupation-number states $|n\rangle$ when
$1 + \lambda t > 0$. -/
theorem bosonNumberDegExp_numberState {lam t : ℝ} (hpos : 0 < 1 + lam * t) (n : ℕ) :
    bosonNumberDegExp lam t (numberState n) =
      (Real.degenerateExp lam (n : ℝ) t : ℂ) • numberState n := by
  simpa [bosonNumberDegExp_def] using bosonDegExp_numberState (c := 0) hpos n

/-- The anti-normally ordered degenerate exponential $e_\lambda^{a a^\dagger + c}(t)
= e_\lambda^{a^\dagger a + 1 + c}(t)$ on `bosonDomain`. -/
noncomputable def bosonAntiNumberDegExp (lam c t : ℝ) : Module.End ℂ bosonDomain :=
  bosonDegExp lam (1 + c) t

/-- Unfolding identity for `bosonAntiNumberDegExp`. -/
theorem bosonAntiNumberDegExp_def (lam c t : ℝ) :
    bosonAntiNumberDegExp lam c t = bosonDegExp lam (1 + c) t := rfl

@[simp, grind =]
theorem bosonAntiNumberDegExp_apply_coe_of_pos {lam c t : ℝ} (hpos : 0 < 1 + lam * t)
    (ψ : bosonDomain) (n : ℕ) :
    (bosonAntiNumberDegExp lam c t ψ : BosonFockSpace) n =
      (Real.degenerateExp lam ((n + 1 : ℝ) + c) t : ℂ) * (ψ : BosonFockSpace) n := by
  rw [bosonAntiNumberDegExp_def, bosonDegExp_apply_coe_of_pos hpos, ← add_assoc]

/-- Action of $e_\lambda^{a a^\dagger + c}(t)$ on occupation-number states $|n\rangle$ when
$1 + \lambda t > 0$. -/
theorem bosonAntiNumberDegExp_numberState {lam c t : ℝ} (hpos : 0 < 1 + lam * t) (n : ℕ) :
    bosonAntiNumberDegExp lam c t (numberState n) =
      (Real.degenerateExp lam ((n + 1 : ℝ) + c) t : ℂ) • numberState n := by
  simpa [bosonAntiNumberDegExp_def, add_assoc] using bosonDegExp_numberState (c := 1 + c) hpos n

private lemma abs_degenerateDescFactorial_le_neg_abs (lam : ℝ) (n k : ℕ) :
    |degenerateDescFactorial lam (n : ℝ) k| ≤ degenerateDescFactorial (-|lam|) (n : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have hfactor : |(n : ℝ) - (k : ℝ) * lam| ≤ (n : ℝ) - (k : ℝ) * (-|lam|) := calc
      |(n : ℝ) - (k : ℝ) * lam| = |(n : ℝ) + -((k : ℝ) * lam)| := by ring_nf
      _ ≤ |(n : ℝ)| + |-((k : ℝ) * lam)| := abs_add_le _ _
      _ = (n : ℝ) - (k : ℝ) * (-|lam|) := by
        rw [abs_of_nonneg (Nat.cast_nonneg n), abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        ring
    exact mul_le_mul ih hfactor (abs_nonneg _) ((abs_nonneg _).trans ih)

private lemma degenerateDescFactorial_neg_abs_nonneg (lam : ℝ) (n k : ℕ) :
    0 ≤ degenerateDescFactorial (-|lam|) (n : ℝ) k :=
  (abs_nonneg _).trans (abs_degenerateDescFactorial_le_neg_abs lam n k)

private lemma exists_radius_between {lam t : ℝ} (ht : |lam * t| < 1) :
    ∃ s : ℝ, |t| < s ∧ |lam * s| < 1 := by
  by_cases hlam : lam = 0
  · exact ⟨|t| + 1, by linarith, by simp [hlam]⟩
  · have hpos : 0 < |lam| := abs_pos.mpr hlam
    have hmul_inv : |lam| * |lam|⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have hlt_inv : |t| < |lam|⁻¹ := by
      rw [abs_mul] at ht; by_contra hge
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp hge) hpos.le]
    refine ⟨(|t| + |lam|⁻¹) / 2, by linarith, ?_⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < (|t| + |lam|⁻¹) / 2)]; nlinarith

/-- Strong Hilbert-space Taylor expansion
$\sum_{k=0}^{\infty} \frac{t^k}{k!} (a^\dagger a)_{k, \lambda} \psi
= e_\lambda^{a^\dagger a}(t) \psi$ in `BosonFockSpace` for all $|\lambda t| < 1$ and
$\psi \in \mathcal{D}$. -/
theorem hasSum_bosonDegPower_div_factorial {lam t : ℝ} (ht : |lam * t| < 1) (ψ : bosonDomain) :
    HasSum (fun k : ℕ ↦
        ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (bosonDegPower lam k ψ : BosonFockSpace))
      (bosonNumberDegExp lam t ψ : BosonFockSpace) := by
  obtain ⟨s, hts, hls⟩ := exists_radius_between ht
  have hs_pos : 0 < s := (abs_nonneg t).trans_lt hts
  let μ : ℝ := -|lam|
  have hμs : |μ * s| < 1 := by dsimp only [μ]; rwa [neg_mul, abs_neg, abs_mul, abs_abs, ← abs_mul]
  have hμ_pos : 0 < 1 + μ * s := by linarith [(abs_lt.mp hμs).1]
  have ht_pos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  let q : ℝ := Real.degenerateExp μ 1 s
  have hq_pos : 0 < q := degenerateExp_pos_of_pos 1 hμ_pos
  have hdom : Summable (fun n : ℕ ↦ (q ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2) :=
    ψ.2 (q ^ 2) (by positivity)
  let M : ℝ := ∑' n : ℕ, (q ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  let v : ℕ → BosonFockSpace := fun k ↦
    ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (bosonDegPower lam k ψ : BosonFockSpace)
  have hv_apply : ∀ k n : ℕ, v k n = ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
      (((degenerateDescFactorial lam (n : ℝ) k : ℝ) : ℂ) * (ψ : BosonFockSpace) n) := fun k n ↦ by
    change (((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (bosonDegPower lam k ψ : BosonFockSpace)) n = _
    have hcast : ((degenerateDescFactorial lam (n : ℝ) k : ℝ) : ℂ) =
        (degenerateDescFactorial lam (n : ℝ) k : ℂ) := by
      simpa using (algebraMap ℝ ℂ).map_degenerateDescFactorial lam (n : ℝ) k
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bosonDegPower_apply_coe, hcast]
  have hterm_bound : ∀ n k : ℕ,
      |degenerateDescFactorial lam (n : ℝ) k| * (|t| ^ k / (k.factorial : ℝ)) ≤
        q ^ n * (|t| / s) ^ k := fun n k ↦ by
    have hle_sum : degenerateDescFactorial μ (n : ℝ) k * (s ^ k / (k.factorial : ℝ)) ≤ q ^ n := by
      have hhas := Real.hasSum_degenerateExp (x := (n : ℝ)) hμs
      rw [degenerateExp_natCast_eq_pow hμ_pos n] at hhas
      exact le_hasSum hhas k fun j _ ↦
        mul_nonneg (degenerateDescFactorial_neg_abs_nonneg lam n j) (by positivity)
    rw [show |t| ^ k / (k.factorial : ℝ) = (s ^ k / (k.factorial : ℝ)) * (|t| / s) ^ k by
      rw [div_pow, mul_comm (s ^ k / (k.factorial : ℝ)), div_mul_div_comm,
        mul_comm (|t| ^ k) (s ^ k), mul_div_mul_left _ _ (pow_ne_zero k hs_pos.ne')], ← mul_assoc]
    calc
      |degenerateDescFactorial lam (n : ℝ) k| * (s ^ k / (k.factorial : ℝ)) * (|t| / s) ^ k
        ≤ (degenerateDescFactorial μ (n : ℝ) k * (s ^ k / (k.factorial : ℝ))) * (|t| / s) ^ k := by
          gcongr; exact abs_degenerateDescFactorial_le_neg_abs lam n k
      _ ≤ q ^ n * (|t| / s) ^ k := by gcongr
  have hv_norm : ∀ k : ℕ, ‖v k‖ ≤ Real.sqrt M * (|t| / s) ^ k := fun k ↦ by
    have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    refine lp.norm_le_of_tsum_le hp2 (by positivity) ?_
    rw [show (Real.sqrt M * (|t| / s) ^ k) ^ (2 : ℝ≥0∞).toReal =
        ∑' i : ℕ, (((|t| / s) ^ k) ^ 2) * ((q ^ 2) ^ i * ‖(ψ : BosonFockSpace) i‖ ^ 2) by
      rw [h2, Real.rpow_natCast, mul_pow, Real.sq_sqrt hM_nonneg, mul_comm M, tsum_mul_left]]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((lp.memℓp (v k)).summable hp2)
      (hdom.mul_left (((|t| / s) ^ k) ^ 2))
    rw [h2, Real.rpow_natCast]
    let yn : ℝ := ‖(ψ : BosonFockSpace) n‖
    have hcoord : ‖v k n‖ ≤ (|t| / s) ^ k * (q ^ n * yn) := by
      rw [hv_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (a := (k.factorial : ℝ)) (Nat.cast_nonneg k.factorial)]
      change (|t| ^ k / (k.factorial : ℝ)) * (|degenerateDescFactorial lam (n : ℝ) k| * yn) ≤ _
      rw [← mul_assoc, mul_comm (|t| ^ k / (k.factorial : ℝ))]
      exact (mul_le_mul_of_nonneg_right (hterm_bound n k) (norm_nonneg _)).trans_eq (by ring)
    calc
      ‖v k n‖ ^ 2 ≤ ((|t| / s) ^ k * (q ^ n * yn)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcoord 2
      _ = ((|t| / s) ^ k) ^ 2 * ((q ^ 2) ^ n * yn ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul q n 2, mul_comm n 2, pow_mul q 2 n]
  have hgeom : Summable (fun k : ℕ ↦ Real.sqrt M * (|t| / s) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs_pos).mpr hts)).mul_left _
  have hv_hasSum := (Summable.of_norm_bounded hgeom hv_norm).hasSum
  suffices hS : ∑' k : ℕ, v k = (bosonNumberDegExp lam t ψ : BosonFockSpace) from hS ▸ hv_hasSum
  ext n
  have heval : HasSum (fun k : ℕ ↦ v k n) ((∑' k : ℕ, v k) n) :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).hasSum hv_hasSum
  refine heval.unique ?_
  rw [bosonNumberDegExp_apply_coe_of_pos ht_pos]
  refine ((Complex.ofRealCLM.hasSum
    (Real.hasSum_degenerateExp (x := (n : ℝ)) ht)).mul_right ((ψ : BosonFockSpace) n)).congr_fun
    fun k ↦ ?_
  rw [hv_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring

/-- Scalar inner-product Taylor expansion
$\sum_{k=0}^{\infty} \frac{t^k}{k!} \langle \varphi, (a^\dagger a)_{k, \lambda} \psi \rangle
= \langle \varphi, e_\lambda^{a^\dagger a}(t) \psi \rangle$ for all $|\lambda t| < 1$,
$\varphi \in \ell^2(\mathbb{N}, \mathbb{C})$, and $\psi \in \mathcal{D}$. -/
theorem hasSum_inner_bosonDegPower_div_factorial {lam t : ℝ} (ht : |lam * t| < 1)
    (φ : BosonFockSpace) (ψ : bosonDomain) :
    HasSum (fun k : ℕ ↦
        ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          ⟪φ, (bosonDegPower lam k ψ : BosonFockSpace)⟫_ℂ)
      ⟪φ, (bosonNumberDegExp lam t ψ : BosonFockSpace)⟫_ℂ :=
  ((innerSL ℂ φ).hasSum (hasSum_bosonDegPower_div_factorial ht ψ)).congr_fun fun _ ↦ by
    rw [innerSL_apply_apply, inner_smul_right]

/-- Commutation $(a^\dagger a)\, e_\lambda^{a^\dagger a - \lambda}(t)
= e_\lambda^{a^\dagger a - \lambda}(t)\, (a^\dagger a)$ on $\{1 + \lambda t > 0\}$. -/
theorem bosonNumber_mul_bosonDegExp_neg_lam {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    bosonNumber * bosonDegExp lam (-lam) t = bosonDegExp lam (-lam) t * bosonNumber :=
  bosonEnd_ext fun _ _ ↦ by
    simp only [mul_apply_eq_comp, bosonNumber_apply_coe, bosonDegExp_apply_coe_of_pos hpos]; ring

/-- Intertwining identity
$e_\lambda^{a^\dagger a - \lambda}(t)\, (a^\dagger a)
= a^\dagger e_\lambda^{a a^\dagger - \lambda}(t) a$ on $\{1 + \lambda t > 0\}$. -/
theorem bosonDegExp_neg_lam_mul_bosonNumber {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    bosonDegExp lam (-lam) t * bosonNumber =
      bosonCreate * bosonAntiNumberDegExp lam (-lam) t * bosonAnnihilate := by
  refine bosonEnd_ext fun ψ k ↦ ?_
  cases k with
  | zero => simp [mul_apply_eq_comp, bosonDegExp_apply_coe_of_pos hpos]
  | succ n =>
    simp only [mul_apply_eq_comp, bosonDegExp_apply_coe_of_pos hpos, bosonNumber_apply_coe,
      bosonCreate_apply_coe_succ, bosonAntiNumberDegExp_apply_coe_of_pos hpos,
      bosonAnnihilate_apply_coe, Nat.cast_add_one]
    have hsq := ofReal_sqrt_mul_self (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast at hsq ⊢
    linear_combination
      (Real.degenerateExp lam (((n : ℝ) + 1) + -lam) t : ℂ) *
        (ψ : BosonFockSpace) (n + 1) * hsq.symm

/-- Shift rewriting $e_\lambda^{a a^\dagger - \lambda}(t)
= e_\lambda^{a^\dagger a + 1 - \lambda}(t)$ on `bosonDomain`. -/
theorem bosonAntiNumberDegExp_neg_lam_eq (lam t : ℝ) :
    bosonAntiNumberDegExp lam (-lam) t = bosonDegExp lam (1 - lam) t := by
  rw [bosonAntiNumberDegExp_def, sub_eq_add_neg]

/-- Factorization identity
$a^\dagger e_\lambda^{a^\dagger a + 1 - \lambda}(t) a
= e_\lambda^{1 - \lambda}(t)\, a^\dagger e_\lambda^{a^\dagger a}(t) a$ on
$\{1 + \lambda t > 0\}$. -/
theorem bosonCreate_mul_bosonDegExp_one_sub_lam_mul_bosonAnnihilate {lam t : ℝ}
    (hpos : 0 < 1 + lam * t) :
    bosonCreate * bosonDegExp lam (1 - lam) t * bosonAnnihilate =
      (Real.degenerateExp lam (1 - lam) t : ℂ) •
        (bosonCreate * bosonNumberDegExp lam t * bosonAnnihilate) := by
  refine bosonEnd_ext fun ψ k ↦ ?_
  cases k with
  | zero =>
    rw [LinearMap.smul_apply, bosonDomain_smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, bosonCreate_apply_coe_zero,
      bosonCreate_apply_coe_zero, mul_zero]
  | succ n =>
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, bosonDomain_smul_apply,
      bosonCreate_apply_coe_succ, bosonDegExp_apply_coe_of_pos hpos,
      bosonNumberDegExp_apply_coe_of_pos hpos, bosonAnnihilate_apply_coe]
    rw [Real.degenerateExp_add (n : ℝ) (1 - lam) t hpos, Complex.ofReal_mul]; ring

private lemma norm_coherentStateVec_apply_sq (z : ℂ) (n : ℕ) :
    ‖coherentStateVec z n‖ ^ 2 =
      Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  rw [coherentStateVec_apply, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), sq (Real.exp _), ← Real.exp_add,
    show -(‖z‖ ^ 2) / 2 + -(‖z‖ ^ 2) / 2 = -(‖z‖ ^ 2) by ring,
    ← pow_mul ‖z‖ n 2, mul_comm n 2, pow_mul]

private lemma inner_coherentStateVec_mul_self (z : ℂ) (c : ℂ) (n : ℕ) :
    ⟪coherentStateVec z n, c * coherentStateVec z n⟫_ℂ =
      c * ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) := by
  have h1 : ⟪coherentStateVec z n, c * coherentStateVec z n⟫_ℂ =
      c * ⟪coherentStateVec z n, coherentStateVec z n⟫_ℂ := by
    rw [RCLike.inner_apply', RCLike.inner_apply']; ring
  have h2 : ⟪coherentStateVec z n, coherentStateVec z n⟫_ℂ =
      ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← norm_coherentStateVec_apply_sq z n]; norm_cast
  rw [h1, h2]

/-- Closed-form coherent-state expectation
$\langle z | e_\lambda^{a^\dagger a}(t) | z \rangle = e^{|z|^2 (e_\lambda(t) - 1)}$ for all
$z \in \mathbb{C}$ and $\lambda, t \in \mathbb{R}$ satisfying $1 + \lambda t > 0$. -/
theorem inner_coherentState_bosonNumberDegExp {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    ⟪coherentStateVec z, (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)⟫_ℂ =
      (Real.exp (‖z‖ ^ 2 * (Real.degenerateExp lam 1 t - 1)) : ℂ) := by
  let q : ℝ := Real.degenerateExp lam 1 t
  have hexp : HasSum (fun n : ℕ ↦
      Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2 * q) ^ n / (n.factorial : ℝ)))
      (Real.exp (‖z‖ ^ 2 * (q - 1))) := by
    rw [show Real.exp (‖z‖ ^ 2 * (q - 1)) = Real.exp (-(‖z‖ ^ 2)) * Real.exp (‖z‖ ^ 2 * q) by
      rw [← Real.exp_add]; congr 1; ring]
    exact (real_hasSum_exp (‖z‖ ^ 2 * q)).mul_left _
  refine (lp.hasSum_inner (𝕜 := ℂ) (coherentStateVec z)
    (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)).unique
    ((Complex.ofRealCLM.hasSum hexp).congr_fun fun n ↦ ?_)
  rw [bosonNumberDegExp_apply_coe_of_pos hpos, coherentState_coe,
    degenerateExp_natCast_eq_pow hpos n, inner_coherentStateVec_mul_self,
    Complex.ofRealCLM_apply]
  change ((q ^ n : ℝ) : ℂ) *
      ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) =
    ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2 * q) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, mul_pow]; congr 1; ring

/-- Occupation-number expansion of the coherent-state degenerate falling-power expectation
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle
= \sum_{n=0}^{\infty} e^{-|z|^2} \frac{|z|^{2n}}{n!} (n)_{k, \lambda}$. -/
theorem hasSum_inner_coherentState_bosonDegPower (lam : ℝ) (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
          degenerateDescFactorial lam (n : ℝ) k : ℝ) : ℂ))
      ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) (coherentStateVec z)
    (bosonDegPower lam k (coherentState z) : BosonFockSpace)).congr_fun fun n ↦ by
    have hcast : ((degenerateDescFactorial lam (n : ℝ) k : ℝ) : ℂ) =
        (degenerateDescFactorial lam (n : ℝ) k : ℂ) := by
      simpa using (algebraMap ℝ ℂ).map_degenerateDescFactorial lam (n : ℝ) k
    rw [bosonDegPower_apply_coe, coherentState_coe, inner_coherentStateVec_mul_self, ← hcast,
      ← Complex.ofReal_mul, mul_comm]

/-- Occupation-number series expansion of the coherent-state degenerate exponential expectation
$\langle z | e_\lambda^{a^\dagger a}(t) | z \rangle
= \sum_{n=0}^{\infty} e^{-|z|^2} \frac{|z|^{2n}}{n!} e_\lambda^n(t)$ on
$\{1 + \lambda t > 0\}$. -/
theorem hasSum_inner_coherentState_bosonNumberDegExp {lam t : ℝ} (hpos : 0 < 1 + lam * t)
    (z : ℂ) :
    HasSum (fun n : ℕ ↦
        ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
          Real.degenerateExp lam (n : ℝ) t : ℝ) : ℂ))
      ⟪coherentStateVec z, (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) (coherentStateVec z)
    (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)).congr_fun fun n ↦ by
    rw [bosonNumberDegExp_apply_coe_of_pos hpos, coherentState_coe, inner_coherentStateVec_mul_self,
      ← Complex.ofReal_mul, mul_comm]

/-- Occupation-number series expansion of the coherent-state expectation
$\langle z | (a^\dagger a) e_\lambda^{a^\dagger a - \lambda}(t) | z \rangle
= \sum_{n=0}^{\infty} e^{-|z|^2} \frac{|z|^{2n}}{n!} n\, e_\lambda^{n - \lambda}(t)$ on
$\{1 + \lambda t > 0\}$. -/
theorem hasSum_inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam {lam t : ℝ}
    (hpos : 0 < 1 + lam * t) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
          ((n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) t) : ℝ) : ℂ))
      ⟪coherentStateVec z,
        ((bosonNumber * bosonDegExp lam (-lam) t) (coherentState z) : BosonFockSpace)⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) (coherentStateVec z)
    ((bosonNumber * bosonDegExp lam (-lam) t) (coherentState z) : BosonFockSpace)).congr_fun
    fun n ↦ by
    rw [mul_apply_eq_comp, bosonNumber_apply_coe, bosonDegExp_apply_coe_of_pos hpos,
      coherentState_coe, ← mul_assoc (n : ℂ), inner_coherentStateVec_mul_self, ← sub_eq_add_neg]
    push_cast
    ring

end Papers.arxiv_2204_02595
