module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2211_02362.HamiltonianSymmetries

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuum Dirac Limit and Mass Cube Geometry

Formalizes Section 4.1 (*Continuum limit and Dirac hamiltonian*, `eqs. (hn)`–`(eg)`, Figure 2
`m1.eps`) of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological matter and
fractional chiral states* (`arXiv:2211.02362v1`).

## Main declarations

- `diracHamAtDiracPoint`, `diracHamZero`: continuum Dirac Hamiltonians `H_{nπ}` and `H₀` near
  the eight time-reversal-invariant Dirac points `diracPoint n`.
- `unitSshHam_firstOrder_eq_diracHamAtDiracPoint`, `unitSshHam_tangent_eq_diracHamAtDiracPoint`,
  `sshHamWithSpacing_firstOrder_eq_diracHamAtDiracPoint`,
  `sshHamWithSpacing_tangent_eq_diracHamAtDiracPoint`:
  first-order Taylor linearization of `unitSshHam` and general `sshHamWithSpacing` around the
  Dirac points yielding linearized mass `g_{l, n_l} = (-1)^{n_l} Δ_l - t_l` and velocity
  `t_l a_l`.
- `diracHamZero_zero_mulVec_of_chiralOp_eigenstate`, `complexDiracHamZero_mulVec_eq_zero`:
  zero-momentum mass reduction `m_l = θ_l g_l` (`eq. (mx)`) and imaginary-momentum zero mode
  at `k_l = i m_l` (`L1044-1048`).
- `massCube`, `cornerSignVec`, `massCorner`, `cubeFace`, `cubeEdge`: moduli mass cube `E_M`,
  its faces, edges, eight corners `A₁..A₈`, gap energy invariance (`eq. (eg)`), and dimensional
  blow-down limits (`L943-948`, Appendix A `L1520-1528`).

## Source correspondence

- `1Manuscript.tex`: Section 4.1, eqs. `(hn)`, `(h0)`, `(ff)`,
  `(fx)`, `(mx)`, `(mm)`, `(eg)`, `(1044)`–`(1047)`, Figure 2 (`m1.eps`), and Appendix A
  `L1520-1528`.

## Formalization notes

See `README.md` (`## Formalization Notes`)
for the linearized SSH mass sign `(-1)^{n_l} Δ_l - 1` (`L841`, `L865`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex Set

section ContinuumDiracHamiltonian

/-- Continuum Dirac Hamiltonian `H_{nπ}` near the Dirac point `k_* = (n₀ π, n₁ π, n₂ π)`
(`eq. (hn)`). -/
noncomputable def diracHamAtDiracPoint (n : Fin 3 → Fin 2) (g : Fin 3 → Fin 2 → ℝ)
    (k' : Fin 3 → ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  ∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) •
    (upsilon l * ((k' l : ℂ) • 1 - I • ((g l (n l) : ℂ) • chiralOp l)))

/-- Definitional unfolding of `diracHamAtDiracPoint`. -/
theorem diracHamAtDiracPoint_def (n : Fin 3 → Fin 2) (g : Fin 3 → Fin 2 → ℝ)
    (k' : Fin 3 → ℝ) :
    diracHamAtDiracPoint n g k' =
      ∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) •
        (upsilon l * ((k' l : ℂ) • 1 - I • ((g l (n l) : ℂ) • chiralOp l))) := by rfl

/-- Continuum Dirac Hamiltonian `H₀` near `k_* = (0, 0, 0)` (`eqs. (h0), (ff)`). -/
noncomputable def diracHamZero (g : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    Matrix SpinorIdx SpinorIdx ℂ :=
  ∑ l : Fin 3, upsilon l * ((k l : ℂ) • 1 - I • ((g l : ℂ) • chiralOp l))

/-- Definitional unfolding of `diracHamZero`. -/
theorem diracHamZero_def (g k : Fin 3 → ℝ) :
    diracHamZero g k =
      ∑ l : Fin 3, upsilon l * ((k l : ℂ) • 1 - I • ((g l : ℂ) • chiralOp l)) := by rfl

/-- Expanded `Υ` / `Λ` form of `diracHamZero` (`eqs. (31), (h0)`). -/
theorem diracHamZero_eq_expanded (g : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    diracHamZero g k =
      (∑ l : Fin 3, (k l : ℂ) • upsilon l) + (∑ l : Fin 3, (g l : ℂ) • lambda l) := by
  rw [diracHamZero_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc upsilon l * ((k l : ℂ) • 1 - I • ((g l : ℂ) • chiralOp l))
      = (k l : ℂ) • upsilon l + (-I) • ((g l : ℂ) • (upsilon l * chiralOp l)) := by
        rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm, sub_eq_add_neg,
          ← neg_smul]
    _ = (k l : ℂ) • upsilon l + (g l : ℂ) • ((-I) • (upsilon l * chiralOp l)) := by
        rw [smul_comm (-I) (g l : ℂ)]
    _ = (k l : ℂ) • upsilon l + (g l : ℂ) • lambda l := by
        rw [lambda_eq_neg_I_mul_upsilon_mul_chiralOp]

/-- At `n = (0, 0, 0)`, `diracHamAtDiracPoint` reduces to `diracHamZero`. -/
theorem diracHamAtDiracPoint_zero (g : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    diracHamAtDiracPoint (fun _ ↦ 0) (fun l _ ↦ g l) k = diracHamZero g k := by
  simp [diracHamAtDiracPoint_def, diracHamZero_def]

/-- Expanded form of the unit-hopping 3D SSH Hamiltonian `unitSshHam`. -/
theorem unitSshHam_eq (Δ k : Fin 3 → ℝ) :
    unitSshHam Δ k =
      (∑ l : Fin 3, (Real.sin (k l) : ℂ) • upsilon l) +
        (∑ l : Fin 3, ((Δ l - Real.cos (k l) : ℝ) : ℂ) • lambda l) := by
  simp [unitSshHam_def, sshHam_def, reducedHam_def]

/-- First derivative of `k' ↦ sin(n π + k')` at `k' = 0` is `(-1)^n`. -/
theorem hasDerivAt_sshHopping (n : ℕ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * Real.pi + x)) ((-1 : ℝ) ^ n) 0 := by
  have h0 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * Real.pi + x) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add ((n : ℝ) * Real.pi)
  simpa [Real.cos_nat_mul_pi] using h0.sin

/-- First derivative of `k' ↦ Δ - cos(n π + k')` at `k' = 0` is `0`. -/
theorem hasDerivAt_sshMass (Δ : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ ↦ Δ - Real.cos ((n : ℝ) * Real.pi + x)) 0 0 := by
  have h0 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * Real.pi + x) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add ((n : ℝ) * Real.pi)
  simpa [Real.sin_nat_mul_pi] using (h0.cos).const_sub Δ

/-- Exact first-order Taylor expansion of `unitSshHam Δ` around `k_l = n_l π + k'_l`
at `k' = 0` coincides with `diracHamAtDiracPoint` with linearized mass
`g_{l, n_l} = (-1)^{n_l} Δ_l - 1`. -/
theorem unitSshHam_firstOrder_eq_diracHamAtDiracPoint (Δ : Fin 3 → ℝ) (n : Fin 3 → Fin 2)
    (k' : Fin 3 → ℝ) :
    ((∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * k' l : ℝ) : ℂ) • upsilon l) +
      (∑ l : Fin 3, ((Δ l - (-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) • lambda l)) =
      diracHamAtDiracPoint n (fun l m ↦ (-1 : ℝ) ^ m.1 * Δ l - 1) k' := by
  rw [diracHamAtDiracPoint_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsq : (-1 : ℝ) ^ (n l).1 * ((-1 : ℝ) ^ (n l).1 * Δ l - 1) = Δ l - (-1 : ℝ) ^ (n l).1 := by
    have h1 : (-1 : ℝ) ^ (n l).1 * (-1 : ℝ) ^ (n l).1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (n l).1 * ((-1 : ℝ) ^ (n l).1 * Δ l - 1)
        = ((-1 : ℝ) ^ (n l).1 * (-1 : ℝ) ^ (n l).1) * Δ l - (-1 : ℝ) ^ (n l).1 := by ring
      _ = Δ l - (-1 : ℝ) ^ (n l).1 := by rw [h1, one_mul]
  calc (((-1 : ℝ) ^ (n l).1 * k' l : ℝ) : ℂ) • upsilon l +
        ((Δ l - (-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) • lambda l
      = (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) • ((k' l : ℂ) • upsilon l +
          (((-1 : ℝ) ^ (n l).1 * Δ l - 1 : ℝ) : ℂ) • ((-I) • (upsilon l * chiralOp l))) := by
        rw [← hsq, Complex.ofReal_mul, Complex.ofReal_mul, ← smul_smul, ← smul_smul, ← smul_add,
          lambda_eq_neg_I_mul_upsilon_mul_chiralOp]
    _ = (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) •
          (upsilon l * ((k' l : ℂ) • 1 - I • ((((-1 : ℝ) ^ (n l).1 * Δ l - 1 : ℝ) : ℂ) •
            chiralOp l))) := by
        congr 1
        rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm, sub_eq_add_neg,
          smul_comm _ (-I), neg_smul, ← sub_eq_add_neg]

/-- Directional Taylor expansion of `unitSshHam Δ` at `k_* = n π`: the sum of `unitSshHam Δ`
at `diracPoint n` and its directional derivative along `k'` equals `diracHamAtDiracPoint` with
linearized mass `g_{l, n_l} = (-1)^{n_l} Δ_l - 1`. -/
theorem unitSshHam_tangent_eq_diracHamAtDiracPoint (Δ : Fin 3 → ℝ) (n : Fin 3 → Fin 2)
    (k' : Fin 3 → ℝ) :
    unitSshHam Δ (diracPoint n) +
      deriv (fun t : ℝ ↦ unitSshHam Δ (diracPoint n + t • k')) 0 =
      diracHamAtDiracPoint n (fun l m ↦ (-1 : ℝ) ^ m.1 * Δ l - 1) k' := by
  have hval : unitSshHam Δ (diracPoint n) =
      ∑ l : Fin 3, ((Δ l - (-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) • lambda l := by
    simp [unitSshHam_eq, diracPoint_apply, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have h_entry : ∀ α β : SpinorIdx,
      HasDerivAt (fun t : ℝ ↦ unitSshHam Δ (diracPoint n + t • k') α β)
        (∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * k' l : ℝ) : ℂ) * upsilon l α β) 0 := by
    intro α β
    have hterm1 : ∀ l : Fin 3,
        HasDerivAt (fun t : ℝ ↦ (Real.sin ((n l : ℝ) * Real.pi + t * k' l) : ℂ) * upsilon l α β)
          ((((-1 : ℝ) ^ (n l).1 * k' l : ℝ) : ℂ) * upsilon l α β) 0 := by
      intro l
      have ht : HasDerivAt (fun t : ℝ ↦ (n l : ℝ) * Real.pi + t * k' l) (k' l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k' l)).const_add ((n l : ℝ) * Real.pi)
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((n l : ℝ) * Real.pi + t * k' l))
          ((-1 : ℝ) ^ (n l).1 * k' l) 0 := by
        simpa [Real.cos_nat_mul_pi] using ht.sin
      exact hsin.ofReal_comp.mul_const (upsilon l α β)
    have hterm2 : ∀ l : Fin 3,
        HasDerivAt
          (fun t : ℝ ↦
            ((Δ l - Real.cos ((n l : ℝ) * Real.pi + t * k' l) : ℝ) : ℂ) * lambda l α β)
          0 0 := by
      intro l
      have ht : HasDerivAt (fun t : ℝ ↦ (n l : ℝ) * Real.pi + t * k' l) (k' l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k' l)).const_add ((n l : ℝ) * Real.pi)
      have hcos : HasDerivAt (fun t : ℝ ↦ Δ l - Real.cos ((n l : ℝ) * Real.pi + t * k' l)) 0 0 := by
        simpa [Real.sin_nat_mul_pi] using (ht.cos).const_sub _
      simpa using hcos.ofReal_comp.mul_const (lambda l α β)
    have hs1 := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm1 l
    have hs2 := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm2 l
    simpa [unitSshHam_eq, diracPoint_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using hs1.fun_add hs2
  let g : ℝ → SpinorIdx → SpinorIdx → ℂ :=
    fun t α β ↦ unitSshHam Δ (diracPoint n + t • k') α β
  have hg_deriv : deriv g 0 =
      fun α β ↦ ∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * k' l : ℝ) : ℂ) * upsilon l α β :=
    (hasDerivAt_pi.mpr fun α ↦ hasDerivAt_pi.mpr (h_entry α)).deriv
  have hderiv : deriv (fun t : ℝ ↦ unitSshHam Δ (diracPoint n + t • k')) 0 =
      ∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * k' l : ℝ) : ℂ) • upsilon l := by
    ext α β
    have h1 : (deriv (fun t : ℝ ↦ unitSshHam Δ (diracPoint n + t • k')) 0) α β =
        deriv g 0 α β := rfl
    rw [h1, hg_deriv]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hval, hderiv, add_comm]
  exact unitSshHam_firstOrder_eq_diracHamAtDiracPoint Δ n k'

/-- Expanded form of the general-spacing, general-hopping 3D SSH Hamiltonian
`sshHamWithSpacing a t Δ k`. -/
theorem sshHamWithSpacing_eq (a t Δ k : Fin 3 → ℝ) :
    sshHamWithSpacing a t Δ k =
      (∑ l : Fin 3, ((t l * Real.sin (a l * k l) : ℝ) : ℂ) • upsilon l) +
        (∑ l : Fin 3, ((Δ l - t l * Real.cos (a l * k l) : ℝ) : ℂ) • lambda l) := by
  simp [sshHamWithSpacing_def, sshHam_def, reducedHam_def]

/-- Exact first-order Taylor expansion of `sshHamWithSpacing a t Δ` around
`diracPointWithSpacing a n` coincides with `diracHamAtDiracPoint` with linearized mass
`g_{l, n_l} = (-1)^{n_l} Δ_l - t_l` and rescaled momentum `v_l = t_l a_l k'_l`. -/
theorem sshHamWithSpacing_firstOrder_eq_diracHamAtDiracPoint (a t Δ : Fin 3 → ℝ)
    (n : Fin 3 → Fin 2) (k' : Fin 3 → ℝ) :
    ((∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) • upsilon l) +
      (∑ l : Fin 3, ((Δ l - (-1 : ℝ) ^ (n l).1 * t l : ℝ) : ℂ) • lambda l)) =
      diracHamAtDiracPoint n (fun l m ↦ (-1 : ℝ) ^ m.1 * Δ l - t l)
        (fun l ↦ t l * a l * k' l) := by
  rw [diracHamAtDiracPoint_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsq : (-1 : ℝ) ^ (n l).1 * ((-1 : ℝ) ^ (n l).1 * Δ l - t l) =
      Δ l - (-1 : ℝ) ^ (n l).1 * t l := by
    have h1 : (-1 : ℝ) ^ (n l).1 * (-1 : ℝ) ^ (n l).1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (n l).1 * ((-1 : ℝ) ^ (n l).1 * Δ l - t l)
        = ((-1 : ℝ) ^ (n l).1 * (-1 : ℝ) ^ (n l).1) * Δ l - (-1 : ℝ) ^ (n l).1 * t l := by ring
      _ = Δ l - (-1 : ℝ) ^ (n l).1 * t l := by rw [h1, one_mul]
  have hm1 : (((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) * ((t l * a l * k' l : ℝ) : ℂ) := Complex.ofReal_mul _ _
  have hm2 : (((-1 : ℝ) ^ (n l).1 * ((-1 : ℝ) ^ (n l).1 * Δ l - t l) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) * (((-1 : ℝ) ^ (n l).1 * Δ l - t l : ℝ) : ℂ) :=
    Complex.ofReal_mul _ _
  calc (((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) • upsilon l +
        ((Δ l - (-1 : ℝ) ^ (n l).1 * t l : ℝ) : ℂ) • lambda l
      = (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) • (((t l * a l * k' l : ℝ) : ℂ) • upsilon l +
          (((-1 : ℝ) ^ (n l).1 * Δ l - t l : ℝ) : ℂ) • ((-I) • (upsilon l * chiralOp l))) := by
        rw [← hsq, hm1, hm2, ← smul_smul, ← smul_smul, ← smul_add,
          lambda_eq_neg_I_mul_upsilon_mul_chiralOp]
    _ = (((-1 : ℝ) ^ (n l).1 : ℝ) : ℂ) •
          (upsilon l * (((t l * a l * k' l : ℝ) : ℂ) • 1 -
            I • ((((-1 : ℝ) ^ (n l).1 * Δ l - t l : ℝ) : ℂ) • chiralOp l))) := by
        congr 1
        rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm, sub_eq_add_neg,
          smul_comm _ (-I), neg_smul, ← sub_eq_add_neg]

/-- Directional Taylor expansion of `sshHamWithSpacing a t Δ` at `k_* = (n π) / a` for arbitrary
nonzero lattice constants `a` and hoppings `t`: the sum of `sshHamWithSpacing a t Δ` at
`diracPointWithSpacing a n` and its directional derivative along `k'` equals `diracHamAtDiracPoint`
with linearized mass `g_{l, n_l} = (-1)^{n_l} Δ_l - t_l` and rescaled momentum
`t_l a_l k'_l` (`eq. (hn)`). -/
theorem sshHamWithSpacing_tangent_eq_diracHamAtDiracPoint {a : Fin 3 → ℝ}
    (ha : ∀ i : Fin 3, a i ≠ 0) (t Δ : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (k' : Fin 3 → ℝ) :
    sshHamWithSpacing a t Δ (diracPointWithSpacing a n) +
      deriv (fun s : ℝ ↦ sshHamWithSpacing a t Δ (diracPointWithSpacing a n + s • k')) 0 =
      diracHamAtDiracPoint n (fun l m ↦ (-1 : ℝ) ^ m.1 * Δ l - t l)
        (fun l ↦ t l * a l * k' l) := by
  have hmul : ∀ l : Fin 3, a l * diracPointWithSpacing a n l = (n l : ℝ) * Real.pi := fun l ↦ by
    simp [diracPointWithSpacing_apply, mul_div_cancel₀ _ (ha l)]
  have hval : sshHamWithSpacing a t Δ (diracPointWithSpacing a n) =
      ∑ l : Fin 3, ((Δ l - (-1 : ℝ) ^ (n l).1 * t l : ℝ) : ℂ) • lambda l := by
    simp only [sshHamWithSpacing_eq, hmul, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm (t l)]
  have h_entry : ∀ α β : SpinorIdx,
      HasDerivAt (fun s : ℝ ↦ sshHamWithSpacing a t Δ (diracPointWithSpacing a n + s • k') α β)
        (∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) * upsilon l α β) 0 := by
    intro α β
    have hterm1 : ∀ l : Fin 3,
        HasDerivAt (fun s : ℝ ↦
          ((t l * Real.sin (a l * (diracPointWithSpacing a n l + s * k' l)) : ℝ) : ℂ) *
            upsilon l α β)
          ((((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) * upsilon l α β) 0 := by
      intro l
      have harg (s : ℝ) : a l * (diracPointWithSpacing a n l + s * k' l) =
          (n l : ℝ) * Real.pi + s * (a l * k' l) := by rw [mul_add, hmul l]; ring
      have ht : HasDerivAt (fun s : ℝ ↦ (n l : ℝ) * Real.pi + s * (a l * k' l))
          (a l * k' l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a l * k' l)).const_add ((n l : ℝ) * Real.pi)
      have hsin : HasDerivAt (fun s : ℝ ↦
          t l * Real.sin (a l * (diracPointWithSpacing a n l + s * k' l)))
          ((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l)) 0 := by
        simp_rw [harg]
        have hs' : HasDerivAt (fun s : ℝ ↦ t l * Real.sin ((n l : ℝ) * Real.pi + s * (a l * k' l)))
            (t l * ((-1 : ℝ) ^ (n l).1 * (a l * k' l))) 0 := by
          simpa [Real.cos_nat_mul_pi] using (ht.sin).const_mul (t l)
        convert hs' using 1
        ring
      exact hsin.ofReal_comp.mul_const (upsilon l α β)
    have hterm2 : ∀ l : Fin 3,
        HasDerivAt
          (fun s : ℝ ↦
            ((Δ l - t l * Real.cos (a l * (diracPointWithSpacing a n l + s * k' l)) : ℝ) : ℂ) *
              lambda l α β)
          0 0 := by
      intro l
      have harg (s : ℝ) : a l * (diracPointWithSpacing a n l + s * k' l) =
          (n l : ℝ) * Real.pi + s * (a l * k' l) := by rw [mul_add, hmul l]; ring
      have ht : HasDerivAt (fun s : ℝ ↦ (n l : ℝ) * Real.pi + s * (a l * k' l))
          (a l * k' l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a l * k' l)).const_add ((n l : ℝ) * Real.pi)
      have hcos : HasDerivAt (fun s : ℝ ↦
          Δ l - t l * Real.cos (a l * (diracPointWithSpacing a n l + s * k' l))) 0 0 := by
        simp_rw [harg]
        simpa [Real.sin_nat_mul_pi] using ((ht.cos).const_mul (t l)).const_sub _
      simpa using hcos.ofReal_comp.mul_const (lambda l α β)
    have hs1 := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm1 l
    have hs2 := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm2 l
    simpa [sshHamWithSpacing_eq, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using hs1.fun_add hs2
  let g : ℝ → SpinorIdx → SpinorIdx → ℂ :=
    fun s α β ↦ sshHamWithSpacing a t Δ (diracPointWithSpacing a n + s • k') α β
  have hg_deriv : deriv g 0 =
      fun α β ↦ ∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) * upsilon l α β :=
    (hasDerivAt_pi.mpr fun α ↦ hasDerivAt_pi.mpr (h_entry α)).deriv
  have hderiv : deriv (fun s : ℝ ↦ sshHamWithSpacing a t Δ (diracPointWithSpacing a n + s • k')) 0 =
      ∑ l : Fin 3, (((-1 : ℝ) ^ (n l).1 * (t l * a l * k' l) : ℝ) : ℂ) • upsilon l := by
    ext α β
    have h1 : (deriv (fun s : ℝ ↦
        sshHamWithSpacing a t Δ (diracPointWithSpacing a n + s • k')) 0) α β =
        deriv g 0 α β := rfl
    rw [h1, hg_deriv]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hval, hderiv, add_comm]
  exact sshHamWithSpacing_firstOrder_eq_diracHamAtDiracPoint a t Δ n k'

/-- Complexified momentum evaluation of `H₀` at pure imaginary momentum `k_l = i θ_l g_l`
annihilates any simultaneous `C_l`-eigenstate `Ω` with eigenvalues `θ_l` (`L1044-1048`). -/
theorem complexDiracHamZero_mulVec_eq_zero (g θ : Fin 3 → ℝ) (Ω : SpinorVec)
    (hΩ : ∀ l : Fin 3, chiralOp l *ᵥ Ω = (θ l : ℂ) • Ω) :
    (∑ l : Fin 3, upsilon l * ((I * ((θ l * g l : ℝ) : ℂ)) • 1 -
      I • ((g l : ℂ) • chiralOp l))) *ᵥ Ω = 0 := by
  rw [sum_mulVec]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [mul_sub, sub_mulVec, mul_smul_comm, mul_one, smul_mulVec, mul_smul_comm, mul_smul_comm,
    smul_mulVec, smul_mulVec, ← mulVec_mulVec, hΩ l, mulVec_smul, smul_smul, smul_smul,
    Complex.ofReal_mul, ← sub_smul]
  rw [show I * ((θ l : ℂ) * (g l : ℂ)) - I * (g l : ℂ) * (θ l : ℂ) = 0 by ring, zero_smul]

end ContinuumDiracHamiltonian

section MassCubeAndGapEnergy

/-- Zero-momentum action of `diracHamZero g 0` on a simultaneous eigenstate of `Cₓ, C_y, C_z`
reduces to the effective mass vector `m_l = θ_l g_l` (`eq. (mx)`). -/
theorem diracHamZero_zero_mulVec_of_chiralOp_eigenstate (g θ : Fin 3 → ℝ) (Ψ : SpinorVec)
    (hΨ : ∀ l : Fin 3, chiralOp l *ᵥ Ψ = (θ l : ℂ) • Ψ) :
    diracHamZero g 0 *ᵥ Ψ =
      (-I) • ∑ l : Fin 3, ((θ l * g l : ℝ) : ℂ) • (upsilon l *ᵥ Ψ) := by
  rw [diracHamZero_def, sum_mulVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc (upsilon l * ((0 : ℂ) • 1 - I • ((g l : ℂ) • chiralOp l))) *ᵥ Ψ
      = -(I • ((g l : ℂ) • (upsilon l *ᵥ (chiralOp l *ᵥ Ψ)))) := by
        rw [zero_smul, zero_sub, mul_neg, mul_smul_comm, mul_smul_comm, neg_mulVec, smul_mulVec,
          smul_mulVec, ← mulVec_mulVec]
    _ = (-I) • (((θ l * g l : ℝ) : ℂ) • (upsilon l *ᵥ Ψ)) := by
        rw [hΨ l, mulVec_smul, smul_smul, smul_smul, ← neg_smul, smul_smul, Complex.ofReal_mul]
        congr 1; ring

/-- Moduli mass cube `E_M = {μ ∈ ℝ³ | ∀ i, |μ_i| ≤ g_i}` (`Fig. 2`, `L927-929`). -/
def massCube (g : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {μ | ∀ i : Fin 3, |μ i| ≤ g i}

/-- Membership characterization for `massCube`. -/
@[simp]
theorem mem_massCube_iff (g μ : Fin 3 → ℝ) : μ ∈ massCube g ↔ ∀ i : Fin 3, |μ i| ≤ g i := Iff.rfl

/-- Sign vectors for the eight corners `A₁..A₈` of the mass cube (`Fig. 2`, `L1136-1143`). -/
def cornerSignVec : Fin 8 → (Fin 3 → ℝ)
  | 0 => ![1, -1, -1]
  | 1 => ![1, 1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, -1]
  | 4 => ![-1, -1, 1]
  | 5 => ![1, -1, 1]
  | 6 => ![1, 1, 1]
  | 7 => ![-1, 1, 1]

/-- Evaluation of `cornerSignVec` at corner `A₁`. -/
theorem cornerSignVec_zero : cornerSignVec 0 = ![1, -1, -1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₂`. -/
theorem cornerSignVec_one : cornerSignVec 1 = ![1, 1, -1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₃`. -/
theorem cornerSignVec_two : cornerSignVec 2 = ![-1, 1, -1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₄`. -/
theorem cornerSignVec_three : cornerSignVec 3 = ![-1, -1, -1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₅`. -/
theorem cornerSignVec_four : cornerSignVec 4 = ![-1, -1, 1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₆`. -/
theorem cornerSignVec_five : cornerSignVec 5 = ![1, -1, 1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₇`. -/
theorem cornerSignVec_six : cornerSignVec 6 = ![1, 1, 1] := by rfl
/-- Evaluation of `cornerSignVec` at corner `A₈`. -/
theorem cornerSignVec_seven : cornerSignVec 7 = ![-1, 1, 1] := by rfl

/-- Every coordinate of `cornerSignVec A` is `1` or `-1`. -/
theorem cornerSignVec_eq_pos_or_neg (A : Fin 8) (i : Fin 3) :
    cornerSignVec A i = 1 ∨ cornerSignVec A i = -1 := by
  fin_cases A <;> fin_cases i <;> simp [cornerSignVec]

/-- Mass vector `(θ_x g_x, θ_y g_y, θ_z g_z)` at corner `A_i` (`eq. (mm)`). -/
def massCorner (A : Fin 8) (g : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦ cornerSignVec A i * g i

/-- Coordinate evaluation of `massCorner`. -/
@[simp]
theorem massCorner_apply (A : Fin 8) (g : Fin 3 → ℝ) (i : Fin 3) :
    massCorner A g i = cornerSignVec A i * g i := by simp [massCorner]

private lemma cornerSignVec_sq (A : Fin 8) (i : Fin 3) : (cornerSignVec A i) ^ 2 = 1 := by
  fin_cases A <;> fin_cases i <;> simp [cornerSignVec]

private lemma abs_cornerSignVec (A : Fin 8) (i : Fin 3) : |cornerSignVec A i| = 1 := by
  fin_cases A <;> fin_cases i <;> simp [cornerSignVec]

/-- Every corner `massCorner A g` belongs to `massCube g` whenever `0 ≤ g i` for all `i`. -/
theorem massCorner_mem_massCube (A : Fin 8) {g : Fin 3 → ℝ} (hg : ∀ i : Fin 3, 0 ≤ g i) :
    massCorner A g ∈ massCube g := fun i ↦ by
  rw [massCorner_apply, abs_mul, abs_cornerSignVec, one_mul, abs_of_nonneg (hg i)]

/-- Sum of squared masses is invariant across all eight corners `A₁..A₈` (`eq. (eg)`). -/
theorem sum_sq_massCorner (A : Fin 8) (g : Fin 3 → ℝ) :
    ∑ i : Fin 3, (massCorner A g i) ^ 2 = ∑ i : Fin 3, (g i) ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [massCorner_apply, mul_pow, cornerSignVec_sq, one_mul]

/-- The gap energy `E_g = 2 √(m_x² + m_y² + m_z²)` is identical at all eight corners
(`eq. (eg)`). -/
theorem gapEnergy_massCorner (A : Fin 8) (g : Fin 3 → ℝ) :
    2 * Real.sqrt (∑ i : Fin 3, (massCorner A g i) ^ 2) =
      2 * Real.sqrt (∑ i : Fin 3, (g i) ^ 2) := by rw [sum_sq_massCorner]

/-- Product of corner signs equals `(-1)^A`: `+1` at `A₁, A₃, A₅, A₇` and `-1` at
`A₂, A₄, A₆, A₈` (`eq. (mm)`). -/
theorem prod_cornerSignVec (A : Fin 8) :
    (∏ i : Fin 3, cornerSignVec A i) = (-1 : ℝ) ^ A.1 := by
  fin_cases A <;> norm_num [Fin.prod_univ_three, cornerSignVec]

/-- Product of corner signs is `+1` iff `A ∈ {0, 2, 4, 6}` (`A₁, A₃, A₅, A₇`). -/
theorem prod_cornerSignVec_eq_one_iff (A : Fin 8) :
    (∏ i : Fin 3, cornerSignVec A i) = 1 ↔ A ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := by
  fin_cases A <;> norm_num [Fin.prod_univ_three, cornerSignVec]

/-- Product of corner signs is `-1` iff `A ∈ {1, 3, 5, 7}` (`A₂, A₄, A₆, A₈`). -/
theorem prod_cornerSignVec_eq_neg_one_iff (A : Fin 8) :
    (∏ i : Fin 3, cornerSignVec A i) = -1 ↔ A ∈ ({1, 3, 5, 7} : Finset (Fin 8)) := by
  fin_cases A <;> norm_num [Fin.prod_univ_three, cornerSignVec]

/-- Real-momentum dispersion gap `E_g(k) = 2 √(∑ (m_j² + k_j²))` is strictly positive whenever
all three mass components satisfy `m₀ m₁ m₂ ≠
  0` (`eq. (fx)`, `1Manuscript.tex:994-996, 1044-1046`). -/
theorem gapEnergy_realMomentum_pos_of_prod_ne_zero {m : Fin 3 → ℝ} (hm : m 0 * m 1 * m 2 ≠ 0)
    (k : Fin 3 → ℝ) :
    0 < 2 * Real.sqrt (∑ j : Fin 3, (m j ^ 2 + k j ^ 2)) := by
  have hm0 : m 0 ≠ 0 := by intro h; apply hm; simp [h]
  have hsum : 0 < ∑ j : Fin 3, (m j ^ 2 + k j ^ 2) := by
    rw [Fin.sum_univ_three]
    have h0 : 0 < m 0 ^ 2 := sq_pos_of_ne_zero hm0
    have h1 : 0 ≤ k 0 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ m 1 ^ 2 + k 1 ^ 2 := by positivity
    have h3 : 0 ≤ m 2 ^ 2 + k 2 ^ 2 := by positivity
    linarith
  exact mul_pos two_pos (Real.sqrt_pos.mpr hsum)

/-- Complexified momentum dispersion relation vanishes at pure imaginary momentum `k_j = i m_j`
(`1Manuscript.tex:1047`). -/
theorem complexDispersion_imaginaryMomentum_eq_zero (m : Fin 3 → ℝ) :
    ∑ j : Fin 3, ((I * (m j : ℂ)) ^ 2 + (m j : ℂ) ^ 2) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc (I * (m j : ℂ)) ^ 2 + (m j : ℂ) ^ 2
      = (I * I + 1) * (m j : ℂ) ^ 2 := by ring
    _ = 0 := by rw [I_mul_I]; ring

/-- Dimensional blow-down (`g_z = 0`): the 3D mass cube shrinks to the 2D face `μ_z = 0`
(`L943-945`). -/
theorem massCube_eq_face_of_two_eq_zero {g : Fin 3 → ℝ} (hg2 : g 2 = 0) :
    massCube g = {μ | |μ 0| ≤ g 0 ∧ |μ 1| ≤ g 1 ∧ μ 2 = 0} := by
  ext μ
  simp only [mem_massCube_iff, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, mem_ofPred_eq, hg2, abs_nonpos_iff]

/-- Dimensional blow-down (`g_y = g_z = 0`): the mass cube shrinks to the 1D edge
`μ_y = μ_z = 0` (`L945-946`). -/
theorem massCube_eq_edge_of_one_two_eq_zero {g : Fin 3 → ℝ} (hg1 : g 1 = 0) (hg2 : g 2 = 0) :
    massCube g = {μ | |μ 0| ≤ g 0 ∧ μ 1 = 0 ∧ μ 2 = 0} := by
  rw [massCube_eq_face_of_two_eq_zero hg2]; ext μ; simp only [mem_ofPred_eq, hg1, abs_nonpos_iff]

/-- Dimensional blow-down (`g_x = g_y = g_z = 0`): the mass cube shrinks to the origin
`{0}` (`L946-948`). -/
theorem massCube_eq_singleton_zero {g : Fin 3 → ℝ} (hg : ∀ i : Fin 3, g i = 0) :
    massCube g = {0} := by
  ext μ
  simp only [mem_massCube_iff, hg, abs_nonpos_iff, mem_singleton_iff, funext_iff, Pi.zero_apply]

/-- Boundary 2D face of `massCube g` where coordinate `i` is fixed to `+g i` (`pos = true`)
or `-g i` (`pos = false`) (`Appendix A, 1Manuscript.tex:1520-1528`). -/
def cubeFace (i : Fin 3) (pos : Bool) (g : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {μ ∈ massCube g | μ i = if pos then g i else -g i}

/-- Membership characterization for `cubeFace`. -/
@[simp]
theorem mem_cubeFace_iff (i : Fin 3) (pos : Bool) (g μ : Fin 3 → ℝ) :
    μ ∈ cubeFace i pos g ↔ μ ∈ massCube g ∧ μ i = if pos then g i else -g i := Iff.rfl

/-- Boundary 1D edge of `massCube g` parallel to axis `i`, where the remaining two coordinates
`j ≠ i` are fixed to `±g j` according to `(s₁, s₂)` (`Appendix A, 1Manuscript.tex:1520-1528`). -/
def cubeEdge (i : Fin 3) (s₁ s₂ : Bool) (g : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  match i with
  | 0 => {μ ∈ massCube g | μ 1 = (if s₁ then g 1 else -g 1) ∧ μ 2 = (if s₂ then g 2 else -g 2)}
  | 1 => {μ ∈ massCube g | μ 0 = (if s₁ then g 0 else -g 0) ∧ μ 2 = (if s₂ then g 2 else -g 2)}
  | 2 => {μ ∈ massCube g | μ 0 = (if s₁ then g 0 else -g 0) ∧ μ 1 = (if s₂ then g 1 else -g 1)}

/-- Membership characterization for `cubeEdge`. -/
@[simp]
theorem mem_cubeEdge_iff (i : Fin 3) (s₁ s₂ : Bool) (g μ : Fin 3 → ℝ) :
    μ ∈ cubeEdge i s₁ s₂ g ↔ μ ∈ massCube g ∧
      match i with
      | 0 => μ 1 = (if s₁ then g 1 else -g 1) ∧ μ 2 = (if s₂ then g 2 else -g 2)
      | 1 => μ 0 = (if s₁ then g 0 else -g 0) ∧ μ 2 = (if s₂ then g 2 else -g 2)
      | 2 => μ 0 = (if s₁ then g 0 else -g 0) ∧ μ 1 = (if s₂ then g 1 else -g 1) := by
  fin_cases i <;> rfl

/-- Each corner `massCorner A g` of the non-degenerate mass cube is the unique intersection of
three boundary faces `cubeFace i (decide (cornerSignVec A i = 1)) g`
(`Appendix A, 1Manuscript.tex:1520-1528`). -/
theorem massCorner_eq_inter_cubeFace (A : Fin 8) {g : Fin 3 → ℝ} (hg : ∀ i : Fin 3, 0 < g i) :
    ({massCorner A g} : Set (Fin 3 → ℝ)) =
      ⋂ i : Fin 3, cubeFace i (decide (cornerSignVec A i = 1)) g := by
  ext μ
  simp only [mem_singleton_iff, mem_iInter, mem_cubeFace_iff]
  constructor
  · rintro rfl i
    refine ⟨massCorner_mem_massCube A (fun j ↦ (hg j).le), ?_⟩
    rcases cornerSignVec_eq_pos_or_neg A i with h | h
    · simp [h]
    · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
  · intro h
    ext i
    have hi := (h i).2
    rcases cornerSignVec_eq_pos_or_neg A i with h1 | h1
    · simp only [h1, decide_true, ↓reduceIte] at hi
      simp [hi, h1]
    · have hne : cornerSignVec A i ≠ 1 := by linarith
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hi
      simp [hi, h1]

end MassCubeAndGapEnergy

end Papers.arxiv_2211_02362
