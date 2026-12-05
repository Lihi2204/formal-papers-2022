module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.Reciprocity

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Breakdown of Reciprocity Under Progressive Modulation

Formalizes the non-reciprocity results of Section 3.6 ("What non-reciprocity looks like", lines
523--525) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`) under standard Lean axioms:

1. **Solution-level time-reversal breakdown**: on the positive, continuous, progressively
   covariant modulated chain `(nonRecipMass, nonRecipStiff (1 / 2) 1)` (`Z = 3`, period `2π`),
   there exists a global solution `(u, p)` of `IsChainSol` whose time-reversal
   `(u (T - ·), -p (T - ·))` fails `IsChainSol` (`exists_isChainSol_progMod_timeRev_not_sol`).
2. **Spectral non-reciprocity**: for a positive, continuous, progressively covariant modulated
   chain `(nonRecipMass, nonRecipStiff ε ν)` (`Z = 3`), there exist `ε ∈ (0, 1)` and `ν > 0`
   such that `(blochMonodromy 3 (starRingEnd ℂ Complex.I) m k T).charpoly ≠ (blochMonodromy 3
   Complex.I m k T).charpoly` (`blochMonodromy_nonReciprocal_charpoly`).

## Main declarations

* `Papers.arxiv_2211_06294.nonRecipMass`, `Papers.arxiv_2211_06294.nonRecipStiff`,
  `Papers.arxiv_2211_06294.exists_isChainSol_progMod_timeRev_not_sol`,
  `Papers.arxiv_2211_06294.blochMonodromy_nonReciprocal_charpoly`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 3.6
(lines 523--525).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable section

section NonReciprocity

/-- Constant unit nodal masses `mₙ(t) = 1` on a `Z = 3` periodic chain. -/
def nonRecipMass : ℝ → Fin 3 → ℝ := fun _ _ ↦ 1

theorem nonRecipMass_def : nonRecipMass = fun (_ : ℝ) (_ : Fin 3) ↦ (1 : ℝ) := by rfl

@[simp, grind =] theorem nonRecipMass_apply (t : ℝ) (i : Fin 3) : nonRecipMass t i = 1 := by rfl

theorem continuous_nonRecipMass : Continuous nonRecipMass := continuous_const

theorem nonRecipMass_pos (t : ℝ) (i : Fin 3) : 0 < nonRecipMass t i := one_pos

theorem nonRecipMass_ne_zero (t : ℝ) (i : Fin 3) : nonRecipMass t i ≠ 0 := one_ne_zero

theorem periodic_nonRecipMass (T : ℝ) : Function.Periodic nonRecipMass T := fun _ ↦ rfl

theorem isProgCovariant_nonRecipMass (τ : ℝ) : IsProgCovariant nonRecipMass τ :=
  (isProgCovariant_iff nonRecipMass τ).2 fun _ _ ↦ rfl

/-- Progressively modulated stiffnesses `kₙ(t) = 1 + ε cos (2π n / 3 - ν t)` on a `Z = 3`
unit cell (`c = 1`). -/
def nonRecipStiff (ε ν : ℝ) : ℝ → Fin 3 → ℝ := fun t n ↦ progMod (c := 1) 1 ε 3 ν t n

theorem nonRecipStiff_def (ε ν : ℝ) :
    nonRecipStiff ε ν = progMod (c := 1) 1 ε 3 ν := by rfl

@[simp, grind =] theorem nonRecipStiff_apply (ε ν t : ℝ) (n : Fin 3) :
    nonRecipStiff ε ν t n = 1 + ε * Real.cos (2 * Real.pi / 3 * (n : ℕ) - ν * t) := by
  rw [nonRecipStiff_def, progMod_apply]; norm_num

theorem continuous_nonRecipStiff (ε ν : ℝ) : Continuous (nonRecipStiff ε ν) := by
  rw [nonRecipStiff_def]; exact continuous_progMod 1 ε 3 ν

theorem nonRecipStiff_pos {ε : ℝ} (hε : |ε| < 1) (ν t : ℝ) (n : Fin 3) :
    0 < nonRecipStiff ε ν t n := by
  rw [nonRecipStiff_def]; exact progMod_pos (c := 1) hε 3 ν t n

theorem periodic_nonRecipStiff (ε : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    Function.Periodic (nonRecipStiff ε ν) (2 * Real.pi / ν) := by
  rw [nonRecipStiff_def]; exact periodic_progMod (c := 1) 1 ε 3 hν

theorem isProgCovariant_nonRecipStiff (ε : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    IsProgCovariant (nonRecipStiff ε ν) (2 * Real.pi / (ν * 3)) := by
  rw [nonRecipStiff_def]; simpa using isProgCovariant_progMod (c := 1) 1 ε 3 hν

/-- **Breakdown of solution-level time-reversal symmetry**: on the positive, progressively
covariant modulated chain `(nonRecipMass, nonRecipStiff (1 / 2) 1)` of period `T = 2π`, there
exists a global solution `(u, p)` of `IsChainSol` whose time-reversal `(u (T - ·), -p (T - ·))`
fails `IsChainSol`. -/
theorem exists_isChainSol_progMod_timeRev_not_sol :
    let m := nonRecipMass
    let k := nonRecipStiff (1 / 2) 1
    let T := 2 * Real.pi
    Continuous m ∧ Continuous k ∧ (∀ t i, 0 < m t i) ∧ (∀ t i, 0 < k t i) ∧
      Function.Periodic m T ∧ Function.Periodic k T ∧
      IsProgCovariant m (T / 3) ∧ IsProgCovariant k (T / 3) ∧
      ∃ (u p : ℝ → Fin 3 → ℝ), IsChainSol m k u p ∧
        ¬ IsChainSol m k (fun t ↦ u (T - t)) (fun t ↦ -p (T - t)) := by
  intro m k T
  have hm : Continuous m := continuous_nonRecipMass
  have hk : Continuous k := continuous_nonRecipStiff (1 / 2) 1
  have hm0 : ∀ t i, m t i ≠ 0 := nonRecipMass_ne_zero
  have hkcov : IsProgCovariant k (T / 3) := by
    simpa [k, T, div_div, mul_comm (1 : ℝ) 3] using
      isProgCovariant_nonRecipStiff (1 / 2) one_ne_zero
  refine ⟨hm, hk, nonRecipMass_pos, nonRecipStiff_pos (by norm_num) 1,
    periodic_nonRecipMass T, by simpa [k, T] using periodic_nonRecipStiff (1 / 2) one_ne_zero,
    isProgCovariant_nonRecipMass (T / 3), hkcov, ?_⟩
  let t₁ : ℝ := 2 * Real.pi / 3
  let t₀ : ℝ := 4 * Real.pi / 3
  have ht0 : T - t₁ = t₀ := by dsimp only [T, t₁, t₀]; ring
  let v₀ : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun i ↦ if i = 2 then 1 else 0) 0
  let φ₀ : Fin 3 ⊕ Fin 3 → ℝ := (chainFund m k t₀)⁻¹ *ᵥ v₀
  let u : ℝ → Fin 3 → ℝ := fun t i ↦ (chainFund m k t *ᵥ φ₀) (Sum.inl i)
  let p : ℝ → Fin 3 → ℝ := fun t i ↦ (chainFund m k t *ᵥ φ₀) (Sum.inr i)
  have hsol : IsChainSol m k u p := isChainSol_chainFund_mulVec hm hk hm0 φ₀
  have hunit : IsUnit (chainFund m k t₀).det := by
    rw [det_chainFund hm hk hm0 t₀]; exact isUnit_one
  have hv_at_t0 : chainFund m k t₀ *ᵥ φ₀ = v₀ := by
    dsimp only [φ₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hu0 : u t₀ 0 = 0 := by simp [u, hv_at_t0, v₀]
  have hu1 : u t₀ 1 = 0 := by simp [u, hv_at_t0, v₀]
  have hu2 : u t₀ 2 = 1 := by simp [u, hv_at_t0, v₀]
  refine ⟨u, p, hsol, fun htr ↦ ?_⟩
  have hfwd := ((isChainSol_iff m k u p).1 hsol t₀ 1).2
  have hT : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t₁ := (hasDerivAt_id' t₁).const_sub T
  have hidx1 : (1 + 1 : Fin 3) = 2 := by decide
  have hidx0 : (1 - 1 : Fin 3) = 0 := by decide
  have hrev1 : HasDerivAt (fun s : ℝ ↦ -p (T - s) 1)
      (k t₀ 1 * (u t₀ 2 - u t₀ 1) - k t₀ 0 * (u t₀ 1 - u t₀ 0)) t₁ := by
    refine ((hfwd.comp_of_eq t₁ hT ht0.symm).fun_neg).congr_deriv ?_
    rw [hidx1, hidx0]; ring
  have hrev2 := ((isChainSol_iff m k (fun t ↦ u (T - t)) (fun t ↦ -p (T - t))).1 htr t₁ 1).2
  have heq := hrev1.unique hrev2
  rw [ht0, hidx1, hidx0, hu0, hu1, hu2] at heq
  have hk_eq : k t₀ 1 = k t₁ 1 := by linarith
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hk_t1 : k t₁ 1 = 3 / 2 := by
    dsimp only [k]; rw [nonRecipStiff_apply, hv1]
    have harg : 2 * Real.pi / 3 * (1 : ℕ) - 1 * t₁ = 0 := by dsimp only [t₁]; ring
    rw [harg, Real.cos_zero]; norm_num
  have hk_t0 : k t₀ 1 = 3 / 4 := by
    dsimp only [k]; rw [nonRecipStiff_apply, hv1]
    have harg : 2 * Real.pi / 3 * (1 : ℕ) - 1 * t₀ = -(2 * Real.pi / 3) := by
      dsimp only [t₀]; ring
    have hcos : Real.cos (-(2 * Real.pi / 3)) = -1 / 2 := by
      rw [Real.cos_neg, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [harg, hcos]; norm_num
  linarith

private noncomputable def nrTraceIm :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M.trace.im
     map_add' := fun A B ↦ by simp
     map_smul' := fun r A ↦ by simp [Complex.real_smul] } :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] private theorem nrTraceIm_apply (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) :
    nrTraceIm M = M.trace.im := rfl

private theorem charpoly_ne_of_trace_im_ne_zero
    {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ} (him : M.trace.im ≠ 0) :
    (M.map (starRingEnd ℂ)).charpoly ≠ M.charpoly := by
  intro hch
  have htr : (M.map (starRingEnd ℂ)).trace = M.trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hch]
  have hconj : (M.map (starRingEnd ℂ)).trace = starRingEnd ℂ M.trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [hconj] at htr
  exact him (Complex.conj_eq_iff_im.1 htr)

private noncomputable def nrK0 : Matrix (Fin 3) (Fin 3) ℂ :=
  blochStiffMatrix 3 Complex.I (fun _ ↦ 1)

private noncomputable def nrKd (u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (blochCompatMatrix 3 Complex.I)ᴴ *
    Matrix.diagonal (fun n : Fin 3 ↦ (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * u) : ℂ)) *
    blochCompatMatrix 3 Complex.I

private noncomputable def nrA0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  blochChainMatrix 3 Complex.I (fun _ ↦ 1) (fun _ ↦ 1)

private noncomputable def nrB0 (u : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks 0 0 (-nrKd u) 0

private noncomputable def nrE (y : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  NormedSpace.exp (y • nrA0)

private theorem nrA0_eq_fromBlocks :
    nrA0 = Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℂ) 1 (-nrK0) 0 := by
  rw [nrA0, blochChainMatrix_def, nrK0]
  congr 1
  rw [massMatrix_inv_eq_diagonal (fun _ ↦ one_ne_zero)]
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private theorem nrE_add (a b : ℝ) : nrE a * nrE b = nrE (a + b) := by
  dsimp only [nrE]
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl nrA0).smul_left a).smul_right b), add_smul]

private theorem continuous_nrE : Continuous nrE :=
  (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)).comp
    (continuous_id.smul continuous_const)

private theorem continuous_nrKd : Continuous nrKd := by
  have hd : Continuous fun u : ℝ ↦
      Matrix.diagonal (fun n : Fin 3 ↦
        (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * u) : ℂ)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    · exact continuous_const
  exact (continuous_const.mul hd).mul continuous_const

private theorem continuous_nrB0 : Continuous nrB0 := by
  refine continuous_matrix fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · simpa [nrB0] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
  · simpa [nrB0] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
  · simp only [nrB0, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    exact (((continuous_apply j).comp (continuous_apply i)).comp continuous_nrKd).neg
  · simpa [nrB0] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))

private theorem blochChainMatrix_nonRecip_eq (ε T : ℝ) (hT : T ≠ 0) (t : ℝ) :
    blochChainMatrix 3 Complex.I (nonRecipMass t)
        (nonRecipStiff ε (2 * Real.pi / T) t) =
      nrA0 + ε • nrB0 (t / T) := by
  have hm : (massMatrix (nonRecipMass t))⁻¹.map Complex.ofReal = 1 := by
    rw [massMatrix_inv_eq_diagonal (nonRecipMass_ne_zero t)]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hk : blochStiffMatrix 3 Complex.I (nonRecipStiff ε (2 * Real.pi / T) t) =
      nrK0 + (ε : ℂ) • nrKd (t / T) := by
    have hd : Matrix.diagonal (fun n : Fin 3 ↦ (nonRecipStiff ε (2 * Real.pi / T) t n : ℂ)) =
        1 + (ε : ℂ) • Matrix.diagonal (fun n : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (t / T)) : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, nonRecipStiff_apply]
      split_ifs with hij
      · subst hij
        have harg : 2 * Real.pi / 3 * (i : ℕ) - 2 * Real.pi / T * t =
            2 * Real.pi / 3 * (i : ℕ) - 2 * Real.pi * (t / T) := by field_simp [hT]
        rw [harg]; push_cast; ring
      · simp
    rw [blochStiffMatrix_def, hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 1
    rw [nrK0, blochStiffMatrix_def]
    congr 2
  rw [blochChainMatrix_def, hm, hk, nrA0_eq_fromBlocks, nrB0]
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; ring

private theorem nrB0_mul_nrB0 (u v : ℝ) : nrB0 u * nrB0 v = 0 := by
  rw [nrB0, nrB0, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_zero]

private theorem nrA0_pow_even (p : ℕ) :
    nrA0 ^ (2 * p) = Matrix.fromBlocks ((-nrK0) ^ p) 0 0 ((-nrK0) ^ p) := by
  induction p with
  | zero => simp [Matrix.fromBlocks_one]
  | succ p ih =>
      have h2 : nrA0 ^ 2 = Matrix.fromBlocks (-nrK0) 0 0 (-nrK0) := by
        rw [sq, nrA0_eq_fromBlocks, Matrix.fromBlocks_multiply]; simp
      rw [show 2 * (p + 1) = 2 * p + 2 by ring, pow_add, ih, h2, Matrix.fromBlocks_multiply]
      simp [pow_succ]

private theorem nrA0_pow_odd (p : ℕ) :
    nrA0 ^ (2 * p + 1) = Matrix.fromBlocks 0 ((-nrK0) ^ p) ((-nrK0) ^ (p + 1)) 0 := by
  rw [pow_succ, nrA0_pow_even, nrA0_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp [pow_succ]

private theorem trace_nrA0_pow_nrB0_even_left (p b : ℕ) (u v : ℝ) :
    (nrA0 ^ (2 * p) * nrB0 u * nrA0 ^ b * nrB0 v).trace = 0 := by
  let M := nrA0 ^ b
  have hM : nrA0 ^ b = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    M.fromBlocks_toBlocks.symm
  rw [nrA0_pow_even, hM, nrB0, nrB0, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem trace_nrA0_pow_nrB0_even_right (a q : ℕ) (u v : ℝ) :
    (nrA0 ^ a * nrB0 u * nrA0 ^ (2 * q) * nrB0 v).trace = 0 := by
  rw [Matrix.mul_assoc (nrA0 ^ a * nrB0 u), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact trace_nrA0_pow_nrB0_even_left q a v u

private theorem trace_nrA0_pow_nrB0_odd (p q : ℕ) (u v : ℝ) :
    (nrA0 ^ (2 * p + 1) * nrB0 u * nrA0 ^ (2 * q + 1) * nrB0 v).trace =
      ((-nrK0) ^ p * nrKd u * (-nrK0) ^ q * nrKd v).trace := by
  rw [nrA0_pow_odd, nrA0_pow_odd, nrB0, nrB0, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.mul_assoc]

private theorem isHermitian_nrK0 : nrK0.IsHermitian :=
  isHermitian_blochStiffMatrix 3 Complex.I (fun _ ↦ 1)

private theorem isHermitian_nrKd (u : ℝ) : (nrKd u).IsHermitian := by
  rw [Matrix.IsHermitian, nrKd, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  exact congrArg Matrix.diagonal
    (funext fun n ↦ by rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal])

private theorem trace_nrKd_mul_im (u v : ℝ) : (nrKd u * nrKd v).trace.im = 0 := by
  have htr : starRingEnd ℂ (nrKd u * nrKd v).trace = (nrKd u * nrKd v).trace := by
    have hconj : starRingEnd ℂ (nrKd u * nrKd v).trace = ((nrKd u * nrKd v)ᴴ).trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [hconj, Matrix.conjTranspose_mul, (isHermitian_nrKd v).eq, (isHermitian_nrKd u).eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 htr

private theorem trace_nrKd_nrK0_nrKd_eq_conj (u v : ℝ) :
    (nrKd u * nrK0 * nrKd v).trace = starRingEnd ℂ (nrK0 * nrKd u * nrKd v).trace := by
  have hconj : starRingEnd ℂ (nrK0 * nrKd u * nrKd v).trace =
      ((nrK0 * nrKd u * nrKd v)ᴴ).trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [hconj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_nrKd v).eq,
    (isHermitian_nrKd u).eq, isHermitian_nrK0.eq, Matrix.trace_mul_cycle, Matrix.mul_assoc]

private theorem trace_nrK0_nrKd_nrKd_im (u v : ℝ) :
    (nrK0 * nrKd u * nrKd v).trace.im =
      (3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * (u - v)) := by
  let C := blochCompatMatrix 3 Complex.I
  let H := C * Cᴴ
  let H2 := H * H
  let d : ℝ → Fin 3 → ℝ := fun w n ↦ Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * w)
  let D : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun w ↦ Matrix.diagonal (fun n ↦ (d w n : ℂ))
  have htr : (nrK0 * nrKd u * nrKd v).trace = (H2 * D u * H * D v).trace := by
    have hK0 : nrK0 = Cᴴ * C := by
      rw [nrK0, blochStiffMatrix_def]; change Cᴴ * 1 * C = Cᴴ * C; simp
    have hKu : nrKd u = Cᴴ * D u * C := rfl
    have hKv : nrKd v = Cᴴ * D v * C := rfl
    rw [hK0, hKu, hKv]
    calc ((Cᴴ * C) * (Cᴴ * D u * C) * (Cᴴ * D v * C)).trace
        = ((Cᴴ * C * Cᴴ * D u * C * Cᴴ * D v) * C).trace := by simp only [Matrix.mul_assoc]
      _ = (C * (Cᴴ * C * Cᴴ * D u * C * Cᴴ * D v)).trace := Matrix.trace_mul_comm _ _
      _ = (H2 * D u * H * D v).trace := by dsimp only [H2, H]; simp only [Matrix.mul_assoc]
  have hH : H = ![![2, -1, Complex.I], ![-1, 2, -1], ![-Complex.I, -1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, C, Matrix.mul_apply, Fin.sum_univ_three, blochCompatMatrix_apply] <;>
      ring_nf
  have hH2 : H2 = ![![6, -4 - Complex.I, 1 + 4 * Complex.I],
      ![-4 + Complex.I, 6, -4 - Complex.I], ![1 - 4 * Complex.I, -4 + Complex.I, 6]] := by
    dsimp only [H2]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, hH]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hprod_im : ∀ j m : Fin 3, (H2 j m * H m j).im =
      if m = j + 1 then (1 : ℝ) else if j = m + 1 then -1 else 0 := by
    intro j m; rw [hH2, hH]
    fin_cases j <;> fin_cases m <;>
      simp [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re]
  have hsum : (H2 * D u * H * D v).trace =
      ∑ j : Fin 3, ∑ m : Fin 3, (H2 j m * H m j) * ((d u m * d v j : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ((H2 * D u * H) * D v) j j
        = ∑ k : Fin 3, (H2 * D u * H) j k * D v k j := by rw [Matrix.mul_apply]
      _ = (H2 * D u * H) j j * (d v j : ℂ) := by
          simp [D, Matrix.diagonal_apply]
      _ = (∑ m : Fin 3, (H2 * D u) j m * H m j) * (d v j : ℂ) := by rw [Matrix.mul_apply]
      _ = ∑ m : Fin 3, ((H2 * D u) j m * H m j) * (d v j : ℂ) := Finset.sum_mul _ _ _
      _ = ∑ m : Fin 3, (H2 j m * (d u m : ℂ) * H m j) * (d v j : ℂ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hHD : (H2 * D u) j m = H2 j m * (d u m : ℂ) := by
            rw [Matrix.mul_apply]; simp [D, Matrix.diagonal_apply]
          rw [hHD]
      _ = ∑ m : Fin 3, (H2 j m * H m j) * ((d u m * d v j : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Complex.ofReal_mul]; ring
  have him_sum :
      (∑ j : Fin 3, ∑ m : Fin 3, (H2 j m * H m j) * ((d u m * d v j : ℝ) : ℂ)).im =
        ∑ j : Fin 3, ∑ m : Fin 3,
          (if m = j + 1 then (1 : ℝ) else if j = m + 1 then -1 else 0) *
            (d u m * d v j) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, hprod_im j m]
  rw [htr, hsum, him_sum]
  have h01 : (d u 1 * d v 0 - d u 0 * d v 1) + (d u 2 * d v 1 - d u 1 * d v 2) +
      (d u 0 * d v 2 - d u 2 * d v 0) =
      (3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * (u - v)) := by
    have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    have hc4 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]; ring
    have hs4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_three]
    have hd0 : ∀ w, d w 0 = Real.cos (2 * Real.pi * w) := fun w ↦ by
      simp [d, Real.cos_neg]
    have hd1 : ∀ w, d w 1 =
        (-1 / 2 : ℝ) * Real.cos (2 * Real.pi * w) +
          (Real.sqrt 3 / 2) * Real.sin (2 * Real.pi * w) := fun w ↦ by
      have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
      simp only [d, h1, Nat.cast_one, mul_one, Real.cos_sub, hc2, hs2]
    have hd2 : ∀ w, d w 2 =
        (-1 / 2 : ℝ) * Real.cos (2 * Real.pi * w) -
          (Real.sqrt 3 / 2) * Real.sin (2 * Real.pi * w) := fun w ↦ by
      have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      simp only [d, h2, Nat.cast_ofNat]
      rw [show 2 * Real.pi / 3 * 2 = 4 * Real.pi / 3 by ring, Real.cos_sub, hc4, hs4]; ring
    rw [hd0 u, hd0 v, hd1 u, hd1 v, hd2 u, hd2 v,
      show 2 * Real.pi * (u - v) = 2 * Real.pi * u - 2 * Real.pi * v by ring, Real.sin_sub]
    ring
  rw [← h01, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  norm_num; ring

private noncomputable def nrP3 (y : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  1 + y • nrA0 + ((y ^ 2 / 2 : ℝ) • nrA0 ^ 2) + ((y ^ 3 / 6 : ℝ) • nrA0 ^ 3)

private theorem nrP3_eq_sum (y : ℝ) :
    nrP3 y = ∑ k ∈ Finset.range 4, ((Nat.factorial k : ℝ)⁻¹ * y ^ k) • nrA0 ^ k := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [show Nat.factorial 0 = 1 from rfl, show Nat.factorial 1 = 1 from rfl,
    show Nat.factorial 2 = 2 from rfl, show Nat.factorial 3 = 6 from rfl]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, one_mul, one_smul, nrP3]
  rw [show (2 : ℝ)⁻¹ * y ^ 2 = y ^ 2 / 2 by ring,
    show (6 : ℝ)⁻¹ * y ^ 3 = y ^ 3 / 6 by ring]

private theorem norm_exp_smul_sub_sum_le
    {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (y : ℝ) (hy : |y| ≤ 1) (X : A) (k₀ : ℕ) :
    ‖NormedSpace.exp (y • X) -
        ∑ k ∈ Finset.range k₀, ((Nat.factorial k : ℝ)⁻¹ * y ^ k) • X ^ k‖ ≤
      |y| ^ k₀ * ‖X‖ ^ k₀ * ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ * ‖X‖ ^ k := by
  let f : ℕ → A := fun k ↦ ((Nat.factorial k : ℝ)⁻¹ * y ^ k) • X ^ k
  have hf_eq : (fun k : ℕ ↦ (NormedSpace.expSeries ℝ A k) (fun _ ↦ y • X)) = f := by
    ext k; simp [f, NormedSpace.expSeries_apply_eq, smul_pow, smul_smul]
  have hf_sum : Summable f := by
    rw [← hf_eq]; exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (y • X)).summable
  have hsplit : ∑' k : ℕ, f k =
      (∑ k ∈ Finset.range k₀, f k) + ∑' k : ℕ, f (k + k₀) := by
    clear hy
    induction k₀ with
    | zero => simp
    | succ m ih =>
        have hm : Summable (fun k ↦ f (k + m)) := hf_sum.comp_injective (add_left_injective m)
        rw [ih, hm.tsum_eq_zero_add, zero_add, Finset.sum_range_succ, add_assoc]
        exact congrArg _ (congrArg _ (tsum_congr fun k ↦ by rw [add_assoc, add_comm 1 m]))
  have hexp : NormedSpace.exp (y • X) = ∑' k : ℕ, f k := by
    rw [← hf_eq]; exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (y • X)).tsum_eq.symm
  rw [hexp, hsplit, add_sub_cancel_left]
  let g : ℕ → ℝ := fun k ↦ (|y| ^ k₀ * ‖X‖ ^ k₀) * ((Nat.factorial k : ℝ)⁻¹ * ‖X‖ ^ k)
  have hg_sum : Summable g :=
    ((Real.summable_pow_div_factorial ‖X‖).mul_left (|y| ^ k₀ * ‖X‖ ^ k₀)).congr fun k ↦ by
      dsimp only [g]; ring
  have hle : ∀ k : ℕ, ‖f (k + k₀)‖ ≤ g k := fun k ↦ by
    dsimp only [f, g]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
      abs_pow]
    have hyk : |y| ^ (k + k₀) ≤ |y| ^ k₀ := by
      rw [pow_add, mul_comm]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg y) k₀) (pow_le_one₀ (abs_nonneg y) hy)
    have hfac : (Nat.factorial (k + k₀) : ℝ)⁻¹ ≤ (Nat.factorial k : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos k))
        (Nat.cast_le.2 (Nat.factorial_le (by omega)))
    have hpowX : ‖X ^ (k + k₀)‖ ≤ ‖X‖ ^ k₀ * ‖X‖ ^ k := by
      rw [add_comm]; exact (norm_pow_le X (k₀ + k)).trans (by rw [pow_add])
    calc (Nat.factorial (k + k₀) : ℝ)⁻¹ * |y| ^ (k + k₀) * ‖X ^ (k + k₀)‖
        ≤ (Nat.factorial k : ℝ)⁻¹ * |y| ^ k₀ * (‖X‖ ^ k₀ * ‖X‖ ^ k) := by gcongr
      _ = |y| ^ k₀ * ‖X‖ ^ k₀ * ((Nat.factorial k : ℝ)⁻¹ * ‖X‖ ^ k) := by ring
  have hfnorm_sum : Summable (fun k ↦ ‖f (k + k₀)‖) :=
    hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖∑' k : ℕ, f (k + k₀)‖
      ≤ ∑' k : ℕ, ‖f (k + k₀)‖ := norm_tsum_le_tsum_norm hfnorm_sum
    _ ≤ ∑' k : ℕ, g k := hfnorm_sum.tsum_le_tsum hle hg_sum
    _ = |y| ^ k₀ * ‖X‖ ^ k₀ * ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ * ‖X‖ ^ k := tsum_mul_left

private theorem triangle_diff_integral {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, f (u - v) =
      ∫ x in (0 : ℝ)..1, (1 - x) * f x := by
  let F : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..u, f x
  have hF_eq : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, f (u - v) = F u := fun u ↦ by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  simp_rw [hF_eq]
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (f u) u := fun u ↦
    (hf.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.2 fun u ↦ (hF_deriv u).continuousAt
  have hprod_deriv : ∀ u : ℝ, HasDerivAt (fun x ↦ (1 - x) * F x) (-F u + (1 - u) * f u) u :=
    fun u ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      simpa [neg_mul] using h1.fun_mul (hF_deriv u)
  have hint_tot : IntervalIntegrable (fun u ↦ -F u + (1 - u) * f u) MeasureTheory.volume 0 1 :=
    (hF_cont.neg.add ((continuous_const.sub continuous_id).mul hf)).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hprod_deriv u) hint_tot
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  rw [sub_self, zero_mul, sub_zero, hF0, mul_zero, sub_self] at hFTC
  have hint1 : IntervalIntegrable (fun u ↦ -F u) MeasureTheory.volume 0 1 :=
    hF_cont.neg.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun u ↦ (1 - u) * f u) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hf).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg] at hFTC
  linarith

private theorem integral_zero_one_fold {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (g x + g (1 - x)) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable 0 (1 / 2)) (hg.intervalIntegrable (1 / 2) 1)
  have hfold : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g (1 - x) = ∫ x in (1 / 2 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_sub_left]; norm_num
  have hint1 : IntervalIntegrable g MeasureTheory.volume 0 (1 / 2) :=
    hg.intervalIntegrable 0 (1 / 2)
  have hint2 : IntervalIntegrable (fun x ↦ g (1 - x)) MeasureTheory.volume 0 (1 / 2) :=
    (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (1 / 2)
  rw [← hsplit, ← hfold, ← intervalIntegral.integral_add hint1 hint2]

private noncomputable def nrKernel (x : ℝ) : ℝ :=
  (1 / 6 : ℝ) * x * (1 - x) * (1 - 2 * x) *
    ((3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * x))

private theorem continuous_nrKernel : Continuous nrKernel := by
  unfold nrKernel
  exact (((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).mul
    (continuous_const.sub (continuous_const.mul continuous_id))).mul
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private theorem nrKernel_integral_pos :
    0 < ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, nrKernel (u - v) := by
  let f : ℝ → ℝ := fun x ↦
    (1 / 4 : ℝ) * Real.sqrt 3 * (x * (1 - x) * (1 - 2 * x) * Real.sin (2 * Real.pi * x))
  have hf_eq : ∀ u v : ℝ, nrKernel (u - v) = f (u - v) := fun u v ↦ by
    dsimp only [nrKernel, f]; ring
  simp_rw [hf_eq]
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact continuous_const.mul <|
      (((continuous_id.mul (continuous_const.sub continuous_id)).mul
        (continuous_const.sub (continuous_const.mul continuous_id))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hcf : Continuous (fun x : ℝ ↦ (1 - x) * f x) :=
    (continuous_const.sub continuous_id).mul hf_cont
  rw [triangle_diff_integral hf_cont, integral_zero_one_fold hcf]
  have hsimp : (fun x : ℝ ↦ (1 - x) * f x + (1 - (1 - x)) * f (1 - x)) = f := funext fun x ↦ by
    have hsin : Real.sin (2 * Real.pi * (1 - x)) = -Real.sin (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring,
        Real.sin_two_pi_sub]
    dsimp only [f]; rw [hsin]; ring
  rw [hsimp]
  refine intervalIntegral.integral_pos (by norm_num) hf_cont.continuousOn ?_
    ⟨1 / 4, by constructor <;> norm_num, ?_⟩
  · intro x hx
    have h1 : 0 ≤ x := hx.1.le
    have h2 : 0 ≤ 1 - x := by linarith [hx.2]
    have h3 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
    have hpi : 2 * Real.pi * x ≤ Real.pi :=
      calc 2 * Real.pi * x ≤ 2 * Real.pi * (1 / 2) := by gcongr; exact hx.2
        _ = Real.pi := by ring
    have h4 : 0 ≤ Real.sin (2 * Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) h1) hpi
    change 0 ≤ (1 / 4 : ℝ) * Real.sqrt 3 *
        (x * (1 - x) * (1 - 2 * x) * Real.sin (2 * Real.pi * x))
    positivity
  · have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    change 0 < (1 / 4 : ℝ) * Real.sqrt 3 *
        ((1 / 4 : ℝ) * (1 - 1 / 4) * (1 - 2 * (1 / 4)) *
          Real.sin (2 * Real.pi * (1 / 4 : ℝ)))
    rw [hsin, show (1 / 4 : ℝ) * Real.sqrt 3 *
        ((1 / 4 : ℝ) * (1 - 1 / 4) * (1 - 2 * (1 / 4)) * 1) = (3 / 128 : ℝ) * Real.sqrt 3 by ring]
    positivity

private theorem nrTraceIm_M1_mul_M2 (T u v : ℝ) :
    nrTraceIm ((nrE (T * (1 - u)) * nrB0 u * nrE (T * u)) *
        (nrE (-(T * v)) * nrB0 v * nrE (T * v))) =
      nrTraceIm (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v) := by
  rw [nrTraceIm_apply, nrTraceIm_apply]
  have hE1 : nrE (T * (u - v)) = nrE (T * u) * nrE (-(T * v)) := by
    rw [nrE_add]; congr 1; ring
  have hE2 : nrE (T * v) * nrE (T * (1 - u)) = nrE (T * (1 - (u - v))) := by
    rw [nrE_add]; congr 1; ring
  calc ((nrE (T * (1 - u)) * nrB0 u * nrE (T * u)) *
          (nrE (-(T * v)) * nrB0 v * nrE (T * v))).trace.im
      = ((nrE (T * (1 - u)) * nrB0 u * (nrE (T * u) * nrE (-(T * v))) * nrB0 v) *
          nrE (T * v)).trace.im := by simp only [Matrix.mul_assoc]
    _ = (nrE (T * v) *
          (nrE (T * (1 - u)) * nrB0 u * nrE (T * (u - v)) * nrB0 v)).trace.im := by
        rw [Matrix.trace_mul_comm, hE1]
    _ = (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v).trace.im := by
        simp only [← Matrix.mul_assoc, hE2]

private theorem nrDouble_eq_sep (T : ℝ)
    {f : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ} (hf : Continuous f) (s : ℝ) :
    (∫ r in (0 : ℝ)..s,
        nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * f r) =
      (nrE (T - s) * nrB0 (s / T) * nrE s) *
        ∫ r in (0 : ℝ)..s, nrE (-r) * nrB0 (r / T) * f r := by
  have hB : Continuous (fun r : ℝ ↦ nrB0 (r / T)) :=
    continuous_nrB0.comp (continuous_id.div_const T)
  have hF : Continuous (fun r : ℝ ↦ nrE (-r) * nrB0 (r / T) * f r) :=
    ((continuous_nrE.comp continuous_neg).mul hB).mul hf
  have hiF : IntervalIntegrable (fun r : ℝ ↦ nrE (-r) * nrB0 (r / T) * f r)
      MeasureTheory.volume 0 s := hF.intervalIntegrable 0 s
  have hcomm : (nrE (T - s) * nrB0 (s / T) * nrE s) *
        ∫ r in (0 : ℝ)..s, nrE (-r) * nrB0 (r / T) * f r =
      ∫ r in (0 : ℝ)..s,
        (nrE (T - s) * nrB0 (s / T) * nrE s) * (nrE (-r) * nrB0 (r / T) * f r) := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.mul ℝ _ (nrE (T - s) * nrB0 (s / T) * nrE s)) hiF).symm
  rw [hcomm]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hE : nrE s * nrE (-r) = nrE (s - r) := by rw [nrE_add, sub_eq_add_neg]
  calc nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * f r
      = nrE (T - s) * nrB0 (s / T) * (nrE s * nrE (-r)) * nrB0 (r / T) * f r := by rw [hE]
    _ = (nrE (T - s) * nrB0 (s / T) * nrE s) * (nrE (-r) * nrB0 (r / T) * f r) := by
        simp only [Matrix.mul_assoc]

private theorem intervalIntegrable_nrDouble (T : ℝ)
    {f : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ} (hf : Continuous f) :
    IntervalIntegrable
      (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
        nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * f r)
      MeasureTheory.volume 0 T := by
  have hB : Continuous (fun s : ℝ ↦ nrB0 (s / T)) :=
    continuous_nrB0.comp (continuous_id.div_const T)
  have h1 : Continuous (fun s : ℝ ↦ nrE (T - s) * nrB0 (s / T) * nrE s) :=
    ((continuous_nrE.comp (continuous_const.sub continuous_id)).mul hB).mul continuous_nrE
  have hF : Continuous (fun r : ℝ ↦ nrE (-r) * nrB0 (r / T) * f r) :=
    ((continuous_nrE.comp continuous_neg).mul hB).mul hf
  have hP : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, nrE (-r) * nrB0 (r / T) * f r) :=
    continuous_iff_continuousAt.2 fun s ↦
      (hF.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  rw [show (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
      nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * f r) =
      fun s ↦ (nrE (T - s) * nrB0 (s / T) * nrE s) *
        ∫ r in (0 : ℝ)..s, nrE (-r) * nrB0 (r / T) * f r from funext (nrDouble_eq_sep T hf)]
  exact (h1.mul hP).intervalIntegrable 0 T

private theorem nrKernel_outer_integrable_and_eq (T C : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, -(T ^ 4 * nrKernel (u - v)) + C * T ^ 5)
        MeasureTheory.volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, -(T ^ 4 * nrKernel (u - v)) + C * T ^ 5) =
        T ^ 4 * (-(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, nrKernel (u - v)) + C * T / 2) := by
  have hkern : Continuous (fun p : ℝ × ℝ ↦ nrKernel (p.1 - p.2)) :=
    continuous_nrKernel.comp (continuous_fst.sub continuous_snd)
  have heq : (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, -(T ^ 4 * nrKernel (u - v)) + C * T ^ 5) =
      fun u ↦ -(T ^ 4 * ∫ v in (0 : ℝ)..u, nrKernel (u - v)) + u * (C * T ^ 5) := funext fun u ↦ by
    have h1 : IntervalIntegrable (fun v ↦ -(T ^ 4 * nrKernel (u - v))) MeasureTheory.volume 0 u :=
      ((hkern.comp (continuous_const.prodMk continuous_id)).const_mul _).neg.intervalIntegrable 0 u
    rw [intervalIntegral.integral_add h1 intervalIntegrable_const, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hcont_k : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, nrKernel (u - v)) := by
    have hsub : (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, nrKernel (u - v)) =
        fun u ↦ ∫ x in (0 : ℝ)..u, nrKernel x := funext fun u ↦ by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    rw [hsub]
    exact continuous_iff_continuousAt.2 fun u ↦
      (continuous_nrKernel.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact ((hcont_k.const_mul (T ^ 4)).neg.add
      (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  · have hint_a : IntervalIntegrable (fun u : ℝ ↦ -(T ^ 4 * ∫ v in (0 : ℝ)..u, nrKernel (u - v)))
        MeasureTheory.volume 0 1 :=
      (hcont_k.const_mul (T ^ 4)).neg.intervalIntegrable 0 1
    have hint_b : IntervalIntegrable (fun u : ℝ ↦ u * (C * T ^ 5)) MeasureTheory.volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [heq, intervalIntegral.integral_add hint_a hint_b,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const]
    have hid : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
      simp
    rw [hid]; ring

private theorem nrTraceIm_nrP3_eq (y z u v : ℝ) :
    nrTraceIm (nrP3 y * nrB0 u * nrP3 z * nrB0 v) =
      (y * z ^ 3 / 6 - y ^ 3 / 6 * z) *
          ((3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * (u - v))) +
        (y ^ 3 / 6 * (z ^ 3 / 6)) * nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v) := by
  have hP3_exp : nrP3 y * nrB0 u * nrP3 z * nrB0 v =
      ((1 : ℝ) • (nrA0 ^ 0) + y • (nrA0 ^ 1) + (y ^ 2 / 2 : ℝ) • (nrA0 ^ 2) +
        (y ^ 3 / 6 : ℝ) • (nrA0 ^ 3)) * nrB0 u *
      ((1 : ℝ) • (nrA0 ^ 0) + z • (nrA0 ^ 1) + (z ^ 2 / 2 : ℝ) • (nrA0 ^ 2) +
        (z ^ 3 / 6 : ℝ) • (nrA0 ^ 3)) * nrB0 v := by
    simp [nrP3]
  rw [hP3_exp]
  have hevL : ∀ p b : ℕ, nrTraceIm (nrA0 ^ (2 * p) * nrB0 u * nrA0 ^ b * nrB0 v) = 0 :=
    fun p b ↦ by rw [nrTraceIm_apply, trace_nrA0_pow_nrB0_even_left, Complex.zero_im]
  have hevR : ∀ a q : ℕ, nrTraceIm (nrA0 ^ a * nrB0 u * nrA0 ^ (2 * q) * nrB0 v) = 0 :=
    fun a q ↦ by rw [nrTraceIm_apply, trace_nrA0_pow_nrB0_even_right, Complex.zero_im]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, map_add,
    map_smul, smul_eq_mul]
  rw [show nrTraceIm (nrA0 ^ 0 * nrB0 u * nrA0 ^ 0 * nrB0 v) = 0 from by simpa using hevL 0 0,
    show nrTraceIm (nrA0 ^ 0 * nrB0 u * nrA0 ^ 1 * nrB0 v) = 0 from by simpa using hevL 0 1,
    show nrTraceIm (nrA0 ^ 0 * nrB0 u * nrA0 ^ 2 * nrB0 v) = 0 from by simpa using hevL 0 2,
    show nrTraceIm (nrA0 ^ 0 * nrB0 u * nrA0 ^ 3 * nrB0 v) = 0 from by simpa using hevL 0 3,
    show nrTraceIm (nrA0 ^ 1 * nrB0 u * nrA0 ^ 0 * nrB0 v) = 0 from by simpa using hevR 1 0,
    show nrTraceIm (nrA0 ^ 1 * nrB0 u * nrA0 ^ 2 * nrB0 v) = 0 from by simpa using hevR 1 1,
    show nrTraceIm (nrA0 ^ 2 * nrB0 u * nrA0 ^ 0 * nrB0 v) = 0 from by simpa using hevL 1 0,
    show nrTraceIm (nrA0 ^ 2 * nrB0 u * nrA0 ^ 1 * nrB0 v) = 0 from by simpa using hevL 1 1,
    show nrTraceIm (nrA0 ^ 2 * nrB0 u * nrA0 ^ 2 * nrB0 v) = 0 from by simpa using hevL 1 2,
    show nrTraceIm (nrA0 ^ 2 * nrB0 u * nrA0 ^ 3 * nrB0 v) = 0 from by simpa using hevL 1 3,
    show nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 0 * nrB0 v) = 0 from by simpa using hevR 3 0,
    show nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 2 * nrB0 v) = 0 from by simpa using hevR 3 1]
  have h11 : nrTraceIm (nrA0 ^ 1 * nrB0 u * nrA0 ^ 1 * nrB0 v) = 0 := by
    have h := trace_nrA0_pow_nrB0_odd 0 0 u v
    simp only [mul_zero, zero_add, pow_one, pow_zero, Matrix.one_mul, Matrix.mul_one] at h
    rw [nrTraceIm_apply, pow_one, h, trace_nrKd_mul_im]
  have h31 : nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 1 * nrB0 v) =
      -((nrK0 * nrKd u * nrKd v).trace.im) := by
    have h := trace_nrA0_pow_nrB0_odd 1 0 u v
    simp only [pow_one, pow_zero, Matrix.mul_one] at h
    rw [nrTraceIm_apply, show nrA0 ^ 3 * nrB0 u * nrA0 ^ 1 * nrB0 v =
        nrA0 ^ (2 * 1 + 1) * nrB0 u * nrA0 ^ (2 * 0 + 1) * nrB0 v by rfl, h]
    simp [Matrix.mul_assoc]
  have h13 : nrTraceIm (nrA0 ^ 1 * nrB0 u * nrA0 ^ 3 * nrB0 v) =
      (nrK0 * nrKd u * nrKd v).trace.im := by
    have h := trace_nrA0_pow_nrB0_odd 0 1 u v
    simp only [pow_zero, Matrix.one_mul, pow_one] at h
    rw [nrTraceIm_apply, show nrA0 ^ 1 * nrB0 u * nrA0 ^ 3 * nrB0 v =
        nrA0 ^ (2 * 0 + 1) * nrB0 u * nrA0 ^ (2 * 1 + 1) * nrB0 v by rfl, h,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_im,
      trace_nrKd_nrK0_nrKd_eq_conj, Complex.conj_im, neg_neg]
  rw [h11, h31, h13, trace_nrK0_nrKd_nrKd_im u v]
  ring

private theorem exists_nrPhi2_trace_im_neg :
    ∃ T : ℝ, 0 < T ∧
      (∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s,
        nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r).trace.im < 0 := by
  let C_A : ℝ := ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ * ‖nrA0‖ ^ k
  let C_E1 : ℝ := ‖nrA0‖ * C_A
  let C_E4 : ℝ := ‖nrA0‖ ^ 4 * C_A
  let C_P1 : ℝ := ‖nrA0‖ + ‖nrA0‖ ^ 2 / 2 + ‖nrA0‖ ^ 3 / 6
  have hC_B : ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖nrB0 u‖ ≤ C_B := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image continuous_nrB0.norm.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun u hu ↦ (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  rcases hC_B with ⟨C_B, hC_B_nn, hnrB0⟩
  let C_err : ℝ := ‖nrTraceIm‖ * C_B ^ 2 * (‖nrA0‖ ^ 6 / 36 + C_E4 * C_E1 + C_P1 * C_E4)
  have hC_err_nn : 0 ≤ C_err := by positivity
  let I0 : ℝ := ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, nrKernel (u - v)
  have hI0_pos : 0 < I0 := nrKernel_integral_pos
  let T : ℝ := min 1 (I0 / (2 * (C_err + 1)))
  have hT_pos : 0 < T := lt_min one_pos (div_pos hI0_pos (by linarith))
  have hT_le_one : T ≤ 1 := min_le_left _ _
  have hT_bound : C_err * T < I0 := by
    have hle : T ≤ I0 / (2 * (C_err + 1)) := min_le_right _ _
    have h1 : C_err * T ≤ C_err * (I0 / (2 * (C_err + 1))) :=
      mul_le_mul_of_nonneg_left hle hC_err_nn
    have h3 : C_err * (I0 / (2 * (C_err + 1))) = (C_err / (2 * (C_err + 1))) * I0 := by ring
    have h4 : C_err / (2 * (C_err + 1)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith [mul_lt_of_lt_one_left hI0_pos h4]
  refine ⟨T, hT_pos, ?_⟩
  let M1 : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    fun u ↦ nrE (T * (1 - u)) * nrB0 u * nrE (T * u)
  let M2 : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    fun v ↦ nrE (-(T * v)) * nrB0 v * nrE (T * v)
  have hM1_cont : Continuous M1 :=
    ((continuous_nrE.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_nrB0).mul (continuous_nrE.comp (continuous_const.mul continuous_id))
  have hM2_cont : Continuous M2 :=
    ((continuous_nrE.comp (continuous_const.mul continuous_id).neg).mul
      continuous_nrB0).mul (continuous_nrE.comp (continuous_const.mul continuous_id))
  have hP2_cont : Continuous (fun u ↦ ∫ v in (0 : ℝ)..u, M2 v) :=
    continuous_iff_continuousAt.2 fun u ↦
      (hM2_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have hM_eq : ∀ s r : ℝ, nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r =
      M1 (s / T) * M2 (r / T) := fun s r ↦ by
    have h1 : T * (1 - s / T) = T - s := by field_simp [hT_pos.ne']
    have h2 : T * (s / T) = s := mul_div_cancel₀ _ hT_pos.ne'
    have h3 : T * (r / T) = r := mul_div_cancel₀ _ hT_pos.ne'
    have hE : nrE s * nrE (-r) = nrE (s - r) := by rw [nrE_add, sub_eq_add_neg]
    dsimp only [M1, M2]; rw [h1, h2, h3]
    calc nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r
        = nrE (T - s) * nrB0 (s / T) * (nrE s * nrE (-r)) * nrB0 (r / T) * nrE r := by rw [hE]
      _ = (nrE (T - s) * nrB0 (s / T) * nrE s) * (nrE (-r) * nrB0 (r / T) * nrE r) := by
          simp only [Matrix.mul_assoc]
  have houter_eq : (∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s,
      nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r) =
      (T ^ 2) • ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, M1 u * M2 v := by
    have hinner : ∀ s : ℝ, (∫ r in (0 : ℝ)..s,
        nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r) =
        T • (M1 (s / T) * ∫ v in (0 : ℝ)..(s / T), M2 v) := fun s ↦ by
      simp_rw [hM_eq s]
      have hiM2 : IntervalIntegrable (fun r ↦ M2 (r / T)) MeasureTheory.volume 0 s :=
        (hM2_cont.comp (continuous_id.div_const T)).intervalIntegrable 0 s
      have hmulL : M1 (s / T) * ∫ r in (0 : ℝ)..s, M2 (r / T) =
          ∫ r in (0 : ℝ)..s, M1 (s / T) * M2 (r / T) := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          (ContinuousLinearMap.intervalIntegral_comp_comm
            (ContinuousLinearMap.mul ℝ _ (M1 (s / T))) hiM2).symm
      have hsc : ∫ r in (0 : ℝ)..s, M2 (r / T) = T • ∫ v in (0 : ℝ)..(s / T), M2 v := by
        have := intervalIntegral.smul_integral_comp_mul_left (f := fun r ↦ M2 (r / T)) T
          (a := (0 : ℝ)) (b := s / T)
        simp only [mul_zero, mul_div_cancel₀ _ hT_pos.ne'] at this
        rw [← this]
        congr 1; refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [mul_div_cancel_left₀ _ hT_pos.ne']
      calc ∫ r in (0 : ℝ)..s, M1 (s / T) * M2 (r / T)
          = M1 (s / T) * ∫ r in (0 : ℝ)..s, M2 (r / T) := hmulL.symm
        _ = M1 (s / T) * (T • ∫ v in (0 : ℝ)..(s / T), M2 v) := by rw [hsc]
        _ = T • (M1 (s / T) * ∫ v in (0 : ℝ)..(s / T), M2 v) := Matrix.mul_smul _ _ _
    simp_rw [hinner, intervalIntegral.integral_smul]
    have houter := intervalIntegral.smul_integral_comp_mul_left
      (f := fun s ↦ M1 (s / T) * ∫ v in (0 : ℝ)..(s / T), M2 v) T (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one] at houter
    rw [← houter, smul_smul, ← sq]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_div_cancel_left₀ _ hT_pos.ne']
    have hiM2u : IntervalIntegrable M2 MeasureTheory.volume 0 u := hM2_cont.intervalIntegrable 0 u
    simpa only [ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.mul ℝ _ (M1 u)) hiM2u).symm
  have htr_eq : (∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s,
      nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r).trace.im =
      T ^ 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u,
        nrTraceIm (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v) := by
    have hcon := congrArg nrTraceIm houter_eq
    rw [nrTraceIm_apply, map_smul, smul_eq_mul] at hcon
    rw [hcon]; congr 1
    have hcomp1 : (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, M1 u * M2 v) =
        fun u ↦ M1 u * ∫ v in (0 : ℝ)..u, M2 v := funext fun u ↦ by
      have hi : IntervalIntegrable M2 MeasureTheory.volume 0 u := hM2_cont.intervalIntegrable 0 u
      simpa only [ContinuousLinearMap.mul_apply'] using
        ContinuousLinearMap.intervalIntegral_comp_comm
          (ContinuousLinearMap.mul ℝ _ (M1 u)) hi
    have hint1 : IntervalIntegrable (fun u ↦ M1 u * ∫ v in (0 : ℝ)..u, M2 v)
        MeasureTheory.volume 0 1 := (hM1_cont.mul hP2_cont).intervalIntegrable 0 1
    rw [hcomp1, ← ContinuousLinearMap.intervalIntegral_comp_comm nrTraceIm hint1]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hi2 : IntervalIntegrable M2 MeasureTheory.volume 0 u := hM2_cont.intervalIntegrable 0 u
    have hcomp2 : nrTraceIm (M1 u * ∫ v in (0 : ℝ)..u, M2 v) =
        ∫ v in (0 : ℝ)..u, nrTraceIm (M1 u * M2 v) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
        (ContinuousLinearMap.intervalIntegral_comp_comm
          (nrTraceIm.comp (ContinuousLinearMap.mul ℝ _ (M1 u))) hi2).symm
    rw [hcomp2]
    exact intervalIntegral.integral_congr fun v _ ↦ nrTraceIm_M1_mul_M2 T u v
  have hpoint : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) u →
      nrTraceIm (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v) ≤
        -(T ^ 4 * nrKernel (u - v)) + C_err * T ^ 5 := by
    intro u v hu hv
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := hu
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
    let x := u - v
    have hx0 : 0 ≤ x := sub_nonneg.2 hv.2
    have hx1 : x ≤ 1 := by linarith [hu.2, hv.1]
    let y := T * (1 - x)
    let z := T * x
    have hy_abs : |y| ≤ T := by
      rw [abs_of_nonneg (mul_nonneg hT_pos.le (sub_nonneg.2 hx1))]; nlinarith [hT_pos.le]
    have hz_abs : |z| ≤ T := by
      rw [abs_of_nonneg (mul_nonneg hT_pos.le hx0)]; nlinarith [hT_pos.le]
    have hy1 : |y| ≤ 1 := hy_abs.trans hT_le_one
    have hz1 : |z| ≤ 1 := hz_abs.trans hT_le_one
    let remY := nrE y - nrP3 y
    let remZ := nrE z - nrP3 z
    have hremY_le : ‖remY‖ ≤ C_E4 * T ^ 4 := by
      have h := norm_exp_smul_sub_sum_le y hy1 nrA0 4
      rw [← nrP3_eq_sum y] at h
      exact h.trans (by
        rw [show C_E4 * T ^ 4 = T ^ 4 * ‖nrA0‖ ^ 4 * C_A by dsimp only [C_E4, C_A]; ring]; gcongr)
    have hremZ_le : ‖remZ‖ ≤ C_E4 * T ^ 4 := by
      have h := norm_exp_smul_sub_sum_le z hz1 nrA0 4
      rw [← nrP3_eq_sum z] at h
      exact h.trans (by
        rw [show C_E4 * T ^ 4 = T ^ 4 * ‖nrA0‖ ^ 4 * C_A by dsimp only [C_E4, C_A]; ring]; gcongr)
    have hEz_le : ‖nrE z - 1‖ ≤ C_E1 * T := by
      have h := norm_exp_smul_sub_sum_le z hz1 nrA0 1
      simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
        pow_zero, mul_one, one_smul, pow_one] at h
      exact h.trans (by
        rw [show C_E1 * T = T * ‖nrA0‖ * C_A by dsimp only [C_E1, C_A]; ring]; gcongr)
    have hPy_le : ‖nrP3 y - 1‖ ≤ C_P1 * T := by
      have hsub : nrP3 y - 1 = y • nrA0 + ((y ^ 2 / 2 : ℝ) • nrA0 ^ 2) +
          ((y ^ 3 / 6 : ℝ) • nrA0 ^ 3) := by dsimp only [nrP3]; abel
      rw [hsub]
      calc ‖y • nrA0 + ((y ^ 2 / 2 : ℝ) • nrA0 ^ 2) + ((y ^ 3 / 6 : ℝ) • nrA0 ^ 3)‖
          ≤ ‖y • nrA0‖ + ‖(y ^ 2 / 2 : ℝ) • nrA0 ^ 2‖ + ‖(y ^ 3 / 6 : ℝ) • nrA0 ^ 3‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ |y| * ‖nrA0‖ + (|y| ^ 2 / 2) * ‖nrA0‖ ^ 2 + (|y| ^ 3 / 6) * ‖nrA0‖ ^ 3 := by
            simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
            gcongr <;> exact norm_pow_le' nrA0 (by omega)
        _ ≤ T * ‖nrA0‖ + (T ^ 2 / 2) * ‖nrA0‖ ^ 2 + (T ^ 3 / 6) * ‖nrA0‖ ^ 3 := by gcongr
        _ ≤ T * ‖nrA0‖ + (T / 2) * ‖nrA0‖ ^ 2 + (T / 6) * ‖nrA0‖ ^ 3 := by
            have hT2 : T ^ 2 ≤ T := by nlinarith
            have hT3 : T ^ 3 ≤ T := by nlinarith [pow_nonneg hT_pos.le 2]
            gcongr
        _ = C_P1 * T := by dsimp only [C_P1]; ring
    have hsplit : nrE y * nrB0 u * nrE z * nrB0 v =
        nrP3 y * nrB0 u * nrP3 z * nrB0 v +
          remY * nrB0 u * (nrE z - 1) * nrB0 v +
          (nrP3 y - 1) * nrB0 u * remZ * nrB0 v +
          1 * nrB0 u * remZ * nrB0 v +
          remY * nrB0 u * 1 * nrB0 v := by
      have hEy : nrE y = nrP3 y + remY := (add_sub_cancel _ _).symm
      have hEz : nrE z = nrP3 z + remZ := (add_sub_cancel _ _).symm
      rw [hEy, hEz]; noncomm_ring
    have hkill1 : nrTraceIm (1 * nrB0 u * remZ * nrB0 v) = 0 := by
      rw [nrTraceIm_apply, Matrix.one_mul, Matrix.trace_mul_cycle,
        nrB0_mul_nrB0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_im]
    have hkill2 : nrTraceIm (remY * nrB0 u * 1 * nrB0 v) = 0 := by
      rw [nrTraceIm_apply, Matrix.mul_one, Matrix.mul_assoc remY, nrB0_mul_nrB0,
        Matrix.mul_zero, Matrix.trace_zero, Complex.zero_im]
    have hP3_trace : nrTraceIm (nrP3 y * nrB0 u * nrP3 z * nrB0 v) =
        -(T ^ 4 * nrKernel (u - v)) +
          (y ^ 3 / 6 * (z ^ 3 / 6)) * nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v) := by
      rw [nrTraceIm_nrP3_eq y z u v]
      congr 1
      dsimp only [y, z, nrKernel]
      have h12 : (1 - x) * x ^ 3 - (1 - x) ^ 3 * x = -(x * (1 - x) * (1 - 2 * x)) := by ring
      calc (T * (1 - x) * (T * x) ^ 3 / 6 - (T * (1 - x)) ^ 3 / 6 * (T * x)) *
              ((3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * (u - v)))
          = T ^ 4 * (1 / 6 * ((1 - x) * x ^ 3 - (1 - x) ^ 3 * x)) *
              ((3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * (u - v))) := by ring
        _ = -(T ^ 4 * ((1 / 6 : ℝ) * x * (1 - x) * (1 - 2 * x) *
              ((3 / 2 : ℝ) * Real.sqrt 3 * Real.sin (2 * Real.pi * (u - v))))) := by
            rw [h12]; ring
    have h33_le : |(y ^ 3 / 6 * (z ^ 3 / 6)) * nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v)| ≤
        ‖nrTraceIm‖ * C_B ^ 2 * (‖nrA0‖ ^ 6 / 36) * T ^ 5 := by
      have huB := hnrB0 u hu01
      have hvB := hnrB0 v hv01
      have hA3 := norm_pow_le' nrA0 (by omega : 0 < 3)
      have hnorm : ‖nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v‖ ≤ ‖nrA0‖ ^ 6 * C_B ^ 2 := by
        calc ‖nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v‖
            ≤ ‖nrA0 ^ 3‖ * ‖nrB0 u‖ * ‖nrA0 ^ 3‖ * ‖nrB0 v‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
          _ ≤ ‖nrA0‖ ^ 3 * C_B * ‖nrA0‖ ^ 3 * C_B := by gcongr
          _ = ‖nrA0‖ ^ 6 * C_B ^ 2 := by ring
      have htr_le := (nrTraceIm.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
      have hyz_le : |y ^ 3 / 6 * (z ^ 3 / 6)| ≤ T ^ 5 / 36 := by
        rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have hTy : |y| ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 3
        have hTz : |z| ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz_abs 3
        have hT6 : |y| ^ 3 * |z| ^ 3 ≤ T ^ 6 :=
          (mul_le_mul hTy hTz (by positivity) (by positivity)).trans_eq (by ring)
        have hT65 : T ^ 6 ≤ T ^ 5 :=
          (by ring : T ^ 6 = T ^ 5 * T).symm ▸
            (mul_le_mul_of_nonneg_left hT_le_one (by positivity)).trans_eq (mul_one _)
        linarith [hT6.trans hT65]
      rw [abs_mul]
      exact (mul_le_mul hyz_le htr_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hrem_bd : ∀ (X Y : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) {a b : ℝ},
        ‖X‖ ≤ a → ‖Y‖ ≤ b → 0 ≤ a → 0 ≤ b →
        |nrTraceIm (X * nrB0 u * Y * nrB0 v)| ≤ ‖nrTraceIm‖ * C_B ^ 2 * (a * b) := by
      intro X Y a b hX hY _ _
      have huB := hnrB0 u hu01
      have hvB := hnrB0 v hv01
      have hnorm : ‖X * nrB0 u * Y * nrB0 v‖ ≤ a * b * C_B ^ 2 := by
        calc ‖X * nrB0 u * Y * nrB0 v‖
            ≤ ‖X‖ * ‖nrB0 u‖ * ‖Y‖ * ‖nrB0 v‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
          _ ≤ a * C_B * b * C_B := by gcongr
          _ = a * b * C_B ^ 2 := by ring
      exact (nrTraceIm.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (by ring))
    have hrem1_le : |nrTraceIm (remY * nrB0 u * (nrE z - 1) * nrB0 v)| ≤
        ‖nrTraceIm‖ * C_B ^ 2 * (C_E4 * C_E1) * T ^ 5 :=
      (hrem_bd remY (nrE z - 1) hremY_le hEz_le (by positivity) (by positivity)).trans_eq
        (by ring)
    have hrem2_le : |nrTraceIm ((nrP3 y - 1) * nrB0 u * remZ * nrB0 v)| ≤
        ‖nrTraceIm‖ * C_B ^ 2 * (C_P1 * C_E4) * T ^ 5 :=
      (hrem_bd (nrP3 y - 1) remZ hPy_le hremZ_le (by positivity) (by positivity)).trans_eq
        (by ring)
    rw [hsplit, map_add, map_add, map_add, map_add, hkill1, hkill2, add_zero, add_zero, hP3_trace]
    have htot :
        (y ^ 3 / 6 * (z ^ 3 / 6)) * nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v) +
            nrTraceIm (remY * nrB0 u * (nrE z - 1) * nrB0 v) +
            nrTraceIm ((nrP3 y - 1) * nrB0 u * remZ * nrB0 v) ≤
          |(y ^ 3 / 6 * (z ^ 3 / 6)) * nrTraceIm (nrA0 ^ 3 * nrB0 u * nrA0 ^ 3 * nrB0 v)| +
            |nrTraceIm (remY * nrB0 u * (nrE z - 1) * nrB0 v)| +
            |nrTraceIm ((nrP3 y - 1) * nrB0 u * remZ * nrB0 v)| :=
      add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
    have hC_sum :
        ‖nrTraceIm‖ * C_B ^ 2 * (‖nrA0‖ ^ 6 / 36) * T ^ 5 +
            ‖nrTraceIm‖ * C_B ^ 2 * (C_E4 * C_E1) * T ^ 5 +
            ‖nrTraceIm‖ * C_B ^ 2 * (C_P1 * C_E4) * T ^ 5 = C_err * T ^ 5 := by
      dsimp only [C_err]; ring
    linarith [htot, h33_le, hrem1_le, hrem2_le, hC_sum]
  have hint_prod : IntervalIntegrable
      (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u,
        nrTraceIm (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v))
      MeasureTheory.volume 0 1 := by
    have hcomp : (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u,
        nrTraceIm (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v)) =
        fun u ↦ nrTraceIm (M1 u * ∫ v in (0 : ℝ)..u, M2 v) := funext fun u ↦ by
      have hi : IntervalIntegrable M2 MeasureTheory.volume 0 u := hM2_cont.intervalIntegrable 0 u
      have hcomm : nrTraceIm (M1 u * ∫ v in (0 : ℝ)..u, M2 v) =
          ∫ v in (0 : ℝ)..u, nrTraceIm (M1 u * M2 v) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
          (ContinuousLinearMap.intervalIntegral_comp_comm
            (nrTraceIm.comp (ContinuousLinearMap.mul ℝ _ (M1 u))) hi).symm
      rw [hcomm]
      exact intervalIntegral.integral_congr fun v _ ↦ (nrTraceIm_M1_mul_M2 T u v).symm
    rw [hcomp]
    exact (nrTraceIm.continuous.comp (hM1_cont.mul hP2_cont)).intervalIntegrable 0 1
  obtain ⟨hint_kern, hrhs⟩ := nrKernel_outer_integrable_and_eq T C_err
  have houter_le :
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u,
        nrTraceIm (nrE (T * (1 - (u - v))) * nrB0 u * nrE (T * (u - v)) * nrB0 v)) ≤
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, -(T ^ 4 * nrKernel (u - v)) + C_err * T ^ 5 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_prod hint_kern fun u hu ↦ ?_
    refine intervalIntegral.integral_mono_on hu.1 ?_ ?_ fun v hv ↦ hpoint u v hu hv
    · exact (nrTraceIm.continuous.comp <|
        (((continuous_nrE.comp (continuous_const.mul (continuous_const.sub
          (continuous_const.sub continuous_id)))).mul continuous_const).mul
          (continuous_nrE.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          continuous_nrB0).intervalIntegrable 0 u
    · exact (((continuous_nrKernel.comp (continuous_const.sub continuous_id)).const_mul
        (T ^ 4)).neg.add continuous_const).intervalIntegrable 0 u
  rw [htr_eq]
  have hneg : T ^ 4 * (-I0 + C_err * T / 2) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hT_pos 4) (by linarith)
  exact mul_neg_of_pos_of_neg (pow_pos hT_pos 2) (houter_le.trans_lt (hrhs ▸ hneg))

/-- **Spectral non-reciprocity (`blochMonodromy` at `Q*` vs `Q`)**: for the positive, continuous,
progressively covariant modulated chain `(nonRecipMass, nonRecipStiff ε ν)` (`Z = 3`), there exist
modulation amplitude `ε ∈ (0, 1)` and frequency `ν > 0` such that the Floquet characteristic
polynomials at `Q = Complex.I` and `starRingEnd ℂ Complex.I` are distinct over `T = 2π / ν`. -/
theorem blochMonodromy_nonReciprocal_charpoly :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ν : ℝ, 0 < ν ∧
      let m := nonRecipMass
      let k := nonRecipStiff ε ν
      let T := 2 * Real.pi / ν
      Continuous m ∧ Continuous k ∧ (∀ t i, 0 < m t i) ∧ (∀ t i, 0 < k t i) ∧
        Function.Periodic m T ∧ Function.Periodic k T ∧
        IsProgCovariant m (T / 3) ∧ IsProgCovariant k (T / 3) ∧
        (blochMonodromy 3 (starRingEnd ℂ Complex.I) m k T).charpoly ≠
          (blochMonodromy 3 Complex.I m k T).charpoly := by
  obtain ⟨T, hT_pos, hPhi2_neg⟩ := exists_nrPhi2_trace_im_neg
  let ν : ℝ := 2 * Real.pi / T
  have hν_pos : 0 < ν := div_pos (by positivity) hT_pos
  have hT_eq : 2 * Real.pi / ν = T := by
    dsimp only [ν]; field_simp [hT_pos.ne', Real.pi_ne_zero]
  let Phi : ℝ → ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    fun ε t ↦ blochChainFund 3 Complex.I nonRecipMass (nonRecipStiff ε ν) t
  have hPhi_cont : Continuous (fun p : ℝ × ℝ ↦ Phi p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ blochChainMatrix 3 Complex.I (nonRecipMass p.2)
        (nonRecipStiff p.1 ν p.2)) =
        fun p : ℝ × ℝ ↦ nrA0 + p.1 • nrB0 (p.2 / T) := by
      ext ⟨ε, t⟩ i j
      have hν_eq : ν = 2 * Real.pi / T := rfl
      rw [hν_eq, blochChainMatrix_nonRecip_eq ε T hT_pos.ne' t]
    have hcont_un : Continuous (Function.uncurry
        fun ε t ↦ blochChainMatrix 3 Complex.I (nonRecipMass t) (nonRecipStiff ε ν t)) := by
      change Continuous (fun p : ℝ × ℝ ↦
        blochChainMatrix 3 Complex.I (nonRecipMass p.2) (nonRecipStiff p.1 ν p.2))
      rw [heq]
      exact continuous_const.add (continuous_fst.smul (continuous_nrB0.comp
        (continuous_snd.div_const T)))
    have hcon := TauCeti.continuous_parametric_dysonSeriesLeft hcont_un
    simpa only [Phi, blochChainFund_def] using hcon
  have hPhi_bdd : ∃ M_P : ℝ, 0 ≤ M_P ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T, ‖Phi p.1 p.2‖ ≤ M_P := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hPhi_cont.norm.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  rcases hPhi_bdd with ⟨M_P, _, hPhi_le⟩
  have hE_bdd : ∃ M_E : ℝ, 0 ≤ M_E ∧ ∀ x ∈ Set.Icc (0 : ℝ) T, ‖nrE x‖ ≤ M_E := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image continuous_nrE.norm.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  rcases hE_bdd with ⟨M_E, _, hE_le⟩
  have hB_bdd : ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ‖nrB0 (t / T)‖ ≤ M_B := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (continuous_nrB0.comp (continuous_id.div_const T)).norm.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  rcases hB_bdd with ⟨M_B, _, hB_le⟩
  let Phi1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    ∫ s in (0 : ℝ)..T, nrE (T - s) * nrB0 (s / T) * nrE s
  let Phi2 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    ∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s,
      nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r
  have hPhi2_tr : nrTraceIm Phi2 < 0 := hPhi2_neg
  let M_R : ℝ := T * (M_E * M_B * M_P)
  let C_tr : ℝ := ‖nrTraceIm‖ * (T ^ 2 * (M_E ^ 2 * M_B ^ 2 * M_R))
  have hC_tr_nn : 0 ≤ C_tr := by positivity
  let ε : ℝ := min (1 / 2) ((-nrTraceIm Phi2) / (2 * (C_tr + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (neg_pos.2 hPhi2_tr) (by linarith))
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le_one : ε ≤ 1 := hε_lt_one.le
  have hε_abs : |ε| < 1 := by rwa [abs_of_pos hε_pos]
  refine ⟨ε, ⟨hε_pos, hε_lt_one⟩, ν, hν_pos, ?_⟩
  have hkcov : IsProgCovariant (nonRecipStiff ε ν) (2 * Real.pi / ν / 3) := by
    rw [div_div]; exact isProgCovariant_nonRecipStiff ε hν_pos.ne'
  refine ⟨continuous_nonRecipMass, continuous_nonRecipStiff ε ν, nonRecipMass_pos,
    nonRecipStiff_pos hε_abs ν, periodic_nonRecipMass _, periodic_nonRecipStiff ε hν_pos.ne',
    isProgCovariant_nonRecipMass _, hkcov, ?_⟩
  rw [hT_eq]
  have hp_cont : Continuous (fun _ : ℝ ↦ nrA0) := continuous_const
  have hq_cont : Continuous (fun t : ℝ ↦ nrA0 + ε • nrB0 (t / T)) :=
    continuous_const.add
      ((continuous_const (y := ε)).smul (continuous_nrB0.comp (continuous_id.div_const T)))
  have hPhi_eq : ∀ t : ℝ, Phi ε t = TauCeti.dysonSeriesLeft (fun s ↦ nrA0 + ε • nrB0 (s / T)) t :=
    fun t ↦ by
      have hp : (fun s ↦ blochChainMatrix 3 Complex.I (nonRecipMass s)
          (nonRecipStiff ε ν s)) = fun s ↦ nrA0 + ε • nrB0 (s / T) := funext fun s ↦ by
        have hν_eq : ν = 2 * Real.pi / T := rfl
        rw [hν_eq]
        exact blochChainMatrix_nonRecip_eq ε T hT_pos.ne' s
      dsimp only [Phi]
      rw [blochChainFund_def, hp]
  have hlin_prop : ∀ t s : ℝ, TauCeti.linearPropagator (fun _ : ℝ ↦ nrA0) t s = nrE (t - s) :=
    fun t s ↦ TauCeti.linearPropagator_const nrA0 t s
  have hsub : ∀ t : ℝ, Phi ε t - nrE t =
      ε • ∫ s in (0 : ℝ)..t, nrE (t - s) * nrB0 (s / T) * Phi ε s := fun t ↦ by
    have hd := TauCeti.dysonSeriesLeft_sub_dysonSeriesLeft hp_cont hq_cont t
    rw [← hPhi_eq t, show TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ nrA0) t = nrE t from
      TauCeti.dysonSeriesLeft_const nrA0 t] at hd
    rw [hd]
    simp_rw [hlin_prop, add_sub_cancel_left, ← hPhi_eq, Matrix.mul_smul, Matrix.smul_mul]
    rw [intervalIntegral.integral_smul]
  have hdiff_le : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Phi ε t - nrE t‖ ≤ M_R * ε := fun t ht ↦ by
    rw [hsub t, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm ε]
    refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
    have hnorm : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖nrE (t - s) * nrB0 (s / T) * Phi ε s‖ ≤
        M_E * M_B * M_P := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      have hts : t - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := hE_le (t - s) hts
      have h2 := hB_le s hsT
      have h3 := hPhi_le (ε, s) ⟨⟨hε_pos.le, hε_le_one⟩, hsT⟩
      calc ‖nrE (t - s) * nrB0 (s / T) * Phi ε s‖
          ≤ ‖nrE (t - s)‖ * ‖nrB0 (s / T)‖ * ‖Phi ε s‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M_E * M_B * M_P := by gcongr
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      fun s hs ↦ hnorm s (by
        rw [Set.uIoc_of_le ht.1] at hs
        exact (Set.uIcc_of_le ht.1).symm ▸ Set.Ioc_subset_Icc_self hs)
    rw [sub_zero, abs_of_nonneg ht.1] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by
      dsimp only [M_R]; ring))
  let R3 := Phi ε T - nrE T - ε • Phi1 - ε ^ 2 • Phi2
  have hR3_eq : R3 = ε ^ 2 • ∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s,
      nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * (Phi ε r - nrE r) := by
    have hB_cont : Continuous (fun s : ℝ ↦ nrB0 (s / T)) :=
      continuous_nrB0.comp (continuous_id.div_const T)
    have hPhi_s_cont : Continuous (fun s : ℝ ↦ Phi ε s) :=
      hPhi_cont.comp (continuous_const.prodMk continuous_id)
    have h1_cont : Continuous (fun s : ℝ ↦ nrE (T - s) * nrB0 (s / T) * nrE s) :=
      ((continuous_nrE.comp (continuous_const.sub continuous_id)).mul hB_cont).mul continuous_nrE
    have hstep1 : Phi ε T - nrE T - ε • Phi1 =
        ε • ∫ s in (0 : ℝ)..T, nrE (T - s) * nrB0 (s / T) * (Phi ε s - nrE s) := by
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ nrE (T - s) * nrB0 (s / T) * Phi ε s)
          MeasureTheory.volume 0 T :=
        (((continuous_nrE.comp (continuous_const.sub continuous_id)).mul hB_cont).mul
          hPhi_s_cont).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ nrE (T - s) * nrB0 (s / T) * nrE s)
          MeasureTheory.volume 0 T := h1_cont.intervalIntegrable 0 T
      rw [hsub T, ← smul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_; noncomm_ring
    have hstep2 : ∀ s : ℝ, nrE (T - s) * nrB0 (s / T) * (Phi ε s - nrE s) =
        ε • ∫ r in (0 : ℝ)..s,
          nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * Phi ε r := fun s ↦ by
      rw [hsub s, Matrix.mul_smul]
      congr 1
      have hi : IntervalIntegrable (fun r : ℝ ↦ nrE (s - r) * nrB0 (r / T) * Phi ε r)
          MeasureTheory.volume 0 s :=
        (((continuous_nrE.comp (continuous_const.sub continuous_id)).mul hB_cont).mul
          hPhi_s_cont).intervalIntegrable 0 s
      have hcomm : nrE (T - s) * nrB0 (s / T) *
            ∫ r in (0 : ℝ)..s, nrE (s - r) * nrB0 (r / T) * Phi ε r =
          ∫ r in (0 : ℝ)..s,
            (nrE (T - s) * nrB0 (s / T)) * (nrE (s - r) * nrB0 (r / T) * Phi ε r) := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          (ContinuousLinearMap.intervalIntegral_comp_comm
            (ContinuousLinearMap.mul ℝ _ (nrE (T - s) * nrB0 (s / T))) hi).symm
      rw [hcomm]
      exact intervalIntegral.integral_congr fun r _ ↦ by simp [Matrix.mul_assoc]
    have hinner_diff : ∀ s : ℝ, (∫ r in (0 : ℝ)..s,
          nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * Phi ε r) -
        (∫ r in (0 : ℝ)..s,
          nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r) =
        ∫ r in (0 : ℝ)..s,
          nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * (Phi ε r - nrE r) := fun s ↦ by
      have hi1 : IntervalIntegrable
          (fun r : ℝ ↦ nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * Phi ε r)
          MeasureTheory.volume 0 s :=
        ((((continuous_const (y := nrE (T - s) * nrB0 (s / T))).mul
          (continuous_nrE.comp (continuous_const.sub continuous_id))).mul hB_cont).mul
          hPhi_s_cont).intervalIntegrable 0 s
      have hi2 : IntervalIntegrable
          (fun r : ℝ ↦ nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * nrE r)
          MeasureTheory.volume 0 s :=
        ((((continuous_const (y := nrE (T - s) * nrB0 (s / T))).mul
          (continuous_nrE.comp (continuous_const.sub continuous_id))).mul hB_cont).mul
          continuous_nrE).intervalIntegrable 0 s
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_; noncomm_ring
    dsimp only [R3]
    rw [hstep1]
    simp_rw [hstep2, intervalIntegral.integral_smul, smul_smul, ← sq]
    rw [← smul_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_nrDouble T hPhi_s_cont) (intervalIntegrable_nrDouble T continuous_nrE)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ hinner_diff s
  have hR3_le : |nrTraceIm R3| ≤ C_tr * ε ^ 3 := by
    rw [hR3_eq, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hnorm : ‖∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s,
        nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * (Phi ε r - nrE r)‖ ≤
        T ^ 2 * (M_E ^ 2 * M_B ^ 2 * M_R) * ε := by
      have houter : ∀ s ∈ Set.Ioc (0 : ℝ) T, ‖∫ r in (0 : ℝ)..s,
          nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * (Phi ε r - nrE r)‖ ≤
          T * (M_E ^ 2 * M_B ^ 2 * (M_R * ε)) := fun s hs ↦ by
        have hsT : s ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self hs
        have hts : T - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hsT.2], by linarith [hsT.1]⟩
        have hinner : ∀ r ∈ Set.Ioc (0 : ℝ) s,
            ‖nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * (Phi ε r - nrE r)‖ ≤
            M_E ^ 2 * M_B ^ 2 * (M_R * ε) := fun r hr ↦ by
          have hrT : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans hsT.2⟩
          have hsr : s - r ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hr.2], by linarith [hr.1, hsT.2]⟩
          have h1 := hE_le (T - s) hts
          have h2 := hB_le s hsT
          have h3 := hE_le (s - r) hsr
          have h4 := hB_le r hrT
          have h5 := hdiff_le r hrT
          calc ‖nrE (T - s) * nrB0 (s / T) * nrE (s - r) * nrB0 (r / T) * (Phi ε r - nrE r)‖
              ≤ ‖nrE (T - s)‖ * ‖nrB0 (s / T)‖ * ‖nrE (s - r)‖ * ‖nrB0 (r / T)‖ *
                  ‖Phi ε r - nrE r‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                      (norm_mul_le _ _) (norm_nonneg _)))
                    (norm_nonneg _)))
                  (norm_nonneg _))
            _ ≤ M_E * M_B * M_E * M_B * (M_R * ε) := by gcongr
            _ = M_E ^ 2 * M_B ^ 2 * (M_R * ε) := by ring
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
          hinner r (by rwa [Set.uIoc_of_le hsT.1] at hr)
        rw [sub_zero, abs_of_nonneg hsT.1] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left hsT.2 (by positivity)).trans_eq (mul_comm _ _))
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        houter s (by rwa [Set.uIoc_of_le hT_pos.le] at hs)
      rw [sub_zero, abs_of_nonneg hT_pos.le] at hbd
      exact hbd.trans_eq (by ring)
    have htr := (nrTraceIm.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    calc ε ^ 2 * |nrTraceIm _|
        ≤ ε ^ 2 * (‖nrTraceIm‖ * (T ^ 2 * (M_E ^ 2 * M_B ^ 2 * M_R) * ε)) :=
          mul_le_mul_of_nonneg_left htr (sq_nonneg ε)
      _ = C_tr * ε ^ 3 := by dsimp only [C_tr]; ring
  have hE0_im : nrTraceIm (nrE T) = 0 := by
    rw [nrTraceIm_apply]; dsimp only [nrE]; rw [nrA0]
    simpa [blochMonodromy_const] using
      trace_blochMonodromy_const_im 3 Complex.I (fun _ ↦ 1) (fun _ ↦ 1) T
  have hPhi1_tr : Phi1.trace = 0 := by
    have hE_comm : ∀ s : ℝ, nrE s * nrE (T - s) = nrE T := fun s ↦ by
      rw [nrE_add]; congr 1; ring
    let Ltr : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →L[ℝ] ℂ :=
      ({ toFun := fun M ↦ (M * nrE T).trace
         map_add' := fun A B ↦ by rw [Matrix.add_mul, Matrix.trace_add]
         map_smul' := fun r A ↦ by simp [Matrix.trace_smul, Complex.real_smul] } :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
    let LB : (Fin 3 → ℂ) →L[ℝ] Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
      ({ toFun := fun w ↦ Matrix.fromBlocks 0 0
           (-((blochCompatMatrix 3 Complex.I)ᴴ * Matrix.diagonal w *
             blochCompatMatrix 3 Complex.I)) 0
         map_add' := fun w₁ w₂ ↦ by
           have hd : Matrix.diagonal (w₁ + w₂) = Matrix.diagonal w₁ + Matrix.diagonal w₂ := by
             ext i j; by_cases hij : i = j <;> simp [hij]
           rw [hd, Matrix.mul_add, Matrix.add_mul, neg_add, Matrix.fromBlocks_add]
           simp
         map_smul' := fun r w ↦ by
           have hd : Matrix.diagonal (r • w) = (r : ℂ) • Matrix.diagonal w := by
             ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
           rw [hd, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
           ext i j; rcases i with i | i <;> rcases j with j | j <;>
             simp [Complex.real_smul] } :
        (Fin 3 → ℂ) →ₗ[ℝ] Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ).toContinuousLinearMap
    have hB_cont : Continuous (fun s : ℝ ↦ nrB0 (s / T)) :=
      continuous_nrB0.comp (continuous_id.div_const T)
    have hPhi1_cont : Continuous (fun s : ℝ ↦ nrE (T - s) * nrB0 (s / T) * nrE s) :=
      ((continuous_nrE.comp (continuous_const.sub continuous_id)).mul hB_cont).mul continuous_nrE
    have htr1 : Phi1.trace = Ltr (∫ s in (0 : ℝ)..T, nrB0 (s / T)) := by
      let trCLM : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →L[ℝ] ℂ :=
        ({ toFun := Matrix.trace
           map_add' := Matrix.trace_add
           map_smul' := fun r M ↦ by simp [Complex.real_smul] } :
          _ →ₗ[ℝ] ℂ).toContinuousLinearMap
      rw [show Phi1.trace = trCLM Phi1 from rfl,
        ← ContinuousLinearMap.intervalIntegral_comp_comm trCLM (hPhi1_cont.intervalIntegrable 0 T),
        ← ContinuousLinearMap.intervalIntegral_comp_comm Ltr (hB_cont.intervalIntegrable 0 T)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change (nrE (T - s) * nrB0 (s / T) * nrE s).trace = (nrB0 (s / T) * nrE T).trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE_comm s, Matrix.trace_mul_comm]
    have hcos_int : ∫ s in (0 : ℝ)..T,
        (fun n : Fin 3 ↦ (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℂ)) =
        0 := by
      have hcoord : ∀ n : Fin 3, ∫ s in (0 : ℝ)..T,
          Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) = 0 := fun n ↦ by
        let θ : ℝ := 2 * Real.pi / 3 * (n : ℕ)
        let F : ℝ → ℝ := fun s ↦ -(T / (2 * Real.pi)) * Real.sin (θ - 2 * Real.pi * (s / T))
        have hF : ∀ s : ℝ, HasDerivAt F (Real.cos (θ - 2 * Real.pi * (s / T))) s := fun s ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ θ - 2 * Real.pi * (x / T)) (-(2 * Real.pi / T)) s :=
            ((hasDerivAt_const s θ).fun_sub
              (((hasDerivAt_id s).div_const T).const_mul (2 * Real.pi))).congr_deriv (by ring)
          refine (hlin.sin.const_mul (-(T / (2 * Real.pi)))).congr_deriv ?_
          field_simp [hT_pos.ne', Real.pi_ne_zero]
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
          ((Real.continuous_cos.comp (continuous_const.sub
            (continuous_const.mul (continuous_id.div_const T)))).intervalIntegrable 0 T)
        rw [hFTC]
        dsimp only [F]
        rw [div_self hT_pos.ne', mul_one, Real.sin_sub_two_pi, zero_div, mul_zero,
          sub_zero, sub_self]
      have hint_w : IntervalIntegrable (fun s : ℝ ↦ fun n : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℂ))
          MeasureTheory.volume 0 T :=
        (continuous_pi fun n ↦ Complex.continuous_ofReal.comp <| Real.continuous_cos.comp <|
          continuous_const.sub
            (continuous_const.mul (continuous_id.div_const T))).intervalIntegrable 0 T
      ext n
      let ev : (Fin 3 → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) n
      have hev := ContinuousLinearMap.intervalIntegral_comp_comm ev hint_w
      change (∫ s in (0 : ℝ)..T,
        (fun k : Fin 3 ↦ (Real.cos (2 * Real.pi / 3 * (k : ℕ) - 2 * Real.pi * (s / T)) : ℂ))) n =
        0
      rw [show (∫ s in (0 : ℝ)..T, (fun k : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (k : ℕ) - 2 * Real.pi * (s / T)) : ℂ))) n =
        ev (∫ s in (0 : ℝ)..T, fun k : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (k : ℕ) - 2 * Real.pi * (s / T)) : ℂ)) from rfl, ← hev]
      have hofR : (∫ s in (0 : ℝ)..T,
          (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℂ)) =
          ((∫ s in (0 : ℝ)..T,
            Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℝ) : ℂ) := by
        have hint_r : IntervalIntegrable
            (fun s : ℝ ↦ Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)))
            MeasureTheory.volume 0 T :=
          (Real.continuous_cos.comp (continuous_const.sub
            (continuous_const.mul (continuous_id.div_const T)))).intervalIntegrable 0 T
        exact ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM hint_r
      rw [show (fun s : ℝ ↦ ev (fun k : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (k : ℕ) - 2 * Real.pi * (s / T)) : ℂ))) =
        fun s : ℝ ↦ (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℂ) from rfl,
        hofR, hcoord n, Complex.ofReal_zero]
    have hB_int_zero : ∫ s in (0 : ℝ)..T, nrB0 (s / T) = 0 := by
      have hint_w : IntervalIntegrable (fun s : ℝ ↦ fun n : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℂ))
          MeasureTheory.volume 0 T :=
        (continuous_pi fun n ↦ Complex.continuous_ofReal.comp <| Real.continuous_cos.comp <|
          continuous_const.sub
            (continuous_const.mul (continuous_id.div_const T))).intervalIntegrable 0 T
      have hB_eq : (fun s : ℝ ↦ nrB0 (s / T)) = fun s ↦ LB (fun n : Fin 3 ↦
          (Real.cos (2 * Real.pi / 3 * (n : ℕ) - 2 * Real.pi * (s / T)) : ℂ)) := rfl
      rw [hB_eq, ContinuousLinearMap.intervalIntegral_comp_comm LB hint_w, hcos_int, map_zero]
    rw [htr1, hB_int_zero, map_zero]
  have hPhi1_im : nrTraceIm Phi1 = 0 := by rw [nrTraceIm_apply, hPhi1_tr, Complex.zero_im]
  have hPhi_split : Phi ε T = nrE T + ε • Phi1 + ε ^ 2 • Phi2 + R3 := by
    dsimp only [R3]; abel
  have him_neg : (Phi ε T).trace.im < 0 := by
    have htr_im : nrTraceIm (Phi ε T) = ε ^ 2 * nrTraceIm Phi2 + nrTraceIm R3 := by
      rw [hPhi_split, map_add, map_add, map_add, map_smul, map_smul, hE0_im, hPhi1_im,
        smul_zero, add_zero, zero_add, smul_eq_mul]
    have hlt : C_tr * ε < -nrTraceIm Phi2 := by
      have h1 : ε ≤ (-nrTraceIm Phi2) / (2 * (C_tr + 1)) := min_le_right _ _
      have h2 : C_tr * ε ≤ C_tr * ((-nrTraceIm Phi2) / (2 * (C_tr + 1))) :=
        mul_le_mul_of_nonneg_left h1 hC_tr_nn
      have h3 : C_tr / (2 * (C_tr + 1)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have h4 : (C_tr / (2 * (C_tr + 1))) * (-nrTraceIm Phi2) < -nrTraceIm Phi2 :=
        mul_lt_of_lt_one_left (neg_pos.2 hPhi2_tr) h3
      linarith [show C_tr * ((-nrTraceIm Phi2) / (2 * (C_tr + 1))) =
        (C_tr / (2 * (C_tr + 1))) * (-nrTraceIm Phi2) by ring]
    have him_le : nrTraceIm (Phi ε T) ≤ ε ^ 2 * (nrTraceIm Phi2 + C_tr * ε) := by
      rw [htr_im]
      have hR : nrTraceIm R3 ≤ C_tr * ε ^ 3 := (le_abs_self _).trans hR3_le
      linarith [show C_tr * ε ^ 3 = ε ^ 2 * (C_tr * ε) by ring]
    have hneg_prod : ε ^ 2 * (nrTraceIm Phi2 + C_tr * ε) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hε_pos 2) (by linarith)
    exact him_le.trans_lt hneg_prod
  have hconj : blochMonodromy 3 (starRingEnd ℂ Complex.I) nonRecipMass (nonRecipStiff ε ν) T =
      (blochMonodromy 3 Complex.I nonRecipMass (nonRecipStiff ε ν) T).map (starRingEnd ℂ) := by
    rw [blochMonodromy_def, blochMonodromy_def]
    exact blochChainFund_conj 3 Complex.I continuous_nonRecipMass (continuous_nonRecipStiff ε ν)
      nonRecipMass_ne_zero T
  have him_bm :
      (blochMonodromy 3 Complex.I nonRecipMass (nonRecipStiff ε ν) T).trace.im ≠ 0 := by
    rw [blochMonodromy_def]; exact him_neg.ne
  rw [hconj]
  exact charpoly_ne_of_trace_im_ne_zero him_bm

end NonReciprocity

end

end Papers.arxiv_2211_06294
