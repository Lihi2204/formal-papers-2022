module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.MainTheorems
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

This module constructs concrete, non-diagonal, non-commuting intended-domain matrices and
quantum-state inputs that jointly inhabit all hypotheses of every major definition and theorem in
this formalization of Jin–Liu–Yu (`arXiv:2212.13969`):

## Main definitions

* `Papers.arxiv_2212_13969.laplacian4`: the `4 × 4` (`m = 2`) discrete 1D periodic Laplacian
  on the 4-cycle (non-diagonal, `3`-sparse, max-norm `2`, positive semidefinite with unique
  ground state `|++⟩` at eigenvalue `0` and spectral gap `Δ = 2`).
* `Papers.arxiv_2212_13969.diagBit0`: the `4 × 4` rank-1 projector `|00⟩⟨00|`, which does not
  commute with `laplacian4`.
* `Papers.arxiv_2212_13969.noncommutingA4`: the non-Hermitian, non-commuting operator
  `A = laplacian4 + i · diagBit0`.

## Main results

* `Papers.arxiv_2212_13969.witness_lemma_hamiltonian_simulation`: joint non-vacuity witness for
  Definition 1 (`SparseAccess`) and Lemma 2 (`lemma_hamiltonian_simulation`) on `laplacian4`.
* `Papers.arxiv_2212_13969.witness_theorem_heat_equation`: joint non-vacuity witness for
  Theorem 3 (`theorem_heat_equation`) on `laplacian4` with non-eigenstate input `|00⟩`.
* `Papers.arxiv_2212_13969.witness_gibbs_state_laplacian4`: joint non-vacuity witness for
  Section 3.1 Gibbs-state recovery (`gibbs_state_partialTrace_eq`) on `laplacian4` at `β = 1`.
* `Papers.arxiv_2212_13969.witness_continuous_recovery_noncommuting`: joint non-vacuity witness
  for continuous non-commuting recovery (`schrodingerisation_exact_recovery_matrix`) on
  `noncommutingA4`.
* `Papers.arxiv_2212_13969.witness_theorem_general_formulation`: joint non-vacuity witness for
  Theorem 4 (`theorem_general_formulation`) on `noncommutingA4` (`d = 2, r = 1, ℓ = 7, q = 13`).
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Concrete 4-Site Periodic Discrete Laplacian (`m = 2`) -/

/-- The `4 × 4` (`2`-qubit) discrete 1D periodic Laplacian on a 4-cycle: diagonal entries `2`,
nearest-neighbor entries `-1` (`(bitstringToNat i + bitstringToNat j) % 2 = 1`), and opposite
entries `0`. -/
def laplacian4 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun i j ↦
    if i = j then 2
    else if (bitstringToNat i + bitstringToNat j) % 2 = 1 then -1
    else 0

/-- Rank-1 Hermitian projector `|00⟩⟨00|` on `2` qubits, non-commuting with `laplacian4`. -/
def diagBit0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.diagonal fun i : Fin 2 → Bool ↦ if i = zeroBits 2 then (1 : ℂ) else 0

/-- Non-Hermitian, non-commuting `4 × 4` operator `A = laplacian4 + i · diagBit0`. -/
noncomputable def noncommutingA4 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  laplacian4 + Complex.I • diagBit0

private def b0 : Fin 2 → Bool := fun _ ↦ false
private def b1 : Fin 2 → Bool := fun k ↦ decide (k.val = 0)
private def b2 : Fin 2 → Bool := fun k ↦ decide (k.val = 1)
private def b3 : Fin 2 → Bool := fun _ ↦ true

private theorem bitstringToNat_b0 : bitstringToNat b0 = 0 := by
  rw [bitstringToNat_apply, Fin.sum_univ_two]; rfl

private theorem bitstringToNat_b1 : bitstringToNat b1 = 1 := by
  rw [bitstringToNat_apply, Fin.sum_univ_two]; rfl

private theorem bitstringToNat_b2 : bitstringToNat b2 = 2 := by
  rw [bitstringToNat_apply, Fin.sum_univ_two]; rfl

private theorem bitstringToNat_b3 : bitstringToNat b3 = 3 := by
  rw [bitstringToNat_apply, Fin.sum_univ_two]; rfl

private theorem b0_ne_b1 : b0 ≠ b1 := fun h ↦ by have := congrFun h 0; simp [b0, b1] at this
private theorem b0_ne_b2 : b0 ≠ b2 := fun h ↦ by have := congrFun h 1; simp [b0, b2] at this
private theorem b0_ne_b3 : b0 ≠ b3 := fun h ↦ by have := congrFun h 0; simp [b0, b3] at this
private theorem b1_ne_b2 : b1 ≠ b2 := fun h ↦ by have := congrFun h 0; simp [b1, b2] at this
private theorem b1_ne_b3 : b1 ≠ b3 := fun h ↦ by have := congrFun h 1; simp [b1, b3] at this
private theorem b2_ne_b3 : b2 ≠ b3 := fun h ↦ by have := congrFun h 0; simp [b2, b3] at this

private theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ x : Fin 2 → Bool, f x = f b0 + f b1 + f b2 + f b3 := by
  have heq : (Finset.univ : Finset (Fin 2 → Bool)) = {b0, b1, b2, b3} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : x 0 <;> cases h1 : x 1
    · left; ext k; fin_cases k <;> simp [b0, h0, h1]
    · right; right; left; ext k; fin_cases k <;> simp [b2, h0, h1]
    · right; left; ext k; fin_cases k <;> simp [b1, h0, h1]
    · right; right; right; ext k; fin_cases k <;> simp [b3, h0, h1]
  rw [heq, Finset.sum_insert (by simp [b0_ne_b1, b0_ne_b2, b0_ne_b3]),
    Finset.sum_insert (by simp [b1_ne_b2, b1_ne_b3]), Finset.sum_insert (by simp [b2_ne_b3]),
    Finset.sum_singleton]
  abel

theorem laplacian4_isHermitian : laplacian4.IsHermitian := by
  ext i j
  simp only [laplacian4, Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, Nat.add_comm]
    split_ifs <;> simp

theorem laplacian4_nonDiagonal : ∃ i j : Fin 2 → Bool, i ≠ j ∧ laplacian4 i j ≠ 0 :=
  ⟨b0, b1, b0_ne_b1, by simp [laplacian4, b0_ne_b1, bitstringToNat_b0, bitstringToNat_b1]⟩

theorem laplacian4_posSemidef : laplacian4.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨laplacian4_isHermitian, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ laplacian4.mulVec x =
      star (x b0 - x b1) * (x b0 - x b1) + star (x b1 - x b2) * (x b1 - x b2) +
      star (x b2 - x b3) * (x b2 - x b3) + star (x b3 - x b0) * (x b3 - x b0) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [sum_fin2_bool]
    simp_rw [sum_fin2_bool]
    simp only [laplacian4, bitstringToNat_b0, bitstringToNat_b1, bitstringToNat_b2,
      bitstringToNat_b3, b0_ne_b1, b0_ne_b2, b0_ne_b3, b1_ne_b2, b1_ne_b3, b2_ne_b3,
      b0_ne_b1.symm, b0_ne_b2.symm, b0_ne_b3.symm, b1_ne_b2.symm, b1_ne_b3.symm, b2_ne_b3.symm,
      ↓reduceIte, star_sub]
    norm_num
    ring
  rw [hquad]
  have hnn : ∀ z : ℂ, 0 ≤ star z * z := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp [Complex.le_def, Complex.normSq_nonneg]
  exact add_nonneg (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)

theorem laplacian4_sparsity_le : matrixSparsity laplacian4 ≤ 3 := by
  classical
  rw [matrixSparsity_le_iff]
  intro i
  let opp : Fin 2 → Bool := fun k ↦ if k.val = 1 then !(i k) else i k
  have hopp_ne : opp ≠ i := fun h ↦ by
    have := congrFun h 1
    simp [opp] at this
  have hpar : (bitstringToNat i + bitstringToNat opp) % 2 = 0 := by
    rw [bitstringToNat_apply, bitstringToNat_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [opp, Fin.val_zero, Fin.val_one, zero_ne_one, ↓reduceIte, pow_zero, pow_one]
    cases i 0 <;> cases i 1 <;> decide
  have hopp_zero : laplacian4 i opp = 0 := by
    simp [laplacian4, Ne.symm hopp_ne, hpar]
  have hsub : ∀ j, laplacian4 i j ≠ 0 → j ∈ Finset.univ.erase opp := fun j hne ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hne (by rwa [heq]), Finset.mem_univ j⟩
  calc rowSparsity laplacian4 i
      ≤ (Finset.univ.erase opp).card := rowSparsity_le_of_subset laplacian4 i _ hsub
    _ = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ opp), Finset.card_univ]
        simp

theorem laplacian4_maxNorm_le : maxNorm laplacian4 ≤ 2 := by
  rw [maxNorm_le_iff (by norm_num)]
  intro i j
  dsimp only [laplacian4]
  split_ifs <;> norm_num

theorem diagBit0_isHermitian : diagBit0.IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagBit0, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [diagBit0, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

theorem noncommutingA4_noncommuting : laplacian4 * diagBit0 ≠ diagBit0 * laplacian4 := by
  intro h
  have h10 := congrFun (congrFun h b1) b0
  have hne01 : b0 ≠ b1 := fun h ↦ by have := congrFun h 0; simp [b0, b1] at this
  have hne02 : b0 ≠ b2 := fun h ↦ by have := congrFun h 1; simp [b0, b2] at this
  have hne03 : b0 ≠ b3 := fun h ↦ by have := congrFun h 0; simp [b0, b3] at this
  have hb0z : zeroBits 2 = b0 := by ext i; rw [zeroBits_apply]; rfl
  simp only [Matrix.mul_apply, sum_fin2_bool, diagBit0, Matrix.diagonal_apply, hb0z,
    hne01.symm, hne02.symm, hne03.symm, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    mul_one] at h10
  simp [laplacian4, hne01.symm, bitstringToNat_b1, bitstringToNat_b0] at h10

theorem noncommutingA4_not_isHermitian : ¬ noncommutingA4.IsHermitian := by
  intro h
  have h00 := congrFun (congrFun h.eq b0) b0
  have hb0z : zeroBits 2 = b0 := by ext i; rw [zeroBits_apply]; rfl
  simp only [noncommutingA4, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
    laplacian4, diagBit0, Matrix.diagonal_apply_eq, hb0z, ↓reduceIte, smul_eq_mul, mul_one,
    map_add, Complex.star_def, map_ofNat, Complex.conj_I] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-- The uniform ground state `|++⟩ = (1/2, 1/2, 1/2, 1/2)` is in the kernel of `laplacian4`. -/
private noncomputable def groundVec4 : Qubits 2 :=
  WithLp.toLp 2 fun _ : Fin 2 → Bool ↦ (1 / 2 : ℂ)

private theorem norm_groundVec4 : ‖groundVec4‖ = 1 := by
  have hsq : ‖groundVec4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
    simp [groundVec4]
    norm_num
  nlinarith [norm_nonneg groundVec4]

private theorem laplacian4_mul_groundVec4 :
    Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) laplacian4 groundVec4 = 0 := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, sum_fin2_bool]
  have hi : i = b0 ∨ i = b1 ∨ i = b2 ∨ i = b3 := by
    cases h0 : i 0 <;> cases h1 : i 1
    · left; ext k; fin_cases k <;> simp [b0, h0, h1]
    · right; right; left; ext k; fin_cases k <;> simp [b2, h0, h1]
    · right; left; ext k; fin_cases k <;> simp [b1, h0, h1]
    · right; right; right; ext k; fin_cases k <;> simp [b3, h0, h1]
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [laplacian4, groundVec4, bitstringToNat_b0, bitstringToNat_b1, bitstringToNat_b2,
      bitstringToNat_b3, b0_ne_b1, b0_ne_b2, b0_ne_b3, b1_ne_b2, b1_ne_b3, b2_ne_b3,
      b0_ne_b1.symm, b0_ne_b2.symm, b0_ne_b3.symm, b1_ne_b2.symm, b1_ne_b3.symm,
      b2_ne_b3.symm] <;> ring

private theorem exp_laplacian4_groundVec4 (t : ℝ) :
    Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
      (NormedSpace.exp ((-(t : ℂ)) • laplacian4)) groundVec4 = groundVec4 := by
  have hpow : ∀ n : ℕ,
      (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (((-(t : ℂ)) • laplacian4)) ^ n)
        groundVec4 = if n = 0 then groundVec4 else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ]
      change (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (((-(t : ℂ)) • laplacian4)) ^ k)
        ((Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (((-(t : ℂ)) • laplacian4)))
          groundVec4) = _
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, laplacian4_mul_groundVec4, smul_zero,
        map_zero]
      simp
  rw [toEuclideanCLM_exp, NormedSpace.exp_eq_tsum ℂ]
  let ev := ContinuousLinearMap.apply ℂ (Qubits 2) groundVec4
  have h1 := ((NormedSpace.expSeries_summable' (𝕂 := ℂ)
    (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
      ((-(t : ℂ)) • laplacian4))).hasSum.map ev ev.continuous).tsum_eq
  change ev _ = groundVec4
  rw [← h1]
  have hterm : (fun n : ℕ ↦ (ev ∘ fun n ↦ ((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) ((-(t : ℂ)) • laplacian4) ^ n)) n) =
      fun n : ℕ ↦ if n = 0 then groundVec4 else 0 := by
    funext n
    change (((n.factorial : ℂ)⁻¹) •
      (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) ((-(t : ℂ)) • laplacian4) ^ n))
      groundVec4 = _
    rw [FunLike.coe_smul, Pi.smul_apply, hpow n]
    cases n <;> simp
  rw [hterm, tsum_ite_eq]

private theorem norm_exp_laplacian4_ket0_ge (t : ℝ) :
    (1 / 2 : ℝ) ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(t : ℂ)) • laplacian4)) (ket (zeroBits 2))‖ := by
  set ut := Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
    (NormedSpace.exp ((-(t : ℂ)) • laplacian4)) (ket (zeroBits 2))
  have hherm : (NormedSpace.exp ((-(t : ℂ)) • laplacian4)).IsHermitian := by
    have : ((-(t : ℂ)) • laplacian4) = (((-t : ℝ) : ℂ) • laplacian4) := by push_cast; rfl
    rw [this]; exact exp_real_smul_isHermitian laplacian4_isHermitian (-t)
  have hinner_eq : inner ℂ groundVec4 ut = (1 / 2 : ℂ) := by
    have hself : inner ℂ groundVec4 ut =
        inner ℂ (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-(t : ℂ)) • laplacian4)) groundVec4) (ket (zeroBits 2)) := by
      dsimp only [ut]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.star_mulVec, hherm.eq,
        dotProduct_comm (v := (ket (zeroBits 2)).ofLp), ← Matrix.dotProduct_mulVec,
        dotProduct_comm]
    rw [hself, exp_laplacian4_groundVec4 t, ← inner_conj_symm, inner_ket_eq_ofLp]
    simp [groundVec4, map_ofNat]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) groundVec4 ut
  rw [hinner_eq, norm_groundVec4, one_mul] at hcs
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  linarith

/-! ### Joint Non-Vacuity Witnesses for Lemma 2, Theorem 3, Section 3.1, and Theorem 4 -/

/-- **Joint non-vacuity witness for Definition 1 (`SparseAccess`) and Lemma 2
(`lemma_hamiltonian_simulation`)** on the non-diagonal `4 × 4` periodic discrete Laplacian
`laplacian4` (`s = 3, b = 32, scale = 2, t = 1, ε = 1 / 100`). -/
theorem witness_lemma_hamiltonian_simulation :
    ∃ (sa : SparseAccess laplacian4 3 32 2) (anc : ℕ)
      (C : OracleCircuit (OracleCircuit.sparseOracles sa) (2 + anc)),
      ∀ ψ : Qubits 2,
        ‖OracleCircuit.eval C (tensorQubits ψ (ket (zeroBits anc))) -
          tensorQubits
            (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (1 : ℂ)) • laplacian4)) ψ)
            (ket (zeroBits anc))‖ ≤ (1 / 100 : ℝ) * ‖ψ‖ := by
  obtain ⟨_, _, _, _, hSim⟩ := lemma_hamiltonian_simulation
  let sa : SparseAccess laplacian4 3 32 2 :=
    SparseAccess.canonical laplacian4_isHermitian laplacian4_sparsity_le
      (by norm_num) laplacian4_maxNorm_le
  have hτ_eq : ((3 : ℕ) : ℝ) * |(1 : ℝ)| * 2 = 6 := by norm_num
  have hratio_ge : Real.exp (Real.exp 1) ≤ (6 : ℝ) / (1 / 100 : ℝ) := by
    have : (256 : ℝ) ≤ (6 : ℝ) / (1 / 100 : ℝ) := by norm_num
    exact le_trans exp_exp_one_le_256 this
  have hb_prec : 4 * (6 : ℝ) * (2 : ℝ) ^ (-(32 : ℤ)) ≤ (1 / 100 : ℝ) := by norm_num
  have hlog600 : (6 : ℝ) ≤ Real.log ((6 : ℝ) / (1 / 100 : ℝ)) := by
    have he6 : Real.exp 6 ≤ 600 := by
      have he28 : Real.exp 1 ≤ 2.75 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      calc (Real.exp 1) ^ 6 ≤ (2.75 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he28 6
        _ ≤ 600 := by norm_num
    calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
      _ ≤ Real.log ((6 : ℝ) / (1 / 100 : ℝ)) :=
            Real.log_le_log (Real.exp_pos 6) (le_trans he6 (by norm_num))
  have hb_width : (32 : ℝ) ≤ (Real.log ((6 : ℝ) / (1 / 100 : ℝ))) ^ ((5 : ℝ) / 2) := by
    have hlog1 : (1 : ℝ) ≤ Real.log ((6 : ℝ) / (1 / 100 : ℝ)) := by linarith
    calc (32 : ℝ) ≤ (6 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (Real.log ((6 : ℝ) / (1 / 100 : ℝ))) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hlog600 2
      _ = (Real.log ((6 : ℝ) / (1 / 100 : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (Real.log ((6 : ℝ) / (1 / 100 : ℝ))) ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  obtain ⟨anc, C, _, _, _, herr⟩ :=
    hSim sa 1 (1 / 100) (by norm_num) (by rw [hτ_eq]; norm_num) (by norm_num)
      (by rwa [hτ_eq]) (by rwa [hτ_eq]) (by rwa [hτ_eq])
  exact ⟨sa, anc, C, herr⟩

/-- **Joint non-vacuity witness for Theorem 3 (`theorem_heat_equation`)** on the non-diagonal
`4 × 4` positive-semidefinite periodic Laplacian `laplacian4` (`s = 3, b = 64, scale = 2, t = 1,
ε = 1 / 4`) with non-eigenstate initial state `|00⟩ = 1 |00⟩`. -/
theorem witness_theorem_heat_equation :
    ∃ (sa : SparseAccess laplacian4 3 64 2) (anc : ℕ)
      (C : OracleCircuit (OracleCircuit.statePrepOracles sa (1 : Gate 2)) (2 + anc))
      (anc_state : Qubits anc) (k_win : ℕ)
      (winWires : Fin k_win → Fin (2 + anc)) (winPat : Fin k_win → Bool),
      ‖anc_state‖ = 1 ∧
      (∀ i, 2 ≤ (winWires i).val) ∧
      let u_t := Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(1 : ℂ)) • laplacian4)) (unitaryEquiv (1 : Gate 2) (ket (zeroBits 2)))
      let P := patternProj winWires winPat
      let Ψ := OracleCircuit.eval C (ket (zeroBits (2 + anc)))
      (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
      ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
        tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state‖ ≤ (1 / 4 : ℝ) := by
  obtain ⟨_, _, _, _, hThm3⟩ := theorem_heat_equation
  let sa : SparseAccess laplacian4 3 64 2 :=
    SparseAccess.canonical laplacian4_isHermitian laplacian4_sparsity_le
      (by norm_num) laplacian4_maxNorm_le
  set u₀ := unitaryEquiv (1 : Gate 2) (ket (zeroBits 2))
  set u_t := Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
    (NormedSpace.exp ((-(1 : ℂ)) • laplacian4)) u₀
  set τ : ℝ := (3 : ℝ) * 1 * 2
  set κ : ℝ := ‖u₀‖ / ‖u_t‖
  set Λ : ℝ := Real.log (80000 * κ * τ / (1 / 4 : ℝ))
  have hu₀_eq : u₀ = ket (zeroBits 2) := by simp [u₀, unitaryEquiv_one]
  have hu₀_norm : ‖u₀‖ = 1 := by rw [hu₀_eq, norm_ket]
  have hut_ge : (1 / 2 : ℝ) ≤ ‖u_t‖ := by
    dsimp only [u_t]; rw [hu₀_eq]; exact norm_exp_laplacian4_ket0_ge 1
  have hut_pos : 0 < ‖u_t‖ := by linarith
  have hH_psd : (hermitianPart laplacian4).PosSemidef := by
    rw [hermitianPart_of_isHermitian laplacian4_isHermitian]; exact laplacian4_posSemidef
  have hut_le : ‖u_t‖ ≤ 1 := by
    have := norm_exp_neg_smul_le_of_posSemidef hH_psd (by norm_num : (0 : ℝ) ≤ 1) u₀
    rwa [hu₀_norm] at this
  have hκ1 : 1 ≤ κ := by dsimp only [κ]; rw [hu₀_norm, one_le_div hut_pos]; exact hut_le
  have hκ2 : κ ≤ 2 := by dsimp only [κ]; rw [hu₀_norm, div_le_iff₀ hut_pos]; linarith
  have hΛ10 : 10 ≤ Λ := ten_le_log_of_ge_160000 (by dsimp only [τ]; nlinarith)
  have hΛ30 : Λ ≤ 30 := by
    have hlt : 80000 * κ * τ / (1 / 4 : ℝ) ≤ Real.exp 30 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      have h30 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
        have hex : Real.exp 30 = (Real.exp 1) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hex]; exact pow_le_pow_left₀ (by norm_num) he2 30
      have hval : 80000 * κ * τ / (1 / 4 : ℝ) ≤ (2 : ℝ) ^ 30 := by dsimp only [τ]; nlinarith
      linarith
    calc Λ ≤ Real.log (Real.exp 30) := Real.log_le_log (by dsimp only [τ]; positivity) hlt
      _ = 30 := Real.log_exp 30
  have hb_prec : 20000 * κ * τ * Λ * (2 : ℝ) ^ (-(64 : ℤ)) ≤ (1 / 4 : ℝ) := by
    have hprod : 20000 * κ * τ * Λ ≤ 7200000 := by dsimp only [τ]; nlinarith
    have hpow : (7200000 : ℝ) * (2 : ℝ) ^ (-(64 : ℤ)) ≤ (1 / 4 : ℝ) := by norm_num
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ (-(64 : ℤ)) := by positivity
    nlinarith
  have hb_width : (64 : ℝ) ≤ Λ ^ 3 := by
    calc (64 : ℝ) ≤ 10 ^ 3 := by norm_num
      _ ≤ Λ ^ 3 := pow_le_pow_left₀ (by norm_num) hΛ10 3
  obtain ⟨anc, C, anc_state, k_win, winWires, winPat, hanc_norm, hanc_wires,
    _, _, hprob, hdist⟩ :=
    hThm3 sa laplacian4_posSemidef (1 : Gate 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hb_prec hb_width
  exact ⟨sa, anc, C, anc_state, k_win, winWires, winPat, hanc_norm, hanc_wires, hprob, hdist⟩

/-- **Joint non-vacuity witness for Section 3.1 (Gibbs state recovery)** on `laplacian4` at
`β = 1`, verifying non-degenerate density-matrix recovery and exact trace match with
`Matrix.gibbsState`. -/
theorem witness_gibbs_state_laplacian4 :
    let ψ := thermofieldDoubleState laplacian4 1
    let ρ := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)
    let Z : ℂ := (NormedSpace.exp (-((1 : ℝ) • laplacian4))).trace
    ‖ψ‖ = 1 ∧
    Cslib.Quantum.IsDensityMatrix ρ ∧
    ρ = Z⁻¹ • NormedSpace.exp (-((1 : ℝ) • laplacian4)) ∧
    ∀ X : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      (ρ * X).trace = Matrix.gibbsState laplacian4 laplacian4_isHermitian 1 X :=
  gibbs_state_partialTrace_eq laplacian4_isHermitian 1

/-- **Joint non-vacuity witness for continuous non-commuting Schrödingerisation**
(`schrodingerisation_exact_recovery_matrix`) on the genuinely non-commuting, non-Hermitian
`4 × 4` matrix `noncommutingA4 = laplacian4 + i · diagBit0` at `t = 1, p = 1`. -/
theorem witness_continuous_recovery_noncommuting :
    laplacian4 * diagBit0 ≠ diagBit0 * laplacian4 ∧
    ¬ noncommutingA4.IsHermitian ∧
    ((Real.pi : ℂ)⁻¹) •
      (∫ η : ℝ,
        schrodingerisationIntegrand (hermitianPart noncommutingA4)
          (skewHermitianPart noncommutingA4) 1 1 (η : ℂ)) =
      (Real.exp (-1 : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-(1 : ℂ)) • noncommutingA4)) := by
  have hherm : hermitianPart noncommutingA4 = laplacian4 := by
    have h1 : laplacian4 + Complex.I • diagBit0 =
        hermitianPart noncommutingA4 + Complex.I • skewHermitianPart noncommutingA4 :=
      hermitianDecomposition_eq noncommutingA4
    have h2 : noncommutingA4ᴴ =
        hermitianPart noncommutingA4 - Complex.I • skewHermitianPart noncommutingA4 := by
      conv_lhs => rw [hermitianDecomposition_eq noncommutingA4]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        (hermitianPart_isHermitian _).eq, (skewHermitianPart_isHermitian _).eq, neg_smul,
        sub_eq_add_neg]
    have h3 : noncommutingA4ᴴ = laplacian4 - Complex.I • diagBit0 := by
      dsimp only [noncommutingA4]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        laplacian4_isHermitian.eq, diagBit0_isHermitian.eq, neg_smul, sub_eq_add_neg]
    ext i j
    have ha := congrFun (congrFun h1 i) j
    have hb := congrFun (congrFun (h3.symm.trans h2) i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha hb
    have hsum : (laplacian4 i j + Complex.I * diagBit0 i j) +
        (laplacian4 i j - Complex.I * diagBit0 i j) =
        (hermitianPart noncommutingA4 i j + Complex.I * skewHermitianPart noncommutingA4 i j) +
        (hermitianPart noncommutingA4 i j - Complex.I * skewHermitianPart noncommutingA4 i j) := by
      rw [ha, hb]
    have h2eq : (2 : ℂ) * hermitianPart noncommutingA4 i j = (2 : ℂ) * laplacian4 i j := by
      linear_combination -hsum
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq
  have hpsd : (hermitianPart noncommutingA4).PosSemidef := by
    rw [hherm]; exact laplacian4_posSemidef
  exact ⟨noncommutingA4_noncommuting, noncommutingA4_not_isHermitian,
    schrodingerisation_exact_recovery_matrix hpsd (by norm_num) (by norm_num)⟩

/-- **Joint non-vacuity witness for Theorem 4 (`theorem_general_formulation`)** on the genuinely
non-commuting, non-Hermitian `4 × 4` operator `noncommutingA4 = laplacian4 + i · diagBit0` with
`d = 2, r = 1` (`m = 2`), `ℓ = 7` (`L = 128`), `q = 13` (`q - ℓ = 6`), `s = 3`, `b = 100`,
`scaleTotal = 300`, `U_init = 1`, `t = 1`, `ε = 1 / 4`. -/
theorem witness_theorem_general_formulation :
    ∃ (saTotal : SparseAccess (schrodingerisedTotalMatrix noncommutingA4 13 ((2 : ℝ) ^ 7))
        3 100 300)
      (anc : ℕ) (C : OracleCircuit (statePrepOraclesGen saTotal (1 : Gate (2 * 1))) (2 * 1 + anc))
      (anc_state : Qubits anc) (k_win : ℕ)
      (winWires : Fin k_win → Fin (2 * 1 + anc)) (winPat : Fin k_win → Bool),
      ‖anc_state‖ = 1 ∧
      (∀ i, 2 * 1 ≤ (winWires i).val) ∧
      let u_t := Matrix.toEuclideanCLM (n := Fin (2 * 1) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(1 : ℂ)) • noncommutingA4))
        (unitaryEquiv (1 : Gate (2 * 1)) (ket (zeroBits (2 * 1))))
      let P := patternProj winWires winPat
      let Ψ := OracleCircuit.eval C (ket (zeroBits (2 * 1 + anc)))
      (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
      ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
        tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state‖ ≤ (1 / 4 : ℝ) := by
  obtain ⟨_, _, _, _, hThm4⟩ := theorem_general_formulation
  have hherm_A : hermitianPart noncommutingA4 = laplacian4 := by
    have h1 : laplacian4 + Complex.I • diagBit0 =
        hermitianPart noncommutingA4 + Complex.I • skewHermitianPart noncommutingA4 :=
      hermitianDecomposition_eq noncommutingA4
    have h2 : noncommutingA4ᴴ =
        hermitianPart noncommutingA4 - Complex.I • skewHermitianPart noncommutingA4 := by
      conv_lhs => rw [hermitianDecomposition_eq noncommutingA4]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        (hermitianPart_isHermitian _).eq, (skewHermitianPart_isHermitian _).eq, neg_smul,
        sub_eq_add_neg]
    have h3 : noncommutingA4ᴴ = laplacian4 - Complex.I • diagBit0 := by
      dsimp only [noncommutingA4]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        laplacian4_isHermitian.eq, diagBit0_isHermitian.eq, neg_smul, sub_eq_add_neg]
    ext i j
    have ha := congrFun (congrFun h1 i) j
    have hb := congrFun (congrFun (h3.symm.trans h2) i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha hb
    have hsum : (laplacian4 i j + Complex.I * diagBit0 i j) +
        (laplacian4 i j - Complex.I * diagBit0 i j) =
        (hermitianPart noncommutingA4 i j + Complex.I * skewHermitianPart noncommutingA4 i j) +
        (hermitianPart noncommutingA4 i j - Complex.I * skewHermitianPart noncommutingA4 i j) := by
      rw [ha, hb]
    have h2eq : (2 : ℂ) * hermitianPart noncommutingA4 i j = (2 : ℂ) * laplacian4 i j := by
      linear_combination -hsum
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq
  have hskew_A : skewHermitianPart noncommutingA4 = diagBit0 := by
    have h1 := hermitianDecomposition_eq noncommutingA4
    rw [hherm_A] at h1
    change laplacian4 + Complex.I • diagBit0 =
      laplacian4 + Complex.I • skewHermitianPart noncommutingA4 at h1
    ext i j
    have ha := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ha
    have hI : Complex.I * skewHermitianPart noncommutingA4 i j = Complex.I * diagBit0 i j := by
      linear_combination -ha
    exact mul_left_cancel₀ Complex.I_ne_zero hI
  have hH_psd : (hermitianPart noncommutingA4).PosSemidef := by
    rw [hherm_A]; exact laplacian4_posSemidef
  -- Construct `SparseAccess.canonical` for `H_tot = schrodingerisedTotalMatrix noncommutingA4 13`
  set H_tot := schrodingerisedTotalMatrix noncommutingA4 13 ((2 : ℝ) ^ 7)
  have hH_tot_herm : H_tot.IsHermitian :=
    schrodingerisedTotalMatrix_isHermitian noncommutingA4 13 ((2 : ℝ) ^ 7)
  have hH_tot_sp : matrixSparsity H_tot ≤ 3 := by
    classical
    rw [matrixSparsity_le_iff]
    intro w
    set p := splitBitsEquiv 2 13 w
    let opp : Fin 2 → Bool := fun k ↦ if k.val = 1 then !(p.1 k) else p.1 k
    have hopp_ne : opp ≠ p.1 := fun h ↦ by have := congrFun h 1; simp [opp] at this
    have hpar : (bitstringToNat p.1 + bitstringToNat opp) % 2 = 0 := by
      rw [bitstringToNat_apply, bitstringToNat_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [opp, Fin.val_zero, Fin.val_one, zero_ne_one, ↓reduceIte, pow_zero, pow_one]
      cases p.1 0 <;> cases p.1 1 <;> decide
    let S : Finset (Fin (2 + 13) → Bool) :=
      (Finset.univ.erase opp).image (fun x : Fin 2 → Bool ↦ (splitBitsEquiv 2 13).symm (x, p.2))
    have hsub : ∀ z, H_tot w z ≠ 0 → z ∈ S := fun z hne ↦ by
      set pz := splitBitsEquiv 2 13 z
      have hkz : pz.2 = p.2 := by
        by_contra hk
        apply hne
        dsimp only [H_tot]
        rw [schrodingerisedTotalMatrix_entry]
        simp [p, pz, Ne.symm hk]
      have hxz : pz.1 ≠ opp := by
        intro hx
        apply hne
        dsimp only [H_tot]
        rw [schrodingerisedTotalMatrix_entry, hherm_A, hskew_A]
        change laplacian4 p.1 pz.1 * _ + diagBit0 p.1 pz.1 * _ = 0
        rw [hx]
        have hl : laplacian4 p.1 opp = 0 := by simp [laplacian4, Ne.symm hopp_ne, hpar]
        have hd : diagBit0 p.1 opp = 0 := by
          simp [diagBit0, Matrix.diagonal_apply_ne _ (Ne.symm hopp_ne)]
        rw [hl, hd, zero_mul, zero_mul, add_zero]
      refine Finset.mem_image.mpr ⟨pz.1, Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ _⟩, ?_⟩
      rw [← hkz]; exact Equiv.symm_apply_apply (splitBitsEquiv 2 13) z
    calc rowSparsity H_tot w ≤ S.card := rowSparsity_le_of_subset H_tot w S hsub
      _ ≤ (Finset.univ.erase opp).card := Finset.card_image_le
      _ = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ opp), Finset.card_univ]; simp
  have hH_tot_max : maxNorm H_tot ≤ 300 := by
    rw [maxNorm_le_iff (by norm_num)]
    intro w z
    dsimp only [H_tot]
    rw [schrodingerisedTotalMatrix_entry, hherm_A, hskew_A]
    set p1 := splitBitsEquiv 2 13 w
    set p2 := splitBitsEquiv 2 13 z
    have hD_le : ‖(if p1.2 = p2.2 then
        (freqGrid (2 ^ 13) ((2 : ℝ) ^ 7) (bitstringEquivFin 13 p1.2) : ℂ) else 0)‖ ≤ 128 := by
      split_ifs with hk
      · simp only [Complex.norm_real, Real.norm_eq_abs, freqGrid_apply]
        have hk_lt : ((bitstringEquivFin 13 p1.2).val : ℝ) ≤ 8192 := by
          have hlt : (bitstringEquivFin 13 p1.2).val ≤ 8192 :=
            le_of_lt (bitstringEquivFin 13 p1.2).isLt
          exact_mod_cast hlt
        have hk_nn : (0 : ℝ) ≤ ((bitstringEquivFin 13 p1.2).val : ℝ) := Nat.cast_nonneg _
        have habs : |((bitstringEquivFin 13 p1.2).val : ℝ) - ((2 ^ 13 : ℕ) : ℝ) / 2| ≤ 4096 := by
          rw [abs_le, show ((2 ^ 13 : ℕ) : ℝ) / 2 = 4096 by norm_num]
          constructor <;> linarith
        rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by positivity))]
        have hpi4 : Real.pi / (2 : ℝ) ^ 7 ≤ 4 / 128 := by
          rw [show (2 : ℝ) ^ 7 = 128 by norm_num]
          exact div_le_div_of_nonneg_right Real.pi_lt_four.le (by norm_num)
        calc Real.pi / (2 : ℝ) ^ 7 *
              |((bitstringEquivFin 13 p1.2).val : ℝ) - ((2 ^ 13 : ℕ) : ℝ) / 2|
            ≤ (4 / 128) * 4096 := mul_le_mul hpi4 habs (abs_nonneg _) (by norm_num)
          _ = 128 := by norm_num
      · simp
    have hl_le : ‖laplacian4 p1.1 p2.1‖ ≤ 2 :=
      le_trans (norm_entry_le_maxNorm laplacian4 p1.1 p2.1) laplacian4_maxNorm_le
    have hd_le : ‖diagBit0 p1.1 p2.1‖ ≤ 1 := by
      dsimp only [diagBit0]
      by_cases h : p1.1 = p2.1
      · rw [h, Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply_ne _ h]
    have h1_le : ‖(if p1.2 = p2.2 then (1 : ℂ) else 0)‖ ≤ 1 := by
      split_ifs <;> norm_num
    calc ‖laplacian4 p1.1 p2.1 * (if p1.2 = p2.2 then
            (freqGrid (2 ^ 13) ((2 : ℝ) ^ 7) (bitstringEquivFin 13 p1.2) : ℂ) else 0) +
          diagBit0 p1.1 p2.1 * (if p1.2 = p2.2 then (1 : ℂ) else 0)‖
        ≤ ‖laplacian4 p1.1 p2.1 * (if p1.2 = p2.2 then
            (freqGrid (2 ^ 13) ((2 : ℝ) ^ 7) (bitstringEquivFin 13 p1.2) : ℂ) else 0)‖ +
          ‖diagBit0 p1.1 p2.1 * (if p1.2 = p2.2 then (1 : ℂ) else 0)‖ := norm_add_le _ _
      _ = ‖laplacian4 p1.1 p2.1‖ * ‖(if p1.2 = p2.2 then
            (freqGrid (2 ^ 13) ((2 : ℝ) ^ 7) (bitstringEquivFin 13 p1.2) : ℂ) else 0)‖ +
          ‖diagBit0 p1.1 p2.1‖ * ‖(if p1.2 = p2.2 then (1 : ℂ) else 0)‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ 2 * 128 + 1 * 1 := add_le_add
            (mul_le_mul hl_le hD_le (norm_nonneg _) (by norm_num))
            (mul_le_mul hd_le h1_le (norm_nonneg _) (by norm_num))
      _ ≤ 300 := by norm_num
  let saTotal : SparseAccess H_tot 3 100 300 :=
    SparseAccess.canonical hH_tot_herm hH_tot_sp (by norm_num) hH_tot_max
  -- Bound `‖H_lap‖_op ≤ 6`, `‖A‖_op ≤ 7`, and `1 ≤ κ ≤ exp 7`
  set u₀ := unitaryEquiv (1 : Gate (2 * 1)) (ket (zeroBits (2 * 1)))
  set u_t := Matrix.toEuclideanCLM (n := Fin (2 * 1) → Bool) (𝕜 := ℂ)
    (NormedSpace.exp ((-(1 : ℂ)) • noncommutingA4)) u₀
  set τ_tot : ℝ := (3 : ℝ) * 1 * 300
  set κ : ℝ := ‖u₀‖ / ‖u_t‖
  set Λ : ℝ := Real.log (80000 * κ * τ_tot / (1 / 4 : ℝ))
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, unitaryEquiv_one]
  have hH_op : ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) laplacian4‖ ≤ 6 := by
    calc ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) laplacian4‖
        ≤ (matrixSparsity laplacian4 : ℝ) * maxNorm laplacian4 :=
          opNorm_toEuclideanCLM_le_sparsity_mul_maxNorm laplacian4_isHermitian
      _ ≤ 3 * 2 := mul_le_mul (by exact_mod_cast laplacian4_sparsity_le) laplacian4_maxNorm_le
            (maxNorm_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  have hD_op : ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) diagBit0‖ ≤ 1 := by
    have hsp : matrixSparsity diagBit0 ≤ 1 := matrixSparsity_diagonal_le _
    have hmx : maxNorm diagBit0 ≤ 1 := by
      rw [maxNorm_le_iff (by norm_num)]; intro i j; dsimp only [diagBit0]
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply_ne _ h]
    calc ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) diagBit0‖
        ≤ (matrixSparsity diagBit0 : ℝ) * maxNorm diagBit0 :=
          opNorm_toEuclideanCLM_le_sparsity_mul_maxNorm diagBit0_isHermitian
      _ ≤ 1 * 1 := mul_le_mul (by exact_mod_cast hsp) hmx (maxNorm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hA_op : ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) noncommutingA4‖ ≤ 7 := by
    dsimp only [noncommutingA4]
    rw [map_add, map_smul]
    calc ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) laplacian4 +
            Complex.I • Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) diagBit0‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) laplacian4‖ +
          ‖Complex.I • Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) diagBit0‖ :=
            norm_add_le _ _
      _ ≤ 6 + 1 := by rw [norm_smul, Complex.norm_I, one_mul]; linarith
      _ = 7 := by norm_num
  have hut_pos : 0 < ‖u_t‖ := norm_pos_iff.mpr (exp_neg_smul_ne_zero noncommutingA4 1 (by
    intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm))
  have hκ1 : 1 ≤ κ := by
    dsimp only [κ]
    rw [one_le_div hut_pos]
    exact norm_exp_neg_smul_le_of_posSemidef hH_psd (by norm_num : (0 : ℝ) ≤ 1) u₀
  have hκ_ub : κ ≤ Real.exp 7 := by
    have hcomm : Commute ((1 : ℂ) • noncommutingA4) ((-(1 : ℂ)) • noncommutingA4) :=
      ((Commute.refl _).smul_left _).smul_right _
    have hinv : NormedSpace.exp ((1 : ℂ) • noncommutingA4) *
        NormedSpace.exp ((-(1 : ℂ)) • noncommutingA4) = 1 := by
      rw [← Matrix.exp_add_of_commute ((1 : ℂ) • noncommutingA4)
          ((-(1 : ℂ)) • noncommutingA4) hcomm,
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    have hback : Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((1 : ℂ) • noncommutingA4)) u_t = u₀ := by
      dsimp only [u_t]
      change (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((1 : ℂ) • noncommutingA4)) *
        Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-(1 : ℂ)) • noncommutingA4))) u₀ = u₀
      rw [← map_mul, hinv, map_one]; rfl
    have hT_exp : Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((1 : ℂ) • noncommutingA4)) =
        NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) noncommutingA4) := by
      rw [one_smul, toEuclideanCLM_exp]
    have hnorm_exp : ‖NormedSpace.exp
        (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) noncommutingA4)‖ ≤
        Real.exp ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) noncommutingA4‖ := by
      set T := Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) noncommutingA4
      rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      refine le_trans
        (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) T)) ?_
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) T)
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖T‖)
      rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      cases n with
      | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      | succ k => exact norm_pow_le' T (Nat.succ_pos k)
    have hle_u0 : ‖u₀‖ ≤ Real.exp 7 * ‖u_t‖ := by
      calc ‖u₀‖ = ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((1 : ℂ) • noncommutingA4)) u_t‖ := by rw [hback]
        _ = ‖NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
              noncommutingA4) u_t‖ := by rw [hT_exp]
        _ ≤ ‖NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
              noncommutingA4)‖ * ‖u_t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) noncommutingA4‖ *
              ‖u_t‖ := mul_le_mul_of_nonneg_right hnorm_exp (norm_nonneg _)
        _ ≤ Real.exp 7 * ‖u_t‖ :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA_op) (norm_nonneg _)
    dsimp only [κ]; rwa [div_le_iff₀ hut_pos]
  have hΛ10 : 10 ≤ Λ := ten_le_log_of_ge_160000 (by dsimp only [τ_tot]; nlinarith)
  have hΛ28 : Λ ≤ 28 := by
    have he21 : (288000000 : ℝ) ≤ Real.exp 21 := by
      have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h1 : (2.7 : ℝ) < 1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 := by norm_num
        have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        linarith
      have h21 : Real.exp 21 = (Real.exp 1) ^ 21 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h21]
      calc (288000000 : ℝ) ≤ (2.7 : ℝ) ^ 21 := by norm_num
        _ ≤ (Real.exp 1) ^ 21 := pow_le_pow_left₀ (by norm_num) he27 21
    have hprod : 80000 * κ * τ_tot / (1 / 4 : ℝ) ≤ Real.exp 28 := by
      calc 80000 * κ * τ_tot / (1 / 4 : ℝ) = 288000000 * κ := by dsimp only [τ_tot]; ring
        _ ≤ Real.exp 21 * Real.exp 7 :=
              mul_le_mul he21 hκ_ub (by linarith) (Real.exp_pos 21).le
        _ = Real.exp 28 := by rw [← Real.exp_add]; norm_num
    calc Λ ≤ Real.log (Real.exp 28) := Real.log_le_log (by dsimp only [τ_tot]; positivity) hprod
      _ = 28 := Real.log_exp 28
  have hκ_2200 : κ ≤ 2200 := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    calc κ ≤ Real.exp 7 := hκ_ub
      _ = (Real.exp 1) ^ 7 := h7
      _ ≤ (3 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 7
      _ ≤ 2200 := by norm_num
  have hL_lo : 1 * ‖Matrix.toEuclideanCLM (n := Fin (2 * 1) → Bool) (𝕜 := ℂ)
      (hermitianPart noncommutingA4)‖ + 6 + 2 * Λ ≤ (2 : ℝ) ^ 7 := by
    rw [hherm_A]; norm_num at hH_op ⊢; linarith
  have hL_hi : (2 : ℝ) ^ 7 ≤ 4 * (τ_tot + 8 + 2 * Λ) := by
    dsimp only [τ_tot]; norm_num; linarith
  have hΔ_lo : 2 * Λ ≤ (2 : ℝ) ^ (13 - 7) := by norm_num; linarith
  have hΔ_hi : (2 : ℝ) ^ (13 - 7) ≤ 8 * Λ := by norm_num; linarith
  have hb_prec : 512 * κ * τ_tot * (2 : ℝ) ^ (-(100 : ℤ)) ≤ (1 / 4 : ℝ) := by
    have hprod : 512 * κ * τ_tot ≤ 512 * 2200 * 900 := by dsimp only [τ_tot]; nlinarith
    have hpow : (512 * 2200 * 900 : ℝ) * (2 : ℝ) ^ (-(100 : ℤ)) ≤ (1 / 4 : ℝ) := by norm_num
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ (-(100 : ℤ)) := by positivity
    nlinarith
  have hb_width : (100 : ℝ) ≤ (Real.log (128 * κ * τ_tot / (1 / 4 : ℝ))) ^ ((5 : ℝ) / 2) := by
    have hlog10 : 10 ≤ Real.log (128 * κ * τ_tot / (1 / 4 : ℝ)) :=
      ten_le_log_of_ge_160000 (by dsimp only [τ_tot]; nlinarith)
    have hlog1 : (1 : ℝ) ≤ Real.log (128 * κ * τ_tot / (1 / 4 : ℝ)) := by linarith
    calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (Real.log (128 * κ * τ_tot / (1 / 4 : ℝ))) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hlog10 2
      _ = (Real.log (128 * κ * τ_tot / (1 / 4 : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (Real.log (128 * κ * τ_tot / (1 / 4 : ℝ))) ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  obtain ⟨anc, C, anc_state, k_win, winWires, winPat, hanc_norm, hanc_wires,
    _, _, hprob, hdist⟩ :=
    hThm4 hH_psd saTotal (1 : Gate (2 * 1)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by dsimp only [τ_tot]; norm_num) (by norm_num)
      (by norm_num) hL_lo hL_hi hΔ_lo hΔ_hi hb_prec hb_width
  exact ⟨saTotal, anc, C, anc_state, k_win, winWires, winPat, hanc_norm, hanc_wires, hprob, hdist⟩

end Papers.arxiv_2212_13969
