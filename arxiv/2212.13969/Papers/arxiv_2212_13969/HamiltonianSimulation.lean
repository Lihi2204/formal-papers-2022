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

public import Papers.arxiv_2212_13969.TaylorOAA
public import Papers.arxiv_2212_13969.WarpedPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Hamiltonian Simulation (Lemma 2)

This module assembles the multi-segment truncated Taylor-series + Oblivious Amplitude Amplification
algorithm of Berry–Childs–Cleve–Kothari–Somma (2015) from `TaylorOAA`, proving:

## Main definitions

* `Papers.arxiv_2212_13969.repeatCircuit`: `r`-fold sequential repetition of an `OracleCircuit`.
* `Papers.arxiv_2212_13969.ctrlHamiltonianSimCircuit`: 1-qubit-controlled simulation circuit for
  `exp(-i t H)` for arbitrary `t : ℝ` using `OracleCircuit.sparseOracles sa`.

## Main results

* `Papers.arxiv_2212_13969.opNorm_taylorTrunc_sub_exp_le`:
  `‖S_K - exp(-i Δt H̃)‖_op ≤ 2 / (K + 1)!`.
* `Papers.arxiv_2212_13969.taylorOrder_spec`: elementary `O(log M / log log M)` truncation order
  bound for `2 / (K + 1)! ≤ 1 / M²`.
* `Papers.arxiv_2212_13969.ctrl_hamiltonian_simulation`: controlled sparse Hamiltonian simulation
  for arbitrary `t : ℝ` and arbitrary entry bit-width `b`.
* `Papers.arxiv_2212_13969.lemma_hamiltonian_simulation`: **Lemma 2**
  (, `main.tex:130-133`), simulating `exp(-i t H)` to error `ε` with
  query complexity `O(τ log(τ/ε) / log log(τ/ε))` and gate complexity
  `O(τ (m + log^{2.5}(τ/ε)) log(τ/ε) / log log(τ/ε))`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Repeated circuits, unitary telescoping, and negative-time inversion -/

/-- `r`-fold sequential repetition of an oracle circuit. -/
def repeatCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (C : OracleCircuit oracles n) : ℕ → OracleCircuit oracles n
  | 0 => []
  | r + 1 => repeatCircuit C r ++ C

@[simp]
theorem queryCount_repeatCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (C : OracleCircuit oracles n) (r : ℕ) :
    OracleCircuit.queryCount (repeatCircuit C r) = r * OracleCircuit.queryCount C := by
  induction r with
  | zero => simp [repeatCircuit]
  | succ r ih =>
    simp only [repeatCircuit, OracleCircuit.queryCount_append, ih]
    ring

@[simp]
theorem gateCount_repeatCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (C : OracleCircuit oracles n) (r : ℕ) :
    OracleCircuit.gateCount (repeatCircuit C r) = r * OracleCircuit.gateCount C := by
  induction r with
  | zero => simp [repeatCircuit]
  | succ r ih =>
    simp only [repeatCircuit, OracleCircuit.gateCount_append, ih]
    ring

/-- If `C` acts as the exact identity on `ψ ⊗ |0^k⟩ ⊗ |c⟩`, so does `repeatCircuit C r`. -/
theorem repeatCircuit_ctrl_eval_id {oracles : Set (Σ k, Gate k)} {m k : ℕ}
    (C : OracleCircuit oracles (m + k + 1)) (c : Fin 1 → Bool)
    (hid : ∀ φ : Qubits m,
      OracleCircuit.eval C (tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c)) =
        tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c))
    (r : ℕ) (ψ : Qubits m) :
    OracleCircuit.eval (repeatCircuit C r)
        (tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c)) =
      tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c) := by
  induction r with
  | zero => simp [repeatCircuit]
  | succ r ih =>
    simp only [repeatCircuit, OracleCircuit.eval_append]
    rw [ih, hid]

/-- Unitary telescoping for `r`-fold repetition of a controlled segment circuit. -/
theorem repeatCircuit_ctrl_error_le {oracles : Set (Σ k, Gate k)} {m k : ℕ}
    (C : OracleCircuit oracles (m + k + 1)) (c : Fin 1 → Bool)
    (V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (hV : V ∈ unitaryGroup (Fin m → Bool) ℂ)
    {η : ℝ}
    (hstep : ∀ φ : Qubits m,
      ‖OracleCircuit.eval C (tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c)) -
        tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φ)
          (ket (zeroBits k))) (ket c)‖ ≤ η * ‖φ‖)
    (r : ℕ) (ψ : Qubits m) :
    ‖OracleCircuit.eval (repeatCircuit C r)
        (tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c)) -
      tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (V ^ r) ψ)
        (ket (zeroBits k))) (ket c)‖ ≤ (r : ℝ) * η * ‖ψ‖ := by
  induction r with
  | zero =>
    simp [repeatCircuit]
  | succ r ih =>
    simp only [repeatCircuit, OracleCircuit.eval_append]
    set a := tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c)
    set φr := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (V ^ r) ψ
    set b := tensorQubits (tensorQubits φr (ket (zeroBits k))) (ket c)
    have hVpow : V ^ r ∈ unitaryGroup (Fin m → Bool) ℂ := Submonoid.pow_mem _ hV r
    have hφr_norm : ‖φr‖ = ‖ψ‖ := norm_toEuclideanCLM_of_mem_unitaryGroup hVpow ψ
    have hpow_succ : Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (V ^ (r + 1)) ψ =
        Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φr := by
      rw [pow_succ', map_mul]; rfl
    rw [hpow_succ]
    have hsplit : OracleCircuit.eval C (OracleCircuit.eval (repeatCircuit C r) a) -
        tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φr)
          (ket (zeroBits k))) (ket c) =
        OracleCircuit.eval C (OracleCircuit.eval (repeatCircuit C r) a - b) +
        (OracleCircuit.eval C b -
          tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φr)
            (ket (zeroBits k))) (ket c)) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc
      ‖OracleCircuit.eval C (OracleCircuit.eval (repeatCircuit C r) a - b) +
          (OracleCircuit.eval C b -
            tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φr)
              (ket (zeroBits k))) (ket c))‖
          ≤ ‖OracleCircuit.eval C (OracleCircuit.eval (repeatCircuit C r) a - b)‖ +
            ‖OracleCircuit.eval C b -
              tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φr)
                (ket (zeroBits k))) (ket c)‖ := norm_add_le _ _
      _ = ‖OracleCircuit.eval (repeatCircuit C r) a - b‖ +
            ‖OracleCircuit.eval C b -
              tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φr)
                (ket (zeroBits k))) (ket c)‖ := by
            rw [LinearIsometryEquiv.norm_map]
      _ ≤ (r : ℝ) * η * ‖ψ‖ + η * ‖φr‖ := add_le_add ih (hstep φr)
      _ = ((r + 1 : ℕ) : ℝ) * η * ‖ψ‖ := by rw [hφr_norm]; push_cast; ring

/-- Inverting a controlled simulation circuit preserves exact identity on `ctrl = false` and
transfers the error bound from `V` to `Vᴴ` with identical query and gate counts. -/
theorem inv_ctrl_error_le {oracles : Set (Σ k, Gate k)} {m k : ℕ}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    (C : OracleCircuit oracles (m + k + 1)) (c : Fin 1 → Bool)
    (V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (hV : V ∈ unitaryGroup (Fin m → Bool) ℂ)
    {ε : ℝ}
    (herr : ∀ φ : Qubits m,
      ‖OracleCircuit.eval C (tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c)) -
        tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φ)
          (ket (zeroBits k))) (ket c)‖ ≤ ε * ‖φ‖)
    (ψ : Qubits m) :
    ‖OracleCircuit.eval (OracleCircuit.inv hInv C)
        (tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c)) -
      tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Vᴴ ψ)
        (ket (zeroBits k))) (ket c)‖ ≤ ε * ‖ψ‖ := by
  set φ := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Vᴴ ψ
  have hVh : Vᴴ ∈ unitaryGroup (Fin m → Bool) ℂ := Unitary.star_mem hV
  have hφ_norm : ‖φ‖ = ‖ψ‖ := norm_toEuclideanCLM_of_mem_unitaryGroup hVh ψ
  have hVφ : Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φ = ψ := by
    change (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V *
      Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Vᴴ) ψ = ψ
    have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    rw [← map_mul, hVVh, map_one]; rfl
  have hcancel : ∀ v, OracleCircuit.eval C (OracleCircuit.eval (OracleCircuit.inv hInv C) v) = v :=
    fun v ↦ by
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
  calc
    ‖OracleCircuit.eval (OracleCircuit.inv hInv C)
        (tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c)) -
      tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c)‖
        = ‖OracleCircuit.eval C
            (OracleCircuit.eval (OracleCircuit.inv hInv C)
              (tensorQubits (tensorQubits ψ (ket (zeroBits k))) (ket c)) -
            tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c))‖ :=
          (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φ)
          (ket (zeroBits k))) (ket c) -
        OracleCircuit.eval C (tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c))‖ := by
          rw [map_sub, hcancel, hVφ]
    _ = ‖OracleCircuit.eval C (tensorQubits (tensorQubits φ (ket (zeroBits k))) (ket c)) -
        tensorQubits (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V φ)
          (ket (zeroBits k))) (ket c)‖ := norm_sub_rev _ _
    _ ≤ ε * ‖φ‖ := herr φ
    _ = ε * ‖ψ‖ := by rw [hφ_norm]

/-! ### Operator-norm bound on `sa.approxMatrix` and Taylor tail bound -/

/-- Helper: `Matrix.toEuclideanCLM` commutes with `NormedSpace.exp`. -/
private theorem toEuclideanCLM_exp' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  let f := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toRingHom
  have hcont : Continuous f :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hmap : f (NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)) =
      NormedSpace.exp (f (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)) := by
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hsum := NormedSpace.expSeries_summable' (𝕂 := ℂ)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)
    refine (hsum.hasSum.map f hcont).tsum_eq.symm.trans ?_
    dsimp only [Function.comp_def]
    simp_rw [map_inv_natCast_smul f ℂ ℂ, map_pow]
  have h1 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)) = NormedSpace.exp A := by
    simpa [f] using hmap
  simpa using congrArg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) h1.symm

/-- Matrix exponential addition formula for commuting matrices, via `toEuclideanCLM_exp'`. -/
theorem matrix_exp_add_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = B * A) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (A + B)) =
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp A * NormedSpace.exp B)
  rw [map_mul, toEuclideanCLM_exp', toEuclideanCLM_exp', toEuclideanCLM_exp', map_add]
  refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) ?_
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top])
  change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A * Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B =
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B * Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  rw [← map_mul, ← map_mul, h]

/-- Matrix exponential natural-number power formula, via `matrix_exp_add_of_commute`. -/
theorem matrix_exp_nsmul {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n ℂ) :
    NormedSpace.exp (r • A) = NormedSpace.exp A ^ r := by
  induction r with
  | zero => simp [NormedSpace.exp_zero]
  | succ r ih =>
    rw [succ_nsmul, matrix_exp_add_of_commute (by rw [smul_mul_assoc, mul_smul_comm]),
      ih, pow_succ]

/-- Operator norm of `sa.approxMatrix` is bounded by `blockAlpha m s b scale`, deduced directly
from unitarity of the sparse block-encoding circuit `ctrlSparseBlockEncode`. -/
theorem opNorm_approxMatrix_le_blockAlpha {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix‖ ≤
      blockAlpha m s b scale := by
  have hα_pos : 0 < blockAlpha m s b scale := blockAlpha_pos m s b sa.scale_pos
  refine ContinuousLinearMap.opNorm_le_bound _ hα_pos.le fun ψ ↦ ?_
  let reg := canonicalSparseReg m b
  let N := 1 + m + sparseAncillaCount m b
  set U := OracleCircuit.eval (ctrlSparseBlockEncode sa reg)
  let mkState : (Fin m → Bool) → (Fin N → Bool) := fun x ↦
    (splitBitsEquiv (1 + m) (sparseAncillaCount m b)).symm
      ((splitBitsEquiv 1 m).symm (fun _ ↦ true, x), zeroBits (sparseAncillaCount m b))
  have hmk_sys : ∀ x, mkState x ∘ reg.sys = x := by
    intro x; ext i
    dsimp only [Function.comp_apply, mkState, reg]
    have h1 : (canonicalSparseReg m b).sys i =
        Fin.castAdd (sparseAncillaCount m b) (Fin.natAdd 1 i) :=
      Fin.ext (by rw [canonicalSparseReg_sys_val]; simp)
    rw [h1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
  have hmk_clk : ∀ x, mkState x reg.clk = true := by
    intro x
    dsimp only [mkState, reg]
    have h1 : (canonicalSparseReg m b).clk =
        Fin.castAdd (sparseAncillaCount m b) (Fin.castAdd m (0 : Fin 1)) :=
      Fin.ext (by rw [canonicalSparseReg_clk_val]; rfl)
    rw [h1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
  have hmk_anc : ∀ x i, mkState x (reg.anc i) = false := by
    intro x i
    dsimp only [mkState, reg]
    have h1 : (canonicalSparseReg m b).anc i = Fin.natAdd (1 + m) i :=
      Fin.ext (by rw [canonicalSparseReg_anc_val]; simp)
    rw [h1, splitBitsEquiv_symm_natAdd, zeroBits_apply]
  have hmk_inj : Function.Injective mkState := fun x₁ x₂ h ↦ by
    have := congrArg (fun f ↦ f ∘ reg.sys) h
    simpa [hmk_sys] using this
  set init : Qubits N :=
    tensorQubits (tensorQubits (ket (fun _ : Fin 1 ↦ true)) ψ)
      (ket (zeroBits (sparseAncillaCount m b)))
  have hinit_sum : init = ∑ x : Fin m → Bool, ψ.ofLp x • ket (mkState x) := by
    dsimp only [init, mkState]
    conv_lhs => rw [← sum_smul_ket ψ]
    rw [tensorQubits_sum_right, tensorQubits_sum_left]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tensorQubits_smul_right, tensorQubits_smul_left, tensorQubits_ket, tensorQubits_ket]
  have hinit_norm : ‖init‖ = ‖ψ‖ := by
    dsimp only [init]
    rw [norm_tensorQubits, norm_tensorQubits, norm_ket, norm_ket, one_mul, mul_one]
  have hcoord : ∀ y : Fin m → Bool,
      (U init).ofLp (mkState y) =
        (-Complex.I / (blockAlpha m s b scale : ℂ)) *
          (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix ψ).ofLp y := by
    intro y
    rw [← inner_ket_eq_ofLp, hinit_sum, map_sum, inner_sum]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, inner_smul_right,
      ctrlSparseBlockEncode_block_clk_true sa reg (mkState x) (mkState y)
        (hmk_clk x) (hmk_anc x) (hmk_anc y)]
    · rw [hmk_sys, hmk_sys]; ring
    · intro w hns hna
      have hclk_w : w = reg.clk := by
        apply Fin.ext
        have h1 : ∀ i : Fin m, 1 + i.val ≠ w.val := fun i h ↦
          hns i (Fin.ext (by dsimp only [reg]; rw [canonicalSparseReg_sys_val]; exact h))
        have h2 : ∀ i : Fin (sparseAncillaCount m b), 1 + m + i.val ≠ w.val := fun i h ↦
          hna i (Fin.ext (by dsimp only [reg]; rw [canonicalSparseReg_anc_val]; exact h))
        have h0 : w.val = 0 := by
          by_contra hne0
          by_cases hlt : w.val < 1 + m
          · exact h1 ⟨w.val - 1, by omega⟩ (by dsimp; omega)
          · exact h2 ⟨w.val - (1 + m), by omega⟩ (by dsimp; omega)
        dsimp only [reg]
        rw [canonicalSparseReg_clk_val]; exact h0
      rw [hclk_w, hmk_clk, hmk_clk]
  have hsq : ‖(-Complex.I / (blockAlpha m s b scale : ℂ))‖ ^ 2 *
      ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    calc
      ‖(-Complex.I / (blockAlpha m s b scale : ℂ))‖ ^ 2 *
          ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix ψ‖ ^ 2
          = ∑ y : Fin m → Bool, ‖(U init).ofLp (mkState y)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hcoord y, norm_mul, mul_pow]
      _ = ∑ w ∈ Finset.univ.image mkState, ‖(U init).ofLp w‖ ^ 2 := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hmk_inj h)]
      _ ≤ ∑ w : Fin N → Bool, ‖(U init).ofLp w‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
      _ = ‖U init‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ = ‖ψ‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, hinit_norm]
  have hfac : ‖(-Complex.I / (blockAlpha m s b scale : ℂ))‖ = (blockAlpha m s b scale)⁻¹ := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
      one_div]
  rw [hfac, inv_pow] at hsq
  have hsq2 : ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix ψ‖ ^ 2 ≤
      (blockAlpha m s b scale * ‖ψ‖) ^ 2 := by
    rw [mul_pow]
    have hpos2 : 0 < (blockAlpha m s b scale) ^ 2 := pow_pos hα_pos 2
    have hmul := mul_le_mul_of_nonneg_left hsq hpos2.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos2.ne', one_mul] at hmul
    exact hmul
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix ψ),
    mul_nonneg hα_pos.le (norm_nonneg ψ)]

/-- Operator norm of `H - sa.approxMatrix` is bounded by `2 * s * scale * 2^{-b}`. -/
theorem opNorm_sub_approxMatrix_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (H - sa.approxMatrix)‖ ≤
      2 * (s : ℝ) * scale * (2 : ℝ) ^ (-(b : ℤ)) := by
  have hsp : (matrixSparsity (H - sa.approxMatrix) : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast sa.matrixSparsity_sub_approxMatrix_le
  have hherm : (H - sa.approxMatrix).IsHermitian := sa.isHermitian.sub sa.approxMatrix_isHermitian
  calc
    ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (H - sa.approxMatrix)‖
        ≤ (matrixSparsity (H - sa.approxMatrix) : ℝ) * maxNorm (H - sa.approxMatrix) :=
          opNorm_toEuclideanCLM_le_sparsity_mul_maxNorm hherm
    _ ≤ (s : ℝ) * (2 * scale * (2 : ℝ) ^ (-(b : ℤ))) :=
          mul_le_mul hsp sa.maxNorm_sub_approxMatrix_le (maxNorm_nonneg _) (by positivity)
    _ = 2 * (s : ℝ) * scale * (2 : ℝ) ^ (-(b : ℤ)) := by ring

/-- **Taylor truncation error bound**: for `K ≥ 1`, `Δt ≥ 0`, and `α Δt ≤ ln 2`,
`‖S_K(Δt, H̃) - exp(-i Δt H̃)‖_op ≤ 2 / (K + 1)!`. -/
theorem opNorm_taylorTrunc_sub_exp_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    {K : ℕ} (hK : 1 ≤ K) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hz1 : blockAlpha m s b scale * Δt ≤ Real.log 2) :
    ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (taylorTruncMatrix Δt sa.approxMatrix K -
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • sa.approxMatrix))‖ ≤
      2 / ((K + 1).factorial : ℝ) := by
  set A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := (-Complex.I * (Δt : ℂ)) • sa.approxMatrix
  set T : Qubits m →L[ℂ] Qubits m := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) A
  have hT_norm : ‖T‖ ≤ 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    calc
      ‖T‖ = ‖(-Complex.I * (Δt : ℂ)) •
              Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix‖ := by
            simp [T, A, map_smul]
      _ = Δt * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) sa.approxMatrix‖ := by
            rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hΔt]
      _ ≤ Δt * blockAlpha m s b scale :=
            mul_le_mul_of_nonneg_left (opNorm_approxMatrix_le_blockAlpha sa) hΔt
      _ = blockAlpha m s b scale * Δt := mul_comm _ _
      _ ≤ Real.log 2 := hz1
      _ ≤ 1 := hlog2
  have hS_eq : Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (taylorTruncMatrix Δt sa.approxMatrix K) =
      ∑ n ∈ Finset.range (K + 1), ((n.factorial : ℂ)⁻¹) • (T ^ n) :=
    toEuclideanCLM_taylorTruncMatrix Δt sa.approxMatrix K
  have hexp_eq : Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp T := toEuclideanCLM_exp' A
  rw [map_sub, hS_eq, hexp_eq]
  have hhasSum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (T ^ n)) (NormedSpace.exp T) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) T).hasSum
  have htend : Tendsto
      (fun N : ℕ ↦ ‖(∑ n ∈ Finset.range (K + 1), ((n.factorial : ℂ)⁻¹) • (T ^ n)) -
        (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (T ^ n))‖)
      atTop (𝓝 ‖(∑ n ∈ Finset.range (K + 1), ((n.factorial : ℂ)⁻¹) • (T ^ n)) -
        NormedSpace.exp T‖) :=
    (tendsto_const_nhds.sub hhasSum.tendsto_sum_nat).norm
  have hfac_ge : ∀ j : ℕ, (K + 1).factorial * 2 ^ j ≤ (K + 1 + j).factorial := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : K + 1 + (j + 1) = (K + 1 + j) + 1 := by omega
      rw [heq, Nat.factorial_succ, pow_succ]
      calc
        (K + 1).factorial * (2 ^ j * 2) = ((K + 1).factorial * 2 ^ j) * 2 := by ring
        _ ≤ (K + 1 + j).factorial * (K + 1 + j + 1) := Nat.mul_le_mul ih (by omega)
        _ = (K + 1 + j + 1) * (K + 1 + j).factorial := Nat.mul_comm _ _
  have hgeom_sum : ∀ M : ℕ, (∑ j ∈ Finset.range M, ((1 : ℝ) / 2) ^ j) ≤ 2 := by
    intro M
    have hclosed : ∀ M : ℕ, (∑ j ∈ Finset.range M, ((1 : ℝ) / 2) ^ j) =
        2 - 2 * ((1 : ℝ) / 2) ^ M := by
      intro M
      induction M with
      | zero => norm_num
      | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hclosed M]
    have : (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ M := by positivity
    linarith
  refine le_of_tendsto htend (Filter.eventually_ge_atTop (K + 1) |>.mono fun N hN ↦ ?_)
  have hdiff : (∑ n ∈ Finset.range (K + 1), ((n.factorial : ℂ)⁻¹) • (T ^ n)) -
      (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (T ^ n)) =
      -(∑ n ∈ Finset.Ico (K + 1) N, ((n.factorial : ℂ)⁻¹) • (T ^ n)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hN]; abel
  rw [hdiff, norm_neg]
  calc
    ‖∑ n ∈ Finset.Ico (K + 1) N, ((n.factorial : ℂ)⁻¹) • (T ^ n)‖
        ≤ ∑ n ∈ Finset.Ico (K + 1) N, ‖((n.factorial : ℂ)⁻¹) • (T ^ n)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico (K + 1) N,
          (1 / ((K + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ (n - (K + 1))) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnK : K + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hTpow : ‖T ^ n‖ ≤ 1 := le_trans (norm_pow_le' T (by omega))
            (by
              rw [show (1 : ℝ) = 1 ^ n from (one_pow n).symm]
              exact pow_le_pow_left₀ (norm_nonneg _) hT_norm n)
          have hfac_n : ((K + 1).factorial : ℝ) * (2 : ℝ) ^ (n - (K + 1)) ≤ (n.factorial : ℝ) := by
            have h1 := hfac_ge (n - (K + 1))
            have h2 : K + 1 + (n - (K + 1)) = n := by omega
            rw [h2] at h1
            exact_mod_cast h1
          rw [norm_smul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
          calc
            ‖T ^ n‖ / (n.factorial : ℝ)
                ≤ 1 / (n.factorial : ℝ) := div_le_div_of_nonneg_right hTpow (by positivity)
            _ ≤ 1 / (((K + 1).factorial : ℝ) * (2 : ℝ) ^ (n - (K + 1))) :=
                one_div_le_one_div_of_le (by positivity) hfac_n
            _ = (1 / ((K + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ (n - (K + 1))) := by
                rw [_root_.one_div_pow]; field_simp
    _ = (1 / ((K + 1).factorial : ℝ)) * ∑ j ∈ Finset.range (N - (K + 1)), ((1 : ℝ) / 2) ^ j := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_nbij (fun n ↦ n - (K + 1)) ?_ ?_ ?_ ?_
          · intro n hn
            have hn' := Finset.mem_Ico.mp hn
            exact Finset.mem_range.mpr (by omega)
          · intro n₁ h₁ n₂ h₂ heq
            have h1' := Finset.mem_Ico.mp h₁
            have h2' := Finset.mem_Ico.mp h₂
            dsimp only at heq
            omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨K + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
          · intro _ _; rfl
    _ ≤ (1 / ((K + 1).factorial : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (hgeom_sum _) (by positivity)
    _ = 2 / ((K + 1).factorial : ℝ) := by ring

/-! ### Elementary `O(log M / log log M)` Taylor truncation order -/

/-- Explicit Taylor truncation order `K(M) = ⌈6 log M / log log M⌉ + 2`. -/
noncomputable def taylorOrder (M : ℝ) : ℕ :=
  Nat.ceil (6 * Real.log M / Real.log (Real.log M)) + 2

/-- For every `M ≥ e^e`, `K = taylorOrder M` satisfies `1 ≤ K`, `2 / (K + 1)! ≤ 1 / M²`, and
`K ≤ 9 log M / log log M`. -/
theorem taylorOrder_spec {M : ℝ} (hM : Real.exp (Real.exp 1) ≤ M) :
    1 ≤ taylorOrder M ∧
    2 / (((taylorOrder M + 1).factorial : ℝ)) ≤ 1 / M ^ 2 ∧
    (taylorOrder M : ℝ) ≤ 9 * Real.log M / Real.log (Real.log M) := by
  set L := Real.log M
  set LL := Real.log L
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hM
  have hM_gt2 : 2 < M := by
    have h1 : 2 < Real.exp (Real.exp 1) := by
      calc (2 : ℝ) < Real.exp 1 := he_gt2
        _ < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hL_ge : Real.exp 1 ≤ L := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hM
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
  have hLL_ge1 : 1 ≤ LL := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 1) hL_ge
  have hLL_pos : 0 < LL := lt_of_lt_of_le zero_lt_one hLL_ge1
  have hlog_LL : Real.log LL ≤ LL / 2 := by
    have h1 : Real.log (LL / 2) ≤ LL / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) he_gt2.le
        _ = 1 := Real.log_exp 1
    have hmul : Real.log LL = Real.log 2 + Real.log (LL / 2) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      congr 1; ring
    linarith
  have hlog6 : 1 ≤ Real.log 6 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 6 := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hL_div_LL : Real.exp 1 ≤ L / LL := by
    have h1 : Real.log (L / Real.exp 1) ≤ L / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hL_pos (Real.exp_pos 1))
    rw [Real.log_div hL_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    rw [le_div_iff₀ hLL_pos]
    have h2 : LL * Real.exp 1 ≤ (L / Real.exp 1) * Real.exp 1 :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 1).le
    rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at h2
    linarith
  set K := taylorOrder M
  have hK1 : 1 ≤ K := by dsimp [K, taylorOrder]; omega
  set n := K + 1
  have hn_ge : 6 * L / LL ≤ (n : ℝ) := by
    have hceil : 6 * L / LL ≤ (Nat.ceil (6 * L / LL) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (6 * L / LL) : ℝ) ≤ (n : ℝ) := by
      dsimp [n, K, taylorOrder]; push_cast; linarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n, K, taylorOrder]; positivity
  have hlog_n_div_e : LL / 2 ≤ Real.log ((n : ℝ) / Real.exp 1) := by
    have h1 : 6 * (L / LL) / Real.exp 1 ≤ (n : ℝ) / Real.exp 1 := by
      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos 1).le
      linarith [show 6 * (L / LL) = 6 * L / LL by ring]
    have hpos1 : 0 < 6 * (L / LL) / Real.exp 1 := by positivity
    calc
      LL / 2 ≤ (Real.log 6 - 1) + (LL - Real.log LL) := by linarith
      _ = Real.log (6 * (L / LL) / Real.exp 1) := by
            rw [Real.log_div (by positivity) (Real.exp_pos 1).ne',
              Real.log_mul (by norm_num) (div_pos hL_pos hLL_pos).ne',
              Real.log_div hL_pos.ne' hLL_pos.ne', Real.log_exp]
            ring
      _ ≤ Real.log ((n : ℝ) / Real.exp 1) := Real.log_le_log hpos1 h1
  have hM3_le_pow : M ^ 3 ≤ ((n : ℝ) / Real.exp 1) ^ n := by
    have hexp_ge : 3 * L ≤ (n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) := by
      calc
        3 * L = (6 * L / LL) * (LL / 2) := by field_simp [hLL_pos.ne']; ring
        _ ≤ (n : ℝ) * (LL / 2) := mul_le_mul_of_nonneg_right hn_ge (by linarith)
        _ ≤ (n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) :=
              mul_le_mul_of_nonneg_left hlog_n_div_e hn_pos.le
    calc
      M ^ 3 = Real.exp (3 * L) := by
            symm
            rw [show (3 : ℝ) * L = ((3 : ℕ) : ℝ) * Real.log M by rfl,
              Real.exp_nat_mul, Real.exp_log hM_pos]
      _ ≤ Real.exp ((n : ℝ) * Real.log ((n : ℝ) / Real.exp 1)) := Real.exp_le_exp.mpr hexp_ge
      _ = ((n : ℝ) / Real.exp 1) ^ n := by
            rw [Real.exp_nat_mul, Real.exp_log (div_pos hn_pos (Real.exp_pos 1))]
  have hpow_le_fac : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    have hsum : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
      have hle := Real.sum_le_exp_of_nonneg hn_pos.le (n + 1)
      have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact le_trans hterm hle
    have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_n] at hsum
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
    rw [div_le_iff₀ (by positivity)] at hsum
    linarith
  have hfac_ge : 2 * M ^ 2 ≤ (n.factorial : ℝ) := by
    have : 2 * M ^ 2 ≤ M ^ 3 := by nlinarith
    linarith
  have herr_le : 2 / (n.factorial : ℝ) ≤ 1 / M ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hK_le : (K : ℝ) ≤ 9 * L / LL := by
    have hceil_lt : (Nat.ceil (6 * L / LL) : ℝ) < 6 * L / LL + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (3 : ℝ) ≤ 3 * (L / LL) := by nlinarith
    have hK_eq : (K : ℝ) = (Nat.ceil (6 * L / LL) : ℝ) + 2 := by
      dsimp [K, taylorOrder]; push_cast; ring
    have h9 : 9 * L / LL = 6 * L / LL + 3 * (L / LL) := by ring
    linarith
  exact ⟨hK1, herr_le, hK_le⟩

/-! ### Controlled sparse Hamiltonian simulation for arbitrary `t : ℝ` -/

/-- Number of Taylor segments `r(α, t) = max 1 ⌈α |t| / ln 2⌉`. -/
noncomputable def hamSimSegments (m s b : ℕ) (scale t : ℝ) : ℕ :=
  max 1 (Nat.ceil (blockAlpha m s b scale * |t| / Real.log 2))

/-- Taylor truncation order chosen for a controlled simulation of `exp(-i t H)` to error `ε` with
floor `M_floor`. -/
noncomputable def hamSimOrder (m s b : ℕ) (scale t ε M_floor : ℝ) : ℕ :=
  let r := hamSimSegments m s b scale t
  taylorOrder (max (Real.exp (Real.exp 1)) (max M_floor (6 * (r : ℝ) / ε)))

/-- 1-qubit-controlled simulation circuit for `exp(-i t H)` on `m + A_seg + 1` qubits for ANY
`t : ℝ`, using `OracleCircuit.sparseOracles sa` (exact identity on `ctrl = false`). -/
noncomputable def ctrlHamiltonianSimCircuit {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (t : ℝ) (r K : ℕ) :
    OracleCircuit (OracleCircuit.sparseOracles sa) (m + taylorSegmentAncillas m b K + 1) :=
  let Δt : ℝ := |t| / (r : ℝ)
  let seg := ctrlTaylorSegmentOAA sa K (blockAlpha m s b scale * Δt)
  let posCirc := repeatCircuit seg r
  if 0 ≤ t then posCirc else OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) posCirc

theorem queryCount_ctrlHamiltonianSimCircuit {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (t : ℝ) (r K : ℕ) :
    OracleCircuit.queryCount (ctrlHamiltonianSimCircuit sa t r K) = 12 * r * K := by
  unfold ctrlHamiltonianSimCircuit
  split_ifs <;> simp [queryCount_ctrlTaylorSegmentOAA] <;> ring

theorem gateCount_ctrlHamiltonianSimCircuit_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (t : ℝ) (r K : ℕ) :
    OracleCircuit.gateCount (ctrlHamiltonianSimCircuit sa t r K) ≤
      r * (K * (51 * m + 144 * b + 483) + 16) := by
  unfold ctrlHamiltonianSimCircuit
  split_ifs
  · simp only [gateCount_repeatCircuit]
    exact Nat.mul_le_mul_left r (gateCount_ctrlTaylorSegmentOAA_le sa K _)
  · simp only [OracleCircuit.gateCount_inv, gateCount_repeatCircuit]
    exact Nat.mul_le_mul_left r (gateCount_ctrlTaylorSegmentOAA_le sa K _)

/-- Exact identity of `ctrlHamiltonianSimCircuit` on `ctrl = false` and zeroed ancillas. -/
theorem ctrlHamiltonianSimCircuit_eval_ctrl_false {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (t : ℝ) (r K : ℕ) (ψ : Qubits m) :
    OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K)
      (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ false))) =
      tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ false)) := by
  unfold ctrlHamiltonianSimCircuit
  set Δt : ℝ := |t| / (r : ℝ)
  have hpos : OracleCircuit.eval
      (repeatCircuit (ctrlTaylorSegmentOAA sa K (blockAlpha m s b scale * Δt)) r)
      (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ false))) =
      tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ false)) :=
    repeatCircuit_ctrl_eval_id _ _ (ctrlTaylorSegmentOAA_eval_ctrl_false sa K _) r ψ
  split_ifs
  · exact hpos
  · conv_lhs => arg 2; rw [← hpos]
    exact oracleCircuit_inv_cancel (OracleCircuit.sparseOracles_inv_closed sa) _ _

/-- **General controlled sparse Hamiltonian simulation error theorem**: for any `t : ℝ`, `r ≥ 1`
with `α |t| / r ≤ ln 2`, `K ≥ 1` with `2 / (K + 1)! ≤ δ ≤ 1/2`, and any `ψ : Qubits m`,
`ctrlHamiltonianSimCircuit sa t r K` approximates `exp(-i t H)` on `ctrl = true` within error
`(r * √(8 δ) + 2 * s * |t| * scale * 2^{-b}) * ‖ψ‖`. -/
theorem ctrlHamiltonianSimCircuit_error_ctrl_true {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (t : ℝ) {r K : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hstep_len : blockAlpha m s b scale * (|t| / (r : ℝ)) ≤ Real.log 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hK_err : 2 / ((K + 1).factorial : ℝ) ≤ δ)
    (ψ : Qubits m) :
    ‖OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K)
        (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))) -
      tensorQubits
        (tensorQubits
          (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ)
          (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ true))‖ ≤
      ((r : ℝ) * Real.sqrt (8 * δ) +
        2 * (s : ℝ) * |t| * scale * (2 : ℝ) ^ (-(b : ℤ))) * ‖ψ‖ := by
  set Δt : ℝ := |t| / (r : ℝ)
  have hΔt : 0 ≤ Δt := div_nonneg (abs_nonneg t) (by positivity)
  set V := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • sa.approxMatrix)
  have hV_unit : V ∈ unitaryGroup (Fin m → Bool) ℂ :=
    exp_neg_I_smul_mem_unitaryGroup sa.approxMatrix_isHermitian Δt
  have htrunc : ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (taylorTruncMatrix Δt sa.approxMatrix K - V)‖ ≤ δ :=
    le_trans (opNorm_taylorTrunc_sub_exp_le sa hK hΔt hstep_len) hK_err
  have hpos_err : ∀ φ : Qubits m,
      ‖OracleCircuit.eval
          (repeatCircuit (ctrlTaylorSegmentOAA sa K (blockAlpha m s b scale * Δt)) r)
          (tensorQubits (tensorQubits φ (ket (zeroBits (taylorSegmentAncillas m b K))))
            (ket (fun _ : Fin 1 ↦ true))) -
        tensorQubits
          (tensorQubits
            (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix)) φ)
            (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))‖ ≤
        (r : ℝ) * Real.sqrt (8 * δ) * ‖φ‖ := by
    intro φ
    have hVpow : V ^ r = NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix) := by
      have hnat : V ^ r =
          NormedSpace.exp ((r : ℕ) • ((-Complex.I * (Δt : ℂ)) • sa.approxMatrix)) := by
        dsimp only [V]
        exact (matrix_exp_nsmul r ((-Complex.I * (Δt : ℂ)) • sa.approxMatrix)).symm
      rw [hnat]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Δt]
      push_cast
      field_simp [hr0]
    rw [← hVpow]
    exact repeatCircuit_ctrl_error_le _ _ V hV_unit
      (ctrlTaylorSegmentOAA_error_ctrl_true sa K hΔt hstep_len hδ0 hδ1 htrunc) r φ
  have happrox_err :
      ‖OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K)
          (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
            (ket (fun _ : Fin 1 ↦ true))) -
        tensorQubits
          (tensorQubits
            (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix)) ψ)
            (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))‖ ≤
        (r : ℝ) * Real.sqrt (8 * δ) * ‖ψ‖ := by
    unfold ctrlHamiltonianSimCircuit
    split_ifs with ht
    · have habs : |t| = t := abs_of_nonneg ht
      simpa [Δt, habs] using hpos_err ψ
    · have habs : |t| = -t := abs_of_neg (lt_of_not_ge ht)
      have hU_unit : NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix) ∈
          unitaryGroup (Fin m → Bool) ℂ :=
        exp_neg_I_smul_mem_unitaryGroup sa.approxMatrix_isHermitian |t|
      have hconj : (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix))ᴴ =
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) := by
        have h1 : (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix))ᴴ *
            NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hU_unit
        have h3 : NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) = 1 := by
          rw [← matrix_exp_add_of_commute (by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]),
            ← add_smul, habs]
          simp
        calc
          (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix))ᴴ
              = (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix))ᴴ * 1 :=
                (mul_one _).symm
          _ = (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix))ᴴ *
                (NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix) *
                  NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix)) := by rw [h3]
          _ = ((NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix))ᴴ *
                NormedSpace.exp ((-Complex.I * ((|t| : ℝ) : ℂ)) • sa.approxMatrix)) *
                NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) :=
                  (Matrix.mul_assoc _ _ _).symm
          _ = NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) := by rw [h1, one_mul]
      rw [← hconj]
      exact inv_ctrl_error_le (OracleCircuit.sparseOracles_inv_closed sa) _ _ _ hU_unit hpos_err ψ
  -- Combine with Duhamel perturbation `exp(-i t H̃)` vs `exp(-i t H)`
  have hduhamel :
      ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix)) ψ -
        Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ‖ ≤
      2 * (s : ℝ) * |t| * scale * (2 : ℝ) ^ (-(b : ℤ)) * ‖ψ‖ := by
    have hpert : ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))‖ ≤
        |t| * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (H - sa.approxMatrix)‖ := by
      by_cases ht : 0 ≤ t
      · rw [abs_of_nonneg ht]
        have h1 := opNorm_exp_neg_I_sub_le sa.approxMatrix_isHermitian sa.isHermitian ht
        rw [show sa.approxMatrix - H = -(H - sa.approxMatrix) by abel, map_neg, norm_neg] at h1
        exact h1
      · have ht' : 0 ≤ -t := by linarith
        rw [abs_of_neg (lt_of_not_ge ht)]
        have h1 := opNorm_exp_neg_I_sub_le (sa.approxMatrix_isHermitian.neg)
          (sa.isHermitian.neg) ht'
        have heq1 : (-Complex.I * ((-t : ℝ) : ℂ)) • (-sa.approxMatrix) =
            (-Complex.I * (t : ℂ)) • sa.approxMatrix := by
          push_cast; rw [mul_neg, neg_smul, smul_neg, neg_neg]
        have heq2 : (-Complex.I * ((-t : ℝ) : ℂ)) • (-H) =
            (-Complex.I * (t : ℂ)) • H := by
          push_cast; rw [mul_neg, neg_smul, smul_neg, neg_neg]
        rw [heq1, heq2, show -sa.approxMatrix - -H = H - sa.approxMatrix by abel] at h1
        exact h1
    have hsub_apply : Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix)) ψ -
        Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ =
        Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ := by
      rw [map_sub]; rfl
    rw [hsub_apply]
    calc
      ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ‖
          ≤ ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix) -
                NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))‖ * ‖ψ‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|t| * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (H - sa.approxMatrix)‖) *
            ‖ψ‖ := mul_le_mul_of_nonneg_right hpert (norm_nonneg _)
      _ ≤ (|t| * (2 * (s : ℝ) * scale * (2 : ℝ) ^ (-(b : ℤ)))) * ‖ψ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (opNorm_sub_approxMatrix_le sa) (abs_nonneg t))
              (norm_nonneg _)
      _ = 2 * (s : ℝ) * |t| * scale * (2 : ℝ) ^ (-(b : ℤ)) * ‖ψ‖ := by ring
  set Uapprox := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • sa.approxMatrix)) ψ
  set U := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ
  have htri : OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K)
        (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))) -
      tensorQubits (tensorQubits U (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ true)) =
      (OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K)
        (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))) -
        tensorQubits (tensorQubits Uapprox (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))) +
      tensorQubits (tensorQubits (Uapprox - U) (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ true)) := by
    rw [tensorQubits_sub_left, tensorQubits_sub_left]; abel
  rw [htri]
  calc
    ‖(OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K) _ -
        tensorQubits (tensorQubits Uapprox _) _) +
      tensorQubits (tensorQubits (Uapprox - U) _) _‖
        ≤ ‖OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K) _ -
            tensorQubits (tensorQubits Uapprox _) _‖ +
          ‖tensorQubits (tensorQubits (Uapprox - U) _) _‖ := norm_add_le _ _
    _ = ‖OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K) _ -
            tensorQubits (tensorQubits Uapprox _) _‖ + ‖Uapprox - U‖ := by
          rw [norm_tensorQubits, norm_tensorQubits, norm_ket, norm_ket, mul_one, mul_one]
    _ ≤ (r : ℝ) * Real.sqrt (8 * δ) * ‖ψ‖ +
          2 * (s : ℝ) * |t| * scale * (2 : ℝ) ^ (-(b : ℤ)) * ‖ψ‖ :=
          add_le_add happrox_err hduhamel
    _ = ((r : ℝ) * Real.sqrt (8 * δ) +
          2 * (s : ℝ) * |t| * scale * (2 : ℝ) ^ (-(b : ℤ))) * ‖ψ‖ := by ring

/-! ### Helper inequality `1 / 2 < Real.log 2` and Lemma 2 (`eq:lemmasimulation`) -/

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have he := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h2

/-- **Controlled sparse Hamiltonian simulation (Berry–Childs–Cleve–Kothari–Somma 2015)** for
arbitrary `t : ℝ` and arbitrary precision width `b` satisfying `4 τ · 2^{-b} ≤ ε`. -/
theorem ctrl_hamiltonian_simulation :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {m s b : ℕ} {scale : ℝ} {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
      (sa : SparseAccess H s b scale) (t ε : ℝ),
      1 ≤ s → 0 < ε →
      let τ := max 1 ((s : ℝ) * |t| * scale)
      Real.exp (Real.exp 1) ≤ τ / ε →
      4 * ((s : ℝ) * |t| * scale) * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
      ∃ (anc : ℕ) (C : OracleCircuit (OracleCircuit.sparseOracles sa) (m + anc + 1)),
        (anc : ℝ) ≤
          C_G * τ * ((m : ℝ) + (b : ℝ) + 1) * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) ∧
        (OracleCircuit.queryCount C : ℝ) ≤
          C_Q * τ * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) ∧
        (OracleCircuit.gateCount C : ℝ) ≤
          C_G * τ * ((m : ℝ) + (b : ℝ) + 1) * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) ∧
        (∀ ψ : Qubits m,
          OracleCircuit.eval C
            (tensorQubits (tensorQubits ψ (ket (zeroBits anc))) (ket (fun _ : Fin 1 ↦ false))) =
            tensorQubits (tensorQubits ψ (ket (zeroBits anc))) (ket (fun _ : Fin 1 ↦ false))) ∧
        (∀ ψ : Qubits m,
          ‖OracleCircuit.eval C
              (tensorQubits (tensorQubits ψ (ket (zeroBits anc))) (ket (fun _ : Fin 1 ↦ true))) -
            tensorQubits
              (tensorQubits
                (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                  (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ)
                (ket (zeroBits anc)))
              (ket (fun _ : Fin 1 ↦ true))‖ ≤ ε * ‖ψ‖) := by
  refine ⟨5508, 229041, by norm_num, by norm_num, ?_⟩
  intro m s b scale H sa t ε hs hε τ hratio hb
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hτ_ge : (s : ℝ) * |t| * scale ≤ τ := le_max_right _ _
  have hα_le : blockAlpha m s b scale ≤ 8 * (s : ℝ) * scale :=
    blockAlpha_le m hs b sa.scale_pos
  set r := hamSimSegments m s b scale t
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ge : blockAlpha m s b scale * |t| / Real.log 2 ≤ (r : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hstep_len : blockAlpha m s b scale * (|t| / (r : ℝ)) ≤ Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
    rw [mul_div_assoc', div_le_iff₀ hr_pos]
    rw [div_le_iff₀ hlog2_pos] at hr_ge
    linarith
  have hr_le : (r : ℝ) ≤ 17 * τ := by
    have hceil_lt : (Nat.ceil (blockAlpha m s b scale * |t| / Real.log 2) : ℝ) <
        blockAlpha m s b scale * |t| / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (blockAlpha_pos m s b sa.scale_pos).le
        (abs_nonneg t)) (lt_trans (by norm_num) half_lt_log_two).le)
    have hdiv_le : blockAlpha m s b scale * |t| / Real.log 2 ≤ 16 * τ := by
      have hnum : blockAlpha m s b scale * |t| ≤ 8 * τ := by
        calc blockAlpha m s b scale * |t| ≤ (8 * (s : ℝ) * scale) * |t| :=
              mul_le_mul_of_nonneg_right hα_le (abs_nonneg t)
          _ = 8 * ((s : ℝ) * |t| * scale) := by ring
          _ ≤ 8 * τ := by linarith
      rw [div_le_iff₀ (lt_trans (by norm_num) half_lt_log_two)]
      have : 8 * τ ≤ 16 * τ * (1 / 2) := by linarith
      nlinarith [half_lt_log_two]
    dsimp only [r, hamSimSegments]
    by_cases h1 : 1 ≤ Nat.ceil (blockAlpha m s b scale * |t| / Real.log 2)
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left (by omega)]; push_cast; linarith
  set M := max (τ / ε) (6 * (r : ℝ) / ε)
  have hM_ge_ratio : τ / ε ≤ M := le_max_left _ _
  have hM_ge_ee : Real.exp (Real.exp 1) ≤ M := le_trans hratio hM_ge_ratio
  have hM_ge_6r : 6 * (r : ℝ) / ε ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hM_ge_ee
  have hee_gt12 : (12 : ℝ) < Real.exp (Real.exp 1) := by
    have he27 : (2.7 : ℝ) < Real.exp 1 := by
      have h1 : (2.7 : ℝ) < 1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 := by norm_num
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    have h3 : (12 : ℝ) < Real.exp 2.7 := by
      have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2.7) 6
      simp [Finset.sum_range_succ, Nat.factorial] at h4
      norm_num at h4
      linarith
    exact lt_trans h3 (Real.exp_lt_exp.mpr he27)
  have hM_le_cube : M ≤ (τ / ε) ^ 3 := by
    have hratio_gt12 : (12 : ℝ) < τ / ε := lt_of_lt_of_le hee_gt12 hratio
    have hsq1 : (1 : ℝ) ≤ (τ / ε) ^ 2 := by nlinarith
    have h1 : τ / ε ≤ (τ / ε) ^ 3 := by nlinarith
    have h2 : 6 * (r : ℝ) / ε ≤ (τ / ε) ^ 3 := by
      have h6r : 6 * (r : ℝ) / ε ≤ 102 * (τ / ε) := by
        rw [div_le_iff₀ hε]
        have : 6 * (r : ℝ) ≤ 102 * τ := by linarith
        calc 6 * (r : ℝ) ≤ 102 * τ := this
          _ = 102 * (τ / ε) * ε := by field_simp [hε.ne']
      have hsq : (102 : ℝ) ≤ (τ / ε) ^ 2 := by nlinarith
      nlinarith
    exact max_le h1 h2
  set K := taylorOrder M
  obtain ⟨hK1, hK_err, hK_le⟩ := taylorOrder_spec hM_ge_ee
  have hL_pos : 0 < Real.log (τ / ε) := by
    have : 1 < τ / ε := lt_trans (by norm_num) (lt_of_lt_of_le hee_gt12 hratio)
    exact Real.log_pos this
  have hLL_pos : 0 < Real.log (Real.log (τ / ε)) := by
    have hL_ge_e : Real.exp 1 ≤ Real.log (τ / ε) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (τ / ε) := Real.log_le_log (Real.exp_pos _) hratio
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    exact Real.log_pos (lt_of_lt_of_le he1 hL_ge_e)
  have hK_bound : (K : ℝ) ≤ 27 * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by
    have hlogM_le : Real.log M ≤ 3 * Real.log (τ / ε) := by
      calc Real.log M ≤ Real.log ((τ / ε) ^ 3) := Real.log_le_log hM_pos hM_le_cube
        _ = 3 * Real.log (τ / ε) := by rw [Real.log_pow]; norm_num
    have hLL_le : Real.log (Real.log (τ / ε)) ≤ Real.log (Real.log M) :=
      Real.log_le_log hL_pos (Real.log_le_log (by linarith [hee_gt12]) hM_ge_ratio)
    calc
      (K : ℝ) ≤ 9 * Real.log M / Real.log (Real.log M) := hK_le
      _ ≤ 9 * (3 * Real.log (τ / ε)) / Real.log (Real.log (τ / ε)) := by
            refine div_le_div₀ (by positivity) (by linarith) hLL_pos hLL_le
      _ = 27 * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by ring
  refine ⟨taylorSegmentAncillas m b K, ctrlHamiltonianSimCircuit sa t r K, ?_, ?_, ?_,
    ctrlHamiltonianSimCircuit_eval_ctrl_false sa t r K, ?_⟩
  · -- Ancilla count bound
    have hanc_le : (taylorSegmentAncillas m b K : ℝ) ≤
        25 * (K : ℝ) * ((m : ℝ) + (b : ℝ) + 1) := by
      have hnat : taylorSegmentAncillas m b K ≤ 25 * K * (m + b + 1) :=
        taylorSegmentAncillas_le m b K hK1
      exact_mod_cast hnat
    have h1_le_τ : 1 ≤ τ := hτ1
    calc
      (taylorSegmentAncillas m b K : ℝ)
          ≤ 25 * (K : ℝ) * ((m : ℝ) + (b : ℝ) + 1) := hanc_le
      _ ≤ 25 * (27 * Real.log (τ / ε) / Real.log (Real.log (τ / ε))) *
            ((m : ℝ) + (b : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_bound (by norm_num)) (by positivity)
      _ = 675 * 1 * ((m : ℝ) + (b : ℝ) + 1) * Real.log (τ / ε) /
            Real.log (Real.log (τ / ε)) := by ring
      _ ≤ 229041 * τ * ((m : ℝ) + (b : ℝ) + 1) * Real.log (τ / ε) /
            Real.log (Real.log (τ / ε)) := by
            have hfrac_nn : 0 ≤ Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by positivity
            have hmb_nn : 0 ≤ (m : ℝ) + (b : ℝ) + 1 := by positivity
            have h675 : 675 * (1 : ℝ) ≤ 229041 * τ := by linarith
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h675 hmb_nn) hfrac_nn
            linarith [mul_div_assoc (675 * 1 * ((m : ℝ) + (b : ℝ) + 1)) (Real.log (τ / ε))
              (Real.log (Real.log (τ / ε))),
              mul_div_assoc (229041 * τ * ((m : ℝ) + (b : ℝ) + 1)) (Real.log (τ / ε))
              (Real.log (Real.log (τ / ε)))]
  · -- Query complexity bound
    rw [queryCount_ctrlHamiltonianSimCircuit]
    push_cast
    calc
      12 * (r : ℝ) * (K : ℝ)
          ≤ 12 * (17 * τ) * (27 * Real.log (τ / ε) / Real.log (Real.log (τ / ε))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hK_bound
              (by positivity) (by positivity)
      _ = 5508 * τ * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by ring
  · -- Gate complexity bound
    have hgc : (OracleCircuit.gateCount (ctrlHamiltonianSimCircuit sa t r K) : ℝ) ≤
        (r : ℝ) * ((K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 483) + 16) := by
      exact_mod_cast gateCount_ctrlHamiltonianSimCircuit_le sa t r K
    have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    calc
      (OracleCircuit.gateCount (ctrlHamiltonianSimCircuit sa t r K) : ℝ)
          ≤ (r : ℝ) * ((K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 483) + 16 * (K : ℝ)) := by
            nlinarith
      _ = (r : ℝ) * (K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 499) := by ring
      _ ≤ (17 * τ) * (27 * Real.log (τ / ε) / Real.log (Real.log (τ / ε))) *
            (499 * ((m : ℝ) + (b : ℝ) + 1)) := by
            have hlin : 51 * (m : ℝ) + 144 * (b : ℝ) + 499 ≤ 499 * ((m : ℝ) + (b : ℝ) + 1) := by
              have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
              linarith
            refine mul_le_mul
              (mul_le_mul hr_le hK_bound (by positivity) (by positivity))
              hlin (by positivity) (by positivity)
      _ = 229041 * τ * ((m : ℝ) + (b : ℝ) + 1) * Real.log (τ / ε) /
            Real.log (Real.log (τ / ε)) := by ring
  · -- Approximation error bound
    intro ψ
    set δ := 1 / M ^ 2
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (12 : ℝ) < M := lt_of_lt_of_le hee_gt12 hM_ge_ee
      nlinarith
    have herr1 := ctrlHamiltonianSimCircuit_error_ctrl_true sa t hr1 hK1 hstep_len hδ0 hδ1
      hK_err ψ
    have hoaa_le : (r : ℝ) * Real.sqrt (8 * δ) ≤ ε / 2 := by
      have hsq : 8 * δ ≤ (ε / (2 * (r : ℝ))) ^ 2 := by
        dsimp only [δ]
        have hM_sq : (6 * (r : ℝ) / ε) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM_ge_6r 2
        have hinv : 1 / M ^ 2 ≤ ε ^ 2 / (36 * (r : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (6 * (r : ℝ) / ε) ^ 2 = 36 * (r : ℝ) ^ 2 / ε ^ 2 := by ring
          rw [this, div_le_iff₀ (by positivity)] at hM_sq
          linarith
        calc
          8 * (1 / M ^ 2) ≤ 8 * (ε ^ 2 / (36 * (r : ℝ) ^ 2)) := by linarith
          _ ≤ 9 * (ε ^ 2 / (36 * (r : ℝ) ^ 2)) := by
              have : 0 ≤ ε ^ 2 / (36 * (r : ℝ) ^ 2) := by positivity
              linarith
          _ = (ε / (2 * (r : ℝ))) ^ 2 := by field_simp [hr_pos.ne']; ring
      have hsqrt_le : Real.sqrt (8 * δ) ≤ ε / (2 * (r : ℝ)) := by
        calc Real.sqrt (8 * δ) ≤ Real.sqrt ((ε / (2 * (r : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ε / (2 * (r : ℝ)) := Real.sqrt_sq (by positivity)
      calc
        (r : ℝ) * Real.sqrt (8 * δ) ≤ (r : ℝ) * (ε / (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le hr_pos.le
        _ = ε / 2 := by field_simp [hr_pos.ne']
    have hround_le : 2 * (s : ℝ) * |t| * scale * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε / 2 := by linarith
    refine le_trans herr1 (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ψ))

/-! ### Lemma 2 (, `main.tex:130-133`) -/

/-- **Lemma 2 (, `main.tex:130-133`, Berry–Childs–Cleve–Kothari–Somma
2015)**: Given sparse access (`Definition 1`) to a `2^{m_H} × 2^{m_H}` `s`-sparse Hermitian matrix
`H` with `τ = s |t| scale ≥ 1`, `τ / ε ≥ e^e`, and oracle entry precision `b` satisfying
`4 τ · 2^{-b} ≤ ε` and `b ≤ log^{2.5}(τ / ε)`, `exp(-i t H)` can be simulated to within operator
error `ε` using `O(τ log(τ / ε) / log log(τ / ε))` oracle queries and
`O(τ (m_H + log^{2.5}(τ / ε)) log(τ / ε) / log log(τ / ε))` elementary 1- and 2-qubit gates. -/
theorem lemma_hamiltonian_simulation :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {m_H s b : ℕ} {scale : ℝ} {H : Matrix (Fin m_H → Bool) (Fin m_H → Bool) ℂ}
      (sa : SparseAccess H s b scale) (t ε : ℝ),
      let τ := (s : ℝ) * |t| * scale
      1 ≤ s → 1 ≤ τ → 0 < ε → Real.exp (Real.exp 1) ≤ τ / ε →
      4 * τ * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
      (b : ℝ) ≤ (Real.log (τ / ε)) ^ ((5 : ℝ) / 2) →
      ∃ (anc : ℕ) (C : OracleCircuit (OracleCircuit.sparseOracles sa) (m_H + anc)),
        (anc : ℝ) ≤
          C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
            Real.log (τ / ε) / Real.log (Real.log (τ / ε)) ∧
        (OracleCircuit.queryCount C : ℝ) ≤
          C_Q * τ * Real.log (τ / ε) / Real.log (Real.log (τ / ε)) ∧
        (OracleCircuit.gateCount C : ℝ) ≤
          C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
            Real.log (τ / ε) / Real.log (Real.log (τ / ε)) ∧
        ∀ ψ : Qubits m_H,
          ‖OracleCircuit.eval C (tensorQubits ψ (ket (zeroBits anc))) -
            tensorQubits
              (Matrix.toEuclideanCLM (n := Fin m_H → Bool) (𝕜 := ℂ)
                (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ)
              (ket (zeroBits anc))‖ ≤ ε * ‖ψ‖ := by
  obtain ⟨C_Q, C_G, hCQ, hCG, hctrl⟩ := ctrl_hamiltonian_simulation
  refine ⟨C_Q, 3 * C_G + 2, hCQ, by positivity, ?_⟩
  intro m_H s b scale H sa t ε τ hs hτ1 hε hratio hb_prec hb_width
  have hτ_eq : max 1 ((s : ℝ) * |t| * scale) = τ := max_eq_right hτ1
  obtain ⟨anc, Cctrl, hAnc, hQ, hG, _, herr⟩ := hctrl sa t ε hs hε
    (by simpa [hτ_eq] using hratio) hb_prec
  rw [hτ_eq] at hAnc hQ hG
  -- Wrap `Cctrl` with `X` on the last wire (`ctrl`) so `|0⟩ ↦ |1⟩ ↦ |0⟩`
  let ctrlWire : Fin (m_H + anc + 1) := ⟨m_H + anc, by omega⟩
  let C : OracleCircuit (OracleCircuit.sparseOracles sa) (m_H + (anc + 1)) :=
    elem1 Gate.not ctrlWire ++ Cctrl ++ elem1 Gate.not ctrlWire
  have hL_ge_e : Real.exp 1 ≤ Real.log (τ / ε) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (τ / ε) := Real.log_le_log (Real.exp_pos _) hratio
  have hL_ge1 : (1 : ℝ) ≤ Real.log (τ / ε) := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hL25_ge1 : (1 : ℝ) ≤ (Real.log (τ / ε)) ^ ((5 : ℝ) / 2) :=
    Real.one_le_rpow hL_ge1 (by norm_num)
  have hL_div_LL : 1 ≤ Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by
    have hLL_pos : 0 < Real.log (Real.log (τ / ε)) := by
      have : 1 < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      exact Real.log_pos (lt_of_lt_of_le this hL_ge_e)
    rw [one_le_div hLL_pos]
    exact le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hmb : (m_H : ℝ) + (b : ℝ) + 1 ≤
      2 * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) := by
    have : (0 : ℝ) ≤ (m_H : ℝ) := Nat.cast_nonneg m_H
    linarith
  have h2_le : (2 : ℝ) ≤ 2 * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
      Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by
    have h1 : 1 ≤ τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) := by
      have : (0 : ℝ) ≤ (m_H : ℝ) := Nat.cast_nonneg m_H
      nlinarith
    have hprod : 1 ≤ τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
        (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) :=
      one_le_mul_of_one_le_of_one_le h1 hL_div_LL
    have heq : 2 * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
        Real.log (τ / ε) / Real.log (Real.log (τ / ε)) =
        2 * (τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
          (Real.log (τ / ε) / Real.log (Real.log (τ / ε)))) := by ring
    linarith
  have hnn_rhs : 0 ≤ C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
      Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by
    have h1 : 0 ≤ τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) := by positivity
    have h2 := mul_nonneg (mul_nonneg hCG.le h1)
      (by linarith : 0 ≤ Real.log (τ / ε) / Real.log (Real.log (τ / ε)))
    have heq : C_G * (τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2))) *
        (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) =
        C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
          Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by ring
    linarith
  have htot : (3 * C_G + 2) * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
      Real.log (τ / ε) / Real.log (Real.log (τ / ε)) =
      2 * C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
        Real.log (τ / ε) / Real.log (Real.log (τ / ε)) +
      C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
        Real.log (τ / ε) / Real.log (Real.log (τ / ε)) +
      2 * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
        Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by ring
  refine ⟨anc + 1, C, ?_, ?_, ?_, ?_⟩
  · -- Ancilla count: `anc + 1`
    have hAnc2 : (anc : ℝ) ≤
        2 * C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
          Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by
      calc
        (anc : ℝ)
            ≤ C_G * τ * ((m_H : ℝ) + (b : ℝ) + 1) *
                (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) := by
              simpa [mul_div_assoc] using hAnc
        _ ≤ C_G * τ * (2 * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2))) *
                (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmb (by positivity)) (by linarith)
        _ = 2 * C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
              Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by ring
    push_cast; linarith
  · -- Query count unchanged
    have hq : OracleCircuit.queryCount C = OracleCircuit.queryCount Cctrl := by
      simp [C]
    rw [hq]; exact hQ
  · -- Gate count: `+ 2` elementary gates
    have hg : (OracleCircuit.gateCount C : ℝ) = (OracleCircuit.gateCount Cctrl : ℝ) + 2 := by
      simp [C]; ring
    have hG2 : (OracleCircuit.gateCount Cctrl : ℝ) ≤
        2 * C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
          Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by
      calc
        (OracleCircuit.gateCount Cctrl : ℝ)
            ≤ C_G * τ * ((m_H : ℝ) + (b : ℝ) + 1) *
                (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) := by
              simpa [mul_div_assoc] using hG
        _ ≤ C_G * τ * (2 * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2))) *
                (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmb (by positivity)) (by linarith)
        _ = 2 * C_G * τ * ((m_H : ℝ) + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
              Real.log (τ / ε) / Real.log (Real.log (τ / ε)) := by ring
    linarith
  · -- Approximation error
    intro ψ
    have hsplit : ∀ φ : Qubits m_H,
        tensorQubits φ (ket (zeroBits (anc + 1))) =
        tensorQubits (tensorQubits φ (ket (zeroBits anc))) (ket (fun _ : Fin 1 ↦ false)) := by
      intro φ; ext w
      rw [tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, ket_apply, ket_apply, ket_apply]
      have hsys : (splitBitsEquiv m_H (anc + 1) w).1 =
          (splitBitsEquiv m_H anc (splitBitsEquiv (m_H + anc) 1 w).1).1 := by
        ext i
        rw [splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply]
        exact congrArg w (Fin.ext rfl)
      rw [hsys, mul_assoc]
      congr 1
      have hiff : (splitBitsEquiv m_H (anc + 1) w).2 = zeroBits (anc + 1) ↔
          ((splitBitsEquiv m_H anc (splitBitsEquiv (m_H + anc) 1 w).1).2 = zeroBits anc ∧
           (splitBitsEquiv (m_H + anc) 1 w).2 = fun _ : Fin 1 ↦ false) := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · ext j
            have hj := congrFun h (Fin.castAdd 1 j)
            rw [splitBitsEquiv_snd_apply, zeroBits_apply] at hj
            rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply]
            have hidx : Fin.castAdd 1 (Fin.natAdd m_H j) = Fin.natAdd m_H (Fin.castAdd 1 j) :=
              Fin.ext (by simp)
            rwa [hidx]
          · ext j
            have hj0 : j = 0 := Fin.eq_zero j; subst hj0
            have hj := congrFun h (Fin.natAdd anc (0 : Fin 1))
            rw [splitBitsEquiv_snd_apply, zeroBits_apply] at hj
            rw [splitBitsEquiv_snd_apply]
            have hidx : Fin.natAdd (m_H + anc) (0 : Fin 1) =
                Fin.natAdd m_H (Fin.natAdd anc (0 : Fin 1)) := Fin.ext (by simp)
            rwa [hidx]
        · rintro ⟨h1, h2⟩
          ext j
          rw [splitBitsEquiv_snd_apply, zeroBits_apply]
          by_cases hlt : j.val < anc
          · have hj := congrFun h1 ⟨j.val, hlt⟩
            rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply] at hj
            have hidx : Fin.natAdd m_H j = Fin.castAdd 1 (Fin.natAdd m_H ⟨j.val, hlt⟩) :=
              Fin.ext (by simp)
            rwa [hidx]
          · have hj := congrFun h2 (0 : Fin 1)
            rw [splitBitsEquiv_snd_apply] at hj
            have hidx : Fin.natAdd m_H j = Fin.natAdd (m_H + anc) (0 : Fin 1) :=
              Fin.ext (by simp; omega)
            rwa [hidx]
      by_cases h0 : (splitBitsEquiv m_H (anc + 1) w).2 = zeroBits (anc + 1)
      · obtain ⟨h1, h2⟩ := hiff.mp h0
        simp only [eq_true h0, eq_true h1, eq_true h2, ↓reduceIte, mul_one]
      · by_cases h1 : (splitBitsEquiv m_H anc (splitBitsEquiv (m_H + anc) 1 w).1).2 = zeroBits anc
        · have h2 : (splitBitsEquiv (m_H + anc) 1 w).2 ≠ fun _ : Fin 1 ↦ false :=
            fun h2 ↦ h0 (hiff.mpr ⟨h1, h2⟩)
          simp only [eq_false h0, eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h0, eq_false h1, ↓reduceIte, zero_mul]
    have hnot_flip : ∀ (φ : Qubits (m_H + anc)) (b0 : Bool),
        OracleCircuit.eval (elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not ctrlWire)
          (tensorQubits φ (ket (fun _ : Fin 1 ↦ b0))) =
        tensorQubits φ (ket (fun _ : Fin 1 ↦ !b0)) := by
      intro φ b0
      have hmap : elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not ctrlWire =
          OracleCircuit.mapWires (Fin.natAddEmb (m_H + anc))
            (elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not (0 : Fin 1)) := by
        rw [elem1_mapWires]; exact congrArg _ (Fin.ext (by simp [ctrlWire]))
      rw [hmap, eval_mapWires_natAddEmb]
      congr 1
      rw [elem1_not_eval_ket]
      congr 1; ext i; fin_cases i; simp
    rw [hsplit ψ, hsplit _]
    simp only [C, OracleCircuit.eval_append, hnot_flip, Bool.not_false]
    have hU := herr ψ
    have hfl : tensorQubits
        (tensorQubits
          (Matrix.toEuclideanCLM (n := Fin m_H → Bool) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ)
          (ket (zeroBits anc)))
        (ket (fun _ : Fin 1 ↦ false)) =
      OracleCircuit.eval (elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not ctrlWire)
        (tensorQubits
          (tensorQubits
            (Matrix.toEuclideanCLM (n := Fin m_H → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ψ)
            (ket (zeroBits anc)))
          (ket (fun _ : Fin 1 ↦ true))) := by
      rw [hnot_flip]; simp
    rw [hfl, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hU

/-- Every gate in `ctrlHamiltonianSimCircuit` preserves the computational-basis value of the
control wire `taylorCtrlWire m b K` on all basis states. -/
theorem ctrlHamiltonianSimCircuit_preserves_ctrl {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (t : ℝ) (r K : ℕ) (a b' : Fin (m + taylorSegmentAncillas m b K + 1) → Bool)
    (hne : b' (taylorCtrlWire m b K) ≠ a (taylorCtrlWire m b K)) :
    inner ℂ (ket b') (OracleCircuit.eval (ctrlHamiltonianSimCircuit sa t r K) (ket a)) = 0 := by
  have hrep : ∀ (Csub : OracleCircuit (OracleCircuit.sparseOracles sa)
        (m + taylorSegmentAncillas m b K + 1)),
      (∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval Csub (ket u)) = 0) →
      ∀ (num : ℕ) (u v : Fin (m + taylorSegmentAncillas m b K + 1) → Bool),
        v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval (repeatCircuit Csub num) (ket u)) = 0 := by
    intro Csub hsub num
    induction num with
    | zero =>
      intro u v huv
      simp only [repeatCircuit, OracleCircuit.eval_nil, ket_inner_ket_eq]
      have : v ≠ u := fun h ↦ huv (congrFun h _)
      simp [this]
    | succ num ih =>
      intro u v huv
      simp only [repeatCircuit, OracleCircuit.eval_append]
      rw [← sum_smul_ket (OracleCircuit.eval (repeatCircuit Csub num) (ket u)),
        map_sum, inner_sum]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [map_smul, inner_smul_right, eval_ket_ofLp_eq_inner]
      by_cases hw : w (taylorCtrlWire m b K) = u (taylorCtrlWire m b K)
      · rw [hsub w v (by rwa [hw]), mul_zero]
      · rw [ih u w hw, zero_mul]
  set z0 : ℝ := blockAlpha m s b scale * (|t| / (r : ℝ))
  unfold ctrlHamiltonianSimCircuit
  split_ifs
  · exact hrep _ (ctrlTaylorSegmentOAA_preserves_ctrl sa K z0) r a b' hne
  · have hmove : inner ℂ (ket b') (OracleCircuit.eval
        (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
          (repeatCircuit (ctrlTaylorSegmentOAA sa K z0) r)) (ket a)) =
        inner ℂ (OracleCircuit.eval
          (repeatCircuit (ctrlTaylorSegmentOAA sa K z0) r) (ket b')) (ket a) := by
      rw [← (OracleCircuit.eval
        (repeatCircuit (ctrlTaylorSegmentOAA sa K z0) r)).inner_map_map]
      have hc : OracleCircuit.eval (repeatCircuit (ctrlTaylorSegmentOAA sa K z0) r)
          (OracleCircuit.eval
            (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
              (repeatCircuit (ctrlTaylorSegmentOAA sa K z0) r))
            (ket a)) = ket a := by
        rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
          OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
      rw [hc]
    rw [hmove, ← inner_conj_symm,
      hrep _ (ctrlTaylorSegmentOAA_preserves_ctrl sa K z0) r b' a hne.symm, map_zero]

end Papers.arxiv_2212_13969
