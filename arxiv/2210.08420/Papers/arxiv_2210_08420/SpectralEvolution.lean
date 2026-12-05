module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2210_08420.OperatorIntertwining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Decomposition and Explicit Iteration Formula

This module formalizes the spectral reduction and explicit time-evolution formula in Section 4
(`\label{eq:decom}`–`\label{eq:psit}`, Remark 2, and Theorem `\ref{thm:tthiteretion}`) of
Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`):
1. The `2 \times 2` mode matrices `\Lambda(\kappa, \mu)` (`lambdaModeMat`) and
   `\Lambda_1 = \Lambda(\kappa, \kappa)` (`lambdaOneMat`), together with spectral projections
   `Q_1` (`projQ₁`) and `Q_2` (`projQ₂`), the blow-up cancellation
   `(Q_1)_{1,2} + (Q_1)_{2,2} = 0` (`Remark 2`), and the geometric sum
   `\sum_{k=0}^{t-1} \Lambda_1^k [0, 1]^T`.
2. Spectral decomposition of the adjacency matrix `M` (`eigenProj`, `sum_eigenProj_eq_one`,
   `adjMatrix_eq_sum_eigenProj`), eigenvalue bounds `-\kappa \le \mu \le \kappa`, Perron–Frobenius
   simplicity of `\kappa` on connected `\kappa`-regular symmetric digraphs
   (`eq_const_of_adjMatrix_mulVec_eq`, `eigenProj_mulVec_const`), and the
   Kronecker block decomposition `E_{GON} = \sum_j \Lambda(\kappa, \lambda_j) \otimes P_j`.
3. **Theorem `\ref{thm:tthiteretion}`** (`internalState_eq`):
   `\psi_t(a) = 1 - \left(\frac{\kappa - 1}{\kappa + 1}\right)^t` for every `a \in Γ.E`.

## Main declarations

- `Papers.arxiv_2210_08420.lambdaModeMat`, `Papers.arxiv_2210_08420.lambdaOneMat`,
  `Papers.arxiv_2210_08420.projQ₁`, `Papers.arxiv_2210_08420.projQ₂`: `2 \times 2` mode
  matrices and spectral projections.
- `Papers.arxiv_2210_08420.projQ₁_zero_one_add_one_one`: Remark 2 cancellation of the
  eigenvalue-`1` blow-up coefficient.
- `Papers.arxiv_2210_08420.eq_const_of_adjMatrix_mulVec_eq`,
  `Papers.arxiv_2210_08420.eigenProj`, `Papers.arxiv_2210_08420.eigenProj_mulVec_const`:
  Perron–Frobenius simplicity of `\kappa` and projection identity `\label{eq:q}`.
- `Papers.arxiv_2210_08420.egonMatrix_eq_sum_kronecker`: spectral decomposition
  `\label{eq:decom}` of `E_{GON}`.
- `Papers.arxiv_2210_08420.internalState_eq`: Theorem `\ref{thm:tthiteretion}`.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

open scoped Matrix

section TwoByTwoModes

/-- Two-by-two mode matrix `\Lambda(\kappa, \mu)` appearing in the spectral block
decomposition of `E_{GON}`. -/
noncomputable def lambdaModeMat (κ : ℕ) (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => ((κ : ℂ) - 1) / ((κ : ℂ) + 1)
    | 1, 1 => (2 * μ) / ((κ : ℂ) + 1)

@[simp]
theorem lambdaModeMat_zero_zero (κ : ℕ) (μ : ℂ) : lambdaModeMat κ μ 0 0 = 0 :=
  rfl

@[simp]
theorem lambdaModeMat_zero_one (κ : ℕ) (μ : ℂ) : lambdaModeMat κ μ 0 1 = -1 :=
  rfl

@[simp]
theorem lambdaModeMat_one_zero (κ : ℕ) (μ : ℂ) :
    lambdaModeMat κ μ 1 0 = ((κ : ℂ) - 1) / ((κ : ℂ) + 1) :=
  rfl

@[simp]
theorem lambdaModeMat_one_one (κ : ℕ) (μ : ℂ) :
    lambdaModeMat κ μ 1 1 = (2 * μ) / ((κ : ℂ) + 1) :=
  rfl

/-- Principal two-by-two mode matrix `\Lambda_1 = \Lambda(\kappa, \kappa)` associated with the
Perron–Frobenius eigenvalue `\lambda_1 = \kappa`. -/
noncomputable def lambdaOneMat (κ : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lambdaModeMat κ (κ : ℂ)

theorem lambdaOneMat_def (κ : ℕ) : lambdaOneMat κ = lambdaModeMat κ (κ : ℂ) :=
  rfl

/-- First spectral projection `Q_1` of `\Lambda_1` onto eigenvalue `1`. -/
noncomputable def projQ₁ (κ : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(((κ : ℂ) - 1) / 2)
    | 0, 1 => -(((κ : ℂ) + 1) / 2)
    | 1, 0 => ((κ : ℂ) - 1) / 2
    | 1, 1 => ((κ : ℂ) + 1) / 2

/-- Second spectral projection `Q_2` of `\Lambda_1` onto eigenvalue
`(\kappa - 1) / (\kappa + 1)`. -/
noncomputable def projQ₂ (κ : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((κ : ℂ) + 1) / 2
    | 0, 1 => ((κ : ℂ) + 1) / 2
    | 1, 0 => -(((κ : ℂ) - 1) / 2)
    | 1, 1 => -(((κ : ℂ) - 1) / 2)

@[simp]
theorem projQ₁_add_projQ₂ (κ : ℕ) : projQ₁ κ + projQ₂ κ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projQ₁, projQ₂] <;> ring

@[simp]
theorem projQ₁_mul_self (κ : ℕ) : projQ₁ κ * projQ₁ κ = projQ₁ κ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projQ₁, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem projQ₂_mul_self (κ : ℕ) : projQ₂ κ * projQ₂ κ = projQ₂ κ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projQ₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem projQ₁_mul_projQ₂ (κ : ℕ) : projQ₁ κ * projQ₂ κ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projQ₁, projQ₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem projQ₂_mul_projQ₁ (κ : ℕ) : projQ₂ κ * projQ₁ κ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projQ₁, projQ₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- Vanishing of the blow-up coefficient `(Q_1)_{1,2} + (Q_1)_{2,2} = 0` (`Remark 2`). -/
@[simp]
theorem projQ₁_zero_one_add_one_one (κ : ℕ) : projQ₁ κ 0 1 + projQ₁ κ 1 1 = 0 := by
  simp [projQ₁]

/-- Spectral decomposition `\Lambda_1 = Q_1 + \frac{\kappa - 1}{\kappa + 1} Q_2`. -/
theorem lambdaOneMat_eq (κ : ℕ) :
    lambdaOneMat κ = projQ₁ κ + (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) • projQ₂ κ := by
  have hne : (κ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero κ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lambdaOneMat, lambdaModeMat, projQ₁, projQ₂] <;>
    field_simp <;>
    ring

/-- Positive powers of `\Lambda_1`:
`\Lambda_1^k = Q_1 + \left(\frac{\kappa - 1}{\kappa + 1}\right)^k Q_2`. -/
theorem lambdaOneMat_pow (κ k : ℕ) (hk : 1 ≤ k) :
    (lambdaOneMat κ) ^ k =
      projQ₁ κ + ((((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k) • projQ₂ κ := by
  induction k, hk using Nat.le_induction with
  | base => simp [lambdaOneMat_eq]
  | succ m _ ih =>
    rw [pow_succ, ih, lambdaOneMat_eq]
    have h1 : (projQ₁ κ + ((((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ m) • projQ₂ κ) *
        (projQ₁ κ + (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) • projQ₂ κ) =
        projQ₁ κ * projQ₁ κ +
          (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) • (projQ₁ κ * projQ₂ κ) +
          ((((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ m) • (projQ₂ κ * projQ₁ κ) +
          ((((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ m * (((κ : ℂ) - 1) / ((κ : ℂ) + 1))) •
            (projQ₂ κ * projQ₂ κ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      ring
    rw [h1, projQ₁_mul_self, projQ₁_mul_projQ₂, projQ₂_mul_projQ₁, projQ₂_mul_self]
    simp only [smul_zero, add_zero, ← pow_succ]

/-- Action of the geometric sum `\sum_{k=0}^{t-1} \Lambda_1^k` on `[0, 1]^T`. -/
theorem geomSum_lambdaOneMat_mulVec (κ t : ℕ) :
    (∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1) =
      fun i : Fin 2 ↦
        if i = 0 then
          -(((κ : ℂ) + 1) / 2) * (t : ℂ) +
            (((κ : ℂ) + 1) / 2) * ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k
        else
          (((κ : ℂ) + 1) / 2) * (t : ℂ) -
            (((κ : ℂ) - 1) / 2) * ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k := by
  let r : ℂ := ((κ : ℂ) - 1) / ((κ : ℂ) + 1)
  have hsum_mat : (∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k) =
      (t : ℂ) • projQ₁ κ + (∑ k ∈ Finset.range t, r ^ k) • projQ₂ κ := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [pow_zero, ← projQ₁_add_projQ₂ κ]
        simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        rw [lambdaOneMat_pow κ m hm1]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, r]
        ring
  rw [hsum_mat]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, projQ₁, projQ₂, r] <;>
    ring

end TwoByTwoModes

section SpectralAnalysis

private lemma real_dirichlet_energy_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) (g : Γ.V → ℝ) :
    ∑ a : Γ.E, (g (Γ.tgt a) - g (Γ.src a)) ^ 2 =
      2 * ((κ : ℝ) * ∑ u : Γ.V, g u ^ 2 - ∑ u : Γ.V, g u * ∑ a ∈ inArcs Γ u, g (Γ.src a)) := by
  classical
  have hsq : ∑ a : Γ.E, (g (Γ.tgt a) - g (Γ.src a)) ^ 2 =
      ∑ a : Γ.E, g (Γ.tgt a) ^ 2 + ∑ a : Γ.E, g (Γ.src a) ^ 2 -
        2 * ∑ a : Γ.E, g (Γ.tgt a) * g (Γ.src a) := by
    have hexp : ∀ a : Γ.E, (g (Γ.tgt a) - g (Γ.src a)) ^ 2 =
        g (Γ.tgt a) ^ 2 + g (Γ.src a) ^ 2 - 2 * (g (Γ.tgt a) * g (Γ.src a)) :=
      fun a ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm : ∑ a : Γ.E, g (Γ.tgt a) ^ 2 = (κ : ℝ) * ∑ u : Γ.V, g u ^ 2 := by
    have hpart : (Finset.univ : Finset Γ.E) = Finset.univ.biUnion (inArcs Γ) := by
      ext a
      simp
    rw [hpart, Finset.sum_biUnion]
    · have hinner : ∀ u : Γ.V, (∑ a ∈ inArcs Γ u, g (Γ.tgt a) ^ 2) = (κ : ℝ) * g u ^ 2 := by
        intro u
        have hcongr : (∑ a ∈ inArcs Γ u, g (Γ.tgt a) ^ 2) = ∑ _a ∈ inArcs Γ u, g u ^ 2 :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(mem_inArcs Γ).mp ha]
        rw [hcongr, Finset.sum_const, ← degree_def, hreg u, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a hau hav
      rw [mem_inArcs] at hau hav
      exact huv (hau.symm.trans hav)
  have horig : ∑ a : Γ.E, g (Γ.src a) ^ 2 = (κ : ℝ) * ∑ u : Γ.V, g u ^ 2 := by
    have hpart : (Finset.univ : Finset Γ.E) = Finset.univ.biUnion (outArcs Γ) := by
      ext a
      simp
    rw [hpart, Finset.sum_biUnion]
    · have hinner : ∀ u : Γ.V, (∑ a ∈ outArcs Γ u, g (Γ.src a) ^ 2) = (κ : ℝ) * g u ^ 2 := by
        intro u
        have hcongr : (∑ a ∈ outArcs Γ u, g (Γ.src a) ^ 2) = ∑ _a ∈ outArcs Γ u, g u ^ 2 :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(mem_outArcs Γ).mp ha]
        rw [hcongr, Finset.sum_const, card_outArcs_eq_degree, hreg u, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a hau hav
      rw [mem_outArcs] at hau hav
      exact huv (hau.symm.trans hav)
  have hcross : ∑ a : Γ.E, g (Γ.tgt a) * g (Γ.src a) =
      ∑ u : Γ.V, g u * ∑ a ∈ inArcs Γ u, g (Γ.src a) := by
    have hpart : (Finset.univ : Finset Γ.E) = Finset.univ.biUnion (inArcs Γ) := by
      ext a
      simp
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [(mem_inArcs Γ).mp ha]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a hau hav
      rw [mem_inArcs] at hau hav
      exact huv (hau.symm.trans hav)
  rw [hsq, hterm, horig, hcross]
  ring

private lemma real_const_of_adj_eq (Γ : TauCeti.SerreGraph) [Finite Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    (g : Γ.V → ℝ) (hg : ∀ u : Γ.V, ∑ a ∈ inArcs Γ u, g (Γ.src a) = (κ : ℝ) * g u) :
    ∀ u v : Γ.V, g u = g v := by
  have : Fintype Γ.V := Fintype.ofFinite Γ.V
  classical
  have hzero : ∑ a : Γ.E, (g (Γ.tgt a) - g (Γ.src a)) ^ 2 = 0 := by
    rw [real_dirichlet_energy_eq Γ hreg g]
    have hsum : ∑ u : Γ.V, g u * ∑ a ∈ inArcs Γ u, g (Γ.src a) =
        (κ : ℝ) * ∑ u : Γ.V, g u ^ 2 := by
      simp_rw [hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hsum, sub_self, mul_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)] at hzero
  have harc : ∀ a : Γ.E, g (Γ.tgt a) = g (Γ.src a) := fun a ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero a (Finset.mem_univ a)))
  exact eq_const_of_forall_arc_eq hconn harc

/-- Perron–Frobenius simplicity of the top eigenvalue `\kappa`: on a connected `\kappa`-regular
symmetric digraph, `\ker(\kappa I - M)` consists solely of constant functions. -/
theorem eq_const_of_adjMatrix_mulVec_eq (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    {f : Γ.V → ℂ} (hf : adjMatrix Γ *ᵥ f = (κ : ℂ) • f) (u v : Γ.V) :
    f u = f v := by
  have hre : ∀ w : Γ.V, ∑ a ∈ inArcs Γ w, (f (Γ.src a)).re = (κ : ℝ) * (f w).re := by
    intro w
    have hw := congrArg Complex.re (congrFun hf w)
    rw [adjMatrix_mulVec] at hw
    simpa [Complex.re_sum] using hw
  have him : ∀ w : Γ.V, ∑ a ∈ inArcs Γ w, (f (Γ.src a)).im = (κ : ℝ) * (f w).im := by
    intro w
    have hw := congrArg Complex.im (congrFun hf w)
    rw [adjMatrix_mulVec] at hw
    simpa [Complex.im_sum] using hw
  exact Complex.ext (real_const_of_adj_eq Γ hreg hconn (fun w ↦ (f w).re) hre u v)
    (real_const_of_adj_eq Γ hreg hconn (fun w ↦ (f w).im) him u v)

/-- Every real eigenvalue `\mu` of `M` on a `\kappa`-regular symmetric digraph satisfies
`-\kappa \le \mu \le \kappa`. -/
theorem eigenvalue_bounds_of_adjMatrix_mulVec_eq (Γ : TauCeti.SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    {κ : ℕ} (hreg : IsRegular Γ κ) {μ : ℝ} {f : Γ.V → ℝ} (hf0 : f ≠ 0)
    (hf : ∀ u : Γ.V, ∑ a ∈ inArcs Γ u, f (Γ.src a) = μ * f u) :
    -(κ : ℝ) ≤ μ ∧ μ ≤ κ := by
  have : Fintype Γ.V := Fintype.ofFinite Γ.V
  classical
  have hpos : 0 < ∑ u : Γ.V, f u ^ 2 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hf0
    exact Finset.sum_pos' (fun u _ ↦ sq_nonneg (f u))
      ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  have hcross : ∑ u : Γ.V, f u * ∑ a ∈ inArcs Γ u, f (Γ.src a) = μ * ∑ u : Γ.V, f u ^ 2 := by
    simp_rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hupper : 0 ≤ 2 * ((κ : ℝ) - μ) * ∑ u : Γ.V, f u ^ 2 := by
    have h0 : 0 ≤ ∑ a : Γ.E, (f (Γ.tgt a) - f (Γ.src a)) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    rw [real_dirichlet_energy_eq Γ hreg f, hcross] at h0
    linarith
  have hlower : 0 ≤ 2 * ((κ : ℝ) + μ) * ∑ u : Γ.V, f u ^ 2 := by
    have hsign : ∑ a : Γ.E, (f (Γ.tgt a) + f (Γ.src a)) ^ 2 =
        2 * ((κ : ℝ) + μ) * ∑ u : Γ.V, f u ^ 2 := by
      have h1 := real_dirichlet_energy_eq Γ hreg f
      have h2 : ∑ a : Γ.E, (f (Γ.tgt a) + f (Γ.src a)) ^ 2 =
          4 * ∑ a : Γ.E, f (Γ.tgt a) * f (Γ.src a) +
            ∑ a : Γ.E, (f (Γ.tgt a) - f (Γ.src a)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      have hpart : (Finset.univ : Finset Γ.E) = Finset.univ.biUnion (inArcs Γ) := by
        ext a
        simp
      have hcross' : ∑ a : Γ.E, f (Γ.tgt a) * f (Γ.src a) = μ * ∑ u : Γ.V, f u ^ 2 := by
        rw [hpart, Finset.sum_biUnion]
        · rw [← hcross]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [(mem_inArcs Γ).mp ha]
        · intro u _ v _ huv
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a hau hav
          rw [mem_inArcs] at hau hav
          exact huv (hau.symm.trans hav)
      rw [h2, hcross', h1, hcross]
      ring
    have h0 : 0 ≤ ∑ a : Γ.E, (f (Γ.tgt a) + f (Γ.src a)) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    linarith
  have hle : μ ≤ κ := by nlinarith
  have hge : -(κ : ℝ) ≤ μ := by nlinarith
  exact ⟨hge, hle⟩

/-- Orthogonal eigenprojection `P_j : Matrix Γ.V Γ.V ℂ` onto the `j`-th eigenvector of
`adjMatrix Γ`. -/
noncomputable def eigenProj (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (j : Γ.V) : Matrix Γ.V Γ.V ℂ :=
  Matrix.of fun u v ↦
    (adjMatrix_isHermitian Γ).eigenvectorBasis j u *
      star ((adjMatrix_isHermitian Γ).eigenvectorBasis j v)

@[simp]
theorem eigenProj_apply (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (j u v : Γ.V) :
    eigenProj Γ j u v =
      (adjMatrix_isHermitian Γ).eigenvectorBasis j u *
        star ((adjMatrix_isHermitian Γ).eigenvectorBasis j v) :=
  rfl

/-- Completeness of eigenprojections: `\sum_j P_j = I_V`. -/
theorem sum_eigenProj_eq_one (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] :
    ∑ j : Γ.V, eigenProj Γ j = 1 := by
  ext u v
  have hu := congrArg (fun M : Matrix Γ.V Γ.V ℂ ↦ M u v)
    (Unitary.coe_mul_star_self (adjMatrix_isHermitian Γ).eigenvectorUnitary)
  simp only [Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] at hu
  simp only [Matrix.sum_apply, eigenProj_apply, RCLike.star_def]
  exact hu

/-- Spectral decomposition of `M`: `M = \sum_j \lambda_j P_j`. -/
theorem adjMatrix_eq_sum_eigenProj (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] :
    adjMatrix Γ =
      ∑ j : Γ.V, ((adjMatrix_isHermitian Γ).eigenvalues j : ℂ) • eigenProj Γ j := by
  ext u v
  have hspec := (adjMatrix_isHermitian Γ).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have huv := congrArg (fun M : Matrix Γ.V Γ.V ℂ ↦ M u v) hspec
  rw [Matrix.mul_apply] at huv
  simp_rw [Matrix.mul_diagonal] at huv
  simp only [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Function.comp_apply] at huv
  simp only [Matrix.sum_apply, Matrix.smul_apply, eigenProj_apply, smul_eq_mul]
  rw [huv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ac_rfl

/-- Equation: `P_j \mathbf{1}_V = \delta_{\lambda_j, \kappa} \mathbf{1}_V` on a
connected `\kappa`-regular symmetric digraph. -/
theorem eigenProj_mulVec_const (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected) (j : Γ.V) :
    eigenProj Γ j *ᵥ (fun _ : Γ.V ↦ (1 : ℂ)) =
      if (adjMatrix_isHermitian Γ).eigenvalues j = (κ : ℝ) then
        (fun _ : Γ.V ↦ (1 : ℂ))
      else
        0 := by
  let b := (adjMatrix_isHermitian Γ).eigenvectorBasis
  let ev := (adjMatrix_isHermitian Γ).eigenvalues
  have heig : adjMatrix Γ *ᵥ (⇑(b j) : Γ.V → ℂ) = (ev j : ℂ) • (⇑(b j) : Γ.V → ℂ) :=
    (adjMatrix_isHermitian Γ).mulVec_eigenvectorBasis j
  split_ifs with hj
  · have hconst : ∀ u v : Γ.V, (b j).ofLp u = (b j).ofLp v :=
      eq_const_of_adjMatrix_mulVec_eq Γ hreg hconn (by simpa [ev, hj] using heig)
    obtain ⟨⟨u₀⟩, _⟩ := (TauCeti.SerreGraph.connected_iff Γ).mp hconn
    have hnorm : ∑ v : Γ.V, star ((b j).ofLp v) * (b j).ofLp v = 1 := by
      have ho := congrArg (fun M : Matrix Γ.V Γ.V ℂ ↦ M j j)
        (Unitary.coe_star_mul_self (adjMatrix_isHermitian Γ).eigenvectorUnitary)
      simp only [Matrix.mul_apply, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.one_apply_eq] at ho
      exact ho
    have hval : (Fintype.card Γ.V : ℂ) * ((b j).ofLp u₀ * star ((b j).ofLp u₀)) = 1 := by
      have hcongr : ∑ v : Γ.V, star ((b j).ofLp v) * (b j).ofLp v =
          ∑ _v : Γ.V, (b j).ofLp u₀ * star ((b j).ofLp u₀) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hconst v u₀, mul_comm]
      rw [← hnorm, hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ext u
    simp only [Matrix.mulVec, dotProduct, eigenProj_apply, mul_one]
    have hsum : ∑ v : Γ.V, (b j).ofLp u * star ((b j).ofLp v) =
        ∑ _v : Γ.V, (b j).ofLp u₀ * star ((b j).ofLp u₀) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hconst u u₀, hconst v u₀]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hval]
  · have hinner : ∑ v : Γ.V, star ((b j).ofLp v) = 0 := by
      have h1 : (∑ v : Γ.V, star ((b j).ofLp v)) * (κ : ℂ) =
          (∑ v : Γ.V, star ((b j).ofLp v)) * (ev j : ℂ) := by
        calc (∑ v : Γ.V, star ((b j).ofLp v)) * (κ : ℂ)
            = ∑ v : Γ.V, star ((b j).ofLp v) * (κ : ℂ) := Finset.sum_mul _ _ _
          _ = ∑ v : Γ.V, star ((b j).ofLp v) * (adjMatrix Γ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ))) v := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [adjMatrix_mulVec_const Γ hreg]
              simp
          _ = ∑ u : Γ.V, star ((adjMatrix Γ *ᵥ (⇑(b j) : Γ.V → ℂ)) u) := by
              simp only [Matrix.mulVec, dotProduct, mul_one, star_sum, star_mul']
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← (adjMatrix_isHermitian Γ).apply u v, mul_comm]
          _ = ∑ u : Γ.V, star ((ev j : ℂ) * (b j).ofLp u) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [congrFun heig u]
              simp
          _ = (∑ u : Γ.V, star ((b j).ofLp u)) * (ev j : ℂ) := by
              simp [star_mul, Complex.conj_ofReal, ← Finset.sum_mul]
      have hdiff : (∑ v : Γ.V, star ((b j).ofLp v)) * ((κ : ℂ) - (ev j : ℂ)) = 0 := by
        rw [mul_sub, h1, sub_self]
      have hne : (κ : ℂ) - (ev j : ℂ) ≠ 0 := by
        intro heq
        exact hj (Complex.ofReal_injective (sub_eq_zero.mp heq).symm)
      exact (mul_eq_zero.mp hdiff).resolve_right hne
    ext u
    simp only [Matrix.mulVec, dotProduct, eigenProj_apply, mul_one, Pi.zero_apply, ← Finset.mul_sum]
    rw [hinner, mul_zero]

/-- Two-by-two block Kronecker product `B \otimes P` on `V \oplus V`. -/
def kroneckerTwoByTwo {V : Type*} (B : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix V V ℂ) :
    Matrix (V ⊕ V) (V ⊕ V) ℂ :=
  Matrix.fromBlocks (B 0 0 • P) (B 0 1 • P) (B 1 0 • P) (B 1 1 • P)

@[simp]
theorem kroneckerTwoByTwo_apply_inl_inl {V : Type*} (B : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix V V ℂ) (u v : V) :
    kroneckerTwoByTwo B P (Sum.inl u) (Sum.inl v) = B 0 0 * P u v :=
  rfl

@[simp]
theorem kroneckerTwoByTwo_apply_inl_inr {V : Type*} (B : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix V V ℂ) (u v : V) :
    kroneckerTwoByTwo B P (Sum.inl u) (Sum.inr v) = B 0 1 * P u v :=
  rfl

@[simp]
theorem kroneckerTwoByTwo_apply_inr_inl {V : Type*} (B : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix V V ℂ) (u v : V) :
    kroneckerTwoByTwo B P (Sum.inr u) (Sum.inl v) = B 1 0 * P u v :=
  rfl

@[simp]
theorem kroneckerTwoByTwo_apply_inr_inr {V : Type*} (B : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix V V ℂ) (u v : V) :
    kroneckerTwoByTwo B P (Sum.inr u) (Sum.inr v) = B 1 1 * P u v :=
  rfl

/-- Equation: spectral decomposition of `E_{GON}` into `2 \times 2` mode blocks
`\Lambda(\kappa, \lambda_j) \otimes P_j`. -/
theorem egonMatrix_eq_sum_kronecker (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) :
    egonMatrix Γ κ =
      ∑ j : Γ.V, kroneckerTwoByTwo
        (lambdaModeMat κ ((adjMatrix_isHermitian Γ).eigenvalues j : ℂ)) (eigenProj Γ j) := by
  have h1 : (1 : Matrix Γ.V Γ.V ℂ) = ∑ j : Γ.V, eigenProj Γ j :=
    (sum_eigenProj_eq_one Γ).symm
  have hM : adjMatrix Γ =
      ∑ j : Γ.V, ((adjMatrix_isHermitian Γ).eigenvalues j : ℂ) • eigenProj Γ j :=
    adjMatrix_eq_sum_eigenProj Γ
  ext (u | u) (v | v)
  · simp [Matrix.sum_apply]
  · have h1uv := congrArg (fun M : Matrix Γ.V Γ.V ℂ ↦ M u v) h1
    simp only [Matrix.sum_apply] at h1uv
    simp [Matrix.sum_apply, h1uv]
  · have h1uv := congrArg (fun M : Matrix Γ.V Γ.V ℂ ↦ M u v) h1
    simp only [Matrix.sum_apply] at h1uv
    simp only [egonMatrix_apply_inr_inl, Matrix.sum_apply, kroneckerTwoByTwo_apply_inr_inl,
      lambdaModeMat_one_zero, h1uv, Finset.mul_sum]
  · have hMuv := congrArg (fun M : Matrix Γ.V Γ.V ℂ ↦ M u v) hM
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hMuv
    simp only [egonMatrix_apply_inr_inr, Matrix.sum_apply, kroneckerTwoByTwo_apply_inr_inr,
      lambdaModeMat_one_one, hMuv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Action of `E_{GON}` on a `2`-vector tensored with the constant vector `\mathbf{1}_V`. -/
theorem egonMatrix_mulVec_const_mode (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) (v : Fin 2 → ℂ) :
    egonMatrix Γ κ *ᵥ Sum.elim (fun _ : Γ.V ↦ v 0) (fun _ : Γ.V ↦ v 1) =
      Sum.elim
        (fun _ : Γ.V ↦ (lambdaOneMat κ *ᵥ v) 0)
        (fun _ : Γ.V ↦ (lambdaOneMat κ *ᵥ v) 1) := by
  have hv1 : (fun _ : Γ.V ↦ v 1) = v 1 • (fun _ : Γ.V ↦ (1 : ℂ)) := by
    ext
    simp
  have hMv : adjMatrix Γ *ᵥ (fun _ : Γ.V ↦ v 1) =
      v 1 • ((κ : ℂ) • (fun _ : Γ.V ↦ (1 : ℂ))) := by
    rw [hv1, Matrix.mulVec_smul, adjMatrix_mulVec_const Γ hreg]
  have hcomp0 : (Sum.elim (fun _ : Γ.V ↦ v 0) (fun _ : Γ.V ↦ v 1)) ∘ Sum.inl =
      fun _ : Γ.V ↦ v 0 := rfl
  have hcomp1 : (Sum.elim (fun _ : Γ.V ↦ v 0) (fun _ : Γ.V ↦ v 1)) ∘ Sum.inr =
      fun _ : Γ.V ↦ v 1 := rfl
  rw [egonMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec, hcomp0, hcomp1, Matrix.zero_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hMv]
  ext (u | u)
  · simp [lambdaOneMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, lambdaOneMat_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, lambdaModeMat_one_zero, lambdaModeMat_one_one]
    ring

/-- Iterated action of `E_{GON}^k` on `[0, \mathbf{1}_V]^T`. -/
theorem egonMatrix_pow_mulVec_const_inflow (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) (k : ℕ) :
    (egonMatrix Γ κ) ^ k *ᵥ Sum.elim (fun _ : Γ.V ↦ (0 : ℂ)) (fun _ : Γ.V ↦ 1) =
      Sum.elim
        (fun _ : Γ.V ↦
          ((lambdaOneMat κ) ^ k *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 0)
        (fun _ : Γ.V ↦
          ((lambdaOneMat κ) ^ k *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 1) := by
  induction k with
  | zero =>
    ext (u | u) <;> simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, egonMatrix_mulVec_const_mode Γ hreg, pow_succ',
      ← Matrix.mulVec_mulVec]

/-- Line 390 identity: `K^* \mathbf{1}_V = S K^* \mathbf{1}_V`. -/
theorem shift_mul_conjTranspose_mulVec_const (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) :
    (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) *ᵥ (fun _ : Γ.V ↦ (1 : ℂ)) =
      (incidenceMatrix Γ κ)ᴴ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ)) := by
  rw [← Matrix.mulVec_mulVec, incidenceMatrix_conjTranspose_mulVec_const]
  ext a
  simp [shiftMatrix_mulVec]

/-- Iterated internal operator `(E_{PON})^k \psi = E_{PON}^k *ᵥ \psi`. -/
theorem eponOp_iterate_eq_pow_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ)
    (k : ℕ) (ψ : Γ.E → ℂ) :
    (eponOp Γ)^[k] ψ = (eponMatrix Γ κ) ^ k *ᵥ ψ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec,
      eponMatrix_mulVec Γ hreg]

/-- Iterated intertwining relation `E_{PON}^k L = L E_{GON}^k`. -/
theorem eponMatrix_pow_mul_intertwinerL (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (k : ℕ) :
    (eponMatrix Γ κ) ^ k * intertwinerL Γ κ = intertwinerL Γ κ * (egonMatrix Γ κ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc (eponMatrix Γ κ) ^ (m + 1) * intertwinerL Γ κ
        = (eponMatrix Γ κ) ^ m * (eponMatrix Γ κ * intertwinerL Γ κ) := by
          rw [pow_succ, Matrix.mul_assoc]
      _ = (eponMatrix Γ κ) ^ m * (intertwinerL Γ κ * egonMatrix Γ κ) := by
          rw [eponMatrix_mul_intertwinerL Γ hreg]
      _ = ((eponMatrix Γ κ) ^ m * intertwinerL Γ κ) * egonMatrix Γ κ := by
          rw [Matrix.mul_assoc]
      _ = (intertwinerL Γ κ * (egonMatrix Γ κ) ^ m) * egonMatrix Γ κ := by
          rw [ih]
      _ = intertwinerL Γ κ * (egonMatrix Γ κ) ^ (m + 1) := by
          rw [Matrix.mul_assoc, ← pow_succ]

/-- **Theorem `\ref{thm:tthiteretion}`**: for any finite
`\kappa`-regular symmetric digraph `Γ`, the `t`-th internal Grover walk amplitude is
`\psi_t(a) = 1 - \left(\frac{\kappa - 1}{\kappa + 1}\right)^t` for every `a \in Γ.E`. -/
theorem internalState_eq (Γ : TauCeti.SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (t : ℕ) (a : Γ.E) :
    internalState Γ t a = 1 - (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ t := by
  have : Fintype Γ.V := Fintype.ofFinite Γ.V
  classical
  have hrho : constInflow κ =
      ((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ)) •
        (intertwinerL Γ κ *ᵥ Sum.elim (fun _ : Γ.V ↦ (0 : ℂ)) (fun _ : Γ.V ↦ 1)) := by
    have hzero : (incidenceMatrix Γ κ)ᴴ *ᵥ (fun _ : Γ.V ↦ (0 : ℂ)) = 0 := Matrix.mulVec_zero _
    rw [constInflow_eq_shift_mul_conjTranspose Γ κ, intertwinerL_mulVec Γ κ, hzero, zero_add]
  have hterm : ∀ k : ℕ, (eponOp Γ)^[k] (constInflow κ) =
      ((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ)) •
        (intertwinerL Γ κ *ᵥ ((egonMatrix Γ κ) ^ k *ᵥ
          Sum.elim (fun _ : Γ.V ↦ (0 : ℂ)) (fun _ : Γ.V ↦ 1))) := by
    intro k
    rw [eponOp_iterate_eq_pow_mulVec Γ hreg k, hrho, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, eponMatrix_pow_mul_intertwinerL Γ hreg k, ← Matrix.mulVec_mulVec]
  rw [internalState_eq_geomSum Γ κ hreg t]
  simp_rw [hterm, egonMatrix_pow_mulVec_const_inflow Γ hreg]
  have hL_const : ∀ c₀ c₁ : ℂ,
      intertwinerL Γ κ *ᵥ Sum.elim (fun _ : Γ.V ↦ c₀) (fun _ : Γ.V ↦ c₁) =
        (c₀ + c₁) • ((incidenceMatrix Γ κ)ᴴ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ))) := by
    intro c₀ c₁
    rw [intertwinerL_mulVec Γ κ]
    have h0 : (fun _ : Γ.V ↦ c₀) = c₀ • (fun _ : Γ.V ↦ (1 : ℂ)) := by ext; simp
    have h1 : (fun _ : Γ.V ↦ c₁) = c₁ • (fun _ : Γ.V ↦ (1 : ℂ)) := by ext; simp
    rw [h0, h1, Matrix.mulVec_smul, Matrix.mulVec_smul,
      shift_mul_conjTranspose_mulVec_const Γ κ, ← add_smul]
  simp_rw [hL_const]
  let v₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
  have hsum_coeff :
      (∑ k ∈ Finset.range t, (((lambdaOneMat κ) ^ k *ᵥ v₀) 0 + ((lambdaOneMat κ) ^ k *ᵥ v₀) 1)) =
      ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k := by
    have hvec : (∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k *ᵥ v₀) =
        (∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k) *ᵥ v₀ := by
      ext i
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, Matrix.sum_apply]
    have h0 : (∑ k ∈ Finset.range t, ((lambdaOneMat κ) ^ k *ᵥ v₀) 0) =
        (∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k *ᵥ v₀) 0 :=
      (Finset.sum_apply 0 (Finset.range t) fun k ↦ (lambdaOneMat κ) ^ k *ᵥ v₀).symm
    have h1 : (∑ k ∈ Finset.range t, ((lambdaOneMat κ) ^ k *ᵥ v₀) 1) =
        (∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k *ᵥ v₀) 1 :=
      (Finset.sum_apply 1 (Finset.range t) fun k ↦ (lambdaOneMat κ) ^ k *ᵥ v₀).symm
    rw [Finset.sum_add_distrib, h0, h1, hvec]
    change ((∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 0 +
      ((∑ k ∈ Finset.range t, (lambdaOneMat κ) ^ k) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 1 =
      ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k
    rw [geomSum_lambdaOneMat_mulVec κ t]
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, hne10]
    ring
  have hsmul : ∀ x : ℕ,
      ((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ)) •
        ((((lambdaOneMat κ) ^ x *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 0 +
          ((lambdaOneMat κ) ^ x *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 1) •
        ((incidenceMatrix Γ κ)ᴴ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ)))) =
      (((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ)) *
        (((lambdaOneMat κ) ^ x *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 0 +
          ((lambdaOneMat κ) ^ x *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 1)) •
        ((incidenceMatrix Γ κ)ᴴ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ))) := fun x ↦ smul_smul _ _ _
  simp_rw [hsmul]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hsum_coeff' :
      (∑ x ∈ Finset.range t,
        (((lambdaOneMat κ) ^ x *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 0 +
          ((lambdaOneMat κ) ^ x *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1)) 1)) =
      ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k := hsum_coeff
  rw [hsum_coeff']
  simp only [Pi.smul_apply, smul_eq_mul, incidenceMatrix_conjTranspose_mulVec_const]
  have hpref : (2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ) *
      ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ =
      1 - (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) := by
    have hne : (κ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero κ
    have hsq := inv_sqrt_add_one_mul_self κ
    calc (2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ) * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹
        = 2 * (((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹) := by
            ring
      _ = 2 * ((κ : ℂ) + 1)⁻¹ := by rw [hsq]
      _ = 1 - (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) := by
            field_simp
            ring
  calc ((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ) *
        ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k) *
        ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹
      = ((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ) * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹) *
          ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k := by ring
    _ = (1 - (((κ : ℂ) - 1) / ((κ : ℂ) + 1))) *
          ∑ k ∈ Finset.range t, (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ k := by rw [hpref]
    _ = 1 - (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ t := mul_neg_geom_sum _ t

end SpectralAnalysis

end Papers.arxiv_2210_08420
