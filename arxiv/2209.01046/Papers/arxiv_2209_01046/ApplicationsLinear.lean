module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.CompoundFree
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear, Time-Varying, Polytopic, and Local Equilibrium Applications of $\tau_{p,k}$

This module formalizes Sections 5.1, 5.2, and 5.4 (Li–Wang criterion and compound-free local
asymptotic stability) of Dalin, Ofir, Bar Shalom, Ovseevich, Bullo, and Margaliot,
*Verifying $k$-Contraction without Computing $k$-Compounds* (`arXiv:2209.01046`), proved under
standard Lean axioms.

## Main results

* **Section 5.1 ($k$-contraction in LTI systems)**:
  * `shiftedLogNorm_diagonal_antitone_eq_trace_sub`, `shiftedLogNorm_diagonal_antitone`,
    `shiftedLogNorm_diagonal_lt_zero_iff`, `shiftedLogNorm_diagonal_lt_zero_strict_neg`,
    `shiftedLogNorm_diagonal_pred_lt_zero_iff`: closed-form formula and negativity criteria for
    diagonal LTI systems with ordered eigenvalues.
  * `k_mul_min_re_eigenvalue_le_shiftedLogNorm`,
    `exists_eigenvalue_re_neg_of_shiftedLogNorm_lt_zero`: lower bound
    $k \mathrm{Re}(\lambda_n) \le \tau_{p,k}(A)$ and existence of a stable eigenvalue.
  * `coro_lti_addCompound_isHurwitzStable`, `coro_lti_k_sum_eigenvalues_re_neg`: Hurwitz
    stability of $A^{[k]}$ and negativity of all $k$-sums of eigenvalues of $A$.
  * `coro_trace_dominance`, `coro_trace_dominance_top`, `coro_trace_dominance_pred`: the
    $k$-trace dominance criterion and its $k = n$ and $k = n - 1, D = I_n$ specializations.
* **Section 5.2 ($k$-contraction in LTV systems)**:
  * `prop_ltv_suff`: quadratic LMI sufficient condition for $k$-contraction of LTV systems.
  * `example_uncertain_lti_polytope`: polytopic uncertain LTI system with constant trace.
* **Section 5.4 (Li–Wang criterion and local asymptotic stability)**:
  * `isHurwitzStable_iff_addCompound_two_and_det`: Li–Wang spectral equivalence
    ($A$ Hurwitz $\iff A^{[2]}$ Hurwitz and $(-1)^n \det(A) > 0$ for $n \ge 2$).
  * `isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable`: Poincaré–Lyapunov
    bridge from Hurwitz Jacobian to `ODE.IsLocallyAsymptoticallyStable`.
  * `coro_local_asymptotic_stability`, `coro_local_exp_decay`: compound-free local asymptotic
    stability and local exponential decay from $\tau_{p,2}(J(e)) < 0$ and
    $(-1)^n \det(J(e)) > 0$.
-/

public section

namespace Papers.arxiv_2209_01046

open Filter Set Topology
open scoped ENNReal Matrix

/-! ### Section 5.1: $k$-contraction in LTI systems -/

section LTIApplications

/-- For a diagonal matrix `Matrix.diagonal lam` with antitone entries `lam 0 ≥ ⋯ ≥ lam (n - 1)`,
`τ_{p,k}(diag(lam)) = (∑ i, lam i) - (n - k) * lam (n - 1)` for every `1 ≤ k ≤ n` and `p ≥ 1`. -/
theorem shiftedLogNorm_diagonal_antitone_eq_trace_sub {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {lam : Fin n → ℝ} (hanti : Antitone lam) :
    shiftedLogNorm p k 1 (Matrix.diagonal lam) =
      (∑ i : Fin n, lam i) - ((n - k : ℕ) : ℝ) * lam ⟨n - 1, by omega⟩ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ -lam i) = -lam last := by
    refine le_antisymm ?_ (Finset.le_sup' (fun i : Fin n ↦ -lam i) (Finset.mem_univ last))
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact neg_le_neg (hanti (show i ≤ last by change i.val ≤ n - 1; omega))
  rw [shiftedLogNorm_def, scaledLpLogNorm_one, Matrix.lpLogNorm_neg_diagonal, hsup,
    Matrix.trace_diagonal]
  ring

/-- Expanded form of `τ_{p,k}(diag(lam))` separating the smallest entry `lam (n - 1)`:
`τ_{p,k}(diag(lam)) = -((n - k) - 1) * lam (n - 1) + ∑_{i ≠ n - 1} lam i`. -/
theorem shiftedLogNorm_diagonal_antitone {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {lam : Fin n → ℝ} (hanti : Antitone lam) :
    shiftedLogNorm p k 1 (Matrix.diagonal lam) =
      -(((n - k : ℕ) : ℝ) - 1) * lam ⟨n - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, lam i := by
  rw [shiftedLogNorm_diagonal_antitone_eq_trace_sub hk hkn p hanti]
  have hsplit := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))
  linarith

/-- Negativity equivalence for diagonal LTI systems with antitone eigenvalues (`eq:connk`):
`τ_{p,k}(diag(lam)) < 0 ↔ ∑_{i ≠ n - 1} lam i < ((n - k) - 1) * lam (n - 1)`. -/
theorem shiftedLogNorm_diagonal_lt_zero_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {lam : Fin n → ℝ} (hanti : Antitone lam) :
    shiftedLogNorm p k 1 (Matrix.diagonal lam) < 0 ↔
      ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, lam i <
        (((n - k : ℕ) : ℝ) - 1) * lam ⟨n - 1, by omega⟩ := by
  rw [shiftedLogNorm_diagonal_antitone hk hkn p hanti]
  constructor <;> intro h <;> linarith

/-- When `k + 1 < n` (so `n - k - 1 > 0`), `τ_{p,k}(diag(lam)) < 0` forces both
`lam (n - 1) < 0` and the full strict chain
`∑_{i ≠ n - 1} lam i < ((n - k) - 1) * lam (n - 1) < 0` (`eq:connk`). -/
theorem shiftedLogNorm_diagonal_lt_zero_strict_neg {k n : ℕ} (hk : 1 ≤ k) (hklt : k + 1 < n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {lam : Fin n → ℝ} (hanti : Antitone lam)
    (hτ : shiftedLogNorm p k 1 (Matrix.diagonal lam) < 0) :
    lam ⟨n - 1, by omega⟩ < 0 ∧
      ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, lam i <
        (((n - k : ℕ) : ℝ) - 1) * lam ⟨n - 1, by omega⟩ ∧
      (((n - k : ℕ) : ℝ) - 1) * lam ⟨n - 1, by omega⟩ < 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlt := (shiftedLogNorm_diagonal_lt_zero_iff hk (by omega) p hanti).mp hτ
  have hlow : ((n - 1 : ℕ) : ℝ) * lam last ≤ ∑ i ∈ Finset.univ.erase last, lam i := by
    calc ((n - 1 : ℕ) : ℝ) * lam last
        = ((Finset.univ.erase last).card : ℝ) * lam last := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
              Fintype.card_fin]
      _ = ∑ _i ∈ Finset.univ.erase last, lam last := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.erase last, lam i :=
            Finset.sum_le_sum fun i _ ↦ hanti (show i ≤ last by change i.val ≤ n - 1; omega)
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast_nk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlast_neg : lam last < 0 := by
    have hlt' : ∑ i ∈ Finset.univ.erase last, lam i < (((n - k : ℕ) : ℝ) - 1) * lam last := hlt
    rw [hcast_n1] at hlow
    rw [hcast_nk] at hlt'
    have hmul : (k : ℝ) * lam last < 0 := by linarith
    nlinarith
  have hcoeff_pos : (0 : ℝ) < (((n - k : ℕ) : ℝ) - 1) := by
    have hgt : (1 : ℕ) < n - k := by omega
    have hgt' : (1 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith
  exact ⟨hlast_neg, hlt, mul_neg_of_pos_of_neg hcoeff_pos hlast_neg⟩

/-- At order `k = n - 1` (`2 ≤ n`), `τ_{p, n - 1}(diag(lam)) < 0` is equivalent to the exact
`(n - 1)`-contraction condition `∑_{i ≠ n - 1} lam i < 0`. -/
theorem shiftedLogNorm_diagonal_pred_lt_zero_iff {n : ℕ} (hn : 2 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {lam : Fin n → ℝ} (hanti : Antitone lam) :
    shiftedLogNorm p (n - 1) 1 (Matrix.diagonal lam) < 0 ↔
      ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, lam i < 0 := by
  rw [shiftedLogNorm_diagonal_lt_zero_iff (by omega) (by omega) p hanti]
  have hsub : n - (n - 1) = 1 := by omega
  simp [hsub]

private lemma trace_eq_sum_of_roots_charpoly {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hroots : B.charpoly.roots = Finset.univ.val.map lam) :
    B.trace = ∑ i : Fin n, lam i := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular B
  have hUroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  have hmult : Finset.univ.val.map lam = Finset.univ.val.map (fun i ↦ (star U * B * U) i i) :=
    hroots.symm.trans hUroots
  have hsum : (Finset.univ.val.map lam).sum =
      (Finset.univ.val.map (fun i ↦ (star U * B * U) i i)).sum := congrArg Multiset.sum hmult
  have htr : (star U * B * U).trace = B.trace := by
    rw [Matrix.trace_mul_cycle, (Matrix.mem_unitaryGroup_iff).mp hU, Matrix.one_mul]
  calc B.trace
      = (star U * B * U).trace := htr.symm
    _ = (Finset.univ.val.map (fun i ↦ (star U * B * U) i i)).sum := rfl
    _ = (Finset.univ.val.map lam).sum := hsum.symm
    _ = ∑ i : Fin n, lam i := rfl

private lemma scaledLpLogNorm_congr_exp {m : Type*} [Fintype m] [DecidableEq m]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ = p₂)
    (H A : Matrix m m ℝ) :
    scaledLpLogNorm p₁ H A = scaledLpLogNorm p₂ H A := by
  subst hp
  rfl

private lemma aeval_charpoly_eq_zero_of_mem_roots {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (hz : z ∈ (A.map Complex.ofReal).charpoly.roots) :
    Polynomial.aeval z A.charpoly = 0 := by
  have hne : (A.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have heval : (A.map Complex.ofReal).charpoly.eval z = 0 :=
    (Polynomial.mem_roots hne).mp hz
  have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map] at heval
  rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma mem_roots_of_aeval_charpoly_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) :
    z ∈ (A.map Complex.ofReal).charpoly.roots := by
  have hne : (A.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map]
  rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz

private lemma aeval_neg_charpoly_of_aeval_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) :
    Polynomial.aeval (-z) (-A).charpoly = 0 := by
  have hdet : (Matrix.scalar (Fin n) z - A.map Complex.ofReal).det = 0 := by
    have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
    rw [hmap, ← Matrix.eval_charpoly, Matrix.charpoly_map]
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv : A.map Complex.ofReal *ᵥ v = z • v := by
    have hsub : Matrix.scalar (Fin n) z *ᵥ v - A.map Complex.ofReal *ᵥ v = 0 := by
      rwa [← Matrix.sub_mulVec]
    have hsc : Matrix.scalar (Fin n) z *ᵥ v = z • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [hsc, sub_eq_zero] at hsub
    exact hsub.symm
  have hmap_neg : (-A).map Complex.ofReal = -(A.map Complex.ofReal) := by
    ext i j
    simp
  have hdet_neg : (Matrix.scalar (Fin n) (-z) - (-A).map Complex.ofReal).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, hmap_neg, Matrix.neg_mulVec, sub_neg_eq_add, hv]
    have hsc : Matrix.scalar (Fin n) (-z) *ᵥ v = (-z) • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [hsc, neg_smul, neg_add_cancel]
  have hmap : (-A).map Complex.ofReal = (-A).map (algebraMap ℝ ℂ) := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, ← hmap,
    Matrix.eval_charpoly]
  exact hdet_neg

/-- General LTI lower bound (`root.tex:1813-1828`): for any matrix `A ∈ ℝ^{n × n}` whose
eigenvalues `lam 0, …, lam (n - 1)` are ordered with `Re(lam 0) ≥ ⋯ ≥ Re(lam (n - 1))`,
`k * Re(lam (n - 1)) ≤ τ_{p,k}(A)` for every `1 ≤ k ≤ n` and `p ≥ 1`. -/
theorem k_mul_min_re_eigenvalue_le_shiftedLogNorm {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℂ}
    (hroots : (A.map Complex.ofReal).charpoly.roots = Finset.univ.val.map lam)
    (hanti : Antitone (fun i ↦ (lam i).re)) :
    (k : ℝ) * (lam ⟨n - 1, by omega⟩).re ≤ shiftedLogNorm p k 1 A := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have htrC : (A.map Complex.ofReal).trace = ∑ i : Fin n, lam i :=
    trace_eq_sum_of_roots_charpoly hroots
  have htr : A.trace = ∑ i : Fin n, (lam i).re := by
    have hre := congrArg Complex.re htrC
    have hlhs : ((A.map Complex.ofReal).trace).re = A.trace := by
      simp [Matrix.trace, Complex.re_sum]
    simpa [hlhs, Complex.re_sum] using hre
  have hsum_ge : (n : ℝ) * (lam last).re ≤ ∑ i : Fin n, (lam i).re := by
    calc (n : ℝ) * (lam last).re
        = ∑ _i : Fin n, (lam last).re := by simp
      _ ≤ ∑ i : Fin n, (lam i).re :=
            Finset.sum_le_sum fun i _ ↦ hanti (show i ≤ last by change i.val ≤ n - 1; omega)
  have hmem : lam last ∈ (A.map Complex.ofReal).charpoly.roots := by
    rw [hroots]
    exact Multiset.mem_map.mpr ⟨last, Finset.mem_univ last, rfl⟩
  have hneg_root : Polynomial.aeval (-lam last) (-A).charpoly = 0 :=
    aeval_neg_charpoly_of_aeval_charpoly (aeval_charpoly_eq_zero_of_mem_roots hmem)
  have hmu : -(lam last).re ≤ Matrix.lpLogNorm (conjExp p) (-A) := by
    simpa using re_root_charpoly_le_lpLogNorm (conjExp p) hneg_root
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul_mu := mul_le_mul_of_nonneg_left hmu hnn
  rw [hcast] at hmul_mu
  change (k : ℝ) * (lam last).re ≤ shiftedLogNorm p k 1 A
  rw [shiftedLogNorm_def, scaledLpLogNorm_one, htr, hcast]
  linarith

/-- If `τ_{p,k}(A) < 0` (`1 ≤ k ≤ n`, `p ≥ 1`), then `A` possesses at least one complex eigenvalue
with strictly negative real part (`root.tex:1829-1831`). -/
theorem exists_eigenvalue_re_neg_of_shiftedLogNorm_lt_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : shiftedLogNorm p k 1 A < 0) :
    ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ z.re < 0 := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A.map Complex.ofReal)
  let lam : Fin n → ℂ := fun i ↦ (star U * A.map Complex.ofReal * U) i i
  have hroots : (A.map Complex.ofReal).charpoly.roots = Finset.univ.val.map lam :=
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n ↦ (lam i).re)
    Finset.univ_nonempty
  have htr : A.trace = ∑ i : Fin n, (lam i).re := by
    have hre := congrArg Complex.re (trace_eq_sum_of_roots_charpoly hroots)
    have hlhs : ((A.map Complex.ofReal).trace).re = A.trace := by
      simp [Matrix.trace, Complex.re_sum]
    simpa [hlhs, Complex.re_sum] using hre
  have hsum_ge : (n : ℝ) * (lam i₀).re ≤ ∑ i : Fin n, (lam i).re := by
    calc (n : ℝ) * (lam i₀).re
        = ∑ _i : Fin n, (lam i₀).re := by simp
      _ ≤ ∑ i : Fin n, (lam i).re :=
            Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
  have hmem : lam i₀ ∈ (A.map Complex.ofReal).charpoly.roots := by
    rw [hroots]
    exact Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
  have hroot : Polynomial.aeval (lam i₀) A.charpoly = 0 :=
    aeval_charpoly_eq_zero_of_mem_roots hmem
  have hmu : -(lam i₀).re ≤ Matrix.lpLogNorm (conjExp p) (-A) := by
    simpa using re_root_charpoly_le_lpLogNorm (conjExp p)
      (aeval_neg_charpoly_of_aeval_charpoly hroot)
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul_mu := mul_le_mul_of_nonneg_left hmu hnn
  rw [hcast] at hmul_mu
  rw [shiftedLogNorm_def, scaledLpLogNorm_one, htr, hcast] at hτ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmul : (k : ℝ) * (lam i₀).re < 0 := by linarith
  exact ⟨lam i₀, hroot, by nlinarith⟩

private lemma conjExp_invol_one_two_top {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2 ∨ q = ∞) :
    conjExp (conjExp q) = q ∧ (conjExp q = 1 ∨ conjExp q = 2 ∨ conjExp q = ∞) := by
  rcases hq with rfl | rfl | rfl
  · exact ⟨by simp, Or.inr (Or.inr conjExp_one)⟩
  · exact ⟨by simp, Or.inr (Or.inl conjExp_two)⟩
  · exact ⟨by simp, Or.inl conjExp_top⟩

private lemma exists_perm_comp_eq_of_map_eq {n : ℕ} {α : Type*}
    {f g : Fin n → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, f i = g (σ i) := by
  classical
  have hcard : ∀ a : α,
      Fintype.card {i : Fin n // f i = a} = Fintype.card {i : Fin n // g i = a} := fun a ↦ by
    have hc := congrArg (Multiset.count a) h
    have hcount : ∀ hfn : Fin n → α,
        Multiset.count a (Finset.univ.val.map hfn) = Fintype.card {i : Fin n // hfn i = a} := by
      intro hfn
      rw [Multiset.count_map, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ a = hfn i) =
          (Finset.univ.filter fun i : Fin n ↦ hfn i = a) := by
        ext i
        simp [eq_comm]
      change (Finset.univ.filter fun i : Fin n ↦ a = hfn i).card =
        (Finset.univ.filter fun i : Fin n ↦ hfn i = a).card
      exact congrArg Finset.card hfilt
    rw [hcount f, hcount g] at hc
    exact hc
  let eFiber : ∀ a : α, {i : Fin n // f i = a} ≃ {i : Fin n // g i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight eFiber)).trans
      (Equiv.sigmaFiberEquiv g)
  refine ⟨σ, fun i ↦ ?_⟩
  have hval := (eFiber (f i) ⟨i, rfl⟩).2
  simpa [σ, Equiv.sigmaFiberEquiv] using hval.symm

/-- Compound-free Hurwitz stability of `A^{[k]}` (`root.tex:1839-1848`): if
`tr(A) + (n - k) * μ_{q, T}(-A) < 0` for `1 ≤ k ≤ n`, `q ∈ {1, 2, ∞}`, and invertible `T`, then
`addCompound k A` is Hurwitz stable. -/
theorem coro_lti_addCompound_isHurwitzStable {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 1 ∨ q = 2 ∨ q = ∞)
    {T A : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hneg : A.trace + ((n - k : ℕ) : ℝ) * scaledLpLogNorm q T (-A) < 0) :
    (addCompound k A).IsHurwitzStable := by
  have _ := hk
  let p : ℝ≥0∞ := conjExp q
  have : Fact (1 ≤ p) := ⟨one_le_conjExp Fact.out⟩
  obtain ⟨hinv, hp⟩ := conjExp_invol_one_two_top hq
  have hτ : shiftedLogNorm p k T A < 0 := by
    have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    rw [shiftedLogNorm_def, scaledLpLogNorm_congr_exp hinv]
    exact hneg
  have hmu : scaledLpLogNorm p (multCompound k T) (addCompound k A) < 0 :=
    (thm_k_cont_no_add hp hkn hT A).trans_lt hτ
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  exact (re_root_charpoly_le_scaledLpLogNorm p (isUnit_multCompound k hT) hz).trans_lt hmu

/-- **Corollary (`root.tex:1839-1848`)**: if `tr(A) + (n - k) * μ_{q, T}(-A) < 0` for
`1 ≤ k ≤ n`, `q ∈ {1, 2, ∞}`, and invertible `T`, then for every enumeration `lam` of the
eigenvalues of `A` and every strictly increasing `k`-tuple `α : Fin k ↪o Fin n`, the `k`-sum
`∑ r, lam (α r)` has strictly negative real part. -/
theorem coro_lti_k_sum_eigenvalues_re_neg {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 1 ∨ q = 2 ∨ q = ∞)
    {T A : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hneg : A.trace + ((n - k : ℕ) : ℝ) * scaledLpLogNorm q T (-A) < 0)
    {lam : Fin n → ℂ} (hroots : (A.map Complex.ofReal).charpoly.roots = Finset.univ.val.map lam)
    (α : Fin k ↪o Fin n) :
    (∑ r : Fin k, lam (α r)).re < 0 := by
  classical
  have hH : (addCompound k A).IsHurwitzStable :=
    coro_lti_addCompound_isHurwitzStable hk hkn hq hT hneg
  obtain ⟨lam', hA_roots', hAdd_roots⟩ := roots_charpoly_addCompound k (A.map Complex.ofReal)
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_map_eq (hroots.symm.trans hA_roots')
  let S : Finset (Fin n) := Finset.univ.image (fun r : Fin k ↦ σ (α r))
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ α.injective (σ.injective hab)),
      Finset.card_univ, Fintype.card_fin]
  let β : Fin k ↪o Fin n := S.orderEmbOfFin hScard
  let i : Fin (n.choose k) := (lexEmbEquiv k n).symm β
  have hsum_eq : ∑ r : Fin k, lam (α r) = ∑ r : Fin k, lam' (lexEmbEquiv k n i r) := by
    have h1 : ∑ r : Fin k, lam (α r) = ∑ x ∈ S, lam' x := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ α.injective (σ.injective hab))]
      exact Finset.sum_congr rfl fun r _ ↦ hσ (α r)
    have h2 : ∑ r : Fin k, lam' (lexEmbEquiv k n i r) = ∑ x ∈ S, lam' x := by
      have hi : lexEmbEquiv k n i = β := Equiv.apply_symm_apply _ _
      rw [hi]
      have himg : Finset.univ.image (β : Fin k → Fin n) = S := by
        ext x
        simp [β]
      rw [← himg, Finset.sum_image (fun a _ b _ hab ↦ β.injective hab)]
    exact h1.trans h2.symm
  have hmem : ∑ r : Fin k, lam (α r) ∈ ((addCompound k A).map Complex.ofReal).charpoly.roots := by
    rw [addCompound_map_ofReal, hAdd_roots, hsum_eq]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact Matrix.isHurwitzStable_iff.mp hH _ (aeval_charpoly_eq_zero_of_mem_roots hmem)

private lemma isUnit_det_diagonal_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsUnit (Matrix.diagonal d).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'

private lemma diagonal_inv_eq_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (hd i).ne'
  rw [hfun, Matrix.diagonal_one]

/-- **Corollary `eq:trac_domi` ($k$-trace dominance condition, `eq:scdom`, `root.tex:1852-1913`)**:
if `d i > 0` and for every `i : Fin n`,
`-(n - k - 1) a_{ii} + ∑_{j ≠ i} (a_{jj} + (n - k) (d_j / d_i) |a_{ji}|) ≤ -η < 0`,
then `τ_{∞,k}(A) ≤ -η` with scaling `D = diag(d)`, `μ_{∞, D^{(k)}}(A^{[k]}) ≤ -η`, and the LTI
system `ẋ = A x` is infinitesimally `k`-contracting with rate `η` with respect to `|·|_{∞, D}`. -/
theorem coro_trace_dominance {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    {η : ℝ} (hη : 0 < η)
    (hdom : ∀ i : Fin n,
      -(((n - k : ℕ) : ℝ) - 1) * A i i +
        ∑ j ∈ Finset.univ.erase i, (A j j + ((n - k : ℕ) : ℝ) * (d j / d i) * |A j i|) ≤ -η) :
    let D := Matrix.diagonal d
    shiftedLogNorm ∞ k D A ≤ -η ∧
      scaledLpLogNorm ∞ (multCompound k D) (addCompound k A) ≤ -η ∧
      IsInfinitesimalKContracting k (scaledLpLogNorm ∞ (multCompound k D))
        (fun _ _ ↦ A) Set.univ η := by
  intro D
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hD : IsUnit D.det := isUnit_det_diagonal_of_pos hd
  have hDinv : D⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := diagonal_inv_eq_of_pos hd
  have hentry : ∀ j i : Fin n, (D * (-A) * D⁻¹) j i = -(d j / d i) * A j i := fun j i ↦ by
    rw [hDinv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, div_eq_mul_inv]
    ring
  have hdiag : ∀ i : Fin n, (D * (-A) * D⁻¹) i i = -A i i := fun i ↦ by
    rw [hentry i i, div_self (hd i).ne', neg_one_mul]
  have hoff : ∀ i j : Fin n, |(D * (-A) * D⁻¹) j i| = (d j / d i) * |A j i| := fun i j ↦ by
    rw [hentry j i, abs_mul, abs_neg, abs_of_pos (div_pos (hd j) (hd i))]
  have hτ : shiftedLogNorm ∞ k D A ≤ -η := by
    have : Fact (1 ≤ conjExp ∞) := ⟨one_le_conjExp Fact.out⟩
    rw [shiftedLogNorm_def, scaledLpLogNorm_congr_exp conjExp_top, scaledLpLogNorm_def,
      lpLogNorm_one_eq_sup']
    have hsup_le : ∀ i : Fin n,
        A.trace + ((n - k : ℕ) : ℝ) *
          ((D * (-A) * D⁻¹) i i + ∑ j ∈ Finset.univ.erase i, |(D * (-A) * D⁻¹) j i|) ≤ -η := by
      intro i
      rw [hdiag i]
      simp_rw [hoff i]
      have htr : A.trace = A i i + ∑ j ∈ Finset.univ.erase i, A j j := by
        rw [Matrix.trace]
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ A j j) (Finset.mem_univ i)).symm
      have hsum_eq :
          ∑ j ∈ Finset.univ.erase i, (A j j + ((n - k : ℕ) : ℝ) * (d j / d i) * |A j i|) =
            (∑ j ∈ Finset.univ.erase i, A j j) +
              ((n - k : ℕ) : ℝ) * ∑ j ∈ Finset.univ.erase i, (d j / d i) * |A j i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hi := hdom i
      rw [hsum_eq] at hi
      rw [htr]
      linarith
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin n ↦ (D * (-A) * D⁻¹) i i + ∑ j ∈ Finset.univ.erase i, |(D * (-A) * D⁻¹) j i|)
    rw [hi_max]
    exact hsup_le i_max
  exact ⟨hτ, (thm_k_cont_no_add (Or.inr (Or.inr rfl)) hkn hD A).trans hτ,
    isInfinitesimalKContracting_const_of_shiftedLogNorm_le (Or.inr (Or.inr rfl)) hkn hD hη hτ⟩

/-- Specialization of `coro_trace_dominance` to `k = n` (`root.tex:1866-1869`): condition `eq:scdom`
reduces directly to `tr(A) ≤ -η < 0`. -/
theorem coro_trace_dominance_top {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    {η : ℝ} (hη : 0 < η) (htr : A.trace ≤ -η) :
    let D := Matrix.diagonal d
    shiftedLogNorm ∞ n D A ≤ -η ∧
      scaledLpLogNorm ∞ (multCompound n D) (addCompound n A) ≤ -η ∧
      IsInfinitesimalKContracting n (scaledLpLogNorm ∞ (multCompound n D))
        (fun _ _ ↦ A) Set.univ η := by
  refine coro_trace_dominance hn le_rfl A d hd hη fun i ↦ ?_
  have htr_split : A.trace = A i i + ∑ j ∈ Finset.univ.erase i, A j j := by
    rw [Matrix.trace]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ A j j) (Finset.mem_univ i)).symm
  simpa [htr_split] using htr

/-- Specialization of `coro_trace_dominance` to `k = n - 1` and `D = 1` (`root.tex:1870-1875`):
if `tr(A) - a_{pp} + ∑_{j ≠ p} |a_{jp}| ≤ -η < 0` for all `p : Fin n` (`2 ≤ n`), then the LTI
system is infinitesimally `(n - 1)`-contracting with rate `η` in the `ℓ^∞` norm. -/
theorem coro_trace_dominance_pred {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {η : ℝ} (hη : 0 < η)
    (hdom : ∀ p : Fin n, A.trace - A p p + ∑ j ∈ Finset.univ.erase p, |A j p| ≤ -η) :
    shiftedLogNorm ∞ (n - 1) 1 A ≤ -η ∧
      scaledLpLogNorm ∞ (multCompound (n - 1) 1) (addCompound (n - 1) A) ≤ -η ∧
      IsInfinitesimalKContracting (n - 1) (scaledLpLogNorm ∞ (multCompound (n - 1) 1))
        (fun _ _ ↦ A) Set.univ η := by
  have h := coro_trace_dominance (k := n - 1) (by omega) (by omega) A (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) hη fun p ↦ ?_
  · simpa [Matrix.diagonal_one] using h
  · have hsub : n - (n - 1) = 1 := by omega
    have htr_split : A.trace - A p p = ∑ j ∈ Finset.univ.erase p, A j j := by
      have h1 : A.trace = A p p + ∑ j ∈ Finset.univ.erase p, A j j := by
        rw [Matrix.trace]
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ A j j) (Finset.mem_univ p)).symm
      linarith
    have hp := hdom p
    rw [htr_split, ← Finset.sum_add_distrib] at hp
    simpa [hsub] using hp

end LTIApplications

/-! ### Section 5.2: $k$-contraction in LTV systems -/

section LTVApplications

/-- **Proposition `prop:ltv_suff` (`root.tex:1950-1972`)**: if `P ≻ 0` with `P² = Q`,
`A(t)ᵀ Q + Q A(t) + 2 θ(t) Q ⪰ 0`, and `tr(A(t)) + (n - k) θ(t) ≤ -η < 0` for all `t ≥ 0`
(`1 ≤ k ≤ n`), then `τ_{2,k}(A(t)) ≤ -η` and `μ_{2, P^{(k)}}(A(t)^{[k]}) ≤ -η` for all `t ≥ 0`,
so the LTV system `Ẋ(t) = A(t) X(t)` is infinitesimally `k`-contracting with rate `η` with respect
to the scaled Euclidean norm `|·|_{2, P}`. -/
theorem prop_ltv_suff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (θ : ℝ → ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) {η : ℝ} (hη : 0 < η)
    (hP : P.PosDef) (hPQ : P * P = Q)
    (hLMI : ∀ t : ℝ, 0 ≤ t → ((A t)ᵀ * Q + Q * A t + (2 * θ t) • Q).PosSemidef)
    (hbound : ∀ t : ℝ, 0 ≤ t → (A t).trace + ((n - k : ℕ) : ℝ) * θ t ≤ -η) :
    (∀ t : ℝ, 0 ≤ t → shiftedLogNorm 2 k P (A t) ≤ -η) ∧
      (∀ t : ℝ, 0 ≤ t → scaledLpLogNorm 2 (multCompound k P) (addCompound k (A t)) ≤ -η) ∧
      IsInfinitesimalKContracting k (scaledLpLogNorm 2 (multCompound k P))
        (fun t _ ↦ A t) Set.univ η := by
  have : NeZero n := ⟨by omega⟩
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hmu := lemma_smith_thetabo A θ Q P hP hPQ hLMI
  have hτ : ∀ t : ℝ, 0 ≤ t → shiftedLogNorm 2 k P (A t) ≤ -η := fun t ht ↦ by
    have : Fact (1 ≤ conjExp 2) := ⟨one_le_conjExp Fact.out⟩
    rw [shiftedLogNorm_def, scaledLpLogNorm_congr_exp conjExp_two]
    have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle := hmu t ht
    have hb := hbound t ht
    nlinarith
  refine ⟨hτ,
    fun t ht ↦ (thm_k_cont_no_add (Or.inr (Or.inl rfl)) hkn hP_unit (A t)).trans (hτ t ht),
    isInfinitesimalKContracting_of_shiftedLogNorm_le (Or.inr (Or.inl rfl)) hkn hP_unit hη
      fun t ht _ _ ↦ hτ t ht⟩

/-- **Example (`root.tex:1976-1999`) — uncertain polytopic LTI system with constant trace**:
if vertices `V 0, …, V (s - 1)` all share trace `r`, satisfy the common quadratic LMI
`(V i)ᵀ Q + Q (V i) + 2 θ Q ⪰ 0` (`P ≻ 0`, `P² = Q`), and `r + (n - k) θ ≤ -η < 0`, then every
matrix `A ∈ convexHull ℝ (Set.range V)` satisfies `τ_{2,k}(A) ≤ -η`,
`μ_{2, P^{(k)}}(A^{[k]}) ≤ -η`, and yields an infinitesimally `k`-contracting LTI system. -/
theorem example_uncertain_lti_polytope {k n s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (V : Fin s → Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (htrace : ∀ i : Fin s, (V i).trace = r)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) {η : ℝ} (hη : 0 < η)
    (hP : P.PosDef) (hPQ : P * P = Q)
    (hLMI : ∀ i : Fin s, ((V i)ᵀ * Q + Q * V i + (2 * θ) • Q).PosSemidef)
    (hbound : r + ((n - k : ℕ) : ℝ) * θ ≤ -η) :
    ∀ A ∈ convexHull ℝ (Set.range V),
      shiftedLogNorm 2 k P A ≤ -η ∧
        scaledLpLogNorm 2 (multCompound k P) (addCompound k A) ≤ -η ∧
        IsInfinitesimalKContracting k (scaledLpLogNorm 2 (multCompound k P))
          (fun _ _ ↦ A) Set.univ η := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hV : ∀ i : Fin s, shiftedLogNorm 2 k P (V i) ≤ -η := fun i ↦ by
    have : Fact (1 ≤ conjExp 2) := ⟨one_le_conjExp Fact.out⟩
    rw [shiftedLogNorm_def, scaledLpLogNorm_congr_exp conjExp_two, htrace i]
    have hle := scaledLpLogNorm_two_neg_le_of_posSemidef_lyapunov hP hPQ (hLMI i)
    have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  intro A hA
  have hτ : shiftedLogNorm 2 k P A ≤ -η := shiftedLogNorm_convexHull_le 2 k P V hV hA
  exact ⟨hτ, (thm_k_cont_no_add (Or.inr (Or.inl rfl)) hkn hP_unit A).trans hτ,
    isInfinitesimalKContracting_const_of_shiftedLogNorm_le (Or.inr (Or.inl rfl)) hkn hP_unit hη hτ⟩

end LTVApplications

/-! ### Section 5.4: Li–Wang criterion and local asymptotic stability -/

section LiWangAndLocalStability

private lemma eval_zero_pos_of_monic_of_aeval_re_neg {p : Polynomial ℝ} (hp : p.Monic)
    (hroots : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0) :
    0 < p.eval 0 := by
  by_contra hle
  push Not at hle
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hdeg_pos
  · have hlc : p.coeff 0 = 1 := by
      have h := hp.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg0] at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C, hlc] at hle
    linarith
  · have htend : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := p)
        (by rw [Polynomial.degree_eq_natDegree hp.ne_zero]; exact_mod_cast hdeg_pos)
        (by rw [hp.leadingCoeff]; positivity)
    have hev : ∀ᶠ x : ℝ in atTop, 0 ≤ x ∧ 0 ≤ p.eval x :=
      (eventually_ge_atTop (0 : ℝ)).and (htend.eventually (eventually_ge_atTop (0 : ℝ)))
    obtain ⟨b, hb0, hpb⟩ := hev.exists
    obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc hb0 p.continuous.continuousOn ⟨hle, hpb⟩
    dsimp only at hpt
    have haeval : Polynomial.aeval (t : ℂ) p = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Complex.coe_algebraMap,
        Polynomial.eval_map_apply, hpt, map_zero]
    have hlt := hroots (t : ℂ) haeval
    simp only [Complex.ofReal_re] at hlt
    linarith [ht.1]

private lemma charpoly_eval_zero_eq_neg_one_pow_mul_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.charpoly.eval 0 = (-1 : ℝ) ^ n * A.det := by
  rw [Matrix.eval_charpoly]
  have hzero : Matrix.scalar (Fin n) (0 : ℝ) - A = -A := by
    ext i j
    simp [Matrix.scalar_apply]
  rw [hzero, Matrix.det_neg, Fintype.card_fin]

private lemma aeval_conj_eq_zero {p : Polynomial ℝ} {z : ℂ}
    (hz : Polynomial.aeval z p = 0) :
    Polynomial.aeval (starRingEnd ℂ z) p = 0 := by
  have h := congrArg (starRingEnd ℂ) hz
  have hcomm : starRingEnd ℂ (Polynomial.aeval z p) = Polynomial.aeval (starRingEnd ℂ z) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext x
    simp
  rw [hcomm, map_zero] at h
  exact h

private lemma add_mem_roots_addCompound_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℂ}
    (hAdd_roots : (addCompound 2 (A.map Complex.ofReal)).charpoly.roots =
      Finset.univ.val.map (fun i : Fin (n.choose 2) ↦ ∑ r : Fin 2, lam (lexEmbEquiv 2 n i r)))
    {i j : Fin n} (hij : i ≠ j) :
    Polynomial.aeval (lam i + lam j) (addCompound 2 A).charpoly = 0 := by
  have hlt_case : ∀ a b : Fin n, a < b →
      Polynomial.aeval (lam a + lam b) (addCompound 2 A).charpoly = 0 := fun a b hab ↦ by
    let α : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono ![a, b] (by
      intro r s hrs
      fin_cases r <;> fin_cases s
      · exact absurd hrs (lt_irrefl _)
      · exact hab
      · exact absurd hrs (by decide)
      · exact absurd hrs (lt_irrefl _))
    let idx : Fin (n.choose 2) := (lexEmbEquiv 2 n).symm α
    have hsum : ∑ r : Fin 2, lam (lexEmbEquiv 2 n idx r) = lam a + lam b := by
      have hidx : lexEmbEquiv 2 n idx = α := Equiv.apply_symm_apply _ _
      rw [hidx, Fin.sum_univ_two]
      rfl
    have hmem : lam a + lam b ∈ ((addCompound 2 A).map Complex.ofReal).charpoly.roots := by
      rw [addCompound_map_ofReal, hAdd_roots]
      exact Multiset.mem_map.mpr ⟨idx, Finset.mem_univ idx, hsum⟩
    exact aeval_charpoly_eq_zero_of_mem_roots hmem
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case i j hlt
  · rw [add_comm]
    exact hlt_case j i hgt

/-- **Li–Wang Hurwitz criterion (`eq:twocond`, `root.tex:2284-2288`)**: a real matrix
`A ∈ ℝ^{n × n}` is Hurwitz stable if and only if its second additive compound `A^{[2]}` is Hurwitz
stable and `(-1)^n det(A) > 0`. -/
theorem isHurwitzStable_iff_addCompound_two_and_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsHurwitzStable ↔ (addCompound 2 A).IsHurwitzStable ∧ 0 < (-1 : ℝ) ^ n * A.det := by
  obtain ⟨lam, hA_roots, hAdd_roots⟩ := roots_charpoly_addCompound 2 (A.map Complex.ofReal)
  constructor
  · intro hA
    have hA' := Matrix.isHurwitzStable_iff.mp hA
    refine ⟨?_, ?_⟩
    · rw [Matrix.isHurwitzStable_iff]
      intro z hz
      have hmem : z ∈ (addCompound 2 (A.map Complex.ofReal)).charpoly.roots := by
        rw [← addCompound_map_ofReal]
        exact mem_roots_of_aeval_charpoly_eq_zero hz
      rw [hAdd_roots] at hmem
      obtain ⟨idx, _, rfl⟩ := Multiset.mem_map.mp hmem
      rw [Fin.sum_univ_two, Complex.add_re]
      have hre : ∀ r : Fin 2, (lam (lexEmbEquiv 2 n idx r)).re < 0 := fun r ↦ by
        apply hA'
        apply aeval_charpoly_eq_zero_of_mem_roots
        rw [hA_roots]
        exact Multiset.mem_map.mpr
          ⟨lexEmbEquiv 2 n idx r, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
      linarith [hre 0, hre 1]
    · rw [← charpoly_eval_zero_eq_neg_one_pow_mul_det]
      exact eval_zero_pos_of_monic_of_aeval_re_neg (Matrix.charpoly_monic A) hA'
  · rintro ⟨h2, hdet⟩
    have h2' := Matrix.isHurwitzStable_iff.mp h2
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    by_contra hge
    push Not at hge
    have hz_mem : z ∈ Finset.univ.val.map lam := by
      rw [← hA_roots]
      exact mem_roots_of_aeval_charpoly_eq_zero hz
    obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hz_mem
    have hpair : ∀ i j : Fin n, i ≠ j → (lam i).re + (lam j).re < 0 := fun i j hij ↦ by
      have hlt := h2' (lam i + lam j) (add_mem_roots_addCompound_two hAdd_roots hij)
      simpa [Complex.add_re] using hlt
    by_cases him : z.im = 0
    · let r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simpa using him)
      have hr_root : A.charpoly.IsRoot r := by
        have h1 : ((A.charpoly.eval r : ℝ) : ℂ) = 0 := by
          rw [hz_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Complex.coe_algebraMap,
            Polynomial.eval_map_apply] at hz
          simpa using hz
        exact Complex.ofReal_eq_zero.mp h1
      have hr_pos : 0 < r := by
        refine lt_of_le_of_ne hge fun hr0 ↦ ?_
        have h0 : A.charpoly.eval 0 = 0 := by simpa [← hr0] using hr_root
        rw [charpoly_eval_zero_eq_neg_one_pow_mul_det] at h0
        linarith
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
      have hq_monic : q.Monic :=
        Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C r) (hq_eq ▸ A.charpoly_monic)
      have hmap_eq : (A.map Complex.ofReal).charpoly =
          (Polynomial.X - Polynomial.C (r : ℂ)) * q.map (algebraMap ℝ ℂ) := by
        have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
        rw [hmap, Matrix.charpoly_map, hq_eq, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C]
        rfl
      have hprod_ne : (Polynomial.X - Polynomial.C (r : ℂ)) * q.map (algebraMap ℝ ℂ) ≠ 0 := by
        rw [← hmap_eq]
        exact (Matrix.charpoly_monic _).ne_zero
      have hroots_q : (q.map (algebraMap ℝ ℂ)).roots = (Finset.univ.erase i₀).val.map lam := by
        have h1 : Finset.univ.val.map lam =
            ({(r : ℂ)} : Multiset ℂ) + (q.map (algebraMap ℝ ℂ)).roots := by
          rw [← hA_roots, hmap_eq, Polynomial.roots_mul hprod_ne, Polynomial.roots_X_sub_C]
        have h2 : Finset.univ.val.map lam =
            ({(r : ℂ)} : Multiset ℂ) + (Finset.univ.erase i₀).val.map lam := by
          have huniv : Finset.univ = insert i₀ (Finset.univ.erase i₀) :=
            (Finset.insert_erase (Finset.mem_univ i₀)).symm
          conv_lhs => rw [huniv]
          rw [Finset.insert_val_of_notMem (Finset.notMem_erase i₀ Finset.univ), Multiset.map_cons,
            hi₀, hz_eq, ← Multiset.singleton_add]
        exact (add_right_inj ({(r : ℂ)} : Multiset ℂ)).mp (h1.symm.trans h2)
      have hq_roots_neg : ∀ w : ℂ, Polynomial.aeval w q = 0 → w.re < 0 := fun w hw ↦ by
        have hw_mem : w ∈ (q.map (algebraMap ℝ ℂ)).roots := by
          rw [Polynomial.mem_roots (hq_monic.map (algebraMap ℝ ℂ)).ne_zero, Polynomial.IsRoot.def]
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hw
        rw [hroots_q] at hw_mem
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hw_mem
        have hne : i₀ ≠ j := (Finset.ne_of_mem_erase (Finset.mem_def.mpr hj)).symm
        have hsum := hpair i₀ j hne
        rw [hi₀] at hsum
        linarith
      have hq0_pos : 0 < q.eval 0 :=
        eval_zero_pos_of_monic_of_aeval_re_neg hq_monic hq_roots_neg
      have heval0 : A.charpoly.eval 0 = -(r * q.eval 0) := by
        rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [charpoly_eval_zero_eq_neg_one_pow_mul_det] at heval0
      nlinarith
    · have hconj_ne : starRingEnd ℂ z ≠ z := fun h ↦ by
        have hi := congrArg Complex.im h
        simp only [Complex.conj_im] at hi
        exact him (by linarith)
      have hconj_mem : starRingEnd ℂ z ∈ Finset.univ.val.map lam := by
        rw [← hA_roots]
        exact mem_roots_of_aeval_charpoly_eq_zero (aeval_conj_eq_zero hz)
      obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp hconj_mem
      have hne : i₀ ≠ j₀ := fun h ↦ hconj_ne (by rw [← hj₀, ← h, hi₀])
      have hsum := hpair i₀ j₀ hne
      rw [hi₀, hj₀, Complex.conj_re] at hsum
      linarith

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hmem.2]

private lemma isLyapunovStable_innerProductSpace_of_hasFDerivAt_isHurwitzStable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → H} {y₀ : H} {B : H →L[ℝ] H}
    (hg0 : g y₀ = 0) (hgderiv : HasFDerivAt g B y₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable g y₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hgderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨hg0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (ρ₁ / 2)
  have hr : 0 < r := lt_min hε (half_pos hρ₁)
  let Bbar : ℝ := c₁ * r ^ 2
  have hBbar : 0 < Bbar := by positivity
  let δ : ℝ := Real.sqrt (Bbar / c₂)
  refine ⟨δ, Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ y hy hy0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s - y₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (y s - y₀) (g (y s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hy.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hy.hasDerivWithinAt_Ici hs).sub_const y₀)
  have hV0 : V 0 < Bbar := by
    have hsq : ‖y 0 - y₀‖ ^ 2 < Bbar / c₂ := by
      have h := sq_lt_sq' (by linarith [norm_nonneg (y 0 - y₀)]) hy0
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at h
    calc V 0 ≤ c₂ * ‖y 0 - y₀‖ ^ 2 := hup _
      _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := y s - y₀
    have hu_le : ‖u‖ ≤ r :=
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hVs) hc₁) hr.le
    have hu_lt : dist (y s) y₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact hu_le.trans_lt ((min_le_right ε (ρ₁ / 2)).trans_lt (half_lt_self hρ₁))
    have hrem_s : ‖g (y s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hg0, sub_zero, u] using hrem hu_lt
    set w : H := g (y s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show g (y s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    nlinarith [sq_nonneg ‖u‖]
  have hVt : V t < Bbar :=
    lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0 hV_dec t ht
  have hsq_lt : ‖y t - y₀‖ ^ 2 < r ^ 2 :=
    lt_of_mul_lt_mul_left ((hlow (y t - y₀)).trans_lt hVt) hc₁.le
  exact (lt_of_pow_lt_pow_left₀ 2 hr.le hsq_lt).trans_le (min_le_left ε (ρ₁ / 2))

/-- **Poincaré–Lyapunov local asymptotic stability bridge**: if `f : (ι → ℝ) → (ι → ℝ)` vanishes
at `x₀` and has Hurwitz-stable Jacobian matrix `J` at `x₀`, then `x₀` is locally asymptotically
stable (`ODE.IsLocallyAsymptoticallyStable f x₀`). -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let H := EuclideanSpace ℝ ι
  let e : (ι → ℝ) ≃L[ℝ] H := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
  let B : H →L[ℝ] H := (e : (ι → ℝ) →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] (ι → ℝ)))
  have hA : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
  let g : H → H := fun y ↦ e (f (e.symm y))
  have hg0 : g (e x₀) = 0 := by simp [g, hf0]
  have hgderiv : HasFDerivAt g B (e x₀) := by
    have hf' : HasFDerivAt f A (e.symm (e x₀)) := by simpa using hfderiv
    exact (e : (ι → ℝ) →L[ℝ] H).hasFDerivAt.comp (e x₀)
      (hf'.comp (e x₀) (e.symm : H →L[ℝ] (ι → ℝ)).hasFDerivAt)
  have hlyap : ODE.IsLyapunovStable f x₀ :=
    (ODE.isLyapunovStable_conj_iff e f x₀).mp
      (isLyapunovStable_innerProductSpace_of_hasFDerivAt_isHurwitzStable hg0 hgderiv hB)
  obtain ⟨δ, hδ, K, _, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
  refine ⟨hlyap, δ, hδ.1, fun x hx h0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdecay x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) h0 t ht).2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

/-- **Corollary (`eq:jep2`, `eq:m1n`, `root.tex:2298-2316`) — compound-free local asymptotic
stability**: for `n ≥ 2`, an equilibrium `e` of `ẋ = f(x)` with Jacobian `J` at `e`, if there
exist `p ∈ {1, 2, ∞}` and invertible `T` such that `τ_{p,2}(J) < 0` and `(-1)^n det(J) > 0`, then
`J` is Hurwitz stable and `e` is locally asymptotically stable. -/
theorem coro_local_asymptotic_stability {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {e : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hf0 : f e = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2 ∨ p = ∞)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hτ : shiftedLogNorm p 2 T J < 0) (hdet : 0 < (-1 : ℝ) ^ n * J.det) :
    J.IsHurwitzStable ∧ ODE.IsLocallyAsymptoticallyStable f e := by
  have hmu : scaledLpLogNorm p (multCompound 2 T) (addCompound 2 J) < 0 :=
    (thm_k_cont_no_add hp hn hT J).trans_lt hτ
  have h2 : (addCompound 2 J).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    exact (re_root_charpoly_le_scaledLpLogNorm p (isUnit_multCompound 2 hT) hz).trans_lt hmu
  have hJ : J.IsHurwitzStable :=
    (isHurwitzStable_iff_addCompound_two_and_det J).mpr ⟨h2, hdet⟩
  exact ⟨hJ, isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hf0 hfderiv hJ⟩

/-- Exponential local decay companion to `coro_local_asymptotic_stability`: under the same
compound-free hypotheses `τ_{p,2}(J) < 0` and `(-1)^n det(J) > 0` (`n ≥ 2`), for every radius
`r > 0` solutions starting sufficiently close to `e` stay inside the `r`-ball and decay
exponentially to `e`. -/
theorem coro_local_exp_decay {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {e : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : 0 < r)
    (hf0 : f e = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2 ∨ p = ∞)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hτ : shiftedLogNorm p 2 T J < 0) (hdet : 0 < (-1 : ℝ) ^ n * J.det) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin n → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - e‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - e‖ < r ∧
          ‖x t - e‖ ≤ K * Real.exp (-α * t) * ‖x 0 - e‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv
    (coro_local_asymptotic_stability hn hf0 hfderiv hp hT hτ hdet).1

end LiWangAndLocalStability

end Papers.arxiv_2209_01046
