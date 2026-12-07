module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Risk-averse controller design against data injection attacks on actuators for uncertain
   control systems", arXiv:2203.00055, https://arxiv.org/abs/2203.00055, DOI:
   https://doi.org/10.23919/ACC53348.2022.9867257. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SingularValues
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Toeplitz rollouts, stacked OOG, and the impact proxy

This module formalizes Section IV (part 1) and Appendix Lemma A.1 and Lemma 4.1 of Anand and
Teixeira (ACC 2022, `arXiv:2203.00055`). Over a finite horizon `N_h`, the zero-initial-state
closed-loop trajectory is expressed via block lower-triangular Toeplitz matrices `toeplitzFxa`,
`toeplitzFea`, `toeplitzFex`, `toeplitzFp`, and `toeplitzFr`, giving the stacked output-to-output
gain (`stackedOOG`) as `ε_r * σ₀(κ)²` where `κ = F_p F_r⁻¹` (`kappaMat`). Applying AM-GM to
reciprocal singular values yields the repaired convex-proxy upper bound in terms of `impactProxy`.

## Main declarations

* `Ax`, `Ae` — closed-loop state and estimation-error transition matrices.
* `toeplitzFxa`, `toeplitzFea`, `toeplitzFex`, `toeplitzFp`, `toeplitzFr`, `toeplitzFrSec4` — block
  Toeplitz rollout operators on `Fin N_h × Fin n_x`.
* `toeplitz_rollout_eq` — exact finite-horizon rollout identity from zero initial state.
* `det_blockLowerTriangular`, `det_toeplitzFxa`, `det_toeplitzFp`, `det_toeplitzFr`,
  `det_kappaMat`, `det_toeplitzFrSec4`, `det_kappaMatSec4` — block-triangular determinant and
  invertibility results.
* `vecSqNorm`, `stackedOOG`, `stackedOOG_eq_eps_mul_maxSingularValue_sq`, `sdp_quadratic_iff` —
  exact stacked OOG formula and SDP quadratic-form equivalence.
* `am_gm_nonneg_fin`, `singularValues_inv_eq_inv_singularValues_rev` — finite nonnegative AM-GM
  and reciprocal singular-value identity.
* `impactProxy`, `impactProxySec4`, `stackedOOG_le_impactProxy_bound` — convex impact proxies
  and repaired OOG bound.

## Source correspondence

* `5_design_problem.tex` — stacked vectors, Toeplitz matrices,
  stacked OOG, and Lemma 4.1.
* `proof.tex` (lines 1–38) — Appendix Lemma A.1 and proof of
  Lemma 4.1.

## Formalization Notes

* Section IV (`5_design_problem.tex` line 31) writes `A_{e,j} := A_j - L C = A + ΔA - L C`,
  whereas Section II (`2_Problembackground.tex` lines 17 and 56) derives the observer error
  transition matrix `A - L C`. `ToeplitzOOG.lean` repairs `Ae` to `A - L * C` (matching
  `ClosedLoop.clA` for all `ΔA`), repairs the stray `B` in the bottom row of `F_{ex}`
  (`5_design_problem.tex` line 37), and repairs Lemma 4.1 (`5_design_problem.tex` line 51;
  `proof.tex` lines 18, 34–36) by squaring the singular-value upper bound and using
  `|\det(C_J C⁻¹)^{N_h}|` (`stackedOOG_le_impactProxy_bound`), while making explicit
  `IsUnit C_J.det` and the nonnegativity hypothesis in Lemma A.1 (`proof.tex` lines 6–8). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Matrix Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2203_00055

section ToeplitzMatrices

variable {n_x : ℕ}

/-- Closed-loop plant transition matrix `A + ΔA + B * K * C`. -/
def Ax (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  A + ΔA + B * K * C

/-- Unfolding lemma for `Ax`. -/
theorem A_x_def (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Ax A ΔA B C K = A + ΔA + B * K * C := by rfl

/-- Closed-loop observer error transition matrix `A - L * C` (Section II Eq. (7), repaired from
Section IV `5_design_problem.tex` line 31's `A_j - L C`). -/
def Ae (A C L : Matrix (Fin n_x) (Fin n_x) ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  A - L * C

/-- Unfolding lemma for `Ae`. -/
theorem A_e_def (A C L : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Ae A C L = A - L * C := by rfl

/-- Block lower-triangular Toeplitz matrix mapping stacked attacks to stacked plant states. -/
def toeplitzFxa (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if s.val ≤ t.val then ((A + ΔA + B * K * C) ^ (t.val - s.val) * B) i j else 0

/-- Entrywise formula for `toeplitzFxa`. -/
@[simp, grind =]
theorem toeplitzFxa_apply (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (t s : Fin N_h) (i j : Fin n_x) :
    toeplitzFxa A ΔA B C K N_h (t, i) (s, j) =
      if s.val ≤ t.val then ((Ax A ΔA B C K) ^ (t.val - s.val) * B) i j else 0 := by rfl

/-- Block lower-triangular Toeplitz matrix from stacked attacks directly to estimation errors. -/
def toeplitzFea (A B C L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if s.val ≤ t.val then ((A - L * C) ^ (t.val - s.val) * B) i j else 0

/-- Entrywise formula for `toeplitzFea`. -/
@[simp, grind =]
theorem toeplitzFea_apply (A B C L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (t s : Fin N_h) (i j : Fin n_x) :
    toeplitzFea A B C L N_h (t, i) (s, j) =
      if s.val ≤ t.val then ((Ae A C L) ^ (t.val - s.val) * B) i j else 0 := by rfl

/-- Strictly block lower-triangular Toeplitz matrix coupling stacked states to estimation errors. -/
def toeplitzFex (A ΔA C L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if s.val < t.val then ((A - L * C) ^ (t.val - 1 - s.val) * ΔA) i j else 0

/-- Entrywise formula for `toeplitzFex`. -/
@[simp, grind =]
theorem toeplitzFex_apply (A ΔA C L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (t s : Fin N_h) (i j : Fin n_x) :
    toeplitzFex A ΔA C L N_h (t, i) (s, j) =
      if s.val < t.val then ((Ae A C L) ^ (t.val - 1 - s.val) * ΔA) i j else 0 := by rfl

/-- Stacked map from attack inputs to performance outputs. -/
def toeplitzFp (A ΔA B C C_J K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.kronecker (1 : Matrix (Fin N_h) (Fin N_h) ℝ) C_J * toeplitzFxa A ΔA B C K N_h

/-- Unfolding lemma for `toeplitzFp`. -/
theorem toeplitzFp_def (A ΔA B C C_J K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    toeplitzFp A ΔA B C C_J K N_h =
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J * toeplitzFxa A ΔA B C K N_h := by rfl

/-- Stacked map from attack inputs to detection residuals. -/
def toeplitzFr (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.kronecker (1 : Matrix (Fin N_h) (Fin N_h) ℝ) C *
    (toeplitzFea A B C L N_h + toeplitzFex A ΔA C L N_h * toeplitzFxa A ΔA B C K N_h)

/-- Unfolding lemma for `toeplitzFr`. -/
theorem toeplitzFr_def (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    toeplitzFr A ΔA B C K L N_h =
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
        (toeplitzFea A B C L N_h + toeplitzFex A ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) := by
  rfl

private theorem one_kronecker_mulVec {N_h : ℕ} (D : Matrix (Fin n_x) (Fin n_x) ℝ)
    (v : Fin N_h × Fin n_x → ℝ) (t : Fin N_h) :
    (fun i ↦ ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ D *ᵥ v) (t, i)) =
      D *ᵥ (fun j ↦ v (t, j)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single t (fun u _ hut ↦ Finset.sum_eq_zero fun k _ ↦ by
    simp [hut.symm]) (by simp)]
  simp

private theorem one_kronecker_mul_apply {N_h : ℕ} (D : Matrix (Fin n_x) (Fin n_x) ℝ)
    (M : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (t s : Fin N_h) (i j : Fin n_x) :
    ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ D * M) (t, i) (s, j) =
      (D * Matrix.of fun i' j' ↦ M (t, i') (s, j')) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single t (fun u _ hut ↦ Finset.sum_eq_zero fun k _ ↦ by
    simp [hut.symm]) (by simp)]
  simp

end ToeplitzMatrices

section Rollout

variable {n_x N_h : ℕ}

/-- Discrete-time plant state trajectory from zero initial state driven by stacked attack `a_vec`.
-/
def rolloutXp (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) : ℕ → Fin n_x → ℝ
  | 0 => 0
  | k + 1 =>
      Ax A ΔA B C K *ᵥ rolloutXp A ΔA B C K a_vec k +
        B *ᵥ fun i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0

@[simp]
theorem rolloutXp_zero (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) : rolloutXp A ΔA B C K a_vec 0 = 0 := by rfl

theorem rolloutXp_succ (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) (k : ℕ) :
    rolloutXp A ΔA B C K a_vec (k + 1) =
      Ax A ΔA B C K *ᵥ rolloutXp A ΔA B C K a_vec k +
        B *ᵥ fun i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0 := by rfl

/-- Discrete-time estimation-error trajectory from zero initial state driven by `a_vec`. -/
def rolloutErr (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) : ℕ → Fin n_x → ℝ
  | 0 => 0
  | k + 1 =>
      Ae A C L *ᵥ rolloutErr A ΔA B C K L a_vec k +
        ΔA *ᵥ rolloutXp A ΔA B C K a_vec k +
        B *ᵥ fun i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0

@[simp]
theorem rolloutErr_zero (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) : rolloutErr A ΔA B C K L a_vec 0 = 0 := by rfl

theorem rolloutErr_succ (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) (k : ℕ) :
    rolloutErr A ΔA B C K L a_vec (k + 1) =
      Ae A C L *ᵥ rolloutErr A ΔA B C K L a_vec k +
        ΔA *ᵥ rolloutXp A ΔA B C K a_vec k +
        B *ᵥ fun i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0 := by rfl

private theorem rollout_eq_sum_pow_mulVec
    (M : Matrix (Fin n_x) (Fin n_x) ℝ) (z u : ℕ → Fin n_x → ℝ)
    (hz0 : z 0 = 0) (hzstep : ∀ k < N_h, z (k + 1) = M *ᵥ z k + u k) :
    ∀ k < N_h, z (k + 1) = ∑ s ∈ Finset.range (k + 1), (M ^ (k - s)) *ᵥ u s := by
  intro k hk
  induction k with
  | zero => simp [hzstep 0 hk, hz0]
  | succ k ih =>
      rw [hzstep (k + 1) hk, ih (Nat.lt_of_succ_lt hk), Matrix.mulVec_sum]
      have hsum : ∑ s ∈ Finset.range (k + 1), M *ᵥ (M ^ (k - s) *ᵥ u s) =
          ∑ s ∈ Finset.range (k + 1), M ^ (k + 1 - s) *ᵥ u s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Matrix.mulVec_mulVec, ← pow_succ', show k - s + 1 = k + 1 - s by omega]
      rw [hsum]
      have hlast : u (k + 1) = M ^ (k + 1 - (k + 1)) *ᵥ u (k + 1) := by
        simp [Matrix.one_mulVec]
      conv_rhs => rw [Finset.sum_range_succ, ← hlast]

private theorem lowerToeplitz_mulVec_eq_sum
    (Bseq : ℕ → Matrix (Fin n_x) (Fin n_x) ℝ)
    (T : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ)
    (hT : ∀ (t s : Fin N_h) (i j : Fin n_x),
      T (t, i) (s, j) = if s.val ≤ t.val then Bseq (t.val - s.val) i j else 0)
    (v : Fin N_h × Fin n_x → ℝ) (t : Fin N_h) :
    (fun i ↦ (T *ᵥ v) (t, i)) =
      ∑ s ∈ Finset.range (t.val + 1),
        Bseq (t.val - s) *ᵥ (fun j ↦ if hs : s < N_h then v (⟨s, hs⟩, j) else 0) := by
  ext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_fin_eq_sum_range]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt t.isLt))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxt : x ≤ t.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hxN : x < N_h := hxt.trans_lt t.isLt
    simp [hxN, hT, hxt]
  · intro x hx hnx
    have hxN : x < N_h := Finset.mem_range.mp hx
    have hgt : ¬ x ≤ t.val := by simp only [Finset.mem_range, not_lt] at hnx; omega
    simp [hxN, hT, hgt]

/-- Rollout equivalence for any discrete-time trajectories satisfying the zero-initial-state
closed-loop plant and error recurrences. -/
theorem toeplitz_rollout_eq_of_recurrence
    (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) (x_p e : ℕ → Fin n_x → ℝ)
    (hx0 : x_p 0 = 0) (he0 : e 0 = 0)
    (hxstep : ∀ t : Fin N_h,
      x_p (t.val + 1) = Ax A ΔA B C K *ᵥ x_p t.val + B *ᵥ fun i ↦ a_vec (t, i))
    (hestep : ∀ t : Fin N_h,
      e (t.val + 1) =
        Ae A C L *ᵥ e t.val + ΔA *ᵥ x_p t.val + B *ᵥ fun i ↦ a_vec (t, i)) :
    let x_p_vec : Fin N_h × Fin n_x → ℝ := fun p ↦ x_p (p.1.val + 1) p.2
    ∀ t : Fin N_h,
      (x_p (t.val + 1) = fun i ↦ (toeplitzFxa A ΔA B C K N_h *ᵥ a_vec) (t, i)) ∧
      (e (t.val + 1) = fun i ↦
        (toeplitzFea A B C L N_h *ᵥ a_vec + toeplitzFex A ΔA C L N_h *ᵥ x_p_vec) (t, i)) ∧
      (C_J *ᵥ x_p (t.val + 1) =
        fun i ↦ (toeplitzFp A ΔA B C C_J K N_h *ᵥ a_vec) (t, i)) ∧
      (C *ᵥ e (t.val + 1) =
        fun i ↦ (toeplitzFr A ΔA B C K L N_h *ᵥ a_vec) (t, i)) := by
  intro x_p_vec t
  let u_a : ℕ → Fin n_x → ℝ := fun k i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0
  have hxp_all : ∀ s : Fin N_h,
      x_p (s.val + 1) = fun i ↦ (toeplitzFxa A ΔA B C K N_h *ᵥ a_vec) (s, i) := by
    intro s
    have hs := rollout_eq_sum_pow_mulVec (Ax A ΔA B C K) x_p (fun k ↦ B *ᵥ u_a k) hx0
      (fun m hm ↦ by simpa [u_a, hm] using hxstep ⟨m, hm⟩) s.val s.isLt
    simp only [Matrix.mulVec_mulVec] at hs
    rw [hs, lowerToeplitz_mulVec_eq_sum (fun d ↦ Ax A ΔA B C K ^ d * B) _
      (toeplitzFxa_apply A ΔA B C K N_h)]
  have hxp : x_p (t.val + 1) = fun i ↦ (toeplitzFxa A ΔA B C K N_h *ᵥ a_vec) (t, i) :=
    hxp_all t
  have he_sum : e (t.val + 1) = ∑ s ∈ Finset.range (t.val + 1),
      (Ae A C L ^ (t.val - s)) *ᵥ (ΔA *ᵥ x_p s + B *ᵥ u_a s) :=
    rollout_eq_sum_pow_mulVec (Ae A C L) e (fun k ↦ ΔA *ᵥ x_p k + B *ᵥ u_a k) he0
      (fun m hm ↦ by simpa [u_a, hm, add_assoc] using hestep ⟨m, hm⟩) t.val t.isLt
  have he : e (t.val + 1) = fun i ↦
      (toeplitzFea A B C L N_h *ᵥ a_vec + toeplitzFex A ΔA C L N_h *ᵥ x_p_vec) (t, i) := by
    rw [he_sum]
    simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib, Matrix.mulVec_mulVec]
    have hEa : ∑ s ∈ Finset.range (t.val + 1), (Ae A C L ^ (t.val - s) * B) *ᵥ u_a s =
        fun i ↦ (toeplitzFea A B C L N_h *ᵥ a_vec) (t, i) :=
      (lowerToeplitz_mulVec_eq_sum (fun d ↦ Ae A C L ^ d * B) _
        (toeplitzFea_apply A B C L N_h) a_vec t).symm
    have hEx : ∑ s ∈ Finset.range (t.val + 1),
          (Ae A C L ^ (t.val - s) * ΔA) *ᵥ x_p s =
        fun i ↦ (toeplitzFex A ΔA C L N_h *ᵥ x_p_vec) (t, i) := by
      rw [Finset.sum_range_succ']
      simp only [hx0, Matrix.mulVec_zero, add_zero]
      ext i
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_fin_eq_sum_range]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr t.isLt.le)]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrt : r < t.val := Finset.mem_range.mp hr
        have hrN : r < N_h := hrt.trans t.isLt
        simp [hrN, toeplitzFex_apply, hrt, x_p_vec, show t.val - (r + 1) = t.val - 1 - r by omega]
      · intro r hr hnr
        have hrN : r < N_h := Finset.mem_range.mp hr
        simp only [Finset.mem_range, not_lt] at hnr
        simp [hrN, toeplitzFex_apply, show ¬ r < t.val by omega]
    rw [add_comm (∑ s ∈ Finset.range (t.val + 1), _), hEa, hEx]
    rfl
  have hxpVec_eq : x_p_vec = toeplitzFxa A ΔA B C K N_h *ᵥ a_vec := by
    ext ⟨s, j⟩
    exact congrFun (hxp_all s) j
  refine ⟨hxp, he, ?_, ?_⟩
  · rw [hxp, toeplitzFp_def, ← Matrix.mulVec_mulVec]
    exact (one_kronecker_mulVec C_J _ t).symm
  · rw [he, hxpVec_eq, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, toeplitzFr_def,
      ← Matrix.mulVec_mulVec]
    exact (one_kronecker_mulVec C _ t).symm

/-- Exact finite-horizon Toeplitz rollout identity for `rolloutXp` and `rolloutErr`. -/
theorem toeplitz_rollout_eq (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (a_vec : Fin N_h × Fin n_x → ℝ) :
    let x_p := rolloutXp A ΔA B C K a_vec
    let e := rolloutErr A ΔA B C K L a_vec
    let x_p_vec : Fin N_h × Fin n_x → ℝ := fun p ↦ x_p (p.1.val + 1) p.2
    ∀ t : Fin N_h,
      (x_p (t.val + 1) = fun i ↦ (toeplitzFxa A ΔA B C K N_h *ᵥ a_vec) (t, i)) ∧
      (e (t.val + 1) = fun i ↦
        (toeplitzFea A B C L N_h *ᵥ a_vec + toeplitzFex A ΔA C L N_h *ᵥ x_p_vec) (t, i)) ∧
      (C_J *ᵥ x_p (t.val + 1) =
        fun i ↦ (toeplitzFp A ΔA B C C_J K N_h *ᵥ a_vec) (t, i)) ∧
      (C *ᵥ e (t.val + 1) =
        fun i ↦ (toeplitzFr A ΔA B C K L N_h *ᵥ a_vec) (t, i)) :=
  toeplitz_rollout_eq_of_recurrence A ΔA B C C_J K L a_vec
    (rolloutXp A ΔA B C K a_vec) (rolloutErr A ΔA B C K L a_vec) rfl rfl
    (fun t ↦ by simp [rolloutXp_succ, t.isLt])
    (fun t ↦ by simp [rolloutErr_succ, t.isLt])

end Rollout

section BlockDet

variable {n_x : ℕ}

/-- A block lower-triangular matrix over `Fin N_h × Fin n_x` with constant diagonal block `D`
has determinant `D.det ^ N_h`. -/
theorem det_blockLowerTriangular {N_h : ℕ}
    (M : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_x) ℝ)
    (hzero : ∀ t s : Fin N_h, t < s → ∀ i j, M (t, i) (s, j) = 0)
    (hdiag : ∀ t : Fin N_h, (fun i j ↦ M (t, i) (t, j)) = D) : M.det = D.det ^ N_h := by
  let b : Fin N_h × Fin n_x → (Fin N_h)ᵒᵈ := fun p ↦ OrderDual.toDual p.1
  have hbt : M.BlockTriangular b := fun p q hpq ↦ hzero p.1 q.1 hpq p.2 q.2
  rw [hbt.det_fintype]
  have hblock (k : (Fin N_h)ᵒᵈ) : (M.toSquareBlock b k).det = D.det := by
    let e : { p : Fin N_h × Fin n_x // b p = k } ≃ Fin n_x :=
      { toFun := fun p ↦ p.1.2
        invFun := fun i ↦ ⟨(OrderDual.ofDual k, i), rfl⟩
        left_inv := fun ⟨⟨t, i⟩, ht⟩ ↦ Subtype.ext (Prod.ext ht.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self e (M.toSquareBlock b k)]
    congr 1; ext i j
    exact congrFun (congrFun (hdiag (OrderDual.ofDual k)) i) j
  simp_rw [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_orderDual, Fintype.card_fin]

/-- Determinant of `toeplitzFxa`. -/
theorem det_toeplitzFxa (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    (toeplitzFxa A ΔA B C K N_h).det = B.det ^ N_h :=
  det_blockLowerTriangular _ B (fun _ _ hts _ _ ↦ by simp [Nat.not_le.mpr hts])
    fun _ ↦ by ext i j; simp

/-- Determinant of `toeplitzFp`. -/
theorem det_toeplitzFp (A ΔA B C C_J K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    (toeplitzFp A ΔA B C C_J K N_h).det = (C_J * B).det ^ N_h := by
  refine det_blockLowerTriangular _ (C_J * B) (fun t s hts i j ↦ ?_) (fun t ↦ ?_)
  · rw [toeplitzFp_def, one_kronecker_mul_apply]
    have h0 : (Matrix.of fun i' j' ↦ toeplitzFxa A ΔA B C K N_h (t, i') (s, j')) = 0 := by
      ext i' j'; simp [Nat.not_le.mpr hts]
    rw [h0, Matrix.mul_zero, Matrix.zero_apply]
  · ext i j
    rw [toeplitzFp_def, one_kronecker_mul_apply]
    have hB : (Matrix.of fun i' j' ↦ toeplitzFxa A ΔA B C K N_h (t, i') (t, j')) = B := by
      ext i' j'; simp
    rw [hB]

/-- Determinant of `toeplitzFr`. -/
theorem det_toeplitzFr (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    (toeplitzFr A ΔA B C K L N_h).det = (C * B).det ^ N_h := by
  have hprod : ∀ t s : Fin N_h, t ≤ s → ∀ i j,
      (toeplitzFex A ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) (t, i) (s, j) = 0 := by
    intro t s hts i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hut : u.val < t.val
    · simp [show ¬ s.val ≤ u.val by omega]
    · simp [hut]
  refine det_blockLowerTriangular _ (C * B) (fun t s hts i j ↦ ?_) (fun t ↦ ?_)
  · rw [toeplitzFr_def, one_kronecker_mul_apply]
    have h0 : (Matrix.of fun i' j' ↦
        (toeplitzFea A B C L N_h +
          toeplitzFex A ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) (t, i') (s, j')) = 0 := by
      ext i' j'; simp [Nat.not_le.mpr hts, hprod t s hts.le i' j']
    rw [h0, Matrix.mul_zero, Matrix.zero_apply]
  · ext i j
    rw [toeplitzFr_def, one_kronecker_mul_apply]
    have hB : (Matrix.of fun i' j' ↦
        (toeplitzFea A B C L N_h +
          toeplitzFex A ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) (t, i') (t, j')) = B := by
      ext i' j'; simp [hprod t t le_rfl i' j']
    rw [hB]

/-- Invertibility of `toeplitzFr` when `B` and `C` are invertible. -/
theorem isUnit_det_toeplitzFr (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) :
    IsUnit (toeplitzFr A ΔA B C K L N_h).det := by
  rw [det_toeplitzFr, Matrix.det_mul]
  exact (hC.mul hB).pow N_h

/-- The normalized stacked transfer matrix `κ = F_p F_r⁻¹`. -/
def kappaMat (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  toeplitzFp A ΔA B C C_J K N_h * (toeplitzFr A ΔA B C K L N_h)⁻¹

/-- Unfolding lemma for `kappaMat`. -/
theorem kappaMat_def (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    kappaMat A ΔA B C C_J K L N_h =
      toeplitzFp A ΔA B C C_J K N_h * (toeplitzFr A ΔA B C K L N_h)⁻¹ := by rfl

/-- Determinant of `kappaMat` when `B` is invertible. -/
theorem det_kappaMat (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) : (kappaMat A ΔA B C C_J K L N_h).det = (C_J * C⁻¹).det ^ N_h := by
  rw [kappaMat_def, Matrix.det_mul, Matrix.det_nonsing_inv, det_toeplitzFp, det_toeplitzFr,
    Ring.inverse_eq_inv]
  simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_pow]
  have hBne : B.det ≠ 0 := hB.ne_zero
  field_simp [hBne]
  rw [div_eq_mul_inv, one_div, inv_pow]

/-- Section IV literal residual Toeplitz matrix (`5_design_problem.tex:31`, using
`A_{e,j} = A + ΔA - L * C`). -/
def toeplitzFrSec4 (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.kronecker (1 : Matrix (Fin N_h) (Fin N_h) ℝ) C *
    (toeplitzFea (A + ΔA) B C L N_h +
      toeplitzFex (A + ΔA) ΔA C L N_h * toeplitzFxa A ΔA B C K N_h)

/-- Unfolding lemma for `toeplitzFrSec4`. -/
theorem toeplitzFrSec4_def (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    toeplitzFrSec4 A ΔA B C K L N_h =
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
        (toeplitzFea (A + ΔA) B C L N_h +
          toeplitzFex (A + ΔA) ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) := by rfl

/-- Determinant of `toeplitzFrSec4`. -/
theorem det_toeplitzFrSec4 (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    (toeplitzFrSec4 A ΔA B C K L N_h).det = (C * B).det ^ N_h := by
  have hprod : ∀ t s : Fin N_h, t ≤ s → ∀ i j,
      (toeplitzFex (A + ΔA) ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) (t, i) (s, j) = 0 := by
    intro t s hts i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hut : u.val < t.val
    · simp [show ¬ s.val ≤ u.val by omega]
    · simp [hut]
  refine det_blockLowerTriangular _ (C * B) (fun t s hts i j ↦ ?_) (fun t ↦ ?_)
  · rw [toeplitzFrSec4_def, one_kronecker_mul_apply]
    have h0 : (Matrix.of fun i' j' ↦
        (toeplitzFea (A + ΔA) B C L N_h +
          toeplitzFex (A + ΔA) ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) (t, i') (s, j')) = 0 := by
      ext i' j'; simp [Nat.not_le.mpr hts, hprod t s hts.le i' j']
    rw [h0, Matrix.mul_zero, Matrix.zero_apply]
  · ext i j
    rw [toeplitzFrSec4_def, one_kronecker_mul_apply]
    have hB : (Matrix.of fun i' j' ↦
        (toeplitzFea (A + ΔA) B C L N_h +
          toeplitzFex (A + ΔA) ΔA C L N_h * toeplitzFxa A ΔA B C K N_h) (t, i') (t, j')) = B := by
      ext i' j'; simp [hprod t t le_rfl i' j']
    rw [hB]

/-- Invertibility of `toeplitzFrSec4` when `B` and `C` are invertible. -/
theorem isUnit_det_toeplitzFrSec4 (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) :
    IsUnit (toeplitzFrSec4 A ΔA B C K L N_h).det := by
  rw [det_toeplitzFrSec4, Matrix.det_mul]
  exact (hC.mul hB).pow N_h

/-- Section IV literal normalized stacked transfer matrix `κ_lit = F_p F_{r,lit}⁻¹`
(`5_design_problem.tex:31,49`). -/
def kappaMatSec4 (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  toeplitzFp A ΔA B C C_J K N_h * (toeplitzFrSec4 A ΔA B C K L N_h)⁻¹

/-- Unfolding lemma for `kappaMatSec4`. -/
theorem kappaMatSec4_def (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    kappaMatSec4 A ΔA B C C_J K L N_h =
      toeplitzFp A ΔA B C C_J K N_h * (toeplitzFrSec4 A ΔA B C K L N_h)⁻¹ := by rfl

/-- Determinant of `kappaMatSec4` when `B` is invertible. -/
theorem det_kappaMatSec4 (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) : (kappaMatSec4 A ΔA B C C_J K L N_h).det = (C_J * C⁻¹).det ^ N_h := by
  rw [kappaMatSec4_def, Matrix.det_mul, Matrix.det_nonsing_inv, det_toeplitzFp, det_toeplitzFrSec4,
    Ring.inverse_eq_inv]
  simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_pow]
  have hBne : B.det ≠ 0 := hB.ne_zero
  field_simp [hBne]
  rw [div_eq_mul_inv, one_div, inv_pow]

end BlockDet

section StackedOOG

/-- Squared Euclidean norm of a stacked vector on `Fin N_h × Fin n_x`. -/
def vecSqNorm {N_h n_x : ℕ} (v : Fin N_h × Fin n_x → ℝ) : ℝ := ∑ p, (v p) ^ 2

/-- Unfolding lemma for `vecSqNorm`. -/
theorem vecSqNorm_def {N_h n_x : ℕ} (v : Fin N_h × Fin n_x → ℝ) :
    vecSqNorm v = ∑ p, (v p) ^ 2 := by rfl

/-- Stacked finite-horizon output-to-output `ℓ₂`-gain optimization value. -/
def stackedOOG {N_h n_x : ℕ}
    (F_p F_r : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (ε_r : ℝ) : ℝ :=
  sSup { val : ℝ | ∃ a_vec : Fin N_h × Fin n_x → ℝ,
    vecSqNorm (F_r *ᵥ a_vec) ≤ ε_r ∧ val = vecSqNorm (F_p *ᵥ a_vec) }

/-- Unfolding lemma for `stackedOOG`. -/
theorem stackedOOG_def {N_h n_x : ℕ}
    (F_p F_r : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (ε_r : ℝ) :
    stackedOOG F_p F_r ε_r = sSup { val : ℝ | ∃ a_vec : Fin N_h × Fin n_x → ℝ,
      vecSqNorm (F_r *ᵥ a_vec) ≤ ε_r ∧ val = vecSqNorm (F_p *ᵥ a_vec) } := by rfl

private theorem vecSqNorm_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ∑ p, (v p) ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  simpa using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)).symm

private theorem singularValues_toEuclideanLin_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.toEuclideanLin (M.reindex e e)).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
  let Φ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcomp : Matrix.toEuclideanLin (M.reindex e e) =
      (Φ : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) ∘ₗ Matrix.toEuclideanLin M ∘ₗ
        (Φ.symm : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) := by
    ext x k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Matrix.toLpLin_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Φ]
    exact (Fintype.sum_equiv e (fun j ↦ M (e.symm k) j * x.ofLp (e j))
      (fun j' ↦ M (e.symm k) (e.symm j') * x.ofLp j') fun j ↦ by simp).symm
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private theorem inv_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) (hM : IsUnit M.det) :
    (M.reindex e e)⁻¹ = M⁻¹.reindex e e := by
  have hM' : IsUnit (M.reindex e e).det := by simpa [Matrix.det_reindex_self] using hM
  let _ : Invertible (M.reindex e e) := Matrix.invertibleOfIsUnitDet _ hM'
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv M M⁻¹ e.symm e.symm e.symm, Matrix.mul_nonsing_inv M hM,
    Matrix.submatrix_one_equiv]

private theorem vecSqNorm_reindex_mulVec {N_h n_x : ℕ} (e : Fin N_h × Fin n_x ≃ Fin (N_h * n_x))
    (M : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (u : Fin N_h × Fin n_x → ℝ) :
    vecSqNorm (M *ᵥ u) =
      ‖Matrix.toEuclideanLin (M.reindex e e) (WithLp.toLp 2 (u ∘ e.symm))‖ ^ 2 := by
  have hmul : ((M.reindex e e) *ᵥ (u ∘ e.symm)) = (M *ᵥ u) ∘ e.symm := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact (Fintype.sum_equiv e (fun j ↦ M (e.symm k) j * u j)
      (fun j' ↦ M (e.symm k) (e.symm j') * u (e.symm j')) fun j ↦ by simp).symm
  rw [vecSqNorm_def, vecSqNorm_eq_norm_sq, ← PiLp.norm_toLp_comp_equiv e.symm (M *ᵥ u), ← hmul]
  rfl

private theorem vecSqNorm_mulVec_le_singularValues_zero_sq {N_h n_x : ℕ}
    (M : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (u : Fin N_h × Fin n_x → ℝ) :
    vecSqNorm (M *ᵥ u) ≤ ((Matrix.toEuclideanLin M).singularValues 0) ^ 2 * vecSqNorm u := by
  let e : Fin N_h × Fin n_x ≃ Fin (N_h * n_x) := finProdFinEquiv
  let M' := M.reindex e e
  obtain ⟨U, V, hM'⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M'
  let σ : Fin (N_h * n_x) → ℝ := fun i ↦ (Matrix.toEuclideanLin M').singularValues i
  have hσ_eq : (Matrix.toEuclideanLin M').singularValues =
      (Matrix.toEuclideanLin M).singularValues := singularValues_toEuclideanLin_reindex e M
  let u' : EuclideanSpace ℝ (Fin (N_h * n_x)) := WithLp.toLp 2 (u ∘ e.symm)
  let Vop := Matrix.UnitaryGroup.toLinearIsometryEquiv V
  let Uop := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have hv' : Matrix.toEuclideanLin M' u' =
      Uop (Matrix.toEuclideanLin (Matrix.diagonal σ) (Vop u')) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, WithLp.ofLp_toLp]
    conv_lhs => rw [hM']
    rfl
  rw [vecSqNorm_reindex_mulVec e M u, vecSqNorm_def, vecSqNorm_eq_norm_sq,
    ← PiLp.norm_toLp_comp_equiv e.symm u]
  change ‖Matrix.toEuclideanLin M' u'‖ ^ 2 ≤ _
  rw [hv', Uop.norm_map, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hle : ∑ i : Fin (N_h * n_x),
      ((Matrix.toEuclideanLin (Matrix.diagonal σ) (Vop u')) i) ^ 2 ≤
      ∑ i : Fin (N_h * n_x),
        ((Matrix.toEuclideanLin M').singularValues 0 * (Vop u') i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, σ, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ((Matrix.toEuclideanLin M').singularValues_nonneg _)
        ((Matrix.toEuclideanLin M').singularValues_antitone (Nat.zero_le _)) 2) (sq_nonneg _)
  refine hle.trans_eq ?_
  have hsum : ∑ x : Fin (N_h * n_x),
      ((Matrix.toEuclideanLin M').singularValues 0 * (Vop u') x) ^ 2 =
      ((Matrix.toEuclideanLin M').singularValues 0) ^ 2 * ∑ x, ((Vop u') x) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hsum, ← EuclideanSpace.real_norm_sq_eq, Vop.norm_map, ← hσ_eq,
    EuclideanSpace.real_norm_sq_eq]

private theorem exists_vecSqNorm_one_mulVec_eq_singularValues_zero_sq {N_h n_x : ℕ}
    (hdim : 0 < N_h * n_x) (M : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) :
    ∃ u : Fin N_h × Fin n_x → ℝ, vecSqNorm u = 1 ∧
      vecSqNorm (M *ᵥ u) = ((Matrix.toEuclideanLin M).singularValues 0) ^ 2 := by
  let e : Fin N_h × Fin n_x ≃ Fin (N_h * n_x) := finProdFinEquiv
  let M' := M.reindex e e
  obtain ⟨U, V, hM'⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M'
  let σ : Fin (N_h * n_x) → ℝ := fun i ↦ (Matrix.toEuclideanLin M').singularValues i
  have hσ_eq : (Matrix.toEuclideanLin M').singularValues =
      (Matrix.toEuclideanLin M).singularValues := singularValues_toEuclideanLin_reindex e M
  let Vop := Matrix.UnitaryGroup.toLinearIsometryEquiv V
  let Uop := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  let i0 : Fin (N_h * n_x) := ⟨0, hdim⟩
  let u' : EuclideanSpace ℝ (Fin (N_h * n_x)) := Vop.symm (EuclideanSpace.single i0 1)
  refine ⟨u'.ofLp ∘ e, ?_, ?_⟩
  · have hu' : ‖u'‖ = 1 := by simp [u', PiLp.norm_single]
    rw [vecSqNorm_def, vecSqNorm_eq_norm_sq, PiLp.norm_toLp_comp_equiv e u'.ofLp]
    simp [hu']
  · have hv' : Matrix.toEuclideanLin M' (WithLp.toLp 2 ((u'.ofLp ∘ e) ∘ e.symm)) =
        Uop (σ i0 • EuclideanSpace.single i0 1) := by
      have hVu' : Vop u' = EuclideanSpace.single i0 1 := Vop.apply_symm_apply _
      have hdiag : Matrix.toEuclideanLin (Matrix.diagonal σ) (Vop u') =
          σ i0 • EuclideanSpace.single i0 1 := by
        rw [hVu']
        ext k
        simp [Matrix.toLpLin_apply, PiLp.single_apply]
      rw [← hdiag]
      apply WithLp.ofLp_injective 2
      have hcomp : ((u'.ofLp ∘ e) ∘ e.symm) = u'.ofLp := by
        ext k; simp
      rw [hcomp, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, WithLp.ofLp_toLp]
      conv_lhs => rw [hM']
      rfl
    rw [vecSqNorm_reindex_mulVec e M (u'.ofLp ∘ e), hv', Uop.norm_map, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one, sq_abs, ← hσ_eq]

/-- Exact formula for the stacked OOG in terms of the largest singular value of `F_p F_r⁻¹`. -/
theorem stackedOOG_eq_eps_mul_maxSingularValue_sq {N_h n_x : ℕ}
    (F_p F_r : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ)
    {ε_r : ℝ} (hε : 0 ≤ ε_r) (hFr : IsUnit F_r.det) :
    stackedOOG F_p F_r ε_r =
      ε_r * ((Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0) ^ 2 := by
  rw [stackedOOG_def]
  set S : Set ℝ := { val : ℝ | ∃ a_vec : Fin N_h × Fin n_x → ℝ,
    vecSqNorm (F_r *ᵥ a_vec) ≤ ε_r ∧ val = vecSqNorm (F_p *ᵥ a_vec) }
  have hS_ne : S.Nonempty := ⟨0, 0, by simp [vecSqNorm_def, hε]⟩
  have hS_ub : ∀ val ∈ S,
      val ≤ ε_r * ((Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0) ^ 2 := by
    rintro val ⟨a_vec, ha, rfl⟩
    have hFp : F_p *ᵥ a_vec = (F_p * F_r⁻¹) *ᵥ (F_r *ᵥ a_vec) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul F_r hFr, Matrix.mul_one]
    rw [hFp]
    refine (vecSqNorm_mulVec_le_singularValues_zero_sq (F_p * F_r⁻¹) _).trans ?_
    rw [mul_comm ε_r]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_
  by_cases hdim : 0 < N_h * n_x
  · obtain ⟨u, hu1, huσ⟩ :=
      exists_vecSqNorm_one_mulVec_eq_singularValues_zero_sq hdim (F_p * F_r⁻¹)
    let a_vec := F_r⁻¹ *ᵥ (Real.sqrt ε_r • u)
    have hnorm_scale (v : Fin N_h × Fin n_x → ℝ) :
        vecSqNorm (Real.sqrt ε_r • v) = ε_r * vecSqNorm v := by
      simp [vecSqNorm_def, mul_pow, Real.sq_sqrt hε, ← Finset.mul_sum]
    have hmem : ε_r * ((Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0) ^ 2 ∈ S := by
      refine ⟨a_vec, ?_, ?_⟩
      · have hFra : F_r *ᵥ a_vec = Real.sqrt ε_r • u := by
          simp [a_vec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F_r hFr]
        rw [hFra, hnorm_scale, hu1, mul_one]
      · have hFpa : F_p *ᵥ a_vec = Real.sqrt ε_r • ((F_p * F_r⁻¹) *ᵥ u) := by
          simp [a_vec, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        rw [hFpa, hnorm_scale, huσ]
    exact le_csSup ⟨_, hS_ub⟩ hmem
  · have hEmpty : IsEmpty (Fin N_h × Fin n_x) := by
      rw [Nat.not_lt, Nat.le_zero, Nat.mul_eq_zero] at hdim
      rcases hdim with rfl | rfl <;> infer_instance
    have hσ0 : (Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0 = 0 := by
      apply LinearMap.singularValues_of_finrank_le
      rw [finrank_euclideanSpace, Fintype.card_eq_zero]
    rw [hσ0, sq, mul_zero, mul_zero]
    exact le_csSup ⟨_, hS_ub⟩ ⟨0, by simp [vecSqNorm_def, hε]⟩

/-- Equivalence between the quadratic-form SDP feasibility condition and the maximum singular
value bound. -/
theorem sdp_quadratic_iff {N_h n_x : ℕ} (hdim : 0 < N_h * n_x)
    (F_p F_r : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ)
    (hFr : IsUnit F_r.det) (γ : ℝ) :
    (∀ a_vec : Fin N_h × Fin n_x → ℝ,
      vecSqNorm (F_p *ᵥ a_vec) ≤ γ * vecSqNorm (F_r *ᵥ a_vec)) ↔
      ((Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0) ^ 2 ≤ γ := by
  constructor
  · intro h
    obtain ⟨u, hu1, huσ⟩ :=
      exists_vecSqNorm_one_mulVec_eq_singularValues_zero_sq hdim (F_p * F_r⁻¹)
    have h1 := h (F_r⁻¹ *ᵥ u)
    have hFra : F_r *ᵥ (F_r⁻¹ *ᵥ u) = u := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F_r hFr]
    have hFpa : F_p *ᵥ (F_r⁻¹ *ᵥ u) = (F_p * F_r⁻¹) *ᵥ u := by simp [Matrix.mulVec_mulVec]
    simpa [hFra, hFpa, hu1, huσ] using h1
  · intro hγ a_vec
    have hFp : F_p *ᵥ a_vec = (F_p * F_r⁻¹) *ᵥ (F_r *ᵥ a_vec) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul F_r hFr, Matrix.mul_one]
    rw [hFp]
    exact (vecSqNorm_mulVec_le_singularValues_zero_sq (F_p * F_r⁻¹) _).trans
      (mul_le_mul_of_nonneg_right hγ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- The dual SDP infimum equals the squared largest singular value of `F_p F_r⁻¹`. -/
theorem inf_sdp_eq_maxSingularValue_sq {N_h n_x : ℕ} (hdim : 0 < N_h * n_x)
    (F_p F_r : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (hFr : IsUnit F_r.det) :
    sInf { γ : ℝ | ∀ a_vec : Fin N_h × Fin n_x → ℝ,
        vecSqNorm (F_p *ᵥ a_vec) ≤ γ * vecSqNorm (F_r *ᵥ a_vec) } =
      ((Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0) ^ 2 := by
  have hset : { γ : ℝ | ∀ a_vec : Fin N_h × Fin n_x → ℝ,
      vecSqNorm (F_p *ᵥ a_vec) ≤ γ * vecSqNorm (F_r *ᵥ a_vec) } =
      Set.Ici (((Matrix.toEuclideanLin (F_p * F_r⁻¹)).singularValues 0) ^ 2) := by
    ext γ; exact sdp_quadratic_iff hdim F_p F_r hFr γ
  rw [hset, csInf_Ici]

end StackedOOG

section ImpactProxy

/-- Arithmetic-geometric mean inequality for finite tuples of nonnegative real numbers. -/
theorem am_gm_nonneg_fin {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / k) ^ k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin k ↦ (1 : ℝ) / k) x
    (fun _ _ ↦ by positivity) (by simp [hk0]) fun i _ ↦ hx i
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _) ham k
  have hpow_lhs : (∏ i : Fin k, x i ^ ((1 : ℝ) / k)) ^ k = ∏ i : Fin k, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), one_div_mul_cancel hk0, Real.rpow_one]
  have hsum_rhs : ∑ i : Fin k, (1 : ℝ) / k * x i = (∑ i : Fin k, x i) / k := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  rwa [hpow_lhs, hsum_rhs] at hpow

private theorem abs_det_of_mem_unitaryGroup {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℝ) :
    |(U : Matrix (Fin m) (Fin m) ℝ).det| = 1 := by
  have hU : (U : Matrix (Fin m) (Fin m) ℝ).det ∈ unitary ℝ := Matrix.det_of_mem_unitary U.2
  rw [Unitary.mem_iff, star_trivial, ← sq] at hU
  rcases sq_eq_one_iff.mp hU.1 with h1 | h1 <;> simp [h1]

private theorem abs_det_eq_prod_singularValues {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.det| = ∏ i : Fin m, (Matrix.toEuclideanLin M).singularValues i := by
  obtain ⟨U, V, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  conv_lhs => rw [hM, Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul,
    abs_det_of_mem_unitaryGroup U, abs_det_of_mem_unitaryGroup V, one_mul, mul_one,
    Matrix.det_diagonal]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
    (Matrix.toEuclideanLin M).singularValues_nonneg i)

/-- Singular values of the inverse of an invertible real square matrix equal the reciprocals of the
reversed singular values of the matrix. -/
theorem singularValues_inv_eq_inv_singularValues_rev {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : IsUnit M.det) (j : Fin m) :
    (Matrix.toEuclideanLin M⁻¹).singularValues j.val =
      ((Matrix.toEuclideanLin M).singularValues (m - 1 - j.val))⁻¹ := by
  obtain ⟨U, V, hM_svd⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  let σ : Fin m → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hprod_ne : ∏ i : Fin m, σ i ≠ 0 := by
    rw [← abs_det_eq_prod_singularValues M]; exact abs_ne_zero.mpr hM.ne_zero
  have hσ_pos : ∀ i : Fin m, 0 < σ i := fun i ↦
    lt_of_le_of_ne ((Matrix.toEuclideanLin M).singularValues_nonneg i)
      (Ne.symm ((Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)))
  let Pmat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ if b = Fin.rev a then 1 else 0
  have hP_unitary : Pmat ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, star_trivial,
      Matrix.one_apply, Pmat]
    rw [Finset.sum_eq_single (Fin.rev a) (fun k _ hka ↦ by simp [hka]) (by simp)]
    simp
  let P : Matrix.unitaryGroup (Fin m) ℝ := ⟨Pmat, hP_unitary⟩
  let d : Fin m → ℝ := fun i ↦ (σ (Fin.rev i))⁻¹
  have hPdiag : (P : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * P =
      Matrix.diagonal d := by
    have h1 (a l : Fin m) : (Pmat * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) a l =
        if l = Fin.rev a then (σ (Fin.rev a))⁻¹ else 0 := by
      simp only [Matrix.mul_apply, Pmat, Matrix.of_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (Fin.rev a) (fun k _ hka ↦ by simp [hka]) (by simp)]
      simp [eq_comm]
    ext a b
    change (Pmat * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Pmat) a b = Matrix.diagonal d a b
    rw [Matrix.mul_apply]
    simp_rw [h1]
    rw [Finset.sum_eq_single (Fin.rev a) (fun l _ hla ↦ by simp [hla]) (by simp)]
    by_cases hab : a = b
    · subst b; simp [Pmat, d]
    · simp [Pmat, hab, Ne.symm hab]
  let U' : Matrix.unitaryGroup (Fin m) ℝ := star V * P
  let V' : Matrix.unitaryGroup (Fin m) ℝ := P * star U
  have hleft : ((U' : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d * V') * M = 1 := by
    have hPmul : Pmat * Pmat = 1 := by
      have hstar : star Pmat = Pmat := by
        ext a b
        have heq : (a = Fin.rev b) ↔ (b = Fin.rev a) := Fin.rev_eq_iff.symm.trans eq_comm
        simp [Pmat, heq]
      simpa [hstar] using Matrix.mem_unitaryGroup_iff.mp hP_unitary
    have hdiag_inv : Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ = 1 := by
      ext a b; rw [Matrix.diagonal_mul_diagonal]
      by_cases hab : a = b
      · subst b; simp [(hσ_pos a).ne']
      · simp [hab]
    calc ((U' : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d * V') * M
        = ((↑(star V) * Pmat) * (Pmat * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Pmat) *
            (Pmat * ↑(star U))) * ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal σ * V) := by
          rw [hPdiag, hM_svd]; rfl
      _ = ↑(star V) * ((Pmat * Pmat) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * (Pmat * Pmat)) *
            (↑(star U) * U) * Matrix.diagonal σ * V := by simp only [Matrix.mul_assoc]
      _ = ↑(star V) * (Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ) * V := by
          rw [hPmul, Unitary.coe_star, Matrix.mul_one, Matrix.one_mul, Unitary.coe_star,
            Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hdiag_inv, Matrix.mul_one, Unitary.coe_star, Matrix.mem_unitaryGroup_iff'.mp V.2]
  have hMinv : M⁻¹ = (U' : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d * V' := by
    let _ : Invertible M := Matrix.invertibleOfIsUnitDet M hM
    exact Matrix.inv_eq_left_inv hleft
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ inv_nonneg.mpr (hσ_pos (Fin.rev i)).le
  have hd_anti : Antitone d := fun a b hab ↦ inv_anti₀ (hσ_pos (Fin.rev a))
    ((Matrix.toEuclideanLin M).singularValues_antitone (Fin.rev_le_rev.mpr hab))
  rw [Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary M⁻¹ d hd_nonneg
    hd_anti U' V' hMinv j]
  simp only [d, σ, Fin.val_rev]
  congr 2
  omega

/-- Convex impact proxy combining Frobenius controller regularization with the Ky Fan
`(n_x * N_h - 1)`-sum of `κ⁻¹`. -/
def impactProxy {n_x : ℕ} (η : ℝ) (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (N_h : ℕ) : ℝ :=
  η * ‖K‖ ^ 2 +
    (Matrix.toEuclideanLin (kappaMat A ΔA B C C_J K L N_h)⁻¹).kyFanSum (n_x * N_h - 1)

/-- Unfolding lemma for `impactProxy`. -/
theorem impactProxy_def {n_x : ℕ} (η : ℝ) (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (N_h : ℕ) :
    impactProxy η A ΔA B C C_J K L N_h = η * ‖K‖ ^ 2 +
      (Matrix.toEuclideanLin (kappaMat A ΔA B C C_J K L N_h)⁻¹).kyFanSum (n_x * N_h - 1) := by rfl

/-- Repaired upper bound on the stacked OOG in terms of the convex impact proxy. -/
theorem stackedOOG_le_impactProxy_bound {n_x : ℕ}
    (η ε_r : ℝ) (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hdim : 2 ≤ n_x * N_h) (hε : 0 ≤ ε_r) (hη : 0 ≤ η)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    stackedOOG (toeplitzFp A ΔA B C C_J K N_h) (toeplitzFr A ΔA B C K L N_h) ε_r ≤
      ε_r * (|((C_J * C⁻¹).det) ^ N_h| / ((n_x * N_h - 1 : ℝ) ^ (n_x * N_h - 1))) ^ 2 *
        (impactProxy η A ΔA B C C_J K L N_h) ^ (2 * (n_x * N_h - 1)) := by
  have hFr : IsUnit (toeplitzFr A ΔA B C K L N_h).det :=
    isUnit_det_toeplitzFr A ΔA B C K L N_h hB hC
  rw [stackedOOG_eq_eps_mul_maxSingularValue_sq _ _ hε hFr]
  change ε_r * ((Matrix.toEuclideanLin (kappaMat A ΔA B C C_J K L N_h)).singularValues 0) ^ 2 ≤ _
  set κ := kappaMat A ΔA B C C_J K L N_h
  have hκ_det : κ.det = (C_J * C⁻¹).det ^ N_h := det_kappaMat A ΔA B C C_J K L N_h hB
  have hκ_unit : IsUnit κ.det := by
    rw [hκ_det, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact (hCJ.mul hC.inv).pow N_h
  let m : ℕ := n_x * N_h
  let f : ℕ := m - 1
  have hm : m = f + 1 := by omega
  have hf_pos : 0 < f := by omega
  let e : Fin N_h × Fin n_x ≃ Fin m := finProdFinEquiv.trans (finCongr (Nat.mul_comm N_h n_x))
  let κ' : Matrix (Fin m) (Fin m) ℝ := κ.reindex e e
  have hκ'_det : κ'.det = κ.det := Matrix.det_reindex_self e κ
  have hκ'_unit : IsUnit κ'.det := hκ'_det ▸ hκ_unit
  have hσ_eq : (Matrix.toEuclideanLin κ').singularValues =
      (Matrix.toEuclideanLin κ).singularValues := singularValues_toEuclideanLin_reindex e κ
  have hσinv_eq : (Matrix.toEuclideanLin κ'⁻¹).singularValues =
      (Matrix.toEuclideanLin κ⁻¹).singularValues := by
    rw [inv_reindex e κ hκ_unit]; exact singularValues_toEuclideanLin_reindex e κ⁻¹
  let σ : ℕ → ℝ := (Matrix.toEuclideanLin κ').singularValues
  have hdet_prod : |κ'.det| = ∏ i : Fin m, σ i.val := abs_det_eq_prod_singularValues κ'
  have hσ_pos : ∀ i : ℕ, i < m → 0 < σ i := fun i hi ↦ by
    have hprod_ne : ∏ j : Fin m, σ j.val ≠ 0 := by
      rw [← hdet_prod]; exact abs_ne_zero.mpr hκ'_unit.ne_zero
    exact lt_of_le_of_ne ((Matrix.toEuclideanLin κ').singularValues_nonneg i)
      (Ne.symm (Finset.prod_ne_zero_iff.mp hprod_ne ⟨i, hi⟩ (Finset.mem_univ _)))
  have hprod_split : ∏ i : Fin m, σ i.val = σ 0 * ∏ k : Fin f, σ (k.val + 1) := by
    rw [← Fintype.prod_equiv (finCongr hm.symm) (fun p : Fin (f + 1) ↦ σ p.val)
      (fun i : Fin m ↦ σ i.val) (fun _ ↦ rfl), Fin.prod_univ_succ]
    simp [σ]
  have htail_pos : 0 < ∏ k : Fin f, σ (k.val + 1) :=
    Finset.prod_pos fun k _ ↦ hσ_pos (k.val + 1) (by omega)
  have hσ0_eq : σ 0 = |κ.det| * ∏ j : Fin f, (Matrix.toEuclideanLin κ⁻¹).singularValues j.val := by
    have hdiv : σ 0 = |κ'.det| / ∏ k : Fin f, σ (k.val + 1) := by
      rw [hdet_prod, hprod_split, mul_div_cancel_right₀ _ htail_pos.ne']
    rw [hdiv, hκ'_det, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Fintype.prod_equiv Fin.revPerm (fun k ↦ (σ (k.val + 1))⁻¹)
      (fun j ↦ (Matrix.toEuclideanLin κ⁻¹).singularValues j.val) fun k ↦ ?_
    have hrev := singularValues_inv_eq_inv_singularValues_rev κ' hκ'_unit
      ⟨(Fin.rev k).val, by omega⟩
    have hrev_idx : m - 1 - (Fin.rev k).val = k.val + 1 := by rw [Fin.val_rev]; omega
    rw [hσinv_eq] at hrev
    simpa only [Fin.revPerm_apply, hrev_idx] using hrev.symm
  have hprod_recip_eq : ∏ j : Fin f, (Matrix.toEuclideanLin κ⁻¹).singularValues j.val ≤
      ((Matrix.toEuclideanLin κ⁻¹).kyFanSum f / f) ^ f := by
    have ham := am_gm_nonneg_fin hf_pos
      (fun j : Fin f ↦ (Matrix.toEuclideanLin κ⁻¹).singularValues j.val)
      (fun j ↦ (Matrix.toEuclideanLin κ⁻¹).singularValues_nonneg j.val)
    simpa only [LinearMap.kyFanSum_def, Fin.sum_univ_eq_sum_range] using ham
  have hky_le : (Matrix.toEuclideanLin κ⁻¹).kyFanSum f ≤ impactProxy η A ΔA B C C_J K L N_h := by
    rw [impactProxy_def]; exact le_add_of_nonneg_left (mul_nonneg hη (sq_nonneg _))
  have hf_cast : ((f : ℕ) : ℝ) = (n_x * N_h : ℝ) - 1 := by
    dsimp [f, m]; rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul]
  have hσ0_le : σ 0 ≤ (|((C_J * C⁻¹).det) ^ N_h| / ((n_x * N_h - 1 : ℝ) ^ f)) *
      (impactProxy η A ΔA B C C_J K L N_h) ^ f := by
    rw [hσ0_eq, ← hκ_det]
    calc |κ.det| * ∏ j : Fin f, (Matrix.toEuclideanLin κ⁻¹).singularValues j.val
        ≤ |κ.det| * ((Matrix.toEuclideanLin κ⁻¹).kyFanSum f / f) ^ f :=
          mul_le_mul_of_nonneg_left hprod_recip_eq (abs_nonneg _)
      _ = (|κ.det| / (f : ℝ) ^ f) * ((Matrix.toEuclideanLin κ⁻¹).kyFanSum f) ^ f := by
          rw [div_pow]; ring
      _ ≤ (|κ.det| / (n_x * N_h - 1 : ℝ) ^ f) * (impactProxy η A ΔA B C C_J K L N_h) ^ f := by
          rw [← hf_cast]
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (LinearMap.kyFanSum_nonneg _ _) hky_le f)
            (div_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
  have hsq : (σ 0) ^ 2 ≤
      (|((C_J * C⁻¹).det) ^ N_h| / ((n_x * N_h - 1 : ℝ) ^ f)) ^ 2 *
        (impactProxy η A ΔA B C C_J K L N_h) ^ (2 * f) := by
    have hpow := pow_le_pow_left₀ ((Matrix.toEuclideanLin κ').singularValues_nonneg 0) hσ0_le 2
    rwa [mul_pow, ← pow_mul, mul_comm f 2] at hpow
  rw [← hσ_eq]
  change ε_r * (σ 0) ^ 2 ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq hε

/-- Section IV literal convex impact proxy (`5_design_problem.tex:31,51`, using
`A_{e,j} = A + ΔA - L * C` via `kappaMatSec4`). -/
def impactProxySec4 {n_x : ℕ} (η : ℝ) (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (N_h : ℕ) : ℝ :=
  η * ‖K‖ ^ 2 +
    (Matrix.toEuclideanLin (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹).kyFanSum (n_x * N_h - 1)

/-- Unfolding lemma for `impactProxySec4`. -/
theorem impactProxySec4_def {n_x : ℕ} (η : ℝ) (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ)
    (N_h : ℕ) :
    impactProxySec4 η A ΔA B C C_J K L N_h = η * ‖K‖ ^ 2 +
      (Matrix.toEuclideanLin (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹).kyFanSum (n_x * N_h - 1) := by
  rfl

end ImpactProxy

end Papers.arxiv_2203_00055
