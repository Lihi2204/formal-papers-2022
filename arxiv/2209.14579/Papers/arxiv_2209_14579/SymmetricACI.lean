module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14579.ArnoldiCrossIteration

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Symmetric Arnoldi Cross Iteration and Proof of the ACI(1) Conjecture

Formalization of Sections 4.1 and 4.2 ( and ,
`arXiv:2209.14579v1`) on the simplified symmetric $\mathrm{ACI}(s)$ iteration, invariance of even
iterates when $d(A, v_0) = s + 1$, the double Arnoldi polynomial $Q_{2s}(z; v_*)$ and Krylov grade
bounds $s < d(A, v_*) \le 2s$ for limit vectors, eigenvalue interpolation, the Rayleigh-quotient
form of $\mathrm{ACI}(1)$, and convergence of $\{v_{2k}\}$ for diagonal matrices with distinct
eigenvalues and arbitrary real symmetric matrices. All proofs run under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.symAciV`, `Papers.arxiv_2209_14579.symAciVTilde`: simplified
  symmetric $\mathrm{ACI}(s)$ iterates $v_k$ and $\widetilde{v}_{k+1} = P_s(A; v_k) v_k$.
- `Papers.arxiv_2209_14579.symAciV_two_mul_eq_aciV`,
  `Papers.arxiv_2209_14579.symAciV_two_mul_add_one_eq_aciW`,
  `Papers.arxiv_2209_14579.symAciVTilde_two_mul_eq_aciWTilde`,
  `Papers.arxiv_2209_14579.symAciVTilde_two_mul_add_one_eq_aciVTilde_succ`: exact correspondence
  between simplified symmetric $\mathrm{ACI}(s)$ and two-sided $\mathrm{ACI}(s)$ when $A^T = A$.
- `Papers.arxiv_2209_14579.symAciV_even_eq_initial`: invariance $v_{2k} = v_0$ for symmetric $A$
  when $d(A, v_0) = s + 1$.
- `Papers.arxiv_2209_14579.symLimitDual`, `Papers.arxiv_2209_14579.doubleArnoldiPoly`,
  `Papers.arxiv_2209_14579.symAci_clusterPt_properties`,
  `Papers.arxiv_2209_14579.symAci_limit_degree`,
  `Papers.arxiv_2209_14579.symAci_limit_eigen_interpolation`: limit polynomial identity
  $(Q_{2s}(A; v_*) - \tau^2 I) v_* = 0$, grade bounds $s < d(A, v_*) \le 2s$, and diagonal
  eigenvalue interpolation.
- `Papers.arxiv_2209_14579.symAciVTilde_one_eq_sub_rayleigh`,
  `Papers.arxiv_2209_14579.aci1_diagonal_converges`,
  `Papers.arxiv_2209_14579.aci1_symmetric_converges`,
  `Papers.arxiv_2209_14579.aci1_symmetric_aciConjectureFor`: Rayleigh-quotient form of
  $\mathrm{ACI}(1)$ and convergence of $\{v_{2k}\}$ for distinct-eigenvalue diagonal and general
  real symmetric matrices.

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section
  :
  - `\eqref{eqn:tvk-simple}`–`\eqref{eqn:vk-simple}`: `symAciV`, `symAciVTilde`,
    `symAciV_two_mul_eq_aciV`, `symAciV_two_mul_add_one_eq_aciW`,
    `symAciVTilde_two_mul_eq_aciWTilde`, `symAciVTilde_two_mul_add_one_eq_aciVTilde_succ`,
    `norm_symAciVTilde_le_succ`, `norm_symAciVTilde_eq_succ_iff`.
  - Theorem : `symAciV_even_eq_initial`.
  - Theorem  and `\eqref{eqn:interpolation}`: `symLimitDual`,
    `doubleArnoldiPoly`, `symAci_clusterPt_properties`, `symAci_limit_degree`,
    `symAci_limit_eigen_interpolation`.
- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section
  :
  - `\eqref{eqn:s1-1}`–`\eqref{eqn:s1-2}`: `symAciVTilde_one_eq_sub_rayleigh`.
  - Theorem : `aci1_diagonal_converges`.
  - Orthogonal diagonalization and repeated-eigenvalue reduction (lines 574–575):
    `aci1_symmetric_converges`, `aci1_symmetric_aciConjectureFor`.

## Formalization Notes

None.
-/

public section

open Polynomial Matrix
open scoped InnerProductSpace Topology Filter

namespace Papers.arxiv_2209_14579

section SymmetricSequence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Normalized iterate $v_k$ of the simplified symmetric $\mathrm{ACI}(s)$ iteration. -/
noncomputable def symAciV (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    ℕ → EuclideanSpace ℝ I
  | 0 => v₀
  | k + 1 => ‖A.arnoldiProj s (symAciV A s v₀ k)‖⁻¹ • A.arnoldiProj s (symAciV A s v₀ k)

/-- Unnormalized residual $\widetilde{v}_{k+1} = P_s(A; v_k) v_k$ of the simplified symmetric
$\mathrm{ACI}(s)$ iteration. -/
noncomputable def symAciVTilde (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I :=
  A.arnoldiProj s (symAciV A s v₀ k)

/-- Initial iterate $v_0$ of `symAciV`. -/
@[simp, grind =] theorem symAciV_zero (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    symAciV A s v₀ 0 = v₀ := by rfl

/-- Successor step of `symAciV`. -/
@[simp, grind =] theorem symAciV_succ (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    symAciV A s v₀ (k + 1) =
      ‖A.arnoldiProj s (symAciV A s v₀ k)‖⁻¹ • A.arnoldiProj s (symAciV A s v₀ k) := by rfl

/-- Definitional expansion of `symAciVTilde`. -/
theorem symAciVTilde_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    symAciVTilde A s v₀ k = A.arnoldiProj s (symAciV A s v₀ k) := by rfl

private lemma toEuclideanLin_ofLp (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

omit [Fintype I] [DecidableEq I] in
private lemma ofLp_sum {α : Type*} (S : Finset α) (f : α → EuclideanSpace ℝ I) (i : I) :
    (∑ a ∈ S, f a).ofLp i = ∑ a ∈ S, (f a).ofLp i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

private lemma symAciV_add (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (m k : ℕ) :
    symAciV A s v₀ (m + k) = symAciV A s (symAciV A s v₀ m) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, symAciV_succ, symAciV_succ, ih]

private lemma symAciV_even_odd_bridge (A : Matrix I I ℝ) (hA : A.IsSymm) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    symAciV A s v₀ (2 * k) = aciV A s v₀ k ∧
      symAciV A s v₀ (2 * k + 1) = aciW A s v₀ k := by
  have hAT : Aᵀ = A := hA
  induction k with
  | zero =>
    exact ⟨by rw [Nat.mul_zero, symAciV_zero, aciV_zero],
      by simp [symAciV_succ, symAciV_zero, aciW_def, aciWTilde_def, aciV_zero]⟩
  | succ k ih =>
    have heven : symAciV A s v₀ (2 * (k + 1)) = aciV A s v₀ (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, symAciV_succ, ih.2,
        aciV_succ, aciVTilde_succ, hAT]
    exact ⟨heven, by rw [symAciV_succ, heven, aciW_def, aciWTilde_def]⟩

/-- Even iterates of the simplified symmetric $\mathrm{ACI}(s)$ match the $v_k$ iterates of
two-sided $\mathrm{ACI}(s)$. -/
theorem symAciV_two_mul_eq_aciV (A : Matrix I I ℝ) (hA : A.IsSymm) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    symAciV A s v₀ (2 * k) = aciV A s v₀ k :=
  (symAciV_even_odd_bridge A hA s v₀ k).1

/-- Odd iterates of the simplified symmetric $\mathrm{ACI}(s)$ match the $w_k$ iterates of
two-sided $\mathrm{ACI}(s)$. -/
theorem symAciV_two_mul_add_one_eq_aciW (A : Matrix I I ℝ) (hA : A.IsSymm) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    symAciV A s v₀ (2 * k + 1) = aciW A s v₀ k :=
  (symAciV_even_odd_bridge A hA s v₀ k).2

/-- Even residuals of the simplified symmetric $\mathrm{ACI}(s)$ match $\widetilde{w}_k$. -/
theorem symAciVTilde_two_mul_eq_aciWTilde (A : Matrix I I ℝ) (hA : A.IsSymm) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    symAciVTilde A s v₀ (2 * k) = aciWTilde A s v₀ k := by
  rw [symAciVTilde_def, symAciV_two_mul_eq_aciV A hA, aciWTilde_def]

/-- Odd residuals of the simplified symmetric $\mathrm{ACI}(s)$ match $\widetilde{v}_{k+1}$. -/
theorem symAciVTilde_two_mul_add_one_eq_aciVTilde_succ (A : Matrix I I ℝ) (hA : A.IsSymm) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    symAciVTilde A s v₀ (2 * k + 1) = aciVTilde A s v₀ (k + 1) := by
  have hAT : Aᵀ = A := hA
  rw [symAciVTilde_def, symAciV_two_mul_add_one_eq_aciW A hA, aciVTilde_succ, hAT]

private lemma symAciV_invariant (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖symAciV A s v₀ k‖ = 1 ∧
      s + 1 ≤ Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (symAciV A s v₀ k) := by
  have hwd := aci_wellDefined A hs hsd hv₀_norm hv₀_grade
  have hAT : Aᵀ = A := hA
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, symAciV_two_mul_eq_aciV A hA]
    cases m with
    | zero => rw [aciV_zero]; exact ⟨hv₀_norm, hv₀_grade⟩
    | succ m => exact ⟨hwd.2.2.2.2.1 m, hwd.2.2.2.2.2 m⟩
  · rw [symAciV_two_mul_add_one_eq_aciW A hA]
    refine ⟨hwd.2.1 m, ?_⟩
    have hg := hwd.2.2.1 m
    rwa [hAT] at hg

private lemma inner_symm_toEuclideanLin (A : Matrix I I ℝ) (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ I) :
    ⟪(A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) x, y⟫_ℝ =
      ⟪x, (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) y⟫_ℝ := by
  have hAT : Aᵀ = A := hA
  have hconj : A.conjTranspose = A := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    exact congr_fun (congr_fun hAT i) j
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  calc ⟪A.toEuclideanLin x, y⟫_ℝ
      = ⟪y, (LinearMap.adjoint A.toEuclideanLin) x⟫_ℝ := by rw [hadj, real_inner_comm]
    _ = ⟪A.toEuclideanLin y, x⟫_ℝ := LinearMap.adjoint_inner_right A.toEuclideanLin y x
    _ = ⟪x, A.toEuclideanLin y⟫_ℝ := real_inner_comm _ _

private lemma inner_pow_symm (A : Matrix I I ℝ) (hA : A.IsSymm) (m : ℕ)
    (x y : EuclideanSpace ℝ I) :
    ⟪((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) x, y⟫_ℝ =
      ⟪x, ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) y⟫_ℝ := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, inner_symm_toEuclideanLin A hA, ih]

private lemma inner_aeval_symm (A : Matrix I I ℝ) (hA : A.IsSymm) (q : ℝ[X])
    (x y : EuclideanSpace ℝ I) :
    ⟪(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) x, y⟫_ℝ =
      ⟪x, (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) y⟫_ℝ := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, ihp, ihq]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, inner_pow_symm A hA]

private lemma inner_arnoldiProj_symm_step (A : Matrix I I ℝ) (hA : A.IsSymm) (s : ℕ)
    {u : EuclideanSpace ℝ I}
    (hu_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) u) :
    ‖A.arnoldiProj s u‖ = ⟪u, A.arnoldiProj s (‖A.arnoldiProj s u‖⁻¹ • A.arnoldiProj s u)⟫_ℝ := by
  set wt := A.arnoldiProj s u
  set w := ‖wt‖⁻¹ • wt
  have hwt_ne : wt ≠ 0 := fun h0 ↦ by
    have := (A.arnoldiProj_eq_zero_iff s u).mp h0; omega
  have hwt_pos : 0 < ‖wt‖ := norm_pos_iff.mpr hwt_ne
  have hinner_q : ∀ q ∈ monicPolys ℝ s,
      ‖wt‖ = ⟪u, (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w⟫_ℝ := by
    intro q hq; rw [mem_monicPolys_iff] at hq
    rcases exists_monic_aeval_eq_arnoldiProj A s u with ⟨p₀, hp₀_mon, hp₀_deg, hp₀_eq⟩
    have hdiff : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) u - wt ∈
        Module.End.krylovSubspace A.toEuclideanLin u s := by
      dsimp only [wt]
      rw [← hp₀_eq, ← LinearMap.sub_apply, ← map_sub,
        Module.End.mem_krylovSubspace_iff_exists_degreeLT]
      refine ⟨q - p₀, Polynomial.mem_degreeLT.mpr ?_, rfl⟩
      have hd1 : q.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hq.1.ne_zero, hq.2]
      have hd2 : p₀.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hp₀_mon.ne_zero, hp₀_deg]
      rw [← hd1]; refine degree_sub_lt_left (by rw [hd1, hd2]) hq.1.ne_zero ?_
      rw [hq.1.leadingCoeff, hp₀_mon.leadingCoeff]
    have horth := A.arnoldiProj_orthog_krylovSubspace s u hdiff
    rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_comm,
      inner_aeval_symm A hA] at horth
    have hmap : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w =
        ‖wt‖⁻¹ • (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) wt := by
      simp [w, map_smul]
    rw [hmap, inner_smul_right, horth, sq, ← mul_assoc, inv_mul_cancel₀ hwt_pos.ne', one_mul]
  have hw_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w := by
    by_contra hlt; push Not at hlt
    rcases (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w s).mpr (Nat.le_of_lt_succ hlt) with
      ⟨q₀, hq₀_mon, hq₀_deg, hq₀_eq⟩
    have h0 := hinner_q q₀ ((mem_monicPolys_iff).mpr ⟨hq₀_mon, hq₀_deg⟩)
    rw [hq₀_eq, inner_zero_right] at h0; linarith
  have hq := hinner_q (arnoldiPoly A s w) (arnoldiPoly_mem_monicPolys A s w)
  rwa [aeval_arnoldiPoly_eq_arnoldiProj A s w (Nat.le_of_succ_le hw_grade)] at hq

private lemma pos_inner_symAciV_add_two (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    0 < ⟪symAciV A s v₀ k, symAciV A s v₀ (k + 2)⟫_ℝ := by
  have hk_grade := (symAciV_invariant A hA hs hsd hv₀_norm hv₀_grade k).2
  set u := symAciV A s v₀ k
  set wt := A.arnoldiProj s u
  set vt := A.arnoldiProj s (‖wt‖⁻¹ • wt)
  have hwt_pos : 0 < ‖wt‖ := norm_pos_iff.mpr fun h0 ↦
    absurd ((A.arnoldiProj_eq_zero_iff s u).mp h0) (Nat.not_le_of_lt (Nat.lt_of_succ_le hk_grade))
  have hinner_vt : ‖wt‖ = ⟪u, vt⟫_ℝ := inner_arnoldiProj_symm_step A hA s hk_grade
  have hvt_pos : 0 < ‖vt‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_right] at hinner_vt; linarith
  change ⟪u, ‖vt‖⁻¹ • vt⟫_ℝ > 0
  rw [inner_smul_right, ← hinner_vt]; exact mul_pos (inv_pos.mpr hvt_pos) hwt_pos

/-- Monotonicity $\|\widetilde{v}_{k+1}\| \le \|\widetilde{v}_{k+2}\|$ for symmetric
$\mathrm{ACI}(s)$. -/
theorem norm_symAciVTilde_le_succ (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖symAciVTilde A s v₀ k‖ ≤ ‖symAciVTilde A s v₀ (k + 1)‖ := by
  have hint := aci_monotone_interlace A hs hsd hv₀_norm hv₀_grade
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, symAciVTilde_two_mul_eq_aciWTilde A hA,
      symAciVTilde_two_mul_add_one_eq_aciVTilde_succ A hA]; exact hint.1 m
  · rw [symAciVTilde_two_mul_add_one_eq_aciVTilde_succ A hA,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, symAciVTilde_two_mul_eq_aciWTilde A hA]
    exact hint.2.1 m

/-- Equality characterization $\|\widetilde{v}_{k+1}\| = \|\widetilde{v}_{k+2}\| \iff
v_k = v_{k+2}$ in symmetric $\mathrm{ACI}(s)$. -/
theorem norm_symAciVTilde_eq_succ_iff (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖symAciVTilde A s v₀ k‖ = ‖symAciVTilde A s v₀ (k + 1)‖ ↔
      symAciV A s v₀ k = symAciV A s v₀ (k + 2) := by
  have hinv := symAciV_invariant A hA hs hsd hv₀_norm hv₀_grade
  have h_pos_inner := pos_inner_symAciV_add_two A hA hs hsd hv₀_norm hv₀_grade k
  have heq_alpha : ‖symAciVTilde A s v₀ k‖ = ‖symAciVTilde A s v₀ (k + 1)‖ ↔
      ∃ α : ℝ, α ≠ 0 ∧ symAciV A s v₀ k = α • symAciV A s v₀ (k + 2) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, symAciVTilde_two_mul_eq_aciWTilde A hA,
        symAciVTilde_two_mul_add_one_eq_aciVTilde_succ A hA, symAciV_two_mul_eq_aciV A hA,
        show 2 * m + 2 = 2 * (m + 1) by omega, symAciV_two_mul_eq_aciV A hA]
      exact norm_aciWTilde_eq_norm_aciVTilde_succ_iff A hs hsd hv₀_norm hv₀_grade m
    · rw [symAciVTilde_two_mul_add_one_eq_aciVTilde_succ A hA,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, symAciVTilde_two_mul_eq_aciWTilde A hA,
        symAciV_two_mul_add_one_eq_aciW A hA,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, symAciV_two_mul_add_one_eq_aciW A hA]
      exact norm_aciVTilde_succ_eq_norm_aciWTilde_succ_iff A hs hsd hv₀_norm hv₀_grade m
  rw [heq_alpha]
  refine ⟨?_, fun h ↦ ⟨1, one_ne_zero, by simpa using h⟩⟩
  rintro ⟨α, _, hα⟩
  have habs : |α| = 1 := by
    have hn : ‖α • symAciV A s v₀ (k + 2)‖ = 1 := hα ▸ (hinv k).1
    rwa [norm_smul, Real.norm_eq_abs, (hinv (k + 2)).1, mul_one] at hn
  rcases (abs_eq zero_le_one).mp habs with rfl | rfl
  · simpa using hα
  · exfalso
    rw [neg_one_smul] at hα
    rw [hα, inner_neg_left, real_inner_self_eq_norm_sq, (hinv (k + 2)).1] at h_pos_inner
    linarith

private lemma tendsto_norm_symAciVTilde (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    Filter.Tendsto (fun k ↦ ‖symAciVTilde A s v₀ k‖) Filter.atTop
      (𝓝 (aciLimitNorm A s v₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade) ε hε with
    ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp (tendsto_norm_aciVTilde_succ A hs hsd hv₀_norm hv₀_grade) ε hε with
    ⟨N₂, hN₂⟩
  have hmax1 : N₁ ≤ max N₁ N₂ := le_max_left N₁ N₂
  have hmax2 : N₂ ≤ max N₁ N₂ := le_max_right N₁ N₂
  refine ⟨2 * max N₁ N₂, fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : N₁ ≤ m := by omega
    rw [← two_mul, symAciVTilde_two_mul_eq_aciWTilde A hA]; exact hN₁ m hm
  · have hm : N₂ ≤ m := by omega
    rw [symAciVTilde_two_mul_add_one_eq_aciVTilde_succ A hA]; exact hN₂ m hm

private lemma tendsto_norm_symAciV_sub_add_two (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ}
    (hs : 1 ≤ s) (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    Filter.Tendsto (fun k ↦ ‖symAciV A s v₀ (k + 2) - symAciV A s v₀ k‖) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_norm_aciV_sub_succ A hs hsd hv₀_norm hv₀_grade) ε hε with
    ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp (tendsto_norm_aciW_sub_succ A hs hsd hv₀_norm hv₀_grade) ε hε with
    ⟨N₂, hN₂⟩
  have hmax1 : N₁ ≤ max N₁ N₂ := le_max_left N₁ N₂
  have hmax2 : N₂ ≤ max N₁ N₂ := le_max_right N₁ N₂
  refine ⟨2 * max N₁ N₂, fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : N₁ ≤ m := by omega
    rw [← two_mul, show 2 * m + 2 = 2 * (m + 1) by omega,
      symAciV_two_mul_eq_aciV A hA, symAciV_two_mul_eq_aciV A hA]; exact hN₁ m hm
  · have hm : N₂ ≤ m := by omega
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
      symAciV_two_mul_add_one_eq_aciW A hA, symAciV_two_mul_add_one_eq_aciW A hA]
    exact hN₂ m hm

end SymmetricSequence

section CollinearTheorem

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma finrank_krylovSubspace_of_le_krylovGrade (A : Matrix I I ℝ) (s : ℕ)
    (u : EuclideanSpace ℝ I)
    (hs : s ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) u) :
    Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin u s) = s := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  have hli : LinearIndependent ℝ (fun j : Fin s ↦ (f ^ (j : ℕ)) u) :=
    f.linearIndependent_pow_apply_of_le_krylovGrade u hs
  have hspan : Submodule.span ℝ (Set.range fun j : Fin s ↦ (f ^ (j : ℕ)) u) =
      f.krylovSubspace u s := by
    rw [Module.End.krylovSubspace_def]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma symAciV_two_eq_of_krylovGrade_eq_succ (A : Matrix I I ℝ) (hA : A.IsSymm)
    {s : ℕ} (hs : 1 ≤ s) (hsd : s < (minpoly ℝ A).natDegree)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀ = s + 1) :
    symAciV A s v₀ 2 = v₀ := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let K : Submodule ℝ (EuclideanSpace ℝ I) := f.krylovSubmodule v₀
  have hinv := symAciV_invariant A hA hs hsd hv₀_norm hv₀_grade.ge
  have hK_finrank : Module.finrank ℝ K = s + 1 := by rw [← f.krylovGrade_def v₀, hv₀_grade]
  have hK_eq_sub : f.krylovSubspace v₀ (s + 1) = K :=
    f.krylovSubspace_eq_krylovSubmodule_of_krylovGrade_le v₀ hv₀_grade.le
  set v₁ : EuclideanSpace ℝ I := symAciV A s v₀ 1
  set v₂ : EuclideanSpace ℝ I := symAciV A s v₀ 2
  have hv₁_norm : ‖v₁‖ = 1 := (hinv 1).1
  have hv₂_norm : ‖v₂‖ = 1 := (hinv 2).1
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₁_norm; norm_num at hv₁_norm
  have hv₁_mem_K : v₁ ∈ K := K.smul_mem _ (by
    have hsub : A.arnoldiProj s v₀ - (f ^ s) v₀ ∈ K :=
      hK_eq_sub ▸ f.krylovSubspace_mono v₀ (Nat.le_succ s)
        (A.arnoldiProj_sub_pow_mem_krylovSubspace s v₀)
    simpa using K.add_mem hsub (f.pow_apply_mem_krylovSubmodule v₀ s))
  have hK1_le_K : f.krylovSubmodule v₁ ≤ K :=
    (f.krylovSubmodule_le_iff_mem (f.krylovSubmodule_mem_invtSubmodule v₀)).mpr hv₁_mem_K
  have hv₂_mem_K : v₂ ∈ K := by
    change ‖A.arnoldiProj s v₁‖⁻¹ • A.arnoldiProj s v₁ ∈ K
    refine K.smul_mem _ (hK1_le_K ?_)
    have hsub : A.arnoldiProj s v₁ - (f ^ s) v₁ ∈ f.krylovSubmodule v₁ :=
      (f.iSup_krylovSubspace_eq_krylovSubmodule v₁) ▸
        Submodule.mem_iSup_of_mem s (A.arnoldiProj_sub_pow_mem_krylovSubspace s v₁)
    simpa using (f.krylovSubmodule v₁).add_mem hsub (f.pow_apply_mem_krylovSubmodule v₁ s)
  have hK2_le_K : f.krylovSubmodule v₂ ≤ K :=
    (f.krylovSubmodule_le_iff_mem (f.krylovSubmodule_mem_invtSubmodule v₀)).mpr hv₂_mem_K
  have hv₂_grade : f.krylovGrade v₂ = s + 1 := by
    refine le_antisymm ?_ (hinv 2).2
    rw [Module.End.krylovGrade_def, ← hv₀_grade, Module.End.krylovGrade_def]
    exact Submodule.finrank_mono hK2_le_K
  have horth_v₀ : ∀ u ∈ f.krylovSubspace v₀ s, ⟪v₁, u⟫_ℝ = 0 := fun u hu ↦ by
    change ⟪‖A.arnoldiProj s v₀‖⁻¹ • A.arnoldiProj s v₀, u⟫_ℝ = 0
    rw [inner_smul_left, A.arnoldiProj_orthog_krylovSubspace s v₀ hu, mul_zero]
  have horth_v₂ : ∀ u ∈ f.krylovSubspace v₂ s, ⟪v₁, u⟫_ℝ = 0 := by
    intro u hu; rw [Module.End.krylovSubspace_def] at hu
    refine Submodule.span_induction (fun x hx ↦ ?_) (inner_zero_right _)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [inner_add_right, hx₁, hx₂, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
    rcases hx with ⟨j, hj, rfl⟩
    rw [← inner_pow_symm A hA j v₁ v₂]
    change ⟪(f ^ j) v₁, ‖A.arnoldiProj s v₁‖⁻¹ • A.arnoldiProj s v₁⟫_ℝ = 0
    rw [inner_smul_right, real_inner_comm,
      A.arnoldiProj_orthog_krylovSubspace s v₁ (f.pow_apply_mem_krylovSubspace v₁ hj), mul_zero]
  let W : Submodule ℝ (EuclideanSpace ℝ I) := K ⊓ (ℝ ∙ v₁)ᗮ
  have hW_finrank : Module.finrank ℝ W ≤ s := by
    have hsup_le : W ⊔ (ℝ ∙ v₁) ≤ K :=
      sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁_mem_K)
    have hdisj : Disjoint W (ℝ ∙ v₁) := by
      rw [Submodule.disjoint_def]; intro x hxW hxL
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hxW.2
      rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one] at horth
      simp [horth]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v₁)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₁_ne] at hsum
    have hle := Submodule.finrank_mono hsup_le; rw [hK_finrank] at hle; omega
  have hs_le_g0 : s ≤ Module.End.krylovGrade A.toEuclideanLin v₀ := by omega
  have hs_le_g2 : s ≤ Module.End.krylovGrade A.toEuclideanLin v₂ := by
    have h2 : Module.End.krylovGrade A.toEuclideanLin v₂ = s + 1 := hv₂_grade; omega
  have hsub0_le_W : f.krylovSubspace v₀ s ≤ W :=
    le_inf (hK_eq_sub ▸ f.krylovSubspace_mono v₀ (Nat.le_succ s)) fun u hu ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth_v₀ u hu)
  have hsub2_le_W : f.krylovSubspace v₂ s ≤ W :=
    le_inf (((f.krylovSubspace_eq_krylovSubmodule_of_krylovGrade_le v₂
        hv₂_grade.le).symm ▸ f.krylovSubspace_mono v₂ (Nat.le_succ s)).trans hK2_le_K)
      fun u hu ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth_v₂ u hu)
  have hsub_eq : f.krylovSubspace v₀ s = f.krylovSubspace v₂ s := by
    have h0_fr := finrank_krylovSubspace_of_le_krylovGrade A s v₀ hs_le_g0
    have h2_fr := finrank_krylovSubspace_of_le_krylovGrade A s v₂ hs_le_g2
    have h0_eq : Module.finrank ℝ (f.krylovSubspace v₀ s) = Module.finrank ℝ W :=
      h0_fr.trans (le_antisymm hW_finrank (h0_fr ▸ Submodule.finrank_mono hsub0_le_W)).symm
    have h2_eq : Module.finrank ℝ (f.krylovSubspace v₂ s) = Module.finrank ℝ W :=
      h2_fr.trans (le_antisymm hW_finrank (h2_fr ▸ Submodule.finrank_mono hsub2_le_W)).symm
    exact (Submodule.eq_of_le_of_finrank_eq hsub0_le_W h0_eq).trans
      (Submodule.eq_of_le_of_finrank_eq hsub2_le_W h2_eq).symm
  have hv₂_in_sub0 : v₂ ∈ f.krylovSubspace v₀ s := hsub_eq ▸ f.mem_krylovSubspace_self hs
  have hspan0 : Submodule.span ℝ (Set.range fun j : Fin s ↦ (f ^ (j : ℕ)) v₀) =
      f.krylovSubspace v₀ s := by
    rw [Module.End.krylovSubspace_def]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩⟩
  rw [← hspan0, Submodule.mem_span_range_iff_exists_fun ℝ] at hv₂_in_sub0
  rcases hv₂_in_sub0 with ⟨γ, hγ_eq⟩
  have hinner_lt : ∀ m < s, ⟪v₁, (f ^ m) v₀⟫_ℝ = 0 := fun m hm ↦
    horth_v₀ _ (f.pow_apply_mem_krylovSubspace v₀ hm)
  have hinner_s : ⟪v₁, (f ^ s) v₀⟫_ℝ ≠ 0 := by
    have hproj_ne : A.arnoldiProj s v₀ ≠ 0 := fun h0 ↦ by
      have := (A.arnoldiProj_eq_zero_iff s v₀).mp h0; omega
    have hsub_orth : ⟪v₁, (f ^ s) v₀ - A.arnoldiProj s v₀⟫_ℝ = 0 := by
      have hneg := Submodule.neg_mem (f.krylovSubspace v₀ s)
        (A.arnoldiProj_sub_pow_mem_krylovSubspace s v₀)
      rw [neg_sub] at hneg
      exact horth_v₀ _ hneg
    have heq1 : ⟪v₁, (f ^ s) v₀⟫_ℝ = ⟪v₁, A.arnoldiProj s v₀⟫_ℝ := by
      have hdiff : ⟪v₁, (f ^ s) v₀⟫_ℝ - ⟪v₁, A.arnoldiProj s v₀⟫_ℝ = 0 := by
        rw [← inner_sub_right]; exact hsub_orth
      linarith
    rw [heq1]
    change ⟪‖A.arnoldiProj s v₀‖⁻¹ • A.arnoldiProj s v₀, A.arnoldiProj s v₀⟫_ℝ ≠ 0
    rw [inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hproj_ne), one_mul]
    exact norm_ne_zero_iff.mpr hproj_ne
  have hγ_zero : ∀ d : ℕ, (hd : d < s - 1) → γ ⟨s - 1 - d, by omega⟩ = 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd; let i : Fin s := ⟨d + 1, by omega⟩
      have horth_i : ⟪(f ^ (i : ℕ)) v₁, v₂⟫_ℝ = 0 := by
        change ⟪(f ^ (i : ℕ)) v₁, ‖A.arnoldiProj s v₁‖⁻¹ • A.arnoldiProj s v₁⟫_ℝ = 0
        rw [inner_smul_right, real_inner_comm,
          A.arnoldiProj_orthog_krylovSubspace s v₁ (f.pow_apply_mem_krylovSubspace v₁ i.2),
          mul_zero]
      rw [inner_pow_symm A hA (i : ℕ), ← hγ_eq, map_sum, inner_sum] at horth_i
      simp only [map_smul] at horth_i
      let j₀ : Fin s := ⟨s - 1 - d, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at horth_i
      have hrest : ∑ j ∈ Finset.univ.erase j₀,
          ⟪v₁, γ j • (f ^ (i : ℕ)) ((f ^ (j : ℕ)) v₀)⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [inner_smul_right]
        have hj_ne : (j : ℕ) ≠ s - 1 - d := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
        rcases lt_or_gt_of_ne hj_ne with hlt | hgt
        · rw [← mul_apply_eq_comp, ← pow_add, hinner_lt _ (by simp [i]; omega), mul_zero]
        · let d' := s - 1 - (j : ℕ)
          have hd' : d' < d := by omega
          have hj_eq : j = ⟨s - 1 - d', by omega⟩ := Fin.ext (by simp [d']; omega)
          rw [hj_eq, ih d' hd' (by omega), zero_mul]
      rw [hrest, add_zero, inner_smul_right] at horth_i
      have hpow0 : (f ^ (i : ℕ)) ((f ^ (j₀ : ℕ)) v₀) = (f ^ s) v₀ := by
        rw [← mul_apply_eq_comp, ← pow_add]; congr 1; congr 1
        change (d + 1) + (s - 1 - d) = s; omega
      rw [hpow0] at horth_i
      exact (mul_eq_zero.mp horth_i).resolve_right hinner_s
  have hv₂_smul : v₂ = γ ⟨0, hs⟩ • v₀ := by
    rw [← hγ_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hs⟩ : Fin s))]
    have hrest : ∑ j ∈ Finset.univ.erase ⟨0, hs⟩, γ j • (f ^ (j : ℕ)) v₀ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦
        (Finset.ne_of_mem_erase hj) (Fin.ext h0)
      let d := s - 1 - (j : ℕ)
      have hj_eq : j = ⟨s - 1 - d, by omega⟩ := Fin.ext (by simp [d]; omega)
      rw [hj_eq, hγ_zero d (by omega), zero_smul]
    rw [hrest, add_zero, pow_zero, one_apply_eq_self]
  have hpos_inner : 0 < ⟪v₀, v₂⟫_ℝ :=
    pos_inner_symAciV_add_two A hA hs hsd hv₀_norm hv₀_grade.ge 0
  have habs : |γ ⟨0, hs⟩| = 1 := by
    have hn : ‖γ ⟨0, hs⟩ • v₀‖ = 1 := hv₂_smul ▸ hv₂_norm
    rwa [norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one] at hn
  rcases (abs_eq zero_le_one).mp habs with h1 | hm1
  · rw [hv₂_smul, h1, one_smul]
  · exfalso
    rw [hv₂_smul, hm1, neg_one_smul, inner_neg_right, real_inner_self_eq_norm_sq, hv₀_norm]
      at hpos_inner
    linarith

/-- Theorem 4.1: for symmetric $A$, $1 \le s < d(A)$, and unit-norm
$v_0$ with $d(A, v_0) = s + 1$, all even iterates $v_{2k}$ of the simplified symmetric
$\mathrm{ACI}(s)$ iteration coincide with $v_0$. -/
theorem symAciV_even_eq_initial (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀ = s + 1) :
    ∀ k : ℕ, symAciV A s v₀ (2 * k) = v₀ := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, symAciV_add, ih]
    exact symAciV_two_eq_of_krylovGrade_eq_succ A hA hs hsd hv₀_norm hv₀_grade

end CollinearTheorem

section LimitDegreeAndInterpolation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The normalized limit dual vector $w_* = \tau^{-1} P_s(A; v_*) v_*$. -/
noncomputable def symLimitDual (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  (aciLimitNorm A s v₀)⁻¹ • A.arnoldiProj s v_star

/-- Definitional expansion of `symLimitDual`. -/
theorem symLimitDual_def (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) :
    symLimitDual A s v₀ v_star = (aciLimitNorm A s v₀)⁻¹ • A.arnoldiProj s v_star := by rfl

/-- The double monic Arnoldi polynomial $Q_{2s}(z; v_*) = P_s(z; w_*) P_s(z; v_*)$ of degree
$2s$ associated with a limit vector $v_*$. -/
noncomputable def doubleArnoldiPoly (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) : ℝ[X] :=
  arnoldiPoly A s (symLimitDual A s v₀ v_star) * arnoldiPoly A s v_star

/-- Definitional expansion of `doubleArnoldiPoly`. -/
theorem doubleArnoldiPoly_def (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) :
    doubleArnoldiPoly A s v₀ v_star =
      arnoldiPoly A s (symLimitDual A s v₀ v_star) * arnoldiPoly A s v_star := by rfl

/-- The double Arnoldi polynomial $Q_{2s}(z; v_*)$ is monic. -/
theorem doubleArnoldiPoly_monic (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) :
    (doubleArnoldiPoly A s v₀ v_star).Monic :=
  (arnoldiPoly_monic A s _).mul (arnoldiPoly_monic A s v_star)

/-- The double Arnoldi polynomial $Q_{2s}(z; v_*)$ has degree $2s$. -/
theorem doubleArnoldiPoly_natDegree (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) :
    (doubleArnoldiPoly A s v₀ v_star).natDegree = 2 * s := by
  rw [doubleArnoldiPoly_def,
    (arnoldiPoly_monic A s _).natDegree_mul (arnoldiPoly_monic A s v_star),
    arnoldiPoly_natDegree, arnoldiPoly_natDegree, two_mul]

/-- Theorem 4.2 (, `\eqref{eqn:interpolation}`) for arbitrary cluster
points: for symmetric $A$, every accumulation point $v_*$ of the simplified symmetric
$\mathrm{ACI}(s)$ sequence $\{v_k\}$ satisfies $(Q_{2s}(A; v_*) - \tau^2 I) v_* = 0$ and
$s < d(A, v_*) \le 2s$. -/
theorem symAci_clusterPt_properties (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀)
    {v_star : EuclideanSpace ℝ I}
    (hv_star : MapClusterPt v_star Filter.atTop (symAciV A s v₀)) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      (doubleArnoldiPoly A s v₀ v_star - C (aciLimitNorm A s v₀ ^ 2))) v_star = 0 ∧
    s < Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v_star ∧
    Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v_star ≤
      2 * s := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let τ : ℝ := aciLimitNorm A s v₀
  have hτ_pos : 0 < τ := aciLimitNorm_pos A hs hsd hv₀_norm hv₀_grade
  have hinv := symAciV_invariant A hA hs hsd hv₀_norm hv₀_grade
  rcases hv_star.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
  have hv_star_norm : ‖v_star‖ = 1 :=
    tendsto_nhds_unique hφ_lim.norm
      (tendsto_const_nhds.congr fun i ↦ (hinv (φ i)).1.symm)
  have hnorm_proj_v : ‖A.arnoldiProj s v_star‖ = τ :=
    tendsto_nhds_unique ((continuous_norm_arnoldiProj A s).continuousAt.tendsto.comp hφ_lim)
      ((tendsto_norm_symAciVTilde A hA hs hsd hv₀_norm hv₀_grade).comp hφ_mono.tendsto_atTop)
  have hproj_v_ne : A.arnoldiProj s v_star ≠ 0 := norm_pos_iff.mp (hnorm_proj_v ▸ hτ_pos)
  have hv_grade_gt : s < f.krylovGrade v_star := by
    by_contra hle; push Not at hle
    exact hproj_v_ne ((A.arnoldiProj_eq_zero_iff s v_star).mpr hle)
  have hv_dom : v_star ∈ aciDomain A s :=
    (mem_aciDomain_iff A s v_star).mpr ⟨hv_star_norm, Nat.succ_le_of_lt hv_grade_gt⟩
  set w_star : EuclideanSpace ℝ I := symLimitDual A s v₀ v_star
  have hw_eq_T : arnoldiNormalizedMap A s v_star = w_star := by
    dsimp only [w_star]; rw [arnoldiNormalizedMap_def, hnorm_proj_v, symLimitDual_def]
  have hw_norm : ‖w_star‖ = 1 := by
    rw [← hw_eq_T, arnoldiNormalizedMap_def]; exact norm_smul_inv_norm hproj_v_ne
  have hinner_w : τ = ⟪v_star, A.arnoldiProj s w_star⟫_ℝ := by
    have h1 := inner_arnoldiProj_symm_step A hA s ((mem_aciDomain_iff A s v_star).mp hv_dom).2
    rw [hnorm_proj_v] at h1
    change τ = ⟪v_star, A.arnoldiProj s w_star⟫_ℝ at h1
    exact h1
  have hproj_w_ne : A.arnoldiProj s w_star ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hinner_w; linarith
  have hw_grade_gt : s < f.krylovGrade w_star := by
    by_contra hle; push Not at hle
    exact hproj_w_ne ((A.arnoldiProj_eq_zero_iff s w_star).mpr hle)
  have hw_dom : w_star ∈ aciDomain A s :=
    (mem_aciDomain_iff A s w_star).mpr ⟨hw_norm, Nat.succ_le_of_lt hw_grade_gt⟩
  have hφ1_lim : Filter.Tendsto (fun i ↦ symAciV A s v₀ (φ i + 1)) Filter.atTop (𝓝 w_star) := by
    have hcont := (continuousOn_arnoldiNormalizedMap A s v_star hv_dom).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun i ↦
          (mem_aciDomain_iff A s _).mpr ⟨(hinv (φ i)).1, (hinv (φ i)).2⟩))
    rw [hw_eq_T] at hcont
    have hfn : (arnoldiNormalizedMap A s ∘ (symAciV A s v₀ ∘ φ)) =
        fun i ↦ symAciV A s v₀ (φ i + 1) := by
      ext i; simp only [Function.comp_apply, arnoldiNormalizedMap_def, symAciV_succ]
    rwa [hfn] at hcont
  have hφ2_lim_T : Filter.Tendsto (fun i ↦ symAciV A s v₀ (φ i + 2)) Filter.atTop
      (𝓝 (arnoldiNormalizedMap A s w_star)) := by
    have hcont := (continuousOn_arnoldiNormalizedMap A s w_star hw_dom).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ1_lim
        (Filter.Eventually.of_forall fun i ↦
          (mem_aciDomain_iff A s _).mpr ⟨(hinv (φ i + 1)).1, (hinv (φ i + 1)).2⟩))
    have hfn : (arnoldiNormalizedMap A s ∘ fun i ↦ symAciV A s v₀ (φ i + 1)) =
        fun i ↦ symAciV A s v₀ (φ i + 2) := by
      ext i; simp only [Function.comp_apply, arnoldiNormalizedMap_def, symAciV_succ]
    rwa [hfn] at hcont
  have hsub2_zero : Filter.Tendsto (fun i ↦ symAciV A s v₀ (φ i + 2) - symAciV A s v₀ (φ i))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_norm_symAciV_sub_add_two A hA hs hsd hv₀_norm hv₀_grade).comp
      hφ_mono.tendsto_atTop
  have hTT_eq : arnoldiNormalizedMap A s w_star = v_star :=
    tendsto_nhds_unique hφ2_lim_T (by simpa using hsub2_zero.add hφ_lim)
  have hnorm_proj_w : ‖A.arnoldiProj s w_star‖ = τ := by
    have hproj_eq : A.arnoldiProj s w_star = ‖A.arnoldiProj s w_star‖ • v_star := by
      rw [← hTT_eq, arnoldiNormalizedMap_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hproj_w_ne), one_smul]
    have h1 : ‖A.arnoldiProj s w_star‖ = ⟪v_star, A.arnoldiProj s w_star⟫_ℝ := by
      conv_rhs => rw [hproj_eq]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_star_norm, one_pow, mul_one]
    exact h1.trans hinner_w.symm
  have hproj_v_eq : A.arnoldiProj s v_star = τ • w_star := by
    dsimp only [w_star]; rw [symLimitDual_def, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul]
  have hproj_w_eq : A.arnoldiProj s w_star = τ • v_star := by
    rw [← hTT_eq, arnoldiNormalizedMap_def, hnorm_proj_w, smul_smul,
      mul_inv_cancel₀ hτ_pos.ne', one_smul]
  dsimp only [f] at hv_grade_gt hw_grade_gt
  have h1 : s + 1 ≤ Module.End.krylovGrade A.toEuclideanLin v_star := hv_grade_gt
  have h2 : s + 1 ≤ Module.End.krylovGrade A.toEuclideanLin w_star := hw_grade_gt
  have haeval_Q : (aeval f (doubleArnoldiPoly A s v₀ v_star)) v_star = (τ ^ 2) • v_star := by
    rw [doubleArnoldiPoly_def, map_mul, mul_apply_eq_comp,
      aeval_arnoldiPoly_eq_arnoldiProj A s v_star (by omega), hproj_v_eq, map_smul,
      aeval_arnoldiPoly_eq_arnoldiProj A s w_star (by omega), hproj_w_eq, smul_smul, sq]
  have haeval_sub : (aeval f (doubleArnoldiPoly A s v₀ v_star - C (τ ^ 2))) v_star = 0 := by
    simp only [map_sub, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, haeval_Q, sub_self]
  have hQ_sub_mon : (doubleArnoldiPoly A s v₀ v_star - C (τ ^ 2)).Monic := by
    refine (doubleArnoldiPoly_monic A s v₀ v_star).sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree (doubleArnoldiPoly_monic A s v₀ v_star).ne_zero,
      doubleArnoldiPoly_natDegree]
    exact WithBot.coe_lt_coe.mpr (by omega : 0 < 2 * s)
  have hQ_sub_deg : (doubleArnoldiPoly A s v₀ v_star - C (τ ^ 2)).natDegree = 2 * s := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, doubleArnoldiPoly_natDegree]
    rw [doubleArnoldiPoly_natDegree, natDegree_C]; omega
  exact ⟨haeval_sub, hv_grade_gt,
    (f.exists_monic_aeval_eq_zero_iff_krylovGrade_le v_star (2 * s)).mp
      ⟨doubleArnoldiPoly A s v₀ v_star - C (τ ^ 2), hQ_sub_mon, hQ_sub_deg, haeval_sub⟩⟩

/-- Theorem 4.2 (, `\eqref{eqn:interpolation}`): for symmetric $A$,
every limit vector $v_* \in \Sigma_*^A$ satisfies $(Q_{2s}(A; v_*) - \tau^2 I) v_* = 0$ and
$s < d(A, v_*) \le 2s$. -/
theorem symAci_limit_degree (A : Matrix I I ℝ) (hA : A.IsSymm) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀)
    {v_star : EuclideanSpace ℝ I} (hv_star : v_star ∈ aciLimitSet A s v₀) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      (doubleArnoldiPoly A s v₀ v_star - C (aciLimitNorm A s v₀ ^ 2))) v_star = 0 ∧
    s < Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v_star ∧
    Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v_star ≤
      2 * s := by
  rcases ((mem_aciLimitSet_iff A s v₀ v_star).mp hv_star).tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
  have hcl : MapClusterPt v_star Filter.atTop (symAciV A s v₀) := by
    have hcomp : Filter.Tendsto (symAciV A s v₀ ∘ fun k ↦ 2 * φ k) Filter.atTop (𝓝 v_star) := by
      simpa only [Function.comp_def, symAciV_two_mul_eq_aciV A hA] using hφ_lim
    have hmono2 : StrictMono (fun k ↦ 2 * φ k) := fun a b hab ↦ by
      dsimp only; have := hφ_mono hab; omega
    exact mapClusterPt_def.mpr
      ((mapClusterPt_def.mp (mapClusterPt_comp.mp hcomp.mapClusterPt)).mono
        (Filter.map_mono hmono2.tendsto_atTop))
  exact symAci_clusterPt_properties A hA hs hsd hv₀_norm hv₀_grade hcl

private lemma aeval_diagonal_toEuclideanLin_apply (lam : I → ℝ) (p : ℝ[X])
    (v : EuclideanSpace ℝ I) (i : I) :
    ((aeval ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) v).ofLp
        i =
      p.eval (lam i) * v.ofLp i := by
  rw [Matrix.aeval_toEuclideanLin_eq]
  have hdiag : aeval (Matrix.diagonal lam) p = Matrix.diagonal (fun j ↦ p.eval (lam j)) := by
    simpa using Matrix.aeval_conj_diagonal (A := Matrix.diagonal lam)
      (V := (1 : Matrix I I ℝ)) isUnit_one lam (by simp) p
  rw [hdiag, toEuclideanLin_ofLp, Matrix.mulVec_diagonal]

private lemma card_support_eq_krylovGrade_of_diagonal_injective {lam : I → ℝ}
    (hlam : Function.Injective lam) (v : EuclideanSpace ℝ I) :
    (Finset.univ.filter (fun i : I ↦ v.ofLp i ≠ 0)).card =
      Module.End.krylovGrade
        ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := (Matrix.diagonal lam).toEuclideanLin
  let S : Finset I := Finset.univ.filter (fun i : I ↦ v.ofLp i ≠ 0)
  have hle1 : f.krylovGrade v ≤ S.card := by
    let P : ℝ[X] := ∏ i ∈ S, (X - C (lam i))
    have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hPv : (aeval f P) v = 0 := by
      apply PiLp.ext; intro i
      rw [aeval_diagonal_toEuclideanLin_apply, PiLp.zero_apply]
      by_cases hi : v.ofLp i = 0
      · simp [hi]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have heval : P.eval (lam i) = 0 := by
          rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hiS (by simp)
        simp [heval]
    exact (f.exists_monic_aeval_eq_zero_iff_krylovGrade_le v S.card).mp ⟨P, hP_mon, hP_deg, hPv⟩
  have hle2 : S.card ≤ f.krylovGrade v := by
    rcases (f.exists_monic_aeval_eq_zero_iff_krylovGrade_le v (f.krylovGrade v)).mpr le_rfl with
      ⟨Q, hQ_mon, hQ_deg, hQv⟩
    have hsub : S.image lam ⊆ Q.roots.toFinset := by
      intro μ hμ; rcases Finset.mem_image.mp hμ with ⟨i, hi, rfl⟩
      have hvi : v.ofLp i ≠ 0 := (Finset.mem_filter.mp hi).2
      have h0 : Q.eval (lam i) * v.ofLp i = 0 := by
        have := congr_arg (fun z : EuclideanSpace ℝ I ↦ z.ofLp i) hQv
        rwa [aeval_diagonal_toEuclideanLin_apply, PiLp.zero_apply] at this
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hQ_mon.ne_zero).mpr ((mul_eq_zero.mp h0).resolve_right hvi))
    calc S.card = (S.image lam).card := (Finset.card_image_of_injective S hlam).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = f.krylovGrade v := hQ_deg
  exact le_antisymm hle2 hle1

/-- Eigenvalue interpolation for a limit vector $v_* \in \Sigma_*^A$ of a diagonal matrix
$A = \mathrm{diag}(\lambda)$: $Q_{2s}(\lambda_i; v_*) (v_*)_i = \tau^2 (v_*)_i$ for every $i$, and
when $\lambda$ is injective and $d(A, v_*) = 2s$,
$Q_{2s}(z; v_*) = \prod_{(v_*)_i \ne 0} (z - \lambda_i) + \tau^2$. -/
theorem symAci_limit_eigen_interpolation {lam : I → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ (Matrix.diagonal lam)).natDegree)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀)
    {v_star : EuclideanSpace ℝ I}
    (hv_star : v_star ∈ aciLimitSet (Matrix.diagonal lam) s v₀) :
    (∀ i : I, (doubleArnoldiPoly (Matrix.diagonal lam) s v₀ v_star).eval (lam i) *
        v_star.ofLp i =
      (aciLimitNorm (Matrix.diagonal lam) s v₀ ^ 2) * v_star.ofLp i) ∧
    (Function.Injective lam →
      Module.End.krylovGrade
        ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v_star =
          2 * s →
      doubleArnoldiPoly (Matrix.diagonal lam) s v₀ v_star =
        (∏ i ∈ Finset.univ.filter (fun i ↦ v_star.ofLp i ≠ 0), (X - C (lam i))) +
          C (aciLimitNorm (Matrix.diagonal lam) s v₀ ^ 2)) := by
  let D : Matrix I I ℝ := Matrix.diagonal lam
  let τ : ℝ := aciLimitNorm D s v₀
  have hlim := symAci_limit_degree D (Matrix.isSymm_diagonal lam) hs hsd hv₀_norm hv₀_grade hv_star
  have heval_i : ∀ i : I, (doubleArnoldiPoly D s v₀ v_star).eval (lam i) * v_star.ofLp i =
      (τ ^ 2) * v_star.ofLp i := by
    intro i; have h0 := congr_arg (fun z : EuclideanSpace ℝ I ↦ z.ofLp i) hlim.1
    rw [aeval_diagonal_toEuclideanLin_apply, Polynomial.eval_sub, Polynomial.eval_C, sub_mul,
      PiLp.zero_apply, sub_eq_zero] at h0
    exact h0
  refine ⟨heval_i, fun hlam hgrade ↦ ?_⟩
  let S : Finset I := Finset.univ.filter (fun i : I ↦ v_star.ofLp i ≠ 0)
  have hS_card : S.card = 2 * s :=
    (card_support_eq_krylovGrade_of_diagonal_injective hlam v_star).trans hgrade
  let P : ℝ[X] := (∏ i ∈ S, (X - C (lam i))) + C (τ ^ 2)
  have hprod_mon : (∏ i ∈ S, (X - C (lam i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ i ∈ S, (X - C (lam i))).natDegree = 2 * s := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]; simp [hS_card]
  have hP_mon : P.Monic := hprod_mon.add_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
    exact WithBot.coe_lt_coe.mpr (by omega : 0 < 2 * s)))
  have hP_deg : P.natDegree = 2 * s := by
    rw [natDegree_add_eq_left_of_natDegree_lt, hprod_deg]; rw [hprod_deg, natDegree_C]; omega
  by_contra hne
  let R : ℝ[X] := doubleArnoldiPoly D s v₀ v_star - P
  have hR_ne : R ≠ 0 := sub_ne_zero.mpr hne
  have hR_deg : R.degree < ((2 * s : ℕ) : WithBot ℕ) := by
    have hd1 : (doubleArnoldiPoly D s v₀ v_star).degree = ((2 * s : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (doubleArnoldiPoly_monic D s v₀ v_star).ne_zero,
        doubleArnoldiPoly_natDegree]
    have hd2 : P.degree = ((2 * s : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP_mon.ne_zero, hP_deg]
    rw [← hd1]; refine degree_sub_lt_left (by rw [hd1, hd2])
      (doubleArnoldiPoly_monic D s v₀ v_star).ne_zero ?_
    rw [(doubleArnoldiPoly_monic D s v₀ v_star).leadingCoeff, hP_mon.leadingCoeff]
  have hR_natDeg : R.natDegree < 2 * s := (natDegree_lt_iff_degree_lt hR_ne).mpr hR_deg
  have hroots : S.image lam ⊆ R.roots.toFinset := by
    intro μ hμ; rcases Finset.mem_image.mp hμ with ⟨i, hiS, rfl⟩
    have hvi : v_star.ofLp i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hQ_eq := mul_right_cancel₀ hvi (heval_i i)
    have hP_eq : P.eval (lam i) = τ ^ 2 := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_eq_zero hiS (by simp), zero_add]
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hR_ne).mpr (by simp [R, Polynomial.IsRoot, hQ_eq, hP_eq]))
  have hcard_le : 2 * s ≤ R.natDegree := by
    calc 2 * s = S.card := hS_card.symm
      _ = (S.image lam).card := (Finset.card_image_of_injective S hlam).symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
  omega

end LimitDegreeAndInterpolation

section ACIOneSymmetric

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Rayleigh-quotient form `\eqref{eqn:s1-1}` of $\mathrm{ACI}(1)$ for a symmetric matrix $A$:
$\widetilde{v}_{k+1} = (A - \langle v_k, A v_k \rangle I) v_k$. -/
theorem symAciVTilde_one_eq_sub_rayleigh (A : Matrix I I ℝ) (hA : A.IsSymm)
    (hsd : 1 < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    symAciVTilde A 1 v₀ k =
      A.toEuclideanLin (symAciV A 1 v₀ k) -
        ⟪symAciV A 1 v₀ k, A.toEuclideanLin (symAciV A 1 v₀ k)⟫_ℝ • symAciV A 1 v₀ k := by
  have hnorm := (symAciV_invariant A hA le_rfl hsd hv₀_norm hv₀_grade k).1
  have hv_ne : symAciV A 1 v₀ k ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hvv : ⟪symAciV A 1 v₀ k, symAciV A 1 v₀ k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  rw [symAciVTilde_def, A.arnoldiProj_one_eq_sub_rayleigh hv_ne, hvv, div_one]

private lemma one_lt_natDegree_minpoly_of_two_le_krylovGrade (A : Matrix I I ℝ)
    {v₀ : EuclideanSpace ℝ I}
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    1 < (minpoly ℝ A).natDegree := by
  have hle1 := Module.End.krylovGrade_le_natDegree_minpoly
    (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀
  have hdvd : minpoly ℝ (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ∣ minpoly ℝ A :=
    minpoly.dvd ℝ _ (by rw [Matrix.aeval_toEuclideanLin_eq, minpoly.aeval, map_zero])
  have hle2 := Polynomial.natDegree_le_of_dvd hdvd
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))
  omega

private lemma norm_arnoldiProj_one_diagonal_two_support {n : ℕ} (lam : Fin n → ℝ)
    {v : EuclideanSpace ℝ (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (hsupp : ∀ r : Fin n, r ≠ i → r ≠ j → v.ofLp r = 0)
    (hunit : v.ofLp i ^ 2 + v.ofLp j ^ 2 = 1) :
    ‖(Matrix.diagonal lam).arnoldiProj 1 v‖ ^ 2 =
      v.ofLp i ^ 2 * (1 - v.ofLp i ^ 2) * (lam i - lam j) ^ 2 := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hunit
  have hvv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, ‖v.ofLp r‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        simp [hsupp r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          (Finset.mem_erase.mp hr).1]
    rw [hrest, add_zero]; simp only [Real.norm_eq_abs, sq_abs]; exact hunit
  rw [D.arnoldiProj_one_eq_sub_rayleigh hv_ne, hvv, div_one, EuclideanSpace.norm_sq_eq]
  set ρ : ℝ := ⟪v, D.toEuclideanLin v⟫_ℝ
  have hρ_eq : ρ = v.ofLp i ^ 2 * lam i + v.ofLp j ^ 2 * lam j := by
    simp only [ρ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      toEuclideanLin_ofLp, D, Matrix.mulVec_diagonal]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, (lam r * v.ofLp r) * v.ofLp r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        simp [hsupp r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          (Finset.mem_erase.mp hr).1]
    rw [hrest, add_zero]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest2 : ∑ r ∈ (Finset.univ.erase i).erase j,
      ‖(D.toEuclideanLin v - ρ • v).ofLp r‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      simp [PiLp.sub_apply, PiLp.smul_apply, D, Matrix.mulVec_diagonal,
        hsupp r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1]
  rw [hrest2, add_zero]
  simp only [PiLp.sub_apply, PiLp.smul_apply, toEuclideanLin_ofLp, D, Matrix.mulVec_diagonal,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, hρ_eq]
  have hβ2 : v.ofLp j ^ 2 = 1 - v.ofLp i ^ 2 := by linarith
  calc (lam i * v.ofLp i - (v.ofLp i ^ 2 * lam i + v.ofLp j ^ 2 * lam j) * v.ofLp i) ^ 2 +
        (lam j * v.ofLp j - (v.ofLp i ^ 2 * lam i + v.ofLp j ^ 2 * lam j) * v.ofLp j) ^ 2
      = v.ofLp i ^ 2 * ((1 - v.ofLp i ^ 2) * lam i - v.ofLp j ^ 2 * lam j) ^ 2 +
          v.ofLp j ^ 2 * ((1 - v.ofLp j ^ 2) * lam j - v.ofLp i ^ 2 * lam i) ^ 2 := by ring
    _ = v.ofLp i ^ 2 * (v.ofLp j ^ 2 * (lam i - lam j)) ^ 2 +
          v.ofLp j ^ 2 * (v.ofLp i ^ 2 * (lam j - lam i)) ^ 2 := by
        have h1 : 1 - v.ofLp i ^ 2 = v.ofLp j ^ 2 := by linarith
        have h2 : 1 - v.ofLp j ^ 2 = v.ofLp i ^ 2 := by linarith
        rw [h1, h2]; ring
    _ = v.ofLp i ^ 2 * (1 - v.ofLp i ^ 2) * (lam i - lam j) ^ 2 := by
        calc _ = v.ofLp i ^ 2 * v.ofLp j ^ 2 * (v.ofLp i ^ 2 + v.ofLp j ^ 2) *
              (lam i - lam j) ^ 2 := by ring
          _ = _ := by rw [hunit, hβ2]; ring

private noncomputable def pairCandidateSet {n : ℕ} (lam : Fin n → ℝ) (τ : ℝ)
    (p : Fin n × Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  let c : ℝ := τ ^ 2 / (lam p.1 - lam p.2) ^ 2
  let δ : ℝ := Real.sqrt (1 - 4 * c)
  ⋃ u ∈ ({(1 + δ) / 2, (1 - δ) / 2} : Set ℝ),
    ⋃ α ∈ ({Real.sqrt u, -Real.sqrt u} : Set ℝ),
      ⋃ β ∈ ({Real.sqrt (1 - α ^ 2), -Real.sqrt (1 - α ^ 2)} : Set ℝ),
        {α • EuclideanSpace.single p.1 1 + β • EuclideanSpace.single p.2 1}

private lemma finite_pairCandidateSet {n : ℕ} (lam : Fin n → ℝ) (τ : ℝ) (p : Fin n × Fin n) :
    (pairCandidateSet lam τ p).Finite :=
  ((Set.finite_singleton _).insert _).biUnion fun _ _ ↦
    ((Set.finite_singleton _).insert _).biUnion fun _ _ ↦
      ((Set.finite_singleton _).insert _).biUnion fun _ _ ↦ Set.finite_singleton _

private lemma mem_pairCandidateSet_of_two_support {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {τ : ℝ} {v : EuclideanSpace ℝ (Fin n)} {i j : Fin n} (hij : i < j)
    (hsupp : ∀ r : Fin n, r ≠ i → r ≠ j → v.ofLp r = 0)
    (hunit : v.ofLp i ^ 2 + v.ofLp j ^ 2 = 1)
    (htau : τ ^ 2 = v.ofLp i ^ 2 * (1 - v.ofLp i ^ 2) * (lam i - lam j) ^ 2) :
    v ∈ pairCandidateSet lam τ (i, j) := by
  let c : ℝ := τ ^ 2 / (lam i - lam j) ^ 2
  have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hlam.injective.ne hij.ne)
  have hc_eq : v.ofLp i ^ 2 * (1 - v.ofLp i ^ 2) = c := by
    simp only [c]; rw [htau, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
  have hsq_eq : (2 * v.ofLp i ^ 2 - 1) ^ 2 = 1 - 4 * c := by
    calc (2 * v.ofLp i ^ 2 - 1) ^ 2 = 1 - 4 * (v.ofLp i ^ 2 * (1 - v.ofLp i ^ 2)) := by ring
      _ = 1 - 4 * c := by rw [hc_eq]
  have hdisc : 0 ≤ 1 - 4 * c := by rw [← hsq_eq]; exact sq_nonneg _
  simp only [pairCandidateSet, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  let δ : ℝ := Real.sqrt (1 - 4 * c)
  have hpm : 2 * v.ofLp i ^ 2 - 1 = δ ∨ 2 * v.ofLp i ^ 2 - 1 = -δ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq.trans (Real.sq_sqrt hdisc).symm)
  refine ⟨v.ofLp i ^ 2, ?_, v.ofLp i, ?_, v.ofLp j, ?_, ?_⟩
  · rcases hpm with hp | hm
    · left; linarith
    · right; linarith
  · rcases le_total 0 (v.ofLp i) with hpos | hneg
    · left; exact (Real.sqrt_sq hpos).symm
    · right; rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hneg, neg_neg]
  · have hβ2 : v.ofLp j ^ 2 = 1 - v.ofLp i ^ 2 := by linarith
    rcases le_total 0 (v.ofLp j) with hpos | hneg
    · left; rw [← hβ2]; exact (Real.sqrt_sq hpos).symm
    · right; rw [← hβ2, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg, neg_neg]
  · apply PiLp.ext; intro r
    simp only [EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul]
    by_cases hri : r = i
    · rw [hri]; simp [hij.ne]
    · by_cases hrj : r = j
      · rw [hrj]; simp [hij.ne']
      · simp [hri, hrj, hsupp r hri hrj]

private lemma finite_aciLimitSet_diagonal {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n))) v₀) :
    (aciLimitSet (Matrix.diagonal lam) 1 v₀).Finite := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hD : D.IsSymm := Matrix.isSymm_diagonal lam
  have hsd : 1 < (minpoly ℝ D).natDegree :=
    one_lt_natDegree_minpoly_of_two_le_krylovGrade D hv₀_grade
  let τ : ℝ := aciLimitNorm D 1 v₀
  have hU_fin : (⋃ p ∈ (Set.univ : Set (Fin n × Fin n)), pairCandidateSet lam τ p).Finite :=
    Set.finite_univ.biUnion fun p _ ↦ finite_pairCandidateSet lam τ p
  refine hU_fin.subset fun v_star hv_star ↦ ?_
  have hlim := symAci_limit_degree D hD le_rfl hsd hv₀_norm hv₀_grade hv_star
  dsimp only [D] at hlim
  have h1 := hlim.2.1
  have h2 : Module.End.krylovGrade (Matrix.diagonal lam).toEuclideanLin v_star ≤ 2 := by
    simpa using hlim.2.2
  have hv_grade : Module.End.krylovGrade (Matrix.diagonal lam).toEuclideanLin v_star = 2 := by
    omega
  have hcard := card_support_eq_krylovGrade_of_diagonal_injective hlam.injective v_star
  rw [hv_grade] at hcard
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hS_eq⟩
  have hv_norm : ‖v_star‖ = 1 :=
    ((mem_aciDomain_iff D 1 v_star).mp
      (aciLimitSet_subset_aciDomain D le_rfl hsd hv₀_norm hv₀_grade hv_star)).1
  have hnorm_proj : ‖D.arnoldiProj 1 v_star‖ = τ := by
    rcases ((mem_aciLimitSet_iff D 1 v₀ v_star).mp hv_star).tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
    have hlim1 : Filter.Tendsto (fun m ↦ ‖aciWTilde D 1 v₀ (φ m)‖) Filter.atTop
        (𝓝 ‖D.arnoldiProj 1 v_star‖) := by
      have h0 : Filter.Tendsto (fun m ↦ ‖D.arnoldiProj 1 (aciV D 1 v₀ (φ m))‖) Filter.atTop
          (𝓝 ‖D.arnoldiProj 1 v_star‖) :=
        (continuous_norm_arnoldiProj D 1).continuousAt.tendsto.comp hφ_lim
      simpa only [aciWTilde_def] using h0
    have hlim2 : Filter.Tendsto (fun m ↦ ‖aciWTilde D 1 v₀ (φ m)‖) Filter.atTop (𝓝 τ) :=
      (tendsto_norm_aciWTilde D le_rfl hsd hv₀_norm hv₀_grade).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hlim1 hlim2
  have htwo_pair : ∀ {i j : Fin n}, i < j →
      Finset.univ.filter (fun r : Fin n ↦ v_star.ofLp r ≠ 0) = {i, j} →
      v_star ∈ ⋃ p ∈ (Set.univ : Set (Fin n × Fin n)), pairCandidateSet lam τ p := by
    intro i j hij hS
    have hsupp : ∀ r : Fin n, r ≠ i → r ≠ j → v_star.ofLp r = 0 := fun r hri hrj ↦ by
      by_contra hne0
      have hmem : r ∈ ({i, j} : Finset (Fin n)) :=
        hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne0⟩
      simp [hri, hrj] at hmem
    have hunit : v_star.ofLp i ^ 2 + v_star.ofLp j ^ 2 = 1 := by
      have hsq1 : ‖v_star‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)] at hsq1
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, ‖v_star.ofLp r‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          simp [hsupp r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            (Finset.mem_erase.mp hr).1]
      rw [hrest, add_zero] at hsq1; simp only [Real.norm_eq_abs, sq_abs] at hsq1; exact hsq1
    have htau : τ ^ 2 = v_star.ofLp i ^ 2 * (1 - v_star.ofLp i ^ 2) * (lam i - lam j) ^ 2 := by
      rw [← hnorm_proj]; exact norm_arnoldiProj_one_diagonal_two_support lam hij.ne hsupp hunit
    exact Set.mem_iUnion.mpr ⟨(i, j), Set.mem_iUnion.mpr ⟨Set.mem_univ _,
      mem_pairCandidateSet_of_two_support hlam hij hsupp hunit htau⟩⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact htwo_pair hlt hS_eq
  · exact htwo_pair hgt (by rw [hS_eq, Finset.pair_comm])

private lemma finite_connected_subsingleton {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hfin : S.Finite) (hconn : IsConnected S) : S.Subsingleton := by
  intro x hx y hy; by_contra hxy
  let U : Set X := ({x} : Set X)ᶜ
  let V : Set X := (S \ {x})ᶜ
  have hsub : S ⊆ U ∪ V := fun z _ ↦ by
    by_cases hzx : z = x
    · right; simp [V, hzx]
    · left; simp [U, hzx]
  rcases hconn.2 U V isClosed_singleton.isOpen_compl (hfin.sdiff).isClosed.isOpen_compl hsub
      ⟨y, hy, by simp [U, Ne.symm hxy]⟩ ⟨x, hx, by simp [V]⟩ with ⟨z, hzS, hzU, hzV⟩
  simp only [U, V, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff, not_and,
    not_not] at hzU hzV
  exact hzU (hzV hzS)

/-- Theorem 4.3: convergence of the even iterates $\{v_{2k}\}$ of
$\mathrm{ACI}(1)$ for a real diagonal matrix $A = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$
with strictly increasing diagonal entries $\lambda_1 < \dots < \lambda_n$ and initial unit
vector $v_0$ with $d(A, v_0) \ge 2$. -/
theorem aci1_diagonal_converges {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n))) v₀) :
    ∃ v_star : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto (fun k ↦ symAciV (Matrix.diagonal lam) 1 v₀ (2 * k))
        Filter.atTop (𝓝 v_star) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hD : D.IsSymm := Matrix.isSymm_diagonal lam
  have hsd : 1 < (minpoly ℝ D).natDegree :=
    one_lt_natDegree_minpoly_of_two_le_krylovGrade D hv₀_grade
  have hconn := isConnected_aciLimitSet D le_rfl hsd hv₀_norm hv₀_grade
  have hsubsing : (aciLimitSet D 1 v₀).Subsingleton :=
    finite_connected_subsingleton (finite_aciLimitSet_diagonal hlam hv₀_norm hv₀_grade) hconn
  rcases hconn.1 with ⟨v_star, hv_star_mem⟩
  refine ⟨v_star, ?_⟩
  have hlim_aci : Filter.Tendsto (aciV D 1 v₀) Filter.atTop (𝓝 v_star) := by
    rw [tendsto_nhds]; intro U hU_open hv_star_U; by_contra hnot_ev
    have hfreq : ∃ᶠ k in Filter.atTop,
        aciV D 1 v₀ k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ U := by
      have hnot_f : ∀ a : ℕ, ∃ b ≥ a, aciV D 1 v₀ b ∉ U :=
        Filter.frequently_atTop.mp (Filter.not_eventually.mp hnot_ev)
      rw [Filter.frequently_iff_seq_forall]
      let φ : ℕ → ℕ := Nat.rec (hnot_f 0).choose fun _ prev ↦ (hnot_f (prev + 1)).choose
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_succ_le (hnot_f (φ m + 1)).choose_spec.1
      refine ⟨φ, hφ_mono.tendsto_atTop, fun m ↦ ⟨?_, ?_⟩⟩
      · rw [mem_sphere_zero_iff_norm, ← symAciV_two_mul_eq_aciV D hD]
        exact (symAciV_invariant D hD le_rfl hsd hv₀_norm hv₀_grade (2 * φ m)).1
      · cases m with
        | zero => exact (hnot_f 0).choose_spec.2
        | succ m => exact (hnot_f (φ m + 1)).choose_spec.2
    rcases ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).diff hU_open).tendsto_subseq'
      hfreq with ⟨w_star, hw_rem, ψ, hψ_mono, hψ_lim⟩
    have hw_mem : w_star ∈ aciLimitSet D 1 v₀ :=
      (mem_aciLimitSet_iff D 1 v₀ w_star).mpr (mapClusterPt_def.mpr
        ((mapClusterPt_def.mp (mapClusterPt_comp.mp hψ_lim.mapClusterPt)).mono
          (Filter.map_mono hψ_mono.tendsto_atTop)))
    exact hw_rem.2 ((hsubsing hw_mem hv_star_mem) ▸ hv_star_U)
  have hfn_eq : (fun k ↦ symAciV (Matrix.diagonal lam) 1 v₀ (2 * k)) = aciV D 1 v₀ :=
    funext fun k ↦ symAciV_two_mul_eq_aciV D hD 1 v₀ k
  rwa [hfn_eq]

private lemma unitary_inner_eq (U : Matrix.unitaryGroup I ℝ) (x y : EuclideanSpace ℝ I) :
    ⟪(U : Matrix I I ℝ).toEuclideanLin x, (U : Matrix I I ℝ).toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hstar_U : star (U : Matrix I I ℝ) * (U : Matrix I I ℝ) = 1 := Unitary.coe_star_mul_self U
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  conv_rhs => rw [dotProduct_comm]
  dsimp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [dotProduct_mulVec, star_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hstar_U, vecMul_one]

private lemma unitary_norm_eq (U : Matrix.unitaryGroup I ℝ) (x : EuclideanSpace ℝ I) :
    ‖(U : Matrix I I ℝ).toEuclideanLin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, unitary_inner_eq]

private lemma unitary_symAciV (U : Matrix.unitaryGroup I ℝ) (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (U : Matrix I I ℝ).toEuclideanLin (symAciV A s v₀ k) =
      symAciV ((U : Matrix I I ℝ) * A * star (U : Matrix I I ℝ)) s
        ((U : Matrix I I ℝ).toEuclideanLin v₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnorm : ‖A.arnoldiProj s (symAciV A s v₀ k)‖ =
        ‖((U : Matrix I I ℝ) * A * star (U : Matrix I I ℝ)).arnoldiProj s
          (symAciV ((U : Matrix I I ℝ) * A * star (U : Matrix I I ℝ)) s
            ((U : Matrix I I ℝ).toEuclideanLin v₀) k)‖ := by
      rw [← unitary_norm_eq U, A.arnoldiProj_conj_unitary U s, ih]
    rw [symAciV_succ, map_smul, A.arnoldiProj_conj_unitary U s, ih, symAciV_succ, hnorm]

private lemma aci1_diagonal_any_converges (μ : I → ℝ) {u₀ : EuclideanSpace ℝ I}
    (hu₀_norm : ‖u₀‖ = 1)
    (hu₀_grade : 2 ≤ Module.End.krylovGrade
      ((Matrix.diagonal μ).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) u₀) :
    ∃ u_star : EuclideanSpace ℝ I,
      Filter.Tendsto (fun k ↦ symAciV (Matrix.diagonal μ) 1 u₀ (2 * k))
        Filter.atTop (𝓝 u_star) := by
  classical
  let S_vals : Finset ℝ := Finset.univ.image μ
  let m : ℕ := S_vals.card
  let e_ord : Fin m ≃o S_vals := S_vals.orderIsoOfFin rfl
  let lam : Fin m → ℝ := fun r ↦ (e_ord r).1
  have hlam : StrictMono lam := fun r₁ r₂ hr ↦ Subtype.coe_lt_coe.mpr (e_ord.strictMono hr)
  let fiber : Fin m → Finset I := fun r ↦ Finset.univ.filter (fun i : I ↦ μ i = lam r)
  have hfiber_ne : ∀ r : Fin m, (fiber r).Nonempty := fun r ↦ by
    rcases Finset.mem_image.mp (e_ord r).2 with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hfiber_disj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (fiber r₁) (fiber r₂) :=
    fun r₁ r₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne (hlam.injective ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
  let coeff : Fin m → ℝ := fun r ↦ Real.sqrt (∑ i ∈ fiber r, u₀.ofLp i ^ 2)
  let b : Fin m → EuclideanSpace ℝ I := fun r ↦
    if hc : coeff r = 0 then EuclideanSpace.single (hfiber_ne r).choose 1
    else WithLp.toLp 2 (fun i : I ↦ if i ∈ fiber r then u₀.ofLp i / coeff r else 0)
  have hb_supp : ∀ r : Fin m, ∀ i : I, i ∉ fiber r → (b r).ofLp i = 0 := fun r i hi ↦ by
    simp only [b]; split_ifs with hc
    · simp [show i ≠ (hfiber_ne r).choose from fun h ↦ hi (h ▸ (hfiber_ne r).choose_spec)]
    · simp [hi]
  have hb_norm : ∀ r : Fin m, ‖b r‖ = 1 := fun r ↦ by
    simp only [b]; split_ifs with hc
    · simp
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : I, ‖if i ∈ fiber r then u₀.ofLp i / coeff r else 0‖ ^ 2 =
          (∑ i ∈ fiber r, u₀.ofLp i ^ 2) / coeff r ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ fiber r)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ fiber r),
            ‖if i ∈ fiber r then u₀.ofLp i / coeff r else 0‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [hzero, add_zero, Finset.sum_div, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [hi, div_pow, Real.norm_eq_abs, sq_abs]
      rw [hsum, ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        div_self (pow_ne_zero 2 hc)]
  have hb_orth : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ⟪b r₁, b r₂⟫_ℝ = 0 := fun r₁ r₂ hne ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi1 : i ∈ fiber r₁
    · simp [hb_supp r₂ i (Finset.disjoint_left.mp (hfiber_disj r₁ r₂ hne) hi1)]
    · simp [hb_supp r₁ i hi1]
  have hb_eig : ∀ r : Fin m, (Matrix.diagonal μ).toEuclideanLin (b r) = lam r • b r := fun r ↦ by
    apply PiLp.ext; intro i
    rw [toEuclideanLin_ofLp, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ fiber r
    · rw [(Finset.mem_filter.mp hi).2]
    · simp [hb_supp r i hi]
  let ι : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ I :=
    { toFun := fun x ↦ ∑ r : Fin m, x.ofLp r • b r
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.smul_sum, mul_smul] }
  have hι_inner : ∀ x y : EuclideanSpace ℝ (Fin m), ⟪ι x, ι y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, Finset.mul_sum]
    rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
    have hrest : ∑ r₂ ∈ Finset.univ.erase r₁, y.ofLp r₂ * (x.ofLp r₁ * ⟪b r₁, b r₂⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun r₂ hr₂ ↦ by
        rw [hb_orth r₁ r₂ (Finset.ne_of_mem_erase hr₂).symm, mul_zero, mul_zero]
    rw [hrest, add_zero, real_inner_self_eq_norm_sq, hb_norm r₁, one_pow, mul_one, star_trivial]
  have hι_norm : ∀ x : EuclideanSpace ℝ (Fin m), ‖ι x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hι_inner]
  have hι_intertwine : ∀ x : EuclideanSpace ℝ (Fin m),
      (Matrix.diagonal μ).toEuclideanLin (ι x) = ι ((Matrix.diagonal lam).toEuclideanLin x) :=
    fun x ↦ by
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hb_eig]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, mul_comm, toEuclideanLin_ofLp, Matrix.mulVec_diagonal]
  let x₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 coeff
  have hι_x₀ : ι x₀ = u₀ := by
    apply PiLp.ext; intro i
    change (∑ r : Fin m, x₀.ofLp r • b r).ofLp i = u₀.ofLp i
    rw [ofLp_sum]; simp only [x₀, PiLp.smul_apply, smul_eq_mul]
    let r₀ : Fin m := e_ord.symm ⟨μ i, Finset.mem_image_of_mem μ (Finset.mem_univ i)⟩
    have hr₀_eq : lam r₀ = μ i := congr_arg Subtype.val (e_ord.apply_symm_apply _)
    have hi_mem : i ∈ fiber r₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr₀_eq.symm⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hrest : ∑ r ∈ Finset.univ.erase r₀, coeff r * (b r).ofLp i = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hb_supp r i (Finset.disjoint_left.mp
          (hfiber_disj r₀ r (Finset.ne_of_mem_erase hr).symm) hi_mem), mul_zero]
    rw [hrest, add_zero]
    by_cases hc : coeff r₀ = 0
    · rw [hc, zero_mul]
      have hsum0 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hc
      exact (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 i hi_mem)).symm
    · simp only [b, hc, ↓reduceDIte, hi_mem, ↓reduceIte]; rw [mul_div_cancel₀ _ hc]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [← hι_norm, hι_x₀, hu₀_norm]
  have hx₀_grade : 2 ≤ Module.End.krylovGrade
      ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin m))) x₀ := by
    have hpow_ι : ∀ j : ℕ,
        (((Matrix.diagonal μ).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ j) u₀ =
        ι ((((Matrix.diagonal lam).toEuclideanLin :
          Module.End ℝ (EuclideanSpace ℝ (Fin m))) ^ j) x₀) := fun j ↦ by
      induction j with
      | zero => simpa using hι_x₀.symm
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, hι_intertwine, pow_succ', mul_apply_eq_comp]
    have haeval_ι : ∀ p : ℝ[X],
        (aeval ((Matrix.diagonal μ).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) u₀ =
        ι ((aeval ((Matrix.diagonal lam).toEuclideanLin :
          Module.End ℝ (EuclideanSpace ℝ (Fin m))) p) x₀) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | monomial j a =>
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
          LinearMap.smul_apply, one_apply_eq_self, hpow_ι j, map_smul]
    by_contra hlt; push Not at hlt
    rcases ((Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
      ((Matrix.diagonal lam).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
      x₀ 1).mpr (Nat.le_of_lt_succ hlt)) with ⟨p₀, hp₀_mon, hp₀_deg, hp₀_eq⟩
    have hle1 : Module.End.krylovGrade
        ((Matrix.diagonal μ).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) u₀ ≤ 1 :=
      (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le _ u₀ 1).mp
        ⟨p₀, hp₀_mon, hp₀_deg, by rw [haeval_ι, hp₀_eq, map_zero]⟩
    omega
  have hproj_ι : ∀ x : EuclideanSpace ℝ (Fin m),
      (Matrix.diagonal μ).arnoldiProj 1 (ι x) = ι ((Matrix.diagonal lam).arnoldiProj 1 x) := by
    intro x; by_cases hx0 : x = 0
    · simp [hx0]
    · have hιx_ne : ι x ≠ 0 := fun h0 ↦ hx0 (by
        have := hι_norm x; rw [h0, norm_zero] at this; exact norm_eq_zero.mp this.symm)
      rw [(Matrix.diagonal μ).arnoldiProj_one_eq_sub_rayleigh hιx_ne,
        (Matrix.diagonal lam).arnoldiProj_one_eq_sub_rayleigh hx0,
        hι_intertwine, hι_inner, hι_inner, map_sub, map_smul]
  have hsym_ι : ∀ k : ℕ,
      symAciV (Matrix.diagonal μ) 1 u₀ k = ι (symAciV (Matrix.diagonal lam) 1 x₀ k) := fun k ↦ by
    induction k with
    | zero => exact hι_x₀.symm
    | succ k ih => rw [symAciV_succ, symAciV_succ, ih, hproj_ι, hι_norm, map_smul]
  rcases aci1_diagonal_converges hlam hx₀_norm hx₀_grade with ⟨x_star, hx_lim⟩
  refine ⟨ι x_star, ?_⟩
  have hfn : (fun k ↦ symAciV (Matrix.diagonal μ) 1 u₀ (2 * k)) =
      ⇑ι ∘ fun k ↦ symAciV (Matrix.diagonal lam) 1 x₀ (2 * k) :=
    funext fun k ↦ hsym_ι (2 * k)
  rw [hfn]
  exact (LinearMap.continuous_of_finiteDimensional ι).continuousAt.tendsto.comp hx_lim

/-- Convergence of the even iterates $\{v_{2k}\}$ of $\mathrm{ACI}(1)$ for an arbitrary real
symmetric matrix $A = A^T$ with $d(A) \ge 2$ and initial unit vector $v_0$ with
$d(A, v_0) \ge 2$. -/
theorem aci1_symmetric_converges (A : Matrix I I ℝ) (hA : A.IsSymm)
    (hsd : 2 ≤ (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    ∃ v_star : EuclideanSpace ℝ I,
      Filter.Tendsto (fun k ↦ symAciV A 1 v₀ (2 * k)) Filter.atTop (𝓝 v_star) := by
  let _ := hsd
  have hAh : A.IsHermitian := hA
  let U : Matrix.unitaryGroup I ℝ := star hAh.eigenvectorUnitary
  have hU_conj : (U : Matrix I I ℝ) * A * star (U : Matrix I I ℝ) =
      Matrix.diagonal hAh.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hAh.conjStarAlgAut_star_eigenvectorUnitary
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] EuclideanSpace ℝ I :=
    { toLinearMap := (U : Matrix I I ℝ).toEuclideanLin
      invFun := (star (U : Matrix I I ℝ)).toEuclideanLin
      left_inv := fun x ↦ by
        change (star (U : Matrix I I ℝ)).toEuclideanLin ((U : Matrix I I ℝ).toEuclideanLin x) = x
        apply PiLp.ext; intro i; rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp,
          Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change (U : Matrix I I ℝ).toEuclideanLin ((star (U : Matrix I I ℝ)).toEuclideanLin x) = x
        apply PiLp.ext; intro i; rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp,
          Matrix.mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec] }
  let u₀ : EuclideanSpace ℝ I := e v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖(U : Matrix I I ℝ).toEuclideanLin v₀‖ = 1; rw [unitary_norm_eq, hv₀_norm]
  have hu₀_grade : 2 ≤ Module.End.krylovGrade
      ((Matrix.diagonal hAh.eigenvalues).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ I)) u₀ := by
    have hconj_lin : e.conj (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) =
        (Matrix.diagonal hAh.eigenvalues).toEuclideanLin := by
      ext x i
      have hmul := congr_arg (fun M : Matrix I I ℝ ↦ (M *ᵥ x.ofLp) i) hU_conj
      change ((U : Matrix I I ℝ).toEuclideanLin
        (A.toEuclideanLin ((star (U : Matrix I I ℝ)).toEuclideanLin x))).ofLp i =
        ((Matrix.diagonal hAh.eigenvalues).toEuclideanLin x).ofLp i
      rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp, toEuclideanLin_ofLp, toEuclideanLin_ofLp,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hmul
    rw [← hconj_lin, Module.End.krylovGrade_conj]; exact hv₀_grade
  rcases aci1_diagonal_any_converges hAh.eigenvalues hu₀_norm hu₀_grade with ⟨u_star, hu_lim⟩
  refine ⟨e.symm u_star, ?_⟩
  have heq : (fun k ↦ symAciV A 1 v₀ (2 * k)) =
      ⇑e.symm ∘ fun k ↦ symAciV (Matrix.diagonal hAh.eigenvalues) 1 u₀ (2 * k) :=
    funext fun k ↦ by
      simp only [Function.comp_apply]
      have hu := unitary_symAciV U A 1 v₀ (2 * k)
      have hu0 : (U : Matrix I I ℝ).toEuclideanLin v₀ = u₀ := rfl
      rw [hU_conj, hu0] at hu
      rw [← hu]
      exact (e.symm_apply_apply (symAciV A 1 v₀ (2 * k))).symm
  rw [heq]
  exact (LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap).continuousAt.tendsto.comp
    hu_lim

/-- Proof of the $\mathrm{ACI}(1)$ conjecture (`ACIConjectureFor A 1 v₀`) for every real
symmetric matrix $A = A^T$ with $d(A) \ge 2$ and unit initial vector $v_0$ with
$d(A, v_0) \ge 2$. -/
theorem aci1_symmetric_aciConjectureFor (A : Matrix I I ℝ) (hA : A.IsSymm)
    (hsd : 2 ≤ (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    ACIConjectureFor A 1 v₀ := by
  rw [aciConjectureFor_iff]
  have hfn : aciV A 1 v₀ = fun k ↦ symAciV A 1 v₀ (2 * k) :=
    funext fun k ↦ (symAciV_two_mul_eq_aciV A hA 1 v₀ k).symm
  rw [hfn]
  exact aci1_symmetric_converges A hA hsd hv₀_norm hv₀_grade

end ACIOneSymmetric

end Papers.arxiv_2209_14579
