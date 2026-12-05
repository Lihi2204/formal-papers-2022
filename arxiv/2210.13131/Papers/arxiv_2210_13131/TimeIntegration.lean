module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, Jonatan Werpers, David
   Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson, "Boundary and interface methods for energy
   stable finite difference discretizations of the dynamic beam equation", arXiv:2210.13131,
   https://arxiv.org/abs/2210.13131, DOI: https://doi.org/10.1016/j.jcp.2023.111907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Fourth-Order Time Integration, Spectral Bounds, and CFL Stability

Spectral analysis of $M$-self-adjoint negative-semidefinite semi-discrete matrices $D$
(satisfying $M \succ 0$, $(M D)^\top = M D$, and $-(M D) \succeq 0$), consistency and CFL stability
of the fourth-order explicit time-stepping scheme for $v_{tt} = D v$, modal Lyapunov energy
invariants, sharpness of the stability threshold $k^2 \rho(D) < 12$, and undivided-operator CFL
scaling.

## Main declarations

- **Weighted self-adjoint negative-semidefinite spectral theory**:
  `exists_congruence_diag_neg_of_posDef_mul`, `charpoly_eq_prod_of_posDef_mul`,
  `root_charpoly_nonpos_of_posDef_mul`, `complex_root_charpoly_real_nonpos_of_posDef_mul`,
  `eigenvector_nonpos_of_posDef_mul`.
- **Intrinsic spectral radius**:
  `sbpSpectralRadius`, `sbpSpectralRadius_def`, `sbpSpectralRadius_nonneg`,
  `norm_root_le_sbpSpectralRadius`, `sbpSpectralRadius_eq_sup`, `diag_le_sbpSpectralRadius`,
  `sbpSpectralRadius_smul`, `sbpSpectralRadius_pos_of_quad_pos`.
- **Fourth-order time integration and Taylor consistency**:
  `timeStep4thOrder`, `timeStep4thOrder_zero`, `timeStep4thOrder_one`,
  `timeStep4thOrder_succ_succ`, `timeStep4thOrder_add`,
  `timeStep4thOrder_first_step_taylor`, `timeStep4thOrder_step_taylor`.
- **Scalar modal amplification, Lyapunov invariant, and instability sharpness**:
  `timeStepCosFactor`, `timeStepCosFactor_def`, `neg_one_lt_timeStepCosFactor`,
  `abs_timeStepCosFactor_lt_one_iff`, `abs_timeStepCosFactor_le_one_iff`,
  `scalarModal_invariant`, `scalarModal_energy_bound`, `scalarModal_bounded_of_abs_lt_one`,
  `scalarModal_zero_mode`, `scalarModal_unstable_gt_twelve`, `scalarModal_secular_at_twelve`.
- **Vector CFL stability and undivided matrix scaling**:
  `timeStep4thOrder_modal_recurrence`, `timeStep4thOrder_cfl_bounded_of_isUnit`,
  `timeStep4thOrder_cfl_bounded_of_mem_range`, `timeStep4thOrder_cfl_split_bounded`,
  `undivided_cfl_iff`.

## Source correspondence

- `report.tex` (`arXiv:2210.13131v1`):
  Section `\label{sec: time_int}` (lines 631--657).
-/

@[expose] public section

namespace Papers.arxiv_2210_13131

open scoped Matrix

/-! ### $M$-Self-Adjoint Negative-Semidefinite Spectral Theorem & Spectral Radius -/

section SpectralTheory

private lemma inv_eq_transpose_mul_of_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} (hP : IsUnit P) (hPMP : Pᵀ * M * P = 1) : P⁻¹ = Pᵀ * M := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  calc
    P⁻¹ = (Pᵀ * M * P) * P⁻¹ := by rw [hPMP, Matrix.one_mul]
    _ = (Pᵀ * M) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * M := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]

/-- Simultaneous congruence diagonalization of an $M$-self-adjoint negative-semidefinite matrix:
given $M \succ 0$, $(M D)^\top = M D$, and $-(M D) \succeq 0$, there exist an invertible matrix $P$
and nonnegative entries $d_i \ge 0$ such that $P^\top M P = I$ and
$P^{-1} D P = \mathrm{diag}(-d)$. -/
theorem exists_congruence_diag_neg_of_posDef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ),
      IsUnit P ∧ Pᵀ * M * P = 1 ∧ P⁻¹ * D * P = Matrix.diagonal (-d) ∧ ∀ i, 0 ≤ d i := by
  obtain ⟨P, d', hP, hPMP, hPMDP⟩ := hM.exists_simultaneous_congruence_diag hSym
  have hneg_diag : Pᵀ * (-(M * D)) * P = Matrix.diagonal (-d') := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hPMDP]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hd_nonneg := (Matrix.posSemidef_iff_forall_nonneg_of_congruence_diag hP hneg_diag).mp hNeg
  refine ⟨P, -d', hP, hPMP, ?_, hd_nonneg⟩
  rw [inv_eq_transpose_mul_of_congr hP hPMP,
    show Pᵀ * M * D * P = Pᵀ * (M * D) * P by simp only [Matrix.mul_assoc], hPMDP, neg_neg]

/-- Characteristic polynomial factorization under similarity $P^{-1} D P = \mathrm{diag}(-d)$
with invertible $P$. -/
theorem charpoly_eq_prod_of_posDef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) :
    D.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (-d i)) := by
  obtain ⟨u, rfl⟩ := hP
  have hconj := (Matrix.charpoly_units_conj' u D).symm
  rwa [hDiag, Matrix.charpoly_diagonal] at hconj

/-- Every real root $\mu$ of the characteristic polynomial of $D$ is nonpositive and equals $-d_i$
for some coordinate $i$ when $P^{-1} D P = \mathrm{diag}(-d)$ with $P$ invertible and $d \ge 0$. -/
theorem root_charpoly_nonpos_of_posDef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (hd : ∀ i, 0 ≤ d i)
    {μ : ℝ} (hμ : D.charpoly.IsRoot μ) :
    μ ≤ 0 ∧ ∃ i, μ = -d i := by
  have heval : (∏ i : ι, (Polynomial.X - Polynomial.C (-d i))).eval μ = 0 := by
    rw [← charpoly_eq_prod_of_posDef_mul hP hDiag]; exact hμ.eq_zero
  rw [Polynomial.eval_prod] at heval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨hi ▸ neg_nonpos.mpr (hd i), i, hi⟩

/-- Every complex root $z \in \mathbb{C}$ of the characteristic polynomial of $D$ is real and
nonpositive, and equals $-d_i$ for some coordinate $i$. -/
theorem complex_root_charpoly_real_nonpos_of_posDef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (hd : ∀ i, 0 ≤ d i)
    {z : ℂ} (hz : (D.map Complex.ofReal).charpoly.IsRoot z) :
    z.im = 0 ∧ z.re ≤ 0 ∧ ∃ i, z = ((-d i : ℝ) : ℂ) := by
  have hpoly : (D.map Complex.ofReal).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C ((-d i : ℝ) : ℂ)) := by
    change (D.map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map, charpoly_eq_prod_of_posDef_mul hP hDiag, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  have heval : (∏ i : ι, (Polynomial.X - Polynomial.C ((-d i : ℝ) : ℂ))).eval z = 0 := by
    rw [← hpoly]; exact hz.eq_zero
  rw [Polynomial.eval_prod] at heval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨by rw [hi, Complex.ofReal_im], by rw [hi, Complex.ofReal_re]; exact neg_nonpos.mpr (hd i),
    i, hi⟩

/-- Every real eigenvalue $\mu$ of $D$ with nonzero eigenvector $v$ satisfies $\mu \le 0$ when
$M \succ 0$, $(M D)^\top = M D$, and $-(M D) \succeq 0$. -/
theorem eigenvector_nonpos_of_posDef_mul {ι : Type*} [Fintype ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) {v : ι → ℝ} {μ : ℝ} (hv : v ≠ 0)
    (heig : D *ᵥ v = μ • v) : μ ≤ 0 := by
  classical
  obtain ⟨P, d, hP, _, hDiag, hd⟩ := exists_congruence_diag_neg_of_posDef_mul hM hSym hNeg
  have hmul : (Matrix.scalar ι μ - D) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply]
    have hi := congr_fun heig i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; ring
  have hdet : (Matrix.scalar ι μ - D).det = 0 := by
    by_contra hne; exact hv (Matrix.eq_zero_of_mulVec_eq_zero hne hmul)
  have hroot : D.charpoly.IsRoot μ := by rw [Polynomial.IsRoot, Matrix.eval_charpoly]; exact hdet
  exact (root_charpoly_nonpos_of_posDef_mul hP hDiag hd hroot).1

/-- Intrinsic spectral radius $\rho(D) = \sup \{ \|z\| : \det(z I - D) = 0,\, z \in \mathbb{C} \}$
of a real square matrix $D$. -/
noncomputable def sbpSpectralRadius {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) : ℝ := by
  classical
  exact sSup { r : ℝ | ∃ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ }

theorem sbpSpectralRadius_def {ι : Type*} [Fintype ι] [inst : DecidableEq ι]
    (D : Matrix ι ι ℝ) :
    sbpSpectralRadius D =
      sSup { r : ℝ | ∃ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ } := by
  have hinst : inst = Classical.decEq ι := Subsingleton.elim _ _
  subst hinst; rfl

private lemma rootNormSet_eq_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) :
    { r : ℝ | ∃ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ } =
      (((D.map Complex.ofReal).charpoly.roots.toFinset.image (fun z : ℂ ↦ ‖z‖) : Finset ℝ) :
        Set ℝ) := by
  have hne : (D.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  ext r
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset,
    Polynomial.mem_roots hne]
  exact ⟨fun ⟨z, hz, hr⟩ ↦ ⟨z, hz, hr.symm⟩, fun ⟨z, hz, hr⟩ ↦ ⟨z, hz, hr.symm⟩⟩

private lemma bddAbove_rootNormSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) :
    BddAbove { r : ℝ | ∃ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ } := by
  rw [rootNormSet_eq_finset]; exact Finset.bddAbove _

/-- Nonnegativity of `sbpSpectralRadius D`. -/
theorem sbpSpectralRadius_nonneg {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    0 ≤ sbpSpectralRadius D := by
  classical
  rw [sbpSpectralRadius_def]
  exact Real.sSup_nonneg fun r ⟨z, _, hr⟩ ↦ hr ▸ norm_nonneg z

/-- Every complex characteristic root $z$ of $D$ satisfies $\|z\| \le \rho(D)$. -/
theorem norm_root_le_sbpSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {z : ℂ} (hz : (D.map Complex.ofReal).charpoly.IsRoot z) :
    ‖z‖ ≤ sbpSpectralRadius D := by
  rw [sbpSpectralRadius_def]
  exact le_csSup (bddAbove_rootNormSet D) ⟨z, hz, rfl⟩

private lemma neg_diag_isRoot_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (i : ι) :
    (D.map Complex.ofReal).charpoly.IsRoot ((-d i : ℝ) : ℂ) := by
  change (D.map Complex.ofRealHom).charpoly.IsRoot ((-d i : ℝ) : ℂ)
  rw [Polynomial.IsRoot, Matrix.charpoly_map, charpoly_eq_prod_of_posDef_mul hP hDiag,
    Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact sub_self _

/-- Each generalized eigenvalue magnitude $d_i$ satisfies $0 \le d_i \le \rho(D)$. -/
theorem diag_le_sbpSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (hd : ∀ i, 0 ≤ d i) (i : ι) :
    0 ≤ d i ∧ d i ≤ sbpSpectralRadius D := by
  refine ⟨hd i, ?_⟩
  have hle := norm_root_le_sbpSpectralRadius (neg_diag_isRoot_complex hP hDiag i)
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hd i)] at hle

/-- Under diagonalization $P^{-1} D P = \mathrm{diag}(-d)$ with $d \ge 0$ on a nonempty finite
index type, $\rho(D) = \max_i d_i$. -/
theorem sbpSpectralRadius_eq_sup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (hd : ∀ i, 0 ≤ d i) :
    sbpSpectralRadius D = Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ (diag_le_sbpSpectralRadius hP hDiag hd i).2)
  classical
  rw [sbpSpectralRadius_def]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne :
      { r : ℝ | ∃ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ }.Nonempty :=
    ⟨‖((-d i₀ : ℝ) : ℂ)‖, (-d i₀ : ℝ), neg_diag_isRoot_complex hP hDiag i₀, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨z, hz, rfl⟩
  obtain ⟨_, _, i, rfl⟩ := complex_root_charpoly_real_nonpos_of_posDef_mul hP hDiag hd hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hd i)]
  exact Finset.le_sup' d (Finset.mem_univ i)

/-- Positive homogeneity $\rho(c D) = c \rho(D)$ for $c \ge 0$. -/
theorem sbpSpectralRadius_smul {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    sbpSpectralRadius (c • D) = c * sbpSpectralRadius D := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have heq : c • D = D := Subsingleton.elim _ _
    rw [sbpSpectralRadius_def, sbpSpectralRadius_def, heq]
    have hset :
        { r : ℝ | ∃ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ } = ∅ := by
      ext r; simp [Matrix.charpoly_isEmpty, Polynomial.IsRoot]
    rw [hset, Real.sSup_empty, mul_zero]
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul, zero_mul, sbpSpectralRadius_def]
      have hset :
          { r : ℝ | ∃ z : ℂ, (((0 : Matrix ι ι ℝ).map Complex.ofReal)).charpoly.IsRoot z ∧
              r = ‖z‖ } = {0} := by
        have hzero : (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 := by ext i j; simp
        rw [hzero, Matrix.charpoly_zero]
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Polynomial.IsRoot.def,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact ⟨fun ⟨z, hz, hr⟩ ↦ by simp [hr, eq_zero_of_pow_eq_zero hz],
          fun hr ↦ ⟨0, zero_pow Fintype.card_ne_zero, by simp [hr]⟩⟩
      rw [hset, csSup_singleton]
    · rw [sbpSpectralRadius_def, sbpSpectralRadius_def]
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hroot_iff : ∀ z : ℂ,
          ((c • D).map Complex.ofReal).charpoly.IsRoot z ↔
            (D.map Complex.ofReal).charpoly.IsRoot (z / (c : ℂ)) := by
        intro z
        rw [Polynomial.IsRoot, Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.eval_charpoly]
        have hmat :
            Matrix.scalar ι z - (c • D).map Complex.ofReal =
              (c : ℂ) • (Matrix.scalar ι (z / (c : ℂ)) - D.map Complex.ofReal) := by
          ext i j
          by_cases hij : i = j
          · simp [hij, mul_sub, mul_div_cancel₀ _ hc_ne]
          · simp [hij]
        rw [hmat, Matrix.det_smul]; simp [pow_ne_zero _ hc_ne]
      have hset_eq :
          { r : ℝ | ∃ z : ℂ, ((c • D).map Complex.ofReal).charpoly.IsRoot z ∧ r = ‖z‖ } =
            (fun s ↦ c * s) ''
              { s : ℝ | ∃ w : ℂ, (D.map Complex.ofReal).charpoly.IsRoot w ∧ s = ‖w‖ } := by
        ext r
        refine ⟨fun ⟨z, hz, hr⟩ ↦ ⟨‖z / (c : ℂ)‖, ⟨z / (c : ℂ), (hroot_iff z).mp hz, rfl⟩, ?_⟩,
          fun ⟨s, ⟨w, hw, hs⟩, hr⟩ ↦ ⟨(c : ℂ) * w, (hroot_iff ((c : ℂ) * w)).mpr ?_, ?_⟩⟩
        · dsimp only
          rw [hr, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
            mul_div_cancel₀ _ hc_pos.ne']
        · rwa [mul_div_cancel_left₀ _ hc_ne]
        · rw [← hr, hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hdeg : 0 < (D.map Complex.ofReal).charpoly.degree := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
          Matrix.charpoly_natDegree_eq_dim]
        exact Nat.cast_pos.mpr Fintype.card_pos
      obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root _ hdeg.ne'
      have hne₂ :
          { s : ℝ | ∃ w : ℂ, (D.map Complex.ofReal).charpoly.IsRoot w ∧ s = ‖w‖ }.Nonempty :=
        ⟨‖w₀‖, w₀, hw₀, rfl⟩
      have hne₁ :
          { r : ℝ | ∃ z : ℂ, ((c • D).map Complex.ofReal).charpoly.IsRoot z ∧
              r = ‖z‖ }.Nonempty := by rw [hset_eq]; exact hne₂.image _
      refine le_antisymm ?_ ?_
      · refine csSup_le hne₁ ?_
        rw [hset_eq]; rintro r ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_rootNormSet D) hs) hc_pos.le
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le hne₂ fun s hs ↦ (le_div_iff₀' hc_pos).mpr ?_
        exact le_csSup (bddAbove_rootNormSet (c • D)) (by rw [hset_eq]; exact ⟨s, hs, rfl⟩)

/-- Strict positivity $\rho(D) > 0$ when $M \succ 0$, $(M D)^\top = M D$, $-(M D) \succeq 0$, and
$-(M D)$ has strictly positive quadratic form on at least one vector $u$. -/
theorem sbpSpectralRadius_pos_of_quad_pos {ι : Type*} [Fintype ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) {u : ι → ℝ} (hu : 0 < dotProduct u ((-(M * D)) *ᵥ u)) :
    0 < sbpSpectralRadius D := by
  classical
  obtain ⟨P, d, hP, _, hDiag, hd⟩ := exists_congruence_diag_neg_of_posDef_mul hM hSym hNeg
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hex : ∃ i : ι, 0 < d i := by
    by_contra hnone
    push Not at hnone
    have hd0 : -d = 0 := funext fun i ↦ by simp [le_antisymm (hnone i) (hd i)]
    have hD0 : D = 0 := by
      calc
        D = (P * P⁻¹) * D * (P * P⁻¹) := by
          rw [Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul, Matrix.mul_one]
        _ = P * (P⁻¹ * D * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hDiag, hd0]
    rw [hD0, Matrix.mul_zero, neg_zero, Matrix.zero_mulVec, dotProduct_zero] at hu
    exact lt_irrefl 0 hu
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le hi (diag_le_sbpSpectralRadius hP hDiag hd i).2

end SpectralTheory

/-! ### Fourth-Order Time Integration Scheme and Taylor Consistency -/

section TimeStepScheme

/-- Fourth-order explicit time-stepping sequence for $v_{tt} = D v$ with initial data
$v^{(0)} = f_1$, $v_t(0) = f_2$, and temporal step size $k$:
$v^{(1)} = (I + \frac{k^2}{2} D) f_1 + k (I + \frac{k^2}{6} D) f_2$,
$v^{(n+2)} = (2 I + k^2 D + \frac{k^4}{12} D^2) v^{(n+1)} - v^{(n)}$. -/
noncomputable def timeStep4thOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (k : ℝ) (f₁ f₂ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => f₁
  | 1 => (1 + (k ^ 2 / 2) • D) *ᵥ f₁ + k • ((1 + (k ^ 2 / 6) • D) *ᵥ f₂)
  | n + 2 =>
    (2 • (1 : Matrix ι ι ℝ) + k ^ 2 • D + (k ^ 4 / 12) • (D * D)) *ᵥ
      timeStep4thOrder D k f₁ f₂ (n + 1) -
      timeStep4thOrder D k f₁ f₂ n

@[simp, grind =]
theorem timeStep4thOrder_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (k : ℝ) (f₁ f₂ : ι → ℝ) :
    timeStep4thOrder D k f₁ f₂ 0 = f₁ := rfl

@[simp, grind =]
theorem timeStep4thOrder_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (k : ℝ) (f₁ f₂ : ι → ℝ) :
    timeStep4thOrder D k f₁ f₂ 1 =
      (1 + (k ^ 2 / 2) • D) *ᵥ f₁ + k • ((1 + (k ^ 2 / 6) • D) *ᵥ f₂) := rfl

@[simp, grind =]
theorem timeStep4thOrder_succ_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (k : ℝ) (f₁ f₂ : ι → ℝ) (n : ℕ) :
    timeStep4thOrder D k f₁ f₂ (n + 2) =
      (2 • (1 : Matrix ι ι ℝ) + k ^ 2 • D + (k ^ 4 / 12) • (D * D)) *ᵥ
        timeStep4thOrder D k f₁ f₂ (n + 1) -
        timeStep4thOrder D k f₁ f₂ n := rfl

/-- Linearity of `timeStep4thOrder` in the initial data `(f₁, f₂)`. -/
theorem timeStep4thOrder_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (k : ℝ) (f₁ g₁ f₂ g₂ : ι → ℝ) (n : ℕ) :
    timeStep4thOrder D k (f₁ + g₁) (f₂ + g₂) n =
      timeStep4thOrder D k f₁ f₂ n + timeStep4thOrder D k g₁ g₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rfl
    · change timeStep4thOrder D k (f₁ + g₁) (f₂ + g₂) 1 =
        timeStep4thOrder D k f₁ f₂ 1 + timeStep4thOrder D k g₁ g₂ 1
      simp only [timeStep4thOrder_one, Matrix.mulVec_add, smul_add]; abel
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      simp only [timeStep4thOrder_succ_succ, ih1, ih0, Matrix.mulVec_add]; abel

private noncomputable def mulVecCLM {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  D.mulVecLin.toContinuousLinearMap

private lemma deriv_mulVec {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} {t : ℝ}
    (hy : DifferentiableAt ℝ y t) :
    deriv (fun s ↦ D *ᵥ y s) t = D *ᵥ deriv y t := by
  change deriv (mulVecCLM D ∘ y) t = mulVecCLM D (deriv y t)
  rw [fderiv_comp_deriv t (mulVecCLM D).differentiableAt hy, ContinuousLinearMap.fderiv]

private lemma iteratedDeriv_three_of_ode {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    {y : ℝ → ι → ℝ} (hy : ContDiff ℝ 3 y) (hode : ∀ t, iteratedDeriv 2 y t = D *ᵥ y t)
    (t : ℝ) : iteratedDeriv 3 y t = D *ᵥ deriv y t := by
  have hdiff : DifferentiableAt ℝ y t := (hy.differentiable (by norm_num)).differentiableAt
  rw [iteratedDeriv_succ, show iteratedDeriv 2 y = fun s ↦ D *ᵥ y s from funext hode,
    deriv_mulVec D hdiff]

private lemma iteratedDeriv_four_of_ode {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    {y : ℝ → ι → ℝ} (hy : ContDiff ℝ 4 y) (hode : ∀ t, iteratedDeriv 2 y t = D *ᵥ y t)
    (t : ℝ) : iteratedDeriv 4 y t = (D * D) *ᵥ y t := by
  have hy3 : ContDiff ℝ 3 y := hy.of_le (by norm_num)
  have hdiff1 : DifferentiableAt ℝ (deriv y) t := by
    have hcont : ContDiff ℝ 3 (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
    exact (hcont.differentiable (by norm_num)).differentiableAt
  have h2 : deriv (deriv y) t = D *ᵥ y t := by
    rw [← iteratedDeriv_one (f := y), ← iteratedDeriv_succ, hode t]
  rw [iteratedDeriv_succ,
    show iteratedDeriv 3 y = fun s ↦ D *ᵥ deriv y s from
      funext (iteratedDeriv_three_of_ode D hy3 hode),
    deriv_mulVec D hdiff1, h2, Matrix.mulVec_mulVec]

private lemma compact_norm_bound {ι : Type*} [Fintype ι] {f : ℝ → ι → ℝ} (hf : Continuous f)
    (a b : ℝ) : ∃ C ≥ 0, ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ C := by
  rcases lt_or_ge b a with hlt | hle
  · exact ⟨0, le_rfl, fun s hs ↦ False.elim (by linarith [hs.1, hs.2])⟩
  · obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hle⟩
      hf.norm.continuousOn
    exact ⟨‖f s₀‖, norm_nonneg _, fun s hs ↦ hs₀ hs⟩

private lemma taylorWithinEval_three_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} (hy : ContDiff ℝ 4 y)
    (hode : ∀ t, iteratedDeriv 2 y t = D *ᵥ y t) {T : ℝ} (hT : 0 < T) (k : ℝ) :
    taylorWithinEval y 3 (Set.Icc 0 T) 0 k = timeStep4thOrder D k (y 0) (deriv y 0) 1 := by
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
  have hid : ∀ j ≤ 3, iteratedDerivWithin j y (Set.Icc 0 T) 0 = iteratedDeriv j y 0 := fun j hj ↦
    iteratedDerivWithin_eq_iteratedDeriv hud
      (hy.contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 4))) h0
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega),
    iteratedDeriv_zero, iteratedDeriv_one, hode 0,
    iteratedDeriv_three_of_ode D (hy.of_le (by norm_num)) hode 0]
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial_succ]
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial_succ]
  ext i
  simp only [Nat.factorial_zero, Nat.factorial_one, hf2, hf3, Nat.cast_one, inv_one, pow_zero,
    mul_one, pow_one, timeStep4thOrder_one, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fourth-order local truncation error of the first step `timeStep4thOrder D k (y 0) (deriv y 0) 1`
for a $C^4$ solution of $y''(t) = D y(t)$. -/
theorem timeStep4thOrder_first_step_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} (hy : ContDiff ℝ 4 y)
    (hode : ∀ t, iteratedDeriv 2 y t = D *ᵥ y t) (T : ℝ) :
    ∃ C ≥ 0, ∀ k ∈ Set.Icc (-T) T,
      ‖y k - timeStep4thOrder D k (y 0) (deriv y 0) 1‖ ≤ C * |k| ^ 4 := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by linarith [hk.1, hk.2]
    subst hk0; simp [timeStep4thOrder_one]
  · obtain ⟨C₀, hC₀_nn, hC₀⟩ := compact_norm_bound (hy.continuous_iteratedDeriv' 4) (-T) T
    refine ⟨C₀ / (Nat.factorial 3 : ℝ), div_nonneg hC₀_nn (by positivity), fun k hk ↦ ?_⟩
    have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
    rcases le_or_gt 0 k with hk_nonneg | hk_neg
    · have hbound : ∀ s ∈ Set.Icc 0 T, ‖iteratedDerivWithin 4 y (Set.Icc 0 T) s‖ ≤ C₀ :=
        fun s hs ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv hud (hy.contDiffAt.of_le le_rfl) hs]
          exact hC₀ s ⟨by linarith [hs.1], hs.2⟩
      have htay := taylor_mean_remainder_bound (n := 3) hy.contDiffOn
        ⟨hk_nonneg, hk.2⟩ hbound
      rw [taylorWithinEval_three_zero D hy hode hT k, sub_zero] at htay
      rw [abs_of_nonneg hk_nonneg]; exact htay.trans_eq (by ring)
    · let z : ℝ → ι → ℝ := fun s ↦ y (-s)
      have hz_cd : ContDiff ℝ 4 z := hy.comp contDiff_neg
      have hz_ode : ∀ s, iteratedDeriv 2 z s = D *ᵥ z s := fun s ↦ by
        simpa [z, hode (-s)] using iteratedDeriv_comp_neg 2 y s
      have hz_deriv0 : deriv z 0 = -deriv y 0 := by
        simpa [z] using iteratedDeriv_comp_neg 1 y 0
      have hz_step : timeStep4thOrder D (-k) (z 0) (deriv z 0) 1 =
          timeStep4thOrder D k (y 0) (deriv y 0) 1 := by
        simp only [timeStep4thOrder_one, z, neg_zero, hz_deriv0, neg_sq, Matrix.mulVec_neg,
          smul_neg, neg_smul, neg_neg]
      have hbound : ∀ s ∈ Set.Icc 0 T, ‖iteratedDerivWithin 4 z (Set.Icc 0 T) s‖ ≤ C₀ :=
        fun s hs ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv hud (hz_cd.contDiffAt.of_le le_rfl) hs]
          have h := iteratedDeriv_comp_neg 4 y s
          rw [show ((-1 : ℝ) ^ 4) = 1 by norm_num, one_smul] at h
          exact h ▸ hC₀ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have htay := taylor_mean_remainder_bound (n := 3) hz_cd.contDiffOn (x := -k)
        ⟨by linarith, by linarith [hk.1]⟩ hbound
      rw [taylorWithinEval_three_zero D hz_cd hz_ode hT (-k), hz_step] at htay
      simp only [z, neg_neg, sub_zero] at htay
      rw [abs_of_neg hk_neg]; exact htay.trans_eq (by ring)

private lemma taylorWithinEval_five_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} (hy : ContDiff ℝ 6 y)
    (hode : ∀ t, iteratedDeriv 2 y t = D *ᵥ y t) {t T : ℝ} (hT : 0 < T) (k : ℝ) :
    taylorWithinEval (fun s ↦ y (t + s) + y (t - s)) 5 (Set.Icc 0 T) 0 k =
      (2 • (1 : Matrix ι ι ℝ) + k ^ 2 • D + (k ^ 4 / 12) • (D * D)) *ᵥ y t := by
  let g : ℝ → ι → ℝ := fun s ↦ y (t + s) + y (t - s)
  have hg1 : ContDiff ℝ 6 (fun s ↦ y (t + s)) := hy.comp (contDiff_const.add contDiff_id)
  have hg2 : ContDiff ℝ 6 (fun s ↦ y (t - s)) := hy.comp (contDiff_const.sub contDiff_id)
  have hg : ContDiff ℝ 6 g := hg1.add hg2
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
  have hid : ∀ j ≤ 5, iteratedDerivWithin j g (Set.Icc 0 T) 0 = iteratedDeriv j g 0 := fun j hj ↦
    iteratedDerivWithin_eq_iteratedDeriv hud
      (hg.contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 6))) h0
  have hval : ∀ j ≤ 5, iteratedDeriv j g 0 = (1 + (-1 : ℝ) ^ j) • iteratedDeriv j y t := by
    intro j hj
    have hj1 : ContDiffAt ℝ j (fun s ↦ y (t + s)) 0 :=
      hg1.contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 6))
    have hj2 : ContDiffAt ℝ j (fun s ↦ y (t - s)) 0 :=
      hg2.contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 6))
    rw [show g = (fun s ↦ y (t + s)) + (fun s ↦ y (t - s)) from rfl,
      iteratedDeriv_add hj1 hj2, congrFun (iteratedDeriv_comp_const_add j y t) 0,
      congrFun (iteratedDeriv_comp_const_sub j y t) 0, add_zero, sub_zero, add_smul, one_smul]
  have hg0 : iteratedDeriv 0 g 0 = (2 : ℝ) • y t := by
    rw [hval 0 (by omega), iteratedDeriv_zero]; norm_num
  have hg1_0 : iteratedDeriv 1 g 0 = 0 := by rw [hval 1 (by omega)]; norm_num
  have hg2_0 : iteratedDeriv 2 g 0 = (2 : ℝ) • (D *ᵥ y t) := by
    rw [hval 2 (by omega), hode t]; norm_num
  have hg3_0 : iteratedDeriv 3 g 0 = 0 := by rw [hval 3 (by omega)]; norm_num
  have hg4_0 : iteratedDeriv 4 g 0 = (2 : ℝ) • ((D * D) *ᵥ y t) := by
    rw [hval 4 (by omega), iteratedDeriv_four_of_ode D (hy.of_le (by norm_num)) hode t]; norm_num
  have hg5_0 : iteratedDeriv 5 g 0 = 0 := by rw [hval 5 (by omega)]; norm_num
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial_succ]
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial_succ]
  rw [taylor_within_apply]
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega),
    hid 4 (by omega), hid 5 (by omega), hg0, hg1_0, hg2_0, hg3_0, hg4_0, hg5_0,
    show (2 : ℕ) • (1 : Matrix ι ι ℝ) = 1 + 1 by rw [two_smul]]
  ext i
  simp only [Nat.factorial_zero, hf2, hf4, Nat.cast_one, inv_one, pow_zero, mul_one,
    sub_zero, smul_zero, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- Sixth-order local truncation error of the three-level stencil
$y(t + k) + y(t - k) - (2 I + k^2 D + \frac{k^4}{12} D^2) y(t)$ for a $C^6$ solution of
$y''(t) = D y(t)$. -/
theorem timeStep4thOrder_step_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} (hy : ContDiff ℝ 6 y)
    (hode : ∀ t, iteratedDeriv 2 y t = D *ᵥ y t) (t T : ℝ) :
    ∃ C ≥ 0, ∀ k ∈ Set.Icc (-T) T,
      ‖y (t + k) + y (t - k) -
          (2 • (1 : Matrix ι ι ℝ) + k ^ 2 • D + (k ^ 4 / 12) • (D * D)) *ᵥ y t‖ ≤
        C * |k| ^ 6 := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by linarith [hk.1, hk.2]
    subst hk0
    simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, zero_div, Matrix.smul_mulVec, Matrix.one_mulVec, abs_zero, mul_zero, add_zero]
    rw [show y t + y t - (2 : ℕ) • y t = 0 by rw [two_smul, sub_self], norm_zero]
  · let g : ℝ → ι → ℝ := fun s ↦ y (t + s) + y (t - s)
    have hg : ContDiff ℝ 6 g :=
      (hy.comp (contDiff_const.add contDiff_id)).add (hy.comp (contDiff_const.sub contDiff_id))
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := compact_norm_bound (hg.continuous_iteratedDeriv' 6) 0 T
    refine ⟨C₀ / (Nat.factorial 5 : ℝ), div_nonneg hC₀_nn (by positivity), fun k hk ↦ ?_⟩
    have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
    have hbound : ∀ s ∈ Set.Icc 0 T, ‖iteratedDerivWithin 6 g (Set.Icc 0 T) s‖ ≤ C₀ :=
      fun s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv hud (hg.contDiffAt.of_le le_rfl) hs]
        exact hC₀ s hs
    rcases le_or_gt 0 k with hk_nonneg | hk_neg
    · have htay := taylor_mean_remainder_bound (n := 5) hg.contDiffOn
        ⟨hk_nonneg, hk.2⟩ hbound
      rw [taylorWithinEval_five_symm D hy hode hT k, sub_zero] at htay
      rw [abs_of_nonneg hk_nonneg]; exact htay.trans_eq (by ring)
    · have htay := taylor_mean_remainder_bound (n := 5) hg.contDiffOn (x := -k)
        ⟨by linarith, by linarith [hk.1]⟩ hbound
      rw [taylorWithinEval_five_symm D hy hode hT (-k), sub_zero] at htay
      have heven : g (-k) = y (t + k) + y (t - k) := by
        simp only [g, sub_eq_add_neg, neg_neg, add_comm]
      rw [heven, neg_sq k, show (-k) ^ 4 = k ^ 4 by ring] at htay
      rw [abs_of_neg hk_neg]; exact htay.trans_eq (by ring)

end TimeStepScheme

/-! ### Scalar Modal Amplification, Lyapunov Invariant, and Instability Sharpness -/

section ScalarModal

/-- Scalar amplification cosine factor $c(z) = 1 - \frac{z}{2} + \frac{z^2}{24}$ appearing in the
three-level fourth-order recurrence $y_{n+2} = 2 c(z) y_{n+1} - y_n$ with $z = k^2 d_i$. -/
noncomputable def timeStepCosFactor (z : ℝ) : ℝ := 1 - z / 2 + z ^ 2 / 24

theorem timeStepCosFactor_def (z : ℝ) :
    timeStepCosFactor z = 1 - z / 2 + z ^ 2 / 24 := rfl

@[simp, grind =]
theorem timeStepCosFactor_zero : timeStepCosFactor 0 = 1 := by
  norm_num [timeStepCosFactor_def]

@[simp, grind =]
theorem timeStepCosFactor_twelve : timeStepCosFactor 12 = 1 := by
  norm_num [timeStepCosFactor_def]

/-- Uniform strict lower bound $-1 < 1 - \frac{z}{2} + \frac{z^2}{24}$ for all
$z \in \mathbb{R}$. -/
theorem neg_one_lt_timeStepCosFactor (z : ℝ) : -1 < timeStepCosFactor z := by
  rw [timeStepCosFactor_def]; nlinarith [sq_nonneg (z - 6)]

/-- Strict stability characterization $|c(z)| < 1 \iff z < 12$ for $z > 0$. -/
theorem abs_timeStepCosFactor_lt_one_iff {z : ℝ} (hz : 0 < z) :
    |timeStepCosFactor z| < 1 ↔ z < 12 := by
  rw [abs_lt, timeStepCosFactor_def]
  exact ⟨fun ⟨_, hlt⟩ ↦ by nlinarith,
    fun hz12 ↦ ⟨by nlinarith [sq_nonneg (z - 6)], by nlinarith⟩⟩

/-- Nonstrict stability characterization $|c(z)| \le 1 \iff z \le 12$ for $z \ge 0$. -/
theorem abs_timeStepCosFactor_le_one_iff {z : ℝ} (hz : 0 ≤ z) :
    |timeStepCosFactor z| ≤ 1 ↔ z ≤ 12 := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · rw [abs_le, timeStepCosFactor_def]
    exact ⟨fun ⟨_, hle⟩ ↦ by nlinarith,
      fun hz12 ↦ ⟨by nlinarith [sq_nonneg (z - 6)], by nlinarith⟩⟩

/-- Exact discrete Lyapunov invariant $y_{n+1}^2 - 2 c y_{n+1} y_n + y_n^2$ for any sequence
satisfying $y_{n+2} = 2 c y_{n+1} - y_n$. -/
theorem scalarModal_invariant {y : ℕ → ℝ} {c : ℝ}
    (hrec : ∀ n, y (n + 2) = 2 * c * y (n + 1) - y n) (n : ℕ) :
    y (n + 1) ^ 2 - 2 * c * y (n + 1) * y n + y n ^ 2 =
      y 1 ^ 2 - 2 * c * y 1 * y 0 + y 0 ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, hrec n]; ring

/-- Coercive energy bound $(1 - |c|)(y_n^2 + y_{n+1}^2) \le y_1^2 - 2 c y_1 y_0 + y_0^2$ from the
discrete Lyapunov invariant. -/
theorem scalarModal_energy_bound {y : ℕ → ℝ} {c : ℝ}
    (hrec : ∀ n, y (n + 2) = 2 * c * y (n + 1) - y n) (n : ℕ) :
    (1 - |c|) * (y n ^ 2 + y (n + 1) ^ 2) ≤ y 1 ^ 2 - 2 * c * y 1 * y 0 + y 0 ^ 2 := by
  rw [← scalarModal_invariant hrec n]
  have hcross : -(|c| * (y n ^ 2 + y (n + 1) ^ 2)) ≤ -(2 * c * y (n + 1) * y n) := by
    have h1 : 2 * c * y (n + 1) * y n ≤ |2 * c * y (n + 1) * y n| := le_abs_self _
    have h2 : |2 * c * y (n + 1) * y n| = |c| * (2 * |y (n + 1)| * |y n|) := by
      simp only [abs_mul, Nat.abs_ofNat]; ring
    have h3 : 2 * |y (n + 1)| * |y n| ≤ y n ^ 2 + y (n + 1) ^ 2 := by
      nlinarith [sq_nonneg (|y (n + 1)| - |y n|), sq_abs (y n), sq_abs (y (n + 1))]
    nlinarith [abs_nonneg c]
  linarith

/-- Uniform boundedness of a scalar sequence solving $y_{n+2} = 2 c y_{n+1} - y_n$ when
$|c| < 1$. -/
theorem scalarModal_bounded_of_abs_lt_one {y : ℕ → ℝ} {c : ℝ} (hc : |c| < 1)
    (hrec : ∀ n, y (n + 2) = 2 * c * y (n + 1) - y n) :
    ∃ B ≥ 0, ∀ n : ℕ, |y n| ≤ B := by
  let E₀ : ℝ := y 1 ^ 2 - 2 * c * y 1 * y 0 + y 0 ^ 2
  have hpos : 0 < 1 - |c| := sub_pos.mpr hc
  refine ⟨Real.sqrt (E₀ / (1 - |c|)), Real.sqrt_nonneg _, fun n ↦ ?_⟩
  have hsq : y n ^ 2 ≤ E₀ / (1 - |c|) := by
    have h1 : (1 - |c|) * y n ^ 2 ≤ (1 - |c|) * (y n ^ 2 + y (n + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hpos.le
    exact (le_div_iff₀' hpos).mpr (h1.trans (scalarModal_energy_bound hrec n))
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- Exact linear rigid-body formula $y_n = y_0 + n (y_1 - y_0)$ at the zero mode $c = 1$. -/
theorem scalarModal_zero_mode {y : ℕ → ℝ}
    (hrec : ∀ n, y (n + 2) = 2 * y (n + 1) - y n) (n : ℕ) :
    y n = y 0 + (n : ℝ) * (y 1 - y 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [hrec n, ih (n + 1) (by omega), ih n (by omega)]; push_cast; ring

/-- Sharp exponential instability for $z > 12$: $c(z) > 1$ and the dominant characteristic root
$r = c(z) + \sqrt{c(z)^2 - 1} > 1$ generates an exponentially diverging solution $y_n = r^n$. -/
theorem scalarModal_unstable_gt_twelve {z : ℝ} (hz : 12 < z) :
    1 < timeStepCosFactor z ∧
      let r : ℝ := timeStepCosFactor z + Real.sqrt (timeStepCosFactor z ^ 2 - 1)
      1 < r ∧
        (∀ n : ℕ, r ^ (n + 2) = 2 * timeStepCosFactor z * r ^ (n + 1) - r ^ n) ∧
        Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop Filter.atTop := by
  have hc : 1 < timeStepCosFactor z := by rw [timeStepCosFactor_def]; nlinarith
  refine ⟨hc, ?_⟩
  dsimp only
  let c : ℝ := timeStepCosFactor z
  let r : ℝ := c + Real.sqrt (c ^ 2 - 1)
  have hdisc : 0 ≤ c ^ 2 - 1 := by nlinarith
  have hr_gt : 1 < r := by linarith [Real.sqrt_nonneg (c ^ 2 - 1)]
  have hr_sq : r ^ 2 = 2 * c * r - 1 := by
    have hsq := Real.sq_sqrt hdisc
    dsimp only [r]
    linarith [show (c + Real.sqrt (c ^ 2 - 1)) ^ 2 =
      c ^ 2 + 2 * c * Real.sqrt (c ^ 2 - 1) + Real.sqrt (c ^ 2 - 1) ^ 2 by ring]
  refine ⟨hr_gt, fun n ↦ ?_, tendsto_pow_atTop_atTop_of_one_lt hr_gt⟩
  calc
    r ^ (n + 2) = r ^ 2 * r ^ n := by ring
    _ = (2 * c * r - 1) * r ^ n := by rw [hr_sq]
    _ = 2 * c * r ^ (n + 1) - r ^ n := by ring

/-- Secular linear divergence at the stability boundary $z = 12$: $c(12) = 1$ and $y_n = n$
solves the recurrence while tending to $+\infty$. -/
theorem scalarModal_secular_at_twelve :
    timeStepCosFactor 12 = 1 ∧
      (∀ n : ℕ, ((n + 2 : ℕ) : ℝ) = 2 * timeStepCosFactor 12 * ((n + 1 : ℕ) : ℝ) - (n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
  ⟨timeStepCosFactor_twelve, fun n ↦ by rw [timeStepCosFactor_twelve]; push_cast; ring,
    tendsto_natCast_atTop_atTop⟩

end ScalarModal

/-! ### Full Vector CFL Stability and Undivided Matrix Scaling -/

section VectorCflStability

private lemma inv_mul_mulVec_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (v : ι → ℝ) :
    P⁻¹ *ᵥ (D *ᵥ v) = Matrix.diagonal (-d) *ᵥ (P⁻¹ *ᵥ v) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  calc
    P⁻¹ *ᵥ (D *ᵥ v) = (P⁻¹ * D) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = ((P⁻¹ * D) * (P * P⁻¹)) *ᵥ v := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
    _ = ((P⁻¹ * D * P) * P⁻¹) *ᵥ v := by simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (-d) * P⁻¹) *ᵥ v := by rw [hDiag]
    _ = Matrix.diagonal (-d) *ᵥ (P⁻¹ *ᵥ v) := by rw [← Matrix.mulVec_mulVec]

private lemma inv_mul_sq_mulVec_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (v : ι → ℝ) :
    P⁻¹ *ᵥ ((D * D) *ᵥ v) = Matrix.diagonal (fun i ↦ d i ^ 2) *ᵥ (P⁻¹ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, inv_mul_mulVec_diag hP hDiag, inv_mul_mulVec_diag hP hDiag,
    Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; simp [sq]

/-- Modal coordinate reduction: conjugating `timeStep4thOrder D k f₁ f₂ n` by $P^{-1}$ yields
independent scalar three-level modal recurrences with cosine factor $c(k^2 d_i)$. -/
theorem timeStep4thOrder_modal_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (k : ℝ) (f₁ f₂ : ι → ℝ) (i : ι) (n : ℕ) :
    (P⁻¹ *ᵥ timeStep4thOrder D k f₁ f₂ (n + 2)) i =
      2 * timeStepCosFactor (k ^ 2 * d i) * (P⁻¹ *ᵥ timeStep4thOrder D k f₁ f₂ (n + 1)) i -
        (P⁻¹ *ᵥ timeStep4thOrder D k f₁ f₂ n) i := by
  rw [timeStep4thOrder_succ_succ, Matrix.mulVec_sub]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [inv_mul_mulVec_diag hP hDiag, inv_mul_sq_mulVec_diag hP hDiag]
  simp only [Matrix.mulVec_diagonal, Pi.neg_apply, timeStepCosFactor_def]; ring

private lemma modal_zero_step_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) (k : ℝ) (f₁ f₂ : ι → ℝ) {i : ι}
    (hdi : d i = 0) :
    (P⁻¹ *ᵥ timeStep4thOrder D k f₁ f₂ 1) i = (P⁻¹ *ᵥ f₁) i + k * (P⁻¹ *ᵥ f₂) i := by
  rw [timeStep4thOrder_one]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [inv_mul_mulVec_diag hP hDiag, inv_mul_mulVec_diag hP hDiag,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  simp only [Pi.neg_apply, hdi, neg_zero, zero_mul, mul_zero, add_zero]

private lemma inv_mulVec_eq_zero_of_mem_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P)
    (hDiag : P⁻¹ * D * P = Matrix.diagonal (-d)) {f : ι → ℝ}
    (hf : f ∈ LinearMap.range D.mulVecLin) {i : ι} (hdi : d i = 0) :
    (P⁻¹ *ᵥ f) i = 0 := by
  obtain ⟨w, hw⟩ := hf
  change D *ᵥ w = f at hw
  rw [← hw, inv_mul_mulVec_diag hP hDiag, Matrix.mulVec_diagonal]; simp [hdi]

private lemma uniform_bound_from_modal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : IsUnit P) {u : ℕ → ι → ℝ}
    (hcoord : ∀ i : ι, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(P⁻¹ *ᵥ u n) i| ≤ B) :
    ∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B := by
  choose B hB_nn hB using hcoord
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Mbound : ℝ := ∑ i : ι, ∑ j : ι, |P i j| * B j
  have hM_nn : 0 ≤ Mbound :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hB_nn j)
  refine ⟨Mbound, fun n ↦ (pi_norm_le_iff_of_nonneg hM_nn).2 fun i ↦ ?_⟩
  have hu : u n = P *ᵥ (P⁻¹ *ᵥ u n) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
  rw [hu, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ j : ι, P i j * (P⁻¹ *ᵥ u n) j|
      ≤ ∑ j : ι, |P i j * (P⁻¹ *ᵥ u n) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |P i j| * |(P⁻¹ *ᵥ u n) j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : ι, |P i j| * B j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hB j n) (abs_nonneg _)
    _ ≤ Mbound :=
        Finset.single_le_sum
          (fun _ _ ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _) (hB_nn l))
          (Finset.mem_univ i)

/-- Full-range CFL stability for general (possibly singular) $D$: whenever $f_1, f_2 \in
\mathrm{range}(D)$, $k > 0$, and $k^2 \rho(D) < 12$, the fourth-order time-stepping sequence
remains uniformly bounded for all $n \in \mathbb{N}$. -/
theorem timeStep4thOrder_cfl_bounded_of_mem_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) {k : ℝ} (hk : 0 < k)
    (hcfl : k ^ 2 * sbpSpectralRadius D < 12)
    {f₁ f₂ : ι → ℝ} (hf₁ : f₁ ∈ LinearMap.range D.mulVecLin)
    (hf₂ : f₂ ∈ LinearMap.range D.mulVecLin) :
    ∃ B : ℝ, ∀ n : ℕ, ‖timeStep4thOrder D k f₁ f₂ n‖ ≤ B := by
  obtain ⟨P, d, hP, _, hDiag, hd⟩ := exists_congruence_diag_neg_of_posDef_mul hM hSym hNeg
  refine uniform_bound_from_modal P hP fun i ↦ ?_
  have hrec := fun n ↦ timeStep4thOrder_modal_recurrence hP hDiag k f₁ f₂ i n
  rcases eq_or_lt_of_le (hd i) with hdi0 | hdi_pos
  · refine ⟨0, le_rfl, fun n ↦ ?_⟩
    have hcos : timeStepCosFactor (k ^ 2 * d i) = 1 := by simp [← hdi0]
    simp_rw [hcos, mul_one] at hrec
    have h0 := inv_mulVec_eq_zero_of_mem_range hP hDiag hf₁ hdi0.symm
    have h2 := inv_mulVec_eq_zero_of_mem_range hP hDiag hf₂ hdi0.symm
    have h1 := modal_zero_step_one hP hDiag k f₁ f₂ hdi0.symm
    rw [h0, h2, mul_zero, add_zero] at h1
    have hlin := scalarModal_zero_mode (y := fun m ↦ (P⁻¹ *ᵥ timeStep4thOrder D k f₁ f₂ m) i)
      hrec n
    rw [timeStep4thOrder_zero, h0, h1, sub_zero, mul_zero, add_zero] at hlin
    simp [hlin]
  · have hdz_pos : 0 < k ^ 2 * d i := mul_pos (sq_pos_of_pos hk) hdi_pos
    have hdz_lt : k ^ 2 * d i < 12 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (diag_le_sbpSpectralRadius hP hDiag hd i).2 (sq_nonneg k)) hcfl
    exact scalarModal_bounded_of_abs_lt_one ((abs_timeStepCosFactor_lt_one_iff hdz_pos).mpr hdz_lt)
      hrec

/-- Unconditional CFL stability when $D$ is invertible (`IsUnit D`): for all initial vectors
$f_1, f_2$, $k > 0$, and $k^2 \rho(D) < 12$, the fourth-order sequence is uniformly bounded. -/
theorem timeStep4thOrder_cfl_bounded_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) (hD : IsUnit D) {k : ℝ} (hk : 0 < k)
    (hcfl : k ^ 2 * sbpSpectralRadius D < 12) (f₁ f₂ : ι → ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, ‖timeStep4thOrder D k f₁ f₂ n‖ ≤ B := by
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hmem : ∀ f : ι → ℝ, f ∈ LinearMap.range D.mulVecLin := fun f ↦
    ⟨D⁻¹ *ᵥ f, by
      change D *ᵥ (D⁻¹ *ᵥ f) = f
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hDdet, Matrix.one_mulVec]⟩
  exact timeStep4thOrder_cfl_bounded_of_mem_range hM hSym hNeg hk hcfl (hmem f₁) (hmem f₂)

private lemma timeStep4thOrder_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (k : ℝ) {f₁ f₂ : ι → ℝ} (hf₁ : D *ᵥ f₁ = 0) (hf₂ : D *ᵥ f₂ = 0)
    (n : ℕ) :
    timeStep4thOrder D k f₁ f₂ n = f₁ + ((n : ℝ) * k) • f₂ := by
  have hDD1 : (D * D) *ᵥ f₁ = 0 := by rw [← Matrix.mulVec_mulVec, hf₁, Matrix.mulVec_zero]
  have hDD2 : (D * D) *ᵥ f₂ = 0 := by rw [← Matrix.mulVec_mulVec, hf₂, Matrix.mulVec_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [timeStep4thOrder_zero]; simp
    · change timeStep4thOrder D k f₁ f₂ 1 = f₁ + (((1 : ℕ) : ℝ) * k) • f₂
      simp only [timeStep4thOrder_one, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hf₁, hf₂, smul_zero, add_zero, Nat.cast_one, one_mul]
    · rw [timeStep4thOrder_succ_succ, ih (n + 1) (by omega), ih n (by omega)]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, hf₁, hf₂, hDD1, hDD2, smul_zero, add_zero]
      push_cast; module

/-- General modal-splitting CFL stability theorem without invertibility or range assumptions:
any initial data $(f_1, f_2)$ decomposes into oscillatory range components and kernel rigid-body
components such that $v^{(n)} = (f_{1,\ker} + n k f_{2,\ker}) + v_{\mathrm{osc}}^{(n)}$ with
$v_{\mathrm{osc}}^{(n)}$ uniformly bounded for all $n \in \mathbb{N}$ under $k^2 \rho(D) < 12$. -/
theorem timeStep4thOrder_cfl_split_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) {k : ℝ} (hk : 0 < k)
    (hcfl : k ^ 2 * sbpSpectralRadius D < 12) (f₁ f₂ : ι → ℝ) :
    ∃ f₁_osc f₁_ker f₂_osc f₂_ker : ι → ℝ, ∃ B : ℝ,
      f₁ = f₁_osc + f₁_ker ∧
      f₂ = f₂_osc + f₂_ker ∧
      f₁_osc ∈ LinearMap.range D.mulVecLin ∧
      f₂_osc ∈ LinearMap.range D.mulVecLin ∧
      D *ᵥ f₁_ker = 0 ∧
      D *ᵥ f₂_ker = 0 ∧
      (∀ n : ℕ,
        timeStep4thOrder D k f₁ f₂ n =
          (f₁_ker + ((n : ℝ) * k) • f₂_ker) + timeStep4thOrder D k f₁_osc f₂_osc n) ∧
      (∀ n : ℕ, ‖timeStep4thOrder D k f₁_osc f₂_osc n‖ ≤ B) := by
  classical
  obtain ⟨P, d, hP, _, hDiag, _⟩ := exists_congruence_diag_neg_of_posDef_mul hM hSym hNeg
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hDP : D * P = P * Matrix.diagonal (-d) := by
    calc
      D * P = (P * P⁻¹) * (D * P) := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul]
      _ = P * (P⁻¹ * D * P) := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (-d) := by rw [hDiag]
  let splitVec (f : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
    (P *ᵥ (fun i ↦ if d i = 0 then 0 else (P⁻¹ *ᵥ f) i),
     P *ᵥ (fun i ↦ if d i = 0 then (P⁻¹ *ᵥ f) i else 0))
  have hsplit_add : ∀ f : ι → ℝ, f = (splitVec f).1 + (splitVec f).2 := fun f ↦ by
    have hsum : (fun i ↦ if d i = 0 then 0 else (P⁻¹ *ᵥ f) i) +
        (fun i ↦ if d i = 0 then (P⁻¹ *ᵥ f) i else 0) = P⁻¹ *ᵥ f := by
      ext i; by_cases hdi : d i = 0 <;> simp [hdi]
    rw [← Matrix.mulVec_add, hsum, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
  have hsplit_range : ∀ f : ι → ℝ, (splitVec f).1 ∈ LinearMap.range D.mulVecLin := fun f ↦ by
    refine ⟨P *ᵥ (fun i ↦ if d i = 0 then 0 else -(P⁻¹ *ᵥ f) i / d i), ?_⟩
    change D *ᵥ (P *ᵥ (fun i ↦ if d i = 0 then 0 else -(P⁻¹ *ᵥ f) i / d i)) = (splitVec f).1
    rw [Matrix.mulVec_mulVec, hDP, ← Matrix.mulVec_mulVec]
    congr 1; ext i; rw [Matrix.mulVec_diagonal]
    by_cases hdi : d i = 0
    · simp [hdi]
    · simp only [hdi, ↓reduceIte, Pi.neg_apply]; rw [neg_div, neg_mul_neg, mul_div_cancel₀ _ hdi]
  have hsplit_ker : ∀ f : ι → ℝ, D *ᵥ (splitVec f).2 = 0 := fun f ↦ by
    rw [Matrix.mulVec_mulVec, hDP, ← Matrix.mulVec_mulVec]
    have hdiag0 : Matrix.diagonal (-d) *ᵥ (fun i ↦ if d i = 0 then (P⁻¹ *ᵥ f) i else 0) = 0 := by
      ext i; rw [Matrix.mulVec_diagonal]; by_cases hdi : d i = 0 <;> simp [hdi]
    rw [hdiag0, Matrix.mulVec_zero]
  obtain ⟨B, hB⟩ := timeStep4thOrder_cfl_bounded_of_mem_range hM hSym hNeg hk hcfl
    (hsplit_range f₁) (hsplit_range f₂)
  refine ⟨(splitVec f₁).1, (splitVec f₁).2, (splitVec f₂).1, (splitVec f₂).2, B,
    hsplit_add f₁, hsplit_add f₂, hsplit_range f₁, hsplit_range f₂, hsplit_ker f₁,
    hsplit_ker f₂, fun n ↦ ?_, hB⟩
  have hlin := timeStep4thOrder_add D k (splitVec f₁).1 (splitVec f₁).2
    (splitVec f₂).1 (splitVec f₂).2 n
  rw [← hsplit_add f₁, ← hsplit_add f₂] at hlin
  rw [hlin, timeStep4thOrder_of_mulVec_eq_zero D k (hsplit_ker f₁) (hsplit_ker f₂) n, add_comm]

/-- Equivalence between the semi-discrete CFL bound $k^2 \rho(D) < 12$ and the undivided-operator
mesh-scaling bound $k < \sqrt{12 / \rho(h^4 D)}\, h^2$. -/
theorem undivided_cfl_iff {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hrho : 0 < sbpSpectralRadius (h ^ 4 • D)) :
    k ^ 2 * sbpSpectralRadius D < 12 ↔
      k < Real.sqrt (12 / sbpSpectralRadius (h ^ 4 • D)) * h ^ 2 := by
  have hh4 : 0 < h ^ 4 := pow_pos hh 4
  have hsmul : sbpSpectralRadius (h ^ 4 • D) = h ^ 4 * sbpSpectralRadius D :=
    sbpSpectralRadius_smul D hh4.le
  have hrhoD : 0 < sbpSpectralRadius D := by
    rw [hsmul] at hrho; exact pos_of_mul_pos_right hrho hh4.le
  have hrhs_nn : 0 ≤ Real.sqrt (12 / sbpSpectralRadius (h ^ 4 • D)) * h ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg h)
  have hsq :
      (Real.sqrt (12 / sbpSpectralRadius (h ^ 4 • D)) * h ^ 2) ^ 2 =
        12 / sbpSpectralRadius D := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hrho.le), hsmul,
      show (h ^ 2) ^ 2 = h ^ 4 by ring]
    field_simp [hh4.ne', hrhoD.ne']
  calc
    k ^ 2 * sbpSpectralRadius D < 12 ↔ k ^ 2 < 12 / sbpSpectralRadius D :=
      (lt_div_iff₀ hrhoD).symm
    _ ↔ k ^ 2 < (Real.sqrt (12 / sbpSpectralRadius (h ^ 4 • D)) * h ^ 2) ^ 2 := by rw [hsq]
    _ ↔ |k| < |Real.sqrt (12 / sbpSpectralRadius (h ^ 4 • D)) * h ^ 2| := sq_lt_sq
    _ ↔ k < Real.sqrt (12 / sbpSpectralRadius (h ^ 4 • D)) * h ^ 2 := by
      rw [abs_of_pos hk, abs_of_nonneg hrhs_nn]

end VectorCflStability

end Papers.arxiv_2210_13131
