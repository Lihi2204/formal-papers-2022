module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Companion Matrix Spectral Theory for Nearly Unstable Autoregressive Processes

Companion-matrix algebra, inverse-Vandermonde diagonalization, Lagrange eigenvector-inverse
formulas, nearly-unstable spectral hypotheses, and continuous eigenvalue branches for `AR(p)`
companion matrices.

## Main declarations

* `arEigenLe`: descending modulus-lexicographic order on `ℂ` and sorted-root uniqueness.
* `arCompanion`, `arRevPoly`, `arBasisVec`, `arProjFirst`,
  `realSpectralRadius`: `AR(p)` companion matrix, reverse polynomial, canonical projector
  `K_p`, characteristic polynomial, determinant, and stability equivalence.
* `arEigenMatrix`, `arLimitProj`, `arRealLimitProj`: inverse-root Vandermonde
  eigenvector matrix, `ℂ`/`ℝ` diagonalization, Lagrange inverse formulas, row-0 reality and
  top-left positivity, and rank-one limit projectors.
* `IsHypH1`, `IsHypH21`, `IsHypH22`, `IsHypH2`, `IsHypH3`,
  `arEigenBranch`: standing hypotheses `(H₁)`–`(H₃)` and continuous nearest-root branch.

## Source correspondence

* Sections 1–2 (`\label{Sec_Intro}`, `\label{Sec_Results}`): `arEigenLe`,
  `arCompanion`, `arRevPoly`, `arProjFirst` (`\label{MatK}`),
  `realSpectralRadius`, `arEigenMatrix` (`\label{MatP}`), `IsHypH1`
  (`\label{HypCA}`), `IsHypH21`/`H22`/`H2` (`\label{HypUR}`), `IsHypH3`
  (`\label{HypSR}`), `arLimitProj`/`arRealLimitProj` (`\label{Prop_Cov}`).
* Section 3.1 (`\label{Sec_LinAlg}`): `\label{Lem_Diag}` (`arEigenBranch` and Frobenius
  bounds), `\label{Lem_RowP1}` (`im_arEigenMatrix_inv_zero_eq_zero`,
  `re_arEigenMatrix_inv_zero_zero_pos`), `\label{Lem_ColP1}`/`\label{pik1}`
  (`arEigenMatrix_inv_apply`, `arEigenMatrix_inv_apply_zero`).

## Formalization notes

* When `A` has distinct eigenvalues of equal modulus (e.g. `1/2` and `-1/2` in `p = 3`), ordering
  roots strictly by `arEigenLe` at each `n` can swap branches and break `arEigenMatrix`
  convergence (`arErratum_counterexample`). The nearest-root branch `arEigenBranch`
  restores `P_n → P`, `P_n⁻¹ → P⁻¹`, and uniform Frobenius bounds, matching strict modulus ordering
  whenever limit moduli are separated (`exists_arEigenBranch_strict_norm_mono`).
* `exists_arEigenBranch_diag_and_frobenius_bounds` explicitly includes `IsHypH3` for `‖λ_{n,j}‖
  < 1`,
  and `im_arEigenMatrix_inv_zero_eq_zero` / `exists_arEigenBranch_of_isHypH21` make the reality
  assumption `(lam 0).im = 0` / `IsHypH21` explicit.
-/

public section

open Filter Matrix Polynomial
open scoped Topology Matrix.Norms.Frobenius

/-! ### 1. Descending modulus-lexicographic order on `ℂ` -/
namespace Papers.arxiv_2211_03385
/-- Descending modulus-lexicographic total order on `ℂ`. -/
def arEigenLe (z w : ℂ) : Prop :=
  ‖w‖ < ‖z‖ ∨ (‖w‖ = ‖z‖ ∧ (w.re < z.re ∨ (w.re = z.re ∧ w.im ≤ z.im)))
theorem arEigenLe_def (z w : ℂ) : arEigenLe z w =
    (‖w‖ < ‖z‖ ∨ (‖w‖ = ‖z‖ ∧ (w.re < z.re ∨ (w.re = z.re ∧ w.im ≤ z.im)))) := by rfl
@[simp, grind =] theorem arEigenLe_iff {z w : ℂ} : arEigenLe z w ↔
    ‖w‖ < ‖z‖ ∨ (‖w‖ = ‖z‖ ∧ (w.re < z.re ∨ (w.re = z.re ∧ w.im ≤ z.im))) := by rfl
theorem arEigenLe_refl (z : ℂ) : arEigenLe z z := by simp
theorem norm_le_of_arEigenLe {z w : ℂ} (h : arEigenLe z w) : ‖w‖ ≤ ‖z‖ :=
  h.elim LT.lt.le fun h' ↦ h'.1.le
theorem arEigenLe_trans {u v w : ℂ} (huv : arEigenLe u v) (hvw : arEigenLe v w) :
    arEigenLe u w := by
  rw [arEigenLe_iff] at huv hvw ⊢
  rcases huv with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases hvw with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩
  · exact .inl (g1.trans h1)
  · exact .inl (g1.trans_lt h1)
  · exact .inl (g1.trans_lt h1)
  · exact .inl (g1.trans_le h1.le)
  · exact .inr ⟨g1.trans h1, .inl (g2.trans h2)⟩
  · exact .inr ⟨g1.trans h1, .inl (g2.trans_lt h2)⟩
  · exact .inl (g1.trans_le h1.le)
  · exact .inr ⟨g1.trans h1, .inl (g2.trans_le h2.le)⟩
  · exact .inr ⟨g1.trans h1, .inr ⟨g2.trans h2, g3.trans h3⟩⟩
theorem arEigenLe_total (z w : ℂ) : arEigenLe z w ∨ arEigenLe w z := by
  rw [arEigenLe_iff, arEigenLe_iff]; rcases lt_trichotomy ‖w‖ ‖z‖ with h1 | h1 | h1
  · exact .inl (.inl h1)
  · rcases lt_trichotomy w.re z.re with h2 | h2 | h2
    · exact .inl (.inr ⟨h1, .inl h2⟩)
    · exact (le_total w.im z.im).imp (fun h3 ↦ .inr ⟨h1, .inr ⟨h2, h3⟩⟩)
        (fun h3 ↦ .inr ⟨h1.symm, .inr ⟨h2.symm, h3⟩⟩)
    · exact .inr (.inr ⟨h1.symm, .inl h2⟩)
  · exact .inr (.inl h1)
theorem arEigenLe_antisymm {z w : ℂ} (hzw : arEigenLe z w) (hwz : arEigenLe w z) : z = w := by
  rw [arEigenLe_iff] at hzw hwz
  have hn : ‖z‖ = ‖w‖ := by rcases hzw with h | ⟨h, -⟩ <;> rcases hwz with g | ⟨g, -⟩ <;> linarith
  have hr : z.re = w.re := by
    rcases hzw with h | ⟨_, h2 | ⟨h2, -⟩⟩ <;> rcases hwz with g | ⟨_, g2 | ⟨g2, -⟩⟩ <;> linarith
  have hi : z.im = w.im := by
    rcases hzw with h | ⟨_, h2 | ⟨_, h3⟩⟩ <;> rcases hwz with g | ⟨_, g2 | ⟨_, g3⟩⟩ <;> linarith
  exact Complex.ext hr hi
private lemma id_le_of_strictMono_fin {p : ℕ} {f : Fin p → Fin p} (hf : StrictMono f) :
    ∀ i : Fin p, i ≤ f i := by
  intro ⟨k, hk⟩; induction k with
  | zero => have : NeZero p := ⟨hk.ne'⟩; exact Fin.zero_le _
  | succ m ih =>
    have hm : m < p := Nat.lt_of_succ_lt hk
    have hlt := Fin.lt_def.mp (hf (Fin.lt_def.mpr (by simp : m < m + 1) :
      (⟨m, hm⟩ : Fin p) < ⟨m + 1, hk⟩))
    exact Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Fin.le_def.mp (ih hm)) hlt))
private lemma strictMono_reindex_of_arEigenLe {p : ℕ} {μ₁ μ₂ : Fin p → ℂ} {f : Fin p → Fin p}
    (hs₁ : ∀ i j : Fin p, i ≤ j → arEigenLe (μ₁ i) (μ₁ j)) (hi₂ : Function.Injective μ₂)
    (hs₂ : ∀ i j : Fin p, i ≤ j → arEigenLe (μ₂ i) (μ₂ j)) (hf : ∀ i, μ₁ (f i) = μ₂ i) :
    StrictMono f := fun i j hij ↦ by
  by_contra hnot; exact hij.ne (hi₂ (by
    rw [← hf i, ← hf j, arEigenLe_antisymm
      (by rw [hf i, hf j]; exact hs₂ i j hij.le) (hs₁ (f j) (f i) (not_lt.mp hnot))]))
/-- Uniqueness of an injective `Fin p → ℂ` tuple sorted by `arEigenLe` with a given
range. -/
theorem eq_of_arEigenLe_sorted_of_range_eq {p : ℕ} {μ₁ μ₂ : Fin p → ℂ}
    (hinj₁ : Function.Injective μ₁) (hsort₁ : ∀ i j : Fin p, i ≤ j → arEigenLe (μ₁ i) (μ₁ j))
    (hinj₂ : Function.Injective μ₂) (hsort₂ : ∀ i j : Fin p, i ≤ j → arEigenLe (μ₂ i) (μ₂ j))
    (hrange : Set.range μ₁ = Set.range μ₂) : μ₁ = μ₂ := by
  classical
  have hex₁ : ∀ i, ∃ k, μ₁ k = μ₂ i := fun i ↦ by
    have h : μ₂ i ∈ Set.range μ₁ := by rw [hrange]; exact Set.mem_range_self i
    exact h
  have hex₂ : ∀ i, ∃ k, μ₂ k = μ₁ i := fun i ↦ by
    have h : μ₁ i ∈ Set.range μ₂ := by rw [← hrange]; exact Set.mem_range_self i
    exact h
  let f : Fin p → Fin p := fun i ↦ (hex₁ i).choose; let g : Fin p → Fin p := fun i ↦ (hex₂ i).choose
  have hf_eq : ∀ i, μ₁ (f i) = μ₂ i := fun i ↦ (hex₁ i).choose_spec
  have hg_eq : ∀ i, μ₂ (g i) = μ₁ i := fun i ↦ (hex₂ i).choose_spec
  have hfm := strictMono_reindex_of_arEigenLe hsort₁ hinj₂ hsort₂ hf_eq
  have hgm := strictMono_reindex_of_arEigenLe hsort₂ hinj₁ hsort₁ hg_eq
  funext i; have hgf : g (f i) = i := hinj₂ (by rw [hg_eq (f i), hf_eq i])
  have hfi : f i ≤ i := by have h := id_le_of_strictMono_fin hgm (f i); rwa [hgf] at h
  rw [← hf_eq i, le_antisymm hfi (id_le_of_strictMono_fin hfm i)]


/-! ### 2. Companion matrix, reverse polynomial, spectral radius, and stability -/


/-- Top-row `p × p` autoregressive companion matrix for `θ : Fin p → ℝ`. -/
def arCompanion {p : ℕ} (θ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 then θ j else if j.val + 1 = i.val then 1 else 0
section CompanionBasic
variable {p : ℕ}
theorem arCompanion_def (θ : Fin p → ℝ) : arCompanion θ =
    Matrix.of fun i j ↦ if i.val = 0 then θ j else if j.val + 1 = i.val then 1 else 0 := by rfl
@[simp, grind =] theorem arCompanion_apply (θ : Fin p → ℝ) (i j : Fin p) : arCompanion θ i j =
    if i.val = 0 then θ j else if j.val + 1 = i.val then 1 else 0 := by rfl
theorem arCompanion_apply_zero [NeZero p] (θ : Fin p → ℝ) (j : Fin p) :
    arCompanion θ 0 j = θ j := by simp
theorem arCompanion_apply_succ (θ : Fin (p + 1) → ℝ) (i : Fin p) (j : Fin (p + 1)) :
    arCompanion θ i.succ j = if j.val = i.val then 1 else 0 := by simp
theorem arCompanion_apply_succ_castSucc (θ : Fin (p + 1) → ℝ) (i : Fin p) :
    arCompanion θ i.succ i.castSucc = 1 := by simp
theorem arCompanion_injective : Function.Injective (@arCompanion p) := by
  intro θ₁ θ₂ h; ext j; have : NeZero p := ⟨((Nat.zero_le j.val).trans_lt j.isLt).ne'⟩
  simpa using congrArg (fun M ↦ M 0 j) h
@[fun_prop] theorem continuous_arCompanion : Continuous (@arCompanion p) := by
  refine continuous_matrix fun i j ↦ ?_; by_cases hi : i.val = 0
  · simpa [arCompanion_apply, hi] using continuous_apply j
  · simp [arCompanion_apply, hi, continuous_const]
theorem tendsto_arCompanion_iff {α : Type*} {l : Filter α} {θSeq : α → Fin p → ℝ} {θ : Fin p → ℝ} :
    Tendsto (fun n ↦ arCompanion (θSeq n)) l (𝓝 (arCompanion θ)) ↔ Tendsto θSeq l (𝓝 θ) := by
  refine ⟨fun h ↦ tendsto_pi_nhds.mpr fun j ↦ ?_, fun h ↦ (continuous_arCompanion.tendsto θ).comp h⟩
  have : NeZero p := ⟨((Nat.zero_le j.val).trans_lt j.isLt).ne'⟩
  have h0j : Continuous fun M : Matrix (Fin p) (Fin p) ℝ ↦ M 0 j :=
    (continuous_apply j).comp (continuous_apply 0)
  simpa [Function.comp_def, arCompanion_apply] using (h0j.tendsto (arCompanion θ)).comp h
/-- Reverse characteristic polynomial `1 - ∑ i, θ_i z^{i+1}` of an `AR(p)` model. -/
def arRevPoly (θ : Fin p → ℝ) (z : ℂ) : ℂ := 1 - ∑ i : Fin p, (θ i : ℂ) * z ^ (i.val + 1)
theorem arRevPoly_def (θ : Fin p → ℝ) (z : ℂ) :
    arRevPoly θ z = 1 - ∑ i : Fin p, (θ i : ℂ) * z ^ (i.val + 1) := by rfl
@[simp, grind =] theorem arRevPoly_zero (θ : Fin p → ℝ) : arRevPoly θ 0 = 1 := by simp [arRevPoly]
end CompanionBasic
/-- First canonical basis vector `e_p = (1, 0, ..., 0)` in `Fin p → R`. -/
def arBasisVec (p : ℕ) [NeZero p] (R : Type*) [Zero R] [One R] : Fin p → R := Pi.single 0 1
/-- Rank-one projection matrix `K_p = e_p e_pᵀ` with `1` at `(0, 0)` and `0` elsewhere. -/
def arProjFirst (p : ℕ) [NeZero p] (R : Type*) [Zero R] [One R] : Matrix (Fin p) (Fin p) R :=
  Matrix.single 0 0 1
section ProjFirst
variable {p : ℕ} [NeZero p] (R : Type*)
theorem arBasisVec_def [Zero R] [One R] : arBasisVec p R = Pi.single 0 1 := by rfl
@[simp, grind =] theorem arBasisVec_apply [Zero R] [One R] (i : Fin p) :
    arBasisVec p R i = if i = 0 then 1 else 0 := by simp [arBasisVec, Pi.single_apply]
theorem arProjFirst_def [Zero R] [One R] : arProjFirst p R = Matrix.single 0 0 1 := by rfl
@[simp, grind =] theorem arProjFirst_apply [Zero R] [One R] (i j : Fin p) :
    arProjFirst p R i j = if i = 0 ∧ j = 0 then 1 else 0 := by simp [arProjFirst, single, eq_comm]
@[simp] theorem transpose_arProjFirst [Zero R] [One R] : (arProjFirst p R)ᵀ = arProjFirst p R := by
  ext i j; simp [and_comm]
@[simp] theorem arProjFirst_mul_self [NonAssocSemiring R] :
    arProjFirst p R * arProjFirst p R = arProjFirst p R := by simp [arProjFirst]
theorem arProjFirst_eq_vecMulVec [MulZeroOneClass R] :
    arProjFirst p R = vecMulVec (arBasisVec p R) (arBasisVec p R) := by
  ext i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [vecMulVec_apply, hi, hj]
@[simp] theorem vec_arProjFirst [Zero R] [One R] : (arProjFirst p R).vec = Pi.single (0, 0) 1 := by
  simp [arProjFirst]
theorem map_arProjFirst {S : Type*} [Zero R] [One R] [Zero S] [One S] (f : R → S) (hf0 : f 0 = 0)
    (hf1 : f 1 = 1) : (arProjFirst p R).map f = arProjFirst p S := by
  ext i j; by_cases h : i = 0 ∧ j = 0 <;> simp [h, hf0, hf1]
end ProjFirst
private lemma det_submatrix_succ_castSucc_charmatrix_arCompanion {d : ℕ} (θ : Fin (d + 2) → ℝ) :
    (((arCompanion θ).charmatrix).submatrix Fin.succ Fin.castSucc).det = (-1) ^ (d + 1) := by
  let S := ((arCompanion θ).charmatrix).submatrix Fin.succ Fin.castSucc
  have hup : S.IsUpperTriangular := fun i j hij ↦ by
    have hij_val : j.val < i.val := hij
    have hne : i.succ ≠ j.castSucc := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    simp [S, submatrix_apply, charmatrix_apply_ne _ _ _ hne, hij_val.ne]
  have hdiag : ∀ i : Fin (d + 1), S i i = -1 := fun i ↦ by
    have hne : i.succ ≠ i.castSucc := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
    simp [S, charmatrix_apply_ne _ _ _ hne]
  rw [det_of_isUpperTriangular hup]; simp [hdiag]

/-- Characteristic polynomial of the real companion matrix `arCompanion θ`. -/
theorem charpoly_arCompanion {p : ℕ} (θ : Fin p → ℝ) : (arCompanion θ).charpoly =
    Polynomial.X ^ p - ∑ i : Fin p, Polynomial.C (θ i) * Polynomial.X ^ (p - 1 - i.val) := by
  induction p with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => rw [Matrix.charpoly, Matrix.det_fin_one, charmatrix_apply_eq]; simp
    | succ d =>
      rw [Matrix.charpoly, Matrix.det_succ_column _ (Fin.last (d + 1)), Fin.sum_univ_castSucc]
      have hsign : (-1 : ℝ[X]) ^ ((d + 1) + (d + 1)) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : (((arCompanion θ).charmatrix).submatrix Fin.castSucc Fin.castSucc) =
          (arCompanion (θ ∘ Fin.castSucc)).charmatrix := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [charmatrix_apply_eq]
        · simp [charmatrix_apply_ne _ _ _ hij,
            charmatrix_apply_ne _ _ _ (fun h ↦ hij (Fin.castSucc_injective _ h))]
      have hsum : (∑ i : Fin (d + 1), (-1 : ℝ[X]) ^ (i.castSucc.val + (Fin.last (d + 1)).val) *
            (arCompanion θ).charmatrix i.castSucc (Fin.last (d + 1)) *
            (((arCompanion θ).charmatrix).submatrix
              i.castSucc.succAbove (Fin.last (d + 1)).succAbove).det) =
          -Polynomial.C (θ (Fin.last (d + 1))) := by
        rw [Finset.sum_eq_single 0]
        · rw [Fin.castSucc_zero, Fin.val_zero, zero_add, Fin.val_last,
            charmatrix_apply_ne _ _ _ Fin.last_pos.ne, Fin.succAbove_zero, Fin.succAbove_last,
            det_submatrix_succ_castSucc_charmatrix_arCompanion, arCompanion_apply_zero]
          calc (-1 : ℝ[X]) ^ (d + 1) * -Polynomial.C (θ (Fin.last (d + 1))) * (-1) ^ (d + 1)
              = ((-1 : ℝ[X]) * (-1)) ^ (d + 1) * (-Polynomial.C (θ (Fin.last (d + 1)))) := by
                rw [mul_pow]; ring
            _ = -Polynomial.C (θ (Fin.last (d + 1))) := by simp
        · intro i _ hi0
          have h0 : arCompanion θ i.castSucc (Fin.last (d + 1)) = 0 := by
            simp [arCompanion_apply, show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
              show d + 1 + 1 ≠ i.val by omega]
          rw [charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne, h0, map_zero, neg_zero,
            mul_zero, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      rw [hsum]; simp only [Fin.val_last, Fin.succAbove_last, hsign, one_mul, hsub,
        charmatrix_apply_eq, arCompanion_apply, show d + 1 ≠ 0 by omega, ↓reduceIte,
        show d + 1 + 1 ≠ d + 1 by omega, map_zero, sub_zero]
      change -Polynomial.C (θ (Fin.last (d + 1))) +
          Polynomial.X * (arCompanion (θ ∘ Fin.castSucc)).charpoly =
        Polynomial.X ^ (d + 1 + 1) -
          ∑ i : Fin (d + 1 + 1), Polynomial.C (θ i) * Polynomial.X ^ (d + 1 + 1 - 1 - i.val)
      rw [ih (θ ∘ Fin.castSucc), Nat.add_sub_cancel, Nat.add_sub_cancel,
        Fin.sum_univ_castSucc (n := d + 1)]
      simp only [Function.comp_apply, mul_sub, Finset.mul_sum, Fin.val_castSucc, Fin.val_last,
        Nat.sub_self, pow_zero, mul_one]
      rw [show Polynomial.X * Polynomial.X ^ (d + 1) = (Polynomial.X : ℝ[X]) ^ (d + 1 + 1) by ring,
        Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ show Polynomial.X *
          (Polynomial.C (θ x.castSucc) * Polynomial.X ^ (d - x.val)) =
          Polynomial.C (θ x.castSucc) * Polynomial.X ^ (d + 1 - x.val) by
          rw [show d + 1 - x.val = (d - x.val) + 1 by omega, pow_succ]; ring]; ring

theorem charpoly_map_ofReal_arCompanion {p : ℕ} (θ : Fin p → ℝ) :
    ((arCompanion θ).map Complex.ofReal).charpoly = Polynomial.X ^ p -
      ∑ i : Fin p, Polynomial.C (θ i : ℂ) * Polynomial.X ^ (p - 1 - i.val) := by
  have hmap : (arCompanion θ).map Complex.ofReal = (arCompanion θ).map Complex.ofRealHom := by rfl
  rw [hmap, charpoly_map, charpoly_arCompanion]
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum]
/-- Determinant of `arCompanion θ` for `p ≥ 1`. -/
theorem det_arCompanion {p : ℕ} [NeZero p] (θ : Fin p → ℝ) : (arCompanion θ).det =
    (-1) ^ (p - 1) * θ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.zero_lt_one⟩ := by
  have hp : 0 < p := NeZero.pos p
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, charpoly_arCompanion]
  simp only [coeff_sub, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  let i_last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
  have hsum : (∑ x : Fin p, θ x * (if 0 = p - 1 - x.val then (1 : ℝ) else 0)) = θ i_last := by
    rw [Finset.sum_eq_single i_last]; · simp [i_last]
    · intro i _ hi
      simp [show 0 ≠ p - 1 - i.val from fun h ↦ hi (Fin.ext (by simp only [i_last]; omega))]
    · intro h; exact absurd (Finset.mem_univ i_last) h
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hp.ne'), hsum, zero_sub, mul_neg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'; simp [i_last, pow_succ']
/-- `0` is not a characteristic root iff the last parameter `θ ⟨p - 1, _⟩` is non-zero. -/
theorem not_isRoot_charpoly_arCompanion_zero_iff {p : ℕ} [NeZero p] (θ : Fin p → ℝ) :
    ¬ ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot 0 ↔
      θ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.zero_lt_one⟩ ≠ 0 := by
  have hp : 0 < p := NeZero.pos p
  rw [Polynomial.IsRoot.def, charpoly_map_ofReal_arCompanion]
  simp only [eval_sub, eval_pow, eval_X, zero_pow hp.ne', eval_finsetSum, eval_mul, eval_C,
    zero_sub, neg_eq_zero]
  let i_last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single i_last]; · simp [i_last]
  · intro i _ hi; rw [zero_pow (fun h ↦ hi (Fin.ext (by simp only [i_last]; omega))), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i_last) h
theorem arRevPoly_eq_mul_eval_charpoly_inv {p : ℕ} (θ : Fin p → ℝ) {z : ℂ} (hz : z ≠ 0) :
    arRevPoly θ z = z ^ p * ((arCompanion θ).map Complex.ofReal).charpoly.eval z⁻¹ := by
  rw [arRevPoly_def, charpoly_map_ofReal_arCompanion]
  simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, mul_sub, Finset.mul_sum]
  rw [show z ^ p * (z⁻¹) ^ p = 1 by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (θ i : ℂ) * z ^ (i.val + 1)
      = (θ i : ℂ) * (z ^ (i.val + 1) * (z ^ (p - 1 - i.val) * (z⁻¹) ^ (p - 1 - i.val))) := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    _ = z ^ p * ((θ i : ℂ) * (z⁻¹) ^ (p - 1 - i.val)) := by
        rw [← mul_assoc (z ^ (i.val + 1)), ← pow_add,
          show i.val + 1 + (p - 1 - i.val) = p by omega]; ring
/-- Spectral radius of a real square matrix via `spectralRadius ℂ (M.map Complex.ofReal)`. -/
noncomputable def realSpectralRadius {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (spectralRadius ℂ (M.map Complex.ofReal)).toReal
theorem realSpectralRadius_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    realSpectralRadius M = (spectralRadius ℂ (M.map Complex.ofReal)).toReal := by rfl
theorem realSpectralRadius_nonneg {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ realSpectralRadius M := ENNReal.toReal_nonneg
section SpectralRadius
variable {p : ℕ} [NeZero p]
private lemma exists_root_charpoly_spectralRadius_eq (A : Matrix (Fin p) (Fin p) ℂ) :
    ∃ z₀ : ℂ, A.charpoly.IsRoot z₀ ∧ spectralRadius ℂ A = (‖z₀‖₊ : ENNReal) ∧
      ∀ z : ℂ, A.charpoly.IsRoot z → ‖z‖ ≤ ‖z₀‖ := by
  classical
  have hne0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hs_ne : A.charpoly.roots.toFinset.Nonempty := by
    have hcard : A.charpoly.roots.card = p := by
      rw [(IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (hcard ▸ NeZero.pos p)
    exact ⟨z, Multiset.mem_toFinset.mpr hz⟩
  have hsup : spectralRadius ℂ A =
      A.charpoly.roots.toFinset.sup (fun k : ℂ ↦ (‖k‖₊ : ENNReal)) := by
    rw [spectralRadius_eq_of_unital, Finset.sup_eq_iSup]; exact iSup_congr fun k ↦ by
      simp [Matrix.mem_spectrum_iff_isRoot_charpoly, Multiset.mem_toFinset,
        Polynomial.mem_roots hne0]
  obtain ⟨z₀, hz₀_mem, hz₀_sup⟩ :=
    Finset.exists_mem_eq_sup A.charpoly.roots.toFinset hs_ne (fun k : ℂ ↦ (‖k‖₊ : ENNReal))
  refine ⟨z₀, (Polynomial.mem_roots hne0).mp (Multiset.mem_toFinset.mp hz₀_mem),
    hsup.trans hz₀_sup, fun z hz ↦ ?_⟩
  exact_mod_cast (hz₀_sup ▸ Finset.le_sup (f := fun k : ℂ ↦ (‖k‖₊ : ENNReal))
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr hz)))
theorem spectralRadius_map_ofReal_ne_top (M : Matrix (Fin p) (Fin p) ℝ) :
    spectralRadius ℂ (M.map Complex.ofReal) ≠ ⊤ := by
  obtain ⟨z₀, -, hsr, -⟩ := exists_root_charpoly_spectralRadius_eq (M.map Complex.ofReal)
  exact hsr ▸ ENNReal.coe_ne_top
theorem norm_le_realSpectralRadius_of_isRoot_charpoly {M : Matrix (Fin p) (Fin p) ℝ} {z : ℂ}
    (hz : (M.map Complex.ofReal).charpoly.IsRoot z) : ‖z‖ ≤ realSpectralRadius M := by
  obtain ⟨z₀, -, hsr, hle⟩ := exists_root_charpoly_spectralRadius_eq (M.map Complex.ofReal)
  rw [realSpectralRadius_def, hsr, ENNReal.coe_toReal, coe_nnNorm]; exact hle z hz
theorem exists_isRoot_charpoly_norm_eq_realSpectralRadius (M : Matrix (Fin p) (Fin p) ℝ) :
    ∃ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z ∧ ‖z‖ = realSpectralRadius M := by
  obtain ⟨z₀, hz₀, hsr, -⟩ := exists_root_charpoly_spectralRadius_eq (M.map Complex.ofReal)
  exact ⟨z₀, hz₀, by rw [realSpectralRadius_def, hsr, ENNReal.coe_toReal, coe_nnNorm]⟩
theorem realSpectralRadius_lt_iff_forall_isRoot_charpoly {M : Matrix (Fin p) (Fin p) ℝ} {r : ℝ}
    (hr : 0 < r) :
    realSpectralRadius M < r ↔ ∀ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z → ‖z‖ < r := by
  rw [realSpectralRadius_def,
    ← ENNReal.lt_ofReal_iff_toReal_lt (spectralRadius_map_ofReal_ne_top M)]
  have hcoe : ∀ w : ℂ, (‖w‖₊ : ENNReal) = ENNReal.ofReal ‖w‖ :=
    fun w ↦ (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)).symm
  refine ⟨fun hlt z hz ↦ ?_, fun hall ↦ ?_⟩
  · have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (M.map Complex.ofReal)) ↦ (‖k‖₊ : ENNReal))
        z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp (hcoe z ▸ hle.trans_lt hlt)
  · obtain ⟨z₀, hz₀, hsr, -⟩ := exists_root_charpoly_spectralRadius_eq (M.map Complex.ofReal)
    rw [hsr, hcoe z₀, ENNReal.ofReal_lt_ofReal_iff hr]; exact hall z₀ hz₀
/-- Stability equivalence: `realSpectralRadius (arCompanion θ) < 1` iff `arRevPoly θ` has no roots
in the closed unit disc. -/
theorem realSpectralRadius_arCompanion_lt_one_iff (θ : Fin p → ℝ) :
    realSpectralRadius (arCompanion θ) < 1 ↔ ∀ z : ℂ, ‖z‖ ≤ 1 → arRevPoly θ z ≠ 0 := by
  rw [realSpectralRadius_lt_iff_forall_isRoot_charpoly zero_lt_one]
  refine ⟨fun hroot z hz hrev ↦ ?_, fun hrev w hw ↦ ?_⟩
  · rcases eq_or_ne z 0 with rfl | hzne
    · simp at hrev
    · rw [arRevPoly_eq_mul_eval_charpoly_inv θ hzne, mul_eq_zero] at hrev
      have hlt : ‖z⁻¹‖ < 1 := hroot z⁻¹ (hrev.resolve_left (pow_ne_zero p hzne))
      rw [norm_inv] at hlt; linarith [(one_le_inv₀ (norm_pos_iff.mpr hzne)).mpr hz]
  · by_contra hge; have hw1 : 1 ≤ ‖w‖ := not_lt.mp hge
    have hwne : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw1)
    have hzero : arRevPoly θ w⁻¹ = 0 := by
      rw [arRevPoly_eq_mul_eval_charpoly_inv θ (inv_ne_zero hwne), inv_inv, hw.eq_zero, mul_zero]
    exact hrev w⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1) hzero
end SpectralRadius
/-! ### 3. Standardized inverse-Vandermonde eigenvector matrix and Lagrange inverse -/
/-- Standardized eigenvector matrix `P(λ)` with `(i, j)`-entry `(lam j)⁻¹ ^ i.val`. -/
noncomputable def arEigenMatrix {p : ℕ} {𝕜 : Type*} [Field 𝕜] (lam : Fin p → 𝕜) :
    Matrix (Fin p) (Fin p) 𝕜 := Matrix.of fun i j ↦ (lam j)⁻¹ ^ i.val
section EigenMatrix
variable {p : ℕ} {𝕜 : Type*} [Field 𝕜]
theorem arEigenMatrix_def (lam : Fin p → 𝕜) :
    arEigenMatrix lam = Matrix.of fun i j ↦ (lam j)⁻¹ ^ i.val := by rfl
@[simp, grind =] theorem arEigenMatrix_apply (lam : Fin p → 𝕜) (i j : Fin p) :
    arEigenMatrix lam i j = (lam j)⁻¹ ^ i.val := by rfl
theorem arEigenMatrix_eq_transpose_vandermonde (lam : Fin p → 𝕜) :
    arEigenMatrix lam = (Matrix.vandermonde fun j ↦ (lam j)⁻¹)ᵀ := by ext i j; simp
theorem det_arEigenMatrix (lam : Fin p → 𝕜) :
    (arEigenMatrix lam).det = ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, ((lam j)⁻¹ - (lam i)⁻¹) := by
  rw [arEigenMatrix_eq_transpose_vandermonde, det_transpose, det_vandermonde]
theorem det_arEigenMatrix_of_ne_zero {lam : Fin p → 𝕜} (hne : ∀ j, lam j ≠ 0) :
    (arEigenMatrix lam).det =
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, ((lam i - lam j) / (lam i * lam j)) := by
  rw [det_arEigenMatrix]; refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have := hne i; have := hne j; field_simp

/-- Invertibility of `arEigenMatrix lam` for distinct non-zero eigenvalues `lam`. -/
theorem isUnit_arEigenMatrix {lam : Fin p → 𝕜}
    (hinj : Function.Injective lam) (hne : ∀ j, lam j ≠ 0) : IsUnit (arEigenMatrix lam) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_arEigenMatrix_of_ne_zero hne]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    div_ne_zero (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne)) (mul_ne_zero (hne i) (hne j))

private lemma map_arCompanion_mul_arEigenMatrix_of_isRoot (f : ℝ →+* 𝕜) {θ : Fin p → ℝ}
    {lam : Fin p → 𝕜} (hroot : ∀ j : Fin p, ((arCompanion θ).map f).charpoly.IsRoot (lam j))
    (hne : ∀ j : Fin p, lam j ≠ 0) :
    (arCompanion θ).map f * arEigenMatrix lam = arEigenMatrix lam * Matrix.diagonal lam := by
  ext i j; have hp : 0 < p := (Nat.zero_le i.val).trans_lt i.isLt; have hlj : lam j ≠ 0 := hne j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]; by_cases hi0 : i.val = 0
  · simp only [Matrix.map_apply, arCompanion_apply, hi0, ↓reduceIte, arEigenMatrix_apply, pow_zero,
      one_mul]
    have hev := hroot j
    rw [Polynomial.IsRoot.def, charpoly_map, charpoly_arCompanion, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum] at hev
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, sub_eq_zero] at hev
    have hmul := congrArg (fun x ↦ x * (lam j)⁻¹ ^ (p - 1)) hev.symm; rw [Finset.sum_mul] at hmul
    have hrhs : lam j ^ p * (lam j)⁻¹ ^ (p - 1) = lam j := by
      have hpow : lam j ^ p = lam j ^ (p - 1) * lam j := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      rw [hpow, show lam j ^ (p - 1) * lam j * (lam j)⁻¹ ^ (p - 1) =
        (lam j * (lam j)⁻¹) ^ (p - 1) * lam j by rw [mul_pow]; ring,
        mul_inv_cancel₀ hlj, one_pow, one_mul]
    have hlhs : (∑ k : Fin p, f (θ k) * lam j ^ (p - 1 - k.val) * (lam j)⁻¹ ^ (p - 1)) =
        ∑ k : Fin p, f (θ k) * (lam j)⁻¹ ^ k.val :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hinv : (lam j)⁻¹ ^ (p - 1) = (lam j)⁻¹ ^ (p - 1 - k.val) * (lam j)⁻¹ ^ k.val := by
          rw [← pow_add, show (p - 1 - k.val) + k.val = p - 1 by omega]
        rw [hinv, show f (θ k) * lam j ^ (p - 1 - k.val) *
            ((lam j)⁻¹ ^ (p - 1 - k.val) * (lam j)⁻¹ ^ k.val) =
          f (θ k) * ((lam j * (lam j)⁻¹) ^ (p - 1 - k.val) * (lam j)⁻¹ ^ k.val) by
          rw [mul_pow]; ring, mul_inv_cancel₀ hlj, one_pow, one_mul]
    rw [hlhs, hrhs] at hmul; exact hmul
  · let k₀ : Fin p := ⟨i.val - 1, by omega⟩; rw [Finset.sum_eq_single k₀]
    · have hk₀ : k₀.val + 1 = i.val := by simp only [k₀]; omega
      simp only [Matrix.map_apply, arCompanion_apply, hi0, ↓reduceIte, hk₀, map_one,
        arEigenMatrix_apply, one_mul]
      rw [← hk₀, pow_succ, mul_assoc, inv_mul_cancel₀ hlj, mul_one]
    · intro k _ hkk₀
      simp [Matrix.map_apply, arCompanion_apply, hi0,
        show k.val + 1 ≠ i.val from fun h ↦ hkk₀ (Fin.ext (by simp only [k₀]; omega))]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Lagrange interpolation formula for `(arEigenMatrix lam)⁻¹`. -/
theorem arEigenMatrix_inv_apply {lam : Fin p → 𝕜} (hinj : Function.Injective lam)
    (hne : ∀ j, lam j ≠ 0) (k j : Fin p) : (arEigenMatrix lam)⁻¹ k j =
      (∏ l ∈ Finset.univ.erase k, ((Polynomial.X - Polynomial.C (lam l)⁻¹) *
        Polynomial.C ((lam k)⁻¹ - (lam l)⁻¹)⁻¹)).coeff j.val := by
  classical
  let v : Fin p → 𝕜 := fun l ↦ (lam l)⁻¹
  have hvinj : Set.InjOn v ↑(Finset.univ : Finset (Fin p)) := fun a _ b _ hvab ↦ by
    have hmul := congrArg (fun x ↦ lam a * x * lam b) hvab; dsimp only [v] at hmul
    rw [mul_inv_cancel₀ (hne a), one_mul, mul_assoc, inv_mul_cancel₀ (hne b), mul_one] at hmul
    exact hinj hmul.symm
  let L : Fin p → 𝕜[X] := fun r ↦ ∏ l ∈ Finset.univ.erase r,
    ((Polynomial.X - Polynomial.C (lam l)⁻¹) * Polynomial.C ((lam r)⁻¹ - (lam l)⁻¹)⁻¹)
  have hL_eq : ∀ r : Fin p, L r = Lagrange.basis Finset.univ v r := fun r ↦
    Finset.prod_congr rfl fun l _ ↦ by simp [Lagrange.basisDivisor, v, mul_comm]
  suffices hQP : Matrix.of (fun r (c : Fin p) ↦ (L r).coeff c.val) * arEigenMatrix lam = 1 from
    congrArg (fun M ↦ M k j) (Matrix.inv_eq_left_inv hQP)
  ext r m; rw [Matrix.mul_apply, Matrix.one_apply]
  have hp : 0 < p := (Nat.zero_le r.val).trans_lt r.isLt
  have hdeg : (L r).natDegree < p := by
    rw [hL_eq r, Lagrange.natDegree_basis hvinj (Finset.mem_univ r), Finset.card_univ,
      Fintype.card_fin]; omega
  change (∑ c : Fin p, (L r).coeff c.val * (v m) ^ c.val) = if r = m then 1 else 0
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ (L r).coeff c * (v m) ^ c),
    ← Polynomial.eval_eq_sum_range' hdeg, hL_eq r]
  by_cases hrm : r = m
  · subst hrm; simp [Lagrange.eval_basis_self hvinj (Finset.mem_univ r)]
  · simp [hrm, Lagrange.eval_basis_of_ne hrm (Finset.mem_univ m)]

/-- Explicit product formula for column `0` of `(arEigenMatrix lam)⁻¹`. -/
theorem arEigenMatrix_inv_apply_zero [NeZero p] {lam : Fin p → 𝕜} (hinj : Function.Injective lam)
    (hne : ∀ j, lam j ≠ 0) (k : Fin p) : (arEigenMatrix lam)⁻¹ k 0 =
      (-lam k) ^ (p - 1) / ∏ l ∈ Finset.univ.erase k, (lam l - lam k) := by
  classical
  rw [arEigenMatrix_inv_apply hinj hne k 0, Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero,
    eval_prod]
  have hterm : ∀ l ∈ Finset.univ.erase k, (((Polynomial.X - Polynomial.C (lam l)⁻¹) *
        Polynomial.C ((lam k)⁻¹ - (lam l)⁻¹)⁻¹)).eval 0 = (-lam k) / (lam l - lam k) := by
    intro l hl
    have hsub_ne : lam l - lam k ≠ 0 := sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hl))
    have := hne k; have := hne l; simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub]
    rw [show (lam k)⁻¹ - (lam l)⁻¹ = (lam l - lam k) / (lam k * lam l) by field_simp, inv_div]
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-- Non-vanishing of every entry in column `0` of `(arEigenMatrix lam)⁻¹`. -/
theorem arEigenMatrix_inv_apply_zero_ne_zero [NeZero p] {lam : Fin p → 𝕜}
    (hinj : Function.Injective lam) (hne : ∀ j, lam j ≠ 0) (k : Fin p) :
    (arEigenMatrix lam)⁻¹ k 0 ≠ 0 := by
  classical
  rw [arEigenMatrix_inv_apply_zero hinj hne k]
  exact div_ne_zero (pow_ne_zero (p - 1) (neg_ne_zero.mpr (hne k)))
    (Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hl)))

end EigenMatrix
theorem map_ofReal_arCompanion_mul_arEigenMatrix {p : ℕ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hchar : ((arCompanion θ).map Complex.ofReal).charpoly =
      ∏ j : Fin p, (Polynomial.X - Polynomial.C (lam j))) (hne : ∀ j, lam j ≠ 0) :
    (arCompanion θ).map Complex.ofReal * arEigenMatrix lam =
      arEigenMatrix lam * Matrix.diagonal lam := by
  refine map_arCompanion_mul_arEigenMatrix_of_isRoot Complex.ofRealHom (fun j ↦ ?_) hne
  change ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam j)
  rw [Polynomial.IsRoot.def, hchar, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
/-- Complex companion similarity diagonalization `A = P(λ) * diag(λ) * P(λ)⁻¹`. -/
theorem map_ofReal_arCompanion_eq_arEigenMatrix_mul_diagonal_mul_inv {p : ℕ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} (hchar : ((arCompanion θ).map Complex.ofReal).charpoly =
      ∏ j : Fin p, (Polynomial.X - Polynomial.C (lam j)))
    (hinj : Function.Injective lam) (hne : ∀ j, lam j ≠ 0) : (arCompanion θ).map Complex.ofReal =
      arEigenMatrix lam * Matrix.diagonal lam * (arEigenMatrix lam)⁻¹ := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arEigenMatrix hinj hne)
  rw [← map_ofReal_arCompanion_mul_arEigenMatrix hchar hne, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
theorem arCompanion_mul_arEigenMatrix {p : ℕ} {θ : Fin p → ℝ} {lamReal : Fin p → ℝ}
    (hchar : (arCompanion θ).charpoly = ∏ j : Fin p, (Polynomial.X - Polynomial.C (lamReal j)))
    (hne : ∀ j, lamReal j ≠ 0) :
    arCompanion θ * arEigenMatrix lamReal = arEigenMatrix lamReal * Matrix.diagonal lamReal := by
  have hid : (arCompanion θ).map (RingHom.id ℝ) = arCompanion θ := by ext; rfl
  rw [← hid]; refine map_arCompanion_mul_arEigenMatrix_of_isRoot (RingHom.id ℝ) (fun j ↦ ?_) hne
  rw [hid, Polynomial.IsRoot.def, hchar, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
/-- Real companion similarity diagonalization `A = P(λ) * diag(λ) * P(λ)⁻¹`. -/
theorem arCompanion_eq_arEigenMatrix_mul_diagonal_mul_inv {p : ℕ} {θ : Fin p → ℝ}
    {lamReal : Fin p → ℝ}
    (hchar : (arCompanion θ).charpoly = ∏ j : Fin p, (Polynomial.X - Polynomial.C (lamReal j)))
    (hinj : Function.Injective lamReal) (hne : ∀ j, lamReal j ≠ 0) : arCompanion θ =
      arEigenMatrix lamReal * Matrix.diagonal lamReal * (arEigenMatrix lamReal)⁻¹ := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arEigenMatrix hinj hne)
  rw [← arCompanion_mul_arEigenMatrix hchar hne, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
theorem charpoly_map_ofReal_arCompanion_eq_prod {p : ℕ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hinj : Function.Injective lam)
    (hroot : ∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i)) :
    ((arCompanion θ).map Complex.ofReal).charpoly =
      ∏ i : Fin p, (Polynomial.X - Polynomial.C (lam i)) := by
  have hdvd : (∏ i : Fin p, (Polynomial.X - Polynomial.C (lam i))) ∣
      ((arCompanion θ).map Complex.ofReal).charpoly :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ Polynomial.pairwise_coprime_X_sub_C hinj hij)
      fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot i)
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
    (Matrix.charpoly_monic _) hdvd ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_prod_of_monic _ _
    (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
private lemma isRoot_charpoly_arCompanion_star {p : ℕ} {θ : Fin p → ℝ} {z : ℂ}
    (hz : ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot z) :
    ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (star z) := by
  let χ := ((arCompanion θ).map Complex.ofReal).charpoly
  have hmap_conj : Polynomial.map (starRingEnd ℂ) χ = χ := by
    have h1 : (arCompanion θ).map Complex.ofReal = (arCompanion θ).map Complex.ofRealHom := by rfl
    have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by ext r; simp
    dsimp only [χ]; rw [h1, charpoly_map, Polynomial.map_map, hcomp]
  have hd : (χ.map (starRingEnd ℂ)).natDegree < χ.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  change χ.eval (star z) = 0; rw [← hmap_conj, Polynomial.eval_eq_sum_range' hd]
  simp_rw [Polynomial.coeff_map]
  change (∑ k ∈ Finset.range (χ.natDegree + 1),
    (starRingEnd ℂ) (χ.coeff k) * ((starRingEnd ℂ) z) ^ k) = 0
  simp_rw [← map_pow, ← map_mul, ← map_sum, ← Polynomial.eval_eq_sum_range]
  rw [hz.eq_zero, map_zero]
private lemma exists_conj_perm_of_roots_arCompanion {p : ℕ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hinj : Function.Injective lam)
    (hroot : ∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i)) :
    ∃ σ : Equiv.Perm (Fin p), ∀ i : Fin p, lam (σ i) = star (lam i) := by
  classical
  have hchar := charpoly_map_ofReal_arCompanion_eq_prod hinj hroot
  have hex : ∀ i : Fin p, ∃ k : Fin p, lam k = star (lam i) := fun i ↦ by
    have hr := isRoot_charpoly_arCompanion_star (hroot i)
    rw [Polynomial.IsRoot.def, hchar, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨k, -, hk⟩ := hr; exact ⟨k, (sub_eq_zero.mp (by simpa using hk)).symm⟩
  let f : Fin p → Fin p := fun i ↦ (hex i).choose
  have hf : ∀ i, lam (f i) = star (lam i) := fun i ↦ (hex i).choose_spec
  have hinv : Function.Involutive f := fun i ↦ hinj (by rw [hf (f i), hf i, star_star])
  exact ⟨hinv.toPerm, fun i ↦ by rw [Function.Involutive.coe_toPerm]; exact hf i⟩
/-- Reality of row `0` of `(arEigenMatrix lam)⁻¹` when `lam 0` is real. -/
theorem im_arEigenMatrix_inv_zero_eq_zero {p : ℕ} [NeZero p] {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ j, lam j ≠ 0)
    (hroot : ∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i))
    (him0 : (lam 0).im = 0) (j : Fin p) : ((arEigenMatrix lam)⁻¹ 0 j).im = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_conj_perm_of_roots_arCompanion hinj hroot
  have hstar0 : star (lam 0) = lam 0 := Complex.conj_eq_iff_im.mpr him0
  have hσ0 : σ 0 = 0 := hinj (by rw [hσ 0, hstar0])
  rw [arEigenMatrix_inv_apply hinj hne 0 j]
  let L₀ : ℂ[X] := ∏ l ∈ Finset.univ.erase (0 : Fin p),
    ((Polynomial.X - Polynomial.C (lam l)⁻¹) * Polynomial.C ((lam 0)⁻¹ - (lam l)⁻¹)⁻¹)
  suffices hL₀ : Polynomial.map (starRingEnd ℂ) L₀ = L₀ by
    have hcoeff := congrArg (fun P : ℂ[X] ↦ P.coeff j.val) hL₀
    rw [Polynomial.coeff_map] at hcoeff; exact Complex.conj_eq_iff_im.mp hcoeff
  dsimp only [L₀]; rw [Polynomial.map_prod]
  have hterm : ∀ l ∈ Finset.univ.erase (0 : Fin p), Polynomial.map (starRingEnd ℂ)
        ((Polynomial.X - Polynomial.C (lam l)⁻¹) * Polynomial.C ((lam 0)⁻¹ - (lam l)⁻¹)⁻¹) =
      (Polynomial.X - Polynomial.C (lam (σ l))⁻¹) *
        Polynomial.C ((lam 0)⁻¹ - (lam (σ l))⁻¹)⁻¹ := fun l _ ↦ by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      map_inv₀, map_sub]
    change (Polynomial.X - Polynomial.C (star (lam l))⁻¹) *
      Polynomial.C ((star (lam 0))⁻¹ - (star (lam l))⁻¹)⁻¹ = _; rw [← hσ l, hstar0]
  rw [Finset.prod_congr rfl hterm]
  refine Finset.prod_bij (fun l _ ↦ σ l) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hl ⊢
    exact ⟨fun h ↦ hl.1 (σ.injective (h.trans hσ0.symm)), Finset.mem_univ _⟩
  · rw [Finset.mem_erase] at hb ⊢
    exact ⟨fun h ↦ hb.1 (by simpa [hσ0] using congrArg σ h), Finset.mem_univ _⟩

private lemma prod_one_sub_div_re_pos_of_conj_inv {p : ℕ} [NeZero p] {lam : Fin p → ℂ}
    (hinj : Function.Injective lam) {σ : Equiv.Perm (Fin p)} (hσ : ∀ i, lam (σ i) = star (lam i))
    (h0 : lam 0 = 1 ∨ lam 0 = -1) (hsub : ∀ j : Fin p, j ≠ 0 → ‖lam j‖ < 1) :
    ∀ (n : ℕ) (s : Finset (Fin p)), s.card = n → (0 : Fin p) ∉ s → (∀ l ∈ s, σ l ∈ s) →
      (∏ l ∈ s, (1 - lam l / lam 0)).im = 0 ∧ 0 < (∏ l ∈ s, (1 - lam l / lam 0)).re := by
  classical
  have hinvol : ∀ x : Fin p, σ (σ x) = x := fun x ↦ hinj (by rw [hσ (σ x), hσ x, star_star])
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hcard h0s hinv; rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    · have hl0 : l ≠ 0 := fun h ↦ h0s (h ▸ hl)
      have hnorm0 : ‖lam 0‖ = 1 := by rcases h0 with h | h <;> simp [h]
      have hstar0 : star (lam 0) = lam 0 := by rcases h0 with h | h <;> simp [h]
      have hq_lt : ‖lam l / lam 0‖ < 1 := by rw [norm_div, hnorm0, div_one]; exact hsub l hl0
      by_cases hfix : σ l = l
      · let s' := s.erase l
        obtain ⟨him', hre'⟩ := ih s'.card (hcard ▸ Finset.card_erase_lt_of_mem hl) s' rfl
          (fun h ↦ h0s (Finset.mem_of_mem_erase h)) (fun m hm ↦ by
            rw [Finset.mem_erase] at hm ⊢
            exact ⟨fun h ↦ hm.1 (σ.injective (h.trans hfix.symm)), hinv m hm.2⟩)
        rw [← Finset.mul_prod_erase s _ hl]
        have himf : (1 - lam l / lam 0).im = 0 := by
          have hl_eq : lam l = star (lam l) := by rw [← hσ l, hfix]
          apply Complex.conj_eq_iff_im.mp; rw [map_sub, map_one, map_div₀]
          change 1 - star (lam l) / star (lam 0) = 1 - lam l / lam 0; rw [← hl_eq, hstar0]
        have href : 0 < (1 - lam l / lam 0).re := by
          have := Complex.re_le_norm (lam l / lam 0)
          simp only [Complex.sub_re, Complex.one_re]; linarith
        change ((1 - lam l / lam 0) * ∏ x ∈ s', (1 - lam x / lam 0)).im = 0 ∧
          0 < ((1 - lam l / lam 0) * ∏ x ∈ s', (1 - lam x / lam 0)).re
        exact ⟨by rw [Complex.mul_im, himf, him']; ring,
          by rw [Complex.mul_re, himf, him', mul_zero, sub_zero]; exact mul_pos href hre'⟩
      · let s₁ := s.erase l; have hσl_s₁ : σ l ∈ s₁ := Finset.mem_erase.mpr ⟨hfix, hinv l hl⟩
        let s' := s₁.erase (σ l)
        obtain ⟨him', hre'⟩ := ih s'.card
          (hcard ▸ (Finset.card_erase_lt_of_mem hσl_s₁).trans (Finset.card_erase_lt_of_mem hl))
          s' rfl (fun h ↦ h0s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))) fun m hm ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hm ⊢
            refine ⟨fun h ↦ hm.2.1 (σ.injective h), ⟨fun h ↦ hm.1 ?_, hinv m hm.2.2⟩⟩
            simpa [hinvol] using congrArg σ h
        rw [← Finset.mul_prod_erase s _ hl, ← Finset.mul_prod_erase s₁ _ hσl_s₁, ← mul_assoc]
        let w : ℂ := 1 - lam l / lam 0
        have hw_ne : w ≠ 0 := fun hw0 ↦
          lt_irrefl (1 : ℝ) (by have h := (sub_eq_zero.mp hw0).symm; rwa [h, norm_one] at hq_lt)
        have hw_conj : 1 - lam (σ l) / lam 0 = (starRingEnd ℂ) w := by
          dsimp only [w]; rw [map_sub, map_one, map_div₀]
          change 1 - lam (σ l) / lam 0 = 1 - star (lam l) / star (lam 0); rw [hσ l, hstar0]
        change (w * (1 - lam (σ l) / lam 0) * ∏ x ∈ s', (1 - lam x / lam 0)).im = 0 ∧
          0 < (w * (1 - lam (σ l) / lam 0) * ∏ x ∈ s', (1 - lam x / lam 0)).re
        rw [hw_conj, Complex.mul_conj]
        exact ⟨by simp [Complex.mul_im, him'], by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_pos (Complex.normSq_pos.mpr hw_ne) hre'⟩

/-- Positivity of `((arEigenMatrix lam)⁻¹ 0 0).re` under a single real unit root. -/
theorem re_arEigenMatrix_inv_zero_zero_pos {p : ℕ} [NeZero p] {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ j, lam j ≠ 0)
    (hroot : ∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i))
    (h0 : lam 0 = 1 ∨ lam 0 = -1) (hsub : ∀ j : Fin p, j ≠ 0 → ‖lam j‖ < 1) :
    0 < ((arEigenMatrix lam)⁻¹ 0 0).re := by
  classical
  obtain ⟨σ, hσ⟩ := exists_conj_perm_of_roots_arCompanion hinj hroot
  have hstar0 : star (lam 0) = lam 0 := by rcases h0 with h | h <;> simp [h]
  have hσ0 : σ 0 = 0 := hinj (by rw [hσ 0, hstar0])
  obtain ⟨him_prod, hre_prod⟩ := prod_one_sub_div_re_pos_of_conj_inv hinj hσ h0 hsub _
    (Finset.univ.erase 0) rfl (Finset.notMem_erase 0 Finset.univ) fun l hl ↦ by
      rw [Finset.mem_erase] at hl ⊢
      exact ⟨fun h ↦ hl.1 (σ.injective (h.trans hσ0.symm)), Finset.mem_univ _⟩
  let z : ℂ := ∏ l ∈ Finset.univ.erase (0 : Fin p), (1 - lam l / lam 0)
  have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [z, him_prod]
  have hinv_eq : (arEigenMatrix lam)⁻¹ 0 0 = z⁻¹ := by
    rw [arEigenMatrix_inv_apply_zero hinj hne 0]
    have hcard : (Finset.univ.erase (0 : Fin p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    rw [show (-lam 0) ^ (p - 1) = ∏ _l ∈ Finset.univ.erase (0 : Fin p), (-lam 0) by
      rw [Finset.prod_const, hcard], ← Finset.prod_div_distrib]
    dsimp only [z]; rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hl0 : lam l ≠ lam 0 := hinj.ne (Finset.ne_of_mem_erase hl)
    have := hne 0; have := sub_ne_zero.mpr hl0; have := sub_ne_zero.mpr hl0.symm
    rw [show 1 - lam l / lam 0 = (lam 0 - lam l) / lam 0 by field_simp, inv_div]; field_simp; ring
  rw [hinv_eq, hz_eq, ← Complex.ofReal_inv, Complex.ofReal_re]; exact inv_pos.mpr hre_prod

/-- Complex rank-one limit projector `A* = P(λ) * K_p * P(λ)⁻¹`. -/
noncomputable def arLimitProj {p : ℕ} [NeZero p] (lam : Fin p → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  arEigenMatrix lam * arProjFirst p ℂ * (arEigenMatrix lam)⁻¹
/-- Real-part projection `Re(A*)` of `arLimitProj lam`. -/
noncomputable def arRealLimitProj {p : ℕ} [NeZero p] (lam : Fin p → ℂ) : Matrix (Fin p) (Fin p) ℝ :=
  (arLimitProj lam).map Complex.re
section LimitProj
variable {p : ℕ} [NeZero p]
theorem arLimitProj_def (lam : Fin p → ℂ) :
    arLimitProj lam = arEigenMatrix lam * arProjFirst p ℂ * (arEigenMatrix lam)⁻¹ := by rfl
theorem arLimitProj_apply (lam : Fin p → ℂ) (i j : Fin p) :
    arLimitProj lam i j = (lam 0)⁻¹ ^ i.val * (arEigenMatrix lam)⁻¹ 0 j := by
  rw [arLimitProj_def, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]; · simp
    · intro k _ hk0; simp [hk0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · intro k _ hk0
    rw [show (arEigenMatrix lam * arProjFirst p ℂ) i k = 0 by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk0], zero_mul]
  · intro h; exact absurd (Finset.mem_univ 0) h
theorem arRealLimitProj_def (lam : Fin p → ℂ) :
    arRealLimitProj lam = (arLimitProj lam).map Complex.re := by rfl
@[simp, grind =] theorem arRealLimitProj_apply (lam : Fin p → ℂ) (i j : Fin p) :
    arRealLimitProj lam i j = (arLimitProj lam i j).re := by rfl
theorem map_ofReal_arRealLimitProj {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ j, lam j ≠ 0)
    (hroot : ∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i))
    (him0 : (lam 0).im = 0) : (arRealLimitProj lam).map Complex.ofReal = arLimitProj lam := by
  ext i j; simp only [Matrix.map_apply, arRealLimitProj_apply]
  have him_entry : (arLimitProj lam i j).im = 0 := by
    rw [arLimitProj_apply]
    have h0 : lam 0 = ((lam 0).re : ℂ) := by apply Complex.ext <;> simp [him0]
    have him_pow : ((lam 0)⁻¹ ^ i.val).im = 0 := by
      rw [h0, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_im]
    rw [Complex.mul_im, him_pow, im_arEigenMatrix_inv_zero_eq_zero hinj hne hroot him0 j]; ring
  apply Complex.ext <;> simp [him_entry]
theorem arLimitProj_mul_arProjFirst_mul_transpose_apply (lam : Fin p → ℂ) (i j : Fin p) :
    (arLimitProj lam * arProjFirst p ℂ * (arLimitProj lam)ᵀ) i j =
      ((arEigenMatrix lam)⁻¹ 0 0) ^ 2 * (lam 0)⁻¹ ^ (i.val + j.val) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp only [arProjFirst_apply, and_self, ↓reduceIte, mul_one, transpose_apply,
        arLimitProj_apply, pow_add]; ring
    · intro k _ hk0; simp [hk0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · intro k _ hk0
    rw [show (arLimitProj lam * arProjFirst p ℂ) i k = 0 by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk0], zero_mul]
  · intro h; exact absurd (Finset.mem_univ 0) h
end LimitProj

/-! ### 4. Standing hypotheses `(H₁)`–`(H₃)` and continuous eigenvalue branch -/

private lemma exists_sep_radius_fin {p : ℕ} {lam : Fin p → ℂ} (hinj : Function.Injective lam)
    (j : Fin p) {K : ℝ} (hK : 0 < K) :
    ∃ r > 0, r < K ∧ ∀ i : Fin p, i ≠ j → 3 * r ≤ dist (lam i) (lam j) := by
  classical
  let s := (Finset.univ : Finset (Fin p)).erase j
  rcases s.eq_empty_or_nonempty with hs_emp | hs_ne
  · refine ⟨K / 2, by linarith, by linarith, fun i hij ↦ ?_⟩
    have : i ∈ s := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩; simp [hs_emp] at this
  · let δ := s.inf' hs_ne fun i ↦ dist (lam i) (lam j)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun i hi ↦
      dist_pos.mpr (hinj.ne (Finset.ne_of_mem_erase hi))
    refine ⟨min (K / 2) (δ / 3), by positivity, (min_le_left _ _).trans_lt (by linarith),
      fun i hij ↦ ?_⟩
    have := Finset.inf'_le (f := fun i ↦ dist (lam i) (lam j))
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    linarith [min_le_right (K / 2) (δ / 3)]

section Hypotheses
variable {p : ℕ} [NeZero p]

/-- Hypothesis `(H₁)`: companion convergence, non-zero top-right limit entry, and distinct
`arEigenLe`-sorted eigenvalues `lam` of `arCompanion θ` with `‖lam 0‖ = 1`. -/
def IsHypH1 (θSeq : ℕ → Fin p → ℝ) (θ : Fin p → ℝ) (lam : Fin p → ℂ) : Prop :=
  Tendsto (fun n ↦ arCompanion (θSeq n)) atTop (𝓝 (arCompanion θ)) ∧
    θ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.zero_lt_one⟩ ≠ 0 ∧ Function.Injective lam ∧
    (∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i)) ∧
    (∀ i j, i ≤ j → arEigenLe (lam i) (lam j)) ∧ ‖lam 0‖ = 1
theorem isHypH1_def (θSeq : ℕ → Fin p → ℝ) (θ : Fin p → ℝ) (lam : Fin p → ℂ) :
    IsHypH1 θSeq θ lam = (Tendsto (fun n ↦ arCompanion (θSeq n)) atTop (𝓝 (arCompanion θ)) ∧
      θ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.zero_lt_one⟩ ≠ 0 ∧ Function.Injective lam ∧
      (∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i)) ∧
      (∀ i j, i ≤ j → arEigenLe (lam i) (lam j)) ∧ ‖lam 0‖ = 1) := by rfl
@[simp, grind =] theorem isHypH1_iff {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} :
    IsHypH1 θSeq θ lam ↔ (Tendsto (fun n ↦ arCompanion (θSeq n)) atTop (𝓝 (arCompanion θ)) ∧
      θ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.zero_lt_one⟩ ≠ 0 ∧ Function.Injective lam ∧
      (∀ i, ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (lam i)) ∧
      (∀ i j, i ≤ j → arEigenLe (lam i) (lam j)) ∧ ‖lam 0‖ = 1) := by rfl
theorem IsHypH1.tendsto_θSeq {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (h : IsHypH1 θSeq θ lam) : Tendsto θSeq atTop (𝓝 θ) := tendsto_arCompanion_iff.mp h.1
theorem IsHypH1.lam_ne_zero {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (h : IsHypH1 θSeq θ lam) (i : Fin p) : lam i ≠ 0 :=
  fun hi0 ↦ (not_isRoot_charpoly_arCompanion_zero_iff θ).mpr h.2.1 (hi0 ▸ h.2.2.2.1 i)
theorem IsHypH1.norm_lam_pos {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (h : IsHypH1 θSeq θ lam) (i : Fin p) : 0 < ‖lam i‖ := norm_pos_iff.mpr (h.lam_ne_zero i)
theorem IsHypH1.norm_lam_le_one {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (h : IsHypH1 θSeq θ lam) (i : Fin p) : ‖lam i‖ ≤ 1 := by
  have hle := norm_le_of_arEigenLe (h.2.2.2.2.1 0 i (Fin.zero_le i))
  rwa [h.2.2.2.2.2] at hle
theorem IsHypH1.charpoly_eq_prod {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (h : IsHypH1 θSeq θ lam) : ((arCompanion θ).map Complex.ofReal).charpoly =
      ∏ i : Fin p, (Polynomial.X - Polynomial.C (lam i)) :=
  charpoly_map_ofReal_arCompanion_eq_prod h.2.2.1 h.2.2.2.1
theorem IsHypH1.realSpectralRadius_eq_one {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (h : IsHypH1 θSeq θ lam) : realSpectralRadius (arCompanion θ) = 1 := by
  apply le_antisymm
  · obtain ⟨z, hz, hnorm⟩ := exists_isRoot_charpoly_norm_eq_realSpectralRadius (arCompanion θ)
    rw [Polynomial.IsRoot.def, h.charpoly_eq_prod, eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz; have hzi : z = lam i := sub_eq_zero.mp (by simpa using hi)
    rw [← hnorm, hzi]; exact h.norm_lam_le_one i
  · have hle := norm_le_realSpectralRadius_of_isRoot_charpoly (h.2.2.2.1 0)
    rwa [h.2.2.2.2.2] at hle
/-- Hypothesis `(H₂₁)`: single real unit root `lam 0 = ± 1`. -/
def IsHypH21 (lam : Fin p → ℂ) : Prop :=
  (lam 0 = 1 ∨ lam 0 = -1) ∧ ∀ i : Fin p, i ≠ 0 → ‖lam i‖ < 1
theorem isHypH21_def (lam : Fin p → ℂ) :
    IsHypH21 lam = ((lam 0 = 1 ∨ lam 0 = -1) ∧ ∀ i : Fin p, i ≠ 0 → ‖lam i‖ < 1) := by rfl
@[simp, grind =] theorem isHypH21_iff {lam : Fin p → ℂ} :
    IsHypH21 lam ↔ (lam 0 = 1 ∨ lam 0 = -1) ∧ ∀ i : Fin p, i ≠ 0 → ‖lam i‖ < 1 := by rfl
/-- Hypothesis `(H₂₂)`: two opposite real unit roots `lam 0 = 1` and `lam 1 = -1` (`p ≥ 2`). -/
def IsHypH22 (lam : Fin p → ℂ) : Prop :=
  ∃ hp : 2 ≤ p, lam 0 = 1 ∧ lam ⟨1, by omega⟩ = -1 ∧ ∀ i : Fin p, 2 ≤ i.val → ‖lam i‖ < 1
theorem isHypH22_def (lam : Fin p → ℂ) : IsHypH22 lam = (∃ hp : 2 ≤ p, lam 0 = 1 ∧
    lam ⟨1, by omega⟩ = -1 ∧ ∀ i : Fin p, 2 ≤ i.val → ‖lam i‖ < 1) := by rfl
@[simp, grind =] theorem isHypH22_iff {lam : Fin p → ℂ} : IsHypH22 lam ↔ (∃ hp : 2 ≤ p,
    lam 0 = 1 ∧ lam ⟨1, by omega⟩ = -1 ∧ ∀ i : Fin p, 2 ≤ i.val → ‖lam i‖ < 1) := by rfl
/-- Hypothesis `(H₂)`: either `(H₂₁)` or `(H₂₂)`. -/
def IsHypH2 (lam : Fin p → ℂ) : Prop := IsHypH21 lam ∨ IsHypH22 lam
theorem isHypH2_def (lam : Fin p → ℂ) : IsHypH2 lam = (IsHypH21 lam ∨ IsHypH22 lam) := by rfl
@[simp, grind =] theorem isHypH2_iff {lam : Fin p → ℂ} :
    IsHypH2 lam ↔ IsHypH21 lam ∨ IsHypH22 lam := by rfl
end Hypotheses
section HypH3
variable {p : ℕ}
/-- Hypothesis `(H₃)`: nearly-unstable spectral radius `1 - c / v_n < 1` with `1 ≪ v_n ≪ n`. -/
def IsHypH3 (θSeq : ℕ → Fin p → ℝ) (c : ℝ) (v : ℕ → ℝ) : Prop :=
  0 < c ∧ (∀ n ≥ 1, realSpectralRadius (arCompanion (θSeq n)) < 1) ∧
    (∀ n ≥ 1, realSpectralRadius (arCompanion (θSeq n)) = 1 - c / v n) ∧
    Tendsto v atTop atTop ∧ Tendsto (fun n : ℕ ↦ v n / (n : ℝ)) atTop (𝓝 0)
theorem isHypH3_def (θSeq : ℕ → Fin p → ℝ) (c : ℝ) (v : ℕ → ℝ) :
    IsHypH3 θSeq c v = (0 < c ∧ (∀ n ≥ 1, realSpectralRadius (arCompanion (θSeq n)) < 1) ∧
      (∀ n ≥ 1, realSpectralRadius (arCompanion (θSeq n)) = 1 - c / v n) ∧
      Tendsto v atTop atTop ∧ Tendsto (fun n : ℕ ↦ v n / (n : ℝ)) atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem isHypH3_iff {θSeq : ℕ → Fin p → ℝ} {c : ℝ} {v : ℕ → ℝ} :
    IsHypH3 θSeq c v ↔ (0 < c ∧ (∀ n ≥ 1, realSpectralRadius (arCompanion (θSeq n)) < 1) ∧
      (∀ n ≥ 1, realSpectralRadius (arCompanion (θSeq n)) = 1 - c / v n) ∧
      Tendsto v atTop atTop ∧ Tendsto (fun n : ℕ ↦ v n / (n : ℝ)) atTop (𝓝 0)) := by rfl
theorem IsHypH3.le_and_pos {θSeq : ℕ → Fin p → ℝ} {c : ℝ} {v : ℕ → ℝ} (h : IsHypH3 θSeq c v)
    {n : ℕ} (hn : 1 ≤ n) : c ≤ v n ∧ 0 < v n := by
  have hlt1 : 1 - c / v n < 1 := h.2.2.1 n hn ▸ h.2.1 n hn
  have hnonneg : 0 ≤ 1 - c / v n := h.2.2.1 n hn ▸ realSpectralRadius_nonneg _
  have hvn_pos : 0 < v n := (div_pos_iff_of_pos_left h.1).mp (by linarith)
  exact ⟨(div_le_one hvn_pos).mp (by linarith), hvn_pos⟩
theorem IsHypH3.eventually_lt_and_pos {θSeq : ℕ → Fin p → ℝ} {c : ℝ} {v : ℕ → ℝ}
    (h : IsHypH3 θSeq c v) : ∀ᶠ n in atTop, c < v n ∧ 0 < v n := by
  filter_upwards [h.2.2.2.1.eventually_gt_atTop c] with n hlt; exact ⟨hlt, h.1.trans hlt⟩
theorem IsHypH3.tendsto_realSpectralRadius {θSeq : ℕ → Fin p → ℝ} {c : ℝ} {v : ℕ → ℝ}
    (h : IsHypH3 θSeq c v) :
    Tendsto (fun n ↦ realSpectralRadius (arCompanion (θSeq n))) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n ↦ 1 - c / v n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h.2.2.2.1)
  exact hsub.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (h.2.2.1 n hn).symm)
theorem IsHypH3.tendsto_realSpectralRadius_pow_two_mul {θSeq : ℕ → Fin p → ℝ} {c : ℝ} {v : ℕ → ℝ}
    (h : IsHypH3 θSeq c v) :
    Tendsto (fun n : ℕ ↦ (realSpectralRadius (arCompanion (θSeq n))) ^ (2 * n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / v n) atTop atTop := by
    simpa [Pi.inv_def, inv_div] using (tendsto_nhdsWithin_iff.mpr ⟨h.2.2.2.2, by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos (h.le_and_pos hn).2 (Nat.cast_pos.mpr hn)⟩).inv_tendsto_nhdsGT_zero
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * c * ((n : ℝ) / v n)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (by linarith [h.1]) hinv))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ pow_nonneg (realSpectralRadius_nonneg _) _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle_exp : realSpectralRadius (arCompanion (θSeq n)) ≤ Real.exp (-(c / v n)) := by
    rw [h.2.2.1 n hn]; linarith [Real.add_one_le_exp (-(c / v n))]
  calc (realSpectralRadius (arCompanion (θSeq n))) ^ (2 * n)
      ≤ (Real.exp (-(c / v n))) ^ (2 * n) :=
        pow_le_pow_left₀ (realSpectralRadius_nonneg _) hle_exp (2 * n)
    _ = Real.exp (-(2 * c * ((n : ℝ) / v n))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
theorem IsHypH3.sum_realSpectralRadius_pow_two_mul_le {θSeq : ℕ → Fin p → ℝ} {c : ℝ} {v : ℕ → ℝ}
    (h : IsHypH3 θSeq c v) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (realSpectralRadius (arCompanion (θSeq n))) ^ (2 * k)) ≤ v n / c := by
  let ρ := realSpectralRadius (arCompanion (θSeq n))
  have hρ0 : 0 ≤ ρ := realSpectralRadius_nonneg _
  have hρ_eq : 1 - ρ = c / v n := by dsimp [ρ]; linarith [h.2.2.1 n hn]
  have h1_sub : c / v n ≤ 1 - ρ ^ 2 := by
    have hnonneg : 0 ≤ 1 - ρ := by rw [hρ_eq]; exact div_nonneg h.1.le (h.le_and_pos hn).2.le
    calc c / v n = (1 - ρ) * 1 := by rw [hρ_eq, mul_one]
      _ ≤ (1 - ρ) * (1 + ρ) := mul_le_mul_of_nonneg_left (by linarith) hnonneg
      _ = 1 - ρ ^ 2 := by ring
  have hgeom : (1 - ρ ^ 2) * ∑ k ∈ Finset.range n, ρ ^ (2 * k) ≤ 1 := by
    rw [show (∑ k ∈ Finset.range n, ρ ^ (2 * k)) = ∑ k ∈ Finset.range n, (ρ ^ 2) ^ k from
      Finset.sum_congr rfl fun _ _ ↦ by rw [pow_mul], mul_comm, geom_sum_mul_neg]
    linarith [show 0 ≤ (ρ ^ 2) ^ n by positivity]
  calc (∑ k ∈ Finset.range n, ρ ^ (2 * k))
      ≤ 1 / (c / v n) := (le_div_iff₀' (div_pos h.1 (h.le_and_pos hn).2)).mpr
        ((mul_le_mul_of_nonneg_right h1_sub
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _)).trans hgeom)
    _ = v n / c := one_div_div c (v n)
end HypH3
section Hypotheses
variable {p : ℕ} [NeZero p]
theorem roots_charpoly_arCompanion_nonempty (θ : Fin p → ℝ) :
    (((arCompanion θ).map Complex.ofReal).charpoly.roots.toFinset).Nonempty := by
  classical
  obtain ⟨z, hz, -⟩ := exists_isRoot_charpoly_norm_eq_realSpectralRadius (arCompanion θ)
  exact ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
    ((arCompanion θ).map Complex.ofReal).charpoly_monic.ne_zero).mpr hz)⟩
/-- Continuous nearest-root eigenvalue branch of `arCompanion (θSeq n)` tracking `lam`. -/
noncomputable def arEigenBranch (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ) (n : ℕ) : Fin p → ℂ :=
  fun j ↦ by
    classical
    exact (Finset.exists_min_image (((arCompanion (θSeq n)).map
      Complex.ofReal).charpoly.roots.toFinset) (fun z ↦ dist z (lam j))
      (roots_charpoly_arCompanion_nonempty (θSeq n))).choose
theorem arEigenBranch_def (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ) (n : ℕ) :
    arEigenBranch θSeq lam n = fun j ↦ by
      classical
      exact (Finset.exists_min_image (((arCompanion (θSeq n)).map
        Complex.ofReal).charpoly.roots.toFinset) (fun z ↦ dist z (lam j))
        (roots_charpoly_arCompanion_nonempty (θSeq n))).choose := by rfl
theorem isRoot_charpoly_arEigenBranch (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ) (n : ℕ)
    (j : Fin p) :
    ((arCompanion (θSeq n)).map Complex.ofReal).charpoly.IsRoot (arEigenBranch θSeq lam n j) := by
  classical
  have hspec := (Finset.exists_min_image
    (((arCompanion (θSeq n)).map Complex.ofReal).charpoly.roots.toFinset)
    (fun z ↦ dist z (lam j)) (roots_charpoly_arCompanion_nonempty (θSeq n))).choose_spec.1
  exact (Polynomial.mem_roots
    ((arCompanion (θSeq n)).map Complex.ofReal).charpoly_monic.ne_zero).mp
    (Multiset.mem_toFinset.mp hspec)
private lemma dist_arEigenBranch_le_of_isRoot (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (n : ℕ) (j : Fin p) {w : ℂ}
    (hw : ((arCompanion (θSeq n)).map Complex.ofReal).charpoly.IsRoot w) :
    dist (arEigenBranch θSeq lam n j) (lam j) ≤ dist w (lam j) := by
  classical
  exact (Finset.exists_min_image
    (((arCompanion (θSeq n)).map Complex.ofReal).charpoly.roots.toFinset)
    (fun z ↦ dist z (lam j)) (roots_charpoly_arCompanion_nonempty (θSeq n))).choose_spec.2 w
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
      ((arCompanion (θSeq n)).map Complex.ofReal).charpoly_monic.ne_zero).mpr hw))
private lemma analyticOnNhd_poly_eval (Q : ℂ[X]) (S : Set ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ Q.eval z) S := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow i)

/-- Pointwise convergence `arEigenBranch θSeq lam n j → lam j` under `IsHypH1`. -/
theorem tendsto_arEigenBranch {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (j : Fin p) :
    Tendsto (fun n ↦ arEigenBranch θSeq lam n j) atTop (𝓝 (lam j)) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr_pos, hr_lt, hr_sep⟩ := exists_sep_radius_fin hH1.2.2.1 j hε
  let P := ((arCompanion θ).map Complex.ofReal).charpoly; let B : ℝ := (1 + r) ^ p
  have hnorm_t : Tendsto (fun n ↦ B * (p * ‖θSeq n - θ‖)) atTop (𝓝 0) := by
    simpa using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hH1.tendsto_θSeq).const_mul (p : ℝ)).const_mul B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm_t.eventually (gt_mem_nhds (pow_pos hr_pos p)))
  refine ⟨N, fun n hn ↦ ?_⟩; let P_n := ((arCompanion (θSeq n)).map Complex.ofReal).charpoly
  have hrouche : ∀ z ∈ Metric.sphere (lam j) r, ‖P.eval z - P_n.eval z‖ < ‖P.eval z‖ := by
    intro z hz
    have hz_norm : ‖z - lam j‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
    have hP_lb : r ^ p ≤ ‖P.eval z‖ := by
      rw [show P.eval z = ∏ i : Fin p, (z - lam i) from by
        dsimp only [P]; rw [hH1.charpoly_eq_prod, eval_prod]; simp, norm_prod]
      calc r ^ p = ∏ _i : Fin p, r := by simp
        _ ≤ ∏ i : Fin p, ‖z - lam i‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hr_pos.le) fun i _ ↦ by
            by_cases hij : i = j
            · subst hij; exact hz_norm.ge
            · have htri := dist_triangle (lam i) z (lam j)
              rw [dist_comm (lam i) z, dist_eq_norm z (lam i), Metric.mem_sphere.mp hz] at htri
              linarith [hr_sep i hij]
    have hdiff_ub : ‖P.eval z - P_n.eval z‖ ≤ B * (p * ‖θSeq n - θ‖) := by
      have hdiff_eq : P.eval z - P_n.eval z =
          ∑ k : Fin p, ((θSeq n k - θ k : ℝ) : ℂ) * z ^ (p - 1 - k.val) := by
        dsimp only [P, P_n]; rw [charpoly_map_ofReal_arCompanion, charpoly_map_ofReal_arCompanion]
        simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
        rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      have hz_ub : ‖z‖ ≤ 1 + r := by
        calc ‖z‖ = ‖(z - lam j) + lam j‖ := by ring_nf
          _ ≤ ‖z - lam j‖ + ‖lam j‖ := norm_add_le _ _
          _ ≤ 1 + r := by linarith [hH1.norm_lam_le_one j]
      calc ‖P.eval z - P_n.eval z‖ ≤ ∑ k : Fin p,
            ‖((θSeq n k - θ k : ℝ) : ℂ) * z ^ (p - 1 - k.val)‖ := hdiff_eq ▸ norm_sum_le _ _
        _ ≤ ∑ _k : Fin p, ‖θSeq n - θ‖ * B := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, norm_pow]
            exact mul_le_mul (norm_le_pi_norm (θSeq n - θ) k)
              ((pow_le_pow_left₀ (norm_nonneg z) hz_ub _).trans
                (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity) (norm_nonneg _)
        _ = B * (p * ‖θSeq n - θ‖) := by simp [Finset.sum_const]; ring
    exact (hdiff_ub.trans_lt (hN n hn)).trans_le hP_lb
  obtain ⟨w, hw_ball, hw_zero⟩ := (TauCeti.rouche_exists_eq_zero_iff (analyticOnNhd_poly_eval P _)
    (analyticOnNhd_poly_eval P_n _) hrouche).mp
    ⟨lam j, Metric.mem_ball_self hr_pos, (hH1.2.2.2.1 j).eq_zero⟩
  exact (dist_arEigenBranch_le_of_isRoot θSeq lam n j hw_zero).trans_lt
    ((Metric.mem_ball.mp hw_ball).trans hr_lt)

theorem tendsto_arEigenMatrix_arEigenBranch {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} (hH1 : IsHypH1 θSeq θ lam) :
    Tendsto (fun n ↦ arEigenMatrix (arEigenBranch θSeq lam n)) atTop (𝓝 (arEigenMatrix lam)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [arEigenMatrix_apply]
  exact ((tendsto_arEigenBranch hH1 j).inv₀ (hH1.lam_ne_zero j)).pow i.val

theorem tendsto_arEigenMatrix_arEigenBranch_inv {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} (hH1 : IsHypH1 θSeq θ lam) :
    Tendsto (fun n ↦ (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹)
      atTop (𝓝 (arEigenMatrix lam)⁻¹) := by
  have hdet : (arEigenMatrix lam).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arEigenMatrix hH1.2.2.1 hH1.lam_ne_zero))
  exact (continuousAt_matrix_inv _ (by
    rw [show Ring.inverse = (Inv.inv : ℂ → ℂ) from Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet)).tendsto.comp (tendsto_arEigenMatrix_arEigenBranch hH1)

private lemma eventually_arEigenBranch_injective_and_pos {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} (hH1 : IsHypH1 θSeq θ lam) :
    ∀ᶠ n in atTop, Function.Injective (arEigenBranch θSeq lam n) ∧
      (∀ j : Fin p, 0 < ‖arEigenBranch θSeq lam n j‖) := by
  classical
  have hpos_ev := eventually_all.mpr fun j : Fin p ↦
    ((tendsto_arEigenBranch hH1 j).norm).eventually (lt_mem_nhds (hH1.norm_lam_pos j))
  have hinj_ev : ∀ᶠ n in atTop, Function.Injective (arEigenBranch θSeq lam n) := by
    let pairs := (Finset.univ : Finset (Fin p × Fin p)).filter fun ij ↦ ij.1 ≠ ij.2
    rcases pairs.eq_empty_or_nonempty with hp_emp | hp_ne
    · refine Eventually.of_forall fun n i j _ ↦ ?_; by_contra hij
      have : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; simp [hp_emp] at this
    · let δ := pairs.inf' hp_ne fun ij ↦ dist (lam ij.1) (lam ij.2)
      have hδ : 0 < δ := (Finset.lt_inf'_iff hp_ne).mpr fun ij hij ↦
        dist_pos.mpr (hH1.2.2.1.ne (Finset.mem_filter.mp hij).2)
      filter_upwards [eventually_all.mpr fun j : Fin p ↦
        Metric.tendsto_nhds.mp (tendsto_arEigenBranch hH1 j) (δ / 2) (by linarith)] with
        n hn i j hij_eq
      by_contra hij
      have hle_δ : δ ≤ dist (lam i) (lam j) :=
        Finset.inf'_le (f := fun ij : Fin p × Fin p ↦ dist (lam ij.1) (lam ij.2))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
      have htri := dist_triangle (lam i) (arEigenBranch θSeq lam n i) (lam j)
      rw [hij_eq, dist_comm (lam i) (arEigenBranch θSeq lam n j)] at htri
      have hd1 : dist (arEigenBranch θSeq lam n j) (lam i) < δ / 2 := hij_eq ▸ hn i
      have hd2 : dist (arEigenBranch θSeq lam n j) (lam j) < δ / 2 := hn j
      linarith
  filter_upwards [hinj_ev, hpos_ev] with n h1 h2 using ⟨h1, h2⟩

/-- Eventual diagonalization, spectral-radius formula, uniform Frobenius norm bounds, and Frobenius
power bound for `arCompanion (θSeq n)` along `arEigenBranch θSeq lam`. -/
theorem exists_arEigenBranch_diag_and_frobenius_bounds {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH3 : IsHypH3 θSeq c v) :
    ∃ n₀ ≥ 1, ∃ C > 0, ∃ C_pow > 0, ∀ n > n₀,
      Function.Injective (arEigenBranch θSeq lam n) ∧
      (∀ j : Fin p, 0 < ‖arEigenBranch θSeq lam n j‖ ∧ ‖arEigenBranch θSeq lam n j‖ < 1) ∧
      ((arCompanion (θSeq n)).map Complex.ofReal).charpoly =
        (∏ j : Fin p, (Polynomial.X - Polynomial.C (arEigenBranch θSeq lam n j))) ∧
      (arCompanion (θSeq n)).map Complex.ofReal =
        arEigenMatrix (arEigenBranch θSeq lam n) * Matrix.diagonal (arEigenBranch θSeq lam n) *
          (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ ∧
      realSpectralRadius (arCompanion (θSeq n)) =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖arEigenBranch θSeq lam n j‖) ∧
      ‖arEigenMatrix (arEigenBranch θSeq lam n)‖ ≤ C ∧
      ‖(arEigenMatrix (arEigenBranch θSeq lam n))⁻¹‖ ≤ C ∧
      ∀ k : ℕ, ‖arCompanion (θSeq n) ^ k‖ ≤
        C_pow * (realSpectralRadius (arCompanion (θSeq n))) ^ k := by
  let C : ℝ := max 1 (max (‖arEigenMatrix lam‖ + 1) (‖(arEigenMatrix lam)⁻¹‖ + 1))
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let C_pow : ℝ := C ^ 2 * Real.sqrt p
  have hP_ev : ∀ᶠ n in atTop, ‖arEigenMatrix (arEigenBranch θSeq lam n)‖ ≤ C := by
    filter_upwards [((tendsto_arEigenMatrix_arEigenBranch hH1).norm).eventually (gt_mem_nhds
      ((lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))))] with n h using h.le
  have hPinv_ev : ∀ᶠ n in atTop, ‖(arEigenMatrix (arEigenBranch θSeq lam n))⁻¹‖ ≤ C := by
    filter_upwards [((tendsto_arEigenMatrix_arEigenBranch_inv hH1).norm).eventually (gt_mem_nhds
      ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))))] with n h using h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_arEigenBranch_injective_and_pos hH1).and (hP_ev.and hPinv_ev))
  refine ⟨max N 1, le_max_right N 1, C, hC_pos, C_pow,
    mul_pos (pow_pos hC_pos 2) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))), fun n hn ↦ ?_⟩
  obtain ⟨⟨hinj, hpos⟩, hnormP, hnormPinv⟩ := hN n ((le_max_left N 1).trans hn.le)
  let μ := arEigenBranch θSeq lam n; have hne : ∀ j, μ j ≠ 0 := fun j ↦ norm_pos_iff.mp (hpos j)
  have hroot := isRoot_charpoly_arEigenBranch θSeq lam n
  have hchar := charpoly_map_ofReal_arCompanion_eq_prod hinj hroot
  have hdiag := map_ofReal_arCompanion_eq_arEigenMatrix_mul_diagonal_mul_inv hchar hinj hne
  have hsr : realSpectralRadius (arCompanion (θSeq n)) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖μ j‖) := by
    apply le_antisymm
    · obtain ⟨z, hz, hznorm⟩ :=
        exists_isRoot_charpoly_norm_eq_realSpectralRadius (arCompanion (θSeq n))
      rw [Polynomial.IsRoot.def, hchar, eval_prod, Finset.prod_eq_zero_iff] at hz
      obtain ⟨j, -, hj⟩ := hz; have hzj : z = μ j := sub_eq_zero.mp (by simpa using hj)
      rw [← hznorm, hzj]; exact Finset.le_sup' (fun j ↦ ‖μ j‖) (Finset.mem_univ j)
    · exact Finset.sup'_le _ _ fun j _ ↦ norm_le_realSpectralRadius_of_isRoot_charpoly (hroot j)
  refine ⟨hinj, fun j ↦ ⟨hpos j, (norm_le_realSpectralRadius_of_isRoot_charpoly (hroot j)).trans_lt
    (hH3.2.1 n ((le_max_right N 1).trans hn.le))⟩, hchar, hdiag, hsr, hnormP, hnormPinv, fun k ↦ ?_⟩
  let A_c := (arCompanion (θSeq n)).map Complex.ofReal; let P_n := arEigenMatrix μ
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arEigenMatrix hinj hne)
  have hpow_eq : A_c ^ k = P_n * Matrix.diagonal (fun j ↦ (μ j) ^ k) * P_n⁻¹ := by
    induction k with
    | zero => rw [pow_zero, show Matrix.diagonal (fun j : Fin p ↦ μ j ^ 0) = 1 from by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
        Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit]
    | succ m ihm =>
      calc A_c ^ (m + 1) = A_c ^ m * A_c := pow_succ A_c m
        _ = P_n * (Matrix.diagonal (fun j ↦ μ j ^ m) * (P_n⁻¹ * P_n) * Matrix.diagonal μ) *
              P_n⁻¹ := by
            rw [ihm, show A_c = P_n * Matrix.diagonal μ * P_n⁻¹ from hdiag]
            simp only [Matrix.mul_assoc]
        _ = P_n * Matrix.diagonal (fun j ↦ μ j ^ (m + 1)) * P_n⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  have hnorm_map : ‖arCompanion (θSeq n) ^ k‖ = ‖A_c ^ k‖ := by
    have hmp : (arCompanion (θSeq n) ^ k).map Complex.ofReal = A_c ^ k :=
      (Complex.ofRealHom.mapMatrix).map_pow (arCompanion (θSeq n)) k
    rw [← frobenius_norm_map_eq (arCompanion (θSeq n) ^ k) Complex.ofReal Complex.norm_real, hmp]
  let ρ := realSpectralRadius (arCompanion (θSeq n))
  have hρ0 : 0 ≤ ρ := realSpectralRadius_nonneg _
  have hdiag_norm : ‖Matrix.diagonal (fun j ↦ μ j ^ k)‖ ≤ Real.sqrt p * ρ ^ k := by
    rw [frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ0 k), ?_⟩
    calc (∑ j : Fin p, ‖μ j ^ k‖ ^ 2) ≤ ∑ _j : Fin p, (ρ ^ k) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_pow]; exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) k)
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_realSpectralRadius_of_isRoot_charpoly (hroot j)) k) 2
      _ = (Real.sqrt p * ρ ^ k) ^ 2 := by
          simp [Finset.sum_const, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hnorm_map, hpow_eq]
  calc ‖P_n * Matrix.diagonal (fun j ↦ μ j ^ k) * P_n⁻¹‖
      ≤ ‖P_n * Matrix.diagonal (fun j ↦ μ j ^ k)‖ * ‖P_n⁻¹‖ := frobenius_norm_mul _ _
    _ ≤ (‖P_n‖ * ‖Matrix.diagonal (fun j ↦ μ j ^ k)‖) * ‖P_n⁻¹‖ :=
        mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
    _ ≤ (C * (Real.sqrt p * ρ ^ k)) * C := mul_le_mul
        (mul_le_mul hnormP hdiag_norm (norm_nonneg _) hC_pos.le) hnormPinv (norm_nonneg _)
        (mul_nonneg hC_pos.le (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ0 k)))
    _ = C_pow * ρ ^ k := by dsimp [C_pow]; ring
theorem eventually_im_arEigenBranch_eq_zero {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} (hH1 : IsHypH1 θSeq θ lam) {j : Fin p} (him : (lam j).im = 0) :
    ∀ᶠ n in atTop, (arEigenBranch θSeq lam n j).im = 0 := by
  classical
  obtain ⟨r, hr_pos, -, hr_sep⟩ := exists_sep_radius_fin hH1.2.2.1 j one_pos
  filter_upwards [eventually_arEigenBranch_injective_and_pos hH1,
    eventually_all.mpr fun k : Fin p ↦
      Metric.tendsto_nhds.mp (tendsto_arEigenBranch hH1 k) r hr_pos] with n ⟨hinj, _⟩ hdist
  let μ := arEigenBranch θSeq lam n
  have hchar := charpoly_map_ofReal_arCompanion_eq_prod hinj
    (isRoot_charpoly_arEigenBranch θSeq lam n)
  have hsr := isRoot_charpoly_arCompanion_star (isRoot_charpoly_arEigenBranch θSeq lam n j)
  rw [Polynomial.IsRoot.def, hchar, eval_prod, Finset.prod_eq_zero_iff] at hsr
  obtain ⟨k, -, hk⟩ := hsr; have hstar_eq : star (μ j) = μ k := sub_eq_zero.mp (by simpa using hk)
  have hstar_lam : star (lam j) = lam j := Complex.conj_eq_iff_im.mpr him
  have hdist_kj : dist (μ k) (lam j) < r := by
    calc dist (μ k) (lam j) = dist (star (μ j)) (star (lam j)) := by rw [hstar_eq, hstar_lam]
      _ = ‖(starRingEnd ℂ) (μ j - lam j)‖ := by rw [dist_eq_norm, map_sub]; rfl
      _ = dist (μ j) (lam j) := by rw [Complex.norm_conj, ← dist_eq_norm]
      _ < r := hdist j
  have hkj : k = j := by
    by_contra hne; have htri := dist_triangle (lam k) (μ k) (lam j)
    rw [dist_comm (lam k) (μ k)] at htri; have hdk : dist (μ k) (lam k) < r := hdist k
    linarith [hr_sep k hne]
  rw [hkj] at hstar_eq; exact Complex.conj_eq_iff_im.mp hstar_eq
/-- Under `IsHypH1`, `IsHypH21`, and `IsHypH3`, for all large `n`, `arEigenBranch θSeq lam n 0 =
lam 0 * ρ(A_n)`, all other branches have modulus `< ρ(A_n)`, and row `0` of `P_n⁻¹` is real. -/
theorem exists_arEigenBranch_of_isHypH21 {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v) :
    ∃ n₀ ≥ 1, ∀ n > n₀,
      arEigenBranch θSeq lam n 0 = lam 0 * (realSpectralRadius (arCompanion (θSeq n)) : ℂ) ∧
      (∀ j : Fin p, j ≠ 0 →
        ‖arEigenBranch θSeq lam n j‖ < realSpectralRadius (arCompanion (θSeq n))) ∧
      (∀ j : Fin p, ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 j).im = 0) := by
  have him0 : (lam 0).im = 0 := by rcases hH21.1 with h | h <;> simp [h]
  obtain ⟨n₁, hn₁, _, _, _, _, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have hsign_ev : ∀ᶠ n in atTop, (arEigenBranch θSeq lam n 0).re * (lam 0).re > 0 := by
    have hre := (Complex.continuous_re.tendsto _).comp (tendsto_arEigenBranch hH1 0)
    have hsq : (lam 0).re * (lam 0).re = 1 := by rcases hH21.1 with h | h <;> simp [h]
    exact (by simpa [hsq] using hre.mul_const (lam 0).re :
      Tendsto (fun n ↦ (arEigenBranch θSeq lam n 0).re * (lam 0).re) atTop (𝓝 1)).eventually
      (lt_mem_nhds zero_lt_one)
  have hsub_ev : ∀ᶠ n in atTop, ∀ j : Fin p, j ≠ 0 →
      ‖arEigenBranch θSeq lam n j‖ < ‖arEigenBranch θSeq lam n 0‖ := by
    classical
    refine eventually_all.mpr fun j ↦ ?_; by_cases hj0 : j = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hj0 h
    · have hlt : ‖lam j‖ < ‖lam 0‖ := by rw [hH1.2.2.2.2.2]; exact hH21.2 j hj0
      filter_upwards [((tendsto_arEigenBranch hH1 j).norm).eventually (gt_mem_nhds (by
        linarith : ‖lam j‖ < (‖lam j‖ + ‖lam 0‖) / 2)),
        ((tendsto_arEigenBranch hH1 0).norm).eventually (lt_mem_nhds (by
        linarith : (‖lam j‖ + ‖lam 0‖) / 2 < ‖lam 0‖))] with n h1 h2 _ using h1.trans h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_im_arEigenBranch_eq_zero hH1 him0).and (hsign_ev.and hsub_ev))
  refine ⟨max n₁ N, hn₁.trans (le_max_left n₁ N), fun n hn ↦ ?_⟩
  obtain ⟨hinj, hbounds, _, _, hsr, _, _, _⟩ := hdiag_all n ((le_max_left n₁ N).trans_lt hn)
  obtain ⟨him_n0, hsign, hsub⟩ := hN n ((le_max_right n₁ N).trans hn.le)
  let μ := arEigenBranch θSeq lam n
  have hsr0 : realSpectralRadius (arCompanion (θSeq n)) = ‖μ 0‖ := by
    rw [hsr]; refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (fun j ↦ ‖μ j‖) (Finset.mem_univ 0))
    by_cases hj0 : j = 0
    · subst hj0; exact le_rfl
    · exact (hsub j hj0).le
  have hμ0_eq : μ 0 = ((μ 0).re : ℂ) := Complex.ext rfl (by simpa using him_n0)
  have hlead : μ 0 = lam 0 * (realSpectralRadius (arCompanion (θSeq n)) : ℂ) := by
    rw [hsr0, hμ0_eq, Complex.norm_real, Real.norm_eq_abs]; rcases hH21.1 with h0 | h0
    · simp only [h0, Complex.one_re, mul_one] at hsign ⊢; rw [one_mul, abs_of_pos hsign]
    · simp only [h0, Complex.neg_re, Complex.one_re, mul_neg, mul_one] at hsign ⊢
      rw [abs_of_neg (by linarith)]; push_cast; ring
  exact ⟨hlead, fun j hj0 ↦ hsr0 ▸ hsub j hj0, fun j ↦
    im_arEigenMatrix_inv_zero_eq_zero hinj (fun k ↦ norm_pos_iff.mp (hbounds k).1)
      (isRoot_charpoly_arEigenBranch θSeq lam n) him_n0 j⟩

/-- Purely real companion diagonalization for large `n` when all limit eigenvalues of `A` are real.
-/
theorem exists_real_diag_arCompanion_of_im_eq_zero {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} (hH1 : IsHypH1 θSeq θ lam) (him : ∀ j : Fin p, (lam j).im = 0) :
    ∃ n₀ ≥ 1, ∀ n > n₀,
      (∀ j : Fin p, (arEigenBranch θSeq lam n j).im = 0) ∧
      Function.Injective (fun j ↦ (arEigenBranch θSeq lam n j).re) ∧
      (∀ j : Fin p, (arEigenBranch θSeq lam n j).re ≠ 0) ∧
      (arCompanion (θSeq n)).charpoly =
        (∏ j : Fin p, (Polynomial.X - Polynomial.C ((arEigenBranch θSeq lam n j).re))) ∧
      arCompanion (θSeq n) =
        arEigenMatrix (fun j ↦ (arEigenBranch θSeq lam n j).re) *
          Matrix.diagonal (fun j ↦ (arEigenBranch θSeq lam n j).re) *
          (arEigenMatrix (fun j ↦ (arEigenBranch θSeq lam n j).re))⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_arEigenBranch_injective_and_pos hH1).and
    (eventually_all.mpr fun j : Fin p ↦ eventually_im_arEigenBranch_eq_zero hH1 (him j)))
  refine ⟨max N 1, le_max_right N 1, fun n hn ↦ ?_⟩
  obtain ⟨⟨hinj, hpos⟩, him_n⟩ := hN n ((le_max_left N 1).trans hn.le)
  let μReal : Fin p → ℝ := fun j ↦ (arEigenBranch θSeq lam n j).re
  have hcoe : ∀ j, (μReal j : ℂ) = arEigenBranch θSeq lam n j := fun j ↦ by
    apply Complex.ext <;> simp [μReal, him_n j]
  have hinj_r : Function.Injective μReal := fun i j hij ↦ hinj (by rw [← hcoe i, ← hcoe j, hij])
  have hne_r : ∀ j, μReal j ≠ 0 := fun j hj0 ↦
    (norm_pos_iff.mp (hpos j)) (by rw [← hcoe j, hj0, Complex.ofReal_zero])
  have hchar_c := charpoly_map_ofReal_arCompanion_eq_prod hinj
    (isRoot_charpoly_arEigenBranch θSeq lam n)
  have hchar_r : (arCompanion (θSeq n)).charpoly =
      ∏ j : Fin p, (Polynomial.X - Polynomial.C (μReal j)) := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    have hmap : (arCompanion (θSeq n)).map Complex.ofRealHom =
        (arCompanion (θSeq n)).map Complex.ofReal := by rfl
    rw [← charpoly_map, hmap, hchar_c, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [hcoe j]
  exact ⟨him_n, hinj_r, hne_r, hchar_r,
    arCompanion_eq_arEigenMatrix_mul_diagonal_mul_inv hchar_r hinj_r hne_r⟩

/-- Strict modulus ordering along `arEigenBranch` when limit moduli are strictly separated. -/
theorem exists_arEigenBranch_strict_norm_mono {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ}
    {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ} (hH1 : IsHypH1 θSeq θ lam) (hH3 : IsHypH3 θSeq c v)
    (hsep : ∀ i j : Fin p, i < j → ‖lam j‖ < ‖lam i‖) :
    ∃ n₀ ≥ 1, ∀ n > n₀,
      (∀ j : Fin p, 0 < ‖arEigenBranch θSeq lam n j‖ ∧ ‖arEigenBranch θSeq lam n j‖ < 1) ∧
      ∀ i j : Fin p, i < j → ‖arEigenBranch θSeq lam n j‖ < ‖arEigenBranch θSeq lam n i‖ := by
  obtain ⟨n₁, hn₁, _, _, _, _, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have hsep_ev : ∀ᶠ n in atTop, ∀ i j : Fin p, i < j →
      ‖arEigenBranch θSeq lam n j‖ < ‖arEigenBranch θSeq lam n i‖ := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_; by_cases hij : i < j
    · have hlt := hsep i j hij
      filter_upwards [((tendsto_arEigenBranch hH1 j).norm).eventually (gt_mem_nhds (by
        linarith : ‖lam j‖ < (‖lam j‖ + ‖lam i‖) / 2)),
        ((tendsto_arEigenBranch hH1 i).norm).eventually (lt_mem_nhds (by
        linarith : (‖lam j‖ + ‖lam i‖) / 2 < ‖lam i‖))] with n h1 h2 _ using h1.trans h2
    · exact Eventually.of_forall fun _ h ↦ absurd h hij
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsep_ev
  refine ⟨max n₁ N, hn₁.trans (le_max_left n₁ N), fun n hn ↦ ?_⟩
  exact ⟨(hdiag_all n ((le_max_left n₁ N).trans_lt hn)).2.1, hN n ((le_max_right n₁ N).trans hn.le)⟩

end Hypotheses
end Papers.arxiv_2211_03385
