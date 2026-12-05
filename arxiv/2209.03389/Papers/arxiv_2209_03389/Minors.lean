module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Leading and Shifted Minors, Gauss–Bruhat LU Criterion, and Gelfand–Tsetlin Recursions
Minor-determinant calculus underlying explicit Gauss–Bruhat factorizations of `GL_n` in
`arXiv:2209.03389v1` (no source discrepancies in this module). Uses
`Matrix.leadingPrincipalMinor` from
`PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower`.

## Main declarations
* `shiftedPrincipalMinor`, `det_submatrix_mul_eq_sum`: shifted principal minors and Cauchy–Binet
  submatrix identity.
* `exists_lu_iff_leadingPrincipalMinor_ne_zero`, `exists_lu_subgroups_iff`, `lu_unique`,
  `lu_diag_eq_div`, `lu_superdiag_eq_div`: Gauss–Bruhat LU criterion and factor formulas.
* `gtLayer`, `gtWord`, `antiDiagMatrix`, `cyclicShiftMatrix`: Gelfand–Tsetlin words and Weyl
  matrices `w₀^{(n)}`, `w₁`.
* `leadingPrincipalMinor_gtWord_mul_antiDiag`, `shiftedPrincipalMinor_gtWord_mul_antiDiag`,
  `shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_sum_prod`,
  `exists_lu_gtWord_mul_antiDiag_iff`, `exists_lu_gtWord_mul_antiDiag_eq`,
  `leadingPrincipalMinor_gtWord_mul_diag_antiDiag`,
  `shiftedPrincipalMinor_div_leading_gtWord_mul_diag_antiDiag`,
  `exists_lu_gtWord_mul_diag_antiDiag_iff`: minors and LU formulas for `u^{(n)} w₀^{(n)}` and
  `u^{(n)} a w₀^{(n)}` (Props. 4.1, 5.1; Thms. 5.1–5.3).
-/
@[expose] public section
namespace Papers.arxiv_2209_03389
open Matrix (leadingPrincipalMinor leadingPrincipalSubmatrix)
open scoped BigOperators Matrix
/-! ### 1. Leading and shifted principal minors and block Cauchy–Binet -/
section Minors
/-- Order embedding `Fin m ↪o Fin n` induced by `Fin.castLE`. -/
def castLEOrderEmb {m n : ℕ} (h : m ≤ n) : Fin m ↪o Fin n where
  toFun := Fin.castLE h; inj' := Fin.castLE_injective h; map_rel_iff' := Iff.rfl
@[simp] lemma castLEOrderEmb_apply {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    castLEOrderEmb h i = Fin.castLE h i := rfl
theorem leadingPrincipalMinor_mul_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) {p : ℕ} (hp : p ≤ n) :
    (M * Matrix.diagonal d).leadingPrincipalMinor hp =
      M.leadingPrincipalMinor hp * ∏ j : Fin p, d (Fin.castLE hp j) := by
  rw [Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalSubmatrix_def, Matrix.leadingPrincipalSubmatrix_def,
    show (M * Matrix.diagonal d).submatrix (Fin.castLE hp) (Fin.castLE hp) =
      (M.submatrix (Fin.castLE hp) (Fin.castLE hp)) *
        Matrix.diagonal (d ∘ Fin.castLE hp) from by ext a b; simp [Matrix.mul_diagonal],
    Matrix.det_mul, Matrix.det_diagonal]; rfl
/-- The strictly increasing column selection `[0, ..., k - 1, k + 1]` inside `Fin n`. -/
def shiftedColEmb {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) : Fin (k.val + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ if hj : j.val < k.val then ⟨j.val, by omega⟩ else ⟨k.val + 1, hk⟩) (fun a b hab ↦ by
      dsimp only; by_cases ha : a.val < k.val <;> by_cases hb : b.val < k.val
      · simp only [ha, hb, ↓reduceDIte, Fin.lt_def] at hab ⊢; exact hab
      · simp only [ha, hb, ↓reduceDIte, Fin.lt_def]; omega
      · exact False.elim (ha ((Fin.lt_def.mp hab).trans hb))
      · exact False.elim ((Fin.lt_def.mp hab).ne (by omega)))
@[simp] lemma shiftedColEmb_apply_lt {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) (j : Fin (k.val + 1))
    (hj : j.val < k.val) : shiftedColEmb k hk j = ⟨j.val, by omega⟩ := by
  change (if hj' : j.val < k.val then (⟨j.val, by omega⟩ : Fin n) else ⟨k.val + 1, hk⟩) = _
  simp only [hj, ↓reduceDIte]
@[simp] lemma shiftedColEmb_apply_last {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    shiftedColEmb k hk (Fin.last k.val) = ⟨k.val + 1, hk⟩ := by
  change (if hj' : (Fin.last k.val).val < k.val then (⟨_, _⟩ : Fin n) else ⟨k.val + 1, hk⟩) = _
  simp
lemma shiftedColEmb_apply_castSucc {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (j : Fin k.val) : shiftedColEmb k hk j.castSucc = ⟨j.val, by omega⟩ :=
  shiftedColEmb_apply_lt k hk j.castSucc j.isLt
/-- The `(k + 1) × (k + 1)` shifted principal minor replacing column `k` with `k + 1`. -/
def shiftedPrincipalMinor {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (k : Fin n) (hk : k.val + 1 < n) : R :=
  (M.submatrix (Fin.castLE (by omega : k.val + 1 ≤ n)) (shiftedColEmb k hk)).det
theorem shiftedPrincipalMinor_def {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (k : Fin n) (hk : k.val + 1 < n) : shiftedPrincipalMinor M k hk =
      (M.submatrix (Fin.castLE (by omega : k.val + 1 ≤ n)) (shiftedColEmb k hk)).det := rfl
theorem shiftedPrincipalMinor_zero {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (k : Fin n) (hk0 : k.val = 0) (hk : k.val + 1 < n) :
    shiftedPrincipalMinor M k hk = M ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [shiftedPrincipalMinor_def]; let e : Fin 1 ≃ Fin (k.val + 1) := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one, Matrix.submatrix_apply,
    Matrix.submatrix_apply, show Fin.castLE (by omega : k.val + 1 ≤ n) (e 0) = ⟨0, by omega⟩
      from by ext; simp [e], show shiftedColEmb k hk (e 0) = ⟨1, by omega⟩ from by
      rw [show e 0 = Fin.last k.val from by ext; simp [e, hk0], shiftedColEmb_apply_last]
      ext; simp [hk0]]
theorem shiftedPrincipalMinor_mul_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (k : Fin n) (hk : k.val + 1 < n) :
    shiftedPrincipalMinor (M * Matrix.diagonal d) k hk =
      shiftedPrincipalMinor M k hk * ∏ j : Fin (k.val + 1), d (shiftedColEmb k hk j) := by
  rw [shiftedPrincipalMinor_def, shiftedPrincipalMinor_def, show (M * Matrix.diagonal d).submatrix
      (Fin.castLE (by omega : k.val + 1 ≤ n)) (shiftedColEmb k hk) =
      (M.submatrix (Fin.castLE (by omega : k.val + 1 ≤ n)) (shiftedColEmb k hk)) *
        Matrix.diagonal (d ∘ shiftedColEmb k hk) from by ext a b; simp [Matrix.mul_diagonal],
    Matrix.det_mul, Matrix.det_diagonal]; rfl
/-- **Cauchy–Binet formula for arbitrary row and column index maps.** -/
theorem det_submatrix_mul_eq_sum_fun {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (r c : Fin m → Fin n) : ((A * B).submatrix r c).det =
      ∑ e : Fin m ↪o Fin n, (A.submatrix r e).det * (B.submatrix e c).det := by
  rw [show (A * B).submatrix r c = A.submatrix r id * B.submatrix id c from by
    ext i j; simp [Matrix.mul_apply], Matrix.det_mul_eq_sum_fin_orderEmb]; rfl
/-- **Cauchy–Binet formula for matrix subblocks** indexed by order embeddings. -/
theorem det_submatrix_mul_eq_sum {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (r c : Fin m ↪o Fin n) : ((A * B).submatrix r c).det =
      ∑ e : Fin m ↪o Fin n, (A.submatrix r e).det * (B.submatrix e c).det :=
  det_submatrix_mul_eq_sum_fun A B r c
end Minors

/-! ### 2. Triangular factorization, minor formulas, and the Gauss–Bruhat LU criterion -/
section LUFactorization
private lemma strictMono_fin_self {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) (p : Fin m) :
    f p = p := by
  have hrev : StrictMono fun x : Fin m ↦ Fin.rev (f (Fin.rev x)) := fun _ _ hab ↦
    Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  exact le_antisymm (by simpa [Fin.rev_rev] using Fin.rev_le_rev.mp (hrev.id_le (Fin.rev p)))
    (hf.id_le p)
private lemma orderEmb_eq_castLE {m n : ℕ} (hmn : m ≤ n) (e : Fin m ↪o Fin n)
    (hlt : ∀ p : Fin m, (e p).val < m) : e = castLEOrderEmb hmn := by
  let f : Fin m → Fin m := fun p ↦ ⟨(e p).val, hlt p⟩; exact RelEmbedding.ext fun p ↦ Fin.ext
    ((congrArg Fin.val (strictMono_fin_self f (fun _ _ hab ↦ e.strictMono hab) p)).trans (by simp))
theorem leadingPrincipalMinor_mul_of_lu {n : ℕ} {R : Type*} [CommRing R]
    {L U : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperUnitriangular)
    {p : ℕ} (hp : p ≤ n) :
    (L * U).leadingPrincipalMinor hp = ∏ j : Fin p, L (Fin.castLE hp j) (Fin.castLE hp j) := by
  rw [Matrix.leadingPrincipalMinor_def, hU.isUpperTriangular.leadingPrincipalSubmatrix_mul L hp,
    Matrix.det_mul, ← Matrix.leadingPrincipalMinor_def, ← Matrix.leadingPrincipalMinor_def,
    hU.isUpperTriangular.leadingPrincipalMinor hp,
    Finset.prod_eq_one (fun j _ ↦ hU.apply_diag _), mul_one, hL.leadingPrincipalMinor hp]
theorem leadingPrincipalMinor_succ_eq_mul_of_lu {n : ℕ} {R : Type*} [CommRing R]
    {L U : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperUnitriangular)
    (i : Fin n) : (L * U).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) =
      (L * U).leadingPrincipalMinor i.isLt.le * L i i := by
  rw [leadingPrincipalMinor_mul_of_lu hL hU, leadingPrincipalMinor_mul_of_lu hL hU,
    Fin.prod_univ_castSucc]; rfl
theorem shiftedPrincipalMinor_mul_of_lu {n : ℕ} {R : Type*} [CommRing R]
    {L U : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperUnitriangular)
    (k : Fin n) (hk : k.val + 1 < n) : shiftedPrincipalMinor (L * U) k hk =
      (L * U).leadingPrincipalMinor hk.le * U k ⟨k.val + 1, hk⟩ := by
  let r : Fin (k.val + 1) ↪o Fin n := castLEOrderEmb hk.le
  let c : Fin (k.val + 1) ↪o Fin n := shiftedColEmb k hk
  rw [shiftedPrincipalMinor_def]; change ((L * U).submatrix r c).det = _
  rw [det_submatrix_mul_eq_sum L U r c]
  have hvanish : ∀ e : Fin (k.val + 1) ↪o Fin n, e ≠ r →
      (L.submatrix r e).det * (U.submatrix e c).det = 0 := fun e he ↦ by
    have hex : ∃ p : Fin (k.val + 1), k.val + 1 ≤ (e p).val := by
      by_contra hle; push Not at hle; exact he (orderEmb_eq_castLE _ e hle)
    obtain ⟨p, hp⟩ := hex
    have hlast : k.val + 1 ≤ (e (Fin.last k.val)).val := hp.trans (e.monotone (Fin.le_last p))
    rw [Matrix.det_eq_zero_of_column_eq_zero (Fin.last k.val) fun a ↦
      hL (Fin.lt_def.mpr (lt_of_lt_of_le a.isLt hlast)), zero_mul]
  rw [Finset.sum_eq_single r (fun e _ he ↦ hvanish e he) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  have hLdet : (L.submatrix r r).det = (L * U).leadingPrincipalMinor hk.le := by
    rw [leadingPrincipalMinor_mul_of_lu hL hU hk.le, ← hL.leadingPrincipalMinor hk.le,
      Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalSubmatrix_def]; rfl
  have hUtri : (U.submatrix r c).IsUpperTriangular := fun a b hba ↦ by
    have hba' : b.val < a.val := Fin.lt_def.mp hba
    rw [Matrix.submatrix_apply]; apply hU.isUpperTriangular
    simp only [r, c, castLEOrderEmb_apply, shiftedColEmb_apply_lt k hk b (by omega), Fin.lt_def]
    exact hba'
  have hUdet : (U.submatrix r c).det = U k ⟨k.val + 1, hk⟩ := by
    rw [Matrix.det_of_isUpperTriangular hUtri, Fin.prod_univ_castSucc, Finset.prod_eq_one fun j _ ↦
      by simp only [Matrix.submatrix_apply, r, c, castLEOrderEmb_apply,
        shiftedColEmb_apply_castSucc]; exact hU.apply_diag ⟨j.val, by omega⟩, one_mul]
    simp [Matrix.submatrix_apply, r, c]; rfl
  rw [hLdet, hUdet]
/-- Uniqueness of the `L * U` factorization over a commutative ring when `L₂` has unit diagonal. -/
theorem lu_unique_of_isUnit {n : ℕ} {R : Type*} [CommRing R]
    {L₁ L₂ U₁ U₂ : Matrix (Fin n) (Fin n) R} (hL₁ : L₁.IsLowerTriangular)
    (hU₁ : U₁.IsUpperUnitriangular) (hL₂ : L₂.IsLowerTriangular) (hL₂u : ∀ i, IsUnit (L₂ i i))
    (hU₂ : U₂.IsUpperUnitriangular) (heq : L₁ * U₁ = L₂ * U₂) : L₁ = L₂ ∧ U₁ = U₂ := by
  have hdetL₂ : IsUnit L₂.det := by
    rw [Matrix.det_of_isLowerTriangular L₂ hL₂]; exact IsUnit.prod_iff.mpr fun i _ ↦ hL₂u i
  have hdetU₁ : IsUnit U₁.det := hU₁.isUnit_det
  have hL₂inv : L₂⁻¹.IsLowerTriangular := by
    let _ := Matrix.invertibleOfIsUnitDet L₂ hdetL₂
    exact Matrix.blockTriangular_inv_of_blockTriangular hL₂
  have hXeq : L₂⁻¹ * L₁ = U₂ * U₁⁻¹ := by
    calc L₂⁻¹ * L₁ = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv U₁ hdetU₁, Matrix.mul_one]
      _ = L₂⁻¹ * (L₂ * U₂) * U₁⁻¹ := by rw [heq]
      _ = U₂ * U₁⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L₂ hdetL₂, Matrix.one_mul]
  have hXone : L₂⁻¹ * L₁ = 1 := by
    have hXlow := hL₂inv.mul hL₁; have hXup := hXeq ▸ hU₂.mul hU₁.inv
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hXlow hij, Matrix.one_apply_ne hij.ne]
    · rw [hXup.apply_diag i, Matrix.one_apply_eq]
    · rw [hXup.isUpperTriangular hij, Matrix.one_apply_ne hij.ne']
  exact ⟨by
    calc L₁ = L₂ * (L₂⁻¹ * L₁) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L₂ hdetL₂, Matrix.one_mul]
      _ = L₂ := by rw [hXone, Matrix.mul_one],
    by
    calc U₁ = (U₂ * U₁⁻¹) * U₁ := by rw [← hXeq, hXone, Matrix.one_mul]
      _ = U₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul U₁ hdetU₁, Matrix.mul_one]⟩
theorem lu_unique {n : ℕ} {F : Type*} [Field F] {L₁ L₂ U₁ U₂ : Matrix (Fin n) (Fin n) F}
    (hL₁ : L₁.IsLowerTriangular) (hU₁ : U₁.IsUpperUnitriangular) (hL₂ : L₂.IsLowerTriangular)
    (hL₂d : ∀ i, L₂ i i ≠ 0) (hU₂ : U₂.IsUpperUnitriangular) (heq : L₁ * U₁ = L₂ * U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := lu_unique_of_isUnit hL₁ hU₁ hL₂ (fun i ↦ Ne.isUnit (hL₂d i)) hU₂ heq
theorem lu_diag_eq_div {n : ℕ} {F : Type*} [Field F] {M L U : Matrix (Fin n) (Fin n) F}
    (hL : L.IsLowerTriangular) (hLd : ∀ i, L i i ≠ 0) (hU : U.IsUpperUnitriangular)
    (hM : M = L * U) (i : Fin n) :
    L i i = M.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) /
      M.leadingPrincipalMinor i.isLt.le := by
  rw [hM, leadingPrincipalMinor_succ_eq_mul_of_lu hL hU i, mul_div_cancel_left₀ _ (by
    rw [leadingPrincipalMinor_mul_of_lu hL hU]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hLd _)]
theorem lu_superdiag_eq_div {n : ℕ} {F : Type*} [Field F] {M L U : Matrix (Fin n) (Fin n) F}
    (hL : L.IsLowerTriangular) (hLd : ∀ i, L i i ≠ 0) (hU : U.IsUpperUnitriangular)
    (hM : M = L * U) (k : Fin n) (hk : k.val + 1 < n) : U k ⟨k.val + 1, hk⟩ =
      shiftedPrincipalMinor M k hk / M.leadingPrincipalMinor hk.le := by
  rw [hM, shiftedPrincipalMinor_mul_of_lu hL hU k hk, mul_div_cancel_left₀ _ (by
    rw [leadingPrincipalMinor_mul_of_lu hL hU]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hLd _)]
/-- Over a field, a matrix with nonzero leading principal minors admits an `L * U` factorization. -/
theorem exists_lu_of_leadingPrincipalMinor_ne_zero :
    ∀ {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F),
      (∀ (p : ℕ) (hp : p ≤ n), M.leadingPrincipalMinor hp ≠ 0) →
        ∃ L U : Matrix (Fin n) (Fin n) F,
          L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ U.IsUpperUnitriangular ∧ M = L * U
  | 0, F, _, M, _ => ⟨1, 1, Matrix.blockTriangular_one, fun i ↦ Fin.elim0 i,
      Matrix.isUpperUnitriangular_one, Subsingleton.elim _ _⟩
  | n + 1, F, _, M, hM => by
    let A : Matrix (Fin n) (Fin n) F := M.submatrix Fin.castSucc Fin.castSucc
    have hA_minors : ∀ (p : ℕ) (hp : p ≤ n), A.leadingPrincipalMinor hp ≠ 0 := fun p hp ↦ by
      have hcast : A.leadingPrincipalMinor hp =
          M.leadingPrincipalMinor (Nat.le_succ_of_le hp) := by
        rw [Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalMinor_def,
          Matrix.leadingPrincipalSubmatrix_def, Matrix.leadingPrincipalSubmatrix_def,
          Matrix.submatrix_submatrix]; rfl
      exact hcast ▸ hM p (Nat.le_succ_of_le hp)
    obtain ⟨L₀, U₀, hL₀, hL₀d, hU₀, hA⟩ := exists_lu_of_leadingPrincipalMinor_ne_zero A hA_minors
    have hL₀unit : IsUnit L₀.det := by
      rw [Matrix.det_of_isLowerTriangular L₀ hL₀]
      exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hL₀d i)
    have hU₀unit : IsUnit U₀.det := hU₀.isUnit_det
    let b : Fin n → F := fun i ↦ M i.castSucc (Fin.last n)
    let c : Fin n → F := fun j ↦ M (Fin.last n) j.castSucc
    let d : F := M (Fin.last n) (Fin.last n)
    let b' := L₀⁻¹ *ᵥ b; let c' := c ᵥ* U₀⁻¹; let d' := d - c' ⬝ᵥ b'
    let Lblk : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F :=
      Matrix.fromBlocks L₀ 0 (Matrix.of fun _ j ↦ c' j) (Matrix.of fun _ _ ↦ d')
    let Ublk : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F :=
      Matrix.fromBlocks U₀ (Matrix.of fun i _ ↦ b' i) 0 1
    let L := Lblk.reindex finSumFinEquiv finSumFinEquiv
    let U := Ublk.reindex finSumFinEquiv finSumFinEquiv
    have hs_last : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv])
    have hs_cast : ∀ x : Fin n, finSumFinEquiv.symm x.castSucc = Sum.inl x := fun x ↦
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv])
    have hLU_mul : M = L * U := by
      have hMblk : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm = Matrix.fromBlocks A
          (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ c j) (Matrix.of fun _ _ ↦ d) := by
        ext x y; rcases x with i | i <;> rcases y with j | j
        · rfl
        · rw [Fin.eq_zero j]; simp only [Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₂, Matrix.of_apply, b]; congr 1
        · rw [Fin.eq_zero i]; simp only [Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₁, Matrix.of_apply, c]; congr 2
        · rw [Fin.eq_zero i, Fin.eq_zero j]; simp only [Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₂, Matrix.of_apply, d]; congr 2
      have hblk : Lblk * Ublk = Matrix.fromBlocks A (Matrix.of fun i _ ↦ b i)
            (Matrix.of fun _ j ↦ c j) (Matrix.of fun _ _ ↦ d) := by
        rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, ← hA]
        congr 1
        · ext i _; have hb : (L₀ *ᵥ b') i = b i := by
            simp [b', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L₀ hL₀unit]
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hb
        · ext _ j; have hc : (c' ᵥ* U₀) j = c j := by
            simp [c', Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul U₀ hU₀unit]
          simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hc
        · ext _ _; simp [d', dotProduct, Matrix.mul_apply]
      have hM' : M = (Lblk * Ublk).reindex finSumFinEquiv finSumFinEquiv := by
        apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
        rw [hMblk, ← hblk]; ext x y; simp
      rw [hM']; ext i j; simp [L, U, Matrix.mul_apply, ← finSumFinEquiv.sum_comp]
    have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      rcases Fin.eq_or_lt_of_le (Fin.le_last i) with hi_eq | hi <;>
        rcases Fin.eq_or_lt_of_le (Fin.le_last j) with hj_eq | hj
      · exact (lt_irrefl _ (hi_eq ▸ hj_eq ▸ hij')).elim
      · exact absurd hij' (not_lt_of_ge (hi_eq ▸ Fin.le_last _))
      · let i' : Fin n := ⟨i.val, hi⟩
        rw [hj_eq, show i = i'.castSucc from Fin.ext rfl]; simp [L, Lblk, hs_last, hs_cast]
      · let i' : Fin n := ⟨i.val, hi⟩; let j' : Fin n := ⟨j.val, hj⟩
        rw [show i = i'.castSucc from Fin.ext rfl, show j = j'.castSucc from Fin.ext rfl]
        simpa [L, Lblk, hs_cast] using hL₀ (Fin.lt_def.mpr (Fin.lt_def.mp hij'))
    have hU_unitri : U.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · rcases Fin.eq_or_lt_of_le (Fin.le_last i) with hi_eq | hi <;>
          rcases Fin.eq_or_lt_of_le (Fin.le_last j) with hj_eq | hj
        · exact (lt_irrefl _ (hi_eq ▸ hj_eq ▸ hij)).elim
        · let j' : Fin n := ⟨j.val, hj⟩
          rw [hi_eq, show j = j'.castSucc from Fin.ext rfl]; simp [U, Ublk, hs_last, hs_cast]
        · exact absurd hij (not_lt_of_ge (hj_eq ▸ Fin.le_last _))
        · let i' : Fin n := ⟨i.val, hi⟩; let j' : Fin n := ⟨j.val, hj⟩
          rw [show i = i'.castSucc from Fin.ext rfl, show j = j'.castSucc from Fin.ext rfl]
          simpa [U, Ublk, hs_cast] using hU₀.isUpperTriangular (Fin.lt_def.mpr (Fin.lt_def.mp hij))
      · rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simp [U, Ublk, hs_last]
        · let i' : Fin n := ⟨i.val, hi⟩
          rw [show i = i'.castSucc from Fin.ext rfl]
          simpa [U, Ublk, hs_cast] using hU₀.apply_diag i'
    have hL_diag : ∀ i, L i i ≠ 0 := fun i ↦ by
      rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · have hdetM : M.det ≠ 0 := by
          simpa [Matrix.leadingPrincipalMinor_self] using hM (n + 1) le_rfl
        have hdetLU : M.det = L₀.det * d' := by
          rw [hLU_mul, Matrix.det_mul, hU_unitri.det_eq_one, mul_one, show L = Lblk.reindex
            finSumFinEquiv finSumFinEquiv from rfl, Matrix.det_reindex_self,
            Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]; rfl
        simpa [L, Lblk, hs_last] using fun hd0 ↦ hdetM (by rw [hdetLU, hd0, mul_zero])
      · let i' : Fin n := ⟨i.val, hi⟩
        rw [show i = i'.castSucc from Fin.ext rfl]; simpa [L, Lblk, hs_cast] using hL₀d i'
    exact ⟨L, U, hL_tri, hL_diag, hU_unitri, hLU_mul⟩
/-- **Gauss–Bruhat LU minor criterion** over a field `F`. -/
theorem exists_lu_iff_leadingPrincipalMinor_ne_zero {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) : (∃ L U : Matrix (Fin n) (Fin n) F,
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ U.IsUpperUnitriangular ∧ M = L * U) ↔
      ∀ (p : ℕ) (hp : p ≤ n), M.leadingPrincipalMinor hp ≠ 0 := by
  refine ⟨?_, exists_lu_of_leadingPrincipalMinor_ne_zero M⟩
  rintro ⟨L, U, hL, hLd, hU, rfl⟩ p hp; rw [leadingPrincipalMinor_mul_of_lu hL hU hp]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hLd _
/-- Subgroup-packaged Gauss–Bruhat LU minor criterion. -/
theorem exists_lu_subgroups_iff {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) :
    (∃ (b : TauCeti.upperTriangularGroup (Fin n) F) (u : TauCeti.upperUnitriangularGroup (Fin n) F),
      M = ((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)ᵀ *
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) ↔
      ∀ (p : ℕ) (hp : p ≤ n), M.leadingPrincipalMinor hp ≠ 0 := by
  rw [← exists_lu_iff_leadingPrincipalMinor_ne_zero M]; constructor
  · rintro ⟨b, u, rfl⟩; have hbtri := (TauCeti.UpperTriangularGroup.mem_iff).mp b.2
    have hdet : ((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det ≠ 0 :=
      (b : GL (Fin n) F).det.ne_zero
    rw [Matrix.det_of_isUpperTriangular hbtri] at hdet; exact ⟨_, _, fun i j hij ↦ hbtri hij,
      fun i ↦ Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i),
      (TauCeti.UpperUnitriangularGroup.mem_iff).mp u.2, rfl⟩
  · rintro ⟨L, U, hL, hLd, hU, rfl⟩
    have hLunit : IsUnit Lᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_of_isLowerTriangular L hL]
      exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hLd i)
    have hLT_tri : (hLunit.unit : GL (Fin n) F) ∈ TauCeti.upperTriangularGroup (Fin n) F := by
      rw [TauCeti.UpperTriangularGroup.mem_iff]; exact fun i j hij ↦ by
        simpa [IsUnit.unit_spec] using hL hij
    exact ⟨⟨hLunit.unit, hLT_tri⟩,
      ⟨hU.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU⟩, by simp⟩
end LUFactorization

/-! ### 3. Weyl permutation elements and Gelfand–Tsetlin words -/

section GelfandTsetlin

private lemma prod_filter_le_castSucc {m : ℕ} {M : Type*} [CommMonoid M] (p : ℕ) (hp : p ≤ m)
    (f : Fin (m + 1) → M) : (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ p ≤ k.val), f k) =
      f (Fin.last m) * ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ p ≤ k.val), f k.castSucc := by
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]; simp [hp, mul_comm]
private lemma sum_filter_le_castSucc {m : ℕ} {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : p ≤ m)
    (f : Fin (m + 1) → M) : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ p ≤ k.val), f k) =
      f (Fin.last m) + ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ p ≤ k.val), f k.castSucc := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]; simp [hp, add_comm]
/-- Top-left `(n - 1) × (n - 1)` block embedding into `Matrix (Fin n) (Fin n) R`. -/
def embedTopLeft {m : ℕ} {R : Type*} [Zero R] [One R] (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j : Fin (m + 1) ↦
  if hi : i.val < m then (if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
  else if j.val < m then 0 else 1
private lemma embedTopLeft_apply_lt {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) {i j : Fin (m + 1)} (hi : i.val < m) (hj : j.val < m) :
    embedTopLeft M i j = M ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  dsimp only [embedTopLeft, Matrix.of_apply]; split_ifs; rfl
private lemma embedTopLeft_apply_right_ge {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) {i j : Fin (m + 1)} (hi : i.val < m) (hj : ¬j.val < m) :
    embedTopLeft M i j = 0 := by dsimp only [embedTopLeft, Matrix.of_apply]; split_ifs; rfl
private lemma embedTopLeft_apply_left_ge {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) {i j : Fin (m + 1)} (hi : ¬i.val < m) (hj : j.val < m) :
    embedTopLeft M i j = 0 := by dsimp only [embedTopLeft, Matrix.of_apply]; split_ifs; rfl
private lemma embedTopLeft_apply_eq_last {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) {i j : Fin (m + 1)} (hi : ¬i.val < m) (hj : ¬j.val < m) :
    embedTopLeft M i j = 1 := by dsimp only [embedTopLeft, Matrix.of_apply]; split_ifs; rfl
@[simp] theorem embedTopLeft_apply_castSucc {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    embedTopLeft M i.castSucc j.castSucc = M i j := by simp [embedTopLeft]
@[simp] theorem embedTopLeft_apply_last_right {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    embedTopLeft M i.castSucc (Fin.last m) = 0 := by simp [embedTopLeft]
@[simp] theorem embedTopLeft_apply_last_left {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    embedTopLeft M (Fin.last m) j.castSucc = 0 := by simp [embedTopLeft]
@[simp] theorem embedTopLeft_apply_last_last {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) : embedTopLeft M (Fin.last m) (Fin.last m) = 1 := by
  simp [embedTopLeft]
@[simp] theorem embedTopLeft_one (m : ℕ) (R : Type*) [Semiring R] :
    embedTopLeft (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j; have := i.isLt; have := j.isLt; simp only [embedTopLeft, Matrix.of_apply,
    Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
@[simp] theorem embedTopLeft_mul {m : ℕ} {R : Type*} [Semiring R] (A B : Matrix (Fin m) (Fin m) R) :
    embedTopLeft (A * B) = embedTopLeft A * embedTopLeft B := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
/-- The `n × n` anti-diagonal permutation matrix `w₀^{(n)}`. -/
def antiDiagMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ if i.val + j.val + 1 = n then 1 else 0
@[simp] theorem antiDiagMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    antiDiagMatrix n R i j = if i.val + j.val + 1 = n then 1 else 0 := rfl
@[simp] theorem antiDiagMatrix_mul_self (n : ℕ) (R : Type*) [Semiring R] :
    antiDiagMatrix n R * antiDiagMatrix n R = 1 := by
  ext i j; have hil := i.isLt; have hjl := j.isLt
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp only [antiDiagMatrix_apply]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_rev] <;> omega
  · intro k _ hk; have hkl := k.isLt; by_cases h : i.val + k.val + 1 = n <;>
      [(exfalso; apply hk; exact Fin.ext (by rw [Fin.val_rev]; omega));
        simp [antiDiagMatrix_apply, h]]
  · exact fun hi ↦ absurd (Finset.mem_univ (Fin.rev i)) hi
@[simp] theorem mul_antiDiagMatrix_apply {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * antiDiagMatrix n R) i j = M i (Fin.rev j) := by
  have hjl := j.isLt; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · have hrev : (Fin.rev j).val + j.val + 1 = n := by rw [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply]; split_ifs; simp
  · intro k _ hk; have hkl := k.isLt; by_cases h : k.val + j.val + 1 = n <;>
      [(exfalso; apply hk; exact Fin.ext (by rw [Fin.val_rev]; omega));
        simp [antiDiagMatrix_apply, h]]
  · exact fun hj ↦ absurd (Finset.mem_univ (Fin.rev j)) hj
@[simp] theorem antiDiagMatrix_mul_apply {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (antiDiagMatrix n R * M) i j = M (Fin.rev i) j := by
  have hil := i.isLt; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · have hrev : i.val + (Fin.rev i).val + 1 = n := by rw [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply]; split_ifs; simp
  · intro k _ hk; have hkl := k.isLt; by_cases h : i.val + k.val + 1 = n <;>
      [(exfalso; apply hk; exact Fin.ext (by rw [Fin.val_rev]; omega));
        simp [antiDiagMatrix_apply, h]]
  · exact fun hi ↦ absurd (Finset.mem_univ (Fin.rev i)) hi
theorem diagonal_mul_antiDiagMatrix {n : ℕ} {R : Type*} [Semiring R] (d : Fin n → R) :
    Matrix.diagonal d * antiDiagMatrix n R =
      antiDiagMatrix n R * Matrix.diagonal (d ∘ Fin.rev) := by
  ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [antiDiagMatrix_apply, Function.comp_apply]; split_ifs with h <;>
    [rw [show i = Fin.rev j from Fin.ext (by rw [Fin.val_rev]; have := j.isLt; omega),
      mul_one, one_mul]; rw [mul_zero, zero_mul]]
theorem det_antiDiagMatrix :
    ∀ (n : ℕ) (R : Type*) [CommRing R], (antiDiagMatrix n R).det = (-1 : R) ^ (n * (n - 1) / 2)
  | 0, R, _ => by simp [Matrix.det_isEmpty]
  | m + 1, R, _ => by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last m)]
    · have hsub : (antiDiagMatrix (m + 1) R).submatrix Fin.succ (Fin.last m).succAbove =
          antiDiagMatrix m R := by
        ext a b; have := a.isLt; have := b.isLt
        simp only [Matrix.submatrix_apply, antiDiagMatrix_apply, Fin.succAbove_last,
          Fin.val_succ, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
      have hpow : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
        rcases m with _ | k
        · rfl
        · have hmul : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
          simp only [Nat.add_sub_cancel]; rw [hmul]; omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, det_antiDiagMatrix m R, hpow, pow_add, antiDiagMatrix_apply, show (if (0 :
        Fin (m + 1)).val + (Fin.last m).val + 1 = m + 1 then (1 : R) else 0) = 1 from by simp]
      simp only [Fin.val_last, mul_one]
    · intro j _ hj; have hjlt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        fun h ↦ hj (Fin.ext h)
      rw [antiDiagMatrix_apply]; split_ifs with h
      · exfalso; simp at h; omega
      · simp
    · exact fun hm ↦ absurd (Finset.mem_univ (Fin.last m)) hm
/-- The `n × n` block anti-diagonal matrix `w₀^{(n-1)}`. -/
def antiDiagBlockMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i.val + 1 = n ∧ j.val + 1 = n) ∨ i.val + j.val + 2 = n then 1 else 0
@[simp] theorem antiDiagBlockMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    antiDiagBlockMatrix n R i j =
      if (i.val + 1 = n ∧ j.val + 1 = n) ∨ i.val + j.val + 2 = n then 1 else 0 := rfl
@[simp] theorem embedTopLeft_antiDiagMatrix (m : ℕ) (R : Type*) [Zero R] [One R] :
    embedTopLeft (antiDiagMatrix m R) = antiDiagBlockMatrix (m + 1) R := by
  ext i j; have := i.isLt; have := j.isLt
  simp only [embedTopLeft, antiDiagBlockMatrix_apply, antiDiagMatrix_apply, Matrix.of_apply]
  split_ifs <;> first | rfl | omega
@[simp] theorem antiDiagBlockMatrix_mul_self :
    ∀ (n : ℕ) (R : Type*) [Semiring R], antiDiagBlockMatrix n R * antiDiagBlockMatrix n R = 1
  | 0, R, _ => Subsingleton.elim _ _
  | m + 1, R, _ => by
    rw [← embedTopLeft_antiDiagMatrix, ← embedTopLeft_mul, antiDiagMatrix_mul_self,
      embedTopLeft_one]
/-- The `n × n` cyclic shift matrix `w₁`. -/
def cyclicShiftMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ if (i.val + 1) % n = j.val then 1 else 0
@[simp] theorem cyclicShiftMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    cyclicShiftMatrix n R i j = if (i.val + 1) % n = j.val then 1 else 0 := rfl
theorem det_cyclicShiftMatrix {n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    (cyclicShiftMatrix n R).det = (-1 : R) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Matrix.det_succ_row _ (Fin.last m), Finset.sum_eq_single (0 : Fin (m + 1))]
  · have hsub : (cyclicShiftMatrix (m + 1) R).submatrix (Fin.last m).succAbove
        (0 : Fin (m + 1)).succAbove = (1 : Matrix (Fin m) (Fin m) R) := by
      ext a b; simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
        cyclicShiftMatrix_apply, Matrix.one_apply, Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 1)]
      split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (Fin.ext (by omega))) |
        exact False.elim (h1 (by simp [h2]))
    rw [hsub, Matrix.det_one, Fin.val_last, Fin.val_zero, add_zero, mul_one]
    simp [cyclicShiftMatrix_apply]
  · intro j _ hj; simp [cyclicShiftMatrix_apply, show 0 ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
  · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
theorem mul_cyclicShiftMatrix_apply_zero {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    (M * cyclicShiftMatrix n R) r ⟨0, hn⟩ = M r ⟨n - 1, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [cyclicShiftMatrix_apply,
      show (n - 1 + 1) % n = 0 by rw [Nat.sub_add_cancel hn, Nat.mod_self]]
  · intro k _ hk; have hlt := k.isLt
    have hk1 : k.val + 1 < n := by by_contra hge; exact hk (Fin.ext (by dsimp; omega))
    simp [cyclicShiftMatrix_apply, show (k.val + 1) % n ≠ 0 by rw [Nat.mod_eq_of_lt hk1]; omega]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
theorem mul_cyclicShiftMatrix_apply_succ {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (r : Fin n) (c : ℕ) (hc : c + 1 < n) :
    (M * cyclicShiftMatrix n R) r ⟨c + 1, hc⟩ = M r ⟨c, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c, by omega⟩]
  · simp [cyclicShiftMatrix_apply, Nat.mod_eq_of_lt hc]
  · intro k _ hk; have hlt := k.isLt
    have hne : (k.val + 1) % n ≠ c + 1 := by
      by_cases hkn : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hkn]; intro heq; exact hk (Fin.ext (by dsimp; omega))
      · rw [show k.val + 1 = n by omega, Nat.mod_self]; omega
    simp [cyclicShiftMatrix_apply, hne]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
theorem diagonal_mul_cyclicShiftMatrix {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Semiring R]
    (a : Fin n → R) : Matrix.diagonal a * cyclicShiftMatrix n R =
      cyclicShiftMatrix n R * Matrix.diagonal (fun c : Fin n ↦
        if _hc : c.val = 0 then a ⟨n - 1, by omega⟩ else a ⟨c.val - 1, by omega⟩) := by
  ext i j; have hil := i.isLt; have hjl := j.isLt
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; simp only [cyclicShiftMatrix_apply]
  by_cases hmod : (i.val + 1) % n = j.val
  · simp only [hmod, ↓reduceIte, mul_one, one_mul]; split_ifs with hj0
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by
        by_contra hne; dsimp at hne; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega)]
    · rw [show i = ⟨j.val - 1, by omega⟩ from Fin.ext (by
        have hi1 : i.val + 1 < n := by
          by_contra hge; rw [show i.val + 1 = n by omega, Nat.mod_self] at hmod; exact hj0 hmod.symm
        dsimp; rw [Nat.mod_eq_of_lt hi1] at hmod; omega)]
  · simp [hmod]
/-- The `k`-th Gelfand–Tsetlin elementary factor `I_n + ∑_{i ≤ k} v_i E_{i, i+1}`. -/
def gtLayer (n k : ℕ) (hk : k + 1 < n) {R : Type*} [Semiring R] (v : Fin (k + 1) → R) :
    Matrix (Fin n) (Fin n) R :=
  1 + ∑ i : Fin (k + 1), Matrix.single ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (v i)
theorem gtLayer_apply {n k : ℕ} (hk : k + 1 < n) {R : Type*} [Semiring R] (v : Fin (k + 1) → R)
    (r c : Fin n) : gtLayer n k hk v r c = (if r = c then 1 else 0) +
      if h : r.val ≤ k ∧ c.val = r.val + 1 then v ⟨r.val, by omega⟩ else 0 := by
  rw [gtLayer, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]; congr 1; split_ifs with hrc
  · rw [Finset.sum_eq_single ⟨r.val, by omega⟩]
    · rw [show (⟨r.val, by omega⟩ : Fin n) = r from rfl,
        show (⟨r.val + 1, by omega⟩ : Fin n) = c from Fin.ext hrc.2.symm, Matrix.single_apply_same]
    · intro i _ hi; apply Matrix.single_apply_of_ne; intro hp
      exact hi (Fin.ext (by have := congrArg Fin.val hp.1; dsimp at this; exact this))
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero]; intro i _; have := i.isLt; apply Matrix.single_apply_of_ne; intro hp
    exact hrc ⟨by have := congrArg Fin.val hp.1; dsimp at this; omega,
               by have := congrArg Fin.val hp.1; have := congrArg Fin.val hp.2; dsimp at *; omega⟩
theorem isUpperUnitriangular_gtLayer {n k : ℕ} (hk : k + 1 < n) {R : Type*} [Semiring R]
    (v : Fin (k + 1) → R) : (gtLayer n k hk v).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]; refine ⟨fun r c hcr ↦ ?_, fun r ↦ ?_⟩
  · change c < r at hcr
    have hn : ¬(r.val ≤ k ∧ c.val = r.val + 1) := by have := Fin.lt_def.mp hcr; omega
    rw [gtLayer_apply]; simp [ne_of_gt hcr, hn]
  · simp only [gtLayer_apply, ↓reduceIte]; split_ifs with h <;> [exact False.elim (by omega); simp]
private lemma gtLayer_apply_diag {n k : ℕ} (hk : k + 1 < n) {R : Type*} [Semiring R]
    (v : Fin (k + 1) → R) (r : Fin n) : gtLayer n k hk v r r = 1 := by
  rw [gtLayer_apply]; simp only [↓reduceIte]
  split_ifs with h <;> [exact False.elim (by omega); simp]
private lemma gtLayer_apply_super {n k : ℕ} (hk : k + 1 < n) {R : Type*} [Semiring R]
    (v : Fin (k + 1) → R) (c : ℕ) (hc : c ≤ k) :
    gtLayer n k hk v ⟨c, by omega⟩ ⟨c + 1, by omega⟩ = v ⟨c, by omega⟩ := by
  rw [gtLayer_apply]
  have hne : (⟨c, by omega⟩ : Fin n) ≠ ⟨c + 1, by omega⟩ := by simp [Fin.ext_iff]
  simp only [hne, ↓reduceIte, zero_add]; split_ifs with h <;> [rfl; exact absurd ⟨hc, trivial⟩ h]
private lemma gtLayer_apply_other {n k : ℕ} (hk : k + 1 < n) {R : Type*} [Semiring R]
    (v : Fin (k + 1) → R) {l : Fin n} {c : ℕ} (hc : c + 1 < n) (h1 : l.val ≠ c + 1)
    (h2 : ¬(l.val ≤ k ∧ c + 1 = l.val + 1)) : gtLayer n k hk v l ⟨c + 1, hc⟩ = 0 := by
  rw [gtLayer_apply]; have ha : l ≠ ⟨c + 1, hc⟩ := fun h ↦ h1 (congrArg Fin.val h)
  simp only [ha, ↓reduceIte, zero_add]
  by_cases h : l.val ≤ k ∧ (⟨c + 1, hc⟩ : Fin n).val = l.val + 1 <;>
    [exact absurd h h2; simp only [h, ↓reduceDIte]]
theorem mul_gtLayer_apply_succ_le {n k : ℕ} (hk : k + 1 < n) {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (v : Fin (k + 1) → R) (r : Fin n) (c : ℕ) (hc : c ≤ k) :
    (M * gtLayer n k hk v) r ⟨c + 1, by omega⟩ =
      M r ⟨c + 1, by omega⟩ + M r ⟨c, by omega⟩ * v ⟨c, by omega⟩ := by
  rw [Matrix.mul_apply, show ∑ l : Fin n, M r l * gtLayer n k hk v l ⟨c + 1, by omega⟩ =
      ∑ l ∈ ({⟨c, by omega⟩, ⟨c + 1, by omega⟩} : Finset (Fin n)),
        M r l * gtLayer n k hk v l ⟨c + 1, by omega⟩ from by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hl
      rw [gtLayer_apply_other hk v (by omega) hl.2 (by omega), mul_zero],
    Finset.sum_pair (by simp [Fin.ext_iff]), gtLayer_apply_super hk v c hc,
    gtLayer_apply_diag hk v ⟨c + 1, by omega⟩, mul_one, add_comm]
/-- The Gelfand–Tsetlin word `u^{(n)} = ∏_{k=0}^{n-2} (I_n + ∑_{i ≤ k} y k i E_{i,i+1})`. -/
def gtWord (n : ℕ) {R : Type*} [Semiring R] (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) :
    Matrix (Fin n) (Fin n) R := Fin.foldl (n - 1)
  (fun acc (k : Fin (n - 1)) ↦ acc * gtLayer n k.val (by omega) (y k)) 1
/-- The truncated `n × n` Gelfand–Tsetlin word `u^{(n-1)}` omitting the final layer `k = n - 2`. -/
def gtWordPrev (n : ℕ) {R : Type*} [Semiring R] (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) :
    Matrix (Fin n) (Fin n) R := Fin.foldl (n - 2)
  (fun acc (k : Fin (n - 2)) ↦ acc * gtLayer n k.val (by omega) (y ⟨k.val, by omega⟩)) 1
private lemma foldl_isUpperUnitriangular {n m : ℕ} {R : Type*} [Semiring R]
    (f : Fin m → Matrix (Fin n) (Fin n) R) (hf : ∀ k, (f k).IsUpperUnitriangular)
    (init : Matrix (Fin n) (Fin n) R) (hinit : init.IsUpperUnitriangular) :
    (Fin.foldl m (fun acc k ↦ acc * f k) init).IsUpperUnitriangular := by
  induction m generalizing init with
  | zero => simpa using hinit
  | succ m ih => rw [Fin.foldl_succ_last]; exact (ih (fun k ↦ f k.castSucc)
      (fun k ↦ hf k.castSucc) init hinit).mul (hf (Fin.last m))
theorem isUpperUnitriangular_gtWord (n : ℕ) {R : Type*} [Semiring R]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) : (gtWord n y).IsUpperUnitriangular :=
  foldl_isUpperUnitriangular _ (fun k ↦ isUpperUnitriangular_gtLayer _ (y k)) _
    Matrix.isUpperUnitriangular_one
theorem isUpperUnitriangular_gtWordPrev (n : ℕ) {R : Type*} [Semiring R]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) : (gtWordPrev n y).IsUpperUnitriangular :=
  foldl_isUpperUnitriangular _ (fun _ ↦ isUpperUnitriangular_gtLayer _ _) _
    Matrix.isUpperUnitriangular_one
theorem gtWord_eq_prev_mul_gtLayer {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Semiring R]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) :
    gtWord n y = gtWordPrev n y * gtLayer n (n - 2) (by omega) (y ⟨n - 2, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; rw [gtWord, gtWordPrev]
  change Fin.foldl (m + 1) (fun acc (k : Fin (m + 1)) ↦
    acc * gtLayer (m + 2) k.val (by omega) (y k)) 1 = _; rw [Fin.foldl_succ_last]; rfl
@[simp] theorem embedTopLeft_gtLayer {m k : ℕ} (hk : k + 1 < m) {R : Type*} [Semiring R]
    (v : Fin (k + 1) → R) : embedTopLeft (gtLayer m k hk v) = gtLayer (m + 1) k (by omega) v := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [embedTopLeft_apply_last_last, gtLayer_apply]; simp
  · rw [embedTopLeft_apply_last_left, gtLayer_apply]; simp only [Fin.ext_iff, Fin.val_last,
      Fin.val_castSucc]; have := j'.isLt; split_ifs <;> first | (exfalso; omega) | simp
  · rw [embedTopLeft_apply_last_right, gtLayer_apply]; simp only [Fin.ext_iff, Fin.val_last,
      Fin.val_castSucc]; have := i'.isLt; split_ifs <;> first | (exfalso; omega) | simp
  · rw [embedTopLeft_apply_castSucc, gtLayer_apply, gtLayer_apply]; simp [Fin.ext_iff]
theorem gtWordPrev_succ_succ_eq_embed (m : ℕ) {R : Type*} [Semiring R]
    (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → R) :
    gtWordPrev (m + 2) y = embedTopLeft (gtWord (m + 1) fun k ↦ y k.castSucc) := by
  rw [gtWordPrev, gtWord]; change Fin.foldl m (fun acc (k : Fin m) ↦ acc * gtLayer (m + 2) k.val
      (by omega) (y ⟨k.val, by omega⟩)) 1 = embedTopLeft (Fin.foldl m (fun acc (k : Fin m) ↦
    acc * gtLayer (m + 1) k.val (by omega) (y ⟨k.val, by omega⟩)) 1)
  have hgen : ∀ (t : ℕ) (_ht : t ≤ m) (init : Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      Fin.foldl t (fun acc (k : Fin t) ↦ acc * gtLayer (m + 2) k.val (by omega) (y ⟨k.val,
        by omega⟩)) (embedTopLeft init) = embedTopLeft (Fin.foldl t (fun acc (k : Fin t) ↦ acc *
          gtLayer (m + 1) k.val (by omega) (y ⟨k.val, by omega⟩)) init) := fun t _ init ↦ by
    induction t generalizing init with
    | zero => simp
    | succ t ih => rw [Fin.foldl_succ_last, Fin.foldl_succ_last]; simp only [Fin.val_castSucc,
        Fin.val_last]; rw [ih (by omega), ← embedTopLeft_gtLayer (m := m + 1) (k := t) (by omega),
          ← embedTopLeft_mul]
  have hres := hgen m le_rfl 1; rw [embedTopLeft_one] at hres; exact hres
theorem leadingPrincipalMinor_embedTopLeft {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) {p : ℕ} (hp : p ≤ m) :
    (embedTopLeft M).leadingPrincipalMinor (Nat.le_succ_of_le hp) = M.leadingPrincipalMinor hp := by
  rw [Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalSubmatrix_def, Matrix.leadingPrincipalSubmatrix_def]
  congr 1; ext a b
  have ha : (Fin.castLE (Nat.le_succ_of_le hp) a).val < m := lt_of_lt_of_le a.isLt hp
  have hb : (Fin.castLE (Nat.le_succ_of_le hp) b).val < m := lt_of_lt_of_le b.isLt hp
  exact embedTopLeft_apply_lt M ha hb
theorem shiftedPrincipalMinor_embedTopLeft {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (k : Fin m) (hk : k.val + 1 < m) :
    shiftedPrincipalMinor (embedTopLeft M) k.castSucc (Nat.lt_succ_of_lt hk) =
      shiftedPrincipalMinor M k hk := by
  rw [shiftedPrincipalMinor_def, shiftedPrincipalMinor_def]; congr 1; ext a b
  have ha : (Fin.castLE (by omega : k.castSucc.val + 1 ≤ m + 1) a).val < m := by
    have ha_lt := a.isLt; simp only [Fin.val_castSucc] at ha_lt; simp only [Fin.val_castLE]; omega
  have hb : (shiftedColEmb k.castSucc (Nat.lt_succ_of_lt hk) b).val < m := by
    by_cases hbk : b.val < k.val
    · rw [shiftedColEmb_apply_lt k.castSucc _ b (by simpa using hbk)]; dsimp; omega
    · rw [show b = Fin.last k.castSucc.val from Fin.ext (by
        have := b.isLt; simp only [Fin.val_last, Fin.val_castSucc] at this ⊢; omega),
        shiftedColEmb_apply_last]; exact hk
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, embedTopLeft_apply_lt M ha hb]; congr 1; ext
  dsimp only; by_cases hbk : b.val < k.val
  · rw [shiftedColEmb_apply_lt k.castSucc _ b (by simpa using hbk),
      shiftedColEmb_apply_lt k hk b hbk]
  · have hbl : b = Fin.last k.castSucc.val := Fin.ext (by
      have := b.isLt; simp only [Fin.val_last, Fin.val_castSucc] at this ⊢; omega)
    rw [hbl, shiftedColEmb_apply_last,
      show (Fin.last k.castSucc.val : Fin (k.val + 1)) = Fin.last k.val from rfl,
      shiftedColEmb_apply_last]; simp
/-- Last column of `gtWord n y`: `u_{i, n-1} = ∏_{k = i}^{n - 2} y_{k, k}`. -/
theorem gtWord_apply_last_col :
    ∀ (n : ℕ) (hn : 1 ≤ n) {R : Type*} [CommSemiring R]
      (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) (i : Fin n), gtWord n y i ⟨n - 1, by omega⟩ =
        ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
          y k ⟨k.val, Nat.lt_succ_self k.val⟩
  | 1, _, R, _, y, i => by rw [Subsingleton.elim i 0]; simp [gtWord]
  | m + 2, _, R, _, y, i => by
    rw [gtWord_eq_prev_mul_gtLayer (by omega : 2 ≤ m + 2), gtWordPrev_succ_succ_eq_embed]
    change (embedTopLeft (gtWord (m + 1) fun k ↦ y k.castSucc) *
      gtLayer (m + 2) m (by omega) (y ⟨m, by omega⟩)) i ⟨m + 1, by omega⟩ = _
    rw [mul_gtLayer_apply_succ_le (k := m) (by omega) _ _ i m le_rfl]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [embedTopLeft_apply_eq_last _ (by simp) (by simp),
        embedTopLeft_apply_left_ge _ (by simp) (by simp), zero_mul, add_zero]
      exact (Finset.prod_eq_one fun k hk ↦ False.elim (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hk; omega)).symm
    · rw [embedTopLeft_apply_right_ge _ i'.isLt (by simp), embedTopLeft_apply_lt _ i'.isLt
        (by simp), zero_add]; simp only [Fin.val_castSucc, Fin.eta]
      have hsub := gtWord_apply_last_col (m + 1) (by omega) (fun k ↦ y k.castSucc) i'
      change gtWord (m + 1) (fun k ↦ y k.castSucc) i' ⟨m, _⟩ = _ at hsub
      rw [hsub, mul_comm]; exact (prod_filter_le_castSucc i'.val (Nat.lt_succ_iff.mp i'.isLt)
        (fun k ↦ y k ⟨k.val, Nat.lt_succ_self k.val⟩)).symm
/-- Superdiagonal of `gtWord n y`: `u_{i, i+1} = ∑_{k = i}^{n - 2} y_{k, i}`. -/
theorem gtWord_apply_superdiag :
    ∀ (n : ℕ) {R : Type*} [Semiring R]
      (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) (i : Fin n) (hi : i.val + 1 < n),
      gtWord n y i ⟨i.val + 1, hi⟩ =
        ∑ k : Fin (n - 1), if h : i.val ≤ k.val then y k ⟨i.val, by omega⟩ else 0
  | 0, R, _, y, i, hi => Fin.elim0 i
  | 1, R, _, y, i, hi => by omega
  | m + 2, R, _, y, i, hi => by
    rw [gtWord_eq_prev_mul_gtLayer (by omega : 2 ≤ m + 2), gtWordPrev_succ_succ_eq_embed]
    change (embedTopLeft (gtWord (m + 1) fun k ↦ y k.castSucc) *
      gtLayer (m + 2) m (by omega) (y ⟨m, by omega⟩)) i ⟨i.val + 1, hi⟩ = _
    rw [mul_gtLayer_apply_succ_le (k := m) (by omega) _ _ i i.val (by omega)]
    change _ = ∑ k : Fin (m + 1), if h : i.val ≤ k.val then y k ⟨i.val, by omega⟩ else 0
    rw [Fin.sum_univ_castSucc]
    have hdiag : (embedTopLeft (gtWord (m + 1) fun k ↦ y k.castSucc)) i ⟨i.val, i.isLt⟩ = 1 := by
      have hi' : i.val < m + 1 := by omega
      rw [embedTopLeft_apply_lt _ hi' hi']
      exact (isUpperUnitriangular_gtWord (m + 1) _).apply_diag ⟨i.val, hi'⟩
    have hlast : (if h : i.val ≤ (Fin.last m).val then y (Fin.last m) ⟨i.val, by omega⟩ else 0) =
        y ⟨m, by omega⟩ ⟨i.val, by dsimp; omega⟩ := by
      split_ifs with h <;> [rfl; (exfalso; simp only [Fin.val_last] at h; omega)]
    rw [hdiag, one_mul, hlast]; congr 1
    by_cases him : i.val = m
    · rw [embedTopLeft_apply_right_ge _ (by omega) (by dsimp; omega)]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h
      · exfalso; have := k.isLt; simp only [Fin.val_castSucc] at h; omega
      · rfl
    · have hi' : i.val + 1 < m + 1 := by omega
      have hil : i.val < m + 1 := by omega
      rw [embedTopLeft_apply_lt _ hil hi',
        gtWord_apply_superdiag (m + 1) (fun k ↦ y k.castSucc) ⟨i.val, hil⟩ hi']
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
end GelfandTsetlin

/-! ### 4. Minors of `u^{(n)} w₀^{(n)}` and Proposition 4.1 -/
section BigCellMinors
theorem gtWordPrev_mul_antiDiagBlock_eq_embed (m : ℕ) {R : Type*} [Semiring R]
    (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → R) :
    gtWordPrev (m + 2) y * antiDiagBlockMatrix (m + 2) R =
      embedTopLeft (gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) R) := by
  rw [gtWordPrev_succ_succ_eq_embed, ← embedTopLeft_antiDiagMatrix, ← embedTopLeft_mul]
/-- The `(m + 2) × (m + 2)` right factor `B = w₀^{(m+1)} (I + ∑ y_{m,i} E_{i,i+1}) w₀^{(m+2)}`. -/
def gtRecB (m : ℕ) {R : Type*} [Semiring R] (v : Fin (m + 1) → R) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) R := antiDiagBlockMatrix (m + 2) R *
  gtLayer (m + 2) m (Nat.lt_succ_self (m + 1)) v * antiDiagMatrix (m + 2) R
private lemma gtWord_mul_antiDiag_succ_eq (m : ℕ) {R : Type*} [Semiring R]
    (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → R) : gtWord (m + 2) y * antiDiagMatrix (m + 2) R =
      embedTopLeft (gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) R) *
        gtRecB m (y ⟨m, Nat.lt_succ_self m⟩) := by
  rw [gtWord_eq_prev_mul_gtLayer (by omega : 2 ≤ m + 2), gtRecB]
  change gtWordPrev (m + 2) y * gtLayer (m + 2) m (Nat.lt_succ_self (m + 1))
      (y ⟨m, Nat.lt_succ_self m⟩) * antiDiagMatrix (m + 2) R = _
  rw [← gtWordPrev_mul_antiDiagBlock_eq_embed]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc
    (antiDiagBlockMatrix (m + 2) R) (antiDiagBlockMatrix (m + 2) R), antiDiagBlockMatrix_mul_self,
    Matrix.one_mul]
theorem gtRecB_eq_gtLayer (m : ℕ) {R : Type*} [Semiring R] (v : Fin (m + 1) → R) :
    gtRecB m v = Matrix.of (fun r c : Fin (m + 2) ↦
      (if (if r.val = m + 1 then m + 1 else m - r.val) = m + 1 - c.val then 1 else 0) +
        if h : (if r.val = m + 1 then m + 1 else m - r.val) ≤ m ∧
            m + 1 - c.val = (if r.val = m + 1 then m + 1 else m - r.val) + 1 then
          v ⟨if r.val = m + 1 then m + 1 else m - r.val, by omega⟩ else 0) := by
  ext r c; have hrlt := r.isLt; have hclt := c.isLt; rw [gtRecB, Matrix.mul_assoc, Matrix.mul_apply]
  let idx : Fin (m + 2) := ⟨if r.val = m + 1 then m + 1 else m - r.val, by split_ifs <;> omega⟩
  rw [Finset.sum_eq_single idx]
  · have h1 : antiDiagBlockMatrix (m + 2) R r idx = 1 := by
      rw [antiDiagBlockMatrix_apply]; split_ifs with h <;>
        [rfl; (exfalso; apply h; dsimp [idx]; split_ifs with hrm <;> [left; right] <;> omega)]
    rw [h1, one_mul, mul_antiDiagMatrix_apply, gtLayer_apply]; dsimp [idx]
    by_cases hcond : (if r.val = m + 1 then m + 1 else m - r.val) ≤ m ∧
        m + 1 - c.val = (if r.val = m + 1 then m + 1 else m - r.val) + 1 <;>
      simp [Fin.ext_iff, Fin.val_rev, hcond]
  · intro k _ hk; have hklt := k.isLt; rw [antiDiagBlockMatrix_apply]; split_ifs with h <;>
      [(exfalso; apply hk; exact Fin.ext (by dsimp [idx]; split_ifs at h ⊢ <;> omega)); simp]
  · exact fun hi ↦ absurd (Finset.mem_univ idx) hi
theorem gtRecB_apply_lt {m : ℕ} {R : Type*} [Semiring R] (v : Fin (m + 1) → R)
    {r c : Fin (m + 2)} (hrc : r.val + 1 < c.val) : gtRecB m v r c = 0 := by
  have hrlt := r.isLt; have hclt := c.isLt; rw [gtRecB_eq_gtLayer, Matrix.of_apply]
  split_ifs with h1 h2 <;> first | exact zero_add 0 | (exfalso; omega)
theorem gtRecB_apply_gt {m : ℕ} {R : Type*} [Semiring R] (v : Fin (m + 1) → R)
    {r c : Fin (m + 2)} (hrm : r.val < m + 1) (hcr : c.val < r.val) : gtRecB m v r c = 0 := by
  have hrlt := r.isLt; have hclt := c.isLt; rw [gtRecB_eq_gtLayer, Matrix.of_apply]
  split_ifs with h1 h2 <;> first | exact zero_add 0 | (exfalso; omega)
theorem gtRecB_apply_diag {m : ℕ} {R : Type*} [Semiring R] (v : Fin (m + 1) → R)
    {r : Fin (m + 2)} (hrm : r.val < m + 1) : gtRecB m v r ⟨r.val + 1, by omega⟩ = 1 := by
  have hrlt := r.isLt; rw [gtRecB_eq_gtLayer, Matrix.of_apply]; dsimp only
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
theorem gtRecB_apply_superdiag {m : ℕ} {R : Type*} [Semiring R] (v : Fin (m + 1) → R)
    (r : Fin (m + 2)) : gtRecB m v r ⟨r.val, r.isLt⟩ =
      if hr : r.val < m + 1 then v ⟨m - r.val, by omega⟩ else 0 := by
  have hrlt := r.isLt; rw [gtRecB_eq_gtLayer, Matrix.of_apply]; dsimp only
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hrlt) with hrm | hrm
  · simp only [hrm, ↓reduceDIte]; split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · have hnot : ¬r.val < m + 1 := by omega
    simp only [hnot, ↓reduceDIte]; split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
theorem gtRecB_submatrix_det {m p : ℕ} {R : Type*} [CommRing R] (v : Fin (m + 1) → R)
    (hp : p ≤ m + 1) : ((gtRecB m v).submatrix (castLEOrderEmb (by omega : p ≤ m + 2))
      (castLEOrderEmb (by omega : p ≤ m + 2))).det = ∏ i : Fin p, v ⟨m - i.val, by omega⟩ := by
  have htri : ((gtRecB m v).submatrix (castLEOrderEmb (by omega : p ≤ m + 2))
      (castLEOrderEmb (by omega : p ≤ m + 2))).IsUpperTriangular := fun i j hij ↦ by
    have hij' : j.val < i.val := Fin.lt_def.mp hij
    have hi_m : i.val < m + 1 := lt_of_lt_of_le i.isLt hp
    rw [Matrix.submatrix_apply]
    exact gtRecB_apply_gt v (by simp only [castLEOrderEmb_apply, Fin.val_castLE]; exact hi_m)
      (by simp only [castLEOrderEmb_apply, Fin.val_castLE]; exact hij')
  rw [Matrix.det_of_isUpperTriangular htri]; exact Finset.prod_congr rfl fun i _ ↦ by
    simp only [Matrix.submatrix_apply, castLEOrderEmb_apply]
    have hip : i.val < m + 1 := lt_of_lt_of_le i.isLt hp
    have h := gtRecB_apply_superdiag v ⟨i.val, by omega⟩
    rw [show Fin.castLE (by omega : p ≤ m + 2) i = ⟨i.val, by omega⟩ from rfl, h]; simp [hip]
private lemma det_eq_zero_of_row_eq_smul {p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin p) (Fin p) R) {r₁ r₂ : Fin p} (hne : r₁ ≠ r₂) (s : R)
    (hrow : ∀ j : Fin p, M r₂ j = s * M r₁ j) : M.det = 0 := by
  let M' : Matrix (Fin p) (Fin p) R := M.updateRow r₂ (fun j ↦ M r₂ j + (-s) * M r₁ j)
  have hdet : M'.det = M.det := by
    have h := Matrix.det_updateRow_add_smul_self M hne.symm (-s); convert h using 2
  have hz : ∀ j : Fin p, M' r₂ j = 0 := fun j ↦ by
    simp only [M', Matrix.updateRow_self]; rw [hrow j]; ring
  rw [← hdet, Matrix.det_eq_zero_of_row_eq_zero r₂ hz]
private lemma det_embedTopLeft_submatrix_eq_zero {m k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (r c : Fin k ↪o Fin (m + 1)) (j : Fin k)
    (hr : ∀ a, (r a).val < m) (hc : (c j).val = m) : ((embedTopLeft A).submatrix r c).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero j fun a ↦ by
    rw [Matrix.submatrix_apply]; exact embedTopLeft_apply_right_ge A (hr a) (by omega)
/-- Closed-form product formula for the leading principal minors of
`gtWord n y * antiDiagMatrix n R`. -/
theorem leadingPrincipalMinor_gtWord_mul_antiDiag :
    ∀ {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
      (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) {r : ℕ} (hr : r ≤ n),
      (gtWord n y * antiDiagMatrix n R).leadingPrincipalMinor hr =
        (-1 : R) ^ (r * (r - 1) / 2) * ∏ i : Fin r,
          ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ r - 1 ≤ k.val),
            y k ⟨k.val - i.val, by omega⟩
  | 1, _, R, _, y, r, hr => by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [Matrix.leadingPrincipalMinor_zero]; simp
    · rw [Matrix.leadingPrincipalMinor_self]; simp [gtWord]
  | m + 2, _, R, _, y, r, hr => by
    rcases (by omega : r ≤ m + 1 ∨ r = m + 2) with hr_le | rfl
    · let rowEmb : Fin r ↪o Fin (m + 2) := castLEOrderEmb hr
      rw [Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalSubmatrix_def]
      change ((gtWord (m + 2) y * antiDiagMatrix (m + 2) R).submatrix rowEmb rowEmb).det = _
      rw [gtWord_mul_antiDiag_succ_eq m y, det_submatrix_mul_eq_sum _ _ rowEmb rowEmb]
      have hvanish : ∀ e : Fin r ↪o Fin (m + 2), e ≠ rowEmb →
          ((embedTopLeft (gtWord (m + 1) (fun k ↦ y k.castSucc) *
            antiDiagMatrix (m + 1) R)).submatrix rowEmb e).det *
            ((gtRecB m (y ⟨m, Nat.lt_succ_self m⟩)).submatrix e rowEmb).det = 0 := fun e he ↦ by
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · exfalso; apply he; ext p; have := p.isLt; exact False.elim (by omega)
        · let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hpos Nat.one_pos⟩
          by_cases htop : r ≤ (e lastIdx).val
          · by_cases heq : (e lastIdx).val = m + 1
            · rw [det_embedTopLeft_submatrix_eq_zero _ rowEmb e lastIdx
                (fun a ↦ by simp only [rowEmb, castLEOrderEmb_apply, Fin.val_castLE]
                            have := a.isLt; omega) heq, zero_mul]
            · have hzero : ((gtRecB m (y ⟨m, Nat.lt_succ_self m⟩)).submatrix e rowEmb).det = 0 :=
                Matrix.det_eq_zero_of_row_eq_zero lastIdx fun b ↦ by
                  rw [Matrix.submatrix_apply]
                  have hb_lt : (rowEmb b).val < r := by
                    simp only [rowEmb, castLEOrderEmb_apply, Fin.val_castLE]; exact b.isLt
                  have := (e lastIdx).isLt; exact gtRecB_apply_gt _ (by omega) (by omega)
              rw [hzero, mul_zero]
          · exfalso; apply he; refine orderEmb_eq_castLE _ e fun p ↦ ?_
            have hp_le : p ≤ lastIdx := Fin.le_def.mpr (by dsimp [lastIdx]; omega)
            have hmono : (e p).val ≤ (e lastIdx).val := Fin.le_def.mp (e.monotone hp_le); omega
      rw [Finset.sum_eq_single rowEmb (fun e _ he ↦ hvanish e he)
        (fun hr ↦ absurd (Finset.mem_univ _) hr)]
      have hA_det : ((embedTopLeft (gtWord (m + 1) (fun k ↦ y k.castSucc) *
          antiDiagMatrix (m + 1) R)).submatrix rowEmb rowEmb).det =
          (gtWord (m + 1) (fun k ↦ y k.castSucc) *
            antiDiagMatrix (m + 1) R).leadingPrincipalMinor hr_le := by
        rw [← leadingPrincipalMinor_embedTopLeft _ hr_le, Matrix.leadingPrincipalMinor_def,
          Matrix.leadingPrincipalSubmatrix_def]; rfl
      rw [hA_det, gtRecB_submatrix_det _ hr_le,
        leadingPrincipalMinor_gtWord_mul_antiDiag (by omega : 1 ≤ m + 1) _ hr_le,
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [mul_comm]
      refine Eq.trans ?_ (prod_filter_le_castSucc (r - 1) (by omega)
        (fun k ↦ y k ⟨k.val - i.val, by omega⟩)).symm
      congr 1
    · rw [Matrix.leadingPrincipalMinor_self, Matrix.det_mul,
        (isUpperUnitriangular_gtWord (m + 2) y).det_eq_one, one_mul, det_antiDiagMatrix]
      rw [Finset.filter_eq_empty_iff.mpr fun k _ ↦ by have := k.isLt; omega]; simp
/-- Inductive recursion for the shifted principal minors of `u^{(n)} w₀^{(n)}`. -/
theorem shiftedPrincipalMinor_gtWord_mul_antiDiag {m : ℕ} {R : Type*} [CommRing R]
    (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → R) (r : Fin (m + 2)) (hr : r.val + 1 < m + 2) :
    shiftedPrincipalMinor (gtWord (m + 2) y * antiDiagMatrix (m + 2) R) r hr =
      (gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) R).leadingPrincipalMinor
          (Nat.le_of_lt_succ hr) *
        (∏ i : Fin r.val, y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩) +
      if hr' : r.val + 1 < m + 1 then
        shiftedPrincipalMinor (gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) R)
            ⟨r.val, by omega⟩ hr' *
          ((∏ i : Fin r.val, y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩) *
            y ⟨m, Nat.lt_succ_self m⟩ ⟨m - (r.val + 1), by dsimp; omega⟩) else 0 := by classical
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) R
  let v : Fin (m + 1) → R := y ⟨m, Nat.lt_succ_self m⟩
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) R := gtRecB m v
  let e₀ : Fin (r.val + 1) ↪o Fin (m + 2) := castLEOrderEmb (by omega : r.val + 1 ≤ m + 2)
  let e₁ : Fin (r.val + 1) ↪o Fin (m + 2) := shiftedColEmb r hr
  have he₀_lt : ∀ a, (e₀ a).val < m + 1 := fun a ↦ by
    simp only [e₀, castLEOrderEmb_apply, Fin.val_castLE]; have := a.isLt; omega
  rw [shiftedPrincipalMinor_def]
  change ((gtWord (m + 2) y * antiDiagMatrix (m + 2) R).submatrix e₀ e₁).det = _
  rw [gtWord_mul_antiDiag_succ_eq m y, det_submatrix_mul_eq_sum _ _ e₀ e₁]
  have hvanish : ∀ e : Fin (r.val + 1) ↪o Fin (m + 2), e ≠ e₀ → e ≠ e₁ →
      ((embedTopLeft A).submatrix e₀ e).det * (B.submatrix e e₁).det = 0 := fun e he0 he1 ↦ by
    by_cases hgt : r.val + 2 ≤ (e (Fin.last r.val)).val
    · by_cases heq : (e (Fin.last r.val)).val = m + 1
      · rw [det_embedTopLeft_submatrix_eq_zero A e₀ e (Fin.last r.val) he₀_lt heq, zero_mul]
      · have hzero : (B.submatrix e e₁).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero (Fin.last r.val) fun b ↦ by
            rw [Matrix.submatrix_apply]; have := (e (Fin.last r.val)).isLt
            have hcol : (e₁ b).val ≤ r.val + 1 := by
              by_cases hbr : b.val < r.val
              · rw [show e₁ b = shiftedColEmb r hr b from rfl, shiftedColEmb_apply_lt r hr b hbr]
                dsimp; omega
              · rw [show b = Fin.last r.val from Fin.ext (by have := b.isLt; simp; omega),
                  show e₁ (Fin.last r.val) = shiftedColEmb r hr (Fin.last r.val) from rfl,
                  shiftedColEmb_apply_last]
            exact gtRecB_apply_gt v (by omega) (by omega)
        rw [hzero, mul_zero]
    · have hle : ∀ p : Fin (r.val + 1), (e p).val ≤ r.val + 1 := fun p ↦ by
        have hp_le := Fin.le_def.mp (e.monotone (show p ≤ Fin.last r.val from Fin.le_last p)); omega
      by_cases hr1_mem : ∃ p : Fin (r.val + 1), (e p).val = r.val + 1
      · obtain ⟨p, hp⟩ := hr1_mem
        have hp_last : p = Fin.last r.val := by
          by_contra hne; have hplt : p < Fin.last r.val := Fin.lt_def.mpr
            (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hne (Fin.ext h))
          have h1 := Fin.lt_def.mp (e.strictMono hplt); rw [hp] at h1
          have := hle (Fin.last r.val); omega
        subst hp_last
        by_cases hrm1 : r.val + 1 = m + 1
        · rw [det_embedTopLeft_submatrix_eq_zero A e₀ e (Fin.last r.val) he₀_lt
            (hp.trans hrm1), zero_mul]
        · have hr1_lt : r.val + 1 < m + 1 := by omega
          by_cases hr_mem : ∃ q : Fin (r.val + 1), (e q).val = r.val
          · obtain ⟨q, hq⟩ := hr_mem
            have hq_lt : q.val < r.val := by
              have := q.isLt; by_contra hge
              have hqe : q = Fin.last r.val := Fin.ext (by simp; omega); rw [hqe] at hq; omega
            have hr_pos : 0 < r.val := lt_of_le_of_lt (Nat.zero_le _) hq_lt
            have hq_pen : q.val = r.val - 1 := by
              by_contra hne; let pen : Fin (r.val + 1) := ⟨r.val - 1, by omega⟩
              have h1 := Fin.lt_def.mp (e.strictMono
                (Fin.lt_def.mpr (by dsimp [pen]; omega) : q < pen))
              have h2 := Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr
                (by dsimp [pen]; omega) : pen < Fin.last r.val)); omega
            let pen : Fin (r.val + 1) := ⟨r.val - 1, by omega⟩
            have hpen_val : (e pen).val = r.val := by
              simpa [pen, show q = pen from Fin.ext (by simp [pen, hq_pen])] using hq
            have hzeroB : (B.submatrix e e₁).det = 0 := by
              refine det_eq_zero_of_row_eq_smul (B.submatrix e e₁) (r₁ := pen)
                (r₂ := Fin.last r.val) (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [pen]; omega)))
                (v ⟨m - (r.val + 1), by omega⟩) fun j ↦ ?_
              rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
              have he_pen : e pen = ⟨r.val, by omega⟩ := Fin.ext hpen_val
              have he_last : e (Fin.last r.val) = ⟨r.val + 1, hr⟩ := Fin.ext hp
              dsimp only [B]; by_cases hjr : j.val < r.val
              · have hc_eq : e₁ j = ⟨j.val, by omega⟩ := shiftedColEmb_apply_lt r hr j hjr
                rw [he_pen, he_last, hc_eq, gtRecB_apply_gt v (by omega) (by dsimp; omega),
                  gtRecB_apply_gt v (by omega) (by dsimp; omega), mul_zero]
              · have hj_last : j = Fin.last r.val := Fin.ext (by have := j.isLt; simp; omega)
                rw [hj_last, show e₁ (Fin.last r.val) = ⟨r.val + 1, hr⟩ from
                    shiftedColEmb_apply_last r hr, he_pen, he_last,
                  gtRecB_apply_diag v (by omega : r.val < m + 1), mul_one]
                simpa [hr1_lt] using gtRecB_apply_superdiag v ⟨r.val + 1, hr⟩
            rw [hzeroB, mul_zero]
          · exfalso; apply he1
            have hlt_r : ∀ q : Fin (r.val + 1), q.val < r.val → (e q).val < r.val := fun q hq ↦ by
              have hne_r : (e q).val ≠ r.val := fun h ↦ hr_mem ⟨q, h⟩
              have hlt_last := Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr
                (by simpa using hq) : q < Fin.last r.val)); omega
            let f : Fin r.val → Fin r.val := fun q ↦ ⟨(e q.castSucc).val, hlt_r q.castSucc q.isLt⟩
            have hf : ∀ q : Fin r.val, (e q.castSucc).val = q.val := fun q ↦
              congrArg Fin.val (strictMono_fin_self f (fun _ _ hab ↦ e.strictMono hab) q)
            refine RelEmbedding.ext fun q ↦ Fin.ext ?_
            by_cases hqr : q.val < r.val
            · rw [show e₁ q = shiftedColEmb r hr q from rfl, shiftedColEmb_apply_lt r hr q hqr]
              simpa using hf ⟨q.val, hqr⟩
            · have hql : q = Fin.last r.val := Fin.ext (by have := q.isLt; simp; omega)
              rw [hql, hp, show e₁ (Fin.last r.val) = shiftedColEmb r hr (Fin.last r.val) from rfl,
                shiftedColEmb_apply_last]
      · exfalso; apply he0; refine orderEmb_eq_castLE _ e fun q ↦ ?_
        have := hle q; exact lt_of_le_of_ne this fun h ↦ hr1_mem ⟨q, h⟩
  have hne01 : e₀ ≠ e₁ := fun h ↦ by
    have := congrArg (fun f : Fin (r.val + 1) ↪o Fin (m + 2) ↦ (f (Fin.last r.val)).val) h
    simp [e₀, e₁] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ e₁⟩),
    Finset.sum_eq_zero fun e he ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he; exact hvanish e he.2 he.1,
    add_zero]
  have hA0 : ((embedTopLeft A).submatrix e₀ e₀).det =
      A.leadingPrincipalMinor (Nat.le_of_lt_succ hr) := by
    rw [← leadingPrincipalMinor_embedTopLeft A (Nat.le_of_lt_succ hr),
      Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalSubmatrix_def]; rfl
  have hB0 : (B.submatrix e₀ e₁).det = ∏ i : Fin r.val, v ⟨m - i.val, by omega⟩ := by
    have htri : (B.submatrix e₀ e₁).IsUpperTriangular := fun i j hij ↦ by
      have hij' : j.val < i.val := Fin.lt_def.mp hij
      have hjr : j.val < r.val := lt_of_lt_of_le hij' (Nat.lt_succ_iff.mp i.isLt)
      have hilt := i.isLt
      rw [Matrix.submatrix_apply, show e₁ j = shiftedColEmb r hr j from rfl,
        shiftedColEmb_apply_lt r hr j hjr]
      exact gtRecB_apply_gt v (by simp only [e₀, castLEOrderEmb_apply, Fin.val_castLE]; omega)
        (by simp only [e₀, castLEOrderEmb_apply, Fin.val_castLE]; exact hij')
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc,
      show (B.submatrix e₀ e₁) (Fin.last r.val) (Fin.last r.val) = 1 from by
        rw [Matrix.submatrix_apply, show e₁ (Fin.last r.val) = ⟨r.val + 1, hr⟩ from
          shiftedColEmb_apply_last r hr, show e₀ (Fin.last r.val) = ⟨r.val, by omega⟩ from rfl]
        exact gtRecB_apply_diag v (by omega : r.val < m + 1), mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by
      have hi_m : i.val < m + 1 := by have := i.isLt; omega
      rw [Matrix.submatrix_apply, show e₁ i.castSucc = ⟨i.val, by omega⟩ from
        shiftedColEmb_apply_castSucc r hr i, show e₀ i.castSucc = ⟨i.val, by omega⟩ from rfl]
      simpa [hi_m] using gtRecB_apply_superdiag v ⟨i.val, by omega⟩
  have hterm1 : ((embedTopLeft A).submatrix e₀ e₁).det * (B.submatrix e₁ e₁).det =
      if hr' : r.val + 1 < m + 1 then shiftedPrincipalMinor A ⟨r.val, by omega⟩ hr' *
        ((∏ i : Fin r.val, v ⟨m - i.val, by omega⟩) * v ⟨m - (r.val + 1), by omega⟩) else 0 := by
    split_ifs with hr'
    · have hA1 : ((embedTopLeft A).submatrix e₀ e₁).det =
          shiftedPrincipalMinor A ⟨r.val, by omega⟩ hr' := by
        have hcr : (⟨r.val, by omega⟩ : Fin (m + 1)).castSucc = r := Fin.ext rfl
        rw [← shiftedPrincipalMinor_embedTopLeft A ⟨r.val, by omega⟩ hr', shiftedPrincipalMinor_def]
        congr 1
      have hB1 : (B.submatrix e₁ e₁).det =
          (∏ i : Fin r.val, v ⟨m - i.val, by omega⟩) * v ⟨m - (r.val + 1), by omega⟩ := by
        have htri : (B.submatrix e₁ e₁).IsUpperTriangular := fun i j hij ↦ by
          have hij' : j.val < i.val := Fin.lt_def.mp hij
          have hj_lt : (e₁ j).val < (e₁ i).val :=
            Fin.lt_def.mp (e₁.strictMono (Fin.lt_def.mpr hij'))
          have hi_le : (e₁ i).val < m + 1 := by
            by_cases hir : i.val < r.val
            · rw [show e₁ i = shiftedColEmb r hr i from rfl, shiftedColEmb_apply_lt r hr i hir]
              dsimp; omega
            · rw [show i = Fin.last r.val from Fin.ext (by have := i.isLt; simp; omega),
                show e₁ (Fin.last r.val) = shiftedColEmb r hr (Fin.last r.val) from rfl,
                shiftedColEmb_apply_last]; exact hr'
          rw [Matrix.submatrix_apply]; exact gtRecB_apply_gt v hi_le hj_lt
        rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]; congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ by
            have hi_m : i.val < m + 1 := by have := i.isLt; omega
            rw [Matrix.submatrix_apply]; simp only [e₁, shiftedColEmb_apply_castSucc]
            simpa [hi_m] using gtRecB_apply_superdiag v ⟨i.val, by omega⟩
        · rw [Matrix.submatrix_apply]; simp only [e₁, shiftedColEmb_apply_last]
          simpa [hr'] using gtRecB_apply_superdiag v ⟨r.val + 1, hr⟩
      rw [hA1, hB1]
    · have hrm1 : r.val + 1 = m + 1 := by omega
      rw [det_embedTopLeft_submatrix_eq_zero A e₀ e₁ (Fin.last r.val) he₀_lt
        (by simp only [e₁, shiftedColEmb_apply_last]; exact hrm1), zero_mul]
  rw [hA0, hB0, hterm1]

private lemma leadingPrincipalMinor_gtWord_mul_antiDiag_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F) (hy : ∀ k i, y k i ≠ 0)
    {r : ℕ} (hr : r ≤ n) : (gtWord n y * antiDiagMatrix n F).leadingPrincipalMinor hr ≠ 0 := by
  rw [leadingPrincipalMinor_gtWord_mul_antiDiag hn]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _ _)
theorem shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag {m : ℕ} {F : Type*} [Field F]
    (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → F)
    (hy : ∀ k i, y k i ≠ 0) (r : Fin (m + 2)) (hr : r.val + 1 < m + 2) :
    shiftedPrincipalMinor (gtWord (m + 2) y * antiDiagMatrix (m + 2) F) r hr /
      (gtWord (m + 2) y * antiDiagMatrix (m + 2) F).leadingPrincipalMinor hr.le =
        (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - r.val, by dsimp; omega⟩)⁻¹ +
          if hr' : r.val + 1 < m + 1 then (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - (r.val + 1),
              by dsimp; omega⟩ / y ⟨m, Nat.lt_succ_self m⟩ ⟨m - r.val, by dsimp; omega⟩) *
              (shiftedPrincipalMinor (gtWord (m + 1) (fun k ↦ y k.castSucc) *
                  antiDiagMatrix (m + 1) F) ⟨r.val, by omega⟩ hr' /
                (gtWord (m + 1) (fun k ↦ y k.castSucc) *
                  antiDiagMatrix (m + 1) F).leadingPrincipalMinor hr'.le) else 0 := by
  have hA_ne := leadingPrincipalMinor_gtWord_mul_antiDiag_ne_zero (by omega : 1 ≤ m + 1)
    (fun k ↦ y k.castSucc) (fun k i ↦ hy k.castSucc i) (Nat.le_of_lt_succ hr)
  have hprod_r_ne : (∏ i : Fin r.val, y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _ _
  have hlead_rec : (gtWord (m + 2) y * antiDiagMatrix (m + 2) F).leadingPrincipalMinor hr.le =
      (gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) F).leadingPrincipalMinor
        (Nat.le_of_lt_succ hr) *
      ∏ i : Fin (r.val + 1), y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩ := by
    rw [leadingPrincipalMinor_gtWord_mul_antiDiag (by omega : 1 ≤ m + 2),
      leadingPrincipalMinor_gtWord_mul_antiDiag (by omega : 1 ≤ m + 1),
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Nat.add_sub_cancel]; symm; rw [mul_comm]
    refine Eq.trans ?_ (prod_filter_le_castSucc r.val (by omega)
      (fun k ↦ y k ⟨k.val - i.val, by omega⟩)).symm
    congr 1
  rw [shiftedPrincipalMinor_gtWord_mul_antiDiag y r hr, hlead_rec, add_div]
  simp_rw [Fin.prod_univ_castSucc (n := r.val)
    (fun i : Fin (r.val + 1) ↦ y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩),
    Fin.val_last, Fin.val_castSucc]
  congr 1
  · field_simp [hA_ne, hprod_r_ne, hy _ _]
  · split_ifs with hr'
    · field_simp [hA_ne, hprod_r_ne, hy _ _]
    · exact zero_div _
private lemma gt_sum_prod_ind_step {m' : ℕ} {F : Type*} [Field F] (r : Fin (m' + 2))
    (hr : r.val < m' + 1) (y : ∀ k : Fin (m' + 2), Fin (k.val + 1) → F) :
    (y ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ ⟨m' + 1 - r.val, by dsimp; omega⟩)⁻¹ +
      (y ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ ⟨m' + 1 - (r.val + 1), by dsimp; omega⟩ /
        y ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ ⟨m' + 1 - r.val, by dsimp; omega⟩) *
        (∑ k ∈ (Finset.univ : Finset (Fin (m' + 1))).filter (fun k ↦ r.val ≤ k.val),
          ∏ p ∈ (Finset.univ : Finset (Fin (m' + 1))).filter (fun p ↦ k.val ≤ p.val),
            (if hm : p.val + 1 < m' + 1 then
              y ⟨p.val + 1, by omega⟩ ⟨p.val - r.val, by dsimp; omega⟩ else 1) /
              y p.castSucc ⟨p.val - r.val, by dsimp; omega⟩) =
      ∑ k ∈ (Finset.univ : Finset (Fin (m' + 2))).filter (fun k ↦ r.val ≤ k.val),
        ∏ p ∈ (Finset.univ : Finset (Fin (m' + 2))).filter (fun p ↦ k.val ≤ p.val),
          (if hm : p.val + 1 < m' + 2 then
            y ⟨p.val + 1, hm⟩ ⟨p.val - r.val, by dsimp; omega⟩ else 1) /
            y p ⟨p.val - r.val, by omega⟩ := by
  rw [sum_filter_le_castSucc (m := m' + 1) r.val (by omega), show (∏ p ∈ (Finset.univ :
      Finset (Fin (m' + 2))).filter (fun p ↦ (Fin.last (m' + 1)).val ≤ p.val),
      (if hm : p.val + 1 < m' + 2 then y ⟨p.val + 1, hm⟩ ⟨p.val - r.val, by dsimp; omega⟩
        else 1) / y p ⟨p.val - r.val, by omega⟩) =
      (y ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ ⟨m' + 1 - r.val, by dsimp; omega⟩)⁻¹ from by
    rw [prod_filter_le_castSucc (m := m' + 1) (Fin.last (m' + 1)).val (by simp),
      Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
        simp only [Fin.val_last]; have := p.isLt; omega, Finset.prod_empty, mul_one]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, one_div]; rfl]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : r.val ≤ k.val := (Finset.mem_filter.mp hk).2
  rw [prod_filter_le_castSucc (m := m' + 1) k.castSucc.val (by simp)]
  have hk_le : k.val ≤ m' := Nat.lt_succ_iff.mp k.isLt
  have hp1 : (∏ p ∈ (Finset.univ : Finset (Fin (m' + 1))).filter (fun p ↦ k.val ≤ p.val),
        (if hm : p.val + 1 < m' + 1 then
          y ⟨p.val + 1, by omega⟩ ⟨p.val - r.val, by dsimp; omega⟩ else 1) /
          y p.castSucc ⟨p.val - r.val, by dsimp; omega⟩) =
      (1 / y (Fin.last m').castSucc ⟨m' - r.val, by dsimp; omega⟩) *
      ∏ p ∈ (Finset.univ : Finset (Fin m')).filter (fun p ↦ k.val ≤ p.val),
        y ⟨p.val + 1, by omega⟩ ⟨p.val - r.val, by dsimp; omega⟩ /
          y p.castSucc.castSucc ⟨p.val - r.val, by dsimp; omega⟩ := by
    rw [prod_filter_le_castSucc (m := m') k.val hk_le _]; congr 1
    · split_ifs with h <;> [(exfalso; simp only [Fin.val_last] at h; omega); rfl]
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      split_ifs with h <;>
        [rfl; (exfalso; have := p.isLt; simp only [Fin.val_castSucc] at h; omega)]
  have hp2 : (∏ p ∈ (Finset.univ : Finset (Fin (m' + 1))).filter
        (fun p ↦ k.castSucc.val ≤ p.val), (if hm : p.castSucc.val + 1 < m' + 2 then
          y ⟨p.castSucc.val + 1, hm⟩ ⟨p.castSucc.val - r.val, by dsimp; omega⟩ else 1) /
          y p.castSucc ⟨p.castSucc.val - r.val, by dsimp; omega⟩) =
      (y ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ ⟨m' + 1 - (r.val + 1), by dsimp; omega⟩ /
        y (Fin.last m').castSucc ⟨m' - r.val, by dsimp; omega⟩) *
      ∏ p ∈ (Finset.univ : Finset (Fin m')).filter (fun p ↦ k.val ≤ p.val),
        y ⟨p.val + 1, by omega⟩ ⟨p.val - r.val, by dsimp; omega⟩ /
          y p.castSucc.castSucc ⟨p.val - r.val, by dsimp; omega⟩ := by
    rw [prod_filter_le_castSucc (m := m') k.castSucc.val (by simpa using hk_le)]; congr 1
    · split_ifs with h
      · congr 1; congr 1; ext; dsimp; omega
      · exfalso; simp only [Fin.val_castSucc, Fin.val_last] at h; omega
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      split_ifs with h <;>
        [rfl; (exfalso; have := p.isLt; simp only [Fin.val_castSucc] at h; omega)]
  rw [hp1, hp2, show ((if hm : (Fin.last (m' + 1)).val + 1 < m' + 2 then
      y ⟨(Fin.last (m' + 1)).val + 1, hm⟩ ⟨(Fin.last (m' + 1)).val - r.val, by dsimp; omega⟩
      else 1) / y (Fin.last (m' + 1)) ⟨(Fin.last (m' + 1)).val - r.val, by dsimp; omega⟩) =
      1 / y ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ ⟨m' + 1 - r.val, by dsimp; omega⟩ from by
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl]; ring
/-- Closed-form sum-of-products formula for the superdiagonal minor ratio of
`gtWord n y * antiDiagMatrix n F` when all coordinates `y k i` are nonzero. -/
theorem shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_sum_prod :
    ∀ {n : ℕ} {F : Type*} [Field F]
      (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F), (∀ k i, y k i ≠ 0) →
      ∀ (r : Fin n) (hr : r.val + 1 < n),
      shiftedPrincipalMinor (gtWord n y * antiDiagMatrix n F) r hr /
        (gtWord n y * antiDiagMatrix n F).leadingPrincipalMinor hr.le =
        ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ r.val ≤ k.val),
          ∏ p ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun p ↦ k.val ≤ p.val),
            (if hm : p.val + 1 < n - 1 then
              y ⟨p.val + 1, hm⟩ ⟨p.val - r.val, by dsimp; omega⟩ else 1) /
              y p ⟨p.val - r.val, by omega⟩
  | 0, F, _, y, _, r, _ => Fin.elim0 r
  | 1, F, _, y, _, r, hr => by have := r.isLt; omega
  | 2, F, _, y, _, r, hr => by
    have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega); revert hr; rw [hr0]; intro hr
    rw [shiftedPrincipalMinor_zero _ 0 rfl hr,
      leadingPrincipalMinor_gtWord_mul_antiDiag (by omega : 1 ≤ 2),
      show (gtWord 2 y * antiDiagMatrix 2 F) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 from by
        rw [mul_antiDiagMatrix_apply]; simp [(isUpperUnitriangular_gtWord 2 y).apply_diag 0]]
    have hs1 : ((Finset.univ : Finset (Fin 1)).filter (fun k ↦ (0 : Fin 2).val ≤ k.val)) =
        {0} := by ext k; simp [Fin.eq_zero k]
    have hs2 : ((Finset.univ : Finset (Fin 1)).filter (fun k ↦ (0 : Fin 1).val ≤ k.val)) =
        {0} := by ext k; simp [Fin.eq_zero k]
    rw [hs1, Finset.sum_singleton, hs2, Finset.prod_singleton]; simp
  | m' + 3, F, _, y, hy, r, hr => by
    rw [shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag y hy r hr]
    split_ifs with hr'
    · have hih := shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_sum_prod
        (n := m' + 2) (fun k ↦ y k.castSucc) (fun k i ↦ hy k.castSucc i) ⟨r.val, by omega⟩ hr'
      change _ = ∑ k ∈ (Finset.univ : Finset (Fin (m' + 2))).filter (fun k ↦ r.val ≤ k.val),
        ∏ p ∈ (Finset.univ : Finset (Fin (m' + 2))).filter (fun p ↦ k.val ≤ p.val),
          (if hm : p.val + 1 < m' + 2 then
            y ⟨p.val + 1, hm⟩ ⟨p.val - r.val, by dsimp; omega⟩ else 1) /
            y p ⟨p.val - r.val, by omega⟩
      rw [hih]; simpa using gt_sum_prod_ind_step (m' := m') ⟨r.val, by omega⟩ (by dsimp; omega) y
    · have hrm : r.val = m' + 1 := by have := r.isLt; omega
      have hfilter : ∀ s : Finset (Fin (m' + 2)),
          s = (Finset.univ : Finset (Fin (m' + 2))).filter (fun k ↦ r.val ≤ k.val) →
          s = {Fin.last (m' + 1)} := fun s hs ↦ by
        rw [hs]; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_last]; have := k.isLt; omega
      have hf1 : (Finset.univ.filter fun k : Fin (m' + 2) ↦ r.val ≤ k.val) =
          {Fin.last (m' + 1)} := hfilter _ rfl
      have hf2 : (Finset.univ.filter fun p : Fin (m' + 2) ↦ (Fin.last (m' + 1)).val ≤ p.val) =
          {Fin.last (m' + 1)} := hfilter _ (by simp [hrm])
      change (y ⟨m' + 1, _⟩ ⟨m' + 1 - r.val, _⟩)⁻¹ + 0 =
        ∑ k ∈ (Finset.univ : Finset (Fin (m' + 2))).filter (fun k ↦ r.val ≤ k.val),
          ∏ p ∈ (Finset.univ : Finset (Fin (m' + 2))).filter (fun p ↦ k.val ≤ p.val),
            (if hm : p.val + 1 < m' + 2 then
              y ⟨p.val + 1, hm⟩ ⟨p.val - r.val, by dsimp; omega⟩ else 1) /
              y p ⟨p.val - r.val, by omega⟩
      rw [hf1, Finset.sum_singleton, hf2, Finset.prod_singleton, add_zero]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, one_div]; rfl
private lemma gtWord_entry_ne_zero_of_minor {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F) (k : Fin (n - 1)) (i : Fin (k.val + 1))
    (hk : k.val + 1 ≤ n)
    (hne : (gtWord n y * antiDiagMatrix n F).leadingPrincipalMinor hk ≠ 0) :
    y k i ≠ 0 := by
  rw [leadingPrincipalMinor_gtWord_mul_antiDiag hn] at hne
  let c : Fin (k.val + 1) := ⟨k.val - i.val, by omega⟩
  have hc := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2 c (Finset.mem_univ c)
  simpa [c, show k.val - (k.val - i.val) = i.val by omega] using
    Finset.prod_ne_zero_iff.mp hc k (by simp)
/-- Gauss–Bruhat LU criterion for `gtWord n y * antiDiagMatrix n F`: it lies in the opposite big
cell `B_n^- U_n` if and only if every coordinate `y k i` is nonzero. -/
theorem exists_lu_gtWord_mul_antiDiag_iff {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F) :
    (∃ (b : TauCeti.upperTriangularGroup (Fin n) F) (u : TauCeti.upperUnitriangularGroup (Fin n) F),
      gtWord n y * antiDiagMatrix n F = ((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)ᵀ *
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) ↔ ∀ k i, y k i ≠ 0 := by
  rw [exists_lu_subgroups_iff]
  exact ⟨fun hmin k i ↦ gtWord_entry_ne_zero_of_minor hn y k i (by omega)
      (hmin (k.val + 1) (by omega)),
    fun hy _ hr ↦ leadingPrincipalMinor_gtWord_mul_antiDiag_ne_zero hn y hy hr⟩
/-- Explicit Gauss–Bruhat LU factorization of `gtWord n y * antiDiagMatrix n F` with closed-form
diagonal entries `L_{i,i}` and superdiagonal entries `U_{i,i+1}` when all `y k i ≠ 0`. -/
theorem exists_lu_gtWord_mul_antiDiag_eq {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F) (hy : ∀ k i, y k i ≠ 0) :
    ∃ (L U : Matrix (Fin n) (Fin n) F),
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ U.IsUpperUnitriangular ∧
        gtWord n y * antiDiagMatrix n F = L * U ∧
        (∀ i : Fin n, L i i = (-1 : F) ^ i.val * (∏ k ∈ (Finset.univ :
            Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val), y k ⟨k.val - i.val, by omega⟩) /
            if hi : 0 < i.val then
              ∏ a : Fin i.val, y ⟨i.val - 1, by omega⟩ ⟨i.val - 1 - a.val, by dsimp; omega⟩
            else 1) ∧
        (∀ (i : Fin n) (hi : i.val + 1 < n), U i ⟨i.val + 1, hi⟩ =
          ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
            ∏ p ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun p ↦ k.val ≤ p.val),
              (if hm : p.val + 1 < n - 1 then
                y ⟨p.val + 1, hm⟩ ⟨p.val - i.val, by dsimp; omega⟩ else 1) /
                y p ⟨p.val - i.val, by omega⟩) := by
  obtain ⟨L, U, hL, hLd, hU, hLU⟩ := exists_lu_of_leadingPrincipalMinor_ne_zero _
    (fun _ hr ↦ leadingPrincipalMinor_gtWord_mul_antiDiag_ne_zero hn y hy hr)
  refine ⟨L, U, hL, hLd, hU, hLU, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [lu_diag_eq_div hL hLd hU hLU i,
      leadingPrincipalMinor_gtWord_mul_antiDiag hn, leadingPrincipalMinor_gtWord_mul_antiDiag hn]
    have hpow_succ : (i.val + 1) * (i.val + 1 - 1) / 2 = i.val + i.val * (i.val - 1) / 2 := by
      rcases hi0 : i.val with _ | k
      · simp
      · have hmul : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
        simp only [Nat.add_sub_cancel]; rw [hmul]; omega
    have hsign_div : (-1 : F) ^ ((i.val + 1) * (i.val + 1 - 1) / 2) /
        (-1 : F) ^ (i.val * (i.val - 1) / 2) = (-1 : F) ^ i.val := by
      rw [hpow_succ, pow_add,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))]
    have hnum_split : (∏ a : Fin (i.val + 1), ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
          (fun k ↦ i.val + 1 - 1 ≤ k.val), y k ⟨k.val - a.val, by omega⟩) =
        (∏ a : Fin i.val, ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
          (fun k ↦ i.val ≤ k.val), y k ⟨k.val - a.val, by omega⟩) *
        ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
          y k ⟨k.val - i.val, by omega⟩ := by
      simp only [Nat.add_sub_cancel]
      rw [Fin.prod_univ_castSucc (n := i.val)]; congr 1
    rw [hnum_split]; rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have h0a : (∏ a : Fin i.val, ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
          (fun k ↦ i.val ≤ k.val), y k ⟨k.val - a.val, by omega⟩) = 1 :=
        Finset.prod_eq_one fun a _ ↦ False.elim (by have := a.isLt; omega)
      have h0b : (∏ a : Fin i.val, ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
          (fun k ↦ i.val - 1 ≤ k.val), y k ⟨k.val - a.val, by omega⟩) = 1 :=
        Finset.prod_eq_one fun a _ ↦ False.elim (by have := a.isLt; omega)
      rw [h0a, h0b]; simp [hi0]
    · have hden_split : (∏ a : Fin i.val, ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
          (fun k ↦ i.val - 1 ≤ k.val), y k ⟨k.val - a.val, by omega⟩) =
          (∏ a : Fin i.val, y ⟨i.val - 1, by omega⟩ ⟨i.val - 1 - a.val, by dsimp; omega⟩) *
          ∏ a : Fin i.val, ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
            (fun k ↦ i.val ≤ k.val), y k ⟨k.val - a.val, by omega⟩ := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ ↦ ?_
        have hpart : (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val - 1 ≤ k.val) =
            insert ⟨i.val - 1, by omega⟩ ((Finset.univ :
              Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hpart, Finset.prod_insert (by simp; omega)]
      have hcomm_ne : (∏ a : Fin i.val, ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
          (fun k ↦ i.val ≤ k.val), y k ⟨k.val - a.val, by omega⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _ _
      have hden_ne : (∏ a : Fin i.val, y ⟨i.val - 1, by omega⟩
          ⟨i.val - 1 - a.val, by dsimp; omega⟩) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _ _
      simp only [hipos, ↓reduceDIte]; rw [hden_split]
      calc ((-1 : F) ^ ((i.val + 1) * (i.val + 1 - 1) / 2) * (_ * _)) / ((-1 : F) ^ (i.val *
            (i.val - 1) / 2) * (_ * _)) = ((-1 : F) ^ ((i.val + 1) * (i.val + 1 - 1) / 2) /
            (-1 : F) ^ (i.val * (i.val - 1) / 2)) * (∏ k ∈ (Finset.univ :
              Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val), y k ⟨k.val - i.val,
                by omega⟩) / (∏ a : Fin i.val, y ⟨i.val - 1, by omega⟩ ⟨i.val - 1 - a.val,
              by dsimp; omega⟩) := by
            field_simp [pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)),
              hcomm_ne, hden_ne]
        _ = _ := by rw [hsign_div]
  · rw [lu_superdiag_eq_div hL hLd hU hLU i hi]
    exact shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_sum_prod y hy i hi
/-- Diagonal-scaling formula for the leading principal minors of
`gtWord n y * Matrix.diagonal a * antiDiagMatrix n R`. -/
theorem leadingPrincipalMinor_gtWord_mul_diag_antiDiag {n : ℕ} {R : Type*} [CommRing R]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → R) (a : Fin n → R) {r : ℕ} (hr : r ≤ n) :
    (gtWord n y * Matrix.diagonal a * antiDiagMatrix n R).leadingPrincipalMinor hr =
      (gtWord n y * antiDiagMatrix n R).leadingPrincipalMinor hr *
        ∏ j : Fin r, a (Fin.rev (Fin.castLE hr j)) := by
  rw [Matrix.mul_assoc, diagonal_mul_antiDiagMatrix, ← Matrix.mul_assoc,
    leadingPrincipalMinor_mul_diagonal]; rfl
/-- Diagonal-scaling formula for the superdiagonal minor ratio of
`gtWord n y * Matrix.diagonal a * antiDiagMatrix n F`. -/
theorem shiftedPrincipalMinor_div_leading_gtWord_mul_diag_antiDiag {n : ℕ} {F : Type*} [Field F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F) (hy : ∀ k i, y k i ≠ 0)
    (a : Fin n → F) (ha : ∀ j, a j ≠ 0) (r : Fin n) (hr : r.val + 1 < n) :
    shiftedPrincipalMinor (gtWord n y * Matrix.diagonal a * antiDiagMatrix n F) r hr /
      (gtWord n y * Matrix.diagonal a * antiDiagMatrix n F).leadingPrincipalMinor hr.le =
        (a (Fin.rev ⟨r.val + 1, hr⟩) / a (Fin.rev r)) *
      (shiftedPrincipalMinor (gtWord n y * antiDiagMatrix n F) r hr /
        (gtWord n y * antiDiagMatrix n F).leadingPrincipalMinor hr.le) := by
  have hlead := leadingPrincipalMinor_gtWord_mul_antiDiag_ne_zero (Nat.one_le_of_lt hr) y hy hr.le
  have hprod : (∏ j : Fin r.val, a (Fin.rev ⟨j.val, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ha _
  rw [Matrix.mul_assoc, diagonal_mul_antiDiagMatrix, ← Matrix.mul_assoc,
    shiftedPrincipalMinor_mul_diagonal, leadingPrincipalMinor_mul_diagonal,
    Fin.prod_univ_castSucc (n := r.val) (fun j : Fin (r.val + 1) ↦
      (a ∘ Fin.rev) (shiftedColEmb r hr j)),
    Fin.prod_univ_castSucc (n := r.val) (fun j : Fin (r.val + 1) ↦
      (a ∘ Fin.rev) (Fin.castLE hr.le j))]
  have har : a (Fin.rev (Fin.castLE hr.le (Fin.last r.val))) = a (Fin.rev r) := rfl
  have hcast : ∀ j : Fin r.val, Fin.castLE hr.le j.castSucc = ⟨j.val, by omega⟩ := fun _ ↦ rfl
  simp only [Function.comp_apply, shiftedColEmb_apply_last, shiftedColEmb_apply_castSucc, har,
    hcast]; field_simp [hlead, hprod, ha _]
/-- Big-cell criterion for `u^{(n)} a w₀^{(n)}`. -/
theorem exists_lu_gtWord_mul_diag_antiDiag_iff {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → F) (a : Fin n → F) :
    (∃ (b : TauCeti.upperTriangularGroup (Fin n) F) (u : TauCeti.upperUnitriangularGroup (Fin n) F),
      gtWord n y * Matrix.diagonal a * antiDiagMatrix n F =
        ((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)ᵀ *
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) ↔
      (∀ k i, y k i ≠ 0) ∧ (∀ j, a j ≠ 0) := by
  rw [exists_lu_subgroups_iff]; constructor
  · intro hmin; have hdet : (gtWord n y * Matrix.diagonal a * antiDiagMatrix n F).det ≠ 0 := by
      simpa [Matrix.leadingPrincipalMinor_self] using hmin n le_rfl
    rw [Matrix.det_mul, Matrix.det_mul, (isUpperUnitriangular_gtWord n y).det_eq_one,
      Matrix.det_diagonal, det_antiDiagMatrix, one_mul] at hdet
    refine ⟨fun k i ↦ ?_, fun j ↦
      Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hdet).1 j (Finset.mem_univ j)⟩
    have hne := hmin (k.val + 1) (by omega)
    rw [leadingPrincipalMinor_gtWord_mul_diag_antiDiag] at hne
    exact gtWord_entry_ne_zero_of_minor hn y k i (by omega) (mul_ne_zero_iff.mp hne).1
  · rintro ⟨hy, ha⟩ r hr; rw [leadingPrincipalMinor_gtWord_mul_diag_antiDiag]
    exact mul_ne_zero (leadingPrincipalMinor_gtWord_mul_antiDiag_ne_zero hn y hy hr)
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ha _)
end BigCellMinors

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/
section Witnesses
theorem witness_gtWord_n2 :
    let y : ∀ k : Fin (2 - 1), Fin (k.val + 1) → ℚ := fun _ _ ↦ 2
    (∃ (b : TauCeti.upperTriangularGroup (Fin 2) ℚ) (u : TauCeti.upperUnitriangularGroup (Fin 2) ℚ),
      gtWord 2 y * antiDiagMatrix 2 ℚ = ((b : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ *
        ((u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      shiftedPrincipalMinor (gtWord 2 y * antiDiagMatrix 2 ℚ) 0 (by omega) /
        (gtWord 2 y * antiDiagMatrix 2 ℚ).leadingPrincipalMinor (by omega : 1 ≤ 2) = 1 / 2 := by
  refine ⟨(exists_lu_gtWord_mul_antiDiag_iff (by omega) _).mpr fun _ _ ↦ by norm_num, ?_⟩
  rw [shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_sum_prod (n := 2) _
      (fun _ _ ↦ by norm_num) 0 (by omega)]
  have hs : ((Finset.univ : Finset (Fin 1)).filter (fun k ↦ (0 : Fin 2).val ≤ k.val)) = {0} := by
    ext k; simp [Fin.eq_zero k]
  have hs' : ((Finset.univ : Finset (Fin 1)).filter (fun k ↦ (0 : Fin 1).val ≤ k.val)) = {0} := by
    ext k; simp [Fin.eq_zero k]
  rw [hs, Finset.sum_singleton, hs', Finset.prod_singleton]; norm_num
theorem witness_gtWord_n3_lu :
    let y : ∀ k : Fin (3 - 1), Fin (k.val + 1) → ℚ := fun _ _ ↦ 1
    ∃ (b : TauCeti.upperTriangularGroup (Fin 3) ℚ) (u : TauCeti.upperUnitriangularGroup (Fin 3) ℚ),
      gtWord 3 y * antiDiagMatrix 3 ℚ = ((b : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ *
        ((u : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) :=
  (exists_lu_gtWord_mul_antiDiag_iff (by omega) _).mpr fun _ _ ↦ one_ne_zero
theorem witness_gtWord_sharpness_n2 :
    let y : ∀ k : Fin (2 - 1), Fin (k.val + 1) → ℚ := fun _ _ ↦ 0
    ¬ ∃ (b : TauCeti.upperTriangularGroup (Fin 2) ℚ)
        (u : TauCeti.upperUnitriangularGroup (Fin 2) ℚ),
      gtWord 2 y * antiDiagMatrix 2 ℚ = ((b : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ *
        ((u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro y; rw [exists_lu_gtWord_mul_antiDiag_iff (by omega)]; push Not; exact ⟨0, 0, rfl⟩
end Witnesses

end Papers.arxiv_2209_03389
