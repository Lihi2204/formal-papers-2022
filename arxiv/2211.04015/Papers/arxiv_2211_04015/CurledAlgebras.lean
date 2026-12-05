module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sin-Ei Takahasi, Kiyoshi Shirayanagi,
   Makoto Tsukada, "A Classification of Two-dimensional Endo-commutative Algebras over F_2",
   arXiv:2211.04015v1, https://arxiv.org/abs/2211.04015. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04015.StructureMatrix

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped Papers.arxiv_2211_04015.NonUnitalAlgEquiv

/-!
# Endo-Commutative Two-Dimensional Curled Algebras over $\mathbb{F}_2$

This module formalizes Sections 4, 5, and 6 of Takahasi, Shirayanagi, and Tsukada
(`arXiv:2211.04015` v1), including general coordinate criteria for curled, unital,
commutative, and associative two-dimensional $\mathbb{F}_2$-algebras, the polynomial
characterizations of curled and endo-commutative curled algebras (Lemmas 3–4 and
Proposition 3), the unital/commutative/associative characterizations (Lemmas 5–6, Lemma 8,
Proposition 4, Corollary 2), and the complete eight-class isomorphism classification
`ECC^2_0, ..., ECC^2_7` (Lemmas 9–13, Theorem 1, Proposition 5).
-/

@[expose] public section

namespace Papers.arxiv_2211_04015

open NonAssocAlgebra

/-! ### 1. Coordinate Criteria on Two-Dimensional `F_2`-Algebras -/

/-- Coordinate characterization of curledness (`x` and `x²` linearly dependent for all `x`)
for a two-dimensional `ZMod 2`-algebra `AlgOfMat M`. -/
theorem isCurled_algOfMat_iff (M : StructMat) :
    IsCurled (ZMod 2) (AlgOfMat M) ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 + M 2 0 + M 3 0 = M 1 1 + M 2 1 + M 3 1 := by
  rw [isCurled_iff]
  constructor
  · intro h
    rcases h (AlgOfMat.e₀ M) with ⟨c₀, hc₀⟩
    rcases h (AlgOfMat.e₁ M) with ⟨c₁, hc₁⟩
    rcases h ⟨(1, 1)⟩ with ⟨c₁₁, hc₁₁⟩
    have hm01 : M 0 1 = 0 := by
      have h0 := congrArg (Prod.snd ∘ OfBilin.val) hc₀
      simpa [AlgOfMat.e₀_val, OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply] using h0
    have hm10 : M 1 0 = 0 := by
      have h1 := congrArg (Prod.fst ∘ OfBilin.val) hc₁
      simpa [AlgOfMat.e₁_val, OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply] using h1
    refine ⟨hm01, hm10, ?_⟩
    have h11_1 := congrArg (Prod.fst ∘ OfBilin.val) hc₁₁
    have h11_2 := congrArg (Prod.snd ∘ OfBilin.val) hc₁₁
    simp only [OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply, Function.comp_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, one_mul, hm01, hm10,
      zero_add, add_zero] at h11_1 h11_2
    exact h11_1.trans h11_2.symm
  · rintro ⟨hm01, hm10, htrace⟩ ⟨⟨x₁, x₂⟩⟩
    fin_cases x₁ <;> fin_cases x₂
    · refine ⟨0, ?_⟩
      apply OfBilin.ext; ext <;>
        (simp only [OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply, hm01, hm10,
          Prod.smul_fst, Prod.smul_snd]
         generalize M 0 0 = m00; generalize M 1 1 = m11; generalize M 2 0 = m20
         generalize M 2 1 = m21; generalize M 3 0 = m30; generalize M 3 1 = m31
         revert m00 m11 m20 m21 m30 m31; decide)
    · refine ⟨M 1 1, ?_⟩
      apply OfBilin.ext; ext <;>
        (simp only [OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply, hm01, hm10,
          Prod.smul_fst, Prod.smul_snd]
         generalize M 0 0 = m00; generalize M 1 1 = m11; generalize M 2 0 = m20
         generalize M 2 1 = m21; generalize M 3 0 = m30; generalize M 3 1 = m31
         revert m00 m11 m20 m21 m30 m31; decide)
    · refine ⟨M 0 0, ?_⟩
      apply OfBilin.ext; ext <;>
        (simp only [OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply, hm01, hm10,
          Prod.smul_fst, Prod.smul_snd]
         generalize M 0 0 = m00; generalize M 1 1 = m11; generalize M 2 0 = m20
         generalize M 2 1 = m21; generalize M 3 0 = m30; generalize M 3 1 = m31
         revert m00 m11 m20 m21 m30 m31; decide)
    · refine ⟨M 0 0 + M 2 0 + M 3 0, ?_⟩
      apply OfBilin.ext; ext <;>
        (simp only [OfBilin.mul_val, OfBilin.smul_val, bilinOfMat_apply, hm10, hm01,
          Prod.smul_fst, Prod.smul_snd]
         generalize M 0 0 = m00 at htrace ⊢
         generalize M 1 1 = m11 at htrace ⊢
         generalize M 2 0 = m20 at htrace ⊢
         generalize M 2 1 = m21 at htrace ⊢
         generalize M 3 0 = m30 at htrace ⊢
         generalize M 3 1 = m31 at htrace ⊢
         revert m00 m11 m20 m21 m30 m31; decide)

/-- Coordinate characterization of unitality (`IsUnitalMul`) for `AlgOfMat M`. -/
theorem isUnitalMul_algOfMat_iff (M : StructMat) :
    IsUnitalMul (AlgOfMat M) ↔
      ∃ α β : ZMod 2,
        (⟨(α, β)⟩ : AlgOfMat M) * AlgOfMat.e₀ M = AlgOfMat.e₀ M ∧
        AlgOfMat.e₀ M * (⟨(α, β)⟩ : AlgOfMat M) = AlgOfMat.e₀ M ∧
        (⟨(α, β)⟩ : AlgOfMat M) * AlgOfMat.e₁ M = AlgOfMat.e₁ M ∧
        AlgOfMat.e₁ M * (⟨(α, β)⟩ : AlgOfMat M) = AlgOfMat.e₁ M := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u.val.1, u.val.2, (hu _).1, (hu _).2, (hu _).1, (hu _).2⟩
  · rintro ⟨α, β, h1, h2, h3, h4⟩
    refine ⟨⟨(α, β)⟩, fun x ↦ ?_⟩
    rcases x with ⟨⟨x₁, x₂⟩⟩
    have hx : (⟨(x₁, x₂)⟩ : AlgOfMat M) = x₁ • AlgOfMat.e₀ M + x₂ • AlgOfMat.e₁ M := by
      apply OfBilin.ext; ext <;> simp
    rw [hx]
    constructor
    · rw [mul_add, mul_smul_comm, mul_smul_comm, h1, h3]
    · rw [add_mul, smul_mul_assoc, smul_mul_assoc, h2, h4]

/-- Coordinate characterization of commutativity (`IsCommutativeMul`) for `AlgOfMat M`. -/
theorem isCommutativeMul_algOfMat_iff (M : StructMat) :
    IsCommutativeMul (AlgOfMat M) ↔ M 2 0 = M 3 0 ∧ M 2 1 = M 3 1 := by
  constructor
  · intro hcomm
    have h01 := hcomm.mul_comm' (AlgOfMat.e₀ M) (AlgOfMat.e₁ M)
    have h1 := congrArg (Prod.fst ∘ OfBilin.val) h01
    have h2 := congrArg (Prod.snd ∘ OfBilin.val) h01
    simp only [AlgOfMat.e₀_val, AlgOfMat.e₁_val, OfBilin.mul_val, bilinOfMat_apply,
      Function.comp_apply, mul_one, one_mul, mul_zero, zero_mul, zero_add, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨hc0, hc1⟩
    refine ⟨fun u v ↦ ?_⟩
    apply OfBilin.ext; ext
    · simp only [OfBilin.mul_val, bilinOfMat_apply, hc0]; ring
    · simp only [OfBilin.mul_val, bilinOfMat_apply, hc1]; ring

/-- Coordinate characterization of associativity (`IsAssociativeMul`) for `AlgOfMat M`: it holds
if and only if all eight basis triple products associate. -/
theorem isAssociativeMul_algOfMat_iff (M : StructMat) :
    IsAssociativeMul (AlgOfMat M) ↔
      ∀ i j k : Fin 2,
        (AlgOfMat.basis M i * AlgOfMat.basis M j) * AlgOfMat.basis M k =
          AlgOfMat.basis M i * (AlgOfMat.basis M j * AlgOfMat.basis M k) := by
  constructor
  · intro hassoc i j k
    exact hassoc.mul_assoc' _ _ _
  · intro htriple
    refine ⟨fun x y z ↦ ?_⟩
    have hx : x = x.val.1 • AlgOfMat.basis M 0 + x.val.2 • AlgOfMat.basis M 1 := by
      apply OfBilin.ext; ext <;> simp
    have hy : y = y.val.1 • AlgOfMat.basis M 0 + y.val.2 • AlgOfMat.basis M 1 := by
      apply OfBilin.ext; ext <;> simp
    have hz : z = z.val.1 • AlgOfMat.basis M 0 + z.val.2 • AlgOfMat.basis M 1 := by
      apply OfBilin.ext; ext <;> simp
    conv_lhs => rw [hx, hy, hz]
    conv_rhs => rw [hx, hy, hz]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, htriple]

/-- Computable coordinate characterization of associativity (`IsAssociativeMul`) for
`AlgOfMat M`. -/
theorem isAssociativeMul_algOfMat_iff_coords (M : StructMat) :
    IsAssociativeMul (AlgOfMat M) ↔
      ∀ x₁ x₂ y₁ y₂ z₁ z₂ : ZMod 2,
        ((⟨(x₁, x₂)⟩ : AlgOfMat M) * ⟨(y₁, y₂)⟩) * ⟨(z₁, z₂)⟩ =
          (⟨(x₁, x₂)⟩ : AlgOfMat M) * (⟨(y₁, y₂)⟩ * ⟨(z₁, z₂)⟩) :=
  ⟨fun h _ _ _ _ _ _ ↦ h.mul_assoc' _ _ _,
   fun h ↦ ⟨fun ⟨⟨x₁, x₂⟩⟩ ⟨⟨y₁, y₂⟩⟩ ⟨⟨z₁, z₂⟩⟩ ↦ h x₁ x₂ y₁ y₂ z₁ z₂⟩⟩

/-- Turn a `2 × 2` matrix over `ZMod 2` with unit determinant into `GL (Fin 2) (ZMod 2)`. -/
def mkGL2 (a b c d : ZMod 2) (hdet : a * d + b * c = 1) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => d | 0, 1 => b | 1, 0 => c | 1, 1 => a
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hdet, add_comm (b * c) (a * d),
        mul_comm b a, mul_comm d c, mul_comm c b, mul_comm d a, CharTwo.add_self_eq_zero]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hdet, add_comm (b * c) (a * d),
        mul_comm c a, mul_comm d b, mul_comm d a, mul_comm c b, CharTwo.add_self_eq_zero]

/-- Underlying `2 × 2` matrix of `mkGL2 a b c d hdet`. -/
theorem mkGL2_val (a b c d : ZMod 2) (hdet : a * d + b * c = 1) :
    (mkGL2 a b c d hdet).val = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

/-- Underlying `2 × 2` matrix of `(mkGL2 a b c d hdet)⁻¹`. -/
theorem mkGL2_inv_val (a b c d : ZMod 2) (hdet : a * d + b * c = 1) :
    (mkGL2 a b c d hdet)⁻¹.val = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => d | 0, 1 => b | 1, 0 => c | 1, 1 => a := rfl

/-- If no invertible `2 × 2` matrix over `ZMod 2` intertwines `M` and `M'` via `tensorLift`,
then `AlgOfMat M` and `AlgOfMat M'` are not isomorphic. -/
theorem not_algEquiv_of_no_matrix (M M' : StructMat)
    (hno : ¬∃ a b c d : ZMod 2, a * d + b * c = 1 ∧
      let X : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
      tensorLift X * M' = M * X) :
    ¬Nonempty (AlgOfMat M ≃ₙₐ[ZMod 2] AlgOfMat M') := by
  rw [algEquiv_algOfMat_iff_exists_gl2]
  rintro ⟨X, hX⟩
  apply hno
  refine ⟨X.val 0 0, X.val 0 1, X.val 1 0, X.val 1 1, ?_, ?_⟩
  · have hmul00 : X.val 0 0 * X⁻¹.val 0 0 + X.val 0 1 * X⁻¹.val 1 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using congrFun₂ X.val_inv 0 0
    have hmul01 : X.val 0 0 * X⁻¹.val 0 1 + X.val 0 1 * X⁻¹.val 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using congrFun₂ X.val_inv 0 1
    have hmul10 : X.val 1 0 * X⁻¹.val 0 0 + X.val 1 1 * X⁻¹.val 1 0 = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using congrFun₂ X.val_inv 1 0
    have hmul11 : X.val 1 0 * X⁻¹.val 0 1 + X.val 1 1 * X⁻¹.val 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using congrFun₂ X.val_inv 1 1
    generalize X.val 0 0 = a at hmul00 hmul01 ⊢
    generalize X.val 0 1 = b at hmul00 hmul01 ⊢
    generalize X.val 1 0 = c at hmul10 hmul11 ⊢
    generalize X.val 1 1 = d at hmul10 hmul11 ⊢
    generalize X⁻¹.val 0 0 = a' at hmul00 hmul10 ⊢
    generalize X⁻¹.val 0 1 = b' at hmul01 hmul11 ⊢
    generalize X⁻¹.val 1 0 = c' at hmul00 hmul10 ⊢
    generalize X⁻¹.val 1 1 = d' at hmul01 hmul11 ⊢
    revert a b c d a' b' c' d'
    decide
  · have hXeq : (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => X.val 0 0 | 0, 1 => X.val 0 1 | 1, 0 => X.val 1 0 | 1, 1 => X.val 1 1) =
        X.val := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    dsimp only
    rw [hXeq]
    calc
      tensorLift X.val * M'
        = tensorLift X.val * (tensorLift X⁻¹.val * M * X.val) := by rw [hX]
      _ = (tensorLift X.val * tensorLift X⁻¹.val) * (M * X.val) := by
          simp only [Matrix.mul_assoc]
      _ = M * X.val := by
          rw [← tensorLift_mul, Units.mul_inv, tensorLift_one, Matrix.one_mul]

/-! ### 2. Curled Structure Matrices and Polynomial Characterization (Section 4) -/

/-- The structure matrix `C(a, b, c, d; ε, δ)` of Section 4:
`e² = ε e`, `f² = δ f`, `ef = a e + b f`, `fe = c e + d f`. -/
def curledMat (a b c d ε δ : ZMod 2) : StructMat :=
  structMat ε 0 0 δ a b c d

/-- The two-dimensional `F_2`-algebra `C(a, b, c, d; ε, δ)` defined by `curledMat a b c d ε δ`. -/
abbrev CurledAlg (a b c d ε δ : ZMod 2) := AlgOfMat (curledMat a b c d ε δ)

/-- Every two-dimensional curled `ZMod 2`-algebra is isomorphic to `CurledAlg a b c d ε δ` for
some parameters `a, b, c, d, ε, δ ∈ ZMod 2`. -/
theorem exists_curledAlg_algEquiv {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    ∃ a b c d ε δ : ZMod 2, Nonempty (A ≃ₙₐ[ZMod 2] CurledAlg a b c d ε δ) := by
  rcases exists_algEquiv_algOfMat hdim with ⟨M, ⟨φ⟩⟩
  have hcurledM : IsCurled (ZMod 2) (AlgOfMat M) := (isCurled_congr φ).mp hcurled
  rcases (isCurled_algOfMat_iff M).mp hcurledM with ⟨hm01, hm10, _⟩
  have hmat : curledMat (M 2 0) (M 2 1) (M 3 0) (M 3 1) (M 0 0) (M 1 1) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [curledMat, hm01, hm10]
  exact ⟨M 2 0, M 2 1, M 3 0, M 3 1, M 0 0, M 1 1, ⟨hmat ▸ φ⟩⟩

/-- **Lemma 3 (`lem:curled`)**: `C(a, b, c, d; ε, δ)` is curled if and only if
`ε + a + c = δ + b + d`. -/
theorem isCurled_curledAlg_iff (a b c d ε δ : ZMod 2) :
    IsCurled (ZMod 2) (CurledAlg a b c d ε δ) ↔ ε + a + c = δ + b + d := by
  rw [isCurled_algOfMat_iff]
  simp [curledMat]

/-- **Lemma 4 (Section 4)**: `C(a, b, c, d; ε, δ)` is endo-commutative and curled if and only
if the six scalars satisfy the seven equations of Lemma 4 (eq. (10)). -/
theorem isEndoCommutative_and_isCurled_curledAlg_iff (a b c d ε δ : ZMod 2) :
    (IsEndoCommutative (CurledAlg a b c d ε δ) ∧ IsCurled (ZMod 2) (CurledAlg a b c d ε δ)) ↔
      (ε + δ + a + b + c + d = 0) ∧
      (a * (ε * δ + ε + b + b * c) = 0) ∧
      (c * (ε * δ + ε + a * d + d) = 0) ∧
      (ε * (a + c + a * d + b * c) = 0) ∧
      (b * (ε * δ + δ + a + a * d) = 0) ∧
      (d * (ε * δ + δ + b * c + c) = 0) ∧
      (δ * (b * c + b + d + a * d) = 0) := by
  rw [isEndoCommutative_algOfMat_iff, isCurled_curledAlg_iff, IsEndoCommutativeMat_def]
  revert a b c d ε δ
  decide

/-! ### 3. The Twenty Curled Endo-Commutative Matrices `C₀, ..., C₁₅` (Section 4) -/

/-- `C₀ = C(0, 0, 0, 0; 0, 0)` (zero algebra). -/
def C0 : StructMat := curledMat 0 0 0 0 0 0
/-- `C₁ = C(0, 1, 0, 1; 0, 0)`. -/
def C1 : StructMat := curledMat 0 1 0 1 0 0
/-- `C_{1'} = C(1, 0, 1, 0; 0, 0)`. -/
def C1' : StructMat := curledMat 1 0 1 0 0 0
/-- `C_{1''} = C(1, 1, 1, 1; 0, 0)`. -/
def C1'' : StructMat := curledMat 1 1 1 1 0 0
/-- `C₂ = C(0, 1, 1, 0; 0, 0)`. -/
def C2 : StructMat := curledMat 0 1 1 0 0 0
/-- `C₃ = C(1, 0, 0, 1; 0, 0)`. -/
def C3 : StructMat := curledMat 1 0 0 1 0 0
/-- `C₄ = C(0, 1, 0, 0; 1, 0)`. -/
def C4 : StructMat := curledMat 0 1 0 0 1 0
/-- `C₅ = C(1, 1, 0, 1; 1, 0)`. -/
def C5 : StructMat := curledMat 1 1 0 1 1 0
/-- `C₆ = C(0, 1, 1, 1; 1, 0)`. -/
def C6 : StructMat := curledMat 0 1 1 1 1 0
/-- `C₇ = C(0, 0, 0, 1; 1, 0)`. -/
def C7 : StructMat := curledMat 0 0 0 1 1 0
/-- `C₈ = C(1, 1, 1, 0; 0, 1)`. -/
def C8 : StructMat := curledMat 1 1 1 0 0 1
/-- `C₉ = C(1, 0, 1, 1; 0, 1)`. -/
def C9 : StructMat := curledMat 1 0 1 1 0 1
/-- `C₁₀ = C(0, 0, 1, 0; 0, 1)`. -/
def C10 : StructMat := curledMat 0 0 1 0 0 1
/-- `C₁₁ = C(1, 0, 0, 0; 0, 1)`. -/
def C11 : StructMat := curledMat 1 0 0 0 0 1
/-- `C₁₂ = C(0, 0, 0, 0; 1, 1)`. -/
def C12 : StructMat := curledMat 0 0 0 0 1 1
/-- `C_{12'} = C(0, 1, 0, 1; 1, 1)`. -/
def C12' : StructMat := curledMat 0 1 0 1 1 1
/-- `C_{12''} = C(1, 0, 1, 0; 1, 1)`. -/
def C12'' : StructMat := curledMat 1 0 1 0 1 1
/-- `C₁₃ = C(1, 1, 1, 1; 1, 1)`. -/
def C13 : StructMat := curledMat 1 1 1 1 1 1
/-- `C₁₄ = C(0, 1, 1, 0; 1, 1)`. -/
def C14 : StructMat := curledMat 0 1 1 0 1 1
/-- `C₁₅ = C(1, 0, 0, 1; 1, 1)`. -/
def C15 : StructMat := curledMat 1 0 0 1 1 1

/-- The family `ECC_{00} = {C₀, C₁, C_{1'}, C_{1''}, C₂, C₃}` of Section 4. -/
def ECC00 : Finset StructMat := {C0, C1, C1', C1'', C2, C3}

/-- The family `ECC_{10} = {C₄, C₅, C₆, C₇}` of Section 4. -/
def ECC10 : Finset StructMat := {C4, C5, C6, C7}

/-- The family `ECC_{01} = {C₈, C₉, C₁₀, C₁₁}` of Section 4. -/
def ECC01 : Finset StructMat := {C8, C9, C10, C11}

/-- The family `ECC_{11} = {C₁₂, C_{12'}, C_{12''}, C₁₃, C₁₄, C₁₅}` of Section 4. -/
def ECC11 : Finset StructMat := {C12, C12', C12'', C13, C14, C15}

/-- The union `ECC_{00} ∪ ECC_{10} ∪ ECC_{01} ∪ ECC_{11}` of all twenty curled endo-commutative
structure matrices over `ZMod 2`. -/
def ECCAll : Finset StructMat := ECC00 ∪ ECC10 ∪ ECC01 ∪ ECC11

/-- Membership in `ECCAll` is equivalent to satisfying the curled endo-commutative system. -/
theorem curledMat_mem_eccAll_iff (a b c d ε δ : ZMod 2) :
    curledMat a b c d ε δ ∈ ECCAll ↔
      IsEndoCommutative (CurledAlg a b c d ε δ) ∧ IsCurled (ZMod 2) (CurledAlg a b c d ε δ) := by
  rw [isEndoCommutative_and_isCurled_curledAlg_iff]
  revert a b c d ε δ
  decide

/-- **Proposition 3 (`pro:ec-curled`, part 1)**: Every algebra in
`ECC_{00} ∪ ECC_{10} ∪ ECC_{01} ∪ ECC_{11}` is endo-commutative and curled. -/
theorem mem_eccAll_isEndoCommutative_and_isCurled {M : StructMat} (hM : M ∈ ECCAll) :
    IsEndoCommutative (AlgOfMat M) ∧ IsCurled (ZMod 2) (AlgOfMat M) := by
  simp only [ECCAll, ECC00, ECC10, ECC01, ECC11, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hM
  rcases hM with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl))) <;>
    exact (curledMat_mem_eccAll_iff _ _ _ _ _ _).mp (by decide)

/-- **Proposition 3 (`pro:ec-curled`, part 2)**: Every two-dimensional endo-commutative curled
algebra over `F_2` is isomorphic to `AlgOfMat M` for some `M ∈ ECCAll`. -/
theorem exists_mem_eccAll_algEquiv {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hec : IsEndoCommutative A)
    (hcurled : IsCurled (ZMod 2) A) :
    ∃ M ∈ ECCAll, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
  rcases exists_curledAlg_algEquiv hdim hcurled with ⟨a, b, c, d, ε, δ, ⟨φ⟩⟩
  refine ⟨curledMat a b c d ε δ, ?_, ⟨φ⟩⟩
  rw [curledMat_mem_eccAll_iff]
  exact ⟨(isEndoCommutative_congr φ).mp hec, (isCurled_congr φ).mp hcurled⟩

/-! ### 4. Unital, Commutative, and Associative Curled Algebras (Section 5) -/

/-- **Lemma 5 (`lem:unital-curled`)**: A curled algebra `C(a, b, c, d; ε, δ)` is unital if and
only if it equals one of `C₁₂`, `C_{12'}`, `C_{12''}`. -/
theorem isUnitalMul_curledAlg_iff (a b c d ε δ : ZMod 2)
    (hcurled : IsCurled (ZMod 2) (CurledAlg a b c d ε δ)) :
    IsUnitalMul (CurledAlg a b c d ε δ) ↔
      curledMat a b c d ε δ ∈ ({C12, C12', C12''} : Finset StructMat) := by
  rw [isCurled_curledAlg_iff] at hcurled
  rw [isUnitalMul_algOfMat_iff]
  simp only [AlgOfMat.e₀_val, AlgOfMat.e₁_val, OfBilin.mul_val, bilinOfMat_apply,
    OfBilin.ext_iff, Prod.mk.injEq]
  revert a b c d ε δ
  decide

/-- **Lemma 6 (`lem:comm-curled`)**: A curled algebra `C(a, b, c, d; ε, δ)` is commutative if and
only if it equals one of `C₀, C₁, C_{1'}, C_{1''}, C₁₂, C_{12'}, C_{12''}, C₁₃`. -/
theorem isCommutativeMul_curledAlg_iff (a b c d ε δ : ZMod 2)
    (hcurled : IsCurled (ZMod 2) (CurledAlg a b c d ε δ)) :
    IsCommutativeMul (CurledAlg a b c d ε δ) ↔
      curledMat a b c d ε δ ∈ ({C0, C1, C1', C1'', C12, C12', C12'', C13} : Finset StructMat) := by
  rw [isCurled_curledAlg_iff] at hcurled
  rw [isCommutativeMul_algOfMat_iff]
  revert a b c d ε δ
  decide

/-- **Lemma 8 (`lem:assoc-curled`)**: A curled algebra `C(a, b, c, d; ε, δ)` is associative if and
only if it equals one of `C₀, C₄, C₇, C₁₀, C₁₁, C₁₂, C_{12'}, C_{12''}, C₁₄, C₁₅`. -/
theorem isAssociativeMul_curledAlg_iff (a b c d ε δ : ZMod 2)
    (hcurled : IsCurled (ZMod 2) (CurledAlg a b c d ε δ)) :
    IsAssociativeMul (CurledAlg a b c d ε δ) ↔
      curledMat a b c d ε δ ∈
        ({C0, C4, C7, C10, C11, C12, C12', C12'', C14, C15} : Finset StructMat) := by
  rw [isCurled_curledAlg_iff] at hcurled
  rw [isAssociativeMul_algOfMat_iff_coords]
  simp only [OfBilin.mul_val, bilinOfMat_apply, OfBilin.ext_iff, Prod.mk.injEq]
  revert a b c d ε δ
  decide

/-- **Proposition 4 (`pro:3special-curled`, part (i))**: A two-dimensional curled algebra over
`F_2` is unital if and only if it is isomorphic to `C₁₂`, `C_{12'}`, or `C_{12''}`. -/
theorem isUnitalMul_curled_iff_iso {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    IsUnitalMul A ↔
      ∃ M ∈ ({C12, C12', C12''} : Finset StructMat), Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
  rcases exists_curledAlg_algEquiv hdim hcurled with ⟨a, b, c, d, ε, δ, ⟨φ⟩⟩
  have hc : IsCurled (ZMod 2) (CurledAlg a b c d ε δ) := (isCurled_congr φ).mp hcurled
  constructor
  · intro hu
    have hmem := (isUnitalMul_curledAlg_iff a b c d ε δ hc).mp ((isUnitalMul_congr φ).mp hu)
    exact ⟨curledMat a b c d ε δ, hmem, ⟨φ⟩⟩
  · rintro ⟨M, hM, ⟨ψ⟩⟩
    have huM : IsUnitalMul (AlgOfMat M) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl <;>
        exact (isUnitalMul_curledAlg_iff _ _ _ _ _ _
          (by rw [isCurled_curledAlg_iff]; first | done | decide)).mpr (by decide)
    exact (isUnitalMul_congr ψ).mpr huM

/-- **Proposition 4 (`pro:3special-curled`, part (ii))**: A two-dimensional curled algebra over
`F_2` is commutative if and only if it is isomorphic to one of
`C₀, C₁, C_{1'}, C_{1''}, C₁₂, C_{12'}, C_{12''}, C₁₃`. -/
theorem isCommutativeMul_curled_iff_iso {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    IsCommutativeMul A ↔
      ∃ M ∈ ({C0, C1, C1', C1'', C12, C12', C12'', C13} : Finset StructMat),
        Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
  rcases exists_curledAlg_algEquiv hdim hcurled with ⟨a, b, c, d, ε, δ, ⟨φ⟩⟩
  have hc : IsCurled (ZMod 2) (CurledAlg a b c d ε δ) := (isCurled_congr φ).mp hcurled
  constructor
  · intro hcomm
    have hmem :=
      (isCommutativeMul_curledAlg_iff a b c d ε δ hc).mp ((isCommutativeMul_congr φ).mp hcomm)
    exact ⟨curledMat a b c d ε δ, hmem, ⟨φ⟩⟩
  · rintro ⟨M, hM, ⟨ψ⟩⟩
    have hcM : IsCommutativeMul (AlgOfMat M) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (isCommutativeMul_curledAlg_iff _ _ _ _ _ _
          (by rw [isCurled_curledAlg_iff]; first | done | decide)).mpr (by decide)
    exact (isCommutativeMul_congr ψ).mpr hcM

/-- **Proposition 4 (`pro:3special-curled`, part (iii))**: A two-dimensional curled algebra over
`F_2` is associative if and only if it is isomorphic to one of
`C₀, C₄, C₇, C₁₀, C₁₁, C₁₂, C_{12'}, C_{12''}, C₁₄, C₁₅`. -/
theorem isAssociativeMul_curled_iff_iso {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    IsAssociativeMul A ↔
      ∃ M ∈ ({C0, C4, C7, C10, C11, C12, C12', C12'', C14, C15} : Finset StructMat),
        Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
  rcases exists_curledAlg_algEquiv hdim hcurled with ⟨a, b, c, d, ε, δ, ⟨φ⟩⟩
  have hc : IsCurled (ZMod 2) (CurledAlg a b c d ε δ) := (isCurled_congr φ).mp hcurled
  constructor
  · intro hassoc
    have hmem :=
      (isAssociativeMul_curledAlg_iff a b c d ε δ hc).mp ((isAssociativeMul_congr φ).mp hassoc)
    exact ⟨curledMat a b c d ε δ, hmem, ⟨φ⟩⟩
  · rintro ⟨M, hM, ⟨ψ⟩⟩
    have haM : IsAssociativeMul (AlgOfMat M) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (isAssociativeMul_curledAlg_iff _ _ _ _ _ _
          (by rw [isCurled_curledAlg_iff]; first | done | decide)).mpr (by decide)
    exact (isAssociativeMul_congr ψ).mpr haM

/-- **Corollary 2 (`cor:3special-curled`)**: Every unital, commutative, or associative
two-dimensional curled algebra over `F_2` is endo-commutative. -/
theorem isEndoCommutative_of_curled_of_special {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A)
    (hspecial : IsUnitalMul A ∨ IsCommutativeMul A ∨ IsAssociativeMul A) :
    IsEndoCommutative A := by
  have hex : ∃ M ∈ ECCAll, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
    rcases hspecial with hu | hc | ha
    · rcases (isUnitalMul_curled_iff_iso hdim hcurled).mp hu with ⟨M, hM, hφ⟩
      refine ⟨M, ?_, hφ⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl <;> decide
    · rcases (isCommutativeMul_curled_iff_iso hdim hcurled).mp hc with ⟨M, hM, hφ⟩
      refine ⟨M, ?_, hφ⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (isAssociativeMul_curled_iff_iso hdim hcurled).mp ha with ⟨M, hM, hφ⟩
      refine ⟨M, ?_, hφ⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hex with ⟨M, hM, ⟨φ⟩⟩
  exact (isEndoCommutative_congr φ).mpr (mem_eccAll_isEndoCommutative_and_isCurled hM).1

/-! ### 5. Isomorphism Reductions and Classification of Curled Algebras (Section 6) -/

/-- Swap basis matrix `[[0, 1], [1, 0]] ∈ GL_2(F_2)`. -/
def gl2Swap : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := mkGL2 0 1 1 0 (by decide)
/-- Lower shear matrix `[[1, 0], [1, 1]] ∈ GL_2(F_2)`. -/
def gl2ShearLower : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := mkGL2 1 0 1 1 (by decide)
/-- Upper shear matrix `[[1, 1], [0, 1]] ∈ GL_2(F_2)`. -/
def gl2ShearUpper : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := mkGL2 1 1 0 1 (by decide)
/-- Order-3 rotation matrix `[[0, 1], [1, 1]] ∈ GL_2(F_2)`. -/
def gl2Rot1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := mkGL2 0 1 1 1 (by decide)
/-- Inverse order-3 rotation matrix `[[1, 1], [1, 0]] ∈ GL_2(F_2)`. -/
def gl2Rot2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := mkGL2 1 1 1 0 (by decide)

/-- **Lemma 9 (`lem:iso-ec-curled1`, 1)**: Explicit algebra isomorphism `C₁ ≃ C_{1'}`. -/
def algEquiv_C1_C1' : AlgOfMat C1 ≃ₙₐ[ZMod 2] AlgOfMat C1' :=
  algEquivOfGL2 gl2Swap (by decide)

/-- **Lemma 9 (`lem:iso-ec-curled1`, 2)**: Explicit algebra isomorphism `C₁ ≃ C_{1''}`. -/
def algEquiv_C1_C1'' : AlgOfMat C1 ≃ₙₐ[ZMod 2] AlgOfMat C1'' :=
  algEquivOfGL2 gl2ShearLower (by decide)

/-- **Lemma 9 (`lem:iso-ec-curled1`, 3)**: Explicit algebra isomorphism `C₅ ≃ C₃`. -/
def algEquiv_C5_C3 : AlgOfMat C5 ≃ₙₐ[ZMod 2] AlgOfMat C3 :=
  (algEquivOfGL2 gl2ShearUpper (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 4)**: Explicit algebra isomorphism `C₆ ≃ C₂`. -/
def algEquiv_C6_C2 : AlgOfMat C6 ≃ₙₐ[ZMod 2] AlgOfMat C2 :=
  (algEquivOfGL2 gl2Rot1 (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 5)**: Explicit algebra isomorphism `C₈ ≃ C₆`. -/
def algEquiv_C8_C6 : AlgOfMat C8 ≃ₙₐ[ZMod 2] AlgOfMat C6 :=
  (algEquivOfGL2 gl2Swap (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 6)**: Explicit algebra isomorphism `C₉ ≃ C₅`. -/
def algEquiv_C9_C5 : AlgOfMat C9 ≃ₙₐ[ZMod 2] AlgOfMat C5 :=
  (algEquivOfGL2 gl2Swap (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 7)**: Explicit algebra isomorphism `C₁₀ ≃ C₄`. -/
def algEquiv_C10_C4 : AlgOfMat C10 ≃ₙₐ[ZMod 2] AlgOfMat C4 :=
  (algEquivOfGL2 gl2Swap (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 8)**: Explicit algebra isomorphism `C₁₁ ≃ C₇`. -/
def algEquiv_C11_C7 : AlgOfMat C11 ≃ₙₐ[ZMod 2] AlgOfMat C7 :=
  (algEquivOfGL2 gl2Swap (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 9)**: Explicit algebra isomorphism `C₁₂ ≃ C_{12'}`. -/
def algEquiv_C12_C12' : AlgOfMat C12 ≃ₙₐ[ZMod 2] AlgOfMat C12' :=
  algEquivOfGL2 gl2Rot1 (by decide)

/-- **Lemma 9 (`lem:iso-ec-curled1`, 10)**: Explicit algebra isomorphism `C₁₂ ≃ C_{12''}`. -/
def algEquiv_C12_C12'' : AlgOfMat C12 ≃ₙₐ[ZMod 2] AlgOfMat C12'' :=
  algEquivOfGL2 gl2Rot2 (by decide)

/-- **Lemma 9 (`lem:iso-ec-curled1`, 11)**: Explicit algebra isomorphism `C₁₄ ≃ C₄`. -/
def algEquiv_C14_C4 : AlgOfMat C14 ≃ₙₐ[ZMod 2] AlgOfMat C4 :=
  (algEquivOfGL2 gl2Rot1 (by decide)).symm

/-- **Lemma 9 (`lem:iso-ec-curled1`, 12)**: Explicit algebra isomorphism `C₁₅ ≃ C₇`. -/
def algEquiv_C15_C7 : AlgOfMat C15 ≃ₙₐ[ZMod 2] AlgOfMat C7 :=
  (algEquivOfGL2 gl2Rot1 (by decide)).symm

/-- **Lemma 10 (`lem:ECC00`)**: No two of `C₀, C₁, C₂, C₃` are isomorphic. -/
theorem not_algEquiv_C0_C1 : ¬Nonempty (AlgOfMat C0 ≃ₙₐ[ZMod 2] AlgOfMat C1) :=
  not_algEquiv_of_no_matrix C0 C1 (by decide)
theorem not_algEquiv_C0_C2 : ¬Nonempty (AlgOfMat C0 ≃ₙₐ[ZMod 2] AlgOfMat C2) :=
  not_algEquiv_of_no_matrix C0 C2 (by decide)
theorem not_algEquiv_C0_C3 : ¬Nonempty (AlgOfMat C0 ≃ₙₐ[ZMod 2] AlgOfMat C3) :=
  not_algEquiv_of_no_matrix C0 C3 (by decide)
theorem not_algEquiv_C1_C2 : ¬Nonempty (AlgOfMat C1 ≃ₙₐ[ZMod 2] AlgOfMat C2) :=
  not_algEquiv_of_no_matrix C1 C2 (by decide)
theorem not_algEquiv_C1_C3 : ¬Nonempty (AlgOfMat C1 ≃ₙₐ[ZMod 2] AlgOfMat C3) :=
  not_algEquiv_of_no_matrix C1 C3 (by decide)
theorem not_algEquiv_C2_C3 : ¬Nonempty (AlgOfMat C2 ≃ₙₐ[ZMod 2] AlgOfMat C3) :=
  not_algEquiv_of_no_matrix C2 C3 (by decide)

/-- **Lemma 11 (`lem:ECC10`)**: No two of `C₄, C₅, C₆, C₇` are isomorphic. -/
theorem not_algEquiv_C4_C5 : ¬Nonempty (AlgOfMat C4 ≃ₙₐ[ZMod 2] AlgOfMat C5) :=
  not_algEquiv_of_no_matrix C4 C5 (by decide)
theorem not_algEquiv_C4_C6 : ¬Nonempty (AlgOfMat C4 ≃ₙₐ[ZMod 2] AlgOfMat C6) :=
  not_algEquiv_of_no_matrix C4 C6 (by decide)
theorem not_algEquiv_C4_C7 : ¬Nonempty (AlgOfMat C4 ≃ₙₐ[ZMod 2] AlgOfMat C7) :=
  not_algEquiv_of_no_matrix C4 C7 (by decide)
theorem not_algEquiv_C5_C6 : ¬Nonempty (AlgOfMat C5 ≃ₙₐ[ZMod 2] AlgOfMat C6) :=
  not_algEquiv_of_no_matrix C5 C6 (by decide)
theorem not_algEquiv_C5_C7 : ¬Nonempty (AlgOfMat C5 ≃ₙₐ[ZMod 2] AlgOfMat C7) :=
  not_algEquiv_of_no_matrix C5 C7 (by decide)
theorem not_algEquiv_C6_C7 : ¬Nonempty (AlgOfMat C6 ≃ₙₐ[ZMod 2] AlgOfMat C7) :=
  not_algEquiv_of_no_matrix C6 C7 (by decide)

/-- **Lemma 12 (`lem:c12-15`)**: No two of `C₁₂, C₁₃, C₁₄, C₁₅` are isomorphic. -/
theorem not_algEquiv_C12_C13 : ¬Nonempty (AlgOfMat C12 ≃ₙₐ[ZMod 2] AlgOfMat C13) :=
  not_algEquiv_of_no_matrix C12 C13 (by decide)
theorem not_algEquiv_C12_C14 : ¬Nonempty (AlgOfMat C12 ≃ₙₐ[ZMod 2] AlgOfMat C14) :=
  not_algEquiv_of_no_matrix C12 C14 (by decide)
theorem not_algEquiv_C12_C15 : ¬Nonempty (AlgOfMat C12 ≃ₙₐ[ZMod 2] AlgOfMat C15) :=
  not_algEquiv_of_no_matrix C12 C15 (by decide)
theorem not_algEquiv_C13_C14 : ¬Nonempty (AlgOfMat C13 ≃ₙₐ[ZMod 2] AlgOfMat C14) :=
  not_algEquiv_of_no_matrix C13 C14 (by decide)
theorem not_algEquiv_C13_C15 : ¬Nonempty (AlgOfMat C13 ≃ₙₐ[ZMod 2] AlgOfMat C15) :=
  not_algEquiv_of_no_matrix C13 C15 (by decide)
theorem not_algEquiv_C14_C15 : ¬Nonempty (AlgOfMat C14 ≃ₙₐ[ZMod 2] AlgOfMat C15) :=
  not_algEquiv_of_no_matrix C14 C15 (by decide)

/-- Canonical representative `ECC²₀ = C₀` (Theorem 1). -/
def ECC2_0 : StructMat := C0
/-- Canonical representative `ECC²₁ = C₁` (Theorem 1). -/
def ECC2_1 : StructMat := C1
/-- Canonical representative `ECC²₂ = C₂` (Theorem 1). -/
def ECC2_2 : StructMat := C2
/-- Canonical representative `ECC²₃ = C₃` (Theorem 1). -/
def ECC2_3 : StructMat := C3
/-- Canonical representative `ECC²₄ = C₄` (Theorem 1). -/
def ECC2_4 : StructMat := C4
/-- Canonical representative `ECC²₅ = C₇` (Theorem 1). -/
def ECC2_5 : StructMat := C7
/-- Canonical representative `ECC²₆ = C₁₂` (Theorem 1). -/
def ECC2_6 : StructMat := C12
/-- Canonical representative `ECC²₇ = C₁₃` (Theorem 1). -/
def ECC2_7 : StructMat := C13

/-- Indexed family `i ↦ ECC²_i` for `i : Fin 8`. -/
def ecc2Rep (i : Fin 8) : StructMat :=
  match i with
  | 0 => ECC2_0
  | 1 => ECC2_1
  | 2 => ECC2_2
  | 3 => ECC2_3
  | 4 => ECC2_4
  | 5 => ECC2_5
  | 6 => ECC2_6
  | 7 => ECC2_7

private theorem not_algEquiv_ecc2Rep_lt {i j : Fin 8} (hlt : i < j) :
    ¬Nonempty (AlgOfMat (ecc2Rep i) ≃ₙₐ[ZMod 2] AlgOfMat (ecc2Rep j)) := by
  fin_cases i <;> fin_cases j <;> simp at hlt
  all_goals exact not_algEquiv_of_no_matrix _ _ (by decide)

/-- **Lemma 13 (`lem:noniso-ec-curled`) & pairwise distinctness**: No two distinct
representatives `ECC²_i` and `ECC²_j` (`i ≠ j`) are isomorphic. -/
theorem not_algEquiv_ecc2Rep {i j : Fin 8} (hij : i ≠ j) :
    ¬Nonempty (AlgOfMat (ecc2Rep i) ≃ₙₐ[ZMod 2] AlgOfMat (ecc2Rep j)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact not_algEquiv_ecc2Rep_lt hlt
  · exact absurd rfl hij
  · exact fun ⟨φ⟩ ↦ not_algEquiv_ecc2Rep_lt hgt ⟨φ.symm⟩

/-- **Theorem 1 (`thm:ec-curled`)**: Up to algebra isomorphism, two-dimensional
endo-commutative curled algebras over `F_2` are classified into the eight pairwise non-isomorphic
classes `ECC²₀, ECC²₁, ECC²₂, ECC²₃, ECC²₄, ECC²₅, ECC²₆, ECC²₇`. -/
theorem classification_twoDim_endoCommutative_curled {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    IsEndoCommutative A ↔ ∃! i : Fin 8, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ecc2Rep i)) := by
  constructor
  · intro hec
    rcases exists_mem_eccAll_algEquiv hdim hec hcurled with ⟨M, hM, ⟨φ⟩⟩
    have hex : ∃ i : Fin 8, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ecc2Rep i)) := by
      simp only [ECCAll, ECC00, ECC10, ECC01, ECC11, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hM
      rcases hM with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl)))
      · exact ⟨0, ⟨φ⟩⟩
      · exact ⟨1, ⟨φ⟩⟩
      · exact ⟨1, ⟨φ.trans algEquiv_C1_C1'.symm⟩⟩
      · exact ⟨1, ⟨φ.trans algEquiv_C1_C1''.symm⟩⟩
      · exact ⟨2, ⟨φ⟩⟩
      · exact ⟨3, ⟨φ⟩⟩
      · exact ⟨4, ⟨φ⟩⟩
      · exact ⟨3, ⟨φ.trans algEquiv_C5_C3⟩⟩
      · exact ⟨2, ⟨φ.trans algEquiv_C6_C2⟩⟩
      · exact ⟨5, ⟨φ⟩⟩
      · exact ⟨2, ⟨φ.trans (algEquiv_C8_C6.trans algEquiv_C6_C2)⟩⟩
      · exact ⟨3, ⟨φ.trans (algEquiv_C9_C5.trans algEquiv_C5_C3)⟩⟩
      · exact ⟨4, ⟨φ.trans algEquiv_C10_C4⟩⟩
      · exact ⟨5, ⟨φ.trans algEquiv_C11_C7⟩⟩
      · exact ⟨6, ⟨φ⟩⟩
      · exact ⟨6, ⟨φ.trans algEquiv_C12_C12'.symm⟩⟩
      · exact ⟨6, ⟨φ.trans algEquiv_C12_C12''.symm⟩⟩
      · exact ⟨7, ⟨φ⟩⟩
      · exact ⟨4, ⟨φ.trans algEquiv_C14_C4⟩⟩
      · exact ⟨5, ⟨φ.trans algEquiv_C15_C7⟩⟩
    rcases hex with ⟨i, hi⟩
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hne
    rcases hi with ⟨ψi⟩
    rcases hj with ⟨ψj⟩
    exact not_algEquiv_ecc2Rep hne ⟨ψj.symm.trans ψi⟩
  · rintro ⟨i, ⟨φ⟩, _⟩
    have hmem : ecc2Rep i ∈ ECCAll := by fin_cases i <;> decide
    exact (isEndoCommutative_congr φ).mpr (mem_eccAll_isEndoCommutative_and_isCurled hmem).1

/-- **Proposition 5 (`pro:detail-cor2`)**: Classification of zeropotent, unital, commutative, and
associative two-dimensional curled algebras over `F_2` in terms of `ECC²₀, ..., ECC²₇`. -/
theorem curled_special_classification {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    (IsZeropotent A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_0) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_1)) ∧
    (IsUnitalMul A ↔ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_6)) ∧
    (IsCommutativeMul A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_0) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_1) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_6) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_7)) ∧
    (IsAssociativeMul A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_0) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_4) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_5) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hz
      rcases exists_curledAlg_algEquiv hdim hcurled with ⟨a, b, c, d, ε, δ, ⟨φ⟩⟩
      have hzC : IsZeropotent (CurledAlg a b c d ε δ) := (isZeropotent_congr φ).mp hz
      have h0 := hzC.mul_self_eq_zero (AlgOfMat.e₀ (curledMat a b c d ε δ))
      have h1 := hzC.mul_self_eq_zero (AlgOfMat.e₁ (curledMat a b c d ε δ))
      have h11 := hzC.mul_self_eq_zero (⟨(1, 1)⟩ : CurledAlg a b c d ε δ)
      have hε : ε = 0 := by
        have h0' := congrArg (Prod.fst ∘ OfBilin.val) h0
        simp only [Function.comp_apply, AlgOfMat.mul_val, AlgOfMat.zero_val, AlgOfMat.e₀_val,
          bilinOfMat_apply] at h0'
        simpa [curledMat] using h0'
      have hδ : δ = 0 := by
        have h1' := congrArg (Prod.snd ∘ OfBilin.val) h1
        simp only [Function.comp_apply, AlgOfMat.mul_val, AlgOfMat.zero_val, AlgOfMat.e₁_val,
          bilinOfMat_apply] at h1'
        simpa [curledMat] using h1'
      have hac : a + c = 0 := by
        have h11_1 := congrArg (Prod.fst ∘ OfBilin.val) h11
        simp only [Function.comp_apply, AlgOfMat.mul_val, AlgOfMat.zero_val,
          bilinOfMat_apply] at h11_1
        simpa [curledMat, hε] using h11_1
      have hbd : b + d = 0 := by
        have h11_2 := congrArg (Prod.snd ∘ OfBilin.val) h11
        simp only [Function.comp_apply, AlgOfMat.mul_val, AlgOfMat.zero_val,
          bilinOfMat_apply] at h11_2
        simpa [curledMat, hδ] using h11_2
      have hcases :
          curledMat a b c d ε δ ∈ ({C0, C1, C1', C1''} : Finset StructMat) := by
        clear h0 h1 h11 hzC φ
        revert a b c d ε δ
        decide
      have hφ : ∀ M, curledMat a b c d ε δ = M → Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
        rintro M rfl; exact ⟨φ⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
      rcases hcases with h | h | h | h
      · exact Or.inl (hφ _ h)
      · exact Or.inr (hφ _ h)
      · exact Or.inr ⟨(hφ _ h).some.trans algEquiv_C1_C1'.symm⟩
      · exact Or.inr ⟨(hφ _ h).some.trans algEquiv_C1_C1''.symm⟩
    · rintro (hφ | hφ)
      · rcases hφ with ⟨φ⟩
        exact (isZeropotent_congr φ).mpr ⟨fun x ↦ by
          rcases x with ⟨⟨x₁, x₂⟩⟩; fin_cases x₁ <;> fin_cases x₂ <;>
            (apply OfBilin.ext; decide)⟩
      · rcases hφ with ⟨φ⟩
        exact (isZeropotent_congr φ).mpr ⟨fun x ↦ by
          rcases x with ⟨⟨x₁, x₂⟩⟩; fin_cases x₁ <;> fin_cases x₂ <;>
            (apply OfBilin.ext; decide)⟩
  · rw [isUnitalMul_curled_iff_iso hdim hcurled]
    constructor
    · rintro ⟨M, hM, ⟨φ⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl
      · exact ⟨φ⟩
      · exact ⟨φ.trans algEquiv_C12_C12'.symm⟩
      · exact ⟨φ.trans algEquiv_C12_C12''.symm⟩
    · rintro ⟨φ⟩
      exact ⟨C12, by decide, ⟨φ⟩⟩
  · rw [isCommutativeMul_curled_iff_iso hdim hcurled]
    constructor
    · rintro ⟨M, hM, ⟨φ⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨φ⟩
      · exact Or.inr (Or.inl ⟨φ⟩)
      · exact Or.inr (Or.inl ⟨φ.trans algEquiv_C1_C1'.symm⟩)
      · exact Or.inr (Or.inl ⟨φ.trans algEquiv_C1_C1''.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨φ⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨φ.trans algEquiv_C12_C12'.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨φ.trans algEquiv_C12_C12''.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨φ⟩))
    · rintro (hφ | hφ | hφ | hφ)
      · exact ⟨C0, by decide, hφ⟩
      · exact ⟨C1, by decide, hφ⟩
      · exact ⟨C12, by decide, hφ⟩
      · exact ⟨C13, by decide, hφ⟩
  · rw [isAssociativeMul_curled_iff_iso hdim hcurled]
    constructor
    · rintro ⟨M, hM, ⟨φ⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨φ⟩
      · exact Or.inr (Or.inl ⟨φ⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨φ⟩))
      · exact Or.inr (Or.inl ⟨φ.trans algEquiv_C10_C4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨φ.trans algEquiv_C11_C7⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨φ⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨φ.trans algEquiv_C12_C12'.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨φ.trans algEquiv_C12_C12''.symm⟩))
      · exact Or.inr (Or.inl ⟨φ.trans algEquiv_C14_C4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨φ.trans algEquiv_C15_C7⟩))
    · rintro (hφ | hφ | hφ | hφ)
      · exact ⟨C0, by decide, hφ⟩
      · exact ⟨C4, by decide, hφ⟩
      · exact ⟨C7, by decide, hφ⟩
      · exact ⟨C12, by decide, hφ⟩

end Papers.arxiv_2211_04015
