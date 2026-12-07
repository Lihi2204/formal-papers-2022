module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v2), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01449.LinearZMod
public import Papers.arxiv_2209_01449.PauliStabilizer
public import Papers.arxiv_2209_01449.SubgroupStructure
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Stabilizer Codes, Code Spaces, and Symplectic Realization (`arXiv:2209.01449v2`)

Formalizes Section 2.4 (`subsec:stabilizer`) and Appendix C (`appendix:symplectic_realization`)
of "Counting stabiliser codes for arbitrary dimension" (`arXiv:2209.01449v2`) under standard Lean
axioms:
- **Section 2.4**: `CheckMatrix`, `trivialCheckMatrix`, `checkColsBlock_isCheckMatrix`,
  `StabilizerCode`, `colSpan_eq_iff_exists_gl`, `HilbertSpace`, `codeSpace`, `codeProjector`,
  `eqCondition2_counterexample` (`d = 4, n = 2, k = 0`), `IsStabilizerSubgroup`,
  `IsStabilizerSubgroupFor`, `finrank_codeSpace_eq` (`d ^ k`), `codeSpace_injective`,
  `stabilizerSubgroupForEquivFun` (cardinality `d ^ (n - k)`), pairwise orthogonality and
  `iSup_codeSpace_of_isStabilizerSubgroupFor_eq_top`, and `natCard_stabilizerCodeSpace_eq`.
- **Appendix C**: `prop_ten_four` (Prop. 10.4), `eq987_sign_counterexample` (`d = 3, n = 2`),
  and `exists_symplectic_extending_checkMatrix`.

## Formalization Notes

- `main.tex:369, 383–384` (`eq:condition2`): `eqCondition2_counterexample` (`d = 4, n = 2, k = 0`)
  shows commuting generators with `+1` eigenvalue and `|S| = d ^ (n - k)` can still meet `Z(𝒫ₙ)`
  nontrivially and give `dim C(S) = 0 ≠ d ^ k`.
- `main.tex:987` (symplectic extension): `eq987_sign_counterexample` shows the literal minus sign
  before the second sum fails isotropy, repaired by `+`.
-/

public section

namespace Papers.arxiv_2209_01449

open Matrix Complex

/-! ### 1. Check Matrices and Stabilizer Codes (Sec. 2.4) -/

private def phaseFinEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

private def phaseLinearEquiv (d n : ℕ) :
    ((Fin n ⊕ Fin n) → ZMod d) ≃ₗ[ZMod d] (Fin (2 * n) → ZMod d) :=
  LinearEquiv.funCongrLeft (ZMod d) (ZMod d) (phaseFinEquiv n).symm

/-- A `2n × (n - k)` check matrix over `ZMod d` with linearly independent, symplectically
isotropic columns. -/
@[ext]
structure CheckMatrix (d n k : ℕ) where
  /-- Underlying `2n × (n - k)` matrix over `ZMod d`. -/
  mat : Matrix (Fin n ⊕ Fin n) (Fin (n - k)) (ZMod d)
  /-- The columns of `mat` are linearly independent over `ZMod d`. -/
  linearIndependent : LinearIndependent (ZMod d) (fun j i ↦ mat i j)
  /-- The columns of `mat` are pairwise symplectically orthogonal (`Hᵀ Λ H = 0`). -/
  isotropic : matᵀ * paperLambda n (ZMod d) * mat = 0

/-- The `j`-th column vector of a check matrix `H`. -/
def CheckMatrix.col {d n k : ℕ} (H : CheckMatrix d n k) (j : Fin (n - k)) :
    (Fin n ⊕ Fin n) → ZMod d := fun i ↦ H.mat i j

/-- Unapplied definitional equation for `CheckMatrix.col`. -/
theorem CheckMatrix.col_def {d n k : ℕ} (H : CheckMatrix d n k) :
    H.col = fun j i ↦ H.mat i j := by rfl

/-- Entrywise evaluation of `CheckMatrix.col`. -/
@[simp] theorem CheckMatrix.col_apply {d n k : ℕ} (H : CheckMatrix d n k)
    (j : Fin (n - k)) (i : Fin n ⊕ Fin n) : H.col j i = H.mat i j := by rfl

/-- The columns of a check matrix are linearly independent over `ZMod d`. -/
theorem CheckMatrix.linearIndependent_col {d n k : ℕ} (H : CheckMatrix d n k) :
    LinearIndependent (ZMod d) H.col := H.linearIndependent

private lemma mulVec_eq_sum_col {R α β : Type*} [CommRing R] [Fintype β]
    (M : Matrix α β R) (x : β → R) : M *ᵥ x = ∑ j, x j • fun i ↦ M i j := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Left multiplication by `H.mat` is injective on `Fin (n - k) → ZMod d`. -/
theorem CheckMatrix.mulVec_injective {d n k : ℕ} (H : CheckMatrix d n k) :
    Function.Injective (H.mat *ᵥ ·) := fun x y hxy ↦ funext fun j ↦
  sub_eq_zero.mp (Fintype.linearIndependent_iff.mp H.linearIndependent (x - y)
    (by rw [← mulVec_eq_sum_col, Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy) j)

/-- Isotropy of a `2n × m` matrix expressed via `sympPair` on its columns. -/
theorem matrix_isotropic_iff_forall_sympPair {d m n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin m) (ZMod d)) :
    Mᵀ * paperLambda n (ZMod d) * M = 0 ↔
      ∀ i j : Fin m, sympPair (fun r ↦ M r i) (fun r ↦ M r j) = 0 := by
  have hentry (i j : Fin m) :
      (Mᵀ * paperLambda n (ZMod d) * M) i j = sympPair (fun r ↦ M r i) (fun r ↦ M r j) := by
    rw [sympPair_def, Matrix.mul_assoc, Matrix.mul_apply]; simp [Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
  exact ⟨fun h i j ↦ by rw [← hentry i j, h, Matrix.zero_apply],
    fun h ↦ by ext i j; rw [hentry i j, h i j, Matrix.zero_apply]⟩

/-- Any two columns of a check matrix `H` have zero symplectic pairing. -/
theorem CheckMatrix.isotropic_cols {d n k : ℕ} (H : CheckMatrix d n k) (i j : Fin (n - k)) :
    sympPair (H.col i) (H.col j) = 0 :=
  (matrix_isotropic_iff_forall_sympPair H.mat).mp H.isotropic i j

/-- The `ZMod d`-submodule spanned by the columns of a check matrix `H`. -/
def CheckMatrix.colSpan {d n k : ℕ} (H : CheckMatrix d n k) :
    Submodule (ZMod d) ((Fin n ⊕ Fin n) → ZMod d) :=
  Submodule.span (ZMod d) (Set.range H.col)

/-- Definitional equation for `CheckMatrix.colSpan`. -/
theorem CheckMatrix.colSpan_def {d n k : ℕ} (H : CheckMatrix d n k) :
    H.colSpan = Submodule.span (ZMod d) (Set.range H.col) := by rfl

/-- Every column of `H` belongs to `H.colSpan`. -/
@[simp] theorem CheckMatrix.col_mem_colSpan {d n k : ℕ} (H : CheckMatrix d n k)
    (j : Fin (n - k)) : H.col j ∈ H.colSpan := Submodule.subset_span (Set.mem_range_self j)

/-- A vector belongs to `H.colSpan` iff it lies in the column image `H.mat *ᵥ c`. -/
theorem CheckMatrix.mem_colSpan_iff {d n k : ℕ} (H : CheckMatrix d n k)
    (v : (Fin n ⊕ Fin n) → ZMod d) :
    v ∈ H.colSpan ↔ ∃ c : Fin (n - k) → ZMod d, H.mat *ᵥ c = v := by
  rw [CheckMatrix.colSpan_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c ↦ by rw [CheckMatrix.col_def, ← mulVec_eq_sum_col]

/-- The column span of a check matrix `H : CheckMatrix d n k` has cardinality `d ^ (n - k)`. -/
theorem CheckMatrix.natCard_colSpan {d n k : ℕ} (H : CheckMatrix d n k) :
    Nat.card H.colSpan = d ^ (n - k) := by
  let e : (Fin (n - k) → ZMod d) ≃ H.colSpan := Equiv.ofBijective
    (fun c ↦ ⟨H.mat *ᵥ c, (H.mem_colSpan_iff _).mpr ⟨c, rfl⟩⟩)
    ⟨fun _ _ h ↦ H.mulVec_injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦
      let ⟨c, hc⟩ := (H.mem_colSpan_iff _).mp hv; ⟨c, Subtype.ext hc⟩⟩
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Extracting the check-matrix column block `checkColsBlock hk M.1` of a symplectic matrix
`M ∈ Sp(Fin n, ZMod d)` yields a valid `CheckMatrix d n k`. -/
def checkColsBlock_isCheckMatrix {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) : CheckMatrix d n k where
  mat := checkColsBlock hk M.1
  linearIndependent := by
    have hNM : (M⁻¹ : Matrix.symplecticGroup (Fin n) (ZMod d)).1 * M.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel M)
    have hli : LinearIndependent (ZMod d) (fun c r ↦ M.1 r c) :=
      Fintype.linearIndependent_iff.mpr fun x hx c ↦ by
        have h0 : (M⁻¹ : Matrix.symplecticGroup (Fin n) (ZMod d)).1 *ᵥ (M.1 *ᵥ x) = 0 := by
          rw [show M.1 *ᵥ x = 0 from by rw [mulVec_eq_sum_col]; exact hx, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at h0; exact congrFun h0 c
    let ι : Fin (n - k) → Fin n ⊕ Fin n := fun j ↦ sympBlockEquiv hk (Sum.inr (Sum.inl j))
    convert hli.comp ι (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj ((sympBlockEquiv hk).injective h)))
      using 2; ext i; simp [ι]
  isotropic := (matrix_isotropic_iff_forall_sympPair _).mpr fun i j ↦ by
    have hsymp := (mem_symplecticGroup_iff_paperLambda M.1).mp M.2
    let ci := sympBlockEquiv hk (Sum.inr (Sum.inl i))
    let cj := sympBlockEquiv hk (Sum.inr (Sum.inl j))
    have hmul : (M.1ᵀ * paperLambda n (ZMod d) * M.1) ci cj =
        sympPair (fun r ↦ checkColsBlock hk M.1 r i) (fun r ↦ checkColsBlock hk M.1 r j) := by
      rw [sympPair_def, Matrix.mul_assoc, Matrix.mul_apply]; simp [ci, cj, Matrix.mul_apply,
        Matrix.mulVec, dotProduct]
    rw [← hmul, hsymp]; simp [ci, cj, sympBlockEquiv_inr, paperLambda_def]

/-- Underlying matrix of `checkColsBlock_isCheckMatrix hk M`. -/
@[simp] theorem checkColsBlock_isCheckMatrix_mat {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    (checkColsBlock_isCheckMatrix hk M).mat = checkColsBlock hk M.1 := by rfl

/-- Canonical trivial `[[n, k]]_d` check matrix corresponding to `S = ⟨Z₁, ..., Z_{n-k}⟩`. -/
def trivialCheckMatrix (d n k : ℕ) (hk : k ≤ n) : CheckMatrix d n k :=
  checkColsBlock_isCheckMatrix hk 1

/-- Definitional equation for `trivialCheckMatrix`. -/
theorem trivialCheckMatrix_def (d n k : ℕ) (hk : k ≤ n) :
    trivialCheckMatrix d n k hk = checkColsBlock_isCheckMatrix hk 1 := by rfl

/-- The underlying matrix of `trivialCheckMatrix d n k hk` is `checkColsBlock hk 1`. -/
@[simp] theorem trivialCheckMatrix_mat (d n k : ℕ) (hk : k ≤ n) :
    (trivialCheckMatrix d n k hk).mat =
      checkColsBlock hk (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) := by rfl

/-- Each column `j` of `trivialCheckMatrix d n k hk` is the `Z`-basis vector at site `j`. -/
@[simp] theorem trivialCheckMatrix_col (d n k : ℕ) (hk : k ≤ n) (j : Fin (n - k)) :
    (trivialCheckMatrix d n k hk).col j =
      Sum.elim (0 : Fin n → ZMod d) (Pi.single ⟨j.1, by omega⟩ 1) := by
  ext (i | i)
  · simp [CheckMatrix.col_apply]
  · simp only [CheckMatrix.col_apply, trivialCheckMatrix_mat, checkColsBlock_apply,
      sympBlockEquiv_inr, Matrix.one_apply, Sum.inr.injEq, Sum.elim_inr]
    rw [Pi.single_apply, show splitIndexEquiv hk (Sum.inl j) = ⟨j.1, by omega⟩ by ext; simp,
      eq_comm]

/-- An `[[n, k]]_d` stabilizer code, represented by its phase-space isotropic submodule
`carrier ≤ (Fin n ⊕ Fin n) → ZMod d` spanned by a `2n × (n - k)` check matrix. -/
@[ext] structure StabilizerCode (d n k : ℕ) where
  /-- Phase-space submodule spanned by the columns of a check matrix. -/
  carrier : Submodule (ZMod d) ((Fin n ⊕ Fin n) → ZMod d)
  /-- Existence of a `2n × (n - k)` check matrix spanning `carrier`. -/
  exists_checkMatrix : ∃ H : CheckMatrix d n k, carrier = H.colSpan

/-- Construct a `StabilizerCode` from a `CheckMatrix`. -/
def StabilizerCode.ofCheckMatrix {d n k : ℕ} (H : CheckMatrix d n k) : StabilizerCode d n k where
  carrier := H.colSpan
  exists_checkMatrix := ⟨H, rfl⟩

/-- Definitional equation for `StabilizerCode.ofCheckMatrix`. -/
theorem StabilizerCode.ofCheckMatrix_def {d n k : ℕ} (H : CheckMatrix d n k) :
    StabilizerCode.ofCheckMatrix H = ⟨H.colSpan, ⟨H, rfl⟩⟩ := by rfl

/-- Carrier of `StabilizerCode.ofCheckMatrix H`. -/
@[simp] theorem StabilizerCode.carrier_ofCheckMatrix {d n k : ℕ} (H : CheckMatrix d n k) :
    (StabilizerCode.ofCheckMatrix H).carrier = H.colSpan := by rfl

/-- The trivial `[[n, k]]_d` stabilizer code `⟨Z₁, ..., Z_{n-k}⟩`. -/
def StabilizerCode.trivialCode (d n k : ℕ) (hk : k ≤ n) : StabilizerCode d n k :=
  StabilizerCode.ofCheckMatrix (trivialCheckMatrix d n k hk)

/-- Definitional equation for `StabilizerCode.trivialCode`. -/
theorem StabilizerCode.trivialCode_def (d n k : ℕ) (hk : k ≤ n) :
    StabilizerCode.trivialCode d n k hk =
      StabilizerCode.ofCheckMatrix (trivialCheckMatrix d n k hk) := by rfl

/-- Carrier of `StabilizerCode.trivialCode`. -/
@[simp] theorem StabilizerCode.carrier_trivialCode (d n k : ℕ) (hk : k ≤ n) :
    (StabilizerCode.trivialCode d n k hk).carrier =
      (trivialCheckMatrix d n k hk).colSpan := by rfl

instance instFiniteStabilizerCode (d n k : ℕ) [NeZero d] : Finite (StabilizerCode d n k) :=
  Finite.of_injective StabilizerCode.carrier fun _ _ h ↦ StabilizerCode.ext h

/-- The carrier submodule of any `StabilizerCode d n k` has cardinality `d ^ (n - k)`. -/
theorem StabilizerCode.natCard_carrier {d n k : ℕ} (V : StabilizerCode d n k) :
    Nat.card V.carrier = d ^ (n - k) := by
  obtain ⟨H, hH⟩ := V.exists_checkMatrix; rw [hH, H.natCard_colSpan]

/-- Two check matrices span the same phase-space submodule iff they differ by right
multiplication by an invertible matrix in `GL (Fin (n - k)) (ZMod d)`. -/
theorem colSpan_eq_iff_exists_gl {d n k : ℕ} (H₁ H₂ : CheckMatrix d n k) :
    H₁.colSpan = H₂.colSpan ↔ ∃ A : GL (Fin (n - k)) (ZMod d), H₂.mat = H₁.mat * A.1 := by
  constructor
  · intro hspan
    choose c hc using fun j ↦ (H₁.mem_colSpan_iff _).mp (hspan ▸ H₂.col_mem_colSpan j)
    choose dcol hdcol using fun j ↦ (H₂.mem_colSpan_iff _).mp (hspan.symm ▸ H₁.col_mem_colSpan j)
    let C : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) := Matrix.of fun i j ↦ c j i
    let D : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) := Matrix.of fun i j ↦ dcol j i
    have hHC : H₁.mat * C = H₂.mat := by
      ext r j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, C] using congrFun (hc j) r
    have hHD : H₂.mat * D = H₁.mat := by
      ext r j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, D] using congrFun (hdcol j) r
    have hmul_id (X : CheckMatrix d n k) (P Q : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d))
        (hX : X.mat * (P * Q) = X.mat) : P * Q = 1 := by
      ext i j
      have heq : X.mat *ᵥ (fun r ↦ (P * Q) r j) =
          X.mat *ᵥ (fun r ↦ (1 : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) r j) := by
        ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using
          congrFun (congrFun hX r) j
      exact congrFun (X.mulVec_injective heq) i
    exact ⟨⟨C, D, hmul_id H₁ C D (by rw [← Matrix.mul_assoc, hHC, hHD]),
      hmul_id H₂ D C (by rw [← Matrix.mul_assoc, hHD, hHC])⟩, hHC.symm⟩
  · rintro ⟨A, hA⟩
    have hle (X Y : CheckMatrix d n k) (B : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d))
        (hB : Y.mat = X.mat * B) : Y.colSpan ≤ X.colSpan := fun v hv ↦ by
      obtain ⟨c, rfl⟩ := (Y.mem_colSpan_iff v).mp hv
      exact (X.mem_colSpan_iff _).mpr ⟨B *ᵥ c, by rw [hB, Matrix.mulVec_mulVec]⟩
    exact le_antisymm (hle H₂ H₁ _ (by
      rw [hA, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]))
      (hle H₁ H₂ _ hA)

/-! ### 2. Hilbert Space, Code Spaces, Projectors, and Literal `eq:condition2` Counterexample -/

/-- `n`-qudit Hilbert space `(ℂ ^ d)^⊗n` modeled as `EuclideanSpace ℂ (Fin n → ZMod d)`. -/
abbrev HilbertSpace (d n : ℕ) := EuclideanSpace ℂ (Fin n → ZMod d)

private lemma toEuclideanLin_ofLp_eq_mulVec {d n : ℕ} [NeZero d]
    (A : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) (ψ : HilbertSpace d n) :
    (Matrix.toEuclideanLin A ψ).ofLp = A *ᵥ ψ.ofLp := rfl

private lemma toEuclideanLin_mul_eq {d n : ℕ} [NeZero d]
    (A B : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) :
    Matrix.toEuclideanLin (A * B) =
      (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  ext ψ y; simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_eq {d n : ℕ} [NeZero d] :
    Matrix.toEuclideanLin (1 : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) = LinearMap.id := by
  ext ψ y; simp

private lemma trace_toEuclideanLin_eq {d n : ℕ} [NeZero d]
    (A : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) :
    LinearMap.trace ℂ (HilbertSpace d n) (Matrix.toEuclideanLin A) = A.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- The matrix `omegaPhase d • 1` is unitary. -/
theorem omegaPhaseUnitary_mem (d n : ℕ) [NeZero d] :
    (omegaPhase d • (1 : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) ∈
      Matrix.unitaryGroup (Fin n → ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
    omegaPhase_def, WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add,
    add_neg_cancel, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- Central scalar phase unitary `ω • 1` in `Matrix.unitaryGroup (Fin n → ZMod d) ℂ`. -/
noncomputable def omegaPhaseUnitary (d n : ℕ) [NeZero d] :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  ⟨omegaPhase d • 1, omegaPhaseUnitary_mem d n⟩

/-- Definitional equation for `omegaPhaseUnitary`. -/
theorem omegaPhaseUnitary_def (d n : ℕ) [NeZero d] :
    omegaPhaseUnitary d n = ⟨omegaPhase d • 1, omegaPhaseUnitary_mem d n⟩ := by rfl

/-- Underlying matrix of `omegaPhaseUnitary d n`. -/
@[simp] theorem coe_omegaPhaseUnitary (d n : ℕ) [NeZero d] :
    (omegaPhaseUnitary d n : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) =
      omegaPhase d • 1 := by rfl

/-- For `1 ≤ n`, `omegaPhaseUnitary d n` belongs to `pauliGroup d n`. -/
theorem omegaPhaseUnitary_mem_pauliGroup {d n : ℕ} [NeZero d] (hn : 1 ≤ n) :
    omegaPhaseUnitary d n ∈ pauliGroup d n :=
  (mem_pauliGroup_iff hn).mpr ⟨if Odd d then 1 else 2, 0, by simp [omegaPhase_eq_chiPhase_pow]⟩

/-- `omegaPhaseUnitary d n ^ d = 1`. -/
@[simp] theorem omegaPhaseUnitary_pow_self (d n : ℕ) [NeZero d] :
    omegaPhaseUnitary d n ^ d = 1 := Subtype.ext <| by
  rw [SubmonoidClass.coe_pow, coe_omegaPhaseUnitary, smul_pow, one_pow, omegaPhase_pow_self,
    one_smul]; rfl

/-- For `1 ≤ n`, `omegaPhaseUnitary d n` lies in the center of `pauliGroup d n`. -/
theorem omegaPhaseUnitary_mem_center {d n : ℕ} [NeZero d] (hn : 1 ≤ n) :
    (⟨omegaPhaseUnitary d n, omegaPhaseUnitary_mem_pauliGroup hn⟩ : pauliGroup d n) ∈
      Subgroup.center (pauliGroup d n) := by
  rw [mem_center_pauliGroup_iff, pauliPhaseVec_eq_iff]; exact ⟨omegaPhase d,
    by rw [omegaPhase_def, WeylHeisenberg.rootOfUnity_def]; exact exp_ne_zero _, by simp⟩

/-- Eq. (`eq:CS`): The stabilizer code space `C(S) ≤ (ℂ ^ d)^⊗n` fixed pointwise by all
operators in `S ≤ pauliGroup d n`. -/
noncomputable def codeSpace (d n : ℕ) [NeZero d] (S : Subgroup (pauliGroup d n)) :
    Submodule ℂ (HilbertSpace d n) :=
  ⨅ g ∈ S, LinearMap.ker (Matrix.toEuclideanLin g.1.1 - LinearMap.id)

/-- Definitional equation for `codeSpace`. -/
theorem codeSpace_def (d n : ℕ) [NeZero d] (S : Subgroup (pauliGroup d n)) :
    codeSpace d n S =
      ⨅ g ∈ S, LinearMap.ker (Matrix.toEuclideanLin g.1.1 - LinearMap.id) := by rfl

/-- Membership in `codeSpace d n S` characterizes vectors fixed by every `g ∈ S`. -/
@[simp] theorem mem_codeSpace_iff {d n : ℕ} [NeZero d] (S : Subgroup (pauliGroup d n))
    (ψ : HilbertSpace d n) :
    ψ ∈ codeSpace d n S ↔ ∀ g ∈ S, Matrix.toEuclideanLin g.1.1 ψ = ψ := by
  simp [codeSpace_def, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- Matrix-vector characterization of `codeSpace d n S`. -/
theorem mem_codeSpace_iff_mulVec {d n : ℕ} [NeZero d] (S : Subgroup (pauliGroup d n))
    (ψ : HilbertSpace d n) :
    ψ ∈ codeSpace d n S ↔ ∀ g ∈ S, g.1.1 *ᵥ ψ.ofLp = ψ.ofLp := by
  rw [mem_codeSpace_iff]; exact ⟨fun h g hg ↦ by rw [← toEuclideanLin_ofLp_eq_mulVec, h g hg],
    fun h g hg ↦ by ext y; simpa [toEuclideanLin_ofLp_eq_mulVec] using congrFun (h g hg) y⟩

/-- Vectors fixed by a generating set `T` are fixed by `Subgroup.closure T`. -/
theorem mem_codeSpace_closure_iff {d n : ℕ} [NeZero d] (T : Set (pauliGroup d n))
    (ψ : HilbertSpace d n) :
    ψ ∈ codeSpace d n (Subgroup.closure T) ↔ ∀ g ∈ T, Matrix.toEuclideanLin g.1.1 ψ = ψ := by
  rw [mem_codeSpace_iff]
  refine ⟨fun h g hg ↦ h g (Subgroup.subset_closure hg), fun h g hg ↦ ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy =>
    change Matrix.toEuclideanLin (x.1.1 * y.1.1) ψ = ψ
    rw [toEuclideanLin_mul_eq, LinearMap.comp_apply, hy, hx]
  | inv x _ hx =>
    have h1 : Matrix.toEuclideanLin x⁻¹.1.1 (Matrix.toEuclideanLin x.1.1 ψ) = ψ := by
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, show x⁻¹.1.1 * x.1.1 = 1 from
        congrArg (fun z : pauliGroup d n ↦ z.1.1) (inv_mul_cancel x),
        toEuclideanLin_one_eq, LinearMap.id_apply]
    rwa [hx] at h1

/-- Orthogonal projector `P_S = (1 / |S|) • ∑ s ∈ S, s` onto `codeSpace d n S`. -/
noncomputable def codeProjector (d n : ℕ) [NeZero d] (S : Subgroup (pauliGroup d n)) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  have : Finite (pauliGroup d n) := finite_pauliGroup d n
  let _ : Fintype S := Fintype.ofFinite S
  (1 / (Nat.card S : ℂ)) • ∑ s : S, s.1.1.1

/-- Definitional equation for `codeProjector`. -/
theorem codeProjector_def (d n : ℕ) [NeZero d] (S : Subgroup (pauliGroup d n)) :
    codeProjector d n S =
      (have : Finite (pauliGroup d n) := finite_pauliGroup d n
       let _ : Fintype S := Fintype.ofFinite S
       (1 / (Nat.card S : ℂ)) • ∑ s : S, s.1.1.1) := by rfl

/-- Summation formula for `codeProjector` with respect to any `Fintype S` instance. -/
theorem codeProjector_eq_sum {d n : ℕ} [NeZero d] (S : Subgroup (pauliGroup d n)) [Fintype S] :
    codeProjector d n S = (1 / (Nat.card S : ℂ)) • ∑ s : S, s.1.1.1 := by
  rw [codeProjector_def]; dsimp only; congr 1
  exact Finset.sum_congr (congrArg (@Finset.univ S) (Subsingleton.elim _ _)) (fun _ _ ↦ rfl)

private lemma natCard_subgroup_ne_zero {d n : ℕ} [NeZero d]
    (S : Subgroup (pauliGroup d n)) : (Nat.card S : ℂ) ≠ 0 := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Multiplying `codeProjector d n S` on the left by any `g ∈ S` leaves it unchanged. -/
theorem mul_codeProjector_eq_self {d n : ℕ} [NeZero d] {S : Subgroup (pauliGroup d n)}
    {g : pauliGroup d n} (hg : g ∈ S) :
    g.1.1 * codeProjector d n S = codeProjector d n S := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  rw [codeProjector_eq_sum, mul_smul_comm, Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : S)) _ _ fun _ ↦ rfl

/-- `codeProjector d n S` is idempotent: `P_S * P_S = P_S`. -/
theorem codeProjector_mul_self {d n : ℕ} [NeZero d] (S : Subgroup (pauliGroup d n)) :
    codeProjector d n S * codeProjector d n S = codeProjector d n S := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  conv_lhs => arg 1; rw [codeProjector_eq_sum]
  rw [smul_mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl fun s _ ↦ mul_codeProjector_eq_self s.2, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    one_div, inv_mul_cancel₀ (natCard_subgroup_ne_zero S), one_smul]

/-- `Matrix.toEuclideanLin (codeProjector d n S)` is idempotent. -/
theorem isIdempotentElem_toEuclideanLin_codeProjector {d n : ℕ} [NeZero d]
    (S : Subgroup (pauliGroup d n)) :
    IsIdempotentElem (Matrix.toEuclideanLin (codeProjector d n S)) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toEuclideanLin_mul_eq, codeProjector_mul_self]

/-- `codeProjector d n S` is Hermitian. -/
theorem isHermitian_codeProjector {d n : ℕ} [NeZero d] (S : Subgroup (pauliGroup d n)) :
    (codeProjector d n S).IsHermitian := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  rw [Matrix.IsHermitian, codeProjector_eq_sum, conjTranspose_smul, conjTranspose_sum,
    show star (1 / (Nat.card S : ℂ)) = 1 / (Nat.card S : ℂ) by simp]; congr 1
  have hinv (s : S) : s.1.1.1ᴴ = (s⁻¹).1.1.1 := by
    have hu : s.1.1.1ᴴ * s.1.1.1 = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp s.1.1.2
    rw [← Matrix.mul_one s.1.1.1ᴴ, ← show s.1.1.1 * (s⁻¹).1.1.1 = 1 from
      congrArg (fun x : pauliGroup d n ↦ x.1.1) (mul_inv_cancel s.1), ← Matrix.mul_assoc, hu,
      Matrix.one_mul]
  exact Fintype.sum_equiv (Equiv.inv S) _ _ hinv

/-- The range of `Matrix.toEuclideanLin (codeProjector d n S)` equals `codeSpace d n S`. -/
theorem range_toEuclideanLin_codeProjector {d n : ℕ} [NeZero d]
    (S : Subgroup (pauliGroup d n)) :
    LinearMap.range (Matrix.toEuclideanLin (codeProjector d n S)) = codeSpace d n S := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  ext ψ; rw [LinearMap.mem_range, mem_codeSpace_iff]
  refine ⟨fun ⟨φ, hφ⟩ g hg ↦ ?_, fun hψ ↦ ⟨ψ, ?_⟩⟩
  · rw [← hφ, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, mul_codeProjector_eq_self hg]
  · ext y; rw [toEuclideanLin_ofLp_eq_mulVec, codeProjector_eq_sum, smul_mulVec, sum_mulVec]
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [← toEuclideanLin_ofLp_eq_mulVec, hψ s.1 s.2],
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, one_div, inv_mul_cancel₀ (natCard_subgroup_ne_zero S), one_smul]

/-- A vector lies in `codeSpace d n S` iff it is fixed by `codeProjector d n S`. -/
theorem mem_codeSpace_iff_codeProjector {d n : ℕ} [NeZero d]
    (S : Subgroup (pauliGroup d n)) (ψ : HilbertSpace d n) :
    ψ ∈ codeSpace d n S ↔ Matrix.toEuclideanLin (codeProjector d n S) ψ = ψ := by
  rw [← range_toEuclideanLin_codeProjector]
  exact ⟨fun ⟨φ, hφ⟩ ↦ by rw [← hφ, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq,
    codeProjector_mul_self], fun h ↦ ⟨ψ, h⟩⟩

/-- The dimension of `codeSpace d n S` equals the trace of `codeProjector d n S`. -/
theorem finrank_codeSpace_eq_trace_codeProjector {d n : ℕ} [NeZero d]
    (S : Subgroup (pauliGroup d n)) :
    (Module.finrank ℂ (codeSpace d n S) : ℂ) = (codeProjector d n S).trace := by
  have htr := LinearMap.trace_eq_finrank_range_of_isIdempotentElem
    (isIdempotentElem_toEuclideanLin_codeProjector S)
  rw [trace_toEuclideanLin_eq, range_toEuclideanLin_codeProjector] at htr; exact htr.symm

private lemma pow_zmod_add {G : Type*} [Group G] {d : ℕ} [NeZero d] {x : G} (hx : x ^ d = 1)
    (a b : ZMod d) : x ^ a.val * x ^ b.val = x ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add]
  conv_lhs => rw [← Nat.mod_add_div (a.val + b.val) d, pow_add, pow_mul, hx, one_pow, mul_one]

private lemma shift0_mulVec_apply (ψ : HilbertSpace 4 2) (y : Fin 2 → ZMod 4) :
    (gOp 4 2 (Sum.elim (Pi.single 0 1) 0) *ᵥ ψ.ofLp) y = ψ (y - Pi.single 0 1) := by
  have hiff (x : Fin 2 → ZMod 4) : y = x + Pi.single 0 1 ↔ x = y - Pi.single 0 1 :=
    ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ eq_add_of_sub_eq h.symm⟩
  simp only [Matrix.mulVec, dotProduct, gOp_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, WeylHeisenberg.rootOfUnity_zero, hiff,
    ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Erratum witness (`main.tex:369, 383–384`, `eq:condition2`)**:
For `d = 4, n = 2, k = 0`, `g₁ = X₁` and `g₂ = ω X₁` in `pauliGroup 4 2` commute, satisfy
`g₁ ^ 4 = g₂ ^ 4 = 1`, each have `+1` in their spectrum, and generate a subgroup `S` of order
`16 = 4 ^ (2 - 0)`. Yet `ω I ∈ S ∩ Z(𝒫₂(4))` is nontrivial, `finrank ℂ (codeSpace 4 2 S) = 0 ≠ 1`,
and the phase-vector span `{pauliPhaseVec g₁, pauliPhaseVec g₂}` has cardinality `4 ≠ 16`. -/
theorem eqCondition2_counterexample :
    let g₁ : pauliGroup 4 2 :=
      ⟨gOpUnitary 4 2 (Sum.elim (Pi.single 0 1) 0), gOpUnitary_mem_pauliGroup _⟩
    let g₂ : pauliGroup 4 2 :=
      ⟨omegaPhaseUnitary 4 2 * gOpUnitary 4 2 (Sum.elim (Pi.single 0 1) 0),
        mul_mem (omegaPhaseUnitary_mem_pauliGroup (by omega)) (gOpUnitary_mem_pauliGroup _)⟩
    let S : Subgroup (pauliGroup 4 2) := Subgroup.closure {g₁, g₂}
    let ωU : pauliGroup 4 2 :=
      ⟨omegaPhaseUnitary 4 2, omegaPhaseUnitary_mem_pauliGroup (by omega)⟩
    Commute g₁ g₂ ∧ g₁ ^ 4 = 1 ∧ g₂ ^ 4 = 1 ∧
      (∃ ψ₁ : HilbertSpace 4 2, ψ₁ ≠ 0 ∧ Matrix.toEuclideanLin g₁.1.1 ψ₁ = ψ₁) ∧
      (∃ ψ₂ : HilbertSpace 4 2, ψ₂ ≠ 0 ∧ Matrix.toEuclideanLin g₂.1.1 ψ₂ = ψ₂) ∧
      Nat.card S = 4 ^ (2 - 0) ∧ (ωU ∈ S ∧ ωU ∈ Subgroup.center (pauliGroup 4 2) ∧ ωU ≠ 1) ∧
      (Module.finrank ℂ (codeSpace 4 2 S) = 0 ∧
        Module.finrank ℂ (codeSpace 4 2 S) ≠ 4 ^ 0) ∧
      (Nat.card (Submodule.span (ZMod 4) ({pauliPhaseVec g₁, pauliPhaseVec g₂} :
          Set ((Fin 2 ⊕ Fin 2) → ZMod 4))) = 4 ∧
        Nat.card (Submodule.span (ZMod 4) ({pauliPhaseVec g₁, pauliPhaseVec g₂} :
          Set ((Fin 2 ⊕ Fin 2) → ZMod 4))) ≠ 4 ^ (2 - 0)) := by
  let a₁ : (Fin 2 ⊕ Fin 2) → ZMod 4 := Sum.elim (Pi.single 0 1) 0
  let g₁ : pauliGroup 4 2 := ⟨gOpUnitary 4 2 a₁, gOpUnitary_mem_pauliGroup _⟩
  let ωU : pauliGroup 4 2 := ⟨omegaPhaseUnitary 4 2, omegaPhaseUnitary_mem_pauliGroup (by omega)⟩
  let g₂ : pauliGroup 4 2 :=
    ⟨omegaPhaseUnitary 4 2 * gOpUnitary 4 2 a₁,
      mul_mem (omegaPhaseUnitary_mem_pauliGroup (by omega)) (gOpUnitary_mem_pauliGroup _)⟩
  let S : Subgroup (pauliGroup 4 2) := Subgroup.closure {g₁, g₂}
  have hg₂_eq : g₂ = ωU * g₁ := rfl
  have hg₁_val : g₁.1.1 = gOp 4 2 a₁ := coe_gOpUnitary 4 2 a₁
  have hg₂_val : g₂.1.1 = omegaPhase 4 • gOp 4 2 a₁ := by
    rw [hg₂_eq, Subgroup.coe_mul, Submonoid.coe_mul, coe_omegaPhaseUnitary, hg₁_val,
      smul_mul_assoc, Matrix.one_mul]
  have hω_cent : ωU ∈ Subgroup.center (pauliGroup 4 2) := omegaPhaseUnitary_mem_center (by omega)
  have hω_comm : Commute ωU g₁ := (Subgroup.mem_center_iff.mp hω_cent g₁).symm
  have hω_pow : ωU ^ 4 = 1 := Subtype.ext (omegaPhaseUnitary_pow_self 4 2)
  have hg₁_pow : g₁ ^ 4 = 1 := Subtype.ext <| Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hg₁_val, gOp_pow_self]; simp [a₁]
  have hp1 : pauliPhaseVec g₁ = a₁ := pauliPhaseVec_gOp a₁
  have hp2 : pauliPhaseVec g₂ = pauliPhaseVec g₁ := by
    rw [hg₂_eq, pauliPhaseVec_mul, (mem_center_pauliGroup_iff ωU).mp hω_cent, zero_add]
  have heig₁ : ∃ ψ₁ : HilbertSpace 4 2, ψ₁ ≠ 0 ∧ Matrix.toEuclideanLin g₁.1.1 ψ₁ = ψ₁ := by
    refine ⟨WithLp.toLp 2 fun x ↦ if x 1 = 0 then (1 : ℂ) else 0,
      fun h0 ↦ by simpa using congrFun (congrArg WithLp.ofLp h0) 0, ?_⟩
    ext y; rw [toEuclideanLin_ofLp_eq_mulVec, hg₁_val, shift0_mulVec_apply]; simp
  have heig₂ : ∃ ψ₂ : HilbertSpace 4 2, ψ₂ ≠ 0 ∧ Matrix.toEuclideanLin g₂.1.1 ψ₂ = ψ₂ := by
    refine ⟨WithLp.toLp 2 fun x ↦ if x 1 = 0 then Complex.I ^ (x 0).val else 0,
      fun h0 ↦ by simpa using congrFun (congrArg WithLp.ofLp h0) 0, ?_⟩
    have hIstep (c : ZMod 4) : Complex.I * Complex.I ^ (c - 1).val = Complex.I ^ c.val := by
      rw [← omegaPhase_four, omegaPhase_pow_val, omegaPhase_pow_val, omegaPhase_def,
        ← WeylHeisenberg.rootOfUnity_add, add_sub_cancel]
    ext y; rw [toEuclideanLin_ofLp_eq_mulVec, hg₂_val, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      omegaPhase_four, shift0_mulVec_apply]
    by_cases hy1 : y 1 = 0 <;> simp [hy1, hIstep]
  have hω_mem : ωU ∈ S := (by simp [hg₂_eq] : g₂ * g₁⁻¹ = ωU) ▸
    mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
  have hcardS : Nat.card S = 4 ^ (2 - 0) := by
    let φ : ZMod 4 × ZMod 4 → pauliGroup 4 2 := fun p ↦ ωU ^ p.1.val * g₁ ^ p.2.val
    have hpow_g (k : ℕ) : (g₁ ^ k).1.1 = gOp 4 2 ((k : ZMod 4) • a₁) := by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ, Subgroup.coe_mul, Submonoid.coe_mul, ih, hg₁_val, gOp_mul,
          dotProduct_phaseUpperMat_mulVec, show (((k : ZMod 4) • a₁) ∘ Sum.inr) ⬝ᵥ
            (a₁ ∘ Sum.inl) = 0 by simp [a₁], WeylHeisenberg.rootOfUnity_zero, one_smul]
        congr 1; push_cast; rw [add_smul, one_smul]
    have hφ_inj : Function.Injective φ := fun ⟨a₁', b₁'⟩ ⟨a₂', b₂'⟩ h ↦ by
      have hpow_ω (r : ZMod 4) : (ωU ^ r.val).1.1 = (omegaPhase 4 ^ r.val) • 1 := by
        rw [Subgroup.coe_pow, SubmonoidClass.coe_pow, coe_omegaPhaseUnitary, smul_pow, one_pow]
      have hmat : (omegaPhase 4 ^ a₁'.val) • gOp 4 2 (b₁' • a₁) =
          (omegaPhase 4 ^ a₂'.val) • gOp 4 2 (b₂' • a₁) := by
        simpa only [φ, Subgroup.coe_mul, Submonoid.coe_mul, hpow_ω, hpow_g,
          ZMod.natCast_zmod_val, smul_mul_assoc, Matrix.one_mul] using
          congrArg (fun x : pauliGroup 4 2 ↦ x.1.1) h
      have hu := pauliGroup_repr_unique
        (pow_ne_zero _ (by rw [omegaPhase_four]; exact I_ne_zero)) hmat
      exact Prod.ext (WeylHeisenberg.rootOfUnity_injective <| by
        simpa [omegaPhase_pow_val] using hu.2) (by simpa [a₁] using congrFun hu.1 (Sum.inl 0))
    have hmul_φ (a b a' b' : ZMod 4) : φ (a, b) * φ (a', b') = φ (a + a', b + b') := by
      dsimp only [φ]
      rw [mul_assoc, ← mul_assoc (g₁ ^ b.val), ← (hω_comm.pow_left a'.val).pow_right b.val,
        mul_assoc (ωU ^ a'.val), ← mul_assoc (ωU ^ a.val), pow_zmod_add hω_pow,
        pow_zmod_add hg₁_pow]
    have hsurj : ∀ x ∈ S, ∃ p : ZMod 4 × ZMod 4, φ p = x := fun x hx ↦ by
      induction hx using Subgroup.closure_induction with
      | mem _ h => rcases h with rfl | rfl; exacts
          [⟨(0, 1), by simp [φ, show (1 : ZMod 4).val = 1 by decide]⟩,
           ⟨(1, 1), by simp [φ, hg₂_eq, show (1 : ZMod 4).val = 1 by decide]⟩]
      | one => exact ⟨(0, 0), by simp [φ]⟩
      | mul _ _ _ _ ha hb =>
        obtain ⟨p₁, rfl⟩ := ha; obtain ⟨p₂, rfl⟩ := hb; exact ⟨p₁ + p₂, (hmul_φ _ _ _ _).symm⟩
      | inv _ _ ha =>
        obtain ⟨p, rfl⟩ := ha; exact ⟨-p, eq_inv_of_mul_eq_one_right (by rw [hmul_φ]; simp [φ])⟩
    let hg₁_mem : g₁ ∈ S := Subgroup.subset_closure (by simp)
    let e : ZMod 4 × ZMod 4 ≃ S := Equiv.ofBijective
      (fun p ↦ ⟨φ p, mul_mem (pow_mem hω_mem _) (pow_mem hg₁_mem _)⟩)
      ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ ↦ let ⟨p, hp⟩ := hsurj x hx; ⟨p, Subtype.ext hp⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]; norm_num
  have hdim0 : Module.finrank ℂ (codeSpace 4 2 S) = 0 := by
    rw [show codeSpace 4 2 S = ⊥ from eq_bot_iff.mpr fun ψ hψ ↦ ?_, finrank_bot]
    have hIψ : Complex.I • ψ = ψ := by
      ext y
      have h := congrFun (congrArg WithLp.ofLp ((mem_codeSpace_iff S ψ).mp hψ ωU hω_mem)) y
      rw [toEuclideanLin_ofLp_eq_mulVec, coe_omegaPhaseUnitary, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h; simpa [omegaPhase_four] using h
    exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, hIψ, sub_self] :
      (Complex.I - 1) • ψ = 0)).resolve_left fun hc ↦ absurd (congrArg Complex.im hc) (by simp)
  have hspan : Nat.card (Submodule.span (ZMod 4) ({pauliPhaseVec g₁, pauliPhaseVec g₂} :
      Set ((Fin 2 ⊕ Fin 2) → ZMod 4))) = 4 := by
    rw [hp2, Set.pair_eq_singleton]
    let e : ZMod 4 ≃ Submodule.span (ZMod 4) ({pauliPhaseVec g₁} : Set _) := Equiv.ofBijective
      (fun c ↦ ⟨c • pauliPhaseVec g₁, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩)
      ⟨fun _ _ h ↦ by simpa [hp1, a₁] using congrFun (congrArg Subtype.val h) (Sum.inl 0),
       fun ⟨_, hv⟩ ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv; ⟨c, Subtype.ext hc⟩⟩
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hcomm12 : Commute g₁ g₂ := by rw [commute_pauliGroup_iff, hp2, sympPair_self]
  have hg₂_pow : g₂ ^ 4 = 1 := by rw [hg₂_eq, hω_comm.mul_pow, hω_pow, hg₁_pow, one_mul]
  exact ⟨hcomm12, hg₁_pow, hg₂_pow, heig₁, heig₂, hcardS, ⟨hω_mem, hω_cent, fun h ↦ by
      have h0 := congrArg Complex.im
        (congr_fun₂ (congrArg (fun x : pauliGroup 4 2 ↦ x.1.1) h) 0 0)
      simp [omegaPhase_four] at h0⟩,
    ⟨hdim0, ne_of_eq_of_ne hdim0 (by norm_num)⟩, ⟨hspan, ne_of_eq_of_ne hspan (by norm_num)⟩⟩

/-! ### 3. Repaired Stabilizer Subgroups, Dimension `d ^ k`, and Code-Space Classification -/

/-- Repaired characterization of a valid `[[n, k]]_d` stabilizer subgroup realizing `V`:
`S ≤ pauliGroup d n` is abelian, intersects the center trivially, and maps onto `V.carrier`. -/
def IsStabilizerSubgroupFor (d n k : ℕ) [NeZero d]
    (S : Subgroup (pauliGroup d n)) (V : StabilizerCode d n k) : Prop :=
  (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧
    S ⊓ Subgroup.center (pauliGroup d n) = ⊥ ∧
    pauliPhaseVec '' (S : Set (pauliGroup d n)) = (V.carrier : Set ((Fin n ⊕ Fin n) → ZMod d))

/-- Definitional equation for `IsStabilizerSubgroupFor`. -/
theorem isStabilizerSubgroupFor_def (d n k : ℕ) [NeZero d]
    (S : Subgroup (pauliGroup d n)) (V : StabilizerCode d n k) :
    IsStabilizerSubgroupFor d n k S V =
      ((∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ S ⊓ Subgroup.center (pauliGroup d n) = ⊥ ∧
        pauliPhaseVec '' (S : Set (pauliGroup d n)) =
          (V.carrier : Set ((Fin n ⊕ Fin n) → ZMod d))) := by rfl

/-- Characterization of `IsStabilizerSubgroupFor`. -/
@[simp] theorem isStabilizerSubgroupFor_iff (d n k : ℕ) [NeZero d]
    (S : Subgroup (pauliGroup d n)) (V : StabilizerCode d n k) :
    IsStabilizerSubgroupFor d n k S V ↔
      (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ S ⊓ Subgroup.center (pauliGroup d n) = ⊥ ∧
        pauliPhaseVec '' (S : Set (pauliGroup d n)) =
          (V.carrier : Set ((Fin n ⊕ Fin n) → ZMod d)) := by rfl

/-- A subgroup `S ≤ pauliGroup d n` is a valid `[[n, k]]_d` stabilizer subgroup iff it realizes
some `V : StabilizerCode d n k`. -/
def IsStabilizerSubgroup (d n k : ℕ) [NeZero d] (S : Subgroup (pauliGroup d n)) : Prop :=
  ∃ V : StabilizerCode d n k, IsStabilizerSubgroupFor d n k S V

/-- Definitional equation for `IsStabilizerSubgroup`. -/
theorem isStabilizerSubgroup_def (d n k : ℕ) [NeZero d] (S : Subgroup (pauliGroup d n)) :
    IsStabilizerSubgroup d n k S =
      (∃ V : StabilizerCode d n k, IsStabilizerSubgroupFor d n k S V) := by rfl

/-- Characterization of `IsStabilizerSubgroup`. -/
@[simp] theorem isStabilizerSubgroup_iff_exists (d n k : ℕ) [NeZero d]
    (S : Subgroup (pauliGroup d n)) :
    IsStabilizerSubgroup d n k S ↔
      ∃ V : StabilizerCode d n k, IsStabilizerSubgroupFor d n k S V := by rfl

/-- The type of valid `[[n, k]]_d` stabilizer subgroups of `pauliGroup d n`. -/
abbrev StabilizerGroup (d n k : ℕ) [NeZero d] :=
  { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroup d n k S }

/-- The type of valid `[[n, k]]_d` stabilizer code spaces in `HilbertSpace d n`. -/
abbrev StabilizerCodeSpace (d n k : ℕ) [NeZero d] :=
  { C : Submodule ℂ (HilbertSpace d n) //
      ∃ S, IsStabilizerSubgroup d n k S ∧ C = codeSpace d n S }

private lemma IsStabilizerSubgroupFor.unique_code {d n k : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} {V₁ V₂ : StabilizerCode d n k}
    (h₁ : IsStabilizerSubgroupFor d n k S V₁) (h₂ : IsStabilizerSubgroupFor d n k S V₂) :
    V₁ = V₂ := StabilizerCode.ext (SetLike.coe_injective (h₁.2.2.symm.trans h₂.2.2))

private lemma pauliPhaseVec_pow {d n : ℕ} [NeZero d] (g : pauliGroup d n) (m : ℕ) :
    pauliPhaseVec (g ^ m) = m • pauliPhaseVec g := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, pauliPhaseVec_mul, ih, succ_nsmul]

private lemma pauliPhaseVec_inv {d n : ℕ} [NeZero d] (g : pauliGroup d n) :
    pauliPhaseVec g⁻¹ = -pauliPhaseVec g := by
  have h := pauliPhaseVec_mul g⁻¹ g
  rw [inv_mul_cancel, pauliPhaseVec_one] at h; exact eq_neg_of_add_eq_zero_left h.symm

/-- Any subgroup `S ≤ pauliGroup d n` meeting the center trivially has exponent dividing `d`. -/
theorem pow_self_eq_one_of_disjoint_center {d n : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} (hdisj : S ⊓ Subgroup.center (pauliGroup d n) = ⊥)
    {s : pauliGroup d n} (hs : s ∈ S) : s ^ d = 1 := by
  have hmem : s ^ d ∈ S ⊓ Subgroup.center (pauliGroup d n) := by
    refine ⟨pow_mem hs d, (mem_center_pauliGroup_iff (s ^ d)).mpr ?_⟩
    rw [pauliPhaseVec_pow]; ext i; simp [nsmul_eq_mul, CharP.cast_eq_zero]
  rwa [hdisj] at hmem

/-- On a subgroup meeting the center trivially, `pauliPhaseVec` is injective. -/
theorem injOn_pauliPhaseVec_of_disjoint_center {d n : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} (hdisj : S ⊓ Subgroup.center (pauliGroup d n) = ⊥) :
    Set.InjOn pauliPhaseVec (S : Set (pauliGroup d n)) := by
  intro s₁ hs₁ s₂ hs₂ h
  have hmem : s₁ * s₂⁻¹ ∈ S ⊓ Subgroup.center (pauliGroup d n) :=
    ⟨mul_mem hs₁ (S.inv_mem hs₂), (mem_center_pauliGroup_iff _).mpr <| by
      rw [pauliPhaseVec_mul, pauliPhaseVec_inv, h, add_neg_cancel]⟩
  rw [hdisj] at hmem; exact mul_inv_eq_one.mp hmem

/-- Any subgroup realizing `V : StabilizerCode d n k` has cardinality `d ^ (n - k)`. -/
theorem natCard_eq_of_isStabilizerSubgroupFor {d n k : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} {V : StabilizerCode d n k}
    (hS : IsStabilizerSubgroupFor d n k S V) : Nat.card S = d ^ (n - k) := by
  let e : S ≃ V.carrier := Equiv.ofBijective
    (fun s ↦ ⟨pauliPhaseVec s.1, by rw [← SetLike.mem_coe, ← hS.2.2]; exact ⟨s.1, s.2, rfl⟩⟩)
    ⟨fun s₁ s₂ h ↦ Subtype.ext
      (injOn_pauliPhaseVec_of_disjoint_center hS.2.1 s₁.2 s₂.2 (congrArg Subtype.val h)),
     fun ⟨v, hv⟩ ↦ let ⟨s, hs, hv'⟩ := show v ∈ pauliPhaseVec '' (S : Set _) from hS.2.2 ▸ hv
       ⟨⟨s, hs⟩, Subtype.ext hv'⟩⟩
  rw [Nat.card_congr e, V.natCard_carrier]

/-- Any valid `[[n, k]]_d` stabilizer subgroup has cardinality `d ^ (n - k)`. -/
theorem natCard_eq_of_isStabilizerSubgroup {d n k : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} (hS : IsStabilizerSubgroup d n k S) :
    Nat.card S = d ^ (n - k) :=
  let ⟨_, hV⟩ := hS; natCard_eq_of_isStabilizerSubgroupFor hV

private lemma closure_commute_of_pairwise_commute {G ι : Type*} [Group G] (g : ι → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) :
    ∀ x ∈ Subgroup.closure (Set.range g),
      ∀ y ∈ Subgroup.closure (Set.range g), Commute x y := by
  intro x hx y hy; induction hx using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h; induction hy using Subgroup.closure_induction with
    | mem _ h' => obtain ⟨j, rfl⟩ := h'; exact hcomm i j
    | one => exact Commute.one_right _ | mul _ _ _ _ ha hb => exact ha.mul_right hb
    | inv _ _ ha => exact ha.inv_right
  | one => exact Commute.one_left _ | mul _ _ _ _ ha hb => exact ha.mul_left hb
  | inv _ _ ha => exact ha.inv_left

private lemma pairwise_powComm {d n m : ℕ} [NeZero d] {g : Fin m → pauliGroup d n}
    (hcomm : ∀ i j, Commute (g i) (g j)) (c : Fin m → ZMod d) (s : Finset (Fin m)) :
    (s : Set (Fin m)).Pairwise (Function.onFun Commute fun j ↦ g j ^ (c j).val) :=
  fun i _ j _ _ ↦ (hcomm i j).pow_pow _ _

private noncomputable def prodPow {d n m : ℕ} [NeZero d] (g : Fin m → pauliGroup d n)
    (hcomm : ∀ i j, Commute (g i) (g j)) (c : Fin m → ZMod d) : pauliGroup d n :=
  Finset.univ.noncommProd (fun j ↦ g j ^ (c j).val) (pairwise_powComm hcomm c _)

private lemma prodPow_mem {d n m : ℕ} [NeZero d] {g : Fin m → pauliGroup d n}
    (hcomm : ∀ i j, Commute (g i) (g j)) (c : Fin m → ZMod d) :
    prodPow g hcomm c ∈ Subgroup.closure (Set.range g) :=
  Subgroup.noncommProd_mem (Subgroup.closure (Set.range g)) (pairwise_powComm hcomm c _)
    fun j _ ↦ pow_mem (Subgroup.subset_closure (Set.mem_range_self j)) (c j).val

private lemma prodPow_zero {d n m : ℕ} [NeZero d] (g : Fin m → pauliGroup d n)
    (hcomm : ∀ i j, Commute (g i) (g j)) : prodPow g hcomm 0 = 1 := by
  rw [prodPow, Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ by simp), one_pow]

private lemma prodPow_add {d n m : ℕ} [NeZero d] {g : Fin m → pauliGroup d n}
    (hcomm : ∀ i j, Commute (g i) (g j)) (hpow : ∀ j, g j ^ d = 1) (c₁ c₂ : Fin m → ZMod d) :
    prodPow g hcomm c₁ * prodPow g hcomm c₂ = prodPow g hcomm (c₁ + c₂) := by
  rw [prodPow, prodPow, prodPow, ← Finset.noncommProd_mul_distrib _ _ _ _
    (fun i _ j _ _ ↦ (hcomm i j).pow_pow _ _)]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ pow_zmod_add (hpow j) (c₁ j) (c₂ j)) _

private lemma surjective_prodPow {d n m : ℕ} [NeZero d] {g : Fin m → pauliGroup d n}
    (hcomm : ∀ i j, Commute (g i) (g j)) (hpow : ∀ j, g j ^ d = 1)
    {x : pauliGroup d n} (hx : x ∈ Subgroup.closure (Set.range g)) :
    ∃ c : Fin m → ZMod d, prodPow g hcomm c = x := by
  induction hx using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h; rcases eq_or_ne d 1 with rfl | hd1
    · exact ⟨0, by rw [prodPow_zero]; simpa using (hpow j).symm⟩
    · have : Fact (1 < d) := ⟨by have := NeZero.pos d; omega⟩
      refine ⟨Pi.single j 1, ?_⟩
      rw [prodPow, ← Finset.noncommProd_congr (Finset.insert_erase (Finset.mem_univ j))
        (fun _ _ ↦ rfl) (pairwise_powComm hcomm (Pi.single j 1) _),
        Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase j _),
        Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]),
        one_pow, mul_one, Pi.single_eq_same, ZMod.val_one, pow_one]
  | one => exact ⟨0, prodPow_zero g hcomm⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨c₁, rfl⟩ := ha; obtain ⟨c₂, rfl⟩ := hb
    exact ⟨c₁ + c₂, (prodPow_add hcomm hpow c₁ c₂).symm⟩
  | inv _ _ ha =>
    obtain ⟨c, rfl⟩ := ha
    exact ⟨-c, eq_inv_of_mul_eq_one_right (by rw [prodPow_add hcomm hpow, add_neg_cancel,
      prodPow_zero])⟩

private lemma pauliPhaseVec_prodPow {d n m : ℕ} [NeZero d] {g : Fin m → pauliGroup d n}
    (hcomm : ∀ i j, Commute (g i) (g j)) (c : Fin m → ZMod d) :
    pauliPhaseVec (prodPow g hcomm c) = ∑ j, c j • pauliPhaseVec (g j) := by
  have hs (s : Finset (Fin m)) :
      pauliPhaseVec (s.noncommProd (fun j ↦ g j ^ (c j).val) (pairwise_powComm hcomm c s)) =
        ∑ j ∈ s, c j • pauliPhaseVec (g j) := by
    induction s using Finset.induction_on with
    | empty => simp [Finset.noncommProd_empty]
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, pauliPhaseVec_mul,
        pauliPhaseVec_pow, Finset.sum_insert ha, ih]
      congr 1; ext r; simp [nsmul_eq_mul]
  exact hs Finset.univ

private lemma subgroup_eq_of_le_of_natCard_eq {d n : ℕ} [NeZero d]
    {A B : Subgroup (pauliGroup d n)} (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) :
    A = B := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  have hsurj := ((Fintype.bijective_iff_injective_and_card (Subgroup.inclusion hle)).mpr
    ⟨Subgroup.inclusion_injective hle, by simpa [Nat.card_eq_fintype_card] using hcard⟩).2
  exact le_antisymm hle fun x hx ↦
    let ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩; (show y = x from congrArg Subtype.val hyx) ▸ hy

private lemma closure_gen_isStabilizerSubgroupFor {d n k : ℕ} [NeZero d]
    {g : Fin (n - k) → pauliGroup d n} {H : CheckMatrix d n k}
    {V : StabilizerCode d n k} (hV : V.carrier = H.colSpan)
    (hgp : ∀ j, pauliPhaseVec (g j) = H.col j) (hpow : ∀ j, g j ^ d = 1) :
    IsStabilizerSubgroupFor d n k (Subgroup.closure (Set.range g)) V := by
  have hcomm : ∀ i j, Commute (g i) (g j) := fun i j ↦ by
    rw [commute_pauliGroup_iff, hgp, hgp]; exact H.isotropic_cols i j
  have hvec (c) : pauliPhaseVec (prodPow g hcomm c) = H.mat *ᵥ c := by
    rw [pauliPhaseVec_prodPow hcomm]; simp_rw [hgp]; rw [mulVec_eq_sum_col]; rfl
  refine ⟨closure_commute_of_pairwise_commute g hcomm, eq_bot_iff.mpr ?_, ?_⟩
  · rintro x ⟨hxS, hxc⟩; obtain ⟨c, rfl⟩ := surjective_prodPow hcomm hpow hxS
    have hp : (∑ j, c j • H.col j) = 0 := by
      simp_rw [← hgp, ← pauliPhaseVec_prodPow hcomm]; exact (mem_center_pauliGroup_iff _).mp hxc
    rw [show c = 0 from funext (Fintype.linearIndependent_iff.mp H.linearIndependent c hp),
      prodPow_zero]; rfl
  · ext v; rw [Set.mem_image, SetLike.mem_coe, hV, H.mem_colSpan_iff]
    refine ⟨fun ⟨_, hxS, hv⟩ ↦ ?_, fun ⟨c, hv⟩ ↦ ⟨prodPow g hcomm c, prodPow_mem hcomm c,
      by rw [← hv, hvec]⟩⟩
    obtain ⟨c, rfl⟩ := surjective_prodPow hcomm hpow hxS; exact ⟨c, by rw [← hv, hvec]⟩

/-- Under `S ⊓ center = ⊥`, commuting generators `g : Fin m → pauliGroup d n` satisfy
`|⟨g⟩| = d ^ m` if and only if their phase vectors are `ZMod d`-linearly independent. -/
theorem natCard_closure_eq_iff_linearIndependent_of_disjoint_center {d n m : ℕ} [NeZero d]
    (g : Fin m → pauliGroup d n) (hcomm : ∀ i j, Commute (g i) (g j))
    (hdisj : Subgroup.closure (Set.range g) ⊓ Subgroup.center (pauliGroup d n) = ⊥) :
    Nat.card (Subgroup.closure (Set.range g)) = d ^ m ↔
      LinearIndependent (ZMod d) (fun j ↦ pauliPhaseVec (g j)) := by
  let S := Subgroup.closure (Set.range g)
  let f : (Fin m → ZMod d) → S := fun c ↦ ⟨prodPow g hcomm c, prodPow_mem hcomm c⟩
  have hsurj : Function.Surjective f := fun ⟨_, hx⟩ ↦
    let ⟨c, hc⟩ := surjective_prodPow hcomm (fun j ↦ pow_self_eq_one_of_disjoint_center hdisj
      (Subgroup.subset_closure ⟨j, rfl⟩)) hx; ⟨c, Subtype.ext hc⟩
  have hinj : Function.Injective f ↔
      LinearIndependent (ZMod d) (fun j ↦ pauliPhaseVec (g j)) := by
    rw [Fintype.linearIndependent_iff]; refine ⟨fun hi c hc ↦ fun j ↦ congrFun (hi (Subtype.ext
        (injOn_pauliPhaseVec_of_disjoint_center hdisj (f c).2 (f 0).2 (by
          simp [f, pauliPhaseVec_prodPow, prodPow_zero, hc])))) j,
      fun hli c₁ c₂ h ↦ funext fun j ↦ sub_eq_zero.mp (hli (c₁ - c₂) (by
        have hp := congrArg (fun x : S ↦ pauliPhaseVec x.1) h
        simp only [f, pauliPhaseVec_prodPow] at hp
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hp) j)⟩
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  have hcd : Fintype.card (Fin m → ZMod d) = d ^ m := by simp [ZMod.card]
  rw [← hinj, Nat.card_eq_fintype_card]
  exact ⟨fun hc ↦ ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hsurj, hcd.trans hc.symm⟩).1,
    fun hi ↦ (Fintype.card_of_bijective ⟨hi, hsurj⟩).symm.trans hcd⟩

/-- Equivalence between `IsStabilizerSubgroup d n k S` and the generator characterization:
`S = ⟨g₁, ..., g_{n-k}⟩` with commuting `g_j`, `g_j ^ d = 1`, and `ZMod d`-linearly independent
phase vectors `pauliPhaseVec (g_j)`. -/
theorem isStabilizerSubgroup_iff_exists_generators {d n k : ℕ} [NeZero d]
    (S : Subgroup (pauliGroup d n)) :
    IsStabilizerSubgroup d n k S ↔
      ∃ g : Fin (n - k) → pauliGroup d n,
        S = Subgroup.closure (Set.range g) ∧ (∀ i j, Commute (g i) (g j)) ∧
          (∀ j, g j ^ d = 1) ∧ LinearIndependent (ZMod d) (fun j ↦ pauliPhaseVec (g j)) := by
  constructor
  · rintro ⟨V, hcomm, hdisj, himg⟩; obtain ⟨H, hH⟩ := V.exists_checkMatrix
    choose g hgS hgp using fun j : Fin (n - k) ↦
      show ∃ gj ∈ S, pauliPhaseVec gj = H.col j by
        have hj : H.col j ∈ (V.carrier : Set _) := hH ▸ H.col_mem_colSpan j; rwa [← himg] at hj
    have hcommg (i j) : Commute (g i) (g j) := hcomm _ (hgS i) _ (hgS j)
    have hli : LinearIndependent (ZMod d) (fun j ↦ pauliPhaseVec (g j)) := by
      convert H.linearIndependent using 1; ext j i; rw [hgp j]; rfl
    have hle : Subgroup.closure (Set.range g) ≤ S :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨j, rfl⟩; exact hgS j)
    have hcard_eq := ((natCard_closure_eq_iff_linearIndependent_of_disjoint_center g hcommg
      (eq_bot_iff.mpr (le_trans (inf_le_inf_right _ hle) hdisj.le))).mpr hli).trans
      (natCard_eq_of_isStabilizerSubgroupFor ⟨hcomm, hdisj, himg⟩).symm
    exact ⟨g, (subgroup_eq_of_le_of_natCard_eq hle hcard_eq).symm,
      hcommg, fun j ↦ pow_self_eq_one_of_disjoint_center hdisj (hgS j), hli⟩
  · rintro ⟨g, rfl, hcomm, hpow, hli⟩
    let M : Matrix (Fin n ⊕ Fin n) (Fin (n - k)) (ZMod d) := fun i j ↦ pauliPhaseVec (g j) i
    exact ⟨StabilizerCode.ofCheckMatrix ⟨M, hli, (matrix_isotropic_iff_forall_sympPair M).mpr
      fun i j ↦ (commute_pauliGroup_iff (g i) (g j)).mp (hcomm i j)⟩,
      closure_gen_isStabilizerSubgroupFor rfl (fun _ ↦ rfl) hpow⟩

private lemma trace_pauliGroup_eq_zero_of_phase_ne {d n : ℕ} [NeZero d] {x : pauliGroup d n}
    (hx : pauliPhaseVec x ≠ 0) : x.1.1.trace = 0 := by
  rw [pauliGroup_coe_eq x, Matrix.trace_smul, smul_eq_mul, gOp_def, trace_pauliWeyl,
    ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (funext fun r ↦ Sum.rec (congrFun h1)
      (congrFun h2) r) hx, mul_zero]

/-- For any subgroup `S ≤ pauliGroup d n` meeting the center trivially,
`(codeProjector d n S).trace = d ^ n / |S|`. -/
theorem trace_codeProjector_of_disjoint_center {d n : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} (hdisj : S ⊓ Subgroup.center (pauliGroup d n) = ⊥) :
    (codeProjector d n S).trace = (d ^ n : ℂ) / (Nat.card S : ℂ) := by
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  rw [codeProjector_eq_sum, Matrix.trace_smul, smul_eq_mul, one_div, mul_comm, ← div_eq_mul_inv,
    Matrix.trace_sum]; congr 1
  have huniq (s : S) (hs1 : s ≠ 1) : s.1.1.1.trace = 0 :=
    trace_pauliGroup_eq_zero_of_phase_ne fun hp ↦ hs1 <| Subtype.ext <|
      show s.1 ∈ (⊥ : Subgroup (pauliGroup d n)) from
        hdisj ▸ ⟨s.2, (mem_center_pauliGroup_iff s.1).mpr hp⟩
  rw [Finset.sum_eq_single (1 : S) (fun s _ hs ↦ huniq s hs) (by simp)]; simp [ZMod.card]

/-- For `S ⊓ center = ⊥`, `|S| * dim C(S) = d ^ n`. -/
theorem natCard_mul_finrank_codeSpace_eq {d n : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} (hdisj : S ⊓ Subgroup.center (pauliGroup d n) = ⊥) :
    Nat.card S * Module.finrank ℂ (codeSpace d n S) = d ^ n :=
  Nat.cast_injective (R := ℂ) <| by
    push_cast; rw [finrank_codeSpace_eq_trace_codeProjector,
      trace_codeProjector_of_disjoint_center hdisj,
      mul_div_cancel₀ _ (natCard_subgroup_ne_zero S)]

/-- Dimension formula for a valid `[[n, k]]_d` stabilizer code space:
`dim C(S) = d ^ k` for `k ≤ n`. -/
theorem finrank_codeSpace_eq {d n k : ℕ} [NeZero d] (hk : k ≤ n)
    {S : Subgroup (pauliGroup d n)} (hS : IsStabilizerSubgroup d n k S) :
    Module.finrank ℂ (codeSpace d n S) = d ^ k := by
  obtain ⟨V, hV⟩ := hS; have hmul := natCard_mul_finrank_codeSpace_eq hV.2.1
  rw [natCard_eq_of_isStabilizerSubgroupFor hV,
    show d ^ n = d ^ (n - k) * d ^ k from by rw [← pow_add, Nat.sub_add_cancel hk]] at hmul
  exact Nat.mul_left_cancel (pow_pos (NeZero.pos d) _) hmul

private lemma toEuclideanLin_injective {d n : ℕ} [NeZero d] :
    Function.Injective (Matrix.toEuclideanLin (𝕜 := ℂ)
      (m := Fin n → ZMod d) (n := Fin n → ZMod d)) := fun _ _ h ↦ by
  ext y x; let ψ : HilbertSpace d n := WithLp.toLp 2 (Pi.single x (1 : ℂ))
  have hψ := congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun h ψ)) y
  rw [toEuclideanLin_ofLp_eq_mulVec, toEuclideanLin_ofLp_eq_mulVec] at hψ
  simpa [ψ, Matrix.mulVec_single] using hψ

/-- Any Pauli operator `g ∈ pauliGroup d n` fixing every vector in `codeSpace d n S` (for
`S ⊓ center = ⊥`) belongs to `S`. -/
theorem mem_of_forall_mem_codeSpace_eq {d n : ℕ} [NeZero d]
    {S : Subgroup (pauliGroup d n)} (hdisj : S ⊓ Subgroup.center (pauliGroup d n) = ⊥)
    {g : pauliGroup d n} (hg : ∀ ψ ∈ codeSpace d n S, Matrix.toEuclideanLin g.1.1 ψ = ψ) :
    g ∈ S := by
  have hlin : Matrix.toEuclideanLin (g.1.1 * codeProjector d n S) =
      Matrix.toEuclideanLin (codeProjector d n S) := LinearMap.ext fun φ ↦ by
    rw [toEuclideanLin_mul_eq, LinearMap.comp_apply]
    exact hg _ (range_toEuclideanLin_codeProjector S ▸ LinearMap.mem_range_self _ φ)
  have htr := congrArg Matrix.trace (toEuclideanLin_injective hlin)
  have : Finite (pauliGroup d n) := finite_pauliGroup d n; let _ : Fintype S := Fintype.ofFinite S
  rw [trace_codeProjector_of_disjoint_center hdisj, codeProjector_eq_sum, mul_smul_comm,
    Finset.mul_sum, Matrix.trace_smul, smul_eq_mul, one_div, mul_comm, ← div_eq_mul_inv,
    div_eq_iff (natCard_subgroup_ne_zero S), div_mul_cancel₀ _ (natCard_subgroup_ne_zero S),
    Matrix.trace_sum] at htr
  have hdim : (d : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, pauliPhaseVec (g * s₀.1) = 0 := by
    by_contra! hnone
    have h0 (s : S) : (g.1.1 * s.1.1.1).trace = 0 :=
      show (g * s.1).1.1.trace = 0 from trace_pauliGroup_eq_zero_of_phase_ne (hnone s)
    rw [Finset.sum_eq_zero fun s _ ↦ h0 s] at htr; exact hdim htr.symm
  have huniq (s : S) (hs : s ≠ s₀) : (g.1.1 * s.1.1.1).trace = 0 :=
    show (g * s.1).1.1.trace = 0 from trace_pauliGroup_eq_zero_of_phase_ne fun hp0 ↦ hs <|
      Subtype.ext <| injOn_pauliPhaseVec_of_disjoint_center hdisj s.2 s₀.2 <| add_left_cancel
        (by rw [← pauliPhaseVec_mul, ← pauliPhaseVec_mul, hp0, hs₀])
  rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ huniq s hs) (by simp),
    show g.1.1 * s₀.1.1.1 = (g * s₀.1).1.1 from rfl, pauliGroup_coe_eq (g * s₀.1), hs₀,
    gOp_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow] at htr
  have hsc : chiPhase d ^ pauliPhaseExp (g * s₀.1) = 1 :=
    mul_right_cancel₀ hdim (by simpa using htr)
  have h1 : (g * s₀.1 : pauliGroup d n) = 1 := Subtype.ext <| Subtype.ext <| by
    rw [pauliGroup_coe_eq (g * s₀.1), hs₀, gOp_zero, hsc, one_smul]; rfl
  exact (mul_eq_one_iff_eq_inv.mp h1) ▸ inv_mem s₀.2

/-- Injectivity of `S ↦ codeSpace d n S` on subgroups meeting the center trivially. -/
theorem codeSpace_injective {d n : ℕ} [NeZero d] {S₁ S₂ : Subgroup (pauliGroup d n)}
    (h₁ : S₁ ⊓ Subgroup.center (pauliGroup d n) = ⊥)
    (h₂ : S₂ ⊓ Subgroup.center (pauliGroup d n) = ⊥)
    (heq : codeSpace d n S₁ = codeSpace d n S₂) : S₁ = S₂ :=
  le_antisymm
    (fun g hg ↦ mem_of_forall_mem_codeSpace_eq h₂ fun ψ hψ ↦
      (mem_codeSpace_iff S₁ ψ).mp (heq ▸ hψ) g hg)
    (fun g hg ↦ mem_of_forall_mem_codeSpace_eq h₁ fun ψ hψ ↦
      (mem_codeSpace_iff S₂ ψ).mp (heq.symm ▸ hψ) g hg)

/-- Bijection between valid `[[n, k]]_d` stabilizer subgroups and valid `[[n, k]]_d` stabilizer
code spaces. -/
noncomputable def stabilizerGroupEquivCodeSpace (d n k : ℕ) [NeZero d] :
    StabilizerGroup d n k ≃ StabilizerCodeSpace d n k :=
  Equiv.ofBijective (fun S ↦ ⟨codeSpace d n S.1, ⟨S.1, S.2, rfl⟩⟩)
    ⟨fun S₁ S₂ h ↦ by
      obtain ⟨_, _, h₁, _⟩ := S₁.2; obtain ⟨_, _, h₂, _⟩ := S₂.2
      exact Subtype.ext (codeSpace_injective h₁ h₂ (congrArg Subtype.val h)),
     fun ⟨_, S, hS, rfl⟩ ↦ ⟨⟨S, hS⟩, rfl⟩⟩

/-- Evaluation of `stabilizerGroupEquivCodeSpace`. -/
@[simp] theorem stabilizerGroupEquivCodeSpace_apply (d n k : ℕ) [NeZero d]
    (S : StabilizerGroup d n k) :
    (stabilizerGroupEquivCodeSpace d n k S : Submodule ℂ (HilbertSpace d n)) =
      codeSpace d n S.1 := by rfl

private noncomputable def zetaPhaseUnitary (d n : ℕ) [NeZero d] :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  ⟨zetaPhase d • 1, by
    have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
      zetaPhase_def, WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add,
      add_neg_cancel, WeylHeisenberg.rootOfUnity_zero, one_smul]⟩

/-- Every phase vector `a : (Fin n ⊕ Fin n) → ZMod d` admits a Pauli operator `g ∈ pauliGroup d n`
with `pauliPhaseVec g = a` and `g ^ d = 1`. -/
theorem exists_pauli_order_dvd {d n : ℕ} [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    ∃ g : pauliGroup d n, pauliPhaseVec g = a ∧ g ^ d = 1 := by
  by_cases h : Odd d ∨ ((a ∘ Sum.inr) ⬝ᵥ (a ∘ Sum.inl)).val % 2 = 0
  · refine ⟨⟨gOpUnitary d n a, gOpUnitary_mem_pauliGroup a⟩, pauliPhaseVec_gOp a,
      Subtype.ext <| Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, coe_gOpUnitary, gOp_pow_self]
    rcases h with hodd | hs
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]; rfl
    · split_ifs; exacts [rfl, by rw [(Nat.even_iff.mpr hs).neg_one_pow, one_smul]; rfl]
  · have hodd : ¬Odd d := fun ho ↦ h (Or.inl ho)
    have hs1 : ((a ∘ Sum.inr) ⬝ᵥ (a ∘ Sum.inl)).val % 2 = 1 := by
      have : ((a ∘ Sum.inr) ⬝ᵥ (a ∘ Sum.inl)).val % 2 ≠ 0 := fun hz ↦ h (Or.inr hz); omega
    have hn : 1 ≤ n := by
      by_contra hn0; have : IsEmpty (Fin n) := ⟨fun i ↦ absurd i.isLt (by omega)⟩; simp at hs1
    have hzeta : zetaPhaseUnitary d n ∈ pauliGroup d n := (mem_pauliGroup_iff hn).mpr ⟨1, 0, by
      rw [pow_one, chiPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h hodd, gOp_zero]; rfl⟩
    let g : pauliGroup d n :=
      ⟨zetaPhaseUnitary d n * gOpUnitary d n a, mul_mem hzeta (gOpUnitary_mem_pauliGroup a)⟩
    have hcoe : g.1.1 = zetaPhase d • gOp d n a := by
      rw [Submonoid.coe_mul, show (zetaPhaseUnitary d n).1 = zetaPhase d • 1 from rfl,
        coe_gOpUnitary, smul_mul_assoc, Matrix.one_mul]
    refine ⟨g, (pauliPhaseVec_eq_iff g a).mpr ⟨zetaPhase d, by
        rw [zetaPhase_def, WeylHeisenberg.rootOfUnity_def]; exact exp_ne_zero _, hcoe⟩,
      Subtype.ext <| Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hcoe, smul_pow, zetaPhase_pow_self,
      gOp_pow_self, ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
      (Nat.odd_iff.mpr hs1).neg_one_pow, smul_smul, neg_one_mul, neg_neg, one_smul]; rfl

private lemma center_pow_self_eq_omega_pow {d n : ℕ} [NeZero d] (hn : 1 ≤ n)
    {c : pauliGroup d n} (hcent : c ∈ Subgroup.center (pauliGroup d n)) (hpow : c ^ d = 1) :
    ∃ r : ZMod d, c = ⟨omegaPhaseUnitary d n, omegaPhaseUnitary_mem_pauliGroup hn⟩ ^ r.val := by
  have hcoe : c.1.1 = (chiPhase d ^ pauliPhaseExp c) • 1 := by
    rw [pauliGroup_coe_eq c, (mem_center_pauliGroup_iff c).mp hcent, gOp_zero]
  have hpow_sc : (chiPhase d ^ pauliPhaseExp c) ^ d = 1 := by
    have h1 := congr_fun₂ (congrArg (fun x : pauliGroup d n ↦ x.1.1) hpow) 0 0
    rw [Subgroup.coe_pow, SubmonoidClass.coe_pow, hcoe, smul_pow, one_pow] at h1; simpa using h1
  by_cases hodd : Odd d
  · refine ⟨(pauliPhaseExp c : ZMod d), Subtype.ext <| Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, SubmonoidClass.coe_pow, coe_omegaPhaseUnitary, smul_pow, one_pow,
      omegaPhase_pow_val, hcoe, chiPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
      omegaPhase_pow_nat]
  · have hev : Even (pauliPhaseExp c) := by
      by_contra hno
      rw [chiPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h hodd, ← pow_mul, mul_comm,
        pow_mul, zetaPhase_pow_self, (Nat.not_even_iff_odd.mp hno).neg_one_pow] at hpow_sc
      exact (by norm_num : (-1 : ℂ) ≠ 1) hpow_sc
    obtain ⟨m, _⟩ := hev; refine ⟨(m : ZMod d), Subtype.ext <| Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, SubmonoidClass.coe_pow, coe_omegaPhaseUnitary, smul_pow, one_pow,
      omegaPhase_pow_val, hcoe, chiPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
      show pauliPhaseExp c = 2 * m by omega, pow_mul, zetaPhase_sq, omegaPhase_pow_nat]

private lemma lift_omega_pow {d n : ℕ} [NeZero d] (hn : 1 ≤ n)
    {S : Subgroup (pauliGroup d n)} (hdisj : S ⊓ Subgroup.center (pauliGroup d n) = ⊥)
    {g₀ s : pauliGroup d n} (hg₀_pow : g₀ ^ d = 1) (hs : s ∈ S)
    (hphase : pauliPhaseVec s = pauliPhaseVec g₀) : ∃ r : ZMod d,
    s = ⟨omegaPhaseUnitary d n, omegaPhaseUnitary_mem_pauliGroup hn⟩ ^ r.val * g₀ := by
  let c : pauliGroup d n := s * g₀⁻¹
  have hc_cent : c ∈ Subgroup.center (pauliGroup d n) := by
    rw [mem_center_pauliGroup_iff]; simp [c, pauliPhaseVec_mul, pauliPhaseVec_inv, hphase]
  have hc_pow : c ^ d = 1 := by
    have hcgd : (c * g₀) ^ d = 1 := by
      simpa [c, inv_mul_cancel_right] using pow_self_eq_one_of_disjoint_center hdisj hs
    rwa [(Commute.symm (Subgroup.mem_center_iff.mp hc_cent g₀)).mul_pow, hg₀_pow, mul_one] at hcgd
  obtain ⟨r, hr⟩ := center_pow_self_eq_omega_pow hn hc_cent hc_pow
  exact ⟨r, (inv_mul_cancel_right s g₀).symm.trans (by dsimp only [c] at hr; rw [hr])⟩

/-- Explicit bijection between valid stabilizer subgroups realizing `V : StabilizerCode d n k`
and phase-sign choices `Fin (n - k) → ZMod d`. -/
noncomputable def stabilizerSubgroupForEquivFun {d n k : ℕ} [NeZero d]
    (V : StabilizerCode d n k) :
    { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V } ≃
      (Fin (n - k) → ZMod d) := by
  let H := Classical.choose V.exists_checkMatrix
  have hH := Classical.choose_spec V.exists_checkMatrix
  choose g₀ hg₀_phase hg₀_pow using fun j ↦ exists_pauli_order_dvd (H.col j)
  have hn (j : Fin (n - k)) : 1 ≤ n := by have := j.isLt; omega
  let ωU_of (j : Fin (n - k)) : pauliGroup d n :=
    ⟨omegaPhaseUnitary d n, omegaPhaseUnitary_mem_pauliGroup (hn j)⟩
  let gen (f : Fin (n - k) → ZMod d) (j : Fin (n - k)) : pauliGroup d n :=
    ωU_of j ^ (f j).val * g₀ j
  have hω_cent (j) := omegaPhaseUnitary_mem_center (d := d) (hn j)
  have hgen_phase (f j) : pauliPhaseVec (gen f j) = H.col j := by
    rw [pauliPhaseVec_mul, pauliPhaseVec_pow, (mem_center_pauliGroup_iff _).mp (hω_cent j),
      smul_zero, zero_add, hg₀_phase]
  have hgen_pow (f j) : gen f j ^ d = 1 := by
    have hcw := Commute.symm (Subgroup.mem_center_iff.mp (pow_mem (hω_cent j) (f j).val) (g₀ j))
    have hωd : ωU_of j ^ d = 1 := Subtype.ext (omegaPhaseUnitary_pow_self d n)
    rw [hcw.mul_pow, ← pow_mul, mul_comm (f j).val d, pow_mul, hωd, one_pow, hg₀_pow, one_mul]
  let toSub (f : Fin (n - k) → ZMod d) :
      { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V } :=
    ⟨Subgroup.closure (Set.range (gen f)),
      closure_gen_isStabilizerSubgroupFor hH (hgen_phase f) (hgen_pow f)⟩
  refine Equiv.symm (Equiv.ofBijective toSub ⟨fun f₁ f₂ h ↦ funext fun j ↦ ?_, fun S ↦ ?_⟩)
  · have hω_eq : ωU_of j ^ (f₁ j).val = ωU_of j ^ (f₂ j).val := by
      simpa [gen] using injOn_pauliPhaseVec_of_disjoint_center (toSub f₂).2.2.1
        ((congrArg Subtype.val h) ▸ Subgroup.subset_closure (Set.mem_range_self j))
        (Subgroup.subset_closure (Set.mem_range_self j))
        ((hgen_phase f₁ j).trans (hgen_phase f₂ j).symm)
    have h00 := congr_fun₂ (congrArg (fun x : pauliGroup d n ↦ x.1.1) hω_eq) 0 0
    simp only [ωU_of, SubmonoidClass.coe_pow, coe_omegaPhaseUnitary, smul_pow, one_pow,
      omegaPhase_pow_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact WeylHeisenberg.rootOfUnity_injective h00
  · choose f hf using fun j : Fin (n - k) ↦ show ∃ r : ZMod d, gen (fun _ ↦ r) j ∈ S.1 by
      obtain ⟨s, hs, hsp⟩ : H.col j ∈ pauliPhaseVec '' (S.1 : Set (pauliGroup d n)) :=
        S.2.2.2 ▸ hH ▸ H.col_mem_colSpan j
      obtain ⟨r, hr⟩ := lift_omega_pow (hn j) S.2.2.1 (hg₀_pow j) hs
        (hsp.trans (hg₀_phase j).symm)
      exact ⟨r, by rwa [show gen (fun _ ↦ r) j = s from hr.symm]⟩
    refine ⟨f, Subtype.ext <| subgroup_eq_of_le_of_natCard_eq
      ((Subgroup.closure_le S.1).mpr (by rintro _ ⟨j, rfl⟩; exact hf j))
      ((natCard_eq_of_isStabilizerSubgroupFor (toSub f).2).trans
        (natCard_eq_of_isStabilizerSubgroupFor S.2).symm)⟩

/-- For every `V : StabilizerCode d n k`, there are exactly `d ^ (n - k)` valid stabilizer
subgroups `S` realizing `V`. -/
theorem natCard_stabilizerSubgroupFor_eq {d n k : ℕ} [NeZero d] (V : StabilizerCode d n k) :
    Nat.card { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V } =
      d ^ (n - k) := by
  rw [Nat.card_congr (stabilizerSubgroupForEquivFun V), Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Distinct stabilizer subgroups realizing the same `V : StabilizerCode d n k` have
orthogonal code spaces. -/
theorem pairwise_orthogonal_codeSpace_of_isStabilizerSubgroupFor {d n k : ℕ} [NeZero d]
    {V : StabilizerCode d n k} {S₁ S₂ : Subgroup (pauliGroup d n)}
    (h₁ : IsStabilizerSubgroupFor d n k S₁ V) (h₂ : IsStabilizerSubgroupFor d n k S₂ V)
    (hne : S₁ ≠ S₂) : codeSpace d n S₁ ⟂ codeSpace d n S₂ := by
  obtain ⟨g₁, hg₁S₁, hg₁nS₂⟩ : ∃ g₁ ∈ S₁, g₁ ∉ S₂ := by
    by_contra! h; exact hne (subgroup_eq_of_le_of_natCard_eq h
      ((natCard_eq_of_isStabilizerSubgroupFor h₁).trans
        (natCard_eq_of_isStabilizerSubgroupFor h₂).symm))
  obtain ⟨g₂, hg₂S₂, hp⟩ : ∃ g₂ ∈ S₂, pauliPhaseVec g₂ = pauliPhaseVec g₁ := by
    have hmem : pauliPhaseVec g₁ ∈ (V.carrier : Set _) := h₁.2.2 ▸ ⟨g₁, hg₁S₁, rfl⟩
    rwa [← h₂.2.2] at hmem
  let z : pauliGroup d n := g₂ * g₁⁻¹
  have hz_cent : z ∈ Subgroup.center (pauliGroup d n) := by
    rw [mem_center_pauliGroup_iff]; simp [z, pauliPhaseVec_mul, pauliPhaseVec_inv, hp]
  have hz_coe : z.1.1 = (chiPhase d ^ pauliPhaseExp z) • 1 := by
    rw [pauliGroup_coe_eq z, (mem_center_pauliGroup_iff z).mp hz_cent, gOp_zero]
  have hsc_ne : chiPhase d ^ pauliPhaseExp z ≠ 1 := fun hsc ↦ hg₁nS₂ <|
    mul_inv_eq_one.mp (Subtype.ext <| Subtype.ext <| by rw [hz_coe, hsc, one_smul]; rfl) ▸ hg₂S₂
  have hg₂_coe : g₂.1.1 = (chiPhase d ^ pauliPhaseExp z) • g₁.1.1 := by
    rw [← congrArg (fun x : pauliGroup d n ↦ x.1.1) (inv_mul_cancel_right g₂ g₁),
      show (z * g₁).1.1 = z.1.1 * g₁.1.1 from rfl, hz_coe, smul_mul_assoc, Matrix.one_mul]
  rw [Submodule.isOrtho_iff_inner_eq]; intro ψ₁ hψ₁ ψ₂ hψ₂
  have hunit : inner ℂ (Matrix.toEuclideanLin g₁.1.1 ψ₁) (Matrix.toEuclideanLin g₁.1.1 ψ₂) =
      inner ℂ ψ₁ ψ₂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, show g₁.1.1ᴴ * g₁.1.1 = 1 from by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g₁.1.2,
      toEuclideanLin_one_eq, LinearMap.id_apply]
  have hlin_g₂ : Matrix.toEuclideanLin g₂.1.1 ψ₂ =
      (chiPhase d ^ pauliPhaseExp z) • Matrix.toEuclideanLin g₁.1.1 ψ₂ := by
    ext y; rw [toEuclideanLin_ofLp_eq_mulVec, hg₂_coe, Matrix.smul_mulVec]; rfl
  have hinner : inner ℂ ψ₁ ψ₂ = (chiPhase d ^ pauliPhaseExp z) * inner ℂ ψ₁ ψ₂ := by
    conv_lhs => rw [← (mem_codeSpace_iff S₂ ψ₂).mp hψ₂ g₂ hg₂S₂, hlin_g₂, inner_smul_right,
      ← (mem_codeSpace_iff S₁ ψ₁).mp hψ₁ g₁ hg₁S₁, hunit]
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hinner, sub_self] :
    (chiPhase d ^ pauliPhaseExp z - 1) * inner ℂ ψ₁ ψ₂ = 0)).resolve_left (sub_ne_zero.mpr hsc_ne)

private lemma finrank_iSup_of_pairwise_isOrtho {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : ι → Submodule ℂ E) (hortho : Pairwise fun i j ↦ C i ⟂ C j) :
    Module.finrank ℂ (⨆ i, C i : Submodule ℂ E) = ∑ i, Module.finrank ℂ (C i) := by
  classical
  have hs (s : Finset ι) :
      Module.finrank ℂ (⨆ i ∈ s, C i : Submodule ℂ E) = ∑ i ∈ s, Module.finrank ℂ (C i) := by
    induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      have hor : C a ⟂ (⨆ i ∈ s, C i : Submodule ℂ E) := by
        simp only [Submodule.isOrtho_iSup_right]
        exact fun i hi ↦ hortho (ne_of_mem_of_not_mem hi ha).symm
      have hdim :=
        Submodule.finrank_sup_add_finrank_inf_eq (C a) (⨆ i ∈ s, C i : Submodule ℂ E)
      rw [hor.disjoint.eq_bot, finrank_bot, add_zero,
        ← show (⨆ i ∈ insert a s, C i : Submodule ℂ E) = C a ⊔ ⨆ i ∈ s, C i by
          simp [Finset.mem_insert, iSup_or, iSup_sup_eq]] at hdim; exact hdim
  rw [← show (⨆ i ∈ Finset.univ, C i : Submodule ℂ E) = ⨆ i, C i by simp]; exact hs Finset.univ

/-- The orthogonal direct sum of the `d ^ (n - k)` code spaces associated to a single
`V : StabilizerCode d n k` spans the entire Hilbert space `(ℂ ^ d)^⊗n`. -/
theorem iSup_codeSpace_of_isStabilizerSubgroupFor_eq_top {d n k : ℕ} [NeZero d] (hk : k ≤ n)
    (V : StabilizerCode d n k) :
    (⨆ S : { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V },
      codeSpace d n S.1) = ⊤ := by
  classical
  let Fiber := { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V }
  let _ : Fintype Fiber := Fintype.ofEquiv _ (stabilizerSubgroupForEquivFun V).symm
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_iSup_of_pairwise_isOrtho (fun S : Fiber ↦ codeSpace d n S.1)
      (fun S₁ S₂ hne ↦ pairwise_orthogonal_codeSpace_of_isStabilizerSubgroupFor S₁.2 S₂.2
        (fun h ↦ hne (Subtype.ext h))),
    Finset.sum_congr rfl fun S _ ↦ finrank_codeSpace_eq hk ⟨V, S.2⟩, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, natCard_stabilizerSubgroupFor_eq V,
    ← pow_add, Nat.sub_add_cancel hk, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

/-- Exact cardinality relation between `StabilizerCodeSpace d n k` and `StabilizerCode d n k`:
`|StabilizerCodeSpace d n k| = d ^ (n - k) * |StabilizerCode d n k|`. -/
theorem natCard_stabilizerCodeSpace_eq {d n k : ℕ} [NeZero d] :
    Nat.card (StabilizerCodeSpace d n k) = d ^ (n - k) * Nat.card (StabilizerCode d n k) := by
  let SigType := Σ V : StabilizerCode d n k,
    { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V }
  let e : StabilizerGroup d n k ≃ SigType :=
    { toFun := fun S ↦ ⟨Classical.choose S.2, ⟨S.1, Classical.choose_spec S.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨V, ⟨S, hS⟩⟩ ↦ (by
        rintro V₁ _ rfl _ _; rfl : ∀ V₁ V₂ (h : V₁ = V₂) h₁ h₂,
          (⟨V₁, ⟨S, h₁⟩⟩ : SigType) = ⟨V₂, ⟨S, h₂⟩⟩) _ _
        ((Classical.choose_spec (⟨V, hS⟩ : IsStabilizerSubgroup d n k S)).unique_code hS) _ hS }
  have : Fintype (StabilizerCode d n k) := Fintype.ofFinite _
  have (V : StabilizerCode d n k) :
      Finite { S : Subgroup (pauliGroup d n) // IsStabilizerSubgroupFor d n k S V } :=
    Finite.of_equiv _ (stabilizerSubgroupForEquivFun V).symm
  rw [← Nat.card_congr (stabilizerGroupEquivCodeSpace d n k), Nat.card_congr e, Nat.card_sigma]
  simp_rw [natCard_stabilizerSubgroupFor_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_comm]

/-! ### 4. Symplectic Extension of Check Matrices (Appendix C) -/

private lemma sympPair_neg_right {d n : ℕ} (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a (-b) = -sympPair a b := by simp [sympPair_def, Matrix.mulVec_neg]

private lemma sympPair_sum_left {d n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ZMod d)
    (a : ι → (Fin n ⊕ Fin n) → ZMod d) (b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair (∑ i, c i • a i) b = ∑ i, c i * sympPair (a i) b := by
  simp only [sympPair_def, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma sympPair_sum_right {d n : ℕ} {ι : Type*} [Fintype ι] (a : (Fin n ⊕ Fin n) → ZMod d)
    (c : ι → ZMod d) (b : ι → (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a (∑ i, c i • b i) = ∑ i, c i * sympPair a (b i) := by
  rw [sympPair_antisymm, sympPair_sum_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_neg, ← sympPair_antisymm]

private lemma exists_sympPair_eq_of_linearIndependent {d n : ℕ} {ι : Type*} [Finite ι]
    (hd : 2 ≤ d) (a : ι → (Fin n ⊕ Fin n) → ZMod d) (ha : LinearIndependent (ZMod d) a)
    (z : ι → ZMod d) : ∃ x : (Fin n ⊕ Fin n) → ZMod d, ∀ i, sympPair (a i) x = z i := by
  let _ := Fintype.ofFinite ι; let e := Fintype.equivFin ι
  let M : Matrix (Fin (2 * n)) (Fin (Fintype.card ι)) (ZMod d) :=
    fun r j ↦ phaseLinearEquiv d n (a (e.symm j)) r
  have hM : LinearIndependent (ZMod d) (fun j r ↦ M r j) :=
    (LinearMap.linearIndependent_iff (phaseLinearEquiv d n).toLinearMap
      (LinearMap.ker_eq_bot.mpr (phaseLinearEquiv d n).injective)).mpr
      (ha.comp e.symm e.symm.injective)
  obtain ⟨y, hy⟩ := surjective_transpose_mulVec_of_linearIndependent_cols hd M hM (z ∘ e.symm)
  refine ⟨-(paperLambda n (ZMod d) *ᵥ (phaseLinearEquiv d n).symm y), fun i ↦ ?_⟩
  have hlam :
      paperLambda n (ZMod d) *ᵥ -(paperLambda n (ZMod d) *ᵥ (phaseLinearEquiv d n).symm y) =
        (phaseLinearEquiv d n).symm y := by
    simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, paperLambda_sq, Matrix.neg_mulVec,
      Matrix.one_mulVec, neg_neg]
  have hsum : a i ⬝ᵥ (phaseLinearEquiv d n).symm y = (Mᵀ *ᵥ y) (e i) := by
    rw [dotProduct, Fintype.sum_equiv (phaseFinEquiv n) _ (fun s ↦ M s (e i) * y s) fun r ↦ by
      simp [M, phaseLinearEquiv]]; simp [Matrix.mulVec, dotProduct]
  dsimp only at hy; rw [sympPair_def, hlam, hsum, hy]; simp [e]

/-- Given a check matrix `H` and target vector `z`, there exists `x` with `Hᵀ Λ x = z`. -/
theorem exists_mulVec_paperLambda_eq {d n k : ℕ} (hd : 2 ≤ d) (H : CheckMatrix d n k)
    (z : Fin (n - k) → ZMod d) :
    ∃ x : (Fin n ⊕ Fin n) → ZMod d, H.matᵀ *ᵥ (paperLambda n (ZMod d) *ᵥ x) = z := by
  obtain ⟨x, hx⟩ := exists_sympPair_eq_of_linearIndependent hd H.col H.linearIndependent z
  exact ⟨x, funext fun j ↦ by simpa [sympPair_def, Matrix.mulVec, dotProduct] using hx j⟩

/-- **Proposition 10.4 (`main.tex:964–974`)**: For `2 ≤ d` and any column `i` of a check matrix
`H : CheckMatrix d n k`, there exists `x` solving `Hᵀ Λ x = e_i` and a Pauli element
`g ∈ pauliGroup d n` (with phase vector `-x`) satisfying `g_i g = ω g g_i` and `g_j g = g g_j`
for all `j ≠ i`. -/
theorem prop_ten_four {d n k : ℕ} [NeZero d] (hd : 2 ≤ d) (H : CheckMatrix d n k)
    (i : Fin (n - k)) :
    ∃ (x : (Fin n ⊕ Fin n) → ZMod d) (g : pauliGroup d n),
      H.matᵀ *ᵥ (paperLambda n (ZMod d) *ᵥ x) = Pi.single i 1 ∧ pauliPhaseVec g = -x ∧
        gOp d n (H.col i) * g.1.1 = omegaPhase d • (g.1.1 * gOp d n (H.col i)) ∧
        ∀ j ≠ i, Commute (gOp d n (H.col j)) g.1.1 := by
  obtain ⟨x, hx⟩ := exists_mulVec_paperLambda_eq hd H (Pi.single i 1)
  let g : pauliGroup d n := ⟨gOpUnitary d n (-x), gOpUnitary_mem_pauliGroup (-x)⟩
  have hsp (j : Fin (n - k)) :
      sympPair (H.col j) x = (Pi.single i 1 : Fin (n - k) → ZMod d) j := by
    simpa [sympPair_def, Matrix.mulVec, dotProduct] using congrFun hx j
  refine ⟨x, g, hx, pauliPhaseVec_gOp (-x), ?_, fun j hj ↦ ?_⟩
  · rw [coe_gOpUnitary, gOp_mul_comm, sympPair_neg_right, neg_neg, hsp i, Pi.single_eq_same,
      omegaPhase_def]
  · rw [coe_gOpUnitary, commute_gOp_iff, sympPair_neg_right, hsp j, Pi.single_eq_of_ne hj,
      neg_zero]

/-- **Erratum witness (`main.tex:987`, symplectic extension sign)**:
For `d = 3, n = 2` with `a₀ = Z₁`, `w₀ = X₁`, and `a' = 2 X₁ + X₂` (a linearly independent triple
with `w₀ᵀ Λ a₀ = 1`), the literal minus sign `a' - (w₀ᵀ Λ a') a₀ - (a₀ᵀ Λ a') w₀` fails isotropy
(`a₀ᵀ Λ a_lit = 2 ≠ 0`), whereas the repaired plus sign `+ (a₀ᵀ Λ a') w₀` yields a nonzero
vector orthogonal to both `a₀` and `w₀`. -/
theorem eq987_sign_counterexample :
    let a₀ : (Fin 2 ⊕ Fin 2) → ZMod 3 := Sum.elim 0 (Pi.single 0 1)
    let w₀ : (Fin 2 ⊕ Fin 2) → ZMod 3 := Sum.elim (Pi.single 0 1) 0
    let a' : (Fin 2 ⊕ Fin 2) → ZMod 3 := (2 : ZMod 3) • w₀ + Sum.elim (Pi.single 1 1) 0
    let a_lit : (Fin 2 ⊕ Fin 2) → ZMod 3 := a' - sympPair w₀ a' • a₀ - sympPair a₀ a' • w₀
    let a_rep : (Fin 2 ⊕ Fin 2) → ZMod 3 := a' - sympPair w₀ a' • a₀ + sympPair a₀ a' • w₀
    LinearIndependent (ZMod 3) ![a₀, w₀, a'] ∧ sympPair w₀ a₀ = 1 ∧
      (sympPair a₀ a_lit = 2 ∧ sympPair a₀ a_lit ≠ 0) ∧
      (a_rep ≠ 0 ∧ sympPair a₀ a_rep = 0 ∧ sympPair w₀ a_rep = 0) := by
  dsimp only
  let a₀ : (Fin 2 ⊕ Fin 2) → ZMod 3 := Sum.elim 0 (Pi.single 0 1)
  let w₀ : (Fin 2 ⊕ Fin 2) → ZMod 3 := Sum.elim (Pi.single 0 1) 0
  let a' : (Fin 2 ⊕ Fin 2) → ZMod 3 := (2 : ZMod 3) • w₀ + Sum.elim (Pi.single 1 1) 0
  have hli : LinearIndependent (ZMod 3) ![a₀, w₀, a'] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    have h0 : c 0 = 0 := by simpa [a₀, w₀, a'] using congrFun hc (Sum.inr 0)
    have h2 : c 2 = 0 := by simpa [a₀, w₀, a'] using congrFun hc (Sum.inl 1)
    have h1 : c 1 = 0 := by simpa [a₀, w₀, a', h2] using congrFun hc (Sum.inl 0)
    intro j; fin_cases j <;> assumption
  have hsp (u v : (Fin 2 ⊕ Fin 2) → ZMod 3) : sympPair u v =
      u (Sum.inl 0) * v (Sum.inr 0) + u (Sum.inl 1) * v (Sum.inr 1) -
        (u (Sum.inr 0) * v (Sum.inl 0) + u (Sum.inr 1) * v (Sum.inl 1)) := by
    simp [sympPair_eq, dotProduct, Fin.sum_univ_two]
  have hwa : sympPair w₀ a₀ = 1 := by simp [hsp, a₀, w₀]
  have hwa' : sympPair w₀ a' = 0 := by simp [hsp, w₀, a']
  have haa' : sympPair a₀ a' = 1 := by simp [hsp, a₀, w₀, a', show (-2 : ZMod 3) = 1 from rfl]
  have haw : sympPair a₀ w₀ = 2 := by simp [hsp, a₀, w₀, show (-1 : ZMod 3) = 2 from rfl]
  have hlit : sympPair a₀ (a' - sympPair w₀ a' • a₀ - sympPair a₀ a' • w₀) = 2 := by
    rw [sympPair_sub_right, sympPair_sub_right, sympPair_smul_right, sympPair_smul_right,
      sympPair_self, hwa', haa', haw]; decide
  refine ⟨hli, hwa, ⟨hlit, by rw [hlit]; decide⟩,
    ⟨fun h ↦ by simpa [a₀, w₀, a'] using congrFun h (Sum.inl 1),
      by rw [sympPair_add_right, sympPair_sub_right, sympPair_smul_right, sympPair_smul_right,
        sympPair_self, hwa', haa', haw]; decide,
      by rw [sympPair_add_right, sympPair_sub_right, sympPair_smul_right, sympPair_smul_right,
        sympPair_self, hwa', haa', hwa]; decide⟩⟩

private lemma linearIndependent_sympPair_elim {d n r : ℕ}
    (u v : Fin r → (Fin n ⊕ Fin n) → ZMod d)
    (huu : ∀ i j, sympPair (u i) (u j) = 0) (hvv : ∀ i j, sympPair (v i) (v j) = 0)
    (huv : ∀ i j, sympPair (u i) (v j) = if i = j then 1 else 0) :
    LinearIndependent (ZMod d) (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rintro (l | l)
  · have h1 := congrArg (sympPair · (v l)) hc
    rw [sympPair_zero_left, sympPair_sum_left, Fintype.sum_sum_type] at h1
    simpa [huv, hvv] using h1
  · have h2 := congrArg (sympPair (u l) ·) hc
    rw [sympPair_zero_right, sympPair_sum_right, Fintype.sum_sum_type] at h2
    simpa [huu, huv, eq_comm] using h2

private lemma sympPair_snoc_zero {d n r : ℕ} {u : Fin r → (Fin n ⊕ Fin n) → ZMod d}
    {x : (Fin n ⊕ Fin n) → ZMod d} (huu : ∀ i j, sympPair (u i) (u j) = 0)
    (hxu : ∀ i, sympPair (u i) x = 0) (i j : Fin (r + 1)) :
    sympPair ((Fin.snoc u x : Fin (r + 1) → _) i)
      ((Fin.snoc u x : Fin (r + 1) → _) j) = 0 :=
  Fin.lastCases (Fin.lastCases (by simp) (fun j' ↦ by
    simpa [sympPair_antisymm x] using hxu j') j) (fun i' ↦ Fin.lastCases (by
    simpa using hxu i') (fun j' ↦ by simpa using huu i' j') j) i

private lemma exists_dual_symp_of_isotropic {d n m : ℕ} (hd : 2 ≤ d)
    (a : Fin m → (Fin n ⊕ Fin n) → ZMod d) (ha : LinearIndependent (ZMod d) a)
    (hiso : ∀ i j, sympPair (a i) (a j) = 0) :
    ∃ w : Fin m → (Fin n ⊕ Fin n) → ZMod d, (∀ i j, sympPair (w i) (w j) = 0) ∧
      (∀ i j, sympPair (w i) (a j) = if i = j then 1 else 0) := by
  choose w' hw' using fun i : Fin m ↦
    exists_sympPair_eq_of_linearIndependent hd a ha (fun j ↦ -(if j = i then 1 else 0))
  have hgs : ∀ r ≤ m, ∃ w : Fin r → (Fin n ⊕ Fin n) → ZMod d,
      (∀ i j, sympPair (w i) (w j) = 0) ∧
      (∀ (i : Fin r) (j : Fin m), sympPair (w i) (a j) = if i.1 = j.1 then 1 else 0) := by
    intro r; induction r with
    | zero => intro _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ r ih =>
      intro hr; obtain ⟨w₀, hw₀w₀, hw₀a⟩ := ih (Nat.le_of_succ_le hr)
      let x := w' ⟨r, hr⟩ - ∑ l : Fin r, sympPair (w₀ l) (w' ⟨r, hr⟩) • a ⟨l.1, by omega⟩
      exact ⟨Fin.snoc w₀ x, sympPair_snoc_zero hw₀w₀ fun l ↦ by
          rw [sympPair_sub_right, sympPair_sum_right]; simp_rw [hw₀a l _, ← Fin.ext_iff]; simp,
        fun i j ↦ Fin.lastCases (by
          rw [Fin.snoc_last, sympPair_sub_left, sympPair_sum_left]
          simp_rw [hiso _ j, mul_zero, Finset.sum_const_zero, sub_zero,
            sympPair_antisymm (w' _), hw', neg_neg, Fin.ext_iff]
          simp [eq_comm]) (fun i' ↦ by simpa using hw₀a i' j) i⟩
  obtain ⟨w, hww, hwa⟩ := hgs m le_rfl
  exact ⟨w, hww, fun i j ↦ by simpa [Fin.ext_iff] using hwa i j⟩

private lemma exists_symp_extend_step {d n r : ℕ} [NeZero d] (hd : 2 ≤ d) (hr : r < n)
    (u v : Fin r → (Fin n ⊕ Fin n) → ZMod d)
    (huu : ∀ i j, sympPair (u i) (u j) = 0) (hvv : ∀ i j, sympPair (v i) (v j) = 0)
    (huv : ∀ i j, sympPair (u i) (v j) = if i = j then 1 else 0) :
    ∃ x y : (Fin n ⊕ Fin n) → ZMod d,
      (∀ i j, sympPair ((Fin.snoc u x : Fin (r + 1) → _) i)
        ((Fin.snoc u x : Fin (r + 1) → _) j) = 0) ∧
      (∀ i j, sympPair ((Fin.snoc v y : Fin (r + 1) → _) i)
        ((Fin.snoc v y : Fin (r + 1) → _) j) = 0) ∧
      (∀ i j, sympPair ((Fin.snoc u x : Fin (r + 1) → _) i)
        ((Fin.snoc v y : Fin (r + 1) → _) j) = if i = j then 1 else 0) := by
  let aVec : Fin (2 * r) → Fin (2 * n) → ZMod d :=
    fun j ↦ phaseLinearEquiv d n (Sum.elim u v ((phaseFinEquiv r).symm j))
  have haVec : LinearIndependent (ZMod d) aVec :=
    ((LinearMap.linearIndependent_iff (phaseLinearEquiv d n).toLinearMap
      (LinearMap.ker_eq_bot.mpr (phaseLinearEquiv d n).injective)).mpr
      (linearIndependent_sympPair_elim u v huu hvv huv)).comp
      (phaseFinEquiv r).symm (phaseFinEquiv r).symm.injective
  have hr2 : 2 * r < 2 * n := by omega
  obtain ⟨b, hb⟩ := exists_basis_extending_linearIndependent_of_lt hr2 aVec haVec
  let a' : (Fin n ⊕ Fin n) → ZMod d := (phaseLinearEquiv d n).symm (b ⟨2 * r, hr2⟩)
  let g : Option (Fin r ⊕ Fin r) → Fin (2 * n) :=
    (·.elim ⟨2 * r, hr2⟩ fun p ↦ Fin.castLE hr2.le (phaseFinEquiv r p))
  have hg_inj : Function.Injective g := by
    rintro (_ | p₁) (_ | p₂) h <;>
      simp only [g, Option.elim_none, Option.elim_some, Fin.ext_iff, Fin.val_castLE] at h
    exacts [rfl, absurd h (phaseFinEquiv r p₂).isLt.ne', absurd h (phaseFinEquiv r p₁).isLt.ne,
      congrArg some ((phaseFinEquiv r).injective (Fin.ext h))]
  let f₁ : Option (Fin r ⊕ Fin r) → (Fin n ⊕ Fin n) → ZMod d := (·.elim a' (Sum.elim u v))
  have ha' : LinearIndependent (ZMod d) f₁ := by
    rw [← LinearMap.linearIndependent_iff (phaseLinearEquiv d n).toLinearMap
      (LinearMap.ker_eq_bot.mpr (phaseLinearEquiv d n).injective)]
    convert b.linearIndependent.comp g hg_inj using 1; ext (_ | p) x
    · simp [f₁, a', g]
    · simpa [f₁, aVec, g] using congrFun (hb (phaseFinEquiv r p)).symm x
  let y := a' - (∑ j : Fin r, sympPair (u j) a' • v j) + ∑ j : Fin r, sympPair (v j) a' • u j
  have hyu (l : Fin r) : sympPair (u l) y = 0 := by
    rw [sympPair_add_right, sympPair_sub_right, sympPair_sum_right, sympPair_sum_right]
    simp [huu l, huv l]
  have hyv (l : Fin r) : sympPair (v l) y = 0 := by
    have hvu (j : Fin r) : sympPair (v l) (u j) = -(if j = l then 1 else 0) := by
      rw [sympPair_antisymm, huv j l]
    rw [sympPair_add_right, sympPair_sub_right, sympPair_sum_right, sympPair_sum_right]
    simp [hvv l, hvu]
  let f₂ : Option (Fin r ⊕ Fin r) → (Fin n ⊕ Fin n) → ZMod d := (·.elim y (Sum.elim u v))
  have hy_li : LinearIndependent (ZMod d) f₂ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let c' : Option (Fin r ⊕ Fin r) → ZMod d := (·.elim (c none) (Sum.elim
      (fun j ↦ c (some (Sum.inl j)) + c none * sympPair (v j) a')
      (fun j ↦ c (some (Sum.inr j)) - c none * sympPair (u j) a')))
    have hc' : (∑ q, c' q • f₁ q) = 0 := by
      rw [← hc]; simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim_none,
        Option.elim_some, Sum.elim_inl, Sum.elim_inr, c', f₁, f₂, y, smul_add, smul_sub,
        Finset.smul_sum, smul_smul, add_smul, sub_smul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]; abel
    have h0 := Fintype.linearIndependent_iff.mp ha' c' hc'; have h0n : c none = 0 := h0 none
    rintro (_ | (j | j)) <;> [exact h0n; simpa [c', h0n] using h0 (some (Sum.inl j));
      simpa [c', h0n] using h0 (some (Sum.inr j))]
  obtain ⟨x, hx⟩ := exists_sympPair_eq_of_linearIndependent hd f₂ hy_li (·.elim (-1) fun _ ↦ 0)
  have hxy : sympPair x y = 1 := by
    rw [sympPair_antisymm x y, show sympPair y x = -1 by simpa [f₂] using hx none, neg_neg]
  refine ⟨x, y, sympPair_snoc_zero huu fun j ↦ by simpa [f₂] using hx (some (Sum.inl j)),
    sympPair_snoc_zero hvv hyv, fun i j ↦ Fin.lastCases (Fin.lastCases (by simpa using hxy)
      (fun j' ↦ by simp [(Fin.castSucc_lt_last j').ne', sympPair_antisymm x,
        show sympPair (v j') x = 0 by simpa [f₂] using hx (some (Sum.inr j'))]) j)
      (fun i' ↦ Fin.lastCases (by simp [Fin.castSucc_ne_last, hyu i'])
        (fun j' ↦ by simp [huv i' j']) j) i⟩

private lemma exists_symp_extend_full {d n : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∀ (k m : ℕ) (hmk : m + k = n) (u₀ v₀ : Fin m → (Fin n ⊕ Fin n) → ZMod d),
      (∀ i j, sympPair (u₀ i) (u₀ j) = 0) → (∀ i j, sympPair (v₀ i) (v₀ j) = 0) →
      (∀ i j, sympPair (u₀ i) (v₀ j) = if i = j then 1 else 0) →
      ∃ u v : Fin n → (Fin n ⊕ Fin n) → ZMod d,
        (∀ i j, sympPair (u i) (u j) = 0) ∧ (∀ i j, sympPair (v i) (v j) = 0) ∧
        (∀ i j, sympPair (u i) (v j) = if i = j then 1 else 0) ∧
        ∀ j : Fin m, v (Fin.castLE (by omega) j) = v₀ j
  | 0, m, hmk, u₀, v₀, huu, hvv, huv => by subst hmk; exact ⟨u₀, v₀, huu, hvv, huv, by simp⟩
  | k + 1, m, hmk, u₀, v₀, huu, hvv, huv => by
    obtain ⟨x, y, hu₁, hv₁, huv₁⟩ := exists_symp_extend_step hd (by omega) u₀ v₀ huu hvv huv
    obtain ⟨u, v, huu', hvv', huv', hv_ext⟩ := exists_symp_extend_full hd k (m + 1) (by omega)
      (Fin.snoc u₀ x) (Fin.snoc v₀ y) hu₁ hv₁ huv₁
    exact ⟨u, v, huu', hvv', huv', fun j ↦ by simpa [Fin.castLE_castSucc] using hv_ext j.castSucc⟩

/-- **Appendix C (`appendix:symplectic_realization`)**: For `2 ≤ d` and `k ≤ n`, every check
matrix `H : CheckMatrix d n k` extends to `M ∈ Matrix.symplecticGroup (Fin n) (ZMod d)` with
`checkColsBlock hk M.1 = H.mat`. -/
theorem exists_symplectic_extending_checkMatrix {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n)
    (H : CheckMatrix d n k) :
    ∃ M : Matrix.symplecticGroup (Fin n) (ZMod d), checkColsBlock hk M.1 = H.mat := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨w₀, hww₀, hwa₀⟩ :=
    exists_dual_symp_of_isotropic hd H.col H.linearIndependent H.isotropic_cols
  obtain ⟨u, v, huu, hvv, huv, hv_ext⟩ := exists_symp_extend_full hd k (n - k)
    (Nat.sub_add_cancel hk) w₀ H.col hww₀ H.isotropic_cols hwa₀
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d) := fun r c ↦ Sum.elim u v c r
  have hM : M ∈ Matrix.symplecticGroup (Fin n) (ZMod d) := by
    rw [mem_symplecticGroup_iff_paperLambda]; ext c₁ c₂
    have hentry : (Mᵀ * paperLambda n (ZMod d) * M) c₁ c₂ =
        sympPair (fun r ↦ M r c₁) (fun r ↦ M r c₂) := by
      rw [sympPair_def, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    rw [hentry]; rcases c₁ with i | i <;> rcases c₂ with j | j <;>
      dsimp only [M, Sum.elim_inl, Sum.elim_inr]
    · rw [huu]; simp [paperLambda_def]
    · rw [huv]; simp [paperLambda_def, Matrix.one_apply]
    · rw [sympPair_antisymm, huv j i]; simp [paperLambda_def, Matrix.one_apply, eq_comm]
    · rw [hvv]; simp [paperLambda_def]
  refine ⟨⟨M, hM⟩, ?_⟩; ext r j
  have hcast : splitIndexEquiv hk (Sum.inl j) = Fin.castLE (Nat.sub_le n k) j := by ext; simp
  rw [checkColsBlock_apply, sympBlockEquiv_inr, hcast]; exact congrFun (hv_ext j) r

end Papers.arxiv_2209_01449
