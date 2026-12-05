module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng
   Mu, Xiaojun Jing, Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC
   Systems: MSE Lower Bound and DoF Completion", arXiv:2203.06409 (v1),
   https://arxiv.org/abs/2203.06409. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DoF Completion: Waveform Augmentation to Achieve the Sensing MSE Lower Bound

Formalization of Section IV of Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun Jing, and
Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC Systems: MSE Lower Bound and
DoF Completion" (`arXiv:2203.06409v1`), under standard Lean axioms.

## Main declarations

* **Augmented waveform**: `augmentedPrecoder`, `augmentedDataMatrix`, `augmentedWaveform`,
  `augmentedWaveform_eq_add`, `augmentedPrecoder_cov_eq`, `augmentedWaveform_cov_eq`,
  `augmentedPrecoder_posSemidef`, `augmentedPrecoder_cov_nonneg`.
* **Spectral DoF completion**: `dofCompletionPrecoder`, `mulVec_col_dofCompletionPrecoder_eq_zero`,
  `conjTranspose_mul_dofCompletionPrecoder`, `dofCompletionPrecoder_rank_eq`,
  `dofCompletionPrecoder_rank_and_posDef`, `dofCompletion_rank_and_posDef`,
  `dofCompletion_rank_and_posDef_of_arbitrary_rank`, `dofCompletion_cov_achievability`.
* **Asymptotic MSE vanishing**: `augmentedMse`, `dofCompletionUnitaryBase`,
  `dofCompletionPrecoderFamily`, `tendsto_mse_zero_of_posDef_scale`,
  `tendsto_dofCompletion_mse_zero`, `tendsto_augmentedPrecoder_mse_zero`.

## Source correspondence

Section IV (`arXiv:2203.06409v1`, Eqs. 19-23): `augmentedPrecoder` / `augmentedWaveform_eq_add`
(Eq. 19), `augmentedPrecoder_cov_eq` / `augmentedWaveform_cov_eq` (Eq. 20, with explicit
cross-stream orthogonality `S * S_Aᴴ = 0` and `(1 / L) • (S_A * S_Aᴴ) = 1` normalization),
`augmentedMse` (Eq. 21), and `dofCompletionPrecoder` / `dofCompletion_rank_and_posDef` /
`dofCompletion_cov_achievability` / `tendsto_dofCompletion_mse_zero` /
`tendsto_augmentedPrecoder_mse_zero` (Eqs. 22-23; the Eq. 22 spectral lower bound
`augmented_sensingMse_ge_sum_sortedEig` is proved in `MseLowerBound.lean`).
-/

public section

namespace Papers.arxiv_2203_06409

open scoped Matrix MatrixOrder ComplexOrder

/-! ### 1. Augmented Precoder, Data Matrix, Waveform, and Covariance -/

section AugmentedWaveform

/-- Augmented ISAC transmit precoder `[P  P_A]` of size `N_T × (K + (N_T - K))`. -/
@[expose] def augmentedPrecoder {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) :
    Matrix (Fin N_T) (Fin K ⊕ Fin (N_T - K)) Complex := Matrix.fromCols P P_A

/-- Definitional expansion of `augmentedPrecoder`. -/
theorem augmentedPrecoder_def {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) :
    augmentedPrecoder P P_A = Matrix.fromCols P P_A := rfl

/-- Left-block entry evaluation of `augmentedPrecoder`. -/
@[simp, grind =] theorem augmentedPrecoder_apply_inl {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex)
    (i : Fin N_T) (k : Fin K) : augmentedPrecoder P P_A i (Sum.inl k) = P i k := rfl

/-- Right-block entry evaluation of `augmentedPrecoder`. -/
@[simp, grind =] theorem augmentedPrecoder_apply_inr {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex)
    (i : Fin N_T) (r : Fin (N_T - K)) : augmentedPrecoder P P_A i (Sum.inr r) = P_A i r := rfl

/-- Augmented ISAC data symbol matrix `[S; S_A]` of size `(K + (N_T - K)) × L`. -/
@[expose] def augmentedDataMatrix {N_T K L : Nat} (S : Matrix (Fin K) (Fin L) Complex)
    (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex) :
    Matrix (Fin K ⊕ Fin (N_T - K)) (Fin L) Complex := Matrix.fromRows S S_A

/-- Definitional expansion of `augmentedDataMatrix`. -/
theorem augmentedDataMatrix_def {N_T K L : Nat} (S : Matrix (Fin K) (Fin L) Complex)
    (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex) :
    augmentedDataMatrix S S_A = Matrix.fromRows S S_A := rfl

/-- Top-block entry evaluation of `augmentedDataMatrix`. -/
@[simp, grind =] theorem augmentedDataMatrix_apply_inl {N_T K L : Nat}
    (S : Matrix (Fin K) (Fin L) Complex) (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex)
    (k : Fin K) (l : Fin L) : augmentedDataMatrix S S_A (Sum.inl k) l = S k l := rfl

/-- Bottom-block entry evaluation of `augmentedDataMatrix`. -/
@[simp, grind =] theorem augmentedDataMatrix_apply_inr {N_T K L : Nat}
    (S : Matrix (Fin K) (Fin L) Complex) (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex)
    (r : Fin (N_T - K)) (l : Fin L) : augmentedDataMatrix S S_A (Sum.inr r) l = S_A r l := rfl

/-- Augmented dual-functional ISAC transmit waveform `X̂ = P̂ * Ŝ` of size `N_T × L`. -/
@[expose] def augmentedWaveform {N_T K L : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) (S : Matrix (Fin K) (Fin L) Complex)
    (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex) : Matrix (Fin N_T) (Fin L) Complex :=
  augmentedPrecoder P P_A * augmentedDataMatrix S S_A

/-- Definitional expansion of `augmentedWaveform`. -/
theorem augmentedWaveform_def {N_T K L : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) (S : Matrix (Fin K) (Fin L) Complex)
    (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex) :
    augmentedWaveform P P_A S S_A = augmentedPrecoder P P_A * augmentedDataMatrix S S_A := rfl

/-- Decomposition of the augmented transmit waveform
`X̂ = [P  P_A] * [S; S_A] = P * S + P_A * S_A`. -/
theorem augmentedWaveform_eq_add {N_T K L : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) (S : Matrix (Fin K) (Fin L) Complex)
    (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex) :
    augmentedWaveform P P_A S S_A = P * S + P_A * S_A := Matrix.fromCols_mul_fromRows P P_A S S_A

/-- Covariance identity
`(augmentedPrecoder P P_A) * (augmentedPrecoder P P_A)ᴴ = P * Pᴴ + P_A * P_Aᴴ`. -/
theorem augmentedPrecoder_cov_eq {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) :
    (augmentedPrecoder P P_A) * (augmentedPrecoder P P_A)ᴴ = P * Pᴴ + P_A * P_Aᴴ := by
  rw [augmentedPrecoder_def, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows]

/-- When `((1 / (L : Complex)) • (S * Sᴴ)) = 1`, `((1 / (L : Complex)) • (S_A * S_Aᴴ)) = 1`,
and `S * S_Aᴴ = 0`, the augmented waveform sample covariance equals `P * Pᴴ + P_A * P_Aᴴ`. -/
theorem augmentedWaveform_cov_eq {N_T K L : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) (S : Matrix (Fin K) (Fin L) Complex)
    (S_A : Matrix (Fin (N_T - K)) (Fin L) Complex)
    (hS : ((1 / (L : Complex)) • (S * Sᴴ)) = 1)
    (hSA : ((1 / (L : Complex)) • (S_A * S_Aᴴ)) = 1) (hOrth : S * S_Aᴴ = 0) :
    ((1 / (L : Complex)) • (augmentedWaveform P P_A S S_A * (augmentedWaveform P P_A S S_A)ᴴ)) =
      P * Pᴴ + P_A * P_Aᴴ := by
  have hShat : ((1 / (L : Complex)) •
      (augmentedDataMatrix S S_A * (augmentedDataMatrix S S_A)ᴴ)) = 1 := by
    rw [augmentedDataMatrix_def, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromRows_mul_fromCols, hOrth,
      show S_A * Sᴴ = 0 by
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hOrth]
    ext (i | i) (j | j)
    · simpa [Matrix.one_apply] using congr_fun (congr_fun hS i) j
    · simp
    · simp
    · simpa [Matrix.one_apply] using congr_fun (congr_fun hSA i) j
  calc ((1 / (L : Complex)) • (augmentedWaveform P P_A S S_A * (augmentedWaveform P P_A S S_A)ᴴ))
      = augmentedPrecoder P P_A *
          ((1 / (L : Complex)) • (augmentedDataMatrix S S_A * (augmentedDataMatrix S S_A)ᴴ)) *
          (augmentedPrecoder P P_A)ᴴ := by
        simp only [augmentedWaveform_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          Matrix.mul_smul, Matrix.smul_mul]
    _ = P * Pᴴ + P_A * P_Aᴴ := by rw [hShat, Matrix.mul_one, augmentedPrecoder_cov_eq]

/-- Positive semidefiniteness of the augmented precoder covariance `P * Pᴴ + P_A * P_Aᴴ`. -/
theorem augmentedPrecoder_posSemidef {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) : (P * Pᴴ + P_A * P_Aᴴ).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose P).add (Matrix.posSemidef_self_mul_conjTranspose P_A)

/-- Loewner nonnegativity `0 ≤ P * Pᴴ + P_A * P_Aᴴ` of the augmented precoder covariance. -/
theorem augmentedPrecoder_cov_nonneg {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex) : 0 ≤ P * Pᴴ + P_A * P_Aᴴ :=
  (augmentedPrecoder_posSemidef P P_A).nonneg

end AugmentedWaveform

/-! ### 2. Spectral DoF Completion and Covariance Achievability -/

section SpectralCompletion

private noncomputable def zeroEigIndexSet {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) : Finset (Fin N_T) :=
  let : DecidableEq Real := Classical.decEq Real
  Finset.univ.filter fun i : Fin N_T ↦
    (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian.eigenvalues i = 0

private lemma card_zeroEigIndexSet {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) : (zeroEigIndexSet P).card = N_T - P.rank := by
  classical
  let hH := (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N_T))) (p := fun i : Fin N_T ↦ hH.eigenvalues i ≠ 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hnz : (Finset.univ.filter fun i : Fin N_T ↦ hH.eigenvalues i ≠ 0).card = P.rank := by
    rw [← Matrix.rank_self_mul_conjTranspose P, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hzero : (Finset.univ.filter fun i : Fin N_T ↦ ¬ hH.eigenvalues i ≠ 0) =
      zeroEigIndexSet P := by ext i; simp [zeroEigIndexSet]
  rw [hnz, hzero] at hpart; omega

private noncomputable def zeroEigEmb {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) : Fin (N_T - K) ↪ Fin N_T :=
  have hle : N_T - K ≤ (zeroEigIndexSet P).card := by
    rw [card_zeroEigIndexSet P]; exact Nat.sub_le_sub_left (Matrix.rank_le_width P) N_T
  (Fin.castLEEmb hle).trans ((zeroEigIndexSet P).orderEmbOfFin rfl).toEmbedding

private lemma zeroEigEmb_spec {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (r : Fin (N_T - K)) : zeroEigEmb P r ∈ zeroEigIndexSet P ∧
    (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian.eigenvalues (zeroEigEmb P r) = 0 := by
  classical
  have hmem : zeroEigEmb P r ∈ zeroEigIndexSet P :=
    Finset.orderEmbOfFin_mem (zeroEigIndexSet P) rfl _
  exact ⟨hmem, by simpa [zeroEigIndexSet] using hmem⟩

private noncomputable def eigenSubsetPrecoder {N_T K m : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (emb : Fin m ↪ Fin N_T) (c : Real) :
    Matrix (Fin N_T) (Fin m) Complex :=
  Matrix.of fun i r ↦ (c : Complex) *
    ((Matrix.posSemidef_self_mul_conjTranspose P).isHermitian.eigenvectorUnitary :
      Matrix (Fin N_T) (Fin N_T) Complex) i (emb r)

/-- Explicit auxiliary sensing precoder `P_A` of size `N_T × (N_T - K)` constructed by scaling
`N_T - K` orthonormal zero-eigenvalue eigenvectors of `P * Pᴴ` by `c`. -/
noncomputable def dofCompletionPrecoder {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (_hK : K ≤ N_T) (c : Real) :
    Matrix (Fin N_T) (Fin (N_T - K)) Complex :=
  eigenSubsetPrecoder P (zeroEigEmb P) c

/-- Each column `(dofCompletionPrecoder P hK c).col r` lies in the nullspace of `P * Pᴴ`. -/
theorem mulVec_col_dofCompletionPrecoder_eq_zero {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) (c : Real) (r : Fin (N_T - K)) :
    (P * Pᴴ) *ᵥ (dofCompletionPrecoder P hK c).col r = 0 := by
  let hH := (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
  have hcol : (dofCompletionPrecoder P hK c).col r =
      (c : Complex) • ⇑(hH.eigenvectorBasis (zeroEigEmb P r)) := by
    ext i; simp [dofCompletionPrecoder, eigenSubsetPrecoder]
  rw [hcol, Matrix.mulVec_smul]
  have heig : (P * Pᴴ) *ᵥ ⇑(hH.eigenvectorBasis (zeroEigEmb P r)) =
      (hH.eigenvalues (zeroEigEmb P r) : Complex) • ⇑(hH.eigenvectorBasis (zeroEigEmb P r)) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis (zeroEigEmb P r)
  rw [heig, (zeroEigEmb_spec P r).2, Complex.ofReal_zero, zero_smul, smul_zero]

private lemma unitary_mul_conjTranspose_self {n : Nat} (U : Matrix.unitaryGroup (Fin n) Complex) :
    (U : Matrix (Fin n) (Fin n) Complex) * (U : Matrix (Fin n) (Fin n) Complex)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma unitary_conjTranspose_mul_self {n : Nat} (U : Matrix.unitaryGroup (Fin n) Complex) :
    (U : Matrix (Fin n) (Fin n) Complex)ᴴ * (U : Matrix (Fin n) (Fin n) Complex) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma spectral_eq_conj_diagonal {n : Nat} {M : Matrix (Fin n) (Fin n) Complex}
    (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) Complex) *
      Matrix.diagonal (Complex.ofReal ∘ hM.eigenvalues) *
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) Complex)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem

/-- The columns of `dofCompletionPrecoder P hK c` are mutually orthogonal with squared norm
`c ^ 2`: `(dofCompletionPrecoder P hK c)ᴴ * dofCompletionPrecoder P hK c = (c ^ 2) • 1`. -/
theorem conjTranspose_mul_dofCompletionPrecoder {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) (c : Real) :
    (dofCompletionPrecoder P hK c)ᴴ * dofCompletionPrecoder P hK c =
      ((c ^ 2 : Real) : Complex) • 1 := by
  let hH := (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
  let U : Matrix (Fin N_T) (Fin N_T) Complex := hH.eigenvectorUnitary
  ext r s
  have hentry := congr_fun (congr_fun
    (unitary_conjTranspose_mul_self hH.eigenvectorUnitary) (zeroEigEmb P r)) (zeroEigEmb P s)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dofCompletionPrecoder,
    eigenSubsetPrecoder, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : (∑ x : Fin N_T,
      star ((c : Complex) * U x (zeroEigEmb P r)) * ((c : Complex) * U x (zeroEigEmb P s))) =
      ((c ^ 2 : Real) : Complex) *
        ∑ x : Fin N_T, star (U x (zeroEigEmb P r)) * U x (zeroEigEmb P s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hUU_entry : (∑ x : Fin N_T, star (U x (zeroEigEmb P r)) * U x (zeroEigEmb P s)) =
      if zeroEigEmb P r = zeroEigEmb P s then (1 : Complex) else 0 := by
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using hentry
  rw [hsum, hUU_entry]; simp only [(zeroEigEmb P).injective.eq_iff]

private lemma eigenSubsetPrecoder_mul_conjTranspose {N_T K m : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (emb : Fin m ↪ Fin N_T) (c : Real) :
    let hH := (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
    let U : Matrix (Fin N_T) (Fin N_T) Complex := hH.eigenvectorUnitary
    let d : Fin N_T → Real := fun k ↦ if k ∈ Finset.univ.map emb then c ^ 2 else 0
    eigenSubsetPrecoder P emb c * (eigenSubsetPrecoder P emb c)ᴴ =
      U * Matrix.diagonal (Complex.ofReal ∘ d) * Uᴴ := by
  intro hH U d; ext i j
  have hL : (eigenSubsetPrecoder P emb c * (eigenSubsetPrecoder P emb c)ᴴ) i j =
      ∑ k ∈ Finset.univ.map emb, ((c ^ 2 : Real) : Complex) * (U i k * star (U j k)) := by
    refine Eq.trans ?_ (Finset.sum_map Finset.univ emb _).symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ((c : Complex) * U i (emb r)) * star ((c : Complex) * U j (emb r)) = _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hcollapse : ∀ x : Fin N_T,
      (∑ y : Fin N_T, U i y * if y = x then (d y : Complex) else 0) = U i x * (d x : Complex) :=
    fun x ↦ by rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy])
      (fun hx ↦ (hx (Finset.mem_univ x)).elim)]; simp
  have hterm : ∀ x : Fin N_T, (U i x * (d x : Complex)) * star (U j x) =
      if x ∈ Finset.univ.map emb then ((c ^ 2 : Real) : Complex) * (U i x * star (U j x))
      else 0 := fun x ↦ by dsimp only [d]; split_ifs <;> [ (push_cast; ring); simp ]
  rw [hL]; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Function.comp_apply, hcollapse, hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

private lemma precoderCov_add_eigenSubsetPrecoder_eq {N_T K m : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (emb : Fin m ↪ Fin N_T) (c : Real) :
    let hH := (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
    let U : Matrix (Fin N_T) (Fin N_T) Complex := hH.eigenvectorUnitary
    let ev : Fin N_T → Real := fun k ↦
      hH.eigenvalues k + if k ∈ Finset.univ.map emb then c ^ 2 else 0
    P * Pᴴ + eigenSubsetPrecoder P emb c * (eigenSubsetPrecoder P emb c)ᴴ =
      U * Matrix.diagonal (Complex.ofReal ∘ ev) * Uᴴ := by
  intro hH U ev
  have hPA := eigenSubsetPrecoder_mul_conjTranspose P emb c
  dsimp only at hPA
  rw [spectral_eq_conj_diagonal hH, hPA, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  exact congrArg (fun M ↦ U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun k ↦ by simp [ev]))

private lemma zeroEigIndexSet_subset_map {N_T K m : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (emb : Fin m ↪ Fin N_T)
    (hmem : ∀ r, emb r ∈ zeroEigIndexSet P) (hm : N_T - P.rank ≤ m) :
    zeroEigIndexSet P ⊆ Finset.univ.map emb := by
  have hsub : Finset.univ.map emb ⊆ zeroEigIndexSet P := by
    intro k hk; obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hk; exact hmem r
  have hcard : (zeroEigIndexSet P).card ≤ (Finset.univ.map emb).card := by
    rw [card_zeroEigIndexSet P, Finset.card_map, Finset.card_univ, Fintype.card_fin]; exact hm
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm.subset

private lemma posDef_precoderCov_add_eigenSubsetPrecoder {N_T K m : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (emb : Fin m ↪ Fin N_T) {c : Real} (hc : c ≠ 0)
    (hcover : zeroEigIndexSet P ⊆ Finset.univ.map emb) :
    (P * Pᴴ + eigenSubsetPrecoder P emb c * (eigenSubsetPrecoder P emb c)ᴴ).PosDef := by
  let hPP := Matrix.posSemidef_self_mul_conjTranspose P
  let hH := hPP.isHermitian
  rw [precoderCov_add_eigenSubsetPrecoder_eq P emb c]
  have hdiag : (Matrix.diagonal (Complex.ofReal ∘ fun k ↦
      hH.eigenvalues k + if k ∈ Finset.univ.map emb then c ^ 2 else 0)).PosDef := by
    refine Matrix.PosDef.diagonal fun k ↦ ?_
    simp only [Function.comp_apply, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im, and_true]
    have hk_nonneg : 0 ≤ hH.eigenvalues k := hPP.eigenvalues_nonneg k
    by_cases hk : k ∈ Finset.univ.map emb
    · simp only [hk, ↓reduceIte]; exact add_pos_of_nonneg_of_pos hk_nonneg (sq_pos_of_ne_zero hc)
    · have hkne : hH.eigenvalues k ≠ 0 := by
        classical
        exact fun h ↦ (fun h' ↦ hk (hcover h')) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      simp only [hk, ↓reduceIte, add_zero]; exact lt_of_le_of_ne hk_nonneg (Ne.symm hkne)
  refine hdiag.mul_mul_conjTranspose_same fun x y hxy ↦ ?_
  have h1 := congrArg
    (fun v ↦ Matrix.vecMul v (hH.eigenvectorUnitary : Matrix (Fin N_T) (Fin N_T) Complex)ᴴ) hxy
  simpa [Matrix.vecMul_vecMul, unitary_mul_conjTranspose_self hH.eigenvectorUnitary] using h1

/-- Exact rank formula
`(augmentedPrecoder P (dofCompletionPrecoder P hK c)).rank = P.rank + (N_T - K)`
for any communication precoder `P` with `K ≤ N_T` and nonzero auxiliary scale `c ≠ 0`. -/
theorem dofCompletionPrecoder_rank_eq {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) {c : Real} (hc : c ≠ 0) :
    (augmentedPrecoder P (dofCompletionPrecoder P hK c)).rank = P.rank + (N_T - K) := by
  classical
  let hPP := Matrix.posSemidef_self_mul_conjTranspose P
  let hH := hPP.isHermitian
  let U : Matrix (Fin N_T) (Fin N_T) Complex := hH.eigenvectorUnitary
  let ev : Fin N_T → Real := fun k ↦
    hH.eigenvalues k + if k ∈ Finset.univ.map (zeroEigEmb P) then c ^ 2 else 0
  have hUdet : IsUnit U.det := IsUnit.of_mul_eq_one (b := (Uᴴ).det)
    (by rw [← Matrix.det_mul, unitary_mul_conjTranspose_self hH.eigenvectorUnitary, Matrix.det_one])
  have hrank_cov : (augmentedPrecoder P (dofCompletionPrecoder P hK c)).rank =
      (Matrix.diagonal (Complex.ofReal ∘ ev)).rank := by
    rw [← Matrix.rank_self_mul_conjTranspose, augmentedPrecoder_cov_eq, dofCompletionPrecoder,
      precoderCov_add_eigenSubsetPrecoder_eq P (zeroEigEmb P) c,
      Matrix.rank_mul_eq_left_of_isUnit_det Uᴴ _
        (by rw [Matrix.det_conjTranspose]; exact hUdet.star),
      Matrix.rank_mul_eq_right_of_isUnit_det U _ hUdet]
  rw [hrank_cov, Matrix.rank_diagonal]
  let S_img : Finset (Fin N_T) := Finset.univ.map (zeroEigEmb P)
  let S_nz : Finset (Fin N_T) := Finset.univ.filter fun k : Fin N_T ↦ hH.eigenvalues k ≠ 0
  have hdisj : Disjoint S_nz S_img := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hk2
    exact (Finset.mem_filter.mp hk1).2 (zeroEigEmb_spec P r).2
  have hunion :
      (Finset.univ.filter fun k : Fin N_T ↦ (Complex.ofReal ∘ ev) k ≠ 0) = S_nz ∪ S_img := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Function.comp_apply, Complex.ofReal_ne_zero]
    by_cases hk : k ∈ S_img
    · have hpos : 0 < ev k := add_pos_of_nonneg_of_pos (hPP.eigenvalues_nonneg k) (by
        simp only [S_img, hk, ↓reduceIte]; exact sq_pos_of_ne_zero hc)
      simp [S_img, hk, hpos.ne']
    · have hk' : ¬ ∃ a, zeroEigEmb P a = k := by simpa [S_img] using hk
      simp [S_img, S_nz, ev, hk, hk']
  rw [Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hdisj]
  have hcard1 : S_nz.card = P.rank := by
    rw [← Matrix.rank_self_mul_conjTranspose P, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simp [hcard1, S_img]

/-- Constructive DoF completion: when `P` has full column rank `K` (`K ≤ N_T`) and `0 < c`, the
explicit auxiliary precoder `dofCompletionPrecoder P hK c` yields a full-rank augmented precoder
and a strictly positive-definite transmit covariance matrix. -/
theorem dofCompletionPrecoder_rank_and_posDef {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) (hP : P.rank = K)
    {c : Real} (hc : 0 < c) :
    (augmentedPrecoder P (dofCompletionPrecoder P hK c)).rank = N_T ∧
      (P * Pᴴ + dofCompletionPrecoder P hK c * (dofCompletionPrecoder P hK c)ᴴ).PosDef := by
  have hrank : (augmentedPrecoder P (dofCompletionPrecoder P hK c)).rank = N_T := by
    rw [dofCompletionPrecoder_rank_eq P hK hc.ne', hP]; exact Nat.add_sub_cancel' hK
  exact ⟨hrank, posDef_precoderCov_add_eigenSubsetPrecoder P (zeroEigEmb P) hc.ne'
    (zeroEigIndexSet_subset_map P (zeroEigEmb P) (fun r ↦ (zeroEigEmb_spec P r).1)
      (by rw [hP]))⟩

/-- Existence of a DoF-completing auxiliary sensing precoder `P_A` of size `N_T × (N_T - K)` for
any rank-deficient full-column-rank communication precoder `P` (`P.rank = K`, `K ≤ N_T`),
achieving full rank `N_T` and strictly positive-definite covariance `P * Pᴴ + P_A * P_Aᴴ`. -/
theorem dofCompletion_rank_and_posDef {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) (hP : P.rank = K) :
    ∃ P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex,
      (augmentedPrecoder P P_A).rank = N_T ∧ (P * Pᴴ + P_A * P_Aᴴ).PosDef :=
  ⟨dofCompletionPrecoder P hK 1, dofCompletionPrecoder_rank_and_posDef P hK hP one_pos⟩

/-- General spectral DoF completion for an arbitrary communication precoder `P` without rank
restrictions: an auxiliary precoder of size `N_T × (N_T - P.rank)` completes `P` to full rank
`N_T` and strictly positive-definite covariance. -/
theorem dofCompletion_rank_and_posDef_of_arbitrary_rank {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    ∃ P_A : Matrix (Fin N_T) (Fin (N_T - P.rank)) Complex,
      (Matrix.fromCols P P_A).rank = N_T ∧ (P * Pᴴ + P_A * P_Aᴴ).PosDef := by
  let emb : Fin (N_T - P.rank) ↪ Fin N_T := (Fin.castLEEmb (card_zeroEigIndexSet P).ge).trans
    ((zeroEigIndexSet P).orderEmbOfFin rfl).toEmbedding
  let P_A := eigenSubsetPrecoder P emb 1
  have hpd := posDef_precoderCov_add_eigenSubsetPrecoder P emb one_ne_zero
    (zeroEigIndexSet_subset_map P emb
      (fun r ↦ Finset.orderEmbOfFin_mem (zeroEigIndexSet P) rfl _) le_rfl)
  refine ⟨P_A, ?_, hpd⟩
  rw [← Matrix.rank_self_mul_conjTranspose, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows, ← Matrix.mul_one (P * Pᴴ + P_A * P_Aᴴ),
    Matrix.rank_mul_eq_right_of_isUnit_det _ 1 ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
    Matrix.rank_one, Fintype.card_fin]

/-- Covariance achievability via DoF completion: if a target covariance matrix `R_target`
satisfies `(R_target - P * Pᴴ).PosSemidef`, then setting `P_A = CFC.sqrt (R_target - P * Pᴴ)`
satisfies `P * Pᴴ + P_A * P_Aᴴ = R_target`. -/
theorem dofCompletion_cov_achievability {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (R_target : Matrix (Fin N_T) (Fin N_T) Complex) (hR : (R_target - P * Pᴴ).PosSemidef) :
    ∃ P_A : Matrix (Fin N_T) (Fin N_T) Complex, P * Pᴴ + P_A * P_Aᴴ = R_target := by
  refine ⟨CFC.sqrt (R_target - P * Pᴴ), ?_⟩
  have hh : (CFC.sqrt (R_target - P * Pᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (R_target - P * Pᴴ))).isHermitian
  rw [hh.eq, CFC.sqrt_mul_sqrt_self (R_target - P * Pᴴ) hR.nonneg, add_sub_cancel]

end SpectralCompletion

/-! ### 3. Asymptotic Vanishing of the Sensing MSE Under Power Scaling -/

section AsymptoticMse

/-- Sensing mean-square error `N_R * Re(Tr((δ_S⁻² R_P̂ + R_{g_T}⁻¹)⁻¹))` under the augmented
transmit covariance matrix `R_P̂`. -/
@[expose] noncomputable def augmentedMse (N_R : Nat) {N_T : Nat}
    (R_Phat R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) : Real :=
  (N_R : Real) * Complex.re ((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_Phat + R_gT⁻¹)⁻¹.trace)

/-- Definitional expansion of `augmentedMse`. -/
theorem augmentedMse_def (N_R : Nat) {N_T : Nat}
    (R_Phat R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) :
    augmentedMse N_R R_Phat R_gT δ_S =
      (N_R : Real) * Complex.re ((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_Phat + R_gT⁻¹)⁻¹.trace) := rfl

private noncomputable def fullEigenColEquiv {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) : Fin N_T ≃ Fin N_T :=
  have hcard : ((Finset.univ.map (zeroEigEmb P))ᶜ).card = K := by
    simp only [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  let compEmb : Fin K ↪ Fin N_T := (Fin.castLEEmb (le_of_eq hcard.symm)).trans
    (((Finset.univ.map (zeroEigEmb P))ᶜ).orderEmbOfFin rfl).toEmbedding
  let f : Fin K ⊕ Fin (N_T - K) → Fin N_T := Sum.elim compEmb (zeroEigEmb P)
  have hdisj : ∀ k : Fin K, ∀ r : Fin (N_T - K), compEmb k ≠ zeroEigEmb P r := fun k r heq ↦
    (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (Finset.univ.map (zeroEigEmb P))ᶜ rfl
      (Fin.castLE (le_of_eq hcard.symm) k)))
      (heq ▸ Finset.mem_map_of_mem _ (Finset.mem_univ r))
  have hinj : Function.Injective f := by
    rintro (k | r) (k' | r') heq <;> first
    | exact congrArg Sum.inl (compEmb.injective heq)
    | exact False.elim (hdisj _ _ heq)
    | exact False.elim (hdisj _ _ heq.symm)
    | exact congrArg Sum.inr ((zeroEigEmb P).injective heq)
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hK))).symm.trans
    (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin]; exact Nat.add_sub_cancel' hK⟩))

/-- Unitary `N_T × N_T` eigenbasis matrix extending the `N_T - K` nullspace eigenmodes of `P * Pᴴ`
with the complementary `K` eigenmodes. -/
noncomputable def dofCompletionUnitaryBase {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) :
    Matrix (Fin N_T) (Fin N_T) Complex :=
  ((Matrix.posSemidef_self_mul_conjTranspose P).isHermitian.eigenvectorUnitary :
    Matrix (Fin N_T) (Fin N_T) Complex).submatrix id (fullEigenColEquiv P hK)

/-- Auxiliary sensing precoder family `P_A(t) = √t · B` of size `N_T × N_T` with scalar scale
`Real.sqrt t`. -/
noncomputable def dofCompletionPrecoderFamily {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) (t : Real) :
    Matrix (Fin N_T) (Fin N_T) Complex :=
  ((Real.sqrt t : Real) : Complex) • dofCompletionUnitaryBase P hK

private lemma dofCompletionUnitaryBase_mul_conjTranspose {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) :
    dofCompletionUnitaryBase P hK * (dofCompletionUnitaryBase P hK)ᴴ = 1 := by
  let hH := (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
  ext i j
  simp only [dofCompletionUnitaryBase, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq]
  rw [Equiv.sum_comp (fullEigenColEquiv P hK) (fun k ↦
    (hH.eigenvectorUnitary : Matrix (Fin N_T) (Fin N_T) Complex) i k *
      star ((hH.eigenvectorUnitary : Matrix (Fin N_T) (Fin N_T) Complex) j k))]
  simpa [Matrix.mul_apply] using
    congr_fun (congr_fun (unitary_mul_conjTranspose_self hH.eigenvectorUnitary) i) j

private lemma re_trace_inv_le_of_smul_one_le {n : Nat} {M : Matrix (Fin n) (Fin n) Complex}
    (hM : M.IsHermitian) {α : Real} (hα : 0 < α) (hle : ((α : Real) : Complex) • 1 ≤ M) :
    0 ≤ Complex.re (M⁻¹.trace) ∧ Complex.re (M⁻¹.trace) ≤ (n : Real) * α⁻¹ := by
  let U : Matrix (Fin n) (Fin n) Complex := hM.eigenvectorUnitary
  have heig_ge : ∀ i : Fin n, α ≤ hM.eigenvalues i := fun i ↦ by
    let v : Fin n → Complex := ⇑(hM.eigenvectorBasis i)
    have hquad := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    have hMv : M *ᵥ v = (hM.eigenvalues i : Complex) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis i
    have hvv : star v ⬝ᵥ v = 1 := by
      have h1 := (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) i i
      simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at h1
      rw [dotProduct_comm]; simpa [v, dotProduct] using h1
    have hsub : star v ⬝ᵥ ((M - ((α : Real) : Complex) • 1) *ᵥ v) =
        ((hM.eigenvalues i - α : Real) : Complex) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        Complex.ofReal_sub]
    rw [hsub, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im] at hquad; linarith
  have heig_pos : ∀ i : Fin n, 0 < hM.eigenvalues i := fun i ↦ lt_of_lt_of_le hα (heig_ge i)
  let Dinv : Matrix (Fin n) (Fin n) Complex :=
    Matrix.diagonal fun i ↦ ((hM.eigenvalues i)⁻¹ : Complex)
  have hUU1 : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hM.eigenvectorUnitary
  have hmul_one : M * (U * Dinv * Uᴴ) = 1 := by
    have hDD : Matrix.diagonal (Complex.ofReal ∘ hM.eigenvalues) * Dinv = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Dinv, (heig_pos i).ne', Matrix.one_apply_eq]
      · simp [Dinv, hij]
    conv_lhs => rw [spectral_eq_conj_diagonal hM]
    calc U * Matrix.diagonal (Complex.ofReal ∘ hM.eigenvalues) * Uᴴ * (U * Dinv * Uᴴ)
        = U * (Matrix.diagonal (Complex.ofReal ∘ hM.eigenvalues) * Dinv) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU1, Matrix.one_mul]
      _ = 1 := by rw [hDD, Matrix.mul_one, unitary_mul_conjTranspose_self hM.eigenvectorUnitary]
  have hre : Complex.re (M⁻¹.trace) = ∑ i : Fin n, (hM.eigenvalues i)⁻¹ := by
    rw [Matrix.inv_eq_right_inv hmul_one, Matrix.trace_mul_cycle, hUU1, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre]
  refine ⟨Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (heig_pos i).le, ?_⟩
  calc ∑ i : Fin n, (hM.eigenvalues i)⁻¹ ≤ ∑ _i : Fin n, α⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ inv_anti₀ hα (heig_ge i)
    _ = (n : Real) * α⁻¹ := by simp

private lemma tendsto_mse_zero_of_posDef_scale_nonneg {N_T K N_R : Nat} {M : Type*} [Fintype M]
    (P : Matrix (Fin N_T) (Fin K) Complex) (B : Matrix (Fin N_T) M Complex) (hB : (B * Bᴴ).PosDef)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hR : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0)
    (hNR : (0 : Real) ≤ N_R) :
    let P_A : Real → Matrix (Fin N_T) M Complex := fun t ↦ ((Real.sqrt t : Real) : Complex) • B
    Filter.Tendsto
      (fun t : Real ↦ (N_R : Real) * Complex.re
        ((((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ + P_A t * (P_A t)ᴴ) + R_gT⁻¹)⁻¹.trace))
      Filter.atTop (nhds 0) := by
  intro P_A
  obtain ⟨c, hc, hc_le⟩ : ∃ c : Real, 0 < c ∧ ((c : Real) : Complex) • 1 ≤ B * Bᴴ := by
    rcases Nat.eq_zero_or_pos N_T with rfl | hn
    · exact ⟨1, one_pos, by rw [Matrix.le_iff, Subsingleton.elim (B * Bᴴ - _) 0]; exact .zero⟩
    · have : Nonempty (Fin N_T) := ⟨⟨0, hn⟩⟩
      let hAH := hB.isHermitian
      obtain ⟨i₀, hi₀⟩ := Finite.exists_min hAH.eigenvalues
      refine ⟨hAH.eigenvalues i₀, hB.eigenvalues_pos i₀, ?_⟩
      let U : Matrix (Fin N_T) (Fin N_T) Complex := hAH.eigenvectorUnitary
      have hone : ((hAH.eigenvalues i₀ : Real) : Complex) •
          (1 : Matrix (Fin N_T) (Fin N_T) Complex) =
          U * Matrix.diagonal (Complex.ofReal ∘ fun _ : Fin N_T ↦ hAH.eigenvalues i₀) * Uᴴ := by
        have hdiag1 : Matrix.diagonal (Complex.ofReal ∘ fun _ : Fin N_T ↦ hAH.eigenvalues i₀) =
            ((hAH.eigenvalues i₀ : Real) : Complex) • 1 := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          unitary_mul_conjTranspose_self hAH.eigenvectorUnitary]
      have hdiff : B * Bᴴ - ((hAH.eigenvalues i₀ : Real) : Complex) • 1 =
          U * (Matrix.diagonal (Complex.ofReal ∘ hAH.eigenvalues) -
            Matrix.diagonal (Complex.ofReal ∘ fun _ : Fin N_T ↦ hAH.eigenvalues i₀)) * Uᴴ := by
        rw [congrArg₂ (· - ·) (spectral_eq_conj_diagonal hAH) hone]
        dsimp only [U]; simp only [Matrix.sub_mul, Matrix.mul_sub]
      rw [Matrix.le_iff, hdiff, Matrix.diagonal_sub]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun k ↦ ?_) _
      simp only [Function.comp_apply, ← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hi₀ k), rfl⟩
  let C : Real := (N_R : Real) * (N_T : Real) * δ_S ^ 2 * c⁻¹
  have hbounds : ∀ t : Real, 0 < t →
      0 ≤ (N_R : Real) * Complex.re
        ((((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ + P_A t * (P_A t)ᴴ) + R_gT⁻¹)⁻¹.trace) ∧
      (N_R : Real) * Complex.re
        ((((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ + P_A t * (P_A t)ᴴ) + R_gT⁻¹)⁻¹.trace) ≤
        C / t := fun t ht ↦ by
    have hα : 0 < t * (δ_S ^ 2)⁻¹ * c :=
      mul_pos (mul_pos ht (inv_pos.mpr (sq_pos_of_ne_zero hδ))) hc
    have hPA_eq : P_A t * (P_A t)ᴴ = (t : Complex) • (B * Bᴴ) := by
      simp only [P_A, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ht.le]
    have hle_M : (((t * (δ_S ^ 2)⁻¹ * c : Real) : Complex) • 1) ≤
        ((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ + P_A t * (P_A t)ᴴ) + R_gT⁻¹ := by
      rw [Matrix.le_iff]
      have h1 : (((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ)).PosSemidef := by
        refine (Matrix.posSemidef_self_mul_conjTranspose P).smul ?_
        rw [← Complex.ofReal_inv, Complex.nonneg_iff]; exact ⟨inv_nonneg.mpr (sq_nonneg δ_S), rfl⟩
      have h2 : (((t * (δ_S ^ 2)⁻¹ : Real) : Complex) •
          (B * Bᴴ - ((c : Real) : Complex) • 1)).PosSemidef := (Matrix.le_iff.mp hc_le).smul
        (Complex.nonneg_iff.mpr ⟨mul_nonneg ht.le (inv_nonneg.mpr (sq_nonneg δ_S)), rfl⟩)
      have hdiff : ((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ + P_A t * (P_A t)ᴴ) + R_gT⁻¹ -
          (((t * (δ_S ^ 2)⁻¹ * c : Real) : Complex) • 1) =
          ((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ) +
            (((t * (δ_S ^ 2)⁻¹ : Real) : Complex) • (B * Bᴴ - ((c : Real) : Complex) • 1)) +
            R_gT⁻¹ := by
        rw [hPA_eq, smul_add, smul_smul, smul_sub, smul_smul]
        simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul]
        rw [show (t * (δ_S ^ 2)⁻¹ : Real) = (δ_S ^ 2)⁻¹ * t from mul_comm _ _]; abel
      rw [hdiff]; exact (h1.add h2).add hR.inv.posSemidef
    have hinv := re_trace_inv_le_of_smul_one_le (Matrix.nonneg_iff_posSemidef.mp
      ((Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul
        (Complex.nonneg_iff.mpr ⟨hα.le, rfl⟩))).trans hle_M)).isHermitian hα hle_M
    refine ⟨mul_nonneg hNR hinv.1, (mul_le_mul_of_nonneg_left hinv.2 hNR).trans_eq ?_⟩
    simp only [C]; field_simp [ht.ne', hδ, hc.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop Filter.tendsto_id)
    (Filter.eventually_gt_atTop (0 : Real) |>.mono fun t ht ↦ (hbounds t ht).1)
    (Filter.eventually_gt_atTop (0 : Real) |>.mono fun t ht ↦ (hbounds t ht).2)

/-- General asymptotic MSE convergence to `0`: for any fixed communication precoder `P`, any
matrix `B : Matrix (Fin N_T) M Complex` with `(B * Bᴴ).PosDef`, positive-definite `R_gT`,
and nonzero `δ_S`, scaling `P_A(t) = √t · B` drives the sensing MSE to `0` as `t → Filter.atTop`. -/
theorem tendsto_mse_zero_of_posDef_scale {N_T K N_R : Nat} {M : Type*} [Fintype M]
    (P : Matrix (Fin N_T) (Fin K) Complex) (B : Matrix (Fin N_T) M Complex) (hB : (B * Bᴴ).PosDef)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hR : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    let P_A : Real → Matrix (Fin N_T) M Complex := fun t ↦ ((Real.sqrt t : Real) : Complex) • B
    Filter.Tendsto
      (fun t : Real ↦ (N_R : Real) * Complex.re
        ((((δ_S ^ 2 : Real)⁻¹ : Complex) • (P * Pᴴ + P_A t * (P_A t)ᴴ) + R_gT⁻¹)⁻¹.trace))
      Filter.atTop (nhds 0) :=
  tendsto_mse_zero_of_posDef_scale_nonneg P B hB hR hδ (Nat.cast_nonneg N_R)

/-- Asymptotic convergence of the augmented sensing MSE to the global lower bound `0`: for any
fixed communication precoder `P` with `K ≤ N_T`, positive-definite target transmit covariance
`R_gT`, nonzero sensing noise `δ_S`, and `0 < N_R`, scaling the DoF-completing auxiliary precoder
family `P_A(t) = dofCompletionPrecoderFamily P hK t` by `Real.sqrt t` drives the sensing MSE to
`0` as `t → Filter.atTop`. -/
theorem tendsto_dofCompletion_mse_zero {N_T K N_R : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hR : R_gT.PosDef)
    {δ_S : Real} (hδ : δ_S ≠ 0) (hNR : 0 < N_R) :
    Filter.Tendsto
      (fun t : Real ↦ (N_R : Real) * Complex.re
        ((((δ_S ^ 2 : Real)⁻¹ : Complex) •
          (P * Pᴴ +
            dofCompletionPrecoderFamily P hK t * (dofCompletionPrecoderFamily P hK t)ᴴ) +
          R_gT⁻¹)⁻¹.trace))
      Filter.atTop (nhds 0) := by
  have hB : (dofCompletionUnitaryBase P hK * (dofCompletionUnitaryBase P hK)ᴴ).PosDef := by
    rw [dofCompletionUnitaryBase_mul_conjTranspose P hK]; exact Matrix.PosDef.one
  exact tendsto_mse_zero_of_posDef_scale_nonneg P (dofCompletionUnitaryBase P hK) hB hR hδ
    (Nat.cast_pos.mpr hNR).le

/-- Asymptotic MSE convergence to `0` when scaling the full-rank augmented precoder
`augmentedPrecoder P (dofCompletionPrecoder P hK 1)` by `Real.sqrt t` for `P.rank = K`. -/
theorem tendsto_augmentedPrecoder_mse_zero {N_T K N_R : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (hK : K ≤ N_T) (hP : P.rank = K)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hR : R_gT.PosDef)
    {δ_S : Real} (hδ : δ_S ≠ 0) :
    let Phat : Matrix (Fin N_T) (Fin K ⊕ Fin (N_T - K)) Complex :=
      augmentedPrecoder P (dofCompletionPrecoder P hK 1)
    let Phat_t : Real → Matrix (Fin N_T) (Fin K ⊕ Fin (N_T - K)) Complex :=
      fun t ↦ ((Real.sqrt t : Real) : Complex) • Phat
    Filter.Tendsto
      (fun t : Real ↦ (N_R : Real) * Complex.re
        ((((δ_S ^ 2 : Real)⁻¹ : Complex) • (Phat_t t * (Phat_t t)ᴴ) + R_gT⁻¹)⁻¹.trace))
      Filter.atTop (nhds 0) := by
  intro Phat Phat_t
  have hPhat_pd : (Phat * Phatᴴ).PosDef := by
    rw [augmentedPrecoder_cov_eq]; exact (dofCompletionPrecoder_rank_and_posDef P hK hP one_pos).2
  simpa [Phat_t] using tendsto_mse_zero_of_posDef_scale
    (0 : Matrix (Fin N_T) (Fin 0) Complex) Phat hPhat_pd hR hδ (N_R := N_R)

end AsymptoticMse

end Papers.arxiv_2203_06409

end
