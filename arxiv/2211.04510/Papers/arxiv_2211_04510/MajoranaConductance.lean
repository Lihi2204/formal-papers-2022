module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.EntanglementConductance
import Papers.arxiv_2211_04510.SectorInvariance

/-!
# Majorana Fermions, Spectrum Doubling, and Chiral Central Charge (Sections 2.1 & 3.2)

Formalizes Majorana fermion operators and CAR (Eq. 2.6), Majorana spectrum doubling
$P_{\mathrm{Maj}} = W \mathrm{diag}(P, I - P^{\mathsf{T}}) W^*$, Majorana quadratic Lie
algebra homomorphism, Fidkowski's entanglement Hamiltonian (Eq. 3.10), and the chiral central
charge commutator formula (Eqs. 3.8–3.11).
-/

public section

noncomputable section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2211_04510

/-! ### Majorana fermions, spectrum doubling, and chiral central charge (Section 3.2) -/

/-- Majorana fermion operators $\chi_{j, 1} = \frac{1}{\sqrt{2}}(c_j + c_j^\dagger)$ and
$\chi_{j, 2} = \frac{-i}{\sqrt{2}}(c_j - c_j^\dagger)$ indexed by `ι ⊕ ι` (Eq. 2.6). -/
def majoranaOp {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι ⊕ ι) :
    QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
  match a with
  | Sum.inl j =>
    (1 / (Real.sqrt 2 : ℂ)) •
      (QuantumInformation.fermionAnnihilate j + QuantumInformation.fermionCreate j)
  | Sum.inr j =>
    (-Complex.I / (Real.sqrt 2 : ℂ)) •
      (QuantumInformation.fermionAnnihilate j - QuantumInformation.fermionCreate j)

theorem majoranaOp_inl {ι : Type*} [Fintype ι] [LinearOrder ι] (j : ι) :
    majoranaOp (Sum.inl j) =
      (1 / (Real.sqrt 2 : ℂ)) •
        (QuantumInformation.fermionAnnihilate j + QuantumInformation.fermionCreate j) := by
  rw [majoranaOp]

theorem majoranaOp_inr {ι : Type*} [Fintype ι] [LinearOrder ι] (j : ι) :
    majoranaOp (Sum.inr j) =
      (-Complex.I / (Real.sqrt 2 : ℂ)) •
        (QuantumInformation.fermionAnnihilate j - QuantumInformation.fermionCreate j) := by
  rw [majoranaOp]

/-- Majorana canonical anticommutation relations (Eq. 2.6): $\{\chi_a, \chi_b\} = \delta_{ab} I$. -/
theorem majorana_car_anticomm {ι : Type*} [Fintype ι] [LinearOrder ι] (a b : ι ⊕ ι) :
    majoranaOp a ∘ₗ majoranaOp b + majoranaOp b ∘ₗ majoranaOp a =
      if a = b then LinearMap.id else 0 := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hanticomm_pm : ∀ j k : ι,
      (QuantumInformation.fermionAnnihilate j + QuantumInformation.fermionCreate j) ∘ₗ
          (QuantumInformation.fermionAnnihilate k + QuantumInformation.fermionCreate k) +
        (QuantumInformation.fermionAnnihilate k + QuantumInformation.fermionCreate k) ∘ₗ
          (QuantumInformation.fermionAnnihilate j + QuantumInformation.fermionCreate j) =
      if j = k then (2 : ℂ) • LinearMap.id else 0 := by
    intro j k
    refine LinearMap.ext fun x ↦ ?_
    have haa := LinearMap.congr_fun (QuantumInformation.fermionAnnihilate_anticomm j k) x
    have hcc := LinearMap.congr_fun (QuantumInformation.fermionCreate_anticomm j k) x
    have hca1 := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm k j) x
    have hca2 := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm j k) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      map_add] at haa hcc hca1 hca2 ⊢
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true, LinearMap.id_apply, LinearMap.smul_apply] at hca1 ⊢
      calc
        _ = (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate j x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate j x) +
              QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate j x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate j x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate j x)) := by
              abel
        _ = (2 : ℂ) • x := by rw [haa, hcc, hca1, zero_add, zero_add, two_smul]
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ite_false, LinearMap.zero_apply] at hca1 hca2 ⊢
      calc
        _ = (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate k x) +
              QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionAnnihilate j x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate k x) +
              QuantumInformation.fermionCreate k (QuantumInformation.fermionCreate j x)) +
            (QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate k x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x) +
              QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionCreate j x)) := by
              abel
        _ = 0 := by rw [haa, hcc, hca1, hca2]; abel
  have hanticomm_mm : ∀ j k : ι,
      (QuantumInformation.fermionAnnihilate j - QuantumInformation.fermionCreate j) ∘ₗ
          (QuantumInformation.fermionAnnihilate k - QuantumInformation.fermionCreate k) +
        (QuantumInformation.fermionAnnihilate k - QuantumInformation.fermionCreate k) ∘ₗ
          (QuantumInformation.fermionAnnihilate j - QuantumInformation.fermionCreate j) =
      if j = k then (-2 : ℂ) • LinearMap.id else 0 := by
    intro j k
    refine LinearMap.ext fun x ↦ ?_
    have haa := LinearMap.congr_fun (QuantumInformation.fermionAnnihilate_anticomm j k) x
    have hcc := LinearMap.congr_fun (QuantumInformation.fermionCreate_anticomm j k) x
    have hca1 := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm k j) x
    have hca2 := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm j k) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_sub] at haa hcc hca1 hca2 ⊢
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true, LinearMap.id_apply, LinearMap.smul_apply] at hca1 ⊢
      calc
        _ = (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate j x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate j x) +
              QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate j x)) -
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate j x)) -
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate j x)) := by
              abel
        _ = (-2 : ℂ) • x := by
          rw [haa, hcc, hca1]
          calc
            0 + 0 - x - x = -(x + x) := by abel
            _ = -((2 : ℂ) • x) := by rw [← two_smul ℂ x]
            _ = (-2 : ℂ) • x := (neg_smul (2 : ℂ) x).symm
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ite_false, LinearMap.zero_apply] at hca1 hca2 ⊢
      calc
        _ = (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate k x) +
              QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionAnnihilate j x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate k x) +
              QuantumInformation.fermionCreate k (QuantumInformation.fermionCreate j x)) -
            (QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate k x)) -
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x) +
              QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionCreate j x)) := by
              abel
        _ = 0 := by rw [haa, hcc, hca1, hca2]; abel
  have hanticomm_cross : ∀ j k : ι,
      (QuantumInformation.fermionAnnihilate j + QuantumInformation.fermionCreate j) ∘ₗ
          (QuantumInformation.fermionAnnihilate k - QuantumInformation.fermionCreate k) +
        (QuantumInformation.fermionAnnihilate k - QuantumInformation.fermionCreate k) ∘ₗ
          (QuantumInformation.fermionAnnihilate j + QuantumInformation.fermionCreate j) = 0 := by
    intro j k
    refine LinearMap.ext fun x ↦ ?_
    have haa := LinearMap.congr_fun (QuantumInformation.fermionAnnihilate_anticomm j k) x
    have hcc := LinearMap.congr_fun (QuantumInformation.fermionCreate_anticomm j k) x
    have hca1 := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm k j) x
    have hca2 := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm j k) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_add, map_sub] at haa hcc hca1 hca2 ⊢
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true, LinearMap.id_apply] at hca1
      calc
        _ = (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate j x)) -
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate j x) +
              QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate j x)) := by abel
        _ = 0 := by rw [haa, hcc, sub_zero]
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ite_false] at hca1 hca2
      calc
        _ = (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate k x) +
              QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionAnnihilate j x)) -
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate k x) +
              QuantumInformation.fermionCreate k (QuantumInformation.fermionCreate j x)) -
            (QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate j x) +
              QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate k x)) +
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x) +
              QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionCreate j x)) := by
              abel
        _ = 0 := by rw [haa, hcc, hca1, hca2]; abel
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      simp only [majoranaOp_inl, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        ← smul_add, hanticomm_pm, Sum.inl.injEq]
      split_ifs with hjk
      · rw [smul_smul]
        have hc : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
          calc
            (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2
              = (1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) * 2 := by ring
            _ = (1 / 2) * 2 := by rw [hsqrt2]
            _ = 1 := by norm_num
        rw [hc, one_smul]
      · simp
    | inr k =>
      simp only [majoranaOp_inl, majoranaOp_inr, LinearMap.smul_comp, LinearMap.comp_smul,
        smul_smul, reduceCtorEq, ite_false]
      have hcomm_c : (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) =
          (-Complex.I / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) := mul_comm _ _
      rw [hcomm_c, ← smul_add, hanticomm_cross, smul_zero]
  | inr j =>
    cases b with
    | inl k =>
      simp only [majoranaOp_inl, majoranaOp_inr, LinearMap.smul_comp, LinearMap.comp_smul,
        smul_smul, reduceCtorEq, ite_false]
      have hcomm_c : (-Complex.I / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
          (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) := mul_comm _ _
      rw [hcomm_c, ← smul_add, add_comm, hanticomm_cross, smul_zero]
    | inr k =>
      simp only [majoranaOp_inr, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        ← smul_add, hanticomm_mm, Sum.inr.injEq]
      split_ifs with hjk
      · rw [smul_smul]
        have hc : (-Complex.I / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) * (-2) =
            1 := by
          calc
            (-Complex.I / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) * (-2)
              = (-(Complex.I * Complex.I) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) * 2 := by ring
            _ = (-(-1) / 2) * 2 := by rw [Complex.I_mul_I, hsqrt2]
            _ = 1 := by norm_num
        rw [hc, one_smul]
      · simp

/-- Majorana operators are self-adjoint: $\chi_a^\dagger = \chi_a$. -/
@[simp]
theorem adjoint_majoranaOp {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι ⊕ ι) :
    LinearMap.adjoint (majoranaOp a) = majoranaOp a := by
  cases a with
  | inl j =>
    rw [majoranaOp_inl, map_smulₛₗ, map_add, QuantumInformation.adjoint_fermionAnnihilate,
      QuantumInformation.adjoint_fermionCreate, add_comm]
    congr 1
    simp
  | inr j =>
    rw [majoranaOp_inr, map_smulₛₗ, map_sub, QuantumInformation.adjoint_fermionAnnihilate,
      QuantumInformation.adjoint_fermionCreate]
    have hc : (starRingEnd ℂ) (-Complex.I / (Real.sqrt 2 : ℂ)) =
        -(-Complex.I / (Real.sqrt 2 : ℂ)) := by
      simp
      ring
    rw [hc, neg_smul, ← smul_neg, neg_sub]

/-- Unitary basis change $W = \frac{1}{\sqrt{2}}\begin{pmatrix} I & I \\ -i I & i I \end{pmatrix}$
between complex Nambu and Majorana modes (Section 2.1, line 351). -/
def majoranaUnitary (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks
    ((1 / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))
    ((1 / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))
    ((-Complex.I / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))
    ((Complex.I / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))

theorem majoranaUnitary_def (ι : Type*) [DecidableEq ι] :
    majoranaUnitary ι = Matrix.fromBlocks
      ((1 / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))
      ((1 / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))
      ((-Complex.I / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ))
      ((Complex.I / (Real.sqrt 2 : ℂ)) • (1 : Matrix ι ι ℂ)) := by
  rw [majoranaUnitary]

theorem majoranaUnitary_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι] :
    majoranaUnitary ι * star (majoranaUnitary ι) = 1 := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hc1 : (1 / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) +
      (1 / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) = 1 := by
    have hs : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by simp [hsqrt]
    rw [hs]
    calc
      (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
          (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))
        = 2 * (1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) := by ring
      _ = 1 := by rw [hsqrt2]; norm_num
  have hc2 : (1 / (Real.sqrt 2 : ℂ)) * star (-Complex.I / (Real.sqrt 2 : ℂ)) +
      (1 / (Real.sqrt 2 : ℂ)) * star (Complex.I / (Real.sqrt 2 : ℂ)) = 0 := by
    have hs1 : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
      simp [hsqrt]
    have hs2 : star (Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I / (Real.sqrt 2 : ℂ) := by
      simp [hsqrt]
    rw [hs1, hs2]; ring
  have hc3 : (-Complex.I / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) +
      (Complex.I / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) = 0 := by
    have hs : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by simp [hsqrt]
    rw [hs]; ring
  have hc4 : (-Complex.I / (Real.sqrt 2 : ℂ)) * star (-Complex.I / (Real.sqrt 2 : ℂ)) +
      (Complex.I / (Real.sqrt 2 : ℂ)) * star (Complex.I / (Real.sqrt 2 : ℂ)) = 1 := by
    have hs1 : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
      simp [hsqrt]
    have hs2 : star (Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I / (Real.sqrt 2 : ℂ) := by
      simp [hsqrt]
    rw [hs1, hs2]
    calc
      (-Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) +
          (Complex.I / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ))
        = 2 * (-(Complex.I * Complex.I) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) := by ring
      _ = 1 := by rw [Complex.I_mul_I, hsqrt2]; norm_num
  rw [majoranaUnitary_def, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm,
    mul_one, ← add_smul, hc1, hc2, hc3, hc4, one_smul, zero_smul]

/-- Doubled Majorana spectral projector
$P_{\mathrm{Maj}} = W \mathrm{diag}(P, I - P^{\mathsf{T}}) W^*$
for a charge-conserving single-particle projector $P$ (Section 2.1, line 351). -/
def majoranaDoubleMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  majoranaUnitary ι * Matrix.fromBlocks P 0 0 (1 - Pᵀ) * star (majoranaUnitary ι)

theorem majoranaDoubleMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    majoranaDoubleMatrix P =
      majoranaUnitary ι * Matrix.fromBlocks P 0 0 (1 - Pᵀ) * star (majoranaUnitary ι) := by
  rw [majoranaDoubleMatrix]

theorem majoranaDoubleMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) :
    majoranaDoubleMatrix P * majoranaDoubleMatrix P = majoranaDoubleMatrix P := by
  have hPT : (1 - Pᵀ) * (1 - Pᵀ) = 1 - Pᵀ := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, ← Matrix.transpose_mul, hP]
    abel
  have hstarW : star (majoranaUnitary ι) * majoranaUnitary ι = 1 :=
    mul_eq_one_comm.mp majoranaUnitary_mul_star
  rw [majoranaDoubleMatrix_def]
  calc
    (majoranaUnitary ι * Matrix.fromBlocks P 0 0 (1 - Pᵀ) * star (majoranaUnitary ι)) *
      (majoranaUnitary ι * Matrix.fromBlocks P 0 0 (1 - Pᵀ) * star (majoranaUnitary ι))
      = majoranaUnitary ι * Matrix.fromBlocks P 0 0 (1 - Pᵀ) *
          (star (majoranaUnitary ι) * majoranaUnitary ι) *
          Matrix.fromBlocks P 0 0 (1 - Pᵀ) * star (majoranaUnitary ι) := by
        simp only [Matrix.mul_assoc]
    _ = majoranaUnitary ι *
          (Matrix.fromBlocks P 0 0 (1 - Pᵀ) * Matrix.fromBlocks P 0 0 (1 - Pᵀ)) *
          star (majoranaUnitary ι) := by
        rw [hstarW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = majoranaUnitary ι * Matrix.fromBlocks P 0 0 (1 - Pᵀ) * star (majoranaUnitary ι) := by
        rw [Matrix.fromBlocks_multiply]; simp [hP, hPT]

theorem majoranaDoubleMatrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) :
    (majoranaDoubleMatrix P).IsHermitian := by
  have hPT : (1 - Pᵀ).IsHermitian := by
    ext j k
    have hPkj : starRingEnd ℂ (P j k) = P k j :=
      congrArg (fun M : Matrix ι ι ℂ ↦ M k j) hHerm.eq
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, hPkj]
    · have hkj : k ≠ j := Ne.symm hjk
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, hjk, hkj, hPkj]
  rw [majoranaDoubleMatrix_def, Matrix.IsHermitian, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hHerm.eq, hPT.eq,
    Matrix.mul_assoc]

/-- Majorana particle-hole symmetry $I - P_{\mathrm{Maj}} = P_{\mathrm{Maj}}^{\mathsf{T}}$
(Eq. 2.6: $\langle\psi|\chi_a\chi_b|\psi\rangle = P_{ba} = \delta_{ab} - P_{ab}$). -/
theorem majoranaDoubleMatrix_particleHole {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) :
    1 - majoranaDoubleMatrix P = (majoranaDoubleMatrix P)ᵀ := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hs0 : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by simp [hsqrt]
  have hs1 : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
    simp [hsqrt]
  have hs2 : star (Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I / (Real.sqrt 2 : ℂ) := by
    simp [hsqrt]
  have hhalf : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    calc
      (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))
        = 1 / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
      _ = 1 / 2 := by rw [hsqrt2]
  have hExplicit : majoranaDoubleMatrix P =
      Matrix.fromBlocks
        (((1 : ℂ) / 2) • (1 + P - Pᵀ))
        ((-Complex.I / 2) • (1 - P - Pᵀ))
        ((Complex.I / 2) • (1 - P - Pᵀ))
        (((1 : ℂ) / 2) • (1 + P - Pᵀ)) := by
    rw [majoranaDoubleMatrix_def, majoranaUnitary_def, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs0, hs1, hs2,
      smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, mul_zero, add_zero, zero_add]
    congr 1 <;>
    · ext j k
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
        smul_eq_mul]
      have h12 : (1 / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) =
          Complex.I / 2 := by
        calc
          (1 / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ))
            = Complex.I * ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
          _ = Complex.I / 2 := by rw [hhalf]; ring
      have h12n : (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) =
          -Complex.I / 2 := by
        calc
          (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ))
            = -Complex.I * ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
          _ = -Complex.I / 2 := by rw [hhalf]; ring
      have h21 : (-Complex.I / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
          -Complex.I / 2 := by
        rw [mul_comm]; exact h12n
      have h21p : (Complex.I / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
          Complex.I / 2 := by
        rw [mul_comm]; exact h12
      have h22 : (-Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) =
          1 / 2 := by
        calc
          (-Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ))
            = -(Complex.I * Complex.I) *
                ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
          _ = 1 / 2 := by rw [Complex.I_mul_I, hhalf]; ring
      have h22' : (Complex.I / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) =
          1 / 2 := by
        rw [mul_comm]; exact h22
      try rw [hhalf]
      try rw [h12]
      try rw [h12n]
      try rw [h21]
      try rw [h21p]
      try rw [h22]
      try rw [h22']
      ring
  rw [hExplicit]
  ext a b
  rcases a with j | j <;> rcases b with k | k <;> by_cases hjk : j = k
  · subst hjk; simp; ring
  · simp [hjk, Ne.symm hjk]; ring
  · subst hjk; simp; ring
  · simp [hjk, Ne.symm hjk]; ring
  · subst hjk; simp; ring
  · simp [hjk, Ne.symm hjk]; ring
  · subst hjk; simp; ring
  · simp [hjk, Ne.symm hjk]; ring

/-- Majorana quadratic operator $K(M) = \frac{i}{2}\sum_{a,b} M_{ab} \chi_a \chi_b$
for a skew-symmetric matrix $M^{\mathsf{T}} = -M$ (Eqs. 2.6, 3.10). -/
def majoranaQuadOp {ι : Type*} [Fintype ι] [LinearOrder ι] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
  (Complex.I / 2) • ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, M a b • (majoranaOp a ∘ₗ majoranaOp b)

theorem majoranaQuadOp_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    majoranaQuadOp M =
      (Complex.I / 2) • ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, M a b • (majoranaOp a ∘ₗ majoranaOp b) := by
  rw [majoranaQuadOp]

private theorem majorana_quad_basis_comm {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a b c d : ι ⊕ ι) :
    (majoranaOp a ∘ₗ majoranaOp b) ∘ₗ (majoranaOp c ∘ₗ majoranaOp d) -
      (majoranaOp c ∘ₗ majoranaOp d) ∘ₗ (majoranaOp a ∘ₗ majoranaOp b) =
    (if b = c then majoranaOp a ∘ₗ majoranaOp d else 0) -
      (if a = c then majoranaOp b ∘ₗ majoranaOp d else 0) +
      (if b = d then majoranaOp c ∘ₗ majoranaOp a else 0) -
      (if a = d then majoranaOp c ∘ₗ majoranaOp b else 0) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
  have h1 : majoranaOp b (majoranaOp c (majoranaOp d x)) =
      (if b = c then majoranaOp d x else 0) -
        majoranaOp c (majoranaOp b (majoranaOp d x)) := by
    have hcar := LinearMap.congr_fun (majorana_car_anticomm b c) (majoranaOp d x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have h1' := eq_sub_of_add_eq hcar
    split_ifs at h1' ⊢ <;> simpa using h1'
  have h2 : majoranaOp a (majoranaOp c (majoranaOp b (majoranaOp d x))) =
      (if a = c then majoranaOp b (majoranaOp d x) else 0) -
        majoranaOp c (majoranaOp a (majoranaOp b (majoranaOp d x))) := by
    have hcar := LinearMap.congr_fun (majorana_car_anticomm a c) (majoranaOp b (majoranaOp d x))
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have h2' := eq_sub_of_add_eq hcar
    split_ifs at h2' ⊢ <;> simpa using h2'
  have h3 : majoranaOp d (majoranaOp b x) =
      (if b = d then x else 0) - majoranaOp b (majoranaOp d x) := by
    have hcar := LinearMap.congr_fun (majorana_car_anticomm d b) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have h3' := eq_sub_of_add_eq hcar
    by_cases hbd : b = d
    · subst hbd; simpa using h3'
    · have hdb : d ≠ b := Ne.symm hbd
      simpa [hbd, hdb] using h3'
  have h4 : majoranaOp d (majoranaOp a (majoranaOp b x)) =
      (if a = d then majoranaOp b x else 0) -
        majoranaOp a (majoranaOp d (majoranaOp b x)) := by
    have hcar := LinearMap.congr_fun (majorana_car_anticomm d a) (majoranaOp b x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have h4' := eq_sub_of_add_eq hcar
    by_cases had : a = d
    · subst had; simpa using h4'
    · have hda : d ≠ a := Ne.symm had
      simpa [had, hda] using h4'
  rw [h1, map_sub, h2, h4, map_sub, h3, map_sub]
  split_ifs <;> simp <;> abel

/-- Exact Lie algebra homomorphism $[-i K(A), -i K(B)] = -i K([A, B])$ for Majorana
quadratic operators when $A^{\mathsf{T}} = -A$ (in particular for skew-symmetric $A, B$;
Section 3.2, line 606). -/
theorem majoranaQuadOp_comm {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hA : Aᵀ = -A) :
    ((-Complex.I) • majoranaQuadOp A) ∘ₗ ((-Complex.I) • majoranaQuadOp B) -
      ((-Complex.I) • majoranaQuadOp B) ∘ₗ ((-Complex.I) • majoranaQuadOp A) =
      (-Complex.I) • majoranaQuadOp (A * B - B * A) := by
  have hcoeff : (-Complex.I) * (Complex.I / 2) = (1 / 2 : ℂ) := by
    calc
      (-Complex.I) * (Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = 1 / 2 := by rw [Complex.I_mul_I]; norm_num
  have hA_anti : ∀ x y, A y x = -A x y := fun x y ↦ by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ ↦ M x y) hA
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ →
      QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
    fun M ↦ ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, M a b • (majoranaOp a ∘ₗ majoranaOp b)
  have hK : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      (-Complex.I) • majoranaQuadOp M = ((1 : ℂ) / 2) • S M := fun M ↦ by
    rw [majoranaQuadOp_def, smul_smul, hcoeff]
  rw [hK A, hK B, hK (A * B - B * A)]
  refine LinearMap.ext fun x ↦ ?_
  have hq : ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = (1 : ℂ) / 4 := by norm_num
  have hquart : ((1 : ℂ) / 4) * 2 = (1 : ℂ) / 2 := by norm_num
  have hL :
      ((((1 : ℂ) / 2) • S A) ∘ₗ (((1 : ℂ) / 2) • S B) -
        (((1 : ℂ) / 2) • S B) ∘ₗ (((1 : ℂ) / 2) • S A)) x =
      ((1 : ℂ) / 4) • (S A (S B x) - S B (S A x)) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      smul_smul, hq, smul_sub]
  have hR : (((1 : ℂ) / 2) • S (A * B - B * A)) x =
      ((1 : ℂ) / 4) • ((2 : ℂ) • S (A * B - B * A) x) := by
    simp only [LinearMap.smul_apply, smul_smul, hquart]
  rw [hL, hR]
  congr 1
  dsimp only [S]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  have hterm : ∀ a b c d : ι ⊕ ι,
      (A a b * B c d) •
        (majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) -
         majoranaOp c (majoranaOp d (majoranaOp a (majoranaOp b x)))) =
      (if b = c then (A a b * B b d) • majoranaOp a (majoranaOp d x) else 0) +
      (if a = c then (A b a * B a d) • majoranaOp b (majoranaOp d x) else 0) -
      (if b = d then (B c b * A b a) • majoranaOp c (majoranaOp a x) else 0) -
      (if a = d then (B c a * A a b) • majoranaOp c (majoranaOp b x) else 0) := by
    intro a b c d
    have hc := LinearMap.congr_fun (majorana_quad_basis_comm a b c d) x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply,
      apply_ite (fun f :
        QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι ↦ f x)] at hc
    rw [hc, smul_sub, smul_add, smul_sub]
    have hbc_c : b = c → A a b * B b d = A a b * B c d := fun h ↦ by subst h; rfl
    have hac_c : a = c → A b a * B a d = -(A a b * B c d) := fun h ↦ by
      subst h; rw [hA_anti]; ring
    have hbd_c : b = d → B c b * A b a = -(A a b * B c d) := fun h ↦ by
      subst h; rw [hA_anti]; ring
    have had_c : a = d → B c a * A a b = A a b * B c d := fun h ↦ by
      subst h; ring
    have t1 : (A a b * B c d) • (if b = c then majoranaOp a (majoranaOp d x) else 0) =
        if b = c then (A a b * B b d) • majoranaOp a (majoranaOp d x) else 0 := by
      split_ifs with hbc
      · rw [hbc_c hbc]
      · simp
    have t2 : -((A a b * B c d) • (if a = c then majoranaOp b (majoranaOp d x) else 0)) =
        if a = c then (A b a * B a d) • majoranaOp b (majoranaOp d x) else 0 := by
      split_ifs with hac
      · rw [hac_c hac, neg_smul]
      · simp
    have t3 : (A a b * B c d) • (if b = d then majoranaOp c (majoranaOp a x) else 0) =
        -(if b = d then (B c b * A b a) • majoranaOp c (majoranaOp a x) else 0) := by
      split_ifs with hbd
      · rw [hbd_c hbd, neg_smul, neg_neg]
      · simp
    have t4 : (A a b * B c d) • (if a = d then majoranaOp c (majoranaOp b x) else 0) =
        if a = d then (B c a * A a b) • majoranaOp c (majoranaOp b x) else 0 := by
      split_ifs with had
      · rw [had_c had]
      · simp
    rw [t1, t3, t4, sub_eq_add_neg ((if b = c then (A a b * B b d) •
        majoranaOp a (majoranaOp d x) else 0)), t2]
    abel
  have hswap :
      (∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι,
        (B c d * A a b) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x)))) =
      ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
        (A a b * B c d) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) := by
    calc
      (∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι,
          (B c d * A a b) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))))
        = ∑ c : ι ⊕ ι, ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ b : ι ⊕ ι,
            (B c d * A a b) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ b : ι ⊕ ι,
            (B c d * A a b) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) :=
          Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ d : ι ⊕ ι,
            (B c d * A a b) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
            (B c d * A a b) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
            (A a b * B c d) • majoranaOp a (majoranaOp b (majoranaOp c (majoranaOp d x))) := by
          simp_rw [mul_comm]
  rw [hswap]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, hterm, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have ht1 :
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
        if b = c then (A a b * B b d) • majoranaOp a (majoranaOp d x) else 0) =
      ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (A * B) a d • majoranaOp a (majoranaOp d x) := by
    calc
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
          if b = c then (A a b * B b d) • majoranaOp a (majoranaOp d x) else 0)
        = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ c : ι ⊕ ι,
            if b = c then (A a b * B b d) • majoranaOp a (majoranaOp d x) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ d : ι ⊕ ι,
            (A a b * B b d) • majoranaOp a (majoranaOp d x) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ b : ι ⊕ ι,
            (A a b * B b d) • majoranaOp a (majoranaOp d x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (A * B) a d • majoranaOp a (majoranaOp d x) := by
          simp_rw [← Finset.sum_smul, Matrix.mul_apply]
  have ht2 :
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
        if a = c then (A b a * B a d) • majoranaOp b (majoranaOp d x) else 0) =
      ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (A * B) a d • majoranaOp a (majoranaOp d x) := by
    calc
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ d : ι ⊕ ι,
          if a = c then (A b a * B a d) • majoranaOp b (majoranaOp d x) else 0)
        = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ c : ι ⊕ ι,
            if a = c then (A b a * B a d) • majoranaOp b (majoranaOp d x) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ d : ι ⊕ ι,
            (A b a * B a d) • majoranaOp b (majoranaOp d x) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = ∑ b : ι ⊕ ι, ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι,
            (A b a * B a d) • majoranaOp b (majoranaOp d x) := Finset.sum_comm
      _ = ∑ b : ι ⊕ ι, ∑ d : ι ⊕ ι, ∑ a : ι ⊕ ι,
            (A b a * B a d) • majoranaOp b (majoranaOp d x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (A * B) a d • majoranaOp a (majoranaOp d x) := by
          simp_rw [← Finset.sum_smul, Matrix.mul_apply]
  have ht3 :
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι,
        (B c b * A b a) • majoranaOp c (majoranaOp a x)) =
      ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (B * A) a d • majoranaOp a (majoranaOp d x) := by
    calc
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι,
          (B c b * A b a) • majoranaOp c (majoranaOp a x))
        = ∑ a : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ b : ι ⊕ ι,
            (B c b * A b a) • majoranaOp c (majoranaOp a x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : ι ⊕ ι, ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι,
            (B c b * A b a) • majoranaOp c (majoranaOp a x) := Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (B * A) a d • majoranaOp a (majoranaOp d x) := by
          simp_rw [← Finset.sum_smul, Matrix.mul_apply]
  have ht4 :
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι,
        (B c a * A a b) • majoranaOp c (majoranaOp b x)) =
      ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (B * A) a d • majoranaOp a (majoranaOp d x) := by
    calc
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι,
          (B c a * A a b) • majoranaOp c (majoranaOp b x))
        = ∑ b : ι ⊕ ι, ∑ a : ι ⊕ ι, ∑ c : ι ⊕ ι,
            (B c a * A a b) • majoranaOp c (majoranaOp b x) := Finset.sum_comm
      _ = ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, ∑ a : ι ⊕ ι,
            (B c a * A a b) • majoranaOp c (majoranaOp b x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ a : ι ⊕ ι,
            (B c a * A a b) • majoranaOp c (majoranaOp b x) := Finset.sum_comm
      _ = ∑ a : ι ⊕ ι, ∑ d : ι ⊕ ι, (B * A) a d • majoranaOp a (majoranaOp d x) := by
          simp_rw [← Finset.sum_smul, Matrix.mul_apply]
  rw [ht1, ht2, ht3, ht4]
  simp only [Matrix.sub_apply, two_mul, mul_sub, add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- Fidkowski's Majorana subregion entanglement kernel
$k_\Omega = -i \ln((I_\Omega - P_\Omega)/P_\Omega)$ skew-symmetrized (Eq. 3.10). -/
def fidkowskiKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (ι ⊕ ι)) [DecidablePred (· ∈ Ω)] (P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hP : P.IsHermitian) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  ((1 : ℂ) / 2) • ((-Complex.I) • peschelKernel Ω P hP - ((-Complex.I) • peschelKernel Ω P hP)ᵀ)

theorem fidkowskiKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (ι ⊕ ι)) [DecidablePred (· ∈ Ω)] (P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hP : P.IsHermitian) :
    fidkowskiKernel Ω P hP =
      ((1 : ℂ) / 2) • ((-Complex.I) • peschelKernel Ω P hP -
        ((-Complex.I) • peschelKernel Ω P hP)ᵀ) := by
  rw [fidkowskiKernel]

theorem fidkowskiKernel_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (ι ⊕ ι)) [DecidablePred (· ∈ Ω)] (P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hP : P.IsHermitian) :
    (fidkowskiKernel Ω P hP)ᵀ = -fidkowskiKernel Ω P hP := by
  rw [fidkowskiKernel_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
    ← smul_neg, neg_sub]

/-- Reduction of the Majorana modular commutator expectation value to the single-particle
trace formula (Eq. 3.11):
$\frac{3i}{\pi}\langle\psi|[K_{AB}, K_{BC}]|\psi\rangle =
\frac{3i}{2\pi}\mathrm{Tr}(P_{ABC}[i k_{AB}, i k_{BC}])$. -/
theorem thermalHall_majorana_commutator {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    {A B C : Set (ι ⊕ ι)}
    [DecidablePred (· ∈ A ∪ B)] [DecidablePred (· ∈ B ∪ C)] [DecidablePred (· ∈ A ∪ B ∪ C)]
    {k_AB k_BC : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (hkAB_skew : k_ABᵀ = -k_AB)
    (hsuppAB_L : (1 - spatialDiag (A ∪ B)) * (Complex.I • k_AB) = 0)
    (hsuppAB_R : (Complex.I • k_AB) * (1 - spatialDiag (A ∪ B)) = 0)
    (hsuppBC_L : (1 - spatialDiag (B ∪ C)) * (Complex.I • k_BC) = 0)
    (hsuppBC_R : (Complex.I • k_BC) * (1 - spatialDiag (B ∪ C)) = 0)
    (ψ : QuantumInformation.FermionicFock ι)
    (hcorr : ∀ a b : ι ⊕ ι, ⟪ψ, majoranaOp a (majoranaOp b ψ)⟫_ℂ = P b a) :
    let K_AB := majoranaQuadOp k_AB
    let K_BC := majoranaQuadOp k_BC
    let L_AB := Complex.I • k_AB
    let L_BC := Complex.I • k_BC
    let P_ABC := spatialDiag (A ∪ B ∪ C) * P * spatialDiag (A ∪ B ∪ C)
    (3 * Complex.I / Real.pi) * ⟪ψ, (K_AB ∘ₗ K_BC - K_BC ∘ₗ K_AB) ψ⟫_ℂ =
      (3 * Complex.I / (2 * Real.pi)) * (P_ABC * (L_AB * L_BC - L_BC * L_AB)).trace := by
  intro K_AB K_BC L_AB L_BC P_ABC
  have hlie := majoranaQuadOp_comm (B := k_BC) hkAB_skew
  have hcomm_K : K_AB ∘ₗ K_BC - K_BC ∘ₗ K_AB =
      Complex.I • majoranaQuadOp (k_AB * k_BC - k_BC * k_AB) := by
    have h1 := hlie
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul] at h1
    have h2I : (-Complex.I) * (-Complex.I) = -1 := by
      calc
        (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    rw [h2I] at h1
    simp_rw [neg_one_smul] at h1
    have h2 : -(majoranaQuadOp k_AB ∘ₗ majoranaQuadOp k_BC -
        majoranaQuadOp k_BC ∘ₗ majoranaQuadOp k_AB) =
        -(Complex.I • majoranaQuadOp (k_AB * k_BC - k_BC * k_AB)) := by
      calc
        -(majoranaQuadOp k_AB ∘ₗ majoranaQuadOp k_BC -
            majoranaQuadOp k_BC ∘ₗ majoranaQuadOp k_AB)
          = -(majoranaQuadOp k_AB ∘ₗ majoranaQuadOp k_BC) -
              -(majoranaQuadOp k_BC ∘ₗ majoranaQuadOp k_AB) := by abel
        _ = (-Complex.I) • majoranaQuadOp (k_AB * k_BC - k_BC * k_AB) := h1
        _ = -(Complex.I • majoranaQuadOp (k_AB * k_BC - k_BC * k_AB)) :=
            neg_smul Complex.I (majoranaQuadOp (k_AB * k_BC - k_BC * k_AB))
    dsimp only [K_AB, K_BC]
    exact neg_inj.mp h2
  have hL_comm : k_AB * k_BC - k_BC * k_AB = -(L_AB * L_BC - L_BC * L_AB) := by
    simp only [L_AB, L_BC, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add]
    abel
  have hcomm_L : K_AB ∘ₗ K_BC - K_BC ∘ₗ K_AB =
      ((1 : ℂ) / 2) • ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι,
        (L_AB * L_BC - L_BC * L_AB) a b • (majoranaOp a ∘ₗ majoranaOp b) := by
    rw [hcomm_K, majoranaQuadOp_def, hL_comm, smul_smul]
    have hc : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
      calc
        Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
        _ = -(1 / 2) := by rw [Complex.I_mul_I]; norm_num
    rw [hc]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.neg_apply,
      neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg]
  have hLAB_L : spatialDiag (A ∪ B ∪ C) * L_AB = L_AB := by
    have h1 : spatialDiag (A ∪ B) * L_AB = L_AB := support_left_eq hsuppAB_L
    calc
      spatialDiag (A ∪ B ∪ C) * L_AB
        = spatialDiag (A ∪ B ∪ C) * (spatialDiag (A ∪ B) * L_AB) := by rw [h1]
      _ = (spatialDiag (A ∪ B ∪ C) * spatialDiag (A ∪ B)) * L_AB := (Matrix.mul_assoc _ _ _).symm
      _ = spatialDiag (A ∪ B) * L_AB := by
          rw [spatialDiag_mul_of_subset_right Set.subset_union_left]
      _ = L_AB := h1
  have hLAB_R : L_AB * spatialDiag (A ∪ B ∪ C) = L_AB := by
    have h1 : L_AB * spatialDiag (A ∪ B) = L_AB := support_right_eq hsuppAB_R
    calc
      L_AB * spatialDiag (A ∪ B ∪ C)
        = (L_AB * spatialDiag (A ∪ B)) * spatialDiag (A ∪ B ∪ C) := by rw [h1]
      _ = L_AB * (spatialDiag (A ∪ B) * spatialDiag (A ∪ B ∪ C)) := Matrix.mul_assoc _ _ _
      _ = L_AB * spatialDiag (A ∪ B) := by
          rw [spatialDiag_mul_of_subset_left Set.subset_union_left]
      _ = L_AB := h1
  have hBC_sub : B ∪ C ⊆ A ∪ B ∪ C := fun x hx ↦ hx.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
  have hLBC_L : spatialDiag (A ∪ B ∪ C) * L_BC = L_BC := by
    have h1 : spatialDiag (B ∪ C) * L_BC = L_BC := support_left_eq hsuppBC_L
    calc
      spatialDiag (A ∪ B ∪ C) * L_BC
        = spatialDiag (A ∪ B ∪ C) * (spatialDiag (B ∪ C) * L_BC) := by rw [h1]
      _ = (spatialDiag (A ∪ B ∪ C) * spatialDiag (B ∪ C)) * L_BC := (Matrix.mul_assoc _ _ _).symm
      _ = spatialDiag (B ∪ C) * L_BC := by
          rw [spatialDiag_mul_of_subset_right hBC_sub]
      _ = L_BC := h1
  have hLBC_R : L_BC * spatialDiag (A ∪ B ∪ C) = L_BC := by
    have h1 : L_BC * spatialDiag (B ∪ C) = L_BC := support_right_eq hsuppBC_R
    calc
      L_BC * spatialDiag (A ∪ B ∪ C)
        = (L_BC * spatialDiag (B ∪ C)) * spatialDiag (A ∪ B ∪ C) := by rw [h1]
      _ = L_BC * (spatialDiag (B ∪ C) * spatialDiag (A ∪ B ∪ C)) := Matrix.mul_assoc _ _ _
      _ = L_BC * spatialDiag (B ∪ C) := by
          rw [spatialDiag_mul_of_subset_left hBC_sub]
      _ = L_BC := h1
  have htr : ((L_AB * L_BC - L_BC * L_AB) * P).trace =
      (P_ABC * (L_AB * L_BC - L_BC * L_AB)).trace := by
    dsimp only [P_ABC]
    set D := spatialDiag (A ∪ B ∪ C)
    set X := L_AB * L_BC - L_BC * L_AB
    have hmid1 : D * (L_AB * L_BC) * D = L_AB * L_BC := by
      calc
        D * (L_AB * L_BC) * D = (D * L_AB) * (L_BC * D) := by simp only [Matrix.mul_assoc]
        _ = L_AB * L_BC := by rw [hLAB_L, hLBC_R]
    have hmid2 : D * (L_BC * L_AB) * D = L_BC * L_AB := by
      calc
        D * (L_BC * L_AB) * D = (D * L_BC) * (L_AB * D) := by simp only [Matrix.mul_assoc]
        _ = L_BC * L_AB := by rw [hLBC_L, hLAB_R]
    have hmid : D * X * D = X := by
      dsimp only [X]
      rw [mul_sub, sub_mul, hmid1, hmid2]
    calc
      (X * P).trace = (P * X).trace := Matrix.trace_mul_comm _ _
      _ = (P * (D * X * D)).trace := by rw [hmid]
      _ = ((P * D) * (X * D)).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * D) * (P * D)).trace := Matrix.trace_mul_comm _ _
      _ = (X * (D * P * D)).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * P * D) * X).trace := Matrix.trace_mul_comm _ _
  rw [hcomm_L, LinearMap.smul_apply, inner_smul_right]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sum, inner_smul_right, hcorr]
  have hsum_tr : (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, (L_AB * L_BC - L_BC * L_AB) a b * P b a) =
      ((L_AB * L_BC - L_BC * L_AB) * P).trace := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hsum_tr, htr]
  ring

end Papers.arxiv_2211_04510
