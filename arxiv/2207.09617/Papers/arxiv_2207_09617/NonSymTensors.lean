module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. B. M. Shariff, "On the Smallest
   Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors",
   arXiv:2207.09617 (v1), https://arxiv.org/abs/2207.09617. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09617.Defs

/-!
# Isotropic Functions of Non-Symmetric and Skew-Symmetric Tensors

Formalization of Section 4 of Shariff (`arXiv:2207.09617v1`): spectral invariant counts and
representation theorems for scalar-, vector-, and tensor-valued isotropic functions depending on
non-symmetric tensors $\mathbf{H}_t$, symmetric tensors $\mathbf{A}_r$, and vectors $\mathbf{a}_s$
over $\mathbb{E}^3$, skew-symmetric specializations, SVD representations, explicit expansions of
Boehler's and Smith's generators, and counterexamples to equation (522).

## Main declarations

- Section 4.1 (`main.tex:440-491`): `card_nonsym_spectral_invariants`, `card_upperTri3`,
  `HasNonsymPProperty`, `scalar_nonsym_isotropic_rep`, `scalar_nonsym_eq_of_same_invariants`,
  `card_skew_spectral_invariants`, `skewTensor_eq_three_basis`, `HasSkewPProperty`,
  `scalar_skew_isotropic_rep`, `boehler_tr_skew_sq`, `boehler_tr_sym_skew_sq`,
  `boehler_a_sym_skew_comm_b`, `isSymTensor_mul_transpose_self`, `isSymTensor_transpose_mul_self`,
  `HasNonsymN0PProperty`, `scalar_nonsym_N0_rep`.
- Section 4.2 (`main.tex:492-503`): `vector_nonsym_isotropic_iff`, `vector_nonsym_N0_rep`,
  `smith_skew_vec_mul`, `smith_skew_sq_vec_mul`, `smith_sym_skew_comm_vec`.
- Section 4.3 (`main.tex:504-543`): `tensor_nonsym_isotropic_iff`, `tensor_nonsym_N0_rep`,
  `symTensor_eq_six_basis`, `skewTensor_isotropic_rep`, `svdLeftBasis`, `svdRightBasis`,
  `tensorCompLR`, `fullSVD_eq_sum_dyad`, `tensor_eq_sum_tensorCompLR`, `card_nonsym_svd_invariants`,
  `tensor_nonsym_svd_rep`, `smith_sym_skew_comm`, `smith_skew_sym_skew`,
  `erratum_svd_invariant_list_incomplete`, `erratum_svd_sym_tensor_non_symmetric_comp`.
-/

public section

namespace Papers.arxiv_2207_09617

open scoped Matrix RealInnerProductSpace

/-! ### Canonical Basis, Orthogonal Frame Alignment, and Component Algebra -/

private noncomputable def stdBasis3 : OrthonormalBasis (Fin 3) ℝ Vec3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private lemma stdBasis3_apply_ofLp (i j : Fin 3) :
    (stdBasis3 i).ofLp j = if j = i then 1 else 0 := by
  simp [stdBasis3, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private noncomputable def orthToStdFrame (v : OrthonormalBasis (Fin 3) ℝ Vec3) : Orth3 :=
  ⟨Matrix.of fun i j ↦ (v i).ofLp j, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    have horth := (orthonormal_iff_ite.1 v.orthonormal) k i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
    simpa only [star_trivial, eq_comm] using horth⟩

private lemma orthActVec_orthToStdFrame (v : OrthonormalBasis (Fin 3) ℝ Vec3) (k : Fin 3) :
    orthActVec (orthToStdFrame v) (v k) = stdBasis3 k := by
  ext i; rw [orthActVec_ofLp, stdBasis3_apply_ofLp, Matrix.mulVec, dotProduct]
  have horth := (orthonormal_iff_ite.1 v.orthonormal) k i
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
  simpa only [orthToStdFrame, Matrix.of_apply, star_trivial, eq_comm] using horth

private lemma orthActBasis_orthToStdFrame (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    orthActBasis (orthToStdFrame v) v = stdBasis3 := by
  apply OrthonormalBasis.repr_injective; ext x i
  simp [OrthonormalBasis.repr_apply_apply, orthActVec_orthToStdFrame]

private lemma orthActVec_sum {ι : Type*} (Q : Orth3) (s : Finset ι) (f : ι → Vec3) :
    orthActVec Q (∑ i ∈ s, f i) = ∑ i ∈ s, orthActVec Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [orthActVec_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orthActVec_add, ih]

private lemma orthActTensor_sum {ι : Type*} (Q : Orth3) (s : Finset ι) (f : ι → Tensor3) :
    orthActTensor Q (∑ i ∈ s, f i) = ∑ i ∈ s, orthActTensor Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orthActTensor_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orthActTensor_add, ih]

private lemma orthActTensor_orthToStdFrame (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) :
    orthActTensor (orthToStdFrame v) B =
      ∑ i : Fin 3, ∑ j : Fin 3, tensorComp v B i j • dyad (stdBasis3 i) (stdBasis3 j) := by
  conv_lhs => rw [tensor_eq_sum_tensorComp v B]
  simp only [orthActTensor_sum, orthActTensor_smul, orthActTensor_dyad, orthActVec_orthToStdFrame]

private lemma orthActVec_orthToStdFrame_vec (v : OrthonormalBasis (Fin 3) ℝ Vec3) (a : Vec3) :
    orthActVec (orthToStdFrame v) a = ∑ i : Fin 3, vecComp v a i • stdBasis3 i := by
  conv_lhs => rw [vec_eq_sum_vecComp v a]
  simp only [orthActVec_sum, orthActVec_smul, orthActVec_orthToStdFrame]

private lemma orthActTensor_orthToStdFrame_eigen {A : Tensor3}
    {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ} (hv : IsEigenframe A v lam) :
    orthActTensor (orthToStdFrame v) A =
      ∑ i : Fin 3, lam i • dyad (stdBasis3 i) (stdBasis3 i) := by
  conv_lhs => rw [hv.spectral_decomp]
  simp only [orthActTensor_sum, orthActTensor_smul, orthActTensor_dyad, orthActVec_orthToStdFrame]

private lemma tensorComp_mul (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A B : Tensor3) (i k : Fin 3) :
    tensorComp v (A * B) i k = ∑ j : Fin 3, tensorComp v A i j * tensorComp v B j k := by
  rw [tensorComp_def]; conv_lhs => rw [tensor_eq_sum_tensorComp v B]
  have horth := orthonormal_iff_ite.1 v.orthonormal
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dyad_mulVec, horth, ite_smul, one_smul, zero_smul, apply_ite (A *ᵥ ·),
    apply_ite (WithLp.toLp 2), apply_ite (⟪v i, ·⟫), Matrix.mulVec_zero, WithLp.toLp_zero,
    inner_zero_right, WithLp.toLp_sum, WithLp.toLp_smul, inner_sum, inner_smul_right,
    tensorComp_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma tensorComp_comm (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A W : Tensor3) (p q : Fin 3) :
    tensorComp v (A * W - W * A) p q =
      ∑ m : Fin 3, (tensorComp v A p m * tensorComp v W m q -
        tensorComp v W p m * tensorComp v A m q) := by
  rw [tensorComp_def, Matrix.sub_mulVec, WithLp.toLp_sub, inner_sub_right, ← tensorComp_def,
    ← tensorComp_def, tensorComp_mul v A W p q, tensorComp_mul v W A p q, ← Finset.sum_sub_distrib]

private lemma mulVec_eq_sum_tensorComp_vecComp (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (B : Tensor3) (a : Vec3) :
    WithLp.toLp 2 (B *ᵥ a.ofLp) =
      ∑ i : Fin 3, (∑ j : Fin 3, tensorComp v B i j * vecComp v a j) • v i := by
  rw [vec_eq_sum_vecComp v (WithLp.toLp 2 (B *ᵥ a.ofLp))]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_
  rw [vecComp_def, real_inner_comm]; conv_lhs => rw [vec_eq_sum_vecComp v a]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    WithLp.toLp_sum, WithLp.toLp_smul, inner_sum, inner_smul_right, tensorComp_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma inner_mulVec_eq_sum (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (a b : Vec3) (B : Tensor3) :
    ⟪a, WithLp.toLp 2 (B *ᵥ b.ofLp)⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3, vecComp v a i * tensorComp v B i j * vecComp v b j := by
  rw [mulVec_eq_sum_tensorComp_vecComp v B b, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [vecComp_def, vecComp_def]; ring

private lemma trace_mul_eq_sum_tensorComp (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A B : Tensor3) :
    (A * B).trace = ∑ i : Fin 3, ∑ j : Fin 3, tensorComp v A i j * tensorComp v B j i := by
  have hQ' := (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 (orthToStdFrame v).2
  have htr : (A * B).trace =
      (orthActTensor (orthToStdFrame v) A * orthActTensor (orthToStdFrame v) B).trace := by
    simp only [orthActTensor_def, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (orthToStdFrame v).1, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (orthToStdFrame v).1ᵀ, hQ', Matrix.one_mul,
      Matrix.mul_assoc B, hQ', Matrix.mul_one]
  rw [htr, orthActTensor_orthToStdFrame, orthActTensor_orthToStdFrame]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    dyad_apply, stdBasis3_apply_ofLp, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private noncomputable def symFromUpper (c : {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) : Tensor3 :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩) •
      dyad (stdBasis3 i) (stdBasis3 j)

private noncomputable def tensorFromStd {M : ℕ} (Hc : Fin M → Fin 3 → Fin 3 → ℝ) (t : Fin M) :
    Tensor3 := ∑ i : Fin 3, ∑ j : Fin 3, Hc t i j • dyad (stdBasis3 i) (stdBasis3 j)

private noncomputable def symTupleFromStd {N : ℕ} (lam : Fin 3 → ℝ)
    (Ac : Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) (r : Fin N) : Tensor3 :=
  if hr : r.1 = 0 then ∑ i : Fin 3, lam i • dyad (stdBasis3 i) (stdBasis3 i)
  else symFromUpper (Ac ⟨r.1 - 1, by omega⟩)

private noncomputable def vecFromStd {P : ℕ} (ac : Fin P → Fin 3 → ℝ) (s : Fin P) : Vec3 :=
  ∑ i : Fin 3, ac s i • stdBasis3 i

private lemma symFromUpper_tensorComp {B : Tensor3} (hB : IsSymTensor B)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    symFromUpper (fun p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2} ↦ tensorComp v B p.1.1 p.1.2) =
      orthActTensor (orthToStdFrame v) B := by
  rw [symFromUpper, orthActTensor_orthToStdFrame]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h <;> [rfl; rw [tensorComp_symm hB]]

private lemma orthActTensor_mul_transpose_self (Q : Orth3) (H₀ : Tensor3) :
    orthActTensor Q H₀ * (orthActTensor Q H₀)ᵀ = orthActTensor Q (H₀ * H₀ᵀ) := by
  have hQ : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
  simp only [orthActTensor_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.1ᵀ, hQ, Matrix.one_mul]

private lemma trace_orthActTensor (Q : Orth3) (A : Tensor3) :
    (orthActTensor Q A).trace = A.trace := by
  have hQ' := (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
  simp only [orthActTensor_def, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Q.1, Matrix.mul_assoc, hQ', Matrix.mul_one]

private lemma sum_eigenvalues_eq_trace {A : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A v lam) : ∑ i : Fin 3, lam i = A.trace := by
  have htr_dyad : ∀ i : Fin 3, (dyad (v i) (v i)).trace = 1 := fun i ↦ by
    have horth := v.orthonormal.1 i
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, one_pow,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
    simpa [Matrix.trace, dyad_apply, star_trivial, mul_comm] using horth
  conv_rhs => rw [hv.spectral_decomp]
  simp [Matrix.trace_sum, Matrix.trace_smul, htr_dyad]

private noncomputable def skewFromUpper (c : {p : Fin 3 × Fin 3 // p.1 < p.2} → ℝ) : Tensor3 :=
  c ⟨(0, 1), by decide⟩ • (dyad (stdBasis3 0) (stdBasis3 1) - dyad (stdBasis3 1) (stdBasis3 0)) +
    c ⟨(0, 2), by decide⟩ • (dyad (stdBasis3 0) (stdBasis3 2) - dyad (stdBasis3 2) (stdBasis3 0)) +
    c ⟨(1, 2), by decide⟩ • (dyad (stdBasis3 1) (stdBasis3 2) - dyad (stdBasis3 2) (stdBasis3 1))

private lemma isSymTensor_symFromUpper (c : {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) :
    IsSymTensor (symFromUpper c) := by
  rw [isSymTensor_iff_transpose, symFromUpper, Matrix.transpose_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.transpose_smul, dyad_transpose]
  split_ifs with h1 h2 h2
  · have hij := le_antisymm h1 h2; subst hij; rfl
  · rfl
  · rfl
  · exact absurd (le_trans (le_of_not_ge h1) (le_of_not_ge h2)) (by omega)

private lemma isSymTensor_symTupleFromStd {N : ℕ} (lam : Fin 3 → ℝ)
    (Ac : Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) (r : Fin N) :
    IsSymTensor (symTupleFromStd lam Ac r) := by
  dsimp only [symTupleFromStd]; split_ifs
  · rw [isSymTensor_iff_transpose, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, dyad_transpose]
  · exact isSymTensor_symFromUpper _

private lemma isSymTensor_of_eigenframe {A₀ : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A₀ v lam) : IsSymTensor A₀ := by
  rw [hv.spectral_decomp, isSymTensor_iff_transpose, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, dyad_transpose]

private lemma orthAct_tuples_to_std {M N P : ℕ} (hN : 1 ≤ N) (H : Fin M → Tensor3)
    {A : Fin N → Tensor3} (hA : ∀ r : Fin N, IsSymTensor (A r)) (a : Fin P → Vec3)
    {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ}
    (hv : IsEigenframe (A ⟨0, hN⟩) v lam) :
    (fun t ↦ orthActTensor (orthToStdFrame v) (H t)) =
        tensorFromStd (fun t i j ↦ tensorComp v (H t) i j) ∧
      (fun r ↦ orthActTensor (orthToStdFrame v) (A r)) =
        symTupleFromStd lam (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2) ∧
      (fun s ↦ orthActVec (orthToStdFrame v) (a s)) =
        vecFromStd (fun s i ↦ vecComp v (a s) i) := by
  refine ⟨funext fun t ↦ orthActTensor_orthToStdFrame v (H t), ?_,
    funext fun s ↦ orthActVec_orthToStdFrame_vec v (a s)⟩
  ext r : 1; dsimp only [symTupleFromStd]; by_cases hr : r.1 = 0
  · have hr0 : r = ⟨0, hN⟩ := Fin.ext hr; subst hr0
    simp only [↓reduceDIte]; exact orthActTensor_orthToStdFrame_eigen hv
  · simp only [hr, ↓reduceDIte]
    have hr' : (⟨(r.1 - 1) + 1, by omega⟩ : Fin N) = r := Fin.ext (by dsimp; omega)
    rw [← symFromUpper_tensorComp (hA r) v]; congr 1; ext p : 1; rw [hr']

/-! ### Section 4.1: Scalar-Valued Isotropic Functions of Non-Symmetric Tensors -/

/-- Exact count $3 + 9M + 6(N - 1) + 3P = 3P + 9M + 6N - 3$ of spectral invariants
(`main.tex:452-453`). -/
theorem card_nonsym_spectral_invariants {M N P : ℕ} (hN : 1 ≤ N) :
    3 + 9 * M + 6 * (N - 1) + 3 * P = 3 * P + 9 * M + 6 * N - 3 := by omega

/-- The upper-triangular index set $\{(i, j) \in \{1,2,3\}^2 \mid i \le j\}$ has cardinality $6$. -/
theorem card_upperTri3 : Fintype.card {p : Fin 3 × Fin 3 // p.1 ≤ p.2} = 6 := by decide

/-- The non-symmetric $P$-property (`main.tex:445-452`): frame-independence of a spectral
representation function $\hat{W}(\lambda_i, H^{(t)}_{ij}, A^{(r)}_{ij}, a^{(s)}_i)$ across all
orthonormal eigenframes $(v, \lambda)$ of the reference symmetric tensor $\mathbf{A}_1$. -/
def HasNonsymPProperty {M K P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
      (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (A₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
    IsEigenframe A₀ v₁ lam₁ → IsEigenframe A₀ v₂ lam₂ →
    ∀ (H : Fin M → Tensor3) (B : Fin K → Tensor3) (a : Fin P → Vec3),
      (∀ r, IsSymTensor (B r)) →
  What lam₁ (fun t i j ↦ tensorComp v₁ (H t) i j)
    (fun r p ↦ tensorComp v₁ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₁ (a s) i) =
  What lam₂ (fun t i j ↦ tensorComp v₂ (H t) i j)
    (fun r p ↦ tensorComp v₂ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₂ (a s) i)

theorem hasNonsymPProperty_def {M K P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
      (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ) :
    HasNonsymPProperty What ↔
      ∀ (A₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
        IsEigenframe A₀ v₁ lam₁ → IsEigenframe A₀ v₂ lam₂ →
        ∀ (H : Fin M → Tensor3) (B : Fin K → Tensor3) (a : Fin P → Vec3),
          (∀ r, IsSymTensor (B r)) →
          What lam₁ (fun t i j ↦ tensorComp v₁ (H t) i j)
            (fun r p ↦ tensorComp v₁ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₁ (a s) i) =
          What lam₂ (fun t i j ↦ tensorComp v₂ (H t) i j)
            (fun r p ↦ tensorComp v₂ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₂ (a s) i) :=
  Iff.rfl

private lemma prep_P_tuple {N : ℕ} (hN : 1 ≤ N) (A₀ : Tensor3)
    {v₁ : OrthonormalBasis (Fin 3) ℝ Vec3} {lam₁ : Fin 3 → ℝ} (hv₁ : IsEigenframe A₀ v₁ lam₁)
    (B : Fin (N - 1) → Tensor3) (hB : ∀ r, IsSymTensor (B r)) :
    let A : Fin N → Tensor3 := fun r ↦ if hr : r.1 = 0 then A₀ else B ⟨r.1 - 1, by omega⟩
    (∀ r : Fin N, IsSymTensor (A r)) ∧ A ⟨0, hN⟩ = A₀ ∧
      ∀ (w : OrthonormalBasis (Fin 3) ℝ Vec3) (r : Fin (N - 1))
        (p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2}),
        tensorComp w (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2 = tensorComp w (B r) p.1.1 p.1.2 := by
  refine ⟨fun r ↦ ?_, by simp, fun w r p ↦ by simp⟩
  dsimp only; split_ifs <;> [exact isSymTensor_of_eigenframe hv₁; exact hB _]

/-- **Scalar isotropic representation ($M \ge 0, N \ge 1$, `main.tex:445-452`)**: a scalar-valued
function $W(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$ is isotropic on symmetric $\mathbf{A}_r$ if
and only if there exists a $P$-invariant function
$\hat{W}(\lambda_i, H^{(t)}_{ij}, A^{(r)}_{ij}, a^{(s)}_i)$ of the $3P + 9M + 6N - 3$ spectral
invariants relative to every eigenframe of $\mathbf{A}_1$. -/
theorem scalar_nonsym_isotropic_rep {M N P : ℕ} (hN : 1 ≤ N)
    (W : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → ℝ) :
    (∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      W (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = W H A a) ↔
      ∃ W_hat : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
        (Fin P → Fin 3 → ℝ) → ℝ, HasNonsymPProperty W_hat ∧
        ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
          (∀ r : Fin N, IsSymTensor (A r)) →
          ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
            IsEigenframe (A ⟨0, hN⟩) v lam →
            W H A a = W_hat lam (fun t i j ↦ tensorComp v (H t) i j)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) := by
  constructor
  · intro hW
    let W_hat : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ :=
      fun lam Hc Ac ac ↦ W (tensorFromStd Hc) (symTupleFromStd lam Ac) (vecFromStd ac)
    have hrep : ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
        (∀ r : Fin N, IsSymTensor (A r)) →
        ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
          IsEigenframe (A ⟨0, hN⟩) v lam →
          W H A a = W_hat lam (fun t i j ↦ tensorComp v (H t) i j)
            (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
            (fun s i ↦ vecComp v (a s) i) := by
      intro H A a hA v lam hv; obtain ⟨hH, hA', ha⟩ := orthAct_tuples_to_std hN H hA a hv
      rw [← hW (orthToStdFrame v) H A a hA, hH, hA', ha]
    refine ⟨W_hat, fun A₀ v₁ v₂ lam₁ lam₂ hv₁ hv₂ H B a hB ↦ ?_, hrep⟩
    obtain ⟨hA_sym, h0, hB_eq⟩ := prep_P_tuple hN A₀ hv₁ B hB
    have h1 := hrep H _ a hA_sym (h0 ▸ hv₁); have h2 := hrep H _ a hA_sym (h0 ▸ hv₂)
    simp_rw [hB_eq] at h1 h2; exact h1.symm.trans h2
  · rintro ⟨W_hat, _, hrep⟩ Q H A a hA
    obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA ⟨0, hN⟩)
    rw [hrep _ _ _ (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q), hrep H A a hA hv]
    simp only [tensorComp_orthAct, vecComp_orthAct]

/-- Two tuples with identical spectral invariants take the same value under every scalar-valued
isotropic function (`main.tex:445-452`). -/
theorem scalar_nonsym_eq_of_same_invariants {M N P : ℕ} (hN : 1 ≤ N)
    {W : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → ℝ}
    (hW : IsIsotropicScalar W)
    {H H' : Fin M → Tensor3} {A A' : Fin N → Tensor3} {a a' : Fin P → Vec3}
    (hA : ∀ r : Fin N, IsSymTensor (A r)) (hA' : ∀ r : Fin N, IsSymTensor (A' r))
    {v v' : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ}
    (hv : IsEigenframe (A ⟨0, hN⟩) v lam) (hv' : IsEigenframe (A' ⟨0, hN⟩) v' lam)
    (hH : ∀ t i j, tensorComp v (H t) i j = tensorComp v' (H' t) i j)
    (hAr : ∀ r : Fin (N - 1), ∀ p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2},
      tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2 =
        tensorComp v' (A' ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
    (ha : ∀ s i, vecComp v (a s) i = vecComp v' (a' s) i) :
    W H A a = W H' A' a' := by
  obtain ⟨W_hat, _, hrep⟩ :=
    (scalar_nonsym_isotropic_rep hN W).1 (fun Q H A a _ ↦ hW Q H A a)
  rw [hrep H A a hA hv, hrep H' A' a' hA' hv']
  congr 1 <;> [ext t i j; ext r p; ext s i] <;> [exact hH t i j; exact hAr r p; exact ha s i]

/-- Exact count $3 + 3M + 6(N - 1) + 3P = 3P + 3M + 6N - 3$ for skew-symmetric tensors
(`main.tex:478-479`). -/
theorem card_skew_spectral_invariants {M N P : ℕ} (hN : 1 ≤ N) :
    3 + 3 * M + 6 * (N - 1) + 3 * P = 3 * P + 3 * M + 6 * N - 3 := by omega

/-- Every skew-symmetric tensor $\mathbf{W}$ expands in the $3$ skew-symmetric dyadic basis
tensors $\mathbf{v}_i \otimes \mathbf{v}_j - \mathbf{v}_j \otimes \mathbf{v}_i$ ($i < j$)
(`main.tex:480-484, 512-513`). -/
theorem skewTensor_eq_three_basis {W : Tensor3} (hW : IsSkewTensor W)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    W = tensorComp v W 0 1 • (dyad (v 0) (v 1) - dyad (v 1) (v 0)) +
      tensorComp v W 0 2 • (dyad (v 0) (v 2) - dyad (v 2) (v 0)) +
      tensorComp v W 1 2 • (dyad (v 1) (v 2) - dyad (v 2) (v 1)) := by
  conv_lhs => rw [tensor_eq_sum_tensorComp v W]
  simp only [Fin.sum_univ_three, tensorComp_skew_diag hW, zero_smul, zero_add, add_zero,
    tensorComp_skew hW v 0 1, tensorComp_skew hW v 0 2, tensorComp_skew hW v 1 2, neg_smul,
    smul_sub]
  abel

/-- The skew-symmetric $P$-property (`main.tex:478-484`): frame-independence of a spectral
representation function $\hat{W}(\lambda_i, W^{(t)}_{kl}, A^{(r)}_{ij}, a^{(s)}_i)$ ($k < l$,
$i \le j$) across all orthonormal eigenframes $(v, \lambda)$ of $\mathbf{A}_1$ for skew-symmetric
$\mathbf{W}_t$ and symmetric $\mathbf{B}_r$. -/
def HasSkewPProperty {M K P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin M → {p : Fin 3 × Fin 3 // p.1 < p.2} → ℝ) →
      (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (A₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
    IsEigenframe A₀ v₁ lam₁ → IsEigenframe A₀ v₂ lam₂ →
    ∀ (W : Fin M → Tensor3) (B : Fin K → Tensor3) (a : Fin P → Vec3),
      (∀ t, IsSkewTensor (W t)) → (∀ r, IsSymTensor (B r)) →
      What lam₁ (fun t p ↦ tensorComp v₁ (W t) p.1.1 p.1.2)
        (fun r p ↦ tensorComp v₁ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₁ (a s) i) =
      What lam₂ (fun t p ↦ tensorComp v₂ (W t) p.1.1 p.1.2)
        (fun r p ↦ tensorComp v₂ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₂ (a s) i)

theorem hasSkewPProperty_def {M K P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin M → {p : Fin 3 × Fin 3 // p.1 < p.2} → ℝ) →
      (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ) :
    HasSkewPProperty What ↔
      ∀ (A₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
        IsEigenframe A₀ v₁ lam₁ → IsEigenframe A₀ v₂ lam₂ →
        ∀ (W : Fin M → Tensor3) (B : Fin K → Tensor3) (a : Fin P → Vec3),
          (∀ t, IsSkewTensor (W t)) → (∀ r, IsSymTensor (B r)) →
          What lam₁ (fun t p ↦ tensorComp v₁ (W t) p.1.1 p.1.2)
            (fun r p ↦ tensorComp v₁ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₁ (a s) i) =
          What lam₂ (fun t p ↦ tensorComp v₂ (W t) p.1.1 p.1.2)
            (fun r p ↦ tensorComp v₂ (B r) p.1.1 p.1.2) (fun s i ↦ vecComp v₂ (a s) i) :=
  Iff.rfl

/-- **Scalar isotropic representation for skew-symmetric tensors (`main.tex:478-484`)**: a
scalar-valued function $W(\mathbf{W}_t, \mathbf{A}_r, \mathbf{a}_s)$ is isotropic on skew-symmetric
$\mathbf{W}_t$ and symmetric $\mathbf{A}_r$ if and only if there exists a $P$-invariant function
$\hat{W}(\lambda_i, W^{(t)}_{kl}, A^{(r)}_{ij}, a^{(s)}_i)$ ($k < l$, $i \le j$) of the
$3P + 3M + 6N - 3$ spectral invariants relative to every eigenframe of $\mathbf{A}_1$. -/
theorem scalar_skew_isotropic_rep {M N P : ℕ} (hN : 1 ≤ N)
    (Wfn : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → ℝ) :
    (∀ (Q : Orth3) (W : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ t : Fin M, IsSkewTensor (W t)) → (∀ r : Fin N, IsSymTensor (A r)) →
      Wfn (fun t ↦ orthActTensor Q (W t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = Wfn W A a) ↔
      ∃ W_hat : (Fin 3 → ℝ) → (Fin M → {p : Fin 3 × Fin 3 // p.1 < p.2} → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
        (Fin P → Fin 3 → ℝ) → ℝ, HasSkewPProperty W_hat ∧
        ∀ (W : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
          (∀ t : Fin M, IsSkewTensor (W t)) → (∀ r : Fin N, IsSymTensor (A r)) →
          ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
            IsEigenframe (A ⟨0, hN⟩) v lam →
            Wfn W A a = W_hat lam (fun t p ↦ tensorComp v (W t) p.1.1 p.1.2)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) := by
  constructor
  · intro hWfn
    let W_hat : (Fin 3 → ℝ) → (Fin M → {p : Fin 3 × Fin 3 // p.1 < p.2} → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ :=
      fun lam Wc Ac ac ↦
        Wfn (fun t ↦ skewFromUpper (Wc t)) (symTupleFromStd lam Ac) (vecFromStd ac)
    have hrep : ∀ (W : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
        (∀ t : Fin M, IsSkewTensor (W t)) → (∀ r : Fin N, IsSymTensor (A r)) →
        ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
          IsEigenframe (A ⟨0, hN⟩) v lam →
          Wfn W A a = W_hat lam (fun t p ↦ tensorComp v (W t) p.1.1 p.1.2)
            (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
            (fun s i ↦ vecComp v (a s) i) := by
      intro W A a hW hA v lam hv
      have hneg : ∀ X : Tensor3, orthActTensor (orthToStdFrame v) (-X) =
          -orthActTensor (orthToStdFrame v) X := fun X ↦ by simp [orthActTensor_def]
      obtain ⟨_, hA', ha⟩ := orthAct_tuples_to_std hN W hA a hv
      rw [← hWfn (orthToStdFrame v) W A a hW hA, hA', ha]
      congr 1; ext t : 1; dsimp only [skewFromUpper]
      conv_lhs => rw [skewTensor_eq_three_basis (hW t) v]
      simp only [sub_eq_add_neg, orthActTensor_add, orthActTensor_smul, hneg, orthActTensor_dyad,
        orthActVec_orthToStdFrame]
    refine ⟨W_hat, fun A₀ v₁ v₂ lam₁ lam₂ hv₁ hv₂ W B a hW hB ↦ ?_, hrep⟩
    obtain ⟨hA_sym, h0, hB_eq⟩ := prep_P_tuple hN A₀ hv₁ B hB
    have h1 := hrep W _ a hW hA_sym (h0 ▸ hv₁); have h2 := hrep W _ a hW hA_sym (h0 ▸ hv₂)
    simp_rw [hB_eq] at h1 h2; exact h1.symm.trans h2
  · rintro ⟨W_hat, _, hrep⟩ Q W A a hW hA
    obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA ⟨0, hN⟩)
    rw [hrep _ _ _ (fun t ↦ (hW t).conj_orth Q) (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q),
      hrep W A a hW hA hv]
    simp only [tensorComp_orthAct, vecComp_orthAct]

/-- Boehler's skew-symmetric trace invariant $\mathrm{tr}(\mathbf{W}^2)$ (`main.tex:459`). -/
theorem boehler_tr_skew_sq {W : Tensor3} (hW : IsSkewTensor W)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    (W * W).trace =
      -2 * (tensorComp v W 0 1 ^ 2 + tensorComp v W 0 2 ^ 2 + tensorComp v W 1 2 ^ 2) := by
  rw [trace_mul_eq_sum_tensorComp v W W]
  simp only [Fin.sum_univ_three, tensorComp_skew_diag hW, tensorComp_skew hW v 0 1,
    tensorComp_skew hW v 0 2, tensorComp_skew hW v 1 2]; ring

/-- Boehler's mixed trace invariant $\mathrm{tr}(\mathbf{A}\mathbf{W}^2)$ (`main.tex:468`). -/
theorem boehler_tr_sym_skew_sq (A W : Tensor3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    (A * (W * W)).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        tensorComp v A i j * tensorComp v W j k * tensorComp v W k i := by
  rw [trace_mul_eq_sum_tensorComp v A (W * W)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [tensorComp_mul v W W, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Boehler's mixed bilinear invariant $\mathbf{a} \cdot (\mathbf{A}\mathbf{W} -
\mathbf{W}\mathbf{A})\mathbf{b}$ (`main.tex:476`). -/
theorem boehler_a_sym_skew_comm_b (A W : Tensor3) (a b : Vec3)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    ⟪a, WithLp.toLp 2 ((A * W - W * A) *ᵥ b.ofLp)⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        vecComp v a i * (tensorComp v A i j * tensorComp v W j k -
          tensorComp v W i j * tensorComp v A j k) * vecComp v b k := by
  rw [inner_mulVec_eq_sum v a b (A * W - W * A)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [tensorComp_comm v A W, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]

/-- For any second-order tensor $\mathbf{H}$, $\mathbf{H}\mathbf{H}^T$ is symmetric
(`main.tex:487-488`). -/
theorem isSymTensor_mul_transpose_self (H : Tensor3) : IsSymTensor (H * Hᵀ) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For any second-order tensor $\mathbf{H}$, $\mathbf{H}^T\mathbf{H}$ is symmetric
(`main.tex:487`). -/
theorem isSymTensor_transpose_mul_self (H : Tensor3) : IsSymTensor (Hᵀ * H) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma orthAct_N0_tuples_to_std {M P : ℕ} (hM : 1 ≤ M)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (H : Fin M → Tensor3) (a : Fin P → Vec3) :
    tensorFromStd (fun t i j ↦ tensorComp v (H t) i j) =
        (fun t ↦ orthActTensor (orthToStdFrame v) (H t)) ∧
      vecFromStd (fun s i ↦ vecComp v (a s) i) =
        (fun s ↦ orthActVec (orthToStdFrame v) (a s)) ∧
      (fun r : Fin 0 ↦ orthActTensor (orthToStdFrame v) (Fin.elim0 r)) = Fin.elim0 ∧
      (tensorFromStd (fun t i j ↦ tensorComp v (H t) i j) ⟨0, hM⟩ *
        (tensorFromStd (fun t i j ↦ tensorComp v (H t) i j) ⟨0, hM⟩)ᵀ).trace =
        (H ⟨0, hM⟩ * (H ⟨0, hM⟩)ᵀ).trace := by
  have hH : tensorFromStd (fun t i j ↦ tensorComp v (H t) i j) =
      fun t ↦ orthActTensor (orthToStdFrame v) (H t) :=
    funext fun t ↦ (orthActTensor_orthToStdFrame v (H t)).symm
  refine ⟨hH, funext fun s ↦ (orthActVec_orthToStdFrame_vec v (a s)).symm,
    funext fun r ↦ Fin.elim0 r, ?_⟩
  rw [hH]; dsimp only; rw [orthActTensor_mul_transpose_self, trace_orthActTensor]

private lemma exists_eigenframe_N0_orthAct {M : ℕ} (hM : 1 ≤ M) (Q : Orth3) (H : Fin M → Tensor3) :
    ∃ (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
      IsEigenframe (H ⟨0, hM⟩ * (H ⟨0, hM⟩)ᵀ) v lam ∧
      IsEigenframe
        ((fun t ↦ orthActTensor Q (H t)) ⟨0, hM⟩ * ((fun t ↦ orthActTensor Q (H t)) ⟨0, hM⟩)ᵀ)
        (orthActBasis Q v) lam := by
  obtain ⟨v, lam, hv⟩ := exists_eigenframe (isSymTensor_mul_transpose_self (H ⟨0, hM⟩))
  refine ⟨v, lam, hv, ?_⟩
  dsimp only; rw [orthActTensor_mul_transpose_self]; exact hv.conj_orth Q

/-- The $N = 0$ non-symmetric $P$-property (`main.tex:485-490`): frame-independence of a spectral
representation function $\hat{W}(\lambda_i, H^{(t)}_{ij}, a^{(s)}_i)$ across all orthonormal
eigenframes $(v, \lambda)$ of $\mathbf{H}_0\mathbf{H}_0^T$. -/
def HasNonsymN0PProperty {M P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (H₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
    IsEigenframe (H₀ * H₀ᵀ) v₁ lam₁ → IsEigenframe (H₀ * H₀ᵀ) v₂ lam₂ →
    ∀ (H : Fin M → Tensor3) (a : Fin P → Vec3),
      What lam₁ (fun t i j ↦ tensorComp v₁ (H t) i j) (fun s i ↦ vecComp v₁ (a s) i) =
      What lam₂ (fun t i j ↦ tensorComp v₂ (H t) i j) (fun s i ↦ vecComp v₂ (a s) i)

theorem hasNonsymN0PProperty_def {M P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ) :
    HasNonsymN0PProperty What ↔
      ∀ (H₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
        IsEigenframe (H₀ * H₀ᵀ) v₁ lam₁ → IsEigenframe (H₀ * H₀ᵀ) v₂ lam₂ →
        ∀ (H : Fin M → Tensor3) (a : Fin P → Vec3),
          What lam₁ (fun t i j ↦ tensorComp v₁ (H t) i j) (fun s i ↦ vecComp v₁ (a s) i) =
          What lam₂ (fun t i j ↦ tensorComp v₂ (H t) i j) (fun s i ↦ vecComp v₂ (a s) i) :=
  Iff.rfl

/-- **Scalar isotropic representation for $N = 0, M \ge 1$ (`main.tex:485-490`)**: $W(\mathbf{H}_t,
\mathbf{a}_s)$ is scalar-valued isotropic if and only if there exists a $P$-invariant spectral
function $\hat{W}(\lambda_i, H^{(t)}_{ij}, a^{(s)}_i)$ representing $W$ relative to every
eigenframe $(v, \lambda)$ of $\mathbf{H}_1\mathbf{H}_1^T$. -/
theorem scalar_nonsym_N0_rep {M P : ℕ} (hM : 1 ≤ M)
    (W : (Fin M → Tensor3) → (Fin 0 → Tensor3) → (Fin P → Vec3) → ℝ) :
    IsIsotropicScalar W ↔
      ∃ W_hat : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ,
        HasNonsymN0PProperty W_hat ∧
        ∀ (H : Fin M → Tensor3) (a : Fin P → Vec3)
          {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
          IsEigenframe (H ⟨0, hM⟩ * (H ⟨0, hM⟩)ᵀ) v lam →
          W H Fin.elim0 a = W_hat lam
            (fun t i j ↦ tensorComp v (H t) i j) (fun s i ↦ vecComp v (a s) i) := by
  constructor
  · intro hW
    let W_hat : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) → (Fin P → Fin 3 → ℝ) → ℝ :=
      fun lam Hc ac ↦ W (tensorFromStd Hc) Fin.elim0 (vecFromStd ac) +
        (∑ i : Fin 3, lam i) - (tensorFromStd Hc ⟨0, hM⟩ * (tensorFromStd Hc ⟨0, hM⟩)ᵀ).trace
    refine ⟨W_hat, ?_, ?_⟩
    · intro H₀ v₁ v₂ lam₁ lam₂ hv₁ hv₂ H a
      obtain ⟨h1H, h1a, h10, h1tr⟩ := orthAct_N0_tuples_to_std hM v₁ H a
      obtain ⟨h2H, h2a, h20, h2tr⟩ := orthAct_N0_tuples_to_std hM v₂ H a
      dsimp only [W_hat]
      rw [h1tr, h2tr, h1H, h1a, h2H, h2a,
        sum_eigenvalues_eq_trace hv₁, sum_eigenvalues_eq_trace hv₂]
      conv_lhs => rw [← h10, hW (orthToStdFrame v₁) H Fin.elim0 a]
      conv_rhs => rw [← h20, hW (orthToStdFrame v₂) H Fin.elim0 a]
    · intro H a v lam hv
      obtain ⟨hH, ha, h0, htr⟩ := orthAct_N0_tuples_to_std hM v H a; dsimp only [W_hat]
      rw [htr, hH, ha, ← h0, hW (orthToStdFrame v) H Fin.elim0 a, h0, sum_eigenvalues_eq_trace hv]
      ring
  · rintro ⟨W_hat, _, hrep⟩ Q H A a
    obtain ⟨v, lam, hv, hvQ⟩ := exists_eigenframe_N0_orthAct hM Q H
    obtain ⟨rfl, hQA⟩ : A = Fin.elim0 ∧ (fun r : Fin 0 ↦ orthActTensor Q (A r)) = Fin.elim0 :=
      ⟨funext fun r ↦ Fin.elim0 r, funext fun r ↦ Fin.elim0 r⟩
    rw [hQA, hrep (fun t ↦ orthActTensor Q (H t)) (fun s ↦ orthActVec Q (a s)) hvQ, hrep H a hv]
    simp only [tensorComp_orthAct, vecComp_orthAct]

/-! ### Section 4.2: Vector-Valued Isotropic Functions of Non-Symmetric Tensors -/

/-- **Vector isotropic representation (`main.tex:493-496`)**: for $N \ge 1$, a vector-valued
function $\mathbf{g}(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$ is isotropic on symmetric
$\mathbf{A}_r$ if and only if $\mathbf{g} = \sum_{i=1}^3 g_i \mathbf{v}_i$ in an eigenframe
$\mathbf{v}_i$ of $\mathbf{A}_1$ with $g_i$ depending only on the spectral invariants. -/
theorem vector_nonsym_isotropic_iff {M N P : ℕ} (hN : 1 ≤ N)
    (g : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → Vec3) :
    (∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      g (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = orthActVec Q (g H A a)) ↔
      ∃ g_comp : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → (Fin P → Fin 3 → ℝ) → Fin 3 → ℝ,
        ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
          (∀ r : Fin N, IsSymTensor (A r)) →
          ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
            IsEigenframe (A ⟨0, hN⟩) v lam →
            g H A a = ∑ i : Fin 3, g_comp lam (fun t i j ↦ tensorComp v (H t) i j)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) i • v i := by
  constructor
  · intro hg
    refine ⟨fun lam Hc Ac ac i ↦
      vecComp stdBasis3 (g (tensorFromStd Hc) (symTupleFromStd lam Ac) (vecFromStd ac)) i, ?_⟩
    intro H A a hA v lam hv; obtain ⟨hH, hA', ha⟩ := orthAct_tuples_to_std hN H hA a hv
    conv_lhs => rw [vec_eq_sum_vecComp v (g H A a)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_
    rw [← vecComp_orthAct (orthToStdFrame v) v (g H A a) i, ← hg (orthToStdFrame v) H A a hA,
      hH, hA', ha, orthActBasis_orthToStdFrame]
  · rintro ⟨g_comp, hrep⟩ Q H A a hA
    obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA ⟨0, hN⟩)
    rw [hrep _ _ _ (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q), hrep H A a hA hv,
      orthActVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [tensorComp_orthAct, vecComp_orthAct, orthActBasis_apply, orthActVec_smul]

/-- **Vector isotropic representation for $N = 0, M \ge 1$ (`main.tex:494-495`)**: a vector-valued
function $\mathbf{g}(\mathbf{H}_t, \mathbf{a}_s)$ is isotropic if and only if
$\mathbf{g} = \sum_{i=1}^3 g_i \mathbf{v}_i$ in an eigenframe $\mathbf{v}_i$ of
$\mathbf{H}_1\mathbf{H}_1^T$ with $g_i$ depending on $(\lambda_i, H^{(t)}_{ij}, a^{(s)}_i)$. -/
theorem vector_nonsym_N0_rep {M P : ℕ} (hM : 1 ≤ M)
    (g : (Fin M → Tensor3) → (Fin 0 → Tensor3) → (Fin P → Vec3) → Vec3) :
    IsIsotropicVector g ↔
      ∃ g_comp : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) → (Fin P → Fin 3 → ℝ) → Fin 3 → ℝ,
        ∀ (H : Fin M → Tensor3) (a : Fin P → Vec3)
          {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
          IsEigenframe (H ⟨0, hM⟩ * (H ⟨0, hM⟩)ᵀ) v lam →
          g H Fin.elim0 a = ∑ i : Fin 3, g_comp lam
            (fun t i j ↦ tensorComp v (H t) i j) (fun s i ↦ vecComp v (a s) i) i • v i := by
  constructor
  · intro hg
    refine ⟨fun _ Hc ac i ↦
      vecComp stdBasis3 (g (tensorFromStd Hc) Fin.elim0 (vecFromStd ac)) i, ?_⟩
    intro H a v _ _; obtain ⟨hH, ha, h0, _⟩ := orthAct_N0_tuples_to_std hM v H a
    conv_lhs => rw [vec_eq_sum_vecComp v (g H Fin.elim0 a)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_; dsimp only
    rw [← vecComp_orthAct (orthToStdFrame v) v (g H Fin.elim0 a) i,
      ← hg (orthToStdFrame v) H Fin.elim0 a, hH, ha, h0, orthActBasis_orthToStdFrame]
  · rintro ⟨g_comp, hrep⟩ Q H A a
    obtain ⟨v, lam, hv, hvQ⟩ := exists_eigenframe_N0_orthAct hM Q H
    obtain ⟨rfl, hQA⟩ : A = Fin.elim0 ∧ (fun r : Fin 0 ↦ orthActTensor Q (A r)) = Fin.elim0 :=
      ⟨funext fun r ↦ Fin.elim0 r, funext fun r ↦ Fin.elim0 r⟩
    rw [hQA, hrep (fun t ↦ orthActTensor Q (H t)) (fun s ↦ orthActVec Q (a s)) hvQ,
      hrep H a hv, orthActVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [tensorComp_orthAct, vecComp_orthAct, orthActBasis_apply, orthActVec_smul]

/-- Smith's skew-symmetric vector generator $\mathbf{W}\mathbf{a}$ (`main.tex:499`). -/
theorem smith_skew_vec_mul (W : Tensor3) (a : Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    WithLp.toLp 2 (W *ᵥ a.ofLp) =
      ∑ i : Fin 3, (∑ j : Fin 3, tensorComp v W i j * vecComp v a j) • v i :=
  mulVec_eq_sum_tensorComp_vecComp v W a

/-- Smith's skew-symmetric vector generator $\mathbf{W}^2\mathbf{a}$ (`main.tex:499`). -/
theorem smith_skew_sq_vec_mul (W : Tensor3) (a : Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    WithLp.toLp 2 ((W * W) *ᵥ a.ofLp) = ∑ i : Fin 3, (∑ j : Fin 3, ∑ k : Fin 3,
      tensorComp v W i j * tensorComp v W j k * vecComp v a k) • v i := by
  rw [mulVec_eq_sum_tensorComp_vecComp v (W * W) a]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_
  simp only [tensorComp_mul v W W, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Smith's mixed vector generator $(\mathbf{A}\mathbf{W} - \mathbf{W}\mathbf{A})\mathbf{a}$
(`main.tex:500`). -/
theorem smith_sym_skew_comm_vec (A W : Tensor3) (a : Vec3)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    WithLp.toLp 2 ((A * W - W * A) *ᵥ a.ofLp) = ∑ i : Fin 3, (∑ j : Fin 3, ∑ k : Fin 3,
      (tensorComp v A i j * tensorComp v W j k -
        tensorComp v W i j * tensorComp v A j k) * vecComp v a k) • v i := by
  rw [mulVec_eq_sum_tensorComp_vecComp v (A * W - W * A) a]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_
  simp only [tensorComp_comm v A W, Finset.sum_mul]; rw [Finset.sum_comm]

/-! ### Section 4.3: Tensor-Valued Isotropic Functions, SVD Representation, and Erratum -/

/-- **Tensor isotropic representation (`main.tex:505-510`)**: for $N \ge 1$, a tensor-valued
function $\mathbf{H}(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$ is isotropic on symmetric
$\mathbf{A}_r$ if and only if $\mathbf{H} = \sum_{i,j=1}^3 h_{ij}(\mathbf{v}_i \otimes
\mathbf{v}_j)$ in an eigenframe $\mathbf{v}_i$ of $\mathbf{A}_1$ with $h_{ij}$ depending only on
the spectral invariants. -/
theorem tensor_nonsym_isotropic_iff {M N P : ℕ} (hN : 1 ≤ N)
    (G : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → Tensor3) :
    (∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      G (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = orthActTensor Q (G H A a)) ↔
      ∃ h_comp : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
        (Fin P → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ,
        ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
          (∀ r : Fin N, IsSymTensor (A r)) →
          ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
            IsEigenframe (A ⟨0, hN⟩) v lam →
            G H A a = ∑ i : Fin 3, ∑ j : Fin 3, h_comp lam (fun t i j ↦ tensorComp v (H t) i j)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) i j • dyad (v i) (v j) := by
  constructor
  · intro hG
    refine ⟨fun lam Hc Ac ac i j ↦
      tensorComp stdBasis3 (G (tensorFromStd Hc) (symTupleFromStd lam Ac) (vecFromStd ac)) i j, ?_⟩
    intro H A a hA v lam hv; obtain ⟨hH, hA', ha⟩ := orthAct_tuples_to_std hN H hA a hv
    conv_lhs => rw [tensor_eq_sum_tensorComp v (G H A a)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (· • dyad (v i) (v j)) ?_
    rw [← tensorComp_orthAct (orthToStdFrame v) v (G H A a) i j, ← hG (orthToStdFrame v) H A a hA,
      hH, hA', ha, orthActBasis_orthToStdFrame]
  · rintro ⟨h_comp, hrep⟩ Q H A a hA
    obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA ⟨0, hN⟩)
    rw [hrep _ _ _ (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q), hrep H A a hA hv,
      orthActTensor_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [orthActTensor_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [tensorComp_orthAct, vecComp_orthAct, orthActBasis_apply, orthActTensor_smul,
      orthActTensor_dyad]

/-- **Tensor isotropic representation for $N = 0, M \ge 1$ (`main.tex:506, 515`)**: a tensor-valued
function $\mathbf{H}(\mathbf{H}_t, \mathbf{a}_s)$ is isotropic if and only if
$\mathbf{H} = \sum_{i,j=1}^3 h_{ij} (\mathbf{v}_i \otimes \mathbf{v}_j)$ in an eigenframe
$\mathbf{v}_i$ of $\mathbf{H}_1\mathbf{H}_1^T$ with $h_{ij}$ depending only on the invariants
$(H^{(t)}_{ij}, a^{(s)}_i)$. -/
theorem tensor_nonsym_N0_rep {M P : ℕ} (hM : 1 ≤ M)
    (G : (Fin M → Tensor3) → (Fin 0 → Tensor3) → (Fin P → Vec3) → Tensor3) :
    IsIsotropicTensor G ↔
      ∃ h_comp : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
        (Fin P → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ,
        ∀ (H : Fin M → Tensor3) (a : Fin P → Vec3)
          {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
          IsEigenframe (H ⟨0, hM⟩ * (H ⟨0, hM⟩)ᵀ) v lam →
          G H Fin.elim0 a = ∑ i : Fin 3, ∑ j : Fin 3, h_comp lam
            (fun t i j ↦ tensorComp v (H t) i j) (fun s i ↦ vecComp v (a s) i) i j •
            dyad (v i) (v j) := by
  constructor
  · intro hG
    refine ⟨fun _ Hc ac i j ↦
      tensorComp stdBasis3 (G (tensorFromStd Hc) Fin.elim0 (vecFromStd ac)) i j, ?_⟩
    intro H a v _ _; obtain ⟨hH, ha, h0, _⟩ := orthAct_N0_tuples_to_std hM v H a
    conv_lhs => rw [tensor_eq_sum_tensorComp v (G H Fin.elim0 a)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (· • dyad (v i) (v j)) ?_; dsimp only
    rw [← tensorComp_orthAct (orthToStdFrame v) v (G H Fin.elim0 a) i j,
      ← hG (orthToStdFrame v) H Fin.elim0 a, hH, ha, h0, orthActBasis_orthToStdFrame]
  · rintro ⟨h_comp, hrep⟩ Q H A a
    obtain ⟨v, lam, hv, hvQ⟩ := exists_eigenframe_N0_orthAct hM Q H
    obtain ⟨rfl, hQA⟩ : A = Fin.elim0 ∧ (fun r : Fin 0 ↦ orthActTensor Q (A r)) = Fin.elim0 :=
      ⟨funext fun r ↦ Fin.elim0 r, funext fun r ↦ Fin.elim0 r⟩
    rw [hQA, hrep (fun t ↦ orthActTensor Q (H t)) (fun s ↦ orthActVec Q (a s)) hvQ,
      hrep H a hv, orthActTensor_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [orthActTensor_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [tensorComp_orthAct, vecComp_orthAct, orthActBasis_apply, orthActTensor_smul,
      orthActTensor_dyad]

/-- Every symmetric tensor $\mathbf{B}$ expands in the $6$ symmetric dyadic basis tensors
$\mathbf{v}_i \otimes \mathbf{v}_i$ and $\mathbf{v}_i \otimes \mathbf{v}_j +
\mathbf{v}_j \otimes \mathbf{v}_i$ ($i < j$) (`main.tex:511`). -/
theorem symTensor_eq_six_basis {B : Tensor3} (hB : IsSymTensor B)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    B = ∑ i : Fin 3, tensorComp v B i i • dyad (v i) (v i) +
      (tensorComp v B 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
       tensorComp v B 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
       tensorComp v B 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1))) := by
  conv_lhs => rw [tensor_eq_sum_tensorComp v B]
  simp only [Fin.sum_univ_three, tensorComp_symm hB v 0 1, tensorComp_symm hB v 0 2,
    tensorComp_symm hB v 1 2, smul_add]; abel

/-- **Skew-symmetric isotropic tensor representation (`main.tex:512-513`)**: if an isotropic
tensor-valued function $\mathbf{W}_{\mathrm{out}}(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$ is
skew-symmetric on symmetric $\mathbf{A}_r$, then it is a linear combination of the $3$
skew-symmetric basis tensors $\mathbf{v}_i \otimes \mathbf{v}_j - \mathbf{v}_j \otimes
\mathbf{v}_i$ ($i < j$) with scalar coefficients depending only on the spectral invariants. -/
theorem skewTensor_isotropic_rep {M N P : ℕ} (hN : 1 ≤ N)
    {W_out : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → Tensor3}
    (hW_iso : IsIsotropicTensor W_out)
    (hW_skew : ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) → IsSkewTensor (W_out H A a)) :
    ∃ w_comp : (Fin 3 → ℝ) → (Fin M → Fin 3 → Fin 3 → ℝ) →
      (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → {p : Fin 3 × Fin 3 // p.1 < p.2} → ℝ,
      ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
        (∀ r : Fin N, IsSymTensor (A r)) →
        ∀ {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ},
          IsEigenframe (A ⟨0, hN⟩) v lam →
          W_out H A a =
            w_comp lam (fun t i j ↦ tensorComp v (H t) i j)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) ⟨(0, 1), by decide⟩ •
              (dyad (v 0) (v 1) - dyad (v 1) (v 0)) +
            w_comp lam (fun t i j ↦ tensorComp v (H t) i j)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) ⟨(0, 2), by decide⟩ •
              (dyad (v 0) (v 2) - dyad (v 2) (v 0)) +
            w_comp lam (fun t i j ↦ tensorComp v (H t) i j)
              (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) ⟨(1, 2), by decide⟩ •
              (dyad (v 1) (v 2) - dyad (v 2) (v 1)) := by
  obtain ⟨h_comp, hrep⟩ :=
    (tensor_nonsym_isotropic_iff hN W_out).1 (fun Q H A a _ ↦ hW_iso Q H A a)
  refine ⟨fun lam Hc Ac ac p ↦
    (1 / 2 : ℝ) * (h_comp lam Hc Ac ac p.1.1 p.1.2 - h_comp lam Hc Ac ac p.1.2 p.1.1), ?_⟩
  intro H A a hA v lam hv
  have hsk := (hW_skew H A a hA).transpose_eq
  have hhalf : W_out H A a = (1 / 2 : ℝ) • (W_out H A a - (W_out H A a)ᵀ) := by
    rw [hsk, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  rw [hhalf, hrep H A a hA hv]
  simp only [Fin.sum_univ_three, Matrix.transpose_add, Matrix.transpose_smul, dyad_transpose,
    smul_add, smul_sub, smul_smul]; module

/-- Left singular orthonormal frame $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of a full
SVD `D : Matrix.FullSVD 3 3` (`main.tex:516-519`). -/
@[expose] noncomputable def svdLeftBasis (D : Matrix.FullSVD 3 3)
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : OrthonormalBasis (Fin 3) ℝ Vec3 :=
  orthActBasis ⟨D.U, hU⟩ (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Right singular orthonormal frame $\{\mathbf{u}_1, \mathbf{u}_2, \mathbf{u}_3\}$ of a full
SVD `D : Matrix.FullSVD 3 3` (`main.tex:516-519`). -/
@[expose] noncomputable def svdRightBasis (D : Matrix.FullSVD 3 3)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : OrthonormalBasis (Fin 3) ℝ Vec3 :=
  orthActBasis ⟨D.V, hV⟩ (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Two-frame tensor component $\hat{h}_{ij} = \mathbf{v}_i \cdot \mathbf{H}\mathbf{u}_j$
(`main.tex:520`). -/
@[expose] noncomputable def tensorCompLR (v u : OrthonormalBasis (Fin 3) ℝ Vec3) (H : Tensor3)
    (i j : Fin 3) : ℝ := ⟪v i, WithLp.toLp 2 (H *ᵥ (u j).ofLp)⟫

theorem tensorCompLR_def (v u : OrthonormalBasis (Fin 3) ℝ Vec3) (H : Tensor3) (i j : Fin 3) :
    tensorCompLR v u H i j = ⟪v i, WithLp.toLp 2 (H *ᵥ (u j).ofLp)⟫ := rfl

@[simp]
theorem tensorCompLR_orthAct (Q : Orth3) (v u : OrthonormalBasis (Fin 3) ℝ Vec3) (H : Tensor3)
    (i j : Fin 3) :
    tensorCompLR (orthActBasis Q v) (orthActBasis Q u) (orthActTensor Q H) i j =
      tensorCompLR v u H i j := by
  rw [tensorCompLR, orthActBasis_apply, orthActBasis_apply, orthActTensor_mulVec, inner_orthActVec,
    tensorCompLR]

private lemma svdLeftBasis_apply_ofLp (D : Matrix.FullSVD 3 3)
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (i a : Fin 3) :
    (svdLeftBasis D hU i).ofLp a = D.U a i := by
  simp [svdLeftBasis, orthActBasis_apply, orthActVec_ofLp, Matrix.mulVec, dotProduct,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma svdRightBasis_apply_ofLp (D : Matrix.FullSVD 3 3)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (j b : Fin 3) :
    (svdRightBasis D hV j).ofLp b = D.V b j := by
  simp [svdRightBasis, orthActBasis_apply, orthActVec_ofLp, Matrix.mulVec, dotProduct,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Singular value dyadic decomposition $\mathbf{H}_1 = \sum_{i=1}^3 \lambda_i
\mathbf{v}_i \otimes \mathbf{u}_i$ and eigenframe properties of $\mathbf{H}_1\mathbf{H}_1^T$ and
$\mathbf{H}_1^T\mathbf{H}_1$ (`main.tex:516-519`). -/
theorem fullSVD_eq_sum_dyad {H₀ : Tensor3} {D : Matrix.FullSVD 3 3} (hD : D.IsFullSVD H₀) :
    H₀ = ∑ i : Fin 3, D.s i • dyad (svdLeftBasis D hD.1 i) (svdRightBasis D hD.2.1 i) ∧
      IsEigenframe (H₀ * H₀ᵀ) (svdLeftBasis D hD.1) (fun i ↦ D.s i ^ 2) ∧
      IsEigenframe (H₀ᵀ * H₀) (svdRightBasis D hD.2.1) (fun i ↦ D.s i ^ 2) := by
  have hthin := hD.toOrderedThinSVD.1; refine ⟨?_, ?_, ?_⟩
  · ext a b; have heval := congr_fun (congr_fun hthin.eq_sum_smul_vecMulVec a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, dyad_apply, svdLeftBasis_apply_ofLp,
      svdRightBasis_apply_ofLp, Matrix.vecMulVec, Matrix.of_apply, Matrix.FullSVD.toThin_s,
      Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq,
      Fin.castLE_rfl, smul_eq_mul] at heval ⊢
    exact heval.trans (Finset.sum_congr rfl fun i _ ↦ by ring)
  · intro i; rw [show (svdLeftBasis D hD.1 i).ofLp = fun a ↦ D.U a i from
      funext (svdLeftBasis_apply_ofLp D hD.1 i)]
    exact hthin.mul_transpose_mulVec_col_U i
  · intro j; rw [show (svdRightBasis D hD.2.1 j).ofLp = fun b ↦ D.V b j from
      funext (svdRightBasis_apply_ofLp D hD.2.1 j)]
    exact hthin.transpose_mul_self_mulVec_col_V j

/-- Two-frame dyadic expansion (`main.tex:518-520`): relative to any two orthonormal frames
$\{\mathbf{v}_i\}$ and $\{\mathbf{u}_j\}$, any tensor $\mathbf{H}$ expands as
$\mathbf{H} = \sum_{i,j=1}^3 \hat{h}_{ij} (\mathbf{v}_i \otimes \mathbf{u}_j)$ with
$\hat{h}_{ij} = \mathbf{v}_i \cdot \mathbf{H}\mathbf{u}_j$. -/
theorem tensor_eq_sum_tensorCompLR (v u : OrthonormalBasis (Fin 3) ℝ Vec3) (H : Tensor3) :
    H = ∑ i : Fin 3, ∑ j : Fin 3, tensorCompLR v u H i j • dyad (v i) (u j) := by
  calc
    H = (1 : Tensor3) * H * (1 : Tensor3) := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (∑ i : Fin 3, dyad (v i) (v i)) * H * (∑ j : Fin 3, dyad (u j) (u j)) := by
      rw [sum_orthonormalBasis_dyad v, sum_orthonormalBasis_dyad u]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, dyad (v i) (v i) * H * dyad (u j) (u j) := by
      rw [Matrix.sum_mul, Matrix.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_sum _ _ _
    _ = ∑ i : Fin 3, ∑ j : Fin 3, tensorCompLR v u H i j • dyad (v i) (u j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ext a b
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, tensorCompLR_def,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dyad_apply, star_trivial,
        Matrix.mulVec, Fin.sum_univ_three]; ring

/-- Exact count $3 + 3 + 9M + 6N + 3P = 9(M + 1) + 6N + 3P - 3$ of complete SVD invariants
for $M + 1$ non-symmetric tensors, $N$ symmetric tensors, and $P$ vectors
(`main.tex:521-523`, repaired). -/
theorem card_nonsym_svd_invariants (M N P : ℕ) :
    3 + 3 + 9 * M + 6 * N + 3 * P = 9 * (M + 1) + 6 * N + 3 * P - 3 := by omega

/-- **SVD isotropic tensor representation (`main.tex:515-523`, repaired)**: relative to any full
singular value decomposition $\mathbf{H}_1 = \sum_{i=1}^3 \lambda_i \mathbf{v}_i \otimes
\mathbf{u}_i$, an isotropic tensor-valued function $\mathbf{H}(\mathbf{H}_t, \mathbf{A}_r,
\mathbf{a}_s)$ expands as $\sum_{i,j=1}^3 \hat{h}_{ij}(\lambda_p, \mathbf{u}_p \cdot
\mathbf{v}_q, \mathbf{v}_p \cdot \mathbf{H}_t \mathbf{u}_q, \mathbf{v}_p \cdot \mathbf{A}_r
\mathbf{v}_q, \mathbf{a}_s \cdot \mathbf{v}_p)(\mathbf{v}_i \otimes \mathbf{u}_j)$ in the
$9(M + 1) + 6N + 3P - 3$ complete SVD invariants. -/
theorem tensor_nonsym_svd_rep {M N P : ℕ}
    {H : (Fin (M + 1) → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → Tensor3}
    (hH : ∀ (Q : Orth3) (H_in : Fin (M + 1) → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      H (fun t ↦ orthActTensor Q (H_in t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = orthActTensor Q (H H_in A a)) :
    ∃ h_hat : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin M → Fin 3 → Fin 3 → ℝ) → (Fin N → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ,
      ∀ (H_in : Fin (M + 1) → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
        (∀ r : Fin N, IsSymTensor (A r)) →
        ∀ (D : Matrix.FullSVD 3 3) (hD : D.IsFullSVD (H_in 0)),
          H H_in A a = ∑ i : Fin 3, ∑ j : Fin 3,
            h_hat i j D.s
              (fun p q ↦ ⟪svdRightBasis D hD.2.1 p, svdLeftBasis D hD.1 q⟫)
              (fun t p q ↦ tensorCompLR (svdLeftBasis D hD.1) (svdRightBasis D hD.2.1)
                (H_in ⟨t.1 + 1, by omega⟩) p q)
              (fun r (p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2}) ↦
                tensorComp (svdLeftBasis D hD.1) (A r) p.1.1 p.1.2)
              (fun s p ↦ vecComp (svdLeftBasis D hD.1) (a s) p) •
            dyad (svdLeftBasis D hD.1 i) (svdRightBasis D hD.2.1 j) := by
  let uStd : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Vec3 := fun R p ↦ ∑ q : Fin 3, R p q • stdBasis3 q
  let HStd : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin M → Fin 3 → Fin 3 → ℝ) → Fin (M + 1) → Tensor3 := fun s R Hc t ↦
    if ht : t.1 = 0 then ∑ k : Fin 3, s k • dyad (stdBasis3 k) (uStd R k)
    else ∑ p : Fin 3, ∑ q : Fin 3, Hc ⟨t.1 - 1, by omega⟩ p q • dyad (stdBasis3 p) (uStd R q)
  refine ⟨fun i j s R Hc Ac ac ↦ ⟪stdBasis3 i, WithLp.toLp 2
    ((H (HStd s R Hc) (fun r ↦ symFromUpper (Ac r)) (vecFromStd ac)) *ᵥ (uStd R j).ofLp)⟫, ?_⟩
  intro H_in A a hA D hD
  let v := svdLeftBasis D hD.1; let u := svdRightBasis D hD.2.1
  let R : Fin 3 → Fin 3 → ℝ := fun p q ↦ ⟪u p, v q⟫
  have huQ : ∀ p : Fin 3, orthActVec (orthToStdFrame v) (u p) = uStd R p := fun p ↦ by
    rw [orthActVec_orthToStdFrame_vec v (u p)]; rfl
  have hH_std : (fun t ↦ orthActTensor (orthToStdFrame v) (H_in t)) =
      HStd D.s R (fun t p q ↦ tensorCompLR v u (H_in ⟨t.1 + 1, by omega⟩) p q) := by
    ext t : 1; dsimp only [HStd]; by_cases ht : t.1 = 0
    · have ht0 : t = 0 := Fin.ext ht; subst ht0; simp only [Fin.val_zero, ↓reduceDIte]
      conv_lhs => rw [(fullSVD_eq_sum_dyad hD).1]
      simp only [orthActTensor_sum, orthActTensor_smul, orthActTensor_dyad]
      change ∑ k : Fin 3, D.s k • dyad (orthActVec (orthToStdFrame v) (v k))
        (orthActVec (orthToStdFrame v) (u k)) = _
      simp only [orthActVec_orthToStdFrame, huQ]
    · simp only [ht, ↓reduceDIte]
      have ht' : (⟨(t.1 - 1) + 1, by omega⟩ : Fin (M + 1)) = t := Fin.ext (by dsimp; omega)
      conv_lhs => rw [tensor_eq_sum_tensorCompLR v u (H_in t)]
      simp only [orthActTensor_sum, orthActTensor_smul, orthActTensor_dyad,
        orthActVec_orthToStdFrame, huQ, ht']
  have hA_std : (fun r ↦ orthActTensor (orthToStdFrame v) (A r)) =
      fun r ↦ symFromUpper (fun p ↦ tensorComp v (A r) p.1.1 p.1.2) :=
    funext fun r ↦ (symFromUpper_tensorComp (hA r) v).symm
  have ha_std : (fun s ↦ orthActVec (orthToStdFrame v) (a s)) =
      vecFromStd (fun s p ↦ vecComp v (a s) p) :=
    funext fun s ↦ orthActVec_orthToStdFrame_vec v (a s)
  conv_lhs => rw [tensor_eq_sum_tensorCompLR v u (H H_in A a)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (· • dyad (v i) (u j)) ?_
  rw [← tensorCompLR_orthAct (orthToStdFrame v) v u (H H_in A a) i j, tensorCompLR_def,
    orthActBasis_apply, orthActBasis_apply, orthActVec_orthToStdFrame, huQ,
    ← hH (orthToStdFrame v) H_in A a hA, hH_std, hA_std, ha_std]

/-- For symmetric $\mathbf{A}$ and skew-symmetric $\mathbf{W}$, $\mathbf{A}\mathbf{W} -
\mathbf{W}\mathbf{A}$ is symmetric (`main.tex:533`). -/
theorem isSymTensor_sym_skew_comm {A W : Tensor3} (hA : IsSymTensor A) (hW : IsSkewTensor W) :
    IsSymTensor (A * W - W * A) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hA.transpose_eq, hW.transpose_eq]
  simp only [Matrix.neg_mul, Matrix.mul_neg]; abel

/-- Smith's mixed symmetric generator $\mathbf{A}\mathbf{W} - \mathbf{W}\mathbf{A}$ in the $6$
symmetric basis tensors (`main.tex:533, 541-542`). -/
theorem smith_sym_skew_comm {A W : Tensor3} (hA : IsSymTensor A) (hW : IsSkewTensor W)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    let c (p q : Fin 3) : ℝ :=
      ∑ m : Fin 3, (tensorComp v A p m * tensorComp v W m q -
        tensorComp v W p m * tensorComp v A m q)
    A * W - W * A = ∑ p : Fin 3, c p p • dyad (v p) (v p) +
      (c 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
       c 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
       c 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1))) := by
  rw [symTensor_eq_six_basis (isSymTensor_sym_skew_comm hA hW) v]; simp only [tensorComp_comm v A W]

/-- For symmetric $\mathbf{A}$ and skew-symmetric $\mathbf{W}$, $\mathbf{W}\mathbf{A}\mathbf{W}$
is symmetric (`main.tex:533`). -/
theorem isSymTensor_skew_sym_skew {A W : Tensor3} (hA : IsSymTensor A) (hW : IsSkewTensor W) :
    IsSymTensor (W * A * W) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    hA.transpose_eq, hW.transpose_eq]; simp [Matrix.mul_assoc]

/-- Smith's mixed symmetric generator $\mathbf{W}\mathbf{A}\mathbf{W}$ in the $6$ symmetric
basis tensors (`main.tex:533, 541-542`). -/
theorem smith_skew_sym_skew {A W : Tensor3} (hA : IsSymTensor A) (hW : IsSkewTensor W)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    let c (p q : Fin 3) : ℝ :=
      ∑ m : Fin 3, ∑ n : Fin 3, tensorComp v W p m * tensorComp v A m n * tensorComp v W n q
    W * A * W = ∑ p : Fin 3, c p p • dyad (v p) (v p) +
      (c 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
       c 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
       c 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1))) := by
  have hcomp : ∀ p q : Fin 3, tensorComp v (W * A * W) p q =
      ∑ m : Fin 3, ∑ n : Fin 3, tensorComp v W p m * tensorComp v A m n * tensorComp v W n q := by
    intro p q; rw [tensorComp_mul v (W * A) W p q]
    simp only [tensorComp_mul v W A, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [symTensor_eq_six_basis (isSymTensor_skew_sym_skew hA hW) v]; simp only [hcomp]

/-! ### Source Erratum Counterexamples for Equation (522) (`main.tex:521-523`) -/

private noncomputable def errH1 : Tensor3 := !![2, 0, 0; 0, (3 / 5 : ℝ), (4 / 5 : ℝ); 0, 0, 0]
private noncomputable def errH2 : Tensor3 := !![2, 0, 0; 0, (3 / 5 : ℝ), (-4 / 5 : ℝ); 0, 0, 0]
private noncomputable def errV1 : Tensor3 :=
  !![1, 0, 0; 0, (3 / 5 : ℝ), (-4 / 5 : ℝ); 0, (4 / 5 : ℝ), (3 / 5 : ℝ)]
private noncomputable def errV2 : Tensor3 :=
  !![1, 0, 0; 0, (3 / 5 : ℝ), (4 / 5 : ℝ); 0, (-4 / 5 : ℝ), (3 / 5 : ℝ)]
private def errS : Fin 3 → ℝ := ![2, 1, 0]
private noncomputable def errD1 : Matrix.FullSVD 3 3 := ⟨1, errS, errV1⟩
private noncomputable def errD2 : Matrix.FullSVD 3 3 := ⟨1, errS, errV2⟩
private noncomputable def errVec : Vec3 := WithLp.toLp 2 ![1, 1, 1]

private lemma errD_isFullSVD {H V : Tensor3}
    (hV : V * Vᵀ = 1) (hH : H = (1 : Tensor3) * (Matrix.FullSVD.mk 1 errS V).sigmaMatrix * Vᵀ) :
    (Matrix.FullSVD.mk 1 errS V).IsFullSVD H := by
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨Submonoid.one_mem _, (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).2 hV,
    fun i ↦ by dsimp [errS]; fin_cases i <;> norm_num, fun i j hij ↦ ?_, ?_⟩
  · dsimp [errS] at hij ⊢
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  · simpa [Matrix.FullSVD.eval_def] using hH

private lemma errD1_isFullSVD : errD1.IsFullSVD errH1 :=
  errD_isFullSVD (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errV1, Matrix.mul_apply, Fin.sum_univ_three])
    (by rw [Matrix.FullSVD.sigmaMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errH1, errS, errV1, Matrix.mul_apply, Fin.sum_univ_three])

private lemma errD2_isFullSVD : errD2.IsFullSVD errH2 :=
  errD_isFullSVD (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errV2, Matrix.mul_apply, Fin.sum_univ_three])
    (by rw [Matrix.FullSVD.sigmaMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errH2, errS, errV2, Matrix.mul_apply, Fin.sum_univ_three])

/-- **Erratum counterexample for equation (522) (`main.tex:521-523`)**: for $M = 1, N = 0, P = 1$,
two configurations $(\mathbf{H}_1, \mathbf{a}_1)$ and $(\mathbf{H}'_1, \mathbf{a}'_1)$ share
identical singular values $\lambda_i$, identical diagonal overlaps $\mathbf{u}_i \cdot
\mathbf{v}_i$, and identical projections $\mathbf{a}_1 \cdot \mathbf{v}_i$, yet differ under the
isotropic scalar $W(\mathbf{H}, \mathbf{a}) = \mathbf{a}_1 \cdot \mathbf{H}_1\mathbf{a}_1$
($17/5 \ne 9/5$). -/
theorem erratum_svd_invariant_list_incomplete :
    ∃ (H₁ H₂ : Fin 1 → Tensor3) (a₁ a₂ : Fin 1 → Vec3)
      (D₁ D₂ : Matrix.FullSVD 3 3) (h₁ : D₁.IsFullSVD (H₁ 0)) (h₂ : D₂.IsFullSVD (H₂ 0))
      (W : (Fin 1 → Tensor3) → (Fin 0 → Tensor3) → (Fin 1 → Vec3) → ℝ),
      IsIsotropicScalar W ∧ D₁.s = D₂.s ∧
      (∀ i : Fin 3, ⟪svdRightBasis D₁ h₁.2.1 i, svdLeftBasis D₁ h₁.1 i⟫ =
        ⟪svdRightBasis D₂ h₂.2.1 i, svdLeftBasis D₂ h₂.1 i⟫) ∧
      (∀ i : Fin 3, ⟪a₁ 0, svdLeftBasis D₁ h₁.1 i⟫ = ⟪a₂ 0, svdLeftBasis D₂ h₂.1 i⟫) ∧
      W H₁ Fin.elim0 a₁ ≠ W H₂ Fin.elim0 a₂ := by
  let W : (Fin 1 → Tensor3) → (Fin 0 → Tensor3) → (Fin 1 → Vec3) → ℝ :=
    fun H _ a ↦ ⟪a 0, WithLp.toLp 2 (H 0 *ᵥ (a 0).ofLp)⟫
  refine ⟨fun _ ↦ errH1, fun _ ↦ errH2, fun _ ↦ errVec, fun _ ↦ errVec,
    errD1, errD2, errD1_isFullSVD, errD2_isFullSVD, W, ?_, rfl, ?_, fun _ ↦ rfl, ?_⟩
  · intro Q H A a; dsimp [W]; rw [← orthActVec_ofLp, orthActTensor_mulVec, inner_orthActVec]
  · intro i; simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      svdLeftBasis_apply_ofLp, svdRightBasis_apply_ofLp, errD1, errD2, errV1, errV2]
    fin_cases i <;> norm_num [Fin.sum_univ_three]
  · dsimp [W]; simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num [errVec, errH1, errH2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Erratum counterexample for the $6N$ count in equation (521) (`main.tex:521-522`)**: even
for symmetric $\mathbf{A}_1$, $\mathbf{v}_i \cdot \mathbf{A}_1 \mathbf{u}_j$ need not equal
$\mathbf{v}_j \cdot \mathbf{A}_1 \mathbf{u}_i$, so $\{\mathbf{v}_i \cdot \mathbf{A}_r
\mathbf{u}_j\}$ contributes $9N$ rather than $6N$ components. -/
theorem erratum_svd_sym_tensor_non_symmetric_comp :
    ∃ (H₀ A₀ : Tensor3) (D : Matrix.FullSVD 3 3) (hD : D.IsFullSVD H₀),
      IsSymTensor A₀ ∧
      tensorCompLR (svdLeftBasis D hD.1) (svdRightBasis D hD.2.1) A₀ 1 2 ≠
        tensorCompLR (svdLeftBasis D hD.1) (svdRightBasis D hD.2.1) A₀ 2 1 := by
  let A₀ : Tensor3 := Matrix.diagonal ![0, (1 : ℝ), 0]
  refine ⟨errH1, A₀, errD1, errD1_isFullSVD,
    by rw [isSymTensor_iff_transpose]; simp [A₀], ?_⟩
  simp only [tensorCompLR_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    svdLeftBasis, svdRightBasis, orthActBasis_apply, orthActVec_ofLp, Matrix.mulVec,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, errD1, errV1, A₀]
  norm_num [Fin.sum_univ_three]

end Papers.arxiv_2207_09617
