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
import Papers.arxiv_2207_09617.ScalarInvariants

/-!
# Vector- and Symmetric-Tensor-Valued Isotropic Functions

Formalization of Sections 3.2 and 3.3 of Shariff (`arXiv:2207.09617v1`), establishing minimal
spectral representations for vector-valued and symmetric tensor-valued $O(3)$-isotropic functions
of symmetric tensors and vectors, explicit spectral expansions of Smith's generators, coaxiality
of isotropic tensor functions of a single symmetric tensor, and eigenvalue coalescence reduction.

## Main declarations

- `symSpectralExpansion`: expansion in the six symmetric spectral basis tensors
  $\mathbf{v}_i \otimes \mathbf{v}_i$ ($i = 1,2,3$) and
  $\mathbf{v}_i \otimes \mathbf{v}_j + \mathbf{v}_j \otimes \mathbf{v}_i$ ($i < j$).
- `vector_isotropic_iff`, `isEigenframe_dyad_self`, `vector_isotropic_N0_rep`: Theorem 1 for $N
  \ge 1$ and $N = 0$.
- `smith_vec_A_mul`, `smith_vec_Asq_mul`, `smith_vec_comm_mul`: spectral expansion of Smith's
  vector generators $\mathbf{A}_i \mathbf{a}_m$, $\mathbf{A}_i^2 \mathbf{a}_m$, and
  $(\mathbf{A}_i \mathbf{A}_j - \mathbf{A}_j \mathbf{A}_i)\mathbf{a}_m$.
- `symTensor_isotropic_iff`: Theorem 2, six-basis representation of
  symmetric tensor-valued isotropic functions.
- `smith_sym_id`, `smith_sym_self`, `smith_sym_sq`, `smith_sym_anticomm`, `smith_sym_sq_anticomm`,
  `smith_sym_dyad_self`, `smith_sym_dyad_sym`, `smith_sym_dyad_vec_mul`: spectral expansion
  of Smith's symmetric tensor generators.
- `symTensor_isotropic_coaxial`, `symTensor_isotropic_coaxial_family`: Theorem 3, coaxiality and
  commutativity $\mathbf{V}\mathbf{G}(\mathbf{V}) = \mathbf{G}(\mathbf{V})\mathbf{V}$.
- `symTensor_isotropic_coalescence_two`, `symTensor_isotropic_coalescence_three`,
  `rivlin_ericksen_spectral`: Theorem 4, eigenvalue coalescence and Rivlin–Ericksen check.

## Source correspondence

- `main.tex`, Section 3.2 (`main.tex:269–310`), Section 3.3
  (`main.tex:311–438`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2207_09617

open scoped Matrix RealInnerProductSpace

/-! ### Spectral Component Algebra and Six-Basis Symmetric Expansion -/

private theorem orthActVec_sum {ι : Type*} (s : Finset ι) (Q : Orth3) (f : ι → Vec3) :
    orthActVec Q (∑ i ∈ s, f i) = ∑ i ∈ s, orthActVec Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orthActVec_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orthActVec_add, ih]

private theorem orthActTensor_sum {ι : Type*} (s : Finset ι) (Q : Orth3) (f : ι → Tensor3) :
    orthActTensor Q (∑ i ∈ s, f i) = ∑ i ∈ s, orthActTensor Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orthActTensor_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orthActTensor_add, ih]

private theorem all_isSymTensor_orthAct_iff {K : ℕ} (Q : Orth3) (A : Fin K → Tensor3) :
    (∀ r : Fin K, IsSymTensor (orthActTensor Q (A r))) ↔ (∀ r : Fin K, IsSymTensor (A r)) := by
  refine ⟨fun h r ↦ ?_, fun h r ↦ (h r).conj_orth Q⟩
  simpa [← orthActTensor_mul] using (h r).conj_orth Q⁻¹

private theorem sum_three_distinct {M : Type*} [AddCommMonoid M] {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → M) :
    ∑ r : Fin 3, f r = f i + f j + f k := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
  have hi : i ∉ ({j, k} : Finset (Fin 3)) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset (Fin 3)) := by simp [hjk]
  rw [huniv, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton, add_assoc]

private theorem mul_eq_of_mulVec_basis (v : OrthonormalBasis (Fin 3) ℝ Vec3) {A B : Tensor3}
    (h : ∀ i : Fin 3, A *ᵥ (v i).ofLp = B *ᵥ (v i).ofLp) : A = B := by
  have hmul : A * (1 : Tensor3) = B * (1 : Tensor3) := by
    rw [← sum_orthonormalBasis_dyad v, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext x y
    have hentry : ∀ M : Tensor3, (M * dyad (v i) (v i)) x y =
        (M *ᵥ (v i).ofLp) x * (v i).ofLp y := fun M ↦ by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ by rw [dyad_apply, mul_assoc]
    rw [hentry A, hentry B, h i]
  simpa using hmul

/-- Spectral vector components of $\mathbf{B}\mathbf{b}$ in an orthonormal basis
$\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$. -/
theorem vecComp_mulVec (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) (b : Vec3)
    (r : Fin 3) :
    vecComp v (WithLp.toLp 2 (B *ᵥ b.ofLp)) r =
      ∑ s : Fin 3, tensorComp v B r s * vecComp v b s := by
  have hmul : B *ᵥ b.ofLp = ∑ s : Fin 3, vecComp v b s • (B *ᵥ (v s).ofLp) := by
    conv_lhs => rw [vec_eq_sum_vecComp v b]
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have htoLp : WithLp.toLp 2 (B *ᵥ b.ofLp) =
      ∑ s : Fin 3, vecComp v b s • WithLp.toLp 2 (B *ᵥ (v s).ofLp) := by ext i; simp [hmul]
  rw [vecComp_def, real_inner_comm, htoLp, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_right, ← tensorComp_def v B r s, mul_comm]

/-- Spectral tensor components of a dyadic product $\mathbf{u} \otimes \mathbf{w}$ in an
orthonormal basis $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$. -/
theorem tensorComp_dyad (v : OrthonormalBasis (Fin 3) ℝ Vec3) (u w : Vec3) (p q : Fin 3) :
    tensorComp v (dyad u w) p q = vecComp v u p * vecComp v w q := by
  rw [tensorComp_def, vecComp_def, vecComp_def]
  have htoLp : WithLp.toLp 2 ((dyad u w) *ᵥ (v q).ofLp) = ⟪w, v q⟫ • u := by
    ext i; simp [dyad_mulVec]
  rw [htoLp, inner_smul_right, real_inner_comm (v p) u, mul_comm]

/-- Expansion of a symmetric second-order tensor in the six spectral basis tensors
$\mathbf{v}_i \otimes \mathbf{v}_i$ ($i = 1,2,3$) and
$\mathbf{v}_i \otimes \mathbf{v}_j + \mathbf{v}_j \otimes \mathbf{v}_i$ ($i < j$). -/
@[expose] noncomputable def symSpectralExpansion (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (g : Fin 3 → Fin 3 → ℝ) : Tensor3 :=
  (∑ i : Fin 3, g i i • dyad (v i) (v i)) +
    (g 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
     g 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
     g 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1)))

theorem symSpectralExpansion_def (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (g : Fin 3 → Fin 3 → ℝ) :
    symSpectralExpansion v g =
      (∑ i : Fin 3, g i i • dyad (v i) (v i)) +
        (g 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
         g 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
         g 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1))) := rfl

theorem isSymTensor_symSpectralExpansion (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (g : Fin 3 → Fin 3 → ℝ) :
    IsSymTensor (symSpectralExpansion v g) := by
  rw [symSpectralExpansion_def]
  refine IsSymTensor.add ?_ (IsSymTensor.add (IsSymTensor.add ?_ ?_) ?_)
  · rw [isSymTensor_iff_transpose, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, (isSymTensor_dyad_self (v i)).transpose_eq]
  · exact (isSymTensor_dyad_add (v 0) (v 1)).smul _
  · exact (isSymTensor_dyad_add (v 0) (v 2)).smul _
  · exact (isSymTensor_dyad_add (v 1) (v 2)).smul _

@[simp]
theorem orthActTensor_symSpectralExpansion (Q : Orth3) (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (g : Fin 3 → Fin 3 → ℝ) :
    orthActTensor Q (symSpectralExpansion v g) = symSpectralExpansion (orthActBasis Q v) g := by
  simp only [symSpectralExpansion_def, orthActTensor_sum, orthActTensor_add, orthActTensor_smul,
    orthActTensor_dyad, orthActBasis_apply]

theorem symSpectralExpansion_eq_sum (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    {g : Fin 3 → Fin 3 → ℝ} (hg : ∀ i j : Fin 3, g j i = g i j) :
    symSpectralExpansion v g = ∑ i : Fin 3, ∑ j : Fin 3, g i j • dyad (v i) (v j) := by
  rw [symSpectralExpansion_def]; simp only [Fin.sum_univ_three]
  rw [hg 1 0, hg 2 0, hg 2 1]; module

theorem tensor_eq_symSpectralExpansion (v : OrthonormalBasis (Fin 3) ℝ Vec3) {B : Tensor3}
    (hB : IsSymTensor B) :
    B = symSpectralExpansion v (tensorComp v B) := by
  rw [symSpectralExpansion_eq_sum v (tensorComp_symm hB v)]; exact tensor_eq_sum_tensorComp v B

/-! ### Section 3.2: Vector-Valued Isotropic Functions -/

/-- **Theorem 1** (Shariff, `arXiv:2207.09617v1`, Section 3.2, ):
for $N \ge 1$ symmetric tensors $\mathbf{A}_1, \ldots, \mathbf{A}_N$ and $P$ vectors
$\mathbf{a}_1, \ldots, \mathbf{a}_P$, a vector-valued function
$\mathbf{g}(\mathbf{A}_r, \mathbf{a}_s)$ is $O(3)$-isotropic if and only if for every
orthonormal eigenbasis $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of $\mathbf{A}_1$,
$$\mathbf{g}(\mathbf{A}_r, \mathbf{a}_s) =
  \sum_{i=1}^3 g_i(\mathbf{A}_r, \mathbf{a}_s, \mathbf{v}) \mathbf{v}_i$$
where the coefficients $g_i$ are $O(3)$-invariant scalar functions relative to
$(\mathbf{A}_r, \mathbf{a}_s, \mathbf{v})$. -/
theorem vector_isotropic_iff {N P : ℕ}
    (g : (Fin 0 → Tensor3) → (Fin (N + 1) → Tensor3) → (Fin P → Vec3) → Vec3) :
    (∀ (Q : Orth3) (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3),
        (∀ r : Fin (N + 1), IsSymTensor (A r)) →
          g ![] (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) =
            orthActVec Q (g ![] A a)) ↔
      ∃ (c : Fin 3 → (Fin (N + 1) → Tensor3) → (Fin P → Vec3) →
          OrthonormalBasis (Fin 3) ℝ Vec3 → ℝ),
        (∀ (i : Fin 3) (Q : Orth3) (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3)
            (v : OrthonormalBasis (Fin 3) ℝ Vec3),
          c i (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) (orthActBasis Q v) =
            c i A a v) ∧
        (∀ (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3)
            (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
          (∀ r : Fin (N + 1), IsSymTensor (A r)) → IsEigenframe (A 0) v lam →
            g ![] A a = ∑ i : Fin 3, c i A a v • v i) := by
  classical
  constructor
  · intro hg
    refine ⟨fun i A a v ↦
      if ∀ r : Fin (N + 1), IsSymTensor (A r) then vecComp v (g ![] A a) i else 0, ?_, ?_⟩
    · intro i Q A a v; dsimp only
      by_cases hA : ∀ r : Fin (N + 1), IsSymTensor (A r)
      · have hQA := (all_isSymTensor_orthAct_iff Q A).2 hA
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hQA h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hA h), hg Q A a hA, vecComp_orthAct]
      · have hQA : ¬ ∀ r : Fin (N + 1), IsSymTensor (orthActTensor Q (A r)) :=
          fun h ↦ hA ((all_isSymTensor_orthAct_iff Q A).1 h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hQA),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
    · intro A a v _ hA _; dsimp only
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
      exact vec_eq_sum_vecComp v (g ![] A a)
  · rintro ⟨c, hc_inv, hc_rep⟩ Q A a hA
    obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA 0)
    rw [hc_rep (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s))
        (orthActBasis Q v) lam (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q),
      hc_rep A a v lam hA hv]
    simp only [orthActBasis_apply, hc_inv, orthActVec_sum, orthActVec_smul]

/-- Direct corollary of `vector_isotropic_iff` when `g` satisfies `IsIsotropicVector g` on all
inputs. -/
theorem vector_isotropic_of_isIsotropicVector {N P : ℕ}
    {g : (Fin 0 → Tensor3) → (Fin (N + 1) → Tensor3) → (Fin P → Vec3) → Vec3}
    (hg : IsIsotropicVector g) (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    g ![] A a = ∑ i : Fin 3, vecComp v (g ![] A a) i • v i ∧
      ∀ (Q : Orth3) (i : Fin 3),
        vecComp (orthActBasis Q v)
          (g ![] (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s))) i =
        vecComp v (g ![] A a) i := by
  refine ⟨vec_eq_sum_vecComp v (g ![] A a), fun Q i ↦ ?_⟩
  have h0 : (fun t : Fin 0 ↦ orthActTensor Q ((![]) t)) = ![] := funext fun t ↦ Fin.elim0 t
  have hiso : g ![] (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) =
      orthActVec Q (g ![] A a) := by simpa [h0] using hg Q ![] A a
  rw [hiso, vecComp_orthAct]

private theorem exists_frame_with_first (a₀ : Vec3) :
    ∃ v : OrthonormalBasis (Fin 3) ℝ Vec3, ‖a₀‖ • v 0 = a₀ := by
  by_cases ha0 : a₀ = 0
  · exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ, by simp [ha0]⟩
  · have hnorm : ‖a₀‖ ≠ 0 := norm_ne_zero_iff.2 ha0
    let u : Vec3 := ‖a₀‖⁻¹ • a₀
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hnorm]
    obtain ⟨w, lam, hw⟩ := exists_eigenframe (isSymTensor_dyad_self u)
    have hlam_sum : ∑ i : Fin 3, lam i = 1 := by
      have htr := congrArg Matrix.trace hw.spectral_decomp
      have htd : ∀ z : Vec3, (dyad z z).trace = ‖z‖ ^ 2 := fun z ↦ by
        rw [Matrix.trace, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct]; simp [dyad_apply]
      rw [htd, hu, one_pow, Matrix.trace_sum] at htr
      simp only [Matrix.trace_smul, htd, w.orthonormal.1, one_pow, smul_eq_mul, mul_one] at htr
      exact htr.symm
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, lam k ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hlam_sum
    have hvec := congrArg (WithLp.toLp 2) (hw k)
    simp only [dyad_mulVec, WithLp.toLp_ofLp, WithLp.toLp_smul] at hvec
    let c : ℝ := (lam k)⁻¹ * ⟪u, w k⟫
    have hc : w k = c • u := by
      dsimp [c]; rw [mul_smul, hvec, smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hc_sq : c ^ 2 = 1 := by
      have hn := w.orthonormal.1 k
      rw [hc, norm_smul, Real.norm_eq_abs, hu, mul_one] at hn; rw [← sq_abs, hn, one_pow]
    let sgn : ℝ := if 0 ≤ c then 1 else -1
    have hsgn_c : sgn * c = 1 := by
      rcases sq_eq_one_iff.1 hc_sq with hc1 | hc1 <;> simp [sgn, hc1]; norm_num
    have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    refine ⟨(w.reindex (Equiv.swap 0 k)).map
      { toFun := fun x ↦ sgn • x, map_add' := smul_add sgn, map_smul' := smul_comm sgn,
        invFun := fun x ↦ sgn • x,
        left_inv := fun x ↦ by dsimp only; rw [smul_smul, hsgn_sq, one_smul],
        right_inv := fun x ↦ by dsimp only; rw [smul_smul, hsgn_sq, one_smul],
        norm_map' := fun x ↦ by
          change ‖sgn • x‖ = ‖x‖; rw [norm_smul, Real.norm_eq_abs]
          dsimp [sgn]; split_ifs <;> norm_num },
      ?_⟩
    have hw'0 : sgn • (w.reindex (Equiv.swap 0 k)) 0 = u := by
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left, hc,
        ← mul_smul, hsgn_c, one_smul]
    change ‖a₀‖ • (sgn • (w.reindex (Equiv.swap 0 k)) 0) = a₀
    rw [hw'0]; exact smul_inv_smul₀ hnorm a₀

/-- Spectral eigenframe characterization of $\mathbf{a}_1 \otimes \mathbf{a}_1$ for the
$N = 0$ case (`main.tex:246-248`, ). For $\mathbf{u} = \mathbf{0}$, every
orthonormal basis is an eigenframe with eigenvalues $(0, 0, 0)$. -/
theorem isEigenframe_dyad_self (u : Vec3)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (hv0 : ‖u‖ • v 0 = u) :
    IsEigenframe (dyad u u) v ![‖u‖ ^ 2, 0, 0] := by
  by_cases hu : u = 0
  · subst hu; intro i; fin_cases i <;> simp [dyad_mulVec]
  · have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have hv0' : v 0 = ‖u‖⁻¹ • u := by
      calc v 0 = (‖u‖⁻¹ * ‖u‖) • v 0 := by rw [inv_mul_cancel₀ hnorm, one_smul]
        _ = ‖u‖⁻¹ • u := by rw [mul_smul, hv0]
    have horth : ∀ j : Fin 3, (0 : Fin 3) ≠ j → ⟪u, v j⟫ = 0 := fun j h0j ↦ by
      have h : ⟪v 0, v j⟫ = 0 := v.orthonormal.2 h0j
      rw [hv0', inner_smul_left, starRingEnd_apply, star_trivial] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hnorm)
    intro i; fin_cases i
    · rw [Fin.zero_eta, Matrix.cons_val_zero, hv0', dyad_mulVec, inner_smul_right,
        real_inner_self_eq_norm_sq, WithLp.ofLp_smul, smul_smul]
      congr 1; field_simp
    · simp [dyad_mulVec, horth 1 (by decide)]
    · simp [dyad_mulVec, horth 2 (by decide)]

/-- **Theorem 1 ($N = 0$ case)** (Shariff, `arXiv:2207.09617v1`, Section 3.2, `main.tex:304-305`):
for $N = 0$ and $P \ge 1$ vectors $\mathbf{a}_1, \ldots, \mathbf{a}_P$, a vector-valued function
$\mathbf{g}(\mathbf{a}_s)$ is $O(3)$-isotropic if and only if for every orthonormal eigenbasis
$\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of $\mathbf{a}_1 \otimes \mathbf{a}_1$ with
eigenvalues $(\|\mathbf{a}_1\|^2, 0, 0)$, $\mathbf{g}(\mathbf{a}_s) = \sum_{i=1}^3 g_i \mathbf{v}_i$
with $O(3)$-invariant coefficients $g_i(\mathbf{a}_s, \mathbf{v})$. -/
theorem vector_isotropic_N0_rep {P : ℕ} (hP : 1 ≤ P)
    (g : (Fin 0 → Tensor3) → (Fin 0 → Tensor3) → (Fin P → Vec3) → Vec3) :
    IsIsotropicVector g ↔
      ∃ (c : Fin 3 → (Fin P → Vec3) → OrthonormalBasis (Fin 3) ℝ Vec3 → ℝ),
        (∀ (i : Fin 3) (Q : Orth3) (a : Fin P → Vec3)
            (v : OrthonormalBasis (Fin 3) ℝ Vec3),
          c i (fun s ↦ orthActVec Q (a s)) (orthActBasis Q v) = c i a v) ∧
        (∀ (a : Fin P → Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3),
          IsEigenframe (dyad (a ⟨0, hP⟩) (a ⟨0, hP⟩)) v ![‖a ⟨0, hP⟩‖ ^ 2, 0, 0] →
            g Fin.elim0 Fin.elim0 a = ∑ i : Fin 3, c i a v • v i) := by
  constructor
  · intro hg
    refine ⟨fun i a v ↦ vecComp v (g Fin.elim0 Fin.elim0 a) i, ?_, ?_⟩
    · intro i Q a v; dsimp only
      have h0 : (fun t : Fin 0 ↦ orthActTensor Q (Fin.elim0 t)) = Fin.elim0 :=
        funext fun t ↦ Fin.elim0 t
      have hiso : g Fin.elim0 Fin.elim0 (fun s ↦ orthActVec Q (a s)) =
          orthActVec Q (g Fin.elim0 Fin.elim0 a) := by
        simpa [h0] using hg Q Fin.elim0 Fin.elim0 a
      rw [hiso, vecComp_orthAct]
    · intro a v _
      exact vec_eq_sum_vecComp v (g Fin.elim0 Fin.elim0 a)
  · rintro ⟨c, hc_inv, hc_rep⟩ Q H A a
    have hH : H = Fin.elim0 := funext fun t ↦ Fin.elim0 t
    have hA : A = Fin.elim0 := funext fun r ↦ Fin.elim0 r
    have hQH : (fun t : Fin 0 ↦ orthActTensor Q t.elim0) = Fin.elim0 := funext fun t ↦ Fin.elim0 t
    rw [hH, hA, hQH]
    have hex : ∃ v : OrthonormalBasis (Fin 3) ℝ Vec3,
        IsEigenframe (dyad (a ⟨0, hP⟩) (a ⟨0, hP⟩)) v ![‖a ⟨0, hP⟩‖ ^ 2, 0, 0] := by
      by_cases ha0 : a ⟨0, hP⟩ = 0
      · refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ, ?_⟩
        rw [ha0]
        simpa using isEigenframe_dyad_self 0 (EuclideanSpace.basisFun (Fin 3) ℝ) (by simp)
      · obtain ⟨v, hv0⟩ := exists_frame_with_first (a ⟨0, hP⟩)
        exact ⟨v, isEigenframe_dyad_self (a ⟨0, hP⟩) v hv0⟩
    obtain ⟨v, hv⟩ := hex
    have hvQ : IsEigenframe (dyad (orthActVec Q (a ⟨0, hP⟩)) (orthActVec Q (a ⟨0, hP⟩)))
        (orthActBasis Q v) ![‖orthActVec Q (a ⟨0, hP⟩)‖ ^ 2, 0, 0] := by
      rw [← orthActTensor_dyad, norm_orthActVec]
      exact hv.conj_orth Q
    rw [hc_rep (fun s ↦ orthActVec Q (a s)) (orthActBasis Q v) hvQ, hc_rep a v hv]
    simp only [orthActBasis_apply, hc_inv, orthActVec_sum, orthActVec_smul]

/-- Explicit spectral expansion of Smith's vector generator $\mathbf{A}_i \mathbf{a}_m$
(`main.tex:307`). -/
theorem smith_vec_A_mul (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) (b : Vec3) :
    WithLp.toLp 2 (B *ᵥ b.ofLp) =
      ∑ r : Fin 3, (∑ s : Fin 3, tensorComp v B r s * vecComp v b s) • v r := by
  rw [vec_eq_sum_vecComp v (WithLp.toLp 2 (B *ᵥ b.ofLp))]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [vecComp_mulVec]

/-- Explicit spectral expansion of Smith's vector generator $\mathbf{A}_i^2 \mathbf{a}_m$
(`main.tex:276, 306`). -/
theorem smith_vec_Asq_mul (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) (b : Vec3) :
    WithLp.toLp 2 ((B ^ 2) *ᵥ b.ofLp) =
      ∑ r : Fin 3,
        (∑ m : Fin 3, ∑ s : Fin 3,
          tensorComp v B r m * tensorComp v B m s * vecComp v b s) • v r := by
  rw [sq, smith_vec_A_mul v (B * B) b]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; simp_rw [tensorComp_mul, Finset.sum_mul]; exact Finset.sum_comm

/-- Explicit spectral expansion of Smith's commutator vector generator
$(\mathbf{A}_i \mathbf{A}_j - \mathbf{A}_j \mathbf{A}_i)\mathbf{a}_m$ (`main.tex:276, 306`). -/
theorem smith_vec_comm_mul (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B C : Tensor3) (b : Vec3) :
    WithLp.toLp 2 ((B * C - C * B) *ᵥ b.ofLp) =
      ∑ r : Fin 3,
        (∑ m : Fin 3, ∑ s : Fin 3,
          (tensorComp v B r m * tensorComp v C m s -
            tensorComp v C r m * tensorComp v B m s) * vecComp v b s) • v r := by
  rw [smith_vec_A_mul v (B * C - C * B) b]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  have hcomp : ∀ s : Fin 3, tensorComp v (B * C - C * B) r s =
      ∑ m : Fin 3, (tensorComp v B r m * tensorComp v C m s -
        tensorComp v C r m * tensorComp v B m s) := fun s ↦ by
    have hsub : tensorComp v (B * C - C * B) r s =
        tensorComp v (B * C) r s - tensorComp v (C * B) r s := by
      simp [tensorComp_def, Matrix.sub_mulVec, inner_sub_right]
    rw [hsub, tensorComp_mul, tensorComp_mul, ← Finset.sum_sub_distrib]
  simp_rw [hcomp, Finset.sum_mul]; exact Finset.sum_comm

/-! ### Section 3.3: Symmetric Tensor-Valued Isotropic Functions -/

/-- **Theorem 2** (Shariff, `arXiv:2207.09617v1`, Section 3.3, ):
for $N \ge 1$ symmetric tensors $\mathbf{A}_1, \ldots, \mathbf{A}_N$ and $P$ vectors
$\mathbf{a}_1, \ldots, \mathbf{a}_P$, a symmetric tensor-valued function
$\mathbf{G}(\mathbf{A}_r, \mathbf{a}_s)$ is $O(3)$-isotropic if and only if for every
orthonormal eigenbasis $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of $\mathbf{A}_1$,
$$\mathbf{G}(\mathbf{A}_r, \mathbf{a}_s) = \sum_{i=1}^3 g_{ii} \mathbf{v}_i \otimes \mathbf{v}_i
  + \sum_{i < j} g_{ij}(\mathbf{v}_i \otimes \mathbf{v}_j + \mathbf{v}_j \otimes \mathbf{v}_i)$$
with symmetric $O(3)$-invariant scalar coefficients $g_{ij} = g_{ji}$. -/
theorem symTensor_isotropic_iff {N P : ℕ}
    (G : (Fin 0 → Tensor3) → (Fin (N + 1) → Tensor3) → (Fin P → Vec3) → Tensor3) :
    ((∀ (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3),
        (∀ r : Fin (N + 1), IsSymTensor (A r)) → IsSymTensor (G ![] A a)) ∧
      (∀ (Q : Orth3) (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3),
        (∀ r : Fin (N + 1), IsSymTensor (A r)) →
          G ![] (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) =
            orthActTensor Q (G ![] A a))) ↔
      ∃ (g : Fin 3 → Fin 3 → (Fin (N + 1) → Tensor3) → (Fin P → Vec3) →
          OrthonormalBasis (Fin 3) ℝ Vec3 → ℝ),
        (∀ (i j : Fin 3) (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3)
            (v : OrthonormalBasis (Fin 3) ℝ Vec3),
          g j i A a v = g i j A a v) ∧
        (∀ (i j : Fin 3) (Q : Orth3) (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3)
            (v : OrthonormalBasis (Fin 3) ℝ Vec3),
          g i j (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) (orthActBasis Q v) =
            g i j A a v) ∧
        (∀ (A : Fin (N + 1) → Tensor3) (a : Fin P → Vec3)
            (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
          (∀ r : Fin (N + 1), IsSymTensor (A r)) → IsEigenframe (A 0) v lam →
            G ![] A a = symSpectralExpansion v (fun i j ↦ g i j A a v)) := by
  classical
  constructor
  · rintro ⟨hG_sym, hG_iso⟩
    refine ⟨fun i j A a v ↦
      if ∀ r : Fin (N + 1), IsSymTensor (A r) then tensorComp v (G ![] A a) i j else 0,
      ?_, ?_, ?_⟩
    · intro i j A a v; dsimp only
      split_ifs with h1
      · exact tensorComp_symm (hG_sym A a h1) v i j
      · rfl
    · intro i j Q A a v; dsimp only
      by_cases hA : ∀ r : Fin (N + 1), IsSymTensor (A r)
      · have hQA := (all_isSymTensor_orthAct_iff Q A).2 hA
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hQA h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hA h), hG_iso Q A a hA, tensorComp_orthAct]
      · have hQA : ¬ ∀ r : Fin (N + 1), IsSymTensor (orthActTensor Q (A r)) :=
          fun h ↦ hA ((all_isSymTensor_orthAct_iff Q A).1 h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hQA),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
    · intro A a v _ hA _
      have hfn : (fun i j ↦
          if ∀ r : Fin (N + 1), IsSymTensor (A r) then tensorComp v (G ![] A a) i j else 0) =
          tensorComp v (G ![] A a) := by
        ext i j; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
      rw [hfn]; exact tensor_eq_symSpectralExpansion v (hG_sym A a hA)
  · rintro ⟨g, _, hg_inv, hg_rep⟩
    refine ⟨?_, ?_⟩
    · intro A a hA; obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA 0)
      rw [hg_rep A a v lam hA hv]; exact isSymTensor_symSpectralExpansion v _
    · intro Q A a hA; obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA 0)
      rw [hg_rep (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s))
          (orthActBasis Q v) lam (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q),
        hg_rep A a v lam hA hv, orthActTensor_symSpectralExpansion]
      congr 1; ext i j; exact hg_inv i j Q A a v

/-- Explicit expansion of Smith's anticommutator symmetric generator
$\mathbf{A}_i \mathbf{A}_j + \mathbf{A}_j \mathbf{A}_i$ in the six spectral basis tensors
(`main.tex:358-361`). -/
theorem smith_sym_anticomm {B C : Tensor3} (hB : IsSymTensor B) (hC : IsSymTensor C)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    B * C + C * B = symSpectralExpansion v (fun p q ↦
      ∑ m : Fin 3, (tensorComp v B p m * tensorComp v C m q +
        tensorComp v C p m * tensorComp v B m q)) := by
  have hsym : IsSymTensor (B * C + C * B) := by
    rw [isSymTensor_iff_transpose, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, hB.transpose_eq, hC.transpose_eq, add_comm]
  rw [tensor_eq_symSpectralExpansion v hsym]; congr 1; ext p q
  have hadd : tensorComp v (B * C + C * B) p q =
      tensorComp v (B * C) p q + tensorComp v (C * B) p q := by
    simp [tensorComp_def, Matrix.add_mulVec, inner_add_right]
  rw [hadd, tensorComp_mul, tensorComp_mul, ← Finset.sum_add_distrib]

/-- Explicit expansion of the identity tensor $\mathbf{I}$ in the six spectral basis tensors
(`main.tex:318, 356`). -/
theorem smith_sym_id (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    (1 : Tensor3) = symSpectralExpansion v (fun p q ↦ if p = q then 1 else 0) := by
  rw [symSpectralExpansion_def]; simp [sum_orthonormalBasis_dyad v]

/-- Explicit expansion of Smith's symmetric tensor generator $\mathbf{A}_i$ in the six spectral
basis tensors (`main.tex:318, 356`). -/
theorem smith_sym_self {B : Tensor3} (hB : IsSymTensor B)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    B = symSpectralExpansion v (fun p q ↦ tensorComp v B p q) :=
  tensor_eq_symSpectralExpansion v hB

/-- Explicit expansion of Smith's squared symmetric tensor generator $\mathbf{A}_i^2$ in the six
spectral basis tensors (`main.tex:318, 356`). -/
theorem smith_sym_sq {B : Tensor3} (hB : IsSymTensor B)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    B * B = symSpectralExpansion v (fun p q ↦
      ∑ m : Fin 3, tensorComp v B p m * tensorComp v B m q) := by
  have hsym : IsSymTensor (B * B) := by
    rw [isSymTensor_iff_transpose, Matrix.transpose_mul, hB.transpose_eq]
  rw [tensor_eq_symSpectralExpansion v hsym]; congr 1; ext p q; exact tensorComp_mul v B B p q

/-- Explicit expansion of Smith's cubic anticommutator generator
$\mathbf{A}_i^2 \mathbf{A}_j + \mathbf{A}_j \mathbf{A}_i^2$ in the six spectral basis tensors
(`main.tex:319, 356`). -/
theorem smith_sym_sq_anticomm {B C : Tensor3} (hB : IsSymTensor B) (hC : IsSymTensor C)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    B * B * C + C * (B * B) = symSpectralExpansion v (fun p q ↦
      ∑ m : Fin 3, ∑ n : Fin 3,
        (tensorComp v B p m * tensorComp v B m n * tensorComp v C n q +
          tensorComp v C p m * tensorComp v B m n * tensorComp v B n q)) := by
  have hBsq : IsSymTensor (B * B) := by
    rw [isSymTensor_iff_transpose, Matrix.transpose_mul, hB.transpose_eq]
  rw [smith_sym_anticomm hBsq hC v]; congr 1; ext p q
  simp only [Finset.sum_add_distrib, tensorComp_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1; exact Finset.sum_comm

/-- Explicit expansion of Smith's vector dyad $\mathbf{a}_m \otimes \mathbf{a}_m$ in the six
spectral basis tensors (`main.tex:320, 356`). -/
theorem smith_sym_dyad_self (v : OrthonormalBasis (Fin 3) ℝ Vec3) (b : Vec3) :
    dyad b b = symSpectralExpansion v (fun p q ↦ vecComp v b p * vecComp v b q) := by
  rw [tensor_eq_symSpectralExpansion v (isSymTensor_dyad_self b)]
  congr 1; ext p q; exact tensorComp_dyad v b b p q

/-- Explicit expansion of Smith's symmetrized vector dyad
$\mathbf{a}_m \otimes \mathbf{a}_n + \mathbf{a}_n \otimes \mathbf{a}_m$ in the six spectral basis
tensors (`main.tex:320, 356`). -/
theorem smith_sym_dyad_sym (v : OrthonormalBasis (Fin 3) ℝ Vec3) (b c : Vec3) :
    dyad b c + dyad c b =
      symSpectralExpansion v (fun p q ↦
        vecComp v b p * vecComp v c q + vecComp v c p * vecComp v b q) := by
  rw [tensor_eq_symSpectralExpansion v (isSymTensor_dyad_add b c)]; congr 1; ext p q
  have hadd : tensorComp v (dyad b c + dyad c b) p q =
      tensorComp v (dyad b c) p q + tensorComp v (dyad c b) p q := by
    simp [tensorComp_def, Matrix.add_mulVec, inner_add_right]
  rw [hadd, tensorComp_dyad, tensorComp_dyad]

/-- Explicit expansion of Smith's vector-tensor symmetrized dyad
$\mathbf{a}_m \otimes \mathbf{A}_i \mathbf{a}_m + \mathbf{A}_i \mathbf{a}_m \otimes \mathbf{a}_m$
in the six spectral basis tensors (`main.tex:321, 356`). -/
theorem smith_sym_dyad_vec_mul (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) (b : Vec3) :
    dyad b (WithLp.toLp 2 (B *ᵥ b.ofLp)) + dyad (WithLp.toLp 2 (B *ᵥ b.ofLp)) b =
      symSpectralExpansion v (fun p q ↦
        ∑ m : Fin 3,
          (vecComp v b p * tensorComp v B q m * vecComp v b m +
            tensorComp v B p m * vecComp v b m * vecComp v b q)) := by
  rw [smith_sym_dyad_sym v b (WithLp.toLp 2 (B *ᵥ b.ofLp))]; congr 1; ext p q
  simp only [vecComp_mulVec, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

/-! ### Coaxiality and Eigenvalue Coalescence (Theorems 3 and 4) -/

private theorem householderReflect_orthActVec (u : Vec3) (hu : ‖u‖ = 1) (w : Vec3) :
    orthActVec (householderReflect u hu) w = (2 * ⟪u, w⟫) • u - w := by
  ext i
  rw [orthActVec_ofLp, householderReflect_val, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dyad_mulVec, Matrix.one_mulVec]
  change 2 * (⟪u, w⟫ * u.ofLp i) - w.ofLp i = (2 * ⟪u, w⟫) * u.ofLp i - w.ofLp i
  ring

private theorem householderReflect_comm_of_eigenvector {V : Tensor3} (hV : IsSymTensor V)
    {u : Vec3} (hu : ‖u‖ = 1) {lam : ℝ} (heig : V *ᵥ u.ofLp = lam • u.ofLp) :
    orthActTensor (householderReflect u hu) V = V := by
  have hQ_sym : (householderReflect u hu).1ᵀ = (householderReflect u hu).1 := by
    rw [householderReflect_val, Matrix.transpose_sub, Matrix.transpose_smul,
      (isSymTensor_dyad_self u).transpose_eq, Matrix.transpose_one]
  have hQ_sq : (householderReflect u hu).1 * (householderReflect u hu).1 = 1 := by
    have horth : (householderReflect u hu).1 * (householderReflect u hu).1ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).1 (householderReflect u hu).2
    rwa [hQ_sym] at horth
  have hdyad_V : dyad u u * V = lam • dyad u u := by
    ext a b; simp only [Matrix.mul_apply, dyad_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ x : Fin 3, u.ofLp a * u.ofLp x * V x b = u.ofLp a * (V *ᵥ u.ofLp) b := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hVxb : V x b = V b x := by
        simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hV.transpose_eq x) b).symm
      rw [hVxb]; ring
    rw [hsum, heig, Pi.smul_apply, smul_eq_mul]; ring
  have hV_dyad : V * dyad u u = lam • dyad u u := by
    ext a b; simp only [Matrix.mul_apply, dyad_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ x : Fin 3, V a x * (u.ofLp x * u.ofLp b) = (V *ᵥ u.ofLp) a * u.ofLp b := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, heig, Pi.smul_apply, smul_eq_mul]; ring
  have hcomm : (householderReflect u hu).1 * V = V * (householderReflect u hu).1 := by
    rw [householderReflect_val, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, hdyad_V, hV_dyad, Matrix.one_mul, Matrix.mul_one]
  rw [orthActTensor_def, hQ_sym, hcomm, Matrix.mul_assoc, hQ_sq, Matrix.mul_one]

private theorem householderReflect_eigenvector_of_fixed {G : Tensor3} {u : Vec3} (hu : ‖u‖ = 1)
    (hG : orthActTensor (householderReflect u hu) G = G) :
    G *ᵥ u.ofLp = ⟪u, WithLp.toLp 2 (G *ᵥ u.ofLp)⟫ • u.ofLp := by
  have hGu : orthActVec (householderReflect u hu) (WithLp.toLp 2 (G *ᵥ u.ofLp)) =
      WithLp.toLp 2 (G *ᵥ u.ofLp) := by
    have hmul := congr_arg (WithLp.toLp 2) (orthActTensor_mulVec (householderReflect u hu) G u)
    rw [householderReflect_self, hG] at hmul; exact hmul.symm
  rw [householderReflect_orthActVec] at hGu
  ext i
  have hi := congr_fun (congr_arg WithLp.ofLp hGu) i
  change (2 * ⟪u, WithLp.toLp 2 (G *ᵥ u.ofLp)⟫) * u.ofLp i - (G *ᵥ u.ofLp) i =
    (G *ᵥ u.ofLp) i at hi
  simp only [Pi.smul_apply, smul_eq_mul]; linarith

/-- **Theorem 3** (Shariff, `arXiv:2207.09617v1`, Section 3.3, `main.tex:385-405`):
if $\mathbf{G}(\mathbf{V})$ is an isotropic tensor function of a symmetric tensor $\mathbf{V}$,
then every orthonormal eigenframe $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of $\mathbf{V}$
is an eigenframe of $\mathbf{G}(\mathbf{V})$ with eigenvalues
$t_{ii} = \mathbf{v}_i \cdot \mathbf{G}(\mathbf{V})\mathbf{v}_i$,
$\mathbf{G}(\mathbf{V}) = \sum_{i=1}^3 t_{ii} \mathbf{v}_i \otimes \mathbf{v}_i$ is coaxial with
$\mathbf{V}$, and $\mathbf{V}\mathbf{G}(\mathbf{V}) = \mathbf{G}(\mathbf{V})\mathbf{V}$. -/
theorem symTensor_isotropic_coaxial {G : Tensor3 → Tensor3}
    (hG : ∀ (Q : Orth3) (V : Tensor3), IsSymTensor V →
      G (orthActTensor Q V) = orthActTensor Q (G V))
    {V : Tensor3} (hV : IsSymTensor V) {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe V v lam) :
    IsEigenframe (G V) v (fun i ↦ tensorComp v (G V) i i) ∧
      G V = ∑ i : Fin 3, tensorComp v (G V) i i • dyad (v i) (v i) ∧
      V * G V = G V * V := by
  have heigG : IsEigenframe (G V) v (fun i ↦ tensorComp v (G V) i i) := by
    intro i; have hi_norm : ‖v i‖ = 1 := v.orthonormal.1 i
    have hQG : orthActTensor (householderReflect (v i) hi_norm) (G V) = G V := by
      rw [← hG (householderReflect (v i) hi_norm) V hV,
        householderReflect_comm_of_eigenvector hV hi_norm (hv i)]
    exact householderReflect_eigenvector_of_fixed hi_norm hQG
  refine ⟨heigG, heigG.spectral_decomp, mul_eq_of_mulVec_basis v fun i ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heigG i, hv i,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hv i, heigG i, smul_smul, smul_smul, mul_comm]

/-- Family-indexed version of Theorem 3 (`symTensor_isotropic_coaxial`) for
`IsIsotropicTensor` with $M = 0$, $N = 1$, $P = 0$. -/
theorem symTensor_isotropic_coaxial_family
    {G : (Fin 0 → Tensor3) → (Fin 1 → Tensor3) → (Fin 0 → Vec3) → Tensor3}
    (hG : IsIsotropicTensor G) {V : Tensor3} (hV : IsSymTensor V)
    {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ} (hv : IsEigenframe V v lam) :
    IsEigenframe (G ![] ![V] ![]) v (fun i ↦ tensorComp v (G ![] ![V] ![]) i i) ∧
      G ![] ![V] ![] = ∑ i : Fin 3, tensorComp v (G ![] ![V] ![]) i i • dyad (v i) (v i) ∧
      V * G ![] ![V] ![] = G ![] ![V] ![] * V := by
  refine symTensor_isotropic_coaxial (G := fun W ↦ G ![] ![W] ![]) ?_ hV hv
  intro Q W _
  have hQ0 : (fun t : Fin 0 ↦ orthActTensor Q ((![]) t)) = ![] := funext fun t ↦ Fin.elim0 t
  have hQ1 : (fun r : Fin 1 ↦ orthActTensor Q ((![W]) r)) = ![orthActTensor Q W] := by
    ext r; fin_cases r; rfl
  have hQa : (fun s : Fin 0 ↦ orthActVec Q ((![]) s)) = ![] := funext fun s ↦ Fin.elim0 s
  have hiso := hG Q ![] ![W] ![]
  rwa [hQ0, hQ1, hQa] at hiso

private theorem swap_reflection_orthActTensor_eq {V : Tensor3}
    {v : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ} (hv : IsEigenframe V v lam)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlam : lam i = lam j) :
    ∃ (Q : Orth3),
      orthActVec Q (v i) = -v j ∧
      orthActVec Q (v j) = -v i ∧
      orthActVec Q (v k) = -v k ∧
      orthActTensor Q V = V := by
  set u : Vec3 := (1 / Real.sqrt 2) • (v i - v j)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hinv2 : 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) = 1 := by
    calc 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 := by rw [hsq2]; norm_num
  have hii : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, v.orthonormal.1 i, one_pow]
  have hjj : ⟪v j, v j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, v.orthonormal.1 j, one_pow]
  have huu : ⟪u, u⟫ = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      inner_sub_left, inner_sub_right, hii, hjj, v.orthonormal.2 hij, v.orthonormal.2 hij.symm]
    calc (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 - 0) - (1 / Real.sqrt 2) * (0 - 1))
        = 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) := by ring
      _ = 1 := hinv2
  have hu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg u) zero_le_one).1
    (by rw [← real_inner_self_eq_norm_sq, huu, one_pow])
  have hQvi : orthActVec (householderReflect u hu) (v i) = -v j := by
    have hinner : ⟪u, v i⟫ = 1 / Real.sqrt 2 := by
      simp [u, inner_smul_left, inner_sub_left, v.orthonormal.2 hij.symm]
    rw [householderReflect_orthActVec, hinner, smul_smul, mul_assoc, hinv2, one_smul]; abel
  have hQvj : orthActVec (householderReflect u hu) (v j) = -v i := by
    have hinner : ⟪u, v j⟫ = -(1 / Real.sqrt 2) := by
      simp [u, inner_smul_left, inner_sub_left, v.orthonormal.2 hij]
    have hc : 2 * -(1 / Real.sqrt 2) * (1 / Real.sqrt 2) = -1 := by linarith
    rw [householderReflect_orthActVec, hinner, smul_smul, hc]; module
  have hQvk : orthActVec (householderReflect u hu) (v k) = -v k := by
    have hinner : ⟪u, v k⟫ = 0 := by
      simp [u, inner_smul_left, inner_sub_left, v.orthonormal.2 hik, v.orthonormal.2 hjk]
    rw [householderReflect_orthActVec, hinner, mul_zero, zero_smul, zero_sub]
  refine ⟨householderReflect u hu, hQvi, hQvj, hQvk, ?_⟩
  have hdyad_neg : ∀ w : Vec3, dyad (-w) (-w) = dyad w w := fun w ↦ by
    ext a b; simp [dyad_apply]
  conv_lhs => rw [hv.spectral_decomp, orthActTensor_sum]
  conv_rhs => rw [hv.spectral_decomp]
  rw [sum_three_distinct hij hik hjk, sum_three_distinct hij hik hjk]
  simp only [orthActTensor_smul, orthActTensor_dyad,
    hQvi, hQvj, hQvk, hdyad_neg, hlam]
  module

/-- **Theorem 4(a)** (Shariff, `arXiv:2207.09617v1`, Section 3.3, `main.tex:412-415`):
if $\mathbf{G}(\mathbf{V})$ is an isotropic tensor function of a symmetric tensor $\mathbf{V}$
with eigenvalues $\lambda_i$ and orthonormal eigenbasis
$\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$, and $\lambda_i = \lambda_j$ for distinct
$i, j, k \in \{1, 2, 3\}$ (in particular when $\lambda_i = \lambda_j \ne \lambda_k$), then
$t_i = t_j$ and
$$\mathbf{G}(\mathbf{V}) = t_i \mathbf{I} + (t_k - t_i)\mathbf{v}_k \otimes \mathbf{v}_k.$$ -/
theorem symTensor_isotropic_coalescence_two {G : Tensor3 → Tensor3}
    (hG : ∀ (Q : Orth3) (V : Tensor3), IsSymTensor V →
      G (orthActTensor Q V) = orthActTensor Q (G V))
    {V : Tensor3} (hV : IsSymTensor V) {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe V v lam)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlam : lam i = lam j) :
    tensorComp v (G V) i i = tensorComp v (G V) j j ∧
      G V = tensorComp v (G V) i i • (1 : Tensor3) +
        (tensorComp v (G V) k k - tensorComp v (G V) i i) • dyad (v k) (v k) := by
  obtain ⟨Q, hQvi, _, _, hQV⟩ := swap_reflection_orthActTensor_eq hv hij hik hjk hlam
  have hQG : orthActTensor Q (G V) = G V := by rw [← hG Q V hV, hQV]
  have htij : tensorComp v (G V) i i = tensorComp v (G V) j j := by
    have hmul : WithLp.toLp 2 ((orthActTensor Q (G V)) *ᵥ (orthActVec Q (v i)).ofLp) =
        orthActVec Q (WithLp.toLp 2 ((G V) *ᵥ (v i).ofLp)) := by
      apply WithLp.ofLp_injective 2; exact orthActTensor_mulVec Q (G V) (v i)
    have hneg : WithLp.toLp 2 ((G V) *ᵥ (-v j).ofLp) =
        -WithLp.toLp 2 ((G V) *ᵥ (v j).ofLp) := by
      apply WithLp.ofLp_injective 2
      have hof : (-v j).ofLp = -(v j).ofLp := rfl
      rw [WithLp.ofLp_toLp, hof, Matrix.mulVec_neg]; rfl
    calc tensorComp v (G V) i i
        = ⟪orthActVec Q (v i), orthActVec Q (WithLp.toLp 2 ((G V) *ᵥ (v i).ofLp))⟫ :=
          (inner_orthActVec Q _ _).symm
      _ = ⟪-v j, WithLp.toLp 2 ((G V) *ᵥ (-v j).ofLp)⟫ := by rw [← hmul, hQG, hQvi]
      _ = tensorComp v (G V) j j := by rw [hneg, inner_neg_left, inner_neg_right, neg_neg]; rfl
  refine ⟨htij, ?_⟩
  have hsum_id : dyad (v i) (v i) + dyad (v j) (v j) + dyad (v k) (v k) = 1 := by
    rw [← sum_three_distinct hij hik hjk (fun r ↦ dyad (v r) (v r)), sum_orthonormalBasis_dyad v]
  conv_lhs => rw [(symTensor_isotropic_coaxial hG hV hv).2.1]
  rw [sum_three_distinct hij hik hjk, ← htij, ← hsum_id]; module

/-- **Theorem 4(b)** (Shariff, `arXiv:2207.09617v1`, Section 3.3, `main.tex:416-419`):
when all three eigenvalues of $\mathbf{V}$ coincide ($\lambda_1 = \lambda_2 = \lambda_3$),
then $t_1 = t_2 = t_3$ and $\mathbf{G}(\mathbf{V}) = t_1 \mathbf{I}$. -/
theorem symTensor_isotropic_coalescence_three {G : Tensor3 → Tensor3}
    (hG : ∀ (Q : Orth3) (V : Tensor3), IsSymTensor V →
      G (orthActTensor Q V) = orthActTensor Q (G V))
    {V : Tensor3} (hV : IsSymTensor V) {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe V v lam)
    (h01 : lam 0 = lam 1) (h12 : lam 1 = lam 2) :
    (tensorComp v (G V) 0 0 = tensorComp v (G V) 1 1 ∧
      tensorComp v (G V) 1 1 = tensorComp v (G V) 2 2) ∧
      G V = tensorComp v (G V) 0 0 • (1 : Tensor3) := by
  have ht01 := (symTensor_isotropic_coalescence_two hG hV hv
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2) h01).1
  have ht12 := (symTensor_isotropic_coalescence_two hG hV hv
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (2 : Fin 3) ≠ 0) h12).1
  refine ⟨⟨ht01, ht12⟩, ?_⟩
  conv_lhs => rw [(symTensor_isotropic_coaxial hG hV hv).2.1]
  rw [Fin.sum_univ_three, ← ht12, ← ht01]
  have h1 := sum_orthonormalBasis_dyad v
  rw [Fin.sum_univ_three] at h1
  rw [← h1]; module

/-- Spectral representation of the Rivlin–Ericksen polynomial
$\mathbf{G}(\mathbf{V}) = \phi_0 \mathbf{I} + \phi_1 \mathbf{V} + \phi_2 \mathbf{V}^2$
(`main.tex:433-437`), verifying $t_i = \phi_0 + \phi_1 \lambda_i + \phi_2 \lambda_i^2$. -/
theorem rivlin_ericksen_spectral {V : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe V v lam) (phi₀ phi₁ phi₂ : ℝ) :
    phi₀ • (1 : Tensor3) + phi₁ • V + phi₂ • V ^ 2 =
      ∑ i : Fin 3, (phi₀ + phi₁ * lam i + phi₂ * lam i ^ 2) • dyad (v i) (v i) := by
  have hV2_eig : IsEigenframe (V ^ 2) v (fun i ↦ lam i ^ 2) := fun i ↦ by
    rw [sq, ← Matrix.mulVec_mulVec, hv i, Matrix.mulVec_smul, hv i, smul_smul, ← sq]
  rw [← sum_orthonormalBasis_dyad v, hV2_eig.spectral_decomp, hv.spectral_decomp,
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by module

/-- A Rivlin–Ericksen polynomial $\phi_0(\mathbf{V})\mathbf{I} + \phi_1(\mathbf{V})\mathbf{V} +
\phi_2(\mathbf{V})\mathbf{V}^2$ with $O(3)$-invariant scalar coefficients is an isotropic
tensor function. -/
theorem rivlin_ericksen_isIsotropicTensor {phi₀ phi₁ phi₂ : Tensor3 → ℝ}
    (h0 : ∀ (Q : Orth3) (V : Tensor3), phi₀ (orthActTensor Q V) = phi₀ V)
    (h1 : ∀ (Q : Orth3) (V : Tensor3), phi₁ (orthActTensor Q V) = phi₁ V)
    (h2 : ∀ (Q : Orth3) (V : Tensor3), phi₂ (orthActTensor Q V) = phi₂ V)
    (Q : Orth3) (V : Tensor3) :
    phi₀ (orthActTensor Q V) • (1 : Tensor3) +
        phi₁ (orthActTensor Q V) • orthActTensor Q V +
        phi₂ (orthActTensor Q V) • (orthActTensor Q V) ^ 2 =
      orthActTensor Q (phi₀ V • (1 : Tensor3) + phi₁ V • V + phi₂ V • V ^ 2) := by
  have hQ : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).1 Q.2
  have hQ' : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
  have hone : orthActTensor Q (1 : Tensor3) = 1 := by simp [orthActTensor_def, hQ]
  have hsq : (orthActTensor Q V) ^ 2 = orthActTensor Q (V ^ 2) := by
    simp only [sq, orthActTensor_def]
    calc Q.1 * V * Q.1ᵀ * (Q.1 * V * Q.1ᵀ)
        = Q.1 * V * (Q.1ᵀ * Q.1) * V * Q.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q.1 * (V * V) * Q.1ᵀ := by rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h0, h1, h2, orthActTensor_add, orthActTensor_add, orthActTensor_smul,
    orthActTensor_smul, orthActTensor_smul, hone, hsq]

end Papers.arxiv_2207_09617
