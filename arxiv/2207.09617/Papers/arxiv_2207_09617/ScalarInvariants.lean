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
# Scalar-Valued Isotropic Functions and the $P$-Property

Formalization of Section 3.1 (lines 188–267) and Appendix A (lines 611–646)
of Shariff (`arXiv:2207.09617v1`).

## Main declarations

- `HasPProperty`, `hasPProperty_def`, `pProperty_perm`, `pProperty_two_equal_frame`,
  `pProperty_two_equal`, `pProperty_three_equal`: frame-independence across eigenframes of
  $\mathbf{A}_1$, permutation symmetry, and coalescence reductions (Appendix A).
- `sum_vecComp_sq_eq_one`, `appendixA_quadForm_eq_spectral`, `appendixA_quadForm_hasPProperty`,
  `appendixA_quadForm_two_equal`, `appendixA_quadForm_three_equal`: Appendix A worked example.
- `SymSpectralIndex`, `card_sym_spectral_invariants`, `fintype_card_symSpectralIndex`,
  `scalar_isotropic_iff_spectral_rep`: invariant count $3P + 6N - 3$ ($N \ge 1$) and scalar
  representation theorem.
- `tensorComp_mul`, `boehler_vec_dot`, `boehler_tr_sym`, `boehler_tr_sym_sq`,
  `boehler_tr_sym_cube`, `boehler_a_A_b`, `boehler_a_A_sq_b`: Boehler's classical invariants.
- `dyad_self_spectral_decomp`, `card_vec_spectral_invariants`,
  `card_unit_vec_spectral_invariants`, `scalar_isotropic_N0_rep`: vector-only ($N = 0$) case.
- `example1_unit_vector_sum_sq`, `example1_transverse_isotropy_rep`,
  `example2_dyad_eigenframe`, `example2_invariants_eq_classical`: Examples 1 and 2.

## Source correspondence

- `main.tex`, Section 3.1 (lines 188–267), Appendix A (lines 611–646).
-/

public section

namespace Papers.arxiv_2207_09617

open scoped Matrix RealInnerProductSpace

/-! ### Internal Eigenframe Transport and Spectral Component Helpers -/

private noncomputable def stdBasis : OrthonormalBasis (Fin 3) ℝ Vec3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private noncomputable def basisToOrth (v : OrthonormalBasis (Fin 3) ℝ Vec3) : Orth3 :=
  ⟨Matrix.of fun a i ↦ (v i).ofLp a, by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪v j, v i⟫ = if i = j then 1 else 0 := by simp only [v.inner_eq_ite, eq_comm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    simpa only [Matrix.transpose_apply, Matrix.of_apply, star_trivial] using hinner⟩

private theorem orthActVec_basisToOrth_stdBasis (v : OrthonormalBasis (Fin 3) ℝ Vec3) (i : Fin 3) :
    orthActVec (basisToOrth v) (stdBasis i) = v i := by
  ext a; simp [orthActVec_ofLp, basisToOrth, stdBasis, EuclideanSpace.basisFun_apply,
    Matrix.mulVec, dotProduct, EuclideanSpace.single]

private theorem orthActTensor_sum {ι : Type*} (Q : Orth3) (s : Finset ι) (f : ι → Tensor3) :
    orthActTensor Q (∑ i ∈ s, f i) = ∑ i ∈ s, orthActTensor Q (f i) := by
  simp [orthActTensor_def, Matrix.mul_sum, Matrix.sum_mul]

private theorem orthActVec_sum {ι : Type*} (Q : Orth3) (s : Finset ι) (f : ι → Vec3) :
    orthActVec Q (∑ i ∈ s, f i) = ∑ i ∈ s, orthActVec Q (f i) := by
  ext a; simp [orthActVec_ofLp, WithLp.ofLp_sum, Matrix.mulVec_sum]

private theorem isEigenframe_of_sum_dyad (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ) :
    IsEigenframe (∑ i : Fin 3, lam i • dyad (v i) (v i)) v lam := fun m ↦ by
  rw [Matrix.sum_mulVec]
  have hterm : ∀ n : Fin 3, (lam n • dyad (v n) (v n)) *ᵥ (v m).ofLp =
      if n = m then lam m • (v m).ofLp else 0 := fun n ↦ by
    rw [Matrix.smul_mulVec, dyad_mulVec, v.inner_eq_ite n m]; split_ifs with hnm <;> simp [hnm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem trace_dyad (u w : Vec3) : (dyad u w).trace = ⟪u, w⟫ := by
  rw [Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [dyad_apply, mul_comm]

private theorem isEigenframe_two_equal_of_third {A₀ : Tensor3}
    {v w : OrthonormalBasis (Fin 3) ℝ Vec3} {lam : Fin 3 → ℝ} (hv : IsEigenframe A₀ v lam)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hlam : lam i = lam j) (hwk : w k = v k) : IsEigenframe A₀ w lam := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all
  have hpairs : dyad (v i) (v i) + dyad (v j) (v j) = dyad (w i) (w i) + dyad (w j) (w j) := by
    have hv1 := sum_orthonormalBasis_dyad v; have hw1 := sum_orthonormalBasis_dyad w
    rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton, ← add_assoc] at hv1 hw1
    rw [hwk] at hw1; exact add_right_cancel (hv1.trans hw1.symm)
  have hA_eq : A₀ = ∑ m : Fin 3, lam m • dyad (w m) (w m) := by
    rw [hv.spectral_decomp, huniv,
      Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton, Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton, hlam, ← add_assoc, ← smul_add,
      hpairs, smul_add, add_assoc, hwk]
  rw [hA_eq]; exact isEigenframe_of_sum_dyad w lam

private theorem exists_frame_with_first (a₀ : Vec3) :
    ∃ v : OrthonormalBasis (Fin 3) ℝ Vec3, Real.sqrt ⟪a₀, a₀⟫ • v 0 = a₀ := by
  by_cases ha0 : a₀ = 0
  · exact ⟨stdBasis, by simp [ha0]⟩
  · have hpos : 0 < ⟪a₀, a₀⟫ := real_inner_self_pos.2 ha0
    have hsqrt : Real.sqrt ⟪a₀, a₀⟫ = ‖a₀‖ := by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    let u : Vec3 := (Real.sqrt ⟪a₀, a₀⟫)⁻¹ • a₀
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hsqrt,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 ha0)]
    obtain ⟨w, lam, hw⟩ := exists_eigenframe (isSymTensor_dyad_self u)
    have hlam_sum : ∑ i : Fin 3, lam i = 1 := by
      have htr : (dyad u u).trace = 1 := by
        rw [trace_dyad, real_inner_self_eq_norm_sq, hu, one_pow]
      rw [← htr, tensor_eq_sum_tensorComp w (dyad u u)]
      simp only [Matrix.trace_sum, Matrix.trace_smul, trace_dyad, w.inner_eq_ite, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [tensorComp_def, hw i, inner_smul_right]
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, lam k ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hlam_sum
    have heig := hw k; rw [dyad_mulVec] at heig
    have hvec := congrArg (WithLp.toLp 2) heig
    simp only [WithLp.toLp_ofLp, WithLp.toLp_smul] at hvec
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
    let w' : OrthonormalBasis (Fin 3) ℝ Vec3 := (w.reindex (Equiv.swap 0 k)).map
      { toFun := fun x ↦ sgn • x, map_add' := fun x y ↦ smul_add sgn x y,
        map_smul' := fun r x ↦ smul_comm sgn r x, invFun := fun x ↦ sgn • x,
        left_inv := fun x ↦ by dsimp only; rw [smul_smul, hsgn_sq, one_smul],
        right_inv := fun x ↦ by dsimp only; rw [smul_smul, hsgn_sq, one_smul],
        norm_map' := fun x ↦ by
          change ‖sgn • x‖ = ‖x‖; rw [norm_smul, Real.norm_eq_abs]
          dsimp [sgn]; split_ifs <;> norm_num }
    refine ⟨w', ?_⟩
    have hw'0 : w' 0 = u := by
      change sgn • (w.reindex (Equiv.swap 0 k)) 0 = u
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left, hc,
        ← mul_smul, hsgn_c, one_smul]
    rw [hw'0]; exact smul_inv_smul₀ (Real.sqrt_ne_zero'.2 hpos) _

/-! ### The $P$-Property and Coalescence Reductions (Appendix A) -/

/-- The $P$-property (Appendix A, `main.tex:615-632`): frame-independence of a spectral
representation function $\hat{W}(\lambda_i, A^{(r)}_{ij}, a^{(s)}_i)$ ($i \le j$) across all
orthonormal eigenframes $(v, \lambda)$ of the reference symmetric tensor $\mathbf{A}_1$. -/
def HasPProperty {K P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (A₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
    IsEigenframe A₀ v₁ lam₁ → IsEigenframe A₀ v₂ lam₂ →
    ∀ (B : Fin K → Tensor3) (a : Fin P → Vec3),
      (∀ r, IsSymTensor (B r)) →
      What lam₁ (fun r p ↦ tensorComp v₁ (B r) p.1.1 p.1.2)
        (fun s i ↦ vecComp v₁ (a s) i) =
      What lam₂ (fun r p ↦ tensorComp v₂ (B r) p.1.1 p.1.2)
        (fun s i ↦ vecComp v₂ (a s) i)

theorem hasPProperty_def {K P : ℕ}
    (What : (Fin 3 → ℝ) → (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ) :
    HasPProperty What ↔
      ∀ (A₀ : Tensor3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3) (lam₁ lam₂ : Fin 3 → ℝ),
        IsEigenframe A₀ v₁ lam₁ → IsEigenframe A₀ v₂ lam₂ →
        ∀ (B : Fin K → Tensor3) (a : Fin P → Vec3),
          (∀ r, IsSymTensor (B r)) →
          What lam₁ (fun r p ↦ tensorComp v₁ (B r) p.1.1 p.1.2)
            (fun s i ↦ vecComp v₁ (a s) i) =
          What lam₂ (fun r p ↦ tensorComp v₂ (B r) p.1.1 p.1.2)
            (fun s i ↦ vecComp v₂ (a s) i) :=
  Iff.rfl

/-- Permutation symmetry of a $P$-invariant spectral function under simultaneous relabelling of
the principal directions `(v₁, v₂, v₃)` (Appendix A, eq. `A2`). -/
theorem pProperty_perm {K P : ℕ}
    {What : (Fin 3 → ℝ) → (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ}
    (hP : HasPProperty What) (σ : Equiv.Perm (Fin 3))
    (lam : Fin 3 → ℝ) (C : Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ)
    (c : Fin P → Fin 3 → ℝ) :
    What lam C c =
      What (fun i ↦ lam (σ i))
        (fun r p ↦ C r ⟨(min (σ p.1.1) (σ p.1.2), max (σ p.1.1) (σ p.1.2)), min_le_max⟩)
        (fun s i ↦ c s (σ i)) := by
  let A₀ : Tensor3 := ∑ i : Fin 3, lam i • dyad (stdBasis i) (stdBasis i)
  let B : Fin K → Tensor3 := fun r ↦
    ∑ i : Fin 3, ∑ j : Fin 3,
      C r ⟨(min i j, max i j), min_le_max⟩ • dyad (stdBasis i) (stdBasis j)
  let a : Fin P → Vec3 := fun s ↦ ∑ i : Fin 3, c s i • stdBasis i
  have hv : IsEigenframe A₀ stdBasis lam := isEigenframe_of_sum_dyad stdBasis lam
  have hvσ : IsEigenframe A₀ (stdBasis.reindex σ.symm) (fun i ↦ lam (σ i)) := fun i ↦ by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]; exact hv (σ i)
  have hB : ∀ r, IsSymTensor (B r) := fun r ↦ by
    rw [isSymTensor_iff_transpose]; dsimp [B]; rw [Matrix.transpose_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.transpose_smul, dyad_transpose, min_comm, max_comm]
  have hcompB : ∀ r i j, tensorComp stdBasis (B r) i j =
      C r ⟨(min i j, max i j), min_le_max⟩ := fun r i j ↦ by
    dsimp [B]; rw [tensorComp_def, Matrix.sum_mulVec, WithLp.toLp_sum, inner_sum]
    have hrow : ∀ p : Fin 3, ⟪stdBasis i, WithLp.toLp 2
        ((∑ q : Fin 3, C r ⟨(min p q, max p q), min_le_max⟩ •
          dyad (stdBasis p) (stdBasis q)) *ᵥ (stdBasis j).ofLp)⟫ =
        if p = i then C r ⟨(min i j, max i j), min_le_max⟩ else 0 := fun p ↦ by
      rw [Matrix.sum_mulVec, WithLp.toLp_sum, inner_sum]
      have hcol : ∀ q : Fin 3, ⟪stdBasis i, WithLp.toLp 2
          ((C r ⟨(min p q, max p q), min_le_max⟩ •
            dyad (stdBasis p) (stdBasis q)) *ᵥ (stdBasis j).ofLp)⟫ =
          if q = j then (if p = i then C r ⟨(min i j, max i j), min_le_max⟩ else 0)
          else 0 := fun q ↦ by
        rw [Matrix.smul_mulVec, dyad_mulVec, WithLp.toLp_smul, WithLp.toLp_smul,
          inner_smul_right, inner_smul_right, stdBasis.inner_eq_ite q j, stdBasis.inner_eq_ite i p]
        split_ifs with hqj hip <;> simp_all
      simp_rw [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcompB_sub : ∀ r (p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2}),
      tensorComp stdBasis (B r) p.1.1 p.1.2 = C r p := fun r p ↦ by
    rw [hcompB]; congr 1; ext <;> [exact min_eq_left p.2; exact max_eq_right p.2]
  have hcompa : ∀ s i, vecComp stdBasis (a s) i = c s i := fun s i ↦ by
    dsimp [a]; simp only [vecComp_def, sum_inner, real_inner_smul_left, stdBasis.inner_eq_ite]
    have hinner : ∀ p : Fin 3,
        c s p * (if p = i then (1 : ℝ) else 0) = if p = i then c s i else 0 := fun p ↦ by
      split_ifs <;> simp_all
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcompB' : ∀ r (p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2}),
      tensorComp (stdBasis.reindex σ.symm) (B r) p.1.1 p.1.2 =
        C r ⟨(min (σ p.1.1) (σ p.1.2), max (σ p.1.1) (σ p.1.2)), min_le_max⟩ := fun r p ↦ by
    simp only [tensorComp_def, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact hcompB r (σ p.1.1) (σ p.1.2)
  have hcompa' : ∀ s i, vecComp (stdBasis.reindex σ.symm) (a s) i = c s (σ i) := fun s i ↦ by
    simp only [vecComp_def, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact hcompa s (σ i)
  have h := hP A₀ stdBasis (stdBasis.reindex σ.symm) lam (fun i ↦ lam (σ i)) hv hvσ B a hB
  simpa only [hcompB_sub, hcompa, hcompB', hcompa'] using h

/-- Invariance of a $P$-invariant spectral function under orthonormal basis changes within the
degenerate $(v_i, v_j)$ eigenplane (`w k = v k`) when $\lambda_i = \lambda_j$. -/
theorem pProperty_two_equal_frame {K P : ℕ}
    {What : (Fin 3 → ℝ) → (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ}
    (hP : HasPProperty What) {A₀ : Tensor3} {v w : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A₀ v lam)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hlam : lam i = lam j) (hwk : w k = v k)
    (B : Fin K → Tensor3) (a : Fin P → Vec3) (hB : ∀ r, IsSymTensor (B r)) :
    What lam (fun r p ↦ tensorComp v (B r) p.1.1 p.1.2) (fun s p ↦ vecComp v (a s) p) =
    What lam (fun r p ↦ tensorComp w (B r) p.1.1 p.1.2) (fun s p ↦ vecComp w (a s) p) :=
  hP A₀ v w lam lam hv (isEigenframe_two_equal_of_third hv hij hik hjk hlam hwk) B a hB

/-- Coalescence of two eigenvalues ($\lambda_i = \lambda_j = \lambda$ with $i, j, k$ distinct):
the spectral representation reduces to $W_{(a)}(\lambda, \lambda_k, \mathbf{v}_k)$
independent of $\mathbf{v}_i$ and $\mathbf{v}_j$ (`main.tex:630-631`). -/
theorem pProperty_two_equal {K P : ℕ}
    {What : (Fin 3 → ℝ) → (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ}
    (hP : HasPProperty What) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ Wa : ℝ → ℝ → Vec3 → (Fin K → Tensor3) → (Fin P → Vec3) → ℝ,
      ∀ (A₀ : Tensor3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
        IsEigenframe A₀ v lam → lam i = lam j →
        ∀ (B : Fin K → Tensor3) (a : Fin P → Vec3),
          (∀ r, IsSymTensor (B r)) →
          What lam (fun r p ↦ tensorComp v (B r) p.1.1 p.1.2) (fun s p ↦ vecComp v (a s) p) =
            Wa (lam i) (lam k) (v k) B a := by
  classical
  refine ⟨fun lam0 lamk uk B a ↦
    if h : ∃ w : OrthonormalBasis (Fin 3) ℝ Vec3, w k = uk then
      What (Function.update (fun _ ↦ lam0) k lamk)
        (fun r p ↦ tensorComp h.choose (B r) p.1.1 p.1.2) (fun s p ↦ vecComp h.choose (a s) p)
    else 0, ?_⟩
  intro A₀ v lam hv hlam B a hB; dsimp only; split_ifs with hex
  · have hlam_eq : Function.update (fun _ ↦ lam i) k (lam k) = lam := by
      ext m; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
    rw [hlam_eq]; exact pProperty_two_equal_frame hP hv hij hik hjk hlam hex.choose_spec B a hB
  · exact False.elim (hex ⟨v, rfl⟩)

/-- Triple coalescence ($\lambda_1 = \lambda_2 = \lambda_3 = \lambda$): the spectral
representation reduces to $W_{(b)}(\lambda)$ independent of `{v₁, v₂, v₃}`
(`main.tex:630, 632`). -/
theorem pProperty_three_equal {K P : ℕ}
    {What : (Fin 3 → ℝ) → (Fin K → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
      (Fin P → Fin 3 → ℝ) → ℝ}
    (hP : HasPProperty What) :
    ∃ Wb : ℝ → (Fin K → Tensor3) → (Fin P → Vec3) → ℝ,
      ∀ (A₀ : Tensor3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ) (lam0 : ℝ),
        IsEigenframe A₀ v lam → (∀ i, lam i = lam0) →
        ∀ (B : Fin K → Tensor3) (a : Fin P → Vec3),
          (∀ r, IsSymTensor (B r)) →
          What lam (fun r p ↦ tensorComp v (B r) p.1.1 p.1.2) (fun s p ↦ vecComp v (a s) p) =
            Wb lam0 B a := by
  refine ⟨fun lam0 B a ↦ What (fun _ ↦ lam0)
    (fun r p ↦ tensorComp stdBasis (B r) p.1.1 p.1.2)
    (fun s p ↦ vecComp stdBasis (a s) p), ?_⟩
  intro A₀ v lam lam0 hv hlam B a hB; dsimp only
  have hA₀ : A₀ = ∑ i : Fin 3, lam0 • dyad (stdBasis i) (stdBasis i) := by
    rw [hv.spectral_decomp]; simp_rw [hlam, ← Finset.smul_sum, sum_orthonormalBasis_dyad]
  exact hP A₀ v stdBasis lam (fun _ ↦ lam0) hv
    (hA₀ ▸ isEigenframe_of_sum_dyad stdBasis (fun _ ↦ lam0)) B a hB

/-! ### Appendix A Worked Example (`main.tex:634-643`) -/

/-- For any unit vector $\mathbf{a}$ and orthonormal basis $\{\mathbf{v}_1, \mathbf{v}_2,
\mathbf{v}_3\}$, $\sum_{i=1}^3 (\mathbf{a} \cdot \mathbf{v}_i)^2 = 1$ (eq. `A5` & eq. `9`). -/
theorem sum_vecComp_sq_eq_one (v : OrthonormalBasis (Fin 3) ℝ Vec3) {a : Vec3} (ha : ‖a‖ = 1) :
    ∑ i : Fin 3, (vecComp v a i) ^ 2 = 1 := by
  have hnorm : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hrepr : ⟪v.repr a, v.repr a⟫ = 1 := by rwa [v.repr.inner_map_map]
  rw [PiLp.inner_apply] at hrepr
  exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ by
    rw [OrthonormalBasis.repr_apply_apply, vecComp_def, real_inner_comm, RCLike.inner_apply,
      conj_trivial, sq]) hrepr

/-- Appendix A worked example (eq. `A4`): $\Phi(\mathbf{A}_1, \mathbf{a}) = \mathbf{a} \cdot
\mathbf{A}_1 \mathbf{a} = \sum_{i=1}^3 \lambda_i (\mathbf{a} \cdot \mathbf{v}_i)^2$. -/
theorem appendixA_quadForm_eq_spectral {A₁ : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A₁ v lam) (a : Vec3) :
    ⟪a, WithLp.toLp 2 (A₁ *ᵥ a.ofLp)⟫ = ∑ i : Fin 3, lam i * (vecComp v a i) ^ 2 := by
  rw [hv.spectral_decomp, Matrix.sum_mulVec, WithLp.toLp_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.smul_mulVec, dyad_mulVec, WithLp.toLp_smul, WithLp.toLp_smul, inner_smul_right,
      inner_smul_right, vecComp_def, real_inner_comm (v i) a]; ring

/-- The spectral expression $\sum_{i=1}^3 \lambda_i (a_i)^2$ satisfies the $P$-property
(`main.tex:643`). -/
theorem appendixA_quadForm_hasPProperty :
    HasPProperty (fun (lam : Fin 3 → ℝ)
      (_ : Fin 0 → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) (c : Fin 1 → Fin 3 → ℝ) ↦
      ∑ i : Fin 3, lam i * (c 0 i) ^ 2) := fun _ _ _ _ _ hv₁ hv₂ _ a _ ↦ by
  dsimp only
  rw [← appendixA_quadForm_eq_spectral hv₁ (a 0), ← appendixA_quadForm_eq_spectral hv₂ (a 0)]

/-- Appendix A reduction for $\lambda_1 = \lambda_2 = \lambda_0$ and unit $\mathbf{a}$ (eq. `A7`):
$\Phi = \lambda_0 + (\lambda_3 - \lambda_0)(\mathbf{a} \cdot \mathbf{v}_3)^2$. -/
theorem appendixA_quadForm_two_equal {A₁ : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A₁ v lam) {a : Vec3} (ha : ‖a‖ = 1)
    {lam0 : ℝ} (h0 : lam 0 = lam0) (h1 : lam 1 = lam0) :
    ⟪a, WithLp.toLp 2 (A₁ *ᵥ a.ofLp)⟫ = lam0 + (lam 2 - lam0) * (vecComp v a 2) ^ 2 := by
  rw [appendixA_quadForm_eq_spectral hv a, Fin.sum_univ_three, h0, h1]
  have hunit := sum_vecComp_sq_eq_one v ha; rw [Fin.sum_univ_three] at hunit
  calc
    lam0 * vecComp v a 0 ^ 2 + lam0 * vecComp v a 1 ^ 2 + lam 2 * vecComp v a 2 ^ 2
      = lam0 * (vecComp v a 0 ^ 2 + vecComp v a 1 ^ 2 + vecComp v a 2 ^ 2) +
          (lam 2 - lam0) * vecComp v a 2 ^ 2 := by ring
    _ = lam0 + (lam 2 - lam0) * vecComp v a 2 ^ 2 := by rw [hunit, mul_one]

/-- Appendix A reduction for $\lambda_1 = \lambda_2 = \lambda_3 = \lambda_0$ and unit $\mathbf{a}$
(eq. `A8`): $\Phi = \lambda_0$. -/
theorem appendixA_quadForm_three_equal {A₁ : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A₁ v lam) {a : Vec3} (ha : ‖a‖ = 1)
    {lam0 : ℝ} (h0 : lam 0 = lam0) (h1 : lam 1 = lam0) (h2 : lam 2 = lam0) :
    ⟪a, WithLp.toLp 2 (A₁ *ᵥ a.ofLp)⟫ = lam0 := by
  rw [appendixA_quadForm_two_equal hv ha h0 h1, h2]; ring

/-! ### Cardinality and Spectral Representation for $N \ge 1$ (`main.tex:204-235`) -/

/-- Index type for the irreducible spectral invariants $(\lambda_i, A^{(r)}_{ij}, a^{(s)}_i)$
($r \ge 2$, $i \le j$) of $N \ge 1$ symmetric tensors and $P$ vectors. -/
abbrev SymSpectralIndex (N P : ℕ) : Type :=
  Fin 3 ⊕ (Fin (N - 1) × { p : Fin 3 × Fin 3 // p.1 ≤ p.2 }) ⊕ (Fin P × Fin 3)

/-- Exact count $3 + 6(N - 1) + 3P = 3P + 6N - 3$ of irreducible spectral invariants for
$N \ge 1$ symmetric tensors and $P$ vectors (`main.tex:204, 229, 235`). -/
theorem card_sym_spectral_invariants {N P : ℕ} (hN : 1 ≤ N) :
    3 + 6 * (N - 1) + 3 * P = 3 * P + 6 * N - 3 := by omega

/-- Cardinality of `SymSpectralIndex N P` equals $3P + 6N - 3$ for $N \ge 1$. -/
theorem fintype_card_symSpectralIndex {N P : ℕ} (hN : 1 ≤ N) :
    Fintype.card (SymSpectralIndex N P) = 3 * P + 6 * N - 3 := by
  have htri : Fintype.card { p : Fin 3 × Fin 3 // p.1 ≤ p.2 } = 6 := by decide
  simp only [SymSpectralIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, htri]; omega

/-- Scalar-valued isotropic function representation theorem for $N \ge 1$ (`main.tex:210-242`):
$W(\mathbf{A}_r, \mathbf{a}_s)$ is scalar-valued isotropic iff there exists a $P$-invariant
spectral function $\hat{W}(\lambda_i, A^{(r)}_{ij}, a^{(s)}_i)$ ($i \le j$) of the $3P + 6N - 3$
spectral invariants representing $W$ on every orthonormal eigenframe of $\mathbf{A}_1$. -/
theorem scalar_isotropic_iff_spectral_rep {N P : ℕ} (hN : 1 ≤ N)
    (W : (Fin N → Tensor3) → (Fin P → Vec3) → ℝ) :
    (∀ (Q : Orth3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
      (∀ r, IsSymTensor (A r)) →
      W (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) = W A a) ↔
    ∃ What : (Fin 3 → ℝ) → (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
        (Fin P → Fin 3 → ℝ) → ℝ,
      HasPProperty What ∧
      ∀ (A : Fin N → Tensor3) (a : Fin P → Vec3)
        (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
        (∀ r, IsSymTensor (A r)) →
        IsEigenframe (A ⟨0, hN⟩) v lam →
        W A a = What lam
          (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
          (fun s i ↦ vecComp v (a s) i) := by
  constructor
  · intro hiso
    let Astd : (Fin 3 → ℝ) →
        (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) → Fin N → Tensor3 :=
      fun lam C r ↦
        if hr : r.1 = 0 then ∑ i : Fin 3, lam i • dyad (stdBasis i) (stdBasis i)
        else ∑ i : Fin 3, ∑ j : Fin 3,
          C ⟨r.1 - 1, by omega⟩ ⟨(min i j, max i j), min_le_max⟩ •
            dyad (stdBasis i) (stdBasis j)
    let astd : (Fin P → Fin 3 → ℝ) → Fin P → Vec3 := fun c s ↦ ∑ i : Fin 3, c s i • stdBasis i
    let What : (Fin 3 → ℝ) → (Fin (N - 1) → {p : Fin 3 × Fin 3 // p.1 ≤ p.2} → ℝ) →
        (Fin P → Fin 3 → ℝ) → ℝ :=
      fun lam C c ↦ W (Astd lam C) (astd c)
    have hrep : ∀ (A : Fin N → Tensor3) (a : Fin P → Vec3)
        (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
        (∀ r, IsSymTensor (A r)) → IsEigenframe (A ⟨0, hN⟩) v lam →
        W A a = What lam
          (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
          (fun s i ↦ vecComp v (a s) i) := by
      intro A a v lam hA hv; let Q : Orth3 := basisToOrth v
      have hA_conj : (fun r ↦ orthActTensor Q
          (Astd lam (fun r' p ↦ tensorComp v (A ⟨r'.1 + 1, by omega⟩) p.1.1 p.1.2) r)) = A := by
        funext r; dsimp [Astd]; split_ifs with hr
        · have hr0 : r = ⟨0, hN⟩ := Fin.ext hr; subst hr0
          simp only [Q, orthActTensor_sum, orthActTensor_smul, orthActTensor_dyad,
            orthActVec_basisToOrth_stdBasis]; exact hv.spectral_decomp.symm
        · have hr' : (⟨(r.1 - 1) + 1, by omega⟩ : Fin N) = r := Fin.ext (by dsimp; omega)
          simp only [Q, orthActTensor_sum, orthActTensor_smul, orthActTensor_dyad,
            orthActVec_basisToOrth_stdBasis]
          have hsym_eq : ∀ i j : Fin 3,
              tensorComp v (A ⟨r.1 - 1 + 1, by omega⟩) (min i j) (max i j) =
                tensorComp v (A r) i j := fun i j ↦ by
            rw [hr']
            rcases le_total i j with hij | hij
            · rw [min_eq_left hij, max_eq_right hij]
            · rw [min_eq_right hij, max_eq_left hij, tensorComp_symm (hA r) v i j]
          simp_rw [hsym_eq]
          exact (tensor_eq_sum_tensorComp v (A r)).symm
      have ha_conj : (fun s ↦ orthActVec Q (astd (fun s' i ↦ vecComp v (a s') i) s)) = a := by
        funext s; dsimp [astd]
        simp only [Q, orthActVec_sum, orthActVec_smul, orthActVec_basisToOrth_stdBasis]
        exact (vec_eq_sum_vecComp v (a s)).symm
      have hAstd_sym : ∀ r, IsSymTensor
          (Astd lam (fun r' p ↦ tensorComp v (A ⟨r'.1 + 1, by omega⟩) p.1.1 p.1.2) r) := by
        intro r; dsimp [Astd]; split_ifs with hr
        · rw [isSymTensor_iff_transpose, Matrix.transpose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, dyad_transpose]
        · rw [isSymTensor_iff_transpose, Matrix.transpose_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.transpose_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [Matrix.transpose_smul, dyad_transpose, min_comm, max_comm]
      calc
        W A a = W (fun r ↦ orthActTensor Q
              (Astd lam (fun r' p ↦ tensorComp v (A ⟨r'.1 + 1, by omega⟩) p.1.1 p.1.2) r))
            (fun s ↦ orthActVec Q (astd (fun s' i ↦ vecComp v (a s') i) s)) := by
              rw [hA_conj, ha_conj]
        _ = What lam (fun r p ↦ tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2)
              (fun s i ↦ vecComp v (a s) i) := hiso Q _ _ hAstd_sym
    refine ⟨What, ?_, hrep⟩
    intro A₀ v₁ v₂ lam₁ lam₂ hv₁ hv₂ B a hB
    let A : Fin N → Tensor3 := fun r ↦ if hr : r.1 = 0 then A₀ else B ⟨r.1 - 1, by omega⟩
    have hA₀_sym : IsSymTensor A₀ := by
      rw [hv₁.spectral_decomp, isSymTensor_iff_transpose, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, dyad_transpose]
    have hA_sym : ∀ r, IsSymTensor (A r) := fun r ↦ by
      dsimp [A]; split_ifs
      · exact hA₀_sym
      · exact hB _
    have h0 : A ⟨0, hN⟩ = A₀ := by simp [A]
    have h1 := hrep A a v₁ lam₁ hA_sym (h0 ▸ hv₁); have h2 := hrep A a v₂ lam₂ hA_sym (h0 ▸ hv₂)
    have hB_eq : ∀ (v : OrthonormalBasis (Fin 3) ℝ Vec3) (r : Fin (N - 1))
        (p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2}),
        tensorComp v (A ⟨r.1 + 1, by omega⟩) p.1.1 p.1.2 =
          tensorComp v (B r) p.1.1 p.1.2 := fun v r p ↦ by
      have hval : A ⟨r.1 + 1, by omega⟩ = B r := by simp [A]
      rw [hval]
    simp_rw [hB_eq] at h1 h2; exact h1.symm.trans h2
  · rintro ⟨What, _, hrep⟩ Q A a hA
    obtain ⟨v, lam, hv⟩ := exists_eigenframe (hA ⟨0, hN⟩)
    rw [hrep (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s))
          (orthActBasis Q v) lam (fun r ↦ (hA r).conj_orth Q) (hv.conj_orth Q),
        hrep A a v lam hA hv]
    simp only [tensorComp_orthAct, vecComp_orthAct]

/-! ### Explicit Expressions for Boehler's Classical Invariants (`main.tex:194-200, 223-225`) -/

/-- Spectral component product rule: $(\mathbf{A}\mathbf{B})_{pm} = \sum_{q=1}^3 A_{pq} B_{qm}$. -/
theorem tensorComp_mul (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A B : Tensor3) (p m : Fin 3) :
    tensorComp v (A * B) p m = ∑ q : Fin 3, tensorComp v A p q * tensorComp v B q m := by
  have hB : B *ᵥ (v m).ofLp = ∑ q : Fin 3, tensorComp v B q m • (v q).ofLp := by
    have hvec := vec_eq_sum_vecComp v (WithLp.toLp 2 (B *ᵥ (v m).ofLp))
    have hcomp : ∀ q : Fin 3,
        vecComp v (WithLp.toLp 2 (B *ᵥ (v m).ofLp)) q = tensorComp v B q m := fun q ↦ by
      rw [vecComp_def, tensorComp_def, real_inner_comm]
    simp_rw [hcomp] at hvec
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using congrArg WithLp.ofLp hvec
  rw [tensorComp_def, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_sum, WithLp.toLp_sum, inner_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_right, ← tensorComp_def, mul_comm]

/-- Boehler invariant $\mathbf{a}_\alpha \cdot \mathbf{a}_\beta = \sum_{i=1}^3 a^{(\alpha)}_i
a^{(\beta)}_i$ (`main.tex:194`). -/
theorem boehler_vec_dot (v : OrthonormalBasis (Fin 3) ℝ Vec3) (a b : Vec3) :
    ⟪a, b⟫ = ∑ i : Fin 3, vecComp v a i * vecComp v b i := by
  rw [← v.repr.inner_map_map a b, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, vecComp_def,
      vecComp_def, real_inner_comm (v i) a, real_inner_comm (v i) b, RCLike.inner_apply,
      conj_trivial, mul_comm]

/-- Boehler invariant $\mathrm{tr}(\mathbf{A}_i) = \sum_{p=1}^3 A^{(i)}_{pp}$ (`main.tex:195`). -/
theorem boehler_tr_sym (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A : Tensor3) :
    A.trace = ∑ p : Fin 3, tensorComp v A p p := by
  conv_lhs => rw [tensor_eq_sum_tensorComp v A]
  simp only [Matrix.trace_sum, Matrix.trace_smul, trace_dyad, v.inner_eq_ite, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Boehler invariant $\mathrm{tr}(\mathbf{A}_i^2) = \sum_{p,q=1}^3 A^{(i)}_{pq} A^{(i)}_{qp}$
(`main.tex:195`). -/
theorem boehler_tr_sym_sq (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A : Tensor3) :
    (A * A).trace = ∑ p : Fin 3, ∑ q : Fin 3, tensorComp v A p q * tensorComp v A q p := by
  rw [boehler_tr_sym v (A * A)]; simp_rw [tensorComp_mul]

/-- Boehler invariant $\mathrm{tr}(\mathbf{A}_i^3) = \sum_{p,q,m=1}^3 A^{(i)}_{pq} A^{(i)}_{qm}
A^{(i)}_{mp}$ (`main.tex:195`). -/
theorem boehler_tr_sym_cube (v : OrthonormalBasis (Fin 3) ℝ Vec3) (A : Tensor3) :
    (A * A * A).trace = ∑ p : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
      tensorComp v A p q * tensorComp v A q m * tensorComp v A m p := by
  rw [boehler_tr_sym v (A * A * A)]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tensorComp_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tensorComp_mul, Finset.sum_mul]

/-- Boehler invariant $\mathbf{a}_\alpha \cdot \mathbf{A}_i \mathbf{a}_\beta = \sum_{p,q=1}^3
a^{(\alpha)}_p A^{(i)}_{pq} a^{(\beta)}_q$ (`main.tex:197-199`). -/
theorem boehler_a_A_b (v : OrthonormalBasis (Fin 3) ℝ Vec3) (a : Vec3) (A : Tensor3) (b : Vec3) :
    ⟪a, WithLp.toLp 2 (A *ᵥ b.ofLp)⟫ =
      ∑ p : Fin 3, ∑ q : Fin 3, vecComp v a p * tensorComp v A p q * vecComp v b q := by
  have hb : b.ofLp = ∑ q : Fin 3, vecComp v b q • (v q).ofLp := by
    have hof := congrArg WithLp.ofLp (vec_eq_sum_vecComp v b)
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using hof
  rw [hb, Matrix.mulVec_sum, WithLp.toLp_sum, inner_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_right,
    boehler_vec_dot v a (WithLp.toLp 2 (A *ᵥ (v q).ofLp)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [vecComp_def]; rw [tensorComp_def v A p q, real_inner_comm _ (v p)]; ring

/-- Boehler invariant $\mathbf{a}_\alpha \cdot \mathbf{A}_i^2 \mathbf{a}_\beta =
\sum_{p,q,m=1}^3 a^{(\alpha)}_p A^{(i)}_{pq} A^{(i)}_{qm} a^{(\beta)}_m$ (`main.tex:225`). -/
theorem boehler_a_A_sq_b (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (a : Vec3) (A : Tensor3) (b : Vec3) :
    ⟪a, WithLp.toLp 2 ((A * A) *ᵥ b.ofLp)⟫ =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
        vecComp v a p * tensorComp v A p q * tensorComp v A q m * vecComp v b m := by
  rw [boehler_a_A_b v a (A * A) b]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tensorComp_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-! ### Vector-Only ($N = 0$) Spectral Representation (`main.tex:244-251`) -/

/-- Spectral decomposition $\mathbf{a}_1 \otimes \mathbf{a}_1 = \lambda \mathbf{v}_1 \otimes
\mathbf{v}_1 + 0 \mathbf{v}_2 \otimes \mathbf{v}_2 + 0 \mathbf{v}_3 \otimes \mathbf{v}_3$ with
$\lambda = \mathbf{a}_1 \cdot \mathbf{a}_1$ and $\sqrt{\lambda}\mathbf{v}_1 = \mathbf{a}_1$
(eq. `17`, `main.tex:247`). -/
theorem dyad_self_spectral_decomp (a₀ : Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (hv₀ : Real.sqrt ⟪a₀, a₀⟫ • v 0 = a₀) :
    dyad a₀ a₀ = ⟪a₀, a₀⟫ • dyad (v 0) (v 0) + (0 : ℝ) • dyad (v 1) (v 1) +
      (0 : ℝ) • dyad (v 2) (v 2) := by
  have hsq : Real.sqrt ⟪a₀, a₀⟫ * Real.sqrt ⟪a₀, a₀⟫ = ⟪a₀, a₀⟫ :=
    Real.mul_self_sqrt real_inner_self_nonneg
  ext i j
  have ha₀ : ∀ k : Fin 3, a₀.ofLp k = Real.sqrt ⟪a₀, a₀⟫ * (v 0).ofLp k := fun k ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun u : Vec3 ↦ u.ofLp k) hv₀.symm
  simp only [Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul, zero_mul, add_zero, ha₀]
  calc Real.sqrt ⟪a₀, a₀⟫ * (v 0).ofLp i * (Real.sqrt ⟪a₀, a₀⟫ * (v 0).ofLp j)
      = (Real.sqrt ⟪a₀, a₀⟫ * Real.sqrt ⟪a₀, a₀⟫) * ((v 0).ofLp i * (v 0).ofLp j) := by ring
    _ = ⟪a₀, a₀⟫ * ((v 0).ofLp i * (v 0).ofLp j) := by rw [hsq]

/-- Exact count $1 + 3(P - 1) = 3P - 2$ of irreducible spectral invariants when $N = 0$ and
$P \ge 1$ (`main.tex:248-250`). -/
theorem card_vec_spectral_invariants {P : ℕ} (hP : 1 ≤ P) : 1 + 3 * (P - 1) = 3 * P - 2 := by omega

/-- Exact count $2(P - 1) = 2P - 2$ of irreducible spectral invariants when $N = 0$ and all
$P \ge 1$ vectors are unit vectors (`main.tex:251`). -/
theorem card_unit_vec_spectral_invariants {P : ℕ} (hP : 1 ≤ P) : 2 * (P - 1) = 2 * P - 2 := by omega

/-- Vector-only ($N = 0$) scalar-valued isotropic representation theorem (`main.tex:244-250`):
for $P \ge 1$, $W(\mathbf{a}_1, \dots, \mathbf{a}_P)$ is scalar-valued isotropic iff there
exists $\hat{W}(\lambda, a^{(s)}_i)$ ($s = 2, \dots, P$) invariant under frame choices with
$\sqrt{\lambda}\mathbf{v}_1 = \mathbf{a}_1$ and representing $W$ on every such frame. -/
theorem scalar_isotropic_N0_rep {P : ℕ} (hP : 1 ≤ P) (W : (Fin P → Vec3) → ℝ) :
    (∀ (Q : Orth3) (a : Fin P → Vec3), W (fun s ↦ orthActVec Q (a s)) = W a) ↔
    ∃ What : ℝ → (Fin (P - 1) → Fin 3 → ℝ) → ℝ,
      (∀ (a : Fin P → Vec3) (v₁ v₂ : OrthonormalBasis (Fin 3) ℝ Vec3),
        Real.sqrt ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ • v₁ 0 = a ⟨0, hP⟩ →
        Real.sqrt ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ • v₂ 0 = a ⟨0, hP⟩ →
        What ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ (fun s i ↦ vecComp v₁ (a ⟨s.1 + 1, by omega⟩) i) =
        What ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ (fun s i ↦ vecComp v₂ (a ⟨s.1 + 1, by omega⟩) i)) ∧
      ∀ (a : Fin P → Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3),
        Real.sqrt ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ • v 0 = a ⟨0, hP⟩ →
        W a = What ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ (fun s i ↦ vecComp v (a ⟨s.1 + 1, by omega⟩) i) := by
  constructor
  · intro hiso
    let astd : ℝ → (Fin (P - 1) → Fin 3 → ℝ) → Fin P → Vec3 := fun lam0 c s ↦
      if hs : s.1 = 0 then Real.sqrt (max lam0 0) • stdBasis 0
      else ∑ i : Fin 3, c ⟨s.1 - 1, by omega⟩ i • stdBasis i
    let What : ℝ → (Fin (P - 1) → Fin 3 → ℝ) → ℝ := fun lam0 c ↦ W (astd lam0 c)
    have hrep : ∀ (a : Fin P → Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3),
        Real.sqrt ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ • v 0 = a ⟨0, hP⟩ →
        W a = What ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ (fun s i ↦ vecComp v (a ⟨s.1 + 1, by omega⟩) i) := by
      intro a v hv₀; let Q : Orth3 := basisToOrth v
      have ha_conj : (fun s ↦ orthActVec Q
          (astd ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫
            (fun s' i ↦ vecComp v (a ⟨s'.1 + 1, by omega⟩) i) s)) = a := by
        funext s; dsimp [astd]; split_ifs with hs
        · have hs0 : s = ⟨0, hP⟩ := Fin.ext hs; subst hs0
          rw [max_eq_left real_inner_self_nonneg, orthActVec_smul]
          simp only [Q, orthActVec_basisToOrth_stdBasis, hv₀]
        · have hs' : (⟨(s.1 - 1) + 1, by omega⟩ : Fin P) = s := Fin.ext (by dsimp; omega)
          simp only [Q, orthActVec_sum, orthActVec_smul, orthActVec_basisToOrth_stdBasis]
          rw [← vec_eq_sum_vecComp v (a ⟨(s.1 - 1) + 1, by omega⟩), hs']
      calc W a = W (fun s ↦ orthActVec Q (astd ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫
              (fun s' i ↦ vecComp v (a ⟨s'.1 + 1, by omega⟩) i) s)) := by rw [ha_conj]
        _ = What ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ (fun s i ↦ vecComp v (a ⟨s.1 + 1, by omega⟩) i) := hiso Q _
    refine ⟨What, ?_, hrep⟩
    intro a v₁ v₂ hv₁ hv₂; exact (hrep a v₁ hv₁).symm.trans (hrep a v₂ hv₂)
  · rintro ⟨What, _, hrep⟩ Q a
    have hlamQ : ⟪orthActVec Q (a ⟨0, hP⟩), orthActVec Q (a ⟨0, hP⟩)⟫ =
        ⟪a ⟨0, hP⟩, a ⟨0, hP⟩⟫ := inner_orthActVec Q _ _
    obtain ⟨v₀, hv₀⟩ := exists_frame_with_first (a ⟨0, hP⟩)
    have hvQ : Real.sqrt ⟪orthActVec Q (a ⟨0, hP⟩), orthActVec Q (a ⟨0, hP⟩)⟫ •
        (orthActBasis Q v₀) 0 = orthActVec Q (a ⟨0, hP⟩) := by
      rw [hlamQ, orthActBasis_apply, ← orthActVec_smul, hv₀]
    rw [hrep (fun s ↦ orthActVec Q (a s)) (orthActBasis Q v₀) hvQ, hrep a v₀ hv₀, hlamQ]
    simp only [vecComp_orthAct]

/-! ### Transversely Isotropic Strain Energy Examples (`main.tex:252-266`) -/

/-- Example 1 (`main.tex:255`, eq. `20`): $\sum_{i=1}^3 a_i^2 = 1$ for a unit vector
$\mathbf{a}$ and eigenframe $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of $\mathbf{U}$. -/
theorem example1_unit_vector_sum_sq (v : OrthonormalBasis (Fin 3) ℝ Vec3) {a : Vec3}
    (ha : ‖a‖ = 1) : ∑ i : Fin 3, (vecComp v a i) ^ 2 = 1 :=
  sum_vecComp_sq_eq_one v ha

/-- Example 1 (`main.tex:252-254`, eq. `19`): any scalar-valued isotropic strain energy
$\tilde{W}(\mathbf{U}, \mathbf{a})$ of a symmetric right stretch tensor $\mathbf{U}$ and
vector $\mathbf{a}$ admits a spectral representation $\hat{W}(\lambda_i, a_i)$. -/
theorem example1_transverse_isotropy_rep (Wtilde : Tensor3 → Vec3 → ℝ)
    (hiso : ∀ (Q : Orth3) (U : Tensor3) (a : Vec3),
      IsSymTensor U → Wtilde (orthActTensor Q U) (orthActVec Q a) = Wtilde U a) :
    ∃ What : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
      ∀ (U : Tensor3) (a : Vec3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ),
        IsSymTensor U → IsEigenframe U v lam →
        Wtilde U a = What lam (fun i ↦ vecComp v a i) := by
  let W : (Fin 1 → Tensor3) → (Fin 1 → Vec3) → ℝ := fun A a ↦ Wtilde (A 0) (a 0)
  have hiso' : ∀ (Q : Orth3) (A : Fin 1 → Tensor3) (a : Fin 1 → Vec3),
      (∀ r, IsSymTensor (A r)) →
      W (fun r ↦ orthActTensor Q (A r)) (fun s ↦ orthActVec Q (a s)) = W A a :=
    fun Q A a hA ↦ hiso Q (A 0) (a 0) (hA 0)
  obtain ⟨What', _, hrep⟩ := (scalar_isotropic_iff_spectral_rep (by decide : 1 ≤ 1) W).1 hiso'
  refine ⟨fun lam c ↦ What' lam (fun r ↦ Fin.elim0 r) (fun _ ↦ c), ?_⟩
  intro U a v lam hU hv; have h := hrep (fun _ ↦ U) (fun _ ↦ a) v lam (fun _ ↦ hU) hv
  have hzero : (fun (r : Fin 0) (p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2}) ↦
      tensorComp v U p.1.1 p.1.2) = fun r ↦ Fin.elim0 r :=
    funext fun r ↦ Fin.elim0 r
  rw [hzero] at h; exact h

/-- Example 2 (`main.tex:259-260`, eq. `21`): when $\mathbf{A}_1 = \mathbf{a} \otimes \mathbf{a}$
for a unit vector $\mathbf{a}$ and $\mathbf{v}_1 = \mathbf{a}$, the eigenvalues of $\mathbf{A}_1$
are $\lambda_1 = 1$ and $\lambda_2 = \lambda_3 = 0$. -/
theorem example2_dyad_eigenframe {a : Vec3}
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (hv₀ : v 0 = a) :
    IsEigenframe (dyad a a) v ![1, 0, 0] := fun i ↦ by
  rw [dyad_mulVec, ← hv₀, v.inner_eq_ite 0 i]; fin_cases i <;> simp

/-- Example 2 (`main.tex:262-266`, eqs. `23`–`24`): with $\mathbf{v}_1 = \mathbf{a}$ and
$U_{ij} = \mathbf{v}_i \cdot \mathbf{U} \mathbf{v}_j$, the five invariants $I_1, \dots, I_5$
equal $\mathrm{tr}(\mathbf{U})$, $\mathrm{tr}(\mathbf{U}^2)$, $\mathrm{tr}(\mathbf{U}^3)$,
$\mathbf{a} \cdot \mathbf{U}\mathbf{a}$, and $\mathbf{a} \cdot \mathbf{U}^2\mathbf{a}$. -/
theorem example2_invariants_eq_classical (U : Tensor3) {a : Vec3}
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (hv₀ : v 0 = a) :
    let Ucomp : Fin 3 → Fin 3 → ℝ := fun i j ↦ tensorComp v U i j
    (∑ i : Fin 3, Ucomp i i) = U.trace ∧
    (∑ i : Fin 3, ∑ j : Fin 3, Ucomp i j * Ucomp j i) = (U * U).trace ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, Ucomp i j * Ucomp j k * Ucomp k i) =
      (U * U * U).trace ∧
    Ucomp 0 0 = ⟪a, WithLp.toLp 2 (U *ᵥ a.ofLp)⟫ ∧
    (∑ i : Fin 3, Ucomp 0 i * Ucomp i 0) = ⟪a, WithLp.toLp 2 ((U * U) *ᵥ a.ofLp)⟫ := by
  dsimp only
  exact ⟨(boehler_tr_sym v U).symm, (boehler_tr_sym_sq v U).symm,
    (boehler_tr_sym_cube v U).symm, by simp [tensorComp_def, hv₀],
    by rw [← tensorComp_mul v U U 0 0, tensorComp_def, hv₀]⟩

end Papers.arxiv_2207_09617
