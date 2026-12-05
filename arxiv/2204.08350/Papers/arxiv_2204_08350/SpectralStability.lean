module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.LaplacianConjugacy
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sylvester's Law of Inertia, Spectral Stability Preservation, and Acyclic Couplings

Formalization of characteristic-polynomial eigenvalue counts, Sylvester's law of inertia for
finite-dimensional real inner product spaces and real symmetric matrices, preservation of ODE
equilibria and linearized eigenvalue signatures under pre- and post-multiplication by a symmetric
positive-definite operator, symmetry of the Fréchet derivative of componentwise maps and their
canonical/subspace representatives, and the acyclic (`\mathrm{ker}\,B_{d + 1} = 0`) equilibrium and
stability bijection together with a concrete intended-domain verification on the two-triangle
diamond complex (Section 4 of `arXiv:2204.08350v1`). All results are proved under standard Lean
axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace Matrix

universe u

/-! ### 1. Eigenvalue counts and similarity invariance -/

section EigenvalueCounts

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Predicate that a real linear endomorphism has only real eigenvalues (its characteristic
polynomial splits over `ℝ`). -/
def HasOnlyRealEigenvalues (T : V →ₗ[ℝ] V) : Prop :=
  T.charpoly.Splits

/-- Definitional unfolding of `HasOnlyRealEigenvalues`. -/
theorem hasOnlyRealEigenvalues_def (T : V →ₗ[ℝ] V) :
    HasOnlyRealEigenvalues T ↔ T.charpoly.Splits := Iff.rfl

/-- Characterization of `HasOnlyRealEigenvalues`. -/
@[simp, grind =] theorem hasOnlyRealEigenvalues_iff {T : V →ₗ[ℝ] V} :
    HasOnlyRealEigenvalues T ↔ T.charpoly.Splits := Iff.rfl

/-- Number of strictly positive real eigenvalues (counted with algebraic multiplicity) of `T`. -/
def posEigenvalueCount (T : V →ₗ[ℝ] V) : ℕ :=
  (T.charpoly.roots.filter (0 < ·)).card

/-- Definitional unfolding of `posEigenvalueCount`. -/
theorem posEigenvalueCount_def (T : V →ₗ[ℝ] V) :
    posEigenvalueCount T = (T.charpoly.roots.filter (0 < ·)).card := by rfl

/-- Number of zero eigenvalues (counted with algebraic multiplicity) of `T`. -/
def zeroEigenvalueCount (T : V →ₗ[ℝ] V) : ℕ :=
  (T.charpoly.roots.filter (· = 0)).card

/-- Definitional unfolding of `zeroEigenvalueCount`. -/
theorem zeroEigenvalueCount_def (T : V →ₗ[ℝ] V) :
    zeroEigenvalueCount T = (T.charpoly.roots.filter (· = 0)).card := by rfl

/-- Number of strictly negative real eigenvalues (counted with algebraic multiplicity) of `T`. -/
def negEigenvalueCount (T : V →ₗ[ℝ] V) : ℕ :=
  (T.charpoly.roots.filter (· < 0)).card

/-- Definitional unfolding of `negEigenvalueCount`. -/
theorem negEigenvalueCount_def (T : V →ₗ[ℝ] V) :
    negEigenvalueCount T = (T.charpoly.roots.filter (· < 0)).card := by rfl

private lemma multiset_card_trichotomy (s : Multiset ℝ) :
    (s.filter (0 < ·)).card + (s.filter (· = 0)).card + (s.filter (· < 0)).card = s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have h1 : ¬ (0 < a) := not_lt.mpr hlt.le
      have h2 : a ≠ 0 := hlt.ne
      simp [hlt, h1, h2]; omega
    · simp; omega
    · have h1 : a ≠ 0 := hgt.ne'
      have h2 : ¬ (a < 0) := not_lt.mpr hgt.le
      simp [hgt, h1, h2]; omega

/-- When `T` has only real eigenvalues, its positive, zero, and negative eigenvalue counts sum to
`\mathrm{finrank}_{\mathbb{R}} V`. -/
theorem posEigenvalueCount_add_zeroEigenvalueCount_add_negEigenvalueCount {T : V →ₗ[ℝ] V}
    (hT : HasOnlyRealEigenvalues T) :
    posEigenvalueCount T + zeroEigenvalueCount T + negEigenvalueCount T = Module.finrank ℝ V := by
  rw [posEigenvalueCount_def, zeroEigenvalueCount_def, negEigenvalueCount_def,
    multiset_card_trichotomy, ← Polynomial.Splits.natDegree_eq_card_roots hT,
    LinearMap.charpoly_natDegree]

/-- Similarity invariance of the characteristic polynomial under linear equivalences. -/
theorem charpoly_conj {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (T : V →ₗ[ℝ] V) : (e.conj T).charpoly = T.charpoly := by
  let b := Module.finBasis ℝ V
  have hmat : LinearMap.toMatrix (b.map e) (b.map e) (e.conj T) = LinearMap.toMatrix b b T := by
    ext i j
    simp [LinearMap.toMatrix_apply, LinearEquiv.conj_apply_apply]
  rw [← (e.conj T).charpoly_toMatrix (b.map e), hmat, T.charpoly_toMatrix b]

/-- Similarity invariance of `HasOnlyRealEigenvalues`. -/
theorem hasOnlyRealEigenvalues_conj {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W) (T : V →ₗ[ℝ] V) :
    HasOnlyRealEigenvalues (e.conj T) ↔ HasOnlyRealEigenvalues T := by
  rw [hasOnlyRealEigenvalues_def, hasOnlyRealEigenvalues_def, charpoly_conj]

/-- Similarity invariance of `posEigenvalueCount`. -/
theorem posEigenvalueCount_conj {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W) (T : V →ₗ[ℝ] V) :
    posEigenvalueCount (e.conj T) = posEigenvalueCount T := by
  rw [posEigenvalueCount_def, posEigenvalueCount_def, charpoly_conj]

/-- Similarity invariance of `zeroEigenvalueCount`. -/
theorem zeroEigenvalueCount_conj {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W) (T : V →ₗ[ℝ] V) :
    zeroEigenvalueCount (e.conj T) = zeroEigenvalueCount T := by
  rw [zeroEigenvalueCount_def, zeroEigenvalueCount_def, charpoly_conj]

/-- Similarity invariance of `negEigenvalueCount`. -/
theorem negEigenvalueCount_conj {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W) (T : V →ₗ[ℝ] V) :
    negEigenvalueCount (e.conj T) = negEigenvalueCount T := by
  rw [negEigenvalueCount_def, negEigenvalueCount_def, charpoly_conj]

end EigenvalueCounts

/-! ### 2. Sylvester's law of inertia and positive-definite stability preservation -/

section SymmetricInertia

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every symmetric endomorphism on a finite-dimensional real inner product space has only real
eigenvalues. -/
theorem hasOnlyRealEigenvalues_of_isSymmetric {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    HasOnlyRealEigenvalues T :=
  hT.splits_charpoly

private lemma card_filter_roots_of_isSymmetric {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) (p : ℝ → Prop) [DecidablePred p] :
    (T.charpoly.roots.filter p).card = Fintype.card {i : Fin n // p (hT.eigenvalues hn i)} := by
  rw [hT.roots_charpoly_eq_eigenvalues hn]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Fintype.card_subtype]
  rfl

/-- Positive eigenvalue count of a symmetric operator in terms of its spectral eigenvalues. -/
theorem posEigenvalueCount_of_isSymmetric {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) :
    posEigenvalueCount T = Fintype.card {i : Fin n // 0 < hT.eigenvalues hn i} :=
  card_filter_roots_of_isSymmetric hT hn (0 < ·)

/-- Zero eigenvalue count of a symmetric operator in terms of its spectral eigenvalues. -/
theorem zeroEigenvalueCount_of_isSymmetric {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) :
    zeroEigenvalueCount T = Fintype.card {i : Fin n // hT.eigenvalues hn i = 0} :=
  card_filter_roots_of_isSymmetric hT hn (· = 0)

/-- Negative eigenvalue count of a symmetric operator in terms of its spectral eigenvalues. -/
theorem negEigenvalueCount_of_isSymmetric {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) :
    negEigenvalueCount T = Fintype.card {i : Fin n // hT.eigenvalues hn i < 0} :=
  card_filter_roots_of_isSymmetric hT hn (· < 0)

omit [FiniteDimensional ℝ E] in
private lemma isSymmetric_neg {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) : (-T).IsSymmetric := by
  intro x y; simp [hT x y]

private lemma adjoint_eq_iff_isSymmetric (T : E →ₗ[ℝ] E) :
    T.adjoint = T ↔ T.IsSymmetric := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_⟩
  · rw [← LinearMap.adjoint_inner_left, h]
  · rw [LinearMap.adjoint_inner_left, h x y]

private lemma posEigenvalueCount_neg_of_isSymmetric {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    posEigenvalueCount (-T) = negEigenvalueCount T := by
  set n := Module.finrank ℝ E
  let hn : Module.finrank ℝ E = n := rfl
  let b := (hT.eigenvectorBasis hn).toBasis
  have hmat : LinearMap.toMatrix b b (-T) =
      Matrix.diagonal (fun i : Fin n ↦ -hT.eigenvalues hn i) := by
    rw [map_neg, hT.toMatrix_eigenvectorBasis hn]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hchar : (-T).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (-hT.eigenvalues hn i)) := by
    rw [← (-T).charpoly_toMatrix b, hmat, Matrix.charpoly_diagonal]
  have hroots : (-T).charpoly.roots =
      Multiset.map (fun i : Fin n ↦ -hT.eigenvalues hn i) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [posEigenvalueCount_def, hroots, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    Finset.card_val, negEigenvalueCount_of_isSymmetric hT hn, Fintype.card_subtype]
  congr 1; ext i; simp

private lemma inner_apply_self_eq_sum_eigenvalues {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) (v : E) :
    ⟪T v, v⟫_ℝ =
      ∑ i : Fin n, hT.eigenvalues hn i * ((hT.eigenvectorBasis hn).repr v i) ^ 2 := by
  let b := hT.eigenvectorBasis hn
  have hsum : v = ∑ i : Fin n, b.repr v i • b i := (b.sum_repr v).symm
  nth_rw 1 [hsum]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪T (b.repr v i • b i), v⟫_ℝ = hT.eigenvalues hn i * (b.repr v i) ^ 2
  rw [map_smul, hT.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, smul_smul,
    real_inner_smul_left, ← b.repr_apply_apply v i]
  ring

omit [FiniteDimensional ℝ E] in
private lemma repr_eq_zero_of_mem_span_subset {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (P : Fin n → Prop) {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range fun j : {j : Fin n // P j} ↦ b j.1))
    {i : Fin n} (hi : ¬ P i) : b.repr v i = 0 := by
  rw [b.repr_apply_apply]
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  exact b.orthonormal.2 hij

omit [FiniteDimensional ℝ E] in
private lemma finrank_span_orthonormal_subtype {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (P : Fin n → Prop) [DecidablePred P] :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : {j : Fin n // P j} ↦ b j.1)) =
      Fintype.card {j : Fin n // P j} := by
  have hli : LinearIndependent ℝ (fun j : {j : Fin n // P j} ↦ b j.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  exact finrank_span_eq_card hli

private lemma posEigenvalueCount_le_congruence {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (S : E ≃ₗ[ℝ] E) :
    posEigenvalueCount A ≤ posEigenvalueCount (S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint) := by
  set B := S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint
  have hB : B.IsSymmetric := fun x y ↦ by
    simp only [B, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right S.toLinearMap, hA,
      LinearMap.adjoint_inner_left S.toLinearMap]
  set n := Module.finrank ℝ E
  let hn : Module.finrank ℝ E = n := rfl
  let e := hA.eigenvectorBasis hn
  let f := hB.eigenvectorBasis hn
  let P_A := Submodule.span ℝ (Set.range fun i : {i : Fin n // 0 < hA.eigenvalues hn i} ↦ e i.1)
  let N_B := Submodule.span ℝ (Set.range fun j : {j : Fin n // hB.eigenvalues hn j ≤ 0} ↦ f j.1)
  have hSadj_inj : Function.Injective S.toLinearMap.adjoint := fun x y hxy ↦
    ext_inner_right ℝ fun z ↦ by
      obtain ⟨u, rfl⟩ := S.surjective z
      change ⟪x, S.toLinearMap u⟫_ℝ = ⟪y, S.toLinearMap u⟫_ℝ
      rw [← LinearMap.adjoint_inner_left S.toLinearMap,
        ← LinearMap.adjoint_inner_left S.toLinearMap, hxy]
  let SadjEquiv : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective S.toLinearMap.adjoint
      ⟨hSadj_inj, LinearMap.injective_iff_surjective.mp hSadj_inj⟩
  let U := P_A.map SadjEquiv.symm.toLinearMap
  have hU_finrank : Module.finrank ℝ U = posEigenvalueCount A := by
    rw [LinearEquiv.finrank_map_eq, finrank_span_orthonormal_subtype,
      posEigenvalueCount_of_isSymmetric hA hn]
  have hNB_finrank : Module.finrank ℝ N_B = n - posEigenvalueCount B := by
    rw [finrank_span_orthonormal_subtype, posEigenvalueCount_of_isSymmetric hB hn]
    have hsplit := Fintype.card_subtype_compl (fun j : Fin n ↦ 0 < hB.eigenvalues hn j)
    have hle_eq : Fintype.card {j : Fin n // hB.eigenvalues hn j ≤ 0} =
        Fintype.card {j : Fin n // ¬ (0 < hB.eigenvalues hn j)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_lt.symm)
    rw [hle_eq, hsplit, Fintype.card_fin]
  have hinf : U ⊓ N_B = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwU, hwN⟩
    rw [Submodule.mem_bot]
    by_contra hw0
    obtain ⟨v, hvP, hv_eq⟩ := Submodule.mem_map.mp hwU
    have hSadj_w : S.toLinearMap.adjoint w = v := by
      have : SadjEquiv w = v := by rw [← hv_eq]; exact SadjEquiv.apply_symm_apply v
      exact this
    have hv0 : v ≠ 0 := fun hvz ↦ hw0 (by
      have : SadjEquiv w = 0 := hSadj_w.trans hvz
      exact SadjEquiv.injective (this.trans (map_zero _).symm))
    have hpos_Av : 0 < ⟪A v, v⟫_ℝ := by
      rw [inner_apply_self_eq_sum_eigenvalues hA hn v]
      have hne_i : ∃ i : Fin n, e.repr v i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv0 (e.repr.injective (by ext i; simp [hall i]))
      obtain ⟨i₀, hi₀⟩ := hne_i
      have hpos_i₀ : 0 < hA.eigenvalues hn i₀ := by
        by_contra hle
        exact hi₀ (repr_eq_zero_of_mem_span_subset e (fun i ↦ 0 < hA.eigenvalues hn i) hvP hle)
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀,
        mul_pos hpos_i₀ (sq_pos_of_ne_zero hi₀)⟩
      by_cases hpi : 0 < hA.eigenvalues hn i
      · exact mul_nonneg hpi.le (sq_nonneg _)
      · rw [repr_eq_zero_of_mem_span_subset e (fun j ↦ 0 < hA.eigenvalues hn j) hvP hpi]; simp
    have hpos_Bw : 0 < ⟪B w, w⟫_ℝ := by
      have : ⟪B w, w⟫_ℝ = ⟪A v, v⟫_ℝ := by
        simp only [B, LinearMap.comp_apply]
        rw [← LinearMap.adjoint_inner_right S.toLinearMap, hSadj_w]
      rwa [this]
    have hnonpos_Bw : ⟪B w, w⟫_ℝ ≤ 0 := by
      rw [inner_apply_self_eq_sum_eigenvalues hB hn w]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      by_cases hnj : hB.eigenvalues hn j ≤ 0
      · exact mul_nonpos_of_nonpos_of_nonneg hnj (sq_nonneg _)
      · rw [repr_eq_zero_of_mem_span_subset f (fun k ↦ hB.eigenvalues hn k ≤ 0) hwN hnj]; simp
    exact not_lt_of_ge hnonpos_Bw hpos_Bw
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U N_B
  rw [hinf, finrank_bot, add_zero, hU_finrank, hNB_finrank] at hsum
  have hle_n : Module.finrank ℝ ↥(U ⊔ N_B) ≤ n := Submodule.finrank_le (U ⊔ N_B)
  have hpos_le_n : posEigenvalueCount B ≤ n := by
    rw [posEigenvalueCount_of_isSymmetric hB hn]
    exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  omega

/-- Sylvester's law of inertia on a finite-dimensional real inner product space: congruence
`S ∘ A ∘ S^*` by an invertible linear map `S` preserves symmetry and the numbers of positive,
zero, and negative eigenvalues of a symmetric operator `A`. -/
theorem sylvester_law_of_inertia {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (S : E ≃ₗ[ℝ] E) :
    (S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint).IsSymmetric ∧
      posEigenvalueCount (S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint) = posEigenvalueCount A ∧
      zeroEigenvalueCount (S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint) = zeroEigenvalueCount A ∧
      negEigenvalueCount (S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint) = negEigenvalueCount A := by
  set B := S.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap.adjoint
  have hB : B.IsSymmetric := fun x y ↦ by
    simp only [B, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right S.toLinearMap, hA,
      LinearMap.adjoint_inner_left S.toLinearMap]
  have hA_eq : A = S.symm.toLinearMap ∘ₗ B ∘ₗ S.symm.toLinearMap.adjoint := by
    have hcomp : S.toLinearMap.adjoint ∘ₗ S.symm.toLinearMap.adjoint = LinearMap.id := by
      rw [← LinearMap.adjoint_comp]; ext x
      simp
    ext x
    simp only [B, LinearMap.comp_apply]
    have h1 : S.toLinearMap.adjoint (S.symm.toLinearMap.adjoint x) = x :=
      DFunLike.congr_fun hcomp x
    rw [h1]; exact (S.symm_apply_apply (A x)).symm
  have hpos : posEigenvalueCount B = posEigenvalueCount A :=
    le_antisymm (by have := posEigenvalueCount_le_congruence hB S.symm; rwa [← hA_eq] at this)
      (posEigenvalueCount_le_congruence hA S)
  have hnegB : -B = S.toLinearMap ∘ₗ (-A) ∘ₗ S.toLinearMap.adjoint := by
    ext x; simp [B]
  have hneg : negEigenvalueCount B = negEigenvalueCount A := by
    rw [← posEigenvalueCount_neg_of_isSymmetric hB, ← posEigenvalueCount_neg_of_isSymmetric hA,
      hnegB]
    have hnegA_eq : -A = S.symm.toLinearMap ∘ₗ (-B) ∘ₗ S.symm.toLinearMap.adjoint := by
      rw [hA_eq]; ext x; simp
    refine le_antisymm ?_ (posEigenvalueCount_le_congruence (isSymmetric_neg hA) S)
    have := posEigenvalueCount_le_congruence (isSymmetric_neg hB) S.symm
    rwa [← hnegA_eq, hnegB] at this
  have hsumA := posEigenvalueCount_add_zeroEigenvalueCount_add_negEigenvalueCount
    (hasOnlyRealEigenvalues_of_isSymmetric hA)
  have hsumB := posEigenvalueCount_add_zeroEigenvalueCount_add_negEigenvalueCount
    (hasOnlyRealEigenvalues_of_isSymmetric hB)
  exact ⟨hB, hpos, by omega, hneg⟩

/-- Characteristic polynomial of `A.toEuclideanLin` equals `A.charpoly`. -/
theorem charpoly_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.toEuclideanLin.charpoly = A.charpoly := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← A.toEuclideanLin.charpoly_toMatrix b, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin]

/-- Matrix form of Sylvester's law of inertia: for any symmetric real matrix `A` and invertible
real matrix `S`, `S * A * Sᵀ` is symmetric and has the same numbers of positive, zero, and
negative characteristic roots as `A`. -/
theorem sylvester_law_of_inertia_matrix {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hS : IsUnit S) :
    (S * A * Sᵀ).IsSymm ∧
      ((S * A * Sᵀ).charpoly.roots.filter (0 < ·)).card =
        (A.charpoly.roots.filter (0 < ·)).card ∧
      ((S * A * Sᵀ).charpoly.roots.filter (· = 0)).card =
        (A.charpoly.roots.filter (· = 0)).card ∧
      ((S * A * Sᵀ).charpoly.roots.filter (· < 0)).card =
        (A.charpoly.roots.filter (· < 0)).card := by
  have hsymm_mat : (S * A * Sᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  have hA_sym : A.toEuclideanLin.IsSymmetric := by
    rw [← adjoint_eq_iff_isSymmetric,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  obtain ⟨U, hU⟩ := hS
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofLinearMap S.toEuclideanLin ((↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin)
      (by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, ← hU, Units.mul_inv,
          Matrix.toLin_one])
      (by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, ← hU, Units.inv_mul,
          Matrix.toLin_one])
  have hcomp : (S * A * Sᵀ).toEuclideanLin =
      e.toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ e.toLinearMap.adjoint := by
    have he : e.toLinearMap = S.toEuclideanLin := rfl
    rw [he, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.toLin_mul, ← Matrix.toLin_mul, Matrix.mul_assoc]
  obtain ⟨_, hpos, hzero, hneg⟩ := sylvester_law_of_inertia hA_sym e
  rw [← hcomp] at hpos hzero hneg
  simp only [posEigenvalueCount_def, zeroEigenvalueCount_def, negEigenvalueCount_def,
    charpoly_toEuclideanLin] at hpos hzero hneg
  exact ⟨hsymm_mat, hpos, hzero, hneg⟩

private lemma exists_symmetric_equiv_sq_eq {L : E →L[ℝ] E} (hL_sa : IsSelfAdjoint L)
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) :
    ∃ R : E ≃ₗ[ℝ] E,
      R.toLinearMap.IsSymmetric ∧ R.toLinearMap ∘ₗ R.toLinearMap = L.toLinearMap := by
  have hL_sym : L.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hL_sa
  set n := Module.finrank ℝ E
  let hn : Module.finrank ℝ E = n := rfl
  let b := hL_sym.eigenvectorBasis hn
  let lam := hL_sym.eigenvalues hn
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦
    eigenvalue_pos_of_pos (hL_sym.hasEigenvalue_eigenvalues hn i) fun x hx ↦ by
      rw [RCLike.re_to_real, ContinuousLinearMap.coe_coe, real_inner_comm]
      exact hL_pos x hx
  let Rlin : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i : Fin n, (Real.sqrt (lam i) * b.repr x i) • b i
      map_add' := fun x y ↦ by
        simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          smul_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring_nf }
  have hR_basis : ∀ j : Fin n, Rlin (b j) = Real.sqrt (lam j) • b j := fun j ↦ by
    change ∑ i : Fin n, (Real.sqrt (lam i) * b.repr (b j) i) • b i = Real.sqrt (lam j) • b j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  have hR_sym : Rlin.IsSymmetric := fun x y ↦ by
    change ⟪∑ i : Fin n, (Real.sqrt (lam i) * b.repr x i) • b i, y⟫_ℝ =
      ⟪x, ∑ i : Fin n, (Real.sqrt (lam i) * b.repr y i) • b i⟫_ℝ
    rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, b.repr_apply_apply x i,
      b.repr_apply_apply y i, real_inner_comm (b i) x]
    ring
  have hR_sq : Rlin ∘ₗ Rlin = L.toLinearMap := by
    refine b.toBasis.ext fun j ↦ ?_
    rw [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, hR_basis, map_smul, hR_basis,
      smul_smul, Real.mul_self_sqrt (hlam_pos j).le]
    exact (hL_sym.apply_eigenvectorBasis hn j).symm
  have hR_inj : Function.Injective Rlin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hLx : L.toLinearMap x = 0 := by
      rw [← hR_sq, LinearMap.comp_apply, hx, map_zero]
    exact injective_of_forall_inner_pos hL_pos (by simpa using hLx)
  exact ⟨LinearEquiv.ofBijective Rlin ⟨hR_inj, LinearMap.injective_iff_surjective.mp hR_inj⟩,
    hR_sym, hR_sq⟩

/-- A constant trajectory `t ↦ x` solves the autonomous ODE `γ' = h(γ)` iff `h x = 0`. -/
theorem hasDerivAt_const_iff_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : F → F) (x : F) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (h x) t) ↔ h x = 0 :=
  ⟨fun hd ↦ (hd 0).unique (hasDerivAt_const (0 : ℝ) x),
   fun hx t ↦ hx ▸ hasDerivAt_const t x⟩

omit [FiniteDimensional ℝ E] in
/-- Left multiplication by a strictly positive-definite operator preserves the ODE fixed-point
(equilibrium) set `{x | h x = 0}` of any vector field `h`. -/
theorem fixedPoints_eq_of_posDef_comp {L : E →L[ℝ] E}
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) (h : E → E) :
    {x : E | L (h x) = 0} = {x : E | h x = 0} := by
  ext x
  change L (h x) = 0 ↔ h x = 0
  exact ⟨fun hx ↦ injective_of_forall_inner_pos hL_pos (hx.trans (map_zero L).symm),
    fun hx ↦ by rw [hx, map_zero]⟩

/-- Stability preservation under left multiplication by a symmetric positive-definite operator:
if `Dh(x^*)` is symmetric, then `D(L ∘ h)(x^*) = L ∘ Dh(x^*)` has only real eigenvalues and the
same positive, zero, and negative eigenvalue counts as `Dh(x^*)`. -/
theorem eigenvalueCounts_fderiv_posDef_comp {L : E →L[ℝ] E} (hL_sa : IsSelfAdjoint L)
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) {h : E → E} {xStar : E}
    (hh : DifferentiableAt ℝ h xStar) (hsym : (fderiv ℝ h xStar).toLinearMap.IsSymmetric) :
    fderiv ℝ (fun x ↦ L (h x)) xStar = L ∘L fderiv ℝ h xStar ∧
      HasOnlyRealEigenvalues (fderiv ℝ (fun x ↦ L (h x)) xStar).toLinearMap ∧
      posEigenvalueCount (fderiv ℝ (fun x ↦ L (h x)) xStar).toLinearMap =
        posEigenvalueCount (fderiv ℝ h xStar).toLinearMap ∧
      zeroEigenvalueCount (fderiv ℝ (fun x ↦ L (h x)) xStar).toLinearMap =
        zeroEigenvalueCount (fderiv ℝ h xStar).toLinearMap ∧
      negEigenvalueCount (fderiv ℝ (fun x ↦ L (h x)) xStar).toLinearMap =
        negEigenvalueCount (fderiv ℝ h xStar).toLinearMap := by
  have hfd : fderiv ℝ (fun x ↦ L (h x)) xStar = L ∘L fderiv ℝ h xStar :=
    (L.hasFDerivAt.comp xStar hh.hasFDerivAt).fderiv
  obtain ⟨R, hR_sym, hR_sq⟩ := exists_symmetric_equiv_sq_eq hL_sa hL_pos
  set A := (fderiv ℝ h xStar).toLinearMap
  set B := R.toLinearMap ∘ₗ A ∘ₗ R.toLinearMap.adjoint
  have hconj : (L ∘L fderiv ℝ h xStar).toLinearMap = R.conj B := by
    have hRadj : R.toLinearMap.adjoint = R.toLinearMap :=
      (adjoint_eq_iff_isSymmetric R.toLinearMap).mpr hR_sym
    ext x
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearEquiv.conj_apply_apply, LinearMap.comp_apply, B, hRadj]
    have h1 : R.toLinearMap (R.symm x) = x := R.apply_symm_apply x
    rw [h1]
    exact (DFunLike.congr_fun hR_sq (A x)).symm
  obtain ⟨hB_sym, hpos, hzero, hneg⟩ := sylvester_law_of_inertia hsym R
  rw [hfd]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [hconj, hasOnlyRealEigenvalues_conj]
    exact hasOnlyRealEigenvalues_of_isSymmetric hB_sym
  · rw [hconj, posEigenvalueCount_conj, hpos]
  · rw [hconj, zeroEigenvalueCount_conj, hzero]
  · rw [hconj, negEigenvalueCount_conj, hneg]

/-- Bijection between ODE equilibria of the post-composed vector field `y ↦ h(L y)` and ODE
equilibria of `h` induced by a strictly positive-definite operator `L`. -/
def compPosDefEquilibriumEquiv {L : E →L[ℝ] E}
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) (h : E → E) :
    {y : E // h (L y) = 0} ≃ {x : E // h x = 0} :=
  let eL := continuousLinearEquivOfPosDef L hL_pos
  { toFun := fun y ↦ ⟨L y.1, y.2⟩
    invFun := fun x ↦ ⟨eL.symm x.1, by
      have happ : L (eL.symm x.1) = x.1 := by
        rw [← continuousLinearEquivOfPosDef_apply L hL_pos]
        exact eL.apply_symm_apply x.1
      rw [happ]; exact x.2⟩
    left_inv := fun y ↦ Subtype.ext (by
      dsimp only
      have happ : eL y.1 = L y.1 := continuousLinearEquivOfPosDef_apply L hL_pos y.1
      rw [← happ]; exact eL.symm_apply_apply y.1)
    right_inv := fun x ↦ Subtype.ext (by
      dsimp only
      rw [← continuousLinearEquivOfPosDef_apply L hL_pos]
      exact eL.apply_symm_apply x.1) }

/-- Underlying value of `compPosDefEquilibriumEquiv`. -/
@[simp, grind =] theorem compPosDefEquilibriumEquiv_apply {L : E →L[ℝ] E}
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) (h : E → E) (y : {y : E // h (L y) = 0}) :
    (compPosDefEquilibriumEquiv hL_pos h y : E) = L y.1 := by rfl

/-- Bijectivity of `y ↦ L y` from ODE equilibria of `h ∘ L` onto ODE equilibria of `h`. -/
theorem fixedPoints_bij_of_comp_posDef {L : E →L[ℝ] E}
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) (h : E → E) :
    Function.Bijective (fun y : {y : E // h (L y) = 0} ↦ (⟨L y.1, y.2⟩ : {x : E // h x = 0})) :=
  (compPosDefEquilibriumEquiv hL_pos h).bijective

/-- Post-composition analogue of stability preservation: for self-adjoint strictly
positive-definite `L`, if `Dh(L y^*)` is symmetric then `D(h ∘ L)(y^*) = Dh(L y^*) ∘ L` has only
real eigenvalues and the same positive, zero, and negative eigenvalue counts as `Dh(L y^*)`. -/
theorem eigenvalueCounts_fderiv_comp_posDef {L : E →L[ℝ] E} (hL_sa : IsSelfAdjoint L)
    (hL_pos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) {h : E → E} {yStar : E}
    (hh : DifferentiableAt ℝ h (L yStar))
    (hsym : (fderiv ℝ h (L yStar)).toLinearMap.IsSymmetric) :
    fderiv ℝ (fun y ↦ h (L y)) yStar = fderiv ℝ h (L yStar) ∘L L ∧
      HasOnlyRealEigenvalues (fderiv ℝ (fun y ↦ h (L y)) yStar).toLinearMap ∧
      posEigenvalueCount (fderiv ℝ (fun y ↦ h (L y)) yStar).toLinearMap =
        posEigenvalueCount (fderiv ℝ h (L yStar)).toLinearMap ∧
      zeroEigenvalueCount (fderiv ℝ (fun y ↦ h (L y)) yStar).toLinearMap =
        zeroEigenvalueCount (fderiv ℝ h (L yStar)).toLinearMap ∧
      negEigenvalueCount (fderiv ℝ (fun y ↦ h (L y)) yStar).toLinearMap =
        negEigenvalueCount (fderiv ℝ h (L yStar)).toLinearMap := by
  have hfd : fderiv ℝ (fun y ↦ h (L y)) yStar = fderiv ℝ h (L yStar) ∘L L :=
    (hh.hasFDerivAt.comp yStar L.hasFDerivAt).fderiv
  let eL : E ≃ₗ[ℝ] E := (continuousLinearEquivOfPosDef L hL_pos).toLinearEquiv
  have heL_apply : ∀ z : E, eL z = L z := continuousLinearEquivOfPosDef_apply L hL_pos
  have hconj : eL.conj (fderiv ℝ h (L yStar) ∘L L).toLinearMap =
      (L ∘L fderiv ℝ h (L yStar)).toLinearMap := by
    ext u
    have happ : L (eL.symm u) = u := by
      rw [← heL_apply]; exact eL.apply_symm_apply u
    simp only [LinearEquiv.conj_apply_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, heL_apply, happ]
  obtain ⟨hfd_pre, hreal, hpos, hzero, hneg⟩ :=
    eigenvalueCounts_fderiv_posDef_comp hL_sa hL_pos hh hsym
  rw [hfd_pre] at hreal hpos hzero hneg
  rw [hfd]
  exact ⟨rfl,
    (hasOnlyRealEigenvalues_conj eL _).mp (hconj.symm ▸ hreal),
    (posEigenvalueCount_conj eL _).symm.trans (by rw [hconj, hpos]),
    (zeroEigenvalueCount_conj eL _).symm.trans (by rw [hconj, hzero]),
    (negEigenvalueCount_conj eL _).symm.trans (by rw [hconj, hneg])⟩

/-- `EuclideanSpace ℝ (Fin n)` specialization of equilibrium and stability preservation for a
positive-definite matrix `L : Matrix (Fin n) (Fin n) ℝ`. -/
theorem eigenvalueCounts_fderiv_matrixPosDef_comp {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosDef) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h xStar)
    (hsym : (fderiv ℝ h xStar).toLinearMap.IsSymmetric) :
    {x | L.toEuclideanLin (h x) = 0} = {x | h x = 0} ∧
      fderiv ℝ (fun x ↦ L.toEuclideanLin (h x)) xStar =
        L.toEuclideanLin.toContinuousLinearMap ∘L fderiv ℝ h xStar ∧
      HasOnlyRealEigenvalues (fderiv ℝ (fun x ↦ L.toEuclideanLin (h x)) xStar).toLinearMap ∧
      posEigenvalueCount (fderiv ℝ (fun x ↦ L.toEuclideanLin (h x)) xStar).toLinearMap =
        posEigenvalueCount (fderiv ℝ h xStar).toLinearMap ∧
      zeroEigenvalueCount (fderiv ℝ (fun x ↦ L.toEuclideanLin (h x)) xStar).toLinearMap =
        zeroEigenvalueCount (fderiv ℝ h xStar).toLinearMap ∧
      negEigenvalueCount (fderiv ℝ (fun x ↦ L.toEuclideanLin (h x)) xStar).toLinearMap =
        negEigenvalueCount (fderiv ℝ h xStar).toLinearMap := by
  let Lclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.toEuclideanLin.toContinuousLinearMap
  have hL_sa : IsSelfAdjoint Lclm := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, ← adjoint_eq_iff_isSymmetric]
    change L.toEuclideanLin.adjoint = L.toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hL.isHermitian.eq]
  have hL_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪Lclm x, x⟫_ℝ := fun x hx ↦ by
    have hx' : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 (by simpa using h0))
    have hdot := hL.dotProduct_mulVec_pos hx'
    have hinner : ⟪Lclm x, x⟫_ℝ = dotProduct (star x.ofLp) (L.mulVec x.ofLp) := by
      rw [PiLp.inner_apply]
      simp only [Lclm, LinearMap.coe_toContinuousLinearMap', RCLike.inner_apply, conj_trivial,
        star_trivial, dotProduct, Matrix.toLpLin_apply]
    rwa [hinner]
  exact ⟨fixedPoints_eq_of_posDef_comp hL_pos h,
    eigenvalueCounts_fderiv_posDef_comp hL_sa hL_pos hh hsym⟩

end SymmetricInertia

/-! ### 3. Componentwise Jacobian symmetry and canonical representatives -/

section ComponentwiseSymmetry

private lemma finite_of_finiteDimensional_lp {α : Type*}
    [FiniteDimensional ℝ (lp (fun _ : α ↦ ℝ) 2)] : Finite α := by
  classical
  have horth : Orthonormal ℝ (fun i : α ↦ (lp.single 2 i (1 : ℝ) : lp (fun _ : α ↦ ℝ) 2)) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [lp.inner_single_left, lp.single_apply, hij]
  exact horth.linearIndependent.finite

/-- Every differentiable componentwise map on finite-dimensional `ℓ²` has a symmetric Fréchet
derivative. -/
theorem isSymmetric_fderiv_of_isComponentwiseMap {ι : Type*} [Finite ι]
    {f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2} (hf : IsComponentwiseMap f)
    {x : lp (fun _ : ι ↦ ℝ) 2} (hdiff : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).toLinearMap.IsSymmetric := by
  classical
  let := Fintype.ofFinite ι
  let e : ι → lp (fun _ : ι ↦ ℝ) 2 := fun i ↦ lp.single 2 i (1 : ℝ)
  have he_self : ∀ i : ι, (e i) i = 1 := fun i ↦ by simp [e]
  have he_ne : ∀ {i j : ι}, i ≠ j → (e j) i = 0 := fun hij ↦ by
    simp [e, lp.single_apply, Pi.single_eq_of_ne hij]
  have hinner_e : ∀ (i : ι) (u : lp (fun _ : ι ↦ ℝ) 2), ⟪e i, u⟫_ℝ = u i := fun i u ↦ by
    simp [e, lp.inner_single_left]
  have he_inner : ∀ i j : ι, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [e]
    · simp [e, lp.inner_single_left, lp.single_apply, hij]
  have hexpand : ∀ u : lp (fun _ : ι ↦ ℝ) 2, u = ∑ i : ι, u i • e i := fun u ↦ by
    ext j
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [he_self]
    · intro i _ hij; simp [he_ne (Ne.symm hij)]
    · simp
  have hoff : ∀ i j : ι, i ≠ j → (fderiv ℝ f x (e j)) i = 0 := fun i j hij ↦ by
    let ev : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ (e i)
    let γ : ℝ → lp (fun _ : ι ↦ ℝ) 2 := fun t ↦ x + t • e j
    have hγ : HasDerivAt γ (e j) 0 := by
      have hsmul : HasDerivAt (fun t : ℝ ↦ t • e j) (e j) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).smul_const (e j)).congr_deriv (one_smul ℝ (e j))
      exact hsmul.const_add x
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by
      change HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e j)
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ ev (f (γ t))) (ev (fderiv ℝ f x (e j))) 0 :=
      ev.hasFDerivAt.comp_hasDerivAt 0 (hf0.comp_hasDerivAt 0 hγ)
    have hconst : (fun t ↦ ev (f (γ t))) = fun _ ↦ f x i := funext fun t ↦ by
      have hxi : (γ t) i = x i := by
        simp only [γ, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          he_ne hij, mul_zero, add_zero]
      have hfi := (isComponentwiseMap_iff.mp hf) (γ t) x i hxi
      simpa [ev, hinner_e] using hfi
    have h0 := hcomp.unique (hconst ▸ hasDerivAt_const (0 : ℝ) (f x i))
    simpa [ev, hinner_e] using h0
  let diagCoeff : ι → ℝ := fun j ↦ fderiv ℝ f x (e j) j
  have hdiag : ∀ j : ι, fderiv ℝ f x (e j) = diagCoeff j • e j := fun j ↦ by
    ext i
    by_cases hij : i = j
    · subst hij; simp [he_self, diagCoeff]
    · simp [he_ne hij, hoff i j hij]
  intro u v
  conv_lhs => rw [hexpand u, hexpand v]
  conv_rhs => rw [hexpand u, hexpand v]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, hdiag, he_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · subst hji; ring
  · ring

/-- Sandwiching a map with symmetric Fréchet derivative by a self-adjoint operator preserves
symmetry of the Fréchet derivative. -/
theorem isSymmetric_fderiv_proj_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsSelfAdjoint P) {f : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (P x)) (hsym : (fderiv ℝ f (P x)).toLinearMap.IsSymmetric) :
    (fderiv ℝ (fun y ↦ P (f (P y))) x).toLinearMap.IsSymmetric := by
  have hfd : fderiv ℝ (fun y ↦ P (f (P y))) x = P ∘L fderiv ℝ f (P x) ∘L P := by
    have h1 : HasFDerivAt (fun y ↦ f (P y)) (fderiv ℝ f (P x) ∘L P) x :=
      hf.hasFDerivAt.comp x P.hasFDerivAt
    exact (P.hasFDerivAt.comp x h1).fderiv
  have hPsym : ∀ a b : E, ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP
  rw [hfd]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [hPsym (fderiv ℝ f (P x) (P u)) v, ← hPsym u (fderiv ℝ f (P x) (P v))]
  exact hsym (P u) (P v)

section SimplicialComponentwise

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- For any componentwise `fUp` differentiable at `P_d x`, the upper canonical representative
`upCanonicalRep K d fUp = P_d ∘ fUp ∘ P_d` has symmetric Fréchet derivative at `x`. -/
theorem isSymmetric_fderiv_upCanonicalRep (d : ℕ)
    {fUp : K.HilbertChain d → K.HilbertChain d} (hfUp : IsComponentwiseMap fUp)
    {x : K.HilbertChain d} (hdiff : DifferentiableAt ℝ fUp (projDown K d x)) :
    (fderiv ℝ (upCanonicalRep K d fUp) x).toLinearMap.IsSymmetric := by
  rw [upCanonicalRep_def]
  exact isSymmetric_fderiv_proj_comp (isSelfAdjoint_projDown K d) hdiff
    (isSymmetric_fderiv_of_isComponentwiseMap hfUp hdiff)

/-- For any componentwise `fDown` differentiable at `Q_d x`, the lower canonical representative
`downCanonicalRep K d fDown = Q_d ∘ fDown ∘ Q_d` has symmetric Fréchet derivative at `x`. -/
theorem isSymmetric_fderiv_downCanonicalRep (d : ℕ)
    {fDown : K.HilbertChain d → K.HilbertChain d} (hfDown : IsComponentwiseMap fDown)
    {x : K.HilbertChain d} (hdiff : DifferentiableAt ℝ fDown (projUp K d x)) :
    (fderiv ℝ (downCanonicalRep K d fDown) x).toLinearMap.IsSymmetric := by
  rw [downCanonicalRep_def]
  exact isSymmetric_fderiv_proj_comp (isSelfAdjoint_projUp K d) hdiff
    (isSymmetric_fderiv_of_isComponentwiseMap hfDown hdiff)

/-- For any componentwise `fDown` differentiable at `Q_{d - 1} x`, the previous-degree lower
canonical representative `downCanonicalPrevRep K d fDown = Q_{d - 1} ∘ fDown ∘ Q_{d - 1}` has
symmetric Fréchet derivative at `x`. -/
theorem isSymmetric_fderiv_downCanonicalPrevRep (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hfDown : IsComponentwiseMap fDown)
    {x : K.PrevHilbertChain d} (hdiff : DifferentiableAt ℝ fDown (projUpPrev K d x)) :
    (fderiv ℝ (downCanonicalPrevRep K d fDown) x).toLinearMap.IsSymmetric := by
  have : Finite (K.OrderedPrevCell d) := finite_of_finiteDimensional_lp
  rw [downCanonicalPrevRep_def]
  exact isSymmetric_fderiv_proj_comp (isSelfAdjoint_projUpPrev K d) hdiff
    (isSymmetric_fderiv_of_isComponentwiseMap hfDown hdiff)

/-- If `fUp` is componentwise and `UpEquiv`-equivalent to the canonical extension of a subspace
map `f : \mathrm{im}\,B_{d + 1}^* → \mathrm{im}\,B_{d + 1}^*`, then `f` is differentiable with
symmetric Fréchet derivative and `L_{d + 1}^↑ ∘ f` preserves all eigenvalue counts. -/
theorem eigenvalueCounts_upCoboundaryLaplacian_of_isComponentwiseMap (d : ℕ)
    (f : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hfUp : IsComponentwiseMap fUp)
    (hUp : UpEquiv K (d + 1) fUp (upSubspaceMapEquivCanonicalRep K d f).1)
    {xStar : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap}
    (hdiff : DifferentiableAt ℝ fUp xStar.1) :
    DifferentiableAt ℝ f xStar ∧
      (fderiv ℝ f xStar).toLinearMap.IsSymmetric ∧
      HasOnlyRealEigenvalues
        (fderiv ℝ (fun x ↦ upCoboundaryLaplacian K d (f x)) xStar).toLinearMap ∧
      posEigenvalueCount
          (fderiv ℝ (fun x ↦ upCoboundaryLaplacian K d (f x)) xStar).toLinearMap =
        posEigenvalueCount (fderiv ℝ f xStar).toLinearMap ∧
      zeroEigenvalueCount
          (fderiv ℝ (fun x ↦ upCoboundaryLaplacian K d (f x)) xStar).toLinearMap =
        zeroEigenvalueCount (fderiv ℝ f xStar).toLinearMap ∧
      negEigenvalueCount
          (fderiv ℝ (fun x ↦ upCoboundaryLaplacian K d (f x)) xStar).toLinearMap =
        negEigenvalueCount (fderiv ℝ f xStar).toLinearMap := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap
  let π : K.HilbertChain (d + 1) →L[ℝ] U :=
    (projDown K (d + 1)).codRestrict U (projDown_succ_mem_range K d)
  have hf_eq : f = fun x : U ↦ π (fUp (U.subtypeL x)) :=
    funext fun x ↦ Subtype.ext (by
      have hxP : projDown K (d + 1) x.1 = x.1 := projDown_succ_eq_self_of_mem K x.2
      have heq := congrFun ((upEquiv_iff (K := K)).mp hUp) x.1
      have hsub : (⟨projDown K (d + 1) x.1, projDown_succ_mem_range K d x.1⟩ : U) = x :=
        Subtype.ext hxP
      rw [hxP, upSubspaceMapEquivCanonicalRep_apply, hsub,
        projDown_succ_eq_self_of_mem K (f x).2] at heq
      exact heq.symm)
  have hfd_f : HasFDerivAt f (π ∘L fderiv ℝ fUp xStar.1 ∘L U.subtypeL) xStar := by
    rw [hf_eq]
    exact π.hasFDerivAt.comp xStar (hdiff.hasFDerivAt.comp xStar U.subtypeL.hasFDerivAt)
  have hsym_fUp : (fderiv ℝ fUp xStar.1).toLinearMap.IsSymmetric :=
    isSymmetric_fderiv_of_isComponentwiseMap hfUp hdiff
  have hPsym : ∀ a b, ⟪projDown K (d + 1) a, b⟫_ℝ = ⟪a, projDown K (d + 1) b⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_projDown K (d + 1))
  have hsym_f : (fderiv ℝ f xStar).toLinearMap.IsSymmetric := by
    rw [hfd_f.fderiv]
    intro u v
    change ⟪projDown K (d + 1) (fderiv ℝ fUp xStar.1 u.1), v.1⟫_ℝ =
      ⟪u.1, projDown K (d + 1) (fderiv ℝ fUp xStar.1 v.1)⟫_ℝ
    rw [hPsym _ v.1, projDown_succ_eq_self_of_mem K v.2,
      ← hPsym u.1 _, projDown_succ_eq_self_of_mem K u.2]
    exact hsym_fUp u.1 v.1
  obtain ⟨_, hreal, hpos, hzero, hneg⟩ :=
    eigenvalueCounts_fderiv_posDef_comp (isSelfAdjoint_upCoboundaryLaplacian K d)
      (fun _ hv ↦ inner_upCoboundaryLaplacian_pos K d hv) hfd_f.differentiableAt hsym_f
  exact ⟨hfd_f.differentiableAt, hsym_f, hreal, hpos, hzero, hneg⟩

/-- Lower-coupling counterpart: if `fDown` is componentwise and `DownEquivPrev`-equivalent to the
canonical extension of `g : \mathrm{im}\,B_d → \mathrm{im}\,B_d`, then `g` is differentiable with
symmetric Fréchet derivative and `L_d^↓ ∘ g` preserves all eigenvalue counts. -/
theorem eigenvalueCounts_downRestrictedLaplacian_of_isComponentwiseMap (d : ℕ)
    (g : LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hfDown : IsComponentwiseMap fDown)
    (hDown : DownEquivPrev K d fDown (downSubspaceMapEquivCanonicalPrevRep K d g).1)
    {xStar : LinearMap.range (boundaryDown K d).toLinearMap}
    (hdiff : DifferentiableAt ℝ fDown xStar.1) :
    DifferentiableAt ℝ g xStar ∧
      (fderiv ℝ g xStar).toLinearMap.IsSymmetric ∧
      HasOnlyRealEigenvalues
        (fderiv ℝ (fun x ↦ downRestrictedLaplacian K d (g x)) xStar).toLinearMap ∧
      posEigenvalueCount
          (fderiv ℝ (fun x ↦ downRestrictedLaplacian K d (g x)) xStar).toLinearMap =
        posEigenvalueCount (fderiv ℝ g xStar).toLinearMap ∧
      zeroEigenvalueCount
          (fderiv ℝ (fun x ↦ downRestrictedLaplacian K d (g x)) xStar).toLinearMap =
        zeroEigenvalueCount (fderiv ℝ g xStar).toLinearMap ∧
      negEigenvalueCount
          (fderiv ℝ (fun x ↦ downRestrictedLaplacian K d (g x)) xStar).toLinearMap =
        negEigenvalueCount (fderiv ℝ g xStar).toLinearMap := by
  have : Finite (K.OrderedPrevCell d) := finite_of_finiteDimensional_lp
  let V := LinearMap.range (boundaryDown K d).toLinearMap
  let π : K.PrevHilbertChain d →L[ℝ] V :=
    (projUpPrev K d).codRestrict V (projUpPrev_mem_range K d)
  have hg_eq : g = fun x : V ↦ π (fDown (V.subtypeL x)) :=
    funext fun x ↦ Subtype.ext (by
      have hxQ : projUpPrev K d x.1 = x.1 := projUpPrev_eq_self_of_mem K x.2
      have heq := congrFun ((downEquivPrev_iff (K := K)).mp hDown) x.1
      have hsub : (⟨projUpPrev K d x.1, projUpPrev_mem_range K d x.1⟩ : V) = x :=
        Subtype.ext hxQ
      rw [hxQ, downSubspaceMapEquivCanonicalPrevRep_apply, hsub,
        projUpPrev_eq_self_of_mem K (g x).2] at heq
      exact heq.symm)
  have hfd_g : HasFDerivAt g (π ∘L fderiv ℝ fDown xStar.1 ∘L V.subtypeL) xStar := by
    rw [hg_eq]
    exact π.hasFDerivAt.comp xStar (hdiff.hasFDerivAt.comp xStar V.subtypeL.hasFDerivAt)
  have hsym_fDn : (fderiv ℝ fDown xStar.1).toLinearMap.IsSymmetric :=
    isSymmetric_fderiv_of_isComponentwiseMap hfDown hdiff
  have hQsym : ∀ a b, ⟪projUpPrev K d a, b⟫_ℝ = ⟪a, projUpPrev K d b⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_projUpPrev K d)
  have hsym_g : (fderiv ℝ g xStar).toLinearMap.IsSymmetric := by
    rw [hfd_g.fderiv]
    intro u v
    change ⟪projUpPrev K d (fderiv ℝ fDown xStar.1 u.1), v.1⟫_ℝ =
      ⟪u.1, projUpPrev K d (fderiv ℝ fDown xStar.1 v.1)⟫_ℝ
    rw [hQsym _ v.1, projUpPrev_eq_self_of_mem K v.2,
      ← hQsym u.1 _, projUpPrev_eq_self_of_mem K u.2]
    exact hsym_fDn u.1 v.1
  obtain ⟨_, hreal, hpos, hzero, hneg⟩ :=
    eigenvalueCounts_fderiv_posDef_comp (isSelfAdjoint_downRestrictedLaplacian K d)
      (fun _ hv ↦ inner_downRestrictedLaplacian_pos K d hv) hfd_g.differentiableAt hsym_g
  exact ⟨hfd_g.differentiableAt, hsym_g, hreal, hpos, hzero, hneg⟩

end SimplicialComponentwise

end ComponentwiseSymmetry

/-! ### 4. Acyclic equilibrium and stability bijection -/

section AcyclicTree

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- When `\mathrm{ker}\,B_{d + 1} = 0`, `B_{d + 1}^*` restricts to a continuous linear equivalence
`\mathrm{im}\,B_{d + 1} ≃L[ℝ] ℋ_{d + 1}(K)`. -/
def treeAdjointBoundaryUpEquiv {d : ℕ}
    (hker : LinearMap.ker (boundaryUp K d).toLinearMap = ⊥) :
    LinearMap.range (boundaryUp K d).toLinearMap ≃L[ℝ] K.HilbertChain (d + 1) :=
  have htop : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap = ⊤ := by
    have h := range_adjoint_sup_ker_eq_top (boundaryUp K d)
    rwa [hker, sup_bot_eq] at h
  ((adjointBoundaryUpRangeEquiv K d).trans (LinearEquiv.ofTop _ htop)).toContinuousLinearEquiv

/-- Underlying value of `treeAdjointBoundaryUpEquiv`. -/
@[simp, grind =] theorem treeAdjointBoundaryUpEquiv_apply {d : ℕ}
    (hker : LinearMap.ker (boundaryUp K d).toLinearMap = ⊥)
    (θ : LinearMap.range (boundaryUp K d).toLinearMap) :
    treeAdjointBoundaryUpEquiv K hker θ = ContinuousLinearMap.adjoint (boundaryUp K d) θ.1 := by
  simp [treeAdjointBoundaryUpEquiv]

/-- Acyclic equilibrium bijection: when `\mathrm{ker}\,B_{d + 1} = 0`, ODE fixed points
(equilibria) of `G_d^↑|_{\mathrm{im}\,B_{d + 1}}` correspond bijectively via `θ ↦ B_{d + 1}^* θ`
to ODE fixed points of `F_d^↑`. -/
def treeUpEquilibriumEquiv {d : ℕ} (hker : LinearMap.ker (boundaryUp K d).toLinearMap = ⊥)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    {θ : LinearMap.range (boundaryUp K d).toLinearMap // upCouplingOnRange K d fUp θ = 0} ≃
      {x : K.HilbertChain (d + 1) // fUp x = 0} :=
  let e := treeAdjointBoundaryUpEquiv K hker
  let L : K.HilbertChain (d + 1) →L[ℝ] K.HilbertChain (d + 1) :=
    ContinuousLinearMap.adjoint (boundaryUp K d) ∘L boundaryUp K d
  have hL_pos : ∀ x : K.HilbertChain (d + 1), x ≠ 0 → 0 < ⟪L x, x⟫_ℝ := fun x hx ↦ by
    change 0 < ⟪ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d x), x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hx ?_)
    have hmem : x ∈ LinearMap.ker (boundaryUp K d).toLinearMap := h0
    rw [hker, Submodule.mem_bot] at hmem; exact hmem
  have hconj : ∀ θ, e (upCouplingOnRange K d fUp θ) = L (fUp (e θ)) := fun θ ↦ by
    simp [e, L, treeAdjointBoundaryUpEquiv_apply, upCouplingOnRange_apply, upCoupling_apply]
  have hiff : ∀ θ, upCouplingOnRange K d fUp θ = 0 ↔ fUp (e θ) = 0 := fun θ ↦ by
    constructor
    · intro hθ
      have hL0 : L (fUp (e θ)) = 0 := by rw [← hconj, hθ, map_zero]
      exact injective_of_forall_inner_pos hL_pos (hL0.trans (map_zero L).symm)
    · intro hx
      apply e.injective
      rw [hconj, hx, map_zero, map_zero]
  { toFun := fun θ ↦ ⟨e θ.1, (hiff θ.1).mp θ.2⟩
    invFun := fun x ↦ ⟨e.symm x.1, (hiff (e.symm x.1)).mpr (by simpa using x.2)⟩
    left_inv := fun θ ↦ Subtype.ext (e.symm_apply_apply θ.1)
    right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }

/-- Underlying value of `treeUpEquilibriumEquiv`. -/
@[simp, grind =] theorem treeUpEquilibriumEquiv_apply {d : ℕ}
    (hker : LinearMap.ker (boundaryUp K d).toLinearMap = ⊥)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (θ : {θ : LinearMap.range (boundaryUp K d).toLinearMap // upCouplingOnRange K d fUp θ = 0}) :
    (treeUpEquilibriumEquiv K hker fUp θ : K.HilbertChain (d + 1)) =
      ContinuousLinearMap.adjoint (boundaryUp K d) θ.1.1 := by
  simp [treeUpEquilibriumEquiv]

/-- Stability preservation in the acyclic case (`\mathrm{ker}\,B_{d + 1} = 0`): for a
componentwise map `F_d^↑`, the equilibrium bijection `θ ↦ B_{d + 1}^* θ` preserves reality and
the numbers of positive, zero, and negative eigenvalues of the linearized system. -/
theorem cor_tree_preserves_eigenvalueCounts {d : ℕ}
    (hker : LinearMap.ker (boundaryUp K d).toLinearMap = ⊥)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hfUp : IsComponentwiseMap fUp)
    (θ : {θ : LinearMap.range (boundaryUp K d).toLinearMap // upCouplingOnRange K d fUp θ = 0})
    (hdiff : DifferentiableAt ℝ fUp (ContinuousLinearMap.adjoint (boundaryUp K d) θ.1.1)) :
    HasOnlyRealEigenvalues (fderiv ℝ (upCouplingOnRange K d fUp) θ.1).toLinearMap ∧
      posEigenvalueCount (fderiv ℝ (upCouplingOnRange K d fUp) θ.1).toLinearMap =
        posEigenvalueCount
          (fderiv ℝ fUp (ContinuousLinearMap.adjoint (boundaryUp K d) θ.1.1)).toLinearMap ∧
      zeroEigenvalueCount (fderiv ℝ (upCouplingOnRange K d fUp) θ.1).toLinearMap =
        zeroEigenvalueCount
          (fderiv ℝ fUp (ContinuousLinearMap.adjoint (boundaryUp K d) θ.1.1)).toLinearMap ∧
      negEigenvalueCount (fderiv ℝ (upCouplingOnRange K d fUp) θ.1).toLinearMap =
        negEigenvalueCount
          (fderiv ℝ fUp (ContinuousLinearMap.adjoint (boundaryUp K d) θ.1.1)).toLinearMap := by
  let e := treeAdjointBoundaryUpEquiv K hker
  let L : K.HilbertChain (d + 1) →L[ℝ] K.HilbertChain (d + 1) :=
    ContinuousLinearMap.adjoint (boundaryUp K d) ∘L boundaryUp K d
  have he_apply : ∀ u, e u = ContinuousLinearMap.adjoint (boundaryUp K d) u.1 :=
    treeAdjointBoundaryUpEquiv_apply K hker
  have hdiff_e : DifferentiableAt ℝ fUp (e θ.1) := by rwa [he_apply]
  have hL_sa : IsSelfAdjoint L := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hL_pos : ∀ x : K.HilbertChain (d + 1), x ≠ 0 → 0 < ⟪L x, x⟫_ℝ := fun x hx ↦ by
    change 0 < ⟪ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d x), x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hx ?_)
    have hmem : x ∈ LinearMap.ker (boundaryUp K d).toLinearMap := h0
    rw [hker, Submodule.mem_bot] at hmem; exact hmem
  have hsym : (fderiv ℝ fUp (e θ.1)).toLinearMap.IsSymmetric :=
    isSymmetric_fderiv_of_isComponentwiseMap hfUp hdiff_e
  obtain ⟨_, hreal, hpos, hzero, hneg⟩ :=
    eigenvalueCounts_fderiv_posDef_comp hL_sa hL_pos hdiff_e hsym
  have hfun : upCouplingOnRange K d fUp = fun u ↦ e.symm (L (fUp (e u))) :=
    funext fun u ↦ by
      apply e.injective
      rw [e.apply_symm_apply]
      simp [L, he_apply, upCouplingOnRange_apply, upCoupling_apply]
  have hfd_clm : fderiv ℝ (upCouplingOnRange K d fUp) θ.1 =
      e.symm.toContinuousLinearMap ∘L
        fderiv ℝ (fun x ↦ L (fUp x)) (e θ.1) ∘L e.toContinuousLinearMap := by
    have hcomp : HasFDerivAt (fun u ↦ e.symm (L (fUp (e u))))
        (e.symm.toContinuousLinearMap ∘L
          fderiv ℝ (fun x ↦ L (fUp x)) (e θ.1) ∘L e.toContinuousLinearMap) θ.1 :=
      e.symm.hasFDerivAt.comp θ.1
        (((L.hasFDerivAt.comp (e θ.1) hdiff_e.hasFDerivAt).differentiableAt).hasFDerivAt.comp
          θ.1 e.hasFDerivAt)
    exact (congrArg (fderiv ℝ · θ.1) hfun).trans hcomp.fderiv
  have hfd : (fderiv ℝ (upCouplingOnRange K d fUp) θ.1).toLinearMap =
      e.symm.toLinearEquiv.conj (fderiv ℝ (fun x ↦ L (fUp x)) (e θ.1)).toLinearMap := by
    rw [hfd_clm]
    ext v; rfl
  rw [hfd, hasOnlyRealEigenvalues_conj, posEigenvalueCount_conj, zeroEigenvalueCount_conj,
    negEigenvalueCount_conj, hpos, hzero, hneg]
  refine ⟨hreal, ?_, ?_, ?_⟩ <;> rw [he_apply]

end AcyclicTree

/-! ### 5. Intended-domain verification on the diamond simplicial complex -/

section DiamondNonVacuity

private lemma diamondCell_two_eq_or (c : diamondComplex.RealizationCell 2) :
    c = diamondT1 ∨ c = diamondT2 := by
  rcases c with ⟨⟨σ, hmem⟩, hcard⟩
  obtain ⟨_, hsub⟩ := mem_diamondComplex_iff.mp hmem
  have hpow1 : ({0, 1, 2} : Finset (Fin 4)).powersetCard 3 = {{0, 1, 2}} := by decide
  have hpow2 : ({0, 2, 3} : Finset (Fin 4)).powersetCard 3 = {{0, 2, 3}} := by decide
  rcases hsub with h1 | h2
  · have hm := Finset.mem_powersetCard.mpr ⟨h1, hcard⟩
    rw [hpow1, Finset.mem_singleton] at hm
    exact Or.inl (RealizationCell.ext (hm.trans diamondT1_val.symm))
  · have hm := Finset.mem_powersetCard.mpr ⟨h2, hcard⟩
    rw [hpow2, Finset.mem_singleton] at hm
    exact Or.inr (RealizationCell.ext (hm.trans diamondT2_val.symm))

private lemma diamondT1_ne_diamondT2 : diamondT1 ≠ diamondT2 := fun h ↦ by
  have hval := congrArg (fun c : diamondComplex.RealizationCell 2 ↦ c.1.1) h
  rw [diamondT1_val, diamondT2_val] at hval
  exact (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3}) hval

private lemma diamondHilbertChain_two_expand (x : diamondComplex.HilbertChain 2) :
    x = x diamondT1 • diamondComplex.hilbertBasis 2 diamondT1 +
      x diamondT2 • diamondComplex.hilbertBasis 2 diamondT2 := by
  ext c
  rcases diamondCell_two_eq_or c with rfl | rfl
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diamondComplex.hilbertBasis_apply_self,
      diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2]
    ring
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diamondComplex.hilbertBasis_apply_self,
      diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2.symm]
    ring

/-- The two-triangle `diamondComplex` has trivial `2`-cycle space:
`\mathrm{ker}\,B_2 = \mathrm{ker}(\mathrm{boundaryUp}\;\mathrm{diamondComplex}\;1) = ⊥`. -/
theorem ker_boundaryUp_diamondComplex_one :
    LinearMap.ker (boundaryUp diamondComplex 1).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have hexp := diamondHilbertChain_two_expand x
  rw [hexp, map_add, map_smul, map_smul, boundaryUp_diamondT1, boundaryUp_diamondT2] at hx
  have hE12 : diamondE1 ≠ diamondE2 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE1_val, diamondE2_val] at hv
    exact (by decide : ({0, 1} : Finset (Fin 4)) ≠ {1, 2}) hv
  have hE13 : diamondE1 ≠ diamondE3 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE1_val, diamondE3_val] at hv
    exact (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 2}) hv
  have hE14 : diamondE1 ≠ diamondE4 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE1_val, diamondE4_val] at hv
    exact (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 3}) hv
  have hE15 : diamondE1 ≠ diamondE5 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE1_val, diamondE5_val] at hv
    exact (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3}) hv
  have hE51 : diamondE5 ≠ diamondE1 := hE15.symm
  have hE52 : diamondE5 ≠ diamondE2 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE5_val, diamondE2_val] at hv
    exact (by decide : ({2, 3} : Finset (Fin 4)) ≠ {1, 2}) hv
  have hE53 : diamondE5 ≠ diamondE3 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE5_val, diamondE3_val] at hv
    exact (by decide : ({2, 3} : Finset (Fin 4)) ≠ {0, 2}) hv
  have hE54 : diamondE5 ≠ diamondE4 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h; rw [diamondE5_val, diamondE4_val] at hv
    exact (by decide : ({2, 3} : Finset (Fin 4)) ≠ {0, 3}) hv
  have hx1 : x diamondT1 = 0 := by
    have h1 := congrArg (fun y : diamondComplex.HilbertChain 1 ↦ y diamondE1) hx
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      diamondComplex.hilbertBasis_apply_self,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE12,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE13,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE14,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE15] at h1
    linarith
  have hx2 : x diamondT2 = 0 := by
    have h5 := congrArg (fun y : diamondComplex.HilbertChain 1 ↦ y diamondE5) hx
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      diamondComplex.hilbertBasis_apply_self,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE51,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE52,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE53,
      diamondComplex.hilbertBasis_apply_of_ne 1 hE54] at h5
    linarith
  rw [hexp, hx1, hx2, zero_smul, zero_smul, add_zero]

/-- Dimension of the `1`-boundary subspace `\mathrm{im}\,B_2 ≤ ℋ_1(\mathrm{diamondComplex})` is
`2`. -/
theorem finrank_range_boundaryUp_diamondComplex_one :
    Module.finrank ℝ (LinearMap.range (boundaryUp diamondComplex 1).toLinearMap) = 2 := by
  rw [(treeAdjointBoundaryUpEquiv diamondComplex
    ker_boundaryUp_diamondComplex_one).toLinearEquiv.finrank_eq]
  exact finrank_diamondHilbertChain_two

/-- Concrete componentwise saddle coupling on `diamondComplex.HilbertChain 2` demonstrating
non-vacuous preservation of positive (`1`), zero (`0`), and negative (`1`) eigenvalue counts on
the `2`-dimensional boundary subspace `\mathrm{im}\,B_2 ≤ ℋ_1(\mathrm{diamondComplex})`. -/
theorem diamondComplex_acyclic_saddle_eigenvalueCounts :
    ∃ fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2,
      IsComponentwiseMap fUp ∧ ContDiff ℝ ⊤ fUp ∧
      ∃ θ : {θ : LinearMap.range (boundaryUp diamondComplex 1).toLinearMap //
          upCouplingOnRange diamondComplex 1 fUp θ = 0},
        HasOnlyRealEigenvalues
          (fderiv ℝ (upCouplingOnRange diamondComplex 1 fUp) θ.1).toLinearMap ∧
        posEigenvalueCount
          (fderiv ℝ (upCouplingOnRange diamondComplex 1 fUp) θ.1).toLinearMap = 1 ∧
        zeroEigenvalueCount
          (fderiv ℝ (upCouplingOnRange diamondComplex 1 fUp) θ.1).toLinearMap = 0 ∧
        negEigenvalueCount
          (fderiv ℝ (upCouplingOnRange diamondComplex 1 fUp) θ.1).toLinearMap = 1 := by
  let b₁ := diamondComplex.hilbertBasis 2 diamondT1
  let b₂ := diamondComplex.hilbertBasis 2 diamondT2
  let D : diamondComplex.HilbertChain 2 →L[ℝ] diamondComplex.HilbertChain 2 :=
    ContinuousLinearMap.smulRight (innerSL ℝ b₁) b₁ -
      ContinuousLinearMap.smulRight (innerSL ℝ b₂) b₂
  have hD_T1 : ∀ x, D x diamondT1 = x diamondT1 := fun x ↦ by
    change (⟪b₁, x⟫_ℝ • b₁ - ⟪b₂, x⟫_ℝ • b₂) diamondT1 = x diamondT1
    rw [diamondComplex.inner_hilbertBasis_left, diamondComplex.inner_hilbertBasis_left]
    simp only [b₁, b₂, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      diamondComplex.hilbertBasis_apply_self,
      diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2]
    ring
  have hD_T2 : ∀ x, D x diamondT2 = -x diamondT2 := fun x ↦ by
    change (⟪b₁, x⟫_ℝ • b₁ - ⟪b₂, x⟫_ℝ • b₂) diamondT2 = -x diamondT2
    rw [diamondComplex.inner_hilbertBasis_left, diamondComplex.inner_hilbertBasis_left]
    simp only [b₁, b₂, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      diamondComplex.hilbertBasis_apply_self,
      diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2.symm]
    ring
  have hcomp : IsComponentwiseMap D := isComponentwiseMap_iff.mpr fun x y c hxy ↦ by
    rcases diamondCell_two_eq_or c with rfl | rfl
    · rw [hD_T1, hD_T1, hxy]
    · rw [hD_T2, hD_T2, hxy]
  let θ₀ : {θ : LinearMap.range (boundaryUp diamondComplex 1).toLinearMap //
      upCouplingOnRange diamondComplex 1 D θ = 0} :=
    ⟨0, Subtype.ext (by simp [upCoupling_apply])⟩
  obtain ⟨hreal, hpos, hzero, hneg⟩ :=
    cor_tree_preserves_eigenvalueCounts diamondComplex ker_boundaryUp_diamondComplex_one hcomp θ₀
      (D.differentiable _)
  have hfd_D : fderiv ℝ D (ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1) θ₀.1.1) =
      D := D.hasFDerivAt.fderiv
  rw [hfd_D] at hpos hzero hneg
  let cellOfFin : Fin 2 → diamondComplex.RealizationCell 2 := fun i ↦
    if i = 0 then diamondT1 else diamondT2
  let eFin : diamondComplex.HilbertChain 2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i ↦ x (cellOfFin i)
      invFun := fun v ↦ v 0 • b₁ + v 1 • b₂
      left_inv := fun x ↦ by
        change x diamondT1 • b₁ + x diamondT2 • b₂ = x
        exact (diamondHilbertChain_two_expand x).symm
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · change (v 0 • b₁ + v 1 • b₂) diamondT1 = v 0
          simp only [b₁, b₂, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, diamondComplex.hilbertBasis_apply_self,
            diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2]
          ring
        · change (v 0 • b₁ + v 1 • b₂) diamondT2 = v 1
          simp only [b₁, b₂, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, diamondComplex.hilbertBasis_apply_self,
            diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2.symm]
          ring
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let basis2 : Module.Basis (Fin 2) ℝ (diamondComplex.HilbertChain 2) :=
    (Pi.basisFun ℝ (Fin 2)).map eFin.symm
  have hb0 : basis2 0 = b₁ := by
    change (Pi.basisFun ℝ (Fin 2) 0 0) • b₁ + (Pi.basisFun ℝ (Fin 2) 0 1) • b₂ = b₁
    simp
  have hb1 : basis2 1 = b₂ := by
    change (Pi.basisFun ℝ (Fin 2) 1 0) • b₁ + (Pi.basisFun ℝ (Fin 2) 1 1) • b₂ = b₂
    simp
  have hDb0 : D.toLinearMap (basis2 0) = basis2 0 := by
    rw [hb0]; ext c; rcases diamondCell_two_eq_or c with rfl | rfl
    · exact hD_T1 b₁
    · rw [ContinuousLinearMap.coe_coe, hD_T2 b₁]
      simp [b₁, diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2.symm]
  have hDb1 : D.toLinearMap (basis2 1) = -basis2 1 := by
    rw [hb1]; ext c; rcases diamondCell_two_eq_or c with rfl | rfl
    · rw [ContinuousLinearMap.coe_coe, hD_T1 b₂]
      simp [b₂, diamondComplex.hilbertBasis_apply_of_ne 2 diamondT1_ne_diamondT2]
    · exact hD_T2 b₂
  have hmat : LinearMap.toMatrix basis2 basis2 D.toLinearMap = Matrix.diagonal ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, hDb0, hDb1]
  have hchar : D.toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    rw [← D.toLinearMap.charpoly_toMatrix basis2, hmat, Matrix.charpoly_diagonal,
      Fin.prod_univ_two]
    rfl
  have hroots : D.toLinearMap.charpoly.roots = 1 ::ₘ {-1} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hpos_D : posEigenvalueCount D.toLinearMap = 1 := by
    rw [posEigenvalueCount_def, hroots, Multiset.filter_cons, Multiset.filter_singleton]
    have h1 : (0 : ℝ) < 1 := zero_lt_one
    have h2 : ¬ ((0 : ℝ) < -1) := by norm_num
    simp [h1, h2]
  have hzero_D : zeroEigenvalueCount D.toLinearMap = 0 := by
    rw [zeroEigenvalueCount_def, hroots, Multiset.filter_cons, Multiset.filter_singleton]
    have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
    have h2 : (-1 : ℝ) ≠ 0 := by norm_num
    simp [h1, h2]
  have hneg_D : negEigenvalueCount D.toLinearMap = 1 := by
    rw [negEigenvalueCount_def, hroots, Multiset.filter_cons, Multiset.filter_singleton]
    have h1 : ¬ ((1 : ℝ) < 0) := by norm_num
    have h2 : (-1 : ℝ) < 0 := by norm_num
    simp [h1, h2]
  exact ⟨D, hcomp, D.contDiff, θ₀, hreal, hpos.trans hpos_D, hzero.trans hzero_D,
    hneg.trans hneg_D⟩

end DiamondNonVacuity

end Papers.arxiv_2204_08350
