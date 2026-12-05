module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extendable Orthogonal Sets of Integral Vectors: Core Definitions

Formalization of the foundational definitions, symmetry operations, dimension-$2$ case, and
Section 1 concrete examples from Fernando Chamizo and Jorge Jiménez Urroz,
*Extendable orthogonal sets of integral vectors* (`arXiv:2203.10635`):
1. Canonical lattice embedding `intVecToEuclidean : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)`
   with linearity, norm-squared, and inner-product correspondence with integral dot products.
2. Finite orthogonal integral sets `orthogonalIntSet d N n` ($\mathcal{O}_d(N, n)$) and the
   linear-algebraic bridge to bases of `EuclideanSpace ℝ (Fin d)` when $0 < N$.
3. Extendable norm sets `extendableNormSet d n₁ n₂` ($\mathcal{C}_d(n_1, n_2)$) with right
   monotonicity and transitivity.
4. Lattice symmetries: signed coordinate permutations `signedPerm` and coordinate embeddings
   `embedIntVec`, together with disjoint block unions.
5. Problem statement `HasExtendableOrthoBasis`, conjectures `FourDimExtendableConjecture` and
   `FourDvdExtendableConjecture`, the unconditional $d = 2$ proof, and Section 1 witnesses for
   $N \in \{35, 49, 117, 126\}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `intVecToEuclidean`, `intVecToEuclidean_def`, `intVecToEuclidean_apply`,
  `intVecToEuclidean_injective`, `norm_sq_intVecToEuclidean`, `inner_intVecToEuclidean`,
  `norm_intVecToEuclidean_eq_sqrt_iff`
- `orthogonalIntSet`, `orthogonalIntSet_def`, `mem_orthogonalIntSet_iff`,
  `mem_orthogonalIntSet_iff_dotProduct`, `orthogonalIntSet_subset`,
  `linearIndependent_of_mem_orthogonalIntSet`, `card_le_of_mem_orthogonalIntSet`,
  `exists_basis_of_mem_orthogonalIntSet`, `image_basis_mem_orthogonalIntSet`
- `extendableNormSet`, `extendableNormSet_def`, `mem_extendableNormSet_iff`,
  `extendableNormSet_subset_mono_right`, `extendableNormSet_trans`
- `signedPerm`, `signedPerm_def`, `signedPerm_apply`, `signedPermAddEquiv`,
  `signedPerm_injective`, `dotProduct_signedPerm`, `signedPerm_image_mem_orthogonalIntSet`
- `embedIntVec`, `embedIntVec_def`, `embedIntVec_apply_map`,
  `embedIntVec_apply_not_mem_range`, `embedIntVec_injective`, `dotProduct_embedIntVec`,
  `embedIntVec_image_mem_orthogonalIntSet`, `orthogonalIntSet_disjoint_union`
- `HasExtendableOrthoBasis`, `hasExtendableOrthoBasis_def`, `hasExtendableOrthoBasis_iff`,
  `hasExtendableOrthoBasis_iff_extendableNormSet_eq`, `FourDimExtendableConjecture`,
  `fourDimExtendableConjecture_def`, `fourDimExtendableConjecture_iff`,
  `FourDvdExtendableConjecture`, `fourDvdExtendableConjecture_def`,
  `fourDvdExtendableConjecture_iff`, `hasExtendableOrthoBasis_two`, `extendableNormSet_two_eq`
- `thirtyFive_singleton_mem_orthogonalIntSet`, `thirtyFive_not_extendable`,
  `thirtyFive_not_mem_extendableNormSet`, `fortyNine_basis_mem_orthogonalIntSet`,
  `fortyNine_singleton_extends_basis`, `hundredSeventeen_two_mem_orthogonalIntSet`,
  `hundredSeventeen_three_eq_empty`, `hundredSeventeen_not_extendable_three`,
  `hundredSeventeen_not_mem_extendableNormSet`, `hundredTwentySix_basis_mem_orthogonalIntSet`,
  `not_hasExtendableOrthoBasis_three`

## Source correspondence

Specification file: `main.tex`:
-  (lines 86–88): `Papers.arxiv_2203_10635.HasExtendableOrthoBasis`.
- Dimension $d = 2$ remark (line 91): `Papers.arxiv_2203_10635.hasExtendableOrthoBasis_two`,
  `Papers.arxiv_2203_10635.extendableNormSet_two_eq`.
- Section 1 concrete examples (lines 95–101, 141–148):
  `Papers.arxiv_2203_10635.thirtyFive_singleton_mem_orthogonalIntSet`,
  `Papers.arxiv_2203_10635.thirtyFive_not_extendable`,
  `Papers.arxiv_2203_10635.thirtyFive_not_mem_extendableNormSet`,
  `Papers.arxiv_2203_10635.not_hasExtendableOrthoBasis_three`,
  `Papers.arxiv_2203_10635.fortyNine_basis_mem_orthogonalIntSet`,
  `Papers.arxiv_2203_10635.fortyNine_singleton_extends_basis`,
  `Papers.arxiv_2203_10635.hundredSeventeen_two_mem_orthogonalIntSet`,
  `Papers.arxiv_2203_10635.hundredSeventeen_three_eq_empty`,
  `Papers.arxiv_2203_10635.hundredSeventeen_not_extendable_three`,
  `Papers.arxiv_2203_10635.hundredSeventeen_not_mem_extendableNormSet`,
  `Papers.arxiv_2203_10635.hundredTwentySix_basis_mem_orthogonalIntSet`.
- Notation $\mathcal{O}_d(N, n)$ and $\mathcal{C}_d(n_1, n_2)$ (lines 107–121):
  `Papers.arxiv_2203_10635.orthogonalIntSet`,
  `Papers.arxiv_2203_10635.extendableNormSet`.
-  (lines 135–137):
  `Papers.arxiv_2203_10635.FourDimExtendableConjecture`.
- Divisibility by $4$ conjecture (lines 664–666):
  `Papers.arxiv_2203_10635.FourDvdExtendableConjecture`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_10635

/-! ### Integral lattice embedding -/

section LatticeEmbedding

/-- Canonical embedding of integral vectors `ℤ^d` into `EuclideanSpace ℝ (Fin d)`. -/
def intVecToEuclidean {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

theorem intVecToEuclidean_def {d : ℕ} (v : Fin d → ℤ) :
    intVecToEuclidean v = WithLp.toLp 2 (fun i ↦ (v i : ℝ)) := by
  rfl

@[simp, grind =]
theorem intVecToEuclidean_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    intVecToEuclidean v i = (v i : ℝ) := by
  rfl

/-- The lattice embedding `intVecToEuclidean` is injective. -/
theorem intVecToEuclidean_injective {d : ℕ} :
    Function.Injective (intVecToEuclidean (d := d)) := by
  intro u v huv
  funext i
  have hi : (u i : ℝ) = (v i : ℝ) := by
    simpa only [intVecToEuclidean_apply] using congr_fun (congr_arg WithLp.ofLp huv) i
  exact Int.cast_injective hi

@[simp]
theorem intVecToEuclidean_inj {d : ℕ} {u v : Fin d → ℤ} :
    intVecToEuclidean u = intVecToEuclidean v ↔ u = v :=
  intVecToEuclidean_injective.eq_iff

@[simp]
theorem intVecToEuclidean_zero {d : ℕ} :
    intVecToEuclidean (0 : Fin d → ℤ) = 0 := by
  ext i
  simp

@[simp]
theorem intVecToEuclidean_add {d : ℕ} (u v : Fin d → ℤ) :
    intVecToEuclidean (u + v) = intVecToEuclidean u + intVecToEuclidean v := by
  ext i
  simp

@[simp]
theorem intVecToEuclidean_neg {d : ℕ} (v : Fin d → ℤ) :
    intVecToEuclidean (-v) = -intVecToEuclidean v := by
  ext i
  simp

@[simp]
theorem intVecToEuclidean_sub {d : ℕ} (u v : Fin d → ℤ) :
    intVecToEuclidean (u - v) = intVecToEuclidean u - intVecToEuclidean v := by
  ext i
  simp

/-- Scalar multiplication by `ℤ` commutes with `intVecToEuclidean`. -/
theorem intVecToEuclidean_zsmul {d : ℕ} (k : ℤ) (v : Fin d → ℤ) :
    intVecToEuclidean (k • v) = k • intVecToEuclidean v := by
  ext i
  simp

/-- The squared Euclidean norm of `intVecToEuclidean v` equals the integral dot product
`v ⬝ᵥ v` cast to `ℝ`. -/
theorem norm_sq_intVecToEuclidean {d : ℕ} (v : Fin d → ℤ) :
    ‖intVecToEuclidean v‖ ^ 2 = ((v ⬝ᵥ v : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- The Euclidean inner product of `intVecToEuclidean u` and `intVecToEuclidean v` equals
the integral dot product `u ⬝ᵥ v` cast to `ℝ`. -/
theorem inner_intVecToEuclidean {d : ℕ} (u v : Fin d → ℤ) :
    ⟪intVecToEuclidean u, intVecToEuclidean v⟫_ℝ = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  rw [intVecToEuclidean_def, intVecToEuclidean_def, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

/-- An integral vector `v` has Euclidean norm `Real.sqrt N` if and only if `v ⬝ᵥ v = N`. -/
theorem norm_intVecToEuclidean_eq_sqrt_iff {d : ℕ} (v : Fin d → ℤ) (N : ℕ) :
    ‖intVecToEuclidean v‖ = Real.sqrt N ↔ v ⬝ᵥ v = (N : ℤ) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sq_intVecToEuclidean,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  exact_mod_cast Iff.rfl

end LatticeEmbedding

/-! ### Orthogonal integral sets and basis bridge -/

section OrthogonalIntSet

/-- The collection $\mathcal{O}_d(N, n)$ of $n$-element sets of pairwise orthogonal integral
vectors in `ℤ^d` each having Euclidean norm $\sqrt{N}$. -/
def orthogonalIntSet (d N n : ℕ) : Set (Finset (Fin d → ℤ)) :=
  {S : Finset (Fin d → ℤ) |
    S.card = n ∧
      (∀ v ∈ S, ‖intVecToEuclidean v‖ = Real.sqrt N) ∧
      (S : Set (Fin d → ℤ)).Pairwise fun u v ↦ ⟪intVecToEuclidean u, intVecToEuclidean v⟫_ℝ = 0}

theorem orthogonalIntSet_def (d N n : ℕ) :
    orthogonalIntSet d N n =
      {S : Finset (Fin d → ℤ) |
        S.card = n ∧
          (∀ v ∈ S, ‖intVecToEuclidean v‖ = Real.sqrt N) ∧
          (S : Set (Fin d → ℤ)).Pairwise fun u v ↦
            ⟪intVecToEuclidean u, intVecToEuclidean v⟫_ℝ = 0} := by
  rfl

theorem mem_orthogonalIntSet_iff {d N n : ℕ} {S : Finset (Fin d → ℤ)} :
    S ∈ orthogonalIntSet d N n ↔
      S.card = n ∧
        (∀ v ∈ S, ‖intVecToEuclidean v‖ = Real.sqrt N) ∧
        (S : Set (Fin d → ℤ)).Pairwise fun u v ↦
          ⟪intVecToEuclidean u, intVecToEuclidean v⟫_ℝ = 0 :=
  Iff.rfl

/-- Characterization of `orthogonalIntSet` entirely in terms of integral dot products. -/
theorem mem_orthogonalIntSet_iff_dotProduct {d N n : ℕ} {S : Finset (Fin d → ℤ)} :
    S ∈ orthogonalIntSet d N n ↔
      S.card = n ∧
        (∀ v ∈ S, v ⬝ᵥ v = (N : ℤ)) ∧
        (S : Set (Fin d → ℤ)).Pairwise fun u v ↦ u ⬝ᵥ v = 0 := by
  rw [mem_orthogonalIntSet_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp_rw [norm_intVecToEuclidean_eq_sqrt_iff]
  · simp_rw [Set.Pairwise, inner_intVecToEuclidean, Int.cast_eq_zero]

/-- Any subset of an orthogonal integral set of norm $\sqrt{N}$ is again an orthogonal integral
set of norm $\sqrt{N}$. -/
theorem orthogonalIntSet_subset {d N n' : ℕ} {S S' : Finset (Fin d → ℤ)}
    (hS' : S' ∈ orthogonalIntSet d N n') (hsub : S ⊆ S') :
    S ∈ orthogonalIntSet d N S.card := by
  rw [mem_orthogonalIntSet_iff] at hS' ⊢
  refine ⟨rfl, fun v hv ↦ hS'.2.1 v (hsub hv), ?_⟩
  exact hS'.2.2.mono (Finset.coe_subset.mpr hsub)

/-- For $N > 0$, the Euclidean images of vectors in $S \in \mathcal{O}_d(N, n)$ are linearly
independent over `ℝ`. -/
theorem linearIndependent_of_mem_orthogonalIntSet {d N n : ℕ} {S : Finset (Fin d → ℤ)}
    (hN : 0 < N) (hS : S ∈ orthogonalIntSet d N n) :
    LinearIndependent ℝ (fun v : S ↦ intVecToEuclidean v.1) := by
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS
  have hsqrt : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
  let w : S → EuclideanSpace ℝ (Fin d) := fun v ↦ (Real.sqrt N)⁻¹ • intVecToEuclidean v.1
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [w, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        inner_intVecToEuclidean, hS.2.1 u.1 u.2, ↓reduceIte]
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
      push_cast
      exact inv_mul_cancel₀ hNr
    · have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp only [w, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        inner_intVecToEuclidean, hS.2.2 u.2 v.2 hne, Int.cast_zero, mul_zero, huv, ↓reduceIte]
  have hli := hw.linearIndependent
  have hsmul : (fun v : S ↦ intVecToEuclidean v.1) =
      fun v : S ↦ (Units.mk0 (Real.sqrt N) hsqrt : ℝ) • w v := by
    ext v i
    simp [w, smul_smul, mul_inv_cancel₀ hsqrt]
  rw [hsmul]
  exact hli.units_smul _

/-- For $N > 0$, any orthogonal integral set in $\mathcal{O}_d(N, n)$ satisfies $n \le d$. -/
theorem card_le_of_mem_orthogonalIntSet {d N n : ℕ} {S : Finset (Fin d → ℤ)}
    (hN : 0 < N) (hS : S ∈ orthogonalIntSet d N n) : n ≤ d := by
  have hli := linearIndependent_of_mem_orthogonalIntSet hN hS
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_euclideanSpace_fin, (mem_orthogonalIntSet_iff.mp hS).1] at hle
  exact hle

/-- For $N > 0$, any $d$-element orthogonal integral set in $\mathcal{O}_d(N, d)$ induces an
orthogonal `Module.Basis` of `EuclideanSpace ℝ (Fin d)` consisting of its Euclidean images. -/
theorem exists_basis_of_mem_orthogonalIntSet {d N : ℕ} {S : Finset (Fin d → ℤ)}
    (hN : 0 < N) (hS : S ∈ orthogonalIntSet d N d) :
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      Set.range b = intVecToEuclidean '' (S : Set (Fin d → ℤ)) ∧
        (∀ i, b i ∈ Set.range intVecToEuclidean) ∧
        (∀ i, ‖b i‖ = Real.sqrt N) ∧
        Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0 := by
  have hS' := mem_orthogonalIntSet_iff.mp hS
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS'.1])).symm
  let f : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ intVecToEuclidean (e i).1
  have hli : LinearIndependent ℝ f :=
    (linearIndependent_of_mem_orthogonalIntSet hN hS).comp e e.injective
  let b := _root_.basisOfLinearIndependentOfCardEqFinrank' f hli (by simp)
  have hb : ⇑b = f := _root_.coe_basisOfLinearIndependentOfCardEqFinrank' f hli (by simp)
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [hb, Set.mem_range, f, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(e i).1, (e i).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e.symm ⟨v, hv⟩, by simp⟩
  · intro i
    rw [hb]
    exact ⟨(e i).1, rfl⟩
  · intro i
    rw [hb]
    exact hS'.2.1 (e i).1 (e i).2
  · intro i j hij
    rw [hb]
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    exact hS'.2.2 (e i).2 (e j).2 hne

/-- Conversely, an orthogonal basis of `EuclideanSpace ℝ (Fin d)` consisting of integral vectors
of norm $\sqrt{N}$ yields a set in $\mathcal{O}_d(N, d)$ with the same range. -/
theorem image_basis_mem_orthogonalIntSet {d N : ℕ}
    {b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    (hint : ∀ i, b i ∈ Set.range intVecToEuclidean)
    (hnorm : ∀ i, ‖b i‖ = Real.sqrt N)
    (horth : Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0) :
    ∃ S ∈ orthogonalIntSet d N d,
      Set.range b = intVecToEuclidean '' (S : Set (Fin d → ℤ)) := by
  classical
  let w : Fin d → (Fin d → ℤ) := fun i ↦ (hint i).choose
  have hw : ∀ i, intVecToEuclidean (w i) = b i := fun i ↦ (hint i).choose_spec
  have hwinj : Function.Injective w := by
    intro i j hij
    apply b.injective
    rw [← hw i, ← hw j, hij]
  let S : Finset (Fin d → ℤ) := Finset.univ.image w
  refine ⟨S, ?_, ?_⟩
  · rw [mem_orthogonalIntSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [S, Finset.card_image_of_injective _ hwinj]
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rw [hw i, hnorm i]
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
      rw [hw i, hw j]
      exact horth hij
  · ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨w i, ⟨i, rfl⟩, hw i⟩
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hw i).symm⟩

end OrthogonalIntSet

/-! ### Extendable norm sets $\mathcal{C}_d(n_1, n_2)$ -/

section ExtendableNormSet

/-- The set $\mathcal{C}_d(n_1, n_2)$ of positive integers $N$ such that every
$S \in \mathcal{O}_d(N, n_1)$ extends to some $S' \in \mathcal{O}_d(N, n_2)$. -/
def extendableNormSet (d n₁ n₂ : ℕ) : Set ℕ :=
  {N : ℕ | 0 < N ∧ ∀ S ∈ orthogonalIntSet d N n₁, ∃ S' ∈ orthogonalIntSet d N n₂, S ⊆ S'}

theorem extendableNormSet_def (d n₁ n₂ : ℕ) :
    extendableNormSet d n₁ n₂ =
      {N : ℕ | 0 < N ∧ ∀ S ∈ orthogonalIntSet d N n₁, ∃ S' ∈ orthogonalIntSet d N n₂, S ⊆ S'} := by
  rfl

theorem mem_extendableNormSet_iff {d n₁ n₂ N : ℕ} :
    N ∈ extendableNormSet d n₁ n₂ ↔
      0 < N ∧ ∀ S ∈ orthogonalIntSet d N n₁, ∃ S' ∈ orthogonalIntSet d N n₂, S ⊆ S' :=
  Iff.rfl

private lemma exists_superset_subset_card_eq {α : Type*}
    {S T : Finset α} {k : ℕ} (hST : S ⊆ T) (hSk : S.card ≤ k) (hkT : k ≤ T.card) :
    ∃ U : Finset α, S ⊆ U ∧ U ⊆ T ∧ U.card = k := by
  classical
  have hsdiff : k - S.card ≤ (T \ S).card := by
    rw [Finset.card_sdiff_of_subset hST]
    omega
  obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq hsdiff
  refine ⟨S ∪ t, Finset.subset_union_left, Finset.union_subset hST ?_, ?_⟩
  · exact htSub.trans Finset.sdiff_subset
  · have hdisj : Disjoint S t := Finset.disjoint_left.mpr fun x hxS hxt ↦
      (Finset.mem_sdiff.mp (htSub hxt)).2 hxS
    rw [Finset.card_union_of_disjoint hdisj, htCard]
    omega

/-- Monotonicity of $\mathcal{C}_d(n_1, n_2)$ in the second index: if $n_1 \le n_2' \le n_2$,
then $\mathcal{C}_d(n_1, n_2) \subseteq \mathcal{C}_d(n_1, n_2')$. -/
theorem extendableNormSet_subset_mono_right {d n₁ n₂' n₂ : ℕ}
    (h₁ : n₁ ≤ n₂') (h₂ : n₂' ≤ n₂) :
    extendableNormSet d n₁ n₂ ⊆ extendableNormSet d n₁ n₂' := by
  classical
  intro N hN
  rw [mem_extendableNormSet_iff] at hN ⊢
  refine ⟨hN.1, fun S hS ↦ ?_⟩
  obtain ⟨S', hS', hSS'⟩ := hN.2 S hS
  have hScard : S.card = n₁ := (mem_orthogonalIntSet_iff.mp hS).1
  have hS'card : S'.card = n₂ := (mem_orthogonalIntSet_iff.mp hS').1
  obtain ⟨U, hSU, hUS', hUcard⟩ :=
    exists_superset_subset_card_eq hSS' (hScard ▸ h₁) (hS'card ▸ h₂)
  exact ⟨U, hUcard ▸ orthogonalIntSet_subset hS' hUS', hSU⟩

/-- Transitivity of extendability: $\mathcal{C}_d(n_1, m) \cap \mathcal{C}_d(m, n_2)
\subseteq \mathcal{C}_d(n_1, n_2)$. -/
theorem extendableNormSet_trans {d n₁ m n₂ N : ℕ}
    (h₁ : N ∈ extendableNormSet d n₁ m) (h₂ : N ∈ extendableNormSet d m n₂) :
    N ∈ extendableNormSet d n₁ n₂ := by
  rw [mem_extendableNormSet_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun S hS ↦ ?_⟩
  obtain ⟨S', hS', hSS'⟩ := h₁.2 S hS
  obtain ⟨S'', hS'', hS'S''⟩ := h₂.2 S' hS'
  exact ⟨S'', hS'', hSS'.trans hS'S''⟩

end ExtendableNormSet

/-! ### Symmetries: signed coordinate permutations and coordinate embeddings -/

section Symmetries

/-- Signed coordinate permutation on `ℤ^d` given by a coordinate permutation `σ` and sign
vector `ε : Fin d → ℤˣ`. -/
def signedPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (v : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ (ε i : ℤ) * v (σ i)

theorem signedPerm_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (v : Fin d → ℤ) :
    signedPerm σ ε v = fun i ↦ (ε i : ℤ) * v (σ i) := by
  rfl

@[simp, grind =]
theorem signedPerm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (v : Fin d → ℤ)
    (i : Fin d) :
    signedPerm σ ε v i = (ε i : ℤ) * v (σ i) := by
  rfl

/-- Signed coordinate permutations as additive automorphisms of `ℤ^d`. -/
def signedPermAddEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) :
    (Fin d → ℤ) ≃+ (Fin d → ℤ) where
  toFun := signedPerm σ ε
  invFun := signedPerm σ⁻¹ (fun i ↦ (ε (σ⁻¹ i))⁻¹)
  left_inv v := by
    funext i
    simp only [signedPerm_apply]
    rcases Int.units_eq_one_or (ε (σ.symm i)) with h | h <;> simp [h]
  right_inv v := by
    funext i
    simp only [signedPerm_apply]
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  map_add' u v := by
    funext i
    simp [mul_add]

@[simp]
theorem signedPermAddEquiv_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (v : Fin d → ℤ) :
    signedPermAddEquiv σ ε v = signedPerm σ ε v := by
  rfl

@[simp]
theorem signedPermAddEquiv_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (v : Fin d → ℤ) :
    (signedPermAddEquiv σ ε).symm v = signedPerm σ⁻¹ (fun i ↦ (ε (σ⁻¹ i))⁻¹) v := by
  rfl

/-- Signed coordinate permutations are injective on `ℤ^d`. -/
theorem signedPerm_injective {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) :
    Function.Injective (signedPerm σ ε) :=
  (signedPermAddEquiv σ ε).injective

/-- Signed coordinate permutations preserve the integral dot product. -/
theorem dotProduct_signedPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (u v : Fin d → ℤ) :
    signedPerm σ ε u ⬝ᵥ signedPerm σ ε v = u ⬝ᵥ v := by
  simp only [dotProduct, signedPerm_apply]
  have hsq : ∀ i : Fin d, ((ε i : ℤ) * u (σ i)) * ((ε i : ℤ) * v (σ i)) = u (σ i) * v (σ i) := by
    intro i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  simp_rw [hsq]
  exact Equiv.sum_comp σ (fun i ↦ u i * v i)

/-- Signed coordinate permutations preserve membership in $\mathcal{O}_d(N, n)$. -/
theorem signedPerm_image_mem_orthogonalIntSet {d N n : ℕ} (σ : Equiv.Perm (Fin d))
    (ε : Fin d → ℤˣ) {S : Finset (Fin d → ℤ)} (hS : S ∈ orthogonalIntSet d N n) :
    S.image (signedPerm σ ε) ∈ orthogonalIntSet d N n := by
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S (signedPerm_injective σ ε), hS.1]
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [dotProduct_signedPerm, hS.2.1 v hv]
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg _ h)
    rw [dotProduct_signedPerm]
    exact hS.2.2 hv₁ hv₂ hvne

/-- Embed an integral vector from `ℤ^m` into `ℤ^d` along a coordinate injection `ι : Fin m ↪ Fin d`,
padding coordinates outside the range of `ι` by `0`. -/
noncomputable def embedIntVec {m d : ℕ} (ι : Fin m ↪ Fin d) (v : Fin m → ℤ) : Fin d → ℤ :=
  Function.extend ι v 0

theorem embedIntVec_def {m d : ℕ} (ι : Fin m ↪ Fin d) (v : Fin m → ℤ) :
    embedIntVec ι v = Function.extend ι v 0 := by
  rfl

@[simp, grind =]
theorem embedIntVec_apply_map {m d : ℕ} (ι : Fin m ↪ Fin d) (v : Fin m → ℤ) (i : Fin m) :
    embedIntVec ι v (ι i) = v i :=
  ι.injective.extend_apply v 0 i

@[simp]
theorem embedIntVec_apply_not_mem_range {m d : ℕ} (ι : Fin m ↪ Fin d) (v : Fin m → ℤ)
    {j : Fin d} (hj : j ∉ Set.range ι) :
    embedIntVec ι v j = 0 :=
  Function.extend_apply' v (0 : Fin d → ℤ) j (by simpa [Set.mem_range] using hj)

/-- Coordinate embeddings along `ι : Fin m ↪ Fin d` are injective. -/
theorem embedIntVec_injective {m d : ℕ} (ι : Fin m ↪ Fin d) :
    Function.Injective (embedIntVec ι) := by
  intro u v huv
  funext i
  have hi := congr_fun huv (ι i)
  simpa only [embedIntVec_apply_map] using hi

/-- Coordinate embeddings preserve the integral dot product. -/
theorem dotProduct_embedIntVec {m d : ℕ} (ι : Fin m ↪ Fin d) (u v : Fin m → ℤ) :
    embedIntVec ι u ⬝ᵥ embedIntVec ι v = u ⬝ᵥ v := by
  classical
  simp only [dotProduct]
  have hsub : ∑ j : Fin d, embedIntVec ι u j * embedIntVec ι v j =
      ∑ j ∈ Finset.univ.image ι, embedIntVec ι u j * embedIntVec ι v j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hj' : j ∉ Set.range ι := by
      simpa [Finset.mem_image, Finset.mem_univ, Set.mem_range] using hj
    simp [embedIntVec_apply_not_mem_range ι u hj']
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ ι.injective hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Vectors embedded along disjoint coordinate injections have zero dot product. -/
theorem dotProduct_embedIntVec_of_disjoint {m₁ m₂ d : ℕ}
    {ι₁ : Fin m₁ ↪ Fin d} {ι₂ : Fin m₂ ↪ Fin d}
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂))
    (u : Fin m₁ → ℤ) (v : Fin m₂ → ℤ) :
    embedIntVec ι₁ u ⬝ᵥ embedIntVec ι₂ v = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ Set.range ι₁
  · have hj₂ : j ∉ Set.range ι₂ := Set.disjoint_left.mp hdisj hj
    simp [embedIntVec_apply_not_mem_range ι₂ v hj₂]
  · simp [embedIntVec_apply_not_mem_range ι₁ u hj]

/-- Coordinate embeddings preserve membership in orthogonal integral sets:
`S ∈ O_m(N, n)` maps to `S.image (embedIntVec ι) ∈ O_d(N, n)`. -/
theorem embedIntVec_image_mem_orthogonalIntSet {m d N n : ℕ} (ι : Fin m ↪ Fin d)
    {S : Finset (Fin m → ℤ)} (hS : S ∈ orthogonalIntSet m N n) :
    S.image (embedIntVec ι) ∈ orthogonalIntSet d N n := by
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S (embedIntVec_injective ι), hS.1]
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [dotProduct_embedIntVec, hS.2.1 v hv]
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg _ h)
    rw [dotProduct_embedIntVec]
    exact hS.2.2 hv₁ hv₂ hvne

private lemma eq_zero_of_dotProduct_self_eq_zero {d : ℕ} {v : Fin d → ℤ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  funext i
  have hsum : ∑ j : Fin d, v j * v j = 0 := hv
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ v j * v j :=
    fun j _ ↦ mul_self_nonneg (v j)
  have hi : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

/-- Mutually orthogonal subsets `S₁ ∈ O_d(N, n₁)` and `S₂ ∈ O_d(N, n₂)` with `S₁` consisting of
nonzero vectors are disjoint and unite into `S₁ ∪ S₂ ∈ O_d(N, n₁ + n₂)`. -/
theorem orthogonalIntSet_disjoint_union {d N n₁ n₂ : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)}
    (hS₁ : S₁ ∈ orthogonalIntSet d N n₁) (hS₂ : S₂ ∈ orthogonalIntSet d N n₂)
    (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, u ⬝ᵥ v = 0) (hne : ∀ v ∈ S₁, v ≠ 0) :
    S₁ ∪ S₂ ∈ orthogonalIntSet d N (n₁ + n₂) := by
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS₁ hS₂ ⊢
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    exact hne v hv₁ (eq_zero_of_dotProduct_self_eq_zero (horth v hv₁ v hv₂))
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hS₁.1, hS₂.1]
  · intro v hv
    rcases Finset.mem_union.mp hv with hv₁ | hv₂
    · exact hS₁.2.1 v hv₁
    · exact hS₂.2.1 v hv₂
  · intro u hu v hv huv
    rcases Finset.mem_coe.mp hu with hu'
    rcases Finset.mem_coe.mp hv with hv'
    rcases Finset.mem_union.mp hu' with hu₁ | hu₂ <;>
      rcases Finset.mem_union.mp hv' with hv₁ | hv₂
    · exact hS₁.2.2 hu₁ hv₁ huv
    · exact horth u hu₁ v hv₂
    · rw [dotProduct_comm]
      exact horth v hv₁ u hu₂
    · exact hS₂.2.2 hu₂ hv₂ huv

/-- Mutually orthogonal subsets `S₁ ∈ O_d(N, n₁)` and `S₂ ∈ O_d(N, n₂)` with $N > 0$ are disjoint
and unite into `S₁ ∪ S₂ ∈ O_d(N, n₁ + n₂)`. -/
theorem orthogonalIntSet_disjoint_union_of_pos {d N n₁ n₂ : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)}
    (hN : 0 < N) (hS₁ : S₁ ∈ orthogonalIntSet d N n₁) (hS₂ : S₂ ∈ orthogonalIntSet d N n₂)
    (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, u ⬝ᵥ v = 0) :
    S₁ ∪ S₂ ∈ orthogonalIntSet d N (n₁ + n₂) := by
  refine orthogonalIntSet_disjoint_union hS₁ hS₂ horth fun v hv h0 ↦ ?_
  have hsq : v ⬝ᵥ v = (N : ℤ) := (mem_orthogonalIntSet_iff_dotProduct.mp hS₁).2.1 v hv
  rw [h0, dotProduct_zero] at hsq
  exact (Nat.cast_ne_zero (R := ℤ)).mpr hN.ne' hsq.symm

end Symmetries

/-! ### Problem statement, conjectures, dimension 2, and Section 1 witnesses -/

section ProblemAndExamples

/-- Dimension `d` has the extendable orthogonal basis property: for every $N > 0$ and every
nonempty orthogonal set $S \in \mathcal{O}_d(N, n)$, $S$ extends to an orthogonal basis of
`EuclideanSpace ℝ (Fin d)` consisting of integral vectors of norm $\sqrt{N}$. -/
def HasExtendableOrthoBasis (d : ℕ) : Prop :=
  ∀ N n : ℕ, 0 < N → 1 ≤ n → ∀ S ∈ orthogonalIntSet d N n,
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (intVecToEuclidean '' (S : Set (Fin d → ℤ)) ⊆ Set.range b) ∧
        (∀ i, b i ∈ Set.range intVecToEuclidean) ∧
        (∀ i, ‖b i‖ = Real.sqrt N) ∧
        Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0

theorem hasExtendableOrthoBasis_def (d : ℕ) :
    HasExtendableOrthoBasis d =
      (∀ N n : ℕ, 0 < N → 1 ≤ n → ∀ S ∈ orthogonalIntSet d N n,
        ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          (intVecToEuclidean '' (S : Set (Fin d → ℤ)) ⊆ Set.range b) ∧
            (∀ i, b i ∈ Set.range intVecToEuclidean) ∧
            (∀ i, ‖b i‖ = Real.sqrt N) ∧
            Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0) := by
  rfl

theorem hasExtendableOrthoBasis_iff (d : ℕ) :
    HasExtendableOrthoBasis d ↔
      ∀ N n : ℕ, 0 < N → 1 ≤ n → ∀ S ∈ orthogonalIntSet d N n,
        ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          (intVecToEuclidean '' (S : Set (Fin d → ℤ)) ⊆ Set.range b) ∧
            (∀ i, b i ∈ Set.range intVecToEuclidean) ∧
            (∀ i, ‖b i‖ = Real.sqrt N) ∧
            Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0 :=
  Iff.rfl

/-- `HasExtendableOrthoBasis d` holds if and only if $\mathcal{C}_d(n_1, n_2) = \mathbb{Z}^+$
for all $1 \le n_1 < n_2 \le d$. -/
theorem hasExtendableOrthoBasis_iff_extendableNormSet_eq (d : ℕ) :
    HasExtendableOrthoBasis d ↔
      ∀ n₁ n₂, 1 ≤ n₁ → n₁ < n₂ → n₂ ≤ d → extendableNormSet d n₁ n₂ = Set.Ici 1 := by
  classical
  rw [hasExtendableOrthoBasis_iff]
  constructor
  · intro h n₁ n₂ hn₁ hn₁₂ hn₂d
    refine Set.Subset.antisymm ?_ ?_
    · intro N hN
      exact (mem_extendableNormSet_iff.mp hN).1
    · intro N hN
      have hNpos : 0 < N := hN
      rw [mem_extendableNormSet_iff]
      refine ⟨hNpos, fun S hS ↦ ?_⟩
      obtain ⟨b, hsub, hint, hnorm, horth⟩ := h N n₁ hNpos hn₁ S hS
      obtain ⟨Sfull, hSfull, hrange⟩ := image_basis_mem_orthogonalIntSet hint hnorm horth
      have hSSfull : S ⊆ Sfull := by
        intro v hv
        have hvmem : intVecToEuclidean v ∈ intVecToEuclidean '' (Sfull : Set (Fin d → ℤ)) := by
          rw [← hrange]
          exact hsub ⟨v, hv, rfl⟩
        rcases hvmem with ⟨w, hw, hwv⟩
        have hvw : v = w := intVecToEuclidean_injective hwv.symm
        exact hvw ▸ Finset.mem_coe.mp hw
      have hScard : S.card = n₁ := (mem_orthogonalIntSet_iff.mp hS).1
      have hSfullcard : Sfull.card = d := (mem_orthogonalIntSet_iff.mp hSfull).1
      obtain ⟨U, hSU, hUSfull, hUcard⟩ :=
        exists_superset_subset_card_eq hSSfull (hScard ▸ hn₁₂.le) (hSfullcard.symm ▸ hn₂d)
      exact ⟨U, hUcard ▸ orthogonalIntSet_subset hSfull hUSfull, hSU⟩
  · intro h N n hN hn S hS
    have hnd : n ≤ d := card_le_of_mem_orthogonalIntSet hN hS
    rcases lt_or_eq_of_le hnd with hlt | rfl
    · have hset : extendableNormSet d n d = Set.Ici 1 := h n d hn hlt le_rfl
      have hmem : N ∈ extendableNormSet d n d := by
        rw [hset]
        exact hN
      obtain ⟨S', hS', hSS'⟩ := (mem_extendableNormSet_iff.mp hmem).2 S hS
      obtain ⟨b, hrange, hint, hnorm, horth⟩ := exists_basis_of_mem_orthogonalIntSet hN hS'
      refine ⟨b, ?_, hint, hnorm, horth⟩
      rw [hrange]
      exact Set.image_mono (Finset.coe_subset.mpr hSS')
    · obtain ⟨b, hrange, hint, hnorm, horth⟩ := exists_basis_of_mem_orthogonalIntSet hN hS
      exact ⟨b, by rw [hrange], hint, hnorm, horth⟩

/-- The four-dimensional extendable orthogonal basis conjecture (Lacalle–Gatti): every orthogonal
set of integral vectors in `ℤ^4` of the same positive norm extends to an orthogonal integral basis
of the same norm. -/
def FourDimExtendableConjecture : Prop :=
  HasExtendableOrthoBasis 4

theorem fourDimExtendableConjecture_def :
    FourDimExtendableConjecture = HasExtendableOrthoBasis 4 := by
  rfl

theorem fourDimExtendableConjecture_iff :
    FourDimExtendableConjecture ↔ HasExtendableOrthoBasis 4 :=
  Iff.rfl

/-- Divisibility-by-4 conjecture: every dimension `d` divisible by `4` has the extendable
orthogonal basis property. -/
def FourDvdExtendableConjecture : Prop :=
  ∀ d : ℕ, 4 ∣ d → HasExtendableOrthoBasis d

theorem fourDvdExtendableConjecture_def :
    FourDvdExtendableConjecture = (∀ d : ℕ, 4 ∣ d → HasExtendableOrthoBasis d) := by
  rfl

theorem fourDvdExtendableConjecture_iff :
    FourDvdExtendableConjecture ↔ ∀ d : ℕ, 4 ∣ d → HasExtendableOrthoBasis d :=
  Iff.rfl

/-- In dimension $d = 2$, every positive norm admits full extension:
$\mathcal{C}_2(1, 2) = \mathbb{Z}^+$. -/
theorem extendableNormSet_two_eq : extendableNormSet 2 1 2 = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
  have hNpos : 0 < N := hN
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (mem_orthogonalIntSet_iff.mp hS).1
  have hvsq : v ⬝ᵥ v = (N : ℤ) :=
    (mem_orthogonalIntSet_iff_dotProduct.mp hS).2.1 v (Finset.mem_singleton_self v)
  let w : Fin 2 → ℤ := ![v 1, -v 0]
  have hwsq : w ⬝ᵥ w = (N : ℤ) := by
    have h1 : v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have h2 : w ⬝ᵥ w = v 1 * v 1 + (-v 0) * (-v 0) := by
      simp [w, dotProduct, Fin.sum_univ_two]
    linarith
  have hvw : v ⬝ᵥ w = 0 := by
    simp [w, dotProduct, Fin.sum_univ_two]
    ring
  have hwne : w ≠ v := by
    intro h
    rw [h] at hvw
    rw [hvw] at hvsq
    exact (Nat.cast_ne_zero (R := ℤ)).mpr hNpos.ne' hvsq.symm
  refine ⟨{v, w}, ?_, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {w})⟩
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_pair hwne.symm, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hvsq
    · rcases Finset.mem_singleton.mp hu' with rfl
      exact hwsq
  · intro u hu x hx hux
    rcases Finset.mem_coe.mp hu with hu'
    rcases Finset.mem_coe.mp hx with hx'
    rcases Finset.mem_insert.mp hu' with rfl | hu'' <;>
      rcases Finset.mem_insert.mp hx' with rfl | hx''
    · exact False.elim (hux rfl)
    · rcases Finset.mem_singleton.mp hx'' with rfl
      exact hvw
    · rcases Finset.mem_singleton.mp hu'' with rfl
      rw [dotProduct_comm]
      exact hvw
    · rcases Finset.mem_singleton.mp hu'' with rfl
      rcases Finset.mem_singleton.mp hx'' with rfl
      exact False.elim (hux rfl)

/-- Dimension $d = 2$ unconditionally satisfies `HasExtendableOrthoBasis 2`. -/
theorem hasExtendableOrthoBasis_two : HasExtendableOrthoBasis 2 := by
  rw [hasExtendableOrthoBasis_iff_extendableNormSet_eq]
  intro n₁ n₂ hn₁ hn₁₂ hn₂
  have h1 : n₁ = 1 := by omega
  have h2 : n₂ = 2 := by omega
  subst h1
  subst h2
  exact extendableNormSet_two_eq

/-- Section 1 witness: `{(1, 3, 5)} ∈ O_3(35, 1)`. -/
theorem thirtyFive_singleton_mem_orthogonalIntSet :
    ({![1, 3, 5]} : Finset (Fin 3 → ℤ)) ∈ orthogonalIntSet 3 35 1 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_singleton _, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    decide
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
    exact False.elim (huv (hu.trans hv.symm))

private lemma thirtyFive_no_orthogonal_vec (w : Fin 3 → ℤ)
    (hw : w ⬝ᵥ w = 35) (horth : ![1, 3, 5] ⬝ᵥ w = 0) : False := by
  have hw' : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 35 := by
    simpa [dotProduct, Fin.sum_univ_three] using hw
  have horth' : w 0 + 3 * w 1 + 5 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using horth
  have hx : w 0 = -(3 * w 1 + 5 * w 2) := by omega
  rw [hx] at hw'
  have hparity : 2 * (5 * w 1 * w 1 + 15 * w 1 * w 2 + 13 * w 2 * w 2) = 35 := by
    linarith
  omega

/-- Section 1 witness: `{(1, 3, 5)}` has no extension in `O_3(35, 2)`. -/
theorem thirtyFive_not_extendable :
    ¬∃ S' ∈ orthogonalIntSet 3 35 2, ({![1, 3, 5]} : Finset (Fin 3 → ℤ)) ⊆ S' := by
  rintro ⟨S', hS', hsub⟩
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS'
  have hvmem : ![1, 3, 5] ∈ S' := hsub (Finset.mem_singleton_self _)
  have hdiff : (S' \ {![1, 3, 5]}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hS'.1, Finset.card_singleton]
    omega
  obtain ⟨w, hw⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
  exact thirtyFive_no_orthogonal_vec w (hS'.2.1 w hw.1) (hS'.2.2 hvmem hw.1 (Ne.symm hw.2))

/-- Section 1 witness: `35 ∉ C_3(1, 2)`. -/
theorem thirtyFive_not_mem_extendableNormSet : 35 ∉ extendableNormSet 3 1 2 := by
  rw [mem_extendableNormSet_iff]
  rintro ⟨_, h⟩
  exact thirtyFive_not_extendable (h {![1, 3, 5]} thirtyFive_singleton_mem_orthogonalIntSet)

/-- Section 1 witness: `{(2, 3, 6), (3, -6, 2), (6, 2, -3)} ∈ O_3(49, 3)`. -/
theorem fortyNine_basis_mem_orthogonalIntSet :
    ({![2, 3, 6], ![3, -6, 2], ![6, 2, -3]} : Finset (Fin 3 → ℤ)) ∈
      orthogonalIntSet 3 49 3 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact False.elim (huv rfl) | decide

/-- Section 1 witness: `{(2, 3, 6)} ∈ O_3(49, 1)` extends to the orthogonal integral basis
`{(2, 3, 6), (3, -6, 2), (6, 2, -3)}` of `EuclideanSpace ℝ (Fin 3)`. -/
theorem fortyNine_singleton_extends_basis :
    ({![2, 3, 6]} : Finset (Fin 3 → ℤ)) ∈ orthogonalIntSet 3 49 1 ∧
      ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        intVecToEuclidean '' (({![2, 3, 6]} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) ⊆
            Set.range b ∧
          Set.range b =
            intVecToEuclidean ''
              (({![2, 3, 6], ![3, -6, 2], ![6, 2, -3]} : Finset (Fin 3 → ℤ)) :
                Set (Fin 3 → ℤ)) ∧
          (∀ i, b i ∈ Set.range intVecToEuclidean) ∧
          (∀ i, ‖b i‖ = Real.sqrt 49) ∧
          Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0 := by
  have hfull := fortyNine_basis_mem_orthogonalIntSet
  have hsub : ({![2, 3, 6]} : Finset (Fin 3 → ℤ)) ⊆
      {![2, 3, 6], ![3, -6, 2], ![6, 2, -3]} := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact Finset.mem_insert_self _ _
  refine ⟨?_, ?_⟩
  · simpa using orthogonalIntSet_subset hfull hsub
  · obtain ⟨b, hrange, hint, hnorm, horth⟩ :=
      exists_basis_of_mem_orthogonalIntSet (by omega) hfull
    refine ⟨b, ?_, hrange, hint, hnorm, horth⟩
    rw [hrange]
    exact Set.image_mono (Finset.coe_subset.mpr hsub)

/-- Section 1 witness: `{(1, 4, 10), (-8, 7, -2)} ∈ O_3(117, 2)`. -/
theorem hundredSeventeen_two_mem_orthogonalIntSet :
    ({![1, 4, 10], ![-8, 7, -2]} : Finset (Fin 3 → ℤ)) ∈ orthogonalIntSet 3 117 2 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact False.elim (huv rfl) | decide

private lemma three_by_three_gram_det_sq (a b c : Fin 3 → ℤ) :
    (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0)) ^ 2 =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) + 2 * (a ⬝ᵥ b) * (b ⬝ᵥ c) * (a ⬝ᵥ c) -
        (a ⬝ᵥ a) * (b ⬝ᵥ c) ^ 2 - (b ⬝ᵥ b) * (a ⬝ᵥ c) ^ 2 - (c ⬝ᵥ c) * (a ⬝ᵥ b) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- Section 1 witness: `O_3(117, 3)` is empty, so no 3-element orthogonal set of integral
vectors of norm `√117` exists in `ℤ^3`. -/
theorem hundredSeventeen_three_eq_empty : orthogonalIntSet 3 117 3 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro S' hS'
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS'
  let e : Fin 3 ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'.1])).symm
  let a := (e 0).1
  let b := (e 1).1
  let c := (e 2).1
  have hab : a ⬝ᵥ b = 0 := hS'.2.2 (e 0).2 (e 1).2 (fun h ↦ by
    have : (0 : Fin 3) = 1 := e.injective (Subtype.ext h)
    omega)
  have hac : a ⬝ᵥ c = 0 := hS'.2.2 (e 0).2 (e 2).2 (fun h ↦ by
    have : (0 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega)
  have hbc : b ⬝ᵥ c = 0 := hS'.2.2 (e 1).2 (e 2).2 (fun h ↦ by
    have : (1 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega)
  have ha : a ⬝ᵥ a = 117 := hS'.2.1 a (e 0).2
  have hb : b ⬝ᵥ b = 117 := hS'.2.1 b (e 1).2
  have hc : c ⬝ᵥ c = 117 := hS'.2.1 c (e 2).2
  have hgram := three_by_three_gram_det_sq a b c
  rw [ha, hb, hc, hab, hac, hbc] at hgram
  set d : ℤ := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)
  have hd : d ^ 2 = 1601613 := by linarith
  rcases le_or_gt d 1265 with h1 | h1
  · rcases le_or_gt d (-1266) with h2 | h2
    · nlinarith
    · nlinarith
  · nlinarith

/-- Section 1 witness: neither `{(1, 4, 10), (-8, 7, -2)}` nor any subset extends to a 3-element
orthogonal set in `O_3(117, 3)`. -/
theorem hundredSeventeen_not_extendable_three :
    ¬∃ S' ∈ orthogonalIntSet 3 117 3,
      ({![1, 4, 10], ![-8, 7, -2]} : Finset (Fin 3 → ℤ)) ⊆ S' := by
  rw [hundredSeventeen_three_eq_empty]
  simp

/-- Section 1 witness: `117 ∉ C_3(2, 3)`. -/
theorem hundredSeventeen_not_mem_extendableNormSet : 117 ∉ extendableNormSet 3 2 3 := by
  rw [mem_extendableNormSet_iff]
  rintro ⟨_, h⟩
  exact hundredSeventeen_not_extendable_three
    (h {![1, 4, 10], ![-8, 7, -2]} hundredSeventeen_two_mem_orthogonalIntSet)

/-- Section 1 witness: `{(4, 5, 6, 7), (-7, -2, -3, 8), (-5, -4, 9, -2), (-6, 9, 0, -3)} ∈
O_4(126, 4)`. -/
theorem hundredTwentySix_basis_mem_orthogonalIntSet :
    ({![4, 5, 6, 7], ![-7, -2, -3, 8], ![-5, -4, 9, -2], ![-6, 9, 0, -3]} :
      Finset (Fin 4 → ℤ)) ∈ orthogonalIntSet 4 126 4 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (huv rfl) | decide

/-- Section 1 counterexample consequence: `HasExtendableOrthoBasis 3` fails, witnessed by `35`. -/
theorem not_hasExtendableOrthoBasis_three : ¬ HasExtendableOrthoBasis 3 := by
  rw [hasExtendableOrthoBasis_iff_extendableNormSet_eq]
  intro h
  have hmem : (35 : ℕ) ∈ extendableNormSet 3 1 2 := by
    rw [h 1 2 (by omega) (by omega) (by omega)]
    decide
  exact thirtyFive_not_mem_extendableNormSet hmem

end ProblemAndExamples

end Papers.arxiv_2203_10635

end
