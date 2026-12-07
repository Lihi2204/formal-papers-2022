module

public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.InformationTheory.Coding.SumRankMetric
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linearized-Polynomial Matrix Representations and Direct-Sum Decomposition Primitives

This module develops the shared $q$-polynomial matrix encoding and subspace-slicing primitives over
an arbitrary finite field $F$ used to construct explicit linear MSRD codes with various square
matrix sizes in Hao Chen, *Linear MSRD Codes with Various Matrix Sizes and Unrestricted Lengths*
(`arXiv:2206.02330v3`).

For each positive integer $n > 0$, we choose the degree-$n$ finite field extension
`extField F n := FiniteField.Extension F (ringChar F) n` with an $F$-basis
`extBasis F n : Module.Basis (Fin n) F (extField F n)`. Every $q$-polynomial coefficient tuple
$f : \mathrm{Fin}\,n \to \mathrm{extField}\,F\,n$ defines an $F$-linear endomorphism
`RankMetric.qPolyEval F f` on `extField F n`, represented in `extBasis F n` by the $n \times n$
matrix `qPolyMatrix F n f : Matrix (Fin n) (Fin n) F` (`RankMetric.basisCoordMatrix` applied to the
evaluation of `qPolyEval F f` on `extBasis F n`).

## Main declarations

* `Papers.arxiv_2206_02330.extField`, `Papers.arxiv_2206_02330.extBasis`: degree-$n$ extension
  field $\mathbb{F}_{q^n}$ over a finite field $F = \mathbb{F}_q$ and its $F$-basis indexed by
  `Fin n`.
* `Papers.arxiv_2206_02330.qPolyMatrix`, `Papers.arxiv_2206_02330.qPolyMatrixLinearEquiv`:
  $F$-linear isomorphism identifying $q$-polynomials $\sum_{r < n} a_r x^{q^r}$ over
  $\mathbb{F}_{q^n}$ with $n \times n$ matrices over $F$.
* `Papers.arxiv_2206_02330.le_rank_qPolyMatrix_of_support_subset`,
  `Papers.arxiv_2206_02330.rank_qPolyMatrix_single_ne_zero`: rank lower bounds for $q$-polynomial
  matrices from linearized root bounds (`n - κ + 1` for degree `< κ`, and full rank `n` for any
  nonzero monomial $a x^{q^v}$).
* `Papers.arxiv_2206_02330.subspaceSliceMap`,
  `Papers.arxiv_2206_02330.subspaceSliceMap_injective`: injective $F$-linear embedding of an
  indexed product of extension fields $\prod_{s < m} \mathbb{F}_{q^{k_s}}$ into $\mathbb{F}_{q^n}$
  whenever $\sum_{s < m} k_s \le n$, realizing the direct-sum subspace decompositions
  $\mathbb{F}_{q^n} \supseteq \bigoplus_s V_s$ with $V_s \cong_F \mathbb{F}_{q^{k_s}}$.

## Source correspondence

* `main.tex`: Section 1 (lines 30--45, sum-rank metric, Singleton
  bound, MSRD definition, repetition and Gabidulin codes), Section 2 (lines 59--60, identification
  of $M_{n \times n}(\mathbb{F}_q)$ with $q$-polynomials; lines 65, 68, direct-sum subspace
  decomposition), Section 3 (lines 83--86, coefficient space direct-sum decomposition).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2206_02330

section FiniteFieldExtension

/-- Scoped `Fact (ringChar F).Prime` instance for any finite field `F`. -/
scoped instance instFactRingCharPrime (F : Type*) [Field F] [Finite F] :
    Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F (ringChar F)⟩

/-- Canonical degree-`n` finite field extension $\mathbb{F}_{q^n}$ over a finite field
$F = \mathbb{F}_q$ for $n > 0$, constructed via `FiniteField.Extension F (ringChar F) n`. -/
noncomputable abbrev extField (F : Type*) [Field F] [Finite F] (n : ℕ) : Type :=
  FiniteField.Extension F (ringChar F) n

/-- Noncomputable `Fintype` structure on `extField F n`. -/
noncomputable scoped instance instFintypeExtField (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Fintype (extField F n) :=
  Fintype.ofFinite (extField F n)

/-- The `F`-dimension of `extField F n` is `n`. -/
@[simp]
theorem finrank_extField (F : Type*) [Field F] [Finite F] (n : ℕ) [NeZero n] :
    Module.finrank F (extField F n) = n :=
  FiniteField.finrank_extension F (ringChar F) n

/-- Chosen `F`-basis of `extField F n` indexed by `Fin n`. -/
noncomputable def extBasis (F : Type*) [Field F] [Finite F] (n : ℕ) [NeZero n] :
    Module.Basis (Fin n) F (extField F n) :=
  (Module.finBasis F (extField F n)).reindex (finCongr (finrank_extField F n))

/-- Linear independence over `F` of `extBasis F n`. -/
theorem linearIndependent_extBasis (F : Type*) [Field F] [Finite F] (n : ℕ) [NeZero n] :
    LinearIndependent F (extBasis F n) :=
  (extBasis F n).linearIndependent

end FiniteFieldExtension

section QPolyMatrix

variable (F : Type*) [Field F] [Fintype F]

/-- The $n \times n$ matrix over $F$ representing the $F$-linear $q$-polynomial endomorphism
$x \mapsto \sum_{r < n} f_r x^{|F|^r}$ on `extField F n` with respect to `extBasis F n`. -/
noncomputable def qPolyMatrix (n : ℕ) [NeZero n] (f : Fin n → extField F n) :
    Matrix (Fin n) (Fin n) F :=
  RankMetric.basisCoordMatrix (extBasis F n)
    (RankMetric.gabidulinEvalMap F (extBasis F n) n f)

/-- Unfolding equation for `qPolyMatrix`. -/
theorem qPolyMatrix_def (n : ℕ) [NeZero n] (f : Fin n → extField F n) :
    qPolyMatrix F n f =
      RankMetric.basisCoordMatrix (extBasis F n)
        (RankMetric.gabidulinEvalMap F (extBasis F n) n f) := by rfl

/-- Bundled $F$-linear map sending a $q$-polynomial coefficient tuple
`f : Fin n → extField F n` to its $n \times n$ matrix `qPolyMatrix F n f`. -/
noncomputable def qPolyMatrixLinearMap (n : ℕ) [NeZero n] :
    (Fin n → extField F n) →ₗ[F] Matrix (Fin n) (Fin n) F :=
  (RankMetric.basisCoordMatrixLinearEquiv (extBasis F n)).toLinearMap.comp
    ((RankMetric.gabidulinEvalMap F (extBasis F n) n).restrictScalars F)

@[simp]
theorem qPolyMatrixLinearMap_apply (n : ℕ) [NeZero n] (f : Fin n → extField F n) :
    qPolyMatrixLinearMap F n f = qPolyMatrix F n f := by rfl

@[simp]
theorem qPolyMatrix_zero (n : ℕ) [NeZero n] :
    qPolyMatrix F n 0 = 0 :=
  (qPolyMatrixLinearMap F n).map_zero

@[simp]
theorem qPolyMatrix_add (n : ℕ) [NeZero n] (f g : Fin n → extField F n) :
    qPolyMatrix F n (f + g) = qPolyMatrix F n f + qPolyMatrix F n g :=
  (qPolyMatrixLinearMap F n).map_add f g

@[simp]
theorem qPolyMatrix_sub (n : ℕ) [NeZero n] (f g : Fin n → extField F n) :
    qPolyMatrix F n (f - g) = qPolyMatrix F n f - qPolyMatrix F n g :=
  (qPolyMatrixLinearMap F n).map_sub f g

@[simp]
theorem qPolyMatrix_smul (n : ℕ) [NeZero n] (c : F) (f : Fin n → extField F n) :
    qPolyMatrix F n (c • f) = c • qPolyMatrix F n f :=
  (qPolyMatrixLinearMap F n).map_smul c f

/-- Injectivity of `qPolyMatrix F n`: distinct $q$-polynomials of $q$-degree $< n$ over
$\mathbb{F}_{q^n}$ induce distinct $n \times n$ matrices over $\mathbb{F}_q$. -/
theorem qPolyMatrix_injective (n : ℕ) [NeZero n] :
    Function.Injective (qPolyMatrix F n) := by
  intro f g hfg
  have heval : Function.Injective (RankMetric.gabidulinEvalMap F (extBasis F n) n) :=
    RankMetric.gabidulinEvalMap_injective (linearIndependent_extBasis F n)
      (by rw [Fintype.card_fin])
  exact heval ((RankMetric.basisCoordMatrixLinearEquiv (extBasis F n)).injective hfg)

@[simp]
theorem qPolyMatrix_eq_zero_iff (n : ℕ) [NeZero n] {f : Fin n → extField F n} :
    qPolyMatrix F n f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply qPolyMatrix_injective F n
    rw [h, qPolyMatrix_zero]
  · rintro rfl
    exact qPolyMatrix_zero F n

/-- **Identification of $M_{n \times n}(\mathbb{F}_q)$ with $q$-polynomials** (Section 2, lines
59--60): `qPolyMatrixLinearMap F n` is an $F$-linear isomorphism
$(\mathrm{Fin}\,n \to \mathbb{F}_{q^n}) \simeq_F M_{n \times n}(\mathbb{F}_q)$. -/
noncomputable def qPolyMatrixLinearEquiv (n : ℕ) [NeZero n] :
    (Fin n → extField F n) ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  LinearEquiv.ofBijective (qPolyMatrixLinearMap F n) <| by
    have hinj : Function.Injective (qPolyMatrixLinearMap F n) := qPolyMatrix_injective F n
    have hdim : Module.finrank F (Fin n → extField F n) =
        Module.finrank F (Matrix (Fin n) (Fin n) F) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        finrank_extField, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

@[simp]
theorem qPolyMatrixLinearEquiv_apply (n : ℕ) [NeZero n] (f : Fin n → extField F n) :
    qPolyMatrixLinearEquiv F n f = qPolyMatrix F n f := by rfl

end QPolyMatrix

section QPolyRankBounds

/-- **Linearized degree-rank bound**: if `f : Fin n → extField F n` is nonzero and supported on
exponents `< κ` (with `1 ≤ κ ≤ n`), then `qPolyMatrix F n f` has matrix rank at least
`n - κ + 1`. -/
theorem le_rank_qPolyMatrix_of_support_subset {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] {κ : ℕ} (hκ1 : 1 ≤ κ) (hκn : κ ≤ n)
    {f : Fin n → extField F n} (hf : f ≠ 0)
    (hsupp : ∀ r : Fin n, κ ≤ r.1 → f r = 0) :
    n - κ + 1 ≤ (qPolyMatrix F n f).rank := by
  let f' : Fin κ → extField F n := fun r ↦ f ⟨r.1, Nat.lt_of_lt_of_le r.2 hκn⟩
  have hf'_ne : f' ≠ 0 := by
    intro h0
    apply hf
    ext r
    by_cases hr : r.1 < κ
    · exact congr_fun h0 ⟨r.1, hr⟩
    · exact hsupp r (by omega)
  have heval_eq :
      RankMetric.gabidulinEvalMap F (extBasis F n) n f =
        RankMetric.gabidulinEvalMap F (extBasis F n) κ f' := by
    ext j
    simp only [RankMetric.gabidulinEvalMap_apply, RankMetric.qPolyEval_apply]
    have hsplit : ∑ r : Fin n, f r * extBasis F n j ^ (Fintype.card F ^ r.1) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < κ),
          f r * extBasis F n j ^ (Fintype.card F ^ r.1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      have hrge : κ ≤ r.1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
        exact hr
      rw [hsupp r hrge, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun r hr ↦ (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin κ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congr_arg (Fin.val : Fin κ → ℕ) hab))
      (fun b _ ↦ ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hκn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [qPolyMatrix_def, heval_eq, RankMetric.rank_basisCoordMatrix]
  have hle := RankMetric.le_vectorRankWeight_gabidulinEvalMap
    (linearIndependent_extBasis F n) hκ1 (by simpa using hκn) hf'_ne
  simpa using hle

/-- **Monomial full-rank lemma**: for any exponent `v : Fin n` and nonzero coefficient
`a : extField F n`, the monomial $q$-polynomial $a x^{q^v}$ has full matrix rank `n`. -/
theorem rank_qPolyMatrix_single_ne_zero {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (v : Fin n) {a : extField F n} (ha : a ≠ 0) :
    (qPolyMatrix F n (Pi.single v a)).rank = n := by
  classical
  apply le_antisymm
  · simpa using (qPolyMatrix F n (Pi.single v a)).rank_le_card_height
  · rw [qPolyMatrix_def, RankMetric.rank_basisCoordMatrix, RankMetric.vectorRankWeight_def]
    let φ : extField F n →ₗ[F] extField F n :=
      RankMetric.qPolyEval F (Pi.single v a)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have happly : φ (x - y) = a * (x - y) ^ (Fintype.card F ^ v.1) := by
        simp only [φ, RankMetric.qPolyEval_apply]
        rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, zero_mul]
        · intro h
          exact (h (Finset.mem_univ v)).elim
      have hpow_ne : Fintype.card F ^ v.1 ≠ 0 := pow_ne_zero _ Fintype.card_pos.ne'
      rw [happly, mul_eq_zero, pow_eq_zero_iff hpow_ne] at hsub
      rcases hsub with h1 | h2
      · exact (ha h1).elim
      · exact sub_eq_zero.mp h2
    have hrange : Submodule.span F
        (Set.range (RankMetric.gabidulinEvalMap F (extBasis F n) n (Pi.single v a))) = ⊤ := by
      have hspan_basis : Submodule.span F (Set.range (extBasis F n)) = ⊤ := (extBasis F n).span_eq
      have himg : Set.range (RankMetric.gabidulinEvalMap F (extBasis F n) n (Pi.single v a)) =
          φ '' Set.range (extBasis F n) := by
        ext z
        simp [φ, Set.mem_range, Set.mem_image, exists_exists_eq_and]
      rw [himg, ← Submodule.map_span, hspan_basis]
      apply Submodule.eq_top_of_finrank_eq
      rw [Submodule.map_top, LinearMap.finrank_range_of_inj hφ_inj]
    rw [hrange, finrank_top, finrank_extField]

end QPolyRankBounds

section SubspaceDecomposition

/-- **Direct-sum subspace decomposition embedding**: given a finite family of positive degrees
`k : Fin m → ℕ` `[∀ s, NeZero (k s)]` whose sum satisfies `∑ s, k s ≤ n`, constructs an injective
$F$-linear map
`subspaceSliceMap F n k hsum : (∀ s : Fin m, extField F (k s)) →ₗ[F] extField F n`
realizing `m` linearly independent $F$-subspaces $V_s \le \mathbb{F}_{q^n}$ isomorphic to
$\mathbb{F}_{q^{k_s}}$ of dimensions $k_s$ (Section 2 lines 65, 68; Section 3 lines 85--86). -/
noncomputable def subspaceSliceMap (F : Type*) [Field F] [Fintype F]
    (n : ℕ) [NeZero n] {m : ℕ} (k : Fin m → ℕ) [∀ s, NeZero (k s)]
    (hsum : ∑ s : Fin m, k s ≤ n) :
    (∀ s : Fin m, extField F (k s)) →ₗ[F] extField F n :=
  let sigmaEquiv : (Σ s : Fin m, Fin (k s)) ≃ Fin (∑ s : Fin m, k s) :=
    Fintype.equivFinOfCardEq (by simp)
  let castEmb : Fin (∑ s : Fin m, k s) ↪ Fin n := Fin.castLEEmb hsum
  { toFun := fun u ↦
      ∑ p : Σ s : Fin m, Fin (k s),
        ((extBasis F (k p.1)).repr (u p.1) p.2) • extBasis F n (castEmb (sigmaEquiv p))
    map_add' := fun u v ↦ by
      simp only [Pi.add_apply, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c u ↦ by
      simp only [Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum] }

/-- Injectivity of `subspaceSliceMap F n k hsum`: the `m` embedded subspaces $V_s \cong_F
\mathbb{F}_{q^{k_s}}$ form an internal direct sum inside $\mathbb{F}_{q^n}$. -/
theorem subspaceSliceMap_injective (F : Type*) [Field F] [Fintype F]
    (n : ℕ) [NeZero n] {m : ℕ} (k : Fin m → ℕ) [∀ s, NeZero (k s)]
    (hsum : ∑ s : Fin m, k s ≤ n) :
    Function.Injective (subspaceSliceMap F n k hsum) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  let sigmaEquiv : (Σ s : Fin m, Fin (k s)) ≃ Fin (∑ s : Fin m, k s) :=
    Fintype.equivFinOfCardEq (by simp)
  let castEmb : Fin (∑ s : Fin m, k s) ↪ Fin n := Fin.castLEEmb hsum
  have hli : LinearIndependent F (fun p : Σ s : Fin m, Fin (k s) ↦
      extBasis F n (castEmb (sigmaEquiv p))) :=
    (linearIndependent_extBasis F n).comp (castEmb ∘ sigmaEquiv)
      (castEmb.injective.comp sigmaEquiv.injective)
  have hcoeff := Fintype.linearIndependent_iff.mp hli
    (fun p ↦ (extBasis F (k p.1)).repr (u p.1) p.2) hu
  ext s
  apply (extBasis F (k s)).repr.injective
  ext r
  simpa using hcoeff ⟨s, r⟩

@[simp]
theorem subspaceSliceMap_eq_zero_iff (F : Type*) [Field F] [Fintype F]
    (n : ℕ) [NeZero n] {m : ℕ} (k : Fin m → ℕ) [∀ s, NeZero (k s)]
    (hsum : ∑ s : Fin m, k s ≤ n) {u : ∀ s : Fin m, extField F (k s)} :
    subspaceSliceMap F n k hsum u = 0 ↔ u = 0 := by
  constructor
  · intro h
    exact subspaceSliceMap_injective F n k hsum (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

end SubspaceDecomposition

end Papers.arxiv_2206_02330

end
