module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pádraig Daly, "Axiomatic Approach to
   Quantum Superchannels", arXiv:2210.00370 (v1), https://arxiv.org/abs/2210.00370. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2210_00370.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Minimal Kraus Representations, Isometric Freedom, and Constrained CP Convex Sets

Formalization of minimal Kraus decompositions, Choi–Gram rank and isometric freedom, and the
constrained completely positive convex sets of Section 4 in Pádraig C. Daly, *Axiomatic Approach to
Quantum Superchannels* (`arXiv:2210.00370v1`, lines 388–406), verified under standard Lean axioms.

## Main declarations

- `krausVec`, `choiFlat`, `choiFlat_injective`, `choiFlat_posSemidef_iff`,
  `choiFlat_krausLinearMap`: matrix vectorization and flattened Choi matrix representation of a
  linear map $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ as an $(n \times m) \times (n \times m)$
  complex matrix.
- `kraus_eq_iff_choi_gram`, `exists_minimal_kraus_of_isLinearMapCP`,
  `exists_minimal_kraus_rank_choiFlat`: Choi–Gram outer-product characterization of Kraus equality
  and spectral construction of a linearly independent Kraus family of cardinality equal to the rank
  of the flattened Choi matrix.
- `exists_linear_comb_of_kraus_le`, `krausLinearMap_sum_of_isometry`,
  `exists_isometry_of_kraus_eq`: CP-order Kraus span containment and isometric freedom relating any
  Kraus representation to a minimal linearly independent Kraus family.
- `cpFixedOneSet`, `unitalCPTPSet`, `cpConstrainedSet`, `convex_cpFixedOneSet`,
  `convex_unitalCPTPSet`, `convex_cpConstrainedSet`, `cpFixedOneSet_eq_cpConstrainedSet`,
  `unitalCPTPSet_eq_cpConstrainedSet`: the constrained CP convex sets $CP[M_n, M_m; K]$, unital
  CPTP channels, and $CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$.

## Source correspondence

Formalizes lines 388–406 of `main.tex` (`arXiv:2210.00370v1`):
- Lines 405–406: minimal linearly independent Kraus representations of completely positive maps and
  isometric relation between Kraus families.
- Lines 388, 397, 401–403: definitions and convexity of $CP[M_n, M_m; K]$, the set of unital
  trace-preserving CP maps, and $CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$.

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix MatrixOrder

namespace Papers.arxiv_2210_00370

/-! ### Kraus Minimality, Choi Rank, and Isometric Freedom -/

section KrausMinimality

/-- Linear equivalence vectorizing a rectangular matrix $W \in M_{n \times m}(\mathbb{C})$ as a
complex function on $n \times m$. -/
def krausVec (n m : Type*) : CStarMatrix n m ℂ ≃ₗ[ℂ] (n × m → ℂ) where
  toFun W p := W p.1 p.2
  invFun v := CStarMatrix.ofMatrix fun i α ↦ v (i, α)
  left_inv W := by ext i α; rfl
  right_inv v := by ext ⟨i, α⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem krausVec_def {n m : Type*} (W : CStarMatrix n m ℂ) :
    krausVec n m W = fun p : n × m ↦ W p.1 p.2 := by rfl

@[simp, grind =]
theorem krausVec_apply {n m : Type*} (W : CStarMatrix n m ℂ) (p : n × m) :
    krausVec n m W p = W p.1 p.2 := by rfl

@[simp, grind =]
theorem krausVec_symm_apply {n m : Type*} (v : n × m → ℂ) (i : n) (α : m) :
    (krausVec n m).symm v i α = v (i, α) := by rfl

/-- Linear map sending $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ to its flattened Choi matrix in
$M_{n \times m}(\mathbb{C})$ via `CStarMatrix.choiMatrix` and
`CStarMatrix.blockNonUnitalStarAlgEquiv`. -/
def choiFlat (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] :
    (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) →ₗ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun Φ := CStarMatrix.ofMatrix.symm
    (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ))
  map_add' Φ Ψ := by
    ext ⟨i, α⟩ ⟨j, β⟩
    change (Φ + Ψ) (CStarMatrix.stdBasis i j) α β =
      Φ (CStarMatrix.stdBasis i j) α β + Ψ (CStarMatrix.stdBasis i j) α β
    rfl
  map_smul' c Φ := by
    ext ⟨i, α⟩ ⟨j, β⟩
    change (c • Φ) (CStarMatrix.stdBasis i j) α β = c * Φ (CStarMatrix.stdBasis i j) α β
    rfl

theorem choiFlat_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    choiFlat n m Φ = CStarMatrix.ofMatrix.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) := by rfl

@[simp, grind =]
theorem choiFlat_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (i j : n) (α β : m) :
    choiFlat n m Φ (i, α) (j, β) = Φ (CStarMatrix.stdBasis i j) α β := by rfl

/-- The flattened Choi matrix map `choiFlat n m` is injective. -/
theorem choiFlat_injective {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] :
    Function.Injective (choiFlat n m) := by
  intro Φ Ψ h
  apply CStarMatrix.choiEquiv.injective
  ext i j α β
  simpa [choiFlat_apply] using congrArg (fun M : Matrix (n × m) (n × m) ℂ ↦ M (i, α) (j, β)) h

/-- The flattened Choi matrix `choiFlat n m Φ` is positive semidefinite if and only if $\Phi$ is
completely positive. -/
theorem choiFlat_posSemidef_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (choiFlat n m Φ).PosSemidef ↔ IsLinearMapCP Φ := by
  rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_posSemidef, choiFlat_def]

/-- The flattened Choi matrix of a Kraus map $X \mapsto \sum_s V_s^* X V_s$ equals the sum of
rank-one outer products $\sum_s \overline{\mathrm{vec}(V_s)} \otimes \mathrm{vec}(V_s)$ of the
vectorized Kraus operators. -/
theorem choiFlat_krausLinearMap {ι n m : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m]
    (V : ι → CStarMatrix n m ℂ) :
    choiFlat n m (CStarMatrix.krausLinearMap V) =
      ∑ s : ι, Matrix.vecMulVec (star (krausVec n m (V s))) (krausVec n m (V s)) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [choiFlat_apply, CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (∑ k : n, (∑ l : n, star (V s l α) * CStarMatrix.stdBasis i j l k) * V s k β) =
    star (V s i α) * V s j β
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [CStarMatrix.stdBasis_apply]
    · intro l _ hli
      have h0 : CStarMatrix.stdBasis i j l j = 0 := by
        simp [CStarMatrix.stdBasis_apply, Ne.symm hli]
      rw [h0, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj
    have h0 : ∑ l : n, star (V s l α) * CStarMatrix.stdBasis i j l k = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [CStarMatrix.stdBasis_apply, Ne.symm hkj]
    rw [h0, zero_mul]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Two Kraus families represent the same linear map if and only if the rank-one outer-product sums
of their vectorized operators coincide. -/
theorem kraus_eq_iff_choi_gram {ι κ n m : Type*} [Fintype ι] [Fintype κ] [Fintype n] [Finite m]
    (W : κ → CStarMatrix n m ℂ) (V : ι → CStarMatrix n m ℂ) :
    CStarMatrix.krausLinearMap W = CStarMatrix.krausLinearMap V ↔
      ∑ p : κ, Matrix.vecMulVec (star (fun q : n × m ↦ W p q.1 q.2))
          (fun q : n × m ↦ W p q.1 q.2) =
        ∑ i : ι, Matrix.vecMulVec (star (fun q : n × m ↦ V i q.1 q.2))
          (fun q : n × m ↦ V i q.1 q.2) := by
  classical
  cases nonempty_fintype m
  rw [← (choiFlat_injective (n := n) (m := m)).eq_iff, choiFlat_krausLinearMap,
    choiFlat_krausLinearMap]
  simp only [krausVec_def]

private lemma linearIndependent_star_fun {ι α : Type*} [Finite ι] (v : ι → α → ℂ)
    (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun i a ↦ star (v i a)) := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  have hg' : ∑ j : ι, star (g j) • v j = 0 := by
    ext a
    have h0 := congrArg star (congrFun hg a)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, star_sum, star_mul,
      star_star, star_zero] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact star_eq_zero.mp (hv (fun j ↦ star (g j)) hg' i)

/-- Every completely positive map $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ admits a minimal
Kraus representation $\Phi(X) = \sum_{i=1}^r V_i^* X V_i$ of cardinality
$r = \mathrm{rank}(\mathrm{choiFlat}(\Phi))$ whose Kraus operators $V_1, \dots, V_r$ are
`ℂ`-linearly independent. -/
theorem exists_minimal_kraus_of_isLinearMapCP {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} (hΦ : IsLinearMapCP Φ) :
    ∃ (r : ℕ) (V : Fin r → CStarMatrix n m ℂ),
      r = (choiFlat n m Φ).rank ∧
      (∀ X : CStarMatrix n n ℂ, Φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        LinearIndependent ℂ V := by
  classical
  let M : Matrix (n × m) (n × m) ℂ := choiFlat n m Φ
  obtain ⟨ev, u, heig_nonneg, hu_indep, hM_decomp, hrank_ev⟩ :
      ∃ (ev : n × m → ℝ) (u : n × m → n × m → ℂ),
        (∀ s : n × m, 0 ≤ ev s) ∧
        LinearIndependent ℂ u ∧
        M = ∑ s : n × m, (ev s : ℂ) • Matrix.vecMulVec (star (u s)) (u s) ∧
        M.rank = Fintype.card { s : n × m // ev s ≠ 0 } := by
    have hM : M.PosSemidef := (choiFlat_posSemidef_iff Φ).mpr hΦ
    have hH : M.IsHermitian := hM.isHermitian
    have heig_nonneg (s : n × m) : 0 ≤ hH.eigenvalues s := by
      have hre := hH.eigenvalues_eq s
      have hquad := hM.dotProduct_mulVec_nonneg (⇑(hH.eigenvectorBasis s))
      rw [Complex.nonneg_iff] at hquad
      simpa [hre] using hquad.1
    let u₀ : (n × m) → (n × m → ℂ) := fun s a ↦ star (⇑(hH.eigenvectorBasis s) a)
    have hu_raw : LinearIndependent ℂ (fun s : n × m ↦ (hH.eigenvectorBasis s).ofLp) := by
      have hli := hH.eigenvectorBasis.toBasis.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg s
      refine hli g ?_ s
      ext a
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using congrFun hg a
    have hu_indep : LinearIndependent ℂ u₀ :=
      linearIndependent_star_fun (fun s a ↦ (hH.eigenvectorBasis s).ofLp a) hu_raw
    have hM_decomp : M =
        ∑ s : n × m, (hH.eigenvalues s : ℂ) • Matrix.vecMulVec (star (u₀ s)) (u₀ s) := by
      have hspec := hH.spectral_theorem
      ext a b
      have hab := congrArg (fun A : Matrix (n × m) (n × m) ℂ ↦ A a b) hspec
      rw [hab]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, u₀, star_star]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp only [ite_true]
        ring
      · intro t _ hts; simp [hts]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    exact ⟨hH.eigenvalues, u₀, heig_nonneg, hu_indep, hM_decomp, hH.rank_eq_card_non_zero_eigs⟩
  let ι := { s : n × m // 0 < ev s }
  generalize hr_def : Fintype.card ι = r
  have hrank : r = M.rank := by
    rw [← hr_def, hrank_ev]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦
      ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (heig_nonneg s) hne.symm⟩)
  let e : Fin r ≃ ι := Fintype.equivOfCardEq (by simpa using hr_def.symm)
  let V : Fin r → CStarMatrix n m ℂ := fun k ↦
    (krausVec n m).symm ((Real.sqrt (ev (e k).1) : ℂ) • u (e k).1)
  have hV_vec (k : Fin r) :
      krausVec n m (V k) = (Real.sqrt (ev (e k).1) : ℂ) • u (e k).1 :=
    (krausVec n m).apply_symm_apply _
  have hM_pos : M = ∑ k : Fin r,
      Matrix.vecMulVec (star (krausVec n m (V k))) (krausVec n m (V k)) := by
    rw [hM_decomp]
    have hsub : ∑ s : n × m, (ev s : ℂ) • Matrix.vecMulVec (star (u s)) (u s) =
        ∑ s : ι, (ev s.1 : ℂ) • Matrix.vecMulVec (star (u s.1)) (u s.1) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun s ↦ 0 < ev s)
        (fun s ↦ by simp)
        (fun s ↦ (ev s : ℂ) • Matrix.vecMulVec (star (u s)) (u s))]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
      have hzero : ev s = 0 := le_antisymm hs (heig_nonneg s)
      simp [hzero]
    rw [hsub, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext a b
    have hsq : (Real.sqrt (ev (e k).1) : ℂ) * (Real.sqrt (ev (e k).1) : ℂ) =
        (ev (e k).1 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (e k).2)]
    simp only [hV_vec, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← hsq]
    ring
  have hΦ_eq : Φ = CStarMatrix.krausLinearMap V := by
    apply choiFlat_injective
    rw [choiFlat_krausLinearMap]
    exact hM_pos
  have hV_indep : LinearIndependent ℂ V := by
    have hinj : Function.Injective (fun k : Fin r ↦ (e k).1) :=
      Subtype.val_injective.comp e.injective
    have hli_e : LinearIndependent ℂ (fun k : Fin r ↦ u (e k).1) :=
      hu_indep.comp (fun k : Fin r ↦ (e k).1) hinj
    rw [Fintype.linearIndependent_iff] at hli_e ⊢
    intro g hg k
    have hg1 : ∑ i : Fin r, (g i * (Real.sqrt (ev (e i).1) : ℂ)) • u (e i).1 = 0 := by
      have h0 := congrArg (krausVec n m) hg
      rw [map_sum, map_zero] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hV_vec, smul_smul]
    have hk0 := hli_e (fun i ↦ g i * (Real.sqrt (ev (e i).1) : ℂ)) hg1 k
    have hne : (Real.sqrt (ev (e k).1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (e k).2))
    exact (mul_eq_zero.mp hk0).resolve_right hne
  exact ⟨r, V, hrank, fun X ↦ by rw [hΦ_eq, CStarMatrix.krausLinearMap_apply], hV_indep⟩

/-- Direct Choi-rank form of minimal Kraus decomposition: every completely positive map
$\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ admits a linearly independent Kraus family indexed by
`Fin (choiFlat n m Φ).rank`. -/
theorem exists_minimal_kraus_rank_choiFlat {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} (hΦ : IsLinearMapCP Φ) :
    ∃ V : Fin (choiFlat n m Φ).rank → CStarMatrix n m ℂ,
      LinearIndependent ℂ V ∧ Φ = CStarMatrix.krausLinearMap V := by
  obtain ⟨r, V, hrank, hΦ_eq, hV_indep⟩ := exists_minimal_kraus_of_isLinearMapCP hΦ
  subst hrank
  exact ⟨V, hV_indep, LinearMap.ext hΦ_eq⟩

private lemma linearIndependent_vecMulVec_star_self {ι α : Type*} [Finite ι] [Finite α]
    (v : ι → α → ℂ) (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun p : ι × ι ↦ Matrix.vecMulVec (star (v p.1)) (v p.2)) := by
  cases nonempty_fintype ι
  cases nonempty_fintype α
  have hstar : LinearIndependent ℂ (fun i a ↦ star (v i a)) :=
    linearIndependent_star_fun v hv
  rw [Fintype.linearIndependent_iff] at hv hstar ⊢
  intro c hc ⟨i₀, j₀⟩
  have hinner (x : α → ℂ) :
      ∑ i : ι, (∑ j : ι, c (i, j) * (v j ⬝ᵥ x)) • (fun a ↦ star (v i a)) = 0 := by
    ext a
    have hmul : ∑ b : α, (∑ p : ι × ι,
        c p • Matrix.vecMulVec (star (v p.1)) (v p.2)) a b * x b = 0 := by
      rw [hc]
      simp
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Finset.sum_mul, Fintype.sum_prod_type] at hmul
    rw [Finset.sum_comm] at hmul
    rw [Finset.sum_apply a]
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, dotProduct]
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hcoeff (x : α → ℂ) : (∑ j : ι, c (i₀, j) • v j) ⬝ᵥ x = 0 := by
    have hi := hstar (fun i ↦ ∑ j : ι, c (i, j) * (v j ⬝ᵥ x)) (hinner x) i₀
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hi ⊢
    rw [Finset.sum_comm, ← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hvec_zero : ∑ j : ι, c (i₀, j) • v j = 0 := by
    let w : α → ℂ := ∑ j : ι, c (i₀, j) • v j
    have hdot : w ⬝ᵥ star w = 0 := hcoeff (star w)
    have hsum_nsq : ∑ a : α, Complex.normSq (w a) = 0 := by
      have hre := congrArg Complex.re hdot
      simp only [dotProduct, Pi.star_apply, Complex.zero_re, Complex.re_sum, Complex.star_def,
        Complex.mul_conj, Complex.ofReal_re] at hre
      exact hre
    ext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Complex.normSq_nonneg (w b)).mp
      hsum_nsq a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha
  exact hv (fun j ↦ c (i₀, j)) hvec_zero j₀

private lemma dotProduct_vecMulVec_star_self {α : Type*} [Fintype α] (u x : α → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec (star u) u *ᵥ x) = star (u ⬝ᵥ x) * (u ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- If `V` is a Kraus family for $\phi$, `W` is a Kraus family for $\psi$, and $\phi - \psi$ is
completely positive, then every Kraus operator $W_p$ lies in $\mathrm{span}_{\mathbb{C}}\{V_i\}$. -/
theorem exists_linear_comb_of_kraus_le {ι κ n m : Type*} [Fintype ι] [Fintype κ]
    [Fintype n] [Fintype m]
    (V : ι → CStarMatrix n m ℂ) (W : κ → CStarMatrix n m ℂ)
    (hle : IsLinearMapCP (CStarMatrix.krausLinearMap V - CStarMatrix.krausLinearMap W)) :
    ∃ α : κ → ι → ℂ, ∀ p : κ, W p = ∑ i : ι, α p i • V i := by
  classical
  have hpsd :
      (choiFlat n m (CStarMatrix.krausLinearMap V - CStarMatrix.krausLinearMap W)).PosSemidef :=
    (choiFlat_posSemidef_iff _).mpr hle
  rw [map_sub, choiFlat_krausLinearMap, choiFlat_krausLinearMap] at hpsd
  let v : ι → EuclideanSpace ℂ (n × m) := fun i ↦ WithLp.toLp 2 (krausVec n m (V i))
  let w : κ → EuclideanSpace ℂ (n × m) := fun p ↦ WithLp.toLp 2 (krausVec n m (W p))
  have horth (x : n × m → ℂ) (hx : ∀ i : ι, krausVec n m (V i) ⬝ᵥ x = 0) (p : κ) :
      krausVec n m (W p) ⬝ᵥ x = 0 := by
    have hq := hpsd.dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
      dotProduct_vecMulVec_star_self] at hq
    have hre := (Complex.nonneg_iff.mp hq).1
    have hrhs : ∑ i : ι, (star (krausVec n m (V i) ⬝ᵥ x) * (krausVec n m (V i) ⬝ᵥ x)).re = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hx i]
    have hlhs_le :
        ∑ p' : κ, (star (krausVec n m (W p') ⬝ᵥ x) * (krausVec n m (W p') ⬝ᵥ x)).re ≤ 0 := by
      simp only [Complex.sub_re, Complex.re_sum, hrhs, zero_sub, Left.nonneg_neg_iff] at hre
      exact hre
    have hterm_nonneg (p' : κ) :
        0 ≤ (star (krausVec n m (W p') ⬝ᵥ x) * (krausVec n m (W p') ⬝ᵥ x)).re := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ hterm_nonneg p').mp
      (le_antisymm hlhs_le (Finset.sum_nonneg fun p' _ ↦ hterm_nonneg p'))
      p (Finset.mem_univ p)
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_zero] at hp_zero
    exact hp_zero
  let S : Submodule ℂ (EuclideanSpace ℂ (n × m)) := Submodule.span ℂ (Set.range v)
  have hstar_dot (u y : n × m → ℂ) :
      star (y ⬝ᵥ star u) = u ⬝ᵥ star y := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  have hw_mem (p : κ) : w p ∈ S := by
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have hdot_y : krausVec n m (W p) ⬝ᵥ star y.ofLp = 0 := by
      refine horth (star y.ofLp) (fun i ↦ ?_) p
      have hyi := hy (v i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hyi
      have hyi' := congrArg star hyi
      simpa only [v, WithLp.ofLp_toLp, star_zero, hstar_dot] using hyi'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    dsimp only [w]
    rw [WithLp.ofLp_toLp]
    exact hdot_y
  have hex (p : κ) : ∃ α_p : ι → ℂ, w p = ∑ i : ι, α_p i • v i := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hw_mem p)
    exact ⟨c, hc.symm⟩
  choose α hα using hex
  refine ⟨α, fun p ↦ ?_⟩
  apply (krausVec n m).injective
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℂ (n × m) ↦ z.ofLp a) (hα p)
  simpa [w, v, CStarMatrix.sum_apply, CStarMatrix.smul_apply] using ha

/-- If $\alpha \in M_{\kappa \times \iota}(\mathbb{C})$ is an isometry ($\alpha^* \alpha = I$) and
$W_p = \sum_i \alpha_{pi} V_i$, then $W$ and $V$ define the same Kraus linear map. -/
theorem krausLinearMap_sum_of_isometry {ι κ n m : Type*} [Fintype ι] [Fintype κ]
    [Fintype n] [DecidableEq ι]
    (V : ι → CStarMatrix n m ℂ) (W : κ → CStarMatrix n m ℂ)
    (α : Matrix κ ι ℂ) (hiso : αᴴ * α = 1)
    (hW : ∀ p : κ, W p = ∑ i : ι, α p i • V i) :
    CStarMatrix.krausLinearMap W = CStarMatrix.krausLinearMap V := by
  ext X a b
  have hexpand (p : κ) :
      (W p).conjTranspose * X * W p =
        ∑ i : ι, ∑ j : ι, (star (α p i) * α p j) • ((V i).conjTranspose * X * V j) := by
    rw [hW p, cstar_conjTranspose_sum, cstar_sum_mul, cstar_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cstar_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cstar_conjTranspose_smul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
      CStarMatrix.mul_smul, smul_smul]
  simp only [CStarMatrix.krausLinearMap_apply, hexpand, CStarMatrix.sum_apply,
    CStarMatrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have hii : ∑ p : κ, star (α p i) * α p i = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix ι ι ℂ ↦ M i i) hiso
    rw [← Finset.sum_mul, hii, one_mul]
  · intro j _ hji
    have hij : ∑ p : κ, star (α p i) * α p j = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hji] using
        congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hiso
    rw [← Finset.sum_mul, hij, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Kraus Isometric Freedom**: if `V` is a linearly independent Kraus family and `W` represents
the same completely positive map, then $W_p = \sum_i \alpha_{pi} V_i$ for an isometry
$\alpha \in M_{\kappa \times \iota}(\mathbb{C})$ ($\alpha^* \alpha = I$). -/
theorem exists_isometry_of_kraus_eq {ι κ n m : Type*} [Fintype ι] [Fintype κ]
    [Fintype n] [Finite m] [DecidableEq ι]
    {V : ι → CStarMatrix n m ℂ} (hV : LinearIndependent ℂ V)
    (W : κ → CStarMatrix n m ℂ)
    (heq : CStarMatrix.krausLinearMap W = CStarMatrix.krausLinearMap V) :
    ∃ α : Matrix κ ι ℂ, αᴴ * α = 1 ∧ ∀ p : κ, W p = ∑ i : ι, α p i • V i := by
  cases nonempty_fintype m
  have hle : IsLinearMapCP (CStarMatrix.krausLinearMap V - CStarMatrix.krausLinearMap W) := by
    rw [heq, sub_self, isLinearMapCP_iff]
    intro k M _
    have hm : M.map (0 : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) = 0 := by ext; rfl
    rw [hm]
  obtain ⟨α_fun, hW⟩ := exists_linear_comb_of_kraus_le V W hle
  let α : Matrix κ ι ℂ := Matrix.of α_fun
  have hgram : ∑ p : κ, Matrix.vecMulVec (star (krausVec n m (W p))) (krausVec n m (W p)) =
      ∑ i : ι, Matrix.vecMulVec (star (krausVec n m (V i))) (krausVec n m (V i)) := by
    simpa only [krausVec_def] using (kraus_eq_iff_choi_gram W V).mp heq
  have hexpand : ∑ p : κ, Matrix.vecMulVec (star (krausVec n m (W p))) (krausVec n m (W p)) =
      ∑ q : ι × ι, (∑ p : κ, star (α p q.1) * α p q.2) •
        Matrix.vecMulVec (star (krausVec n m (V q.1))) (krausVec n m (V q.2)) := by
    ext a b
    simp only [hW, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, α,
      Matrix.of_apply]
    conv_lhs =>
      arg 2
      ext p
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hrhs_diag : ∑ i : ι, Matrix.vecMulVec (star (krausVec n m (V i))) (krausVec n m (V i)) =
      ∑ q : ι × ι, (if q.1 = q.2 then (1 : ℂ) else 0) •
        Matrix.vecMulVec (star (krausVec n m (V q.1))) (krausVec n m (V q.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hv_indep : LinearIndependent ℂ (fun i : ι ↦ krausVec n m (V i)) := by
    rw [Fintype.linearIndependent_iff] at hV ⊢
    intro g hg i
    refine hV g ?_ i
    apply (krausVec n m).injective
    simpa only [map_sum, map_smul, map_zero] using hg
  have houter_indep := linearIndependent_vecMulVec_star_self (fun i : ι ↦ krausVec n m (V i))
    hv_indep
  rw [Fintype.linearIndependent_iff] at houter_indep
  have hdiff_zero : ∑ q : ι × ι,
      ((∑ p : κ, star (α p q.1) * α p q.2) - if q.1 = q.2 then (1 : ℂ) else 0) •
        Matrix.vecMulVec (star (krausVec n m (V q.1))) (krausVec n m (V q.2)) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hexpand, ← hrhs_diag, hgram, sub_self]
  refine ⟨α, ?_, hW⟩
  ext i j
  have hij := houter_indep
    (fun q : ι × ι ↦ (∑ p : κ, star (α p q.1) * α p q.2) - if q.1 = q.2 then (1 : ℂ) else 0)
    hdiff_zero (i, j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using sub_eq_zero.mp hij

end KrausMinimality

/-! ### Constrained Completely Positive Convex Sets -/

section ConstrainedSets

/-- The convex set $CP[M_n, M_m; K]$ of completely positive maps $\phi : M_n \to M_m$ satisfying
$\phi(1) = K$. -/
def cpFixedOneSet (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m]
    (K : CStarMatrix m m ℂ) :
    Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
  { φ | IsLinearMapCP φ ∧ φ 1 = K }

theorem cpFixedOneSet_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (K : CStarMatrix m m ℂ) :
    cpFixedOneSet n m K = { φ | IsLinearMapCP φ ∧ φ 1 = K } := by rfl

@[simp, grind =]
theorem mem_cpFixedOneSet_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {K : CStarMatrix m m ℂ} {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    φ ∈ cpFixedOneSet n m K ↔ IsLinearMapCP φ ∧ φ 1 = K := Iff.rfl

/-- The set $CP[M_n, M_m; K]$ of completely positive maps sending $1$ to $K$ is convex over
$\mathbb{R}$. -/
theorem convex_cpFixedOneSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (K : CStarMatrix m m ℂ) :
    Convex ℝ (cpFixedOneSet n m K) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨(hφ.1.smul ha).add (hψ.1.smul hb), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hφ.2, hψ.2, ← add_smul, hab, one_smul]

/-- The convex set of unital, trace-preserving completely positive maps
$\phi : M_n(\mathbb{C}) \to M_n(\mathbb{C})$. -/
def unitalCPTPSet (n : Type*) [Fintype n] [DecidableEq n] :
    Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :=
  { φ | IsCPTP φ ∧ φ 1 = 1 }

theorem unitalCPTPSet_def (n : Type*) [Fintype n] [DecidableEq n] :
    unitalCPTPSet n = { φ | IsCPTP φ ∧ φ 1 = 1 } := by rfl

@[simp, grind =]
theorem mem_unitalCPTPSet_iff {n : Type*} [Fintype n] [DecidableEq n]
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ} :
    φ ∈ unitalCPTPSet n ↔ IsCPTP φ ∧ φ 1 = 1 := Iff.rfl

/-- The set of unital, trace-preserving completely positive maps on $M_n(\mathbb{C})$ is convex
over $\mathbb{R}$. -/
theorem convex_unitalCPTPSet {n : Type*} [Fintype n] [DecidableEq n] :
    Convex ℝ (unitalCPTPSet n) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨isCPTP_convex hφ.1 hψ.1 ha hb hab, ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hφ.2, hψ.2, ← add_smul, hab, one_smul]

/-- The convex set $CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$ of completely positive maps
$\phi : M_n \to M_m$ agreeing with $\Phi$ on $\mathcal{S} \subseteq M_n$ and whose duals
$\phi^*$ agree with $\Phi^*$ on $\mathcal{T} \subseteq M_m$. -/
def cpConstrainedSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Submodule ℂ (CStarMatrix n n ℂ)) (T : Submodule ℂ (CStarMatrix m m ℂ))
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
  { φ | IsLinearMapCP φ ∧ (∀ A ∈ S, φ A = Φ A) ∧ (∀ B ∈ T, hsAdjoint φ B = hsAdjoint Φ B) }

theorem cpConstrainedSet_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Submodule ℂ (CStarMatrix n n ℂ)) (T : Submodule ℂ (CStarMatrix m m ℂ))
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    cpConstrainedSet S T Φ =
      { φ | IsLinearMapCP φ ∧ (∀ A ∈ S, φ A = Φ A) ∧
        (∀ B ∈ T, hsAdjoint φ B = hsAdjoint Φ B) } := by rfl

@[simp, grind =]
theorem mem_cpConstrainedSet_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {S : Submodule ℂ (CStarMatrix n n ℂ)} {T : Submodule ℂ (CStarMatrix m m ℂ)}
    {Φ φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    φ ∈ cpConstrainedSet S T Φ ↔
      IsLinearMapCP φ ∧ (∀ A ∈ S, φ A = Φ A) ∧ (∀ B ∈ T, hsAdjoint φ B = hsAdjoint Φ B) :=
  Iff.rfl

private lemma hsAdjoint_add_real_smul {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (a b : ℝ) (B : CStarMatrix m m ℂ) :
    hsAdjoint (a • φ + b • ψ) B = a • hsAdjoint φ B + b • hsAdjoint ψ B := by
  ext i j
  rw [hsAdjoint_entry, CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.smul_apply,
    hsAdjoint_entry, hsAdjoint_entry]
  simp [Complex.real_smul, star_add, add_mul]

/-- The constrained completely positive set $CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$ is
convex over $\mathbb{R}$. -/
theorem convex_cpConstrainedSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Submodule ℂ (CStarMatrix n n ℂ)) (T : Submodule ℂ (CStarMatrix m m ℂ))
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    Convex ℝ (cpConstrainedSet S T Φ) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨(hφ.1.smul ha).add (hψ.1.smul hb), fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, hφ.2.1 A hA, hψ.2.1 A hA, ← add_smul,
      hab, one_smul]
  · rw [hsAdjoint_add_real_smul, hφ.2.2 B hB, hψ.2.2 B hB, ← add_smul, hab, one_smul]

/-- For any $\varphi \in CP[M_n, M_m; K]$, the set $CP[M_n, M_m; K]$ coincides with the constrained
CP set $CP[M_n, M_m; \mathrm{span}\{1\}, \{0\}, \varphi]$. -/
theorem cpFixedOneSet_eq_cpConstrainedSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {K : CStarMatrix m m ℂ} {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : φ ∈ cpFixedOneSet n m K) :
    cpFixedOneSet n m K =
      cpConstrainedSet (Submodule.span ℂ {(1 : CStarMatrix n n ℂ)}) ⊥ φ := by
  ext ψ
  simp only [mem_cpFixedOneSet_iff, mem_cpConstrainedSet_iff, Submodule.mem_bot, forall_eq,
    map_zero, and_true, Submodule.mem_span_singleton]
  refine and_congr Iff.rfl ⟨fun h1 _ ⟨c, hc⟩ ↦ ?_, fun hspan ↦ ?_⟩
  · subst hc; simp [h1, hφ.2]
  · simpa [hφ.2] using hspan 1 ⟨1, one_smul ℂ 1⟩

/-- The set of unital CPTP maps on $M_n(\mathbb{C})$ coincides with
$CP[M_n, M_n; \mathrm{span}\{1\}, \mathrm{span}\{1\}, \mathrm{id}]$. -/
theorem unitalCPTPSet_eq_cpConstrainedSet (n : Type*) [Fintype n] [DecidableEq n] :
    unitalCPTPSet n =
      cpConstrainedSet (Submodule.span ℂ {(1 : CStarMatrix n n ℂ)})
        (Submodule.span ℂ {(1 : CStarMatrix n n ℂ)}) LinearMap.id := by
  ext φ
  simp only [mem_unitalCPTPSet_iff, isCPTP_iff, isTracePreserving_iff_hsAdjoint_one,
    mem_cpConstrainedSet_iff, Submodule.mem_span_singleton, LinearMap.id_coe, id_eq]
  have hid : hsAdjoint (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) 1 = 1 :=
    (isTracePreserving_iff_hsAdjoint_one _).mp (QuantumInformation.isTracePreserving_id n)
  refine ⟨fun ⟨⟨hcp, htp⟩, hu⟩ ↦ ⟨hcp, fun _ ⟨c, hc⟩ ↦ ?_, fun _ ⟨c, hc⟩ ↦ ?_⟩,
    fun ⟨hcp, hS, hT⟩ ↦ ⟨⟨hcp, ?_⟩, ?_⟩⟩
  · subst hc; simp [hu]
  · subst hc; simp [htp, hid]
  · simpa [hid] using hT 1 ⟨1, one_smul ℂ 1⟩
  · simpa using hS 1 ⟨1, one_smul ℂ 1⟩

end ConstrainedSets

end Papers.arxiv_2210_00370
