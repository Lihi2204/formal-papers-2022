module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.SubdifferentialProj
public import PaperLib.Analysis.InnerProductSpace.Kirszbraun

/-!
# Examples 1–4 of Pseudo-Euclidean Spaces and $S$-Monotone Sets (Section 2)

This module formalizes Examples 1–4 (`\label{ex:1}`–`\label{ex:4}`) from Section 2 of
Kramkov and Sîrbu (`arXiv:2209.04664v1`):

- **Example 1 (`\label{ex:1}`)**: Positive definite case $m = d$ ($S \in \mathcal{S}^d_d$, e.g.
  $S = I_d$), where every set is $S$-monotone, $\mathbb{R}^d$ is the unique maximal
  $S$-monotone set, $\psi_{\mathbb{R}^d}(y) = \frac{1}{2} S(y, y)$, $P_{\mathbb{R}^d}(y) = \{y\}$,
  and $Q_{\mathbb{R}^d}(x) = \{x\}$.
- **Example 2 (`\label{ex:2}`)**: Negative definite case $m = 0$ ($S \in \mathcal{S}^d_0$, e.g.
  $S = -I_d$), where $S$-monotone sets are subsingletons, maximal $S$-monotone sets are
  singletons $G = \{x_0\}$, $\psi_{\{x_0\}}(y) = S(x_0, y) - \frac{1}{2} S(x_0, x_0)$,
  $P_{\{x_0\}}(y) = \{x_0\}$, and $Q_{\{x_0\}}(x_0) = \mathbb{R}^d$.
- **Example 3 (`\label{ex:3}`)**: Classical monotone operators on $\mathbb{R}^n$ via
  $d = 2n$, $m = n$, and $S = \begin{pmatrix} 0 & I_n \\ I_n & 0 \end{pmatrix}$.
- **Example 4 (`\label{ex:4}`)**: Canonical pseudo-Euclidean signature
  $S = \mathrm{diag}(I_m, -I_k)$ on $\mathbb{R}^{m + k}$, where $S$-monotone sets are graphs
  of $1$-Lipschitz maps and maximal $S$-monotone sets are graphs of globally defined $1$-Lipschitz
  maps $f : \mathbb{R}^m \to \mathbb{R}^k$ by Kirszbraun's extension theorem.
-/

@[expose] public section

open Set InnerProductSpace Matrix

namespace Papers.arxiv_2209_04664

/-! ### 1. Helper for congruent quadratic forms -/

section CongruenceHelper

variable {d : ℕ}

private lemma quadraticMap_equivalent_congr {U M : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsUnit U.det) :
    QuadraticMap.Equivalent (Matrix.toQuadraticForm' (Uᵀ * M * U))
      (Matrix.toQuadraticForm' M) := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v ↦ U *ᵥ v
      map_add' := Matrix.mulVec_add U
      map_smul' := fun c v ↦ Matrix.mulVec_smul U c v
      invFun := fun v ↦ U⁻¹ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec] }
  refine ⟨⟨e, fun v ↦ ?_⟩⟩
  simp only [e, Matrix.toQuadraticForm'_apply]
  calc U *ᵥ v ⬝ᵥ M *ᵥ U *ᵥ v
      = (v ᵥ* Uᵀ) ⬝ᵥ M *ᵥ (U *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ Uᵀ *ᵥ (M *ᵥ (U *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ (Uᵀ * M * U) *ᵥ v := by
        rw [Matrix.mul_assoc Uᵀ M U, ← Matrix.mulVec_mulVec v Uᵀ (M * U),
          ← Matrix.mulVec_mulVec v M U]

end CongruenceHelper

/-! ### 2. Example 1 (`\label{ex:1}`): Positive definite case ($m = d$) -/

section Example1

variable {d : ℕ}

/-- The identity matrix $I_d$ belongs to $\mathcal{S}^d_d$. -/
theorem isPseudoEuclideanMatrix_one :
    IsPseudoEuclideanMatrix (1 : Matrix (Fin d) (Fin d) ℝ) d := by
  rw [isPseudoEuclideanMatrix_iff]
  refine ⟨Matrix.isSymm_one, by simp, ?_⟩
  have h : Matrix.toQuadraticForm' (1 : Matrix (Fin d) (Fin d) ℝ) =
      QuadraticMap.weightedSumSquares ℝ (fun _ : Fin d ↦ (1 : ℝ)) := by
    ext x
    simp [Matrix.toQuadraticForm'_apply, QuadraticMap.weightedSumSquares, dotProduct]
  rw [h, QuadraticForm.sigPos_weightedSumSquares]
  have huniv : {i : Fin d | 0 < (1 : ℝ)} = univ := by ext i; simp
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When $m = d$ ($S \in \mathcal{S}^d_d$), the quadratic form $S(v, v)$ is strictly positive for
every $v \ne 0$. -/
theorem IsPseudoEuclideanMatrix.pseudoSq_pos_of_ne_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S d) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < pseudoSq S v := by
  obtain ⟨W, hW_dim, hW_pos⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef (Matrix.toQuadraticForm' S)
  rw [hS.sigPos_eq] at hW_dim
  have hW_top : W = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hW_dim.trans (Module.finrank_fin_fun ℝ).symm)
  have hv_ofLp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ h)
  have hv_mem : v.ofLp ∈ W := hW_top ▸ Submodule.mem_top
  have hv_sub_ne : (⟨v.ofLp, hv_mem⟩ : W) ≠ 0 := by
    intro h0
    exact hv_ofLp (congr_arg Subtype.val h0)
  rw [pseudoSq_eq_toQuadraticForm']
  exact hW_pos ⟨v.ofLp, hv_mem⟩ hv_sub_ne

/-- **Example 1 (`\label{ex:1}`, part 1)**: When $S \in \mathcal{S}^d_d$, every subset
$G \subseteq \mathbb{R}^d$ is $S$-monotone. -/
theorem isSMonotone_of_sigPos_eq_dim {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S d) (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsSMonotone S G := by
  intro x _ y _
  by_cases hxy : x - y = 0
  · rw [hxy, pseudoSq_zero]
  · exact (hS.pseudoSq_pos_of_ne_zero hxy).le

/-- Uniqueness of the maximal $S$-monotone set $G = \mathbb{R}^d$ when $m = d$. -/
theorem isMaximalSMonotone_iff_eq_univ_of_sigPos_eq_dim {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S d) (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaximalSMonotone S G ↔ G = univ := by
  constructor
  · intro hG
    ext y
    simp only [mem_univ, iff_true]
    have heq := hG.2 (G ∪ {y}) (isSMonotone_of_sigPos_eq_dim hS _) subset_union_left
    rw [← heq]
    exact mem_union_right _ rfl
  · rintro rfl
    exact ⟨isSMonotone_of_sigPos_eq_dim hS univ,
      fun _ _ hsub ↦ Subset.antisymm (subset_univ _) hsub⟩

/-- **Example 1 (`\label{ex:1}`, part 2)**: For $S \in \mathcal{S}^d_d$ and $G = \mathbb{R}^d$,
$\psi_{\mathbb{R}^d}(y) = \frac{1}{2} S(y, y)$, $P_{\mathbb{R}^d}(y) = \{y\}$, and
$Q_{\mathbb{R}^d}(x) = \{x\}$. -/
theorem example1_posDef_fitzpatrick_proj_forward {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S d) (y : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S univ y = (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) ∧
      sProj S univ y = {y} ∧
      sForwardSet S univ y = {y} := by
  have hfitz : ∀ z, fitzpatrickS S univ z = (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) := by
    intro z
    refine le_antisymm ?_ (half_pseudoSq_le_fitzpatrickS_of_mem (mem_univ z))
    refine fitzpatrickS_le_iff.mpr fun x _ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [pseudoInner_sub_half_sq_eq hS.isSymm x z]
    have hnonneg : 0 ≤ pseudoSq S (x - z) :=
      isSMonotone_of_sigPos_eq_dim hS univ x (mem_univ _) z (mem_univ _)
    linarith
  have hproj : ∀ z, sProj S univ z = {z} := by
    intro z
    ext x
    rw [mem_sProj_iff, hfitz z, EReal.coe_eq_coe_iff, mem_singleton_iff]
    simp only [mem_univ, true_and]
    rw [pseudoInner_symm hS.isSymm z x, pseudoInner_sub_half_sq_eq hS.isSymm x z]
    constructor
    · intro heq
      by_contra hne
      have hpos := hS.pseudoSq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
    · rintro rfl
      rw [sub_self, pseudoSq_zero]
      ring
  have hfwd : sForwardSet S univ y = {y} := by
    ext z
    simp only [sForwardSet_def, mem_iUnion, sForwardSetEps_def, mem_ofPred_eq,
      mem_sProjPreimage_iff,
      hproj, mem_singleton_iff]
    constructor
    · rintro ⟨_, hzy, _⟩
      exact hzy.symm
    · rintro rfl
      exact ⟨0, rfl, by simp⟩
  exact ⟨hfitz y, hproj y, hfwd⟩

end Example1

/-! ### 3. Example 2 (`\label{ex:2}`): Negative definite case ($m = 0$) -/

section Example2

variable {d : ℕ}

/-- When $m = 0$ ($S \in \mathcal{S}^d_0$), $-S$ belongs to $\mathcal{S}^d_d$. -/
theorem IsPseudoEuclideanMatrix.neg_of_sigPos_eq_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S 0) : IsPseudoEuclideanMatrix (-S) d := by
  obtain ⟨U, V, hU_det, hV_pe, hVV, hdecomp⟩ := exists_isSymm_orthogonal_decomp hS
  let hH : V.IsHermitian := hV_pe.isSymm
  let Q : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hQ_star_mul : star Q * Q = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQ_mul_star : Q * star Q = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hspec : V = Q * Matrix.diagonal lam * star Q := by
    simpa [Q, lam, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let eQ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v ↦ (star Q) *ᵥ v
      map_add' := Matrix.mulVec_add (star Q)
      map_smul' := fun c v ↦ Matrix.mulVec_smul (star Q) c v
      invFun := fun v ↦ Q *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hQ_mul_star, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hQ_star_mul, Matrix.one_mulVec] }
  have hV_equiv : QuadraticMap.Equivalent (Matrix.toQuadraticForm' V)
      (QuadraticMap.weightedSumSquares ℝ lam) := by
    refine ⟨⟨eQ, fun x ↦ ?_⟩⟩
    symm
    let y : Fin d → ℝ := (star Q).mulVec x
    simp only [Matrix.toQuadraticForm'_apply, QuadraticMap.weightedSumSquares_apply, eQ,
      smul_eq_mul]
    change dotProduct x (V.mulVec x) = ∑ i, lam i * (y i * y i)
    have hQt : Qᵀ = star Q := by ext a b; simp [Matrix.star_apply]
    calc dotProduct x (V.mulVec x)
        = dotProduct x ((Q * Matrix.diagonal lam * star Q).mulVec x) := by rw [← hspec]
      _ = dotProduct y ((Matrix.diagonal lam).mulVec y) := by
          have hxy : x ᵥ* Q = y := by
            dsimp [y]
            rw [← hQt, Matrix.mulVec_transpose]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hxy]
      _ = ∑ i, lam i * (y i * y i) := by
          simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
  have hsig_pos_set : {i : Fin d | 0 < lam i}.ncard = 0 := by
    rw [← QuadraticForm.sigPos_weightedSumSquares, ← hV_equiv.sigPos_eq, hV_pe.sigPos_eq]
  have hdiag_sq : Matrix.diagonal (fun i ↦ lam i * lam i) = 1 := by
    have h1 : Q * Matrix.diagonal (fun i ↦ lam i * lam i) * star Q = 1 := by
      calc Q * Matrix.diagonal (fun i ↦ lam i * lam i) * star Q
          = (Q * Matrix.diagonal lam * star Q) *
              (Q * Matrix.diagonal lam * star Q) := by
            simp only [Matrix.mul_assoc]
            congr 1
            rw [← Matrix.mul_assoc (star Q), hQ_star_mul, Matrix.one_mul,
              ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        _ = V * V := by rw [← hspec]
        _ = 1 := hVV
    calc Matrix.diagonal (fun i ↦ lam i * lam i)
        = (star Q * Q) * Matrix.diagonal (fun i ↦ lam i * lam i) *
            (star Q * Q) := by rw [hQ_star_mul, Matrix.one_mul, Matrix.mul_one]
      _ = star Q * (Q * Matrix.diagonal (fun i ↦ lam i * lam i) *
            star Q) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hQ_star_mul]
  have heig_neg_one : lam = fun _ : Fin d ↦ (-1 : ℝ) := by
    ext i
    have hsq1 : lam i * lam i = 1 := by
      have := congr_fun (congr_fun hdiag_sq i) i
      simpa using this
    have hnot_pos : ¬ 0 < lam i := by
      intro hpos
      have hne : ({j : Fin d | 0 < lam j}).Nonempty := ⟨i, hpos⟩
      have hpos_card : 0 < ({j : Fin d | 0 < lam j}).ncard :=
        (Set.ncard_pos (s := {j : Fin d | 0 < lam j})).mpr hne
      omega
    rcases mul_self_eq_one_iff.mp hsq1 with h1 | hm1
    · exfalso; linarith
    · exact hm1
  have hnegV : -V = 1 := by
    calc -V = -(Q * Matrix.diagonal lam * star Q) := by rw [hspec]
      _ = Q * (-Matrix.diagonal lam) * star Q := by
          rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      _ = Q * 1 * star Q := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [heig_neg_one, hij, Matrix.one_apply]
      _ = 1 := by rw [Matrix.mul_one, hQ_mul_star]
  have hnegS_decomp : -S = Uᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * U := by
    calc -S = -(Uᵀ * V * U) := by rw [hdecomp]
      _ = Uᵀ * (-V) * U := by rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      _ = Uᵀ * 1 * U := by rw [hnegV]
  have hnegS_equiv : QuadraticMap.Equivalent (Matrix.toQuadraticForm' (-S))
      (Matrix.toQuadraticForm' (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hnegS_decomp]
    exact quadraticMap_equivalent_congr hU_det
  rw [isPseudoEuclideanMatrix_iff]
  refine ⟨hS.isSymm.neg, ?_, ?_⟩
  · rw [Matrix.det_neg]
    exact IsUnit.mul
      (isUnit_iff_exists_inv.mpr ⟨(-1 : ℝ) ^ d, by rw [Fintype.card_fin, ← mul_pow]; norm_num⟩)
      hS.isUnit_det
  · rw [hnegS_equiv.sigPos_eq, isPseudoEuclideanMatrix_one.sigPos_eq]

/-- The matrix $-I_d$ belongs to $\mathcal{S}^d_0$. -/
theorem isPseudoEuclideanMatrix_neg_one :
    IsPseudoEuclideanMatrix (-1 : Matrix (Fin d) (Fin d) ℝ) 0 := by
  rw [isPseudoEuclideanMatrix_iff]
  refine ⟨Matrix.isSymm_one.neg, ?_, ?_⟩
  · rw [Matrix.det_neg, Matrix.det_one, mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨(-1 : ℝ) ^ d, by rw [Fintype.card_fin, ← mul_pow]; norm_num⟩
  · have h : Matrix.toQuadraticForm' (-1 : Matrix (Fin d) (Fin d) ℝ) =
        QuadraticMap.weightedSumSquares ℝ (fun _ : Fin d ↦ (-1 : ℝ)) := by
      ext x
      simp [Matrix.toQuadraticForm'_apply, QuadraticMap.weightedSumSquares, dotProduct]
    rw [h, QuadraticForm.sigPos_weightedSumSquares]
    have hemp : {i : Fin d | 0 < (-1 : ℝ)} = ∅ := by ext i; simp
    rw [hemp, Set.ncard_empty]

/-- When $m = 0$ ($S \in \mathcal{S}^d_0$), $S(v, v) < 0$ for every $v \ne 0$. -/
theorem IsPseudoEuclideanMatrix.pseudoSq_neg_of_ne_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S 0) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    pseudoSq S v < 0 := by
  have hpos := hS.neg_of_sigPos_eq_zero.pseudoSq_pos_of_ne_zero hv
  have hneg : pseudoSq (-S) v = -pseudoSq S v := by
    simp [pseudoSq_def, pseudoInner_def]
  linarith

/-- **Example 2 (`\label{ex:2}`)**: For $S \in \mathcal{S}^d_0$, a set $G \subseteq \mathbb{R}^d$
is $S$-monotone if and only if $G$ is a subsingleton, $G$ is maximal $S$-monotone if and only if
$G = \{x_0\}$ is a singleton, and for $G = \{x_0\}$,
$\psi_{\{x_0\}}(y) = S(x_0, y) - \frac{1}{2} S(x_0, x_0)$, $P_{\{x_0\}}(y) = \{x_0\}$, and
$Q_{\{x_0\}}(x_0) = \mathbb{R}^d$. -/
theorem example2_negDef_fitzpatrick_proj_forward {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S 0) (x₀ y : EuclideanSpace ℝ (Fin d)) :
    (∀ G : Set (EuclideanSpace ℝ (Fin d)), IsSMonotone S G ↔ G.Subsingleton) ∧
      IsMaximalSMonotone S {x₀} ∧
      fitzpatrickS S {x₀} y =
        (((pseudoInner S x₀ y - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) ∧
      sProj S {x₀} y = {x₀} ∧
      sForwardSet S {x₀} x₀ = univ := by
  have hsub_iff : ∀ G : Set (EuclideanSpace ℝ (Fin d)), IsSMonotone S G ↔ G.Subsingleton := by
    intro G
    refine ⟨fun hG x hx z hz ↦ ?_, fun hsub x hx z hz ↦ ?_⟩
    · by_contra hne
      have hnonneg := hG x hx z hz
      have hneg := hS.pseudoSq_neg_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
    · rw [hsub hx hz, sub_self, pseudoSq_zero]
  have hmax : IsMaximalSMonotone S {x₀} := by
    refine ⟨(hsub_iff {x₀}).mpr subsingleton_singleton, fun H hH hsub ↦ ?_⟩
    exact Subset.antisymm (fun z hz ↦ ((hsub_iff H).mp hH) hz (hsub rfl)) hsub
  have hfitz : ∀ z, fitzpatrickS S {x₀} z =
      (((pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) := by
    intro z
    refine le_antisymm ?_ (@le_fitzpatrickS d S {x₀} x₀ (mem_singleton x₀) z)
    refine fitzpatrickS_le_iff.mpr fun x hx ↦ ?_
    rw [mem_singleton_iff] at hx
    rw [hx]
  have hproj : ∀ z, sProj S {x₀} z = {x₀} := by
    intro z
    ext x
    rw [mem_sProj_iff, hfitz z, mem_singleton_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hx
      rw [hx]
      refine ⟨mem_singleton x₀, ?_⟩
      rw [pseudoInner_symm hS.isSymm x₀ z, EReal.coe_sub]
  have hfwd : sForwardSet S {x₀} x₀ = univ := by
    ext z
    simp only [sForwardSet_def, mem_iUnion, sForwardSetEps_def, mem_ofPred_eq,
      mem_sProjPreimage_iff,
      hproj, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨0, trivial, trivial⟩
  exact ⟨hsub_iff, hmax, hfitz y, hproj y, hfwd⟩

end Example2

/-! ### 4. Splitting coordinates on $\mathbb{R}^{m + k}$ and Examples 3–4 -/

section ProductExamples

/-- First $m$ coordinates of $z \in \mathbb{R}^{m + k}$. -/
noncomputable def fstPart {m k : ℕ} (z : EuclideanSpace ℝ (Fin (m + k))) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ z (finSumFinEquiv (Sum.inl i))

/-- Last $k$ coordinates of $z \in \mathbb{R}^{m + k}$. -/
noncomputable def sndPart {m k : ℕ} (z : EuclideanSpace ℝ (Fin (m + k))) :
    EuclideanSpace ℝ (Fin k) :=
  (WithLp.equiv 2 (Fin k → ℝ)).symm fun j ↦ z (finSumFinEquiv (Sum.inr j))

/-- Assemble $(u, v) \in \mathbb{R}^m \times \mathbb{R}^k$ into $\mathbb{R}^{m + k}$. -/
noncomputable def joinPart {m k : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (m + k)) :=
  (WithLp.equiv 2 (Fin (m + k) → ℝ)).symm fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl i => u i
    | Sum.inr j => v j

@[simp]
theorem fstPart_joinPart {m k : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin k)) : fstPart (joinPart u v) = u := by
  ext i; simp [fstPart, joinPart]

@[simp]
theorem sndPart_joinPart {m k : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin k)) : sndPart (joinPart u v) = v := by
  ext j; simp [sndPart, joinPart]

@[simp]
theorem joinPart_fstPart_sndPart {m k : ℕ} (z : EuclideanSpace ℝ (Fin (m + k))) :
    joinPart (fstPart z) (sndPart z) = z := by
  ext idx
  simp only [joinPart, fstPart, sndPart, WithLp.equiv_symm_apply]
  cases h : finSumFinEquiv.symm idx with
  | inl i =>
      have : finSumFinEquiv (Sum.inl i) = idx := by
        simpa [h] using finSumFinEquiv.apply_symm_apply idx
      simp [this]
  | inr j =>
      have : finSumFinEquiv (Sum.inr j) = idx := by
        simpa [h] using finSumFinEquiv.apply_symm_apply idx
      simp [this]

/-- The skew block matrix $S = \begin{pmatrix} 0 & I_n \\ I_n & 0 \end{pmatrix}$ of Example 3. -/
noncomputable def skewBlockMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
    | Sum.inl i, Sum.inr j => if i = j then 1 else 0
    | Sum.inr i, Sum.inl j => if i = j then 1 else 0
    | _, _ => 0

/-- **Example 3 (`\label{ex:3}`)**: $S = \begin{pmatrix} 0 & I_n \\ I_n & 0 \end{pmatrix}$ is
symmetric with $S(z_1, z_2) = \langle u_1, v_2 \rangle + \langle v_1, u_2 \rangle$, so
$G \subseteq \mathbb{R}^{2n}$ is $S$-monotone if and only if $G$ is classically monotone. -/
theorem pseudoInner_skewBlockMatrix (n : ℕ) (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    pseudoInner (skewBlockMatrix n) z₁ z₂ =
      ⟪fstPart z₁, sndPart z₂⟫_ℝ + ⟪sndPart z₁, fstPart z₂⟫_ℝ := by
  rw [pseudoInner_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, skewBlockMatrix, Matrix.of_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  have h1 : (∑ i : Fin n, z₁.ofLp (finSumFinEquiv (Sum.inl i)) *
      ∑ idx₂ : Fin (n + n),
        (match (Sum.inl i : Fin n ⊕ Fin n), finSumFinEquiv.symm idx₂ with
        | Sum.inl i', Sum.inr j => if i' = j then (1 : ℝ) else 0
        | Sum.inr i', Sum.inl j => if i' = j then 1 else 0
        | _, _ => 0) * z₂.ofLp idx₂) =
      ⟪fstPart z₁, sndPart z₂⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    simp [fstPart, sndPart, mul_comm]
  have h2 : (∑ i : Fin n, z₁.ofLp (finSumFinEquiv (Sum.inr i)) *
      ∑ idx₂ : Fin (n + n),
        (match (Sum.inr i : Fin n ⊕ Fin n), finSumFinEquiv.symm idx₂ with
        | Sum.inl i', Sum.inr j => if i' = j then (1 : ℝ) else 0
        | Sum.inr i', Sum.inl j => if i' = j then 1 else 0
        | _, _ => 0) * z₂.ofLp idx₂) =
      ⟪sndPart z₁, fstPart z₂⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    simp [fstPart, sndPart, mul_comm]
  exact congrArg₂ (· + ·) h1 h2

theorem isSMonotone_skewBlockMatrix_iff (n : ℕ) (G : Set (EuclideanSpace ℝ (Fin (n + n)))) :
    IsSMonotone (skewBlockMatrix n) G ↔
      ∀ z₁ ∈ G, ∀ z₂ ∈ G, 0 ≤ ⟪fstPart z₁ - fstPart z₂, sndPart z₁ - sndPart z₂⟫_ℝ := by
  simp only [isSMonotone_iff, pseudoSq_def, pseudoInner_skewBlockMatrix]
  have hlin : ∀ a b : EuclideanSpace ℝ (Fin (n + n)),
      fstPart (a - b) = fstPart a - fstPart b ∧
        sndPart (a - b) = sndPart a - sndPart b := fun a b ↦
    ⟨by ext i; simp [fstPart], by ext j; simp [sndPart]⟩
  refine ⟨fun h z₁ hz₁ z₂ hz₂ ↦ ?_, fun h z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have h0 := h z₁ hz₁ z₂ hz₂
    rw [(hlin z₁ z₂).1, (hlin z₁ z₂).2] at h0
    have hcomm := real_inner_comm (sndPart z₁ - sndPart z₂) (fstPart z₁ - fstPart z₂)
    linarith
  · have h0 := h z₁ hz₁ z₂ hz₂
    rw [(hlin z₁ z₂).1, (hlin z₁ z₂).2]
    have hcomm := real_inner_comm (sndPart z₁ - sndPart z₂) (fstPart z₁ - fstPart z₂)
    linarith

/-- The canonical pseudo-Euclidean signature matrix $S = \mathrm{diag}(I_m, -I_k)$ of
Example 4. -/
noncomputable def canonicalSignatureMatrix (m k : ℕ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  Matrix.diagonal fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl _ => 1
    | Sum.inr _ => -1

/-- The canonical matrix $\mathrm{diag}(I_m, -I_k)$ belongs to $\mathcal{S}^{m + k}_m$. -/
theorem isPseudoEuclideanMatrix_canonicalSignatureMatrix (m k : ℕ) :
    IsPseudoEuclideanMatrix (canonicalSignatureMatrix m k) m := by
  rw [isPseudoEuclideanMatrix_iff]
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
  · rw [canonicalSignatureMatrix, Matrix.det_diagonal]
    refine Finset.prod_induction _ (fun r : ℝ ↦ IsUnit r)
      (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun idx _ ↦ ?_
    cases finSumFinEquiv.symm idx <;> simp
  · have hqf : Matrix.toQuadraticForm' (canonicalSignatureMatrix m k) =
        QuadraticMap.weightedSumSquares ℝ (fun idx : Fin (m + k) ↦
          match finSumFinEquiv.symm idx with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => -1) := by
      ext x
      simp only [canonicalSignatureMatrix, Matrix.toQuadraticForm'_apply,
        QuadraticMap.weightedSumSquares_apply, dotProduct, Matrix.mulVec_diagonal, smul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      ring
    rw [hqf, QuadraticForm.sigPos_weightedSumSquares]
    let Spos : Set (Fin (m + k)) := {idx |
      0 < match finSumFinEquiv.symm idx with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => -1}
    change Spos.ncard = m
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let e : {idx : Fin (m + k) // idx ∈ Spos} ≃ Fin m :=
      { toFun := fun ⟨idx, hidx⟩ ↦ match h : finSumFinEquiv.symm idx with
          | Sum.inl i => i
          | Sum.inr j => by
              simp only [Spos, mem_ofPred_eq, h] at hidx
              linarith
        invFun := fun i ↦ ⟨finSumFinEquiv (Sum.inl i), by simp [Spos]⟩
        left_inv := fun ⟨idx, hidx⟩ ↦ by
          apply Subtype.ext
          dsimp only
          split
          · next i h => simpa [h] using finSumFinEquiv.apply_symm_apply idx
          · next j h =>
              simp only [Spos, mem_ofPred_eq, h] at hidx
              linarith
        right_inv := fun i ↦ by
          dsimp only
          split
          · next i' h =>
              have hsymm := finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin m ⊕ Fin k)
              rw [h] at hsymm
              exact Sum.inl.inj hsymm
          · next j h =>
              have hsymm := finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin m ⊕ Fin k)
              rw [h] at hsymm
              cases hsymm }
    exact (Fintype.card_congr e).trans (Fintype.card_fin m)

theorem pseudoSq_canonicalSignatureMatrix (m k : ℕ) (z : EuclideanSpace ℝ (Fin (m + k))) :
    pseudoSq (canonicalSignatureMatrix m k) z = ‖fstPart z‖ ^ 2 - ‖sndPart z‖ ^ 2 := by
  rw [pseudoSq_def, pseudoInner_eq_dotProduct]
  simp only [canonicalSignatureMatrix, dotProduct]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [Matrix.mulVec_diagonal, fstPart, sndPart, sq, sub_eq_add_neg]

/-- **Example 4 (`\label{ex:4}`, part 1)**: Under $S = \mathrm{diag}(I_m, -I_k)$,
$G \subseteq \mathbb{R}^{m + k}$ is $S$-monotone if and only if
$\|v_1 - v_2\| \le \|u_1 - u_2\|$ for all $(u_1, v_1), (u_2, v_2) \in G$. -/
theorem isSMonotone_canonicalSignatureMatrix_iff (m k : ℕ)
    (G : Set (EuclideanSpace ℝ (Fin (m + k)))) :
    IsSMonotone (canonicalSignatureMatrix m k) G ↔
      ∀ z₁ ∈ G, ∀ z₂ ∈ G, ‖sndPart z₁ - sndPart z₂‖ ≤ ‖fstPart z₁ - fstPart z₂‖ := by
  simp only [isSMonotone_iff, pseudoSq_canonicalSignatureMatrix]
  have hlin : ∀ a b : EuclideanSpace ℝ (Fin (m + k)),
      fstPart (a - b) = fstPart a - fstPart b ∧
        sndPart (a - b) = sndPart a - sndPart b := fun a b ↦
    ⟨by ext i; simp [fstPart], by ext j; simp [sndPart]⟩
  refine ⟨fun h z₁ hz₁ z₂ hz₂ ↦ ?_, fun h z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have h0 := h z₁ hz₁ z₂ hz₂
    rw [(hlin z₁ z₂).1, (hlin z₁ z₂).2] at h0
    nlinarith [norm_nonneg (fstPart z₁ - fstPart z₂), norm_nonneg (sndPart z₁ - sndPart z₂)]
  · have h0 := h z₁ hz₁ z₂ hz₂
    rw [(hlin z₁ z₂).1, (hlin z₁ z₂).2]
    nlinarith [norm_nonneg (fstPart z₁ - fstPart z₂), norm_nonneg (sndPart z₁ - sndPart z₂)]

/-- **Example 4 (`\label{ex:4}`, part 2 — Kirszbraun characterization)**: Under
$S = \mathrm{diag}(I_m, -I_k)$, a set $G \subseteq \mathbb{R}^{m + k}$ is maximal
$S$-monotone if and only if $G = \mathrm{graph}(f)$ for a globally defined $1$-Lipschitz
map $f : \mathbb{R}^m \to \mathbb{R}^k$. -/
theorem isMaximalSMonotone_canonicalSignatureMatrix_iff_exists_lipschitzWith (m k : ℕ)
    (G : Set (EuclideanSpace ℝ (Fin (m + k)))) :
    IsMaximalSMonotone (canonicalSignatureMatrix m k) G ↔
      ∃ f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k),
        LipschitzWith 1 f ∧ G = {z | sndPart z = f (fstPart z)} := by
  constructor
  · intro hG
    have hlipG := (isSMonotone_canonicalSignatureMatrix_iff m k G).mp hG.1
    let A : Set (EuclideanSpace ℝ (Fin m)) := fstPart '' G
    have huniq : ∀ z₁ ∈ G, ∀ z₂ ∈ G, fstPart z₁ = fstPart z₂ → sndPart z₁ = sndPart z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hle := hlipG z₁ hz₁ z₂ hz₂
      rw [heq, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hle
      exact hle
    classical
    let f₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) := fun u ↦
      if hu : u ∈ A then sndPart (Classical.choose hu) else 0
    have hf₀_spec : ∀ z ∈ G, f₀ (fstPart z) = sndPart z := by
      intro z hz
      have hu : fstPart z ∈ A := ⟨z, hz, rfl⟩
      simp only [f₀, hu, ↓reduceDIte]
      obtain ⟨hwG, hw_fst⟩ := Classical.choose_spec hu
      exact huniq _ hwG z hz hw_fst
    have hf₀_lip : LipschitzOnWith 1 f₀ A := by
      refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      obtain ⟨z₁, hz₁, rfl⟩ := hu₁
      obtain ⟨z₂, hz₂, rfl⟩ := hu₂
      rw [hf₀_spec z₁ hz₁, hf₀_spec z₂ hz₂]
      exact hlipG z₁ hz₁ z₂ hz₂
    obtain ⟨f, hf_lip, hf_eq⟩ := hf₀_lip.exists_kirszbraun_extension
    refine ⟨f, hf_lip, ?_⟩
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · intro hzG
      have hu : fstPart z ∈ A := ⟨z, hzG, rfl⟩
      rw [hf_eq hu, hf₀_spec z hzG]
    · intro hgraph
      have hG'_mono : IsSMonotone (canonicalSignatureMatrix m k) (G ∪ {z}) := by
        rw [isSMonotone_canonicalSignatureMatrix_iff]
        have hsub_graph : ∀ w ∈ G ∪ {z}, sndPart w = f (fstPart w) := by
          rintro w (hwG | rfl)
          · have hu : fstPart w ∈ A := ⟨w, hwG, rfl⟩
            rw [hf_eq hu, hf₀_spec w hwG]
          · exact hgraph
        intro w₁ hw₁ w₂ hw₂
        rw [hsub_graph w₁ hw₁, hsub_graph w₂ hw₂, ← dist_eq_norm, ← dist_eq_norm]
        simpa using hf_lip.dist_le_mul (fstPart w₁) (fstPart w₂)
      have heq := hG.2 (G ∪ {z}) hG'_mono subset_union_left
      rw [← heq]
      exact mem_union_right _ rfl
  · rintro ⟨f, hf_lip, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isSMonotone_canonicalSignatureMatrix_iff]
      intro z₁ hz₁ z₂ hz₂
      simp only [mem_ofPred_eq] at hz₁ hz₂
      rw [hz₁, hz₂, ← dist_eq_norm, ← dist_eq_norm]
      simpa using hf_lip.dist_le_mul (fstPart z₁) (fstPart z₂)
    · intro G' hG' hsub
      refine Subset.antisymm (fun z hzG' ↦ ?_) hsub
      simp only [mem_ofPred_eq]
      let z₀ : EuclideanSpace ℝ (Fin (m + k)) := joinPart (fstPart z) (f (fstPart z))
      have hz₀_mem : z₀ ∈ {w | sndPart w = f (fstPart w)} := by simp [z₀]
      have hle := ((isSMonotone_canonicalSignatureMatrix_iff m k G').mp hG')
        z hzG' z₀ (hsub hz₀_mem)
      simp only [z₀, fstPart_joinPart, sndPart_joinPart, sub_self, norm_zero,
        norm_le_zero_iff, sub_eq_zero] at hle
      exact hle

end ProductExamples

end Papers.arxiv_2209_04664
