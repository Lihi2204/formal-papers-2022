module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v1),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08078.ConicCaratheodory

/-!
# General ReLU and Block-ReLU Convex-Duality and Solution-Recovery Engines

Generic ReLU and block-separable ReLU non-convex-to-convex duality and global solution-recovery
engines for *Unraveling Attention via Convex Duality: Analysis and Interpretations of Vision
Transformers* (`arXiv:2205.08078v1`, Appendices A.4, A.6, A.9, A.12).

## Main declarations

- `reluArchCone`, `reluArchConvexObj`, `exists_reluConvex_of_primal`, `exists_primal_of_reluConvex`:
  exact prediction-preserving lifting and conic Carathéodory primal weight recovery.
- `reluArchConvexVal_le_primalVal`, `reluArchPrimalVal_eq_convexVal`,
  `reluArchConvexVal_eq_dualVal`, `lem_duality_relu`: four-way ReLU strong duality chain.
- `exists_optimal_primal_of_optimal_reluConvex`, `primal_of_cone_factorization`: global primal
  minimizer recovery and explicit cone-factorization weight reconstruction.
- `blockColConcat`, `blockReluPrimalVal_eq_convexVal`: block-separable ReLU primal–convex
  equivalence.

## Source correspondence

- Appendices A.4 (`icml2022.tex:749–818`), A.6 (`icml2022.tex:872–944`), A.9
  (`icml2022.tex:995–1028`), A.12 (`icml2022.tex:1094–1128`).

## Formalization Notes

Establishes strong duality at the sharp prediction-space Carathéodory head threshold
`card ι * card s * card c ≤ m` (`n * s * c ≤ m`), repairing the `n min{...}` formula in the source
that omits the spatial token count `s`; see `README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Pointwise NNReal ENNReal InnerProductSpace

/-! ### 3. General ReLU and Block-ReLU Convex-Duality and Solution-Recovery Engines -/
section ReluEngines

/-- Product of arrangement-indexed constrained nuclear cones `{Z | ∀ j, Z j ∈ K_j-cone}`. -/
def reluArchCone {μ p q : Type*} [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix μ p ℝ) : Set (hyperplanePatterns A → Matrix p q ℝ) :=
  masterCone (q := fun _ ↦ q) (fun j : hyperplanePatterns A ↦ constraintMatrix j.1 A)

/-- Constrained-nuclear-norm convex objective for a general ReLU multi-head architecture. -/
noncomputable def reluArchConvexObj {ι s c μ p q : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (Z : hyperplanePatterns A → Matrix p q ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : hyperplanePatterns A, Ψ i j.1 (Z j)) (Y i) +
    β * ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j)

/-- Extended-real optimal value of `reluArchConvexObj` over `reluArchCone A`. -/
noncomputable def reluArchConvexVal {ι s c μ p q : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨅ Z ∈ reluArchCone (q := q) A, (reluArchConvexObj Ψ A Y L β Z : EReal)

/-- Dual feasible set of `reluArchConvexObj`. -/
def reluArchDualFeasible {ι s c μ p q : Type*} [Fintype ι] [Fintype s] [Fintype c] [Fintype μ]
    [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ) (β : ℝ) :
    Set (ι → Matrix s c ℝ) :=
  masterDualFeasible (fun i (j : hyperplanePatterns A) ↦ Ψ i j.1)
    (fun j : hyperplanePatterns A ↦ constraintMatrix j.1 A) β

/-- Extended-real optimal value of the ReLU dual program. -/
noncomputable def reluArchDualVal {ι s c μ p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  masterDualVal (fun i (j : hyperplanePatterns A) ↦ Ψ i j.1)
    (fun j : hyperplanePatterns A ↦ constraintMatrix j.1 A) L Y β

theorem mem_reluArchCone_iff {μ p q : Type*} [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q]
    [DecidableEq q] {A : Matrix μ p ℝ} {Z : hyperplanePatterns A → Matrix p q ℝ} :
    Z ∈ reluArchCone A ↔
      ∀ j : hyperplanePatterns A, Z j ∈ constrainedNuclearCone (constraintMatrix j.1 A) := Iff.rfl

theorem reluArchConvexObj_def {ι s c μ p q : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (Z : hyperplanePatterns A → Matrix p q ℝ) :
    reluArchConvexObj Ψ A Y L β Z =
      ∑ i : ι, L (∑ j : hyperplanePatterns A, Ψ i j.1 (Z j)) (Y i) +
        β * ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j) := rfl

theorem reluArchConvexVal_def {ι s c μ p q : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    reluArchConvexVal Ψ A Y L β =
      ⨅ Z ∈ reluArchCone (q := q) A, (reluArchConvexObj Ψ A Y L β Z : EReal) := rfl

theorem mem_reluArchDualFeasible_iff {ι s c μ p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ} {A : Matrix μ p ℝ} {β : ℝ}
    {V : ι → Matrix s c ℝ} :
    V ∈ reluArchDualFeasible Ψ A β ↔
      ∀ (j : hyperplanePatterns A), ∀ B ∈ constrainedNuclearBall (q := q) (constraintMatrix j.1 A),
        ∑ i : ι, ((V i)ᵀ * Ψ i j.1 B).trace ≤ β := Iff.rfl

theorem reluArchDualVal_def {ι s c μ p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    reluArchDualVal Ψ A Y L β =
      masterDualVal (fun i (j : hyperplanePatterns A) ↦ Ψ i j.1)
        (fun j : hyperplanePatterns A ↦ constraintMatrix j.1 A) L Y β := rfl

/-- **Primal-to-Convex ReLU Lifting**: any `m`-head primal parameterization lifts to a cone-feasible
tuple `Z ∈ reluArchCone A` with identical predictions and regularizer `≤` the weight-decay penalty.
-/
theorem exists_reluConvex_of_primal {ι s c μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : Matrix μ p ℝ)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap i W₁ W₂)
    {m : ℕ} (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ) :
    ∃ Z ∈ reluArchCone (q := q) A,
      (∀ i : ι, ∑ j : hyperplanePatterns A, Ψ i j.1 (Z j) =
        ∑ k : Fin m, headMap i (W₁ k) (W₂ k)) ∧
      ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j) ≤
        (1 / 2 : ℝ) * ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) := by
  classical
  let u : Fin m → p → ℝ := fun k ↦ matFlattenEquiv π₁ (W₁ k)
  let v : Fin m → q → ℝ := fun k ↦ matFlattenEquiv π₂ (W₂ k)
  let pat : Fin m → hyperplanePatterns A := fun k ↦
    ⟨signPatternOf A (u k), signPatternOf_mem_hyperplanePatterns A (u k)⟩
  let Z : hyperplanePatterns A → Matrix p q ℝ := fun j ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ pat k = j), Matrix.vecMulVec (u k) (v k)
  have hcone_k (k : Fin m) : ∀ idx : μ, 0 ≤ (constraintMatrix (pat k).1 A *ᵥ u k) idx :=
    cone_nonneg_of_signPatternOf A (u k)
  have hmem_k (k : Fin m) :
      Matrix.vecMulVec (u k) (v k) ∈ constrainedNuclearCone (constraintMatrix (pat k).1 A) :=
    vecMulVec_mem_constrainedNuclearCone (hcone_k k) (v k)
  have hZ_cone : Z ∈ reluArchCone (q := q) A := fun j ↦ by
    refine sum_mem_constrainedNuclearCone _ fun k hk ↦ ?_
    have hkj : pat k = j := (Finset.mem_filter.mp hk).2
    exact hkj ▸ hmem_k k
  refine ⟨Z, hZ_cone, fun i ↦ ?_, ?_⟩
  · simp_rw [Z, map_sum]
    have hrew : ∑ j : hyperplanePatterns A,
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ pat k = j),
          Ψ i j.1 (Matrix.vecMulVec (u k) (v k)) =
      ∑ j : hyperplanePatterns A,
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ pat k = j),
          Ψ i (pat k).1 (Matrix.vecMulVec (u k) (v k)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ by
        rw [(Finset.mem_filter.mp hk).2]
    rw [hrew, ← Finset.sum_biUnion]
    · have hpart : (Finset.univ : Finset (hyperplanePatterns A)).biUnion
          (fun j ↦ Finset.univ.filter (fun k : Fin m ↦ pat k = j)) = Finset.univ := by
        ext k; simp
      rw [hpart]; exact Finset.sum_congr rfl fun k _ ↦ hΨ (pat k).1 (W₁ k) (W₂ k) (hcone_k k) i
    · intro j₁ _ j₂ _ hj; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
      intro k _ h1 h2; exact hj (h1.symm.trans h2)
  · calc ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j)
        ≤ ∑ j : hyperplanePatterns A,
            ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ pat k = j),
              constrainedNuclearNorm (constraintMatrix j.1 A) (Matrix.vecMulVec (u k) (v k)) :=
            Finset.sum_le_sum fun j _ ↦ constrainedNuclearNorm_sum_le _ fun k hk ↦ by
              have hkj : pat k = j := (Finset.mem_filter.mp hk).2
              exact hkj ▸ hmem_k k
      _ = ∑ k : Fin m, constrainedNuclearNorm (constraintMatrix (pat k).1 A)
            (Matrix.vecMulVec (u k) (v k)) := by
            have hrew : ∑ j : hyperplanePatterns A,
                ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ pat k = j),
                  constrainedNuclearNorm (constraintMatrix j.1 A) (Matrix.vecMulVec (u k) (v k)) =
              ∑ j : hyperplanePatterns A,
                ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ pat k = j),
                  constrainedNuclearNorm (constraintMatrix (pat k).1 A)
                    (Matrix.vecMulVec (u k) (v k)) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ by
                rw [(Finset.mem_filter.mp hk).2]
            rw [hrew, ← Finset.sum_biUnion]
            · have hpart : (Finset.univ : Finset (hyperplanePatterns A)).biUnion
                  (fun j ↦ Finset.univ.filter (fun k : Fin m ↦ pat k = j)) = Finset.univ := by
                ext k; simp
              rw [hpart]
            · intro j₁ _ j₂ _ hj; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
              intro k _ h1 h2; exact hj (h1.symm.trans h2)
      _ ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [constrainedNuclearNorm_vecMulVec_of_cone_nonneg (hcone_k k),
              norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]
            nlinarith [sq_nonneg (frobNorm (W₁ k) - frobNorm (W₂ k))]

/-- **Convex-to-Primal Conic Carathéodory Recovery**: when `card ι * card s * card c ≤ m`, any
feasible `Z ∈ reluArchCone A` is realized by `m` primal heads with identical sample predictions and
weight-decay regularizer `≤ ∑ j, ‖Z_j‖_{*, K_j}`. -/
theorem exists_primal_of_reluConvex {ι s c μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype s]
    [Fintype c] [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : Matrix μ p ℝ)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap i W₁ W₂)
    {Z : hyperplanePatterns A → Matrix p q ℝ} (hZ : Z ∈ reluArchCone (q := q) A)
    {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    ∃ (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ),
      (∀ i : ι, ∑ k : Fin m, headMap i (W₁ k) (W₂ k) =
        ∑ j : hyperplanePatterns A, Ψ i j.1 (Z j)) ∧
      (1 / 2 : ℝ) * ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) ≤
        ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j) := by
  classical
  let H := EuclideanSpace ℝ (ι × s × c)
  let toHLin (j : hyperplanePatterns A) : Matrix p q ℝ →ₗ[ℝ] H :=
    (WithLp.linearEquiv 2 ℝ (ι × s × c → ℝ)).symm.toLinearMap.comp
      ({ toFun := fun M idx ↦ Ψ idx.1 j.1 M idx.2.1 idx.2.2
         map_add' := fun M₁ M₂ ↦ by ext idx; simp
         map_smul' := fun r M ↦ by ext idx; simp } : Matrix p q ℝ →ₗ[ℝ] (ι × s × c → ℝ))
  let S_atoms : Set H := ⋃ j : hyperplanePatterns A,
    toHLin j '' constrainedNuclearAtoms (q := q) (constraintMatrix j.1 A)
  have hj₀ : Nonempty (hyperplanePatterns A) :=
    ⟨⟨signPatternOf A 0, signPatternOf_mem_hyperplanePatterns A 0⟩⟩
  let j₀ : hyperplanePatterns A := Classical.arbitrary (hyperplanePatterns A)
  have h0S : (0 : H) ∈ S_atoms := Set.mem_iUnion.mpr
    ⟨j₀, 0, zero_mem_constrainedNuclearAtoms (constraintMatrix j₀.1 A), map_zero _⟩
  have hS_comp : IsCompact S_atoms := isCompact_iUnion fun j ↦
    (isCompact_constrainedNuclearAtoms (constraintMatrix j.1 A)).image
      (toHLin j).continuous_of_finiteDimensional
  have hj_mem (j : hyperplanePatterns A) :
      toHLin j (Z j) ∈
        constrainedNuclearNorm (constraintMatrix j.1 A) (Z j) • convexHull ℝ S_atoms := by
    obtain ⟨B, hB, hZB⟩ := mem_smul_constrainedNuclearBall_of_mem_cone (hZ j)
    dsimp only at hZB
    have hB_img : toHLin j B ∈ convexHull ℝ S_atoms := by
      have hsub : constrainedNuclearBall (q := q) (constraintMatrix j.1 A) ⊆
          toHLin j ⁻¹' convexHull ℝ S_atoms :=
        convexHull_min (fun M hM ↦ subset_convexHull ℝ S_atoms
          (Set.mem_iUnion.mpr ⟨j, M, hM, rfl⟩))
          ((convex_convexHull ℝ S_atoms).linear_preimage (toHLin j))
      exact hsub hB
    exact ⟨toHLin j B, hB_img, by dsimp only; rw [← map_smul, hZB]⟩
  set r_tot : ℝ :=
    ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j)
  have hr_nn : 0 ≤ r_tot := Finset.sum_nonneg fun j _ ↦ constrainedNuclearNorm_nonneg _ _
  have htot_mem : (∑ j : hyperplanePatterns A, toHLin j (Z j)) ∈ r_tot • convexHull ℝ S_atoms :=
    sum_mem_smul_convexHull h0S Finset.univ (fun j _ ↦ constrainedNuclearNorm_nonneg _ _)
      (fun j _ ↦ hj_mem j)
  set N : ℕ := Fintype.card (ι × s × c)
  have hcard : N ≤ m := by simpa [N, Fintype.card_prod, mul_assoc] using hm
  obtain ⟨ck, ak, hck_nn, hak_S, hck_sum, hck_comb⟩ :=
    exists_nonneg_span_le_card_of_mem_smul_convexHull hS_comp h0S hr_nn htot_mem
  have hex_atom (k : Fin N) : ∃ (j : hyperplanePatterns A) (u : p → ℝ) (v : q → ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix j.1 A *ᵥ u) idx) ∧
      ‖WithLp.toLp 2 u‖ ≤ 1 ∧ ‖WithLp.toLp 2 v‖ ≤ 1 ∧
      toHLin j (Matrix.vecMulVec u v) = ak k := by
    obtain ⟨j, hmem⟩ := Set.mem_iUnion.mp (hak_S k)
    rcases hmem with ⟨M, hM, hMak⟩
    rw [constrainedNuclearAtoms_eq_unitBalls] at hM
    rcases hM with ⟨u, v, hKu, hu, hv, rfl⟩
    exact ⟨j, u, v, hKu, hu, hv, hMak⟩
  choose jk uk vk hKu huk hvk hak_eq using hex_atom
  let W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ := fun idx ↦
    if hlt : idx.1 < N then
      Real.sqrt (ck ⟨idx.1, hlt⟩) • (matFlattenEquiv π₁).symm (uk ⟨idx.1, hlt⟩)
    else 0
  let W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ := fun idx ↦
    if hlt : idx.1 < N then
      Real.sqrt (ck ⟨idx.1, hlt⟩) • (matFlattenEquiv π₂).symm (vk ⟨idx.1, hlt⟩)
    else 0
  have hhead0 (idx : Fin m) (hnlt : ¬ idx.1 < N) (i : ι) : headMap i (W₁ idx) (W₂ idx) = 0 := by
    have h1 : W₁ idx = 0 := by simp only [W₁, hnlt, ↓reduceDIte]
    have h2 : W₂ idx = 0 := by simp only [W₂, hnlt, ↓reduceDIte]
    rw [h1, h2, ← hΨ j₀.1 0 0 (fun _ ↦ by simp) i]
    have hv0 : Matrix.vecMulVec (matFlattenEquiv π₁ (0 : Matrix w₁₁ w₁₂ ℝ))
        (matFlattenEquiv π₂ (0 : Matrix w₂₁ w₂₂ ℝ)) = 0 := by ext; simp
    rw [hv0, map_zero]
  refine ⟨W₁, W₂, fun i ↦ ?_, ?_⟩
  · rw [sum_fin_prefix_of_zero hcard _ (fun idx hnlt ↦ hhead0 idx hnlt i)]
    have hterm (k : Fin N) : headMap i (W₁ (Fin.castLE hcard k)) (W₂ (Fin.castLE hcard k)) =
        ck k • Ψ i (jk k).1 (Matrix.vecMulVec (uk k) (vk k)) := by
      have hk_lt : (Fin.castLE hcard k).1 < N := k.isLt
      have hk_fin : (⟨(Fin.castLE hcard k).1, hk_lt⟩ : Fin N) = k := Fin.ext rfl
      have hcone_sc : ∀ idx : μ, 0 ≤
          (constraintMatrix (jk k).1 A *ᵥ matFlattenEquiv π₁ (W₁ (Fin.castLE hcard k))) idx := by
        intro idx
        simp only [W₁, hk_lt, ↓reduceDIte, hk_fin, map_smul, LinearEquiv.apply_symm_apply,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (Real.sqrt_nonneg _) (hKu k idx)
      rw [← hΨ (jk k).1 _ _ hcone_sc i]
      have hvmv : Matrix.vecMulVec (matFlattenEquiv π₁ (W₁ (Fin.castLE hcard k)))
          (matFlattenEquiv π₂ (W₂ (Fin.castLE hcard k))) =
          ck k • Matrix.vecMulVec (uk k) (vk k) := by
        ext a b
        simp only [W₁, W₂, hk_lt, ↓reduceDIte, hk_fin, map_smul, LinearEquiv.apply_symm_apply,
          Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        calc (Real.sqrt (ck k) * uk k a) * (Real.sqrt (ck k) * vk k b)
            = (Real.sqrt (ck k) * Real.sqrt (ck k)) * (uk k a * vk k b) := by ring
          _ = ck k * (uk k a * vk k b) := by rw [Real.mul_self_sqrt (hck_nn k)]
      rw [hvmv, map_smul]
    simp_rw [hterm]
    ext r' c'
    have hcomb_i := congrArg (fun x : H ↦ x.ofLp (i, r', c')) hck_comb
    dsimp only [H] at hcomb_i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hcomb_i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcomb_i
    exact congrArg (ck k * ·) (congrArg (fun x : H ↦ x.ofLp (i, r', c')) (hak_eq k))
  · rw [sum_fin_prefix_of_zero hcard _ (fun idx hnlt ↦ by simp [W₁, W₂, hnlt]), Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hck_sum
    have hk_lt : (Fin.castLE hcard k).1 < N := k.isLt
    have hk_fin : (⟨(Fin.castLE hcard k).1, hk_lt⟩ : Fin N) = k := Fin.ext rfl
    have hn1 : frobNorm (W₁ (Fin.castLE hcard k)) ^ 2 ≤ ck k := by
      rw [← norm_toLp_matFlattenEquiv π₁]
      simp only [W₁, hk_lt, ↓reduceDIte, hk_fin, map_smul, LinearEquiv.apply_symm_apply,
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hck_nn k)]
      have hsq : ‖WithLp.toLp 2 (uk k)‖ ^ 2 ≤ 1 := by
        nlinarith [huk k, norm_nonneg (WithLp.toLp 2 (uk k))]
      nlinarith [hck_nn k]
    have hn2 : frobNorm (W₂ (Fin.castLE hcard k)) ^ 2 ≤ ck k := by
      rw [← norm_toLp_matFlattenEquiv π₂]
      simp only [W₂, hk_lt, ↓reduceDIte, hk_fin, map_smul, LinearEquiv.apply_symm_apply,
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hck_nn k)]
      have hsq : ‖WithLp.toLp 2 (vk k)‖ ^ 2 ≤ 1 := by
        nlinarith [hvk k, norm_nonneg (WithLp.toLp 2 (vk k))]
      nlinarith [hck_nn k]
    linarith

/-- **Unconditional ReLU Convex Lower Bound**: `reluArchConvexVal ≤ linearArchPrimalVal` for all
head counts `m : ℕ` and `0 ≤ β`. -/
theorem reluArchConvexVal_le_primalVal {ι s c μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : Matrix μ p ℝ)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    reluArchConvexVal Ψ A Y L β ≤ linearArchPrimalVal headMap Y L β m := by
  refine le_iInf fun P ↦ ?_
  obtain ⟨Z, hZ, hpred, hreg⟩ := exists_reluConvex_of_primal π₁ π₂ A hΨ P.1 P.2
  refine iInf₂_le_of_le Z hZ (EReal.coe_le_coe_iff.mpr ?_)
  rw [reluArchConvexObj_def, linearArchPrimalObj_def]; simp_rw [hpred]; nlinarith

/-- **ReLU Architecture Primal = Convex Equivalence**: exact equality of optimal values whenever
`Fintype.card ι * Fintype.card s * Fintype.card c ≤ m` and `0 ≤ β`. -/
theorem reluArchPrimalVal_eq_convexVal {ι s c μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype s] [Fintype c] [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : Matrix μ p ℝ)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    linearArchPrimalVal headMap Y L β m = reluArchConvexVal Ψ A Y L β := by
  refine le_antisymm (le_iInf₂ fun Z hZ ↦ ?_)
    (reluArchConvexVal_le_primalVal π₁ π₂ A hΨ Y L hβ m)
  obtain ⟨W₁, W₂, hpred, hreg⟩ := exists_primal_of_reluConvex π₁ π₂ A hΨ hZ hm
  refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
  rw [linearArchPrimalObj_def, reluArchConvexObj_def]; simp_rw [hpred]; nlinarith

/-- **ReLU Global Solution Recovery**: any global minimizer `Z_opt` of `reluArchConvexObj` on
`reluArchCone A` yields an `m`-head global minimizer `(W₁, W₂)` of `linearArchPrimalObj` with
identical predictions and identical optimal value whenever `card ι * card s * card c ≤ m`. -/
theorem exists_optimal_primal_of_optimal_reluConvex {ι s c μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*}
    [Fintype ι] [Fintype s] [Fintype c] [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : Matrix μ p ℝ)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {Z_opt : hyperplanePatterns A → Matrix p q ℝ} (hZ_cone : Z_opt ∈ reluArchCone (q := q) A)
    (hZ_min : ∀ Z ∈ reluArchCone (q := q) A,
      reluArchConvexObj Ψ A Y L β Z_opt ≤ reluArchConvexObj Ψ A Y L β Z)
    {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    ∃ (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ),
      (∀ i : ι, ∑ k : Fin m, headMap i (W₁ k) (W₂ k) =
        ∑ j : hyperplanePatterns A, Ψ i j.1 (Z_opt j)) ∧
      linearArchPrimalObj headMap Y L β W₁ W₂ = reluArchConvexObj Ψ A Y L β Z_opt ∧
      (∀ (W₁' : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂' : Fin m → Matrix w₂₁ w₂₂ ℝ),
        linearArchPrimalObj headMap Y L β W₁ W₂ ≤ linearArchPrimalObj headMap Y L β W₁' W₂') := by
  obtain ⟨W₁, W₂, hpred, hreg⟩ := exists_primal_of_reluConvex π₁ π₂ A hΨ hZ_cone hm
  have hle : linearArchPrimalObj headMap Y L β W₁ W₂ ≤ reluArchConvexObj Ψ A Y L β Z_opt := by
    rw [linearArchPrimalObj_def, reluArchConvexObj_def]; simp_rw [hpred]; nlinarith
  have hlb (W₁' : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂' : Fin m → Matrix w₂₁ w₂₂ ℝ) :
      reluArchConvexObj Ψ A Y L β Z_opt ≤ linearArchPrimalObj headMap Y L β W₁' W₂' := by
    obtain ⟨Z', hZ', hp', hr'⟩ := exists_reluConvex_of_primal π₁ π₂ A hΨ W₁' W₂'
    refine (hZ_min Z' hZ').trans ?_
    rw [reluArchConvexObj_def, linearArchPrimalObj_def]; simp_rw [hp']; nlinarith
  exact ⟨W₁, W₂, hpred, le_antisymm hle (hlb W₁ W₂), fun W₁' W₂' ↦ hle.trans (hlb W₁' W₂')⟩

/-- **Explicit Cone-Factorization Primal Reconstruction**: given a cone-constrained rank-1
decomposition `Z j = ∑ x, σ_{j,x} u_{j,x} v_{j,x}ᵀ` attaining `‖Z j‖_{*, K_j} = ∑ x, σ_{j,x}`
indexed into `Fin m`, balanced square-root rescaling
`(√σ_{j,x} vec⁻¹(u_{j,x}), √σ_{j,x} vec⁻¹(v_{j,x}))` matches the convex objective identically. -/
theorem primal_of_cone_factorization {ι s c μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : Matrix μ p ℝ)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (Z : hyperplanePatterns A → Matrix p q ℝ) (r : hyperplanePatterns A → ℕ)
    (σ : ∀ j, Fin (r j) → ℝ) (u : ∀ j, Fin (r j) → p → ℝ) (v : ∀ j, Fin (r j) → q → ℝ)
    (hσ : ∀ j x, 0 ≤ σ j x)
    (hKu : ∀ j x idx, 0 ≤ (constraintMatrix j.1 A *ᵥ u j x) idx)
    (hu : ∀ j x, ‖WithLp.toLp 2 (u j x)‖ = 1) (hv : ∀ j x, ‖WithLp.toLp 2 (v j x)‖ = 1)
    (hZ_eq : ∀ j, Z j = ∑ x : Fin (r j), σ j x • Matrix.vecMulVec (u j x) (v j x))
    (hnorm_eq : ∀ j, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j) = ∑ x : Fin (r j), σ j x)
    {m : ℕ} (e : (Σ j : hyperplanePatterns A, Fin (r j)) ↪ Fin m) :
    ∃ (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ),
      (∀ j x, W₁ (e ⟨j, x⟩) = Real.sqrt (σ j x) • (matFlattenEquiv π₁).symm (u j x)) ∧
      (∀ j x, W₂ (e ⟨j, x⟩) = Real.sqrt (σ j x) • (matFlattenEquiv π₂).symm (v j x)) ∧
      linearArchPrimalObj headMap Y L β W₁ W₂ = reluArchConvexObj Ψ A Y L β Z := by
  classical
  let W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ := fun k ↦
    if hk : k ∈ Finset.univ.image e then
      let p₀ := (Finset.mem_image.mp hk).choose
      Real.sqrt (σ p₀.1 p₀.2) • (matFlattenEquiv π₁).symm (u p₀.1 p₀.2)
    else 0
  let W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ := fun k ↦
    if hk : k ∈ Finset.univ.image e then
      let p₀ := (Finset.mem_image.mp hk).choose
      Real.sqrt (σ p₀.1 p₀.2) • (matFlattenEquiv π₂).symm (v p₀.1 p₀.2)
    else 0
  have hW₁_e (j : hyperplanePatterns A) (x : Fin (r j)) :
      W₁ (e ⟨j, x⟩) = Real.sqrt (σ j x) • (matFlattenEquiv π₁).symm (u j x) := by
    have hk : e ⟨j, x⟩ ∈ Finset.univ.image e := Finset.mem_image_of_mem e (Finset.mem_univ _)
    simp only [W₁, hk, ↓reduceDIte]
    have hchoose : (Finset.mem_image.mp hk).choose = ⟨j, x⟩ :=
      e.injective (Finset.mem_image.mp hk).choose_spec.2
    rw [hchoose]
  have hW₂_e (j : hyperplanePatterns A) (x : Fin (r j)) :
      W₂ (e ⟨j, x⟩) = Real.sqrt (σ j x) • (matFlattenEquiv π₂).symm (v j x) := by
    have hk : e ⟨j, x⟩ ∈ Finset.univ.image e := Finset.mem_image_of_mem e (Finset.mem_univ _)
    simp only [W₂, hk, ↓reduceDIte]
    have hchoose : (Finset.mem_image.mp hk).choose = ⟨j, x⟩ :=
      e.injective (Finset.mem_image.mp hk).choose_spec.2
    rw [hchoose]
  have hj₀ : Nonempty (hyperplanePatterns A) :=
    ⟨⟨signPatternOf A 0, signPatternOf_mem_hyperplanePatterns A 0⟩⟩
  let j₀ : hyperplanePatterns A := Classical.arbitrary (hyperplanePatterns A)
  refine ⟨W₁, W₂, hW₁_e, hW₂_e, ?_⟩
  have hpred (i : ι) : ∑ k : Fin m, headMap i (W₁ k) (W₂ k) =
      ∑ j : hyperplanePatterns A, Ψ i j.1 (Z j) := by
    have hsub : ∑ k : Fin m, headMap i (W₁ k) (W₂ k) =
        ∑ k ∈ Finset.univ.image e, headMap i (W₁ k) (W₂ k) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have h1 : W₁ k = 0 := by simp only [W₁, hk, ↓reduceDIte]
      have h2 : W₂ k = 0 := by simp only [W₂, hk, ↓reduceDIte]
      rw [h1, h2, ← hΨ j₀.1 0 0 (fun _ ↦ by simp) i]
      have hv0 : Matrix.vecMulVec (matFlattenEquiv π₁ (0 : Matrix w₁₁ w₁₂ ℝ))
          (matFlattenEquiv π₂ (0 : Matrix w₂₁ w₂₂ ℝ)) = 0 := by ext; simp
      rw [hv0, map_zero]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hZ_eq j, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hW₁_e j x, hW₂_e j x]
    have hcone_sc : ∀ idx : μ, 0 ≤
        (constraintMatrix j.1 A *ᵥ
          matFlattenEquiv π₁ (Real.sqrt (σ j x) • (matFlattenEquiv π₁).symm (u j x))) idx := by
      intro idx
      simp only [map_smul, LinearEquiv.apply_symm_apply, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
      exact mul_nonneg (Real.sqrt_nonneg _) (hKu j x idx)
    rw [← hΨ j.1 _ _ hcone_sc i]
    have hvmv : Matrix.vecMulVec
        (matFlattenEquiv π₁ (Real.sqrt (σ j x) • (matFlattenEquiv π₁).symm (u j x)))
        (matFlattenEquiv π₂ (Real.sqrt (σ j x) • (matFlattenEquiv π₂).symm (v j x))) =
        σ j x • Matrix.vecMulVec (u j x) (v j x) := by
      ext a b
      simp only [map_smul, LinearEquiv.apply_symm_apply, Matrix.vecMulVec_apply,
        Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      calc (Real.sqrt (σ j x) * u j x a) * (Real.sqrt (σ j x) * v j x b)
          = (Real.sqrt (σ j x) * Real.sqrt (σ j x)) * (u j x a * v j x b) := by ring
        _ = σ j x * (u j x a * v j x b) := by rw [Real.mul_self_sqrt (hσ j x)]
    rw [hvmv, map_smul]
  have hreg : (1 / 2 : ℝ) * ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) =
      ∑ j : hyperplanePatterns A, constrainedNuclearNorm (constraintMatrix j.1 A) (Z j) := by
    have hsub : ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) =
        ∑ k ∈ Finset.univ.image e, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have h1 : W₁ k = 0 := by simp only [W₁, hk, ↓reduceDIte]
      have h2 : W₂ k = 0 := by simp only [W₂, hk, ↓reduceDIte]
      simp [h1, h2]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hnorm_eq j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hW₁_e j x, hW₂_e j x, ← norm_toLp_matFlattenEquiv π₁, ← norm_toLp_matFlattenEquiv π₂]
    simp only [map_smul, LinearEquiv.apply_symm_apply, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hu j x, hv j x, mul_one,
      Real.sq_sqrt (hσ j x)]
    ring
  rw [linearArchPrimalObj_def, reluArchConvexObj_def]
  simp_rw [hpred]
  rw [show (β / 2) * ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2) =
    β * ((1 / 2 : ℝ) * ∑ k : Fin m, (frobNorm (W₁ k) ^ 2 + frobNorm (W₂ k) ^ 2)) by ring, hreg]

/-- **ReLU Architecture Convex = Dual Equivalence** via `masterConvexVal_eq_masterDualVal`. -/
theorem reluArchConvexVal_eq_dualVal {ι s c μ p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (A : Matrix μ p ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) :
    reluArchConvexVal Ψ A Y L β = reluArchDualVal Ψ A Y L β :=
  masterConvexVal_eq_masterDualVal (fun i (j : hyperplanePatterns A) ↦ Ψ i j.1)
    (fun j : hyperplanePatterns A ↦ constraintMatrix j.1 A) L Y hL hβ

/-- **Full 4-Way ReLU Strong Duality Chain** (`primalWeightDecayVal = primalRescaledVal =
reluArchConvexVal = fenchelDualVal`) for `card ι * card s * card c ≤ m` and `0 ≤ β`. -/
theorem lem_duality_relu {ι D s c μ p q w₁₁ w₁₂ w₂₁ : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × c) (A : Matrix μ p ℝ)
    {g : D → Matrix w₁₁ w₁₂ ℝ → Matrix s w₂₁ ℝ} (hg : IsPosHomogeneous1 g) (X : ι → D)
    {Ψ : ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΨ : ∀ (b : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ c ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix b A *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ i b (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        g (X i) W₁ * W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    primalWeightDecayVal g X Y L β m = primalRescaledVal g X Y L β m ∧
      primalRescaledVal g X Y L β m = reluArchConvexVal Ψ A Y L β ∧
      reluArchConvexVal Ψ A Y L β = fenchelDualVal g X Y L β := by
  have h1 := lem_rescaling_ereal hg X Y L hβ m
  have h2 := reluArchPrimalVal_eq_convexVal π₁ π₂ A hΨ Y L hβ hm
  have hdual_eq : reluArchDualFeasible Ψ A β = dualFeasibleSet g X β := by
    ext V; rw [mem_reluArchDualFeasible_iff, mem_dualFeasibleSet_iff]
    refine ⟨fun h W₁ hW₁ ↦ (frobNorm_le_iff_forall_trace_mul_le _ hβ).mpr fun W₂ hW₂ ↦ ?_,
      fun h j B hB ↦ ball_subset_trace_le (constraintMatrix j.1 A) (Ψ · j.1) V
        (fun u v hKu hu hv ↦ ?_) B hB⟩
    · let u := matFlattenEquiv π₁ W₁
      let v := matFlattenEquiv π₂ W₂
      let j : hyperplanePatterns A := ⟨signPatternOf A u, signPatternOf_mem_hyperplanePatterns A u⟩
      have hcone := cone_nonneg_of_signPatternOf A u
      have hball : Matrix.vecMulVec u v ∈ constrainedNuclearBall (constraintMatrix j.1 A) := by
        refine subset_constrainedNuclearBall _ ?_; rw [constrainedNuclearAtoms_eq_unitBalls]
        exact ⟨u, v, hcone, by rwa [norm_toLp_matFlattenEquiv],
          by rwa [norm_toLp_matFlattenEquiv], rfl⟩
      have htr := h j _ hball
      dsimp only [u, v] at htr
      simpa only [hΨ j.1 W₁ W₂ hcone, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_assoc]
        using htr
    · have hcs := (frobNorm_le_iff_forall_trace_mul_le _ hβ).mp
        (h ((matFlattenEquiv π₁).symm u)
          (by rwa [← norm_toLp_matFlattenEquiv π₁, LinearEquiv.apply_symm_apply]))
        ((matFlattenEquiv π₂).symm v)
          (by rwa [← norm_toLp_matFlattenEquiv π₂, LinearEquiv.apply_symm_apply])
      refine (?_ : _ = ((∑ i, (V i)ᵀ * g (X i) ((matFlattenEquiv π₁).symm u)) *
        (matFlattenEquiv π₂).symm v).trace).trans_le hcs
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hKu' : ∀ idx, 0 ≤
          (constraintMatrix j.1 A *ᵥ matFlattenEquiv π₁ ((matFlattenEquiv π₁).symm u)) idx := by
        simpa using hKu
      conv_lhs => rw [← (matFlattenEquiv π₁).apply_symm_apply u,
        ← (matFlattenEquiv π₂).apply_symm_apply v, hΨ j.1 _ _ hKu' i, ← Matrix.mul_assoc]
  exact ⟨h1, h1.symm.trans h2, by
    rw [reluArchConvexVal_eq_dualVal Ψ A Y L hL hβ, reluArchDualVal_def, masterDualVal_def,
      fenchelDualVal_def, ← reluArchDualFeasible, hdual_eq]⟩

/-! #### Block-Separable ReLU Engine (for Block-Fourier Neural Operators) -/
section BlockReluEngine

/-- Horizontal block-column concatenation `(B → Matrix s c_blk ℝ) ≃ₗ[ℝ] Matrix s (B × c_blk) ℝ`. -/
def blockColConcat {B s c_blk : Type*} (R : B → Matrix s c_blk ℝ) : Matrix s (B × c_blk) ℝ :=
  Matrix.of fun r' bc ↦ R bc.1 r' bc.2

@[simp, grind =] theorem blockColConcat_apply {B s c_blk : Type*} (R : B → Matrix s c_blk ℝ)
    (r' : s) (bc : B × c_blk) : blockColConcat R r' bc = R bc.1 r' bc.2 := rfl

/-- Primal weight-decay objective for a `B`-block ReLU architecture with `m` heads per block. -/
noncomputable def blockReluPrimalObj {ι B s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype B]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) {m : ℕ} (W₁ : B → Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : B → Fin m → Matrix w₂₁ w₂₂ ℝ) :
    ℝ :=
  ∑ i : ι, L (blockColConcat fun b ↦ ∑ k : Fin m, headMap b i (W₁ b k) (W₂ b k)) (Y i) +
    (β / 2) * ∑ b : B, ∑ k : Fin m, (frobNorm (W₁ b k) ^ 2 + frobNorm (W₂ b k) ^ 2)

/-- Extended-real optimal value of `blockReluPrimalObj`. -/
noncomputable def blockReluPrimalVal {ι B s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype B]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (m : ℕ) : EReal :=
  ⨅ P : (B → Fin m → Matrix w₁₁ w₁₂ ℝ) × (B → Fin m → Matrix w₂₁ w₂₂ ℝ),
    (blockReluPrimalObj headMap Y L β P.1 P.2 : EReal)

/-- Product of per-block constrained nuclear cones for a `B`-block ReLU architecture. -/
def blockReluCone {B μ p q : Type*} [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q]
    [DecidableEq q] (A : B → Matrix μ p ℝ) :
    Set (∀ b : B, hyperplanePatterns (A b) → Matrix p q ℝ) :=
  {Z | ∀ b : B, Z b ∈ reluArchCone (q := q) (A b)}

/-- Constrained-nuclear-norm convex objective for a `B`-block ReLU architecture. -/
noncomputable def blockReluConvexObj {ι B s c_blk μ p q : Type*} [Fintype ι] [Fintype B]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : B → ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ) (A : B → Matrix μ p ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (Z : ∀ b : B, hyperplanePatterns (A b) → Matrix p q ℝ) : ℝ :=
  ∑ i : ι, L (blockColConcat fun b ↦ ∑ j : hyperplanePatterns (A b), Ψ b i j.1 (Z b j)) (Y i) +
    β * ∑ b : B, ∑ j : hyperplanePatterns (A b),
      constrainedNuclearNorm (constraintMatrix j.1 (A b)) (Z b j)

/-- Extended-real optimal value of `blockReluConvexObj` over `blockReluCone A`. -/
noncomputable def blockReluConvexVal {ι B s c_blk μ p q : Type*} [Fintype ι] [Fintype B]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : B → ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ) (A : B → Matrix μ p ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) : EReal :=
  ⨅ Z ∈ blockReluCone (q := q) A, (blockReluConvexObj Ψ A Y L β Z : EReal)

theorem blockReluPrimalObj_def {ι B s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype B]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) {m : ℕ} (W₁ : B → Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : B → Fin m → Matrix w₂₁ w₂₂ ℝ) :
    blockReluPrimalObj headMap Y L β W₁ W₂ =
      ∑ i : ι, L (blockColConcat fun b ↦ ∑ k : Fin m, headMap b i (W₁ b k) (W₂ b k)) (Y i) +
        (β / 2) * ∑ b : B, ∑ k : Fin m, (frobNorm (W₁ b k) ^ 2 + frobNorm (W₂ b k) ^ 2) := rfl

theorem blockReluPrimalVal_def {ι B s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype B]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (m : ℕ) :
    blockReluPrimalVal headMap Y L β m =
      ⨅ P : (B → Fin m → Matrix w₁₁ w₁₂ ℝ) × (B → Fin m → Matrix w₂₁ w₂₂ ℝ),
        (blockReluPrimalObj headMap Y L β P.1 P.2 : EReal) := rfl

theorem mem_blockReluCone_iff {B μ p q : Type*} [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q]
    [DecidableEq q] {A : B → Matrix μ p ℝ} {Z : ∀ b : B, hyperplanePatterns (A b) → Matrix p q ℝ} :
    Z ∈ blockReluCone A ↔ ∀ b : B, Z b ∈ reluArchCone (q := q) (A b) := Iff.rfl

theorem blockReluConvexObj_def {ι B s c_blk μ p q : Type*} [Fintype ι] [Fintype B]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : B → ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ) (A : B → Matrix μ p ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (Z : ∀ b : B, hyperplanePatterns (A b) → Matrix p q ℝ) :
    blockReluConvexObj Ψ A Y L β Z =
      ∑ i : ι, L (blockColConcat fun b ↦ ∑ j : hyperplanePatterns (A b), Ψ b i j.1 (Z b j)) (Y i) +
        β * ∑ b : B, ∑ j : hyperplanePatterns (A b),
          constrainedNuclearNorm (constraintMatrix j.1 (A b)) (Z b j) := rfl

theorem blockReluConvexVal_def {ι B s c_blk μ p q : Type*} [Fintype ι] [Fintype B]
    [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q] [DecidableEq q]
    (Ψ : B → ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ) (A : B → Matrix μ p ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) :
    blockReluConvexVal Ψ A Y L β =
      ⨅ Z ∈ blockReluCone (q := q) A, (blockReluConvexObj Ψ A Y L β Z : EReal) := rfl

/-- **Block-Separable ReLU Primal = Convex Equivalence**: exact equality whenever each block has
`Fintype.card ι * Fintype.card s * Fintype.card c_blk ≤ m` heads and `0 ≤ β`. -/
theorem blockReluPrimalVal_eq_convexVal {ι B s c_blk μ p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype B] [Fintype s] [Fintype c_blk] [Fintype μ] [DecidableEq μ] [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) (A : B → Matrix μ p ℝ)
    {headMap : B → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ}
    {Ψ : B → ι → (μ → Bool) → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ}
    (hΨ : ∀ (b : B) (pat : μ → Bool) (W₁ : Matrix w₁₁ w₁₂ ℝ) (W₂ : Matrix w₂₁ w₂₂ ℝ),
      (∀ idx : μ, 0 ≤ (constraintMatrix pat (A b) *ᵥ matFlattenEquiv π₁ W₁) idx) →
      ∀ i : ι, Ψ b i pat (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap b i W₁ W₂)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c_blk ≤ m) :
    blockReluPrimalVal headMap Y L β m = blockReluConvexVal Ψ A Y L β := by
  refine le_antisymm (le_iInf₂ fun Z hZ ↦ ?_) (le_iInf fun P ↦ ?_)
  · have hex (b : B) := exists_primal_of_reluConvex π₁ π₂ (A b) (hΨ b) (hZ b) hm
    choose W₁ W₂ hpred hreg using hex
    refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
    dsimp only [blockReluPrimalObj, blockReluConvexObj]
    have hconcat (i : ι) :
        blockColConcat (fun b ↦ ∑ k : Fin m, headMap b i (W₁ b k) (W₂ b k)) =
          blockColConcat (fun b ↦ ∑ j : hyperplanePatterns (A b), Ψ b i j.1 (Z b j)) := by
      ext r' bc; dsimp only [blockColConcat_apply]; rw [hpred bc.1 i]
    simp_rw [hconcat]
    have hsum_reg := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hreg b
    rw [← Finset.mul_sum] at hsum_reg
    nlinarith
  · have hex (b : B) := exists_reluConvex_of_primal π₁ π₂ (A b) (hΨ b) (P.1 b) (P.2 b)
    choose Z hZ hpred hreg using hex
    refine iInf₂_le_of_le Z hZ (EReal.coe_le_coe_iff.mpr ?_)
    dsimp only [blockReluConvexObj, blockReluPrimalObj]
    have hconcat (i : ι) :
        blockColConcat (fun b ↦ ∑ j : hyperplanePatterns (A b), Ψ b i j.1 (Z b j)) =
          blockColConcat (fun b ↦ ∑ k : Fin m, headMap b i (P.1 b k) (P.2 b k)) := by
      ext r' bc; dsimp only [blockColConcat_apply]; rw [hpred bc.1 i]
    simp_rw [hconcat]
    have hsum_reg := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hreg b
    rw [← Finset.mul_sum] at hsum_reg
    nlinarith

end BlockReluEngine
end ReluEngines

end Papers.arxiv_2205_08078
