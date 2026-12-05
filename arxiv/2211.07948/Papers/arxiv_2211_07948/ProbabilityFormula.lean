module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "The uniform measure for quantum
   walk on hypercube: A quantum Bernoulli noises approach", arXiv:2211.07948 (arXiv:2211.07948v1),
   https://arxiv.org/abs/2211.07948, DOI: https://doi.org/10.1063/5.0070451. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07948.WalkModel

/-!
# Dual Walsh–Hadamard Eigenbasis and Closed-Form Walk Probability Formula

Formalization under standard Lean axioms of the first part of Subsection 3.4 (*Probability
distribution of the quantum walk*, lines 523–754 of `main.tex`) of
Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises approach*,
`arXiv:2211.07948v1`.

We define the dual Walsh–Hadamard vectors `dualChaosVec p hp n σ` (Eq. (3.15)), prove their
explicit inner product formula `(-1) ^ #(σ \ τ) / √(2 ^ (n + 1))` against the canonical chaos
basis, construct the commuting shift-product operators `vertexShiftProd p hp n σ` (`A_σ`,
Eq. (3.17)), prove their explicit combinatorial expansion `vertexShiftProd_eq_sum` (Eq. (3.18))
over all subsets `τ ⊆ {0, …, n}`, establish vacuum generation
(`Ẑ_σ = (√(2 ^ (n + 1)))⁻¹ • A_σ Z_∅`, Proposition 3.8), shift absorption
(`(∂_k^* + ∂_k) A_σ = ε_σ(k) • A_σ`, Proposition 3.9, Eq. (3.19)), orthonormality and joint
shift-eigenbasis completeness `dualChaosBasis` (Theorem 3.10), and the common unit fixed point
`shiftFixedPoint` (`ξ^⋆ = Ẑ_{Iic n}`, Corollary 3.11).

We then introduce the coin-space components `coinComponent` (Remark 3.3), prove basis
independence and Parseval conservation, diagonalize `quantumWalkEvolution` on pure dual-chaos
tensors (Theorem 3.12), and derive the explicit closed-form probability formula
`walkPositionProb_eq_norm_sq` (Theorem 3.13).

## Main declarations

* `Papers.«arxiv-2211.07948».dualChaosVec`,
  `Papers.«arxiv-2211.07948».inner_bernoulliSubspaceBasis_dualChaosVec`,
  `Papers.«arxiv-2211.07948».inner_bernoulliSubspaceBasis_dualChaosVec_eq_neg_one_pow`,
  `Papers.«arxiv-2211.07948».inner_bernoulliChaosLp_coe_dualChaosVec`,
  `Papers.«arxiv-2211.07948».inner_bernoulliChaosLp_coe_dualChaosVec_eq_neg_one_pow`:
  dual Walsh–Hadamard vectors `Ẑ_σ` and inner products with canonical chaos vectors.
* `Papers.«arxiv-2211.07948».vertexShiftProd`,
  `Papers.«arxiv-2211.07948».vertexShiftProd_eq_list_prod`,
  `Papers.«arxiv-2211.07948».vertexShiftProd_eq_sum`,
  `Papers.«arxiv-2211.07948».dualChaosVec_eq_vertexShiftProd_empty`,
  `Papers.«arxiv-2211.07948».bernoulliSubspaceShift_mul_vertexShiftProd`,
  `Papers.«arxiv-2211.07948».vertexShiftProd_mul_eq_zero_of_ne`:
  commuting shift-product operators `A_σ`, subset expansion, vacuum generation of `Ẑ_σ`, shift
  absorption, and mutual annihilation for distinct vertices.
* `Papers.«arxiv-2211.07948».orthonormal_dualChaosVec`,
  `Papers.«arxiv-2211.07948».dualChaosBasis`,
  `Papers.«arxiv-2211.07948».bernoulliSubspaceShift_dualChaosVec`,
  `Papers.«arxiv-2211.07948».bernoulliShift_coe_dualChaosVec`,
  `Papers.«arxiv-2211.07948».shiftFixedPoint`,
  `Papers.«arxiv-2211.07948».norm_shiftFixedPoint`,
  `Papers.«arxiv-2211.07948».bernoulliSubspaceShift_shiftFixedPoint`,
  `Papers.«arxiv-2211.07948».bernoulliShift_coe_shiftFixedPoint`:
  dual Walsh–Hadamard orthonormal eigenbasis and common unit shift fixed point `ξ^⋆`.
* `Papers.«arxiv-2211.07948».coinComponent`,
  `Papers.«arxiv-2211.07948».sum_dualChaosVec_tmul_coinComponent`,
  `Papers.«arxiv-2211.07948».sum_norm_sq_coinComponent`,
  `Papers.«arxiv-2211.07948».norm_sum_dualChaosVec_tmul_sq`,
  `Papers.«arxiv-2211.07948».coinComponent_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».coinComponent_sum_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».coinComponent_eq_of_orthonormalBasis`:
  coin-space components `u_σ` of tensor states and their expansion, Parseval, and invariance APIs.
* `Papers.«arxiv-2211.07948».quantumWalkEvolution_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».quantumWalkState_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».walkPositionProb_eq_norm_sq`,
  `Papers.«arxiv-2211.07948».walkPositionProb_eq_of_orthonormalBasis`,
  `Papers.«arxiv-2211.07948».walkPositionProb_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».walkPositionProb_dualChaosVec_tmul_of_isCoinOperatorSystem`:
  evolution of dual-chaos pure tensors via `weightedCoinSum`, coin-basis invariance, and
  closed-form time-`t` probability distribution formula.

## Source correspondence

* `arXiv:2211.07948v1` (`main.tex`), Subsection 3.4 (lines 523–754):
  * Dual Walsh–Hadamard vectors (Eq. (3.15), lines 533–541):
    `dualChaosVec`, `dualChaosVec_def`, `inner_bernoulliSubspaceBasis_dualChaosVec`,
    `inner_bernoulliSubspaceBasis_dualChaosVec_eq_neg_one_pow`,
    `inner_bernoulliChaosLp_coe_dualChaosVec`,
    `inner_bernoulliChaosLp_coe_dualChaosVec_eq_neg_one_pow`.
  * Shift-product operator `A_σ` (Eq. (3.17), lines 543–546):
    `commute_one_add_bernoulliSubspaceShift`, `pairwise_commute_one_add_bernoulliSubspaceShift`,
    `vertexShiftProd`, `vertexShiftProd_def`, `vertexShiftProd_eq_list_prod`,
    `isSelfAdjoint_vertexShiftProd`, `star_vertexShiftProd`.
  * Proposition 3.8 (Eq. (3.18), lines 548–568):
    `vertexShiftProd_eq_sum`, `prod_bernoulliSubspaceShift_empty`,
    `dualChaosVec_eq_vertexShiftProd_empty`.
  * Proposition 3.9 (Eq. (3.19), lines 570–597):
    `bernoulliSubspaceShift_mul_vertexShiftProd`, `vertexShiftProd_mul_bernoulliSubspaceShift`.
  * Theorem 3.10 (lines 599–651):
    `vertexShiftProd_mul_eq_zero_of_ne`, `orthonormal_dualChaosVec`, `norm_dualChaosVec`,
    `norm_coe_dualChaosVec`, `dualChaosBasis`, `dualChaosBasis_def`, `dualChaosBasis_apply`,
    `bernoulliSubspaceShift_dualChaosVec`, `bernoulliShift_coe_dualChaosVec`.
  * Corollary 3.11 (lines 656–670):
    `shiftFixedPoint`, `shiftFixedPoint_def`, `norm_shiftFixedPoint`, `norm_coe_shiftFixedPoint`,
    `bernoulliSubspaceShift_shiftFixedPoint`, `bernoulliShift_coe_shiftFixedPoint`.
  * Remark 3.3 (lines 672–680):
    `coinComponent`, `coinComponent_def`, `coinComponent_zero`, `coinComponent_add`,
    `coinComponent_smul`, `coinComponent_sum`, `sum_dualChaosVec_tmul_coinComponent`,
    `sum_norm_sq_coinComponent`, `norm_sum_dualChaosVec_tmul_sq`,
    `coinComponent_dualChaosVec_tmul`, `coinComponent_sum_dualChaosVec_tmul`,
    `coinComponent_eq_of_orthonormalBasis`.
  * Theorem 3.12 (lines 687–706):
    `quantumWalkEvolution_dualChaosVec_tmul`, `quantumWalkState_dualChaosVec_tmul`.
  * Theorem 3.13 (lines 710–753):
    `walkPositionProb_eq_norm_sq`, `walkPositionProb_eq_of_orthonormalBasis`,
    `walkPositionProb_dualChaosVec_tmul`,
    `walkPositionProb_dualChaosVec_tmul_of_isCoinOperatorSystem`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_07948

open MeasureTheory ProbabilityTheory
open scoped TensorProduct ENNReal Function

/-! ### Dual Walsh–Hadamard vectors and commuting shift products -/

section DualChaosAndShiftProd

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)

/-- Nonemptiness of the power-set vertex carrier `↥((Finset.Iic n).powerset)`, witnessed by
`∅`. -/
scoped instance instNonemptyPowersetIic : Nonempty ↥((Finset.Iic n).powerset) :=
  ⟨⟨∅, Finset.empty_mem_powerset _⟩⟩

/-- The dual Walsh–Hadamard position vector
`Ẑ_σ = (√(2 ^ (n + 1)))⁻¹ • ∑ τ, (∏ k ∈ τ, ε_σ(k)) • Z_τ` in `bernoulliSubspace p hp n`
associated to a vertex `σ : ↥((Finset.Iic n).powerset)`. -/
def dualChaosVec (σ : ↥((Finset.Iic n).powerset)) : ↥(bernoulliSubspace p hp n) :=
  ((Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ))⁻¹ •
    ∑ τ : ↥((Finset.Iic n).powerset),
      (∏ k ∈ (τ : Finset ℕ), (hypercubeSign (σ : Finset ℕ) k : ℂ)) •
        bernoulliSubspaceBasis p hp n τ

/-- Definitional expansion of `dualChaosVec`. -/
theorem dualChaosVec_def (σ : ↥((Finset.Iic n).powerset)) :
    dualChaosVec p hp n σ =
      ((Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ))⁻¹ •
        ∑ τ : ↥((Finset.Iic n).powerset),
          (∏ k ∈ (τ : Finset ℕ), (hypercubeSign (σ : Finset ℕ) k : ℂ)) •
            bernoulliSubspaceBasis p hp n τ := by
  rfl

/-- Inner product `⟪Z_σ, Ẑ_τ⟫` in `bernoulliSubspace p hp n` expressed as a product of vertex
signs `hypercubeSign`. -/
theorem inner_bernoulliSubspaceBasis_dualChaosVec (σ τ : ↥((Finset.Iic n).powerset)) :
    inner ℂ (bernoulliSubspaceBasis p hp n σ) (dualChaosVec p hp n τ) =
      ((Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ))⁻¹ *
        ∏ k ∈ (σ : Finset ℕ), (hypercubeSign (τ : Finset ℕ) k : ℂ) := by
  rw [dualChaosVec_def, inner_smul_right, inner_sum]
  congr 1
  simp_rw [inner_smul_right, OrthonormalBasis.inner_eq_ite]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro ρ _ hρσ; simp [hρσ.symm]
  · intro hσ; exact absurd (Finset.mem_univ σ) hσ

/-- Inner product `⟪Z_σ, Ẑ_τ⟫ = (-1) ^ #(σ \ τ) / √(2 ^ (n + 1))` in `bernoulliSubspace p hp n`. -/
theorem inner_bernoulliSubspaceBasis_dualChaosVec_eq_neg_one_pow
    (σ τ : ↥((Finset.Iic n).powerset)) :
    inner ℂ (bernoulliSubspaceBasis p hp n σ) (dualChaosVec p hp n τ) =
      (-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card /
        (Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ) := by
  rw [inner_bernoulliSubspaceBasis_dualChaosVec,
    prod_hypercubeSign_eq_neg_one_pow (σ : Finset ℕ) (τ : Finset ℕ), inv_mul_eq_div]

/-- Ambient `Lp` inner product `⟪Z_σ, Ẑ_τ⟫` in `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` as a product
of vertex signs. -/
theorem inner_bernoulliChaosLp_coe_dualChaosVec (σ τ : ↥((Finset.Iic n).powerset)) :
    inner ℂ (bernoulliChaosLp p hp (σ : Finset ℕ))
        (dualChaosVec p hp n τ : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
      ((Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ))⁻¹ *
        ∏ k ∈ (σ : Finset ℕ), (hypercubeSign (τ : Finset ℕ) k : ℂ) := by
  rw [← coe_bernoulliSubspaceBasis_apply p hp n σ]
  exact inner_bernoulliSubspaceBasis_dualChaosVec p hp n σ τ

/-- Ambient `Lp` inner product `⟪Z_σ, Ẑ_τ⟫ = (-1) ^ #(σ \ τ) / √(2 ^ (n + 1))`. -/
theorem inner_bernoulliChaosLp_coe_dualChaosVec_eq_neg_one_pow
    (σ τ : ↥((Finset.Iic n).powerset)) :
    inner ℂ (bernoulliChaosLp p hp (σ : Finset ℕ))
        (dualChaosVec p hp n τ : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
      (-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card /
        (Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ) := by
  rw [← coe_bernoulliSubspaceBasis_apply p hp n σ]
  exact inner_bernoulliSubspaceBasis_dualChaosVec_eq_neg_one_pow p hp n σ τ

/-- Any two signed shift factors `1 + ε_σ(j) • s_j` and `1 + ε_γ(k) • s_k` on
`bernoulliSubspace p hp n` commute. -/
theorem commute_one_add_bernoulliSubspaceShift
    (σ γ : ↥((Finset.Iic n).powerset)) (j k : Fin (n + 1)) :
    Commute
      (1 + (hypercubeSign (σ : Finset ℕ) j : ℂ) • bernoulliSubspaceShift p hp n j)
      (1 + (hypercubeSign (γ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k) := by
  have hshift : Commute (bernoulliSubspaceShift p hp n j) (bernoulliSubspaceShift p hp n k) :=
    bernoulliSubspaceShift_mul_comm p hp n j k
  exact (Commute.one_left _).add_left
    (((Commute.one_right _).add_right (hshift.smul_right _)).smul_left _)

/-- Pairwise commutativity of the signed shift family `k ↦ 1 + ε_σ(k) • s_k` over any subset of
`Fin (n + 1)`. -/
theorem pairwise_commute_one_add_bernoulliSubspaceShift
    (σ : ↥((Finset.Iic n).powerset)) (s : Set (Fin (n + 1))) :
    s.Pairwise (Commute on fun k : Fin (n + 1) ↦
      1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k) :=
  fun j _ k _ _ ↦ commute_one_add_bernoulliSubspaceShift p hp n σ σ j k

/-- The commuting shift-product operator
`A_σ = ∏ k : Fin (n + 1), (1 + ε_σ(k) • (∂_k^* + ∂_k))` on `bernoulliSubspace p hp n`, defined as
the order-independent finite product `Finset.noncommProd` over `Finset.univ`. -/
def vertexShiftProd (σ : ↥((Finset.Iic n).powerset)) :
    ↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n) :=
  Finset.univ.noncommProd
    (fun k : Fin (n + 1) ↦
      1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k)
    (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _)

/-- Definitional expansion of `vertexShiftProd`. -/
theorem vertexShiftProd_def (σ : ↥((Finset.Iic n).powerset)) :
    vertexShiftProd p hp n σ =
      Finset.univ.noncommProd
        (fun k : Fin (n + 1) ↦
          1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k)
        (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _) := by
  rfl

/-- `vertexShiftProd p hp n σ` coincides with the sequential product over `0, 1, ..., n` along
`List.finRange (n + 1)`. -/
theorem vertexShiftProd_eq_list_prod (σ : ↥((Finset.Iic n).powerset)) :
    vertexShiftProd p hp n σ =
      ((List.finRange (n + 1)).map fun k : Fin (n + 1) ↦
        1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k).prod := by
  have huniv : (List.finRange (n + 1)).toFinset = (Finset.univ : Finset (Fin (n + 1))) := by
    ext k; simp
  rw [vertexShiftProd_def, ← Finset.noncommProd_toFinset (List.finRange (n + 1)) _
    (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _) (List.nodup_finRange (n + 1))]
  exact Finset.noncommProd_congr huniv.symm (fun _ _ ↦ rfl) _

private lemma isSelfAdjoint_noncommProd_shift (σ : ↥((Finset.Iic n).powerset))
    (s : Finset (Fin (n + 1))) :
    IsSelfAdjoint
      (s.noncommProd
        (fun k : Fin (n + 1) ↦
          1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k)
        (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.noncommProd_empty]
      exact IsSelfAdjoint.one _
  | insert k s hk ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk]
      have hfk : IsSelfAdjoint
          (1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k) := by
        rw [IsSelfAdjoint, star_add, star_one, star_smul, star_bernoulliSubspaceShift]
        simp
      have hcomm : Commute
          (1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k)
          (s.noncommProd
            (fun j : Fin (n + 1) ↦
              1 + (hypercubeSign (σ : Finset ℕ) j : ℂ) • bernoulliSubspaceShift p hp n j)
            (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _)) :=
        Finset.noncommProd_commute _ _
          (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _) _ fun j _ ↦
            commute_one_add_bernoulliSubspaceShift p hp n σ σ k j
      rw [IsSelfAdjoint, star_mul, ih.star_eq, hfk.star_eq, hcomm.eq.symm]

/-- Every operator `vertexShiftProd p hp n σ` is self-adjoint on `bernoulliSubspace p hp n`. -/
theorem isSelfAdjoint_vertexShiftProd (σ : ↥((Finset.Iic n).powerset)) :
    IsSelfAdjoint (vertexShiftProd p hp n σ) :=
  isSelfAdjoint_noncommProd_shift p hp n σ Finset.univ

/-- `vertexShiftProd p hp n σ` is self-adjoint under `star`. -/
@[simp, grind =]
theorem star_vertexShiftProd (σ : ↥((Finset.Iic n).powerset)) :
    star (vertexShiftProd p hp n σ) = vertexShiftProd p hp n σ :=
  isSelfAdjoint_vertexShiftProd p hp n σ

private lemma pairwise_commute_bernoulliSubspaceShift_subset (s : Set (Fin (n + 1))) :
    s.Pairwise (Commute on fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k) :=
  fun j _ k _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n j k

private lemma coe_bernoulliSubspace_noncommProd_shift (s : Finset (Fin (n + 1))) :
    (((s.noncommProd (fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k)
          (pairwise_commute_bernoulliSubspaceShift_subset p hp n _)
          (bernoulliSubspaceBasis p hp n ⟨∅, Finset.empty_mem_powerset _⟩) :
          ↥(bernoulliSubspace p hp n)) :
        Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
      bernoulliChaosLp p hp (s.map ⟨Fin.val, Fin.val_injective⟩)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have hk_notMem : (k : ℕ) ∉ s.map ⟨Fin.val, Fin.val_injective⟩ := by simpa using hk
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, mul_apply_eq_comp,
        coe_bernoulliSubspaceShift_apply, ih, bernoulliShift_bernoulliChaosLp,
        Finset.map_insert, Function.Embedding.coeFn_mk]
      congr 1
      ext m
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hmk : m = (k : ℕ)
      · subst hmk
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr ⟨rfl, hk_notMem⟩⟩
      · tauto

private lemma noncommProd_one_add_shift_eq_sum (σ : ↥((Finset.Iic n).powerset))
    (s : Finset (Fin (n + 1))) :
    s.noncommProd
        (fun k : Fin (n + 1) ↦
          1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k)
        (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _) =
      ∑ ρ ∈ s.powerset,
        (∏ k ∈ ρ, (hypercubeSign (σ : Finset ℕ) k : ℂ)) •
          ρ.noncommProd (fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k)
            (pairwise_commute_bernoulliSubspaceShift_subset p hp n _) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, ih, add_mul, one_mul, Finset.mul_sum,
        Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ ↦ by
          obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hτ₂
          exact hk (Finset.mem_powerset.mp hτ₁ (Finset.mem_insert_self _ _)))]
      congr 1
      rw [Finset.sum_image fun ρ₁ hρ₁ ρ₂ hρ₂ hEq ↦ by
        have hnot₁ : k ∉ ρ₁ := fun h ↦ hk (Finset.mem_powerset.mp hρ₁ h)
        have hnot₂ : k ∉ ρ₂ := fun h ↦ hk (Finset.mem_powerset.mp hρ₂ h)
        exact (Finset.erase_insert hnot₁).symm.trans
          ((congrArg (Finset.erase · k) hEq).trans (Finset.erase_insert hnot₂))]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hkρ : k ∉ ρ := fun h ↦ hk (Finset.mem_powerset.mp hρ h)
      rw [smul_mul_smul_comm]
      rw [Finset.prod_insert hkρ, Finset.noncommProd_insert_of_notMem _ _ _ _ hkρ]

private noncomputable def powersetFinEquiv (n : ℕ) :
    ↥(Finset.univ : Finset (Fin (n + 1))).powerset ≃ ↥((Finset.Iic n).powerset) where
  toFun ρ :=
    ⟨ρ.1.map ⟨Fin.val, Fin.val_injective⟩,
      Finset.mem_powerset.mpr fun m hm ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hm
        exact Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)⟩
  invFun τ :=
    ⟨(Finset.univ : Finset (Fin (n + 1))).filter fun k ↦ (k : ℕ) ∈ (τ : Finset ℕ),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv ρ := by
    apply Subtype.ext
    ext k
    simp
  right_inv τ := by
    apply Subtype.ext
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ?_⟩
    have hm_le : m ≤ n := Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 hm)
    exact ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, hm, rfl⟩

private lemma noncommProd_map_eq {α β γ : Type*} [Monoid γ]
    (s : Finset α) (e : α ↪ β) (f : β → γ)
    (comm : (s.map e : Set β).Pairwise (Commute on f))
    (comm' : (s : Set α).Pairwise (Commute on (f ∘ e))) :
    (s.map e).noncommProd f comm = s.noncommProd (f ∘ e) comm' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (Finset.map e ∅).noncommProd f comm = (∅ : Finset β).noncommProd f (by simp) :=
        Finset.noncommProd_congr (Finset.map_empty e) (fun _ _ ↦ rfl) _
      rw [h0, Finset.noncommProd_empty, Finset.noncommProd_empty]
  | insert a s ha ih =>
      have ha_map : e a ∉ s.map e := by simpa using ha
      have hcomm_ins : ((insert (e a) (s.map e) : Finset β) : Set β).Pairwise (Commute on f) := by
        simpa [Finset.map_insert] using comm
      have hcongr :
          ((insert a s).map e).noncommProd f comm =
            (insert (e a) (s.map e)).noncommProd f hcomm_ins :=
        Finset.noncommProd_congr (Finset.map_insert e a s) (fun _ _ ↦ rfl) _
      rw [hcongr, Finset.noncommProd_insert_of_notMem _ _ _ _ ha_map,
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      congr 1
      exact ih _ _

private lemma noncommProd_attach_eq (τ : ↥((Finset.Iic n).powerset)) :
    Finset.noncommProd ((τ : Finset ℕ).attach)
        (fun k ↦ bernoulliSubspaceShift p hp n
          ⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 k.2))⟩)
        (fun _ _ _ _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n _ _) =
      ((powersetFinEquiv n).symm τ).1.noncommProd
        (fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k)
        (pairwise_commute_bernoulliSubspaceShift_subset p hp n _) := by
  classical
  let f : ℕ → ↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n) :=
    fun m ↦ if h : m ≤ n then bernoulliSubspaceShift p hp n ⟨m, Nat.lt_succ_of_le h⟩ else 1
  have hcomm : ∀ a b : ℕ, Commute (f a) (f b) := fun a b ↦ by
    by_cases ha : a ≤ n <;> by_cases hb : b ≤ n
    · simp only [f, ha, hb, ↓reduceDIte]
      exact bernoulliSubspaceShift_mul_comm p hp n _ _
    · simp only [f, ha, hb, ↓reduceDIte]; exact Commute.one_right _
    · simp only [f, ha, hb, ↓reduceDIte]; exact Commute.one_left _
    · simp only [f, ha, hb, ↓reduceDIte]; exact Commute.one_left _
  have hL :
      Finset.noncommProd ((τ : Finset ℕ).attach)
          (fun k ↦ bernoulliSubspaceShift p hp n
            ⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 k.2))⟩)
          (fun _ _ _ _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n _ _) =
        (τ : Finset ℕ).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) := by
    have hmap :
        (τ : Finset ℕ).attach.map ⟨Subtype.val, Subtype.val_injective⟩ = (τ : Finset ℕ) :=
      Finset.attach_map_val
    calc
      Finset.noncommProd ((τ : Finset ℕ).attach)
          (fun k ↦ bernoulliSubspaceShift p hp n
            ⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 k.2))⟩)
          (fun _ _ _ _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n _ _)
        = (τ : Finset ℕ).attach.noncommProd
            (f ∘ (⟨Subtype.val, Subtype.val_injective⟩ : {x // x ∈ (τ : Finset ℕ)} ↪ ℕ))
            (fun _ _ _ _ _ ↦ hcomm _ _) := by
          refine Finset.noncommProd_congr rfl (fun k _ ↦ ?_) _
          have hk : (k : ℕ) ≤ n := Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 k.2)
          simp [f, hk]
      _ = ((τ : Finset ℕ).attach.map ⟨Subtype.val, Subtype.val_injective⟩).noncommProd f
            (fun _ _ _ _ _ ↦ hcomm _ _) :=
          (noncommProd_map_eq _ _ _ _ _).symm
      _ = (τ : Finset ℕ).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) :=
          Finset.noncommProd_congr hmap (fun _ _ ↦ rfl) _
  have hR :
      ((powersetFinEquiv n).symm τ).1.noncommProd
          (fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k)
          (pairwise_commute_bernoulliSubspaceShift_subset p hp n _) =
        (τ : Finset ℕ).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) := by
    have hmap :
        ((powersetFinEquiv n).symm τ).1.map ⟨Fin.val, Fin.val_injective⟩ = (τ : Finset ℕ) :=
      congrArg Subtype.val ((powersetFinEquiv n).apply_symm_apply τ)
    calc
      ((powersetFinEquiv n).symm τ).1.noncommProd
          (fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k)
          (pairwise_commute_bernoulliSubspaceShift_subset p hp n _)
        = ((powersetFinEquiv n).symm τ).1.noncommProd
            (f ∘ (⟨Fin.val, Fin.val_injective⟩ : Fin (n + 1) ↪ ℕ))
            (fun _ _ _ _ _ ↦ hcomm _ _) := by
          refine Finset.noncommProd_congr rfl (fun k _ ↦ ?_) _
          simp [f, Nat.le_of_lt_succ k.isLt]
      _ = (((powersetFinEquiv n).symm τ).1.map ⟨Fin.val, Fin.val_injective⟩).noncommProd f
            (fun _ _ _ _ _ ↦ hcomm _ _) :=
          (noncommProd_map_eq _ _ _ _ _).symm
      _ = (τ : Finset ℕ).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) :=
          Finset.noncommProd_congr hmap (fun _ _ ↦ rfl) _
  exact hL.trans hR.symm

/-- Combinatorial expansion
`A_σ = ∑ τ : ↥((Finset.Iic n).powerset), (∏ k ∈ τ, ε_σ(k)) • ∏ k ∈ τ, (∂_k^* + ∂_k)`
of `vertexShiftProd p hp n σ` on `bernoulliSubspace p hp n`. -/
theorem vertexShiftProd_eq_sum (σ : ↥((Finset.Iic n).powerset)) :
    vertexShiftProd p hp n σ =
      ∑ τ : ↥((Finset.Iic n).powerset),
        (∏ k ∈ (τ : Finset ℕ), (hypercubeSign (σ : Finset ℕ) k : ℂ)) •
          Finset.noncommProd ((τ : Finset ℕ).attach)
            (fun k ↦ bernoulliSubspaceShift p hp n
              ⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 k.2))⟩)
            (fun _ _ _ _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n _ _) := by
  classical
  rw [vertexShiftProd_def, noncommProd_one_add_shift_eq_sum]
  rw [← Finset.sum_coe_sort (Finset.univ : Finset (Fin (n + 1))).powerset]
  refine Fintype.sum_equiv (powersetFinEquiv n) _ _ fun ρ ↦ ?_
  have hprod_sign :
      (∏ k ∈ ρ.1, (hypercubeSign (σ : Finset ℕ) k : ℂ)) =
        ∏ k ∈ (powersetFinEquiv n ρ : Finset ℕ), (hypercubeSign (σ : Finset ℕ) k : ℂ) := by
    change _ = ∏ k ∈ ρ.1.map ⟨Fin.val, Fin.val_injective⟩,
        (hypercubeSign (σ : Finset ℕ) k : ℂ)
    rw [Finset.prod_map]
    rfl
  have hprod_op :
      ρ.1.noncommProd (fun k : Fin (n + 1) ↦ bernoulliSubspaceShift p hp n k)
          (pairwise_commute_bernoulliSubspaceShift_subset p hp n _) =
        Finset.noncommProd ((powersetFinEquiv n ρ : Finset ℕ).attach)
          (fun k ↦ bernoulliSubspaceShift p hp n
            ⟨(k : ℕ), Nat.lt_succ_of_le
              (Finset.mem_Iic.mp (Finset.mem_powerset.mp (powersetFinEquiv n ρ).2 k.2))⟩)
          (fun _ _ _ _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n _ _) := by
    rw [noncommProd_attach_eq p hp n (powersetFinEquiv n ρ),
      (powersetFinEquiv n).symm_apply_apply ρ]
  rw [hprod_sign, hprod_op]

/-- Applying the product of shift operators over `τ ⊆ {0, …, n}` to the vacuum basis vector `Z_∅`
produces `Z_τ`. -/
theorem prod_bernoulliSubspaceShift_empty (τ : ↥((Finset.Iic n).powerset)) :
    Finset.noncommProd ((τ : Finset ℕ).attach)
        (fun k ↦ bernoulliSubspaceShift p hp n
          ⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_powerset.mp τ.2 k.2))⟩)
        (fun _ _ _ _ _ ↦ bernoulliSubspaceShift_mul_comm p hp n _ _)
        (bernoulliSubspaceBasis p hp n ⟨∅, Finset.empty_mem_powerset _⟩) =
      bernoulliSubspaceBasis p hp n τ := by
  rw [noncommProd_attach_eq]
  apply Subtype.ext
  rw [coe_bernoulliSubspace_noncommProd_shift, coe_bernoulliSubspaceBasis_apply]
  congr 1
  exact congrArg Subtype.val ((powersetFinEquiv n).apply_symm_apply τ)

/-- Vacuum generation formula `Ẑ_σ = (√(2 ^ (n + 1)))⁻¹ • A_σ Z_∅` expressing each dual
Walsh–Hadamard vector via `vertexShiftProd p hp n σ` applied to the empty-set chaos basis
vector. -/
theorem dualChaosVec_eq_vertexShiftProd_empty (σ : ↥((Finset.Iic n).powerset)) :
    dualChaosVec p hp n σ =
      ((Real.sqrt (2 ^ (n + 1) : ℝ) : ℂ))⁻¹ •
        vertexShiftProd p hp n σ
          (bernoulliSubspaceBasis p hp n ⟨∅, Finset.empty_mem_powerset _⟩) := by
  rw [dualChaosVec_def, vertexShiftProd_eq_sum, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [smul_apply, prod_bernoulliSubspaceShift_empty]

/-- Shift absorption identity `(∂_k^* + ∂_k) A_σ = ε_σ(k) • A_σ` on `bernoulliSubspace p hp n`. -/
theorem bernoulliSubspaceShift_mul_vertexShiftProd
    (k : Fin (n + 1)) (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceShift p hp n k * vertexShiftProd p hp n σ =
      (hypercubeSign (σ : Finset ℕ) k : ℂ) • vertexShiftProd p hp n σ := by
  have hfactor :
      bernoulliSubspaceShift p hp n k *
          (1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k) =
        (hypercubeSign (σ : Finset ℕ) k : ℂ) •
          (1 + (hypercubeSign (σ : Finset ℕ) k : ℂ) • bernoulliSubspaceShift p hp n k) := by
    rw [mul_add, mul_one, mul_smul_comm, bernoulliSubspaceShift_mul_self, smul_add, smul_smul,
      ← sq, hypercubeSign_cast_sq, one_smul, add_comm]
  rw [vertexShiftProd_def,
    ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ k) _
      (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _)
      (pairwise_commute_one_add_bernoulliSubspaceShift p hp n σ _),
    ← mul_assoc, hfactor, smul_mul_assoc]

/-- Right shift absorption identity `A_σ (∂_k^* + ∂_k) = ε_σ(k) • A_σ` on
`bernoulliSubspace p hp n`. -/
theorem vertexShiftProd_mul_bernoulliSubspaceShift
    (k : Fin (n + 1)) (σ : ↥((Finset.Iic n).powerset)) :
    vertexShiftProd p hp n σ * bernoulliSubspaceShift p hp n k =
      (hypercubeSign (σ : Finset ℕ) k : ℂ) • vertexShiftProd p hp n σ := by
  calc
    vertexShiftProd p hp n σ * bernoulliSubspaceShift p hp n k
      = star (bernoulliSubspaceShift p hp n k * vertexShiftProd p hp n σ) := by
          rw [star_mul, star_vertexShiftProd, star_bernoulliSubspaceShift]
    _ = star ((hypercubeSign (σ : Finset ℕ) k : ℂ) • vertexShiftProd p hp n σ) := by
          rw [bernoulliSubspaceShift_mul_vertexShiftProd]
    _ = (hypercubeSign (σ : Finset ℕ) k : ℂ) • vertexShiftProd p hp n σ := by
          rw [star_smul, star_vertexShiftProd]; simp

/-- Distinct vertices `σ ≠ γ` in `(Finset.Iic n).powerset` have mutually annihilating shift-product
operators `A_σ * A_γ = 0`. -/
theorem vertexShiftProd_mul_eq_zero_of_ne
    {σ γ : ↥((Finset.Iic n).powerset)} (hne : σ ≠ γ) :
    vertexShiftProd p hp n σ * vertexShiftProd p hp n γ = 0 := by
  classical
  have hsymm_nonempty : (symmDiff (σ : Finset ℕ) (γ : Finset ℕ)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    refine hne (Subtype.ext (Finset.ext fun x ↦ ?_))
    have hx := Finset.ext_iff.mp hEmpty x
    simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hx
    tauto
  obtain ⟨m, hm⟩ := hsymm_nonempty
  have hm_le : m ≤ n := Finset.mem_Iic.mp <|
    (Finset.symmDiff_subset_union.trans
      (Finset.union_subset (Finset.mem_powerset.mp σ.2) (Finset.mem_powerset.mp γ.2))) hm
  let k : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
  have hsign_ne : (hypercubeSign (σ : Finset ℕ) k : ℂ) ≠ (hypercubeSign (γ : Finset ℕ) k : ℂ) := by
    have hm' : (k : ℕ) ∈ symmDiff (σ : Finset ℕ) (γ : Finset ℕ) := hm
    rcases Finset.mem_symmDiff.mp hm' with ⟨hkσ, hkγ⟩ | ⟨hkγ, hkσ⟩ <;> simp [hkσ, hkγ] <;> norm_num
  have hEq :
      (hypercubeSign (σ : Finset ℕ) k : ℂ) •
          (vertexShiftProd p hp n σ * vertexShiftProd p hp n γ) =
        (hypercubeSign (γ : Finset ℕ) k : ℂ) •
          (vertexShiftProd p hp n σ * vertexShiftProd p hp n γ) := by
    calc
      (hypercubeSign (σ : Finset ℕ) k : ℂ) •
          (vertexShiftProd p hp n σ * vertexShiftProd p hp n γ)
        = (vertexShiftProd p hp n σ * bernoulliSubspaceShift p hp n k) *
            vertexShiftProd p hp n γ := by
              rw [vertexShiftProd_mul_bernoulliSubspaceShift, smul_mul_assoc]
      _ = vertexShiftProd p hp n σ *
            (bernoulliSubspaceShift p hp n k * vertexShiftProd p hp n γ) := mul_assoc _ _ _
      _ = (hypercubeSign (γ : Finset ℕ) k : ℂ) •
            (vertexShiftProd p hp n σ * vertexShiftProd p hp n γ) := by
              rw [bernoulliSubspaceShift_mul_vertexShiftProd, mul_smul_comm]
  have hsub_zero :
      ((hypercubeSign (σ : Finset ℕ) k : ℂ) - (hypercubeSign (γ : Finset ℕ) k : ℂ)) •
        (vertexShiftProd p hp n σ * vertexShiftProd p hp n γ) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact hEq
  exact (smul_eq_zero.mp hsub_zero).resolve_left (sub_ne_zero.mpr hsign_ne)

end DualChaosAndShiftProd

/-! ### Dual Walsh–Hadamard orthonormal eigenbasis and common shift fixed point -/

section DualChaosBasis

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)

/-- The dual Walsh–Hadamard family `dualChaosVec p hp n` is orthonormal in
`bernoulliSubspace p hp n`. -/
theorem orthonormal_dualChaosVec : Orthonormal ℂ (dualChaosVec p hp n) := by
  classical
  rw [orthonormal_iff_ite]
  intro σ γ
  by_cases hσγ : σ = γ
  · subst hσγ
    simp only [↓reduceIte]
    have hpos : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
    have hnorm_sq : ‖dualChaosVec p hp n σ‖ ^ 2 = 1 := by
      rw [← (bernoulliSubspaceBasis p hp n).sum_sq_norm_inner_right (dualChaosVec p hp n σ)]
      have hterm : ∀ τ : ↥((Finset.Iic n).powerset),
          ‖inner ℂ (bernoulliSubspaceBasis p hp n τ) (dualChaosVec p hp n σ)‖ ^ 2 =
            ((2 ^ (n + 1) : ℝ))⁻¹ := fun τ ↦ by
        rw [inner_bernoulliSubspaceBasis_dualChaosVec_eq_neg_one_pow, norm_div, norm_pow,
          norm_neg, norm_one, one_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          div_pow, one_pow, Real.sq_sqrt hpos.le, one_div]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powerset,
        Nat.card_Iic, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ hpos.ne'
    have hnorm : ‖dualChaosVec p hp n σ‖ = 1 := by
      nlinarith [norm_nonneg (dualChaosVec p hp n σ)]
    rw [inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow]
  · simp only [hσγ, ↓reduceIte]
    rw [dualChaosVec_eq_vertexShiftProd_empty p hp n σ,
      dualChaosVec_eq_vertexShiftProd_empty p hp n γ, inner_smul_left, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_vertexShiftProd, ← mul_apply_eq_comp,
      vertexShiftProd_mul_eq_zero_of_ne p hp n hσγ, zero_apply, inner_zero_right, mul_zero,
      mul_zero]

/-- Every dual Walsh–Hadamard vector `dualChaosVec p hp n σ` has unit norm in
`bernoulliSubspace p hp n`. -/
theorem norm_dualChaosVec (σ : ↥((Finset.Iic n).powerset)) : ‖dualChaosVec p hp n σ‖ = 1 :=
  (orthonormal_dualChaosVec p hp n).1 σ

/-- Every dual Walsh–Hadamard vector has unit norm in the ambient space `Lp ℂ 2`. -/
@[simp]
theorem norm_coe_dualChaosVec (σ : ↥((Finset.Iic n).powerset)) :
    ‖(dualChaosVec p hp n σ : Lp ℂ 2 (bernoulliNoiseMeasure p hp))‖ = 1 :=
  norm_dualChaosVec p hp n σ

/-- The dual Walsh–Hadamard `OrthonormalBasis` of `bernoulliSubspace p hp n` indexed by
`↥((Finset.Iic n).powerset)`. -/
def dualChaosBasis :
    OrthonormalBasis ↥((Finset.Iic n).powerset) ℂ ↥(bernoulliSubspace p hp n) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_dualChaosVec p hp n)
    (by rw [Fintype.card_coe, Finset.card_powerset, Nat.card_Iic,
      finrank_bernoulliSubspace])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_dualChaosVec p hp n)

/-- Definitional expansion of `dualChaosBasis`. -/
theorem dualChaosBasis_def :
    dualChaosBasis p hp n =
      (basisOfOrthonormalOfCardEqFinrank (orthonormal_dualChaosVec p hp n)
        (by rw [Fintype.card_coe, Finset.card_powerset, Nat.card_Iic,
          finrank_bernoulliSubspace])).toOrthonormalBasis
        (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_dualChaosVec p hp n) := by
  rfl

/-- Applying `dualChaosBasis p hp n` to `σ` returns `dualChaosVec p hp n σ`. -/
@[simp, grind =]
theorem dualChaosBasis_apply (σ : ↥((Finset.Iic n).powerset)) :
    dualChaosBasis p hp n σ = dualChaosVec p hp n σ := by
  rw [dualChaosBasis_def]
  exact congrFun ((Module.Basis.coe_toOrthonormalBasis _ _).trans
    (coe_basisOfOrthonormalOfCardEqFinrank _ _)) σ

/-- Each dual Walsh–Hadamard vector `dualChaosVec p hp n σ` is a joint eigenvector of all
restricted shift operators `bernoulliSubspaceShift p hp n k` with eigenvalue
`(hypercubeSign (σ : Finset ℕ) k : ℂ)`. -/
@[simp, grind =]
theorem bernoulliSubspaceShift_dualChaosVec
    (k : Fin (n + 1)) (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceShift p hp n k (dualChaosVec p hp n σ) =
      (hypercubeSign (σ : Finset ℕ) k : ℂ) • dualChaosVec p hp n σ := by
  rw [dualChaosVec_eq_vertexShiftProd_empty, map_smul, ← mul_apply_eq_comp,
    bernoulliSubspaceShift_mul_vertexShiftProd, smul_apply, smul_comm]

/-- Ambient `Lp` shift eigenrelation `(∂_k^* + ∂_k) Ẑ_σ = ε_σ(k) • Ẑ_σ` for `k ∈ Finset.Iic n`. -/
theorem bernoulliShift_coe_dualChaosVec
    {k : ℕ} (hk : k ∈ Finset.Iic n) (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliShift p hp k (dualChaosVec p hp n σ : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
      (hypercubeSign (σ : Finset ℕ) k : ℂ) •
        (dualChaosVec p hp n σ : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) := by
  let k' : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le (Finset.mem_Iic.mp hk)⟩
  change bernoulliShift p hp (k' : ℕ)
      (dualChaosVec p hp n σ : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
    (hypercubeSign (σ : Finset ℕ) (k' : ℕ) : ℂ) •
      (dualChaosVec p hp n σ : Lp ℂ 2 (bernoulliNoiseMeasure p hp))
  rw [← coe_bernoulliSubspaceShift_apply, bernoulliSubspaceShift_dualChaosVec, SetLike.val_smul]

/-- The common unit fixed point `ξ^⋆ = Ẑ_{Finset.Iic n}` of the finite-horizon shift operators
`bernoulliSubspaceShift p hp n k` on `bernoulliSubspace p hp n`. -/
def shiftFixedPoint : ↥(bernoulliSubspace p hp n) :=
  dualChaosVec p hp n ⟨Finset.Iic n, Finset.mem_powerset_self _⟩

/-- Definitional expansion of `shiftFixedPoint`. -/
theorem shiftFixedPoint_def :
    shiftFixedPoint p hp n = dualChaosVec p hp n ⟨Finset.Iic n, Finset.mem_powerset_self _⟩ := by
  rfl

/-- `shiftFixedPoint p hp n` lies on the unit sphere of `bernoulliSubspace p hp n`. -/
theorem norm_shiftFixedPoint : ‖shiftFixedPoint p hp n‖ = 1 := by
  rw [shiftFixedPoint_def, norm_dualChaosVec]

/-- `shiftFixedPoint p hp n` has unit norm in `Lp ℂ 2`. -/
@[simp]
theorem norm_coe_shiftFixedPoint :
    ‖(shiftFixedPoint p hp n : Lp ℂ 2 (bernoulliNoiseMeasure p hp))‖ = 1 :=
  norm_shiftFixedPoint p hp n

/-- Every restricted shift operator `bernoulliSubspaceShift p hp n k` fixes
`shiftFixedPoint p hp n`. -/
@[simp, grind =]
theorem bernoulliSubspaceShift_shiftFixedPoint (k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n k (shiftFixedPoint p hp n) = shiftFixedPoint p hp n := by
  rw [shiftFixedPoint_def, bernoulliSubspaceShift_dualChaosVec,
    hypercubeSign_Iic n k (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)), Int.cast_one, one_smul]

/-- Every ambient shift operator `bernoulliShift p hp k` with `k ∈ Finset.Iic n` fixes
`(shiftFixedPoint p hp n : Lp ℂ 2 (bernoulliNoiseMeasure p hp))`. -/
theorem bernoulliShift_coe_shiftFixedPoint {k : ℕ} (hk : k ∈ Finset.Iic n) :
    bernoulliShift p hp k (shiftFixedPoint p hp n : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
      (shiftFixedPoint p hp n : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) := by
  rw [shiftFixedPoint_def, bernoulliShift_coe_dualChaosVec p hp n hk,
    hypercubeSign_Iic n k hk, Int.cast_one, one_smul]

end DualChaosBasis

/-! ### Coin-space components, evolution diagonalization, and probability formula -/

section ProbabilityFormula

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Squared norm of a linear combination `∑ γ, Ẑ_γ ⊗ v_γ` of orthogonal dual-chaos pure tensors. -/
theorem norm_sum_dualChaosVec_tmul_sq (v : ↥((Finset.Iic n).powerset) → K) :
    ‖∑ γ : ↥((Finset.Iic n).powerset), dualChaosVec p hp n γ ⊗ₜ[ℂ] v γ‖ ^ 2 =
      ∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  have hsum :
      (∑ γ₁ : ↥((Finset.Iic n).powerset),
        inner ℂ (dualChaosVec p hp n γ₁ ⊗ₜ[ℂ] v γ₁)
          (∑ γ₂ : ↥((Finset.Iic n).powerset), dualChaosVec p hp n γ₂ ⊗ₜ[ℂ] v γ₂)) =
        ∑ γ : ↥((Finset.Iic n).powerset), inner ℂ (v γ) (v γ) := by
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [inner_sum]
    refine (Finset.sum_eq_single γ₁ (fun γ₂ _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ γ₁) h)).trans ?_
    · rw [TensorProduct.inner_tmul, (orthonormal_dualChaosVec p hp n).2 hne.symm, zero_mul]
    · rw [TensorProduct.inner_tmul, ← dualChaosBasis_apply, OrthonormalBasis.inner_eq_ite]
      simp
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v γ)

/-- The coin-space component `u_σ = ∑ j, ⟪Ẑ_σ ⊗ e_j, Φ⟫ • e_j` of a state
`Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K` at vertex `σ : ↥((Finset.Iic n).powerset)`. -/
def coinComponent {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (σ : ↥((Finset.Iic n).powerset)) : K :=
  ∑ j : ι, inner ℂ (dualChaosVec p hp n σ ⊗ₜ[ℂ] e j) Φ • e j

/-- Definitional expansion of `coinComponent`. -/
theorem coinComponent_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (σ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e Φ σ = ∑ j : ι, inner ℂ (dualChaosVec p hp n σ ⊗ₜ[ℂ] e j) Φ • e j := by
  rfl

/-- The coin-space component of `0` vanishes. -/
@[simp]
theorem coinComponent_zero {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (σ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e 0 σ = 0 := by
  simp [coinComponent_def]

/-- Additivity of `coinComponent` in the state argument. -/
@[simp, grind =]
theorem coinComponent_add {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₁ Φ₂ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (σ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e (Φ₁ + Φ₂) σ =
      coinComponent p hp n e Φ₁ σ + coinComponent p hp n e Φ₂ σ := by
  simp_rw [coinComponent_def, inner_add_right, add_smul, Finset.sum_add_distrib]

/-- Scalar linearity of `coinComponent` in the state argument. -/
@[simp, grind =]
theorem coinComponent_smul {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (c : ℂ) (Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (σ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e (c • Φ) σ = c • coinComponent p hp n e Φ σ := by
  simp_rw [coinComponent_def, inner_smul_right, mul_smul, Finset.smul_sum]

/-- Finite-sum linearity of `coinComponent` in the tensor state argument. -/
theorem coinComponent_sum {ι α : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (s : Finset α) (f : α → ↥(bernoulliSubspace p hp n) ⊗[ℂ] K)
    (σ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e (∑ a ∈ s, f a) σ = ∑ a ∈ s, coinComponent p hp n e (f a) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coinComponent_add, ih, Finset.sum_insert ha]

/-- Expansion `Φ = ∑ σ, Ẑ_σ ⊗ u_σ` of any state `Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K` in
terms of its coin-space components `coinComponent p hp n e Φ σ`. -/
theorem sum_dualChaosVec_tmul_coinComponent
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) :
    (∑ σ : ↥((Finset.Iic n).powerset),
      dualChaosVec p hp n σ ⊗ₜ[ℂ] coinComponent p hp n e Φ σ) = Φ := by
  conv_rhs => rw [← ((dualChaosBasis p hp n).tensorProduct e).sum_repr' Φ]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [coinComponent_def, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [OrthonormalBasis.tensorProduct_apply, dualChaosBasis_apply, TensorProduct.tmul_smul]

/-- Parseval identity `∑ σ, ‖u_σ‖^2 = ‖Φ‖^2` for the coin-space components of `Φ`. -/
theorem sum_norm_sq_coinComponent
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) :
    (∑ σ : ↥((Finset.Iic n).powerset), ‖coinComponent p hp n e Φ σ‖ ^ 2) = ‖Φ‖ ^ 2 := by
  rw [← norm_sum_dualChaosVec_tmul_sq p hp n, sum_dualChaosVec_tmul_coinComponent]

/-- Coin-space component of a pure dual-chaos tensor `Ẑ_γ ⊗ u`. -/
@[simp, grind =]
theorem coinComponent_dualChaosVec_tmul
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (γ τ : ↥((Finset.Iic n).powerset)) (u : K) :
    coinComponent p hp n e (dualChaosVec p hp n γ ⊗ₜ[ℂ] u) τ = if τ = γ then u else 0 := by
  rw [coinComponent_def]
  simp_rw [TensorProduct.inner_tmul, ← dualChaosBasis_apply, OrthonormalBasis.inner_eq_ite]
  by_cases hτγ : τ = γ
  · subst hτγ; simp only [↓reduceIte, one_mul]; exact e.sum_repr' u
  · simp [hτγ]

/-- Extracting the `τ`-th coin-space component from `∑ γ, Ẑ_γ ⊗ v_γ` recovers `v τ`. -/
theorem coinComponent_sum_dualChaosVec_tmul
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (v : ↥((Finset.Iic n).powerset) → K) (τ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e
      (∑ γ : ↥((Finset.Iic n).powerset), dualChaosVec p hp n γ ⊗ₜ[ℂ] v γ) τ = v τ := by
  rw [coinComponent_sum]; simp

/-- `coinComponent p hp n e Φ σ` is independent of the choice of finite orthonormal basis `e` of
the coin space `K`. -/
theorem coinComponent_eq_of_orthonormalBasis
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℂ K) (e' : OrthonormalBasis ι' ℂ K)
    (Φ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (σ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e Φ σ = coinComponent p hp n e' Φ σ := by
  conv_lhs => rw [← sum_dualChaosVec_tmul_coinComponent p hp n e' Φ]
  exact coinComponent_sum_dualChaosVec_tmul p hp n e (coinComponent p hp n e' Φ) σ

/-- Action of `quantumWalkEvolution p hp n C` on a pure dual-chaos tensor `Ẑ_τ ⊗ u`: the position
factor `Ẑ_τ` is preserved while the coin factor transforms by `weightedCoinSum C τ`. -/
theorem quantumWalkEvolution_dualChaosVec_tmul
    (C : Fin (n + 1) → K →L[ℂ] K) (τ : ↥((Finset.Iic n).powerset)) (u : K) :
    quantumWalkEvolution p hp n C (dualChaosVec p hp n τ ⊗ₜ[ℂ] u) =
      dualChaosVec p hp n τ ⊗ₜ[ℂ] weightedCoinSum C (τ : Finset ℕ) u := by
  rw [quantumWalkEvolution_tmul, weightedCoinSum_apply, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernoulliSubspaceShift_dualChaosVec, TensorProduct.smul_tmul]

/-- Time-`t` evolution of a pure dual-chaos tensor `Ẑ_τ ⊗ u` under `quantumWalkState`. -/
@[simp, grind =]
theorem quantumWalkState_dualChaosVec_tmul
    (C : Fin (n + 1) → K →L[ℂ] K) (τ : ↥((Finset.Iic n).powerset)) (u : K) (t : ℕ) :
    quantumWalkState p hp n C (dualChaosVec p hp n τ ⊗ₜ[ℂ] u) t =
      dualChaosVec p hp n τ ⊗ₜ[ℂ] ((weightedCoinSum C (τ : Finset ℕ)) ^ t) u := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [quantumWalkState_succ, ih, quantumWalkEvolution_dualChaosVec_tmul, pow_succ',
        mul_apply_eq_comp]

/-- Explicit closed-form representation of the time-`t` position distribution
`P_t(σ | Φ₀) = (1 / 2 ^ (n + 1)) * ‖∑ τ, (-1) ^ #(σ \ τ) • (U_τ^(C)) ^ t u_τ‖ ^ 2` in terms of
the vertex-weighted coin sums `weightedCoinSum` and initial coin components `coinComponent`. -/
theorem walkPositionProb_eq_norm_sq
    (C : Fin (n + 1) → K →L[ℂ] K) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProb p hp n C e Φ₀ t σ =
      (1 / (2 ^ (n + 1) : ℝ)) *
        ‖∑ τ : ↥((Finset.Iic n).powerset),
          (-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card •
            (((weightedCoinSum C (τ : Finset ℕ)) ^ t)
              (coinComponent p hp n e Φ₀ τ))‖ ^ 2 := by
  have hstate :
      quantumWalkState p hp n C Φ₀ t =
        ∑ τ : ↥((Finset.Iic n).powerset),
          dualChaosVec p hp n τ ⊗ₜ[ℂ]
            (((weightedCoinSum C (τ : Finset ℕ)) ^ t) (coinComponent p hp n e Φ₀ τ)) := by
    conv_lhs => rw [quantumWalkState_def, ← sum_dualChaosVec_tmul_coinComponent p hp n e Φ₀]
    rw [map_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [← quantumWalkState_def]
      exact quantumWalkState_dualChaosVec_tmul p hp n C τ (coinComponent p hp n e Φ₀ τ) t
  rw [walkPositionProb_def, hstate]
  have hterm : ∀ j : ι,
      inner ℂ (bernoulliSubspaceBasis p hp n σ ⊗ₜ[ℂ] e j)
          (∑ τ : ↥((Finset.Iic n).powerset),
            dualChaosVec p hp n τ ⊗ₜ[ℂ]
              (((weightedCoinSum C (τ : Finset ℕ)) ^ t) (coinComponent p hp n e Φ₀ τ))) =
        inner ℂ (e j)
          (∑ τ : ↥((Finset.Iic n).powerset),
            inner ℂ (bernoulliSubspaceBasis p hp n σ) (dualChaosVec p hp n τ) •
              (((weightedCoinSum C (τ : Finset ℕ)) ^ t) (coinComponent p hp n e Φ₀ τ))) :=
    fun j ↦ by
      rw [inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [TensorProduct.inner_tmul, inner_smul_right]
  simp_rw [hterm]
  rw [e.sum_sq_norm_inner_right]
  simp_rw [inner_bernoulliSubspaceBasis_dualChaosVec_eq_neg_one_pow, div_eq_inv_mul, mul_smul]
  rw [← Finset.smul_sum, norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)), mul_one]

/-- `walkPositionProb` is intrinsic to the coin Hilbert space `K`: any two finite orthonormal bases
`e` and `e'` of `K` yield the exact same vertex probability distribution. -/
theorem walkPositionProb_eq_of_orthonormalBasis
    (C : Fin (n + 1) → K →L[ℂ] K) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℂ K) (e' : OrthonormalBasis ι' ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProb p hp n C e Φ₀ t σ = walkPositionProb p hp n C e' Φ₀ t σ := by
  rw [walkPositionProb_eq_norm_sq p hp n C e, walkPositionProb_eq_norm_sq p hp n C e']
  simp_rw [coinComponent_eq_of_orthonormalBasis p hp n e e']

/-- Position probability of a pure dual-chaos initial state `Ẑ_γ ⊗ u` at time `t : ℕ`. -/
theorem walkPositionProb_dualChaosVec_tmul
    (C : Fin (n + 1) → K →L[ℂ] K) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (γ : ↥((Finset.Iic n).powerset)) (u : K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProb p hp n C e (dualChaosVec p hp n γ ⊗ₜ[ℂ] u) t σ =
      (1 / (2 ^ (n + 1) : ℝ)) * ‖((weightedCoinSum C (γ : Finset ℕ)) ^ t) u‖ ^ 2 := by
  rw [walkPositionProb_eq_norm_sq]
  congr 1
  have hsum :
      (∑ τ : ↥((Finset.Iic n).powerset),
        (-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card •
          (((weightedCoinSum C (τ : Finset ℕ)) ^ t)
            (coinComponent p hp n e (dualChaosVec p hp n γ ⊗ₜ[ℂ] u) τ))) =
        (-1 : ℂ) ^ ((σ : Finset ℕ) \ (γ : Finset ℕ)).card •
          (((weightedCoinSum C (γ : Finset ℕ)) ^ t) u) := by
    refine (Finset.sum_eq_single γ (fun τ _ hτγ ↦ ?_)
      (fun hγ ↦ absurd (Finset.mem_univ γ) hγ)).trans ?_
    · simp [hτγ]
    · simp
  rw [hsum, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- For a coin operator system `C` and any pure dual-chaos initial state `Ẑ_γ ⊗ u`, the position
probability at every vertex `σ` and every time `t` equals `(1 / 2 ^ (n + 1)) * ‖u‖ ^ 2`. -/
theorem walkPositionProb_dualChaosVec_tmul_of_isCoinOperatorSystem
    [CompleteSpace K] {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (γ : ↥((Finset.Iic n).powerset)) (u : K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProb p hp n C e (dualChaosVec p hp n γ ⊗ₜ[ℂ] u) t σ =
      (1 / (2 ^ (n + 1) : ℝ)) * ‖u‖ ^ 2 := by
  rw [walkPositionProb_dualChaosVec_tmul,
    ContinuousLinearMap.norm_map_of_mem_unitary
      (weightedCoinSum_pow_mem_unitary hC (γ : Finset ℕ) t) u]

end ProbabilityFormula

end Papers.arxiv_2211_07948

end
