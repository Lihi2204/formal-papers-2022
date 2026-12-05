module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, Jiandong Zhu, "A
   Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
   nonidentical Kuramoto oscillators", arXiv:2208.09995, https://arxiv.org/abs/2208.09995v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2208_09995.Defs

import Papers.arxiv_2208_09995.FreqSubspace

/-!
# Concrete Directed-Cycle Network and Simulation Matrix Families (`n = 3, 4, 5`)

Concrete five-oscillator directed-cycle coupling topology and natural-frequency matrix families in
dimensions $n = 3, 4, 5$ from Section 4 of Yushi Shi, Ting Li, and Jiandong Zhu, *A Necessary and
Sufficient Condition for Complete phase synchronization of high-dimensional nonidentical Kuramoto
oscillators* (`arXiv:2208.09995v1`), formalized under standard Lean axioms:

1. **Five-oscillator directed cycle**: adjacency matrix
   `Papers.arxiv_2208_09995.directedCycle5`, entrywise nonnegativity, strong connectivity,
   asymmetry, and the explicit componentwise ODE formula for
   `Papers.arxiv_2208_09995.kuramotoSphereField`.
2. **Three-dimensional non-synchronizing family (`n = 3, m = 5`)**: skew-symmetric pairwise
   distinct matrices `Papers.arxiv_2208_09995.sim3Omega` whose stacked difference matrix has full
   rank `3` (`rank_sim3Omega_stacked_diff`) and whose pairwise difference kernels intersect
   trivially, yielding `freqSyncSubspace sim3Omega = ⊥`.
3. **Four-dimensional synchronizing family (`n = 4, m = 5`)**: skew-symmetric pairwise distinct
   matrices `Papers.arxiv_2208_09995.sim4Omega` satisfying `(sim4Omega 0) ^ 2 = -(4 : ℝ) • 1`,
   with two-dimensional frequency agreement subspace `freqSyncSubspace sim4Omega` spanned by
   `Papers.arxiv_2208_09995.sim4Basis₁` and `Papers.arxiv_2208_09995.sim4Basis₂`
   (`v 0 + v 3 = 0 ∧ v 1 + v 2 = 0`), together with an explicit non-synchronized five-agent
   unit-sphere initial configuration `Papers.arxiv_2208_09995.sim4Init` in the open semisphere
   centered at `sim4Basis₁`.
4. **Five-dimensional family (`n = 5, m = 5`), printed-matrix discrepancy, and repaired family**:
   both the verbatim printed family `Papers.arxiv_2208_09995.sim5OmegaPrinted` (for which
   `freqSyncSubspace` collapses to `⊥`) and the sign-aligned family
   `Papers.arxiv_2208_09995.sim5Omega` (whose `freqSyncSubspace` has dimension `2` and equals
   `span {e₃, e₄}`), together with a concrete non-synchronized unit-sphere initial configuration
   `Papers.arxiv_2208_09995.sim5Init` in the open semisphere centered at `e₃`.

## Main declarations

* Five-oscillator directed cycle: `Papers.arxiv_2208_09995.directedCycle5`,
  `Papers.arxiv_2208_09995.directedCycle5_def`,
  `Papers.arxiv_2208_09995.directedCycle5_apply`,
  `Papers.arxiv_2208_09995.isNonnegWeightMatrix_directedCycle5`,
  `Papers.arxiv_2208_09995.isStronglyConnected_directedCycle5`,
  `Papers.arxiv_2208_09995.not_isSymm_directedCycle5`,
  `Papers.arxiv_2208_09995.kuramotoSphereField_directedCycle5_apply`,
  `Papers.arxiv_2208_09995.kuramotoSphereField_directedCycle5_zero`.
* Three-dimensional family (`n = 3`): `Papers.arxiv_2208_09995.sim3Omega`,
  `Papers.arxiv_2208_09995.sim3Omega_def`,
  `Papers.arxiv_2208_09995.sim3Omega_apply`,
  `Papers.arxiv_2208_09995.transpose_sim3Omega`,
  `Papers.arxiv_2208_09995.injective_sim3Omega`,
  `Papers.arxiv_2208_09995.rank_sim3Omega_stacked_diff`,
  `Papers.arxiv_2208_09995.ker_sim3Omega_one_inf_two_eq_bot`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_sim3Omega_eq_bot`.
* Four-dimensional family (`n = 4`): `Papers.arxiv_2208_09995.sim4Omega`,
  `Papers.arxiv_2208_09995.sim4Omega_def`,
  `Papers.arxiv_2208_09995.sim4Omega_apply`,
  `Papers.arxiv_2208_09995.sim4Basis₁`,
  `Papers.arxiv_2208_09995.sim4Basis₁_def`,
  `Papers.arxiv_2208_09995.sim4Basis₁_apply`,
  `Papers.arxiv_2208_09995.sim4Basis₂`,
  `Papers.arxiv_2208_09995.sim4Basis₂_def`,
  `Papers.arxiv_2208_09995.sim4Basis₂_apply`,
  `Papers.arxiv_2208_09995.transpose_sim4Omega`,
  `Papers.arxiv_2208_09995.injective_sim4Omega`,
  `Papers.arxiv_2208_09995.sim4Omega_zero_sq`,
  `Papers.arxiv_2208_09995.mem_freqSyncSubspace_sim4Omega_iff`,
  `Papers.arxiv_2208_09995.sim4Basis₁_mem_freqSyncSubspace`,
  `Papers.arxiv_2208_09995.sim4Basis₂_mem_freqSyncSubspace`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_sim4Omega_eq_span`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_sim4Omega`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_sim4Omega_pos`,
  `Papers.arxiv_2208_09995.sim4Init`,
  `Papers.arxiv_2208_09995.sim4Init_def`,
  `Papers.arxiv_2208_09995.sim4Init_apply`,
  `Papers.arxiv_2208_09995.norm_sim4Init`,
  `Papers.arxiv_2208_09995.injective_sim4Init`,
  `Papers.arxiv_2208_09995.sim4Init_zero_ne_one`,
  `Papers.arxiv_2208_09995.sim4Init_notMem_freqSyncSubspace`,
  `Papers.arxiv_2208_09995.inner_sim4Basis₁_sim4Init_pos`.
* Five-dimensional family (`n = 5`): `Papers.arxiv_2208_09995.sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.sim5OmegaPrinted_def`,
  `Papers.arxiv_2208_09995.sim5OmegaPrinted_apply`,
  `Papers.arxiv_2208_09995.transpose_sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.injective_sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.single_three_notMem_freqSyncSubspace_sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.single_four_notMem_freqSyncSubspace_sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_sim5OmegaPrinted_eq_bot`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_sim5OmegaPrinted_ne_span`,
  `Papers.arxiv_2208_09995.sim5Omega`,
  `Papers.arxiv_2208_09995.sim5Omega_def`,
  `Papers.arxiv_2208_09995.sim5Omega_apply`,
  `Papers.arxiv_2208_09995.transpose_sim5Omega`,
  `Papers.arxiv_2208_09995.injective_sim5Omega`,
  `Papers.arxiv_2208_09995.mem_freqSyncSubspace_sim5Omega_iff`,
  `Papers.arxiv_2208_09995.single_three_mem_freqSyncSubspace_sim5Omega`,
  `Papers.arxiv_2208_09995.single_four_mem_freqSyncSubspace_sim5Omega`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_sim5Omega_eq_span`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_sim5Omega`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_sim5Omega_pos`,
  `Papers.arxiv_2208_09995.sim5Init`,
  `Papers.arxiv_2208_09995.sim5Init_def`,
  `Papers.arxiv_2208_09995.sim5Init_apply`,
  `Papers.arxiv_2208_09995.norm_sim5Init`,
  `Papers.arxiv_2208_09995.injective_sim5Init`,
  `Papers.arxiv_2208_09995.sim5Init_zero_ne_one`,
  `Papers.arxiv_2208_09995.sim5Init_notMem_freqSyncSubspace`,
  `Papers.arxiv_2208_09995.inner_single_three_sim5Init_pos`.

## Source correspondence

* Section 4 (`Shi_Zhu_820.tex`, lines 443–451, Eq. `\label{eq401}`):
  `directedCycle5`, `isNonnegWeightMatrix_directedCycle5`, `isStronglyConnected_directedCycle5`,
  `not_isSymm_directedCycle5`, `kuramotoSphereField_directedCycle5_apply`,
  `kuramotoSphereField_directedCycle5_zero`.
* Section 4 (lines 476–503, $n = 3$ example): `sim3Omega`, `transpose_sim3Omega`,
  `injective_sim3Omega`, `rank_sim3Omega_stacked_diff`, `ker_sim3Omega_one_inf_two_eq_bot`,
  `freqSyncSubspace_sim3Omega_eq_bot`.
* Section 4 (lines 527–577, $n = 4$ example): `sim4Omega`, `sim4Basis₁`, `sim4Basis₂`,
  `transpose_sim4Omega`, `injective_sim4Omega`, `sim4Omega_zero_sq`,
  `mem_freqSyncSubspace_sim4Omega_iff`, `freqSyncSubspace_sim4Omega_eq_span`,
  `rank_freqSyncSubspace_sim4Omega`, `rank_freqSyncSubspace_sim4Omega_pos`, `sim4Init`.
* Section 4 (lines 579–640, Eq. `\label{eqn017}`, $n = 5$ example): `sim5OmegaPrinted`,
  `freqSyncSubspace_sim5OmegaPrinted_eq_bot`, `freqSyncSubspace_sim5OmegaPrinted_ne_span`,
  `sim5Omega`, `mem_freqSyncSubspace_sim5Omega_iff`, `freqSyncSubspace_sim5Omega_eq_span`,
  `rank_freqSyncSubspace_sim5Omega`, `rank_freqSyncSubspace_sim5Omega_pos`, `sim5Init`.

## Formalization notes

* In Section 4 (lines 581–616, Eq. `\label{eqn017}`), the printed matrix $\Omega_5$ has lower-right
  $2 \times 2$ block $\begin{bmatrix} 0 & -2 \\ 2 & 0 \end{bmatrix}$, whereas $\Omega_1, \Omega_2,
  \Omega_3, \Omega_4$ all have lower-right $2 \times 2$ block
  $\begin{bmatrix} 0 & 2 \\ -2 & 0 \end{bmatrix}$. Because $\Omega_5 e_4 = 2 e_5 \neq -2 e_5 =
  \Omega_1 e_4$ and $\Omega_5 e_5 = -2 e_4 \neq 2 e_4 = \Omega_1 e_5$ (in 1-based coordinates),
  the verbatim printed family `sim5OmegaPrinted` has `freqSyncSubspace sim5OmegaPrinted = ⊥` rather
  than $\mathrm{span}\{e_4, e_5\}$ (`freqSyncSubspace_sim5OmegaPrinted_eq_bot`,
  `freqSyncSubspace_sim5OmegaPrinted_ne_span`). Aligning the lower-right $2 \times 2$ block of
  $\Omega_5$ with $\begin{bmatrix} 0 & 2 \\ -2 & 0 \end{bmatrix}$ (`sim5Omega`) restores Eq.
  `\label{eqn017}` (`freqSyncSubspace_sim5Omega_eq_span`, `rank_freqSyncSubspace_sim5Omega`).
-/

public section

namespace Papers.arxiv_2208_09995

open Matrix

/-! ### Shared Private Helpers -/

section Helpers

private lemma injective_of_entry_injective {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (i₀ j₀ : Fin n)
    (h : Function.Injective fun k ↦ Ω k i₀ j₀) : Function.Injective Ω :=
  fun _ _ hab ↦ h (congrFun₂ hab i₀ j₀)

private lemma toEuclideanLin_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    M.toEuclideanLin v k = ∑ j : Fin n, M k j * v j := by
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct]

private lemma eq_span_and_rank_eq_two {n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin n)} (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S)
    (coord : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ)
    (hleft : ∀ c : Fin 2 → ℝ, coord (c 0 • b₁ + c 1 • b₂) = c)
    (hright : ∀ v ∈ S, coord v 0 • b₁ + coord v 1 • b₂ = v) :
    S = Submodule.span ℝ {b₁, b₂} ∧ Module.rank ℝ S = 2 := by
  have hspan : S = Submodule.span ℝ {b₁, b₂} := by
    refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr (Set.pair_subset hb₁ hb₂))
    rw [← hright v hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] S :=
    { toFun := fun c ↦ ⟨c 0 • b₁ + c 1 • b₂, add_mem (S.smul_mem _ hb₁) (S.smul_mem _ hb₂)⟩
      map_add' := fun c d ↦ by ext1; simp [add_smul]; abel
      map_smul' := fun r c ↦ by ext1; simp [smul_add, mul_smul]
      invFun := fun v ↦ coord v.1
      left_inv := hleft
      right_inv := fun v ↦ Subtype.ext (hright v.1 v.2) }
  have hrank : Module.rank ℝ S = 2 := by
    rw [← e.rank_eq, rank_fin_fun]
    rfl
  exact ⟨hspan, hrank⟩

end Helpers

/-! ### 1. Five-Oscillator Directed Cycle -/

section DirectedCycle5

/-- Adjacency matrix of the five-oscillator directed cycle in which oscillator `i` receives unit
coupling from oscillator `i - 1` modulo `5` (`0` from `4`, `1` from `0`, ..., `4` from `3`). -/
def directedCycle5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0]]

/-- Defining formula for `Papers.arxiv_2208_09995.directedCycle5`. -/
theorem directedCycle5_def :
    directedCycle5 = Matrix.of ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]] := by rfl

@[simp, grind =]
theorem directedCycle5_apply (i j : Fin 5) :
    directedCycle5 i j = if i = j + 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [directedCycle5]

/-- `directedCycle5` has nonnegative entries. -/
theorem isNonnegWeightMatrix_directedCycle5 : directedCycle5.IsNonnegWeightMatrix :=
  directedCycle5.isNonnegWeightMatrix_iff.mpr fun i j ↦ by
    rw [directedCycle5_apply]; split_ifs <;> norm_num

/-- `directedCycle5` has a strongly connected support digraph. -/
theorem isStronglyConnected_directedCycle5 : directedCycle5.IsStronglyConnected := by
  rw [directedCycle5.isStronglyConnected_iff]
  have h1 : ∀ x : Fin 5, directedCycle5.supportDigraph.Adj x (x - 1) := fun x ↦ by
    rw [Matrix.supportDigraph_adj, directedCycle5_apply, sub_add_cancel]
    norm_num
  have h2 : ∀ x : Fin 5, Relation.ReflTransGen directedCycle5.supportDigraph.Adj x (x - 2) :=
    fun x ↦ (Relation.ReflTransGen.single (h1 x)).tail (by simpa [sub_sub] using h1 (x - 1))
  have h3 : ∀ x : Fin 5, Relation.ReflTransGen directedCycle5.supportDigraph.Adj x (x - 3) :=
    fun x ↦ (h2 x).tail (by simpa [sub_sub] using h1 (x - 2))
  have h4 : ∀ x : Fin 5, Relation.ReflTransGen directedCycle5.supportDigraph.Adj x (x - 4) :=
    fun x ↦ (h3 x).tail (by simpa [sub_sub] using h1 (x - 3))
  intro i j
  have hcases : j = i ∨ j = i - 1 ∨ j = i - 2 ∨ j = i - 3 ∨ j = i - 4 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single (h1 i)
  · exact h2 i
  · exact h3 i
  · exact h4 i

/-- `directedCycle5` is not symmetric, witnessing a genuinely directed coupling topology. -/
theorem not_isSymm_directedCycle5 : ¬ directedCycle5.IsSymm := fun h ↦ by
  have h01 : directedCycle5 1 0 = directedCycle5 0 1 := h.apply 0 1
  simp at h01

/-- Componentwise formula for `kuramotoSphereField` on `directedCycle5`: oscillator `i` couples
solely to its predecessor `i - 1` modulo `5`. -/
theorem kuramotoSphereField_directedCycle5_apply {n : ℕ}
    (Ω : Fin 5 → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (r : Fin 5 → EuclideanSpace ℝ (Fin n)) (i : Fin 5) :
    kuramotoSphereField Ω k directedCycle5 r i =
      (Ω i).toEuclideanLin (r i) + k • (r (i - 1) - inner ℝ (r i) (r (i - 1)) • r i) := by
  rw [kuramotoSphereField_apply]
  have hsum : ∑ j : Fin 5, directedCycle5 i j • (r j - inner ℝ (r i) (r j) • r i) =
      r (i - 1) - inner ℝ (r i) (r (i - 1)) • r i := by
    have heq : ∀ j : Fin 5, (i = j + 1) ↔ (j = i - 1) := fun j ↦
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp [directedCycle5_apply, heq]
  rw [hsum]

/-- First-oscillator specialization (`i = 0`) of `kuramotoSphereField` on `directedCycle5`,
coupling oscillator `0` to oscillator `4`. -/
theorem kuramotoSphereField_directedCycle5_zero {n : ℕ}
    (Ω : Fin 5 → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (r : Fin 5 → EuclideanSpace ℝ (Fin n)) :
    kuramotoSphereField Ω k directedCycle5 r 0 =
      (Ω 0).toEuclideanLin (r 0) + k • (r 4 - inner ℝ (r 0) (r 4) • r 0) :=
  kuramotoSphereField_directedCycle5_apply Ω k r 0

end DirectedCycle5

/-! ### 2. Three-Dimensional Example (`n = 3, m = 5`) -/

section Dim3Example

/-- Five `3 × 3` skew-symmetric natural-frequency matrices with trivial frequency agreement
subspace. -/
def sim3Omega : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![Matrix.of ![![0, 1, 2], ![-1, 0, 3], ![-2, -3, 0]],
    Matrix.of ![![0, 2, -1], ![-2, 0, -4], ![1, 4, 0]],
    Matrix.of ![![0, 4, 1], ![-4, 0, -2], ![-1, 2, 0]],
    Matrix.of ![![0, -3, -2], ![3, 0, 1], ![2, -1, 0]],
    Matrix.of ![![0, 3, -2], ![-3, 0, 1], ![2, -1, 0]]]

/-- Defining formula for `Papers.arxiv_2208_09995.sim3Omega`. -/
theorem sim3Omega_def :
    sim3Omega =
      ![Matrix.of ![![0, 1, 2], ![-1, 0, 3], ![-2, -3, 0]],
        Matrix.of ![![0, 2, -1], ![-2, 0, -4], ![1, 4, 0]],
        Matrix.of ![![0, 4, 1], ![-4, 0, -2], ![-1, 2, 0]],
        Matrix.of ![![0, -3, -2], ![3, 0, 1], ![2, -1, 0]],
        Matrix.of ![![0, 3, -2], ![-3, 0, 1], ![2, -1, 0]]] := by rfl

@[simp, grind =]
theorem sim3Omega_apply (k : Fin 5) (i j : Fin 3) :
    sim3Omega k i j =
      (![![![0, 1, 2], ![-1, 0, 3], ![-2, -3, 0]],
         ![![0, 2, -1], ![-2, 0, -4], ![1, 4, 0]],
         ![![0, 4, 1], ![-4, 0, -2], ![-1, 2, 0]],
         ![![0, -3, -2], ![3, 0, 1], ![2, -1, 0]],
         ![![0, 3, -2], ![-3, 0, 1], ![2, -1, 0]]] : Fin 5 → Fin 3 → Fin 3 → ℝ) k i j := by
  fin_cases k <;> rfl

/-- Every matrix in `sim3Omega` is skew-symmetric. -/
theorem transpose_sim3Omega (i : Fin 5) : (sim3Omega i)ᵀ = -sim3Omega i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp

/-- The five natural-frequency matrices in `sim3Omega` are pairwise distinct. -/
theorem injective_sim3Omega : Function.Injective sim3Omega := by
  refine injective_of_entry_injective 0 1 fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h

private lemma ker_mulVecLin_fromRows_sim3Omega_eq_bot :
    LinearMap.ker
        (Matrix.fromRows (sim3Omega 1 - sim3Omega 0) (sim3Omega 2 - sim3Omega 0)).mulVecLin =
      ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hv
  have hv1 : (sim3Omega 1 - sim3Omega 0) *ᵥ v = 0 := congrArg (fun f ↦ f ∘ Sum.inl) hv
  have hv2 : (sim3Omega 2 - sim3Omega 0) *ᵥ v = 0 := congrArg (fun f ↦ f ∘ Sum.inr) hv
  have h10 : ((sim3Omega 1 - sim3Omega 0) *ᵥ v) 0 = 0 := congrFun hv1 0
  have h11 : ((sim3Omega 1 - sim3Omega 0) *ᵥ v) 1 = 0 := congrFun hv1 1
  have h20 : ((sim3Omega 2 - sim3Omega 0) *ᵥ v) 0 = 0 := congrFun hv2 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sim3Omega_apply, Matrix.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h10 h11 h20
  ext idx; fin_cases idx <;> simp <;> linarith

/-- The stacked `(Fin 3 ⊕ Fin 3) × Fin 3` difference matrix
`Matrix.fromRows (sim3Omega 1 - sim3Omega 0) (sim3Omega 2 -
  sim3Omega 0)` has full column rank `3`. -/
theorem rank_sim3Omega_stacked_diff :
    (Matrix.fromRows (sim3Omega 1 - sim3Omega 0) (sim3Omega 2 - sim3Omega 0)).rank = 3 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj
    (LinearMap.ker_eq_bot.mp ker_mulVecLin_fromRows_sim3Omega_eq_bot), Module.finrank_fin_fun]

/-- Because the stacked difference matrix `[sim3Omega 1 - sim3Omega 0; sim3Omega 2 - sim3Omega 0]`
has rank `3` (`rank_sim3Omega_stacked_diff`), the kernels of `sim3Omega 1 - sim3Omega 0` and
`sim3Omega 2 - sim3Omega 0` intersect trivially in `EuclideanSpace ℝ (Fin 3)`. -/
theorem ker_sim3Omega_one_inf_two_eq_bot :
    LinearMap.ker ((sim3Omega 1 - sim3Omega 0).toEuclideanLin) ⊓
      LinearMap.ker ((sim3Omega 2 - sim3Omega 0).toEuclideanLin) = ⊥ := by
  set M := Matrix.fromRows (sim3Omega 1 - sim3Omega 0) (sim3Omega 2 - sim3Omega 0)
  have hker_finrank : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [← Matrix.rank, rank_sim3Omega_stacked_diff, Module.finrank_fin_fun] at hrn
    omega
  have hker_bot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker_finrank
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hv1' : (sim3Omega 1 - sim3Omega 0) *ᵥ v.ofLp = 0 := by
    simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.sub_mulVec] using congrArg WithLp.ofLp hv1
  have hv2' : (sim3Omega 2 - sim3Omega 0) *ᵥ v.ofLp = 0 := by
    simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.sub_mulVec] using congrArg WithLp.ofLp hv2
  have hvM : v.ofLp ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, hv1', hv2']
    ext x; rcases x with i | i <;> rfl
  rw [hker_bot, Submodule.mem_bot] at hvM
  exact (WithLp.equiv 2 (Fin 3 → ℝ)).injective hvM

/-- The frequency agreement subspace of `sim3Omega` is trivial (`⊥`). -/
theorem freqSyncSubspace_sim3Omega_eq_bot : freqSyncSubspace sim3Omega = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h1 : v ∈ LinearMap.ker ((sim3Omega 1 - sim3Omega 0).toEuclideanLin) := by
    rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact toEuclideanLin_eq_of_mem_freqSyncSubspace hv 1 0
  have h2 : v ∈ LinearMap.ker ((sim3Omega 2 - sim3Omega 0).toEuclideanLin) := by
    rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact toEuclideanLin_eq_of_mem_freqSyncSubspace hv 2 0
  have hmem : v ∈ LinearMap.ker ((sim3Omega 1 - sim3Omega 0).toEuclideanLin) ⊓
      LinearMap.ker ((sim3Omega 2 - sim3Omega 0).toEuclideanLin) := ⟨h1, h2⟩
  rwa [ker_sim3Omega_one_inf_two_eq_bot, Submodule.mem_bot] at hmem

end Dim3Example

/-! ### 3. Four-Dimensional Example (`n = 4, m = 5`) -/

section Dim4Example

/-- Five `4 × 4` skew-symmetric natural-frequency matrices admitting a two-dimensional frequency
agreement subspace. -/
def sim4Omega : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![Matrix.of ![![0, 2, 0, 0], ![-2, 0, 0, 0], ![0, 0, 0, -2], ![0, 0, 2, 0]],
    Matrix.of ![![0, 3, 1, 0], ![-3, 0, 0, -1], ![-1, 0, 0, -3], ![0, 1, 3, 0]],
    Matrix.of ![![0, 4, 2, 0], ![-4, 0, 0, -2], ![-2, 0, 0, -4], ![0, 2, 4, 0]],
    Matrix.of ![![0, -1, -3, 0], ![1, 0, 0, 3], ![3, 0, 0, 1], ![0, -3, -1, 0]],
    Matrix.of ![![0, 5, 3, 0], ![-5, 0, 0, -3], ![-3, 0, 0, -5], ![0, 3, 5, 0]]]

/-- Defining formula for `Papers.arxiv_2208_09995.sim4Omega`. -/
theorem sim4Omega_def :
    sim4Omega =
      ![Matrix.of ![![0, 2, 0, 0], ![-2, 0, 0, 0], ![0, 0, 0, -2], ![0, 0, 2, 0]],
        Matrix.of ![![0, 3, 1, 0], ![-3, 0, 0, -1], ![-1, 0, 0, -3], ![0, 1, 3, 0]],
        Matrix.of ![![0, 4, 2, 0], ![-4, 0, 0, -2], ![-2, 0, 0, -4], ![0, 2, 4, 0]],
        Matrix.of ![![0, -1, -3, 0], ![1, 0, 0, 3], ![3, 0, 0, 1], ![0, -3, -1, 0]],
        Matrix.of ![![0, 5, 3, 0], ![-5, 0, 0, -3], ![-3, 0, 0, -5], ![0, 3, 5, 0]]] := by rfl

@[simp, grind =]
theorem sim4Omega_apply (k : Fin 5) (i j : Fin 4) :
    sim4Omega k i j =
      (![![![0, 2, 0, 0], ![-2, 0, 0, 0], ![0, 0, 0, -2], ![0, 0, 2, 0]],
         ![![0, 3, 1, 0], ![-3, 0, 0, -1], ![-1, 0, 0, -3], ![0, 1, 3, 0]],
         ![![0, 4, 2, 0], ![-4, 0, 0, -2], ![-2, 0, 0, -4], ![0, 2, 4, 0]],
         ![![0, -1, -3, 0], ![1, 0, 0, 3], ![3, 0, 0, 1], ![0, -3, -1, 0]],
         ![![0, 5, 3, 0], ![-5, 0, 0, -3], ![-3, 0, 0, -5], ![0, 3, 5, 0]]] :
        Fin 5 → Fin 4 → Fin 4 → ℝ) k i j := by
  fin_cases k <;> rfl

/-- First spanning vector `(0, 1, -1, 0)` of `freqSyncSubspace sim4Omega`. -/
noncomputable def sim4Basis₁ : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 1, -1, 0]

/-- Defining formula for `Papers.arxiv_2208_09995.sim4Basis₁`. -/
theorem sim4Basis₁_def :
    sim4Basis₁ = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 1, -1, 0] := by rfl

@[simp, grind =]
theorem sim4Basis₁_apply (i : Fin 4) : sim4Basis₁ i = (![0, 1, -1, 0] : Fin 4 → ℝ) i := by rfl

/-- Second spanning vector `(1, 0, 0, -1)` of `freqSyncSubspace sim4Omega`. -/
noncomputable def sim4Basis₂ : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 0, 0, -1]

/-- Defining formula for `Papers.arxiv_2208_09995.sim4Basis₂`. -/
theorem sim4Basis₂_def :
    sim4Basis₂ = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 0, 0, -1] := by rfl

@[simp, grind =]
theorem sim4Basis₂_apply (i : Fin 4) : sim4Basis₂ i = (![1, 0, 0, -1] : Fin 4 → ℝ) i := by rfl

/-- Every matrix in `sim4Omega` is skew-symmetric. -/
theorem transpose_sim4Omega (i : Fin 5) : (sim4Omega i)ᵀ = -sim4Omega i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp

/-- The five natural-frequency matrices in `sim4Omega` are pairwise distinct. -/
theorem injective_sim4Omega : Function.Injective sim4Omega := by
  refine injective_of_entry_injective 0 1 fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h

/-- The reference frequency matrix `sim4Omega 0` satisfies `(sim4Omega 0) ^ 2 = -4 • 1`. -/
theorem sim4Omega_zero_sq :
    (sim4Omega 0) ^ 2 = -(4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext r c
  rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases c <;> simp <;> norm_num

private lemma sim4Omega_commute_zero (i : Fin 5) :
    sim4Omega i * sim4Omega 0 = sim4Omega 0 * sim4Omega i := by
  fin_cases i <;> ext r c <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Fin.sum_univ_four] <;> fin_cases r <;> fin_cases c <;> simp <;> norm_num

/-- Coordinate characterization of `freqSyncSubspace sim4Omega`: a vector `v ∈ ℝ⁴` belongs to
`freqSyncSubspace sim4Omega` if and only if `v 0 + v 3 = 0` and `v 1 + v 2 = 0`. -/
theorem mem_freqSyncSubspace_sim4Omega_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ freqSyncSubspace sim4Omega ↔ v 0 + v 3 = 0 ∧ v 1 + v 2 = 0 := by
  rw [freqSyncSubspace_eq_iInf_ker_of_commute (by decide) (fun i _ ↦ sim4Omega_commute_zero i)]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun ⟨h03, h12⟩ i hi ↦ ?_⟩
  · have h1 := h 1 (by decide)
    have hc0 : ((sim4Omega 1 - sim4Omega 0).toEuclideanLin v) 0 = 0 := by rw [h1]; rfl
    have hc1 : ((sim4Omega 1 - sim4Omega 0).toEuclideanLin v) 1 = 0 := by rw [h1]; rfl
    rw [toEuclideanLin_apply, Fin.sum_univ_four] at hc0 hc1
    simp only [sim4Omega_apply, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc0 hc1
    exact ⟨by linarith, by linarith⟩
  · fin_cases i
    · exact (hi rfl).elim
    all_goals
      ext idx; rw [toEuclideanLin_apply, Fin.sum_univ_four]
      fin_cases idx <;> simp <;> linarith

/-- `sim4Basis₁` belongs to `freqSyncSubspace sim4Omega`. -/
theorem sim4Basis₁_mem_freqSyncSubspace : sim4Basis₁ ∈ freqSyncSubspace sim4Omega := by
  rw [mem_freqSyncSubspace_sim4Omega_iff]; simp

/-- `sim4Basis₂` belongs to `freqSyncSubspace sim4Omega`. -/
theorem sim4Basis₂_mem_freqSyncSubspace : sim4Basis₂ ∈ freqSyncSubspace sim4Omega := by
  rw [mem_freqSyncSubspace_sim4Omega_iff]; simp

private lemma sim4Omega_span_and_rank :
    freqSyncSubspace sim4Omega = Submodule.span ℝ {sim4Basis₁, sim4Basis₂} ∧
      Module.rank ℝ (freqSyncSubspace sim4Omega) = 2 := by
  refine eq_span_and_rank_eq_two sim4Basis₁_mem_freqSyncSubspace sim4Basis₂_mem_freqSyncSubspace
    (fun v ↦ ![v 1, v 0]) (fun c ↦ ?_) (fun v hv ↦ ?_)
  · ext i; fin_cases i <;> simp
  · obtain ⟨h03, h12⟩ := (mem_freqSyncSubspace_sim4Omega_iff v).mp hv
    ext idx; fin_cases idx <;> simp <;> linarith

/-- `freqSyncSubspace sim4Omega` is spanned by `sim4Basis₁` and `sim4Basis₂`. -/
theorem freqSyncSubspace_sim4Omega_eq_span :
    freqSyncSubspace sim4Omega = Submodule.span ℝ {sim4Basis₁, sim4Basis₂} :=
  sim4Omega_span_and_rank.1

/-- `freqSyncSubspace sim4Omega` has dimension `2` over `ℝ`. -/
theorem rank_freqSyncSubspace_sim4Omega :
    Module.rank ℝ (freqSyncSubspace sim4Omega) = 2 :=
  sim4Omega_span_and_rank.2

/-- `freqSyncSubspace sim4Omega` has strictly positive dimension over `ℝ`. -/
theorem rank_freqSyncSubspace_sim4Omega_pos :
    0 < Module.rank ℝ (freqSyncSubspace sim4Omega) := by
  rw [rank_freqSyncSubspace_sim4Omega]; norm_num

/-- Concrete five-agent initial configuration on the unit sphere in `EuclideanSpace ℝ (Fin 4)` with
pairwise distinct states outside `freqSyncSubspace sim4Omega` and strictly positive inner product
with `sim4Basis₁`. -/
noncomputable def sim4Init : Fin 5 → EuclideanSpace ℝ (Fin 4) :=
  ![(WithLp.equiv 2 (Fin 4 → ℝ)).symm ![3 / 5, 4 / 5, 0, 0],
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 1, 0, 0],
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, -1, 0],
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 4 / 5, -3 / 5, 0],
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 3 / 5, 0, 4 / 5]]

/-- Defining formula for `Papers.arxiv_2208_09995.sim4Init`. -/
theorem sim4Init_def :
    sim4Init =
      ![(WithLp.equiv 2 (Fin 4 → ℝ)).symm ![3 / 5, 4 / 5, 0, 0],
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 1, 0, 0],
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, -1, 0],
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 4 / 5, -3 / 5, 0],
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 3 / 5, 0, 4 / 5]] := by rfl

@[simp, grind =]
theorem sim4Init_apply (k : Fin 5) (i : Fin 4) :
    sim4Init k i =
      (![![3 / 5, 4 / 5, 0, 0],
         ![0, 1, 0, 0],
         ![0, 0, -1, 0],
         ![0, 4 / 5, -3 / 5, 0],
         ![0, 3 / 5, 0, 4 / 5]] : Fin 5 → Fin 4 → ℝ) k i := by
  fin_cases k <;> rfl

/-- Every initial oscillator state in `sim4Init` lies on the unit sphere. -/
theorem norm_sim4Init (i : Fin 5) : ‖sim4Init i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  fin_cases i <;> simp <;> norm_num

/-- All five initial oscillator states in `sim4Init` are pairwise distinct. -/
theorem injective_sim4Init : Function.Injective sim4Init := by
  intro i j h
  have h0 : sim4Init i 0 = sim4Init j 0 := by rw [h]
  have h1 : sim4Init i 1 = sim4Init j 1 := by rw [h]
  have h3 : sim4Init i 3 = sim4Init j 3 := by rw [h]
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h3 ⊢ <;> linarith

/-- `sim4Init 0` and `sim4Init 1` are distinct, so `sim4Init` is not initially synchronized. -/
theorem sim4Init_zero_ne_one : sim4Init 0 ≠ sim4Init 1 :=
  fun h ↦ absurd (injective_sim4Init h) (by decide)

/-- None of the five initial vectors in `sim4Init` lies in `freqSyncSubspace sim4Omega`. -/
theorem sim4Init_notMem_freqSyncSubspace (i : Fin 5) :
    sim4Init i ∉ freqSyncSubspace sim4Omega := by
  rw [mem_freqSyncSubspace_sim4Omega_iff]
  fin_cases i <;> simp; norm_num

/-- Every initial vector in `sim4Init` has strictly positive inner product with `sim4Basis₁`. -/
theorem inner_sim4Basis₁_sim4Init_pos (i : Fin 5) :
    0 < inner ℝ sim4Basis₁ (sim4Init i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases i <;> simp; norm_num

end Dim4Example

/-! ### 4. Five-Dimensional Example (`n = 5, m = 5`): Printed Discrepancy and Repaired Family -/

section Dim5Example

/-- Verbatim printed five-matrix family in `ℝ^{5 × 5}`, in which the fifth matrix has lower-right
`2 × 2` block `[[0, -2], [2, 0]]` opposite in sign to the first four matrices. -/
def sim5OmegaPrinted : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ :=
  ![Matrix.of ![![0, 10, -2, 0, 0], ![-10, 0, 4, 0, 0], ![2, -4, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, 1, -7, 0, 0], ![-1, 0, 1, 0, 0], ![7, -1, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, 3, 5, 0, 0], ![-3, 0, 2, 0, 0], ![-5, -2, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, -4, -1, 0, 0], ![4, 0, -1, 0, 0], ![1, 1, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, 6, 8, 0, 0], ![-6, 0, -3, 0, 0], ![-8, 3, 0, 0, 0],
      ![0, 0, 0, 0, -2], ![0, 0, 0, 2, 0]]]

/-- Defining formula for `Papers.arxiv_2208_09995.sim5OmegaPrinted`. -/
theorem sim5OmegaPrinted_def :
    sim5OmegaPrinted =
      ![Matrix.of ![![0, 10, -2, 0, 0], ![-10, 0, 4, 0, 0], ![2, -4, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, 1, -7, 0, 0], ![-1, 0, 1, 0, 0], ![7, -1, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, 3, 5, 0, 0], ![-3, 0, 2, 0, 0], ![-5, -2, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, -4, -1, 0, 0], ![4, 0, -1, 0, 0], ![1, 1, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, 6, 8, 0, 0], ![-6, 0, -3, 0, 0], ![-8, 3, 0, 0, 0],
          ![0, 0, 0, 0, -2], ![0, 0, 0, 2, 0]]] := by rfl

@[simp, grind =]
theorem sim5OmegaPrinted_apply (k i j : Fin 5) :
    sim5OmegaPrinted k i j =
      (![![![0, 10, -2, 0, 0], ![-10, 0, 4, 0, 0], ![2, -4, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, 1, -7, 0, 0], ![-1, 0, 1, 0, 0], ![7, -1, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, 3, 5, 0, 0], ![-3, 0, 2, 0, 0], ![-5, -2, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, -4, -1, 0, 0], ![4, 0, -1, 0, 0], ![1, 1, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, 6, 8, 0, 0], ![-6, 0, -3, 0, 0], ![-8, 3, 0, 0, 0],
           ![0, 0, 0, 0, -2], ![0, 0, 0, 2, 0]]] : Fin 5 → Fin 5 → Fin 5 → ℝ) k i j := by
  fin_cases k <;> rfl

/-- Every matrix in `sim5OmegaPrinted` is skew-symmetric. -/
theorem transpose_sim5OmegaPrinted (i : Fin 5) :
    (sim5OmegaPrinted i)ᵀ = -sim5OmegaPrinted i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp

/-- The five matrices in `sim5OmegaPrinted` are pairwise distinct. -/
theorem injective_sim5OmegaPrinted : Function.Injective sim5OmegaPrinted := by
  refine injective_of_entry_injective 0 1 fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h

/-- The fourth standard basis vector `e₃ = (0, 0, 0, 1, 0)` does not lie in
`freqSyncSubspace sim5OmegaPrinted` because `sim5OmegaPrinted 4` and `sim5OmegaPrinted 0` act with
opposite signs on `e₃`. -/
theorem single_three_notMem_freqSyncSubspace_sim5OmegaPrinted :
    EuclideanSpace.single (3 : Fin 5) (1 : ℝ) ∉ freqSyncSubspace sim5OmegaPrinted := by
  intro hmem
  have heq := toEuclideanLin_eq_of_mem_freqSyncSubspace hmem 4 0
  have hc4 : ((sim5OmegaPrinted 4).toEuclideanLin (EuclideanSpace.single 3 1)) 4 =
      ((sim5OmegaPrinted 0).toEuclideanLin (EuclideanSpace.single 3 1)) 4 := by rw [heq]
  rw [toEuclideanLin_apply, toEuclideanLin_apply, Fin.sum_univ_five, Fin.sum_univ_five] at hc4
  simp at hc4
  norm_num at hc4

/-- The fifth standard basis vector `e₄ = (0, 0, 0, 0, 1)` does not lie in
`freqSyncSubspace sim5OmegaPrinted` because `sim5OmegaPrinted 4` and `sim5OmegaPrinted 0` act with
opposite signs on `e₄`. -/
theorem single_four_notMem_freqSyncSubspace_sim5OmegaPrinted :
    EuclideanSpace.single (4 : Fin 5) (1 : ℝ) ∉ freqSyncSubspace sim5OmegaPrinted := by
  intro hmem
  have heq := toEuclideanLin_eq_of_mem_freqSyncSubspace hmem 4 0
  have hc3 : ((sim5OmegaPrinted 4).toEuclideanLin (EuclideanSpace.single 4 1)) 3 =
      ((sim5OmegaPrinted 0).toEuclideanLin (EuclideanSpace.single 4 1)) 3 := by rw [heq]
  rw [toEuclideanLin_apply, toEuclideanLin_apply, Fin.sum_univ_five, Fin.sum_univ_five] at hc3
  simp at hc3
  norm_num at hc3

/-- For the verbatim printed family `sim5OmegaPrinted`, `freqSyncSubspace sim5OmegaPrinted` is the
trivial subspace `⊥`. -/
theorem freqSyncSubspace_sim5OmegaPrinted_eq_bot :
    freqSyncSubspace sim5OmegaPrinted = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h10 := toEuclideanLin_eq_of_mem_freqSyncSubspace hv 1 0
  have h20 := toEuclideanLin_eq_of_mem_freqSyncSubspace hv 2 0
  have h40 := toEuclideanLin_eq_of_mem_freqSyncSubspace hv 4 0
  have eq1_0 : ((sim5OmegaPrinted 1).toEuclideanLin v) 0 =
      ((sim5OmegaPrinted 0).toEuclideanLin v) 0 := by rw [h10]
  have eq1_1 : ((sim5OmegaPrinted 1).toEuclideanLin v) 1 =
      ((sim5OmegaPrinted 0).toEuclideanLin v) 1 := by rw [h10]
  have eq2_0 : ((sim5OmegaPrinted 2).toEuclideanLin v) 0 =
      ((sim5OmegaPrinted 0).toEuclideanLin v) 0 := by rw [h20]
  have eq4_3 : ((sim5OmegaPrinted 4).toEuclideanLin v) 3 =
      ((sim5OmegaPrinted 0).toEuclideanLin v) 3 := by rw [h40]
  have eq4_4 : ((sim5OmegaPrinted 4).toEuclideanLin v) 4 =
      ((sim5OmegaPrinted 0).toEuclideanLin v) 4 := by rw [h40]
  rw [toEuclideanLin_apply, toEuclideanLin_apply, Fin.sum_univ_five, Fin.sum_univ_five]
    at eq1_0 eq1_1 eq2_0 eq4_3 eq4_4
  simp only [sim5OmegaPrinted_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at eq1_0 eq1_1 eq2_0 eq4_3 eq4_4
  ext idx; fin_cases idx <;> simp <;> linarith

/-- The frequency agreement subspace of `sim5OmegaPrinted` does not equal `span {e₃, e₄}`. -/
theorem freqSyncSubspace_sim5OmegaPrinted_ne_span :
    freqSyncSubspace sim5OmegaPrinted ≠
      Submodule.span ℝ {EuclideanSpace.single 3 1, EuclideanSpace.single 4 1} := by
  intro heq
  apply single_three_notMem_freqSyncSubspace_sim5OmegaPrinted
  rw [heq]
  exact Submodule.subset_span (by simp)

/-- Sign-aligned five-dimensional skew-symmetric natural-frequency family in which all five
matrices share the lower-right `2 × 2` block `[[0, 2], [-2, 0]]`. -/
def sim5Omega : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ :=
  ![Matrix.of ![![0, 10, -2, 0, 0], ![-10, 0, 4, 0, 0], ![2, -4, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, 1, -7, 0, 0], ![-1, 0, 1, 0, 0], ![7, -1, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, 3, 5, 0, 0], ![-3, 0, 2, 0, 0], ![-5, -2, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, -4, -1, 0, 0], ![4, 0, -1, 0, 0], ![1, 1, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
    Matrix.of ![![0, 6, 8, 0, 0], ![-6, 0, -3, 0, 0], ![-8, 3, 0, 0, 0],
      ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]]]

/-- Defining formula for `Papers.arxiv_2208_09995.sim5Omega`. -/
theorem sim5Omega_def :
    sim5Omega =
      ![Matrix.of ![![0, 10, -2, 0, 0], ![-10, 0, 4, 0, 0], ![2, -4, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, 1, -7, 0, 0], ![-1, 0, 1, 0, 0], ![7, -1, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, 3, 5, 0, 0], ![-3, 0, 2, 0, 0], ![-5, -2, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, -4, -1, 0, 0], ![4, 0, -1, 0, 0], ![1, 1, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
        Matrix.of ![![0, 6, 8, 0, 0], ![-6, 0, -3, 0, 0], ![-8, 3, 0, 0, 0],
          ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]]] := by rfl

@[simp, grind =]
theorem sim5Omega_apply (k i j : Fin 5) :
    sim5Omega k i j =
      (![![![0, 10, -2, 0, 0], ![-10, 0, 4, 0, 0], ![2, -4, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, 1, -7, 0, 0], ![-1, 0, 1, 0, 0], ![7, -1, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, 3, 5, 0, 0], ![-3, 0, 2, 0, 0], ![-5, -2, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, -4, -1, 0, 0], ![4, 0, -1, 0, 0], ![1, 1, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]],
         ![![0, 6, 8, 0, 0], ![-6, 0, -3, 0, 0], ![-8, 3, 0, 0, 0],
           ![0, 0, 0, 0, 2], ![0, 0, 0, -2, 0]]] : Fin 5 → Fin 5 → Fin 5 → ℝ) k i j := by
  fin_cases k <;> rfl

/-- Every matrix in `sim5Omega` is skew-symmetric. -/
theorem transpose_sim5Omega (i : Fin 5) : (sim5Omega i)ᵀ = -sim5Omega i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp

/-- The five matrices in `sim5Omega` are pairwise distinct. -/
theorem injective_sim5Omega : Function.Injective sim5Omega := by
  refine injective_of_entry_injective 0 1 fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h

private lemma sim5Omega_toEuclideanLin_of_first_three_zero (i : Fin 5)
    {w : EuclideanSpace ℝ (Fin 5)} (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0) :
    (sim5Omega i).toEuclideanLin w =
      (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, 0, 0, 2 * w 4, -2 * w 3] := by
  fin_cases i <;> ext idx <;> rw [toEuclideanLin_apply, Fin.sum_univ_five] <;>
    fin_cases idx <;> simp [hw0, hw1, hw2]

private lemma sim5Omega_zero_pow_first_three_zero {v : EuclideanSpace ℝ (Fin 5)}
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv2 : v 2 = 0) (s : ℕ) :
    ((sim5Omega 0 ^ s).toEuclideanLin v) 0 = 0 ∧
      ((sim5Omega 0 ^ s).toEuclideanLin v) 1 = 0 ∧
      ((sim5Omega 0 ^ s).toEuclideanLin v) 2 = 0 := by
  induction s with
  | zero => simpa using ⟨hv0, hv1, hv2⟩
  | succ s ih =>
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      sim5Omega_toEuclideanLin_of_first_three_zero 0 ih.1 ih.2.1 ih.2.2]
    simp

/-- Coordinate characterization of `freqSyncSubspace sim5Omega`: a vector `v ∈ ℝ⁵` belongs to
`freqSyncSubspace sim5Omega` if and only if its first three coordinates vanish. -/
theorem mem_freqSyncSubspace_sim5Omega_iff (v : EuclideanSpace ℝ (Fin 5)) :
    v ∈ freqSyncSubspace sim5Omega ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv0, hv1, hv2⟩ ↦ ?_⟩
  · have h10 := toEuclideanLin_eq_of_mem_freqSyncSubspace hv 1 0
    have h20 := toEuclideanLin_eq_of_mem_freqSyncSubspace hv 2 0
    have eq1_0 : ((sim5Omega 1).toEuclideanLin v) 0 =
        ((sim5Omega 0).toEuclideanLin v) 0 := by rw [h10]
    have eq1_1 : ((sim5Omega 1).toEuclideanLin v) 1 =
        ((sim5Omega 0).toEuclideanLin v) 1 := by rw [h10]
    have eq2_0 : ((sim5Omega 2).toEuclideanLin v) 0 =
        ((sim5Omega 0).toEuclideanLin v) 0 := by rw [h20]
    rw [toEuclideanLin_apply, toEuclideanLin_apply, Fin.sum_univ_five, Fin.sum_univ_five]
      at eq1_0 eq1_1 eq2_0
    simp only [sim5Omega_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at eq1_0 eq1_1 eq2_0
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [freqSyncSubspace_eq_iInf_range_ker_mul_pow]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro s _ i _
    obtain ⟨hu0, hu1, hu2⟩ := sim5Omega_zero_pow_first_three_zero hv0 hv1 hv2 s
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_sub, LinearMap.sub_apply,
      sim5Omega_toEuclideanLin_of_first_three_zero i hu0 hu1 hu2,
      sim5Omega_toEuclideanLin_of_first_three_zero 0 hu0 hu1 hu2, sub_self]

/-- The fourth standard basis vector `e₃ = (0, 0, 0, 1, 0)` belongs to
`freqSyncSubspace sim5Omega`. -/
theorem single_three_mem_freqSyncSubspace_sim5Omega :
    EuclideanSpace.single (3 : Fin 5) (1 : ℝ) ∈ freqSyncSubspace sim5Omega := by
  rw [mem_freqSyncSubspace_sim5Omega_iff]; simp

/-- The fifth standard basis vector `e₄ = (0, 0, 0, 0, 1)` belongs to
`freqSyncSubspace sim5Omega`. -/
theorem single_four_mem_freqSyncSubspace_sim5Omega :
    EuclideanSpace.single (4 : Fin 5) (1 : ℝ) ∈ freqSyncSubspace sim5Omega := by
  rw [mem_freqSyncSubspace_sim5Omega_iff]; simp

private lemma sim5Omega_span_and_rank :
    freqSyncSubspace sim5Omega =
        Submodule.span ℝ {EuclideanSpace.single 3 1, EuclideanSpace.single 4 1} ∧
      Module.rank ℝ (freqSyncSubspace sim5Omega) = 2 := by
  refine eq_span_and_rank_eq_two single_three_mem_freqSyncSubspace_sim5Omega
    single_four_mem_freqSyncSubspace_sim5Omega (fun v ↦ ![v 3, v 4])
    (fun c ↦ ?_) (fun v hv ↦ ?_)
  · ext i; fin_cases i <;> simp
  · obtain ⟨hv0, hv1, hv2⟩ := (mem_freqSyncSubspace_sim5Omega_iff v).mp hv
    ext idx; fin_cases idx <;> simp [hv0, hv1, hv2]

/-- `freqSyncSubspace sim5Omega` equals `span {e₃, e₄}`. -/
theorem freqSyncSubspace_sim5Omega_eq_span :
    freqSyncSubspace sim5Omega =
      Submodule.span ℝ {EuclideanSpace.single 3 1, EuclideanSpace.single 4 1} :=
  sim5Omega_span_and_rank.1

/-- `freqSyncSubspace sim5Omega` has dimension `2` over `ℝ`. -/
theorem rank_freqSyncSubspace_sim5Omega :
    Module.rank ℝ (freqSyncSubspace sim5Omega) = 2 :=
  sim5Omega_span_and_rank.2

/-- `freqSyncSubspace sim5Omega` has strictly positive dimension over `ℝ`. -/
theorem rank_freqSyncSubspace_sim5Omega_pos :
    0 < Module.rank ℝ (freqSyncSubspace sim5Omega) := by
  rw [rank_freqSyncSubspace_sim5Omega]; norm_num

/-- Concrete five-agent initial configuration on the unit sphere in `EuclideanSpace ℝ (Fin 5)` with
pairwise distinct states having nonzero components in the first three coordinates (hence outside
`freqSyncSubspace sim5Omega`) and strictly positive fourth coordinate. -/
noncomputable def sim5Init : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
  ![(WithLp.equiv 2 (Fin 5 → ℝ)).symm ![3 / 5, 0, 0, 4 / 5, 0],
    (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, 3 / 5, 0, 4 / 5, 0],
    (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, 0, 2 / 3, 2 / 3, 1 / 3],
    (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![-2 / 3, 1 / 3, 0, 2 / 3, 0],
    (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, -2 / 3, 0, 1 / 3, -2 / 3]]

/-- Defining formula for `Papers.arxiv_2208_09995.sim5Init`. -/
theorem sim5Init_def :
    sim5Init =
      ![(WithLp.equiv 2 (Fin 5 → ℝ)).symm ![3 / 5, 0, 0, 4 / 5, 0],
        (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, 3 / 5, 0, 4 / 5, 0],
        (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, 0, 2 / 3, 2 / 3, 1 / 3],
        (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![-2 / 3, 1 / 3, 0, 2 / 3, 0],
        (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![0, -2 / 3, 0, 1 / 3, -2 / 3]] := by rfl

@[simp, grind =]
theorem sim5Init_apply (k i : Fin 5) :
    sim5Init k i =
      (![![3 / 5, 0, 0, 4 / 5, 0],
         ![0, 3 / 5, 0, 4 / 5, 0],
         ![0, 0, 2 / 3, 2 / 3, 1 / 3],
         ![-2 / 3, 1 / 3, 0, 2 / 3, 0],
         ![0, -2 / 3, 0, 1 / 3, -2 / 3]] : Fin 5 → Fin 5 → ℝ) k i := by
  fin_cases k <;> rfl

/-- Every initial oscillator state in `sim5Init` lies on the unit sphere. -/
theorem norm_sim5Init (i : Fin 5) : ‖sim5Init i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]
  fin_cases i <;> simp <;> norm_num

/-- All five initial oscillator states in `sim5Init` are pairwise distinct. -/
theorem injective_sim5Init : Function.Injective sim5Init := by
  intro i j h
  have h0 : sim5Init i 0 = sim5Init j 0 := by rw [h]
  have h1 : sim5Init i 1 = sim5Init j 1 := by rw [h]
  have h2 : sim5Init i 2 = sim5Init j 2 := by rw [h]
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢ <;> linarith

/-- `sim5Init 0` and `sim5Init 1` are distinct, so `sim5Init` is not initially synchronized. -/
theorem sim5Init_zero_ne_one : sim5Init 0 ≠ sim5Init 1 :=
  fun h ↦ absurd (injective_sim5Init h) (by decide)

/-- None of the five initial vectors in `sim5Init` lies in `freqSyncSubspace sim5Omega`. -/
theorem sim5Init_notMem_freqSyncSubspace (i : Fin 5) :
    sim5Init i ∉ freqSyncSubspace sim5Omega := by
  rw [mem_freqSyncSubspace_sim5Omega_iff]
  fin_cases i <;> simp

/-- Every initial vector in `sim5Init` has strictly positive inner product with the fourth standard
basis vector `e₃ = EuclideanSpace.single 3 1`. -/
theorem inner_single_three_sim5Init_pos (i : Fin 5) :
    0 < inner ℝ (EuclideanSpace.single (3 : Fin 5) (1 : ℝ)) (sim5Init i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;> simp

end Dim5Example

end Papers.arxiv_2208_09995
