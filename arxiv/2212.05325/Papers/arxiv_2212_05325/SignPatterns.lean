module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs
public import Papers.arxiv_2212_05325.Subgroups
public import Papers.arxiv_2212_05325.WalshFourier

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permutations, Linear Solution Transforms, and the 128 Sign Patterns on $\mathbb{Z}_2^3$

This module formalizes the index permutations $\sigma_1, \ldots, \sigma_7$ mapping $K_1$ onto
$K_1, \ldots, K_7$ (`eq8`), the linear solution transforms $c^{(K)}$ and $d^{(K)}$ (`eq9`)
together with their $\sigma_k$-equivariance, the annihilator characters $y_K$ of subgroups
$K \in \mathfrak{A}_2$, and the complete classification of the $2^7 = 128$ normalized sign
patterns on $\mathbb{Z}_2^3$ into the four disjoint families $\mathcal{A}, \mathcal{B},
\mathcal{C}_K, \mathcal{D}_K$.

## Main declarations

* `permSigma`, `subgroupK`, `subgroupK_mem_A2`, `permSigma_maps_K₁`, `permSigma_add`:
  indexed subgroups $K_1, \ldots, K_7$ and explicit permutations $\sigma_k$ (`eq8`).
* `coeffC`, `coeffC_def`, `coeffD`, `coeffD_def`, `coeffC_K₁_eq`, `coeffC_perm_eq`,
  `coeffD_perm_eq`: linear solution transforms (`eq9`) and permutation equivariance.
* `IsNormalizedSignPattern`, `annihilatorElem`, `mem_iff_z2Sign_annihilatorElem`,
  `sum_subgroupCarrier_z2Sign`, `annihilatorElem_injOn_A2`, `exists_mem_A2_annihilatorElem_eq`:
  annihilators of $\mathfrak{A}_2$ subgroups and their Walsh-Hadamard sums.
* `signPatternA`, `signPatternB`, `signPatternC`, `signPatternD`, `signPattern_classification`:
  disjoint classification of all $128$ normalized sign patterns on $\mathbb{Z}_2^3$.

## Source correspondence

* `main.tex`, Section 2 (`eq3`, lines 188–202) and Section 5
  (`eq8`, `eq9`, lines 920–970).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

section Z2CubeTables

private lemma cubeElem_inj : Function.Injective cubeElem :=
  Function.LeftInverse.injective cubeIndex_cubeElem
private lemma x₀_eq_zero : x₀ = 0 := by rw [x₀_def]; decide
private lemma zero_eq_cubeElem : (0 : Z2Cube) = cubeElem 0 :=
  x₀_eq_zero.symm.trans (cubeElem_def 0).symm

private def cubeAddTable : Array (Array (Fin 8)) :=
  #[#[0, 1, 2, 3, 4, 5, 6, 7], #[1, 0, 4, 5, 2, 3, 7, 6],
    #[2, 4, 0, 6, 1, 7, 3, 5], #[3, 5, 6, 0, 7, 1, 2, 4],
    #[4, 2, 1, 7, 0, 6, 5, 3], #[5, 3, 7, 1, 6, 0, 4, 2],
    #[6, 7, 3, 2, 5, 4, 0, 1], #[7, 6, 5, 4, 3, 2, 1, 0]]

private lemma cubeElem_add_eq (i j : Fin 8) :
    cubeElem i + cubeElem j = cubeElem ((cubeAddTable[i.1]!)[j.1]!) := by
  fin_cases i <;> fin_cases j <;>
    simp only [cubeElem_def, x₀_def, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, x₆_def, x₇_def] <;>
    decide

private def z2SignTable : Array (Array ℤ) :=
  #[#[1,  1,  1,  1,  1,  1,  1,  1], #[1, -1,  1,  1, -1, -1,  1, -1],
    #[1,  1, -1,  1, -1,  1, -1, -1], #[1,  1,  1, -1,  1, -1, -1, -1],
    #[1, -1, -1,  1,  1, -1, -1,  1], #[1, -1,  1, -1, -1,  1, -1,  1],
    #[1,  1, -1, -1, -1, -1,  1,  1], #[1, -1, -1, -1,  1,  1,  1, -1]]

private lemma z2Sign_cubeElem_eq (i j : Fin 8) :
    z2Sign (cubeElem i) (cubeElem j) = ((z2SignTable[i.1]!)[j.1]! : ℝ) := by
  have hdec : (if ∑ k : Fin 3, cubeElem i k * cubeElem j k = 0 then (1 : ℤ) else -1) =
      (z2SignTable[i.1]!)[j.1]! := by
    fin_cases i <;> fin_cases j <;>
      simp only [cubeElem_def, x₀_def, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, x₆_def, x₇_def] <;>
      decide
  rw [z2Sign_def, ← hdec]; by_cases h : ∑ k : Fin 3, cubeElem i k * cubeElem j k = 0 <;> simp [h]

end Z2CubeTables

section SubgroupsAndTransforms

/-- Explicit index permutations $\sigma_1, \ldots, \sigma_7$ (`eq8`) mapping $K_1$ onto
$K_1, \ldots, K_7$. -/
def permSigma : Fin 7 → Equiv.Perm (Fin 8)
  | 0 => 1
  | 1 => Equiv.swap 1 2 * Equiv.swap 5 6 | 2 => Equiv.swap 1 3 * Equiv.swap 4 6
  | 3 => Equiv.swap 1 2 * Equiv.swap 3 7 | 4 => Equiv.swap 2 4 * Equiv.swap 6 7
  | 5 => Equiv.swap 3 5 * Equiv.swap 6 7 | 6 => Equiv.swap 2 4 * Equiv.swap 3 5

theorem permSigma_def :
    permSigma = fun k : Fin 7 ↦ match k with
      | 0 => 1
      | 1 => Equiv.swap 1 2 * Equiv.swap 5 6 | 2 => Equiv.swap 1 3 * Equiv.swap 4 6
      | 3 => Equiv.swap 1 2 * Equiv.swap 3 7 | 4 => Equiv.swap 2 4 * Equiv.swap 6 7
      | 5 => Equiv.swap 3 5 * Equiv.swap 6 7 | 6 => Equiv.swap 2 4 * Equiv.swap 3 5 := by
  funext k; fin_cases k <;> rfl

@[simp] theorem permSigma_zero : permSigma 0 = 1 := by rw [permSigma_def]
@[simp] theorem permSigma_one :
    permSigma 1 = Equiv.swap 1 2 * Equiv.swap 5 6 := by rw [permSigma_def]
@[simp] theorem permSigma_two :
    permSigma 2 = Equiv.swap 1 3 * Equiv.swap 4 6 := by rw [permSigma_def]
@[simp] theorem permSigma_three :
    permSigma 3 = Equiv.swap 1 2 * Equiv.swap 3 7 := by rw [permSigma_def]
@[simp] theorem permSigma_four :
    permSigma 4 = Equiv.swap 2 4 * Equiv.swap 6 7 := by rw [permSigma_def]
@[simp] theorem permSigma_five :
    permSigma 5 = Equiv.swap 3 5 * Equiv.swap 6 7 := by rw [permSigma_def]
@[simp] theorem permSigma_six :
    permSigma 6 = Equiv.swap 2 4 * Equiv.swap 3 5 := by rw [permSigma_def]

/-- Indexed list of the seven subgroups $K_1, \ldots, K_7 \in \mathfrak{A}_2$ (`eq3`). -/
def subgroupK : Fin 7 → AddSubgroup Z2Cube
  | 0 => K₁ | 1 => K₂ | 2 => K₃ | 3 => K₄ | 4 => K₅ | 5 => K₆ | 6 => K₇

theorem subgroupK_def :
    subgroupK = fun k : Fin 7 ↦ match k with
      | 0 => K₁ | 1 => K₂ | 2 => K₃ | 3 => K₄ | 4 => K₅ | 5 => K₆ | 6 => K₇ := by
  funext k; fin_cases k <;> rfl

@[simp] theorem subgroupK_zero : subgroupK 0 = K₁ := by rw [subgroupK_def]
@[simp] theorem subgroupK_one : subgroupK 1 = K₂ := by rw [subgroupK_def]
@[simp] theorem subgroupK_two : subgroupK 2 = K₃ := by rw [subgroupK_def]
@[simp] theorem subgroupK_three : subgroupK 3 = K₄ := by rw [subgroupK_def]
@[simp] theorem subgroupK_four : subgroupK 4 = K₅ := by rw [subgroupK_def]
@[simp] theorem subgroupK_five : subgroupK 5 = K₆ := by rw [subgroupK_def]
@[simp] theorem subgroupK_six : subgroupK 6 = K₇ := by rw [subgroupK_def]

instance instDecidableMemSubgroupK : (k : Fin 7) → DecidablePred (· ∈ subgroupK k)
  | 0 => inferInstanceAs (DecidablePred (· ∈ K₁)) | 1 => inferInstanceAs (DecidablePred (· ∈ K₂))
  | 2 => inferInstanceAs (DecidablePred (· ∈ K₃)) | 3 => inferInstanceAs (DecidablePred (· ∈ K₄))
  | 4 => inferInstanceAs (DecidablePred (· ∈ K₅)) | 5 => inferInstanceAs (DecidablePred (· ∈ K₆))
  | 6 => inferInstanceAs (DecidablePred (· ∈ K₇))

/-- Every indexed subgroup $K_1, \ldots, K_7$ belongs to $\mathfrak{A}_2$. -/
theorem subgroupK_mem_A2 (k : Fin 7) : subgroupK k ∈ A2 := by
  rw [subgroupK_def]; fin_cases k <;> dsimp only <;>
    (first | exact K₁_mem_A2 | exact K₂_mem_A2 | exact K₃_mem_A2 | exact K₄_mem_A2 |
      exact K₅_mem_A2 | exact K₆_mem_A2 | exact K₇_mem_A2)

private def subgroupKTable : Array (Array Bool) :=
  #[#[true, false, true, true, false, false, true, false],
    #[true, true, false, true, false, true, false, false],
    #[true, true, true, false, true, false, false, false],
    #[true, true, false, false, false, false, true, true],
    #[true, false, false, true, true, false, false, true],
    #[true, false, true, false, false, true, false, true],
    #[true, false, false, false, true, true, true, false]]

private lemma mem_subgroupK_cubeElem_iff (k : Fin 7) (i : Fin 8) :
    cubeElem i ∈ subgroupK k ↔ (subgroupKTable[k.1]!)[i.1]! = true := by
  have ⟨h0, h1, h2, h3⟩ : x₀ = cubeElem 0 ∧ x₁ = cubeElem 1 ∧ x₂ = cubeElem 2 ∧ x₃ = cubeElem 3 :=
    ⟨(cubeElem_def 0).symm, (cubeElem_def 1).symm, (cubeElem_def 2).symm, (cubeElem_def 3).symm⟩
  have ⟨h4, h5, h6, h7⟩ : x₄ = cubeElem 4 ∧ x₅ = cubeElem 5 ∧ x₆ = cubeElem 6 ∧ x₇ = cubeElem 7 :=
    ⟨(cubeElem_def 4).symm, (cubeElem_def 5).symm, (cubeElem_def 6).symm, (cubeElem_def 7).symm⟩
  rw [subgroupK_def]; fin_cases k <;> dsimp only
  · rw [mem_K₁_iff, h0, h2, h3, h6]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide
  · rw [mem_K₂_iff, h0, h1, h3, h5]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide
  · rw [mem_K₃_iff, h0, h1, h2, h4]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide
  · rw [mem_K₄_iff, h0, h1, h6, h7]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide
  · rw [mem_K₅_iff, h0, h3, h4, h7]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide
  · rw [mem_K₆_iff, h0, h2, h5, h7]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide
  · rw [mem_K₇_iff, h0, h4, h5, h6]; simp only [cubeElem_inj.eq_iff]; fin_cases i <;> decide

/-- Each permutation $\sigma_k$ maps $K_1$ onto $K_{k+1}$. -/
theorem permSigma_maps_K₁ (k : Fin 7) (i : Fin 8) :
    cubeElem i ∈ K₁ ↔ cubeElem (permSigma k i) ∈ subgroupK k := by
  rw [← subgroupK_zero, mem_subgroupK_cubeElem_iff, mem_subgroupK_cubeElem_iff]
  fin_cases k <;> fin_cases i <;> decide

/-- Additivity compatibility of the index permutations $\sigma_k$ on $\mathbb{Z}_2^3$. -/
theorem permSigma_add (k : Fin 7) (i j : Fin 8) :
    cubeElem (permSigma k i) + cubeElem (permSigma k j) =
      cubeElem (permSigma k (cubeIndex (cubeElem i + cubeElem j))) := by
  rw [cubeElem_add_eq, cubeElem_add_eq, cubeIndex_cubeElem]
  congr 1; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

/-- Subgroup-averaged linear transform $c^{(K)}_x = \frac{1}{2}\sum_{w \in K} a_{x+w} - a_x$
(`eq9`) generating the solution family $\mathcal{C}_K$. -/
noncomputable def coeffC (K : AddSubgroup Z2Cube) (a : Z2Cube → ℝ) (x : Z2Cube) : ℝ :=
  (∑ w ∈ subgroupCarrier K, a (x + w)) / 2 - a x

theorem coeffC_def (K : AddSubgroup Z2Cube) (a : Z2Cube → ℝ) (x : Z2Cube) :
    coeffC K a x = (∑ w ∈ subgroupCarrier K, a (x + w)) / 2 - a x := by rfl

/-- Complementary linear transform $d^{(K)}_x = \frac{1}{4} - c^{(K)}_x$ generating the
solution family $\mathcal{D}_K$. -/
noncomputable def coeffD (K : AddSubgroup Z2Cube) (a : Z2Cube → ℝ) (x : Z2Cube) : ℝ :=
  1 / 4 - coeffC K a x

theorem coeffD_def (K : AddSubgroup Z2Cube) (a : Z2Cube → ℝ) (x : Z2Cube) :
    coeffD K a x = 1 / 4 - coeffC K a x := by rfl

/-- Explicit coordinate formulas (`eq9`) for `coeffC K₁`. -/
theorem coeffC_K₁_eq (a : Z2Cube → ℝ) :
    coeffC K₁ a x₀ = (-a x₀ + a x₂ + a x₃ + a x₆) / 2 ∧
    coeffC K₁ a x₁ = (-a x₁ + a x₄ + a x₅ + a x₇) / 2 ∧
    coeffC K₁ a x₂ = (a x₀ - a x₂ + a x₃ + a x₆) / 2 ∧
    coeffC K₁ a x₃ = (a x₀ + a x₂ - a x₃ + a x₆) / 2 ∧
    coeffC K₁ a x₄ = (a x₁ - a x₄ + a x₅ + a x₇) / 2 ∧
    coeffC K₁ a x₅ = (a x₁ + a x₄ - a x₅ + a x₇) / 2 ∧
    coeffC K₁ a x₆ = (a x₀ + a x₂ + a x₃ - a x₆) / 2 ∧
    coeffC K₁ a x₇ = (a x₁ + a x₄ + a x₅ - a x₇) / 2 := by
  simp only [coeffC_def, subgroupCarrier_K₁]
  have h0236 : x₀ ∉ ({x₂, x₃, x₆} : Finset Z2Cube) ∧
      x₂ ∉ ({x₃, x₆} : Finset Z2Cube) ∧ x₃ ≠ x₆ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, x₀_def, x₂_def, x₃_def, x₆_def]; decide
  simp_rw [Finset.sum_insert h0236.1, Finset.sum_insert h0236.2.1,
    Finset.sum_insert (Finset.notMem_singleton.mpr h0236.2.2), Finset.sum_singleton]
  have hadd :
      (x₀ + x₀ = x₀ ∧ x₀ + x₂ = x₂ ∧ x₀ + x₃ = x₃ ∧ x₀ + x₆ = x₆) ∧
      (x₁ + x₀ = x₁ ∧ x₁ + x₂ = x₄ ∧ x₁ + x₃ = x₅ ∧ x₁ + x₆ = x₇) ∧
      (x₂ + x₀ = x₂ ∧ x₂ + x₂ = x₀ ∧ x₂ + x₃ = x₆ ∧ x₂ + x₆ = x₃) ∧
      (x₃ + x₀ = x₃ ∧ x₃ + x₂ = x₆ ∧ x₃ + x₃ = x₀ ∧ x₃ + x₆ = x₂) ∧
      (x₄ + x₀ = x₄ ∧ x₄ + x₂ = x₁ ∧ x₄ + x₃ = x₇ ∧ x₄ + x₆ = x₅) ∧
      (x₅ + x₀ = x₅ ∧ x₅ + x₂ = x₇ ∧ x₅ + x₃ = x₁ ∧ x₅ + x₆ = x₄) ∧
      (x₆ + x₀ = x₆ ∧ x₆ + x₂ = x₃ ∧ x₆ + x₃ = x₂ ∧ x₆ + x₆ = x₀) ∧
      (x₇ + x₀ = x₇ ∧ x₇ + x₂ = x₅ ∧ x₇ + x₃ = x₄ ∧ x₇ + x₆ = x₁) := by
    simp only [x₀_def, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, x₆_def, x₇_def]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hadd] <;> ring

/-- Equivariance of `coeffC` under the permutations $\sigma_k$ (`eq8`): applying $\sigma_k$ to
both $a$ and $c$ in `coeffC K₁` yields `coeffC (subgroupK k)`. -/
theorem coeffC_perm_eq (k : Fin 7) (a : Z2Cube → ℝ) (i : Fin 8) :
    coeffC (subgroupK k) a (cubeElem (permSigma k i)) =
      coeffC K₁ (fun x ↦ a (cubeElem (permSigma k (cubeIndex x)))) (cubeElem i) := by
  simp only [coeffC_def]
  have hsum : ∑ w ∈ subgroupCarrier (subgroupK k), a (cubeElem (permSigma k i) + w) =
      ∑ w ∈ subgroupCarrier K₁,
        a (cubeElem (permSigma k (cubeIndex (cubeElem i + w)))) :=
    Finset.sum_bij (fun w _ ↦ cubeElem ((permSigma k).symm (cubeIndex w)))
      (fun w hw ↦ (mem_subgroupCarrier_iff _ _).mpr ((permSigma_maps_K₁ k _).mpr
        (by simpa [Equiv.apply_symm_apply, cubeElem_cubeIndex] using
          (mem_subgroupCarrier_iff _ _).mp hw)))
      (fun _ _ _ _ heq ↦ by
        simpa [cubeElem_cubeIndex] using
          congrArg cubeElem ((permSigma k).symm.injective (cubeElem_inj heq)))
      (fun w hw ↦ ⟨cubeElem (permSigma k (cubeIndex w)), (mem_subgroupCarrier_iff _ _).mpr
        ((permSigma_maps_K₁ k _).mp (by simpa [cubeElem_cubeIndex] using
          (mem_subgroupCarrier_iff _ _).mp hw)),
        by simp [cubeIndex_cubeElem, Equiv.symm_apply_apply, cubeElem_cubeIndex]⟩)
      (fun w _ ↦ by rw [← permSigma_add, Equiv.apply_symm_apply, cubeElem_cubeIndex])
  rw [hsum, cubeIndex_cubeElem]

/-- Equivariance of `coeffD` under the permutations $\sigma_k$ (`eq8`). -/
theorem coeffD_perm_eq (k : Fin 7) (a : Z2Cube → ℝ) (i : Fin 8) :
    coeffD (subgroupK k) a (cubeElem (permSigma k i)) =
      coeffD K₁ (fun x ↦ a (cubeElem (permSigma k (cubeIndex x)))) (cubeElem i) := by
  simp only [coeffD_def, coeffC_perm_eq]

end SubgroupsAndTransforms

section SignPatterns128

/-- A normalized sign pattern on $\mathbb{Z}_2^3$ satisfies $\varepsilon(0) = 1$ and
$\varepsilon(y) \in \{1, -1\}$ for all $y \in \mathbb{Z}_2^3$. -/
def IsNormalizedSignPattern (ε : Z2Cube → ℝ) : Prop :=
  ε 0 = 1 ∧ ∀ y : Z2Cube, ε y = 1 ∨ ε y = -1

theorem isNormalizedSignPattern_iff (ε : Z2Cube → ℝ) :
    IsNormalizedSignPattern ε ↔ ε 0 = 1 ∧ ∀ y : Z2Cube, ε y = 1 ∨ ε y = -1 := Iff.rfl

/-- The unique nonzero character $y_K \in \mathbb{Z}_2^3$ orthogonal to a subgroup
$K \in \mathfrak{A}_2$. -/
noncomputable def annihilatorElem (K : AddSubgroup Z2Cube) : Z2Cube := by
  classical
  exact if h : ∃ y : Z2Cube, y ≠ 0 ∧ ∀ w ∈ K, z2Sign w y = 1 then h.choose else 0

/-- Every subgroup $K \in \mathfrak{A}_2$ is one of $K_1, \ldots, K_7$ (`eq3`). -/
theorem mem_A2_iff_exists_subgroupK {K : AddSubgroup Z2Cube} :
    K ∈ A2 ↔ ∃ k : Fin 7, K = subgroupK k := by
  rw [mem_A2_iff]; refine ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
        exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  · rw [hk, subgroupK_def]; fin_cases k <;> simp

private def annihilatorIdx : Fin 7 → Fin 8
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 7

private def annihilatorK (k : Fin 7) : Z2Cube := cubeElem (annihilatorIdx k)

private lemma annihilatorK_spec (k : Fin 7) :
    annihilatorK k ≠ 0 ∧ ∀ w ∈ subgroupK k, z2Sign w (annihilatorK k) = 1 := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [zero_eq_cubeElem]; dsimp only [annihilatorK]; rw [cubeElem_inj.ne_iff]
    fin_cases k <;> decide
  · rw [← cubeElem_cubeIndex w] at hw ⊢; generalize cubeIndex w = i at hw ⊢
    rw [mem_subgroupK_cubeElem_iff] at hw
    dsimp only [annihilatorK]; rw [z2Sign_cubeElem_eq]; norm_cast; revert hw
    fin_cases k <;> fin_cases i <;> decide

private lemma annihilatorElem_spec {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    annihilatorElem K ≠ 0 ∧ ∀ w ∈ K, z2Sign w (annihilatorElem K) = 1 := by
  have h : ∃ y : Z2Cube, y ≠ 0 ∧ ∀ w ∈ K, z2Sign w y = 1 := by
    rcases mem_A2_iff_exists_subgroupK.mp hK with ⟨k, rfl⟩
    exact ⟨annihilatorK k, annihilatorK_spec k⟩
  unfold annihilatorElem; split_ifs; exact h.choose_spec

/-- The annihilator character $y_K$ of $K \in \mathfrak{A}_2$ is nonzero. -/
theorem annihilatorElem_ne_zero {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    annihilatorElem K ≠ 0 := (annihilatorElem_spec hK).1

/-- Every element of $K \in \mathfrak{A}_2$ pairs trivially with $y_K$. -/
theorem z2Sign_annihilatorElem_of_mem {K : AddSubgroup Z2Cube} (hK : K ∈ A2)
    {w : Z2Cube} (hw : w ∈ K) : z2Sign w (annihilatorElem K) = 1 :=
  (annihilatorElem_spec hK).2 w hw

private lemma annihilatorElem_subgroupK (k : Fin 7) :
    annihilatorElem (subgroupK k) = annihilatorK k := by
  have hne := annihilatorElem_ne_zero (subgroupK_mem_A2 k)
  have hmem : ∀ i : Fin 8, cubeElem i ∈ subgroupK k →
      z2Sign (cubeElem i) (annihilatorElem (subgroupK k)) = 1 :=
    fun i hi ↦ z2Sign_annihilatorElem_of_mem (subgroupK_mem_A2 k) hi
  rw [zero_eq_cubeElem] at hne
  rw [← cubeElem_cubeIndex (annihilatorElem (subgroupK k))] at hne hmem ⊢
  generalize cubeIndex (annihilatorElem (subgroupK k)) = j at hne hmem ⊢
  simp_rw [mem_subgroupK_cubeElem_iff, z2Sign_cubeElem_eq] at hmem
  have hmem' : ∀ i : Fin 8, (subgroupKTable[k.1]!)[i.1]! = true →
      (z2SignTable[i.1]!)[j.1]! = 1 := fun i hi ↦ by exact_mod_cast hmem i hi
  dsimp only [annihilatorK]; rw [cubeElem_inj.eq_iff]; rw [cubeElem_inj.ne_iff] at hne
  fin_cases k <;> fin_cases j <;> first
    | rfl | exact absurd rfl hne
    | exact absurd (hmem' 1 rfl) (by decide) | exact absurd (hmem' 2 rfl) (by decide)
    | exact absurd (hmem' 3 rfl) (by decide) | exact absurd (hmem' 4 rfl) (by decide)
    | exact absurd (hmem' 5 rfl) (by decide) | exact absurd (hmem' 6 rfl) (by decide)

/-- Membership characterization $w \in K \iff (w, y_K) = 1$ for $K \in \mathfrak{A}_2$. -/
theorem mem_iff_z2Sign_annihilatorElem {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (w : Z2Cube) :
    w ∈ K ↔ z2Sign w (annihilatorElem K) = 1 := by
  rcases mem_A2_iff_exists_subgroupK.mp hK with ⟨k, rfl⟩
  rw [annihilatorElem_subgroupK, ← cubeElem_cubeIndex w]; generalize cubeIndex w = i
  rw [mem_subgroupK_cubeElem_iff]; dsimp only [annihilatorK]; rw [z2Sign_cubeElem_eq]
  have hcast : ∀ a : ℤ, (a : ℝ) = 1 ↔ a = 1 := by exact_mod_cast fun a ↦ Iff.rfl
  rw [hcast]; fin_cases k <;> fin_cases i <;> decide

/-- Character sum of $y \in \mathbb{Z}_2^3$ over $K \in \mathfrak{A}_2$: equals $4$ when
$y \in \{0, y_K\}$ and $0$ otherwise. -/
theorem sum_subgroupCarrier_z2Sign {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (y : Z2Cube) :
    ∑ w ∈ subgroupCarrier K, z2Sign w y =
      if y = 0 ∨ y = annihilatorElem K then 4 else 0 := by
  classical
  rcases mem_A2_iff_exists_subgroupK.mp hK with ⟨k, rfl⟩
  rw [annihilatorElem_subgroupK, ← cubeElem_cubeIndex y]; generalize cubeIndex y = i
  have hsum : ∑ w ∈ subgroupCarrier (subgroupK k), z2Sign w (cubeElem i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ (subgroupKTable[k.1]!)[j.1]! = true),
        ((z2SignTable[j.1]!)[i.1]! : ℝ) := by
    refine Finset.sum_bij (fun w _ ↦ cubeIndex w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_subgroupK_cubeElem_iff k _).mp
        (by rwa [cubeElem_cubeIndex, ← mem_subgroupCarrier_iff])⟩)
      (fun _ _ _ _ heq ↦ by simpa [cubeElem_cubeIndex] using congrArg cubeElem heq)
      (fun j hj ↦ ⟨cubeElem j, (mem_subgroupCarrier_iff _ _).mpr
        ((mem_subgroupK_cubeElem_iff k j).mpr (Finset.mem_filter.mp hj).2), cubeIndex_cubeElem j⟩)
      (fun w _ ↦ by conv_lhs => rw [← cubeElem_cubeIndex w]; exact z2Sign_cubeElem_eq _ i)
  have heq_ite : (if cubeElem i = 0 ∨ cubeElem i = annihilatorK k then (4 : ℝ) else 0) =
      ((if i = 0 ∨ i = annihilatorIdx k then (4 : ℤ) else 0 : ℤ) : ℝ) := by
    have hiff : (cubeElem i = 0 ∨ cubeElem i = annihilatorK k) ↔
        (i = 0 ∨ i = annihilatorIdx k) := by
      simp [zero_eq_cubeElem, annihilatorK, cubeElem_inj.eq_iff]
    by_cases h2 : i = 0 ∨ i = annihilatorIdx k <;> simp [hiff, h2]
  rw [hsum, heq_ite]; norm_cast; fin_cases k <;> fin_cases i <;> decide

/-- The map $K \mapsto y_K$ is injective on $\mathfrak{A}_2$. -/
theorem annihilatorElem_injOn_A2 :
    Set.InjOn annihilatorElem (A2 : Set (AddSubgroup Z2Cube)) := by
  intro K₁ hK₁ K₂ hK₂ heq
  rcases mem_A2_iff_exists_subgroupK.mp hK₁ with ⟨k₁, rfl⟩
  rcases mem_A2_iff_exists_subgroupK.mp hK₂ with ⟨k₂, rfl⟩
  rw [annihilatorElem_subgroupK, annihilatorElem_subgroupK] at heq
  dsimp only [annihilatorK] at heq; rw [cubeElem_inj.eq_iff] at heq
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd heq (by decide)

/-- Every nonzero element $y \in \mathbb{Z}_2^3$ is $y_K$ for some $K \in \mathfrak{A}_2$. -/
theorem exists_mem_A2_annihilatorElem_eq {y : Z2Cube} (hy : y ≠ 0) :
    ∃ K ∈ A2, annihilatorElem K = y := by
  rw [zero_eq_cubeElem, ← cubeElem_cubeIndex y, cubeElem_inj.ne_iff] at hy
  rw [← cubeElem_cubeIndex y]; generalize cubeIndex y = i at hy ⊢
  have h (k : Fin 7) : ∃ K ∈ A2, annihilatorElem K = annihilatorK k :=
    ⟨subgroupK k, subgroupK_mem_A2 k, annihilatorElem_subgroupK k⟩
  fin_cases i <;>
    (first | exact absurd rfl hy | exact h 0 | exact h 1 | exact h 2 |
      exact h 4 | exact h 5 | exact h 3 | exact h 6)

/-- Sign pattern in family $\mathcal{A}$ indexed by $x_j \in \mathbb{Z}_2^3$:
$\varepsilon(y) = (x_j, y)$. -/
def signPatternA (x_j : Z2Cube) (y : Z2Cube) : ℝ := z2Sign x_j y

theorem signPatternA_def (x_j y : Z2Cube) : signPatternA x_j y = z2Sign x_j y := by rfl

/-- Sign pattern in family $\mathcal{B}$ indexed by $x_j \in \mathbb{Z}_2^3$:
$\varepsilon(0) = 1$ and $\varepsilon(y) = -(x_j, y)$ for $y \neq 0$. -/
def signPatternB (x_j : Z2Cube) (y : Z2Cube) : ℝ := if y = 0 then 1 else -z2Sign x_j y

theorem signPatternB_def (x_j y : Z2Cube) :
    signPatternB x_j y = if y = 0 then 1 else -z2Sign x_j y := by rfl

/-- Sign pattern in family $\mathcal{C}_K$ indexed by $K \in \mathfrak{A}_2$ and
$x_j \in \mathbb{Z}_2^3$. -/
noncomputable def signPatternC (K : AddSubgroup Z2Cube) (x_j : Z2Cube) (y : Z2Cube) : ℝ :=
  z2Sign x_j y * (if y = 0 ∨ y = annihilatorElem K then 1 else -1)

theorem signPatternC_def (K : AddSubgroup Z2Cube) (x_j y : Z2Cube) :
    signPatternC K x_j y = z2Sign x_j y * (if y = 0 ∨ y = annihilatorElem K then 1 else -1) := by
  rfl

/-- Sign pattern in family $\mathcal{D}_K$ indexed by $K \in \mathfrak{A}_2$ and
$x_j \in \mathbb{Z}_2^3$. -/
noncomputable def signPatternD (K : AddSubgroup Z2Cube) (x_j : Z2Cube) (y : Z2Cube) : ℝ :=
  if y = 0 then 1 else z2Sign x_j y * (if y = annihilatorElem K then -1 else 1)

theorem signPatternD_def (K : AddSubgroup Z2Cube) (x_j y : Z2Cube) :
    signPatternD K x_j y =
      if y = 0 then 1 else z2Sign x_j y * (if y = annihilatorElem K then -1 else 1) := by rfl

/-- Every sign pattern in family $\mathcal{A}$ is normalized. -/
theorem signPatternA_normalized (x_j : Z2Cube) : IsNormalizedSignPattern (signPatternA x_j) :=
  ⟨z2Sign_zero_right x_j, fun y ↦ z2Sign_eq_one_or_neg_one x_j y⟩

/-- Every sign pattern in family $\mathcal{B}$ is normalized. -/
theorem signPatternB_normalized (x_j : Z2Cube) : IsNormalizedSignPattern (signPatternB x_j) := by
  refine ⟨by simp [signPatternB_def], fun y ↦ ?_⟩; rw [signPatternB_def]; split_ifs
  · exact Or.inl rfl
  · rcases z2Sign_eq_one_or_neg_one x_j y with h | h <;> simp [h]

/-- Every sign pattern in family $\mathcal{C}_K$ is normalized. -/
theorem signPatternC_normalized (K : AddSubgroup Z2Cube) (x_j : Z2Cube) :
    IsNormalizedSignPattern (signPatternC K x_j) := by
  refine ⟨by simp [signPatternC_def], fun y ↦ ?_⟩; rw [signPatternC_def]
  rcases z2Sign_eq_one_or_neg_one x_j y with h | h <;> split_ifs <;> simp [h]

/-- Every sign pattern in family $\mathcal{D}_K$ is normalized. -/
theorem signPatternD_normalized (K : AddSubgroup Z2Cube) (x_j : Z2Cube) :
    IsNormalizedSignPattern (signPatternD K x_j) := by
  refine ⟨by simp [signPatternD_def], fun y ↦ ?_⟩; rw [signPatternD_def]
  rcases z2Sign_eq_one_or_neg_one x_j y with h | h <;> split_ifs <;> simp [h]

private lemma z2Sign_eq_iff (x₁ x₂ : Z2Cube) :
    (∀ y : Z2Cube, z2Sign x₁ y = z2Sign x₂ y) ↔ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl _; rfl⟩
  have hsum : ∑ y : Z2Cube, z2Sign (x₁ + x₂) y = 8 := by
    have hall : ∀ y : Z2Cube, z2Sign (x₁ + x₂) y = 1 := fun y ↦ by
      rw [z2Sign_add_left, h y, z2Sign_self_mul]
    rw [Finset.sum_congr rfl fun y _ ↦ hall y, Finset.sum_const, Finset.card_univ,
      Fintype.card_congr cubeElemEquiv.symm, Fintype.card_fin]; norm_num
  rw [sum_z2Sign_eq] at hsum; split_ifs at hsum with h0
  · exact by simpa using congrArg (fun w ↦ w + x₂) h0
  · norm_num at hsum

private lemma nonzero_neg_count_z2Sign (w : Z2Cube) :
    (Finset.univ.filter fun y : Z2Cube ↦ y ≠ 0 ∧ z2Sign w y = -1).card =
      if w = 0 then 0 else 4 := by
  rw [zero_eq_cubeElem, ← cubeElem_cubeIndex w]; generalize cubeIndex w = i
  have hite : (if cubeElem i = cubeElem 0 then (0 : ℕ) else 4) = if i = 0 then 0 else 4 := by
    simp [cubeElem_inj.eq_iff]
  have hbij : (Finset.univ.filter fun y : Z2Cube ↦ y ≠ cubeElem 0 ∧
        z2Sign (cubeElem i) y = -1).card =
      (Finset.univ.filter fun j : Fin 8 ↦ j ≠ 0 ∧ (z2SignTable[i.1]!)[j.1]! = -1).card := by
    refine Finset.card_bij (fun y _ ↦ cubeIndex y)
      (fun y hy ↦ by
        rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hys⟩
        rw [← cubeElem_cubeIndex y] at hy0 hys; rw [cubeElem_inj.ne_iff] at hy0
        rw [z2Sign_cubeElem_eq] at hys
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, by exact_mod_cast hys⟩)
      (fun _ _ _ _ heq ↦ by simpa [cubeElem_cubeIndex] using congrArg cubeElem heq)
      (fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj0, hjs⟩
        refine ⟨cubeElem j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubeElem_inj.ne_iff.mpr hj0, ?_⟩,
          cubeIndex_cubeElem j⟩
        rw [z2Sign_cubeElem_eq]; exact_mod_cast hjs)
  rw [hbij, hite]; fin_cases i <;> decide

/-- Complete classification of the $2^7 = 128$ normalized sign patterns on $\mathbb{Z}_2^3$:
every sign pattern with $\varepsilon(0) = 1$ and $\varepsilon(y) \in \{1, -1\}$ belongs to one of
the four pairwise disjoint families $\mathcal{A}$ ($8$), $\mathcal{B}$ ($8$), $\mathcal{C}_K$
($7 \times 8 = 56$), or $\mathcal{D}_K$ ($7 \times 8 = 56$). -/
theorem signPattern_classification (ε : Z2Cube → ℝ) (hε : IsNormalizedSignPattern ε) :
    (∃ x_j : Z2Cube, ε = signPatternA x_j) ∨
    (∃ x_j : Z2Cube, ε = signPatternB x_j) ∨
    (∃ K ∈ A2, ∃ x_j : Z2Cube, ε = signPatternC K x_j) ∨
    (∃ K ∈ A2, ∃ x_j : Z2Cube, ε = signPatternD K x_j) := by
  classical
  let U : Finset Z2Cube := Finset.univ.erase 0
  let toTuple (f : Z2Cube → ℝ) : U → Bool := fun y ↦ decide (f y.1 = 1)
  let SA : Finset (U → Bool) := Finset.univ.image (fun x ↦ toTuple (signPatternA x))
  let SB : Finset (U → Bool) := Finset.univ.image (fun x ↦ toTuple (signPatternB x))
  let SC : Finset (U → Bool) := (Finset.univ : Finset (Fin 7 × Z2Cube)).image
    fun p ↦ toTuple (signPatternC (subgroupK p.1) p.2)
  let SD : Finset (U → Bool) := (Finset.univ : Finset (Fin 7 × Z2Cube)).image
    fun p ↦ toTuple (signPatternD (subgroupK p.1) p.2)
  have htoTuple_eq : ∀ f₁ f₂ : Z2Cube → ℝ,
      IsNormalizedSignPattern f₁ → IsNormalizedSignPattern f₂ →
      toTuple f₁ = toTuple f₂ → f₁ = f₂ := fun f₁ f₂ hf₁ hf₂ heq ↦ by
    funext y; by_cases hy : y = 0
    · subst hy; rw [hf₁.1, hf₂.1]
    · have hb := congrFun heq ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩
      simp only [toTuple, decide_eq_decide] at hb
      rcases hf₁.2 y with h1 | h1 <;> rcases hf₂.2 y with h2 | h2
      · rw [h1, h2]
      · have : (1 : ℝ) = -1 := hb.mp h1 ▸ h2; norm_num at this
      · have : (1 : ℝ) = -1 := hb.mpr h2 ▸ h1; norm_num at this
      · rw [h1, h2]
  have hU_card : (Finset.univ : Finset U).card = 7 := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_congr cubeElemEquiv.symm, Fintype.card_fin]
  have hW_card : ∀ w : Z2Cube,
      (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1).card = if w = 0 then 0 else 4 := fun w ↦ by
    rw [← nonzero_neg_count_z2Sign w]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_erase.mp y.2).1, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦
        ⟨⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, Finset.mem_univ y⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩, rfl⟩)
  let falseCnt (g : U → Bool) : ℕ := (Finset.univ.filter fun y : U ↦ g y = false).card
  have hfalse_xor : ∀ (w : Z2Cube) (g : U → Bool),
      falseCnt (fun y ↦ xor (decide (z2Sign w y.1 = -1)) (g y)) +
        2 * (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1 ∧ g y = false).card =
        (if w = 0 then 0 else 4) + falseCnt g ∧
      (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1 ∧ g y = false).card ≤ falseCnt g ∧
      (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1 ∧ g y = false).card ≤
        (if w = 0 then 0 else 4) ∧
      (if w = 0 then 0 else 4) + falseCnt g ≤
        (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1 ∧ g y = false).card + 7 := by
    intro w g
    set c := (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1 ∧ g y = false).card
    set W := if w = 0 then 0 else 4
    set d := (Finset.univ.filter fun y : U ↦ z2Sign w y.1 = -1 ∧ g y = true).card
    have hp1 : falseCnt (fun y ↦ xor (decide (z2Sign w y.1 = -1)) (g y)) = d +
        (Finset.univ.filter fun y : U ↦ ¬ z2Sign w y.1 = -1 ∧ g y = false).card := by
      change (Finset.univ.filter fun y : U ↦
        xor (decide (z2Sign w y.1 = -1)) (g y) = false).card = _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h1 : z2Sign w y.1 = -1 <;> cases g y <;> simp [h1]
    have hpW : W = d + c := by
      dsimp only [W, d, c]; rw [← hW_card w, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1.2] at h2)]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases g y <;> simp
    have hpg : falseCnt g = c +
        (Finset.univ.filter fun y : U ↦ ¬ z2Sign w y.1 = -1 ∧ g y = false).card := by
      change (Finset.univ.filter fun y : U ↦ g y = false).card = _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h : z2Sign w y.1 = -1 <;> simp [h]
    have hc_le : c ≤ falseCnt g := Finset.card_le_card fun _ hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩
    have hd_le : d + falseCnt g ≤ 7 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
        (p := fun y : U ↦ g y = false)
      change falseCnt g + _ = _ at hpart; rw [hU_card] at hpart
      have hd_sub : d ≤ (Finset.univ.filter fun y : U ↦ ¬ g y = false).card :=
        Finset.card_le_card fun y hy ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hy).2.2]⟩
      omega
    exact ⟨by omega, hc_le, by omega, by omega⟩
  let baseB : U → Bool := fun _ ↦ false
  let baseC (k : Fin 7) : U → Bool := fun y ↦ decide (y.1 = annihilatorK k)
  let baseD (k : Fin 7) : U → Bool := fun y ↦ decide (y.1 ≠ annihilatorK k)
  have hfc_baseC : ∀ k : Fin 7, falseCnt (baseC k) = 6 := fun k ↦ by
    have haU : annihilatorK k ∈ U :=
      Finset.mem_erase.mpr ⟨(annihilatorK_spec k).1, Finset.mem_univ _⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
      (p := fun y : U ↦ baseC k y = false)
    have h1 : (Finset.univ.filter fun y : U ↦ ¬ baseC k y = false) = {⟨annihilatorK k, haU⟩} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, baseC, Bool.not_eq_false,
        decide_eq_true_eq, Finset.mem_singleton, Subtype.ext_iff]
    change falseCnt (baseC k) + _ = _ at hpart
    rw [h1, Finset.card_singleton, hU_card] at hpart; omega
  have hfc_baseD : ∀ k : Fin 7, falseCnt (baseD k) = 1 := fun k ↦ by
    have haU : annihilatorK k ∈ U :=
      Finset.mem_erase.mpr ⟨(annihilatorK_spec k).1, Finset.mem_univ _⟩
    have h1 : (Finset.univ.filter fun y : U ↦ baseD k y = false) = {⟨annihilatorK k, haU⟩} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, baseD,
        decide_eq_false_iff_not, ne_eq, not_not, Finset.mem_singleton, Subtype.ext_iff]
    change (Finset.univ.filter fun y : U ↦ baseD k y = false).card = 1
    rw [h1, Finset.card_singleton]
  have htuA : ∀ x : Z2Cube, toTuple (signPatternA x) =
      fun y : U ↦ xor (decide (z2Sign x y.1 = -1)) true := fun x ↦ by
    funext y; simp only [toTuple, signPatternA_def]
    rcases z2Sign_eq_one_or_neg_one x y.1 with h1 | h1 <;> rw [h1] <;> simp <;> norm_num
  have htuB : ∀ x : Z2Cube, toTuple (signPatternB x) =
      fun y : U ↦ xor (decide (z2Sign x y.1 = -1)) (baseB y) := fun x ↦ by
    funext y; have hy0 : y.1 ≠ 0 := (Finset.mem_erase.mp y.2).1
    simp only [toTuple, signPatternB_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy0, baseB]
    rcases z2Sign_eq_one_or_neg_one x y.1 with h1 | h1 <;> rw [h1] <;> simp; norm_num
  have htuC : ∀ (k : Fin 7) (x : Z2Cube), toTuple (signPatternC (subgroupK k) x) =
      fun y : U ↦ xor (decide (z2Sign x y.1 = -1)) (baseC k y) := fun k x ↦ by
    funext y; have hy0 : y.1 ≠ 0 := (Finset.mem_erase.mp y.2).1
    simp only [toTuple, signPatternC_def, annihilatorElem_subgroupK, baseC]
    rcases z2Sign_eq_one_or_neg_one x y.1 with h1 | h1 <;> rw [h1] <;>
      by_cases hyK : y.1 = annihilatorK k <;> simp [hy0, hyK] <;> norm_num
  have htuD : ∀ (k : Fin 7) (x : Z2Cube), toTuple (signPatternD (subgroupK k) x) =
      fun y : U ↦ xor (decide (z2Sign x y.1 = -1)) (baseD k y) := fun k x ↦ by
    funext y; have hy0 : y.1 ≠ 0 := (Finset.mem_erase.mp y.2).1
    simp only [toTuple, signPatternD_def, annihilatorElem_subgroupK,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy0, baseD]
    rcases z2Sign_eq_one_or_neg_one x y.1 with h1 | h1 <;> rw [h1] <;>
      by_cases hyK : y.1 = annihilatorK k <;> simp [hyK] <;> norm_num
  have hinjA : Function.Injective (fun x ↦ toTuple (signPatternA x)) := fun x₁ x₂ h ↦
    (z2Sign_eq_iff x₁ x₂).mp fun y ↦ congrFun
      (htoTuple_eq _ _ (signPatternA_normalized x₁) (signPatternA_normalized x₂) h) y
  have hinjB : Function.Injective (fun x ↦ toTuple (signPatternB x)) := fun x₁ x₂ h ↦ by
    have hf := htoTuple_eq _ _ (signPatternB_normalized x₁) (signPatternB_normalized x₂) h
    refine (z2Sign_eq_iff x₁ x₂).mp fun y ↦ ?_
    by_cases hy : y = 0
    · subst hy; simp
    · simpa [signPatternB_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy] using congrFun hf y
  have hxor_cancel : ∀ (x₁ x₂ : Z2Cube) (g₁ g₂ : U → Bool),
      (fun y : U ↦ xor (decide (z2Sign x₁ y.1 = -1)) (g₁ y)) =
        (fun y : U ↦ xor (decide (z2Sign x₂ y.1 = -1)) (g₂ y)) →
      (fun y : U ↦ xor (decide (z2Sign (x₁ + x₂) y.1 = -1)) (g₁ y)) = g₂ := by
    intro x₁ x₂ g₁ g₂ h; funext y; have hy := congrFun h y
    have hzx : decide (z2Sign (x₁ + x₂) y.1 = -1) =
        xor (decide (z2Sign x₁ y.1 = -1)) (decide (z2Sign x₂ y.1 = -1)) := by
      rw [z2Sign_add_left]
      rcases z2Sign_eq_one_or_neg_one x₁ y.1 with ha | ha <;>
        rcases z2Sign_eq_one_or_neg_one x₂ y.1 with hb | hb <;>
        · rw [ha, hb]; simp; norm_num
    rw [hzx]; generalize decide (z2Sign x₁ y.1 = -1) = b1 at hy ⊢
    generalize decide (z2Sign x₂ y.1 = -1) = b2 at hy ⊢
    revert hy; cases b1 <;> cases b2 <;> cases g₁ y <;> cases g₂ y <;> decide
  have hbase_self : ∀ (x : Z2Cube) (g₁ g₂ : U → Bool),
      (fun y : U ↦ xor (decide (z2Sign (x + x) y.1 = -1)) (g₁ y)) = g₂ → g₁ = g₂ := by
    intro x g₁ g₂ h; funext y; have hy := congrFun h y
    simp only [z2Pow_add_self, z2Sign_zero_left] at hy
    have h1 : decide ((1 : ℝ) = -1) = false := decide_eq_false (by norm_num)
    simpa [h1] using hy
  have hk_inj : ∀ k₁ k₂ : Fin 7, annihilatorK k₁ = annihilatorK k₂ → k₁ = k₂ := fun k₁ k₂ h ↦ by
    dsimp only [annihilatorK] at h; rw [cubeElem_inj.eq_iff] at h
    fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)
  have hinjC : Function.Injective
      (fun p : Fin 7 × Z2Cube ↦ toTuple (signPatternC (subgroupK p.1) p.2)) := by
    rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ h; dsimp only at h; rw [htuC, htuC] at h
    have heq_fn := hxor_cancel x₁ x₂ _ _ h
    obtain ⟨hc, _, _, hbd⟩ := hfalse_xor (x₁ + x₂) (baseC k₁)
    rw [heq_fn] at hc; rw [hfc_baseC k₁] at hc hbd; rw [hfc_baseC k₂] at hc
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hw : x₁ + x₂ ≠ 0 := fun h0 ↦ hne (by simpa using congrArg (fun z ↦ z + x₂) h0)
      split_ifs at hc hbd with h0
      · exact absurd h0 hw
      · omega
    subst hx_eq
    have hval := congrFun (hbase_self x₁ _ _ heq_fn)
      ⟨annihilatorK k₁, Finset.mem_erase.mpr ⟨(annihilatorK_spec k₁).1, Finset.mem_univ _⟩⟩
    dsimp only [baseC] at hval; rw [decide_eq_true rfl] at hval
    exact Prod.ext (hk_inj k₁ k₂ (of_decide_eq_true hval.symm)) rfl
  have hinjD : Function.Injective
      (fun p : Fin 7 × Z2Cube ↦ toTuple (signPatternD (subgroupK p.1) p.2)) := by
    rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ h; dsimp only at h; rw [htuD, htuD] at h
    have heq_fn := hxor_cancel x₁ x₂ _ _ h
    obtain ⟨hc, hle, _, _⟩ := hfalse_xor (x₁ + x₂) (baseD k₁)
    rw [heq_fn] at hc; rw [hfc_baseD k₁] at hc hle; rw [hfc_baseD k₂] at hc
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hw : x₁ + x₂ ≠ 0 := fun h0 ↦ hne (by simpa using congrArg (fun z ↦ z + x₂) h0)
      split_ifs at hc hle with h0
      · exact absurd h0 hw
      · omega
    subst hx_eq
    have hval := congrFun (hbase_self x₁ _ _ heq_fn)
      ⟨annihilatorK k₁, Finset.mem_erase.mpr ⟨(annihilatorK_spec k₁).1, Finset.mem_univ _⟩⟩
    dsimp only [baseD] at hval; rw [decide_eq_false (not_not.mpr rfl)] at hval
    exact Prod.ext (hk_inj k₁ k₂ (not_not.mp (of_decide_eq_false hval.symm))) rfl
  have hfc_true : falseCnt (fun _ : U ↦ true) = 0 := by
    change (Finset.univ.filter fun _ : U ↦ (true : Bool) = false).card = 0; simp
  have hfc_B : falseCnt baseB = 7 := by
    change (Finset.univ.filter fun _ : U ↦ (false : Bool) = false).card = 7; simpa using hU_card
  have hfcA : ∀ g ∈ SA, falseCnt g = 0 ∨ falseCnt g = 4 := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨x, _, rfl⟩; rw [htuA]
    obtain ⟨hc, hle, _, _⟩ := hfalse_xor x (fun _ ↦ true); rw [hfc_true] at hc hle
    by_cases hx : x = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hc; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hc; omega
  have hfcB : ∀ g ∈ SB, falseCnt g = 7 ∨ falseCnt g = 3 := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨x, _, rfl⟩; rw [htuB]
    obtain ⟨hc, _, hW, hbd⟩ := hfalse_xor x baseB
    rw [hfc_B] at hc hbd; split_ifs at hc hW hbd <;> omega
  have hfcC : ∀ g ∈ SC, falseCnt g = 6 ∨ falseCnt g = 4 ∨ falseCnt g = 2 := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨⟨k, x⟩, _, rfl⟩; dsimp only; rw [htuC]
    obtain ⟨hc, _, hW, hbd⟩ := hfalse_xor x (baseC k)
    rw [hfc_baseC k] at hc hbd; split_ifs at hc hW hbd <;> omega
  have hfcD : ∀ g ∈ SD, falseCnt g = 1 ∨ falseCnt g = 3 ∨ falseCnt g = 5 := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨⟨k, x⟩, _, rfl⟩; dsimp only; rw [htuD]
    obtain ⟨hc, hle, hW, _⟩ := hfalse_xor x (baseD k)
    rw [hfc_baseD k] at hc hle; split_ifs at hc hle hW <;> omega
  have hdisj_AB : Disjoint SA SB := Finset.disjoint_left.mpr fun g hA hB ↦ by
    rcases hfcA g hA with h1 | h1 <;> rcases hfcB g hB with h2 | h2 <;> omega
  have hdisj_AD : Disjoint SA SD := Finset.disjoint_left.mpr fun g hA hD ↦ by
    rcases hfcA g hA with h1 | h1 <;> rcases hfcD g hD with h2 | h2 | h2 <;> omega
  have hdisj_BC : Disjoint SB SC := Finset.disjoint_left.mpr fun g hB hC ↦ by
    rcases hfcB g hB with h1 | h1 <;> rcases hfcC g hC with h2 | h2 | h2 <;> omega
  have hdisj_CD : Disjoint SC SD := Finset.disjoint_left.mpr fun g hC hD ↦ by
    rcases hfcC g hC with h1 | h1 | h1 <;> rcases hfcD g hD with h2 | h2 | h2 <;> omega
  have hdisj_BD : Disjoint SB SD := Finset.disjoint_left.mpr fun g hB hD ↦ by
    rcases Finset.mem_image.mp hB with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨⟨k, x₂⟩, _, heq⟩
    dsimp only at heq; rw [htuB, htuD] at heq
    obtain ⟨hc, _, hW, _⟩ := hfalse_xor (x₁ + x₂) baseB
    rw [hxor_cancel x₁ x₂ _ _ heq.symm, hfc_baseD k, hfc_B] at hc; split_ifs at hc hW <;> omega
  have hdisj_AC : Disjoint SA SC := Finset.disjoint_left.mpr fun g hA hC ↦ by
    rcases Finset.mem_image.mp hA with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨⟨k, x₂⟩, _, heq⟩
    dsimp only at heq; rw [htuA, htuC] at heq
    obtain ⟨hc, _, _, _⟩ := hfalse_xor (x₁ + x₂) (fun _ ↦ true)
    rw [hxor_cancel x₁ x₂ _ _ heq.symm, hfc_baseC k, hfc_true] at hc; split_ifs at hc <;> omega
  have hcard_union : (SA ∪ SB ∪ SC ∪ SD).card = 128 := by
    have hd1 : Disjoint (SA ∪ SB) SC := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    have hd2 : Disjoint (SA ∪ SB ∪ SC) SD :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_AD, hdisj_BD⟩, hdisj_CD⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hdisj_AB, Finset.card_image_of_injective _ hinjA,
      Finset.card_image_of_injective _ hinjB, Finset.card_image_of_injective _ hinjC,
      Finset.card_image_of_injective _ hinjD, Finset.card_univ, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_congr cubeElemEquiv.symm, Fintype.card_fin]
  have hcard_all : (Finset.univ : Finset (U → Bool)).card = 128 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      show Fintype.card U = 7 by simpa using hU_card]; norm_num
  have hmem : toTuple ε ∈ SA ∪ SB ∪ SC ∪ SD := by
    rw [Finset.eq_univ_of_card _ (hcard_union.trans hcard_all.symm)]; exact Finset.mem_univ _
  simp only [Finset.mem_union, SA, SB, SC, SD, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ((⟨x, hx⟩ | ⟨x, hx⟩) | ⟨⟨k, x⟩, hx⟩) | ⟨⟨k, x⟩, hx⟩
  · exact Or.inl ⟨x, (htoTuple_eq _ _ (signPatternA_normalized x) hε hx).symm⟩
  · exact Or.inr (Or.inl ⟨x, (htoTuple_eq _ _ (signPatternB_normalized x) hε hx).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨subgroupK k, subgroupK_mem_A2 k, x,
      (htoTuple_eq _ _ (signPatternC_normalized (subgroupK k) x) hε hx).symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨subgroupK k, subgroupK_mem_A2 k, x,
      (htoTuple_eq _ _ (signPatternD_normalized (subgroupK k) x) hε hx).symm⟩))

end SignPatterns128

end Papers.arxiv_2212_05325
