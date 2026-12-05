module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00483.CounterexampleMap
public import Papers.arxiv_2202_00483.LoewnerRange

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Runge Mappings Not Embedding into Loewner Chains with Range $\mathbb{C}^n$

This module combines the Loewner-range characterization and Runge-image theory with the
Bracci--Gumenyuk counterexample shearing maps to establish under standard Lean axioms the main
results, higher-dimensional generalizations, open-question resolutions, one-dimensional contrasts,
and non-trivial subclass separations from the work of Filippo Bracci and Pavel Gumenyuk
(`arXiv:2202.00483v1`).

## Main declarations

* `Papers.arxiv_2202_00483.counterexampleShearingMap_not_embedsIntoLoewnerChain_univ`,
  `Papers.arxiv_2202_00483.exists_mem_classSR_two_not_embedsIntoLoewnerChain_univ`,
  `Papers.arxiv_2202_00483.entireCompSet_classA0_classS0_ssubset_classSR_two`:
  existence of $f \in S_R(\mathbb{B}^2)$ that cannot be embedded into any Loewner chain with
  Loewner range $\mathbb{C}^2$, and the strict inclusion
  $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2) \subsetneq S_R(\mathbb{B}^2)$.
* `Papers.arxiv_2202_00483.higherCounterexampleMap_not_embedsIntoLoewnerChain_univ`,
  `Papers.arxiv_2202_00483.exists_mem_classSR_not_embedsIntoLoewnerChain_univ`,
  `Papers.arxiv_2202_00483.entireCompSet_classA0_classS0_ssubset_classSR`,
  `Papers.arxiv_2202_00483.classSR_ne_entireCompSet_classA0_classS0`:
  higher-dimensional generalization for all $n \ge 2$ establishing
  $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subsetneq S_R(\mathbb{B}^n)$ and resolving
  Question 1.4 in the negative for every $n \ge 2$.
* `Papers.arxiv_2202_00483.entireCompSet_classA0_classS0_one_eq_classS0`,
  `Papers.arxiv_2202_00483.classS1_one_eq_classS0`: one-dimensional rigidity identities
  $A_0(\mathbb{C}) \circ S^0(\mathbb{D}) = S^0(\mathbb{D})$ and
  $S^1(\mathbb{D}) = S^0(\mathbb{D})$.
* `Papers.arxiv_2202_00483.exists_non_id_shearingMap_mem_classSStar`,
  `Papers.arxiv_2202_00483.classSStar_ssubset_entireCompSet_classA0_classS0_two`:
  non-degenerate domain witnesses separating $\{\mathrm{Id}\}$, $S^*(\mathbb{B}^2)$,
  $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$, and $S_R(\mathbb{B}^2)$.

## Source correspondence

* Question 1.4 (`main.tex`, lines 164–166): `classSR_ne_entireCompSet_classA0_classS0` (resolved
  negatively for all $n \ge 2$).
* Theorem 1.5 and higher-dimensional generalization (, `main.tex`, lines 171–176 and
  358–414): `counterexampleShearingMap_not_embedsIntoLoewnerChain_univ`,
  `exists_mem_classSR_two_not_embedsIntoLoewnerChain_univ`,
  `entireCompSet_classA0_classS0_ssubset_classSR_two`,
  `higherCounterexampleMap_not_embedsIntoLoewnerChain_univ`,
  `exists_mem_classSR_not_embedsIntoLoewnerChain_univ`,
  `entireCompSet_classA0_classS0_ssubset_classSR`.
* Section 1 one-dimensional comparison (`main.tex`, lines 97, 109, 140):
  `entireCompSet_classA0_classS0_one_eq_classS0`, `classS1_one_eq_classS0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00483

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal

/-! ### 1. Main Theorem on $\mathbb{B}^2$ -/

/-- The explicit counterexample shearing map
$f(z_1, z_2) = (z_1 + z_2^2 \exp(i / (1 - z_2)^3), z_2) \in S_R(\mathbb{B}^2)$ cannot be embedded
into any Loewner chain whose Loewner range is $\mathbb{C}^2$. -/
theorem counterexampleShearingMap_not_embedsIntoLoewnerChain_univ :
    ¬ ∃ c : ℝ≥0 → HolomorphicBallMap 2,
      EmbedsIntoLoewnerChain counterexampleShearingMap c ∧ loewnerRange c = Set.univ := by
  rw [exists_isLoewnerChain_loewnerRange_eq_univ_iff]
  exact counterexampleShearingMap_not_mem_entireCompSet_classA0_classS0

/-- **Existence of a Runge ball mapping not embedding into a Loewner chain with range
$\mathbb{C}^2$**: there exists a normalized univalent map $f \in S_R(\mathbb{B}^2)$ that cannot be
embedded into any Loewner chain whose Loewner range is $\mathbb{C}^2$. -/
theorem exists_mem_classSR_two_not_embedsIntoLoewnerChain_univ :
    ∃ f : HolomorphicBallMap 2,
      f ∈ classSR 2 ∧
        ¬ ∃ c : ℝ≥0 → HolomorphicBallMap 2,
          EmbedsIntoLoewnerChain f c ∧ loewnerRange c = Set.univ :=
  ⟨counterexampleShearingMap, counterexampleShearingMap_mem_classSR,
    counterexampleShearingMap_not_embedsIntoLoewnerChain_univ⟩

/-- **Strict inclusion $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2) \subsetneq S_R(\mathbb{B}^2)$**:
the family $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$ of mappings embedding into a Loewner chain
with range $\mathbb{C}^2$ is a proper subset of $S_R(\mathbb{B}^2)$. -/
theorem entireCompSet_classA0_classS0_ssubset_classSR_two :
    entireCompSet (classA0 2) (classS0 2) ⊂ classSR 2 :=
  ⟨entireCompSet_classA0_classS0_subset_classSR 2,
    not_classSR_subset_entireCompSet_classA0_classS0_two⟩

/-! ### 2. Higher-Dimensional Generalization ($n \ge 2$) and Resolution of Question 1.4 -/

/-- For every dimension $n \ge 2$, the higher-dimensional counterexample shearing map
`higherCounterexampleMap hn ∈ classSR n` cannot be embedded into any Loewner chain whose Loewner
range is $\mathbb{C}^n$. -/
theorem higherCounterexampleMap_not_embedsIntoLoewnerChain_univ {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ c : ℝ≥0 → HolomorphicBallMap n,
      EmbedsIntoLoewnerChain (higherCounterexampleMap hn) c ∧ loewnerRange c = Set.univ := by
  rw [exists_isLoewnerChain_loewnerRange_eq_univ_iff]
  exact higherCounterexampleMap_not_mem_entireCompSet_classA0_classS0 hn

/-- For every dimension $n \ge 2$, there exists a normalized univalent Runge mapping
$f \in S_R(\mathbb{B}^n)$ that cannot be embedded into any Loewner chain whose Loewner range is
$\mathbb{C}^n$. -/
theorem exists_mem_classSR_not_embedsIntoLoewnerChain_univ {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : HolomorphicBallMap n,
      f ∈ classSR n ∧
        ¬ ∃ c : ℝ≥0 → HolomorphicBallMap n,
          EmbedsIntoLoewnerChain f c ∧ loewnerRange c = Set.univ :=
  ⟨higherCounterexampleMap hn, higherCounterexampleMap_mem_classSR hn,
    higherCounterexampleMap_not_embedsIntoLoewnerChain_univ hn⟩

/-- **Higher-dimensional strict inclusion**: for every dimension $n \ge 2$,
$A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subsetneq S_R(\mathbb{B}^n)$. -/
theorem entireCompSet_classA0_classS0_ssubset_classSR {n : ℕ} (hn : 2 ≤ n) :
    entireCompSet (classA0 n) (classS0 n) ⊂ classSR n :=
  ⟨entireCompSet_classA0_classS0_subset_classSR n,
    not_classSR_subset_entireCompSet_classA0_classS0 hn⟩

/-- Negative resolution of the equality problem between $S_R(\mathbb{B}^n)$ and
$A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$: for every dimension $n \ge 2$,
$S_R(\mathbb{B}^n) \neq A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$. -/
theorem classSR_ne_entireCompSet_classA0_classS0 {n : ℕ} (hn : 2 ≤ n) :
    classSR n ≠ entireCompSet (classA0 n) (classS0 n) :=
  (entireCompSet_classA0_classS0_ssubset_classSR hn).ne.symm

/-! ### 3. One-Dimensional Rigidity Contrasts ($n = 1$) -/

/-- In dimension $n = 1$, $A_0(\mathbb{C}) \circ S^0(\mathbb{D}) = S^0(\mathbb{D})$. -/
theorem entireCompSet_classA0_classS0_one_eq_classS0 :
    entireCompSet (classA0 1) (classS0 1) = classS0 1 := by
  rw [classA0_one_eq_singleton_id]
  ext f
  simp only [mem_entireCompSet_iff, Set.mem_singleton_iff, exists_eq_left, _root_.id]
  constructor
  · rintro ⟨g, hg, heq⟩
    have hfg : f = g := HolomorphicBallMap.ext heq
    rwa [hfg]
  · exact fun hf ↦ ⟨f, hf, fun _ ↦ rfl⟩

/-- In dimension $n = 1$, $S^1(\mathbb{D}) = S^0(\mathbb{D})$. -/
theorem classS1_one_eq_classS0 : classS1 1 = classS0 1 := by
  rw [classS1_eq_entireCompSet_classU0_classS0, classU0_one_eq_singleton_id]
  ext f
  simp only [mem_entireCompSet_iff, Set.mem_singleton_iff, exists_eq_left, _root_.id]
  constructor
  · rintro ⟨g, hg, heq⟩
    have hfg : f = g := HolomorphicBallMap.ext heq
    rwa [hfg]
  · exact fun hf ↦ ⟨f, hf, fun _ ↦ rfl⟩

/-! ### 4. Intended-Domain Non-Vacuity Witnesses and Strict Subclass Hierarchy on $\mathbb{B}^2$ -/

/-- Non-triviality benchmark for starlike shearing maps: there exists a non-identity shearing map
$(z_1, z_2) \mapsto (z_1 + z_2^2, z_2)$ on $\mathbb{B}^2$ that simultaneously belongs to
$S^*(\mathbb{B}^2)$, $S^0(\mathbb{B}^2)$, $S^1(\mathbb{B}^2)$, and $S_R(\mathbb{B}^2)$, is
starshapelike, and embeds into a Loewner chain with Loewner range $\mathbb{C}^2$. -/
theorem exists_non_id_shearingMap_mem_classSStar :
    ∃ (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)),
      shearingMap g hg ≠ HolomorphicBallMap.id 2 ∧
      shearingMap g hg ∈ classSStar 2 ∧
      shearingMap g hg ∈ classS0 2 ∧
      shearingMap g hg ∈ classS1 2 ∧
      shearingMap g hg ∈ classSR 2 ∧
      IsStarshapelikeMap (shearingMap g hg) ∧
      ∃ c : ℝ≥0 → HolomorphicBallMap 2,
        EmbedsIntoLoewnerChain (shearingMap g hg) c ∧ loewnerRange c = Set.univ := by
  let g : ℂ → ℂ := fun ζ ↦ ζ ^ 2
  have hg_entire : Differentiable ℂ g := differentiable_id.pow 2
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := hg_entire.differentiableOn
  let a : ℕ → ℂ := fun n ↦ if n = 2 then 1 else 0
  let k₂ : Set.Ici 2 := ⟨2, Set.mem_Ici.mpr le_rfl⟩
  have hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ) := by
    intro ζ _
    have hfun : (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) =
        fun k : Set.Ici 2 ↦ if k = k₂ then g ζ else 0 := by
      ext k
      by_cases hk : (k : ℕ) = 2
      · have hkeq : k = k₂ := Subtype.ext hk
        simp [hkeq, k₂, a, g]
      · have hkne : k ≠ k₂ := fun heq ↦ hk (congrArg Subtype.val heq)
        simp [hk, hkne, a]
    rw [hfun]
    exact hasSum_ite_eq k₂ (g ζ)
  have hnorm_k : (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖) =
      fun k : Set.Ici 2 ↦ if k = k₂ then 2 else 0 := by
    ext k
    by_cases hk : (k : ℕ) = 2
    · have hkeq : k = k₂ := Subtype.ext hk
      simp [hkeq, k₂, a]
    · have hkne : k ≠ k₂ := fun heq ↦ hk (congrArg Subtype.val heq)
      simp [hk, hkne, a]
  have hnorm_sub : (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) =
      fun k : Set.Ici 2 ↦ if k = k₂ then 1 else 0 := by
    ext k
    by_cases hk : (k : ℕ) = 2
    · have hkeq : k = k₂ := Subtype.ext hk
      simp [hkeq, k₂, a]
      norm_num
    · have hkne : k ≠ k₂ := fun heq ↦ hk (congrArg Subtype.val heq)
      simp [hk, hkne, a]
  have hsum_k : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖) := by
    rw [hnorm_k]; exact (hasSum_ite_eq k₂ 2).summable
  have hsum_sub : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) := by
    rw [hnorm_sub]; exact (hasSum_ite_eq k₂ 1).summable
  have hle_sub :
      (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) ≤ 3 * Real.sqrt 3 / 2 := by
    rw [hnorm_sub, tsum_ite_eq]
    have hsq : (2 : ℝ) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2_le : (2 : ℝ) ≤ 3 * Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hf_ne_id : shearingMap g hg ≠ HolomorphicBallMap.id 2 := by
    intro heq
    have hz_mem : pair2 0 (1 / 2 : ℂ) ∈ unitBall 2 := by
      rw [pair2_mem_unitBall_iff, norm_zero]; norm_num
    have hval := congrArg (fun F : HolomorphicBallMap 2 ↦ F ⟨pair2 0 (1 / 2 : ℂ), hz_mem⟩ 0) heq
    simp [g] at hval
  have hstar : shearingMap g hg ∈ classSStar 2 :=
    shearingMap_mem_classSStar_of_tsum_le hg hg_sum hsum_sub hle_sub
  have hs0 : shearingMap g hg ∈ classS0 2 := classSStar_subset_classS0 2 hstar
  exact ⟨g, hg, hf_ne_id, hstar, hs0, classS0_subset_classS1 2 hs0,
    classS0_subset_classSR 2 hs0,
    isStarshapelikeMap_shearingMap_of_summable hg hg_sum hsum_k,
    exists_isLoewnerChain_loewnerRange_eq_univ_shearingMap hg hg_sum hsum_k⟩

/-- Strict inclusion $S^*(\mathbb{B}^2) \subsetneq A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$:
every starlike mapping on $\mathbb{B}^2$ belongs to $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$,
while the quadratic shearing map $(z_1, z_2) \mapsto (z_1 + 3 z_2^2, z_2)$ belongs to
$A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$ (as the restriction of an element of
$A_0(\mathbb{C}^2)$) yet is not starlike. -/
theorem classSStar_ssubset_entireCompSet_classA0_classS0_two :
    classSStar 2 ⊂ entireCompSet (classA0 2) (classS0 2) := by
  refine ⟨fun f hf ↦ ?_, fun hsub ↦ ?_⟩
  · exact ⟨_root_.id, id_mem_classA0 2, f, classSStar_subset_classS0 2 hf, fun _ ↦ rfl⟩
  · let g : ℂ → ℂ := fun ζ ↦ (3 : ℂ) * ζ ^ 2
    have hg_entire : Differentiable ℂ g :=
      (differentiable_const (3 : ℂ)).mul (differentiable_id.pow 2)
    have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := hg_entire.differentiableOn
    have hg0 : g 0 = 0 := by simp [g]
    have hgd0 : deriv g 0 = 0 := by
      have hd : HasDerivAt g ((3 : ℂ) * (2 * (0 : ℂ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℂ)).const_mul (3 : ℂ)
      rw [hd.deriv]; ring
    have hA0 : shearingFun g ∈ classA0 2 := shearingFun_mem_classA0 hg_entire hg0 hgd0
    have hid_S0 : HolomorphicBallMap.id 2 ∈ classS0 2 :=
      classSStar_subset_classS0 2 (id_mem_classSStar 2)
    have hmem : shearingMap g hg ∈ entireCompSet (classA0 2) (classS0 2) := by
      refine ⟨shearingFun g, hA0, HolomorphicBallMap.id 2, hid_S0, fun z ↦ ?_⟩
      rw [shearingMap_apply, HolomorphicBallMap.id_apply]
    have hgt : 3 * Real.sqrt 3 / 2 < ‖(3 : ℂ)‖ := by
      have hnorm3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [hnorm3]
      have hsq : (3 * Real.sqrt 3) ^ 2 < (6 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hlt6 : 3 * Real.sqrt 3 < 6 := by nlinarith [Real.sqrt_nonneg 3]
      linarith
    exact not_quadraticShearingMap_mem_classSStar_of_gt hg hgt (hsub hmem)

end Papers.arxiv_2202_00483
