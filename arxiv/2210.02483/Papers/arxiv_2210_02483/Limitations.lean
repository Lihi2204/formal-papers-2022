module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v1), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02483.Intertwiner

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import PaperLib.RepresentationTheory.SU2.RotationDescent
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.SU2.Exhaustion

/-!
# Spin Quantum Number Limitations for SU(2)-Invariant Perfect Tensors

This module formalizes Section 3 (`Chapters/Limitations_on_spin.tex`, Lemmas 3.1–3.3 and
Example 3.4) and the 3-valent automatic-perfectness remark in Section 4
(`Chapters/sufficient_cond.tex`, line 100) of Mansuroglu and Sahlmann (`arXiv:2210.02483v1`) under
standard Lean axioms.

Here spin `j_i` is represented by `d i = 2 * j_i : ℕ`, so `d i = 1` corresponds to a qubit
(`j_i = 1/2`, dimension `2`) and `d i = 4` corresponds to spin `2` (dimension `5`).

## Main declarations

* `Papers.arxiv_2210_02483.character_tensorAction_eq_prod`,
  `Papers.arxiv_2210_02483.prod_symPowerCharacter_mem_span_le`,
  `Papers.arxiv_2210_02483.le_sum_spin_of_irreducible_subrepresentation`,
  `Papers.arxiv_2210_02483.exists_irreducible_subrepresentation_sum_spin`:
  product character formula and Clebsch–Gordan degree bounds for `tensorAction`.
* `Papers.arxiv_2210_02483.intertwinerSubrep`,
  `Papers.arxiv_2210_02483.irreducible_intertwinerSubrep`,
  `Papers.arxiv_2210_02483.intertwinerOfTensor_eq_smul_on_irreducible`,
  `Papers.arxiv_2210_02483.exists_smul_of_intertwinerOfTensor`:
  Lemma 3.1 (mapping of irreducible spin-`j` sectors to spin-`j` sectors with uniform
  squared modulus `|μ_j|^2 = λ(A)`).
* `Papers.arxiv_2210_02483.sum_spin_le_of_card_le`,
  `Papers.arxiv_2210_02483.sum_spin_eq_of_balanced`,
  `Papers.arxiv_2210_02483.spin_eq_of_even_valence`:
  Lemma 3.2 (equal spins across all legs for even-valence invariant perfect tensors).
* `Papers.arxiv_2210_02483.sum_spin_le_of_odd_valence`,
  `Papers.arxiv_2210_02483.sum_largest_spins_le_of_odd_valence`,
  `Papers.arxiv_2210_02483.exists_sorted_spins_le_of_odd_valence`,
  `Papers.arxiv_2210_02483.sorted_sum_spin_le_iff`:
  Lemma 3.3 (spin-sum bounds for odd-valence invariant perfect tensors).
* `Papers.arxiv_2210_02483.not_isInvariantPerfectTensor_four_qubits_spin_two`,
  `Papers.arxiv_2210_02483.exists_nonzero_isInvariantTensor_four_qubits_spin_two`,
  `Papers.arxiv_2210_02483.even_of_isInvariantTensor_qubits`,
  `Papers.arxiv_2210_02483.all_qubits_of_even_valence_exists_qubit`,
  `Papers.arxiv_2210_02483.isPerfectTensor_of_isInvariantTensor_fin_three`:
  Example 3.4 and automatic perfectness of 3-valent `SU(2)`-invariant tensors.

## Source correspondence

* `Chapters/Limitations_on_spin.tex`:
  - Lemma 3.1: `intertwinerSubrep`,
    `irreducible_intertwinerSubrep`, `intertwinerOfTensor_eq_smul_on_irreducible`,
    `exists_smul_of_intertwinerOfTensor`.
  - Lemma 3.2 (, eq. ):
    `sum_spin_le_of_card_le`, `sum_spin_eq_of_balanced`, `spin_eq_of_even_valence`.
  - Lemma 3.3 (, eq. ):
    `sum_spin_le_of_odd_valence`, `sum_largest_spins_le_of_odd_valence`,
    `exists_sorted_spins_le_of_odd_valence`, `sorted_sum_spin_le_iff`.
  - Example 3.4: `not_isInvariantPerfectTensor_four_qubits_spin_two`,
    `exists_nonzero_isInvariantTensor_four_qubits_spin_two`,
    `even_of_isInvariantTensor_qubits`, `all_qubits_of_even_valence_exists_qubit`.
* `Chapters/sufficient_cond.tex`:
  - Remark following Algorithm 4.6 (line 100): `isPerfectTensor_of_isInvariantTensor_fin_three`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Character and Irreducible Subrepresentation Degree Bounds for `tensorAction` -/

section TensorActionBounds

private lemma trace_toEuclideanLin {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ α) (Matrix.toEuclideanLin M) = M.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun α ℂ).toBasis,
    LinearMap.toMatrix_toLin]

/-- The character of `tensorAction π` at `g : SU2` factors as the product of the irreducible
characters `symPowerCharacter (d i) g` across all sites `i : ι`. -/
theorem character_tensorAction_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i)))) (g : SU2) :
    ContRepresentation.character (tensorAction π) (continuous_tensorAction hπc) g =
      ∏ i : ι, symPowerCharacter (d i) g := by
  have hLHS : ContRepresentation.character (tensorAction π) (continuous_tensorAction hπc) g =
      (Matrix.piKronecker fun i ↦ siteMatrix (π i) g).trace := by
    refine (congrFun (ContRepresentation.coe_character (tensorAction π)
      (continuous_tensorAction hπc)) g).trans ?_
    change LinearMap.trace ℂ _ ((tensorAction π g).toLinearMap) = _
    rw [tensorAction_def, trace_toEuclideanLin]
  rw [hLHS, Matrix.trace_piKronecker]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← trace_toEuclideanLin (siteMatrix (π i) g), toEuclideanLin_siteMatrix,
    symPowerCharacter_apply]
  exact congrFun (Representation.char_iso (hπe i).some) g

/-- Any finite product `∏ i ∈ s, symPowerCharacter (d i)` expands as a `ℂ`-linear combination of
`symPowerCharacter m` for `m ≤ ∑ i ∈ s, d i` with top coefficient `1` at `m = ∑ i ∈ s, d i`. -/
theorem prod_symPowerCharacter_mem_span_le {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    ∃ c : ℕ → ℂ, c (∑ i ∈ s, d i) = 1 ∧
      ∏ i ∈ s, symPowerCharacter (d i) =
        ∑ m ∈ range (∑ i ∈ s, d i + 1), c m • symPowerCharacter m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 1, rfl, by simp [symPowerCharacter_zero]⟩
  | @insert a t ha ih =>
    obtain ⟨c₀, hc₀_top, hc₀_eq⟩ := ih
    let S := ∑ i ∈ t, d i
    have hsum : ∑ i ∈ insert a t, d i = d a + S := Finset.sum_insert ha
    let c : ℕ → ℂ := fun r ↦
      ∑ m ∈ range (S + 1), ∑ k ∈ range (min (d a) m + 1),
        if d a + m - 2 * k = r then c₀ m else 0
    refine ⟨c, ?_, ?_⟩
    · rw [hsum]
      change (∑ m ∈ range (S + 1), ∑ k ∈ range (min (d a) m + 1),
        if d a + m - 2 * k = d a + S then c₀ m else 0) = 1
      have hterm : ∀ m ∈ range (S + 1),
          (∑ k ∈ range (min (d a) m + 1), if d a + m - 2 * k = d a + S then c₀ m else 0) =
            if m = S then c₀ S else 0 := by
        intro m hm
        have hm_le : m ≤ S := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rcases eq_or_ne m S with rfl | hmS
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single 0]
          · simp
          · intro k hk hk0
            have hk_le : k ≤ min (d a) S := Nat.lt_succ_iff.mp (mem_range.mp hk)
            exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : k = 0) hk0
          · simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmS]
          refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ ?_
          have hk_le : k ≤ min (d a) m := Nat.lt_succ_iff.mp (mem_range.mp hk)
          omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self S)) h, hc₀_top]
    · rw [Finset.prod_insert ha, hc₀_eq, hsum, Finset.mul_sum]
      have hexp : ∀ m ∈ range (S + 1),
          symPowerCharacter (d a) * (c₀ m • symPowerCharacter m) =
            ∑ r ∈ range (d a + S + 1),
              (∑ k ∈ range (min (d a) m + 1),
                if d a + m - 2 * k = r then c₀ m else 0) • symPowerCharacter r := by
        intro m hm
        have hm_le : m ≤ S := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [mul_smul_comm, symPowerCharacter_mul, Finset.smul_sum]
        have hinner : ∀ k ∈ range (min (d a) m + 1),
            c₀ m • symPowerCharacter (d a + m - 2 * k) =
              ∑ r ∈ range (d a + S + 1),
                (if d a + m - 2 * k = r then c₀ m else 0) • symPowerCharacter r := by
          intro k hk
          have hk_le : k ≤ min (d a) m := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hmem : d a + m - 2 * k ∈ range (d a + S + 1) := mem_range.mpr (by omega)
          symm
          rw [Finset.sum_eq_single (d a + m - 2 * k)]
          · simp
          · intro r _ hr
            exact (congrArg (· • symPowerCharacter r)
              (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr)).trans (zero_smul _ _)
          · intro hnot; exact absurd hmem hnot
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_smul).symm
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_smul).symm

private def equivDirectSumOfIsInternal
    {V ι : Type*} [AddCommGroup V] [Module ℂ V] [DecidableEq ι]
    (ρ : Representation ℂ SU2 V) (U : ι → Subrepresentation ρ)
    (hint : DirectSum.IsInternal fun i ↦ (U i).toSubmodule) :
    (Representation.directSum fun i ↦ (U i).toRepresentation).Equiv ρ :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (U i).toSubmodule) hint)
    fun g ↦ DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun x ↦ by
      change DirectSum.coeLinearMap (fun j ↦ (U j).toSubmodule)
          (Representation.directSum (fun j ↦ (U j).toRepresentation) g
            (DirectSum.lof ℂ ι (fun j ↦ (U j).toSubmodule) i x)) =
        ρ g (DirectSum.coeLinearMap (fun j ↦ (U j).toSubmodule)
          (DirectSum.lof ℂ ι (fun j ↦ (U j).toSubmodule) i x))
      simp [Representation.directSum_apply, Subrepresentation.toRepresentation_apply]

private def directSumCongrEquiv
    {ι : Type*} [DecidableEq ι] {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : ∀ i, Representation ℂ SU2 (V i)} {σ : ∀ i, Representation ℂ SU2 (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (DirectSum.lmap fun i ↦ (e i).toLinearMap)
      (DirectSum.lmap fun i ↦ (e i).symm.toLinearMap)
      (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun w ↦ by simp)
      (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by simp))
    fun g ↦ DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by
      change DirectSum.lmap (fun j ↦ (e j).toLinearMap)
          (Representation.directSum ρ g (DirectSum.lof ℂ ι V i v)) =
        Representation.directSum σ g
          (DirectSum.lmap (fun j ↦ (e j).toLinearMap) (DirectSum.lof ℂ ι V i v))
      simp only [Representation.directSum_apply, DirectSum.lmap_lof,
        Representation.Equiv.coe_toLinearMap]
      exact congrArg (DirectSum.lof ℂ ι W i)
        (Representation.IntertwiningMap.isIntertwining _ _ (e i).toIntertwiningMap g v)

private lemma tensorAction_orthogonal_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ}
    {π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i)))) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation (tensorAction π).toRepresentation) (m : Fin r → ℕ),
      (∀ j, (U j).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal (fun j ↦ (U j).toSubmodule) ∧
      (∀ j, Nonempty ((U j).toRepresentation.Equiv (symPower (m j)))) ∧
      (∀ j, m j ≤ ∑ i : ι, d i) ∧
      (∃ j, m j = ∑ i : ι, d i) := by
  let ρ := tensorAction π
  have hρc : Continuous ρ := continuous_tensorAction hπc
  have hρu : ContRepresentation.IsUnitary ρ := isUnitary_tensorAction hπu
  obtain ⟨r, U, hirr, -, hint, -⟩ := hρu.exists_orthogonal_irreducible_decomposition
  have hm : ∀ j : Fin r, ∃ k : ℕ, Nonempty ((U j).toRepresentation.Equiv (symPower k)) := by
    intro j
    let ρj := ContRepresentation.subrepresentation ρ (U j).toSubmodule
      (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)
    have hρjc : Continuous ρj := ContRepresentation.continuous_subrepresentation hρc
    have hirr_j : Representation.IsIrreducible ρj.toRepresentation := by
      rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
      exact hirr j
    obtain ⟨k, ⟨φ⟩⟩ := exists_nonempty_equiv_symPower ρj hρjc hirr_j
    rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule] at φ
    exact ⟨k, ⟨φ.symm⟩⟩
  choose m hm_eq using hm
  have hchar_sum : ContRepresentation.character ρ hρc = ∑ j : Fin r, symPowerCharacter (m j) := by
    ext g
    rw [ContinuousMap.sum_apply]
    have e1 := (equivDirectSumOfIsInternal ρ.toRepresentation U hint).symm
    have e2 : (Representation.directSum fun j : Fin r ↦ (U j).toRepresentation).Equiv
        (Representation.directSum fun j : Fin r ↦ (symPowerModel (m j)).toRepresentation) :=
      directSumCongrEquiv fun j ↦ (hm_eq j).some.trans (symPowerModelEquiv (m j))
    refine (congrFun (ContRepresentation.coe_character ρ hρc) g).trans ?_
    rw [Representation.char_iso (e1.trans e2), Representation.char_directSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symPowerCharacter_apply]
    exact (congrFun (Representation.char_iso (symPowerModelEquiv (m j))) g).symm
  obtain ⟨c, hc_top, hc_prod⟩ := prod_symPowerCharacter_mem_span_le (Finset.univ : Finset ι) d
  have hchar_prod : ContRepresentation.character ρ hρc =
      ∏ i ∈ (Finset.univ : Finset ι), symPowerCharacter (d i) := by
    ext g
    simpa [ContinuousMap.prod_apply] using character_tensorAction_eq_prod hπc hπe g
  let S := ∑ i : ι, d i
  let supp : Finset ℕ := range (S + 1) ∪ Finset.univ.image m
  have hLHS : ∑ j : Fin r, symPowerCharacter (m j) =
      ∑ k ∈ supp, ((Finset.univ.filter fun j : Fin r ↦ m j = k).card : ℂ) •
        symPowerCharacter k := by
    have hsub : Finset.univ.image m ⊆ supp := Finset.subset_union_right
    rw [← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hsub (Finset.mem_image_of_mem m (mem_univ j)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ.filter (fun j : Fin r ↦ m j = k), symPowerCharacter (m i) =
        ∑ _i ∈ Finset.univ.filter (fun j : Fin r ↦ m j = k), symPowerCharacter k :=
      Finset.sum_congr rfl fun j hj ↦ congrArg symPowerCharacter (Finset.mem_filter.mp hj).2
    rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hRHS : ∑ k ∈ range (S + 1), c k • symPowerCharacter k =
      ∑ k ∈ supp, (if k ∈ range (S + 1) then c k else 0) • symPowerCharacter k := by
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ ?_)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_smul]
  have heq_sum : ∑ k ∈ supp,
      ((Finset.univ.filter fun j : Fin r ↦ m j = k).card : ℂ) • symPowerCharacter k =
      ∑ k ∈ supp, (if k ∈ range (S + 1) then c k else 0) • symPowerCharacter k := by
    rw [← hLHS, ← hRHS, ← hchar_sum, hchar_prod, hc_prod]
  have hdiff : ∑ k ∈ supp,
      (((Finset.univ.filter fun j : Fin r ↦ m j = k).card : ℂ) -
        (if k ∈ range (S + 1) then c k else 0)) • symPowerCharacter k = 0 := by
    have hsub_sum : ∑ k ∈ supp,
        (((Finset.univ.filter fun j : Fin r ↦ m j = k).card : ℂ) -
          (if k ∈ range (S + 1) then c k else 0)) • symPowerCharacter k =
        (∑ k ∈ supp,
          ((Finset.univ.filter fun j : Fin r ↦ m j = k).card : ℂ) • symPowerCharacter k) -
        ∑ k ∈ supp, (if k ∈ range (S + 1) then c k else 0) • symPowerCharacter k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sub_smul _ _ _
    rw [hsub_sum, heq_sum, sub_self]
  have hcoeff := (linearIndependent_iff'.mp linearIndependent_symPowerCharacter) supp _ hdiff
  refine ⟨r, U, m, hirr, hint, hm_eq, fun j₀ ↦ ?_, ?_⟩
  · have hmem : m j₀ ∈ supp :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem m (Finset.mem_univ j₀))
    have hj₀ := sub_eq_zero.mp (hcoeff (m j₀) hmem)
    have hcard_pos : 0 < (Finset.univ.filter fun j : Fin r ↦ m j = m j₀).card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩⟩
    have hne : ((Finset.univ.filter fun j : Fin r ↦ m j = m j₀).card : ℂ) ≠ 0 := by
      exact_mod_cast hcard_pos.ne'
    by_contra hlt
    have hnot : m j₀ ∉ range (S + 1) := by simp; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hj₀
    exact hne hj₀
  · have hmemS : S ∈ supp := Finset.mem_union_left _ (mem_range.mpr (Nat.lt_succ_self S))
    have hS := sub_eq_zero.mp (hcoeff S hmemS)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self S)) h, hc_top] at hS
    have hcard1 : (Finset.univ.filter fun j : Fin r ↦ m j = S).card = 1 := by exact_mod_cast hS
    have hpos : 0 < (Finset.univ.filter fun j : Fin r ↦ m j = S).card := hcard1 ▸ Nat.one_pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Every irreducible subrepresentation of `tensorAction π` isomorphic to `symPower m` satisfies
`m ≤ ∑ i : ι, d i`. -/
theorem le_sum_spin_of_irreducible_subrepresentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ}
    {π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (W : Subrepresentation (tensorAction π).toRepresentation)
    (hW_irr : W.toRepresentation.IsIrreducible) {m : ℕ}
    (hW_eq : Nonempty (W.toRepresentation.Equiv (symPower m))) :
    m ≤ ∑ i : ι, d i := by
  let ρ := tensorAction π
  obtain ⟨r, U, mU, hirr, hint, hmU_eq, hmU_le, -⟩ :=
    tensorAction_orthogonal_decomposition hπc hπu hπe
  let eDS := (equivDirectSumOfIsInternal ρ.toRepresentation U hint).symm
  have hex_j : ∃ j : Fin r, m = mU j := by
    by_contra! hne
    have hproj_zero : ∀ (j : Fin r) (w : W.toSubmodule),
        DirectSum.component ℂ (Fin r) (fun i ↦ (U i).toSubmodule) j (eDS w.1) = 0 := by
      intro j
      let πW := ContRepresentation.subrepresentation ρ W.toSubmodule
        (fun g _ hv ↦ W.apply_mem_toSubmodule g hv)
      let πUj := ContRepresentation.subrepresentation ρ (U j).toSubmodule
        (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)
      have hW_rep : πW.toRepresentation = W.toRepresentation :=
        Subrepresentation.toRepresentation_subrepresentation_toSubmodule W
      have hUj_rep : πUj.toRepresentation = (U j).toRepresentation :=
        Subrepresentation.toRepresentation_subrepresentation_toSubmodule (U j)
      have hπW_irr : Representation.IsIrreducible πW.toRepresentation := hW_rep ▸ hW_irr
      have hπUj_irr : Representation.IsIrreducible πUj.toRepresentation := hUj_rep ▸ hirr j
      have hempty : IsEmpty (ContRepresentation.Equiv πW πUj) := by
        rw [← not_nonempty_iff, ContRepresentation.nonempty_equiv_iff, hW_rep, hUj_rep]
        rintro ⟨ψ⟩
        exact hne j ((@nonempty_equiv_symPower_iff m (mU j)).mp
          ⟨hW_eq.some.symm.trans (ψ.trans (hmU_eq j).some)⟩)
      have hcomp_int : ∀ g : SU2,
          DirectSum.component ℂ (Fin r) (fun i ↦ (U i).toSubmodule) j ∘ₗ
              Representation.directSum (fun i ↦ (U i).toRepresentation) g =
            (U j).toRepresentation g ∘ₗ
              DirectSum.component ℂ (Fin r) (fun i ↦ (U i).toSubmodule) j := by
        intro g
        refine DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ ?_
        change DirectSum.component ℂ (Fin r) (fun k ↦ (U k).toSubmodule) j
            (Representation.directSum (fun k ↦ (U k).toRepresentation) g
              (DirectSum.lof ℂ (Fin r) (fun k ↦ (U k).toSubmodule) i v)) =
          (U j).toRepresentation g
            (DirectSum.component ℂ (Fin r) (fun k ↦ (U k).toSubmodule) j
              (DirectSum.lof ℂ (Fin r) (fun k ↦ (U k).toSubmodule) i v))
        simp only [Representation.directSum_apply, DirectSum.lmap_lof]
        by_cases hij : i = j
        · subst hij; simp
        · simp [DirectSum.component.of, hij]
      let f_alg : Representation.IntertwiningMap πW.toRepresentation πUj.toRepresentation :=
        { toLinearMap := DirectSum.component ℂ (Fin r) (fun i ↦ (U i).toSubmodule) j ∘ₗ
            eDS.toLinearMap ∘ₗ W.toSubmodule.subtype
          isIntertwining' g := by
            rw [hW_rep, hUj_rep]
            refine LinearMap.ext fun w ↦ ?_
            have hw1 : (W.toRepresentation g w).1 = ρ g w.1 := by
              simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply]
              rfl
            have heDS : eDS (ρ g w.1) =
                Representation.directSum (fun i ↦ (U i).toRepresentation) g (eDS w.1) :=
              Representation.IntertwiningMap.isIntertwining _ _ eDS.toIntertwiningMap g w.1
            change DirectSum.component ℂ (Fin r) (fun i ↦ (U i).toSubmodule) j
                (eDS (W.toRepresentation g w).1) =
              (U j).toRepresentation g
                (DirectSum.component ℂ (Fin r) (fun i ↦ (U i).toSubmodule) j (eDS w.1))
            rw [hw1, heDS]
            exact LinearMap.congr_fun (hcomp_int g) (eDS w.1) }
      let f_cont : ContIntertwiningMap πW πUj :=
        (ContRepresentation.intertwiningMapEquiv (π := πW) (ρ := πUj)).symm f_alg
      have hf0 : f_cont = 0 :=
        ContRepresentation.eq_zero_of_isEmpty_equiv hπW_irr hπUj_irr hempty f_cont
      have hf_alg0 : f_alg = 0 := by
        simpa [f_cont] using congrArg
          (ContRepresentation.intertwiningMapEquiv (π := πW) (ρ := πUj)) hf0
      intro w
      exact congrArg (fun F : Representation.IntertwiningMap _ _ ↦ F.toLinearMap w) hf_alg0
    have : Nontrivial W.toSubmodule := hW_irr.nontrivial
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W.toSubmodule)
    apply hw₀
    apply Subtype.ext
    apply eDS.toLinearEquiv.injective
    rw [Submodule.coe_zero, map_zero]
    exact DirectSum.ext fun j ↦ hproj_zero j w₀
  obtain ⟨j, rfl⟩ := hex_j
  exact hmU_le j

/-- `tensorAction π` contains an irreducible subrepresentation isomorphic to the maximal coupled
spin representation `symPower (∑ i : ι, d i)`. -/
theorem exists_irreducible_subrepresentation_sum_spin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ}
    {π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i)))) :
    ∃ W : Subrepresentation (tensorAction π).toRepresentation,
      W.toRepresentation.IsIrreducible ∧
      Nonempty (W.toRepresentation.Equiv (symPower (∑ i : ι, d i))) := by
  obtain ⟨r, U, m, hirr, -, hm_eq, -, j, hj⟩ :=
    tensorAction_orthogonal_decomposition hπc hπu hπe
  exact ⟨U j, hirr j, hj ▸ hm_eq j⟩

end TensorActionBounds

/-! ### 2. Lemma 3.1: Action of an Invariant Perfect Tensor on Irreducible Sectors -/

section Proposition31

/-- The `SU(2)`-subrepresentation of `H_{Aᶜ}` obtained by mapping a subrepresentation `W` of `H_A`
along the equivariant bipartition operator `intertwinerOfTensor A U I`. -/
def intertwinerSubrep {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI : IsInvariantTensor π I)
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation) :
    Subrepresentation
      (tensorAction (fun i : {i : Fin n // i ∉ A} ↦ π i.1)).toRepresentation where
  toSubmodule := W.toSubmodule.map (intertwinerOfTensor A U I)
  apply_mem_toSubmodule g := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨tensorAction (fun i : A ↦ π i.1) g w, W.apply_mem_toSubmodule g hw, ?_⟩
    exact LinearMap.congr_fun (intertwinerOfTensor_isIntertwining hI A hU_inv g) w

/-- Definitional expansion of `intertwinerSubrep`. -/
theorem intertwinerSubrep_def {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI : IsInvariantTensor π I)
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation) :
    intertwinerSubrep hI A hU_inv W =
      { toSubmodule := W.toSubmodule.map (intertwinerOfTensor A U I)
        apply_mem_toSubmodule := fun g ↦ by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨tensorAction (fun i : A ↦ π i.1) g w, W.apply_mem_toSubmodule g hw,
            LinearMap.congr_fun (intertwinerOfTensor_isIntertwining hI A hU_inv g) w⟩ } := by
  rfl

/-- The underlying submodule of `intertwinerSubrep` is the image of `W` under
`intertwinerOfTensor A U I`. -/
@[simp, grind =]
theorem toSubmodule_intertwinerSubrep {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI : IsInvariantTensor π I)
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation) :
    (intertwinerSubrep hI A hU_inv W).toSubmodule =
      W.toSubmodule.map (intertwinerOfTensor A U I) := by rfl

private lemma norm_sq_intertwinerOfTensor_eq {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} {l : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id)
    (v : EuclideanSpace ℂ (∀ i : A, Fin (d i + 1))) :
    ‖intertwinerOfTensor A U I v‖ ^ 2 = l * ‖v‖ ^ 2 := by
  have hJ := (intertwinerOfTensor_adjoint_comp_eq_iff A hU_unit hU_unit' I (l : ℂ)).mpr hl
  have h1 : ⟪v, ((intertwinerOfTensor A U I).adjoint ∘ₗ intertwinerOfTensor A U I) v⟫_ℂ =
      ((‖intertwinerOfTensor A U I v‖ ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ⟪v, ((l : ℂ) •
        (LinearMap.id : EuclideanSpace ℂ (∀ i : A, Fin (d i + 1)) →ₗ[ℂ] _)) v⟫_ℂ =
      ((l * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [hJ] at h1
  exact_mod_cast h1.symm.trans h2

private def intertwinerSubrepLinearEquiv {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI_inv : IsInvariantTensor π I) (hI_ne : I ≠ 0)
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    {l : ℝ} (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation) :
    W.toRepresentation.Equiv (intertwinerSubrep hI_inv A hU_inv W).toRepresentation := by
  have hl_pos : 0 < l := IsPerfectTensor.scale_pos hI_ne A hl
  let f : W.toSubmodule →ₗ[ℂ] (intertwinerSubrep hI_inv A hU_inv W).toSubmodule :=
    { toFun w := ⟨intertwinerOfTensor A U I w.1, ⟨w.1, w.2, rfl⟩⟩
      map_add' x y := Subtype.ext (map_add (intertwinerOfTensor A U I) x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul (intertwinerOfTensor A U I) c x.1) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [← sub_eq_zero]
    have h0 : intertwinerOfTensor A U I (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hn := norm_sq_intertwinerOfTensor_eq A hU_unit hU_unit' hl (x.1 - y.1)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hn
    have hvn : ‖x.1 - y.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1 - y.1‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvn)
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩) fun g ↦ ?_
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  change intertwinerOfTensor A U I (tensorAction (fun i : A ↦ π i.1) g w.1) =
    tensorAction (fun i : {i : Fin n // i ∉ A} ↦ π i.1) g (intertwinerOfTensor A U I w.1)
  exact LinearMap.congr_fun (intertwinerOfTensor_isIntertwining hI_inv A hU_inv g) w.1

/-- **Lemma 3.1(1)** (`Chapters/Limitations_on_spin.tex`, ):
for any nontrivial `SU(2)`-invariant perfect tensor `I` and bipartition `2 * A.card ≤ n`,
`intertwinerOfTensor A U I` maps every irreducible spin-`m` subrepresentation `W ≤ H_A` onto an
irreducible spin-`m` subrepresentation `intertwinerSubrep _ A _ W ≤ H_{Aᶜ}` with underlying
submodule `W.toSubmodule.map (intertwinerOfTensor A U I)`. -/
theorem irreducible_intertwinerSubrep {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (A : Finset (Fin n)) (hA : 2 * A.card ≤ n)
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation)
    (hW_irr : W.toRepresentation.IsIrreducible) {m : ℕ}
    (hW_eq : Nonempty (W.toRepresentation.Equiv (symPower m))) :
    (intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A hU_inv
        W).toRepresentation.IsIrreducible ∧
      Nonempty ((intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A hU_inv
        W).toRepresentation.Equiv (symPower m)) := by
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff π I).mp hI
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf A hA
  let eJ := intertwinerSubrepLinearEquiv hI_inv hI_ne A hU_unit hU_unit' hU_inv hl W
  refine ⟨Representation.isIrreducible_of_linearEquiv eJ.toLinearEquiv
    (fun g w ↦ Representation.IntertwiningMap.isIntertwining _ _ eJ.toIntertwiningMap g w)
    hW_irr, ⟨eJ.symm.trans hW_eq.some⟩⟩

/-- Existence of a unitary `SU(2)`-intertwining linear isometry equivalence
`Φ : W.toSubmodule ≃ₗᵢ[ℂ] (intertwinerSubrep _ A _ W).toSubmodule` for Lemma 3.1(2). -/
theorem exists_unitary_intertwiner_on_intertwinerSubrep {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (A : Finset (Fin n)) (hA : 2 * A.card ≤ n)
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation) :
    ∃ Φ : W.toSubmodule ≃ₗᵢ[ℂ]
        (intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A hU_inv W).toSubmodule,
      ∀ (g : SU2) (w : W.toSubmodule),
        Φ (W.toRepresentation g w) =
          (intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A hU_inv
            W).toRepresentation g (Φ w) := by
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff π I).mp hI
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf A hA
  have hl_pos : 0 < l := IsPerfectTensor.scale_pos hI_ne A hl
  have hs_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  let eJ := intertwinerSubrepLinearEquiv hI_inv hI_ne A hU_unit hU_unit' hU_inv hl W
  let c : ℂ := ((Real.sqrt l)⁻¹ : ℝ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hs_pos.ne')
  let e_scaled : W.toSubmodule ≃ₗ[ℂ] (intertwinerSubrep hI_inv A hU_inv W).toSubmodule :=
    LinearEquiv.ofLinearMap (c • eJ.toLinearMap) (c⁻¹ • eJ.symm.toLinearMap)
      (LinearMap.ext fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hc0])
      (LinearMap.ext fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hc0])
  refine ⟨{ e_scaled with
    norm_map' w := by
      have hn : ‖(e_scaled w).1‖ ^ 2 = ‖w.1‖ ^ 2 := by
        change ‖c • intertwinerOfTensor A U I w.1‖ ^ 2 = ‖w.1‖ ^ 2
        rw [norm_smul, mul_pow, norm_sq_intertwinerOfTensor_eq A hU_unit hU_unit' hl w.1]
        have hcn : ‖c‖ ^ 2 = l⁻¹ := by
          rw [show ‖c‖ = (Real.sqrt l)⁻¹ from by
            rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)],
            inv_pow, Real.sq_sqrt hl_pos.le]
        rw [hcn, inv_mul_cancel_left₀ hl_pos.ne']
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn }, fun g w ↦ ?_⟩
  apply Subtype.ext
  have hg : (eJ (W.toRepresentation g w)).1 =
      tensorAction (fun i : {i : Fin n // i ∉ A} ↦ π i.1) g (eJ w).1 :=
    congrArg Subtype.val
      (Representation.IntertwiningMap.isIntertwining _ _ eJ.toIntertwiningMap g w)
  change c • (eJ (W.toRepresentation g w)).1 =
    tensorAction (fun i : {i : Fin n // i ∉ A} ↦ π i.1) g (c • (eJ w).1)
  rw [hg, map_smul]

/-- **Lemma 3.1(2), fixed-scaling form**: given `(bipartitionOp A I).adjoint ∘ₗ bipartitionOp
A I = l • id`, on any irreducible subrepresentation `W ≤ H_A` and any unitary `SU(2)`-intertwining
linear isometry equivalence `Φ : W.toSubmodule ≃ₗᵢ[ℂ] (intertwinerSubrep _ A _ W).toSubmodule`,
`intertwinerOfTensor A U I` acts as `μ • Φ` for a scalar `μ : ℂ` satisfying `‖μ‖ ^ 2 = l`. -/
theorem exists_smul_of_intertwinerOfTensor {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI_inv : IsInvariantTensor π I)
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    {l : ℝ} (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id)
    (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation)
    (hW_irr : W.toRepresentation.IsIrreducible)
    (Φ : W.toSubmodule ≃ₗᵢ[ℂ] (intertwinerSubrep hI_inv A hU_inv W).toSubmodule)
    (hΦ : ∀ (g : SU2) (w : W.toSubmodule),
      Φ (W.toRepresentation g w) =
        (intertwinerSubrep hI_inv A hU_inv W).toRepresentation g (Φ w)) :
    ∃ μ : ℂ, (∀ w : W.toSubmodule, intertwinerOfTensor A U I w.1 = μ • (Φ w).1) ∧
      ‖μ‖ ^ 2 = l := by
  let W' := intertwinerSubrep hI_inv A hU_inv W
  let _ := hW_irr
  let Jres : W.toSubmodule →ₗ[ℂ] W'.toSubmodule :=
    { toFun w := ⟨intertwinerOfTensor A U I w.1, ⟨w.1, w.2, rfl⟩⟩
      map_add' x y := Subtype.ext (map_add (intertwinerOfTensor A U I) x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul (intertwinerOfTensor A U I) c x.1) }
  let T_lin : W.toSubmodule →ₗ[ℂ] W.toSubmodule := Φ.symm.toLinearEquiv.toLinearMap ∘ₗ Jres
  have hT_int : ∀ (g : SU2) (w : W.toSubmodule),
      T_lin (W.toRepresentation g w) = W.toRepresentation g (T_lin w) := by
    intro g w
    have hJw : Jres (W.toRepresentation g w) = W'.toRepresentation g (Jres w) :=
      Subtype.ext (LinearMap.congr_fun
        (intertwinerOfTensor_isIntertwining hI_inv A hU_inv g) w.1)
    change Φ.symm (Jres (W.toRepresentation g w)) = W.toRepresentation g (Φ.symm (Jres w))
    rw [hJw]
    exact Φ.injective (by rw [Φ.apply_symm_apply, hΦ g (Φ.symm (Jres w)), Φ.apply_symm_apply])
  obtain ⟨μ, hμ⟩ :=
    Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := W.toRepresentation) T_lin hT_int
  have hJw_eq : ∀ w : W.toSubmodule, intertwinerOfTensor A U I w.1 = μ • (Φ w).1 := by
    intro w
    have hΦw := congrArg (fun x : W.toSubmodule ↦ (Φ x).1) (hμ w)
    simpa [T_lin, Jres, map_smul] using hΦw
  have : Nontrivial W.toSubmodule := hW_irr.nontrivial
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W.toSubmodule)
  have hw₀_pos : 0 < ‖w₀.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hw₀ (Subtype.ext h0))
  have hnorm_eq : l * ‖w₀.1‖ ^ 2 = ‖μ‖ ^ 2 * ‖w₀.1‖ ^ 2 := by
    calc l * ‖w₀.1‖ ^ 2
        = ‖intertwinerOfTensor A U I w₀.1‖ ^ 2 :=
          (norm_sq_intertwinerOfTensor_eq A hU_unit hU_unit' hl w₀.1).symm
      _ = ‖μ • (Φ w₀).1‖ ^ 2 := by rw [hJw_eq w₀]
      _ = ‖μ‖ ^ 2 * ‖(Φ w₀).1‖ ^ 2 := by rw [norm_smul, mul_pow]
      _ = ‖μ‖ ^ 2 * ‖w₀.1‖ ^ 2 := by
          have hiso : ‖(Φ w₀).1‖ = ‖w₀.1‖ := Φ.norm_map w₀
          rw [hiso]
  exact ⟨μ, hJw_eq, mul_right_cancel₀ hw₀_pos.ne' hnorm_eq.symm⟩

/-- **Lemma 3.1(2)** (`Chapters/Limitations_on_spin.tex`, ):
for any nontrivial `SU(2)`-invariant perfect tensor `I` and bipartition `2 * A.card ≤ n`, there
exists a strictly positive bipartition scale `l > 0` (`I_A† I_A = l • 1`) such that on **every**
irreducible subrepresentation `W ≤ H_A`, `intertwinerOfTensor A U I` acts as `μ • Φ` with uniform
squared modulus `‖μ‖ ^ 2 = l` independent of the spin sector `W`. -/
theorem intertwinerOfTensor_eq_smul_on_irreducible {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (A : Finset (Fin n)) (hA : 2 * A.card ≤ n)
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i) :
    ∃ l : ℝ, 0 < l ∧
      (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id ∧
      ∀ (W : Subrepresentation (tensorAction (fun i : A ↦ π i.1)).toRepresentation),
        W.toRepresentation.IsIrreducible →
        ∀ (Φ : W.toSubmodule ≃ₗᵢ[ℂ]
            (intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A
              hU_inv W).toSubmodule),
          (∀ (g : SU2) (w : W.toSubmodule),
            Φ (W.toRepresentation g w) =
              (intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A hU_inv
                W).toRepresentation g (Φ w)) →
          ∃ μ : ℂ, (∀ w : W.toSubmodule, intertwinerOfTensor A U I w.1 = μ • (Φ w).1) ∧
            ‖μ‖ ^ 2 = l := by
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff π I).mp hI
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf A hA
  refine ⟨l, IsPerfectTensor.scale_pos hI_ne A hl, hl, fun W hW_irr Φ hΦ ↦ ?_⟩
  exact exists_smul_of_intertwinerOfTensor hI_inv A hU_unit hU_unit' hU_inv hl W hW_irr Φ hΦ

end Proposition31

/-! ### 3. Lemma 3.2: Even-Valence Spin Equality -/

section Proposition32

/-- General spin-sum inequality (`Chapters/Limitations_on_spin.tex`, eq. (3.2)): for any nontrivial
`SU(2)`-invariant perfect tensor `I` and any subset `A` with `2 * A.card ≤ n`,
`∑ i ∈ A, d i ≤ ∑ i ∈ Finset.univ \ A, d i`. -/
theorem sum_spin_le_of_card_le {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (A : Finset (Fin n)) (hA : 2 * A.card ≤ n) :
    ∑ i ∈ A, d i ≤ ∑ i ∈ Finset.univ \ A, d i := by
  have hU_ex : ∀ i : A, ∃ U : Matrix (Fin (d i.1 + 1)) (Fin (d i.1 + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (siteMatrix (π i.1) g)ᵀ * U * siteMatrix (π i.1) g = U :=
    fun i ↦ exists_unitary_invariantForm_matrix (π i.1) (hπu i.1) (hπe i.1)
  choose U hU1 hU2 hUinv using hU_ex
  obtain ⟨W, hW_irr, hW_eq⟩ := exists_irreducible_subrepresentation_sum_spin
    (π := fun i : A ↦ π i.1) (fun i ↦ hπc i.1) (fun i ↦ hπu i.1) (fun i ↦ hπe i.1)
  obtain ⟨hW'_irr, hW'_eq⟩ :=
    irreducible_intertwinerSubrep hI hI_ne A hA hU1 hU2 hUinv W hW_irr hW_eq
  have hle := le_sum_spin_of_irreducible_subrepresentation
    (π := fun i : {i : Fin n // i ∉ A} ↦ π i.1)
    (fun i ↦ hπc i.1) (fun i ↦ hπu i.1) (fun i ↦ hπe i.1)
    (intertwinerSubrep ((isInvariantPerfectTensor_iff π I).mp hI).1 A hUinv W)
    hW'_irr hW'_eq
  have hsumA : (∑ i : A, d i.1) = ∑ i ∈ A, d i := A.sum_coe_sort d
  have hsumAc : (∑ i : {i : Fin n // i ∉ A}, d i.1) = ∑ i ∈ Finset.univ \ A, d i := by
    rw [← (Finset.univ \ A).sum_coe_sort d]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp)
      (fun i : {i : Fin n // i ∉ A} ↦ d i.1)
      (fun i : (Finset.univ \ A : Finset (Fin n)) ↦ d i.1) (fun _ ↦ rfl)
  omega

/-- Balanced-bipartition spin-sum equality (`Chapters/Limitations_on_spin.tex`,
): when `n = 2 * k` and `A.card = k`,
`∑ i ∈ A, d i = ∑ i ∈ Finset.univ \ A, d i`. -/
theorem sum_spin_eq_of_balanced {n k : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (hn : n = 2 * k) (A : Finset (Fin n)) (hA : A.card = k) :
    ∑ i ∈ A, d i = ∑ i ∈ Finset.univ \ A, d i := by
  have h1 := sum_spin_le_of_card_le hπc hπu hπe hI hI_ne A (by omega)
  have hcard_compl : (Finset.univ \ A).card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have h2 := sum_spin_le_of_card_le hπc hπu hπe hI hI_ne (Finset.univ \ A) (by omega)
  have hsdiff : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
  rw [hsdiff] at h2
  exact le_antisymm h1 h2

/-- **Lemma 3.2** (`Chapters/Limitations_on_spin.tex`, ): every
nontrivial `SU(2)`-invariant perfect tensor of even valence `n` has equal spins on all legs
(`∀ i j : Fin n, d i = d j`). -/
theorem spin_eq_of_even_valence {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (hn : Even n)
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0) :
    ∀ i j : Fin n, d i = d j := by
  intro i j
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k, hnk⟩ := hn
  have hn2 : n = 2 * k := by omega
  have hk1 : 1 ≤ k := by
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hi_lt : i.1 < n := i.2
    have hj_lt : j.1 < n := j.2
    omega
  let R : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hR_card : R.card = 2 * k - 2 := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hkR : k - 1 ≤ R.card := by omega
  obtain ⟨S, hSR, hS_card⟩ := Finset.exists_subset_card_eq hkR
  have hiS : i ∉ S := fun hi ↦
    (Finset.mem_erase.mp (Finset.erase_subset j _ (hSR hi))).1 rfl
  have hjS : j ∉ S := fun hj ↦ (Finset.mem_erase.mp (hSR hj)).1 rfl
  let A₁ : Finset (Fin n) := insert i S
  let A₂ : Finset (Fin n) := insert j S
  have hA₁_card : A₁.card = k := by rw [Finset.card_insert_of_notMem hiS]; omega
  have hA₂_card : A₂.card = k := by rw [Finset.card_insert_of_notMem hjS]; omega
  have heq₁ := sum_spin_eq_of_balanced hπc hπu hπe hI hI_ne hn2 A₁ hA₁_card
  have heq₂ := sum_spin_eq_of_balanced hπc hπu hπe hI hI_ne hn2 A₂ hA₂_card
  have htot₁ : ∑ x ∈ Finset.univ \ A₁, d x + ∑ x ∈ A₁, d x = ∑ x : Fin n, d x :=
    Finset.sum_sdiff (Finset.subset_univ A₁)
  have htot₂ : ∑ x ∈ Finset.univ \ A₂, d x + ∑ x ∈ A₂, d x = ∑ x : Fin n, d x :=
    Finset.sum_sdiff (Finset.subset_univ A₂)
  have hs₁ : ∑ x ∈ A₁, d x = d i + ∑ x ∈ S, d x := Finset.sum_insert hiS
  have hs₂ : ∑ x ∈ A₂, d x = d j + ∑ x ∈ S, d x := Finset.sum_insert hjS
  omega

end Proposition32

/-! ### 4. Lemma 3.3: Odd-Valence Spin Bounds -/

section Proposition33

private lemma odd_valence_perm_split {k : ℕ} (d : Fin (2 * k + 1) → ℕ)
    (σ : Equiv.Perm (Fin (2 * k + 1))) :
    ∃ L : Finset (Fin (2 * k + 1)),
      L.card = k ∧
      (∀ x, x ∈ L ↔ (σ.symm x).1 < k) ∧
      ∑ i ∈ L, d i = ∑ r : Fin k, d (σ (Fin.castLE (by omega) r)) ∧
      ∑ i ∈ Finset.univ \ L, d i =
        ∑ s : Fin (k + 1), d (σ (Fin.cast (by omega) (Fin.natAdd k s))) := by
  let embL : Fin k ↪ Fin (2 * k + 1) :=
    (Fin.castLEEmb (by omega : k ≤ 2 * k + 1)).trans σ.toEmbedding
  let fR : Fin (k + 1) → Fin (2 * k + 1) :=
    fun s ↦ σ (Fin.cast (by omega) (Fin.natAdd k s))
  have hfR_inj : Function.Injective fR := fun s₁ s₂ hs ↦ by
    have hv := congrArg Fin.val (σ.injective hs)
    simp only [Fin.val_cast, Fin.val_natAdd] at hv
    ext; omega
  let L : Finset (Fin (2 * k + 1)) := Finset.univ.map embL
  have hmemL : ∀ x, x ∈ L ↔ (σ.symm x).1 < k := by
    intro x
    simp only [L, Finset.mem_map, Finset.mem_univ, true_and, embL,
      Function.Embedding.trans_apply, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨r, hr⟩
      have hsymm : σ.symm x = Fin.castLE (by omega) r :=
        σ.symm_apply_eq.mpr (by simpa using hr.symm)
      rw [hsymm]; exact r.2
    · intro hlt
      refine ⟨⟨(σ.symm x).1, hlt⟩, ?_⟩
      have hcast : Fin.castLE (by omega) ⟨(σ.symm x).1, hlt⟩ = σ.symm x := by ext; rfl
      simp [hcast]
  have hcompl : Finset.univ \ L = Finset.univ.image fR := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hmemL, not_lt, Finset.mem_image]
    constructor
    · intro hx
      have hx_lt : (σ.symm x).1 < 2 * k + 1 := (σ.symm x).2
      let s₀ : Fin (k + 1) := ⟨(σ.symm x).1 - k, by omega⟩
      refine ⟨s₀, ?_⟩
      have hcast : Fin.cast (by omega) (Fin.natAdd k s₀) = σ.symm x := by
        ext
        simp only [Fin.val_cast, Fin.val_natAdd, s₀]
        omega
      change σ (Fin.cast _ (Fin.natAdd k s₀)) = x
      rw [hcast, σ.apply_symm_apply]
    · rintro ⟨s, rfl⟩
      change k ≤ (σ.symm (σ (Fin.cast _ (Fin.natAdd k s)))).1
      rw [σ.symm_apply_apply]
      simp [Fin.val_natAdd]
  refine ⟨L, by simp [L], hmemL, by simp [L, embL], ?_⟩
  rw [hcompl, Finset.sum_image fun s₁ _ s₂ _ hs ↦ hfR_inj hs]

/-- **Lemma 3.3, subset form** (`Chapters/Limitations_on_spin.tex`, ):
for any nontrivial `SU(2)`-invariant perfect tensor `I` of odd valence `2 * k + 1` and any
`k`-element subset `A`, `∑ i ∈ A, d i ≤ ∑ i ∈ Finset.univ \ A, d i`. -/
theorem sum_spin_le_of_odd_valence {k : ℕ} {d : Fin (2 * k + 1) → ℕ}
    {π : ∀ i : Fin (2 * k + 1), ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin (2 * k + 1), Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (A : Finset (Fin (2 * k + 1))) (hA : A.card = k) :
    ∑ i ∈ A, d i ≤ ∑ i ∈ Finset.univ \ A, d i :=
  sum_spin_le_of_card_le hπc hπu hπe hI hI_ne A (by omega)

/-- **Lemma 3.3, index-ordered form** (`Chapters/Limitations_on_spin.tex`,
): for any nontrivial `SU(2)`-invariant perfect tensor `I` of odd valence
`2 * k + 1` and any leg permutation `σ : Equiv.Perm (Fin (2 * k + 1))` (in particular one sorting
`d` in nonincreasing order), the sum of the first `k` spins is at most the sum of the remaining
`k + 1` spins. -/
theorem sum_largest_spins_le_of_odd_valence {k : ℕ} {d : Fin (2 * k + 1) → ℕ}
    {π : ∀ i : Fin (2 * k + 1), ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin (2 * k + 1), Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (σ : Equiv.Perm (Fin (2 * k + 1))) :
    ∑ r : Fin k, d (σ (Fin.castLE (by omega) r)) ≤
      ∑ s : Fin (k + 1), d (σ (Fin.cast (by omega) (Fin.natAdd k s))) := by
  obtain ⟨L, hL_card, -, hL_sum, hR_sum⟩ := odd_valence_perm_split d σ
  rw [← hL_sum, ← hR_sum]
  exact sum_spin_le_of_odd_valence hπc hπu hπe hI hI_ne L hL_card

/-- Decreasingly sorted existence form of Lemma 3.3: there exists a
permutation `σ` sorting `d` in nonincreasing order (`Antitone (d ∘ σ)`) such that
`∑ r : Fin k, d (σ (Fin.castLE _ r)) ≤ ∑ s : Fin (k + 1), d (σ (Fin.cast _ (Fin.natAdd k s)))`. -/
theorem exists_sorted_spins_le_of_odd_valence {k : ℕ} {d : Fin (2 * k + 1) → ℕ}
    {π : ∀ i : Fin (2 * k + 1), ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin (2 * k + 1), Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (2 * k + 1)), Antitone (d ∘ σ) ∧
      ∑ r : Fin k, d (σ (Fin.castLE (by omega) r)) ≤
        ∑ s : Fin (k + 1), d (σ (Fin.cast (by omega) (Fin.natAdd k s))) := by
  let σ := Tuple.sort (fun i : Fin (2 * k + 1) ↦ OrderDual.toDual (d i))
  have hσ : Antitone (d ∘ σ) := Tuple.monotone_sort (fun i ↦ OrderDual.toDual (d i))
  exact ⟨σ, hσ, sum_largest_spins_le_of_odd_valence hπc hπu hπe hI hI_ne σ⟩

/-- Equivalence between the decreasingly sorted inequality and all
`(k, k + 1)`-bipartition inequalities (`Chapters/Limitations_on_spin.tex`, line 66). -/
theorem sorted_sum_spin_le_iff {k : ℕ} (d : Fin (2 * k + 1) → ℕ)
    (σ : Equiv.Perm (Fin (2 * k + 1))) (hσ : Antitone (d ∘ σ)) :
    (∑ r : Fin k, d (σ (Fin.castLE (by omega) r)) ≤
        ∑ s : Fin (k + 1), d (σ (Fin.cast (by omega) (Fin.natAdd k s)))) ↔
      ∀ A : Finset (Fin (2 * k + 1)), A.card = k →
        ∑ i ∈ A, d i ≤ ∑ i ∈ Finset.univ \ A, d i := by
  obtain ⟨L, hL_card, hmemL, hL_sum, hR_sum⟩ := odd_valence_perm_split d σ
  constructor
  · intro hsorted A hA
    have hAL_le : ∑ i ∈ A, d i ≤ ∑ i ∈ L, d i := by
      have hcard_eq : (A \ L).card = (L \ A).card := by
        have h1 := Finset.card_inter_add_card_sdiff A L
        have h2 := Finset.card_inter_add_card_sdiff L A
        rw [Finset.inter_comm] at h2
        omega
      let e : {x // x ∈ A \ L} ≃ {y // y ∈ L \ A} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
      have hdiff_le : ∑ x ∈ A \ L, d x ≤ ∑ y ∈ L \ A, d y := by
        rw [← (A \ L).sum_coe_sort d, ← (L \ A).sum_coe_sort d,
          ← Equiv.sum_comp e (fun y ↦ d y.1)]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hx_idx : k ≤ (σ.symm x.1).1 :=
          Nat.le_of_not_lt ((hmemL x.1).not.mp (Finset.mem_sdiff.mp x.2).2)
        have hy_idx : (σ.symm (e x).1).1 < k :=
          (hmemL (e x).1).mp (Finset.mem_sdiff.mp (e x).2).1
        have hle_idx : σ.symm (e x).1 ≤ σ.symm x.1 := Fin.le_def.mpr (by omega)
        have hd_le : d (σ (σ.symm x.1)) ≤ d (σ (σ.symm (e x).1)) := hσ hle_idx
        simpa using hd_le
      have hA_split : ∑ x ∈ A \ L, d x + ∑ x ∈ A ∩ L, d x = ∑ x ∈ A, d x := by
        have hAL : A \ (A ∩ L) = A \ L := by ext; simp
        simpa only [hAL] using Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := L))
      have hL_split : ∑ x ∈ L \ A, d x + ∑ x ∈ L ∩ A, d x = ∑ x ∈ L, d x := by
        have hLA : L \ (L ∩ A) = L \ A := by ext; simp
        simpa only [hLA] using Finset.sum_sdiff (Finset.inter_subset_left (s₁ := L) (s₂ := A))
      rw [Finset.inter_comm] at hL_split
      omega
    have htotA : ∑ x ∈ Finset.univ \ A, d x + ∑ x ∈ A, d x = ∑ x, d x :=
      Finset.sum_sdiff (Finset.subset_univ A)
    have htotL : ∑ x ∈ Finset.univ \ L, d x + ∑ x ∈ L, d x = ∑ x, d x :=
      Finset.sum_sdiff (Finset.subset_univ L)
    omega
  · intro hforall
    rw [← hL_sum, ← hR_sum]
    exact hforall L hL_card

end Proposition33

/-! ### 5. Example 3.4 and Automatic Perfectness of 3-Valent Invariant Tensors -/

section ExamplesAndValenceThree

private def tensorActionSingletonEquiv {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (i₀ : Fin n) :
    (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1)).toRepresentation.Equiv
      (π i₀).toRepresentation := by
  let idx : Fin (d i₀ + 1) ≃ (∀ i : ({i₀} : Finset (Fin n)), Fin (d i.1 + 1)) :=
    { toFun r i := Fin.cast (by rw [Finset.mem_singleton.mp i.2]) r
      invFun σ := σ ⟨i₀, Finset.mem_singleton_self i₀⟩
      left_inv r := by simp
      right_inv σ := by
        funext ⟨i, hi⟩
        rcases Finset.mem_singleton.mp hi with rfl
        rfl }
  let e : EuclideanSpace ℂ (∀ i : ({i₀} : Finset (Fin n)), Fin (d i.1 + 1)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (d i₀ + 1)) :=
    { toFun v := WithLp.toLp 2 (v.ofLp ∘ idx)
      invFun w := WithLp.toLp 2 (w.ofLp ∘ idx.symm)
      left_inv v := by ext σ; simp [Function.comp_apply]
      right_inv w := by ext r; simp [Function.comp_apply]
      map_add' x y := by ext r; rfl
      map_smul' c x := by ext r; rfl }
  refine Representation.Equiv.mk e fun g ↦ LinearMap.ext fun v ↦ ?_
  ext r
  have h1 : (e (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1) g v)).ofLp r =
      ((Matrix.piKronecker fun i : ({i₀} : Finset (Fin n)) ↦
        siteMatrix (π i.1) g).toEuclideanLin v).ofLp (idx r) := by
    change (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1) g v).ofLp (idx r) = _
    rw [tensorAction_apply]
  have h2 : (π i₀ g (e v)).ofLp r =
      ((siteMatrix (π i₀) g).toEuclideanLin (e v)).ofLp r := by
    rw [toEuclideanLin_siteMatrix]; rfl
  change (e (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1) g v)).ofLp r =
    (π i₀ g (e v)).ofLp r
  rw [h1, h2, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
  rw [← Equiv.sum_comp idx]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod : (∏ i : ({i₀} : Finset (Fin n)), siteMatrix (π i.1) g (idx r i) (idx s i)) =
      siteMatrix (π i₀) g r s := by
    have huniv : (Finset.univ : Finset ({i₀} : Finset (Fin n))) =
        {⟨i₀, Finset.mem_singleton_self i₀⟩} := by
      ext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ Finset.mem_univ _⟩
    rw [huniv, Finset.prod_singleton]
    simp [idx]
  rw [hprod]
  rfl

/-- **Example 3.4(1)** (`Chapters/Limitations_on_spin.tex`, line 70): no nontrivial
`SU(2)`-invariant tensor on four qubits and one spin-`2` particle (`d = ![1, 1, 1, 1, 4]`) can be
perfect. -/
theorem not_isInvariantPerfectTensor_four_qubits_spin_two
    {π : ∀ i : Fin 5, ContRepresentation ℂ SU2
      (EuclideanSpace ℂ (Fin (![1, 1, 1, 1, 4] i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (![1, 1, 1, 1, 4] i))))
    {I : EuclideanSpace ℂ (∀ i : Fin 5, Fin (![1, 1, 1, 1, 4] i + 1))}
    (hI_ne : I ≠ 0) :
    ¬ IsInvariantPerfectTensor π I := by
  intro hI
  have hle := sum_spin_le_of_odd_valence (k := 2) (d := ![1, 1, 1, 1, 4])
    hπc hπu hπe hI hI_ne ({0, 4} : Finset (Fin 5)) (by decide)
  revert hle
  decide

/-- Non-vacuity witness for Example 3.4(1): there exist continuous unitary site representations
`π i ≃ symPower (![1, 1, 1, 1, 4] i)` and a **nonzero** `SU(2)`-invariant tensor `I ≠ 0` on
`1/2 ⊗ 1/2 ⊗ 1/2 ⊗ 1/2 ⊗ 2`. -/
theorem exists_nonzero_isInvariantTensor_four_qubits_spin_two :
    ∃ (π : ∀ i : Fin 5, ContRepresentation ℂ SU2
        (EuclideanSpace ℂ (Fin (![1, 1, 1, 1, 4] i + 1))))
      (I : EuclideanSpace ℂ (∀ i : Fin 5, Fin (![1, 1, 1, 1, 4] i + 1))),
      (∀ i, Continuous (π i)) ∧
      (∀ i, ContRepresentation.IsUnitary (π i)) ∧
      (∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (![1, 1, 1, 1, 4] i)))) ∧
      I ≠ 0 ∧ IsInvariantTensor π I := by
  let d : Fin 5 → ℕ := ![1, 1, 1, 1, 4]
  have hmodel : ∀ i : Fin 5,
      ∃ πi : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))),
        Continuous πi ∧ ContRepresentation.IsUnitary πi ∧
        Nonempty (πi.toRepresentation.Equiv (symPower (d i))) := by
    intro i
    obtain ⟨e, he⟩ :=
      ContRepresentation.exists_isUnitary_congr (symPowerModel (d i))
        (continuous_symPowerModel (d i))
    obtain ⟨φ⟩ := ContRepresentation.nonempty_equiv_iff.mp
      ⟨(symPowerModel (d i)).congrEquiv e⟩
    exact ⟨ContinuousLinearEquiv.congr e (symPowerModel (d i)),
      ContinuousLinearEquiv.continuous_congr e (continuous_symPowerModel (d i)),
      he, ⟨φ.symm.trans (symPowerModelEquiv (d i)).symm⟩⟩
  choose π hπc hπu hπe using hmodel
  let A : Finset (Fin 5) := {4}
  have hU_ex : ∀ i : A, ∃ U : Matrix (Fin (d i.1 + 1)) (Fin (d i.1 + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (siteMatrix (π i.1) g)ᵀ * U * siteMatrix (π i.1) g = U :=
    fun i ↦ exists_unitary_invariantForm_matrix (π i.1) (hπu i.1) (hπe i.1)
  choose U _ hU2 hUinv using hU_ex
  obtain ⟨W, _, ⟨eW⟩⟩ := exists_irreducible_subrepresentation_sum_spin
    (π := fun i : {i : Fin 5 // i ∉ A} ↦ π i.1)
    (fun i ↦ hπc i.1) (fun i ↦ hπu i.1) (fun i ↦ hπe i.1)
  have hsum4 : (∑ i : {i : Fin 5 // i ∉ A}, d i.1) = 4 := by decide
  have eW4 : W.toRepresentation.Equiv (symPower 4) := hsum4 ▸ eW
  have eA4 : (tensorAction (fun i : A ↦ π i.1)).toRepresentation.Equiv (symPower 4) :=
    (tensorActionSingletonEquiv π 4).trans (hπe 4).some
  let φ : (tensorAction (fun i : A ↦ π i.1)).toRepresentation.Equiv W.toRepresentation :=
    eA4.trans eW4.symm
  let T : EuclideanSpace ℂ (∀ i : A, Fin (d i.1 + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ i : {i : Fin 5 // i ∉ A}, Fin (d i.1 + 1)) :=
    W.toSubmodule.subtype ∘ₗ φ.toLinearMap
  have hUA2 : Matrix.piKronecker U * (Matrix.piKronecker U)ᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ U i * (U i)ᴴ) = fun _ ↦ 1 from funext hU2, Matrix.piKronecker_one]
  let M := Matrix.toEuclideanLin.symm (T ∘ₗ (Matrix.piKronecker U)ᴴ.toEuclideanLin)
  let I : EuclideanSpace ℂ (∀ i : Fin 5, Fin (d i + 1)) :=
    WithLp.toLp 2 fun σ ↦ M (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).2
      (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).1
  have hbM : bipartitionMatrix A I = M := by ext b a; simp [I, bipartitionMatrix_apply]
  have hJ_eq : intertwinerOfTensor A U I = T := by
    rw [intertwinerOfTensor_def, bipartitionOp_def, hbM, Matrix.toEuclideanLin.apply_symm_apply,
      LinearMap.comp_assoc, ← Matrix.toLpLin_mul_same,
      mul_eq_one_comm.mp hUA2, Matrix.toLpLin_one, LinearMap.comp_id]
  have hT_ne : T ≠ 0 := by
    intro hT0
    let v₀ : EuclideanSpace ℂ (∀ i : A, Fin (d i.1 + 1)) :=
      EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ)
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      simpa [v₀] using congrArg (fun v : EuclideanSpace ℂ _ ↦ v.ofLp (fun _ ↦ 0)) h0
    have hφ0 : φ v₀ = 0 := Subtype.ext (LinearMap.congr_fun hT0 v₀)
    exact hv₀ (φ.injective (hφ0.trans (map_zero φ).symm))
  have hI_ne : I ≠ 0 := fun hI0 ↦ hT_ne (hJ_eq ▸ (intertwinerOfTensor_eq_zero_iff A hU2 I).mpr hI0)
  have hI_inv : IsInvariantTensor π I := by
    rw [isInvariantTensor_iff_intertwinerOfTensor A hU2 hUinv I, hJ_eq]
    intro g
    refine LinearMap.ext fun v ↦ ?_
    have hg : (φ (tensorAction (fun i : A ↦ π i.1) g v)).1 =
        tensorAction (fun i : {i : Fin 5 // i ∉ A} ↦ π i.1) g (φ v).1 :=
      congrArg Subtype.val
        (Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v)
    exact hg
  exact ⟨π, I, hπc, hπu, hπe, hI_ne, hI_inv⟩

/-- Parity law for `SU(2)`-invariant tensors: evaluating at the central element `spinNegOne = -1`
forces `Even (∑ i : Fin n, d i)` whenever `I ≠ 0`. -/
theorem even_sum_spin_of_isInvariantTensor {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantTensor π I) (hI_ne : I ≠ 0) :
    Even (∑ i : Fin n, d i) := by
  have hsite : ∀ i : Fin n, siteMatrix (π i) spinNegOne = (-1 : ℂ) ^ (d i) • 1 := by
    intro i
    let φ := (hπe i).some
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_siteMatrix]
    refine LinearMap.ext fun v ↦ ?_
    have hv : φ (π i spinNegOne v) = (-1 : ℂ) ^ (d i) • φ v := by
      have hint := Representation.IntertwiningMap.isIntertwining _ _
        φ.toIntertwiningMap spinNegOne v
      exact hint.trans (symPower_spinNegOne_apply (d i) (φ v))
    have hinj := φ.injective (hv.trans (map_smul φ ((-1 : ℂ) ^ (d i)) v).symm)
    simpa [Matrix.toLpLin_one] using hinj
  have hkr : Matrix.piKronecker (fun i ↦ siteMatrix (π i) spinNegOne) =
      (-1 : ℂ) ^ (∑ i : Fin n, d i) • 1 := by
    ext σ τ
    simp only [Matrix.piKronecker_apply, hsite, Matrix.smul_apply, smul_eq_mul]
    by_cases hστ : σ = τ
    · subst hστ
      simp [Finset.prod_pow_eq_pow_sum]
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀, σ i₀ ≠ τ i₀ := by
        by_contra h; push Not at h; exact hστ (funext h)
      rw [Matrix.one_apply_ne hστ, mul_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Matrix.one_apply_ne hi₀, mul_zero]
  have hg := (isInvariantTensor_iff π I).mp hI spinNegOne
  rw [tensorAction_apply, hkr] at hg
  have hsmul : (-1 : ℂ) ^ (∑ i : Fin n, d i) • I = I := by
    have hL : (((-1 : ℂ) ^ (∑ i : Fin n, d i) •
        (1 : Matrix (∀ i : Fin n, Fin (d i + 1)) _ ℂ)).toEuclideanLin) I =
        (-1 : ℂ) ^ (∑ i : Fin n, d i) • I := by
      ext σ; simp [Matrix.toLpLin_one]
    exact hL.symm.trans hg
  have hpow : (-1 : ℂ) ^ (∑ i : Fin n, d i) = 1 := by
    have hsub : ((-1 : ℂ) ^ (∑ i : Fin n, d i) - 1) • I = 0 := by
      rw [sub_smul, one_smul, hsmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hI_ne)
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hpow

/-- **Example 3.4(3a)** (`Chapters/Limitations_on_spin.tex`, line 72): every nontrivial
`SU(2)`-invariant tensor encoding qubits on all legs (`d = fun _ ↦ 1`) has even valence `Even n`. -/
theorem even_of_isInvariantTensor_qubits {n : ℕ}
    {π : ∀ _ : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) π I) (hI_ne : I ≠ 0) :
    Even n := by
  simpa using even_sum_spin_of_isInvariantTensor (d := fun _ ↦ 1) hπe hI hI_ne

/-- **Example 3.4(3b)** (`Chapters/Limitations_on_spin.tex`, line 74): if an even-valence
nontrivial `SU(2)`-invariant perfect tensor encodes at least one qubit (`∃ i₀, d i₀ = 1`), then
every leg is a qubit (`∀ k, d k = 1`). -/
theorem all_qubits_of_even_valence_exists_qubit {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (hn : Even n)
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) (hI_ne : I ≠ 0)
    (hq : ∃ i₀ : Fin n, d i₀ = 1) :
    ∀ k : Fin n, d k = 1 := by
  obtain ⟨i₀, hi₀⟩ := hq
  intro k
  rw [spin_eq_of_even_valence hπc hπu hπe hn hI hI_ne k i₀, hi₀]

private lemma unitary_adjoint_toLinearMap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : ContRepresentation ℂ SU2 V} (hρ : ContRepresentation.IsUnitary ρ) (g : SU2) :
    (ρ g⁻¹).toLinearMap.adjoint = (ρ g).toLinearMap := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  have h := hρ.inner_map_map g⁻¹ y (ρ g x)
  have hmul : ρ g⁻¹ (ρ g x) = x := by
    change (ρ g⁻¹ * ρ g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hmul] at h
  exact h

/-- **Automatic perfectness of 3-valent invariant tensors** (`Chapters/sufficient_cond.tex`,
line 100): for `n = 3` and arbitrary spins `d : Fin 3 → ℕ` with unitary site representations
`π i ≃ symPower (d i)`, every `SU(2)`-invariant tensor `I` is automatically perfect. -/
theorem isPerfectTensor_of_isInvariantTensor_fin_three {d : Fin 3 → ℕ}
    {π : ∀ i : Fin 3, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    {I : EuclideanSpace ℂ (∀ i : Fin 3, Fin (d i + 1))}
    (hI : IsInvariantTensor π I) :
    IsPerfectTensor I := by
  rw [isPerfectTensor_iff]
  intro A hA
  have hU_ex : ∀ i : A, ∃ U : Matrix (Fin (d i.1 + 1)) (Fin (d i.1 + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (siteMatrix (π i.1) g)ᵀ * U * siteMatrix (π i.1) g = U :=
    fun i ↦ exists_unitary_invariantForm_matrix (π i.1) (hπu i.1) (hπe i.1)
  choose U hU1 hU2 hUinv using hU_ex
  let ρA := tensorAction (fun i : A ↦ π i.1)
  let ρAc := tensorAction (fun i : {i : Fin 3 // i ∉ A} ↦ π i.1)
  have hρAu : ContRepresentation.IsUnitary ρA := isUnitary_tensorAction (fun i ↦ hπu i.1)
  have hρAcu : ContRepresentation.IsUnitary ρAc := isUnitary_tensorAction (fun i ↦ hπu i.1)
  let J := intertwinerOfTensor A U I
  have hadj_intertwine : ∀ g : SU2,
      (J.adjoint ∘ₗ J) ∘ₗ (ρA g).toLinearMap = (ρA g).toLinearMap ∘ₗ (J.adjoint ∘ₗ J) := by
    intro g
    have hadj := congrArg LinearMap.adjoint (intertwinerOfTensor_isIntertwining hI A hUinv g⁻¹)
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      unitary_adjoint_toLinearMap hρAu g, unitary_adjoint_toLinearMap hρAcu g] at hadj
    calc (J.adjoint ∘ₗ J) ∘ₗ (ρA g).toLinearMap
        = J.adjoint ∘ₗ (J ∘ₗ (ρA g).toLinearMap) := LinearMap.comp_assoc _ _ _
      _ = J.adjoint ∘ₗ ((ρAc g).toLinearMap ∘ₗ J) := by
          rw [intertwinerOfTensor_isIntertwining hI A hUinv g]
      _ = ((ρA g).toLinearMap ∘ₗ J.adjoint) ∘ₗ J := by
          rw [← LinearMap.comp_assoc, hadj]
      _ = (ρA g).toLinearMap ∘ₗ (J.adjoint ∘ₗ J) := LinearMap.comp_assoc _ _ _
  have hirr_A : Representation.IsIrreducible ρA.toRepresentation := by
    have hcard : A.card = 0 ∨ A.card = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      refine Representation.isIrreducible_of_finrank_eq_one ρA.toRepresentation ?_
      rw [finrank_euclideanSpace, Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty]
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
      have hirr_i₀ : Representation.IsIrreducible (π i₀).toRepresentation :=
        Representation.isIrreducible_of_linearEquiv (hπe i₀).some.symm.toLinearEquiv
          (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _
            (hπe i₀).some.symm.toIntertwiningMap g v)
          (isIrreducible_symPower (d i₀))
      exact Representation.isIrreducible_of_linearEquiv
        (tensorActionSingletonEquiv π i₀).symm.toLinearEquiv
        (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _
          (tensorActionSingletonEquiv π i₀).symm.toIntertwiningMap g v)
        hirr_i₀
  let f : ContIntertwiningMap ρA ρA :=
    { toContinuousLinearMap := LinearMap.toContinuousLinearMap (J.adjoint ∘ₗ J)
      isIntertwining' g := ContinuousLinearMap.ext fun v ↦
        LinearMap.congr_fun (hadj_intertwine g) v }
  obtain ⟨c, hc⟩ := ContRepresentation.exists_eq_smul_one_of_isIrreducible ρA hirr_A f
  have hJJ : J.adjoint ∘ₗ J = c • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    exact congrArg (fun F : ContIntertwiningMap ρA ρA ↦ F v) hc
  let x₀ : EuclideanSpace ℂ (∀ i : A, Fin (d i.1 + 1)) :=
    EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ)
  have hx₀ : ⟪x₀, x₀⟫_ℂ = 1 := by simp [x₀]
  have hc_eq : c = ((‖J x₀‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪x₀, (J.adjoint ∘ₗ J) x₀⟫_ℂ = ((‖J x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : ⟪x₀, (c • (LinearMap.id : EuclideanSpace ℂ (∀ i : A, Fin (d i.1 + 1)) →ₗ[ℂ] _))
        x₀⟫_ℂ = c := by
      rw [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, hx₀, mul_one]
    rw [hJJ] at h1
    exact h2.symm.trans h1
  refine ⟨‖J x₀‖ ^ 2, ?_⟩
  rw [← intertwinerOfTensor_adjoint_comp_eq_iff A hU1 hU2 I, ← hc_eq]
  exact hJJ

end ExamplesAndValenceThree

end Papers.arxiv_2210_02483
