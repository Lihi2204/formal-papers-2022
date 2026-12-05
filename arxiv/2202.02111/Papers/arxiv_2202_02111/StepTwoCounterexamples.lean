module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junze Zhang, "Complex structures on
   stratified Lie algebras", arXiv:2202.02111v1, https://arxiv.org/abs/2202.02111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02111.StepTwoComplex

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Step-2 Counterexamples and Intended-Domain Witnesses

Compiling counterexamples to the statement discrepancies in Sections 3.1–3.2 of *Complex structures
on stratified Lie algebras* by Junze Zhang (`arXiv:2202.02111v1`, 2022) together with non-degenerate
intended-domain witnesses on explicit finite-dimensional real Lie algebras.

## Main declarations

- `Papers.arxiv_2202_02111.AbelianTwo`, `Papers.arxiv_2202_02111.counterexample_prop_abc_one`.
- `Papers.arxiv_2202_02111.ComplexHeisenberg`, `Papers.arxiv_2202_02111.complexHeisenbergJ`,
  `Papers.arxiv_2202_02111.isBiInvariantComplexStructure_complexHeisenbergJ`,
  `Papers.arxiv_2202_02111.complexHeisenberg_witness`,
  `Papers.arxiv_2202_02111.counterexample_thm_47_iii_arbitrary_complement`.
- `Papers.arxiv_2202_02111.Counterexample47ii`, `Papers.arxiv_2202_02111.counterexample47iiJ`,
  `Papers.arxiv_2202_02111.counterexample_thm_47_ii`.
- `Papers.arxiv_2202_02111.Counterexample49ii`, `Papers.arxiv_2202_02111.counterexample49iiJ`,
  `Papers.arxiv_2202_02111.counterexample_thm_49_ii`.
- `Papers.arxiv_2202_02111.FreeTwoStepThree`, `Papers.arxiv_2202_02111.freeTwoStepThreeJ`,
  `Papers.arxiv_2202_02111.freeTwoStepThree_witness`.
- `Papers.arxiv_2202_02111.CounterexampleR47`, `Papers.arxiv_2202_02111.counterexampleR47J`,
  `Papers.arxiv_2202_02111.counterexample_rem_r47_table`.
- `Papers.arxiv_2202_02111.CounterexampleCor36`, `Papers.arxiv_2202_02111.counterexampleCor36J`,
  `Papers.arxiv_2202_02111.counterexampleCor36PerturbedH`,
  `Papers.arxiv_2202_02111.counterexample_cor_36_part_one`.

## Source correspondence

- `Complex_structures_on_stratified_Lie_algebras.tex` (Sections
  3.1–3.2, lines 387–545, `arXiv:2202.02111v1`):
  -  (`n = 1` boundary case, L387–394): `AbelianTwo`, `counterexample_prop_abc_one`.
  - , ,  (iii),  (i), ,
    (L410–544): `ComplexHeisenberg`, `complexHeisenberg_witness`,
    `counterexample_thm_47_iii_arbitrary_complement`, `CounterexampleCor36`,
    `counterexample_cor_36_part_one`.
  -  (ii),  (ii), Table `\ref{2.1}` (L445, L474–489): `Counterexample47ii`,
    `counterexample_thm_47_ii`, `CounterexampleR47`, `counterexample_rem_r47_table`,
    `FreeTwoStepThree`, `freeTwoStepThree_witness`.
  -  (ii) (L502): `Counterexample49ii`, `counterexample_thm_49_ii`.

## Formalization Notes

-  (L387): requires `2 ≤ n`; `counterexample_prop_abc_one` exhibits `L = ℝ²` at
  `n = 1`.
-  (ii),  (ii), Table `\ref{2.1}` (L445, L474, L484, L489): `⊥ < k < c_1`
  does not force step-3 nilpotency when `J c_1 ≤ z`, nor does `J z ≠ z` (even without any
  `J`-invariant stratification) force step-3 nilpotency; refuted by `counterexample_thm_47_ii` and
  `counterexample_rem_r47_table`.
-  (iii) &  part 1 (L447, L526): `k = c_1` (or `dim n_2 = 2` with
  `J z ≠ z`) guarantees existence of a `J`-invariant stratification rather than preservation of an
  arbitrary fixed complement `n_1`; refuted by `counterexample_thm_47_iii_arbitrary_complement` and
  `counterexample_cor_36_part_one`.
-  (ii) (L502): `dim d^1 ≤ 4l - 2` with `J n_2 ≠ n_2` does not force step-3 nilpotency
  of `J`; refuted at `l = 2, dim d^1 = 6` by `counterexample_thm_49_ii`.
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

section CoordInfra

/-- Coordinate subspace `{x | ∀ i ∉ S, e x i = 0}` associated to a finite index set `S`. -/
def coordSubmodule {d : ℕ} {L : Type*} [AddCommGroup L] [Module ℝ L]
    (e : L ≃ₗ[ℝ] (Fin d → ℝ)) (S : Finset (Fin d)) : Submodule ℝ L where
  carrier := {x | ∀ i : Fin d, i ∉ S → e x i = 0}
  zero_mem' i _ := by simp
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]

private lemma single_mem_coordSubmodule {d : ℕ} {L : Type*} [AddCommGroup L] [Module ℝ L]
    (e : L ≃ₗ[ℝ] (Fin d → ℝ)) (S : Finset (Fin d)) {j : Fin d} (hj : j ∈ S) (r : ℝ) :
    e.symm (Pi.single j r) ∈ coordSubmodule e S := fun i hi ↦ by
  simp [Pi.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))]

private lemma finrank_coordSubmodule {d : ℕ} {L : Type*} [AddCommGroup L] [Module ℝ L]
    (e : L ≃ₗ[ℝ] (Fin d → ℝ)) (S : Finset (Fin d)) :
    Module.finrank ℝ (coordSubmodule e S) = S.card := by
  let b : S → L := fun j ↦ e.symm (Pi.single j.1 1)
  have hli : LinearIndependent ℝ b := Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
    have hval := congrArg (fun x ↦ e x j.1) hg
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, b, LinearEquiv.apply_symm_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · simpa using hval
    · intro k _ hkj; simp [Pi.single_eq_of_ne (fun h : j.1 = k.1 ↦ hkj (Subtype.ext h.symm))]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  have hspan : coordSubmodule e S = Submodule.span ℝ (Set.range b) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hx_sum : x = ∑ j : S, (e x j.1) • b j := e.injective <| funext fun i ↦ by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
          LinearEquiv.apply_symm_apply]
        by_cases hi : i ∈ S
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro k _ hki; simp [Pi.single_eq_of_ne (fun h : i = k.1 ↦ hki (Subtype.ext h.symm))]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · rw [hx i hi, eq_comm]; exact Finset.sum_eq_zero fun k _ ↦ by
            simp [Pi.single_eq_of_ne (fun h : i = k.1 ↦ hi (h ▸ k.2))]
      exact hx_sum ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; exact single_mem_coordSubmodule e S j.2 1
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

private lemma isCompl_coordSubmodule {d : ℕ} {L : Type*} [AddCommGroup L] [Module ℝ L]
    (e : L ≃ₗ[ℝ] (Fin d → ℝ)) (S : Finset (Fin d)) :
    IsCompl (coordSubmodule e Sᶜ) (coordSubmodule e S) := by
  refine ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rw [Submodule.mem_bot]; apply e.injective; ext i; rw [map_zero, Pi.zero_apply]
    by_cases hi : i ∈ S
    · exact hx1 i (by simp [hi])
    · exact hx2 i hi
  · let u : L := e.symm fun i ↦ if i ∈ S then 0 else e x i
    let v : L := e.symm fun i ↦ if i ∈ S then e x i else 0
    have hu : u ∈ coordSubmodule e Sᶜ := fun i hi ↦ by
      have hiS : i ∈ S := by simpa using hi
      simp [u, hiS]
    have hv : v ∈ coordSubmodule e S := fun i hi ↦ by simp [v, hi]
    have hsum : u + v = x := e.injective <| funext fun i ↦ by
      simp only [u, v, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply]
      by_cases hi : i ∈ S <;> simp [hi]
    exact hsum ▸ Submodule.add_mem_sup hu hv

private lemma smul_lie_mem_lcs_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] (r : ℝ) (u v : L) :
    r • ⁅u, v⁆ ∈ (lowerCentralSeries ℝ L L 1).toSubmodule := by
  rw [lowerCentralSeries_one_eq_top_lie_top]
  exact Submodule.smul_mem _ r
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v))

private lemma isNilpotentOfStep_two_of_lcs_one_coord {d : ℕ} {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (e : L ≃ₗ[ℝ] (Fin d → ℝ)) {S : Finset (Fin d)} {j₀ : Fin d} (hj₀ : j₀ ∈ S)
    (hc1 : (lowerCentralSeries ℝ L L 1).toSubmodule = coordSubmodule e S)
    (hbr : ∀ (u z : L), z ∈ coordSubmodule e S → ⁅u, z⁆ = 0) : IsNilpotentOfStep ℝ L 2 := by
  have hc2 : lowerCentralSeries ℝ L L 2 = ⊥ := by
    rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.bot_toSubmodule,
      lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨u, -, z, hz, rfl⟩; exact Submodule.mem_bot ℝ |>.mpr (hbr u z (hc1 ▸ hz))
  have hc1_ne : lowerCentralSeries ℝ L L 1 ≠ ⊥ := fun hbot ↦ by
    have hmem : e.symm (Pi.single j₀ 1) ∈ (lowerCentralSeries ℝ L L 1).toSubmodule :=
      hc1 ▸ single_mem_coordSubmodule e S hj₀ 1
    rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hmem
    have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun u ↦ e u j₀) hmem
    exact one_ne_zero h1
  exact (isNilpotentOfStep_iff ℝ L 2).mpr ⟨by omega, hc2, hc1_ne⟩

private lemma isComplexLieStructure_of_coords {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] (Fin d → ℝ)) (J : Module.End ℝ L)
    (hsq : ∀ (u : L) (i : Fin d), e (J (J u)) i = -(e u i))
    (hN : ∀ (x y : L) (i : Fin d),
      e ⁅J x, J y⁆ i - e ⁅x, y⁆ i - e (J ⁅J x, y⁆) i - e (J ⁅x, J y⁆) i = 0) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J := by
  have hsq' : J ∘ₗ J = -LinearMap.id := LinearMap.ext fun u ↦ e.injective <| funext fun i ↦ by
    simpa using hsq u i
  refine ⟨hsq', LinearMap.ext₂ fun x y ↦ e.injective <| funext fun i ↦ ?_⟩
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hsq']
  simp only [LieAlgebra.lieBracket_apply, LinearMap.zero_apply, map_sub, map_zero, Pi.sub_apply,
    Pi.zero_apply]
  linarith [hN x y i]

private lemma step_two_not_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (h2 : IsNilpotentComplexOfStep hJ 2) : ¬ IsNilpotentComplexOfStep hJ 3 := fun h3 ↦ by
  have hne : jInvAscending hJ 2 ≠ ⊤ := by
    simpa using ((isNilpotentComplexOfStep_iff hJ 3).mp h3).2.2
  exact hne (((isNilpotentComplexOfStep_iff hJ 2).mp h2).2.1)

end CoordInfra

/-! ### 1. Boundary Counterexample at `n = 1` (`AbelianTwo`) -/

/-- The 2-dimensional real abelian Lie algebra `ℝ²`, wrapped in a dedicated carrier structure. -/
@[ext] structure AbelianTwo where
  /-- Underlying coordinate vector in `Fin 2 → ℝ`. -/
  coords : Fin 2 → ℝ

section AbelianTwoSection

instance : Zero AbelianTwo := ⟨⟨0⟩⟩
instance : Add AbelianTwo := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg AbelianTwo := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub AbelianTwo := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ AbelianTwo := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ AbelianTwo := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ AbelianTwo := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma ab_zero : (0 : AbelianTwo).coords = 0 := rfl
instance : AddCommGroup AbelianTwo :=
  Function.Injective.addCommGroup AbelianTwo.coords (fun _ _ ↦ AbelianTwo.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ AbelianTwo :=
  Function.Injective.module ℝ ⟨⟨AbelianTwo.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ AbelianTwo.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `AbelianTwo` and `Fin 2 → ℝ`. -/
def abelianTwoEquiv : AbelianTwo ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  { toFun := AbelianTwo.coords, invFun := AbelianTwo.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
instance : FiniteDimensional ℝ AbelianTwo := Module.Finite.equiv abelianTwoEquiv.symm
instance : LieRing AbelianTwo where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp
instance : LieAlgebra ℝ AbelianTwo where lie_smul _ _ _ := by change (0 : AbelianTwo) = _ • 0; simp

/-- `AbelianTwo` has real dimension `2 * 1`. -/
theorem finrank_abelianTwo : Module.finrank ℝ AbelianTwo = 2 * 1 := by
  rw [abelianTwoEquiv.finrank_eq, Module.finrank_fin_fun]

/-- `AbelianTwo` is nilpotent of step `1`. -/
theorem isNilpotentOfStep_abelianTwo : IsNilpotentOfStep ℝ AbelianTwo 1 := by
  have hc1 : lowerCentralSeries ℝ AbelianTwo AbelianTwo 1 = ⊥ := by
    rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.bot_toSubmodule,
      lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨_, -, _, -, rfl⟩; exact Submodule.zero_mem ⊥
  have hc0 : lowerCentralSeries ℝ AbelianTwo AbelianTwo 0 ≠ ⊥ := by
    rw [lowerCentralSeries_zero]; intro hbot
    have hmem := hbot ▸ (LieSubmodule.mem_top (⟨Pi.single 0 1⟩ : AbelianTwo))
    rw [LieSubmodule.mem_bot] at hmem
    have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun u : AbelianTwo ↦ u.coords 0) hmem
    exact one_ne_zero h1
  exact (isNilpotentOfStep_iff ℝ AbelianTwo 1).mpr ⟨le_rfl, hc1, hc0⟩

/-- On `AbelianTwo`, `dim c_j = 2 * 1 - 2 * j` for `1 ≤ j ≤ 1`. -/
theorem finrank_lcs_abelianTwo (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 1) :
    Module.finrank ℝ (lowerCentralSeries ℝ AbelianTwo AbelianTwo j) = 2 * 1 - 2 * j := by
  obtain rfl : j = 1 := by omega
  have hc1 := ((isNilpotentOfStep_iff ℝ AbelianTwo 1).mp isNilpotentOfStep_abelianTwo).2.1
  change Module.finrank ℝ (lowerCentralSeries ℝ AbelianTwo AbelianTwo 1).toSubmodule = 0
  rw [hc1, LieSubmodule.bot_toSubmodule, finrank_bot]

private def abelianTwoStrata : ℕ → Submodule ℝ AbelianTwo | 1 => ⊤ | _ => ⊥

/-- `AbelianTwo` admits a step-1 stratification. -/
theorem admitsStratification_abelianTwo : AdmitsStratification ℝ AbelianTwo := by
  have hisInt : DirectSum.IsInternal abelianTwoStrata := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr (le_iSup abelianTwoStrata 1)⟩
    rcases i with _ | _ | n
    · simp [abelianTwoStrata]
    · have hbot : (⨆ (j : ℕ) (_ : j ≠ 1), abelianTwoStrata j) = ⊥ :=
        eq_bot_iff.mpr <| iSup₂_le fun j hj ↦ by
          rcases j with _ | _ | _ <;> first | exact le_rfl | exact (hj rfl).elim
      rw [hbot]; exact disjoint_bot_right
    · simp [abelianTwoStrata]
  have hcar : LieAlgebra.IsCarnotStratification abelianTwoStrata 1 := by
    refine LieAlgebra.isCarnotStratification_iff.mpr ⟨rfl, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩; rfl
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      change (⊥ : Submodule ℝ AbelianTwo) =
        Submodule.lieBracketSpan (abelianTwoStrata 1) (abelianTwoStrata (n + 1))
      rw [eq_comm, eq_bot_iff, Submodule.lieBracketSpan_le]; intro _ _ _ _; exact zero_mem ⊥
  have htop_ne : (⊤ : Submodule ℝ AbelianTwo) ≠ ⊥ := fun hbot ↦ by
    have hd := finrank_abelianTwo; rw [← finrank_top ℝ AbelianTwo, hbot, finrank_bot] at hd; omega
  let gr : GradedLieAlgebra abelianTwoStrata :=
    { toGradedBracket := gradedBracket_of_isCarnotStratification hcar
      toDecomposition := hisInt.chooseDecomposition }
  exact admitsStratification_iff.mpr ⟨1, abelianTwoStrata, gr,
    isStepStratification_iff.mpr ⟨le_rfl, htop_ne, hcar⟩⟩

/-- There exists a 2-dimensional step-1 nilpotent real Lie algebra (`AbelianTwo`) satisfying
`dim L = 2 * 1` and `dim c_j = 2 * 1 - 2 * j` for all `1 ≤ j ≤ 1` that admits a stratification. -/
theorem counterexample_prop_abc_one :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L) (_ : FiniteDimensional ℝ L),
      Module.finrank ℝ L = 2 * 1 ∧ IsNilpotentOfStep ℝ L 1 ∧
        (∀ j, 1 ≤ j → j ≤ 1 →
          Module.finrank ℝ (lowerCentralSeries ℝ L L j) = 2 * 1 - 2 * j) ∧
        AdmitsStratification ℝ L :=
  ⟨AbelianTwo, inferInstance, inferInstance, inferInstance, finrank_abelianTwo,
    isNilpotentOfStep_abelianTwo, finrank_lcs_abelianTwo, admitsStratification_abelianTwo⟩

end AbelianTwoSection

/-! ### 2. Complex Heisenberg Algebra `h_3(ℂ)` (`ComplexHeisenberg`, 6-Dimensional) -/

/-- The 6-dimensional real Lie algebra `h_3(ℂ)` with basis `(x₁, y₁, x₂, y₂, z₁, z₂)` (`0..5`). -/
@[ext] structure ComplexHeisenberg where
  /-- Underlying coordinate vector in `Fin 6 → ℝ`. -/
  coords : Fin 6 → ℝ

section ComplexHeisenbergSection

instance : Zero ComplexHeisenberg := ⟨⟨0⟩⟩
instance : Add ComplexHeisenberg := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg ComplexHeisenberg := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub ComplexHeisenberg := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ ComplexHeisenberg := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ ComplexHeisenberg := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ ComplexHeisenberg := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma ch_zero : (0 : ComplexHeisenberg).coords = 0 := rfl
@[simp] private lemma ch_add (u v : ComplexHeisenberg) : (u + v).coords = u.coords + v.coords := rfl
@[simp] private lemma ch_neg (u : ComplexHeisenberg) : (-u).coords = -u.coords := rfl
@[simp] private lemma ch_sub (u v : ComplexHeisenberg) : (u - v).coords = u.coords - v.coords := rfl
@[simp] private lemma ch_smul (r : ℝ) (u : ComplexHeisenberg) : (r • u).coords = r • u.coords := rfl
instance : AddCommGroup ComplexHeisenberg :=
  Function.Injective.addCommGroup ComplexHeisenberg.coords (fun _ _ ↦ ComplexHeisenberg.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ ComplexHeisenberg :=
  Function.Injective.module ℝ ⟨⟨ComplexHeisenberg.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ ComplexHeisenberg.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `ComplexHeisenberg` and `Fin 6 → ℝ`. -/
def complexHeisenbergEquiv : ComplexHeisenberg ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  { toFun := ComplexHeisenberg.coords, invFun := ComplexHeisenberg.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma ch_equiv (u : ComplexHeisenberg) : complexHeisenbergEquiv u = u.coords := rfl
instance : FiniteDimensional ℝ ComplexHeisenberg := Module.Finite.equiv complexHeisenbergEquiv.symm

/-- Coordinate Lie bracket formula for `ComplexHeisenberg`. -/
def chBracketVec (u v : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 4 then (u 0 * v 2 - u 2 * v 0) - (u 1 * v 3 - u 3 * v 1)
  else if i = 5 then (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1) else 0
instance : LieRing ComplexHeisenberg where
  bracket u v := ⟨chBracketVec u.coords v.coords⟩
  add_lie u v w := by ext i; fin_cases i <;> simp [chBracketVec] <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp [chBracketVec] <;> ring
  lie_self u := by ext i; fin_cases i <;> simp [chBracketVec] <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp [chBracketVec]
@[simp] private lemma ch_lie (u v : ComplexHeisenberg) :
    ⁅u, v⁆.coords = chBracketVec u.coords v.coords := rfl
instance : LieAlgebra ℝ ComplexHeisenberg where
  lie_smul r u v := by ext i; fin_cases i <;> simp [chBracketVec] <;> ring

/-- Coordinate formula for `complexHeisenbergJ`, swapping `(0,1), (2,3), (4,5)`. -/
def chJVec (u : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then -u 1 else if i = 1 then u 0 else if i = 2 then -u 3
  else if i = 3 then u 2 else if i = 4 then -u 5 else u 4

/-- The standard complex structure `J` on `ComplexHeisenberg`, swapping `(0,1), (2,3), (4,5)`. -/
def complexHeisenbergJ : Module.End ℝ ComplexHeisenberg where
  toFun u := ⟨chJVec u.coords⟩
  map_add' u v := by ext i; fin_cases i <;> simp [chJVec] <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp [chJVec]
@[simp] private lemma chJ_coords (u : ComplexHeisenberg) :
    (complexHeisenbergJ u).coords = chJVec u.coords := rfl

/-- `complexHeisenbergJ` is a bi-invariant complex structure on `ComplexHeisenberg`. -/
theorem isBiInvariantComplexStructure_complexHeisenbergJ :
    LieAlgebra.IsBiInvariantComplexStructure complexHeisenbergJ :=
  LieAlgebra.isBiInvariantComplexStructure_of_comp_self_eq_neg_id
    (by ext u i; fin_cases i <;> simp [chJVec])
    fun x y ↦ by ext i; fin_cases i <;> simp [chJVec, chBracketVec] <;> ring

/-- `complexHeisenbergJ` is an integrable complex structure on `ComplexHeisenberg`. -/
theorem isComplexLieStructure_complexHeisenbergJ :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ ComplexHeisenberg)
      complexHeisenbergJ := isBiInvariantComplexStructure_complexHeisenbergJ.1

private lemma lcs_one_complexHeisenberg_eq :
    (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1).toSubmodule =
      coordSubmodule complexHeisenbergEquiv {4, 5} := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩ i hi; fin_cases i <;> first | rfl | exact (hi (by simp)).elim
  · let e0 : ComplexHeisenberg := ⟨Pi.single 0 1⟩
    let e2 : ComplexHeisenberg := ⟨Pi.single 2 1⟩; let e3 : ComplexHeisenberg := ⟨Pi.single 3 1⟩
    have hx_eq : x = (x.coords 4) • ⁅e0, e2⁆ + (x.coords 5) • ⁅e0, e3⁆ := by
      have h0 := hx 0 (by decide); have h1 := hx 1 (by decide)
      have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
      ext i; fin_cases i <;> simp_all [e0, e2, e3, chBracketVec]
    exact hx_eq ▸ add_mem (smul_lie_mem_lcs_one _ _ _) (smul_lie_mem_lcs_one _ _ _)

/-- `ComplexHeisenberg` is nilpotent of step `2`. -/
theorem isNilpotentOfStep_complexHeisenberg : IsNilpotentOfStep ℝ ComplexHeisenberg 2 :=
  isNilpotentOfStep_two_of_lcs_one_coord complexHeisenbergEquiv (j₀ := 4) (by simp)
    lcs_one_complexHeisenberg_eq fun u z hz ↦ by
      have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide)
      have hz2 := hz 2 (by decide); have hz3 := hz 3 (by decide)
      ext i; fin_cases i <;> simp_all [chBracketVec]

/-- Standard horizontal subspace `span {x₁, y₁, x₂, y₂}` of `ComplexHeisenberg`. -/
def complexHeisenbergStdH : Submodule ℝ ComplexHeisenberg :=
  coordSubmodule complexHeisenbergEquiv ({4, 5} : Finset (Fin 6))ᶜ

/-- `(ComplexHeisenberg, complexHeisenbergJ)` is a 6-dimensional step-2 nilpotent Lie algebra with
`dim c_1 = 2` carrying a bi-invariant step-2 nilpotent complex structure that preserves the
standard step-2 stratification `twoStepStrata complexHeisenbergStdH`. -/
theorem complexHeisenberg_witness :
    LieAlgebra.IsBiInvariantComplexStructure complexHeisenbergJ ∧
      Module.finrank ℝ ComplexHeisenberg = 6 ∧ IsNilpotentOfStep ℝ ComplexHeisenberg 2 ∧
      Module.finrank ℝ (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1) = 2 ∧
      IsStepStratification (twoStepStrata complexHeisenbergStdH) 2 ∧
      IsStrataPreserving (twoStepStrata complexHeisenbergStdH) complexHeisenbergJ ∧
      IsNilpotentComplexOfStep isComplexLieStructure_complexHeisenbergJ 2 ∧
      AdmitsJInvariantStratification complexHeisenbergJ 2 := by
  have hdim : Module.finrank ℝ ComplexHeisenberg = 6 := by
    rw [complexHeisenbergEquiv.finrank_eq, Module.finrank_fin_fun]
  have hdim_c1 :
      Module.finrank ℝ (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1) = 2 := by
    change Module.finrank ℝ
      (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1).toSubmodule = 2
    rw [lcs_one_complexHeisenberg_eq, finrank_coordSubmodule]; decide
  have hcompl : IsCompl complexHeisenbergStdH
      (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1).toSubmodule :=
    lcs_one_complexHeisenberg_eq ▸ isCompl_coordSubmodule complexHeisenbergEquiv {4, 5}
  let _ := gradedLieAlgebraTwoStepStrata isNilpotentOfStep_complexHeisenberg hcompl
  have hstep := isStepStratification_twoStepStrata isNilpotentOfStep_complexHeisenberg hcompl
  have hinv_c1 :=
    invt_lcs_of_isBiInvariantComplexStructure isBiInvariantComplexStructure_complexHeisenbergJ 1
  have hinv_h : complexHeisenbergStdH ∈ Module.End.invtSubmodule complexHeisenbergJ := by
    intro x hx i hi
    have h4 : x.coords 4 = 0 := hx 4 (by decide); have h5 : x.coords 5 = 0 := hx 5 (by decide)
    fin_cases i <;> first | exact (hi (by decide)).elim | simp [chJVec, h4, h5]
  have hpres : IsStrataPreserving (twoStepStrata complexHeisenbergStdH) complexHeisenbergJ := by
    rw [isStrataPreserving_iff]; intro j; rcases j with _ | _ | _ | n
    · intro u hu; rw [twoStepStrata_zero, Submodule.mem_bot] at hu; subst hu; simp
    · simpa [twoStepStrata_one] using hinv_h
    · simpa [twoStepStrata_two] using hinv_c1
    · intro u hu; rw [twoStepStrata_add_three, Submodule.mem_bot] at hu; subst hu; simp
  exact ⟨isBiInvariantComplexStructure_complexHeisenbergJ, hdim,
    isNilpotentOfStep_complexHeisenberg, hdim_c1, hstep, hpres,
    (invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving hstep
      isComplexLieStructure_complexHeisenbergJ hpres).2.2,
    admitsJInvariantStratification_of_finrank_six_step_two hdim
      isNilpotentOfStep_complexHeisenberg isComplexLieStructure_complexHeisenbergJ hdim_c1⟩

/-- Perturbed horizontal complement `{u | u 4 = u 0 ∧ u 5 = 0}` in `ComplexHeisenberg`. -/
def complexHeisenbergPerturbedH : Submodule ℝ ComplexHeisenberg where
  carrier := {u | u.coords 4 = u.coords 0 ∧ u.coords 5 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' _ _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- `twoStepStrata complexHeisenbergPerturbedH` is an exact step-2 stratification of `h_3(ℂ)` and
`kSubspace complexHeisenbergJ = c_1`, yet `complexHeisenbergJ` does not preserve this
stratification. -/
theorem counterexample_thm_47_iii_arbitrary_complement :
    ∃ (_ : GradedLieAlgebra (twoStepStrata complexHeisenbergPerturbedH)),
      IsStepStratification (twoStepStrata complexHeisenbergPerturbedH) 2 ∧
        kSubspace complexHeisenbergJ =
          (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1).toSubmodule ∧
        ¬ IsStrataPreserving (twoStepStrata complexHeisenbergPerturbedH) complexHeisenbergJ := by
  have hcompl : IsCompl complexHeisenbergPerturbedH
      (lowerCentralSeries ℝ ComplexHeisenberg ComplexHeisenberg 1).toSubmodule := by
    rw [lcs_one_complexHeisenberg_eq]
    refine ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun u ⟨hu1, hu2⟩ ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rw [Submodule.mem_bot]
      have h0 : u.coords 0 = 0 := hu2 0 (by decide); have h1 : u.coords 1 = 0 := hu2 1 (by decide)
      have h2 : u.coords 2 = 0 := hu2 2 (by decide); have h3 : u.coords 3 = 0 := hu2 3 (by decide)
      have h4 : u.coords 4 = 0 := hu1.1.trans h0; have h5 : u.coords 5 = 0 := hu1.2
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
    · let u : ComplexHeisenberg :=
        ⟨fun i ↦ if i = 4 then x.coords 0 else if i = 5 then 0 else x.coords i⟩
      let w : ComplexHeisenberg :=
        ⟨fun i ↦ if i = 4 then x.coords 4 - x.coords 0 else if i = 5 then x.coords 5 else 0⟩
      have hu : u ∈ complexHeisenbergPerturbedH := by
        change u.coords 4 = u.coords 0 ∧ u.coords 5 = 0; simp [u]
      have hw : w ∈ coordSubmodule complexHeisenbergEquiv {4, 5} := fun i hi ↦ by
        fin_cases i <;> first | rfl | exact (hi (by simp)).elim
      have hsum : u + w = x := by ext i; fin_cases i <;> simp [u, w]
      exact hsum ▸ Submodule.add_mem_sup hu hw
  refine ⟨gradedLieAlgebraTwoStepStrata isNilpotentOfStep_complexHeisenberg hcompl,
    isStepStratification_twoStepStrata isNilpotentOfStep_complexHeisenberg hcompl,
    (kSubspace_eq_lcs_one_iff_invt isComplexLieStructure_complexHeisenbergJ.1).mpr
      (invt_lcs_of_isBiInvariantComplexStructure
        isBiInvariantComplexStructure_complexHeisenbergJ 1), fun hpres ↦ ?_⟩
  let v : ComplexHeisenberg := ⟨Pi.single 0 1 + Pi.single 4 1⟩
  have hv : v ∈ twoStepStrata complexHeisenbergPerturbedH 1 := by
    rw [twoStepStrata_one]; change v.coords 4 = v.coords 0 ∧ v.coords 5 = 0; simp [v]
  have hJv : complexHeisenbergJ v ∈ complexHeisenbergPerturbedH := by
    have hmem := isStrataPreserving_iff.mp hpres 1 hv
    rwa [Submodule.mem_comap, twoStepStrata_one] at hmem
  exact one_ne_zero ((by simp [v, chJVec] : (complexHeisenbergJ v).coords 5 = 1).symm.trans hJv.2)

end ComplexHeisenbergSection

/-! ### 3. 8-Dimensional Step-2 Counterexample (`Counterexample47ii`) -/

/-- The 8-dimensional step-2 real Lie algebra `Counterexample47ii` on `Fin 8 → ℝ` (`0..7`). -/
@[ext] structure Counterexample47ii where
  /-- Underlying coordinate vector in `Fin 8 → ℝ`. -/
  coords : Fin 8 → ℝ

section Counterexample47iiSection

instance : Zero Counterexample47ii := ⟨⟨0⟩⟩
instance : Add Counterexample47ii := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg Counterexample47ii := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub Counterexample47ii := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ Counterexample47ii := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ Counterexample47ii := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ Counterexample47ii := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma c47_zero : (0 : Counterexample47ii).coords = 0 := rfl
@[simp] private lemma c47_add (u v : Counterexample47ii) :
    (u + v).coords = u.coords + v.coords := rfl
@[simp] private lemma c47_neg (u : Counterexample47ii) : (-u).coords = -u.coords := rfl
@[simp] private lemma c47_sub (u v : Counterexample47ii) :
    (u - v).coords = u.coords - v.coords := rfl
@[simp] private lemma c47_smul (r : ℝ) (u : Counterexample47ii) :
    (r • u).coords = r • u.coords := rfl
instance : AddCommGroup Counterexample47ii :=
  Function.Injective.addCommGroup Counterexample47ii.coords (fun _ _ ↦ Counterexample47ii.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ Counterexample47ii :=
  Function.Injective.module ℝ ⟨⟨Counterexample47ii.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ Counterexample47ii.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `Counterexample47ii` and `Fin 8 → ℝ`. -/
def counterexample47iiEquiv : Counterexample47ii ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  { toFun := Counterexample47ii.coords, invFun := Counterexample47ii.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma c47_equiv (u : Counterexample47ii) :
    counterexample47iiEquiv u = u.coords := rfl
instance : FiniteDimensional ℝ Counterexample47ii :=
  Module.Finite.equiv counterexample47iiEquiv.symm

/-- Coordinate Lie bracket formula for `Counterexample47ii`. -/
def c47BracketVec (u v : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  if i = 4 then (u 0 * v 2 - u 2 * v 0) - (u 1 * v 3 - u 3 * v 1)
  else if i = 5 then (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1)
  else if i = 6 then u 0 * v 1 - u 1 * v 0 else 0
instance : LieRing Counterexample47ii where
  bracket u v := ⟨c47BracketVec u.coords v.coords⟩
  add_lie u v w := by ext i; fin_cases i <;> simp [c47BracketVec] <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp [c47BracketVec] <;> ring
  lie_self u := by ext i; fin_cases i <;> simp [c47BracketVec] <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp [c47BracketVec]
@[simp] private lemma c47_lie (u v : Counterexample47ii) :
    ⁅u, v⁆.coords = c47BracketVec u.coords v.coords := rfl
instance : LieAlgebra ℝ Counterexample47ii where
  lie_smul r u v := by ext i; fin_cases i <;> simp [c47BracketVec] <;> ring

/-- Coordinate formula for `counterexample47iiJ`, swapping `(0,1), (2,3), (4,5), (6,7)`. -/
def c47JVec (u : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  if i = 0 then -u 1 else if i = 1 then u 0 else if i = 2 then -u 3 else if i = 3 then u 2
  else if i = 4 then -u 5 else if i = 5 then u 4 else if i = 6 then -u 7 else u 6

/-- The complex structure `J` on `Counterexample47ii`, swapping `(0,1), (2,3), (4,5), (6,7)`. -/
def counterexample47iiJ : Module.End ℝ Counterexample47ii where
  toFun u := ⟨c47JVec u.coords⟩
  map_add' u v := by ext i; fin_cases i <;> simp [c47JVec] <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp [c47JVec]
@[simp] private lemma c47J_coords (u : Counterexample47ii) :
    (counterexample47iiJ u).coords = c47JVec u.coords := rfl

/-- `counterexample47iiJ` is an integrable complex structure on `Counterexample47ii`. -/
theorem isComplexLieStructure_counterexample47iiJ :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ Counterexample47ii)
      counterexample47iiJ :=
  isComplexLieStructure_of_coords counterexample47iiEquiv counterexample47iiJ
    (fun u i ↦ by fin_cases i <;> simp [c47JVec])
    (fun x y i ↦ by fin_cases i <;> simp [c47JVec, c47BracketVec] <;> ring)

private lemma lcs_one_counterexample47ii_eq :
    (lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1).toSubmodule =
      coordSubmodule counterexample47iiEquiv {4, 5, 6} := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩ i hi; fin_cases i <;> first | rfl | exact (hi (by simp)).elim
  · let e0 : Counterexample47ii := ⟨Pi.single 0 1⟩; let e1 : Counterexample47ii := ⟨Pi.single 1 1⟩
    let e2 : Counterexample47ii := ⟨Pi.single 2 1⟩; let e3 : Counterexample47ii := ⟨Pi.single 3 1⟩
    have hx_eq : x = (x.coords 4) • ⁅e0, e2⁆ + (x.coords 5) • ⁅e0, e3⁆ +
        (x.coords 6) • ⁅e0, e1⁆ := by
      have h0 := hx 0 (by decide); have h1 := hx 1 (by decide)
      have h2 := hx 2 (by decide); have h3 := hx 3 (by decide); have h7 := hx 7 (by decide)
      ext i; fin_cases i <;> simp_all [e0, e1, e2, e3, c47BracketVec]
    exact hx_eq ▸ add_mem (add_mem (smul_lie_mem_lcs_one _ _ _) (smul_lie_mem_lcs_one _ _ _))
      (smul_lie_mem_lcs_one _ _ _)

/-- `Counterexample47ii` is nilpotent of step `2`. -/
theorem isNilpotentOfStep_counterexample47ii : IsNilpotentOfStep ℝ Counterexample47ii 2 :=
  isNilpotentOfStep_two_of_lcs_one_coord counterexample47iiEquiv (j₀ := 4) (by simp)
    lcs_one_counterexample47ii_eq fun u z hz ↦ by
      have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide)
      have hz2 := hz 2 (by decide); have hz3 := hz 3 (by decide)
      ext i; fin_cases i <;> simp_all [c47BracketVec]

/-- `Counterexample47ii` is step-2 nilpotent and satisfies `⊥ < kSubspace J < c_1`, while
`counterexample47iiJ` is nilpotent of step `2` (and hence not nilpotent of step `3`). -/
theorem counterexample_thm_47_ii :
    IsNilpotentOfStep ℝ Counterexample47ii 2 ∧ ⊥ < kSubspace counterexample47iiJ ∧
      kSubspace counterexample47iiJ <
        (lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1).toSubmodule ∧
      IsNilpotentComplexOfStep isComplexLieStructure_counterexample47iiJ 2 ∧
      ¬ IsNilpotentComplexOfStep isComplexLieStructure_counterexample47iiJ 3 := by
  have hk_pos : ⊥ < kSubspace counterexample47iiJ := by
    rw [bot_lt_iff_ne_bot]; intro hk0
    let e4 : Counterexample47ii := ⟨Pi.single 4 1⟩
    let e5 : Counterexample47ii := ⟨Pi.single 5 (-1)⟩
    have he4_c1 : e4 ∈ lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1 := by
      change e4 ∈ (lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1).toSubmodule
      exact lcs_one_counterexample47ii_eq ▸
        single_mem_coordSubmodule counterexample47iiEquiv {4, 5, 6} (by simp) 1
    have he5_c1 : e5 ∈ lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1 := by
      change e5 ∈ (lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1).toSubmodule
      exact lcs_one_counterexample47ii_eq ▸
        single_mem_coordSubmodule counterexample47iiEquiv {4, 5, 6} (by simp) (-1)
    have hJe5 : counterexample47iiJ e5 = e4 := by ext i; fin_cases i <;> simp [e4, e5, c47JVec]
    have he4_k := (mem_kSubspace_iff counterexample47iiJ e4).mpr ⟨he4_c1, e5, he5_c1, hJe5⟩
    rw [hk0, Submodule.mem_bot] at he4_k
    have h1 : (1 : ℝ) = 0 := by simpa [e4] using congrArg (fun u ↦ u.coords 4) he4_k
    exact one_ne_zero h1
  have hk_lt : kSubspace counterexample47iiJ <
      (lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1).toSubmodule := by
    refine lt_of_le_of_ne (kSubspace_le_lcs_one counterexample47iiJ) fun heq ↦ ?_
    let e6 : Counterexample47ii := ⟨Pi.single 6 1⟩
    have he6_c1 : e6 ∈ (lowerCentralSeries ℝ Counterexample47ii Counterexample47ii 1).toSubmodule :=
      lcs_one_counterexample47ii_eq ▸
        single_mem_coordSubmodule counterexample47iiEquiv {4, 5, 6} (by simp) 1
    rcases (mem_kSubspace_iff counterexample47iiJ e6).mp (heq ▸ he6_c1) with ⟨_, y, hy_c1, hy_eq⟩
    have hy7 : y.coords 7 = 0 := (lcs_one_counterexample47ii_eq ▸ hy_c1) 7 (by decide)
    have hc := congrArg (fun u : Counterexample47ii ↦ u.coords 6) hy_eq
    simp [e6, c47JVec, hy7] at hc
  have hstep2 : IsNilpotentComplexOfStep isComplexLieStructure_counterexample47iiJ 2 := by
    rw [isNilpotentComplexOfStep_two_iff_map_lcs_one_le_center isNilpotentOfStep_counterexample47ii
      isComplexLieStructure_counterexample47iiJ]
    rintro _ ⟨z, hz, rfl⟩; rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
    intro y; have hz' := lcs_one_counterexample47ii_eq ▸ hz
    have hz0 := hz' 0 (by decide); have hz1 := hz' 1 (by decide)
    have hz2 := hz' 2 (by decide); have hz3 := hz' 3 (by decide)
    ext i; fin_cases i <;> simp_all [c47BracketVec, c47JVec]
  exact ⟨isNilpotentOfStep_counterexample47ii, hk_pos, hk_lt, hstep2,
    step_two_not_three isComplexLieStructure_counterexample47iiJ hstep2⟩

end Counterexample47iiSection

/-! ### 4. 10-Dimensional Step-2 Counterexample (`Counterexample49ii`) -/

/-- The 10-dimensional step-2 real Lie algebra `Counterexample49ii` on `Fin 10 → ℝ` (`0..9`). -/
@[ext] structure Counterexample49ii where
  /-- Underlying coordinate vector in `Fin 10 → ℝ`. -/
  coords : Fin 10 → ℝ

section Counterexample49iiSection

instance : Zero Counterexample49ii := ⟨⟨0⟩⟩
instance : Add Counterexample49ii := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg Counterexample49ii := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub Counterexample49ii := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ Counterexample49ii := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ Counterexample49ii := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ Counterexample49ii := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma c49_zero : (0 : Counterexample49ii).coords = 0 := rfl
@[simp] private lemma c49_add (u v : Counterexample49ii) :
    (u + v).coords = u.coords + v.coords := rfl
@[simp] private lemma c49_neg (u : Counterexample49ii) : (-u).coords = -u.coords := rfl
@[simp] private lemma c49_sub (u v : Counterexample49ii) :
    (u - v).coords = u.coords - v.coords := rfl
@[simp] private lemma c49_smul (r : ℝ) (u : Counterexample49ii) :
    (r • u).coords = r • u.coords := rfl
instance : AddCommGroup Counterexample49ii :=
  Function.Injective.addCommGroup Counterexample49ii.coords (fun _ _ ↦ Counterexample49ii.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ Counterexample49ii :=
  Function.Injective.module ℝ ⟨⟨Counterexample49ii.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ Counterexample49ii.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `Counterexample49ii` and `Fin 10 → ℝ`. -/
def counterexample49iiEquiv : Counterexample49ii ≃ₗ[ℝ] (Fin 10 → ℝ) :=
  { toFun := Counterexample49ii.coords, invFun := Counterexample49ii.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma c49_equiv (u : Counterexample49ii) :
    counterexample49iiEquiv u = u.coords := rfl
instance : FiniteDimensional ℝ Counterexample49ii :=
  Module.Finite.equiv counterexample49iiEquiv.symm

/-- Coordinate Lie bracket formula for `Counterexample49ii`. -/
def c49BracketVec (u v : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  if i = 4 then (u 0 * v 2 - u 2 * v 0) - (u 1 * v 3 - u 3 * v 1)
  else if i = 5 then (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1)
  else if i = 6 then u 0 * v 1 - u 1 * v 0 else if i = 8 then u 2 * v 3 - u 3 * v 2 else 0
instance : LieRing Counterexample49ii where
  bracket u v := ⟨c49BracketVec u.coords v.coords⟩
  add_lie u v w := by ext i; fin_cases i <;> simp [c49BracketVec] <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp [c49BracketVec] <;> ring
  lie_self u := by ext i; fin_cases i <;> simp [c49BracketVec] <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp [c49BracketVec]
@[simp] private lemma c49_lie (u v : Counterexample49ii) :
    ⁅u, v⁆.coords = c49BracketVec u.coords v.coords := rfl
instance : LieAlgebra ℝ Counterexample49ii where
  lie_smul r u v := by ext i; fin_cases i <;> simp [c49BracketVec] <;> ring

/-- Coordinate formula for `counterexample49iiJ`, swapping `(0,1), (2,3), (4,5), (6,7), (8,9)`. -/
def c49JVec (u : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  if i = 0 then -u 1 else if i = 1 then u 0 else if i = 2 then -u 3 else if i = 3 then u 2
  else if i = 4 then -u 5 else if i = 5 then u 4 else if i = 6 then -u 7 else if i = 7 then u 6
  else if i = 8 then -u 9 else u 8

/-- The complex structure `J` on `Counterexample49ii`, swapping `(0,1), (2,3), (4,5), (6,7), (8,9)`.
-/
def counterexample49iiJ : Module.End ℝ Counterexample49ii where
  toFun u := ⟨c49JVec u.coords⟩
  map_add' u v := by ext i; fin_cases i <;> simp [c49JVec] <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp [c49JVec]
@[simp] private lemma c49J_coords (u : Counterexample49ii) :
    (counterexample49iiJ u).coords = c49JVec u.coords := rfl

/-- `counterexample49iiJ` is an integrable complex structure on `Counterexample49ii`. -/
theorem isComplexLieStructure_counterexample49iiJ :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ Counterexample49ii)
      counterexample49iiJ :=
  isComplexLieStructure_of_coords counterexample49iiEquiv counterexample49iiJ
    (fun u i ↦ by fin_cases i <;> simp [c49JVec])
    (fun x y i ↦ by fin_cases i <;> simp [c49JVec, c49BracketVec] <;> ring)

private lemma lcs_one_counterexample49ii_eq :
    (lowerCentralSeries ℝ Counterexample49ii Counterexample49ii 1).toSubmodule =
      coordSubmodule counterexample49iiEquiv {4, 5, 6, 8} := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩ i hi; fin_cases i <;> first | rfl | exact (hi (by simp)).elim
  · let e0 : Counterexample49ii := ⟨Pi.single 0 1⟩; let e1 : Counterexample49ii := ⟨Pi.single 1 1⟩
    let e2 : Counterexample49ii := ⟨Pi.single 2 1⟩; let e3 : Counterexample49ii := ⟨Pi.single 3 1⟩
    have hx_eq : x = (x.coords 4) • ⁅e0, e2⁆ + (x.coords 5) • ⁅e0, e3⁆ +
        (x.coords 6) • ⁅e0, e1⁆ + (x.coords 8) • ⁅e2, e3⁆ := by
      have h0 := hx 0 (by decide); have h1 := hx 1 (by decide); have h2 := hx 2 (by decide)
      have h3 := hx 3 (by decide); have h7 := hx 7 (by decide); have h9 := hx 9 (by decide)
      ext i; fin_cases i <;> simp_all [e0, e1, e2, e3, c49BracketVec]
    exact hx_eq ▸ add_mem (add_mem (add_mem (smul_lie_mem_lcs_one _ _ _)
      (smul_lie_mem_lcs_one _ _ _)) (smul_lie_mem_lcs_one _ _ _)) (smul_lie_mem_lcs_one _ _ _)

/-- `Counterexample49ii` is nilpotent of step `2`. -/
theorem isNilpotentOfStep_counterexample49ii : IsNilpotentOfStep ℝ Counterexample49ii 2 :=
  isNilpotentOfStep_two_of_lcs_one_coord counterexample49iiEquiv (j₀ := 4) (by simp)
    lcs_one_counterexample49ii_eq fun u z hz ↦ by
      have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide)
      have hz2 := hz 2 (by decide); have hz3 := hz 3 (by decide)
      ext i; fin_cases i <;> simp_all [c49BracketVec]

private lemma center_counterexample49ii_eq :
    (LieAlgebra.center ℝ Counterexample49ii).toSubmodule =
      coordSubmodule counterexample49iiEquiv {4, 5, 6, 7, 8, 9} := by
  refine le_antisymm (fun z hz i hi ↦ ?_) fun z hz ↦ ?_
  · rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hz
    change z.coords i = 0; fin_cases i
    · simpa [c49BracketVec] using congrArg (fun u ↦ u.coords 6) (hz ⟨Pi.single 1 1⟩)
    · simpa [c49BracketVec] using congrArg (fun u ↦ u.coords 6) (hz ⟨Pi.single 0 1⟩)
    · simpa [c49BracketVec] using congrArg (fun u ↦ u.coords 8) (hz ⟨Pi.single 3 1⟩)
    · simpa [c49BracketVec] using congrArg (fun u ↦ u.coords 8) (hz ⟨Pi.single 2 1⟩)
    all_goals exact (hi (by simp)).elim
  · rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]; intro y
    have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide)
    have hz2 := hz 2 (by decide); have hz3 := hz 3 (by decide)
    ext i; fin_cases i <;> simp_all [c49BracketVec]

/-- Horizontal complement `span {e₀, e₁, e₂, e₃, e₇, e₉}` in `Counterexample49ii`. -/
def counterexample49iiH : Submodule ℝ Counterexample49ii :=
  coordSubmodule counterexample49iiEquiv ({4, 5, 6, 8} : Finset (Fin 10))ᶜ

/-- `Counterexample49ii` is a step-2 stratified Lie algebra with `dim (𝒱 2) = 2 * 2`, `dim d^1 =
6 ≤ 4 * 2 - 2`, and `𝒱 2 ∉ invtSubmodule J`, while `counterexample49iiJ` is nilpotent of step `2`
(and hence not nilpotent of step `3`). -/
theorem counterexample_thm_49_ii :
    ∃ (_ : GradedLieAlgebra (twoStepStrata counterexample49iiH)),
      IsStepStratification (twoStepStrata counterexample49iiH) 2 ∧
        Module.finrank ℝ (twoStepStrata counterexample49iiH 2) = 2 * 2 ∧
        Module.finrank ℝ (jInvAscending isComplexLieStructure_counterexample49iiJ 1) = 6 ∧
        Module.finrank ℝ (jInvAscending isComplexLieStructure_counterexample49iiJ 1) ≤ 4 * 2 - 2 ∧
        twoStepStrata counterexample49iiH 2 ∉ Module.End.invtSubmodule counterexample49iiJ ∧
        IsNilpotentComplexOfStep isComplexLieStructure_counterexample49iiJ 2 ∧
        ¬ IsNilpotentComplexOfStep isComplexLieStructure_counterexample49iiJ 3 := by
  have hcompl : IsCompl counterexample49iiH
      (lowerCentralSeries ℝ Counterexample49ii Counterexample49ii 1).toSubmodule :=
    lcs_one_counterexample49ii_eq ▸ isCompl_coordSubmodule counterexample49iiEquiv {4, 5, 6, 8}
  let gr := gradedLieAlgebraTwoStepStrata isNilpotentOfStep_counterexample49ii hcompl
  have hstep := isStepStratification_twoStepStrata isNilpotentOfStep_counterexample49ii hcompl
  have hdim2 : Module.finrank ℝ (twoStepStrata counterexample49iiH 2) = 2 * 2 := by
    rw [twoStepStrata_two, lcs_one_counterexample49ii_eq, finrank_coordSubmodule]; decide
  have hz_inv : (LieAlgebra.center ℝ Counterexample49ii).toSubmodule ∈
      Module.End.invtSubmodule counterexample49iiJ := by
    rw [center_counterexample49ii_eq]; intro x hx i hi
    have h0 : x.coords 0 = 0 := hx 0 (by decide); have h1 : x.coords 1 = 0 := hx 1 (by decide)
    have h2 : x.coords 2 = 0 := hx 2 (by decide); have h3 : x.coords 3 = 0 := hx 3 (by decide)
    fin_cases i
    · simp [c49JVec, h1]
    · simp [c49JVec, h0]
    · simp [c49JVec, h3]
    · simp [c49JVec, h2]
    all_goals exact (hi (by simp)).elim
  have hd1_eq : (jInvAscending isComplexLieStructure_counterexample49iiJ 1).toSubmodule =
      coordSubmodule counterexample49iiEquiv {4, 5, 6, 7, 8, 9} := by
    rw [jInvAscending_one_eq_center_inf_map isComplexLieStructure_counterexample49iiJ,
      map_eq_self_of_invtSubmodule isComplexLieStructure_counterexample49iiJ.1 hz_inv, inf_idem,
      center_counterexample49ii_eq]
  have hdim_d1 :
      Module.finrank ℝ (jInvAscending isComplexLieStructure_counterexample49iiJ 1) = 6 := by
    change Module.finrank ℝ
      (jInvAscending isComplexLieStructure_counterexample49iiJ 1).toSubmodule = 6
    rw [hd1_eq, finrank_coordSubmodule]; decide
  have hnotinv : twoStepStrata counterexample49iiH 2 ∉
      Module.End.invtSubmodule counterexample49iiJ := fun hinv ↦ by
    let e6 : Counterexample49ii := ⟨Pi.single 6 1⟩
    have he6 : e6 ∈ twoStepStrata counterexample49iiH 2 := by
      rw [twoStepStrata_two, lcs_one_counterexample49ii_eq]
      exact single_mem_coordSubmodule counterexample49iiEquiv {4, 5, 6, 8} (by simp) 1
    have hmem := hinv he6
    rw [Submodule.mem_comap, twoStepStrata_two, lcs_one_counterexample49ii_eq] at hmem
    have hJe6 : (counterexample49iiJ e6).coords 7 = 0 := hmem 7 (by decide)
    simp [e6, c49JVec] at hJe6
  have hstep2 : IsNilpotentComplexOfStep isComplexLieStructure_counterexample49iiJ 2 := by
    rw [isNilpotentComplexOfStep_two_iff_map_lcs_one_le_center isNilpotentOfStep_counterexample49ii
      isComplexLieStructure_counterexample49iiJ]
    exact (Submodule.map_mono (lcs_one_le_center_of_step_two
      isNilpotentOfStep_counterexample49ii)).trans_eq
      (map_eq_self_of_invtSubmodule isComplexLieStructure_counterexample49iiJ.1 hz_inv)
  exact ⟨gr, hstep, hdim2, hdim_d1, by omega, hnotinv, hstep2,
    step_two_not_three isComplexLieStructure_counterexample49iiJ hstep2⟩

end Counterexample49iiSection

/-! ### 5. Free 2-Step Nilpotent Lie Algebra on 3 Generators (`FreeTwoStepThree`, `f_{3,2}`) -/

/-- The 6-dimensional free 2-step nilpotent real Lie algebra `f_{3,2}` on 3 generators (`0..5`). -/
@[ext] structure FreeTwoStepThree where
  /-- Underlying coordinate vector in `Fin 6 → ℝ`. -/
  coords : Fin 6 → ℝ

section FreeTwoStepThreeSection

instance : Zero FreeTwoStepThree := ⟨⟨0⟩⟩
instance : Add FreeTwoStepThree := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg FreeTwoStepThree := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub FreeTwoStepThree := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ FreeTwoStepThree := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ FreeTwoStepThree := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ FreeTwoStepThree := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma f32_zero : (0 : FreeTwoStepThree).coords = 0 := rfl
@[simp] private lemma f32_add (u v : FreeTwoStepThree) :
    (u + v).coords = u.coords + v.coords := rfl
@[simp] private lemma f32_neg (u : FreeTwoStepThree) : (-u).coords = -u.coords := rfl
@[simp] private lemma f32_sub (u v : FreeTwoStepThree) :
    (u - v).coords = u.coords - v.coords := rfl
@[simp] private lemma f32_smul (r : ℝ) (u : FreeTwoStepThree) :
    (r • u).coords = r • u.coords := rfl
instance : AddCommGroup FreeTwoStepThree :=
  Function.Injective.addCommGroup FreeTwoStepThree.coords (fun _ _ ↦ FreeTwoStepThree.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ FreeTwoStepThree :=
  Function.Injective.module ℝ ⟨⟨FreeTwoStepThree.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ FreeTwoStepThree.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `FreeTwoStepThree` and `Fin 6 → ℝ`. -/
def freeTwoStepThreeEquiv : FreeTwoStepThree ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  { toFun := FreeTwoStepThree.coords, invFun := FreeTwoStepThree.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma f32_equiv (u : FreeTwoStepThree) :
    freeTwoStepThreeEquiv u = u.coords := rfl
instance : FiniteDimensional ℝ FreeTwoStepThree := Module.Finite.equiv freeTwoStepThreeEquiv.symm

/-- Coordinate Lie bracket formula for `FreeTwoStepThree`. -/
def f32BracketVec (u v : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 3 then u 1 * v 2 - u 2 * v 1 else if i = 4 then u 2 * v 0 - u 0 * v 2
  else if i = 5 then u 0 * v 1 - u 1 * v 0 else 0
instance : LieRing FreeTwoStepThree where
  bracket u v := ⟨f32BracketVec u.coords v.coords⟩
  add_lie u v w := by ext i; fin_cases i <;> simp [f32BracketVec] <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp [f32BracketVec] <;> ring
  lie_self u := by ext i; fin_cases i <;> simp [f32BracketVec] <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp [f32BracketVec]
@[simp] private lemma f32_lie (u v : FreeTwoStepThree) :
    ⁅u, v⁆.coords = f32BracketVec u.coords v.coords := rfl
instance : LieAlgebra ℝ FreeTwoStepThree where
  lie_smul r u v := by ext i; fin_cases i <;> simp [f32BracketVec] <;> ring

/-- Coordinate endomorphism formula for `freeTwoStepThreeJ`. -/
def f32JVec (u : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then -u 1 else if i = 1 then u 0 else if i = 2 then -u 5
  else if i = 3 then -u 4 else if i = 4 then u 3 else u 2

/-- The complex structure `J` on `FreeTwoStepThree`:
`J x₁ = x₂`, `J x₂ = -x₁`, `J x₃ = y₃`, `J y₃ = -x₃`, `J y₁ = y₂`, `J y₂ = -y₁`. -/
def freeTwoStepThreeJ : Module.End ℝ FreeTwoStepThree where
  toFun u := ⟨f32JVec u.coords⟩
  map_add' u v := by ext i; fin_cases i <;> simp [f32JVec] <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp [f32JVec]
@[simp] private lemma f32J_coords (u : FreeTwoStepThree) :
    (freeTwoStepThreeJ u).coords = f32JVec u.coords := rfl

/-- `freeTwoStepThreeJ` is an integrable complex structure on `FreeTwoStepThree`. -/
theorem isComplexLieStructure_freeTwoStepThreeJ :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ FreeTwoStepThree)
      freeTwoStepThreeJ :=
  isComplexLieStructure_of_coords freeTwoStepThreeEquiv freeTwoStepThreeJ
    (fun u i ↦ by fin_cases i <;> simp [f32JVec])
    (fun x y i ↦ by fin_cases i <;> simp [f32JVec, f32BracketVec] <;> ring)

private lemma lcs_one_freeTwoStepThree_eq :
    (lowerCentralSeries ℝ FreeTwoStepThree FreeTwoStepThree 1).toSubmodule =
      coordSubmodule freeTwoStepThreeEquiv {3, 4, 5} := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩ i hi; fin_cases i <;> first | rfl | exact (hi (by simp)).elim
  · let e0 : FreeTwoStepThree := ⟨Pi.single 0 1⟩; let e1 : FreeTwoStepThree := ⟨Pi.single 1 1⟩
    let e2 : FreeTwoStepThree := ⟨Pi.single 2 1⟩
    have hx_eq : x = (x.coords 3) • ⁅e1, e2⁆ + (x.coords 4) • ⁅e2, e0⁆ +
        (x.coords 5) • ⁅e0, e1⁆ := by
      have h0 := hx 0 (by decide); have h1 := hx 1 (by decide); have h2 := hx 2 (by decide)
      ext i; fin_cases i <;> simp_all [e0, e1, e2, f32BracketVec]
    exact hx_eq ▸ add_mem (add_mem (smul_lie_mem_lcs_one _ _ _) (smul_lie_mem_lcs_one _ _ _))
      (smul_lie_mem_lcs_one _ _ _)

/-- `FreeTwoStepThree` is nilpotent of step `2`. -/
theorem isNilpotentOfStep_freeTwoStepThree : IsNilpotentOfStep ℝ FreeTwoStepThree 2 :=
  isNilpotentOfStep_two_of_lcs_one_coord freeTwoStepThreeEquiv (j₀ := 3) (by simp)
    lcs_one_freeTwoStepThree_eq fun u z hz ↦ by
      have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
      ext i; fin_cases i <;> simp_all [f32BracketVec]

/-- `FreeTwoStepThree` (`f_{3,2}`) is a 6-dimensional step-2 nilpotent real Lie algebra carrying an
integrable complex structure `freeTwoStepThreeJ` nilpotent of step `3`, with
`⊥ < kSubspace freeTwoStepThreeJ < c_1`. -/
theorem freeTwoStepThree_witness :
    Module.finrank ℝ FreeTwoStepThree = 6 ∧ IsNilpotentOfStep ℝ FreeTwoStepThree 2 ∧
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ FreeTwoStepThree)
        freeTwoStepThreeJ ∧
      IsNilpotentComplexOfStep isComplexLieStructure_freeTwoStepThreeJ 3 ∧
      ⊥ < kSubspace freeTwoStepThreeJ ∧
      kSubspace freeTwoStepThreeJ <
        (lowerCentralSeries ℝ FreeTwoStepThree FreeTwoStepThree 1).toSubmodule := by
  have hdim : Module.finrank ℝ FreeTwoStepThree = 6 := by
    rw [freeTwoStepThreeEquiv.finrank_eq, Module.finrank_fin_fun]
  have hstep3 : IsNilpotentComplexOfStep isComplexLieStructure_freeTwoStepThreeJ 3 := by
    rw [isNilpotentComplexOfStep_three_iff_not_map_lcs_one_le_center
      isNilpotentOfStep_freeTwoStepThree isComplexLieStructure_freeTwoStepThreeJ]
    intro hle; let y3 : FreeTwoStepThree := ⟨Pi.single 5 (-1)⟩
    have hy3 : y3 ∈ (lowerCentralSeries ℝ FreeTwoStepThree FreeTwoStepThree 1).toSubmodule :=
      lcs_one_freeTwoStepThree_eq ▸
        single_mem_coordSubmodule freeTwoStepThreeEquiv {3, 4, 5} (by simp) (-1)
    have hbr := (LieModule.mem_maxTrivSubmodule ℝ FreeTwoStepThree FreeTwoStepThree _).mp
      (hle ⟨y3, hy3, rfl⟩) ⟨Pi.single 1 1⟩
    have h3 : (⁅(⟨Pi.single 1 1⟩ : FreeTwoStepThree), freeTwoStepThreeJ y3⁆).coords 3 = 1 := by
      simp [y3, f32JVec, f32BracketVec]
    have h0 : (⁅(⟨Pi.single 1 1⟩ : FreeTwoStepThree), freeTwoStepThreeJ y3⁆).coords 3 = 0 := by
      rw [hbr]; rfl
    exact one_ne_zero (h3.symm.trans h0)
  obtain ⟨hk_pos, hk_lt⟩ := kSubspace_strict_of_isNilpotentComplexOfStep_three
    isNilpotentOfStep_freeTwoStepThree isComplexLieStructure_freeTwoStepThreeJ hstep3
  exact ⟨hdim, isNilpotentOfStep_freeTwoStepThree, isComplexLieStructure_freeTwoStepThreeJ, hstep3,
    hk_pos, hk_lt⟩

end FreeTwoStepThreeSection

/-! ### 6. 8-Dimensional Step-2 Counterexample with Non-Invariant Center (`CounterexampleR47`) -/

/-- The 8-dimensional step-2 real Lie algebra `CounterexampleR47` on `Fin 8 → ℝ` (`0..7`), with
nonzero basis brackets `[v, x₁] = z₁`, `[v, y₁] = z₂`, and `[x₁, y₁] = c` in basis
`(x₁, y₁, u, v, z₁, z₂, c, d)`. -/
@[ext] structure CounterexampleR47 where
  /-- Underlying coordinate vector in `Fin 8 → ℝ`. -/
  coords : Fin 8 → ℝ

section CounterexampleR47Section

instance : Zero CounterexampleR47 := ⟨⟨0⟩⟩
instance : Add CounterexampleR47 := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg CounterexampleR47 := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub CounterexampleR47 := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ CounterexampleR47 := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ CounterexampleR47 := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ CounterexampleR47 := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma cr47_zero : (0 : CounterexampleR47).coords = 0 := rfl
@[simp] private lemma cr47_add (u v : CounterexampleR47) :
    (u + v).coords = u.coords + v.coords := rfl
@[simp] private lemma cr47_neg (u : CounterexampleR47) : (-u).coords = -u.coords := rfl
@[simp] private lemma cr47_sub (u v : CounterexampleR47) :
    (u - v).coords = u.coords - v.coords := rfl
@[simp] private lemma cr47_smul (r : ℝ) (u : CounterexampleR47) :
    (r • u).coords = r • u.coords := rfl
instance : AddCommGroup CounterexampleR47 :=
  Function.Injective.addCommGroup CounterexampleR47.coords (fun _ _ ↦ CounterexampleR47.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ CounterexampleR47 :=
  Function.Injective.module ℝ ⟨⟨CounterexampleR47.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CounterexampleR47.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `CounterexampleR47` and `Fin 8 → ℝ`. -/
def counterexampleR47Equiv : CounterexampleR47 ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  { toFun := CounterexampleR47.coords, invFun := CounterexampleR47.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma cr47_equiv (u : CounterexampleR47) :
    counterexampleR47Equiv u = u.coords := rfl
instance : FiniteDimensional ℝ CounterexampleR47 :=
  Module.Finite.equiv counterexampleR47Equiv.symm

/-- Coordinate Lie bracket formula for `CounterexampleR47`. -/
def cr47BracketVec (u v : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  if i = 4 then u 3 * v 0 - u 0 * v 3 else if i = 5 then u 3 * v 1 - u 1 * v 3
  else if i = 6 then u 0 * v 1 - u 1 * v 0 else 0
instance : LieRing CounterexampleR47 where
  bracket u v := ⟨cr47BracketVec u.coords v.coords⟩
  add_lie u v w := by ext i; fin_cases i <;> simp [cr47BracketVec] <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp [cr47BracketVec] <;> ring
  lie_self u := by ext i; fin_cases i <;> simp [cr47BracketVec] <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp [cr47BracketVec]
@[simp] private lemma cr47_lie (u v : CounterexampleR47) :
    ⁅u, v⁆.coords = cr47BracketVec u.coords v.coords := rfl
instance : LieAlgebra ℝ CounterexampleR47 where
  lie_smul r u v := by ext i; fin_cases i <;> simp [cr47BracketVec] <;> ring

/-- Coordinate formula for `counterexampleR47J`, swapping `(0,1), (2,3), (4,5), (6,7)`. -/
def cr47JVec (u : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  if i = 0 then -u 1 else if i = 1 then u 0 else if i = 2 then -u 3 else if i = 3 then u 2
  else if i = 4 then -u 5 else if i = 5 then u 4 else if i = 6 then -u 7 else u 6

/-- The complex structure `J` on `CounterexampleR47`, swapping `(0,1), (2,3), (4,5), (6,7)`. -/
def counterexampleR47J : Module.End ℝ CounterexampleR47 where
  toFun u := ⟨cr47JVec u.coords⟩
  map_add' u v := by ext i; fin_cases i <;> simp [cr47JVec] <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp [cr47JVec]
@[simp] private lemma cr47J_coords (u : CounterexampleR47) :
    (counterexampleR47J u).coords = cr47JVec u.coords := rfl

/-- `counterexampleR47J` is an integrable complex structure on `CounterexampleR47`. -/
theorem isComplexLieStructure_counterexampleR47J :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ CounterexampleR47)
      counterexampleR47J :=
  isComplexLieStructure_of_coords counterexampleR47Equiv counterexampleR47J
    (fun u i ↦ by fin_cases i <;> simp [cr47JVec])
    (fun x y i ↦ by fin_cases i <;> simp [cr47JVec, cr47BracketVec] <;> ring)

private lemma lcs_one_counterexampleR47_eq :
    (lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1).toSubmodule =
      coordSubmodule counterexampleR47Equiv {4, 5, 6} := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩ i hi; fin_cases i <;> first | rfl | exact (hi (by simp)).elim
  · let e0 : CounterexampleR47 := ⟨Pi.single 0 1⟩; let e1 : CounterexampleR47 := ⟨Pi.single 1 1⟩
    let e3 : CounterexampleR47 := ⟨Pi.single 3 1⟩
    have hx_eq : x = (x.coords 4) • ⁅e3, e0⁆ + (x.coords 5) • ⁅e3, e1⁆ +
        (x.coords 6) • ⁅e0, e1⁆ := by
      have h0 := hx 0 (by decide); have h1 := hx 1 (by decide)
      have h2 := hx 2 (by decide); have h3 := hx 3 (by decide); have h7 := hx 7 (by decide)
      ext i; fin_cases i <;> simp_all [e0, e1, e3, cr47BracketVec]
    exact hx_eq ▸ add_mem (add_mem (smul_lie_mem_lcs_one _ _ _) (smul_lie_mem_lcs_one _ _ _))
      (smul_lie_mem_lcs_one _ _ _)

/-- `CounterexampleR47` is nilpotent of step `2`. -/
theorem isNilpotentOfStep_counterexampleR47 : IsNilpotentOfStep ℝ CounterexampleR47 2 :=
  isNilpotentOfStep_two_of_lcs_one_coord counterexampleR47Equiv (j₀ := 4) (by simp)
    lcs_one_counterexampleR47_eq fun u z hz ↦ by
      have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz3 := hz 3 (by decide)
      ext i; fin_cases i <;> simp_all [cr47BracketVec]

/-- `CounterexampleR47` is an 8-dimensional step-2 nilpotent real Lie algebra with an integrable
complex structure `J` such that `⊥ < kSubspace J < c_1`, the center is not `J`-invariant, `L`
admits no `J`-invariant step-2 stratification, and `J` is nonetheless nilpotent of step `2` (and
not step `3`). -/
theorem counterexample_rem_r47_table :
    Module.finrank ℝ CounterexampleR47 = 8 ∧ IsNilpotentOfStep ℝ CounterexampleR47 2 ∧
      ⊥ < kSubspace counterexampleR47J ∧
      kSubspace counterexampleR47J <
        (lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1).toSubmodule ∧
      (LieAlgebra.center ℝ CounterexampleR47).toSubmodule ∉
        Module.End.invtSubmodule counterexampleR47J ∧
      ¬ AdmitsJInvariantStratification counterexampleR47J 2 ∧
      IsNilpotentComplexOfStep isComplexLieStructure_counterexampleR47J 2 ∧
      ¬ IsNilpotentComplexOfStep isComplexLieStructure_counterexampleR47J 3 := by
  have hdim : Module.finrank ℝ CounterexampleR47 = 8 := by
    rw [counterexampleR47Equiv.finrank_eq, Module.finrank_fin_fun]
  have hk_pos : ⊥ < kSubspace counterexampleR47J := by
    rw [bot_lt_iff_ne_bot]; intro hk0
    let e4 : CounterexampleR47 := ⟨Pi.single 4 1⟩
    let e5 : CounterexampleR47 := ⟨Pi.single 5 (-1)⟩
    have he4_c1 : e4 ∈ lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1 := by
      change e4 ∈ (lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1).toSubmodule
      exact lcs_one_counterexampleR47_eq ▸
        single_mem_coordSubmodule counterexampleR47Equiv {4, 5, 6} (by simp) 1
    have he5_c1 : e5 ∈ lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1 := by
      change e5 ∈ (lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1).toSubmodule
      exact lcs_one_counterexampleR47_eq ▸
        single_mem_coordSubmodule counterexampleR47Equiv {4, 5, 6} (by simp) (-1)
    have hJe5 : counterexampleR47J e5 = e4 := by ext i; fin_cases i <;> simp [e4, e5, cr47JVec]
    have he4_k := (mem_kSubspace_iff counterexampleR47J e4).mpr ⟨he4_c1, e5, he5_c1, hJe5⟩
    rw [hk0, Submodule.mem_bot] at he4_k
    have h1 : (1 : ℝ) = 0 := by simpa [e4] using congrArg (fun u ↦ u.coords 4) he4_k
    exact one_ne_zero h1
  have hk_lt : kSubspace counterexampleR47J <
      (lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1).toSubmodule := by
    refine lt_of_le_of_ne (kSubspace_le_lcs_one counterexampleR47J) fun heq ↦ ?_
    let e6 : CounterexampleR47 := ⟨Pi.single 6 1⟩
    have he6_c1 : e6 ∈ (lowerCentralSeries ℝ CounterexampleR47 CounterexampleR47 1).toSubmodule :=
      lcs_one_counterexampleR47_eq ▸
        single_mem_coordSubmodule counterexampleR47Equiv {4, 5, 6} (by simp) 1
    rcases (mem_kSubspace_iff counterexampleR47J e6).mp (heq ▸ he6_c1) with ⟨_, y, hy_c1, hy_eq⟩
    have hy7 : y.coords 7 = 0 := (lcs_one_counterexampleR47_eq ▸ hy_c1) 7 (by decide)
    have hc := congrArg (fun u : CounterexampleR47 ↦ u.coords 6) hy_eq
    simp [e6, cr47JVec, hy7] at hc
  have hz_notinv : (LieAlgebra.center ℝ CounterexampleR47).toSubmodule ∉
      Module.End.invtSubmodule counterexampleR47J := by
    intro hinv
    let e2 : CounterexampleR47 := ⟨Pi.single 2 1⟩
    have he2_z : e2 ∈ (LieAlgebra.center ℝ CounterexampleR47).toSubmodule := by
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
      intro y; ext i; fin_cases i <;> simp [e2, cr47BracketVec]
    have hJe2_z : counterexampleR47J e2 ∈ LieAlgebra.center ℝ CounterexampleR47 := hinv he2_z
    have hbr := (LieModule.mem_maxTrivSubmodule ℝ CounterexampleR47 CounterexampleR47 _).mp
      hJe2_z ⟨Pi.single 0 1⟩
    have h4 : (⁅(⟨Pi.single 0 1⟩ : CounterexampleR47), counterexampleR47J e2⁆).coords 4 = -1 := by
      simp [e2, cr47JVec, cr47BracketVec]
    have h0 : (⁅(⟨Pi.single 0 1⟩ : CounterexampleR47), counterexampleR47J e2⁆).coords 4 = 0 := by
      rw [hbr]; rfl
    exact neg_ne_zero.mpr one_ne_zero (h4.symm.trans h0)
  have hnot_adm : ¬ AdmitsJInvariantStratification counterexampleR47J 2 := by
    intro hadm
    obtain ⟨𝒱, _, h𝒱, hpres⟩ := admitsJInvariantStratification_iff.mp hadm
    have hc1_inv := (invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving h𝒱
      isComplexLieStructure_counterexampleR47J hpres).1 1
    exact hk_lt.ne ((kSubspace_eq_lcs_one_iff_invt isComplexLieStructure_counterexampleR47J.1).mpr
      hc1_inv)
  have hstep2 : IsNilpotentComplexOfStep isComplexLieStructure_counterexampleR47J 2 := by
    rw [isNilpotentComplexOfStep_two_iff_map_lcs_one_le_center isNilpotentOfStep_counterexampleR47
      isComplexLieStructure_counterexampleR47J]
    rintro _ ⟨z, hz, rfl⟩; rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
    intro y; have hz' := lcs_one_counterexampleR47_eq ▸ hz
    have hz0 := hz' 0 (by decide); have hz1 := hz' 1 (by decide)
    have hz2 := hz' 2 (by decide); have hz3 := hz' 3 (by decide)
    ext i; fin_cases i <;> simp_all [cr47BracketVec, cr47JVec]
  exact ⟨hdim, isNilpotentOfStep_counterexampleR47, hk_pos, hk_lt, hz_notinv, hnot_adm, hstep2,
    step_two_not_three isComplexLieStructure_counterexampleR47J hstep2⟩

end CounterexampleR47Section

/-! ### 7. 6-Dimensional Step-2 Counterexample with Non-Invariant Center (`CounterexampleCor36`) -/

/-- The 6-dimensional step-2 real Lie algebra `CounterexampleCor36` on `Fin 6 → ℝ` (`0..5`), with
nonzero basis brackets `[v, x₁] = z₁` and `[v, y₁] = z₂` in basis `(x₁, y₁, u, v, z₁, z₂)`. -/
@[ext] structure CounterexampleCor36 where
  /-- Underlying coordinate vector in `Fin 6 → ℝ`. -/
  coords : Fin 6 → ℝ

section CounterexampleCor36Section

instance : Zero CounterexampleCor36 := ⟨⟨0⟩⟩
instance : Add CounterexampleCor36 := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg CounterexampleCor36 := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub CounterexampleCor36 := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ CounterexampleCor36 := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ CounterexampleCor36 := ⟨fun z u ↦ ⟨z • u.coords⟩⟩
instance : SMul ℝ CounterexampleCor36 := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] private lemma c36_zero : (0 : CounterexampleCor36).coords = 0 := rfl
@[simp] private lemma c36_add (u v : CounterexampleCor36) :
    (u + v).coords = u.coords + v.coords := rfl
@[simp] private lemma c36_neg (u : CounterexampleCor36) : (-u).coords = -u.coords := rfl
@[simp] private lemma c36_sub (u v : CounterexampleCor36) :
    (u - v).coords = u.coords - v.coords := rfl
@[simp] private lemma c36_smul (r : ℝ) (u : CounterexampleCor36) :
    (r • u).coords = r • u.coords := rfl
instance : AddCommGroup CounterexampleCor36 :=
  Function.Injective.addCommGroup CounterexampleCor36.coords (fun _ _ ↦ CounterexampleCor36.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ CounterexampleCor36 :=
  Function.Injective.module ℝ ⟨⟨CounterexampleCor36.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CounterexampleCor36.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `CounterexampleCor36` and `Fin 6 → ℝ`. -/
def counterexampleCor36Equiv : CounterexampleCor36 ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  { toFun := CounterexampleCor36.coords, invFun := CounterexampleCor36.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma c36_equiv (u : CounterexampleCor36) :
    counterexampleCor36Equiv u = u.coords := rfl
instance : FiniteDimensional ℝ CounterexampleCor36 :=
  Module.Finite.equiv counterexampleCor36Equiv.symm

/-- Coordinate Lie bracket formula for `CounterexampleCor36`. -/
def c36BracketVec (u v : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 4 then u 3 * v 0 - u 0 * v 3 else if i = 5 then u 3 * v 1 - u 1 * v 3 else 0
instance : LieRing CounterexampleCor36 where
  bracket u v := ⟨c36BracketVec u.coords v.coords⟩
  add_lie u v w := by ext i; fin_cases i <;> simp [c36BracketVec] <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp [c36BracketVec] <;> ring
  lie_self u := by ext i; fin_cases i <;> simp [c36BracketVec] <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp [c36BracketVec]
@[simp] private lemma c36_lie (u v : CounterexampleCor36) :
    ⁅u, v⁆.coords = c36BracketVec u.coords v.coords := rfl
instance : LieAlgebra ℝ CounterexampleCor36 where
  lie_smul r u v := by ext i; fin_cases i <;> simp [c36BracketVec] <;> ring

/-- Coordinate formula for `counterexampleCor36J`, swapping `(0,1), (2,3), (4,5)`. -/
def c36JVec (u : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then -u 1 else if i = 1 then u 0 else if i = 2 then -u 3 else if i = 3 then u 2
  else if i = 4 then -u 5 else u 4

/-- The complex structure `J` on `CounterexampleCor36`, swapping `(0,1), (2,3), (4,5)`. -/
def counterexampleCor36J : Module.End ℝ CounterexampleCor36 where
  toFun u := ⟨c36JVec u.coords⟩
  map_add' u v := by ext i; fin_cases i <;> simp [c36JVec] <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp [c36JVec]
@[simp] private lemma c36J_coords (u : CounterexampleCor36) :
    (counterexampleCor36J u).coords = c36JVec u.coords := rfl

/-- `counterexampleCor36J` is an integrable complex structure on `CounterexampleCor36`. -/
theorem isComplexLieStructure_counterexampleCor36J :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ CounterexampleCor36)
      counterexampleCor36J :=
  isComplexLieStructure_of_coords counterexampleCor36Equiv counterexampleCor36J
    (fun u i ↦ by fin_cases i <;> simp [c36JVec])
    (fun x y i ↦ by fin_cases i <;> simp [c36JVec, c36BracketVec] <;> ring)

private lemma lcs_one_counterexampleCor36_eq :
    (lowerCentralSeries ℝ CounterexampleCor36 CounterexampleCor36 1).toSubmodule =
      coordSubmodule counterexampleCor36Equiv {4, 5} := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩ i hi; fin_cases i <;> first | rfl | exact (hi (by simp)).elim
  · let e0 : CounterexampleCor36 := ⟨Pi.single 0 1⟩
    let e1 : CounterexampleCor36 := ⟨Pi.single 1 1⟩
    let e3 : CounterexampleCor36 := ⟨Pi.single 3 1⟩
    have hx_eq : x = (x.coords 4) • ⁅e3, e0⁆ + (x.coords 5) • ⁅e3, e1⁆ := by
      have h0 := hx 0 (by decide); have h1 := hx 1 (by decide)
      have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
      ext i; fin_cases i <;> simp_all [e0, e1, e3, c36BracketVec]
    exact hx_eq ▸ add_mem (smul_lie_mem_lcs_one _ _ _) (smul_lie_mem_lcs_one _ _ _)

/-- `CounterexampleCor36` is nilpotent of step `2`. -/
theorem isNilpotentOfStep_counterexampleCor36 : IsNilpotentOfStep ℝ CounterexampleCor36 2 :=
  isNilpotentOfStep_two_of_lcs_one_coord counterexampleCor36Equiv (j₀ := 4) (by simp)
    lcs_one_counterexampleCor36_eq fun u z hz ↦ by
      have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz3 := hz 3 (by decide)
      ext i; fin_cases i <;> simp_all [c36BracketVec]

/-- Perturbed horizontal complement `{u | u 4 = u 2 ∧ u 5 = 0}` in `CounterexampleCor36`. -/
def counterexampleCor36PerturbedH : Submodule ℝ CounterexampleCor36 where
  carrier := {u | u.coords 4 = u.coords 2 ∧ u.coords 5 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' _ _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- `twoStepStrata counterexampleCor36PerturbedH` is a 6-dimensional step-2 stratification with
`dim n_2 = 2` whose complex structure `J` preserves neither the center nor this fixed
stratification (although `L` admits a `J`-invariant stratification with a different horizontal
complement). -/
theorem counterexample_cor_36_part_one :
    ∃ (_ : GradedLieAlgebra (twoStepStrata counterexampleCor36PerturbedH)),
      Module.finrank ℝ CounterexampleCor36 = 6 ∧
        IsStepStratification (twoStepStrata counterexampleCor36PerturbedH) 2 ∧
        Module.finrank ℝ (twoStepStrata counterexampleCor36PerturbedH 2) = 2 ∧
        (LieAlgebra.center ℝ CounterexampleCor36).toSubmodule ∉
          Module.End.invtSubmodule counterexampleCor36J ∧
        ¬ IsStrataPreserving (twoStepStrata counterexampleCor36PerturbedH)
          counterexampleCor36J ∧
        AdmitsJInvariantStratification counterexampleCor36J 2 := by
  have hdim : Module.finrank ℝ CounterexampleCor36 = 6 := by
    rw [counterexampleCor36Equiv.finrank_eq, Module.finrank_fin_fun]
  have hcompl : IsCompl counterexampleCor36PerturbedH
      (lowerCentralSeries ℝ CounterexampleCor36 CounterexampleCor36 1).toSubmodule := by
    rw [lcs_one_counterexampleCor36_eq]
    refine ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun u ⟨hu1, hu2⟩ ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rw [Submodule.mem_bot]
      have h0 : u.coords 0 = 0 := hu2 0 (by decide); have h1 : u.coords 1 = 0 := hu2 1 (by decide)
      have h2 : u.coords 2 = 0 := hu2 2 (by decide); have h3 : u.coords 3 = 0 := hu2 3 (by decide)
      have h4 : u.coords 4 = 0 := hu1.1.trans h2; have h5 : u.coords 5 = 0 := hu1.2
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
    · let u : CounterexampleCor36 :=
        ⟨fun i ↦ if i = 4 then x.coords 2 else if i = 5 then 0 else x.coords i⟩
      let w : CounterexampleCor36 :=
        ⟨fun i ↦ if i = 4 then x.coords 4 - x.coords 2 else if i = 5 then x.coords 5 else 0⟩
      have hu : u ∈ counterexampleCor36PerturbedH := by
        change u.coords 4 = u.coords 2 ∧ u.coords 5 = 0; simp [u]
      have hw : w ∈ coordSubmodule counterexampleCor36Equiv {4, 5} := fun i hi ↦ by
        fin_cases i <;> first | rfl | exact (hi (by simp)).elim
      have hsum : u + w = x := by ext i; fin_cases i <;> simp [u, w]
      exact hsum ▸ Submodule.add_mem_sup hu hw
  let _ : GradedLieAlgebra (twoStepStrata counterexampleCor36PerturbedH) :=
    gradedLieAlgebraTwoStepStrata isNilpotentOfStep_counterexampleCor36 hcompl
  have hstep : IsStepStratification (twoStepStrata counterexampleCor36PerturbedH) 2 :=
    isStepStratification_twoStepStrata isNilpotentOfStep_counterexampleCor36 hcompl
  have hdim2 : Module.finrank ℝ (twoStepStrata counterexampleCor36PerturbedH 2) = 2 := by
    rw [twoStepStrata_two, lcs_one_counterexampleCor36_eq, finrank_coordSubmodule]; decide
  have hz_notinv : (LieAlgebra.center ℝ CounterexampleCor36).toSubmodule ∉
      Module.End.invtSubmodule counterexampleCor36J := by
    intro hinv
    let e2 : CounterexampleCor36 := ⟨Pi.single 2 1⟩
    have he2_z : e2 ∈ (LieAlgebra.center ℝ CounterexampleCor36).toSubmodule := by
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
      intro y; ext i; fin_cases i <;> simp [e2, c36BracketVec]
    have hJe2_z : counterexampleCor36J e2 ∈ LieAlgebra.center ℝ CounterexampleCor36 := hinv he2_z
    have hbr := (LieModule.mem_maxTrivSubmodule ℝ CounterexampleCor36 CounterexampleCor36 _).mp
      hJe2_z ⟨Pi.single 0 1⟩
    have h4 : (⁅(⟨Pi.single 0 1⟩ : CounterexampleCor36), counterexampleCor36J e2⁆).coords 4 =
        -1 := by simp [e2, c36JVec, c36BracketVec]
    have h0 : (⁅(⟨Pi.single 0 1⟩ : CounterexampleCor36), counterexampleCor36J e2⁆).coords 4 =
        0 := by rw [hbr]; rfl
    exact neg_ne_zero.mpr one_ne_zero (h4.symm.trans h0)
  have hnotpres : ¬ IsStrataPreserving (twoStepStrata counterexampleCor36PerturbedH)
      counterexampleCor36J := by
    intro hpres
    let v : CounterexampleCor36 := ⟨Pi.single 2 1 + Pi.single 4 1⟩
    have hv : v ∈ twoStepStrata counterexampleCor36PerturbedH 1 := by
      rw [twoStepStrata_one]; change v.coords 4 = v.coords 2 ∧ v.coords 5 = 0; simp [v]
    have hJv : counterexampleCor36J v ∈ counterexampleCor36PerturbedH := by
      have hmem := isStrataPreserving_iff.mp hpres 1 hv
      rwa [Submodule.mem_comap, twoStepStrata_one] at hmem
    exact one_ne_zero ((by simp [v, c36JVec] : (counterexampleCor36J v).coords 5 = 1).symm.trans
      hJv.2)
  have hadm : AdmitsJInvariantStratification counterexampleCor36J 2 := by
    have hc1_dim : Module.finrank ℝ
        (lowerCentralSeries ℝ CounterexampleCor36 CounterexampleCor36 1) = 2 := by
      change Module.finrank ℝ
        (lowerCentralSeries ℝ CounterexampleCor36 CounterexampleCor36 1).toSubmodule = 2
      rw [lcs_one_counterexampleCor36_eq, finrank_coordSubmodule]; decide
    exact admitsJInvariantStratification_of_finrank_six_step_two hdim
      isNilpotentOfStep_counterexampleCor36 isComplexLieStructure_counterexampleCor36J hc1_dim
  exact ⟨inferInstance, hdim, hstep, hdim2, hz_notinv, hnotpres, hadm⟩

end CounterexampleCor36Section

end Papers.arxiv_2202_02111
