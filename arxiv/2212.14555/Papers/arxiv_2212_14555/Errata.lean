module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v3),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.OpenPatches

import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Repaired Formulations (`arXiv:2212.14555v3`)

Compiling counterexamples and repaired formulations for three discrepancies identified in
Max Sklar, *Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications* (`main.tex`,
`arXiv:2212.14555v3`), under standard Lean axioms.

## Main declarations

- **Note 1 (`main.tex:391–394`, Section 4.2, Definition 4.3)**:
  `indeterminateLitFun`, `not_id_axiom_const_wildcard`,
  `not_exists_relProbFun_eq_const_wildcard`, and `indeterminate_finOne_apply_self`.
- **Note 2 (`main.tex:1074–1076`, Section 7, Theorem 7.1)**:
  `compTwoOmega`, `compTwoSubZeroFun`, `compTwoSubZero`, `compTwoSub`,
  `composeFun_compTwoSub_zero_one`, `composeFun_compTwoSub_zero_two`,
  `composeFun_compTwoSub_one_two`, and `not_comp_axiom_composeFun_compTwoSub`.
- **Note 3 (`main.tex:1540–1547`, Appendix A, Definition A.2)**:
  `IsFacetPatchLit`, `IsExteriorOpenPatchLit`, `IsOpenPatchLit`,
  `totallyMutuallyPossible_of_mem_isFacetPatchLit`,
  `totallyMutuallyPossible_of_mem_isExteriorOpenPatchLit`,
  `totallyMutuallyPossible_of_mem_isOpenPatchLit`,
  `totallyMutuallyPossible_of_mem_sUnion_isOpenPatchLit`,
  `boundaryFinTwoRPF`, `not_mem_any_isOpenPatchLit`, `not_mem_sUnion_isOpenPatchLit`, and
  `mem_repaired_facetPatch`.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v3`):
  - Section 4.2 (`main.tex:391–394`, Definition 4.3): `section ErratumOne`.
  - Section 7 (`main.tex:1066–1102`, Equation (6) and Theorem 7.1):
    `section ErratumTwo`.
  - Appendix A (`main.tex:1540–1547`, Definition A.2): `section ErratumThree`.

## Formalization notes

- Documents and proves counterexamples for the three statement discrepancies listed in
  `README.md#formalization-notes` (`indeterminate` diagonal value, component total
  comparability in hierarchical composition, and boundary inclusion $0 \le P(h_1, h_2) < a$ in
  base-case facet patches).
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal Topology BigOperators

/-! ### Erratum 1: Constant-Wildcard Indeterminate RPF (`main.tex:391–394`) -/

section ErratumOne

/-- The literal constant-wildcard pairwise map assigning `.wildcard` to every outcome pair. -/
def indeterminateLitFun (Ω : Type*) : Ω → Ω → WildcardMagnitude :=
  fun _ _ ↦ .wildcard

/-- Unfolding formula for `indeterminateLitFun`. -/
theorem indeterminateLitFun_def (Ω : Type*) :
    indeterminateLitFun Ω = fun _ _ ↦ .wildcard := rfl

/-- Evaluation of `indeterminateLitFun` on any pair of outcomes. -/
@[simp] theorem indeterminateLitFun_apply (Ω : Type*) (h₁ h₂ : Ω) :
    indeterminateLitFun Ω h₁ h₂ = .wildcard := rfl

/-- The constant-wildcard map on `Fin 1` violates the identity axiom at `(0, 0)`. -/
theorem not_id_axiom_const_wildcard :
    ¬ ((fun _ _ : Fin 1 ↦ WildcardMagnitude.wildcard) 0 0 = 1) := by
  simp [WildcardMagnitude.wildcard_ne_one]

/-- On any nonempty outcome space, no `RelProbFun` can take the value `.wildcard` on all pairs. -/
theorem not_exists_relProbFun_eq_const_wildcard (Ω : Type*) [Nonempty Ω] :
    ¬ ∃ P : RelProbFun Ω, ∀ h₁ h₂ : Ω, P h₁ h₂ = .wildcard := by
  rintro ⟨P, hP⟩
  obtain ⟨h⟩ := ‹Nonempty Ω›
  have h1 := P.apply_self h
  rw [hP h h] at h1
  exact WildcardMagnitude.wildcard_ne_one h1

/-- The repaired `RelProbFun.indeterminate (Fin 1)` satisfies the identity axiom at `(0, 0)`. -/
theorem indeterminate_finOne_apply_self :
    RelProbFun.indeterminate (Fin 1) 0 0 = 1 :=
  RelProbFun.indeterminate_apply_self (Fin 1) 0

/-- On distinct outcomes, the repaired `RelProbFun.indeterminate (Fin 2)` takes `.wildcard`. -/
theorem indeterminate_finTwo_apply_zero_one :
    RelProbFun.indeterminate (Fin 2) 0 1 = .wildcard :=
  RelProbFun.indeterminate_apply_of_ne (Fin 2) (by decide)

end ErratumOne

/-! ### Erratum 2: Composition Axiom Without Total Comparability (`main.tex:1074–1076`) -/

section ErratumTwo

/-- Component outcome spaces for the two-component composition counterexample: `Fin 3` over
branch `0` and `Fin 1` over branch `1`. -/
abbrev compTwoOmega (k : Fin 2) : Type :=
  if k = 0 then Fin 3 else Fin 1

/-- Each component outcome space `compTwoOmega k` is finite. -/
instance instFintypeCompTwoOmega : ∀ k : Fin 2, Fintype (compTwoOmega k)
  | ⟨0, _⟩ => (inferInstance : Fintype (Fin 3))
  | ⟨1, _⟩ => (inferInstance : Fintype (Fin 1))

/-- Underlying pairwise table on `Fin 3` with incomparable pair `(0, 2)` and linear chain
`1 ≻ 0` and `1 ≻ 2`. -/
noncomputable def compTwoSubZeroFun (i j : Fin 3) : WildcardMagnitude :=
  match i.1, j.1 with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, _ => .wildcard
  | 1, 0 => ⊤
  | 1, 1 => 1
  | 1, _ => ⊤
  | _, 0 => .wildcard
  | _, 1 => 0
  | _, _ => 1

/-- Valid `RelProbFun (Fin 3)` induced by `compTwoSubZeroFun`. -/
noncomputable def compTwoSubZero : RelProbFun (Fin 3) where
  toFun := compTwoSubZeroFun
  id_axiom i := by fin_cases i <;> rfl
  inv_axiom i j := by fin_cases i <;> fin_cases j <;> simp [compTwoSubZeroFun]
  comp_axiom i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [compTwoSubZeroFun]

/-- Evaluating `compTwoSubZero` recovers `compTwoSubZeroFun`. -/
@[simp] theorem compTwoSubZero_apply (i j : Fin 3) :
    compTwoSubZero i j = compTwoSubZeroFun i j := rfl

/-- `compTwoSubZero` is not totally comparable because outcomes `0` and `2` are incomparable. -/
theorem not_totallyComparable_compTwoSubZero : ¬ compTwoSubZero.TotallyComparable := by
  rw [RelProbFun.totallyComparable_iff, not_forall]
  refine ⟨0, ?_⟩
  rw [not_forall]
  exact ⟨2, fun h ↦ h rfl⟩

/-- Subcomponent RPF family assigning `compTwoSubZero` to branch `0` and `RelProbFun.unit (Fin 1)`
to branch `1`. -/
noncomputable def compTwoSub : ∀ k : Fin 2, RelProbFun (compTwoOmega k)
  | ⟨0, _⟩ => compTwoSubZero
  | ⟨1, _⟩ => RelProbFun.unit (Fin 1)

private theorem branchMass_compTwoSubZero_zero :
    branchMass compTwoSubZero 0 = .wildcard := by
  rw [branchMass_def, Fin.sum_univ_three]
  simp [compTwoSubZeroFun]

private theorem outcomeToSpace_compTwoSubZero_zero :
    outcomeToSpace compTwoSubZero 0 = .wildcard := by
  rw [outcomeToSpace_def, branchMass_compTwoSubZero_zero, WildcardMagnitude.inv_wildcard]

private theorem branchMass_compTwoSubZero_one :
    branchMass compTwoSubZero 1 = 1 := by
  rw [branchMass_def, Fin.sum_univ_three]
  simp [compTwoSubZeroFun]

private theorem outcomeToSpace_compTwoSubZero_one :
    outcomeToSpace compTwoSubZero 1 = 1 := by
  rw [outcomeToSpace_def, branchMass_compTwoSubZero_one, WildcardMagnitude.inv_one]

private theorem branchMass_unit_finOne :
    branchMass (RelProbFun.unit (Fin 1)) 0 = 1 := by
  rw [branchMass_def, Fin.sum_univ_one, RelProbFun.apply_self]

/-- Inside branch `0`, the composed function evaluates `⟨0, 0⟩` against `⟨0, 1⟩` to `0`. -/
theorem composeFun_compTwoSub_zero_one :
    composeFun (RelProbFun.uniform (Fin 2)) compTwoSub
      ⟨0, (0 : Fin 3)⟩ ⟨0, (1 : Fin 3)⟩ = 0 := by
  rw [composeFun_mk_same]
  rfl

/-- Across branches `0` and `1`, the composed function evaluates `⟨0, 0⟩` against `⟨1, 0⟩` to
`.wildcard`. -/
theorem composeFun_compTwoSub_zero_two :
    composeFun (RelProbFun.uniform (Fin 2)) compTwoSub
      ⟨0, (0 : Fin 3)⟩ ⟨1, (0 : Fin 1)⟩ = .wildcard := by
  rw [composeFun_mk_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
  change outcomeToSpace compTwoSubZero 0 * RelProbFun.uniform (Fin 2) 0 1 *
    branchMass (RelProbFun.unit (Fin 1)) 0 = .wildcard
  rw [outcomeToSpace_compTwoSubZero_zero, WildcardMagnitude.wildcard_mul,
    WildcardMagnitude.wildcard_mul]

/-- Across branches `0` and `1`, the composed function evaluates `⟨0, 1⟩` against `⟨1, 0⟩` to
`1`. -/
theorem composeFun_compTwoSub_one_two :
    composeFun (RelProbFun.uniform (Fin 2)) compTwoSub
      ⟨0, (1 : Fin 3)⟩ ⟨1, (0 : Fin 1)⟩ = 1 := by
  rw [composeFun_mk_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
  change outcomeToSpace compTwoSubZero 1 * RelProbFun.uniform (Fin 2) 0 1 *
    branchMass (RelProbFun.unit (Fin 1)) 0 = 1
  rw [outcomeToSpace_compTwoSubZero_one, RelProbFun.uniform_apply, branchMass_unit_finOne,
    one_mul, mul_one]

/-- The composed function `composeFun (RelProbFun.uniform (Fin 2)) compTwoSub` fails the
composition axiom at `(⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩)`. -/
theorem not_comp_axiom_composeFun_compTwoSub :
    ¬ (composeFun (RelProbFun.uniform (Fin 2)) compTwoSub
          ⟨0, (0 : Fin 3)⟩ ⟨1, (0 : Fin 1)⟩ :≅
        composeFun (RelProbFun.uniform (Fin 2)) compTwoSub
          ⟨0, (0 : Fin 3)⟩ ⟨0, (1 : Fin 3)⟩ *
        composeFun (RelProbFun.uniform (Fin 2)) compTwoSub
          ⟨0, (1 : Fin 3)⟩ ⟨1, (0 : Fin 1)⟩) := by
  rw [composeFun_compTwoSub_zero_two, composeFun_compTwoSub_zero_one,
    composeFun_compTwoSub_one_two, mul_one, WildcardMagnitude.matchedBy_iff]
  rintro (h | h)
  · exact WildcardMagnitude.wildcard_ne_zero h
  · exact WildcardMagnitude.zero_ne_wildcard h

/-- Under the repaired hypothesis `∀ k, (P k).TotallyComparable`, `composeRPF` satisfies the
composition axiom on every triple of outcomes. -/
theorem composeRPF_comp_axiom_of_totallyComparable {ι : Type*} {Ω : ι → Type*}
    [∀ k, Fintype (Ω k)] (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (hP : ∀ k, (P k).TotallyComparable) (x₁ x₂ x₃ : Σ k, Ω k) :
    composeRPF P_top P hP x₁ x₃ :≅
      composeRPF P_top P hP x₁ x₂ * composeRPF P_top P hP x₂ x₃ :=
  (composeRPF P_top P hP).comp_axiom x₁ x₂ x₃

end ErratumTwo

/-! ### Erratum 3: Strict Facet-Patch Predicate Excludes Boundary RPFs (`main.tex:1540–1547`) -/

section ErratumThree

/-- Literal recursive facet-patch predicate using the strict lower bound `0 < P.1 h₁ h₂` at
`K = 2`. -/
inductive IsFacetPatchLit : ∀ {K : ℕ}, Fin K → Set (TotalRPF K) → Prop
  /-- At `K = 2`, `{P | 0 < P.1 h₁ h₂ ∧ P.1 h₁ h₂ < .val a}` (`h₁ ≠ h₂`) is a literal facet
  patch at `h₁`. -/
  | two {h₁ h₂ : Fin 2} (hne : h₁ ≠ h₂) (a : ℝ≥0∞) :
      IsFacetPatchLit h₁
        {P : TotalRPF 2 | 0 < P.1 h₁ h₂ ∧ P.1 h₁ h₂ < WildcardMagnitude.val a}
  /-- Composition where `U_top` is interior, `U_sub k₀` is a literal facet patch at `i₀`, and
  `k ≠ k₀` are interior open patches. -/
  | comp {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k)
      (e : (Σ k, Fin (n k)) ≃ Fin K) (k₀ : Fin m) (i₀ : Fin (n k₀))
      {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsInteriorOpenPatch U_top → IsFacetPatchLit i₀ (U_sub k₀) →
      (∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) →
      IsFacetPatchLit (e ⟨k₀, i₀⟩) (patchCompSet e hn U_top U_sub)

/-- Literal recursive exterior open-patch predicate built from `IsFacetPatchLit`. -/
inductive IsExteriorOpenPatchLit : ∀ {K : ℕ}, Set (TotalRPF K) → Prop
  /-- Every literal facet patch is a literal exterior open patch. -/
  | of_facet {K : ℕ} {i₀ : Fin K} {U : Set (TotalRPF K)} :
      IsFacetPatchLit i₀ U → IsExteriorOpenPatchLit U
  /-- Composition with literal facet `U_top` at `k₀`, interior `U_sub k₀`, and interior
  `U_sub k` (`k ≠ k₀`). -/
  | comp_interior {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k)
      (e : (Σ k, Fin (n k)) ≃ Fin K) (k₀ : Fin m)
      {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsFacetPatchLit k₀ U_top → IsInteriorOpenPatch (U_sub k₀) →
      (∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) →
      IsExteriorOpenPatchLit (patchCompSet e hn U_top U_sub)
  /-- Composition with literal facet `U_top` at `k₀`, literal exterior `U_sub k₀`, and interior
  `U_sub k` (`k ≠ k₀`). -/
  | comp_exterior {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k)
      (e : (Σ k, Fin (n k)) ≃ Fin K) (k₀ : Fin m)
      {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsFacetPatchLit k₀ U_top → IsExteriorOpenPatchLit (U_sub k₀) →
      (∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) →
      IsExteriorOpenPatchLit (patchCompSet e hn U_top U_sub)

/-- Literal open-patch predicate: either an interior open patch or a literal exterior open
patch. -/
def IsOpenPatchLit {K : ℕ} (U : Set (TotalRPF K)) : Prop :=
  IsInteriorOpenPatch U ∨ IsExteriorOpenPatchLit U

/-- Unfolding formula for `IsOpenPatchLit`. -/
theorem isOpenPatchLit_def {K : ℕ} (U : Set (TotalRPF K)) :
    IsOpenPatchLit U = (IsInteriorOpenPatch U ∨ IsExteriorOpenPatchLit U) := rfl

/-- Equivalence characterization for `IsOpenPatchLit`. -/
@[simp] theorem isOpenPatchLit_iff {K : ℕ} (U : Set (TotalRPF K)) :
    IsOpenPatchLit U ↔ IsInteriorOpenPatch U ∨ IsExteriorOpenPatchLit U := Iff.rfl

private theorem totallyMutuallyPossible_of_extract {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (hn : ∀ k, 1 ≤ n k) (P : TotalRPF K)
    (htop : (extractTop e hn P).1.TotallyMutuallyPossible)
    (hsub : ∀ k, (extractSub e P k).1.TotallyMutuallyPossible) :
    P.1.TotallyMutuallyPossible := by
  have hcompat : Set.Subsingleton {k : Fin m | ¬ (extractSub e P k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (extractSub e P k).1.TotallyMutuallyPossible →
        ∀ j : Fin m, (extractTop e hn P).1.Possible j k :=
    ⟨fun k hk ↦ False.elim (hk (hsub k)), fun k hk ↦ False.elim (hk (hsub k))⟩
  rw [← composeTotalRPF_extract e hn P hcompat]
  intro x y
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
  rcases e.symm x with ⟨k₁, i₁⟩
  rcases e.symm y with ⟨k₂, i₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    rw [RelProbFun.mutuallyPossible_iff, composeTotalRPF_same e _ _ hcompat]
    exact (RelProbFun.mutuallyPossible_iff _ _ _).mp (hsub k₁ i₁ i₂)
  · rw [RelProbFun.mutuallyPossible_iff, composeTotalRPF_of_ne e _ _ hcompat hk]
    have ha0 : 0 < outcomeToSpace (extractSub e P k₁).1 i₁ :=
      (forall_outcomeToSpace_pos_iff_totallyMutuallyPossible _).mpr (hsub k₁) i₁
    have hat : outcomeToSpace (extractSub e P k₁).1 i₁ < ⊤ :=
      outcomeToSpace_lt_top (extractSub e P k₁).1 (extractSub e P k₁).2 i₁
    have hb := ((extractTop e hn P).1.mutuallyPossible_iff k₁ k₂).mp (htop k₁ k₂)
    have hc0 : 0 < branchMass (extractSub e P k₂).1 i₂ :=
      branchMass_pos (extractSub e P k₂).1 (extractSub e P k₂).2 i₂
    have hct : branchMass (extractSub e P k₂).1 i₂ < ⊤ :=
      (forall_branchMass_lt_top_iff_totallyMutuallyPossible _).mpr (hsub k₂) i₂
    exact ⟨WildcardMagnitude.mul_pos_of_pos (WildcardMagnitude.mul_pos_of_pos ha0 hb.1) hc0,
      WildcardMagnitude.mul_lt_top_of_lt_top (WildcardMagnitude.mul_lt_top_of_lt_top hat hb.2) hct⟩

/-- Every element of a literal facet patch `IsFacetPatchLit i₀ U` is totally mutually
possible. -/
theorem totallyMutuallyPossible_of_mem_isFacetPatchLit {K : ℕ} {i₀ : Fin K}
    {U : Set (TotalRPF K)} (hU : IsFacetPatchLit i₀ U) {P : TotalRPF K} (hP : P ∈ U) :
    P.1.TotallyMutuallyPossible := by
  induction hU with
  | @two h₁ h₂ hne a =>
    have hmp : P.1.MutuallyPossible h₁ h₂ := (P.1.mutuallyPossible_iff h₁ h₂).mpr
      ⟨hP.1, lt_of_lt_of_le hP.2 (WildcardMagnitude.val_le_top a)⟩
    intro i j
    by_cases hij : i = j
    · exact hij ▸ P.1.mutuallyPossible_self i
    · have hcases : (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) := by
        fin_cases h₁ <;> fin_cases h₂ <;> fin_cases i <;> fin_cases j <;> simp_all
      exact hcases.elim (fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ hmp)
        (fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ P.1.mutuallyPossible_symm hmp)
  | @comp m' K' n' _ hn e k₀ _ U_top U_sub htop _ hother ih =>
    refine totallyMutuallyPossible_of_extract e hn P
      (totallyMutuallyPossible_of_mem_isInteriorOpenPatch htop hP.1) fun k ↦ ?_
    by_cases hk : k = k₀
    · exact hk ▸ ih (hk ▸ hP.2 k)
    · exact totallyMutuallyPossible_of_mem_isInteriorOpenPatch (hother k hk) (hP.2 k)

/-- Every element of a literal exterior open patch `IsExteriorOpenPatchLit U` is totally mutually
possible. -/
theorem totallyMutuallyPossible_of_mem_isExteriorOpenPatchLit {K : ℕ} {U : Set (TotalRPF K)}
    (hU : IsExteriorOpenPatchLit U) {P : TotalRPF K} (hP : P ∈ U) :
    P.1.TotallyMutuallyPossible := by
  induction hU with
  | of_facet hf => exact totallyMutuallyPossible_of_mem_isFacetPatchLit hf hP
  | @comp_interior m' K' n' _ hn e k₀ U_top U_sub htop hk₀ hother =>
    refine totallyMutuallyPossible_of_extract e hn P
      (totallyMutuallyPossible_of_mem_isFacetPatchLit htop hP.1) fun k ↦ ?_
    by_cases hk : k = k₀
    · exact hk ▸ totallyMutuallyPossible_of_mem_isInteriorOpenPatch hk₀ (hk ▸ hP.2 k)
    · exact totallyMutuallyPossible_of_mem_isInteriorOpenPatch (hother k hk) (hP.2 k)
  | @comp_exterior m' K' n' _ hn e k₀ U_top U_sub htop _ hother ih =>
    refine totallyMutuallyPossible_of_extract e hn P
      (totallyMutuallyPossible_of_mem_isFacetPatchLit htop hP.1) fun k ↦ ?_
    by_cases hk : k = k₀
    · exact hk ▸ ih (hk ▸ hP.2 k)
    · exact totallyMutuallyPossible_of_mem_isInteriorOpenPatch (hother k hk) (hP.2 k)

/-- Every element of any literal open patch `IsOpenPatchLit U` is totally mutually possible. -/
theorem totallyMutuallyPossible_of_mem_isOpenPatchLit {K : ℕ} {U : Set (TotalRPF K)}
    (hU : IsOpenPatchLit U) {P : TotalRPF K} (hP : P ∈ U) :
    P.1.TotallyMutuallyPossible :=
  hU.elim (fun hi ↦ totallyMutuallyPossible_of_mem_isInteriorOpenPatch hi hP)
    (fun he ↦ totallyMutuallyPossible_of_mem_isExteriorOpenPatchLit he hP)

/-- Every element of any union of literal open patches is totally mutually possible. -/
theorem totallyMutuallyPossible_of_mem_sUnion_isOpenPatchLit {K : ℕ}
    {𝒰 : Set (Set (TotalRPF K))} (h𝒰 : ∀ U ∈ 𝒰, IsOpenPatchLit U)
    {P : TotalRPF K} (hP : P ∈ ⋃₀ 𝒰) :
    P.1.TotallyMutuallyPossible := by
  obtain ⟨U, hU, hmem⟩ := hP
  exact totallyMutuallyPossible_of_mem_isOpenPatchLit (h𝒰 U hU) hmem

/-- Boundary element of `TotalRPF 2` given by `RelProbFun.finiteGeometric 2 0`, with `P 0 1 = ⊤`
and `P 1 0 = 0`. -/
noncomputable def boundaryFinTwoRPF : TotalRPF 2 :=
  ⟨RelProbFun.finiteGeometric 2 0, RelProbFun.totallyComparable_finiteGeometric 2 0⟩

/-- At `(1, 0)`, `boundaryFinTwoRPF` takes the boundary value `0`. -/
@[simp] theorem boundaryFinTwoRPF_one_zero : boundaryFinTwoRPF.1 1 0 = 0 :=
  RelProbFun.finiteGeometric_apply_succ 2 0 (by decide)

/-- At `(0, 1)`, `boundaryFinTwoRPF` takes the boundary value `⊤`. -/
@[simp] theorem boundaryFinTwoRPF_zero_one : boundaryFinTwoRPF.1 0 1 = ⊤ := by
  rw [boundaryFinTwoRPF.1.apply_inv 0 1, boundaryFinTwoRPF_one_zero, WildcardMagnitude.inv_zero]

/-- `boundaryFinTwoRPF` is not totally mutually possible because `P 1 0 = 0`. -/
theorem not_totallyMutuallyPossible_boundaryFinTwoRPF :
    ¬ boundaryFinTwoRPF.1.TotallyMutuallyPossible := by
  intro htmp
  have hpos : 0 < boundaryFinTwoRPF.1 1 0 :=
    ((boundaryFinTwoRPF.1.mutuallyPossible_iff 1 0).mp (htmp 1 0)).1
  rw [boundaryFinTwoRPF_one_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The boundary element `boundaryFinTwoRPF` belongs to no literal open patch `IsOpenPatchLit`. -/
theorem not_mem_any_isOpenPatchLit {U : Set (TotalRPF 2)} (hU : IsOpenPatchLit U) :
    boundaryFinTwoRPF ∉ U :=
  fun hmem ↦ not_totallyMutuallyPossible_boundaryFinTwoRPF
    (totallyMutuallyPossible_of_mem_isOpenPatchLit hU hmem)

/-- The boundary element `boundaryFinTwoRPF` belongs to no union of literal open patches. -/
theorem not_mem_sUnion_isOpenPatchLit {𝒰 : Set (Set (TotalRPF 2))}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpenPatchLit U) :
    boundaryFinTwoRPF ∉ ⋃₀ 𝒰 := by
  rintro ⟨U, hU, hmem⟩
  exact not_mem_any_isOpenPatchLit (h𝒰 U hU) hmem

/-- Under the repaired facet-patch definition `IsFacetPatch` (`0 ≤ P h₁ h₂ < a`),
`boundaryFinTwoRPF` belongs to the open facet patch `{P : TotalRPF 2 | P.1 1 0 < .val 1}` at
outcome `1`. -/
theorem mem_repaired_facetPatch :
    IsFacetPatch (1 : Fin 2) {P : TotalRPF 2 | P.1 1 0 < WildcardMagnitude.val 1} ∧
      boundaryFinTwoRPF ∈ {P : TotalRPF 2 | P.1 1 0 < WildcardMagnitude.val 1} := by
  refine ⟨IsFacetPatch.two (by decide : (1 : Fin 2) ≠ 0) 1, ?_⟩
  change boundaryFinTwoRPF.1 1 0 < WildcardMagnitude.val 1
  rw [boundaryFinTwoRPF_one_zero, WildcardMagnitude.zero_lt_val]
  exact zero_lt_one

end ErratumThree

end Papers.arxiv_2212_14555
