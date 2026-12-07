module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01048.Component
public import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Divisibility, Quotients, Theorem 1, and Lemma 4

Formalization of Section 3.1 (`main.tex:350-474`) of Benjamin Lion, Farhad Arbab, and Carolyn
Talcott, *A Formal Framework for Distributed Cyber-Physical Systems* (`arXiv:2207.01048`).

## Main definitions

- `RightDivisible`, `LeftDivisible`, `Divisible`: divisibility of components under a product
  (`main.tex:353-358`, Definition 6).
- `rightQuotients`, `leftQuotients`: sets `A /*_Σ B` and `A \^*_Σ B` of right and left quotients
  (`main.tex:362-366`, Definition 7).
- `IsChoiceFun`, `rightDivision`, `leftDivision`: choice-function division operators `A /^χ_Σ B`
  and `A \^χ_Σ B` (`main.tex:367-374`, Definition 8).
- `ClosedUnderSingleInteriorSilentInsertion`, `ClosedUnderSingleSilentInsertion`: single-step
  silent-observation insertion predicates (`main.tex:451`).

## Main results

- `exists_quotients_no_lower_bound_sync`: Table 2 counterexample (`main.tex:386-405`) showing
  quotients with differing interfaces need not have a common lower bound under `≤`.
- `quotients_finite_has_lowerBound`, `quotients_nonempty_finite_has_lowerBound`: Theorem 1
  (`th:div`, `main.tex:412-437`): any finite subset of same-interface quotients has a lower bound
  that is itself a quotient.
- `exists_singleSilent_unit_not_mem_rightQuotients`, `unit_mem_rightQuotients_sync_iff`,
  `unit_mem_rightQuotients_sync`: counterexample and exact sharp repair for Lemma 4
  (`lemma:unit`, `main.tex:454-466`).
-/

public section

namespace Papers.arxiv_2207_01048

universe u

variable {𝔼 : Type u}

/-! ### Divisibility, quotients, and division (`main.tex:353-374`, Definitions 6–8) -/

/-- Right divisibility (`main.tex:353-356`, Definition 6): `A` is right divisible by `B` under
`op` if there exists a component `C` with `op B C = A`. -/
def RightDivisible (op : Component 𝔼 → Component 𝔼 → Component 𝔼)
    (A B : Component 𝔼) : Prop :=
  ∃ C : Component 𝔼, op B C = A

theorem rightDivisible_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    {A B : Component 𝔼} :
    RightDivisible op A B ↔ ∃ C : Component 𝔼, op B C = A :=
  Iff.rfl

/-- Left divisibility (`main.tex:353-356`, Definition 6): `A` is left divisible by `B` under
`op` if there exists a component `C` with `op C B = A`. -/
def LeftDivisible (op : Component 𝔼 → Component 𝔼 → Component 𝔼)
    (A B : Component 𝔼) : Prop :=
  ∃ C : Component 𝔼, op C B = A

theorem leftDivisible_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    {A B : Component 𝔼} :
    LeftDivisible op A B ↔ ∃ C : Component 𝔼, op C B = A :=
  Iff.rfl

/-- Two-sided divisibility (`main.tex:358`): `A` is both left and right divisible by `B`. -/
def Divisible (op : Component 𝔼 → Component 𝔼 → Component 𝔼)
    (A B : Component 𝔼) : Prop :=
  LeftDivisible op A B ∧ RightDivisible op A B

theorem divisible_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    {A B : Component 𝔼} :
    Divisible op A B ↔ LeftDivisible op A B ∧ RightDivisible op A B :=
  Iff.rfl

/-- Set of right quotients `A /*_Σ B = { C | B ×_Σ C = A }`
(`main.tex:362-364`, Definition 7). -/
def rightQuotients (sig : InteractionSignature 𝔼) (A B : Component 𝔼) : Set (Component 𝔼) :=
  { C | Component.prod sig B C = A }

/-- Set of left quotients `A \^*_Σ B = { C | C ×_Σ B = A }`
(`main.tex:362-364`, Definition 7). -/
def leftQuotients (sig : InteractionSignature 𝔼) (A B : Component 𝔼) : Set (Component 𝔼) :=
  { C | Component.prod sig C B = A }

theorem mem_rightQuotients_iff {sig : InteractionSignature 𝔼} {A B C : Component 𝔼} :
    C ∈ rightQuotients sig A B ↔ Component.prod sig B C = A := by
  rfl

theorem mem_leftQuotients_iff {sig : InteractionSignature 𝔼} {A B C : Component 𝔼} :
    C ∈ leftQuotients sig A B ↔ Component.prod sig C B = A := by
  rfl

theorem rightDivisible_iff_nonempty_rightQuotients {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} :
    RightDivisible (Component.prod sig) A B ↔ (rightQuotients sig A B).Nonempty := by
  rfl

theorem leftDivisible_iff_nonempty_leftQuotients {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} :
    LeftDivisible (Component.prod sig) A B ↔ (leftQuotients sig A B).Nonempty := by
  rfl

/-- For a commutative product, right and left quotients coincide (`main.tex:366`). -/
theorem rightQuotients_eq_leftQuotients {sig : InteractionSignature 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig)) (A B : Component 𝔼) :
    rightQuotients sig A B = leftQuotients sig A B := by
  ext C
  simp only [mem_rightQuotients_iff, mem_leftQuotients_iff, hcomm.apply B C]

/-- A choice function on sets of components (`main.tex:367`): picks an element from every
nonempty set of components. -/
def IsChoiceFun (χ : Set (Component 𝔼) → Component 𝔼) : Prop :=
  ∀ S : Set (Component 𝔼), S.Nonempty → χ S ∈ S

theorem isChoiceFun_iff {χ : Set (Component 𝔼) → Component 𝔼} :
    IsChoiceFun χ ↔ ∀ S : Set (Component 𝔼), S.Nonempty → χ S ∈ S :=
  Iff.rfl

theorem IsChoiceFun.apply {χ : Set (Component 𝔼) → Component 𝔼} (hχ : IsChoiceFun χ)
    {S : Set (Component 𝔼)} (hS : S.Nonempty) : χ S ∈ S :=
  hχ S hS

/-- Existence of a choice function on sets of components (`main.tex:367`, Footnote 1). -/
theorem exists_choiceFun (𝔼 : Type u) :
    ∃ χ : Set (Component 𝔼) → Component 𝔼, IsChoiceFun χ := by
  classical
  refine ⟨fun S => if h : S.Nonempty then h.choose else Component.zero 𝔼, ?_⟩
  intro S hS
  simp only [hS, ↓reduceDIte]
  exact hS.choose_spec

/-- Right division `A /^χ_Σ B = χ(A /*_Σ B)` (`main.tex:369-372`, Definition 8). -/
def rightDivision (sig : InteractionSignature 𝔼) (χ : Set (Component 𝔼) → Component 𝔼)
    (A B : Component 𝔼) : Component 𝔼 :=
  χ (rightQuotients sig A B)

theorem rightDivision_eq (sig : InteractionSignature 𝔼)
    (χ : Set (Component 𝔼) → Component 𝔼) (A B : Component 𝔼) :
    rightDivision sig χ A B = χ (rightQuotients sig A B) := by rfl

/-- Left division `A \^χ_Σ B = χ(A \^*_Σ B)` (`main.tex:369-372`, Definition 8). -/
def leftDivision (sig : InteractionSignature 𝔼) (χ : Set (Component 𝔼) → Component 𝔼)
    (A B : Component 𝔼) : Component 𝔼 :=
  χ (leftQuotients sig A B)

theorem leftDivision_eq (sig : InteractionSignature 𝔼)
    (χ : Set (Component 𝔼) → Component 𝔼) (A B : Component 𝔼) :
    leftDivision sig χ A B = χ (leftQuotients sig A B) := by rfl

theorem prod_rightDivision_eq {sig : InteractionSignature 𝔼}
    {χ : Set (Component 𝔼) → Component 𝔼} (hχ : IsChoiceFun χ)
    {A B : Component 𝔼} (hdiv : RightDivisible (Component.prod sig) A B) :
    Component.prod sig B (rightDivision sig χ A B) = A :=
  hχ (rightQuotients sig A B) hdiv

theorem prod_leftDivision_eq {sig : InteractionSignature 𝔼}
    {χ : Set (Component 𝔼) → Component 𝔼} (hχ : IsChoiceFun χ)
    {A B : Component 𝔼} (hdiv : LeftDivisible (Component.prod sig) A B) :
    Component.prod sig (leftDivision sig χ A B) B = A :=
  hχ (leftQuotients sig A B) hdiv

theorem rightDivision_eq_leftDivision {sig : InteractionSignature 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig))
    (χ : Set (Component 𝔼) → Component 𝔼) (A B : Component 𝔼) :
    rightDivision sig χ A B = leftDivision sig χ A B := by
  simp only [rightDivision, leftDivision, rightQuotients_eq_leftQuotients hcomm]

/-! ### Table 2 Counterexample: No Lowest Element Across Distinct Interfaces (`main.tex:386-405`) -/

private theorem one_mem_dom_constNat (O : Set 𝔼) :
    (⟨1, zero_lt_one⟩ : PosReal) ∈ (TES.constNat O).dom :=
  TES.mem_dom_iff.mpr ⟨0, Subtype.ext (by simp [TES.constNat_time_val])⟩

private theorem one_not_mem_dom_constNat_deriv (O : Set 𝔼) :
    (⟨1, zero_lt_one⟩ : PosReal) ∉ (TES.constNat O).deriv.dom := by
  intro h
  obtain ⟨i, hi⟩ := TES.mem_dom_iff.mp h
  have hv : ((i + 1 + 1 : ℕ) : ℝ) = 1 := by
    have := congrArg Subtype.val hi
    simpa [TES.deriv_time, TES.constNat_time_val] using this
  have hge : (2 : ℝ) ≤ ((i + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ i + 1 + 1)
  linarith

private theorem syncProd_twoTrace_eq {EA EB EC : Set 𝔼} {eShared : 𝔼}
    (hU : EB ∪ EC = EA) (heB : eShared ∈ EB) (heC : eShared ∈ EC) :
    let mkComp (E : Set 𝔼) : Component 𝔼 :=
      ⟨E, {TES.constNat E, (TES.constNat E).deriv}, fun σ hσ => by
        rcases hσ with rfl | rfl
        · exact TES.constNat_mem_over Set.Subset.rfl
        · exact TES.deriv_mem_over (TES.constNat_mem_over Set.Subset.rfl)⟩
    syncProd (mkComp EB) (mkComp EC) = mkComp EA := by
  intro mkComp
  apply Component.ext
  · rw [syncProd_interface]; exact hU
  · ext η
    simp only [mem_syncProd_behavior_iff]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
      · left
        rw [TES.constNat_union_constNat, hU]
      · exfalso
        have h1 := (syncRel_iff.mp hrel) ⟨1, zero_lt_one⟩
        rw [TES.constNat_atTime_of_mem_dom (one_mem_dom_constNat EB),
          TES.atTime_of_not_mem_dom (one_not_mem_dom_constNat_deriv EC), Set.empty_inter] at h1
        have he : eShared ∈ (∅ : Set 𝔼) := by
          rw [← h1]
          exact ⟨heB, heC⟩
        exact he
      · exfalso
        have h1 := (syncRel_iff.mp hrel) ⟨1, zero_lt_one⟩
        rw [TES.atTime_of_not_mem_dom (one_not_mem_dom_constNat_deriv EB), Set.empty_inter,
          TES.constNat_atTime_of_mem_dom (one_mem_dom_constNat EC)] at h1
        have he : eShared ∈ (∅ : Set 𝔼) := by
          rw [h1]
          exact ⟨heC, heB⟩
        exact he
      · right
        rw [TES.constNat_deriv_union_constNat_deriv, hU]
        rfl
    · rintro (rfl | rfl)
      · refine ⟨TES.constNat EB, Or.inl rfl, TES.constNat EC, Or.inl rfl, ?_, ?_⟩
        · rw [syncRel_iff]
          intro t
          by_cases ht : t ∈ (TES.constNat EB).dom
          · have ht' : t ∈ (TES.constNat EC).dom := (TES.constNat_dom_eq EB EC) ▸ ht
            rw [TES.constNat_atTime_of_mem_dom ht, TES.constNat_atTime_of_mem_dom ht']
            exact Set.inter_comm EB EC
          · have ht' : t ∉ (TES.constNat EC).dom := fun h => ht ((TES.constNat_dom_eq EB EC) ▸ h)
            rw [TES.atTime_of_not_mem_dom ht, TES.atTime_of_not_mem_dom ht',
              Set.empty_inter, Set.empty_inter]
        · rw [TES.constNat_union_constNat, hU]
      · refine ⟨(TES.constNat EB).deriv, Or.inr rfl, (TES.constNat EC).deriv, Or.inr rfl, ?_, ?_⟩
        · rw [syncRel_iff]
          intro t
          by_cases ht : t ∈ (TES.constNat EB).deriv.dom
          · have ht' : t ∈ (TES.constNat EC).deriv.dom := (TES.constNat_deriv_dom_eq EB EC) ▸ ht
            rw [TES.constNat_deriv_atTime_of_mem_dom ht, TES.constNat_deriv_atTime_of_mem_dom ht']
            exact Set.inter_comm EB EC
          · have ht' : t ∉ (TES.constNat EC).deriv.dom :=
              fun h => ht ((TES.constNat_deriv_dom_eq EB EC) ▸ h)
            rw [TES.atTime_of_not_mem_dom ht, TES.atTime_of_not_mem_dom ht',
              Set.empty_inter, Set.empty_inter]
        · rw [TES.constNat_deriv_union_constNat_deriv, hU]

/-- Counterexample (`main.tex:386-405`, Table 2): under the synchronous product `⋈`, two
quotients `C` (interface `{e₀, e₂}`) and `D` (interface `{e₁, e₂}`) of `A` by `B` (interface
`{e₀, e₁}`) need not have any common lower bound under containment `≤` in `A /*_{Σ_sync} B`.
(Using two timestampings `{1, 2, ...}` and `{2, 3, ...}` so that free interleaving of an
event-`e₂`-only component produces out-of-spec observations, as described in
`main.tex:390-391`.) -/
theorem exists_quotients_no_lower_bound_sync {e₀ e₁ e₂ : 𝔼}
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    ∃ A B C D : Component 𝔼,
      C ∈ rightQuotients (syncSig 𝔼) A B ∧
      D ∈ rightQuotients (syncSig 𝔼) A B ∧
      ¬ ∃ F ∈ rightQuotients (syncSig 𝔼) A B, F.Contained C ∧ F.Contained D := by
  let EA : Set 𝔼 := {e₀, e₁, e₂}
  let EB : Set 𝔼 := {e₀, e₁}
  let EC : Set 𝔼 := {e₀, e₂}
  let ED : Set 𝔼 := {e₁, e₂}
  let mkComp (E : Set 𝔼) : Component 𝔼 :=
    ⟨E, {TES.constNat E, (TES.constNat E).deriv}, fun σ hσ => by
      rcases hσ with rfl | rfl
      · exact TES.constNat_mem_over Set.Subset.rfl
      · exact TES.deriv_mem_over (TES.constNat_mem_over Set.Subset.rfl)⟩
  let A := mkComp EA
  let B := mkComp EB
  let C := mkComp EC
  let D := mkComp ED
  have hUBC : EB ∪ EC = EA := by ext x; simp [EA, EB, EC]; grind
  have hUBD : EB ∪ ED = EA := by ext x; simp [EA, EB, ED]; grind
  have hBC_sync : syncProd B C = A :=
    syncProd_twoTrace_eq hUBC (Or.inl rfl) (Or.inl rfl)
  have hBD_sync : syncProd B D = A :=
    syncProd_twoTrace_eq hUBD (Or.inr rfl) (Or.inl rfl)
  refine ⟨A, B, C, D,
    mem_rightQuotients_iff.mpr (by rw [← syncProd_eq_prod]; exact hBC_sync),
    mem_rightQuotients_iff.mpr (by rw [← syncProd_eq_prod]; exact hBD_sync), ?_⟩
  rintro ⟨F, hFquot, hFC, hFD⟩
  have hFsub : F.interface ⊆ {e₂} := by
    intro x hx
    have hxC : x ∈ EC := (Component.contained_iff.mp hFC).1 hx
    have hxD : x ∈ ED := (Component.contained_iff.mp hFD).1 hx
    simp only [EC, ED, Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hxD
    simp only [Set.mem_singleton_iff]
    grind
  have hdisj : Disjoint B.interface F.interface := by
    rw [Set.disjoint_left]
    intro x hxB hxF
    have hxe2 : x = e₂ := hFsub hxF
    subst hxe2
    rcases hxB with h | h
    · exact h02 h.symm
    · exact h12 h.symm
  have hFprod : syncProd B F = A := by
    rw [syncProd_eq_prod]
    exact mem_rightQuotients_iff.mp hFquot
  have hA1 : TES.constNat EA ∈ (syncProd B F).behavior := by
    rw [hFprod]
    exact Or.inl rfl
  obtain ⟨β, hβ, ζ, hζ, _, hEq⟩ := mem_syncProd_behavior_iff.mp hA1
  have he2_in : e₂ ∈ (β.union ζ).atTime ⟨1, zero_lt_one⟩ := by
    rw [← hEq, TES.constNat_atTime_of_mem_dom (one_mem_dom_constNat EA)]
    exact Or.inr (Or.inr rfl)
  rw [TES.atTime_union] at he2_in
  have he2_ζ : e₂ ∈ ζ.atTime ⟨1, zero_lt_one⟩ := by
    rcases he2_in with hβ2 | hζ2
    · exfalso
      have hsub := TES.atTime_subset_of_mem_over (B.behavior_subset hβ) ⟨1, zero_lt_one⟩ hβ2
      rcases hsub with h | h
      · exact h02 h.symm
      · exact h12 h.symm
    · exact hζ2
  have hmix_mem : ((TES.constNat EB).deriv.union ζ) ∈ (syncProd B F).behavior := by
    rw [syncProd_behavior_of_disjoint hdisj]
    exact ⟨(TES.constNat EB).deriv, Or.inr rfl, ζ, hζ, rfl⟩
  rw [hFprod] at hmix_mem
  have hmix_at1 : ((TES.constNat EB).deriv.union ζ).atTime ⟨1, zero_lt_one⟩ =
      ζ.atTime ⟨1, zero_lt_one⟩ := by
    rw [TES.atTime_union, TES.atTime_of_not_mem_dom (one_not_mem_dom_constNat_deriv EB),
      Set.empty_union]
  rcases hmix_mem with h1 | h2
  · have hEq1 := congrArg (fun x : TES 𝔼 => x.atTime ⟨1, zero_lt_one⟩) h1
    rw [hmix_at1, TES.constNat_atTime_of_mem_dom (one_mem_dom_constNat EA)] at hEq1
    have he0_ζ : e₀ ∈ ζ.atTime ⟨1, zero_lt_one⟩ := by
      rw [hEq1]
      exact Or.inl rfl
    have he0_F : e₀ ∈ F.interface :=
      TES.atTime_subset_of_mem_over (F.behavior_subset hζ) ⟨1, zero_lt_one⟩ he0_ζ
    exact h02 (hFsub he0_F)
  · have hEq2 := congrArg (fun x : TES 𝔼 => x.atTime ⟨1, zero_lt_one⟩) h2
    rw [hmix_at1, TES.atTime_of_not_mem_dom (one_not_mem_dom_constNat_deriv EA)] at hEq2
    rw [hEq2] at he2_ζ
    exact he2_ζ

/-! ### Theorem 1 (`th:div`, `main.tex:412-437`) -/

private theorem prod_quotient_pair {sig : InteractionSignature 𝔼} {A B C₁ C₂ : Component 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig))
    (hassoc : IsAssociativeProd (Component.prod sig))
    (hidem : IsIdempotentProd (Component.prod sig))
    (h₁ : C₁ ∈ rightQuotients sig A B) (h₂ : C₂ ∈ rightQuotients sig A B) :
    Component.prod sig C₁ C₂ ∈ rightQuotients sig A B := by
  rw [mem_rightQuotients_iff] at h₁ h₂ ⊢
  calc
    Component.prod sig B (Component.prod sig C₁ C₂)
      = Component.prod sig (Component.prod sig B B) (Component.prod sig C₁ C₂) := by
          rw [hidem.apply B]
    _ = Component.prod sig B (Component.prod sig B (Component.prod sig C₁ C₂)) :=
          hassoc.apply B B _
    _ = Component.prod sig B (Component.prod sig (Component.prod sig B C₁) C₂) := by
          rw [hassoc.apply B C₁ C₂]
    _ = Component.prod sig B (Component.prod sig C₂ (Component.prod sig B C₁)) := by
          rw [hcomm.apply (Component.prod sig B C₁) C₂]
    _ = Component.prod sig (Component.prod sig B C₂) (Component.prod sig B C₁) :=
          (hassoc.apply B C₂ _).symm
    _ = Component.prod sig A A := by rw [h₁, h₂]
    _ = A := hidem.apply A

/-- Theorem 1 (`th:div`, nonempty finite subset version, `main.tex:412-437`):
any nonempty finite subset `S` of quotients of `A` by `B` sharing the same interface `E` has a
lower bound `L` under `≤` that has interface `E` and belongs to `A /*_Σ B`. -/
theorem quotients_nonempty_finite_has_lowerBound {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} {E : Set 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig))
    (hassoc : IsAssociativeProd (Component.prod sig))
    (hidem : IsIdempotentProd (Component.prod sig))
    (hle : ∀ C D : Component 𝔼, C.interface = D.interface →
      (Component.prod sig C D).Contained C)
    (S : Finset (Component 𝔼)) (hne : S.Nonempty)
    (hS : ∀ C ∈ S, C.interface = E ∧ C ∈ rightQuotients sig A B) :
    ∃ L ∈ rightQuotients sig A B, L.interface = E ∧ ∀ C ∈ S, L.Contained C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert C S' hnotmem ih =>
    rcases S'.eq_empty_or_nonempty with rfl | hS'ne
    · obtain ⟨hCE, hCquot⟩ := hS C (Finset.mem_singleton_self C)
      refine ⟨C, hCquot, hCE, ?_⟩
      intro D hD
      rw [Finset.mem_singleton.mp hD]
      exact Component.contained_refl C
    · obtain ⟨hCE, hCquot⟩ := hS C (Finset.mem_insert_self C S')
      obtain ⟨L', hL'quot, hL'E, hL'lb⟩ := ih hS'ne fun D hD =>
        hS D (Finset.mem_insert_of_mem hD)
      refine ⟨Component.prod sig C L',
        prod_quotient_pair hcomm hassoc hidem hCquot hL'quot, ?_, ?_⟩
      · simp [hCE, hL'E]
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hDS'
        · exact hle D L' (hCE.trans hL'E.symm)
        · have hleL' : (Component.prod sig C L').Contained L' := by
            rw [hcomm.apply C L']
            exact hle L' C (hL'E.trans hCE.symm)
          exact Component.contained_trans hleL' (hL'lb D hDS')

/-- Theorem 1 (`th:div`, `main.tex:412-437`):
given `A` right divisible by `B` under a commutative, associative, idempotent product `×_Σ`
satisfying `C ×_Σ D ≤ C` for all same-interface `C, D`, every finite subset `S` of quotients
sharing interface `E` has a lower bound under `≤` that is itself a quotient in `A /*_Σ B`. -/
theorem quotients_finite_has_lowerBound {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} {E : Set 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig))
    (hassoc : IsAssociativeProd (Component.prod sig))
    (hidem : IsIdempotentProd (Component.prod sig))
    (hle : ∀ C D : Component 𝔼, C.interface = D.interface →
      (Component.prod sig C D).Contained C)
    (hdiv : RightDivisible (Component.prod sig) A B)
    (S : Finset (Component 𝔼))
    (hS : ∀ C ∈ S, C.interface = E ∧ C ∈ rightQuotients sig A B) :
    ∃ L ∈ rightQuotients sig A B, ∀ C ∈ S, L.Contained C := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨C₀, hC₀⟩ := hdiv
    exact ⟨C₀, hC₀, fun _ h => absurd h (Finset.notMem_empty _)⟩
  · obtain ⟨L, hLquot, _, hLlb⟩ :=
      quotients_nonempty_finite_has_lowerBound hcomm hassoc hidem hle S hne hS
    exact ⟨L, hLquot, hLlb⟩

/-! ### Lemma 4 (`lemma:unit`, `main.tex:451-466`): Disproof & Sharp Repair -/

/-- Literal single-step interior silent-observation closure from `main.tex:451` (correcting the
index-swap typographical error `σ ↔ τ` in the source sentence): for every `σ ∈ L_A`, every
`i : ℕ`, and every `t ∈ ℝ₊` with `σ.time i < t < σ.time (i + 1)`, inserting `(∅, t)` yields a
TES in `L_A`. -/
def ClosedUnderSingleInteriorSilentInsertion (A : Component 𝔼) : Prop :=
  ∀ σ ∈ A.behavior, ∀ (i : ℕ) (t : PosReal)
    (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)),
    σ.insertSilentAfter i t h₁ h₂ ∈ A.behavior

theorem closedUnderSingleInteriorSilentInsertion_iff {A : Component 𝔼} :
    ClosedUnderSingleInteriorSilentInsertion A ↔
      ∀ σ ∈ A.behavior, ∀ (i : ℕ) (t : PosReal)
        (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)),
        σ.insertSilentAfter i t h₁ h₂ ∈ A.behavior :=
  Iff.rfl

theorem ClosedUnderSingleInteriorSilentInsertion.apply {A : Component 𝔼}
    (h : ClosedUnderSingleInteriorSilentInsertion A) {σ : TES 𝔼} (hσ : σ ∈ A.behavior)
    (i : ℕ) (t : PosReal) (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)) :
    σ.insertSilentAfter i t h₁ h₂ ∈ A.behavior :=
  h σ hσ i t h₁ h₂

/-- Stronger single-step silent-observation closure allowing insertion both between consecutive
timestamps (`insertSilentAfter`) and before the first timestamp (`insertSilentHead`). -/
def ClosedUnderSingleSilentInsertion (A : Component 𝔼) : Prop :=
  ClosedUnderSingleInteriorSilentInsertion A ∧
    ∀ σ ∈ A.behavior, ∀ (t : PosReal) (ht : t < σ.time 0),
      σ.insertSilentHead t ht ∈ A.behavior

theorem closedUnderSingleSilentInsertion_iff {A : Component 𝔼} :
    ClosedUnderSingleSilentInsertion A ↔
      ClosedUnderSingleInteriorSilentInsertion A ∧
        ∀ σ ∈ A.behavior, ∀ (t : PosReal) (ht : t < σ.time 0),
          σ.insertSilentHead t ht ∈ A.behavior :=
  Iff.rfl

theorem ClosedUnderSingleSilentInsertion.interior {A : Component 𝔼}
    (h : ClosedUnderSingleSilentInsertion A) :
    ClosedUnderSingleInteriorSilentInsertion A :=
  h.1

theorem ClosedUnderSingleSilentInsertion.head {A : Component 𝔼}
    (h : ClosedUnderSingleSilentInsertion A) {σ : TES 𝔼} (hσ : σ ∈ A.behavior)
    (t : PosReal) (ht : t < σ.time 0) :
    σ.insertSilentHead t ht ∈ A.behavior :=
  h.2 σ hσ t ht

/-- Counterexample to literal Lemma 4 (`lemma:unit`, `main.tex:451-461`): even a component
closed under inserting **any** single silent observation (both between consecutive timestamps
and before the first timestamp) need not satisfy `1 ∈ A /*_{Σ_sync} A`, because `σ ∪ τ` for
`τ ∈ TES(∅)` can insert infinitely many silent observations simultaneously. -/
theorem exists_singleSilent_unit_not_mem_rightQuotients (𝔼 : Type u) :
    ∃ A : Component 𝔼,
      ClosedUnderSingleSilentInsertion A ∧
      Component.unit 𝔼 ∉ rightQuotients (syncSig 𝔼) A A := by
  let σ₀ : TES 𝔼 := TES.constNat ∅
  let L : Set (TES 𝔼) :=
    { σ | σ ∈ TES.over ∅ ∧ σ₀.dom ⊆ σ.dom ∧ (σ.dom \ σ₀.dom).Finite }
  let A : Component 𝔼 := ⟨∅, L, fun _ h => h.1⟩
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro σ hσ i t h₁ h₂
    refine ⟨TES.insertSilentAfter_mem_over hσ.1 i t h₁ h₂, ?_, ?_⟩
    · rw [TES.dom_insertSilentAfter]
      exact hσ.2.1.trans (Set.subset_insert t σ.dom)
    · rw [TES.dom_insertSilentAfter]
      have hsub : insert t σ.dom \ σ₀.dom ⊆ insert t (σ.dom \ σ₀.dom) := by
        intro s hs
        rcases hs.1 with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr ⟨hs', hs.2⟩
      exact (hσ.2.2.insert t).subset hsub
  · intro σ hσ t ht
    refine ⟨TES.insertSilentHead_mem_over hσ.1 t ht, ?_, ?_⟩
    · rw [TES.dom_insertSilentHead]
      exact hσ.2.1.trans (Set.subset_insert t σ.dom)
    · rw [TES.dom_insertSilentHead]
      have hsub : insert t σ.dom \ σ₀.dom ⊆ insert t (σ.dom \ σ₀.dom) := by
        intro s hs
        rcases hs.1 with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr ⟨hs', hs.2⟩
      exact (hσ.2.2.insert t).subset hsub
  · intro hquot
    let τ : TES 𝔼 :=
      { obs := Cslib.ωSequence.const ∅
        time := ⟨fun k => ⟨((k : ℝ) + 1 / 2),
          Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num))⟩⟩
        strictMono_time := fun i j hij => by
          change ((i : ℝ) + 1 / 2) < ((j : ℝ) + 1 / 2)
          have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
          linarith
        nonZeno := fun t => by
          obtain ⟨k, hk⟩ := exists_nat_gt t.1
          refine ⟨k, ?_⟩
          change t.1 < (k : ℝ) + 1 / 2
          linarith }
    have hσ₀ : σ₀ ∈ A.behavior :=
      ⟨TES.constNat_mem_over Set.Subset.rfl, Set.Subset.rfl, by simp⟩
    have hτ : τ ∈ (Component.unit 𝔼).behavior := by
      rw [Component.unit_behavior]
      exact TES.mem_over_iff.mpr fun _ => Set.Subset.rfl
    have hrel : syncRel A.interface (Component.unit 𝔼).interface σ₀ τ :=
      syncRel_iff.mpr fun t => by simp [A]
    have hmem : σ₀.union τ ∈ (syncProd A (Component.unit 𝔼)).behavior :=
      mem_syncProd_behavior_iff.mpr ⟨σ₀, hσ₀, τ, hτ, hrel, rfl⟩
    have hprod : syncProd A (Component.unit 𝔼) = A := by
      rw [syncProd_eq_prod]
      exact mem_rightQuotients_iff.mp hquot
    rw [hprod] at hmem
    have hfin : ((σ₀.union τ).dom \ σ₀.dom).Finite := hmem.2.2
    have hsub : Set.range τ.time ⊆ (σ₀.union τ).dom \ σ₀.dom := by
      rintro t ⟨k, rfl⟩
      refine ⟨by rw [TES.dom_union]; exact Or.inr (TES.time_mem_dom τ k), ?_⟩
      intro hmem0
      obtain ⟨m, hm⟩ := TES.mem_dom_iff.mp hmem0
      have hv : ((m + 1 : ℕ) : ℝ) = (k : ℝ) + 1 / 2 := by
        rw [← TES.constNat_time_val (∅ : Set 𝔼) m]
        exact congrArg Subtype.val hm
      have h2 : (2 * (m + 1) : ℕ) = 2 * k + 1 := by
        have hcast : ((2 * (m + 1) : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
          push_cast at hv ⊢
          linarith
        exact Nat.cast_injective hcast
      omega
    have hrange_fin : (Set.range τ.time).Finite := hfin.subset hsub
    exact Set.infinite_range_of_injective τ.strictMono_time.injective hrange_fin

/-- Non-degenerate counterexample to literal Lemma 4 (`lemma:unit`, `main.tex:451-461`):
when `𝔼` is nonempty, there exists a component `A` with nonempty interface `{e}` and nonempty
behavior containing a non-silent TES (`∃ σ ∈ A.behavior, ∃ i : ℕ, (σ.obs i).Nonempty`) that is
closed under inserting any single silent observation (both interior and head), yet
`1 ∉ A /*_{Σ_sync} A`. -/
theorem exists_singleSilent_unit_not_mem_rightQuotients_nonempty [Nonempty 𝔼] :
    ∃ A : Component 𝔼,
      A.interface.Nonempty ∧ A.behavior.Nonempty ∧
      (∃ σ ∈ A.behavior, ∃ i : ℕ, (σ.obs i).Nonempty) ∧
      ClosedUnderSingleSilentInsertion A ∧
      Component.unit 𝔼 ∉ rightQuotients (syncSig 𝔼) A A := by
  obtain ⟨e⟩ := ‹Nonempty 𝔼›
  let σ₀ : TES 𝔼 := TES.constNat {e}
  let L : Set (TES 𝔼) :=
    { σ | σ ∈ TES.over {e} ∧ σ₀.dom ⊆ σ.dom ∧
      (∀ t : PosReal, σ.atTime t = σ₀.atTime t) ∧ (σ.dom \ σ₀.dom).Finite }
  let A : Component 𝔼 := ⟨{e}, L, fun _ h => h.1⟩
  have hσ₀ : σ₀ ∈ A.behavior :=
    ⟨TES.constNat_mem_over Set.Subset.rfl, Set.Subset.rfl, fun _ => rfl, by simp⟩
  refine ⟨A, ⟨e, rfl⟩, ⟨σ₀, hσ₀⟩, ⟨σ₀, hσ₀, 0, e, by simp [σ₀]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro σ hσ i t h₁ h₂
    refine ⟨TES.insertSilentAfter_mem_over hσ.1 i t h₁ h₂, ?_, ?_, ?_⟩
    · rw [TES.dom_insertSilentAfter]
      exact hσ.2.1.trans (Set.subset_insert t σ.dom)
    · intro s
      rw [TES.atTime_insertSilentAfter]
      exact hσ.2.2.1 s
    · rw [TES.dom_insertSilentAfter]
      have hsub : insert t σ.dom \ σ₀.dom ⊆ insert t (σ.dom \ σ₀.dom) := by
        intro s hs
        rcases hs.1 with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr ⟨hs', hs.2⟩
      exact (hσ.2.2.2.insert t).subset hsub
  · intro σ hσ t ht
    refine ⟨TES.insertSilentHead_mem_over hσ.1 t ht, ?_, ?_, ?_⟩
    · rw [TES.dom_insertSilentHead]
      exact hσ.2.1.trans (Set.subset_insert t σ.dom)
    · intro s
      rw [TES.atTime_insertSilentHead]
      exact hσ.2.2.1 s
    · rw [TES.dom_insertSilentHead]
      have hsub : insert t σ.dom \ σ₀.dom ⊆ insert t (σ.dom \ σ₀.dom) := by
        intro s hs
        rcases hs.1 with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr ⟨hs', hs.2⟩
      exact (hσ.2.2.2.insert t).subset hsub
  · intro hquot
    let τ : TES 𝔼 :=
      { obs := Cslib.ωSequence.const ∅
        time := ⟨fun k => ⟨((k : ℝ) + 1 / 2),
          Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num))⟩⟩
        strictMono_time := fun i j hij => by
          change ((i : ℝ) + 1 / 2) < ((j : ℝ) + 1 / 2)
          have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
          linarith
        nonZeno := fun t => by
          obtain ⟨k, hk⟩ := exists_nat_gt t.1
          refine ⟨k, ?_⟩
          change t.1 < (k : ℝ) + 1 / 2
          linarith }
    have hτ : τ ∈ (Component.unit 𝔼).behavior := by
      rw [Component.unit_behavior]
      exact TES.mem_over_iff.mpr fun _ => Set.Subset.rfl
    have hrel : syncRel A.interface (Component.unit 𝔼).interface σ₀ τ :=
      syncRel_iff.mpr fun t => by
        have hτt : τ.atTime t = ∅ :=
          Set.eq_empty_of_subset
            (TES.atTime_subset_of_mem_over (TES.mem_over_iff.mpr fun _ => Set.Subset.rfl) t) rfl
        simp [hτt]
    have hmem : σ₀.union τ ∈ (syncProd A (Component.unit 𝔼)).behavior :=
      mem_syncProd_behavior_iff.mpr ⟨σ₀, hσ₀, τ, hτ, hrel, rfl⟩
    have hprod : syncProd A (Component.unit 𝔼) = A := by
      rw [syncProd_eq_prod]
      exact mem_rightQuotients_iff.mp hquot
    rw [hprod] at hmem
    have hfin : ((σ₀.union τ).dom \ σ₀.dom).Finite := hmem.2.2.2
    have hsub : Set.range τ.time ⊆ (σ₀.union τ).dom \ σ₀.dom := by
      rintro t ⟨k, rfl⟩
      refine ⟨by rw [TES.dom_union]; exact Or.inr (TES.time_mem_dom τ k), ?_⟩
      intro hmem0
      obtain ⟨m, hm⟩ := TES.mem_dom_iff.mp hmem0
      have hv : ((m + 1 : ℕ) : ℝ) = (k : ℝ) + 1 / 2 := by
        rw [← TES.constNat_time_val ({e} : Set 𝔼) m]
        exact congrArg Subtype.val hm
      have h2 : (2 * (m + 1) : ℕ) = 2 * k + 1 := by
        have hcast : ((2 * (m + 1) : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
          push_cast at hv ⊢
          linarith
        exact Nat.cast_injective hcast
      omega
    have hrange_fin : (Set.range τ.time).Finite := hfin.subset hsub
    exact Set.infinite_range_of_injective τ.strictMono_time.injective hrange_fin

/-- Exact sharp characterization for Lemma 4 (`lemma:unit`, `main.tex:454-461`):
`1 ∈ A /*_{Σ_sync} A` holds **if and only if** `A` is closed under arbitrary (non-Zeno)
insertion of silent observations. -/
theorem unit_mem_rightQuotients_sync_iff (A : Component 𝔼) :
    Component.unit 𝔼 ∈ rightQuotients (syncSig 𝔼) A A ↔ ClosedUnderSilentInsertion A := by
  rw [closedUnderSilentInsertion_iff_union]
  constructor
  · intro hquot σ hσ τ hτ
    have hrel : syncRel A.interface (Component.unit 𝔼).interface σ τ :=
      syncRel_iff.mpr fun t => by
        have hτt : τ.atTime t = ∅ :=
          Set.eq_empty_of_subset (TES.atTime_subset_of_mem_over hτ t) rfl
        simp [hτt]
    have hτ' : τ ∈ (Component.unit 𝔼).behavior := by
      rw [Component.unit_behavior]
      exact hτ
    have hmem : σ.union τ ∈ (syncProd A (Component.unit 𝔼)).behavior :=
      mem_syncProd_behavior_iff.mpr ⟨σ, hσ, τ, hτ', hrel, rfl⟩
    have hprod : syncProd A (Component.unit 𝔼) = A := by
      rw [syncProd_eq_prod]
      exact mem_rightQuotients_iff.mp hquot
    rwa [hprod] at hmem
  · intro hclosed
    rw [mem_rightQuotients_iff, ← syncProd_eq_prod]
    apply Component.ext
    · simp
    · ext η
      simp only [mem_syncProd_behavior_iff, Component.unit_behavior]
      constructor
      · rintro ⟨σ, hσ, τ, hτ, _, rfl⟩
        exact hclosed σ hσ τ hτ
      · intro hη
        refine ⟨η, hη, η.silentCopy, η.silentCopy_mem_over_empty, ?_, ?_⟩
        · exact syncRel_iff.mpr fun t => by simp
        · exact (TES.union_silentCopy η).symm

/-- Sharp repair of Lemma 4 (`lemma:unit`, `main.tex:454-461`): if `A` is closed under arbitrary
(non-Zeno) insertion of silent observations, then `1 ∈ A /*_{Σ_sync} A`. -/
theorem unit_mem_rightQuotients_sync {A : Component 𝔼}
    (hclosed : ClosedUnderSilentInsertion A) :
    Component.unit 𝔼 ∈ rightQuotients (syncSig 𝔼) A A :=
  (unit_mem_rightQuotients_sync_iff A).mpr hclosed

/-- Remark (`main.tex:465`): for any component `A` closed under arbitrary silent-observation
insertion, there exists a choice function `χ` selecting `1` for the division of `A` by `A`. -/
theorem exists_choiceFun_rightDivision_self_eq_unit {A : Component 𝔼}
    (hclosed : ClosedUnderSilentInsertion A) :
    ∃ χ : Set (Component 𝔼) → Component 𝔼,
      IsChoiceFun χ ∧ rightDivision (syncSig 𝔼) χ A A = Component.unit 𝔼 := by
  classical
  obtain ⟨χ₀, hχ₀⟩ := exists_choiceFun 𝔼
  refine ⟨fun S => if Component.unit 𝔼 ∈ S then Component.unit 𝔼 else χ₀ S, ?_, ?_⟩
  · intro S hS
    by_cases hmem : Component.unit 𝔼 ∈ S
    · simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]
      exact hχ₀ S hS
  · simp only [rightDivision, unit_mem_rightQuotients_sync hclosed, ↓reduceIte]

end Papers.arxiv_2207_01048
