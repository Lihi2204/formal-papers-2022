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

public import Papers.arxiv_2207_01048.Division
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conformance, Principal Coordinators, Theorem 2, and Non-Vacuity Witnesses

Formalization of Section 3.2 (`main.tex:477-530, 818-845`) of Benjamin Lion, Farhad Arbab, and
Carolyn Talcott, *A Formal Framework for Distributed Cyber-Physical Systems* (`arXiv:2207.01048`).

## Main definitions

- `RightConformant`, `LeftConformant`, `Conformant`: conformance of `B` to `A` under a product
  (`main.tex:483-486`, Definition 9).
- `rightCoordinators`, `leftCoordinators`: sets `A ⇃*_Σ B` and `A ⇂*_Σ B` of non-empty
  conformance coordinators (`main.tex:488-493`, Definition 10).
- `rightPrincipalCoordinator`, `leftPrincipalCoordinator`: choice-function principal coordinators
  (`main.tex:497-502`, Definition 11).
- `strictSyncSig`: lock-step synchronous interaction signature used as a concrete non-degenerate
  intended-domain witness satisfying all hypotheses of Theorems 1 and 2 on arbitrary components.

## Main results

- `rightQuotients_diff_zero_subset_leftCoordinators`: every non-empty quotient is a conformance
  coordinator (`main.tex:524`).
- `leftCoordinators_has_upperBound`, `rightCoordinators_has_upperBound`,
  `coordinators_finite_has_upperBound`: Theorem 2 (`th:conf`, `main.tex:517-522, 818-845`),
  strictly generalized to show that associativity, idempotency, monotonicity, and finiteness are
  not needed for existence of the union upper bound.
- `theorem1_nonvacuous_witness`, `theorem2_nonvacuous_witness`: concrete non-degenerate
  intended-domain witnesses jointly inhabiting all hypotheses of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2207_01048

universe u

variable {𝔼 : Type u}

/-! ### Conformance and coordinators (`main.tex:481-502`, Definitions 9–11) -/

/-- Right conformance (`main.tex:483-486`, Definition 9): `B` is right conformant to `A` under
`op` if there exists a non-empty component `C ≠ 0` such that `op C B ⊑ A`. -/
def RightConformant (op : Component 𝔼 → Component 𝔼 → Component 𝔼)
    (B A : Component 𝔼) : Prop :=
  ∃ C : Component 𝔼, C ≠ Component.zero 𝔼 ∧ (op C B).Refines A

theorem rightConformant_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    {B A : Component 𝔼} :
    RightConformant op B A ↔
      ∃ C : Component 𝔼, C ≠ Component.zero 𝔼 ∧ (op C B).Refines A :=
  Iff.rfl

/-- Left conformance (`main.tex:483-486`, Definition 9): `B` is left conformant to `A` under
`op` if there exists a non-empty component `C ≠ 0` such that `op B C ⊑ A`. -/
def LeftConformant (op : Component 𝔼 → Component 𝔼 → Component 𝔼)
    (B A : Component 𝔼) : Prop :=
  ∃ C : Component 𝔼, C ≠ Component.zero 𝔼 ∧ (op B C).Refines A

theorem leftConformant_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    {B A : Component 𝔼} :
    LeftConformant op B A ↔
      ∃ C : Component 𝔼, C ≠ Component.zero 𝔼 ∧ (op B C).Refines A :=
  Iff.rfl

/-- Two-sided conformance: `B` is both left and right conformant to `A` under `op`. -/
def Conformant (op : Component 𝔼 → Component 𝔼 → Component 𝔼)
    (B A : Component 𝔼) : Prop :=
  LeftConformant op B A ∧ RightConformant op B A

theorem conformant_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    {B A : Component 𝔼} :
    Conformant op B A ↔ LeftConformant op B A ∧ RightConformant op B A :=
  Iff.rfl

/-- Set of right conformance coordinators `{ C | C ≠ 0 ∧ C ×_Σ B ⊑ A }`
(`main.tex:488-491`, Definition 10). -/
def rightCoordinators (sig : InteractionSignature 𝔼) (A B : Component 𝔼) : Set (Component 𝔼) :=
  { C | C ≠ Component.zero 𝔼 ∧ (Component.prod sig C B).Refines A }

/-- Set of left conformance coordinators `{ C | C ≠ 0 ∧ B ×_Σ C ⊑ A }`
(`main.tex:488-491`, Definition 10). -/
def leftCoordinators (sig : InteractionSignature 𝔼) (A B : Component 𝔼) : Set (Component 𝔼) :=
  { C | C ≠ Component.zero 𝔼 ∧ (Component.prod sig B C).Refines A }

theorem mem_rightCoordinators_iff {sig : InteractionSignature 𝔼} {A B C : Component 𝔼} :
    C ∈ rightCoordinators sig A B ↔
      C ≠ Component.zero 𝔼 ∧ (Component.prod sig C B).Refines A := by
  rfl

theorem mem_leftCoordinators_iff {sig : InteractionSignature 𝔼} {A B C : Component 𝔼} :
    C ∈ leftCoordinators sig A B ↔
      C ≠ Component.zero 𝔼 ∧ (Component.prod sig B C).Refines A := by
  rfl

theorem rightConformant_iff_nonempty_rightCoordinators {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} :
    RightConformant (Component.prod sig) B A ↔ (rightCoordinators sig A B).Nonempty := by
  rfl

theorem leftConformant_iff_nonempty_leftCoordinators {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} :
    LeftConformant (Component.prod sig) B A ↔ (leftCoordinators sig A B).Nonempty := by
  rfl

/-- For a commutative product, right and left coordinator sets coincide (`main.tex:493`). -/
theorem rightCoordinators_eq_leftCoordinators {sig : InteractionSignature 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig)) (A B : Component 𝔼) :
    rightCoordinators sig A B = leftCoordinators sig A B := by
  ext C
  simp only [mem_rightCoordinators_iff, mem_leftCoordinators_iff, hcomm.apply C B]

/-- Every non-empty right quotient of `A` by `B` is a left conformance coordinator
(`main.tex:524`). -/
theorem rightQuotients_diff_zero_subset_leftCoordinators (sig : InteractionSignature 𝔼)
    (A B : Component 𝔼) :
    rightQuotients sig A B \ {Component.zero 𝔼} ⊆ leftCoordinators sig A B := by
  rintro C ⟨hCquot, hCne⟩
  refine mem_leftCoordinators_iff.mpr ⟨hCne, ?_⟩
  rw [mem_rightQuotients_iff.mp hCquot]
  exact Component.refines_refl A

/-- Every non-empty left quotient of `A` by `B` is a right conformance coordinator
(`main.tex:524`). -/
theorem leftQuotients_diff_zero_subset_rightCoordinators (sig : InteractionSignature 𝔼)
    (A B : Component 𝔼) :
    leftQuotients sig A B \ {Component.zero 𝔼} ⊆ rightCoordinators sig A B := by
  rintro C ⟨hCquot, hCne⟩
  refine mem_rightCoordinators_iff.mpr ⟨hCne, ?_⟩
  rw [mem_leftQuotients_iff.mp hCquot]
  exact Component.refines_refl A

/-- Right principal coordinator `χ(A ⇃*_Σ B)` (`main.tex:497-502`, Definition 11). -/
def rightPrincipalCoordinator (sig : InteractionSignature 𝔼)
    (χ : Set (Component 𝔼) → Component 𝔼) (A B : Component 𝔼) : Component 𝔼 :=
  χ (rightCoordinators sig A B)

/-- Left principal coordinator `χ(A ⇂*_Σ B)` (`main.tex:497-502`, Definition 11). -/
def leftPrincipalCoordinator (sig : InteractionSignature 𝔼)
    (χ : Set (Component 𝔼) → Component 𝔼) (A B : Component 𝔼) : Component 𝔼 :=
  χ (leftCoordinators sig A B)

theorem rightPrincipalCoordinator_mem {sig : InteractionSignature 𝔼}
    {χ : Set (Component 𝔼) → Component 𝔼} (hχ : IsChoiceFun χ)
    {A B : Component 𝔼} (hconf : RightConformant (Component.prod sig) B A) :
    rightPrincipalCoordinator sig χ A B ∈ rightCoordinators sig A B :=
  hχ.apply hconf

theorem leftPrincipalCoordinator_mem {sig : InteractionSignature 𝔼}
    {χ : Set (Component 𝔼) → Component 𝔼} (hχ : IsChoiceFun χ)
    {A B : Component 𝔼} (hconf : LeftConformant (Component.prod sig) B A) :
    leftPrincipalCoordinator sig χ A B ∈ leftCoordinators sig A B :=
  hχ.apply hconf

theorem rightPrincipalCoordinator_eq_leftPrincipalCoordinator {sig : InteractionSignature 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig))
    (χ : Set (Component 𝔼) → Component 𝔼) (A B : Component 𝔼) :
    rightPrincipalCoordinator sig χ A B = leftPrincipalCoordinator sig χ A B := by
  simp only [rightPrincipalCoordinator, leftPrincipalCoordinator,
    rightCoordinators_eq_leftCoordinators hcomm]

/-! ### Theorem 2 (`th:conf`, `main.tex:517-522, 818-845`) -/

private theorem sUnion_ne_zero_of_mem_ne_zero {𝒞 : Set (Component 𝔼)} {C : Component 𝔼}
    (hC : C ∈ 𝒞) (hCne : C ≠ Component.zero 𝔼) : Component.sUnion 𝒞 ≠ Component.zero 𝔼 := by
  intro hzero
  have href : C.Refines (Component.zero 𝔼) := hzero ▸ Component.refines_sUnion hC
  apply hCne
  apply Component.ext
  · rw [Component.zero_interface]
    exact Set.eq_empty_of_subset
      (Component.refines_iff.mp href).1 (Component.zero_interface (𝔼 := 𝔼))
  · rw [Component.zero_behavior]
    exact Set.eq_empty_of_subset
      (Component.refines_iff.mp href).2 (Component.zero_behavior (𝔼 := 𝔼))

/-- Generalized Theorem 2 (`th:conf`, left coordinators, nonempty arbitrary subset):
for any interaction signature `sig` (without requiring commutativity, associativity,
idempotency, monotonicity, or finiteness), the union `⋃ 𝒞` of any nonempty set `𝒞` of left
coordinators sharing interface `E` is itself a left coordinator with interface `E` that
upper-bounds every `C ∈ 𝒞` under both refinement `⊑` and containment `≤`. -/
theorem leftCoordinators_nonempty_has_upperBound (sig : InteractionSignature 𝔼)
    {A B : Component 𝔼} {E : Set 𝔼} {𝒞 : Set (Component 𝔼)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ C ∈ 𝒞, C.interface = E ∧ C ∈ leftCoordinators sig A B) :
    Component.sUnion 𝒞 ∈ leftCoordinators sig A B ∧
      (Component.sUnion 𝒞).interface = E ∧
      ∀ C ∈ 𝒞, C.Refines (Component.sUnion 𝒞) ∧ C.Contained (Component.sUnion 𝒞) := by
  have ⟨C₀, hC₀⟩ := hne
  have hE : ∀ C ∈ 𝒞, C.interface = E := fun C hC => (h𝒞 C hC).1
  refine ⟨mem_leftCoordinators_iff.mpr ⟨?_, ?_⟩,
    Component.sUnion_interface_eq_of_const hne hE,
    fun C hC => ⟨Component.refines_sUnion hC,
      Component.refines_imp_contained (Component.refines_sUnion hC)⟩⟩
  · exact sUnion_ne_zero_of_mem_ne_zero hC₀ (mem_leftCoordinators_iff.mp (h𝒞 C₀ hC₀).2).1
  · rw [Component.prod_sUnion_right sig B hne hE]
    apply Component.sUnion_refines
    rintro _ ⟨C, hC, rfl⟩
    exact (mem_leftCoordinators_iff.mp (h𝒞 C hC).2).2

/-- Generalized Theorem 2 (`th:conf`, right coordinators, nonempty arbitrary subset). -/
theorem rightCoordinators_nonempty_has_upperBound (sig : InteractionSignature 𝔼)
    {A B : Component 𝔼} {E : Set 𝔼} {𝒞 : Set (Component 𝔼)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ C ∈ 𝒞, C.interface = E ∧ C ∈ rightCoordinators sig A B) :
    Component.sUnion 𝒞 ∈ rightCoordinators sig A B ∧
      (Component.sUnion 𝒞).interface = E ∧
      ∀ C ∈ 𝒞, C.Refines (Component.sUnion 𝒞) ∧ C.Contained (Component.sUnion 𝒞) := by
  have ⟨C₀, hC₀⟩ := hne
  have hE : ∀ C ∈ 𝒞, C.interface = E := fun C hC => (h𝒞 C hC).1
  refine ⟨mem_rightCoordinators_iff.mpr ⟨?_, ?_⟩,
    Component.sUnion_interface_eq_of_const hne hE,
    fun C hC => ⟨Component.refines_sUnion hC,
      Component.refines_imp_contained (Component.refines_sUnion hC)⟩⟩
  · exact sUnion_ne_zero_of_mem_ne_zero hC₀ (mem_rightCoordinators_iff.mp (h𝒞 C₀ hC₀).2).1
  · rw [Component.prod_sUnion_left sig B hne hE]
    apply Component.sUnion_refines
    rintro _ ⟨C, hC, rfl⟩
    exact (mem_rightCoordinators_iff.mp (h𝒞 C hC).2).2

/-- Generalized Theorem 2 (`th:conf`, arbitrary subset of left coordinators). -/
theorem leftCoordinators_has_upperBound (sig : InteractionSignature 𝔼)
    {A B : Component 𝔼} {E : Set 𝔼}
    (hconf : LeftConformant (Component.prod sig) B A)
    (𝒞 : Set (Component 𝔼))
    (h𝒞 : ∀ C ∈ 𝒞, C.interface = E ∧ C ∈ leftCoordinators sig A B) :
    ∃ U ∈ leftCoordinators sig A B, ∀ C ∈ 𝒞, C.Contained U := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨C₀, hC₀ne, hC₀ref⟩ := hconf
    exact ⟨C₀, mem_leftCoordinators_iff.mpr ⟨hC₀ne, hC₀ref⟩, fun _ h => False.elim h⟩
  · obtain ⟨hUmem, _, hUub⟩ := leftCoordinators_nonempty_has_upperBound sig hne h𝒞
    exact ⟨Component.sUnion 𝒞, hUmem, fun C hC => (hUub C hC).2⟩

/-- Theorem 2 (`th:conf`, `main.tex:517-522, 818-845`):
for any commutative interaction-signature product `×_Σ` and `B` right conformant with `A`,
every finite subset `S` of conformance coordinators sharing interface `E` has an upper bound
under `≤` that belongs to both `A ⇃*_Σ B` and `A ⇂*_Σ B` (strictly generalizing `th:conf`,
as associativity, idempotency, and monotonicity are not needed). -/
theorem coordinators_finite_has_upperBound {sig : InteractionSignature 𝔼}
    {A B : Component 𝔼} {E : Set 𝔼}
    (hcomm : IsCommutativeProd (Component.prod sig))
    (hconf : RightConformant (Component.prod sig) B A)
    (S : Finset (Component 𝔼))
    (hS : ∀ C ∈ S, C.interface = E ∧ C ∈ rightCoordinators sig A B) :
    ∃ U, U ∈ rightCoordinators sig A B ∧ U ∈ leftCoordinators sig A B ∧
      ∀ C ∈ S, C.Contained U := by
  have hleft : LeftConformant (Component.prod sig) B A := by
    obtain ⟨C₀, hne, href⟩ := hconf
    exact ⟨C₀, hne, by rwa [← hcomm.apply C₀ B]⟩
  have hS' : ∀ C ∈ (S : Set (Component 𝔼)),
      C.interface = E ∧ C ∈ leftCoordinators sig A B := by
    intro C hC
    obtain ⟨hCE, hCr⟩ := hS C (Finset.mem_coe.mp hC)
    exact ⟨hCE, (rightCoordinators_eq_leftCoordinators hcomm A B) ▸ hCr⟩
  obtain ⟨U, hUl, hUub⟩ := leftCoordinators_has_upperBound sig hleft (S : Set (Component 𝔼)) hS'
  exact ⟨U, (rightCoordinators_eq_leftCoordinators hcomm A B).symm ▸ hUl, hUl,
    fun C hC => hUub C (Finset.mem_coe.mpr hC)⟩

/-! ### Non-degenerate intended-domain witnesses for Theorems 1 and 2 -/

/-- Lock-step synchronous composability relation: two TESs share the exact same timestamp stream
`pr₂(σ) = pr₂(τ)` and agree on shared interface events at every index. -/
def strictSyncRel (E₁ E₂ : Set 𝔼) (σ τ : TES 𝔼) : Prop :=
  σ.time = τ.time ∧ ∀ i : ℕ, σ.obs i ∩ E₂ = τ.obs i ∩ E₁

theorem strictSyncRel_iff {E₁ E₂ : Set 𝔼} {σ τ : TES 𝔼} :
    strictSyncRel E₁ E₂ σ τ ↔
      σ.time = τ.time ∧ ∀ i : ℕ, σ.obs i ∩ E₂ = τ.obs i ∩ E₁ := by
  rfl

/-- Lock-step synchronous interaction signature: commutative, associative, idempotent on all
components, and containment-decreasing on same-interface pairs (inhabiting every hypothesis of
Theorems 1 and 2 on arbitrary components). -/
noncomputable def strictSyncSig (𝔼 : Type u) : InteractionSignature 𝔼 where
  rel := fun E₁ E₂ => { p | strictSyncRel E₁ E₂ p.1 p.2 }
  comp := TES.union
  comp_over hσ hτ _ := TES.union_mem_over hσ hτ

private theorem strictSyncRel_symm {E₁ E₂ : Set 𝔼} {σ τ : TES 𝔼}
    (h : strictSyncRel E₁ E₂ σ τ) : strictSyncRel E₂ E₁ τ σ :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

private theorem strictSync_union_obs {σ τ : TES 𝔼} (ht : σ.time = τ.time) (i : ℕ) :
    (σ.union τ).obs i = σ.obs i ∪ τ.obs i ∧ (σ.union τ).time = σ.time := by
  have hdom : (σ.union τ).dom = σ.dom := by
    have hd : σ.dom = τ.dom := TES.dom_eq_of_time_eq ht
    rw [TES.dom_union, ← hd, Set.union_self]
  have htime : (σ.union τ).time = σ.time := TES.time_eq_of_dom_eq hdom
  refine ⟨?_, htime⟩
  have hti : (σ.union τ).time i = σ.time i :=
    congrFun (congrArg DFunLike.coe htime) i
  have hti' : σ.time i = τ.time i :=
    congrFun (congrArg DFunLike.coe ht) i
  rw [← TES.atTime_time (σ.union τ) i, hti, TES.atTime_union, TES.atTime_time, hti',
    TES.atTime_time]

theorem strictSyncProd_comm : IsCommutativeProd (Component.prod (strictSyncSig 𝔼)) := by
  rw [isCommutativeProd_iff]
  intro A B
  apply Component.ext
  · simp [Set.union_comm]
  · ext η
    simp only [Component.mem_prod_behavior_iff, strictSyncSig, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      exact ⟨τ, hτ, σ, hσ, strictSyncRel_symm hrel, TES.union_comm σ τ⟩
    · rintro ⟨τ, hτ, σ, hσ, hrel, rfl⟩
      exact ⟨σ, hσ, τ, hτ, strictSyncRel_symm hrel, TES.union_comm τ σ⟩

private theorem strictSyncRel_assoc_forward {E₁ E₂ E₃ : Set 𝔼} {α β γ : TES 𝔼}
    (hα : α ∈ TES.over E₁) (hβ : β ∈ TES.over E₂)
    (h12 : strictSyncRel E₁ E₂ α β)
    (h12_3 : strictSyncRel (E₁ ∪ E₂) E₃ (α.union β) γ) :
    strictSyncRel E₂ E₃ β γ ∧ strictSyncRel E₁ (E₂ ∪ E₃) α (β.union γ) := by
  have hobs12 := strictSync_union_obs h12.1
  have ht23 : β.time = γ.time := h12.1.symm.trans ((hobs12 0).2.symm.trans h12_3.1)
  have hobs23 := strictSync_union_obs ht23
  refine ⟨⟨ht23, fun i => ?_⟩, ⟨h12.1.trans (hobs23 0).2.symm, fun i => ?_⟩⟩
  · ext e
    have h12i := h12.2 i
    have h123i := h12_3.2 i
    rw [(hobs12 i).1] at h123i
    constructor
    · rintro ⟨heβ, he3⟩
      have hmem : e ∈ (α.obs i ∪ β.obs i) ∩ E₃ := ⟨Or.inr heβ, he3⟩
      rw [h123i] at hmem
      exact ⟨hmem.1, TES.mem_over_iff.mp hβ i heβ⟩
    · rintro ⟨heγ, he2⟩
      have hmem : e ∈ γ.obs i ∩ (E₁ ∪ E₂) := ⟨heγ, Or.inr he2⟩
      rw [← h123i] at hmem
      rcases hmem.1 with heα | heβ
      · have h1 : e ∈ α.obs i ∩ E₂ := ⟨heα, he2⟩
        rw [h12i] at h1
        exact ⟨h1.1, hmem.2⟩
      · exact ⟨heβ, hmem.2⟩
  · ext e
    have h12i := h12.2 i
    have h123i := h12_3.2 i
    rw [(hobs12 i).1] at h123i
    rw [(hobs23 i).1]
    constructor
    · rintro ⟨heα, he2 | he3⟩
      · have h1 : e ∈ α.obs i ∩ E₂ := ⟨heα, he2⟩
        rw [h12i] at h1
        exact ⟨Or.inl h1.1, h1.2⟩
      · have h2 : e ∈ (α.obs i ∪ β.obs i) ∩ E₃ := ⟨Or.inl heα, he3⟩
        rw [h123i] at h2
        exact ⟨Or.inr h2.1, TES.mem_over_iff.mp hα i heα⟩
    · rintro ⟨heβ | heγ, he1⟩
      · have h1 : e ∈ β.obs i ∩ E₁ := ⟨heβ, he1⟩
        rw [← h12i] at h1
        exact ⟨h1.1, Or.inl h1.2⟩
      · have h2 : e ∈ γ.obs i ∩ (E₁ ∪ E₂) := ⟨heγ, Or.inl he1⟩
        rw [← h123i] at h2
        rcases h2.1 with heα | heβ
        · exact ⟨heα, Or.inr h2.2⟩
        · have h1 : e ∈ β.obs i ∩ E₁ := ⟨heβ, he1⟩
          rw [← h12i] at h1
          exact ⟨h1.1, Or.inl h1.2⟩

theorem strictSyncProd_assoc : IsAssociativeProd (Component.prod (strictSyncSig 𝔼)) := by
  rw [isAssociativeProd_iff]
  intro A B C
  apply Component.ext
  · simp [Set.union_assoc]
  · ext η
    simp only [Component.mem_prod_behavior_iff, Component.prod_interface, strictSyncSig,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, ⟨α, hα, β, hβ, h12, rfl⟩, γ, hγ, h12_3, rfl⟩
      obtain ⟨h23, h1_23⟩ := strictSyncRel_assoc_forward
        (A.behavior_subset hα) (B.behavior_subset hβ) h12 h12_3
      exact ⟨α, hα, β.union γ, ⟨β, hβ, γ, hγ, h23, rfl⟩, h1_23, TES.union_assoc α β γ⟩
    · rintro ⟨α, hα, τ, ⟨β, hβ, γ, hγ, h23, rfl⟩, h1_23, rfl⟩
      have h32 : strictSyncRel C.interface B.interface γ β := strictSyncRel_symm h23
      have h32_1 : strictSyncRel (C.interface ∪ B.interface) A.interface (γ.union β) α := by
        rw [Set.union_comm, TES.union_comm]
        exact strictSyncRel_symm h1_23
      obtain ⟨h21, h3_21⟩ := strictSyncRel_assoc_forward
        (C.behavior_subset hγ) (B.behavior_subset hβ) h32 h32_1
      have h12 : strictSyncRel A.interface B.interface α β := strictSyncRel_symm h21
      have h12_3 : strictSyncRel (A.interface ∪ B.interface) C.interface (α.union β) γ := by
        rw [Set.union_comm, TES.union_comm]
        exact strictSyncRel_symm h3_21
      exact ⟨α.union β, ⟨α, hα, β, hβ, h12, rfl⟩, γ, hγ, h12_3, (TES.union_assoc α β γ).symm⟩

private theorem eq_of_strictSyncRel_same_interface {E : Set 𝔼} {σ τ : TES 𝔼}
    (hσ : σ ∈ TES.over E) (hτ : τ ∈ TES.over E) (hrel : strictSyncRel E E σ τ) :
    σ = τ := by
  apply TES.ext
  · apply Cslib.ωSequence.ext
    intro i
    have h1 : σ.obs i ∩ E = σ.obs i := Set.inter_eq_left.mpr (TES.mem_over_iff.mp hσ i)
    have h2 : τ.obs i ∩ E = τ.obs i := Set.inter_eq_left.mpr (TES.mem_over_iff.mp hτ i)
    rw [← h1, ← h2]
    exact hrel.2 i
  · exact hrel.1

theorem strictSyncProd_idem : IsIdempotentProd (Component.prod (strictSyncSig 𝔼)) := by
  rw [isIdempotentProd_iff]
  intro A
  apply Component.ext
  · simp
  · ext η
    simp only [Component.mem_prod_behavior_iff, strictSyncSig, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      have heq := eq_of_strictSyncRel_same_interface
        (A.behavior_subset hσ) (A.behavior_subset hτ) hrel
      simpa [heq] using hτ
    · intro hη
      exact ⟨η, hη, η, hη, ⟨rfl, fun _ => rfl⟩, (TES.union_self η).symm⟩

theorem strictSyncProd_contained_left {C D : Component 𝔼} (hE : C.interface = D.interface) :
    (Component.prod (strictSyncSig 𝔼) C D).Contained C := by
  apply Component.refines_imp_contained
  rw [Component.refines_iff]
  refine ⟨by simp [hE], ?_⟩
  intro η hη
  obtain ⟨σ, hσ, τ, hτ, hrel, rfl⟩ := Component.mem_prod_behavior_iff.mp hη
  have hτC : τ ∈ TES.over C.interface := hE ▸ D.behavior_subset hτ
  have hrel' : strictSyncRel C.interface C.interface σ τ := by simpa [strictSyncSig, hE] using hrel
  have heq := eq_of_strictSyncRel_same_interface (C.behavior_subset hσ) hτC hrel'
  simpa [strictSyncSig, heq] using hσ

/-- Concrete non-degenerate intended-domain witness jointly inhabiting every hypothesis of
Theorem 1 (`quotients_nonempty_finite_has_lowerBound`), with two distinct quotients `C ≠ D`
sharing nonempty interface `{a, b}` and a strictly smaller common lower bound `L ≠ C, L ≠ D`. -/
theorem theorem1_nonvacuous_witness {a b : 𝔼} (hab : a ≠ b) :
    ∃ A B C D : Component 𝔼,
      C ≠ D ∧
      C.interface = {a, b} ∧ D.interface = {a, b} ∧
      C ∈ rightQuotients (strictSyncSig 𝔼) A B ∧
      D ∈ rightQuotients (strictSyncSig 𝔼) A B ∧
      ∃ L ∈ rightQuotients (strictSyncSig 𝔼) A B,
        L.interface = {a, b} ∧ L.Contained C ∧ L.Contained D ∧ L ≠ C ∧ L ≠ D := by
  let σab : TES 𝔼 := TES.constNat {a, b}
  let σa : TES 𝔼 := TES.constNat {a}
  let σb : TES 𝔼 := TES.constNat {b}
  let σ0 : TES 𝔼 := TES.constNat ∅
  let A : Component 𝔼 := ⟨{a, b}, {σab}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  let B : Component 𝔼 := ⟨{a}, {σa}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  let C : Component 𝔼 := ⟨{a, b}, {σab, σb}, fun σ hσ => by
    rcases hσ with rfl | rfl
    · exact TES.constNat_mem_over Set.Subset.rfl
    · exact TES.constNat_mem_over (Set.singleton_subset_iff.mpr (Or.inr rfl))⟩
  let D : Component 𝔼 := ⟨{a, b}, {σab, σ0}, fun σ hσ => by
    rcases hσ with rfl | rfl
    · exact TES.constNat_mem_over Set.Subset.rfl
    · exact TES.constNat_mem_over (Set.empty_subset _)⟩
  have hBC : Component.prod (strictSyncSig 𝔼) B C = A := by
    apply Component.ext
    · ext x; simp [A, B, C]
    · ext η
      simp only [Component.mem_prod_behavior_iff, strictSyncSig, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
        rcases hσ with rfl
        rcases hτ with rfl | rfl
        · have hU : ({a} : Set 𝔼) ∪ {a, b} = {a, b} := by ext x; simp
          change σa.union σab ∈ ({σab} : Set (TES 𝔼))
          rw [Set.mem_singleton_iff]
          simpa [σa, σab, hU] using TES.constNat_union_constNat ({a} : Set 𝔼) {a, b}
        · exfalso
          have h0 := hrel.2 0
          have ha : a ∈ σb.obs 0 ∩ B.interface := by
            rw [← h0]
            exact ⟨by simp [σa], Or.inl rfl⟩
          have ha' : a ∈ ({b} : Set 𝔼) := by simpa [σb] using ha.1
          exact hab ha'
      · rintro rfl
        refine ⟨σa, rfl, σab, Or.inl rfl, ⟨TES.constNat_time_eq _ _, fun i => ?_⟩, ?_⟩
        · ext x; simp only [B, C, σa, σab, TES.constNat_obs, Set.mem_inter_iff,
            Set.mem_singleton_iff, Set.mem_insert_iff]; grind
        · have hU : ({a} : Set 𝔼) ∪ {a, b} = {a, b} := by ext x; simp
          simpa [σa, σab, hU] using (TES.constNat_union_constNat ({a} : Set 𝔼) {a, b}).symm
  have hBD : Component.prod (strictSyncSig 𝔼) B D = A := by
    apply Component.ext
    · ext x; simp [A, B, D]
    · ext η
      simp only [Component.mem_prod_behavior_iff, strictSyncSig, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
        rcases hσ with rfl
        rcases hτ with rfl | rfl
        · have hU : ({a} : Set 𝔼) ∪ {a, b} = {a, b} := by ext x; simp
          change σa.union σab ∈ ({σab} : Set (TES 𝔼))
          rw [Set.mem_singleton_iff]
          simpa [σa, σab, hU] using TES.constNat_union_constNat ({a} : Set 𝔼) {a, b}
        · exfalso
          have h0 := hrel.2 0
          have ha : a ∈ σ0.obs 0 ∩ B.interface := by
            rw [← h0]
            exact ⟨by simp [σa], Or.inl rfl⟩
          have ha' : a ∈ (∅ : Set 𝔼) := by simpa [σ0] using ha.1
          exact ha'
      · rintro rfl
        refine ⟨σa, rfl, σab, Or.inl rfl, ⟨TES.constNat_time_eq _ _, fun i => ?_⟩, ?_⟩
        · ext x; simp only [B, D, σa, σab, TES.constNat_obs, Set.mem_inter_iff,
            Set.mem_singleton_iff, Set.mem_insert_iff]; grind
        · have hU : ({a} : Set 𝔼) ∪ {a, b} = {a, b} := by ext x; simp
          simpa [σa, σab, hU] using (TES.constNat_union_constNat ({a} : Set 𝔼) {a, b}).symm
  have hσb_ne_σab : σb ≠ σab := by
    intro h
    have h0 := congrArg (fun x : TES 𝔼 => x.obs 0) h
    have ha : a ∈ ({b} : Set 𝔼) := by
      rw [← TES.constNat_obs {b} 0]
      change a ∈ σb.obs 0
      rw [h0, TES.constNat_obs]
      exact Or.inl rfl
    exact hab ha
  have hσ0_ne_σab : σ0 ≠ σab := by
    intro h
    have h0 := congrArg (fun x : TES 𝔼 => x.obs 0) h
    have ha : a ∈ (∅ : Set 𝔼) := by
      rw [← TES.constNat_obs (∅ : Set 𝔼) 0]
      change a ∈ σ0.obs 0
      rw [h0, TES.constNat_obs]
      exact Or.inl rfl
    exact ha
  have hσb_ne_σ0 : σb ≠ σ0 := by
    intro h
    have h0 := congrArg (fun x : TES 𝔼 => x.obs 0) h
    have hb : b ∈ (∅ : Set 𝔼) := by
      rw [← TES.constNat_obs (∅ : Set 𝔼) 0]
      change b ∈ σ0.obs 0
      rw [← h0, TES.constNat_obs]
      rfl
    exact hb
  have hCD : C ≠ D := by
    intro h
    have hmem : σb ∈ D.behavior := by
      have : σb ∈ C.behavior := Or.inr rfl
      rwa [h] at this
    rcases hmem with h1 | h2
    · exact hσb_ne_σab h1
    · exact hσb_ne_σ0 h2
  have hCD_prod : Component.prod (strictSyncSig 𝔼) C D = A := by
    apply Component.ext
    · ext x; simp [A, C, D]
    · ext η
      simp only [Component.mem_prod_behavior_iff, strictSyncSig, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
        have heq := eq_of_strictSyncRel_same_interface
          (C.behavior_subset hσ) (D.behavior_subset hτ) hrel
        subst heq
        rcases hσ with rfl | rfl
        · change σab.union σab ∈ ({σab} : Set (TES 𝔼))
          simp
        · exfalso
          rcases hτ with h1 | h2
          · exact hσb_ne_σab h1
          · exact hσb_ne_σ0 h2
      · rintro rfl
        exact ⟨σab, Or.inl rfl, σab, Or.inl rfl, ⟨rfl, fun _ => rfl⟩, (TES.union_self σab).symm⟩
  have hAC_ne : A ≠ C := by
    intro h
    have hmem : σb ∈ A.behavior := by
      have : σb ∈ C.behavior := Or.inr rfl
      rwa [← h] at this
    exact hσb_ne_σab hmem
  have hAD_ne : A ≠ D := by
    intro h
    have hmem : σ0 ∈ A.behavior := by
      have : σ0 ∈ D.behavior := Or.inr rfl
      rwa [← h] at this
    exact hσ0_ne_σab hmem
  refine ⟨A, B, C, D, hCD, rfl, rfl,
    mem_rightQuotients_iff.mpr hBC, mem_rightQuotients_iff.mpr hBD, A, ?_, rfl, ?_, ?_,
    hAC_ne, hAD_ne⟩
  · rw [← hCD_prod]
    exact mem_rightQuotients_iff.mpr (by
      calc
        Component.prod (strictSyncSig 𝔼) B (Component.prod (strictSyncSig 𝔼) C D)
          = Component.prod (strictSyncSig 𝔼) (Component.prod (strictSyncSig 𝔼) B B)
              (Component.prod (strictSyncSig 𝔼) C D) := by rw [strictSyncProd_idem.apply B]
        _ = Component.prod (strictSyncSig 𝔼) B
              (Component.prod (strictSyncSig 𝔼) B (Component.prod (strictSyncSig 𝔼) C D)) :=
              strictSyncProd_assoc.apply B B _
        _ = Component.prod (strictSyncSig 𝔼) B
              (Component.prod (strictSyncSig 𝔼) (Component.prod (strictSyncSig 𝔼) B C) D) := by
              rw [strictSyncProd_assoc.apply B C D]
        _ = Component.prod (strictSyncSig 𝔼) B
              (Component.prod (strictSyncSig 𝔼) D (Component.prod (strictSyncSig 𝔼) B C)) := by
              rw [strictSyncProd_comm.apply (Component.prod (strictSyncSig 𝔼) B C) D]
        _ = Component.prod (strictSyncSig 𝔼) (Component.prod (strictSyncSig 𝔼) B D)
              (Component.prod (strictSyncSig 𝔼) B C) :=
              (strictSyncProd_assoc.apply B D _).symm
        _ = Component.prod (strictSyncSig 𝔼) A A := by rw [hBC, hBD]
        _ = A := strictSyncProd_idem.apply A
        _ = Component.prod (strictSyncSig 𝔼) C D := hCD_prod.symm)
  · rw [← hCD_prod]
    exact strictSyncProd_contained_left rfl
  · rw [← hCD_prod, strictSyncProd_comm.apply C D]
    exact strictSyncProd_contained_left rfl

/-- Concrete non-degenerate intended-domain witness jointly inhabiting every hypothesis of
Theorem 2 (`coordinators_finite_has_upperBound`), with two distinct coordinators `C₁ ≠ C₂`
sharing nonempty interface `{a, b}` and a strictly larger union coordinator `U ≠ C₁, U ≠ C₂`. -/
theorem theorem2_nonvacuous_witness (a b : 𝔼) :
    ∃ A B C₁ C₂ : Component 𝔼,
      C₁ ≠ C₂ ∧
      C₁.interface = {a, b} ∧ C₂.interface = {a, b} ∧
      C₁ ∈ rightCoordinators (syncSig 𝔼) A B ∧
      C₂ ∈ rightCoordinators (syncSig 𝔼) A B ∧
      ∃ U, U ∈ rightCoordinators (syncSig 𝔼) A B ∧ U ∈ leftCoordinators (syncSig 𝔼) A B ∧
        U.interface = {a, b} ∧ C₁.Contained U ∧ C₂.Contained U ∧ U ≠ C₁ ∧ U ≠ C₂ := by
  let σ₁ : TES 𝔼 := TES.constNat {a, b}
  let σ₂ : TES 𝔼 := (TES.constNat {a, b}).deriv
  let A : Component 𝔼 := ⟨{a, b}, {σ₁, σ₂}, fun σ hσ => by
    rcases hσ with rfl | rfl
    · exact TES.constNat_mem_over Set.Subset.rfl
    · exact TES.deriv_mem_over (TES.constNat_mem_over Set.Subset.rfl)⟩
  let B : Component 𝔼 := A
  let C₁ : Component 𝔼 := ⟨{a, b}, {σ₁}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  let C₂ : Component 𝔼 := ⟨{a, b}, {σ₂}, fun σ hσ => by
    rcases hσ with rfl; exact TES.deriv_mem_over (TES.constNat_mem_over Set.Subset.rfl)⟩
  have hσ12 : σ₁ ≠ σ₂ := by
    intro h
    have h0 := congrArg (fun x : TES 𝔼 => (x.time 0 : ℝ)) h
    have hv1 : (σ₁.time 0 : ℝ) = 1 := by simp [σ₁, TES.constNat_time_val]
    have hv2 : (σ₂.time 0 : ℝ) = 2 := by
      simp [σ₂, TES.deriv_time, TES.constNat_time_val]
    linarith
  have hC1_ne0 : C₁ ≠ Component.zero 𝔼 := by
    intro h
    have hE := congrArg Component.interface h
    rw [Component.zero_interface] at hE
    have ha : a ∈ (∅ : Set 𝔼) := hE ▸ Or.inl rfl
    exact ha
  have hC2_ne0 : C₂ ≠ Component.zero 𝔼 := by
    intro h
    have hE := congrArg Component.interface h
    rw [Component.zero_interface] at hE
    have ha : a ∈ (∅ : Set 𝔼) := hE ▸ Or.inl rfl
    exact ha
  have hC12_ne : C₁ ≠ C₂ := by
    intro h
    have hmem : σ₁ ∈ C₂.behavior := h ▸ (rfl : σ₁ ∈ C₁.behavior)
    exact hσ12 hmem
  have hNoSilentA : NoSilentObs A := by
    rw [noSilentObs_iff]
    intro σ hσ i
    rcases hσ with rfl | rfl
    · exact ⟨a, by simp [σ₁]⟩
    · exact ⟨a, by simp [σ₂]⟩
  have hNoSilentC1 : NoSilentObs C₁ := by
    rw [noSilentObs_iff]
    intro σ hσ i
    rcases hσ with rfl
    exact ⟨a, by simp [σ₁]⟩
  have hNoSilentC2 : NoSilentObs C₂ := by
    rw [noSilentObs_iff]
    intro σ hσ i
    rcases hσ with rfl
    exact ⟨a, by simp [σ₂]⟩
  have hC1_coord : C₁ ∈ rightCoordinators (syncSig 𝔼) A B := by
    refine mem_rightCoordinators_iff.mpr ⟨hC1_ne0, ?_⟩
    rw [← syncProd_eq_prod, syncProd_comm.apply C₁ B]
    exact syncProd_refines_left_of_noSilentObs rfl hNoSilentA hNoSilentC1
  have hC2_coord : C₂ ∈ rightCoordinators (syncSig 𝔼) A B := by
    refine mem_rightCoordinators_iff.mpr ⟨hC2_ne0, ?_⟩
    rw [← syncProd_eq_prod, syncProd_comm.apply C₂ B]
    exact syncProd_refines_left_of_noSilentObs rfl hNoSilentA hNoSilentC2
  have h𝒞_ne : ({C₁, C₂} : Set (Component 𝔼)).Nonempty := ⟨C₁, Or.inl rfl⟩
  have hU := rightCoordinators_nonempty_has_upperBound (syncSig 𝔼) h𝒞_ne (E := {a, b})
    (fun C hC => by
      rcases hC with rfl | rfl
      · exact ⟨rfl, hC1_coord⟩
      · exact ⟨rfl, hC2_coord⟩)
  let U := Component.sUnion ({C₁, C₂} : Set (Component 𝔼))
  have hUl : U ∈ leftCoordinators (syncSig 𝔼) A B := by
    have hcomm : IsCommutativeProd (Component.prod (syncSig 𝔼)) :=
      isCommutativeProd_iff.mpr fun X Y => by
        simpa only [← syncProd_eq_prod] using syncProd_comm.apply X Y
    exact (rightCoordinators_eq_leftCoordinators hcomm A B) ▸ hU.1
  have hU_ne1 : U ≠ C₁ := by
    intro h
    have hC2U : C₂.Refines U := Component.refines_sUnion (𝒞 := ({C₁, C₂} : Set (Component 𝔼)))
      (Or.inr rfl)
    have hmem : σ₂ ∈ C₁.behavior := by
      have : σ₂ ∈ U.behavior := (Component.refines_iff.mp hC2U).2 rfl
      rwa [h] at this
    exact hσ12.symm hmem
  have hU_ne2 : U ≠ C₂ := by
    intro h
    have hC1U : C₁.Refines U := Component.refines_sUnion (𝒞 := ({C₁, C₂} : Set (Component 𝔼)))
      (Or.inl rfl)
    have hmem : σ₁ ∈ C₂.behavior := by
      have : σ₁ ∈ U.behavior := (Component.refines_iff.mp hC1U).2 rfl
      rwa [h] at this
    exact hσ12 hmem
  exact ⟨A, B, C₁, C₂, hC12_ne, rfl, rfl, hC1_coord, hC2_coord, U, hU.1, hUl, hU.2.1,
    (hU.2.2 C₁ (Or.inl rfl)).2, (hU.2.2 C₂ (Or.inr rfl)).2, hU_ne1, hU_ne2⟩

end Papers.arxiv_2207_01048
