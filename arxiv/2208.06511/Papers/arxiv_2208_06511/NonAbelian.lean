module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "An elementary result on
   infinite and finite direct sums of modules", arXiv:2208.06511,
   https://arxiv.org/abs/2208.06511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.RestrictedProduct

import Mathlib.Data.Fintype.Perm

/-!
# Direct-Product Decompositions of Not-Necessarily-Abelian Groups

This module formalizes the non-abelian group analogue of Bergman's finite-summand reduction theorem
for direct-sum decompositions of modules (Section 3.5 of Bergman's note, ).
Although the subgroup lattice `Subgroup G` of a non-abelian group `G` is not modular in general,
internal direct products—characterized by elementwise commutation, trivial intersection, and join
generation—satisfy the restricted modular law needed for Bergman's four-term decomposition and
finite-factor reduction theorem without any commutativity hypothesis on `G` or its factors.

## Main declarations

- `Papers.arxiv_2208_06511.IsDirectProduct`, `Papers.arxiv_2208_06511.isDirectProduct_def`,
  `Papers.arxiv_2208_06511.isDirectProduct_iff`, `Papers.arxiv_2208_06511.IsDirectProduct.symm`,
  `Papers.arxiv_2208_06511.IsDirectProduct.mulEquiv`: internal direct-product decomposition
  predicate $P = S \times T$ for subgroups of an arbitrary group, with symmetry and canonical
  multiplicative isomorphism `S × T ≃* P`.
- `Papers.arxiv_2208_06511.isDirectProduct_inf_of_le`: restricted modular decomposition
  $P = S \times (T \cap P)$ for any subgroup $P$ with $S \le P \le S \sqcup T$ where $S$ and $T$
  commute elementwise and are disjoint.
- `Papers.arxiv_2208_06511.fourTerm_directProduct_decomp`: four-term direct-product decomposition
  yielding $B = A \times (X \cap B)$ and $X = (X \cap B) \times (X \cap (A \sqcup V))$ from a
  chain $A \le B \le A \sqcup X \le B \sqcup V$ of internal direct products.
- `Papers.arxiv_2208_06511.exists_finset_directFactor_of_fg`: internal restricted direct-product
  reduction theorem for arbitrary (not-necessarily-abelian) groups when $A$, $B$, and each $D_j$
  are finitely generated.
- `Papers.arxiv_2208_06511.IsDirectProduct.restrictedMulEquivProd`: internal recognition
  equivalence $(A \times \prod'_{i \in I} C_i) \simeq G$ for an internal direct product of $A$
  with a pairwise-commuting, supremum-independent family $C$.
- `Papers.arxiv_2208_06511.exists_finset_directFactor_mulEquiv_of_fg`: external restricted
  direct-product corollary for universe-polymorphic (not-necessarily-abelian) groups.
- `Papers.arxiv_2208_06511.isDirectProduct_perm_fin_three_prod`,
  `Papers.arxiv_2208_06511.not_isDirectProduct_perm_fin_three_zpowers`,
  `Papers.arxiv_2208_06511.exists_finset_directFactor_mulEquiv_perm_fin_three`: non-abelian
  `[Nontrivial]` positive and negative witnesses built on `Equiv.Perm (Fin 3)`.

## Source correspondence

- `main.tex`:
  -  (Section 3.5): non-abelian group realization across this entire module.
  -  (non-abelian group analogue):
    `Papers.arxiv_2208_06511.isDirectProduct_inf_of_le`.
  -  (non-abelian group analogue):
    `Papers.arxiv_2208_06511.fourTerm_directProduct_decomp`.
  -  (non-abelian group analogue):
    `Papers.arxiv_2208_06511.exists_finset_directFactor_of_fg`.
  - ,  (non-abelian group analogue):
    `Papers.arxiv_2208_06511.IsDirectProduct.restrictedMulEquivProd`,
    `Papers.arxiv_2208_06511.exists_finset_directFactor_mulEquiv_of_fg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_06511

open PaperLib
open scoped RestrictedProduct

/-! ### Internal direct products of subgroups -/

section IsDirectProduct

variable {G : Type*} [Group G]

/-- An internal direct-product decomposition $P = S \times T$ of a subgroup $P \le G$: every
element of $S$ commutes with every element of $T$, $S$ and $T$ have trivial intersection, and
$S \sqcup T = P$. -/
def IsDirectProduct (S T P : Subgroup G) : Prop :=
  (∀ s ∈ S, ∀ t ∈ T, Commute s t) ∧ Disjoint S T ∧ S ⊔ T = P

/-- Definitional equation for `IsDirectProduct`. -/
theorem isDirectProduct_def (S T P : Subgroup G) :
    IsDirectProduct S T P ↔ (∀ s ∈ S, ∀ t ∈ T, Commute s t) ∧ Disjoint S T ∧ S ⊔ T = P :=
  Iff.rfl

/-- Characterization of `IsDirectProduct` by elementwise commutation, disjointness, and
supremum equality. -/
@[simp, grind =]
theorem isDirectProduct_iff {S T P : Subgroup G} :
    IsDirectProduct S T P ↔ (∀ s ∈ S, ∀ t ∈ T, Commute s t) ∧ Disjoint S T ∧ S ⊔ T = P :=
  Iff.rfl

/-- Symmetry of internal direct-product decompositions: $P = S \times T$ implies $P = T \times S$.
-/
theorem IsDirectProduct.symm {S T P : Subgroup G} (h : IsDirectProduct S T P) :
    IsDirectProduct T S P :=
  ⟨fun t ht s hs ↦ (h.1 s hs t ht).symm, h.2.1.symm, sup_comm S T ▸ h.2.2⟩

/-- If every element of $S$ commutes with every element of $T$, then every element of $S \sqcup T$
factors as a product $s \cdot t$ with $s \in S$ and $t \in T$. -/
theorem mem_sup_iff_exists_mul_of_commute {S T : Subgroup G}
    (hcomm : ∀ s ∈ S, ∀ t ∈ T, Commute s t) {x : G} :
    x ∈ S ⊔ T ↔ ∃ s ∈ S, ∃ t ∈ T, s * t = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let K : Subgroup G :=
      { carrier := {y : G | ∃ s ∈ S, ∃ t ∈ T, s * t = y}
        one_mem' := ⟨1, one_mem S, 1, one_mem T, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ ⟨s₂, hs₂, t₂, ht₂, rfl⟩
          refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, t₁ * t₂, mul_mem ht₁ ht₂, ?_⟩
          calc (s₁ * s₂) * (t₁ * t₂) = s₁ * (s₂ * t₁) * t₂ := by simp only [mul_assoc]
            _ = s₁ * (t₁ * s₂) * t₂ := by rw [(hcomm s₂ hs₂ t₁ ht₁).eq]
            _ = (s₁ * t₁) * (s₂ * t₂) := by simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨s, hs, t, ht, rfl⟩
          refine ⟨s⁻¹, inv_mem hs, t⁻¹, inv_mem ht, ?_⟩
          rw [mul_inv_rev, (hcomm s hs t ht).inv_inv.eq] }
    have hle : S ⊔ T ≤ K :=
      sup_le (fun s hs ↦ ⟨s, hs, 1, one_mem T, mul_one s⟩)
        (fun t ht ↦ ⟨1, one_mem S, t, ht, one_mul t⟩)
    exact hle hx
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right ht)

/-- Canonical multiplication isomorphism `S × T ≃* P` associated to an internal direct-product
decomposition `IsDirectProduct S T P`. -/
noncomputable def IsDirectProduct.mulEquiv {S T P : Subgroup G} (h : IsDirectProduct S T P) :
    S × T ≃* P := by
  let f : S × T →* P :=
    { toFun := fun p ↦ ⟨(p.1 : G) * (p.2 : G), h.2.2 ▸ mul_mem (Subgroup.mem_sup_left p.1.2)
        (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p q ↦ Subtype.ext <| by
        change ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
          ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
        calc ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G))
            = (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by simp only [mul_assoc]
          _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by
              rw [(h.1 q.1 q.1.2 p.2 p.2.2).eq]
          _ = ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G)) := by simp only [mul_assoc] }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨t₂, ht₂⟩⟩ heq
    have hval : s₁ * t₁ = s₂ * t₂ := congrArg Subtype.val heq
    have heq' : s₂⁻¹ * s₁ = t₂ * t₁⁻¹ := by
      calc s₂⁻¹ * s₁ = s₂⁻¹ * (s₁ * t₁) * t₁⁻¹ := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
        _ = s₂⁻¹ * (s₂ * t₂) * t₁⁻¹ := by rw [hval]
        _ = t₂ * t₁⁻¹ := by simp only [inv_mul_cancel_left]
    have hmemS : s₂⁻¹ * s₁ ∈ S := mul_mem (inv_mem hs₂) hs₁
    have hmemT : s₂⁻¹ * s₁ ∈ T := heq' ▸ mul_mem ht₂ (inv_mem ht₁)
    have h1 : s₂⁻¹ * s₁ = 1 := Subgroup.disjoint_def.mp h.2.1 hmemS hmemT
    have hs : s₁ = s₂ := by
      calc s₁ = s₂ * (s₂⁻¹ * s₁) := (mul_inv_cancel_left s₂ s₁).symm
        _ = s₂ * 1 := by rw [h1]
        _ = s₂ := mul_one s₂
    have ht : t₁ = t₂ := by
      have ht1 : t₂ * t₁⁻¹ = 1 := heq'.symm.trans h1
      calc t₁ = (t₂ * t₁⁻¹)⁻¹ * t₂ := by simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right]
        _ = 1⁻¹ * t₂ := by rw [ht1]
        _ = t₂ := by simp
    exact Prod.ext (Subtype.ext hs) (Subtype.ext ht)
  · rintro ⟨x, hx⟩
    have hx' : x ∈ S ⊔ T := h.2.2.symm ▸ hx
    obtain ⟨s, hs, t, ht, rfl⟩ := (mem_sup_iff_exists_mul_of_commute h.1).mp hx'
    exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), rfl⟩

/-- Applying `IsDirectProduct.mulEquiv` multiplies the two coerced components in $G$. -/
@[simp, grind =]
theorem IsDirectProduct.mulEquiv_apply {S T P : Subgroup G} (h : IsDirectProduct S T P)
    (p : S × T) :
    ((h.mulEquiv p : P) : G) = (p.1 : G) * (p.2 : G) := by
  rfl

/-- Transport of an internal direct-product decomposition along a group isomorphism `e : G ≃* H`.
-/
theorem IsDirectProduct.map {H : Type*} [Group H] (e : G ≃* H) {S T P : Subgroup G}
    (h : IsDirectProduct S T P) :
    IsDirectProduct (S.map e.toMonoidHom) (T.map e.toMonoidHom) (P.map e.toMonoidHom) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (h.1 s hs t ht).map e.toMonoidHom
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hst' : s = t := e.injective hst.symm
    have hs1 : s = 1 := Subgroup.disjoint_def.mp h.2.1 hs (hst' ▸ ht)
    simp [hs1]
  · rw [← Subgroup.map_sup, h.2.2]

end IsDirectProduct

/-! ### Non-abelian restricted modular law and four-term decomposition -/

section FourTerm

variable {G : Type*} [Group G]

/-- Non-abelian restricted modular decomposition: if $S$ and $T$ commute elementwise and are
disjoint, and $P$ is a subgroup with $S \le P \le S \sqcup T$, then $P = S \times (T \cap P)$ is
an internal direct product. -/
theorem isDirectProduct_inf_of_le {S T P : Subgroup G}
    (hcomm : ∀ s ∈ S, ∀ t ∈ T, Commute s t) (hdisj : Disjoint S T)
    (hSP : S ≤ P) (hPST : P ≤ S ⊔ T) :
    IsDirectProduct S (T ⊓ P) P := by
  refine ⟨fun s hs t ht ↦ hcomm s hs t ht.1, hdisj.mono_right inf_le_left, ?_⟩
  apply le_antisymm
  · exact sup_le hSP inf_le_right
  · intro p hp
    obtain ⟨s, hs, t, ht, rfl⟩ := (mem_sup_iff_exists_mul_of_commute hcomm).mp (hPST hp)
    have htP : t ∈ P := by
      have hst : s⁻¹ * (s * t) ∈ P := mul_mem (inv_mem (hSP hs)) hp
      simpa only [inv_mul_cancel_left] using hst
    exact mul_mem (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right ⟨ht, htP⟩)

/-- Non-abelian four-term direct-product decomposition: given subgroups $A \le B \le A \sqcup X
\le B \sqcup V$ where $(A, X)$ and $(B, V)$ each commute elementwise and are disjoint, one obtains
internal direct-product decompositions $B = A \times (X \cap B)$ and
$X = (X \cap B) \times (X \cap (A \sqcup V))$. -/
theorem fourTerm_directProduct_decomp {A B X V : Subgroup G}
    (hBV_comm : ∀ b ∈ B, ∀ v ∈ V, Commute b v) (hBV_disj : Disjoint B V)
    (hAX_comm : ∀ a ∈ A, ∀ x ∈ X, Commute a x) (hAX_disj : Disjoint A X)
    (hAB : A ≤ B) (hBAX : B ≤ A ⊔ X) (hAXBV : A ⊔ X ≤ B ⊔ V) :
    IsDirectProduct A (X ⊓ B) B ∧ IsDirectProduct (X ⊓ B) (X ⊓ (A ⊔ V)) X := by
  have hB : IsDirectProduct A (X ⊓ B) B :=
    isDirectProduct_inf_of_le hAX_comm hAX_disj hAB hBAX
  have hAX : IsDirectProduct B (V ⊓ (A ⊔ X)) (A ⊔ X) :=
    isDirectProduct_inf_of_le hBV_comm hBV_disj hBAX hAXBV
  have hXB_comm_T : ∀ s ∈ X ⊓ B, ∀ t ∈ A ⊔ (V ⊓ (A ⊔ X)), Commute s t :=
    Subgroup.commute_sup_right
      (fun s hs a ha ↦ (hAX_comm a ha s hs.1).symm)
      (fun s hs v hv ↦ hBV_comm s hs.2 v hv.1)
  have hA_comm_VAX : ∀ a ∈ A, ∀ v ∈ V ⊓ (A ⊔ X), Commute a v :=
    fun a ha v hv ↦ hBV_comm a (hAB ha) v hv.1
  have hXB_disj_T : Disjoint (X ⊓ B) (A ⊔ (V ⊓ (A ⊔ X))) := by
    rw [Subgroup.disjoint_def]
    intro z hzXB hzT
    obtain ⟨a, ha, v, hv, rfl⟩ := (mem_sup_iff_exists_mul_of_commute hA_comm_VAX).mp hzT
    have hvB : v ∈ B := by
      have hav : a⁻¹ * (a * v) ∈ B := mul_mem (inv_mem (hAB ha)) hzXB.2
      simpa only [inv_mul_cancel_left] using hav
    have hv1 : v = 1 := Subgroup.disjoint_def.mp hBV_disj hvB hv.1
    rw [hv1, mul_one] at hzXB ⊢
    exact Subgroup.disjoint_def.mp hAX_disj ha hzXB.1
  have hX_le : X ≤ (X ⊓ B) ⊔ (A ⊔ (V ⊓ (A ⊔ X))) := by
    have hsup : (X ⊓ B) ⊔ (A ⊔ (V ⊓ (A ⊔ X))) = A ⊔ X := by
      calc (X ⊓ B) ⊔ (A ⊔ (V ⊓ (A ⊔ X)))
          = (A ⊔ (X ⊓ B)) ⊔ (V ⊓ (A ⊔ X)) := by rw [← sup_assoc, sup_comm (X ⊓ B) A]
        _ = B ⊔ (V ⊓ (A ⊔ X)) := by rw [hB.2.2]
        _ = A ⊔ X := hAX.2.2
    rw [hsup]
    exact le_sup_right
  have hX_pre : IsDirectProduct (X ⊓ B) ((A ⊔ (V ⊓ (A ⊔ X))) ⊓ X) X :=
    isDirectProduct_inf_of_le hXB_comm_T hXB_disj_T inf_le_left hX_le
  have hinf_eq : (A ⊔ (V ⊓ (A ⊔ X))) ⊓ X = X ⊓ (A ⊔ V) := by
    apply le_antisymm
    · rw [inf_comm]
      exact inf_le_inf_left X (sup_le_sup_left inf_le_left A)
    · intro x ⟨hxX, hxAV⟩
      have hA_comm_V : ∀ a ∈ A, ∀ v ∈ V, Commute a v := fun a ha v hv ↦ hBV_comm a (hAB ha) v hv
      obtain ⟨a, ha, v, hv, rfl⟩ := (mem_sup_iff_exists_mul_of_commute hA_comm_V).mp hxAV
      have hvAX : v ∈ A ⊔ X := by
        have hav : a⁻¹ * (a * v) ∈ A ⊔ X :=
          mul_mem (inv_mem (Subgroup.mem_sup_left ha)) (Subgroup.mem_sup_right hxX)
        simpa only [inv_mul_cancel_left] using hav
      exact ⟨mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right ⟨hv, hvAX⟩), hxX⟩
  exact ⟨hB, hinf_eq ▸ hX_pre⟩

end FourTerm

/-! ### Internal restricted direct-product reduction theorem -/

section InternalMain

variable {G : Type*} [Group G]

/-- Splitting a pairwise-commuting, supremum-independent indexed family of subgroups along a finite
subset $J_0$: the sub-join over $J_0$ and the complementary sub-join over $j \notin J_0$ are
disjoint. -/
private theorem disjoint_biSup_finset_compl {J : Type*} {D : J → Subgroup G}
    (hD_comm : Pairwise fun j₁ j₂ ↦ ∀ x ∈ D j₁, ∀ y ∈ D j₂, Commute x y)
    (hD_ind : iSupIndep D) (J₀ : Finset J) :
    Disjoint (⨆ j ∈ J₀, D j) (⨆ (j) (_ : j ∉ J₀), D j) := by
  classical
  induction J₀ using Finset.induction_on with
  | empty =>
    simp
  | @insert j₀ s hj₀ ih =>
    rw [Subgroup.disjoint_def]
    intro z hzL hzR
    have hL_eq : (⨆ j ∈ insert j₀ s, D j) = D j₀ ⊔ ⨆ j ∈ s, D j := by
      apply le_antisymm
      · refine iSup₂_le fun j hj ↦ ?_
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun k (_ : k ∈ s) ↦ D k) j hjs) le_sup_right
      · exact sup_le (le_iSup₂ (f := fun k (_ : k ∈ insert j₀ s) ↦ D k) j₀
            (Finset.mem_insert_self j₀ s))
          (iSup₂_le fun j hjs ↦ le_iSup₂ (f := fun k (_ : k ∈ insert j₀ s) ↦ D k) j
            (Finset.mem_insert_of_mem hjs))
    rw [hL_eq] at hzL
    have hj0_comm : ∀ x ∈ D j₀, ∀ y ∈ ⨆ j ∈ s, D j, Commute x y :=
      Subgroup.commute_biSup_right fun j hj ↦ hD_comm (fun h ↦ hj₀ (h ▸ hj))
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_exists_mul_of_commute hj0_comm).mp hzL
    have hR_le_ne : (⨆ (j) (_ : j ∉ insert j₀ s), D j) ≤ ⨆ (j) (_ : j ≠ j₀), D j :=
      iSup₂_le fun j hj ↦ le_iSup₂ (f := fun k (_ : k ≠ j₀) ↦ D k) j (fun h ↦
        hj (h ▸ Finset.mem_insert_self j₀ s))
    have hb_ne : b ∈ ⨆ (j) (_ : j ≠ j₀), D j :=
      (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun k (_ : k ≠ j₀) ↦ D k) j (fun h ↦ hj₀ (h ▸ hj))) hb
    have ha_ne : a ∈ ⨆ (j) (_ : j ≠ j₀), D j := by
      have hab : (a * b) * b⁻¹ ∈ ⨆ (j) (_ : j ≠ j₀), D j :=
        mul_mem (hR_le_ne hzR) (inv_mem hb_ne)
      simpa only [mul_inv_cancel_right] using hab
    have ha1 : a = 1 := Subgroup.disjoint_def.mp (hD_ind j₀) ha ha_ne
    rw [ha1, one_mul] at hzR ⊢
    have hR_le_s : (⨆ (j) (_ : j ∉ insert j₀ s), D j) ≤ ⨆ (j) (_ : j ∉ s), D j :=
      iSup₂_le fun j hj ↦
        le_iSup₂ (f := fun k (_ : k ∉ s) ↦ D k) j (fun h ↦ hj (Finset.mem_insert_of_mem h))
    exact Subgroup.disjoint_def.mp ih hb (hR_le_s hzR)

/-- Joining a subgroup $B$ that commutes elementwise with and is disjoint from $\bigsqcup_j D_j$
with the finite sub-join $\bigsqcup_{j \in J_0} D_j$ leaves the complementary sub-join
$\bigsqcup_{j \notin J_0} D_j$ disjoint from $B \sqcup \bigsqcup_{j \in J_0} D_j$. -/
private theorem disjoint_sup_biSup_compl {J : Type*} {B : Subgroup G} {D : J → Subgroup G}
    (hBD : IsDirectProduct B (⨆ j, D j) ⊤)
    (hD_comm : Pairwise fun j₁ j₂ ↦ ∀ x ∈ D j₁, ∀ y ∈ D j₂, Commute x y)
    (hD_ind : iSupIndep D) (J₀ : Finset J) :
    Disjoint (B ⊔ ⨆ j ∈ J₀, D j) (⨆ (j) (_ : j ∉ J₀), D j) := by
  rw [Subgroup.disjoint_def]
  intro z hzL hzR
  have hB_comm_J0 : ∀ b ∈ B, ∀ d ∈ ⨆ j ∈ J₀, D j, Commute b d :=
    Subgroup.commute_biSup_right fun j _ b hb d hd ↦ hBD.1 b hb d (Subgroup.mem_iSup_of_mem j hd)
  obtain ⟨b, hb, d, hd, rfl⟩ := (mem_sup_iff_exists_mul_of_commute hB_comm_J0).mp hzL
  have hR_le : (⨆ (j) (_ : j ∉ J₀), D j) ≤ ⨆ j, D j :=
    iSup₂_le fun j _ ↦ le_iSup D j
  have hL_le : (⨆ j ∈ J₀, D j) ≤ ⨆ j, D j :=
    iSup₂_le fun j _ ↦ le_iSup D j
  have hbD : b ∈ ⨆ j, D j := by
    have hbd : (b * d) * d⁻¹ ∈ ⨆ j, D j := mul_mem (hR_le hzR) (inv_mem (hL_le hd))
    simpa only [mul_inv_cancel_right] using hbd
  have hb1 : b = 1 := Subgroup.disjoint_def.mp hBD.2.1 hb hbD
  rw [hb1, one_mul] at hzR ⊢
  exact Subgroup.disjoint_def.mp (disjoint_biSup_finset_compl hD_comm hD_ind J₀) hd hzR

/-- Non-abelian internal finite-factor reduction theorem: given a (not-necessarily-abelian) group
$G$ with an internal direct-product decomposition $G = A \times \bigsqcup_{i \in I} C_i$ and an
internal restricted direct-product decomposition $G = B \times \prod'_{j \in J} D_j$ (where the
$D_j$ are pairwise commuting and supremum-independent), if $A$, $B$, and each $D_j$ are finitely
generated, then there exist finite subsets $I_0 \subseteq I$ and $J_0 \subseteq J$ and subgroups
$Y, Z \le G$ such that $\bigsqcup_{i \in I_0} C_i = Y \times Z$ and
$B \sqcup \bigsqcup_{j \in J_0} D_j = A \times Y$ as internal direct products. -/
theorem exists_finset_directFactor_of_fg {I J : Type*}
    {A B : Subgroup G} {C : I → Subgroup G} {D : J → Subgroup G}
    (hAC : IsDirectProduct A (⨆ i, C i) ⊤)
    (hBD : IsDirectProduct B (⨆ j, D j) ⊤)
    (hD_comm : Pairwise fun j₁ j₂ ↦ ∀ x ∈ D j₁, ∀ y ∈ D j₂, Commute x y)
    (hD_ind : iSupIndep D)
    (hA_fg : A.FG) (hB_fg : B.FG) (hD_fg : ∀ j, (D j).FG) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Subgroup G),
      IsDirectProduct Y Z (⨆ i ∈ I₀, C i) ∧
        IsDirectProduct A Y (B ⊔ ⨆ j ∈ J₀, D j) := by
  classical
  have hD_top : ⨆ j : Option J, Option.elim j B D = ⊤ := by
    rw [iSup_option]
    exact hBD.2.2
  have hA_le_top : A ≤ ⨆ j : Option J, Option.elim j B D := hD_top ▸ le_top
  obtain ⟨sJ, hsJ⟩ := Subgroup.exists_finset_le_biSup_of_fg (fun j : Option J ↦ Option.elim j B D)
    hA_fg hA_le_top
  let J₀ : Finset J := sJ.biUnion fun o ↦ Option.elim o ∅ ({·})
  have hA_le_B' : A ≤ B ⊔ ⨆ j ∈ J₀, D j := by
    refine hsJ.trans (iSup₂_le fun o ho ↦ ?_)
    cases o with
    | none => exact le_sup_left
    | some j =>
      refine le_trans ?_ le_sup_right
      exact le_iSup₂ (f := fun k (_ : k ∈ J₀) ↦ D k) j
        (Finset.mem_biUnion.mpr ⟨some j, ho, Finset.mem_singleton_self j⟩)
  have hB'_fg : (B ⊔ ⨆ j ∈ J₀, D j).FG :=
    hB_fg.sup (Subgroup.FG.biSup_finset J₀ D fun j _ ↦ hD_fg j)
  have hC_top : ⨆ i : Option I, Option.elim i A C = ⊤ := by
    rw [iSup_option]
    exact hAC.2.2
  have hB'_le_top : B ⊔ ⨆ j ∈ J₀, D j ≤ ⨆ i : Option I, Option.elim i A C := hC_top ▸ le_top
  obtain ⟨sI, hsI⟩ := Subgroup.exists_finset_le_biSup_of_fg (fun i : Option I ↦ Option.elim i A C)
    hB'_fg hB'_le_top
  let I₀ : Finset I := sI.biUnion fun o ↦ Option.elim o ∅ ({·})
  have hB'_le_AX : B ⊔ ⨆ j ∈ J₀, D j ≤ A ⊔ ⨆ i ∈ I₀, C i := by
    refine hsI.trans (iSup₂_le fun o ho ↦ ?_)
    cases o with
    | none => exact le_sup_left
    | some i =>
      refine le_trans ?_ le_sup_right
      exact le_iSup₂ (f := fun k (_ : k ∈ I₀) ↦ C k) i
        (Finset.mem_biUnion.mpr ⟨some i, ho, Finset.mem_singleton_self i⟩)
  let B' : Subgroup G := B ⊔ ⨆ j ∈ J₀, D j
  let X : Subgroup G := ⨆ i ∈ I₀, C i
  let V : Subgroup G := ⨆ (j) (_ : j ∉ J₀), D j
  have hB'V_comm : ∀ b ∈ B', ∀ v ∈ V, Commute b v :=
    Subgroup.commute_sup_left
      (Subgroup.commute_biSup_right fun j _ b hb v hv ↦
        hBD.1 b hb v (Subgroup.mem_iSup_of_mem j hv))
      (Subgroup.commute_biSup_left fun j₁ hj₁ ↦
        Subgroup.commute_biSup_right fun j₂ hj₂ ↦
          hD_comm (fun h ↦ hj₂ (h ▸ hj₁)))
  have hB'V_disj : Disjoint B' V := disjoint_sup_biSup_compl hBD hD_comm hD_ind J₀
  have hAX_comm : ∀ a ∈ A, ∀ x ∈ X, Commute a x :=
    Subgroup.commute_biSup_right fun i _ a ha x hx ↦
      hAC.1 a ha x (Subgroup.mem_iSup_of_mem i hx)
  have hAX_disj : Disjoint A X :=
    hAC.2.1.mono_right (iSup₂_le fun i _ ↦ le_iSup C i)
  have hB'V_top : B' ⊔ V = ⊤ := by
    have hD_split : (⨆ j ∈ J₀, D j) ⊔ V = ⨆ j, D j := by
      apply le_antisymm
      · exact sup_le (iSup₂_le fun j _ ↦ le_iSup D j) (iSup₂_le fun j _ ↦ le_iSup D j)
      · refine iSup_le fun j ↦ ?_
        by_cases hj : j ∈ J₀
        · exact le_trans (le_iSup₂ (f := fun k (_ : k ∈ J₀) ↦ D k) j hj) le_sup_left
        · exact le_trans (le_iSup₂ (f := fun k (_ : k ∉ J₀) ↦ D k) j hj) le_sup_right
    calc B' ⊔ V = B ⊔ ((⨆ j ∈ J₀, D j) ⊔ V) := sup_assoc B _ V
      _ = B ⊔ ⨆ j, D j := by rw [hD_split]
      _ = ⊤ := hBD.2.2
  have hAX_le_B'V : A ⊔ X ≤ B' ⊔ V := hB'V_top ▸ le_top
  obtain ⟨hAY, hX_decomp⟩ := fourTerm_directProduct_decomp hB'V_comm hB'V_disj hAX_comm hAX_disj
    hA_le_B' hB'_le_AX hAX_le_B'V
  exact ⟨I₀, J₀, X ⊓ B', X ⊓ (A ⊔ V), hX_decomp, hAY⟩

/-- Internal recognition bridge for an internal direct product $G = A \times \prod'_{i \in I} C_i$:
if $A$ and $\bigsqcup_i C_i$ form an internal direct product equal to $\top$, and the subgroups
$C_i$ are pairwise commuting and supremum-independent, then
$A \times \prod'_{i \in I} C_i \simeq G$. -/
noncomputable def IsDirectProduct.restrictedMulEquivProd {I : Type*}
    {A : Subgroup G} {C : I → Subgroup G}
    (hAC : IsDirectProduct A (⨆ i, C i) ⊤)
    (hC_comm : Pairwise fun i₁ i₂ ↦ ∀ x ∈ C i₁, ∀ y ∈ C i₂, Commute x y)
    (hC_ind : iSupIndep C) :
    (A × Πʳ i, [C i, (⊥ : Subgroup (C i))]) ≃* G := by
  let eC : (Πʳ i, [C i, (⊥ : Subgroup (C i))]) ≃* (⨆ i, C i : Subgroup G) :=
    (MulEquiv.ofBijective
      ((Subgroup.coeRestrictedHom hC_comm).codRestrict (⨆ i, C i) fun x ↦ by
        rw [← Subgroup.coeRestrictedHom_range (hcomm := hC_comm)]
        exact ⟨x, rfl⟩)
      ⟨fun x y hxy ↦
          Subgroup.injective_coeRestrictedHom_of_iSupIndep hC_ind (congrArg Subtype.val hxy),
        fun ⟨g, hg⟩ ↦ by
          rw [← Subgroup.coeRestrictedHom_range (hcomm := hC_comm)] at hg
          obtain ⟨x, rfl⟩ := hg
          exact ⟨x, rfl⟩⟩)
  exact ((MulEquiv.refl A).prodCongr eC).trans (hAC.mulEquiv.trans Subgroup.topEquiv)

/-- Applying `IsDirectProduct.restrictedMulEquivProd` multiplies the coerced first component with
`Subgroup.coeRestrictedHom` of the second component. -/
@[simp, grind =]
theorem IsDirectProduct.restrictedMulEquivProd_apply {I : Type*}
    {A : Subgroup G} {C : I → Subgroup G}
    (hAC : IsDirectProduct A (⨆ i, C i) ⊤)
    (hC_comm : Pairwise fun i₁ i₂ ↦ ∀ x ∈ C i₁, ∀ y ∈ C i₂, Commute x y)
    (hC_ind : iSupIndep C) (p : A × Πʳ i, [C i, (⊥ : Subgroup (C i))]) :
    hAC.restrictedMulEquivProd hC_comm hC_ind p =
      (p.1 : G) * Subgroup.coeRestrictedHom hC_comm p.2 := by
  rfl

end InternalMain

/-! ### External restricted direct-product corollary -/

section ExternalMain

/-- Embedding the restricted direct product `Πʳ i, [G i, ⊥]` into the second factor of
`A × Πʳ i, [G i, ⊥]`, giving an internal direct-product decomposition of the ambient product. -/
private theorem isDirectProduct_prod_summand {A : Type*} [Group A]
    {I : Type*} [DecidableEq I] (C : I → Type*) [∀ i, Group (C i)] :
    let G := A × Πʳ i, [C i, (⊥ : Subgroup (C i))]
    let inlA : Subgroup G := (MonoidHom.inl A (Πʳ i, [C i, (⊥ : Subgroup (C i))])).range
    let inrC : I → Subgroup G := fun i ↦
      (RestrictedProduct.summand C i).map (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))]))
    IsDirectProduct inlA (⨆ i, inrC i) ⊤ ∧
      (Pairwise fun i₁ i₂ ↦ ∀ x ∈ inrC i₁, ∀ y ∈ inrC i₂, Commute x y) ∧
      iSupIndep inrC := by
  intro G inlA inrC
  have hiSup : ⨆ i, inrC i =
      (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])).range := by
    calc ⨆ i, inrC i
        = (⨆ i, RestrictedProduct.summand C i).map
            (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])) :=
          (Subgroup.map_iSup _ _).symm
      _ = (⊤ : Subgroup _).map (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])) := by
          rw [RestrictedProduct.iSup_summand_eq_top]
      _ = (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])).range :=
          (MonoidHom.range_eq_map _).symm
  have hDP : IsDirectProduct inlA (⨆ i, inrC i) ⊤ := by
    rw [hiSup]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨x, rfl⟩
      exact MonoidHom.commute_inl_inr a x
    · rw [Subgroup.disjoint_def]
      rintro ⟨a, x⟩ ⟨a', ha'⟩ ⟨x', hx'⟩
      exact Prod.ext (congrArg Prod.fst hx').symm (congrArg Prod.snd ha').symm
    · rw [Subgroup.eq_top_iff']
      rintro ⟨a, x⟩
      have ha : (a, (1 : Πʳ k, [C k, (⊥ : Subgroup (C k))])) ∈
          inlA ⊔ (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])).range :=
        Subgroup.mem_sup_left ⟨a, rfl⟩
      have hx : ((1 : A), x) ∈
          inlA ⊔ (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])).range :=
        Subgroup.mem_sup_right ⟨x, rfl⟩
      have hmul := mul_mem ha hx
      simpa only [Prod.mk_mul_mk, mul_one, one_mul] using hmul
  have hcomm : Pairwise fun i₁ i₂ ↦ ∀ x ∈ inrC i₁, ∀ y ∈ inrC i₂, Commute x y := by
    rintro i₁ i₂ hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (RestrictedProduct.commute_summand C hne hx hy).map
      (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))]))
  have hind : iSupIndep inrC := by
    intro i
    rw [Subgroup.disjoint_def]
    rintro _ ⟨x, hxi, rfl⟩ hxne
    have hle : ⨆ (j) (_ : j ≠ i), inrC j ≤
        (⨆ (j) (_ : j ≠ i), RestrictedProduct.summand C j).map
          (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])) :=
      iSup₂_le fun j hji ↦ Subgroup.map_mono (le_iSup₂ (f := fun k (_ : k ≠ i) ↦
        RestrictedProduct.summand C k) j hji)
    obtain ⟨y, hy, hxy⟩ := hle hxne
    have hxy' : x = y := (congrArg Prod.snd hxy).symm
    have hx1 : x = 1 :=
      Subgroup.disjoint_def.mp (RestrictedProduct.iSupIndep_summand C i) hxi (hxy' ▸ hy)
    simp [hx1]
  exact ⟨hDP, hcomm, hind⟩

/-- Canonical isomorphism between the finite sub-join
$\bigsqcup_{i \in I_0} \mathrm{summand}\, C\, i$ inside `Πʳ i, [C i, ⊥]` and the finite direct
product `∀ i : I₀, C i`. -/
private noncomputable def biSupSummandMulEquiv {I : Type*} [DecidableEq I]
    (C : I → Type*) [∀ i, Group (C i)] (I₀ : Finset I) :
    (⨆ i ∈ I₀, RestrictedProduct.summand C i : Subgroup (Πʳ i, [C i, (⊥ : Subgroup (C i))])) ≃*
      (∀ i : I₀, C i) := by
  let eSplit := RestrictedProduct.subprodMulEquiv C (fun i ↦ i ∈ I₀)
  let eFin := RestrictedProduct.equivPiOfFinite (fun i : {i // i ∈ I₀} ↦ C i.1)
  have hrange :
      (⨆ i ∈ I₀, RestrictedProduct.summand C i : Subgroup (Πʳ i, [C i, (⊥ : Subgroup (C i))])) =
        (MonoidHom.inl (Πʳ i : {i // i ∈ I₀}, [C i.1, (⊥ : Subgroup (C i.1))])
            (Πʳ i : {i // i ∉ I₀}, [C i.1, (⊥ : Subgroup (C i.1))])).range.comap
          eSplit.toMonoidHom := by
    apply le_antisymm
    · refine iSup₂_le fun i hi x hx ↦ ?_
      refine ⟨(eSplit x).1, Prod.ext rfl ?_⟩
      ext ⟨k, hk⟩
      simp only [MonoidHom.inl_apply, RestrictedProduct.one_apply,
        MulEquiv.coe_toMonoidHom, RestrictedProduct.subprodMulEquiv_apply_snd, eSplit]
      exact ((RestrictedProduct.mem_summand_iff_forall_ne C).mp hx k fun h ↦ hk (h ▸ hi)).symm
    · rintro x ⟨y, hy⟩
      have hx_out : ∀ k, k ∉ I₀ → x k = 1 := fun k hk ↦ by
        have h2 := congrArg (fun p ↦ p.2 ⟨k, hk⟩) hy
        simpa only [MonoidHom.inl_apply, RestrictedProduct.one_apply,
          MulEquiv.coe_toMonoidHom, RestrictedProduct.subprodMulEquiv_apply_snd,
          eSplit] using h2.symm
      rw [← RestrictedProduct.noncommProd_mulSingle x]
      refine Subgroup.noncommProd_mem _ (fun i _ j _ hij ↦ ?_) (fun i hi ↦ ?_)
      · exact RestrictedProduct.commute_summand C hij
          ((RestrictedProduct.mem_summand_iff C).mpr ⟨x i, rfl⟩)
          ((RestrictedProduct.mem_summand_iff C).mpr ⟨x j, rfl⟩)
      · have hiI0 : i ∈ I₀ := by
          by_contra hni
          exact (x.finite_ne_one.mem_toFinset.mp hi) (hx_out i hni)
        exact le_iSup₂ (f := fun k (_ : k ∈ I₀) ↦ RestrictedProduct.summand C k) i hiI0
          ((RestrictedProduct.mem_summand_iff C).mpr ⟨x i, rfl⟩)
  let f : (⨆ i ∈ I₀, RestrictedProduct.summand C i :
      Subgroup (Πʳ i, [C i, (⊥ : Subgroup (C i))])) →* (∀ i : I₀, C i) :=
    eFin.toMonoidHom.comp ((MonoidHom.fst _ _).comp (eSplit.toMonoidHom.comp (Subgroup.subtype _)))
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hf1 : (eSplit x.1).1 = (eSplit y.1).1 := eFin.injective hxy
    have hx_mem :
        x.1 ∈ (MonoidHom.inl (Πʳ i : {i // i ∈ I₀}, [C i.1, (⊥ : Subgroup (C i.1))])
          (Πʳ i : {i // i ∉ I₀}, [C i.1, (⊥ : Subgroup (C i.1))])).range.comap
          eSplit.toMonoidHom := by
      rw [← hrange]
      exact x.2
    have hy_mem :
        y.1 ∈ (MonoidHom.inl (Πʳ i : {i // i ∈ I₀}, [C i.1, (⊥ : Subgroup (C i.1))])
          (Πʳ i : {i // i ∉ I₀}, [C i.1, (⊥ : Subgroup (C i.1))])).range.comap
          eSplit.toMonoidHom := by
      rw [← hrange]
      exact y.2
    obtain ⟨u, hu⟩ := hx_mem
    obtain ⟨v, hv⟩ := hy_mem
    have h2x : (eSplit x.1).2 = 1 := (congrArg Prod.snd hu).symm
    have h2y : (eSplit y.1).2 = 1 := (congrArg Prod.snd hv).symm
    exact Subtype.ext (eSplit.injective (Prod.ext hf1 (h2x.trans h2y.symm)))
  · intro g
    let x : Πʳ i, [C i, (⊥ : Subgroup (C i))] := eSplit.symm (eFin.symm g, 1)
    have hx : x ∈ ⨆ i ∈ I₀, RestrictedProduct.summand C i := by
      rw [hrange]
      refine ⟨eFin.symm g, ?_⟩
      change (eFin.symm g, 1) = eSplit (eSplit.symm (eFin.symm g, 1))
      rw [MulEquiv.apply_symm_apply]
    refine ⟨⟨x, hx⟩, ?_⟩
    change eFin (eSplit (eSplit.symm (eFin.symm g, 1))).1 = g
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The image of a finitely generated subgroup under a group homomorphism is finitely generated. -/
private theorem fg_subgroup_map {K₁ K₂ : Type*} [Group K₁] [Group K₂]
    {P : Subgroup K₁} (φ : K₁ →* K₂) (hP : P.FG) : (P.map φ).FG := by
  rw [Subgroup.fg_iff_submonoid_fg] at hP ⊢
  rw [Subgroup.map_toSubmonoid]
  exact Submonoid.FG.map hP φ

/-- Non-abelian external restricted direct-product reduction theorem: given an isomorphism
$A \times \prod'_{i \in I} C_i \simeq B \times \prod'_{j \in J} D_j$ between external restricted
direct products of arbitrary (not-necessarily-abelian, universe-polymorphic) groups where $A$, $B$,
and each $D_j$ are finitely generated, there exist finite subsets $I_0 \subseteq I$ and
$J_0 \subseteq J$ and subgroups $Y, Z \le \prod_{i \in I_0} C_i$ forming an internal direct product
$Y \times Z = \top$ such that $A \times Y \simeq B \times \prod_{j \in J_0} D_j$. -/
theorem exists_finset_directFactor_mulEquiv_of_fg
    {A B : Type*} [Group A] [Group B]
    {I J : Type*} {C : I → Type*} {D : J → Type*}
    [∀ i, Group (C i)] [∀ j, Group (D j)]
    [Group.FG A] [Group.FG B] [∀ j, Group.FG (D j)]
    (e : (A × Πʳ i, [C i, (⊥ : Subgroup (C i))]) ≃*
      (B × Πʳ j, [D j, (⊥ : Subgroup (D j))])) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Subgroup (∀ i : I₀, C i)),
      IsDirectProduct Y Z ⊤ ∧
        Nonempty ((A × Y) ≃* (B × ∀ j : J₀, D j)) := by
  classical
  let G := A × Πʳ i, [C i, (⊥ : Subgroup (C i))]
  let H := B × Πʳ j, [D j, (⊥ : Subgroup (D j))]
  let inlA : Subgroup G := (MonoidHom.inl A (Πʳ i, [C i, (⊥ : Subgroup (C i))])).range
  let inrC : I → Subgroup G := fun i ↦
    (RestrictedProduct.summand C i).map (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))]))
  let inlB_H : Subgroup H := (MonoidHom.inl B (Πʳ j, [D j, (⊥ : Subgroup (D j))])).range
  let inrD_H : J → Subgroup H := fun j ↦
    (RestrictedProduct.summand D j).map (MonoidHom.inr B (Πʳ k, [D k, (⊥ : Subgroup (D k))]))
  let inlB : Subgroup G := inlB_H.map e.symm.toMonoidHom
  let inrD : J → Subgroup G := fun j ↦ (inrD_H j).map e.symm.toMonoidHom
  obtain ⟨hAC, _, _⟩ := isDirectProduct_prod_summand (A := A) C
  obtain ⟨hBD_H, hD_comm_H, hD_ind_H⟩ := isDirectProduct_prod_summand (A := B) D
  have hBD : IsDirectProduct inlB (⨆ j, inrD j) ⊤ := by
    have hmap := hBD_H.map e.symm
    have htop : (⊤ : Subgroup H).map e.symm.toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective
    rw [Subgroup.map_iSup, htop] at hmap
    exact hmap
  have hD_comm : Pairwise fun j₁ j₂ ↦ ∀ x ∈ inrD j₁, ∀ y ∈ inrD j₂, Commute x y := by
    rintro j₁ j₂ hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hD_comm_H hne x hx y hy).map e.symm.toMonoidHom
  have hD_ind : iSupIndep inrD := by
    intro j
    rw [Subgroup.disjoint_def]
    rintro _ ⟨x, hxj, rfl⟩ hxne
    have hle : ⨆ (k) (_ : k ≠ j), inrD k ≤
        (⨆ (k) (_ : k ≠ j), inrD_H k).map e.symm.toMonoidHom :=
      iSup₂_le fun k hkj ↦ Subgroup.map_mono (le_iSup₂ (f := fun l (_ : l ≠ j) ↦ inrD_H l) k hkj)
    obtain ⟨y, hy, hxy⟩ := hle hxne
    have hxy' : x = y := e.symm.injective hxy.symm
    have hx1 : x = 1 := Subgroup.disjoint_def.mp (hD_ind_H j) hxj (hxy' ▸ hy)
    rw [hx1, map_one]
  have hA_fg : inlA.FG := by
    have htop : (⊤ : Subgroup A).FG := Group.fg_def.mp ‹Group.FG A›
    rw [show inlA = (⊤ : Subgroup A).map (MonoidHom.inl A _) from MonoidHom.range_eq_map _]
    exact fg_subgroup_map _ htop
  have hB_fg : inlB.FG := by
    have htop : (⊤ : Subgroup B).FG := Group.fg_def.mp ‹Group.FG B›
    have hB_H_fg : inlB_H.FG := by
      rw [show inlB_H = (⊤ : Subgroup B).map (MonoidHom.inl B _) from MonoidHom.range_eq_map _]
      exact fg_subgroup_map _ htop
    exact fg_subgroup_map _ hB_H_fg
  have hD_fg : ∀ j, (inrD j).FG := fun j ↦ by
    have htop : (⊤ : Subgroup (D j)).FG := Group.fg_def.mp ((‹∀ j, Group.FG (D j)›) j)
    have hsum_fg : (RestrictedProduct.summand D j).FG := by
      rw [RestrictedProduct.summand_def, MonoidHom.range_eq_map]
      exact fg_subgroup_map _ htop
    exact fg_subgroup_map _ (fg_subgroup_map _ hsum_fg)
  obtain ⟨I₀, J₀, Y₀, Z₀, hYZ₀, hAY₀⟩ :=
    exists_finset_directFactor_of_fg hAC hBD hD_comm hD_ind hA_fg hB_fg hD_fg
  let X_G : Subgroup G := ⨆ i ∈ I₀, inrC i
  let X_C : Subgroup (Πʳ i, [C i, (⊥ : Subgroup (C i))]) :=
    ⨆ i ∈ I₀, RestrictedProduct.summand C i
  have hX_map : X_G = X_C.map (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])) := by
    change ⨆ i ∈ I₀, (RestrictedProduct.summand C i).map _ =
      (⨆ i ∈ I₀, RestrictedProduct.summand C i).map _
    simp only [Subgroup.map_iSup]
  have hinrC_inj : Function.Injective (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))])) :=
    fun _ _ h ↦ congrArg Prod.snd h
  let eX_C : X_C ≃* X_G :=
    (Subgroup.equivMapOfInjective X_C (MonoidHom.inr A (Πʳ k, [C k, (⊥ : Subgroup (C k))]))
      hinrC_inj).trans (MulEquiv.subgroupCongr hX_map.symm)
  let eX : X_G ≃* (∀ i : I₀, C i) := eX_C.symm.trans (biSupSummandMulEquiv C I₀)
  let Y_sub : Subgroup X_G := Y₀.subgroupOf X_G
  let Z_sub : Subgroup X_G := Z₀.subgroupOf X_G
  have hYZ0_eq : Y₀ ⊔ Z₀ = X_G := hYZ₀.2.2
  have hY0_le : Y₀ ≤ X_G := hYZ0_eq ▸ le_sup_left
  have hZ0_le : Z₀ ≤ X_G := hYZ0_eq ▸ le_sup_right
  have hYZ_sub : IsDirectProduct Y_sub Z_sub ⊤ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht
      exact Subtype.ext (hYZ₀.1 s.1 hs t.1 ht)
    · rw [Subgroup.disjoint_def]
      intro x hxY hxZ
      exact Subtype.ext (Subgroup.disjoint_def.mp hYZ₀.2.1 hxY hxZ)
    · rw [Subgroup.eq_top_iff']
      rintro ⟨x, hx⟩
      have hx' : x ∈ Y₀ ⊔ Z₀ := hYZ0_eq.symm ▸ hx
      obtain ⟨y, hy, z, hz, rfl⟩ := (mem_sup_iff_exists_mul_of_commute hYZ₀.1).mp hx'
      exact mul_mem (Subgroup.mem_sup_left (S := Y_sub) (T := Z_sub)
          (show (⟨y, hY0_le hy⟩ : X_G) ∈ Y_sub from hy))
        (Subgroup.mem_sup_right (S := Y_sub) (T := Z_sub)
          (show (⟨z, hZ0_le hz⟩ : X_G) ∈ Z_sub from hz))
  let Y : Subgroup (∀ i : I₀, C i) := Y_sub.map eX.toMonoidHom
  let Z : Subgroup (∀ i : I₀, C i) := Z_sub.map eX.toMonoidHom
  have hYZ : IsDirectProduct Y Z ⊤ := by
    have hmap := hYZ_sub.map eX
    have htop : (⊤ : Subgroup X_G).map eX.toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective eX.toMonoidHom eX.surjective
    rw [htop] at hmap
    exact hmap
  let eA : A ≃* inlA :=
    MulEquiv.ofBijective
      ((MonoidHom.inl A (Πʳ i, [C i, (⊥ : Subgroup (C i))])).rangeRestrict)
      ⟨fun _ _ h ↦ congrArg Prod.fst (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  let eY₀_sub : Y₀ ≃* Y_sub :=
    { toFun := fun y ↦ ⟨⟨y.1, hY0_le y.2⟩, y.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eY : Y₀ ≃* Y :=
    eY₀_sub.trans (Subgroup.equivMapOfInjective Y_sub eX.toMonoidHom eX.injective)
  let B'_H : Subgroup H := inlB_H ⊔ ⨆ j ∈ J₀, inrD_H j
  have hB'_eq : (inlB ⊔ ⨆ j ∈ J₀, inrD j) = B'_H.map e.symm.toMonoidHom := by
    change inlB_H.map e.symm.toMonoidHom ⊔ ⨆ j ∈ J₀, (inrD_H j).map e.symm.toMonoidHom =
      (inlB_H ⊔ ⨆ j ∈ J₀, inrD_H j).map e.symm.toMonoidHom
    simp only [Subgroup.map_sup, Subgroup.map_iSup]
  let eB'_H : (inlB ⊔ ⨆ j ∈ J₀, inrD j : Subgroup G) ≃* B'_H :=
    (MulEquiv.subgroupCongr hB'_eq).trans
      (Subgroup.equivMapOfInjective B'_H e.symm.toMonoidHom e.symm.injective).symm
  let D_H : Subgroup H := ⨆ j ∈ J₀, inrD_H j
  let D_prod : Subgroup (Πʳ j, [D j, (⊥ : Subgroup (D j))]) :=
    ⨆ j ∈ J₀, RestrictedProduct.summand D j
  have hD_map : D_H = D_prod.map (MonoidHom.inr B (Πʳ k, [D k, (⊥ : Subgroup (D k))])) := by
    change ⨆ j ∈ J₀, (RestrictedProduct.summand D j).map _ =
      (⨆ j ∈ J₀, RestrictedProduct.summand D j).map _
    simp only [Subgroup.map_iSup]
  have hB'D_H : IsDirectProduct inlB_H D_H B'_H := by
    refine ⟨?_, ?_, rfl⟩
    · exact Subgroup.commute_biSup_right fun j _ b hb d hd ↦
        hBD_H.1 b hb d (Subgroup.mem_iSup_of_mem j hd)
    · exact hBD_H.2.1.mono_right (iSup₂_le fun j _ ↦ le_iSup inrD_H j)
  let eB : inlB_H ≃* B :=
    (MulEquiv.ofBijective
      ((MonoidHom.inl B (Πʳ j, [D j, (⊥ : Subgroup (D j))])).rangeRestrict)
      ⟨fun _ _ h ↦ congrArg Prod.fst (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩).symm
  have hinrD_inj : Function.Injective (MonoidHom.inr B (Πʳ k, [D k, (⊥ : Subgroup (D k))])) :=
    fun _ _ h ↦ congrArg Prod.snd h
  let eD_prod : D_prod ≃* D_H :=
    (Subgroup.equivMapOfInjective D_prod (MonoidHom.inr B (Πʳ k, [D k, (⊥ : Subgroup (D k))]))
      hinrD_inj).trans (MulEquiv.subgroupCongr hD_map.symm)
  let eD : D_H ≃* (∀ j : J₀, D j) := eD_prod.symm.trans (biSupSummandMulEquiv D J₀)
  let eRHS : (inlB ⊔ ⨆ j ∈ J₀, inrD j : Subgroup G) ≃* (B × ∀ j : J₀, D j) :=
    eB'_H.trans (hB'D_H.mulEquiv.symm.trans (eB.prodCongr eD))
  let eFinal : (A × Y) ≃* (B × ∀ j : J₀, D j) :=
    ((eA.prodCongr eY.symm).trans hAY₀.mulEquiv).trans eRHS
  exact ⟨I₀, J₀, Y, Z, hYZ, ⟨eFinal⟩⟩

end ExternalMain

/-! ### Non-abelian positive and negative witnesses -/

section Witnesses

/-- Positive non-abelian witness for `IsDirectProduct`: on
`Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`, the left and right coordinate subgroups are non-abelian
and form an internal direct product equal to `⊤`. -/
theorem isDirectProduct_perm_fin_three_prod :
    let G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)
    let S : Subgroup G := (MonoidHom.inl (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).range
    let T : Subgroup G := (MonoidHom.inr (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).range
    Nontrivial G ∧ ¬ IsMulCommutative G ∧ ¬ IsMulCommutative S ∧ ¬ IsMulCommutative T ∧
      IsDirectProduct S T ⊤ := by
  intro G S T
  have hnot_G : ¬ IsMulCommutative G := by
    intro hcomm
    have hc := congrArg Prod.fst
      (hcomm.1.comm (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3)))
        (Equiv.swap (1 : Fin 3) 2, (1 : Equiv.Perm (Fin 3))))
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) hc
  have hnot_S : ¬ IsMulCommutative S := by
    intro hcomm
    let x : S := ⟨(Equiv.swap 0 1, 1), ⟨Equiv.swap 0 1, rfl⟩⟩
    let y : S := ⟨(Equiv.swap 1 2, 1), ⟨Equiv.swap 1 2, rfl⟩⟩
    have hc := congrArg (fun p : S ↦ p.1.1) (hcomm.1.comm x y)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) hc
  have hnot_T : ¬ IsMulCommutative T := by
    intro hcomm
    let x : T := ⟨(1, Equiv.swap 0 1), ⟨Equiv.swap 0 1, rfl⟩⟩
    let y : T := ⟨(1, Equiv.swap 1 2), ⟨Equiv.swap 1 2, rfl⟩⟩
    have hc := congrArg (fun p : T ↦ p.1.2) (hcomm.1.comm x y)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) hc
  have hDP : IsDirectProduct S T ⊤ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact MonoidHom.commute_inl_inr a b
    · rw [Subgroup.disjoint_def]
      rintro ⟨a, b⟩ ⟨a', ha'⟩ ⟨b', hb'⟩
      exact Prod.ext (congrArg Prod.fst hb').symm (congrArg Prod.snd ha').symm
    · rw [Subgroup.eq_top_iff']
      rintro ⟨a, b⟩
      have ha : (a, (1 : Equiv.Perm (Fin 3))) ∈ S ⊔ T := Subgroup.mem_sup_left ⟨a, rfl⟩
      have hb : ((1 : Equiv.Perm (Fin 3)), b) ∈ S ⊔ T := Subgroup.mem_sup_right ⟨b, rfl⟩
      have hmul := mul_mem ha hb
      simpa only [Prod.mk_mul_mk, mul_one, one_mul] using hmul
  exact ⟨inferInstance, hnot_G, hnot_S, hnot_T, hDP⟩

/-- Negative non-abelian witness for `IsDirectProduct`: inside `Equiv.Perm (Fin 3)`, the
cyclic subgroups generated by the 3-cycle `(0 1) * (1 2)` and the transposition `(1 2)` are
disjoint and generate `⊤`, yet do not form an internal direct product because they fail to commute
elementwise. -/
theorem not_isDirectProduct_perm_fin_three_zpowers :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let S : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c
    let T : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 1 2)
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      Nontrivial S ∧ Nontrivial T ∧ Disjoint S T ∧ S ⊔ T = ⊤ ∧ ¬ IsDirectProduct S T ⊤ := by
  intro c S T
  have hc_pow3 : c ^ 3 = 1 := by decide
  have hs_pow2 : Equiv.swap (1 : Fin 3) 2 ^ 2 = 1 := by decide
  have hSnt : Nontrivial S := by
    rw [Subgroup.nontrivial_iff_exists_ne_one]
    exact ⟨c, Subgroup.mem_zpowers c, by decide⟩
  have hTnt : Nontrivial T := by
    rw [Subgroup.nontrivial_iff_exists_ne_one]
    exact ⟨Equiv.swap 1 2, Subgroup.mem_zpowers _, by decide⟩
  have hdisj : Disjoint S T := by
    rw [Subgroup.disjoint_def]
    rintro x ⟨m, rfl⟩ ⟨n, hn⟩
    dsimp only at hn
    have hx3 : (c ^ m) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc_pow3, one_zpow]
    have hx2 : (c ^ m) ^ 2 = 1 := by
      calc (c ^ m) ^ 2 = ((Equiv.swap (1 : Fin 3) 2) ^ n) ^ 2 := by rw [hn]
        _ = ((Equiv.swap (1 : Fin 3) 2) ^ 2) ^ n := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        _ = 1 := by rw [hs_pow2, one_zpow]
    have hpow : c ^ m = (c ^ m) ^ 3 * ((c ^ m) ^ 2)⁻¹ := by
      have h3 : (c ^ m) ^ 3 = c ^ m * (c ^ m) ^ 2 := by rw [pow_succ']
      rw [h3, mul_inv_cancel_right]
    change c ^ m = 1
    rw [hpow, hx3, hx2, inv_one, mul_one]
  have htop : S ⊔ T = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    have hc_mem : c ∈ S ⊔ T := Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
    have hs_mem : Equiv.swap (1 : Fin 3) 2 ∈ S ⊔ T :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have hcases :
        g = 1 ∨ g = c ∨ g = c⁻¹ ∨ g = Equiv.swap 1 2 ∨
          g = c * Equiv.swap 1 2 ∨ g = c⁻¹ * Equiv.swap 1 2 := by
      dsimp only [c]
      revert g
      decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hc_mem
    · exact inv_mem hc_mem
    · exact hs_mem
    · exact mul_mem hc_mem hs_mem
    · exact mul_mem (inv_mem hc_mem) hs_mem
  have hnotDP : ¬ IsDirectProduct S T ⊤ := by
    intro hDP
    have hc := hDP.1 c (Subgroup.mem_zpowers c) (Equiv.swap 1 2) (Subgroup.mem_zpowers _)
    exact (by decide : c * Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (1 : Fin 3) 2 * c) hc.eq
  exact ⟨inferInstance, RestrictedProduct.not_isMulCommutative_perm_fin_three,
    hSnt, hTnt, hdisj, htop, hnotDP⟩

/-- Concrete non-abelian witness for `exists_finset_directFactor_mulEquiv_of_fg` on the infinite
restricted product of copies of `Equiv.Perm (Fin 3)` (which is nontrivial, non-abelian, and
finitely generated), verifying all hypotheses jointly and applying the theorem. -/
theorem exists_finset_directFactor_mulEquiv_perm_fin_three :
    let S3 := Equiv.Perm (Fin 3)
    Nontrivial S3 ∧ ¬ IsMulCommutative S3 ∧ Group.FG S3 ∧
      ∃ (I₀ J₀ : Finset ℕ) (Y Z : Subgroup (∀ _ : I₀, S3)),
        IsDirectProduct Y Z ⊤ ∧
          Nonempty ((S3 × Y) ≃* (S3 × ∀ _ : J₀, S3)) := by
  intro S3
  have hfg : Group.FG S3 := inferInstance
  obtain ⟨I₀, J₀, Y, Z, hYZ, he⟩ :=
    exists_finset_directFactor_mulEquiv_of_fg
      (A := S3) (B := S3) (C := fun _ : ℕ ↦ S3) (D := fun _ : ℕ ↦ S3)
      (MulEquiv.refl (S3 × Πʳ _ : ℕ, [S3, (⊥ : Subgroup S3)]))
  exact ⟨inferInstance, RestrictedProduct.not_isMulCommutative_perm_fin_three,
    hfg, I₀, J₀, Y, Z, hYZ, he⟩

end Witnesses

end Papers.arxiv_2208_06511
