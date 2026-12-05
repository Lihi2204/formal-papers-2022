module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DihedralSumset
public import Papers.arxiv_2210_00669.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deterministic Collision-MSTD Criterion and Expected Collision Bound

This module develops the deterministic collision-based MSTD sufficiency criteria and the uniform
expectation upper bound on non-redundant collisions for subsets of generalized dihedral groups,
proved under standard Lean axioms.

## Main declarations

1. **General rotation and reflection parts**: `genRotPart` and `genReflPart` for arbitrary
   commutative groups `G` (without `[Fintype G]`), together with membership, cardinality, and
   product/quotient-set decomposition lemmas.
2. **Deterministic collision-MSTD criteria**: `card_div_self_le_of_nonempty_genReflPart`,
   `card_mul_self_add_collisionHalfCount_ge`, `isMulDominant_of_collision_bound`,
   `isMulDominant_of_five_twelfths_bound`, and `isMulDominant_of_eps_window`.
3. **Non-redundant triples partition and Lemma `1overn`**: `IsRedundantTriple`,
   `nonredundantTriples`, `tripleChi`, the seven-part partition `triplePart1`..`triplePart7`
   (`triplePartAt`), their cardinality upper bounds, subset-counting and binomial ratio bounds,
   and `expectation_collisionHalfCount_le` / `expectation_collisionHalfCount_le_c2Const`.
-/

public section

namespace Papers.arxiv_2210_00669

open scoped Finset Pointwise
open PaperLib

/-! ### 1. General Rotation and Reflection Parts -/

section GenParts

variable {G : Type*} [CommGroup G]

private lemma right_ne_one_eq_ofAdd_one (b : Multiplicative (ZMod 2)) (hb : b ≠ 1) :
    b = Multiplicative.ofAdd 1 := by
  fin_cases b
  · exact absurd rfl hb
  · rfl

private lemma rotFilter_inj (x y : GeneralizedDihedral G) (g : G)
    (hx : (if x.right = 1 then some x.left else none) = some g)
    (hy : (if y.right = 1 then some y.left else none) = some g) : x = y := by
  split at hx <;> split at hy <;> simp_all [SemidirectProduct.ext_iff]

private lemma reflFilter_inj (x y : GeneralizedDihedral G) (g : G)
    (hx : (if x.right ≠ 1 then some x.left else none) = some g)
    (hy : (if y.right ≠ 1 then some y.left else none) = some g) : x = y := by
  split at hx <;> split at hy
  · simp only [Option.some.injEq] at hx hy
    exact SemidirectProduct.ext (hx.trans hy.symm)
      ((right_ne_one_eq_ofAdd_one x.right ‹_›).trans
        (right_ne_one_eq_ofAdd_one y.right ‹_›).symm)
  · simp at hy
  · simp at hx
  · simp at hx

/-- Rotation coordinates `{g : G | rot g ∈ A}` without assuming `[Fintype G]`. -/
def genRotPart (A : Finset (GeneralizedDihedral G)) : Finset G :=
  A.filterMap (fun x ↦ if x.right = 1 then some x.left else none) rotFilter_inj

/-- Membership characterization for `genRotPart A`. -/
@[simp, grind =]
theorem mem_genRotPart_iff {A : Finset (GeneralizedDihedral G)} {g : G} :
    g ∈ genRotPart A ↔ GeneralizedDihedral.rot g ∈ A := by
  rw [genRotPart, Finset.mem_filterMap]
  refine ⟨?_, fun h ↦ ⟨GeneralizedDihedral.rot g, h, by simp⟩⟩
  rintro ⟨x, hxA, hx⟩
  split at hx
  · exact (SemidirectProduct.ext (Option.some.inj hx) ‹_› : x = GeneralizedDihedral.rot g) ▸ hxA
  · simp at hx

/-- Reflection coordinates `{g : G | refl g ∈ A}` without assuming `[Fintype G]`. -/
def genReflPart (A : Finset (GeneralizedDihedral G)) : Finset G :=
  A.filterMap (fun x ↦ if x.right ≠ 1 then some x.left else none) reflFilter_inj

/-- Membership characterization for `genReflPart A`. -/
@[simp, grind =]
theorem mem_genReflPart_iff {A : Finset (GeneralizedDihedral G)} {g : G} :
    g ∈ genReflPart A ↔ GeneralizedDihedral.refl g ∈ A := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rw [genReflPart, Finset.mem_filterMap]
  refine ⟨?_, fun h ↦ ⟨GeneralizedDihedral.refl g, h, by simp [hne]⟩⟩
  rintro ⟨x, hxA, hx⟩
  split at hx
  · exact (SemidirectProduct.ext (Option.some.inj hx)
      (right_ne_one_eq_ofAdd_one x.right ‹_›) : x = GeneralizedDihedral.refl g) ▸ hxA
  · simp at hx

/-- Decomposition of `A` into the rotation image of `genRotPart A` and the reflection image of
`genReflPart A`. -/
theorem genRotPart_union_genReflPart [DecidableEq G] (A : Finset (GeneralizedDihedral G)) :
    (genRotPart A).image GeneralizedDihedral.rot ∪
      (genReflPart A).image GeneralizedDihedral.refl = A := by
  ext x; rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> simp

/-- Cardinality decomposition `#(genRotPart A) + #(genReflPart A) = #A`. -/
theorem card_genRotPart_add_card_genReflPart (A : Finset (GeneralizedDihedral G)) :
    #(genRotPart A) + #(genReflPart A) = #A := by
  classical
  have hdisj : Disjoint ((genRotPart A).image GeneralizedDihedral.rot)
      ((genReflPart A).image GeneralizedDihedral.refl) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    exact GeneralizedDihedral.rot_ne_refl a b hb.symm
  conv_rhs => rw [← genRotPart_union_genReflPart A]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ GeneralizedDihedral.rot_injective,
    Finset.card_image_of_injective _ GeneralizedDihedral.refl_injective]

/-- Coincidence of `genRotPart` with `GeneralizedDihedral.rotPart` when `[Fintype G]`. -/
theorem genRotPart_eq_rotPart [Fintype G] [DecidableEq G] (A : Finset (GeneralizedDihedral G)) :
    genRotPart A = GeneralizedDihedral.rotPart A := by ext g; simp

/-- Coincidence of `genReflPart` with `GeneralizedDihedral.reflPart` when `[Fintype G]`. -/
theorem genReflPart_eq_reflPart [Fintype G] [DecidableEq G] (A : Finset (GeneralizedDihedral G)) :
    genReflPart A = GeneralizedDihedral.reflPart A := by ext g; simp

/-- Exact rotation/reflection decomposition of `A * A` without `[Fintype G]`. -/
theorem mul_self_eq_genRot_genRefl_union [DecidableEq G] (A : Finset (GeneralizedDihedral G)) :
    A * A =
      (genRotPart A * genRotPart A ∪ genReflPart A / genReflPart A).image
          GeneralizedDihedral.rot ∪
        (genRotPart A * genReflPart A ∪ genReflPart A / genRotPart A).image
          GeneralizedDihedral.refl := by
  conv_lhs => rw [← genRotPart_union_genReflPart A]
  rw [Finset.union_mul, Finset.mul_union, Finset.mul_union,
    GeneralizedDihedral.image_rot_mul_image_rot, GeneralizedDihedral.image_rot_mul_image_refl,
    GeneralizedDihedral.image_refl_mul_image_rot, GeneralizedDihedral.image_refl_mul_image_refl,
    Finset.image_union, Finset.image_union]
  ac_rfl

/-- Exact rotation/reflection decomposition of `A / A` without `[Fintype G]`. -/
theorem div_self_eq_genRot_genRefl_union [DecidableEq G] (A : Finset (GeneralizedDihedral G)) :
    A / A =
      (genRotPart A / genRotPart A ∪ genReflPart A / genReflPart A).image
          GeneralizedDihedral.rot ∪
        (genRotPart A * genReflPart A).image GeneralizedDihedral.refl := by
  conv_lhs => rw [← genRotPart_union_genReflPart A]
  rw [Finset.union_div, Finset.div_union, Finset.div_union,
    GeneralizedDihedral.image_rot_div_image_rot, GeneralizedDihedral.image_rot_div_image_refl,
    GeneralizedDihedral.image_refl_div_image_rot, GeneralizedDihedral.image_refl_div_image_refl,
    Finset.image_union]
  simp only [Finset.union_assoc]
  rw [← Finset.union_assoc ((genRotPart A * genReflPart A).image GeneralizedDihedral.refl),
    Finset.union_self]
  ac_rfl

end GenParts

/-! ### 2. Deterministic Collision-MSTD Sufficiency -/

section DeterministicCriterion

variable {G : Type*} [CommGroup G] [DecidableEq G]

private lemma card_div_self_rot_union_le (R F : Finset G) (hF : 1 ≤ #F) :
    #(R / R ∪ F / F) ≤ #(F / F) + #R * (#R - 1) := by
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp hF
  have h1 : (1 : G) ∈ F / F := Finset.mem_div.mpr ⟨f₀, hf₀, f₀, hf₀, div_self' f₀⟩
  let off : Finset (G × G) := (R ×ˢ R).filter fun p ↦ p.1 ≠ p.2
  have hsub : R / R ∪ F / F ⊆ F / F ∪ off.image (fun p ↦ p.1 / p.2) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzR | hzF
    · rcases Finset.mem_div.mp hzR with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      by_cases heq : r₁ = r₂
      · exact Finset.mem_union_left _ (by subst heq; simpa [div_self'] using h1)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₁, hr₂⟩, heq⟩, rfl⟩)
    · exact Finset.mem_union_left _ hzF
  have hdiag : #((R ×ˢ R).filter fun p ↦ p.1 = p.2) = #R :=
    Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun _ hp₁ _ hp₂ h ↦ Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
        (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun r hr ↦ ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hr⟩, rfl⟩, rfl⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := R ×ˢ R) (p := fun p ↦ p.1 = p.2)
  rw [hdiag, Finset.card_product] at hsplit
  have hsum_off : #R + #off = #R * #R := by simpa [off, ne_eq] using hsplit
  have hoff : #off = #R * (#R - 1) := by
    rw [Nat.eq_sub_of_add_eq' hsum_off, Nat.mul_sub_left_distrib, mul_one]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_image_le.trans_eq hoff) _))

/-- Upper bound on `#(A / A)` whenever `genReflPart A` is nonempty (`1 ∈ F / F`). -/
theorem card_div_self_le_of_nonempty_genReflPart (A : Finset (GeneralizedDihedral G))
    (hk : 1 ≤ #(genReflPart A)) :
    #(A / A) ≤ #(genReflPart A / genReflPart A) +
      (#A - #(genReflPart A)) * (#A - #(genReflPart A) - 1) +
      (#A - #(genReflPart A)) * #(genReflPart A) := by
  have hsum := card_genRotPart_add_card_genReflPart A
  have hR : #(genRotPart A) = #A - #(genReflPart A) := by omega
  have hdisj : Disjoint
      ((genRotPart A / genRotPart A ∪ genReflPart A / genReflPart A).image
        GeneralizedDihedral.rot)
      ((genRotPart A * genReflPart A).image GeneralizedDihedral.refl) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    exact GeneralizedDihedral.rot_ne_refl a b hb.symm
  rw [div_self_eq_genRot_genRefl_union A, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ GeneralizedDihedral.rot_injective,
    Finset.card_image_of_injective _ GeneralizedDihedral.refl_injective]
  have h1 := card_div_self_rot_union_le (genRotPart A) (genReflPart A) hk
  have h2 : #(genRotPart A * genReflPart A) ≤ #(genRotPart A) * #(genReflPart A) :=
    Finset.card_mul_le
  rw [hR] at h1 h2; omega

/-- Lower bound on `#(A * A) + collisionHalfCount A` via non-redundant pair representatives. -/
theorem card_mul_self_add_collisionHalfCount_ge (A : Finset (GeneralizedDihedral G)) :
    (#(genReflPart A / genReflPart A) : ℝ) +
        (((#A - #(genReflPart A)).choose 2 + (#A - #(genReflPart A)) : ℕ) : ℝ) +
        (2 * (#A - #(genReflPart A)) * #(genReflPart A) : ℕ) ≤
      (#(A * A) : ℝ) + collisionHalfCount A := by
  classical
  let R := genRotPart A; let F := genReflPart A
  let Idx := ↥(F / F) ⊕ (↥(R.powersetCard 2) ⊕ ↥R) ⊕ (↥R × ↥F) ⊕ (↥F × ↥R)
  have hIdx_card : Fintype.card Idx = #(F / F) + ((#R).choose 2 + #R) + 2 * #R * #F := by
    simp only [Idx, Fintype.card_sum, Fintype.card_coe, Fintype.card_prod,
      Finset.card_powersetCard]; ring
  have hdiv_ex : ∀ z : ↥(F / F), ∃ p : G × G, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 / p.2 = z.1 := fun z ↦
    let ⟨a, ha, b, hb, hab⟩ := Finset.mem_div.mp z.2; ⟨(a, b), ha, hb, hab⟩
  choose divWit hdivWit using hdiv_ex
  have hpair_ex : ∀ s : ↥(R.powersetCard 2),
      ∃ p : G × G, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ {p.1, p.2} = s.1 := fun s ↦ by
    obtain ⟨hsR, hs2⟩ := Finset.mem_powersetCard.mp s.2
    obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hs2
    exact ⟨(a, b), hsR (hs_eq ▸ Finset.mem_insert_self _ _),
      hsR (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hab, hs_eq.symm⟩
  choose pairWit hpairWit using hpair_ex
  let rep : Idx → GeneralizedDihedral G × GeneralizedDihedral G := fun
    | .inl z => (GeneralizedDihedral.refl (divWit z).1, GeneralizedDihedral.refl (divWit z).2)
    | .inr (.inl (.inl s)) =>
        (GeneralizedDihedral.rot (pairWit s).1, GeneralizedDihedral.rot (pairWit s).2)
    | .inr (.inl (.inr r)) => (GeneralizedDihedral.rot r.1, GeneralizedDihedral.rot r.1)
    | .inr (.inr (.inl p)) => (GeneralizedDihedral.rot p.1.1, GeneralizedDihedral.refl p.2.1)
    | .inr (.inr (.inr p)) => (GeneralizedDihedral.refl p.1.1, GeneralizedDihedral.rot p.2.1)
  have hrep_mem : ∀ α : Idx, (rep α).1 ∈ A ∧ (rep α).2 ∈ A := by
    rintro (z | (s | r) | ⟨r, f⟩ | ⟨f, r⟩)
    · exact ⟨mem_genReflPart_iff.mp (hdivWit z).1, mem_genReflPart_iff.mp (hdivWit z).2.1⟩
    · exact ⟨mem_genRotPart_iff.mp (hpairWit s).1, mem_genRotPart_iff.mp (hpairWit s).2.1⟩
    · exact ⟨mem_genRotPart_iff.mp r.2, mem_genRotPart_iff.mp r.2⟩
    · exact ⟨mem_genRotPart_iff.mp r.2, mem_genReflPart_iff.mp f.2⟩
    · exact ⟨mem_genReflPart_iff.mp f.2, mem_genRotPart_iff.mp r.2⟩
  have hrep_inj : Function.Injective rep := by
    intro α β h
    rcases α with z₁ | (s₁ | r₁) | ⟨r₁, f₁⟩ | ⟨f₁, r₁⟩ <;>
      rcases β with z₂ | (s₂ | r₂) | ⟨r₂, f₂⟩ | ⟨f₂, r₂⟩ <;>
      simp only [rep, Prod.mk.injEq, GeneralizedDihedral.refl_inj, GeneralizedDihedral.rot_inj,
        GeneralizedDihedral.refl_ne_rot, GeneralizedDihedral.rot_ne_refl, and_false,
        false_and] at h
    · exact congrArg Sum.inl (Subtype.ext
        ((hdivWit z₁).2.2.symm.trans (by rw [h.1, h.2]; exact (hdivWit z₂).2.2)))
    · exact congrArg (fun x ↦ Sum.inr (Sum.inl (Sum.inl x))) (Subtype.ext
        ((hpairWit s₁).2.2.2.symm.trans (by rw [h.1, h.2]; exact (hpairWit s₂).2.2.2)))
    · exact absurd (h.1.trans h.2.symm) (hpairWit s₁).2.2.1
    · exact absurd (h.1.symm.trans h.2) (hpairWit s₂).2.2.1
    · exact congrArg (fun x ↦ Sum.inr (Sum.inl (Sum.inr x))) (Subtype.ext h.1)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inl x)))
        (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inr x)))
        (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  have hrep_nonred : ∀ {α β : Idx}, α ≠ β → (rep α).1 * (rep α).2 = (rep β).1 * (rep β).2 →
      ¬ IsRedundantQuad (rep α).1 (rep α).2 (rep β).1 (rep β).2 := by
    intro α β hne hmul hred
    rcases (isRedundantQuad_iff _ _ _ _).mp hred with
      ⟨h13, h24⟩ | ⟨h14, h23, g₁, g₂, hg₁, hg₂⟩ |
      ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ⟨g₃, hg₃⟩, ⟨g₄, hg₄⟩⟩
    · exact hne (hrep_inj (Prod.ext h13 h24))
    · rcases α with z₁ | (s₁ | r₁) | ⟨r₁, f₁⟩ | ⟨f₁, r₁⟩ <;>
        rcases β with z₂ | (s₂ | r₂) | ⟨r₂, f₂⟩ | ⟨f₂, r₂⟩ <;>
        simp only [rep, GeneralizedDihedral.refl_ne_rot, GeneralizedDihedral.rot_ne_refl,
          GeneralizedDihedral.rot_inj] at hg₁ hg₂ h14 h23
      · exact hne (congrArg (fun x ↦ Sum.inr (Sum.inl (Sum.inl x))) (Subtype.ext
          ((hpairWit s₁).2.2.2.symm.trans (by
            rw [h14, h23, Finset.pair_comm]; exact (hpairWit s₂).2.2.2))))
      · exact (hpairWit s₁).2.2.1 (h14.trans h23.symm)
      · exact (hpairWit s₂).2.2.1 (h23.symm.trans h14)
      · exact hne (congrArg (fun x ↦ Sum.inr (Sum.inl (Sum.inr x))) (Subtype.ext h14))
    · rcases α with z₁ | (s₁ | r₁) | ⟨r₁, f₁⟩ | ⟨f₁, r₁⟩ <;>
        rcases β with z₂ | (s₂ | r₂) | ⟨r₂, f₂⟩ | ⟨f₂, r₂⟩ <;>
        simp only [rep, GeneralizedDihedral.rot_ne_refl] at hg₁ hg₂ hg₃ hg₄
      simp only [rep, GeneralizedDihedral.refl_mul_refl, GeneralizedDihedral.rot_inj] at hmul
      have hz₁ := (hdivWit z₁).2.2; have hz₂ := (hdivWit z₂).2.2
      rw [div_eq_mul_inv] at hz₁ hz₂
      exact hne (congrArg Sum.inl (Subtype.ext (hz₁.symm.trans (hmul.trans hz₂))))
  let S : GeneralizedDihedral G → Finset Idx := fun w ↦
    Finset.univ.filter fun α ↦ (rep α).1 * (rep α).2 = w
  have hsum_idx : Fintype.card Idx = ∑ w ∈ A * A, #(S w) := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun α _ ↦
      Finset.mul_mem_mul (hrep_mem α).1 (hrep_mem α).2
  let P : Finset (Idx × Idx) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ (rep p.1).1 * (rep p.1).2 = (rep p.2).1 * (rep p.2).2
  have hP_eq : P = (A * A).biUnion (fun w ↦ (S w).offDiag) := by
    ext ⟨α, β⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_offDiag, S]
    exact ⟨fun ⟨hne, hm⟩ ↦ ⟨(rep α).1 * (rep α).2, Finset.mul_mem_mul (hrep_mem α).1
      (hrep_mem α).2, rfl, hm.symm, hne⟩, fun ⟨_, _, hα, hβ, hne⟩ ↦ ⟨hne, hα.trans hβ.symm⟩⟩
  have hdisj_off : ((A * A : Finset _) : Set (GeneralizedDihedral G)).PairwiseDisjoint
      (fun w ↦ (S w).offDiag) := by
    intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨α, β⟩ h1 h2
    simp only [Finset.mem_offDiag, S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hP_card : #P = ∑ w ∈ A * A, (#(S w) * #(S w) - #(S w)) := by
    rw [hP_eq, Finset.card_biUnion hdisj_off]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.offDiag_card (S w)
  have hP_le : #P ≤ #(nonredundantCollisions A) := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ ((rep p.1).1, (rep p.1).2, (rep p.2).1, (rep p.2).2)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, mem_nonredundantCollisions_iff, isCollision_iff]
      exact ⟨(hrep_mem p.1).1, (hrep_mem p.1).2, (hrep_mem p.2).1, (hrep_mem p.2).2,
        hp.2.2, hrep_nonred hp.2.1 hp.2.2⟩
    · intro p₁ _ p₂ _ heq; simp only [Prod.mk.injEq] at heq
      exact Prod.ext
        (hrep_inj (Prod.ext heq.1 heq.2.1)) (hrep_inj (Prod.ext heq.2.2.1 heq.2.2.2))
  have hnat_ineq : 2 * Fintype.card Idx ≤ 2 * #(A * A) + #(nonredundantCollisions A) := by
    have hsum_le : ∑ w ∈ A * A, 2 * #(S w) ≤ ∑ w ∈ A * A, (2 + (#(S w) * #(S w) - #(S w))) :=
      Finset.sum_le_sum fun w _ ↦ by
        nlinarith [Nat.sub_add_cancel (Nat.le_mul_self #(S w))]
    rw [← Finset.mul_sum, ← hsum_idx, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← hP_card, mul_comm #(A * A) 2] at hsum_le
    exact hsum_le.trans (Nat.add_le_add_left hP_le _)
  have hreal : (Fintype.card Idx : ℝ) ≤ (#(A * A) : ℝ) + collisionHalfCount A := by
    rw [collisionHalfCount_def]
    have hcast : (2 * Fintype.card Idx : ℝ) ≤ (2 * #(A * A) + #(nonredundantCollisions A) : ℝ) :=
      by exact_mod_cast hnat_ineq
    linarith
  have hR_eq : #R = #A - #F := by
    dsimp only [R, F]; have := card_genRotPart_add_card_genReflPart A; omega
  rw [hIdx_card, hR_eq] at hreal; push_cast at hreal ⊢; exact hreal

/-- Deterministic collision-MSTD criterion (`withcol`). -/
theorem isMulDominant_of_collision_bound (A : Finset (GeneralizedDihedral G))
    (hk1 : 1 ≤ #(genReflPart A)) (hkm : #(genReflPart A) < #A)
    (hcol : 3 * (#(genReflPart A) : ℝ) ^ 2 - 4 * (#A : ℝ) * (#(genReflPart A) : ℝ) +
      (#A : ℝ) ^ 2 + 2 * collisionHalfCount A ≤ 0) : A.IsMulDominant := by
  rw [Finset.isMulDominant_iff]
  have hdiv_le : (#(A / A) : ℝ) ≤ (#(genReflPart A / genReflPart A) : ℝ) +
      ((#A - #(genReflPart A) : ℕ) : ℝ) * ((#A - #(genReflPart A) - 1 : ℕ) : ℝ) +
      ((#A - #(genReflPart A) : ℕ) : ℝ) * (#(genReflPart A) : ℝ) := by
    exact_mod_cast card_div_self_le_of_nonempty_genReflPart A hk1
  have hmul_ge := card_mul_self_add_collisionHalfCount_ge A
  let r : ℕ := #A - #(genReflPart A)
  have hr_pos : 1 ≤ r := by omega
  have hr_cast : (r : ℝ) = (#A : ℝ) - (#(genReflPart A) : ℝ) := Nat.cast_sub hkm.le
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr_pos, Nat.cast_one]
  have hchoose : ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have h2 : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by
      congr 1; rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    push_cast [hr1_cast] at h2; linarith
  have hdiff_lt : (#(A / A) : ℝ) < (#(A * A) : ℝ) := by
    have hrR : (1 : ℝ) ≤ (#A : ℝ) - (#(genReflPart A) : ℝ) := by
      rw [← hr_cast]; exact_mod_cast hr_pos
    have h_alg : 2 * ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * (#(genReflPart A) : ℝ)) <
        2 * (((r.choose 2 : ℕ) : ℝ) + (r : ℝ) +
          2 * (r : ℝ) * (#(genReflPart A) : ℝ) - collisionHalfCount A) := by
      rw [hchoose, hr_cast]; nlinarith
    dsimp only [r] at h_alg; push_cast at hmul_ge; rw [hr1_cast] at hdiv_le; linarith
  exact_mod_cast hdiff_lt

/-- `5m/12 ≤ k ≤ 11m/12` window criterion (`withcol3`). -/
theorem isMulDominant_of_five_twelfths_bound (A : Finset (GeneralizedDihedral G))
    (hm : 6 ≤ #A) (hlo : 5 * #A ≤ 12 * #(genReflPart A))
    (hhi : 12 * #(genReflPart A) ≤ 11 * #A)
    (hcol : collisionHalfCount A ≤ (7 / 96 : ℝ) * (#A : ℝ) ^ 2) : A.IsMulDominant := by
  refine isMulDominant_of_collision_bound A (by omega) (by omega) ?_
  have hloR : 5 * (#A : ℝ) ≤ 12 * (#(genReflPart A) : ℝ) := by exact_mod_cast hlo
  have hhiR : 12 * (#(genReflPart A) : ℝ) ≤ 11 * (#A : ℝ) := by exact_mod_cast hhi
  have hprod : (12 * (#(genReflPart A) : ℝ) - 5 * (#A : ℝ)) *
      (12 * (#(genReflPart A) : ℝ) - 11 * (#A : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Symmetric `(1/2 ± ε₁) * m` window criterion for Theorems `largen` and `evensmallerm`. -/
theorem isMulDominant_of_eps_window (A : Finset (GeneralizedDihedral G))
    {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₆ : ε₁ < 1 / 6) (hm : 1 ≤ #A)
    (hlo : (1 / 2 - ε₁) * (#A : ℝ) ≤ (#(genReflPart A) : ℝ))
    (hhi : (#(genReflPart A) : ℝ) ≤ (1 / 2 + ε₁) * (#A : ℝ))
    (hcol : collisionHalfCount A ≤ (1 / 8 - ε₁ / 2 - 3 * ε₁ ^ 2 / 2) * (#A : ℝ) ^ 2) :
    A.IsMulDominant := by
  have hmR : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < (#(genReflPart A) : ℝ) := by nlinarith
  have hk1 : 1 ≤ #(genReflPart A) := by
    by_contra hk0
    have hk_eq : #(genReflPart A) = 0 := by omega
    rw [hk_eq, Nat.cast_zero] at hk_pos; exact lt_irrefl 0 hk_pos
  have hk_lt_mR : (#(genReflPart A) : ℝ) < (#A : ℝ) := by nlinarith
  refine isMulDominant_of_collision_bound A hk1 (by exact_mod_cast hk_lt_mR) ?_
  have hprod : 3 * ((#(genReflPart A) : ℝ) - (1 / 2 - ε₁) * (#A : ℝ)) *
      ((#(genReflPart A) : ℝ) - (5 / 6 + ε₁) * (#A : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (by linarith)) (by nlinarith)
  linarith

end DeterministicCriterion

/-! ### 3. Triples Partition `T₁..T₇` and Lemma `1overn` -/

section TriplesAndExpectation

/-- A triple `(a, b, c)` is *redundant* if `(a, b, c, c⁻¹ * a * b)` is a redundant quadruple. -/
def IsRedundantTriple {G : Type*} [CommGroup G] (a b c : GeneralizedDihedral G) : Prop :=
  IsRedundantQuad a b c (c⁻¹ * a * b)

/-- Characterization of `IsRedundantTriple`. -/
@[simp, grind =]
theorem isRedundantTriple_iff {G : Type*} [CommGroup G] (a b c : GeneralizedDihedral G) :
    IsRedundantTriple a b c ↔ IsRedundantQuad a b c (c⁻¹ * a * b) := by rfl

/-- Explicit parity/equality characterization of `IsRedundantTriple a b c`. -/
theorem isRedundantTriple_iff_explicit {G : Type*} [CommGroup G] (a b c : GeneralizedDihedral G) :
    IsRedundantTriple a b c ↔
      a = c ∨ (a.right ≠ 1 ∧ b.right ≠ 1 ∧ c.right ≠ 1) ∨
        (b = c ∧ a.right = 1 ∧ b.right = 1) := by
  rw [isRedundantTriple_iff, isRedundantQuad_iff_parity]
  constructor
  · rintro (⟨hac, _⟩ | ⟨_, hbc, ha, hb⟩ | ⟨ha, hb, hc, _⟩)
    · exact Or.inl hac
    · exact Or.inr (Or.inr ⟨hbc, ha, hb⟩)
    · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
  · rintro (rfl | ⟨ha, hb, hc⟩ | ⟨rfl, ha, hb⟩)
    · exact Or.inl ⟨rfl, by simp⟩
    · refine Or.inr (Or.inr ⟨ha, hb, hc, ?_⟩)
      have hae : a = GeneralizedDihedral.refl a.left :=
        SemidirectProduct.ext rfl (right_ne_one_eq_ofAdd_one a.right ha)
      have hbe : b = GeneralizedDihedral.refl b.left :=
        SemidirectProduct.ext rfl (right_ne_one_eq_ofAdd_one b.right hb)
      have hce : c = GeneralizedDihedral.refl c.left :=
        SemidirectProduct.ext rfl (right_ne_one_eq_ofAdd_one c.right hc)
      rw [hce, hae, hbe]
      simp [show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]
    · refine Or.inr (Or.inl ⟨?_, rfl, ha, hb⟩)
      rw [(SemidirectProduct.ext rfl ha : a = GeneralizedDihedral.rot a.left),
        (SemidirectProduct.ext rfl hb : b = GeneralizedDihedral.rot b.left)]
      simp

/-- The finset of non-redundant triples in `(GeneralizedDihedral G)^3`. -/
noncomputable def nonredundantTriples (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  @Finset.filter _ (fun t ↦ ¬ IsRedundantTriple t.1 t.2.1 t.2.2) (Classical.decPred _) Finset.univ

/-- Membership characterization for `nonredundantTriples G`. -/
@[simp, grind =]
theorem mem_nonredundantTriples_iff {G : Type*} [CommGroup G] [Fintype G]
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G} :
    t ∈ nonredundantTriples G ↔ ¬ IsRedundantTriple t.1 t.2.1 t.2.2 := by
  rw [nonredundantTriples]; simp

/-- Indicator `χ(A, t)` taking `1` when `c⁻¹ * a * b ∈ A` and `0` otherwise. -/
noncomputable def tripleChi {G : Type*} [CommGroup G] (A : Finset (GeneralizedDihedral G))
    (t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) : ℝ :=
  @ite ℝ (t.2.2⁻¹ * t.1 * t.2.1 ∈ A) (Classical.propDecidable _) 1 0

/-- Characterization of `tripleChi` with any `Decidable` instance on `A`. -/
@[simp, grind =]
theorem tripleChi_eq_ite {G : Type*} [CommGroup G] (A : Finset (GeneralizedDihedral G))
    (t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G)
    [Decidable (t.2.2⁻¹ * t.1 * t.2.1 ∈ A)] :
    tripleChi A t = if t.2.2⁻¹ * t.1 * t.2.1 ∈ A then 1 else 0 := by
  rw [tripleChi]; split_ifs <;> rfl

/-- Sum of `tripleChi A` over non-redundant triples inside `A^3` equals `2 * collisionHalfCount A`.
-/
theorem sum_tripleChi_eq_two_mul_collisionHalfCount {G : Type*} [CommGroup G] [Fintype G]
    (A : Finset (GeneralizedDihedral G)) :
    ∑ t ∈ @Finset.filter _ (fun t ↦ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A)
        (Classical.decPred _) (nonredundantTriples G), tripleChi A t =
      2 * collisionHalfCount A := by
  classical
  rw [two_mul_collisionHalfCount, Finset.sum_filter]
  let S := (nonredundantTriples G).filter
    fun t ↦ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.2.2⁻¹ * t.1 * t.2.1 ∈ A
  have hsum : ∑ t ∈ nonredundantTriples G,
      (if t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.2.2⁻¹ * t.1 * t.2.1 ∈ A then (1 : ℝ) else 0) =
        (#S : ℝ) := by rw [Finset.sum_boole]
  have hcongr : ∑ t ∈ nonredundantTriples G,
      @ite ℝ (t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A)
        (@Classical.decPred _ (fun t ↦ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A) t) (tripleChi A t) 0 =
      (#S : ℝ) := by
    rw [← hsum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [tripleChi_eq_ite]; split_ifs <;> tauto
  rw [hcongr]; congr 1
  refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1))
    (fun t ht ↦ by
      simp only [S, Finset.mem_filter, mem_nonredundantTriples_iff,
        mem_nonredundantCollisions_iff, isCollision_iff, isRedundantTriple_iff] at ht ⊢
      exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, by group, ht.1⟩)
    (fun _ _ _ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))
    (fun q hq ↦ by
      rw [mem_nonredundantCollisions_iff, isCollision_iff] at hq
      have hd : q.2.2.1⁻¹ * q.1 * q.2.1 = q.2.2.2 := by
        calc q.2.2.1⁻¹ * q.1 * q.2.1 = q.2.2.1⁻¹ * (q.1 * q.2.1) := by group
          _ = q.2.2.1⁻¹ * (q.2.2.1 * q.2.2.2) := by rw [hq.2.2.2.2.1]
          _ = q.2.2.2 := by group
      refine ⟨(q.1, q.2.1, q.2.2.1), Finset.mem_filter.mpr ⟨mem_nonredundantTriples_iff.mpr
        (by rw [isRedundantTriple_iff, hd]; exact hq.2.2.2.2.2),
        hq.1, hq.2.1, hq.2.2.1, hd ▸ hq.2.2.2.1⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hd))⟩)

private noncomputable def filterTriple {G : Type*} [CommGroup G] [Fintype G]
    (P : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G → Prop) :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  @Finset.filter _ P (Classical.decPred _) (nonredundantTriples G)

private lemma mem_filterTriple_iff {G : Type*} [CommGroup G] [Fintype G]
    {P : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G → Prop}
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G} :
    t ∈ filterTriple P ↔ t ∈ nonredundantTriples G ∧ P t := by
  rw [filterTriple]; exact @Finset.mem_filter _ P (Classical.decPred P) (nonredundantTriples G) t

private lemma filterTriple_subset {G : Type*} [CommGroup G] [Fintype G]
    (P : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G → Prop) :
    filterTriple P ⊆ nonredundantTriples G := by
  rw [filterTriple]; exact @Finset.filter_subset _ P (Classical.decPred P) (nonredundantTriples G)

/-- First piece `T₁` of `nonredundantTriples G`: `a, b, c, c⁻¹ * a * b` all distinct. -/
noncomputable def triplePart1 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦ let d := t.2.2⁻¹ * t.1 * t.2.1
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.1 ≠ d ∧ t.2.1 ≠ t.2.2 ∧ t.2.1 ≠ d ∧ t.2.2 ≠ d)

/-- Second piece `T₂` of `nonredundantTriples G`: `a = b` with `a, c, c⁻¹ * a * b` distinct. -/
noncomputable def triplePart2 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦ let d := t.2.2⁻¹ * t.1 * t.2.1
    t.1 = t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.1 ≠ d ∧ t.2.2 ≠ d)

/-- Third piece `T₃` of `nonredundantTriples G`: `b = c` with `a, c, c⁻¹ * a * b` distinct. -/
noncomputable def triplePart3 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦ let d := t.2.2⁻¹ * t.1 * t.2.1
    t.2.1 = t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 ≠ d ∧ t.2.2 ≠ d)

/-- Fourth piece `T₄` of `nonredundantTriples G`: `c⁻¹ * a * b = a` with `a, b, c` distinct. -/
noncomputable def triplePart4 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦ t.2.2⁻¹ * t.1 * t.2.1 = t.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

/-- Fifth piece `T₅` of `nonredundantTriples G`: `c⁻¹ * a * b = c` with `a, b, c` distinct. -/
noncomputable def triplePart5 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦
    t.2.2⁻¹ * t.1 * t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

/-- Sixth piece `T₆` of `nonredundantTriples G`: `b = c`, `a = c⁻¹ * a * b`, `a ≠ c`. -/
noncomputable def triplePart6 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦ t.2.1 = t.2.2 ∧ t.1 = t.2.2⁻¹ * t.1 * t.2.1 ∧ t.1 ≠ t.2.2)

/-- Seventh piece `T₇` of `nonredundantTriples G`: `a = b`, `c = c⁻¹ * a * b`, `a ≠ c`. -/
noncomputable def triplePart7 (G : Type*) [CommGroup G] [Fintype G] :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  filterTriple (fun t ↦ t.1 = t.2.1 ∧ t.2.2 = t.2.2⁻¹ * t.1 * t.2.1 ∧ t.1 ≠ t.2.2)

/-- Indexed family `Fin 7 → Finset (...)` for the seven parts `T₁..T₇`. -/
noncomputable def triplePartAt (G : Type*) [CommGroup G] [Fintype G] (i : Fin 7) :
    Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :=
  match i.1 with
  | 0 => triplePart1 G | 1 => triplePart2 G | 2 => triplePart3 G | 3 => triplePart4 G
  | 4 => triplePart5 G | 5 => triplePart6 G | _ => triplePart7 G

/-- Identification of `triplePartAt G 0` with `triplePart1 G`. -/
@[simp] theorem triplePartAt_zero (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 0 = triplePart1 G := by unfold triplePartAt; rfl

/-- Identification of `triplePartAt G 1` with `triplePart2 G`. -/
@[simp] theorem triplePartAt_one (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 1 = triplePart2 G := by unfold triplePartAt; rfl

/-- Identification of `triplePartAt G 2` with `triplePart3 G`. -/
@[simp] theorem triplePartAt_two (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 2 = triplePart3 G := by unfold triplePartAt; rfl

/-- Identification of `triplePartAt G 3` with `triplePart4 G`. -/
@[simp] theorem triplePartAt_three (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 3 = triplePart4 G := by unfold triplePartAt; rfl

/-- Identification of `triplePartAt G 4` with `triplePart5 G`. -/
@[simp] theorem triplePartAt_four (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 4 = triplePart5 G := by unfold triplePartAt; rfl

/-- Identification of `triplePartAt G 5` with `triplePart6 G`. -/
@[simp] theorem triplePartAt_five (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 5 = triplePart6 G := by unfold triplePartAt; rfl

/-- Identification of `triplePartAt G 6` with `triplePart7 G`. -/
@[simp] theorem triplePartAt_six (G : Type*) [CommGroup G] [Fintype G] :
    triplePartAt G 6 = triplePart7 G := by unfold triplePartAt; rfl

private noncomputable def partTag {G : Type*} [CommGroup G]
    (t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :
    Bool × Bool × Bool × Bool := by
  classical
  let d := t.2.2⁻¹ * t.1 * t.2.1
  exact (decide (t.1 = t.2.1), decide (t.2.1 = t.2.2), decide (d = t.1), decide (d = t.2.2))

private def expectedTag : Fin 7 → Bool × Bool × Bool × Bool
  | 0 => (false, false, false, false) | 1 => (true, false, false, false)
  | 2 => (false, true, false, false)  | 3 => (false, false, true, false)
  | 4 => (false, false, false, true)  | 5 => (false, true, true, false)
  | 6 => (true, false, false, true)

private lemma partTag_eq_expectedTag {G : Type*} [CommGroup G] [Fintype G] {i : Fin 7}
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G}
    (ht : t ∈ triplePartAt G i) : partTag t = expectedTag i := by
  classical
  fin_cases i
  · change t ∈ triplePart1 G at ht; rw [triplePart1, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_false_iff_not]
    exact ⟨h.1, h.2.2.2.1, h.2.2.1.symm, h.2.2.2.2.2.symm⟩
  · change t ∈ triplePart2 G at ht; rw [triplePart2, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨h.1, by rw [← h.1]; exact h.2.1, h.2.2.1.symm, h.2.2.2.symm⟩
  · change t ∈ triplePart3 G at ht; rw [triplePart3, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun e ↦ h.2.1 (e.trans h.1), h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  · change t ∈ triplePart4 G at ht; rw [triplePart4, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨h.2.1, h.2.2.2, h.1, fun e ↦ h.2.2.1 (h.1.symm.trans e)⟩
  · change t ∈ triplePart5 G at ht; rw [triplePart5, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨h.2.1, h.2.2.2, fun e ↦ h.2.2.1 (e.symm.trans h.1), h.1⟩
  · change t ∈ triplePart6 G at ht; rw [triplePart6, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun e ↦ h.2.2 (e.trans h.1), h.1, h.2.1.symm, fun e ↦ h.2.2 (h.2.1.trans e)⟩
  · change t ∈ triplePart7 G at ht; rw [triplePart7, mem_filterTriple_iff] at ht
    rcases ht with ⟨_, h⟩; dsimp [partTag, expectedTag]
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨h.1, fun e ↦ h.2.2 (h.1.trans e), fun e ↦ h.2.2 (e.symm.trans h.2.1.symm), h.2.1.symm⟩

/-- The seven triple parts `T₁..T₇` are pairwise disjoint. -/
theorem pairwiseDisjoint_triplePartAt (G : Type*) [CommGroup G] [Fintype G] :
    ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint (triplePartAt G) := by
  intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro t hti htj
  have heq : expectedTag i = expectedTag j :=
    (partTag_eq_expectedTag hti).symm.trans (partTag_eq_expectedTag htj)
  exact hij (by revert heq; fin_cases i <;> fin_cases j <;> decide)

private lemma triple_ne_of_mem {G : Type*} [CommGroup G] [Fintype G]
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G}
    (ht : t ∈ nonredundantTriples G) : t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2⁻¹ * t.1 * t.2.1 := by
  rw [mem_nonredundantTriples_iff, isRedundantTriple_iff_explicit] at ht
  refine ⟨fun h ↦ ht (Or.inl h), fun h ↦ ht (Or.inl ?_)⟩
  have h1 : t.2.2⁻¹ * t.1 = 1 := by
    simpa [mul_assoc] using (mul_right_cancel (b := t.2.1) (by simpa [one_mul] using h.symm))
  exact (inv_mul_eq_one.mp h1).symm

/-- The seven triple parts `T₁..T₇` partition `nonredundantTriples G`. -/
theorem nonredundantTriples_eq_biUnion (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    nonredundantTriples G = (Finset.univ : Finset (Fin 7)).biUnion (triplePartAt G) := by
  ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
  · intro ht; obtain ⟨hac, hbd⟩ := triple_ne_of_mem ht
    by_cases hab : t.1 = t.2.1 <;> by_cases hbc : t.2.1 = t.2.2 <;>
      by_cases hda : t.2.2⁻¹ * t.1 * t.2.1 = t.1 <;> by_cases hdc : t.2.2⁻¹ * t.1 * t.2.1 = t.2.2
    all_goals try first
      | exact absurd (hab.trans hbc) hac
      | exact absurd (hda.symm.trans hdc) hac
      | exact absurd (hab.symm.trans hda.symm) hbd
      | exact absurd (hbc.trans hdc.symm) hbd
    · exact ⟨6, by
        rw [triplePartAt_six, triplePart7, mem_filterTriple_iff]
        exact ⟨ht, hab, hdc.symm, hac⟩⟩
    · exact ⟨1, by
        rw [triplePartAt_one, triplePart2, mem_filterTriple_iff]
        exact ⟨ht, hab, hac, Ne.symm hda, Ne.symm hdc⟩⟩
    · exact ⟨5, by
        rw [triplePartAt_five, triplePart6, mem_filterTriple_iff]
        exact ⟨ht, hbc, hda.symm, hac⟩⟩
    · exact ⟨2, by
        rw [triplePartAt_two, triplePart3, mem_filterTriple_iff]
        exact ⟨ht, hbc, hac, Ne.symm hda, Ne.symm hdc⟩⟩
    · exact ⟨3, by
        rw [triplePartAt_three, triplePart4, mem_filterTriple_iff]
        exact ⟨ht, hda, hab, hac, hbc⟩⟩
    · exact ⟨4, by
        rw [triplePartAt_four, triplePart5, mem_filterTriple_iff]
        exact ⟨ht, hdc, hab, hac, hbc⟩⟩
    · exact ⟨0, by
        rw [triplePartAt_zero, triplePart1, mem_filterTriple_iff]
        exact ⟨ht, hab, hac, Ne.symm hda, hbc, hbd, Ne.symm hdc⟩⟩
  · rintro ⟨i, hti⟩
    fin_cases i
    · change t ∈ triplePart1 G at hti; rw [triplePart1, mem_filterTriple_iff] at hti; exact hti.1
    · change t ∈ triplePart2 G at hti; rw [triplePart2, mem_filterTriple_iff] at hti; exact hti.1
    · change t ∈ triplePart3 G at hti; rw [triplePart3, mem_filterTriple_iff] at hti; exact hti.1
    · change t ∈ triplePart4 G at hti; rw [triplePart4, mem_filterTriple_iff] at hti; exact hti.1
    · change t ∈ triplePart5 G at hti; rw [triplePart5, mem_filterTriple_iff] at hti; exact hti.1
    · change t ∈ triplePart6 G at hti; rw [triplePart6, mem_filterTriple_iff] at hti; exact hti.1
    · change t ∈ triplePart7 G at hti; rw [triplePart7, mem_filterTriple_iff] at hti; exact hti.1

/-- Decomposition of sums over `nonredundantTriples G` into the seven parts `T₁..T₇`. -/
theorem sum_nonredundantTriples_eq {G : Type*} [CommGroup G] [Fintype G]
    (f : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G → ℝ) :
    ∑ t ∈ nonredundantTriples G, f t =
      ∑ t ∈ triplePart1 G, f t + ∑ t ∈ triplePart2 G, f t +
        ∑ t ∈ triplePart3 G, f t + ∑ t ∈ triplePart4 G, f t +
        ∑ t ∈ triplePart5 G, f t + ∑ t ∈ triplePart6 G, f t +
        ∑ t ∈ triplePart7 G, f t := by
  classical
  rw [nonredundantTriples_eq_biUnion G, Finset.sum_biUnion (pairwiseDisjoint_triplePartAt G),
    Fin.sum_univ_seven]
  simp only [triplePartAt_zero, triplePartAt_one, triplePartAt_two, triplePartAt_three,
    triplePartAt_four, triplePartAt_five, triplePartAt_six]

/-- Upper bound `#(triplePart1 G) ≤ 7 * (Fintype.card G) ^ 3`. -/
theorem card_triplePart1_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart1 G) ≤ 7 * (Fintype.card G) ^ 3 := by
  classical
  let allFlips := (Finset.univ : Finset (GeneralizedDihedral G × GeneralizedDihedral G ×
    GeneralizedDihedral G)).filter fun t ↦ t.1.right ≠ 1 ∧ t.2.1.right ≠ 1 ∧ t.2.2.right ≠ 1
  have hdisj : Disjoint (nonredundantTriples G) allFlips := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [mem_nonredundantTriples_iff, isRedundantTriple_iff_explicit] at ht1
    exact ht1 (Or.inr (Or.inl (Finset.mem_filter.mp ht2).2))
  have hflips : (Fintype.card G) ^ 3 ≤ #allFlips := by
    rw [show (Fintype.card G) ^ 3 = #(Finset.univ : Finset (G × G × G)) by simp [pow_three]]
    refine Finset.card_le_card_of_injOn (fun p ↦ (GeneralizedDihedral.refl p.1,
        GeneralizedDihedral.refl p.2.1, GeneralizedDihedral.refl p.2.2))
      (fun _ _ ↦ by
        have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
        simp [allFlips, hne])
      (fun _ _ _ _ h ↦ by
        simp only [Prod.mk.injEq, GeneralizedDihedral.refl_inj] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have htot : #(nonredundantTriples G) + #allFlips ≤ 8 * (Fintype.card G) ^ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_univ (nonredundantTriples G ∪ allFlips)
    simp only [Fintype.card_prod, GeneralizedDihedral.card_eq_two_mul] at hle; linarith
  have hsub : #(triplePart1 G) ≤ #(nonredundantTriples G) :=
    Finset.card_le_card (filterTriple_subset _)
  omega

private lemma card_le_four_sq_of_injOn {G : Type*} [CommGroup G] [Fintype G]
    (S : Finset (GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G))
    (hinj : Set.InjOn (fun t : GeneralizedDihedral G × GeneralizedDihedral G ×
      GeneralizedDihedral G ↦ (t.1, t.2.2)) (S : Set _)) :
    #S ≤ 4 * (Fintype.card G) ^ 2 := by
  have hle : #S ≤ #(Finset.univ : Finset (GeneralizedDihedral G × GeneralizedDihedral G)) :=
    Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.2))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simp only [Finset.card_univ, Fintype.card_prod, GeneralizedDihedral.card_eq_two_mul] at hle
  linarith

/-- Upper bound `#(triplePart2 G) ≤ 4 * (Fintype.card G) ^ 2`. -/
theorem card_triplePart2_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart2 G) ≤ 4 * (Fintype.card G) ^ 2 := by
  refine card_le_four_sq_of_injOn (triplePart2 G) fun t₁ ht₁ t₂ ht₂ h ↦ ?_
  have h1 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₁)).2.1
  have h2 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₂)).2.1
  rw [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (h1.symm.trans (h.1.trans h2)) h.2)

/-- Upper bound `#(triplePart3 G) ≤ 4 * (Fintype.card G) ^ 2`. -/
theorem card_triplePart3_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart3 G) ≤ 4 * (Fintype.card G) ^ 2 := by
  refine card_le_four_sq_of_injOn (triplePart3 G) fun t₁ ht₁ t₂ ht₂ h ↦ ?_
  have h1 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₁)).2.1
  have h2 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₂)).2.1
  rw [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (h1.trans (h.2.trans h2.symm)) h.2)

/-- Upper bound `#(triplePart4 G) ≤ 4 * (Fintype.card G) ^ 2`. -/
theorem card_triplePart4_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart4 G) ≤ 4 * (Fintype.card G) ^ 2 := by
  refine card_le_four_sq_of_injOn (triplePart4 G) fun t₁ ht₁ t₂ ht₂ h ↦ ?_
  have h1 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₁)).2.1
  have h2 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₂)).2.1
  rw [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext
    (mul_left_cancel (a := t₁.2.2⁻¹ * t₁.1) (by conv_lhs => rw [h1, h.1, ← h2, ← h.1, ← h.2])) h.2)

/-- Upper bound `#(triplePart5 G) ≤ 4 * (Fintype.card G) ^ 2`. -/
theorem card_triplePart5_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart5 G) ≤ 4 * (Fintype.card G) ^ 2 := by
  refine card_le_four_sq_of_injOn (triplePart5 G) fun t₁ ht₁ t₂ ht₂ h ↦ ?_
  have h1 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₁)).2.1
  have h2 := (mem_filterTriple_iff.mp (Finset.mem_coe.mp ht₂)).2.1
  rw [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext
    (mul_left_cancel (a := t₁.2.2⁻¹ * t₁.1) (by conv_lhs => rw [h1, h.2, ← h2, ← h.1, ← h.2])) h.2)

/-- Upper bound `#(triplePart6 G) ≤ 2 * Fintype.card G * orderAtMostTwoCount G`. -/
theorem card_triplePart6_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart6 G) ≤ 2 * Fintype.card G * orderAtMostTwoCount G := by
  classical
  let Tor := {g : G // g ^ 2 = 1}; let Target := (G × Tor) ⊕ (G × Tor)
  have hTor : Fintype.card Tor = orderAtMostTwoCount G := by
    rw [orderAtMostTwoCount_eq_card_sq_eq_one_dec, Fintype.card_subtype]
  have hTarget : Fintype.card Target = 2 * Fintype.card G * orderAtMostTwoCount G := by
    simp only [Target, Fintype.card_sum, Fintype.card_prod, hTor]; ring
  let inv : Target → GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G := fun
    | .inl (g₂, g₁) => (GeneralizedDihedral.rot g₁.1, GeneralizedDihedral.refl g₂,
        GeneralizedDihedral.refl g₂)
    | .inr (g₁, g₂) => (GeneralizedDihedral.refl g₁, GeneralizedDihedral.rot g₂.1,
        GeneralizedDihedral.rot g₂.1)
  have hsurj : ∀ t ∈ triplePart6 G, ∃ y : Target, inv y = t := by
    intro t ht
    rw [triplePart6, mem_filterTriple_iff, mem_nonredundantTriples_iff,
      isRedundantTriple_iff_explicit] at ht
    rcases ht with ⟨hnot, hbc, had, _⟩
    rcases GeneralizedDihedral.eq_rot_or_refl t.1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases GeneralizedDihedral.eq_rot_or_refl t.2.2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact absurd (Or.inr (Or.inr ⟨hbc, by simp [ha], by simp [hbc, hc]⟩)) hnot
    · have hsq : a ^ 2 = 1 := by
        rw [ha, hbc, hc] at had
        simp only [GeneralizedDihedral.inv_refl, GeneralizedDihedral.refl_mul_rot,
          GeneralizedDihedral.refl_mul_refl, GeneralizedDihedral.rot_inj] at had
        have hinv : a = a⁻¹ := by
          rw [mul_assoc, mul_left_comm, mul_inv_cancel, mul_one] at had; exact had
        rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel a
      exact ⟨Sum.inl (c, ⟨a, hsq⟩), Prod.ext ha.symm (Prod.ext (hbc.trans hc).symm hc.symm)⟩
    · have hsq : c ^ 2 = 1 := by
        rw [ha, hbc, hc] at had
        simp only [GeneralizedDihedral.rot_inv, GeneralizedDihedral.rot_mul_refl,
          GeneralizedDihedral.refl_mul_rot, GeneralizedDihedral.refl_inj] at had
        have h1 : a * 1 = a * (c⁻¹ * c⁻¹) := by
          rw [mul_one]; conv_lhs => rw [had]; rw [mul_comm c⁻¹ a, mul_assoc]
        have hinv2 : (c⁻¹) ^ 2 = 1 := by rw [sq]; exact (mul_left_cancel h1).symm
        simpa [inv_pow] using hinv2
      exact ⟨Sum.inr (a, ⟨c, hsq⟩), Prod.ext ha.symm (Prod.ext (hbc.trans hc).symm hc.symm)⟩
    · exact absurd (Or.inr (Or.inl ⟨by simp [ha], by simp [hbc, hc], by simp [hc]⟩)) hnot
  let fwd : ↥(triplePart6 G) → Target := fun t ↦ Classical.choose (hsurj t.1 t.2)
  have hfwd_inj : Function.Injective fwd := fun t₁ t₂ h ↦ Subtype.ext
    ((Classical.choose_spec (hsurj t₁.1 t₁.2)).symm.trans
      (by change inv (fwd t₁) = _; rw [h]; exact Classical.choose_spec (hsurj t₂.1 t₂.2)))
  exact (Fintype.card_coe _).symm.trans_le
    ((Fintype.card_le_of_injective fwd hfwd_inj).trans_eq hTarget)

/-- Upper bound `#(triplePart7 G) ≤ 3 * Fintype.card G * orderAtMostTwoCount G`. -/
theorem card_triplePart7_le (G : Type*) [CommGroup G] [Fintype G] :
    #(triplePart7 G) ≤ 3 * Fintype.card G * orderAtMostTwoCount G := by
  classical
  let Tor := {g : G // g ^ 2 = 1}; let NonTor := {g : G // g ^ 2 ≠ 1}
  let Target := (Tor × (G ⊕ Tor)) ⊕ (NonTor × Tor) ⊕ (G × Tor)
  have hTor : Fintype.card Tor = orderAtMostTwoCount G := by
    rw [orderAtMostTwoCount_eq_card_sq_eq_one_dec, Fintype.card_subtype]
  have hNonTor : Fintype.card NonTor = Fintype.card G - orderAtMostTwoCount G := by
    rw [orderAtMostTwoCount_eq_card_sq_eq_one_dec, Fintype.card_subtype]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (p := fun g ↦ g ^ 2 = 1)
    rw [Finset.card_univ] at hsplit; simp only [ne_eq] at *; omega
  have hj_le : orderAtMostTwoCount G ≤ Fintype.card G := by
    rw [orderAtMostTwoCount_eq_card_sq_eq_one_dec]
    exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hTarget : Fintype.card Target = 3 * Fintype.card G * orderAtMostTwoCount G := by
    simp only [Target, Fintype.card_sum, Fintype.card_prod, hTor, hNonTor]; zify [hj_le]; ring
  let inv : Target → GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G := fun
    | .inl (g₁, .inl g₂) => (GeneralizedDihedral.rot g₁.1, GeneralizedDihedral.rot g₁.1,
        GeneralizedDihedral.refl g₂)
    | .inl (g₁, .inr g₂) => (GeneralizedDihedral.rot g₁.1, GeneralizedDihedral.rot g₁.1,
        GeneralizedDihedral.rot g₂.1)
    | .inr (.inl (g₁, h)) => (GeneralizedDihedral.rot g₁.1, GeneralizedDihedral.rot g₁.1,
        GeneralizedDihedral.rot (h.1 * g₁.1))
    | .inr (.inr (g₁, g₂)) => (GeneralizedDihedral.refl g₁, GeneralizedDihedral.refl g₁,
        GeneralizedDihedral.rot g₂.1)
  have hsurj : ∀ t ∈ triplePart7 G, ∃ y : Target, inv y = t := by
    intro t ht
    rw [triplePart7, mem_filterTriple_iff, mem_nonredundantTriples_iff,
      isRedundantTriple_iff_explicit] at ht
    rcases ht with ⟨hnot, hab, hcd, _⟩
    have hsq_eq : t.2.2 * t.2.2 = t.1 * t.1 := by
      calc t.2.2 * t.2.2 = t.2.2 * (t.2.2⁻¹ * t.1 * t.2.1) := by rw [← hcd]
        _ = t.1 * t.1 := by rw [← hab, ← mul_assoc, mul_inv_cancel_left]
    rcases GeneralizedDihedral.eq_rot_or_refl t.1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases GeneralizedDihedral.eq_rot_or_refl t.2.2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [ha, hc, GeneralizedDihedral.rot_mul_rot, GeneralizedDihedral.rot_mul_rot,
        GeneralizedDihedral.rot_inj] at hsq_eq
      by_cases hasq : a ^ 2 = 1
      · exact ⟨Sum.inl (⟨a, hasq⟩, Sum.inr ⟨c, by rw [sq, hsq_eq, ← sq, hasq]⟩),
          Prod.ext ha.symm (Prod.ext (hab.symm.trans ha).symm hc.symm)⟩
      · have hdiff_sq : (c * a⁻¹) ^ 2 = 1 := by
          rw [mul_pow, sq, sq, hsq_eq, ← sq, ← sq, ← mul_pow, mul_inv_cancel, one_pow]
        refine ⟨Sum.inr (Sum.inl (⟨a, hasq⟩, ⟨c * a⁻¹, hdiff_sq⟩)), ?_⟩
        dsimp only [inv]; rw [inv_mul_cancel_right]
        exact Prod.ext ha.symm (Prod.ext (hab.symm.trans ha).symm hc.symm)
    · rw [ha, hc, GeneralizedDihedral.refl_mul_refl, mul_inv_cancel,
        GeneralizedDihedral.rot_mul_rot, GeneralizedDihedral.rot_inj] at hsq_eq
      exact ⟨Sum.inl (⟨a, by rw [sq, ← hsq_eq]⟩, Sum.inl c),
        Prod.ext ha.symm (Prod.ext (hab.symm.trans ha).symm hc.symm)⟩
    · rw [ha, hc, GeneralizedDihedral.rot_mul_rot, GeneralizedDihedral.refl_mul_refl,
        mul_inv_cancel, GeneralizedDihedral.rot_inj, ← sq] at hsq_eq
      exact ⟨Sum.inr (Sum.inr (a, ⟨c, hsq_eq⟩)),
        Prod.ext ha.symm (Prod.ext (hab.symm.trans ha).symm hc.symm)⟩
    · exact absurd (Or.inr (Or.inl ⟨by simp [ha], by simp [← hab, ha], by simp [hc]⟩)) hnot
  let fwd : ↥(triplePart7 G) → Target := fun t ↦ Classical.choose (hsurj t.1 t.2)
  have hfwd_inj : Function.Injective fwd := fun t₁ t₂ h ↦ Subtype.ext
    ((Classical.choose_spec (hsurj t₁.1 t₁.2)).symm.trans
      (by change inv (fwd t₁) = _; rw [h]; exact Classical.choose_spec (hsurj t₂.1 t₂.2)))
  exact (Fintype.card_coe _).symm.trans_le
    ((Fintype.card_le_of_injective fwd hfwd_inj).trans_eq hTarget)

/-- Exact count of `m`-element subsets of `GeneralizedDihedral G` containing a given `S`. -/
theorem card_genDihCardSubsets_filter_subset (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset (GeneralizedDihedral G)) (m : ℕ) :
    #((genDihCardSubsets G m).filter fun A ↦ S ⊆ A) =
      if #S ≤ m then (2 * Fintype.card G - #S).choose (m - #S) else 0 := by
  by_cases hm : #S ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hbij : #((genDihCardSubsets G m).filter fun A ↦ S ⊆ A) =
        #((Finset.univ \ S).powersetCard (m - #S)) := by
      refine Finset.card_bij (fun A _ ↦ A \ S) ?_ ?_ ?_
      · intro A hA; rw [Finset.mem_filter, mem_genDihCardSubsets_iff] at hA
        rw [Finset.mem_powersetCard]; have := Finset.card_sdiff_add_card_eq_card hA.2
        exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) Finset.Subset.rfl, by omega⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA₂).2, heq]
      · intro B hB; rw [Finset.mem_powersetCard] at hB
        have hdisj : Disjoint B S := Finset.disjoint_left.mpr fun _ hxB ↦
          (Finset.mem_sdiff.mp (hB.1 hxB)).2
        refine ⟨B ∪ S, Finset.mem_filter.mpr ⟨mem_genDihCardSubsets_iff.mpr
          (by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega), Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right hdisj⟩
    have hcard_sd : #(Finset.univ \ S) = 2 * Fintype.card G - #S := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, GeneralizedDihedral.card_eq_two_mul] at hsd; omega
    rw [hbij, Finset.card_powersetCard, hcard_sd]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun A hA hsub ↦ hm ((mem_genDihCardSubsets_iff.mp hA) ▸ Finset.card_le_card hsub)

/-- Binomial ratio inequality: for `1 ≤ N`, `r ≤ N`, `m ≤ N`, the conditional subset count is at
most `(m / N)^r * N.choose m`. -/
theorem nat_choose_sub_le_pow_div_mul_choose :
    ∀ (r N m : ℕ), 1 ≤ N → r ≤ N → m ≤ N →
      ((if r ≤ m then (N - r).choose (m - r) else 0 : ℕ) : ℝ) ≤
        ((m : ℝ) / (N : ℝ)) ^ r * (N.choose m : ℝ) := by
  intro r; induction r with
  | zero => intro N m _ _ _; simp
  | succ r ih =>
    intro N m hN hrN hmN
    by_cases hrm : r + 1 ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrm h]
      have ihr := ih N m hN (by omega) hmN
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r ≤ m) h] at ihr
      have hrel : (m - r) * (N - r).choose (m - r) =
          (N - r) * (N - (r + 1)).choose (m - (r + 1)) := by
        rw [show N - r = (N - (r + 1)) + 1 by omega, show m - r = (m - (r + 1)) + 1 by omega,
          mul_comm (m - (r + 1) + 1)]
        exact (Nat.add_one_mul_choose_eq (N - (r + 1)) (m - (r + 1))).symm
      have hNr_pos : (0 : ℝ) < (N - r : ℕ) := by exact_mod_cast (by omega : 0 < N - r)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hfrac : ((m - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ hNr_pos hN_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hmN_R : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
      have hrelR : ((N - (r + 1)).choose (m - (r + 1)) : ℝ) =
          (((m - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)) * ((N - r).choose (m - r) : ℝ) := by
        have hcast : ((m - r : ℕ) : ℝ) * ((N - r).choose (m - r) : ℝ) =
            ((N - r : ℕ) : ℝ) * ((N - (r + 1)).choose (m - (r + 1)) : ℝ) := by exact_mod_cast hrel
        field_simp [hNr_pos.ne']; linarith
      calc ((N - (r + 1)).choose (m - (r + 1)) : ℝ)
          = (((m - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)) * ((N - r).choose (m - r) : ℝ) := hrelR
        _ ≤ ((m : ℝ) / (N : ℝ)) * ((N - r).choose (m - r) : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
        _ ≤ ((m : ℝ) / (N : ℝ)) * (((m : ℝ) / (N : ℝ)) ^ r * (N.choose m : ℝ)) :=
            mul_le_mul_of_nonneg_left ihr (by positivity)
        _ = ((m : ℝ) / (N : ℝ)) ^ (r + 1) * (N.choose m : ℝ) := by rw [pow_succ']; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrm, Nat.cast_zero]; positivity

private noncomputable def tripleSupport {G : Type*} [CommGroup G] [DecidableEq G]
    (t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G) :
    Finset (GeneralizedDihedral G) := {t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1}

private lemma card_tripleSupport_part1 {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G}
    (ht : t ∈ triplePart1 G) : #(tripleSupport t) = 4 := by
  rw [triplePart1, mem_filterTriple_iff] at ht; rcases ht.2 with ⟨h12, h13, h14, h23, h24, h34⟩
  rw [tripleSupport, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

private lemma card_tripleSupport_three {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G}
    (ht : t ∈ triplePart2 G ∨ t ∈ triplePart3 G ∨ t ∈ triplePart4 G ∨ t ∈ triplePart5 G) :
    #(tripleSupport t) = 3 := by
  rw [tripleSupport]
  rcases ht with ht | ht | ht | ht <;>
    simp only [triplePart2, triplePart3, triplePart4, triplePart5, mem_filterTriple_iff] at ht
  · rcases ht.2 with ⟨h12, h13, h14, h34⟩
    have heq : ({t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} : Finset _) =
        {t.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} := by rw [← h12]; ext x; simp
    rw [heq, Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
  · rcases ht.2 with ⟨h23, h13, h14, h34⟩
    have heq : ({t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} : Finset _) =
        {t.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} := by ext x; simp [h23]
    rw [heq, Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
  · rcases ht.2 with ⟨h41, h12, h13, h23⟩
    have heq : ({t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} : Finset _) = {t.1, t.2.1, t.2.2} := by
      rw [h41]; ext x; simp; tauto
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · rcases ht.2 with ⟨h43, h12, h13, h23⟩
    have heq : ({t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} : Finset _) = {t.1, t.2.1, t.2.2} := by
      ext x; simp [h43]
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private lemma card_tripleSupport_two {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {t : GeneralizedDihedral G × GeneralizedDihedral G × GeneralizedDihedral G}
    (ht : t ∈ triplePart6 G ∨ t ∈ triplePart7 G) : #(tripleSupport t) = 2 := by
  rw [tripleSupport]
  rcases ht with ht | ht <;> simp only [triplePart6, triplePart7, mem_filterTriple_iff] at ht
  · rcases ht.2 with ⟨h23, h14, h13⟩
    have heq : ({t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} : Finset _) = {t.1, t.2.2} := by
      rw [← h14, h23]; ext x; simp; tauto
    rw [heq, Finset.card_pair h13]
  · rcases ht.2 with ⟨h12, h34, h13⟩
    have heq : ({t.1, t.2.1, t.2.2, t.2.2⁻¹ * t.1 * t.2.1} : Finset _) = {t.1, t.2.2} := by
      rw [← h34, ← h12]; ext x; simp
    rw [heq, Finset.card_pair h13]

/-- **Lemma `1overn`**: for `1 ≤ m ≤ 2 * |G|`, the uniform expectation of `collisionHalfCount`
over `genDihCardSubsets G m` is at most `(7/32 + 1/m + 5*j/(8*m^2)) * m^4 / |G|`. -/
theorem expectation_collisionHalfCount_le (G : Type*) [CommGroup G] [Fintype G]
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * Fintype.card G) :
    expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount ≤
      (7 / 32 + 1 / (m : ℝ) +
        5 * (orderAtMostTwoCount G : ℝ) / (8 * (m : ℝ) ^ 2)) *
        (m : ℝ) ^ 4 / (Fintype.card G : ℝ) := by
  classical
  let n : ℕ := Fintype.card G; let j : ℕ := orderAtMostTwoCount G
  have hn_pos : 1 ≤ n := Fintype.card_pos; have hN_pos : 1 ≤ 2 * n := by omega
  have hchoose_pos : (0 : ℝ) < ((2 * n).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm2
  have hexp_eq : expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount =
      (∑ t ∈ nonredundantTriples G,
        (#((genDihCardSubsets G m).filter fun A ↦ tripleSupport t ⊆ A) : ℝ)) /
        (2 * ((2 * n).choose m : ℝ)) := by
    rw [expectationUniformFinset_def, card_genDihCardSubsets G m]
    have hsumA : ∑ A ∈ genDihCardSubsets G m, collisionHalfCount A =
        (1 / 2 : ℝ) * ∑ t ∈ nonredundantTriples G,
          (#((genDihCardSubsets G m).filter fun A ↦ tripleSupport t ⊆ A) : ℝ) := by
      have hinner : ∀ A ∈ genDihCardSubsets G m, collisionHalfCount A =
          (1 / 2 : ℝ) * ∑ t ∈ nonredundantTriples G,
            if tripleSupport t ⊆ A then (1 : ℝ) else 0 := by
        intro A _
        have heq_sum : (∑ t ∈ nonredundantTriples G, if tripleSupport t ⊆ A then (1 : ℝ) else 0) =
            ∑ t ∈ @Finset.filter _ (fun t ↦ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A)
                (Classical.decPred _) (nonredundantTriples G), tripleChi A t := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [tripleChi_eq_ite]
          simp only [tripleSupport, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          split_ifs <;> tauto
        rw [heq_sum, sum_tripleChi_eq_two_mul_collisionHalfCount A]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_boole]
    rw [hsumA]; change _ = _ / (2 * ((2 * Fintype.card G).choose m : ℝ)); ring
  have hbound_part : ∀ (P : Finset _) (r : ℕ), (∀ t ∈ P, #(tripleSupport t) = r) →
      ∑ t ∈ P, (#((genDihCardSubsets G m).filter fun A ↦ tripleSupport t ⊆ A) : ℝ) ≤
        (#P : ℝ) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ r * ((2 * n).choose m : ℝ) := by
    intro P r hP
    calc ∑ t ∈ P, (#((genDihCardSubsets G m).filter fun A ↦ tripleSupport t ⊆ A) : ℝ)
        ≤ ∑ _t ∈ P, ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ r * ((2 * n).choose m : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hrN : r ≤ 2 * n := by
            rw [← hP t ht, ← GeneralizedDihedral.card_eq_two_mul (G := G)]
            exact Finset.card_le_univ _
          rw [card_genDihCardSubsets_filter_subset G (tripleSupport t) m, hP t ht]
          exact nat_choose_sub_le_pow_div_mul_choose r (2 * n) m hN_pos hrN hm2
      _ = (#P : ℝ) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ r * ((2 * n).choose m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hT1 := hbound_part (triplePart1 G) 4 fun _ ht ↦ card_tripleSupport_part1 ht
  have hT2 := hbound_part (triplePart2 G) 3 fun _ ht ↦ card_tripleSupport_three (Or.inl ht)
  have hT3 := hbound_part (triplePart3 G) 3 fun _ ht ↦
    card_tripleSupport_three (Or.inr (Or.inl ht))
  have hT4 := hbound_part (triplePart4 G) 3 fun _ ht ↦
    card_tripleSupport_three (Or.inr (Or.inr (Or.inl ht)))
  have hT5 := hbound_part (triplePart5 G) 3 fun _ ht ↦
    card_tripleSupport_three (Or.inr (Or.inr (Or.inr ht)))
  have hT6 := hbound_part (triplePart6 G) 2 fun _ ht ↦ card_tripleSupport_two (Or.inl ht)
  have hT7 := hbound_part (triplePart7 G) 2 fun _ ht ↦ card_tripleSupport_two (Or.inr ht)
  have hsum_split :
      ∑ t ∈ nonredundantTriples G,
          (#((genDihCardSubsets G m).filter fun A ↦ tripleSupport t ⊆ A) : ℝ) ≤
        ((#(triplePart1 G) : ℝ) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 +
          (#(triplePart2 G) + #(triplePart3 G) + #(triplePart4 G) + #(triplePart5 G) : ℝ) *
            ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 +
          (#(triplePart6 G) + #(triplePart7 G) : ℝ) *
            ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2) * ((2 * n).choose m : ℝ) := by
    rw [sum_nonredundantTriples_eq]; linarith
  have hcards :
      (#(triplePart1 G) : ℝ) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 +
        (#(triplePart2 G) + #(triplePart3 G) + #(triplePart4 G) + #(triplePart5 G) : ℝ) *
          ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 +
        (#(triplePart6 G) + #(triplePart7 G) : ℝ) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2 ≤
      (7 * (n : ℝ) ^ 3) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 +
        (16 * (n : ℝ) ^ 2) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 +
        (5 * (n : ℝ) * (j : ℝ)) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2 := by
    have c1 : (#(triplePart1 G) : ℝ) ≤ 7 * (n : ℝ) ^ 3 := by exact_mod_cast card_triplePart1_le G
    have c2 : (#(triplePart2 G) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast card_triplePart2_le G
    have c3 : (#(triplePart3 G) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast card_triplePart3_le G
    have c4 : (#(triplePart4 G) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast card_triplePart4_le G
    have c5 : (#(triplePart5 G) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast card_triplePart5_le G
    have c6 : (#(triplePart6 G) : ℝ) ≤ 2 * (n : ℝ) * (j : ℝ) := by
      exact_mod_cast card_triplePart6_le G
    have c7 : (#(triplePart7 G) : ℝ) ≤ 3 * (n : ℝ) * (j : ℝ) := by
      exact_mod_cast card_triplePart7_le G
    have hp4 : (0 : ℝ) ≤ ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 := by positivity
    have hp3 : (0 : ℝ) ≤ ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 := by positivity
    have hp2 : (0 : ℝ) ≤ ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2 := by positivity
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have halg :
      ((7 * (n : ℝ) ^ 3) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 +
        (16 * (n : ℝ) ^ 2) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 +
        (5 * (n : ℝ) * (j : ℝ)) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2) / 2 =
      (7 / 32 + 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * (m : ℝ) ^ 4 / (n : ℝ) := by
    push_cast; field_simp [hm_pos.ne', hn_posR.ne']; ring
  calc expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount
      = _ := hexp_eq
    _ ≤ _ := div_le_div_of_nonneg_right hsum_split (by positivity)
    _ = ((#(triplePart1 G) : ℝ) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 +
          (#(triplePart2 G) + #(triplePart3 G) + #(triplePart4 G) + #(triplePart5 G) : ℝ) *
            ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 +
          (#(triplePart6 G) + #(triplePart7 G) : ℝ) *
            ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2) / 2 := by field_simp [hchoose_pos.ne']
    _ ≤ ((7 * (n : ℝ) ^ 3) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 4 +
          (16 * (n : ℝ) ^ 2) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 3 +
          (5 * (n : ℝ) * (j : ℝ)) * ((m : ℝ) / ((2 * n : ℕ) : ℝ)) ^ 2) / 2 :=
        div_le_div_of_nonneg_right hcards (by norm_num)
    _ = (7 / 32 + 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * (m : ℝ) ^ 4 / (n : ℝ) := halg

/-- Corollary of Lemma `1overn` for `6 ≤ m ≤ 2 * |G|`: `E[X_A] ≤ c2Const j * m^4 / |G|`. -/
theorem expectation_collisionHalfCount_le_c2Const (G : Type*) [CommGroup G] [Fintype G]
    {m : ℕ} (hm6 : 6 ≤ m) (hm2 : m ≤ 2 * Fintype.card G) :
    expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount ≤
      c2Const (orderAtMostTwoCount G) * (m : ℝ) ^ 4 / (Fintype.card G : ℝ) := by
  have hle := expectation_collisionHalfCount_le G (by omega : 1 ≤ m) hm2
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
  have h1 : 1 / (m : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hmR
  have hm_sq : (36 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h2 : 5 * (orderAtMostTwoCount G : ℝ) / (8 * (m : ℝ) ^ 2) ≤
      5 * (orderAtMostTwoCount G : ℝ) / 288 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hc2 : 7 / 32 + 1 / (m : ℝ) + 5 * (orderAtMostTwoCount G : ℝ) / (8 * (m : ℝ) ^ 2) ≤
      c2Const (orderAtMostTwoCount G) := by rw [c2Const_def]; linarith
  exact hle.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (by positivity))
    (Nat.cast_nonneg _))

end TriplesAndExpectation

end Papers.arxiv_2210_00669

end
