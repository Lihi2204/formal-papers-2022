module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.FinCases

/-!
# Regular Functions and Regularity of `Ver`

Formalization of Section 2 (`collision.tex:205-244`) of Mika Göös and Siddhartha Jain,
*Communication Complexity of Collision* (`arXiv:2208.00029`).

## Main results

* `Papers.arxiv_2208_00029.card_subgroup_eq_card_fiber`: for a regular function `f`, the
  symmetry group `S` has cardinality equal to each fiber `|f⁻¹(b)|`, and on `{0, 1}^k × {0, 1}^k`
  this equals `2^(2k - 1)` (`collision.tex:221`).
* `Papers.arxiv_2208_00029.xor_isRegular`: the 2-bit `Xor` function is regular
  (`collision.tex:221`).
* `Papers.arxiv_2208_00029.ver_isRegular`, `Papers.arxiv_2208_00029.verBits_isRegular`:
  the versatile gadget `Ver` is regular (Lemma 6, `collision.tex:226-241`).
* `Papers.arxiv_2208_00029.regular_randomSelfReducible`: every regular function is random
  self-reducible (`collision.tex:243`).
* `Papers.arxiv_2208_00029.literal_def_reg_unsatisfiable`: formal witness for the typographical
  note in `collision.tex:218` (`s · (x₁, y₁) = s · (x₂, y₂)` vs `s · (x₁, y₁) = (x₂, y₂)`).
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Probability Finset

/-! ### Consequences of regularity -/

/-- For a regular function `f` with symmetry group `S`, the orbit map `s ↦ (s.1 x, s.2 y)` gives a
bijection from `S` onto the fiber `f⁻¹(f x y)`. -/
noncomputable def regularOrbitEquiv {α β : Type*} {f : α → β → Bool}
    {S : Subgroup (Equiv.Perm α × Equiv.Perm β)}
    (hpres : ∀ s ∈ S, ∀ x y, f (s.1 x) (s.2 y) = f x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, f x₁ y₁ = b → f x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)
    (x₀ : α) (y₀ : β) :
    S ≃ {p : α × β // f p.1 p.2 = f x₀ y₀} :=
  Equiv.ofBijective
    (fun s => ⟨(s.1.1 x₀, s.1.2 y₀), hpres s.1 s.2 x₀ y₀⟩)
    ⟨fun s₁ s₂ h => by
      have h' : s₁.1.1 x₀ = s₂.1.1 x₀ ∧ s₁.1.2 y₀ = s₂.1.2 y₀ :=
        Prod.mk.inj (Subtype.ext_iff.mp h)
      obtain ⟨s, -, huniq⟩ :=
        hreg (f x₀ y₀) x₀ y₀ (s₂.1.1 x₀) (s₂.1.2 y₀) rfl (hpres s₂.1 s₂.2 x₀ y₀)
      exact (huniq s₁ h').trans (huniq s₂ ⟨rfl, rfl⟩).symm,
     fun ⟨⟨x, y⟩, hxy⟩ => by
      obtain ⟨s, hs, -⟩ := hreg (f x₀ y₀) x₀ y₀ x y rfl hxy
      exact ⟨s, Subtype.ext (Prod.ext hs.1 hs.2)⟩⟩

/-- For a regular function `f` on finite types `α, β`, the symmetry group `S` has the same
cardinality as each fiber `f⁻¹(b)`, and `2 * |S| = |α| * |β|` (`collision.tex:221`). -/
theorem card_subgroup_eq_card_fiber {α β : Type*} [Fintype α] [Fintype β] {f : α → β → Bool}
    (hsurj : ∀ b : Bool, ∃ x y, f x y = b)
    {S : Subgroup (Equiv.Perm α × Equiv.Perm β)} [Fintype S]
    (hpres : ∀ s ∈ S, ∀ x y, f (s.1 x) (s.2 y) = f x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, f x₁ y₁ = b → f x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂) :
    (∀ b : Bool, Fintype.card S = #{p : α × β | f p.1 p.2 = b}) ∧
      2 * Fintype.card S = Fintype.card α * Fintype.card β := by
  have hfib : ∀ b : Bool, Fintype.card S = #{p : α × β | f p.1 p.2 = b} := by
    intro b
    obtain ⟨x₀, y₀, hxy₀⟩ := hsurj b
    have heq := Fintype.card_congr (regularOrbitEquiv hpres hreg x₀ y₀)
    rw [hxy₀] at heq
    simpa only [Fintype.card_subtype] using heq
  refine ⟨hfib, ?_⟩
  have hpart : #{p : α × β | f p.1 p.2 = false} + #{p : α × β | f p.1 p.2 = true} =
      Fintype.card α * Fintype.card β := by
    rw [← Fintype.card_prod, ← Finset.card_univ]
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α × β)))
      (fun p => f p.1 p.2 = false)
    rw [← h1]
    congr 1
    exact congrArg Finset.card (Finset.filter_congr fun p _ => by cases f p.1 p.2 <;> simp)
  have hf := hfib false
  have ht := hfib true
  omega

/-- On `{0, 1}^k × {0, 1}^k` with `k ≥ 1`, the symmetry group of a regular function has cardinality
`2 ^ (2 * k - 1)` (`collision.tex:221`). -/
theorem card_subgroup_bitString {k : ℕ} (hk : 1 ≤ k) {f : BitString k → BitString k → Bool}
    (hsurj : ∀ b : Bool, ∃ x y, f x y = b)
    {S : Subgroup (Equiv.Perm (BitString k) × Equiv.Perm (BitString k))} [Fintype S]
    (hpres : ∀ s ∈ S, ∀ x y, f (s.1 x) (s.2 y) = f x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, f x₁ y₁ = b → f x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂) :
    Fintype.card S = 2 ^ (2 * k - 1) := by
  have h2 := (card_subgroup_eq_card_fiber hsurj hpres hreg).2
  rw [BitString.card, ← pow_add, ← two_mul] at h2
  have hpow : 2 * 2 ^ (2 * k - 1) = 2 ^ (2 * k) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- Regularity is preserved under bijections on the two input alphabets. -/
theorem isRegular_of_equiv {α β α' β' : Type*} (eA : α' ≃ α) (eB : β' ≃ β)
    {f : α → β → Bool} (hf : IsRegular f) :
    IsRegular (fun x y => f (eA x) (eB y)) := by
  obtain ⟨hsurj, S, hpres, hreg⟩ := hf
  let φ : (Equiv.Perm α × Equiv.Perm β) ≃* (Equiv.Perm α' × Equiv.Perm β') :=
    { toFun := fun s => (eA.symm.permCongr s.1, eB.symm.permCongr s.2)
      invFun := fun s => (eA.permCongr s.1, eB.permCongr s.2)
      left_inv := fun ⟨sA, sB⟩ => Prod.ext (by ext x; simp) (by ext y; simp)
      right_inv := fun ⟨sA, sB⟩ => Prod.ext (by ext x; simp) (by ext y; simp)
      map_mul' := fun ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ =>
        Prod.ext (by ext x; simp) (by ext y; simp) }
  refine ⟨fun b => let ⟨x, y, hxy⟩ := hsurj b; ⟨eA.symm x, eB.symm y, by simpa using hxy⟩,
    S.map φ.toMonoidHom, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ x y
    simpa [φ] using hpres s hs (eA x) (eB y)
  · intro b x₁ y₁ x₂ y₂ h₁ h₂
    obtain ⟨⟨s, hs⟩, ⟨hs1, hs2⟩, huniq⟩ := hreg b (eA x₁) (eB y₁) (eA x₂) (eB y₂) h₁ h₂
    refine ⟨⟨φ s, ⟨s, hs, rfl⟩⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [φ, hs1]
    · simp [φ, hs2]
    · rintro ⟨_, ⟨t, ht, rfl⟩⟩ ⟨ht1, ht2⟩
      apply Subtype.ext
      have ht1' : t.1 (eA x₁) = eA x₂ := by
        have := congrArg eA ht1
        simpa [φ] using this
      have ht2' : t.2 (eB y₁) = eB y₂ := by
        have := congrArg eB ht2
        simpa [φ] using this
      have hts : (⟨t, ht⟩ : S) = ⟨s, hs⟩ := huniq ⟨t, ht⟩ ⟨ht1', ht2'⟩
      simpa using congrArg (fun u : S => φ u.1) hts

/-- Every regular function on finite domains is random self-reducible: applying a uniformly random
symmetry from `S` sends any `(x, y) ∈ f⁻¹(b)` to the uniform distribution on `f⁻¹(b)`
(`collision.tex:243`). -/
theorem regular_randomSelfReducible {α β : Type*} [Fintype α] [Fintype β] {f : α → β → Bool}
    (hf : IsRegular f) :
    ∃ (S : Subgroup (Equiv.Perm α × Equiv.Perm β)) (_ : Fintype S) (_ : Nonempty S),
      ∀ (b : Bool) (x : α) (y : β) (hxy : f x y = b),
        (PMF.uniformOfFintype S).map (fun s : S => (s.1.1 x, s.1.2 y)) =
          (@PMF.uniformOfFintype {p : α × β // f p.1 p.2 = b} _ ⟨⟨(x, y), hxy⟩⟩).map
            Subtype.val := by
  classical
  obtain ⟨_, S, hpres, hreg⟩ := hf
  have hS : Nonempty S := ⟨⟨1, S.one_mem⟩⟩
  refine ⟨S, inferInstance, hS, fun b x y hxy => ?_⟩
  let e : S ≃ {p : α × β // f p.1 p.2 = b} :=
    (regularOrbitEquiv hpres hreg x y).trans (Equiv.subtypeEquivRight fun p => by rw [hxy])
  have hcomp : (fun s : S => (s.1.1 x, s.1.2 y)) = Subtype.val ∘ e := by
    funext s
    rfl
  have hmap : (PMF.uniformOfFintype S).map e =
      @PMF.uniformOfFintype {p : α × β // f p.1 p.2 = b} _ ⟨⟨(x, y), hxy⟩⟩ := by
    ext p
    rw [PMF.map_apply]
    rw [tsum_eq_single (e.symm p)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    · intro s hs
      have hne : p ≠ e s := fun h => hs (e.injective (by simpa using h.symm))
      simp [hne]
  rw [hcomp, ← PMF.map_comp, hmap]

/-! ### Example: 2-bit `Xor` is regular (`collision.tex:221`) -/

/-- The 2-bit `Xor` function on `Bool × Bool` is regular (`collision.tex:221`). -/
theorem xor_isRegular : IsRegular (fun (x y : Bool) => xor x y) := by
  let neg : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let S : Subgroup (Equiv.Perm Bool × Equiv.Perm Bool) :=
    { carrier := {1, (neg, neg)}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · left; simp
        · right; simp
        · right; simp
        · left; ext u <;> cases u <;> rfl
      one_mem' := Set.mem_insert _ _
      inv_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
        rcases ha with rfl | rfl
        · left; simp
        · right; ext u <;> cases u <;> rfl }
  refine ⟨fun b => by cases b <;> [exact ⟨false, false, rfl⟩; exact ⟨true, false, rfl⟩],
    S, ?_, ?_⟩
  · intro s hs x y
    have hs' : s = 1 ∨ s = (neg, neg) := hs
    rcases hs' with rfl | rfl
    · rfl
    · cases x <;> cases y <;> rfl
  · intro b x₁ y₁ x₂ y₂ h₁ h₂
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ = y₂ := by cases x₁ <;> cases y₁ <;> cases y₂ <;> simp_all
      subst hy
      refine ⟨⟨1, S.one_mem⟩, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨s, hs⟩ ⟨hs1, _⟩
      apply Subtype.ext
      have hs' : s = 1 ∨ s = (neg, neg) := hs
      rcases hs' with rfl | rfl
      · rfl
      · exfalso; cases x₁ <;> simp [neg] at hs1
    · have hxn : neg x₁ = x₂ := by cases x₁ <;> cases x₂ <;> simp_all [neg]
      have hyn : neg y₁ = y₂ := by
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all [neg]
      refine ⟨⟨(neg, neg), Set.mem_insert_of_mem _ rfl⟩, ⟨hxn, hyn⟩, ?_⟩
      rintro ⟨s, hs⟩ ⟨hs1, _⟩
      apply Subtype.ext
      have hs' : s = 1 ∨ s = (neg, neg) := hs
      rcases hs' with rfl | rfl
      · exact absurd hs1 hx
      · rfl

/-! ### Lemma 6: `Ver` is regular (`collision.tex:226-241`) -/

/-- Translation symmetry `(x, y) ↦ (x + k, y - k)` on `ℤ/4ℤ × ℤ/4ℤ` (`collision.tex:230-238`). -/
@[expose] def verRot (k : ZMod 4) : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4) :=
  (Equiv.addRight k, Equiv.subRight k)

/-- Reflection symmetry `(x, y) ↦ (1 + k - x, -k - y)` on `ℤ/4ℤ × ℤ/4ℤ`
(`collision.tex:230-238`). -/
@[expose] def verRefl (k : ZMod 4) : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4) :=
  ((Equiv.neg (ZMod 4)).trans (Equiv.addLeft (1 + k)),
   (Equiv.neg (ZMod 4)).trans (Equiv.addLeft (-k)))

/-- The 8-element dihedral symmetry group `S ≤ Perm(ℤ/4ℤ) × Perm(ℤ/4ℤ)` for `Ver`, generated by
`(x, y) ↦ (x + 1, y - 1)` and `(x, y) ↦ (1 - x, -y)` (`collision.tex:230-239`). -/
@[expose] def verSymGroup : Subgroup (Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4)) where
  carrier := {s | (∃ k : ZMod 4, s = verRot k) ∨ (∃ k : ZMod 4, s = verRefl k)}
  one_mem' := Or.inl ⟨0, by ext x <;> simp [verRot]⟩
  mul_mem' := by
    rintro _ _ (⟨k₁, rfl⟩ | ⟨k₁, rfl⟩) (⟨k₂, rfl⟩ | ⟨k₂, rfl⟩)
    · refine Or.inl ⟨k₁ + k₂, ?_⟩
      ext x <;> simp [verRot, sub_eq_add_neg] <;> ring
    · refine Or.inr ⟨k₁ + k₂, ?_⟩
      ext x <;> simp [verRot, verRefl, sub_eq_add_neg] <;> ring
    · refine Or.inr ⟨k₁ - k₂, ?_⟩
      ext x <;> simp [verRot, verRefl, sub_eq_add_neg] <;> ring
    · refine Or.inl ⟨k₁ - k₂, ?_⟩
      ext x <;> simp [verRot, verRefl, sub_eq_add_neg] <;> ring
  inv_mem' := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine Or.inl ⟨-k, ?_⟩
      ext x <;> simp [verRot, Equiv.Perm.inv_def, sub_eq_add_neg]
    · refine Or.inr ⟨k, ?_⟩
      ext x
      · change (verRefl k).1.symm x = (verRefl k).1 x
        fin_cases k <;> fin_cases x <;> decide
      · change (verRefl k).2.symm x = (verRefl k).2 x
        fin_cases k <;> fin_cases x <;> decide

/-- Every element of `verSymGroup` preserves `ver`. -/
private theorem ver_pres (s : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4)) (hs : s ∈ verSymGroup)
    (x y : ZMod 4) : ver (s.1 x) (s.2 y) = ver x y := by
  rcases hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsum : (verRot k).1 x + (verRot k).2 y = x + y := by
      simp [verRot, sub_eq_add_neg]; ring
    rw [ver_eq_decide, hsum, ← ver_eq_decide]
  · have hsum : (verRefl k).1 x + (verRefl k).2 y = 1 - (x + y) := by
      simp [verRefl, sub_eq_add_neg]; ring
    rw [ver_eq_decide, hsum, ver_eq_decide]
    generalize x + y = z
    fin_cases z <;> decide

/-- **Lemma 6** (`collision.tex:226-241`): the versatile gadget `Ver : ℤ/4ℤ × ℤ/4ℤ → {0, 1}` is
regular. -/
theorem ver_isRegular : IsRegular ver := by
  refine ⟨fun b => by cases b <;> [exact ⟨0, 0, by decide⟩; exact ⟨0, 2, by decide⟩],
    verSymGroup, ver_pres, ?_⟩
  intro b x₁ y₁ x₂ y₂ h₁ h₂
  -- Case split on whether `x₁ + y₁ = x₂ + y₂` (rotation) or `x₁ + y₁ + x₂ + y₂ = 1` (reflection).
  have hcases : x₁ + y₁ = x₂ + y₂ ∨ x₁ + y₁ + (x₂ + y₂) = 1 := by
    have h12 : ver x₁ y₁ = ver x₂ y₂ := h₁.trans h₂.symm
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
      revert h12 <;> decide
  have hno_double : ∀ s : ZMod 4, s + s ≠ 1 := by
    intro s; fin_cases s <;> decide
  rcases hcases with heq | hrefl
  · refine ⟨⟨verRot (x₂ - x₁), Or.inl ⟨x₂ - x₁, rfl⟩⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [verRot]
    · change y₁ - (x₂ - x₁) = y₂
      linear_combination heq
    · rintro ⟨s, hs⟩ ⟨hs1, hs2⟩
      apply Subtype.ext
      rcases hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k = x₂ - x₁ := by
          change x₁ + k = x₂ at hs1
          linear_combination hs1
        subst hk; rfl
      · exfalso
        change 1 + k + -x₁ = x₂ at hs1
        change -k + -y₁ = y₂ at hs2
        have hsum : x₁ + y₁ + (x₂ + y₂) = 1 := by linear_combination -(hs1 + hs2)
        rw [← heq] at hsum
        exact hno_double (x₁ + y₁) hsum
  · refine ⟨⟨verRefl (x₁ + x₂ - 1), Or.inr ⟨x₁ + x₂ - 1, rfl⟩⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [verRefl, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft]
      ring
    · simp only [verRefl, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft]
      linear_combination -hrefl
    · rintro ⟨s, hs⟩ ⟨hs1, hs2⟩
      apply Subtype.ext
      rcases hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exfalso
        change x₁ + k = x₂ at hs1
        change y₁ - k = y₂ at hs2
        have heq' : x₁ + y₁ = x₂ + y₂ := by linear_combination hs1 + hs2
        rw [← heq'] at hrefl
        exact hno_double (x₁ + y₁) hrefl
      · have hk : k = x₁ + x₂ - 1 := by
          change 1 + k + -x₁ = x₂ at hs1
          linear_combination hs1
        subst hk; rfl

/-- The 2-bit-string version `verBits : {0, 1}² × {0, 1}² → {0, 1}` of `Ver` is regular. -/
theorem verBits_isRegular : IsRegular verBits :=
  isRegular_of_equiv bitString2EquivZMod4 bitString2EquivZMod4 ver_isRegular

/-! ### Formalization note witness for `collision.tex:218` -/

/-- Formal witness for the typographical slip in `collision.tex:218`: if a group
`S ≤ Perm α × Perm β` acts on `α × β`, then for any two distinct pairs `(x₁, y₁) ≠ (x₂, y₂)` in a
fiber `f⁻¹(b)`, there is *no* `s ∈ S` satisfying the literally printed equation
`s · (x₁, y₁) = s · (x₂, y₂)` (since each `s ∈ S` acts bijectively); the intended equation is the
standard regular-action condition `s · (x₁, y₁) = (x₂, y₂)`. -/
theorem literal_def_reg_unsatisfiable {α β : Type*}
    (S : Subgroup (Equiv.Perm α × Equiv.Perm β))
    {x₁ x₂ : α} {y₁ y₂ : β} (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    ¬∃ s : S, s.1.1 x₁ = s.1.1 x₂ ∧ s.1.2 y₁ = s.1.2 y₂ := by
  rintro ⟨s, h1, h2⟩
  exact hne (Prod.ext (s.1.1.injective h1) (s.1.2.injective h2))

end Papers.arxiv_2208_00029
