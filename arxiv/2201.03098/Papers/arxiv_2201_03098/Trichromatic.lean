module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2201_03098.ChromaticAlgebra

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5: Trichromatic Algebras (`arxiv-2201.03098`)

Formalizes Section 5 (`Algebras \mathfrak{E}_{n+1}^{\{3\}}`) of *Qualitative representations of
chromatic algebras*:
- Commutative idempotent quasigroups on `LatinSquare C`, the `3`-cycle condition, and the induced
  complete-graph edge colorings `quasigroupColoring₁` (`λ₁`) and `quasigroupColoring₂` (`λ₂`)
  together with Lemma `lem:quasigrps`.
- The midpoint quasigroup `midpointQuasigroup` (`Q_n` on `ZMod n` for odd `n`) and Lemma `lem:Qn`.
- Section 5 prose (`main.tex` L415–416): unique `4`-point strong representation of
  `ChromaticAlg (Fin 3) {3}` (`E_4^{\{3\}}`), non-associativity of `ChromaticAlg C {3}` whenever
  `|C| ≥ 4`, and impossibility of strong representations for `n > 3` (or infinite `C`).
- Theorem `thm:trichromatic`: complete classification of qualitative representability of
  `ChromaticAlg (Fin n) {3}` (including the `n = 1` case on `K_2`, which is strongly
  representable, alongside the `n ≥ 3` odd regime) and structural characterization showing every
  qualitative representation arises up to isomorphism from `quasigroupColoring₁` (`n ≥ 3`) or
  `quasigroupColoring₂` (`n = 0`, `n = 1`, or `n ≥ 3`).
- Observation `obs:3-feeble`: feeble representability of `ChromaticAlg (Fin n) S` whenever
  `3 ∈ S` and `3 ≤ n`.

Strong representability results for `E_{n+1}^{\{3\}}` (`midpointThreeColoring`, uniqueness for
`n = 3`, non-associativity for `|C| ≥ 4`, and strong representability classification) live in
`Papers.arxiv_2201_03098.TrichromaticStrong`.

## Main declarations

- `Papers.arxiv_2201_03098.IsCommIdempQuasigroup`,
  `Papers.arxiv_2201_03098.SatisfiesThreeCycle`: commutative idempotent quasigroup predicates
  on `LatinSquare C`.
- `Papers.arxiv_2201_03098.quasigroupColoring₁`,
  `Papers.arxiv_2201_03098.quasigroupColoring₂`: complete-graph colorings `λ₁` on `C` and `λ₂`
  on `Option C`.
- `Papers.arxiv_2201_03098.midpointQuasigroup`,
  `Papers.arxiv_2201_03098.satisfiesThreeCycle_midpointQuasigroup`: standard odd-order
  construction `Q_n` and Lemma `lem:Qn`.
- `Papers.arxiv_2201_03098.isQualitativelyRepresentable_trichromatic_iff`,
  `Papers.arxiv_2201_03098.isQualColoring_trichromatic_classification`:
  Theorem `thm:trichromatic`.
- `Papers.arxiv_2201_03098.isFeeblyRepresentable_of_three_mem`: Observation `obs:3-feeble`.

## Formalization Notes

- Lemma `lem:quasigrps` (`main.tex` L443–451): the `λ₁` statements require `|C| ≥ 2`
  (`Nontrivial C`), since for `|C| = 1` the empty graph `K_1` has no edges
  (`BoundaryErrata.lean`).
- Theorem `thm:trichromatic` (`main.tex` L528–532): `n = 1` admits a qualitative and strong
  representation on `K_2` via `quasigroupColoring₂` (`BoundaryErrata.lean`).
- Figure `complex` prose and caption (`main.tex` L579, L611): writes `E_n^{\{3\}}` / `E_7^{\{3\}}`
  as a minor subscript slip for `E_{n+1}^{\{3\}}` / `E_8^{\{3\}}`.
-/

namespace Papers.arxiv_2201_03098

public section

universe u v

/-! ### Coloring characterization bridges -/

section ColoringAPI

lemma edgeLabeling_get_congr {V C : Type*} (c : SimpleGraph.TopEdgeLabeling V C)
    {x₁ y₁ x₂ y₂ : V} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    c.get x₁ y₁ h₁ = c.get x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private lemma isQualColoring_of_emb_feeble {V₁ V₂ C : Type*}
    {c₁ : SimpleGraph.TopEdgeLabeling V₁ C} {c₂ : SimpleGraph.TopEdgeLabeling V₂ C}
    (hc₁ : IsQualColoring {3} c₁) (hf₂ : IsFeebleColoring {3} c₂) (f : V₁ ↪ V₂)
    (hf : ∀ (x y : V₁) (hxy : x ≠ y),
      c₁.get x y hxy = c₂.get (f x) (f y) (f.injective.ne hxy)) :
    IsQualColoring {3} c₂ := by
  have h1 := (isQualColoring_iff c₁).mp hc₁
  have h2 := (isFeebleColoring_iff c₂).mp hf₂
  rw [isQualColoring_iff]
  refine ⟨h2.1, fun a b d ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
  · obtain ⟨x, y, z, hxz, hzy, hxy, ha, hb, hd⟩ := (h1.2 a b d).mp hmem
    exact ⟨f x, f y, f z, f.injective.ne hxz, f.injective.ne hzy, f.injective.ne hxy,
      (hf _ _ _).symm.trans ha, (hf _ _ _).symm.trans hb, (hf _ _ _).symm.trans hd⟩
  · rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
    exact h2.2 x y z hxz hzy hxy

end ColoringAPI

/-! ### Commutative idempotent quasigroups and `λ₁`, `λ₂` (Lemma `lem:quasigrps`) -/

section QuasigroupColorings

/-- A bundled `LatinSquare C` is a commutative idempotent quasigroup when its binary table is
symmetric and satisfies `Q i i = i` for all `i : C`. -/
def IsCommIdempQuasigroup {C : Type*} (Q : LatinSquare C) : Prop :=
  (∀ i j : C, Q i j = Q j i) ∧ ∀ i : C, Q i i = i

@[simp] lemma isCommIdempQuasigroup_iff {C : Type*} (Q : LatinSquare C) :
    IsCommIdempQuasigroup Q ↔ (∀ i j : C, Q i j = Q j i) ∧ ∀ i : C, Q i i = i :=
  Iff.rfl

/-- A quasigroup `Q : LatinSquare C` satisfies the `3`-cycle condition when every triple of pairwise
distinct elements `x, y, z : C` is realized by `(Q u v, Q v w, Q w u)` for some `u, v, w : C`. -/
def SatisfiesThreeCycle {C : Type*} (Q : LatinSquare C) : Prop :=
  ∀ x y z : C, x ≠ y → x ≠ z → y ≠ z →
    ∃ u v w : C, Q u v = x ∧ Q v w = y ∧ Q w u = z

@[simp] lemma satisfiesThreeCycle_iff {C : Type*} (Q : LatinSquare C) :
    SatisfiesThreeCycle Q ↔
      ∀ x y z : C, x ≠ y → x ≠ z → y ≠ z →
        ∃ u v w : C, Q u v = x ∧ Q v w = y ∧ Q w u = z :=
  Iff.rfl

private lemma comm_idemp_apply_ne_left {C : Type*} {Q : LatinSquare C}
    (hQ : IsCommIdempQuasigroup Q) {i j : C} (hij : i ≠ j) : Q i j ≠ i := fun h ↦ by
  have hid := ((isCommIdempQuasigroup_iff Q).mp hQ).2 i
  exact hij (Q.row_injective i (h.trans hid.symm)).symm

private lemma comm_idemp_apply_ne_right {C : Type*} {Q : LatinSquare C}
    (hQ : IsCommIdempQuasigroup Q) {i j : C} (hij : i ≠ j) : Q i j ≠ j := fun h ↦ by
  have hid := ((isCommIdempQuasigroup_iff Q).mp hQ).2 j
  exact hij (Q.col_injective j (h.trans hid.symm))

private lemma comm_idemp_tri {C : Type*} {Q : LatinSquare C} (hcomm : ∀ i j : C, Q i j = Q j i)
    {x y z : C} (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) :
    Q x z ≠ Q z y ∧ Q x z ≠ Q x y ∧ Q z y ≠ Q x y :=
  ⟨fun h ↦ hxy (Q.col_injective z (h.trans (hcomm z y))),
   fun h ↦ hzy (Q.row_injective x h),
   fun h ↦ hxz.symm (Q.col_injective y h)⟩

/-- Edge coloring `λ₁` on the complete graph on `C` induced by a commutative quasigroup `Q`: every
distinct pair `{i, j}` receives color `Q i j`. -/
def quasigroupColoring₁ {C : Type*} (Q : LatinSquare C) (hcomm : ∀ i j : C, Q i j = Q j i) :
    SimpleGraph.TopEdgeLabeling C C :=
  SimpleGraph.EdgeLabeling.mk (fun i j _ ↦ Q i j) (fun i j _ ↦ hcomm j i)

@[simp] lemma quasigroupColoring₁_get {C : Type*} (Q : LatinSquare C)
    (hcomm : ∀ i j : C, Q i j = Q j i) {i j : C} (hij : i ≠ j) :
    (quasigroupColoring₁ Q hcomm).get i j hij = Q i j := by
  unfold quasigroupColoring₁; exact SimpleGraph.EdgeLabeling.get_mk _ _ i j hij

/-- Extended edge coloring `λ₂` on `Option C` (where `none` corresponds to `v_{-1}` and `some i`
to `v_i`) induced by a commutative quasigroup `Q`: edges among `some` vertices carry `Q i j`,
while edges between `none` and `some i` carry color `i`. -/
def quasigroupColoring₂ {C : Type*} (Q : LatinSquare C) (hcomm : ∀ i j : C, Q i j = Q j i) :
    SimpleGraph.TopEdgeLabeling (Option C) C :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v huv ↦ match u, v with
      | some i, some j => Q i j
      | none, some j => j
      | some i, none => i
      | none, none => False.elim (huv rfl))
    (fun u v huv ↦ by
      cases u with
      | none => cases v with | none => exact False.elim (huv rfl) | some j => rfl
      | some i => cases v with | none => rfl | some j => exact hcomm j i)

@[simp] lemma quasigroupColoring₂_get_some_some {C : Type*} (Q : LatinSquare C)
    (hcomm : ∀ i j : C, Q i j = Q j i) {i j : C} (h : some i ≠ some j) :
    (quasigroupColoring₂ Q hcomm).get (some i) (some j) h = Q i j := by
  unfold quasigroupColoring₂; exact SimpleGraph.EdgeLabeling.get_mk _ _ (some i) (some j) h

@[simp] lemma quasigroupColoring₂_get_none_some {C : Type*} (Q : LatinSquare C)
    (hcomm : ∀ i j : C, Q i j = Q j i) (j : C) (h : (none : Option C) ≠ some j) :
    (quasigroupColoring₂ Q hcomm).get none (some j) h = j := by
  unfold quasigroupColoring₂; exact SimpleGraph.EdgeLabeling.get_mk _ _ none (some j) h

@[simp] lemma quasigroupColoring₂_get_some_none {C : Type*} (Q : LatinSquare C)
    (hcomm : ∀ i j : C, Q i j = Q j i) (i : C) (h : some i ≠ (none : Option C)) :
    (quasigroupColoring₂ Q hcomm).get (some i) none h = i := by
  unfold quasigroupColoring₂; exact SimpleGraph.EdgeLabeling.get_mk _ _ (some i) none h

lemma isFeebleColoring_quasigroupColoring₁ {C : Type*} [Nontrivial C]
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q) :
    IsFeebleColoring {3} (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1) := by
  obtain ⟨hcomm, hidemp⟩ := (isCommIdempQuasigroup_iff Q).mp hQ
  rw [isFeebleColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨inferInstance, fun a ↦ ?_⟩, fun x y z hxz hzy hxy ↦ ?_⟩
  · obtain ⟨u, hu⟩ := exists_ne a
    obtain ⟨v, hv⟩ := Q.row_surjective u a
    have huv : u ≠ v := by rintro rfl; exact hu ((hidemp u).symm.trans hv)
    exact ⟨u, v, huv, by simp [hv]⟩
  · simp only [quasigroupColoring₁_get, Set.mem_singleton_iff, ncard_triple_eq_three]
    exact comm_idemp_tri hcomm hxz hzy hxy

lemma isFeebleColoring_quasigroupColoring₂ {C : Type*}
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q) :
    IsFeebleColoring {3} (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1) := by
  obtain ⟨hcomm, _⟩ := (isCommIdempQuasigroup_iff Q).mp hQ
  rw [isFeebleColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨none⟩, fun a ↦ ⟨none, some a, (by simp : (none : Option C) ≠ some a), by simp⟩⟩,
      fun x y z hxz hzy hxy ↦ ?_⟩
  simp only [Set.mem_singleton_iff, ncard_triple_eq_three]
  rcases x with _ | i <;> rcases z with _ | j <;> rcases y with _ | k <;>
    try (first | exact False.elim (hxz rfl) | exact False.elim (hzy rfl) |
      exact False.elim (hxy rfl))
  · have hjk : j ≠ k := fun h ↦ hzy (congrArg some h)
    simpa only [quasigroupColoring₂_get_none_some, quasigroupColoring₂_get_some_some] using
      ⟨(comm_idemp_apply_ne_left hQ hjk).symm, hjk, comm_idemp_apply_ne_right hQ hjk⟩
  · have hik : i ≠ k := fun h ↦ hxy (congrArg some h)
    simpa only [quasigroupColoring₂_get_some_none, quasigroupColoring₂_get_none_some,
      quasigroupColoring₂_get_some_some] using
      ⟨hik, (comm_idemp_apply_ne_left hQ hik).symm, (comm_idemp_apply_ne_right hQ hik).symm⟩
  · have hij : i ≠ j := fun h ↦ hxz (congrArg some h)
    simpa only [quasigroupColoring₂_get_some_some, quasigroupColoring₂_get_some_none] using
      ⟨comm_idemp_apply_ne_right hQ hij, comm_idemp_apply_ne_left hQ hij, hij.symm⟩
  · simpa only [quasigroupColoring₂_get_some_some] using comm_idemp_tri hcomm
      (fun h ↦ hxz (congrArg some h)) (fun h ↦ hzy (congrArg some h))
      (fun h ↦ hxy (congrArg some h))

/-- Algebraic form of Lemma `lem:quasigrps` for `λ₁`: `coloringRep (quasigroupColoring₁ Q _)`
is a feeble representation of `ChromaticAlg C {3}`. -/
lemma coloringRep_quasigroupColoring₁_isFeebleRep {C : Type u} [Nontrivial C]
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q) :
    RelationAlgebra.IsFeebleRep
      (coloringRep (S := {3}) (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1)) :=
  (coloringRep_isFeebleRep_iff _).mpr (isFeebleColoring_quasigroupColoring₁ hQ)

/-- Algebraic form of Lemma `lem:quasigrps` for `λ₂`: `coloringRep (quasigroupColoring₂ Q _)`
is a feeble representation of `ChromaticAlg C {3}`. -/
lemma coloringRep_quasigroupColoring₂_isFeebleRep {C : Type u}
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q) :
    RelationAlgebra.IsFeebleRep
      (coloringRep (S := {3}) (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1)) :=
  (coloringRep_isFeebleRep_iff _).mpr (isFeebleColoring_quasigroupColoring₂ hQ)

/-- Lemma `lem:quasigrps` (1) ↔ (3): `quasigroupColoring₁ Q _` is a qualitative coloring for `{3}`
if and only if `Q` satisfies the `3`-cycle condition. -/
theorem isQualColoring_quasigroupColoring₁_iff {C : Type*} [Nontrivial C]
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q) :
    IsQualColoring {3} (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1) ↔
      SatisfiesThreeCycle Q := by
  obtain ⟨hcomm, _⟩ := (isCommIdempQuasigroup_iff Q).mp hQ
  have hfeeble := (isFeebleColoring_iff _).mp (isFeebleColoring_quasigroupColoring₁ hQ)
  rw [isQualColoring_iff, satisfiesThreeCycle_iff]
  constructor
  · rintro ⟨_, hqual⟩ x y z hxy hxz hyz
    have htri : ({x, y, z} : Set C).ncard ∈ ({3} : Set ℕ) := by
      simp only [Set.mem_singleton_iff, ncard_triple_eq_three]; exact ⟨hxy, hxz, hyz⟩
    obtain ⟨u, w, v, huv, hvw, huw, h1, h2, h3⟩ := (hqual x y z).mp htri
    simp only [quasigroupColoring₁_get] at h1 h2 h3
    exact ⟨u, v, w, h1, h2, by rw [hcomm w u]; exact h3⟩
  · intro h3
    refine ⟨hfeeble.1, fun a b d ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
    · simp only [Set.mem_singleton_iff, ncard_triple_eq_three] at hmem
      obtain ⟨u, v, w, huv, hvw, hwu⟩ := h3 a b d hmem.1 hmem.2.1 hmem.2.2
      have huv_ne : u ≠ v := by rintro rfl; exact hmem.2.2 (by rw [← hvw, ← hwu, hcomm])
      have hvw_ne : v ≠ w := by rintro rfl; exact hmem.2.1 (by rw [← huv, ← hwu, hcomm])
      have huw_ne : u ≠ w := by rintro rfl; exact hmem.1 (by rw [← huv, ← hvw, hcomm])
      exact ⟨u, w, v, huv_ne, hvw_ne, huw_ne,
        by simp [huv], by simp [hvw], by simp [hcomm u w, hwu]⟩
    · rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
      exact hfeeble.2 x y z hxz hzy hxy

/-- Lemma `lem:quasigrps` (1) → (2): if `quasigroupColoring₁ Q _` is a qualitative coloring for
`{3}`, then `quasigroupColoring₂ Q _` is also a qualitative coloring for `{3}`. -/
theorem isQualColoring_quasigroupColoring₂_of_one {C : Type*}
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q)
    (h1 : IsQualColoring {3}
      (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1)) :
    IsQualColoring {3} (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1) :=
  isQualColoring_of_emb_feeble h1 (isFeebleColoring_quasigroupColoring₂ hQ)
    ⟨some, Option.some_injective _⟩ (fun _ _ _ ↦ by simp)

/-- Algebraic form of Lemma `lem:quasigrps`: `coloringRep (quasigroupColoring₁ Q _)` is a
qualitative representation iff `Q` satisfies the `3`-cycle condition, and implies
`coloringRep (quasigroupColoring₂ Q _)` is a qualitative representation. -/
theorem coloringRep_quasigroupColoring_isQualRep {C : Type u} [Nontrivial C]
    {Q : LatinSquare C} (hQ : IsCommIdempQuasigroup Q) :
    (RelationAlgebra.IsQualRep
        (coloringRep (S := {3})
          (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1)) ↔
        SatisfiesThreeCycle Q) ∧
      (RelationAlgebra.IsQualRep
        (coloringRep (S := {3})
          (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1)) →
        RelationAlgebra.IsQualRep
          (coloringRep (S := {3})
            (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1))) := by
  simp only [coloringRep_isQualRep_iff]
  exact ⟨isQualColoring_quasigroupColoring₁_iff hQ, isQualColoring_quasigroupColoring₂_of_one hQ⟩

end QuasigroupColorings

/-! ### Standard odd-order construction `Q_n` (Lemma `lem:Qn`) -/

section MidpointQuasigroup

private lemma two_mul_inv_of_odd {n : ℕ} (hn : Odd n) :
    (2 : ZMod n) * (2 : ZMod n)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr hn)

/-- The standard odd-order commutative idempotent midpoint quasigroup `i · j = (i + j) / 2` on
`ZMod n` for odd `n`. -/
def midpointQuasigroup (n : ℕ) (hn : Odd n) : LatinSquare (ZMod n) where
  toFun i j := (i + j) * (2 : ZMod n)⁻¹
  row_bijective i := by
    have hinv := two_mul_inv_of_odd hn
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ 2 * z - i, fun j ↦ ?_, fun z ↦ ?_⟩
    · dsimp only
      calc 2 * ((i + j) * (2 : ZMod n)⁻¹) - i
          = (i + j) * ((2 : ZMod n) * (2 : ZMod n)⁻¹) - i := by ring
        _ = j := by rw [hinv]; ring
    · dsimp only; rw [show (i + (2 * z - i)) * (2 : ZMod n)⁻¹ =
        z * ((2 : ZMod n) * (2 : ZMod n)⁻¹) from by ring, hinv]; ring
  col_bijective j := by
    have hinv := two_mul_inv_of_odd hn
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ 2 * z - j, fun i ↦ ?_, fun z ↦ ?_⟩
    · dsimp only
      calc 2 * ((i + j) * (2 : ZMod n)⁻¹) - j
          = (i + j) * ((2 : ZMod n) * (2 : ZMod n)⁻¹) - j := by ring
        _ = i := by rw [hinv]; ring
    · dsimp only; rw [show ((2 * z - j) + j) * (2 : ZMod n)⁻¹ =
        z * ((2 : ZMod n) * (2 : ZMod n)⁻¹) from by ring, hinv]; ring

lemma midpointQuasigroup_def (n : ℕ) (hn : Odd n) :
    (midpointQuasigroup n hn : ZMod n → ZMod n → ZMod n) =
      fun i j ↦ (i + j) * (2 : ZMod n)⁻¹ := by
  unfold midpointQuasigroup; rfl

@[simp] lemma midpointQuasigroup_apply (n : ℕ) (hn : Odd n) (i j : ZMod n) :
    midpointQuasigroup n hn i j = (i + j) * (2 : ZMod n)⁻¹ := by
  unfold midpointQuasigroup; rfl

lemma isCommIdempQuasigroup_midpointQuasigroup (n : ℕ) (hn : Odd n) :
    IsCommIdempQuasigroup (midpointQuasigroup n hn) := by
  have hinv := two_mul_inv_of_odd hn
  rw [isCommIdempQuasigroup_iff]
  refine ⟨fun i j ↦ by simp [add_comm], fun i ↦ ?_⟩
  simp only [midpointQuasigroup_apply]
  rw [show (i + i) * (2 : ZMod n)⁻¹ = i * ((2 : ZMod n) * (2 : ZMod n)⁻¹) from by ring, hinv]; ring

/-- Lemma `lem:Qn`: for every odd `n`, `midpointQuasigroup n hn` satisfies the `3`-cycle
condition. (Note: for `n = 1`, this holds vacuously as `ZMod 1` has no `3` distinct elements;
the non-vacuous regime is odd `n ≥ 3`.) -/
theorem satisfiesThreeCycle_midpointQuasigroup (n : ℕ) (hn : Odd n) :
    SatisfiesThreeCycle (midpointQuasigroup n hn) := by
  have hinv := two_mul_inv_of_odd hn
  rw [satisfiesThreeCycle_iff]
  intro i j k _ _ _
  refine ⟨i + k - j, i + j - k, j + k - i, ?_, ?_, ?_⟩ <;> simp only [midpointQuasigroup_apply]
  · rw [show ((i + k - j) + (i + j - k)) * (2 : ZMod n)⁻¹ =
      i * ((2 : ZMod n) * (2 : ZMod n)⁻¹) from by ring, hinv]; ring
  · rw [show ((i + j - k) + (j + k - i)) * (2 : ZMod n)⁻¹ =
      j * ((2 : ZMod n) * (2 : ZMod n)⁻¹) from by ring, hinv]; ring
  · rw [show ((j + k - i) + (i + k - j)) * (2 : ZMod n)⁻¹ =
      k * ((2 : ZMod n) * (2 : ZMod n)⁻¹) from by ring, hinv]; ring

/-- Concrete qualitative representation of `ChromaticAlg (Fin n) {3}` for odd `n ≥ 3`, obtained
by transferring `quasigroupColoring₁` on `midpointQuasigroup n hn` along `ZMod.finEquiv n`. -/
lemma isQualitativelyRepresentable_trichromatic_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {3}) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ZMod.card]; omega
  have hQ := isCommIdempQuasigroup_midpointQuasigroup n hn
  have hqualZ := (isQualColoring_iff _).mp
    ((isQualColoring_quasigroupColoring₁_iff hQ).mpr (satisfiesThreeCycle_midpointQuasigroup n hn))
  let e := (ZMod.finEquiv n).toEquiv
  let c : SimpleGraph.TopEdgeLabeling (ZMod n) (Fin n) :=
    (quasigroupColoring₁ (midpointQuasigroup n hn)
      ((isCommIdempQuasigroup_iff _).mp hQ).1).compRight e.symm
  have hc : IsQualColoring {3} c := by
    rw [isQualColoring_iff, isSurjectiveColoring_iff]
    refine ⟨⟨⟨0⟩, fun a ↦ ?_⟩, fun a b d ↦ ?_⟩
    · obtain ⟨x, y, hxy, hcxy⟩ := ((isSurjectiveColoring_iff _).mp hqualZ.1).2 (e a)
      exact ⟨x, y, hxy, by simp [c, SimpleGraph.EdgeLabeling.compRight_get, hcxy]⟩
    · have hcard : ({a, b, d} : Set (Fin n)).ncard = ({e a, e b, e d} : Set (ZMod n)).ncard := by
        simpa [Set.image_insert_eq, Set.image_singleton] using
          (Set.ncard_image_of_injective ({a, b, d} : Set (Fin n)) e.injective).symm
      rw [hcard, hqualZ.2 (e a) (e b) (e d)]
      simp only [c, SimpleGraph.EdgeLabeling.compRight_get, Equiv.symm_apply_eq]
  exact (isQualitativelyRepresentable_iff_coloring (C := Fin n) {3}).mpr ⟨ZMod n, c, hc⟩

end MidpointQuasigroup

/-! ### Theorem `thm:trichromatic` (classification and structure) -/

section TrichromaticClassification

/-- For `n = 1`, `ChromaticAlg (Fin 1) {3}` is strongly representable on `Fin 2` (`K_2`), because
no trichromatic triple exists in `Fin 1` and `K_2` has no triangles. -/
theorem isStronglyRepresentable_trichromatic_one :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {3}) := by
  rw [isStronglyRepresentable_iff_coloring]
  refine ⟨Fin 2, constantColoring (Fin 2) (0 : Fin 1), ?_⟩
  rw [isStrongColoring_iff_paper, isSurjectiveColoring_iff]
  refine ⟨⟨⟨0⟩, fun a ↦ ⟨0, 1, Fin.zero_ne_one, by simp [Subsingleton.elim a 0]⟩⟩,
    fun a b d ↦ ?_, fun a b d ↦ ?_⟩
  · have hnc1 : ({a, b, d} : Set (Fin 1)).ncard = 1 := by
      rw [ncard_triple_eq_one]; exact ⟨Subsingleton.elim a b, Subsingleton.elim b d⟩
    rw [hnc1]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, OfNat.one_ne_ofNat,
      or_self, not_false_eq_true, and_true, true_or, true_iff]
    rintro ⟨x, y, z, hxz, hzy, hxy, _⟩
    have hle := Finset.card_le_univ ({x, y, z} : Finset (Fin 2))
    rw [Finset.card_triple_eq_three_iff.mpr ⟨hxy, hxz, hzy.symm⟩, Fintype.card_fin] at hle
    omega
  · have hle : ({a, b, d} : Set (Fin 1)).ncard ≤ 1 := by
      have := Set.ncard_le_ncard (Set.subset_univ ({a, b, d} : Set (Fin 1))) (Set.toFinite _)
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using this
    constructor
    · intro hmem; rw [Set.mem_singleton_iff] at hmem; omega
    · intro hfor
      obtain ⟨z, h0z, hzy, _⟩ := hfor 0 1 Fin.zero_ne_one (by simp [Subsingleton.elim d 0])
      fin_cases z <;> [exact False.elim (h0z rfl); exact False.elim (hzy rfl)]

theorem isQualitativelyRepresentable_trichromatic_one :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 1) {3}) := by
  have hstr := isStronglyRepresentable_trichromatic_one
  rw [chromaticAlg_isStronglyRepresentable_iff_square,
    RelationAlgebra.isStronglySquareRepresentable_iff] at hstr
  obtain ⟨U, φ, hφ⟩ := hstr
  rw [RelationAlgebra.isQualitativelyRepresentable_iff]
  exact ⟨U, φ, hφ.isQualRep⟩

private lemma exists_finite_qualColoring_trichromatic {n : ℕ}
    (hrep : RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {3})) :
    ∃ (V : Type) (_ : Fintype V),
      ∃ c : SimpleGraph.TopEdgeLabeling V (Fin n), IsQualColoring {3} c := by
  rw [RelationAlgebra.isQualitativelyRepresentable_iff] at hrep
  obtain ⟨U, φ, hφ⟩ := hrep
  have : Finite (ChromaticAlg (Fin n) {3}) :=
    Finite.of_injective (fun X : ChromaticAlg (Fin n) {3} ↦ X.carrier)
      (fun _ _ h ↦ RelationAlgebra.ComplexAlgebra.ext h)
  obtain ⟨V, hfinV, ψ, hψ, _⟩ := RelationAlgebra.exists_finite_qualRep_card_le ⟨U, φ, hφ⟩
  let c := toEdgeLabeling hψ.isHerdMap hψ.isHerdMap.isAtomCovering_of_finite
  refine ⟨V, hfinV, c, (coloringRep_isQualRep_iff c).mp ?_⟩
  rwa [coloringRep_toEdgeLabeling]

lemma feeble_of_qualColoring_trichromatic {V : Type*} {C : Type*}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c)
    (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) :
    ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ) :=
  (((isQualColoring_iff c).mp hc).2 _ _ _).mpr ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩

private lemma incident_edges_injective_of_trichromatic {V : Type*} {C : Type*}
    {c : SimpleGraph.TopEdgeLabeling V C}
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (heq : c.get v x hvx = c.get v y hvy) :
    x = y := by
  by_contra hxy
  have hmem := hfeeble v y x hvx hxy hvy
  rw [Set.mem_singleton_iff, ncard_triple_eq_three] at hmem
  exact hmem.2.1 heq

private lemma labelGraph_unique_edge_in_subset {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] {c : SimpleGraph.TopEdgeLabeling V C}
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    {a : C} {S : Finset V} (hS : S.card = 3)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ (c.labelGraph a).edgeFinset)
    (he₂ : e₂ ∈ (c.labelGraph a).edgeFinset)
    (hs₁ : e₁.toFinset ⊆ S) (hs₂ : e₂.toFinset ⊆ S) :
    e₁ = e₂ := by
  have hinter : (e₁.toFinset ∩ e₂.toFinset).Nonempty := by
    have h1 := SimpleGraph.card_toFinset_mem_edgeFinset ⟨e₁, he₁⟩
    have h2 := SimpleGraph.card_toFinset_mem_edgeFinset ⟨e₂, he₂⟩
    change e₁.toFinset.card = 2 at h1; change e₂.toFinset.card = 2 at h2
    have hu : (e₁.toFinset ∪ e₂.toFinset).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset hs₁ hs₂)
    have hsum := Finset.card_inter_add_card_union e₁.toFinset e₂.toFinset
    rw [← Finset.card_pos]; omega
  obtain ⟨v, hv⟩ := hinter
  rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at hv
  rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
  obtain ⟨u₁, rfl⟩ := Sym2.mem_iff_exists.mp hv.1
  obtain ⟨u₂, rfl⟩ := Sym2.mem_iff_exists.mp hv.2
  obtain ⟨hvu₁, hc₁⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj v u₁).mp he₁
  obtain ⟨hvu₂, hc₂⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj v u₂).mp he₂
  rw [incident_edges_injective_of_trichromatic hfeeble hvu₁ hvu₂ (hc₁.trans hc₂.symm)]

private noncomputable def triColors {V C : Type*} [DecidableEq C]
    (c : SimpleGraph.TopEdgeLabeling V C) (S : Finset V) : Finset C :=
  S.offDiag.attach.image fun p ↦ c.get p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2

private lemma mem_triColors_iff {V C : Type*} [DecidableEq C]
    (c : SimpleGraph.TopEdgeLabeling V C) (S : Finset V) (col : C) :
    col ∈ triColors c S ↔ ∃ u ∈ S, ∃ v ∈ S, ∃ huv : u ≠ v, c.get u v huv = col := by
  simp only [triColors, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists, Finset.mem_offDiag]
  exact ⟨fun ⟨u, v, ⟨hu, hv, huv⟩, hget⟩ ↦ ⟨u, hu, v, hv, huv, hget⟩,
    fun ⟨u, hu, v, hv, huv, hget⟩ ↦ ⟨u, v, ⟨hu, hv, huv⟩, hget⟩⟩

private lemma triColors_triple {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : SimpleGraph.TopEdgeLabeling V C) {x y z : V} (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) :
    triColors c {x, y, z} = {c.get x z hxz, c.get z y hzy, c.get x y hxy} := by
  ext col; rw [mem_triColors_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact False.elim (huv rfl)
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (rw [SimpleGraph.EdgeLabeling.get_comm]; exact Or.inl rfl)
      | (rw [SimpleGraph.EdgeLabeling.get_comm]; exact Or.inr (Or.inl rfl))
      | (rw [SimpleGraph.EdgeLabeling.get_comm]; exact Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, Or.inl rfl, z, Or.inr (Or.inr rfl), hxz, rfl⟩
    · exact ⟨z, Or.inr (Or.inr rfl), y, Or.inr (Or.inl rfl), hzy, rfl⟩
    · exact ⟨x, Or.inl rfl, y, Or.inr (Or.inl rfl), hxy, rfl⟩

private lemma card_triColors_eq_three {V C : Type*} [DecidableEq C]
    {c : SimpleGraph.TopEdgeLabeling V C}
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    {S : Finset V} (hS : S.card = 3) :
    (triColors c S).card = 3 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  rw [triColors_triple c hxz hyz.symm hxy]
  have h := hfeeble x y z hxz hyz.symm hxy
  rw [Set.mem_singleton_iff, ncard_triple_eq_three] at h
  exact Finset.card_triple_eq_three_iff.mpr h

lemma card_sub_one_le_of_qualColoring {V : Type*} {C : Type*} [Fintype V] [Fintype C]
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c) :
    Fintype.card V - 1 ≤ Fintype.card C := by
  classical
  obtain ⟨v₀⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).1
  let f : {x : V // x ≠ v₀} → C := fun x ↦ c.get v₀ x.1 x.2.symm
  have hf : Function.Injective f := fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦ Subtype.ext
    (incident_edges_injective_of_trichromatic (feeble_of_qualColoring_trichromatic hc)
      hx.symm hy.symm hxy)
  have hle := Fintype.card_le_of_injective f hf
  have hsub : Fintype.card {x : V // x ≠ v₀} = Fintype.card V - 1 := by simp [Fintype.card_unique]
  omega

private lemma triColors_surjOn {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c) :
    Set.SurjOn (triColors c)
      (Finset.univ.powersetCard 3 : Finset (Finset V))
      (Finset.univ.powersetCard 3 : Finset (Finset C)) := by
  classical
  have hc' := (isQualColoring_iff c).mp hc
  intro T hT; rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hT.2
  have hnc : ({a, b, d} : Set C).ncard ∈ ({3} : Set ℕ) := by
    rw [Set.mem_singleton_iff, ncard_triple_eq_three]; exact ⟨hab, had, hbd⟩
  obtain ⟨x, y, z, hxz, hzy, hxy, hxza, hzyb, hxyd⟩ := (hc'.2 a b d).mp hnc
  refine ⟨{x, y, z}, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Finset.card_triple_eq_three_iff.mpr ⟨hxy, hxz, hzy.symm⟩⟩), ?_⟩
  rw [triColors_triple c hxz hzy hxy, hxza, hzyb, hxyd]

private lemma card_trichromatic_le_choose_three {V : Type*} {C : Type*} [Fintype V] [Fintype C]
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c) :
    (Fintype.card C).choose 3 ≤ (Fintype.card V).choose 3 := by
  classical
  simpa [Finset.card_powersetCard] using Finset.card_le_card_of_surjOn _ (triColors_surjOn hc)

private lemma nat_le_of_choose_three_le {n m : ℕ} (hn : 3 ≤ n)
    (hle : n.choose 3 ≤ m.choose 3) : n ≤ m := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < n.choose 3 := Nat.choose_pos hn
  by_cases hm : m < 3
  · rw [Nat.choose_eq_zero_of_lt hm] at hle; omega
  · push Not at hm
    have hstep : ∀ k, 2 ≤ k → k.choose 3 < (k + 1).choose 3 := fun k hk ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ']
      have hp : 0 < k.choose 2 := Nat.choose_pos hk; omega
    have hlt' : ∀ b, 2 ≤ m → m < b → m.choose 3 < b.choose 3 := fun b hm2 hmb ↦ by
      induction b with
      | zero => omega
      | succ b ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmb with hltb | rfl
        · exact (ih hltb).trans (hstep b (by omega))
        · exact hstep m hm2
    have := hlt' n (by omega) hlt; omega

private lemma ne_two_of_trichromatic_qual {n : ℕ}
    (hrep : RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {3})) :
    n ≠ 2 := by
  classical
  rintro rfl
  obtain ⟨V, _, c, hc⟩ := exists_finite_qualColoring_trichromatic hrep
  have hle : Fintype.card V - 1 ≤ 2 := by
    simpa [Fintype.card_fin] using card_sub_one_le_of_qualColoring hc
  have hsurj := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).2
  obtain ⟨x₀, y₀, hxy₀, h0⟩ := hsurj 0
  obtain ⟨x₁, y₁, hxy₁, h1⟩ := hsurj 1
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨x₀, y₀, hxy₀⟩⟩; exact Fintype.one_lt_card
  have hne2 : Fintype.card V ≠ 2 := fun hcard2 ↦ by
    have heqV : (Finset.univ : Finset V) = {x₀, y₀} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hxy₀, Finset.card_univ, hcard2])).symm
    have hx₁ : x₁ ∈ ({x₀, y₀} : Finset V) := heqV ▸ Finset.mem_univ x₁
    have hy₁ : y₁ ∈ ({x₀, y₀} : Finset V) := heqV ▸ Finset.mem_univ y₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
    have hs : s(x₀, y₀) = s(x₁, y₁) := by
      rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl <;>
        first | exact False.elim (hxy₁ rfl) | rfl | exact Sym2.eq_swap
    have hget : c.get x₀ y₀ hxy₀ = c.get x₁ y₁ hxy₁ := by
      simp only [SimpleGraph.EdgeLabeling.get_eq]; exact congrArg _ (Subtype.ext hs)
    exact Fin.zero_ne_one (h0.symm.trans (hget.trans h1))
  let e := Fintype.equivFinOfCardEq (show Fintype.card V = 3 by omega)
  have htri := feeble_of_qualColoring_trichromatic hc (e.symm 0) (e.symm 1) (e.symm 2)
    (e.symm.injective.ne (by decide)) (e.symm.injective.ne (by decide))
    (e.symm.injective.ne (by decide))
  have hle2 : ({c.get (e.symm 0) (e.symm 2) (e.symm.injective.ne (by decide)),
      c.get (e.symm 2) (e.symm 1) (e.symm.injective.ne (by decide)),
      c.get (e.symm 0) (e.symm 1) (e.symm.injective.ne (by decide))} : Set (Fin 2)).ncard ≤ 2 := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set (Fin 2)))
  rw [Set.mem_singleton_iff] at htri; omega

private lemma even_of_regular_matching {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 1) : Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  exact ⟨G.edgeFinset.card, by omega⟩

private lemma labelGraph_degree_le_one {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (c : SimpleGraph.TopEdgeLabeling V C)
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    (v : V) (col : C) : (c.labelGraph col).degree v ≤ 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro x hx y hy
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hx hy
  exact incident_edges_injective_of_trichromatic hfeeble hx.1 hy.1 (hx.2.trans hy.2.symm)

private lemma bij_incident_of_card_add_one {V C : Type*} [Fintype V] [Fintype C]
    {c : SimpleGraph.TopEdgeLabeling V C}
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    (hcard : Fintype.card V = Fintype.card C + 1) (v₀ : V) :
    Function.Bijective (fun w : {w : V // w ≠ v₀} ↦ c.get v₀ w.1 w.2.symm) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦
    Subtype.ext (incident_edges_injective_of_trichromatic hfeeble hx.symm hy.symm hxy), ?_⟩
  have h1 : Fintype.card {w : V // w ≠ v₀} = Fintype.card V - 1 := by simp [Fintype.card_unique]
  omega

private lemma labelGraph_degree_eq_one_of_card_eq_add_one {V C : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c : SimpleGraph.TopEdgeLabeling V C}
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    (hcard : Fintype.card V = Fintype.card C + 1) (v : V) (col : C) :
    (c.labelGraph col).degree v = 1 := by
  classical
  have hsum : ∑ a : C, (c.labelGraph a).degree v = Fintype.card C := by
    have hbij := bij_incident_of_card_add_one hfeeble hcard v
    have hdeg1 : ∀ a : C, (c.labelGraph a).degree v = 1 := fun a ↦ by
      obtain ⟨⟨w, hw⟩, hfw⟩ := hbij.surjective a
      have hle := labelGraph_degree_le_one c hfeeble v a
      have hpos : 0 < (c.labelGraph a).degree v := by
        rw [SimpleGraph.degree_pos_iff_exists_adj]
        exact ⟨w, (SimpleGraph.TopEdgeLabeling.labelGraph_adj v w).mpr ⟨hw.symm, hfw⟩⟩
      omega
    simp [hdeg1]
  have hle : ∀ a : C, (c.labelGraph a).degree v ≤ 1 := labelGraph_degree_le_one c hfeeble v
  by_contra hne
  have hsum_lt : ∑ a : C, (c.labelGraph a).degree v < ∑ _a : C, 1 :=
    Finset.sum_lt_sum (fun a _ ↦ hle a) ⟨col, Finset.mem_univ col, Nat.lt_of_le_of_ne (hle col) hne⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_lt; omega

private lemma odd_and_card_labelGraph_edges_of_card_eq {V C : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c)
    (hcard3 : 3 ≤ Fintype.card C) (hcard : Fintype.card V = Fintype.card C) :
    Odd (Fintype.card C) ∧
      ∀ a : C, 2 * (c.labelGraph a).edgeFinset.card = Fintype.card C - 1 := by
  classical
  have hfeeble := feeble_of_qualColoring_trichromatic hc
  have hmaps : Set.MapsTo (triColors c)
      (Finset.univ.powersetCard 3 : Finset (Finset V))
      (Finset.univ.powersetCard 3 : Finset (Finset C)) := fun S hS ↦ by
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, card_triColors_eq_three hfeeble hS.2⟩
  have hsurj := triColors_surjOn hc
  have hbij : Set.BijOn (triColors c) (Finset.univ.powersetCard 3 : Finset (Finset V))
      (Finset.univ.powersetCard 3 : Finset (Finset C)) :=
    ⟨hmaps, Finset.injOn_of_surjOn_of_card_le (triColors c) hmaps hsurj (by simp [hcard]), hsurj⟩
  have h2m : ∀ a : C, 2 * (c.labelGraph a).edgeFinset.card = Fintype.card C - 1 := by
    intro a
    let T_C := (Finset.univ.powersetCard 3 : Finset (Finset C)).filter (fun T ↦ a ∈ T)
    let T_V := (Finset.univ.powersetCard 3 : Finset (Finset V)).filter (fun S ↦ a ∈ triColors c S)
    have hcard_TC : T_C.card = (Fintype.card C - 1).choose 2 := by
      have h1 : T_C = (Finset.univ.powersetCard 3 : Finset (Finset C)).filter ({a} ⊆ ·) := by
        ext T; simp [T_C]
      rw [h1, Finset.card_filter_powersetCard_subset {a} Finset.univ 3 (Finset.subset_univ _)
        (by simp)]; simp
    have hcard_TV_eq_TC : T_V.card = T_C.card := by
      refine Finset.card_nbij (triColors c)
        (fun S hS ↦ by rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢; exact ⟨hmaps hS.1, hS.2⟩)
        (fun S₁ hS₁ S₂ hS₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂; exact hbij.injOn hS₁.1 hS₂.1 heq)
        (fun T hT ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hT
          obtain ⟨S, hS1, hS2⟩ := hbij.surjOn hT.1
          exact ⟨S, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS1, hS2.symm ▸ hT.2⟩), hS2⟩)
    let validPairs := ((c.labelGraph a).edgeFinset ×ˢ (Finset.univ : Finset V)).filter
      (fun p ↦ p.2 ∉ p.1)
    have hvalid_card : validPairs.card =
        (c.labelGraph a).edgeFinset.card * (Fintype.card V - 2) := by
      have hfib : validPairs = (c.labelGraph a).edgeFinset.biUnion
          (fun e ↦ (Finset.univ \ e.toFinset).map
            ⟨fun w ↦ (e, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        ext ⟨e, w⟩
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          true_and, Finset.mem_biUnion, Finset.mem_map, Finset.mem_sdiff, Sym2.mem_toFinset]
        exact ⟨fun ⟨he, hw⟩ ↦ ⟨e, he, w, hw, rfl⟩, fun ⟨_, he', _, hw', heq⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact ⟨he', hw'⟩⟩
      rw [hfib, Finset.card_biUnion]
      · simp_rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ]
        rw [Finset.sum_congr rfl (fun e he ↦ by
          rw [SimpleGraph.card_toFinset_mem_edgeFinset ⟨e, he⟩]), Finset.sum_const, smul_eq_mul]
      · intro e₁ _ e₂ _ hne
        change Disjoint ((Finset.univ \ e₁.toFinset).map _) ((Finset.univ \ e₂.toFinset).map _)
        rw [Finset.disjoint_left]; rintro ⟨e, w⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, h1eq⟩; rcases h2 with ⟨_, _, h2eq⟩
        exact hne ((Prod.ext_iff.mp h1eq).1.trans (Prod.ext_iff.mp h2eq).1.symm)
    have hmap_pairs_bij : validPairs.card = T_V.card := by
      refine Finset.card_nbij (fun p ↦ insert p.2 p.1.toFinset) ?_ ?_ ?_
      · rintro ⟨e, w⟩ hp; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨he, _⟩, hw⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.card_insert_of_notMem (by simpa [Sym2.mem_toFinset] using hw),
          SimpleGraph.card_toFinset_mem_edgeFinset ⟨e, he⟩, mem_triColors_iff]
        refine ⟨⟨Finset.subset_univ _, rfl⟩, ?_⟩
        rw [SimpleGraph.mem_edgeFinset] at he; induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, hcuv⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp he
          exact ⟨u, Finset.mem_insert_of_mem (by simp), v, Finset.mem_insert_of_mem (by simp),
            huv, hcuv⟩
      · rintro ⟨e₁, w₁⟩ hp₁ ⟨e₂, w₂⟩ hp₂ heq_set
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        rcases hp₁ with ⟨⟨he₁, _⟩, hw₁⟩; rcases hp₂ with ⟨⟨he₂, _⟩, hw₂⟩; dsimp only at heq_set
        have hcardS : (insert w₁ e₁.toFinset).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simpa [Sym2.mem_toFinset] using hw₁),
            SimpleGraph.card_toFinset_mem_edgeFinset ⟨e₁, he₁⟩]
        have he_eq : e₁ = e₂ := labelGraph_unique_edge_in_subset hfeeble hcardS he₁ he₂
          (Finset.subset_insert _ _) (heq_set ▸ Finset.subset_insert _ _)
        subst he_eq
        rcases Finset.mem_insert.mp (heq_set ▸ Finset.mem_insert_self w₁ e₁.toFinset) with rfl | h
        · rfl
        · exact False.elim ((by simpa [Sym2.mem_toFinset] using hw₁ : w₁ ∉ e₁.toFinset) h)
      · intro S hS; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
        rcases hS with ⟨⟨_, hS3⟩, haS⟩; rw [mem_triColors_iff] at haS
        obtain ⟨x, hxS, y, hyS, hxy, hcxy⟩ := haS
        have hz_ex : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
          by_contra hno; push Not at hno
          have := (Finset.card_le_card (fun z hz ↦ by
            by_contra hz2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz2
            exact hz2.2 (hno z hz hz2.1) : S ⊆ {x, y})).trans
              (Finset.card_le_two (a := x) (b := y)); omega
        obtain ⟨z, hzS, hzx, hzy⟩ := hz_ex
        have he_mem : s(x, y) ∈ (c.labelGraph a).edgeFinset := SimpleGraph.mem_edgeFinset.mpr
          ((SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, hcxy⟩)
        refine ⟨(s(x, y), z), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨he_mem, Finset.mem_univ _⟩, by simp [Sym2.mem_iff, hzx, hzy]⟩),
          Finset.eq_of_subset_of_card_le (fun t ht ↦ by
            simp only [Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff] at ht
            rcases ht with rfl | rfl | rfl <;> assumption) ?_⟩
        rw [hS3, Finset.card_insert_of_notMem (by simp [Sym2.mem_toFinset, hzx, hzy]),
          SimpleGraph.card_toFinset_mem_edgeFinset ⟨s(x, y), he_mem⟩]
    have h1 : (Fintype.card C - 2) * (c.labelGraph a).edgeFinset.card =
        (Fintype.card C - 1).choose 2 := by
      have hcomb := hvalid_card.symm.trans (hmap_pairs_bij.trans hcard_TV_eq_TC)
      rw [hcard_TC, hcard, mul_comm] at hcomb; exact hcomb
    have h2 : (Fintype.card C - 1) * (Fintype.card C - 2) =
        2 * ((Fintype.card C - 1).choose 2) := by
      rw [Nat.choose_two_right, show Fintype.card C - 1 - 1 = Fintype.card C - 2 from by omega]
      exact (Nat.mul_div_cancel' (by
        simpa [show Fintype.card C - 1 - 1 = Fintype.card C - 2 from by omega] using
          (Nat.even_mul_pred_self (Fintype.card C - 1)).two_dvd)).symm
    exact Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card C - 2 by omega) <| by
      calc (Fintype.card C - 2) * (2 * (c.labelGraph a).edgeFinset.card)
          = 2 * ((Fintype.card C - 2) * (c.labelGraph a).edgeFinset.card) := by ring
        _ = (Fintype.card C - 2) * (Fintype.card C - 1) := by rw [h1, ← h2, mul_comm]
  have hodd : Odd (Fintype.card C) := by
    obtain ⟨a⟩ : Nonempty C := by rw [← Fintype.card_pos_iff]; omega
    exact ⟨(c.labelGraph a).edgeFinset.card, by have := h2m a; omega⟩
  exact ⟨hodd, h2m⟩

/-- First half of Theorem `thm:trichromatic` (including the `n = 1` case on `K_2`): for `1 ≤ n`,
`ChromaticAlg (Fin n) {3}` is qualitatively representable if and only if `n = 1` or
`3 ≤ n ∧ Odd n`. -/
theorem isQualitativelyRepresentable_trichromatic_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {3}) ↔
      n = 1 ∨ (3 ≤ n ∧ Odd n) := by
  classical
  constructor
  · intro hrep
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    have hn2 : n ≠ 2 := ne_two_of_trichromatic_qual hrep
    have hn3 : 3 ≤ n := by omega
    refine Or.inr ⟨hn3, ?_⟩
    obtain ⟨V, hfinV, c, hc⟩ := exists_finite_qualColoring_trichromatic hrep
    have hupper : Fintype.card V ≤ n + 1 := by
      have h := card_sub_one_le_of_qualColoring hc; rw [Fintype.card_fin] at h; omega
    have hlower : n ≤ Fintype.card V := by
      have h := card_trichromatic_le_choose_three hc; rw [Fintype.card_fin] at h
      exact nat_le_of_choose_three_le hn3 h
    rcases (by omega : Fintype.card V = n ∨ Fintype.card V = n + 1) with hcard | hcard
    · have hres := odd_and_card_labelGraph_edges_of_card_eq hc (by simpa)
        (by simpa [Fintype.card_fin] using hcard)
      simpa [Fintype.card_fin] using hres.1
    · have heven : Even (Fintype.card V) := by
        refine even_of_regular_matching (c.labelGraph ⟨0, by omega⟩) (fun v ↦ ?_)
        exact labelGraph_degree_eq_one_of_card_eq_add_one
          (feeble_of_qualColoring_trichromatic hc)
          (by simpa [Fintype.card_fin] using hcard) v ⟨0, by omega⟩
      rw [hcard] at heven; exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
  · rintro (rfl | ⟨hn3, hodd⟩)
    · exact isQualitativelyRepresentable_trichromatic_one
    · exact isQualitativelyRepresentable_trichromatic_of_odd hn3 hodd

/-- Exact intended-regime version of Theorem `thm:trichromatic` for `3 ≤ n`. -/
theorem isQualitativelyRepresentable_trichromatic_iff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {3}) ↔ Odd n := by
  rw [isQualitativelyRepresentable_trichromatic_iff (by omega)]
  constructor
  · rintro (rfl | ⟨_, ho⟩) <;> [omega; exact ho]
  · exact fun ho ↦ Or.inr ⟨hn, ho⟩

lemma classify_add_one_aux {V' C : Type*} [Fintype V'] [Fintype C]
    (c' : SimpleGraph.TopEdgeLabeling V' C) (hc' : IsQualColoring {3} c')
    (hcard' : Fintype.card V' = Fintype.card C + 1) (v₀ : V') :
    ∃ (Q : LatinSquare C) (hQ : IsCommIdempQuasigroup Q) (e : V' ≃ Option C),
      e v₀ = none ∧
      IsQualColoring {3} (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1) ∧
      ∀ (x y : V') (hxy : x ≠ y),
        c'.get x y hxy =
          (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1).get
            (e x) (e y) (e.injective.ne hxy) := by
  classical
  have hfeeble' := feeble_of_qualColoring_trichromatic hc'
  let f : {x : V' // x ≠ v₀} → C := fun x ↦ c'.get v₀ x.1 x.2.symm
  let fEquiv : {x : V' // x ≠ v₀} ≃ C :=
    Equiv.ofBijective f (bij_incident_of_card_add_one hfeeble' hcard' v₀)
  let e : V' ≃ Option C :=
    { toFun := fun v ↦ if hv : v = v₀ then none else some (fEquiv ⟨v, hv⟩)
      invFun := fun o ↦ match o with | none => v₀ | some i => (fEquiv.symm i).1
      left_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv]
      right_inv := fun o ↦ by cases o with | none => simp | some i => simp [(fEquiv.symm i).2] }
  have he_v0 : e v₀ = none := by simp [e]
  have he_ne_v0 : ∀ i : C, e.symm (some i) ≠ v₀ := fun i ↦ (fEquiv.symm i).2
  have he_v_eq : ∀ i : C, c'.get v₀ (e.symm (some i)) (he_ne_v0 i).symm = i := fun i ↦ by
    change f (fEquiv.symm i) = i; exact fEquiv.apply_symm_apply i
  let qfun : C → C → C := fun i j ↦
    if hij : i = j then i
    else c'.get (e.symm (some i)) (e.symm (some j)) (e.symm.injective.ne (by simp [hij]))
  have hq_comm : ∀ i j : C, qfun i j = qfun j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [qfun]
    · simp only [qfun, hij, Ne.symm hij, ↓reduceDIte]; exact SimpleGraph.EdgeLabeling.get_comm _ _ _
  have hq_idemp : ∀ i : C, qfun i i = i := fun i ↦ by simp [qfun]
  have hq_row : ∀ i : C, Function.Injective (qfun i) := fun i j₁ j₂ heq ↦ by
    by_cases hj₁ : i = j₁ <;> by_cases hj₂ : i = j₂
    · exact hj₁.symm.trans hj₂
    · exfalso; rw [← hj₁, hq_idemp i] at heq; simp only [qfun, hj₂, ↓reduceDIte] at heq
      exact (he_ne_v0 j₂).symm (incident_edges_injective_of_trichromatic hfeeble' (he_ne_v0 i) _
        (by rw [SimpleGraph.EdgeLabeling.get_comm]; exact (he_v_eq i).trans heq))
    · exfalso; rw [← hj₂, hq_idemp i] at heq; simp only [qfun, hj₁, ↓reduceDIte] at heq
      have hv : c'.get (e.symm (some i)) v₀ (he_ne_v0 i) = i := by
        rw [SimpleGraph.EdgeLabeling.get_comm]; exact he_v_eq i
      exact he_ne_v0 j₁
        (incident_edges_injective_of_trichromatic hfeeble' _ (he_ne_v0 i) (heq.trans hv.symm))
    · simp only [qfun, hj₁, hj₂, ↓reduceDIte] at heq
      exact Option.some.inj (e.symm.injective
        (incident_edges_injective_of_trichromatic hfeeble' _ _ heq))
  let Q : LatinSquare C := LatinSquare.ofIsLatinRectangle ⟨hq_row, fun j i₁ i₂ heq ↦ by
    dsimp only at heq; rw [hq_comm i₁ j, hq_comm i₂ j] at heq; exact hq_row j heq⟩
  have hQ : IsCommIdempQuasigroup Q :=
    (isCommIdempQuasigroup_iff Q).mpr ⟨hq_comm, hq_idemp⟩
  have he_agree : ∀ (x y : V') (hxy : x ≠ y),
      c'.get x y hxy =
        (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1).get
          (e x) (e y) (e.injective.ne hxy) := fun x y hxy ↦ by
    by_cases hx : x = v₀
    · subst hx
      have hey : e y = some (fEquiv ⟨y, hxy.symm⟩) := by simp [e, hxy.symm]
      rw [edgeLabeling_get_congr (quasigroupColoring₂ Q _) (e.injective.ne hxy) (by simp) he_v0 hey,
        quasigroupColoring₂_get_none_some]; rfl
    · by_cases hy : y = v₀
      · subst hy
        have hex : e x = some (fEquiv ⟨x, hx⟩) := by simp [e, hx]
        rw [SimpleGraph.EdgeLabeling.get_comm,
          edgeLabeling_get_congr (quasigroupColoring₂ Q _) (e.injective.ne hxy) (by simp) hex he_v0,
          quasigroupColoring₂_get_some_none]; rfl
      · have hex : e x = some (fEquiv ⟨x, hx⟩) := by simp [e, hx]
        have hey : e y = some (fEquiv ⟨y, hy⟩) := by simp [e, hy]
        have hne_ij : fEquiv ⟨x, hx⟩ ≠ fEquiv ⟨y, hy⟩ := fun h ↦
          hxy (congrArg Subtype.val (fEquiv.injective h))
        rw [edgeLabeling_get_congr (quasigroupColoring₂ Q _) (e.injective.ne hxy)
            (by simp [hne_ij]) hex hey, quasigroupColoring₂_get_some_some]
        change c'.get x y hxy = qfun (fEquiv ⟨x, hx⟩) (fEquiv ⟨y, hy⟩); dsimp only [qfun]
        split_ifs with h
        · exact absurd h hne_ij
        · have hsx : e.symm (some (fEquiv ⟨x, hx⟩)) = x := by rw [← hex, e.symm_apply_apply]
          have hsy : e.symm (some (fEquiv ⟨y, hy⟩)) = y := by rw [← hey, e.symm_apply_apply]
          exact edgeLabeling_get_congr c' hxy _ hsx.symm hsy.symm
  exact ⟨Q, hQ, e, he_v0,
    isQualColoring_of_emb_feeble hc' (isFeebleColoring_quasigroupColoring₂ hQ) e.toEmbedding
      he_agree, he_agree⟩

lemma finite_of_trichromatic_feeble {V C : Type*}
    {c : SimpleGraph.TopEdgeLabeling V C} [Finite C]
    (hfeeble : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ ({3} : Set ℕ))
    (v₀ : V) : Finite V := by
  classical
  have : Finite {w : V // w ≠ v₀} := Finite.of_injective
    (fun w ↦ c.get v₀ w.1 w.2.symm) fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦
      Subtype.ext (incident_edges_injective_of_trichromatic hfeeble hx.symm hy.symm hxy)
  refine Finite.of_injective (fun v : V ↦ if hv : v = v₀ then none else some (⟨v, hv⟩ :
    {w : V // w ≠ v₀})) fun v₁ v₂ h ↦ ?_
  by_cases h1 : v₁ = v₀ <;> by_cases h2 : v₂ = v₀
  · exact h1.trans h2.symm
  · simp only [h1, h2, ↓reduceDIte] at h; cases h
  · simp only [h1, h2, ↓reduceDIte] at h; cases h
  · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h; exact h

private lemma card_ne_two_of_trichromatic_qual {V C : Type*} [Finite V] [Fintype C]
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c) :
    Fintype.card C ≠ 2 := by
  classical
  cases nonempty_fintype V
  intro hC2
  have hle : Fintype.card V - 1 ≤ 2 := by
    have := card_sub_one_le_of_qualColoring hc; omega
  have hsurj := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).2
  let eC := Fintype.equivFinOfCardEq hC2
  obtain ⟨x₀, y₀, hxy₀, h0⟩ := hsurj (eC.symm 0)
  obtain ⟨x₁, y₁, hxy₁, h1⟩ := hsurj (eC.symm 1)
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨x₀, y₀, hxy₀⟩⟩; exact Fintype.one_lt_card
  have hne2 : Fintype.card V ≠ 2 := fun hcard2 ↦ by
    have heqV : (Finset.univ : Finset V) = {x₀, y₀} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hxy₀, Finset.card_univ, hcard2])).symm
    have hx₁ : x₁ ∈ ({x₀, y₀} : Finset V) := heqV ▸ Finset.mem_univ x₁
    have hy₁ : y₁ ∈ ({x₀, y₀} : Finset V) := heqV ▸ Finset.mem_univ y₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
    have hs : s(x₀, y₀) = s(x₁, y₁) := by
      rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl <;>
        first | exact False.elim (hxy₁ rfl) | rfl | exact Sym2.eq_swap
    have hget : c.get x₀ y₀ hxy₀ = c.get x₁ y₁ hxy₁ := by
      simp only [SimpleGraph.EdgeLabeling.get_eq]; exact congrArg _ (Subtype.ext hs)
    exact Fin.zero_ne_one (eC.symm.injective (h0.symm.trans (hget.trans h1)))
  let e := Fintype.equivFinOfCardEq (show Fintype.card V = 3 by omega)
  have htri := feeble_of_qualColoring_trichromatic hc (e.symm 0) (e.symm 1) (e.symm 2)
    (e.symm.injective.ne (by decide)) (e.symm.injective.ne (by decide))
    (e.symm.injective.ne (by decide))
  have hle2 : ({c.get (e.symm 0) (e.symm 2) (e.symm.injective.ne (by decide)),
      c.get (e.symm 2) (e.symm 1) (e.symm.injective.ne (by decide)),
      c.get (e.symm 0) (e.symm 1) (e.symm.injective.ne (by decide))} : Set C).ncard ≤ 2 := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, hC2] using
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set C))
  rw [Set.mem_singleton_iff] at htri; omega

/-- Structural classification (second part of Theorem `thm:trichromatic`): every qualitative
representation `c : SimpleGraph.TopEdgeLabeling V C` of `ChromaticAlg C {3}` for any finite
color set `C` arises up to a vertex bijection (`V ≃ C` or `V ≃ Option C`) from
`quasigroupColoring₁ Q` (`|C| ≥ 3`) or `quasigroupColoring₂ Q` (`|C| = 0`, `|C| = 1`, or
`|C| ≥ 3`) for a commutative idempotent quasigroup `Q` on `C` (and satisfies
`SatisfiesThreeCycle Q` in the `|V| = |C|` case). -/
theorem isQualColoring_trichromatic_classification {V : Type*} {C : Type*} [Finite C]
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring {3} c) :
    ∃ (Q : LatinSquare C) (hQ : IsCommIdempQuasigroup Q),
      (∃ (e : V ≃ C), SatisfiesThreeCycle Q ∧
          ∀ (x y : V) (hxy : x ≠ y),
            c.get x y hxy =
              (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1).get
                (e x) (e y) (e.injective.ne hxy)) ∨
        (∃ (e : V ≃ Option C),
          IsQualColoring {3} (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1) ∧
          ∀ (x y : V) (hxy : x ≠ y),
            c.get x y hxy =
              (quasigroupColoring₂ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1).get
                (e x) (e y) (e.injective.ne hxy)) := by
  classical
  cases nonempty_fintype C
  have hfeeble := feeble_of_qualColoring_trichromatic hc
  obtain ⟨v₀⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).1
  have : Finite V := finite_of_trichromatic_feeble hfeeble v₀
  cases nonempty_fintype V
  have hupper : Fintype.card V ≤ Fintype.card C + 1 := by
    have := card_sub_one_le_of_qualColoring hc; omega
  by_cases hC0 : Fintype.card C = 0
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have hcardV : Fintype.card V = Fintype.card C + 1 := by omega
    obtain ⟨Q, hQ, e, _, hqual2, heAgree⟩ := classify_add_one_aux c hc hcardV v₀
    exact ⟨Q, hQ, Or.inr ⟨e, hqual2, heAgree⟩⟩
  by_cases hC1 : Fintype.card C = 1
  · obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C)
    obtain ⟨x, y, hxy, _⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).2 a₀
    have hge2 : 2 ≤ Fintype.card V := by
      have : Nontrivial V := ⟨⟨x, y, hxy⟩⟩; exact Fintype.one_lt_card
    have hcardV : Fintype.card V = Fintype.card C + 1 := by omega
    obtain ⟨Q, hQ, e, _, hqual2, heAgree⟩ := classify_add_one_aux c hc hcardV v₀
    exact ⟨Q, hQ, Or.inr ⟨e, hqual2, heAgree⟩⟩
  have hC2 : Fintype.card C ≠ 2 := card_ne_two_of_trichromatic_qual hc
  have hC3 : 3 ≤ Fintype.card C := by omega
  have hlower : Fintype.card C ≤ Fintype.card V :=
    nat_le_of_choose_three_le hC3 (card_trichromatic_le_choose_three hc)
  rcases (by omega : Fintype.card V = Fintype.card C ∨ Fintype.card V = Fintype.card C + 1) with
      hcard | hcard
  · have hres := odd_and_card_labelGraph_edges_of_card_eq hc hC3 hcard
    have hc' := (isQualColoring_iff c).mp hc
    have hdeg_missing : ∀ v : V, ∃! col : C, ∀ (w : V) (hvw : v ≠ w), c.get v w hvw ≠ col :=
      fun v ↦ by
        let f : {w : V // w ≠ v} → C := fun w ↦ c.get v w.1 w.2.symm
        have hinj : Function.Injective f := fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦
          Subtype.ext (incident_edges_injective_of_trichromatic hfeeble hx.symm hy.symm hxy)
        have h1 : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
          simp [Fintype.card_unique]
        have hsdiff : (Finset.univ \ Finset.univ.image f).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_image_of_injective _ hinj, Finset.card_univ]; omega
        obtain ⟨col₀, hcol₀⟩ := Finset.card_eq_one.mp hsdiff
        refine ⟨col₀, fun w hvw heq ↦ (Finset.mem_sdiff.mp
          (hcol₀ ▸ Finset.mem_singleton_self col₀)).2
            (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ ⟨w, hvw.symm⟩)), fun col' hcol' ↦ ?_⟩
        simpa [hcol₀] using Finset.mem_sdiff.mpr ⟨Finset.mem_univ col',
          fun hm : col' ∈ Finset.univ.image f ↦ by
            obtain ⟨⟨w, hvw⟩, _, rfl⟩ := Finset.mem_image.mp hm; exact hcol' w hvw.symm rfl⟩
    let missing : V → C := fun v ↦ (hdeg_missing v).choose
    have hmissing_spec : ∀ v w : V, (hvw : v ≠ w) → c.get v w hvw ≠ missing v :=
      fun v ↦ (hdeg_missing v).choose_spec.1
    have hmissing_inj : Function.Injective missing := fun v₁ v₂ heq ↦ by
      by_contra hv12; set col := missing v₁
      have hsub : ∀ e ∈ (c.labelGraph col).edgeFinset,
          e.toFinset ⊆ (Finset.univ \ {v₁, v₂} : Finset V) := fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he; induction e using Sym2.ind with | _ x y =>
        obtain ⟨hxy, hcxy⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mp he
        have hne_m : ∀ {a b : V} (hab : a ≠ b), c.get a b hab = col → a ≠ v₁ ∧ a ≠ v₂ :=
          fun hab hget ↦ ⟨fun h ↦ hmissing_spec _ _ hab (h ▸ hget),
            fun h ↦ hmissing_spec _ _ hab (h ▸ hget.trans heq)⟩
        have ⟨hx1, hx2⟩ := hne_m hxy hcxy
        have ⟨hy1, hy2⟩ := hne_m hxy.symm (by rw [SimpleGraph.EdgeLabeling.get_comm]; exact hcxy)
        intro z hz; simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases hz with rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption, by assumption⟩
      have hdisj : ((c.labelGraph col).edgeFinset : Set (Sym2 V)).PairwiseDisjoint
          Sym2.toFinset := fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
        obtain ⟨u₁, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hz₁)
        obtain ⟨u₂, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hz₂)
        obtain ⟨h1, hc1⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj z u₁).mp he₁
        obtain ⟨h2, hc2⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj z u₂).mp he₂
        exact hne (congrArg (s(z, ·))
          (incident_edges_injective_of_trichromatic hfeeble h1 h2 (hc1.trans hc2.symm)))
      have hsum_eq : (∑ e ∈ (c.labelGraph col).edgeFinset, e.toFinset.card) ≤
          (Finset.univ \ {v₁, v₂} : Finset V).card := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
      have hlhs : ∑ e ∈ (c.labelGraph col).edgeFinset, e.toFinset.card =
          2 * (c.labelGraph col).edgeFinset.card := by
        rw [Finset.sum_congr rfl (fun e he ↦ SimpleGraph.card_toFinset_mem_edgeFinset ⟨e, he⟩),
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hrhs : (Finset.univ \ {v₁, v₂} : Finset V).card = Fintype.card C - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hv12, hcard]
      rw [hlhs, hrhs, hres.2 col] at hsum_eq; omega
    let cExt : SimpleGraph.TopEdgeLabeling (Option V) C :=
      SimpleGraph.EdgeLabeling.mk
        (fun x y hxy ↦ match x, y with
          | some u, some v => c.get u v (fun h ↦ hxy (congrArg some h))
          | none, some v => missing v
          | some u, none => missing u
          | none, none => False.elim (hxy rfl))
        (fun x y hxy ↦ by
          cases x with
          | none => cases y with | none => exact False.elim (hxy rfl) | some _ => rfl
          | some _ => cases y with | none => rfl | some _ =>
            exact SimpleGraph.EdgeLabeling.get_comm _ _ _)
    have hcExt : IsQualColoring {3} cExt := by
      have hfeebleExt : IsFeebleColoring {3} cExt := by
        rw [isFeebleColoring_iff, isSurjectiveColoring_iff]
        refine ⟨⟨⟨none⟩, fun a ↦ ?_⟩, fun x y z hxz hzy hxy ↦ ?_⟩
        · obtain ⟨u, v, huv, hcuv⟩ := ((isSurjectiveColoring_iff c).mp hc'.1).2 a
          exact ⟨some u, some v, fun h ↦ huv (Option.some.inj h),
            by simpa [cExt, SimpleGraph.EdgeLabeling.get_mk] using hcuv⟩
        · rw [Set.mem_singleton_iff, ncard_triple_eq_three]
          have hm₁ : ∀ {u w : V} (huw : u ≠ w), missing u ≠ c.get u w huw :=
            fun huw h ↦ hmissing_spec _ _ huw h.symm
          have hm₂ : ∀ {u w : V} (huw : u ≠ w), c.get u w huw ≠ missing w := fun huw h ↦
            hmissing_spec _ _ huw.symm (by rw [SimpleGraph.EdgeLabeling.get_comm]; exact h)
          rcases x with _ | u <;> rcases z with _ | v <;> rcases y with _ | w <;>
            try (first | exact False.elim (hxz rfl) | exact False.elim (hzy rfl) |
              exact False.elim (hxy rfl))
          · have hvw : v ≠ w := fun h ↦ hzy (congrArg some h)
            simpa [cExt, SimpleGraph.EdgeLabeling.get_mk] using
              ⟨hm₁ hvw, fun h ↦ hvw (hmissing_inj h), hm₂ hvw⟩
          · have huw : u ≠ w := fun h ↦ hxy (congrArg some h)
            simpa [cExt, SimpleGraph.EdgeLabeling.get_mk] using
              ⟨fun h ↦ huw (hmissing_inj h), hm₁ huw, (hm₂ huw).symm⟩
          · have huv : u ≠ v := fun h ↦ hxz (congrArg some h)
            simpa [cExt, SimpleGraph.EdgeLabeling.get_mk] using
              ⟨hm₂ huv, (hm₁ huv).symm, fun h ↦ huv (hmissing_inj h.symm)⟩
          · have htri := hfeeble u w v (fun h ↦ hxz (congrArg some h))
              (fun h ↦ hzy (congrArg some h)) (fun h ↦ hxy (congrArg some h))
            rw [Set.mem_singleton_iff, ncard_triple_eq_three] at htri
            simpa [cExt, SimpleGraph.EdgeLabeling.get_mk] using htri
      exact isQualColoring_of_emb_feeble hc hfeebleExt ⟨some, Option.some_injective _⟩
        (fun _ _ _ ↦ by simp [cExt, SimpleGraph.EdgeLabeling.get_mk])
    obtain ⟨Q, hQ, eOpt, heNone, _, heAgree⟩ := classify_add_one_aux cExt hcExt
      (by rw [Fintype.card_option, hcard]) none
    have hbij_some : ∀ v : V, ∃ i : C, eOpt (some v) = some i := fun v ↦ by
      cases hval : eOpt (some v)
      · exact absurd (eOpt.injective (hval.trans heNone.symm)) (by simp)
      · exact ⟨_, rfl⟩
    have hbij_symm : ∀ i : C, ∃ v : V, eOpt.symm (some i) = some v := fun i ↦ by
      cases hval : eOpt.symm (some i)
      · have h := congrArg eOpt hval; rw [eOpt.apply_symm_apply, heNone] at h; cases h
      · exact ⟨_, rfl⟩
    let eV : V ≃ C :=
      { toFun := fun v ↦ (hbij_some v).choose, invFun := fun i ↦ (hbij_symm i).choose
        left_inv := fun v ↦ Option.some.inj (by
          rw [← (hbij_symm _).choose_spec, ← (hbij_some v).choose_spec, eOpt.symm_apply_apply])
        right_inv := fun i ↦ Option.some.inj (by
          rw [← (hbij_some _).choose_spec, ← (hbij_symm i).choose_spec, eOpt.apply_symm_apply]) }
    have heV : ∀ v : V, eOpt (some v) = some (eV v) := fun v ↦ (hbij_some v).choose_spec
    have hagreeV : ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy =
        (quasigroupColoring₁ Q ((isCommIdempQuasigroup_iff Q).mp hQ).1).get
          (eV x) (eV y) (eV.injective.ne hxy) := fun x y hxy ↦ by
      have hxyOpt : (some x : Option V) ≠ some y := fun h ↦ hxy (Option.some.inj h)
      rw [show c.get x y hxy = cExt.get (some x) (some y) hxyOpt by
          simp [cExt, SimpleGraph.EdgeLabeling.get_mk],
        heAgree (some x) (some y) hxyOpt, edgeLabeling_get_congr (quasigroupColoring₂ Q _)
          (eOpt.injective.ne hxyOpt) (by simp [eV.injective.ne hxy]) (heV x) (heV y),
        quasigroupColoring₂_get_some_some, quasigroupColoring₁_get]
    have : Nontrivial C := by rw [← Fintype.one_lt_card_iff_nontrivial]; omega
    exact ⟨Q, hQ, Or.inl ⟨eV, (isQualColoring_quasigroupColoring₁_iff hQ).mp
      (isQualColoring_of_emb_feeble hc (isFeebleColoring_quasigroupColoring₁ hQ)
        eV.toEmbedding hagreeV), hagreeV⟩⟩
  · obtain ⟨v₀⟩ := ((isSurjectiveColoring_iff c).mp ((isQualColoring_iff c).mp hc).1).1
    obtain ⟨Q, hQ, e, _, hqual2, heAgree⟩ := classify_add_one_aux c hc hcard v₀
    exact ⟨Q, hQ, Or.inr ⟨e, hqual2, heAgree⟩⟩

end TrichromaticClassification

/-! ### Observation `obs:3-feeble` -/

section ThreeFeeble

/-- Observation `obs:3-feeble`: if `3 ∈ S`, then `ChromaticAlg (Fin n) S` is feebly representable
for all `n ≥ 3`. -/
theorem isFeeblyRepresentable_of_three_mem {n : ℕ} {S : Set ℕ} (h3S : 3 ∈ S) (hn3 : 3 ≤ n) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) S) := by
  refine isFeeblyRepresentable_mono (Set.singleton_subset_iff.mpr h3S) ?_
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, rfl⟩ := heven
    let m := k + k - 1; have hm_odd : Odd m := ⟨k - 1, by omega⟩; have : NeZero m := ⟨by omega⟩
    let hQ := isCommIdempQuasigroup_midpointQuasigroup m hm_odd
    let embed : ZMod m ↪ Fin (k + k) :=
      ⟨fun z ↦ ⟨((ZMod.finEquiv m).symm z).val, by
          have := ((ZMod.finEquiv m).symm z).isLt; omega⟩,
        fun z₁ z₂ h ↦ (ZMod.finEquiv m).symm.injective
          (Fin.ext (by simpa using congrArg Fin.val h))⟩
    let base : SimpleGraph.TopEdgeLabeling (Option (ZMod m)) (Fin (k + k)) :=
      (quasigroupColoring₂ (midpointQuasigroup m hm_odd)
        ((isCommIdempQuasigroup_iff _).mp hQ).1).compRight embed
    let target : Sym2 (Option (ZMod m)) := s(none, some 0)
    let newCol : Fin (k + k) := ⟨m, by omega⟩
    let c : SimpleGraph.TopEdgeLabeling (Option (ZMod m)) (Fin (k + k)) :=
      SimpleGraph.EdgeLabeling.mk
        (fun x y hxy ↦ if s(x, y) = target then newCol else base.get x y hxy)
        (fun _ _ _ ↦ by
          simp only [Sym2.eq_swap]; split_ifs
          · rfl
          · exact SimpleGraph.EdgeLabeling.get_comm _ _ _)
    have hnew_ne : ∀ z : ZMod m, embed z ≠ newCol := fun z h ↦ by
      have hv := congrArg Fin.val h; change ((ZMod.finEquiv m).symm z).val = m at hv
      have := ((ZMod.finEquiv m).symm z).isLt; omega
    have hsurj : IsSurjectiveColoring c := by
      rw [isSurjectiveColoring_iff]; refine ⟨⟨none⟩, fun a ↦ ?_⟩
      by_cases ha : a = newCol
      · subst ha
        exact ⟨none, some 0, by simp, by simp [c, SimpleGraph.EdgeLabeling.get_mk, target]⟩
      · have halt : a.val < m := by
          have := a.isLt; have : a.val ≠ m := fun h ↦ ha (Fin.ext h); omega
        let z₀ : ZMod m := (ZMod.finEquiv m) ⟨a.val, halt⟩
        have hz₀ : embed z₀ = a := Fin.ext (by
          change ((ZMod.finEquiv m).symm ((ZMod.finEquiv m) ⟨a.val, halt⟩)).val = a.val; simp)
        by_cases hz0 : z₀ = 0
        · have hne12 : (1 : ZMod m) ≠ (-1 : ZMod m) := fun h ↦ by
            have h20 : ((2 : ℕ) : ZMod m) = 0 := by
              calc ((2 : ℕ) : ZMod m) = (1 : ZMod m) - (-1 : ZMod m) := by ring
                _ = 0 := by rw [← h, sub_self]
            have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp h20); omega
          have hne_t : s(some (1 : ZMod m), some (-1 : ZMod m)) ≠ target := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
          have hne_s : (some (1 : ZMod m) : Option (ZMod m)) ≠ some (-1 : ZMod m) :=
            fun h ↦ hne12 (Option.some.inj h)
          refine ⟨some 1, some (-1), hne_s, ?_⟩
          rw [show c.get (some 1) (some (-1)) hne_s = base.get (some 1) (some (-1)) hne_s by
              simp [c, SimpleGraph.EdgeLabeling.get_mk, hne_t]]
          simp only [base, SimpleGraph.EdgeLabeling.compRight_get,
            quasigroupColoring₂_get_some_some]
          rw [midpointQuasigroup_apply, add_neg_cancel, zero_mul, ← hz0, hz₀]
        · have hne_t : s((none : Option (ZMod m)), some z₀) ≠ target := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hz0 (Option.some.inj h2)
            · cases h1
          refine ⟨none, some z₀, by simp, ?_⟩
          rw [show c.get none (some z₀) (by simp) = base.get none (some z₀) (by simp) by
              simp [c, SimpleGraph.EdgeLabeling.get_mk, hne_t]]
          simp [base, hz₀]
    have hf2 := (isFeebleColoring_iff _).mp (isFeebleColoring_quasigroupColoring₂ hQ)
    have hfeeble : IsFeebleColoring {3} c := by
      rw [isFeebleColoring_iff]; refine ⟨hsurj, fun x y z hxz hzy hxy ↦ ?_⟩
      have hb := hf2.2 x y z hxz hzy hxy; rw [Set.mem_singleton_iff, ncard_triple_eq_three] at hb
      have hbase_tri : base.get x z hxz ≠ base.get z y hzy ∧
          base.get x z hxz ≠ base.get x y hxy ∧ base.get z y hzy ≠ base.get x y hxy := by
        simp only [base, SimpleGraph.EdgeLabeling.compRight_get]
        exact ⟨fun h ↦ hb.1 (embed.injective h), fun h ↦ hb.2.1 (embed.injective h),
          fun h ↦ hb.2.2 (embed.injective h)⟩
      have hne_e : ∀ {u v : Option (ZMod m)} (huv : u ≠ v),
          s(u, v) = target → c.get u v huv = newCol := fun _ hs ↦ by
        simp [c, SimpleGraph.EdgeLabeling.get_mk, hs]
      have heq_b : ∀ {u v : Option (ZMod m)} (huv : u ≠ v),
          s(u, v) ≠ target → c.get u v huv = base.get u v huv := fun _ hs ↦ by
        simp [c, SimpleGraph.EdgeLabeling.get_mk, hs]
      have hb_ne : ∀ {u v : Option (ZMod m)} (huv : u ≠ v), base.get u v huv ≠ newCol := fun _ ↦
        hnew_ne _
      have hsym_ne : ∀ {a b d : Option (ZMod m)}, a ≠ b → b ≠ d → a ≠ d →
          s(a, b) = target → s(b, d) = target → False := fun _ _ _ h1 h2 ↦ by
        rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
      rw [Set.mem_singleton_iff, ncard_triple_eq_three]
      by_cases h1 : s(x, z) = target <;> by_cases h2 : s(z, y) = target <;>
          by_cases h3 : s(x, y) = target
      · exact False.elim (hsym_ne hxz hzy hxy h1 h2)
      · exact False.elim (hsym_ne hxz hzy hxy h1 h2)
      · exact False.elim (hsym_ne hxz.symm hxy hzy (by rw [Sym2.eq_swap]; exact h1) h3)
      · rw [hne_e hxz h1, heq_b hzy h2, heq_b hxy h3]
        exact ⟨(hb_ne hzy).symm, (hb_ne hxy).symm, hbase_tri.2.2⟩
      · exact False.elim (hsym_ne hxy hzy.symm hxz h3 (by rw [Sym2.eq_swap]; exact h2))
      · rw [heq_b hxz h1, hne_e hzy h2, heq_b hxy h3]
        exact ⟨hb_ne hxz, hbase_tri.2.1, (hb_ne hxy).symm⟩
      · rw [heq_b hxz h1, heq_b hzy h2, hne_e hxy h3]
        exact ⟨hbase_tri.1, hb_ne hxz, hb_ne hzy⟩
      · rw [heq_b hxz h1, heq_b hzy h2, heq_b hxy h3]; exact hbase_tri
    exact (isFeeblyRepresentable_iff_coloring (C := Fin (k + k)) {3}).mpr
      ⟨Option (ZMod m), c, hfeeble⟩
  · obtain ⟨U, φ, hφ⟩ := RelationAlgebra.isQualitativelyRepresentable_iff.mp
      (isQualitativelyRepresentable_trichromatic_of_odd hn3 hodd)
    exact RelationAlgebra.isFeeblyRepresentable_iff.mpr ⟨U, φ, hφ.isFeebleRep⟩

end ThreeFeeble

end

end Papers.arxiv_2201_03098
