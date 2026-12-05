module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "On m-quasi-ideals in
   m-regular ordered semigroups", arXiv:2203.10389v1, https://arxiv.org/abs/2203.10389. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10389.MIdeals

/-!
# Section 3–4 (Part 1): `m`-Bi-Ideals and `m`-Quasi-Ideals

Formalization of Section 3 and the first half of Section 4 of Susmita Mallick, *"On m-quasi-ideals
in m-regular ordered semigroups"* (`arXiv:2203.10389v1`):
- Generalized `m`-bi-ideals (`IsMBiIdeal`), hierarchy (`IsBiIdeal.isMBiIdeal`, `IsMBiIdeal.of_le`),
  and arbitrary/finite intersections (`isMBiIdeal_iInter`, `isMBiIdeal_iInter_fin`).
- Repaired forms of Propositions 3.4 and 3.5: for any `m₁`-bi-ideal `B₁` and `m₂`-bi-ideal `B₂`,
  `(B₁ * B₂]` is nonempty, lower-closed, and satisfies `(B₁ * B₂] * A^max(m₁, m₂) * (B₁ * B₂] ⊆
  (B₁ * B₂]`, becoming a `max(m₁, m₂)`-bi-ideal whenever `m₁ = 1` or `m₂ = 1`; similarly for
  `(B * X]` and `(X * B]`.
- Generalized `m`-quasi-ideals (`IsMQuasiIdeal`), hierarchy (`IsQuasiIdeal.isMQuasiIdeal`,
  `IsMQuasiIdeal.of_le`, `IsMLeftIdeal.isMQuasiIdeal`, `IsMRightIdeal.isMQuasiIdeal`), intersections
  (`isMQuasiIdeal_iInter`, `IsMRightIdeal.inter_isMQuasiIdeal`), the `m`-intersection property
  (`HasMIntersectionProperty`, `hasMIntersectionProperty_iff`), generated `m`-quasi-ideals
  (`mQuasiIdealGen`, `mQuasiIdealGen_eq_of_isSubsemigroupSet`, `mQuasiIdealGen_singleton_eq`), and
  containment in `m`-bi-ideals (`IsMQuasiIdeal.isMBiIdeal`).

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`, Section 3–4):
  - Definition 3.1: `IsMBiIdeal`.
  - Theorem 3.2: `IsBiIdeal.isMBiIdeal`, `IsMBiIdeal.of_le`.
  - Proposition 3.4 (repaired): `lowerMul_mBiIdeal_closure_law`,
    `isMBiIdeal_lowerMul_of_one_left`, `isMBiIdeal_lowerMul_of_one_right`,
    `isMBiIdeal_lowerMul_of_monoid`.
  - Proposition 3.5 (repaired): `downClosure_mBiIdeal_mul_closure_law`,
    `downClosure_mul_mBiIdeal_closure_law`, `isMBiIdeal_downClosure_mul_of_one`,
    `isMBiIdeal_mul_downClosure_of_one`, `isMBiIdeal_downClosure_mul_of_monoid`,
    `isMBiIdeal_mul_downClosure_of_monoid`.
  - Theorem 3.6: `isMBiIdeal_iInter`, `isMBiIdeal_iInter_fin`.
  - Definition 4.1: `IsMQuasiIdeal`.
  - Theorem 4.2 & Corollary 4.3: `IsQuasiIdeal.isMQuasiIdeal`, `IsMQuasiIdeal.of_le`.
  - Theorem 4.4: `IsMLeftIdeal.isMQuasiIdeal`, `IsMRightIdeal.isMQuasiIdeal`,
    `IsMTwoSidedIdeal.isMQuasiIdeal`.
  - Theorem 4.5: `isMQuasiIdeal_iInter`, `isMQuasiIdeal_iInter_fin`.
  - Lemma 4.6: `IsMRightIdeal.inter_isMQuasiIdeal`.
  - Definition 4.7, Theorem 4.8,
    Lemma 4.9, & Corollary 4.10: `HasMIntersectionProperty`,
    `hasMIntersectionProperty_iff`, `IsMQuasiIdeal.eq_mLeftIdealGen_inter_mRightIdealGen`,
    `mQuasiIdealGen`, `mQuasiIdealGen_eq_of_isSubsemigroupSet`, `mQuasiIdealGen_eq_closure`,
    `mQuasiIdealGen_singleton_eq`.
  - Theorem 4.11 & Theorem 4.12: `IsMLeftIdeal.hasMIntersectionProperty`,
    `IsMRightIdeal.hasMIntersectionProperty`,
    `IsMQuasiIdeal.hasMIntersectionProperty_of_mul_subset`, `IsMQuasiIdeal.isMBiIdeal`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise

/-! ### Section 3: `m`-Bi-Ideals -/

section MBiIdealDefs

variable {A : Type*} [Semigroup A] [Preorder A]

/-- Definition 3.1: a subsemigroup `B ⊆ A` is an `m`-bi-ideal of `A` if `B * A^m * B ⊆ B` and
`IsLowerSet B`. -/
@[expose] def IsMBiIdeal (m : ℕ) (B : Set A) : Prop :=
  IsSubsemigroupSet B ∧ IsLowerSet B ∧ B * setPow (Set.univ : Set A) m * B ⊆ B

/-- Definitional formula for `IsMBiIdeal`. -/
theorem isMBiIdeal_def (m : ℕ) (B : Set A) :
    IsMBiIdeal m B =
      (IsSubsemigroupSet B ∧ IsLowerSet B ∧ B * setPow (Set.univ : Set A) m * B ⊆ B) := rfl

@[simp, grind =] theorem isMBiIdeal_iff {m : ℕ} {B : Set A} :
    IsMBiIdeal m B ↔
      IsSubsemigroupSet B ∧ IsLowerSet B ∧ B * setPow (Set.univ : Set A) m * B ⊆ B := Iff.rfl

theorem IsMBiIdeal.isSubsemigroupSet {m : ℕ} {B : Set A} (hB : IsMBiIdeal m B) :
    IsSubsemigroupSet B := hB.1

theorem IsMBiIdeal.nonempty {m : ℕ} {B : Set A} (hB : IsMBiIdeal m B) : B.Nonempty := hB.1.nonempty

theorem IsMBiIdeal.isLowerSet {m : ℕ} {B : Set A} (hB : IsMBiIdeal m B) : IsLowerSet B := hB.2.1

theorem IsMBiIdeal.mul_subset {m : ℕ} {B : Set A} (hB : IsMBiIdeal m B) :
    B * setPow (Set.univ : Set A) m * B ⊆ B := hB.2.2

/-- Every `m`-bi-ideal equals its downward closure. -/
theorem IsMBiIdeal.downClosure_eq {m : ℕ} {B : Set A} (hB : IsMBiIdeal m B) :
    downClosure B = B := hB.isLowerSet.downClosure_eq

/-- Theorem 3.2: every classical bi-ideal of `A` is an `m`-bi-ideal for every `1 ≤ m`. -/
theorem IsBiIdeal.isMBiIdeal {B : Set A} (hB : IsBiIdeal B) {m : ℕ} (hm : 1 ≤ m) :
    IsMBiIdeal m B := by
  refine ⟨hB.isSubsemigroupSet, hB.isLowerSet, ?_⟩
  have hsub : B * setPow (Set.univ : Set A) m * B ⊆ B * Set.univ * B :=
    Set.mul_subset_mul_right (Set.mul_subset_mul_left (setPow_univ_anti le_rfl hm))
  exact hsub.trans hB.2.2.2

/-- Every `m`-bi-ideal is an `n`-bi-ideal for all `1 ≤ m ≤ n`. -/
theorem IsMBiIdeal.of_le {m n : ℕ} {B : Set A} (hB : IsMBiIdeal m B)
    (hm : 1 ≤ m) (hmn : m ≤ n) : IsMBiIdeal n B := by
  refine ⟨hB.isSubsemigroupSet, hB.isLowerSet, ?_⟩
  have hsub : B * setPow (Set.univ : Set A) n * B ⊆ B * setPow (Set.univ : Set A) m * B :=
    Set.mul_subset_mul_right (Set.mul_subset_mul_left (setPow_univ_anti hm hmn))
  exact hsub.trans hB.mul_subset

/-- Theorem 3.6 (fixed bipotency): any nonempty intersection of `m`-bi-ideals is an `m`-bi-ideal.
-/
theorem isMBiIdeal_iInter {ι : Sort*} {m : ℕ} {B : ι → Set A}
    (hB : ∀ i, IsMBiIdeal m (B i)) (hne : (⋂ i, B i).Nonempty) :
    IsMBiIdeal m (⋂ i, B i) := by
  refine ⟨isSubsemigroupSet_iInter (fun i ↦ (hB i).isSubsemigroupSet) hne,
    isLowerSet_iInter fun i ↦ (hB i).isLowerSet, ?_⟩
  rintro _ ⟨_, ⟨x, hx, u, hu, rfl⟩, y, hy, rfl⟩
  dsimp only
  refine Set.mem_iInter.mpr fun i ↦ (hB i).mul_subset ?_
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_iInter.mp hx i) hu) (Set.mem_iInter.mp hy i)

/-- Theorem 3.6 (finite varying bipotency): any nonempty finite family of `t_i`-bi-ideals
(`1 ≤ t_i`) intersects in a `Finset.univ.sup t`-bi-ideal with `1 ≤ Finset.univ.sup t`. -/
theorem isMBiIdeal_iInter_fin {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℕ}
    {B : ι → Set A} (ht : ∀ i, 1 ≤ t i) (hB : ∀ i, IsMBiIdeal (t i) (B i))
    (hne : (⋂ i, B i).Nonempty) :
    1 ≤ Finset.univ.sup t ∧ IsMBiIdeal (Finset.univ.sup t) (⋂ i, B i) :=
  ⟨(ht (Classical.arbitrary ι)).trans (Finset.le_sup (f := t) (Finset.mem_univ _)),
    isMBiIdeal_iInter
      (fun i ↦ (hB i).of_le (ht i) (Finset.le_sup (f := t) (Finset.mem_univ i))) hne⟩

end MBiIdealDefs

section MBiIdealProducts

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

private lemma downClosure_mul_mid_mul_downClosure_subset (S U : Set A) :
    downClosure S * U * downClosure S ⊆ downClosure (S * U * S) := by
  have h1 : downClosure S * U ⊆ downClosure (S * U) :=
    (Set.mul_subset_mul_left (subset_downClosure _)).trans
      (downClosure_mul_downClosure_subset S U)
  have h2 : downClosure (S * U) * downClosure S ⊆ downClosure (S * U * S) :=
    downClosure_mul_downClosure_subset (S * U) S
  exact (Set.mul_subset_mul_right h1).trans h2

/-- Repaired Proposition 3.4 (bipotency absorption): for any `m₁`-bi-ideal `B₁` and `m₂`-bi-ideal
`B₂` (`1 ≤ m₁`), `lowerMul B₁ B₂` is nonempty, lower-closed, and satisfies
`lowerMul B₁ B₂ * A^max(m₁, m₂) * lowerMul B₁ B₂ ⊆ lowerMul B₁ B₂`. -/
theorem lowerMul_mBiIdeal_closure_law {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    {B₁ B₂ : Set A} (hB₁ : IsMBiIdeal m₁ B₁) (hB₂ : IsMBiIdeal m₂ B₂) :
    (lowerMul B₁ B₂).Nonempty ∧ IsLowerSet (lowerMul B₁ B₂) ∧
      lowerMul B₁ B₂ * setPow (Set.univ : Set A) (max m₁ m₂) * lowerMul B₁ B₂ ⊆
        lowerMul B₁ B₂ := by
  refine ⟨(hB₁.nonempty.mul hB₂.nonempty).mono (subset_downClosure _),
    isLowerSet_downClosure _, ?_⟩
  refine (downClosure_mul_mid_mul_downClosure_subset (B₁ * B₂)
    (setPow (Set.univ : Set A) (max m₁ m₂))).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, u, hu, rfl⟩, _, ⟨b₁', hb₁', b₂', hb₂', rfl⟩, rfl⟩
  dsimp only
  have hassoc : ((b₁ * b₂) * u) * (b₁' * b₂') = (b₁ * (b₂ * u) * b₁') * b₂' := by
    simp only [mul_assoc]
  rw [hassoc]
  have hb₂u : b₂ * u ∈ setPow (Set.univ : Set A) (1 + max m₁ m₂) := by
    rw [setPow_add Set.univ le_rfl (le_trans hm₁ (le_max_left m₁ m₂))]
    exact Set.mul_mem_mul (Set.mem_univ b₂) hu
  have hb₂u' : b₂ * u ∈ setPow (Set.univ : Set A) m₁ :=
    setPow_univ_anti hm₁ (by omega) hb₂u
  exact Set.mul_mem_mul (hB₁.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁ hb₂u') hb₁')) hb₂'

/-- Repaired Proposition 3.4 (left `m₁ = 1` case): when `B₁` is a `1`-bi-ideal and `B₂` is an
`m₂`-bi-ideal (`1 ≤ m₂`), `lowerMul B₁ B₂` is an `m₂`-bi-ideal of `A`. -/
theorem isMBiIdeal_lowerMul_of_one_left {m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    {B₁ B₂ : Set A} (hB₁ : IsMBiIdeal 1 B₁) (hB₂ : IsMBiIdeal m₂ B₂) :
    IsMBiIdeal m₂ (lowerMul B₁ B₂) := by
  obtain ⟨hne, hlow, hbi⟩ := lowerMul_mBiIdeal_closure_law le_rfl hB₁ hB₂
  rw [Nat.max_eq_right hm₂] at hbi
  refine ⟨⟨hne, ?_⟩, hlow, hbi⟩
  refine (downClosure_mul_downClosure_subset (B₁ * B₂) (B₁ * B₂)).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, _, ⟨b₁', hb₁', b₂', hb₂', rfl⟩, rfl⟩
  dsimp only
  have hassoc : (b₁ * b₂) * (b₁' * b₂') = (b₁ * b₂ * b₁') * b₂' := by simp only [mul_assoc]
  rw [hassoc]
  exact Set.mul_mem_mul
    (hB₁.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁ (Set.mem_univ b₂)) hb₁')) hb₂'

/-- Repaired Proposition 3.4 (right `m₂ = 1` case): when `B₁` is an `m₁`-bi-ideal (`1 ≤ m₁`) and
`B₂` is a `1`-bi-ideal, `lowerMul B₁ B₂` is an `m₁`-bi-ideal of `A`. -/
theorem isMBiIdeal_lowerMul_of_one_right {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    {B₁ B₂ : Set A} (hB₁ : IsMBiIdeal m₁ B₁) (hB₂ : IsMBiIdeal 1 B₂) :
    IsMBiIdeal m₁ (lowerMul B₁ B₂) := by
  obtain ⟨hne, hlow, hbi⟩ := lowerMul_mBiIdeal_closure_law hm₁ hB₁ hB₂
  rw [Nat.max_eq_left hm₁] at hbi
  refine ⟨⟨hne, ?_⟩, hlow, hbi⟩
  refine (downClosure_mul_downClosure_subset (B₁ * B₂) (B₁ * B₂)).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, _, ⟨b₁', hb₁', b₂', hb₂', rfl⟩, rfl⟩
  dsimp only
  have hassoc : (b₁ * b₂) * (b₁' * b₂') = b₁ * (b₂ * b₁' * b₂') := by simp only [mul_assoc]
  rw [hassoc]
  exact Set.mul_mem_mul hb₁
    (hB₂.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₂ (Set.mem_univ b₁')) hb₂'))

/-- Repaired Proposition 3.5(1): for `1 ≤ m`, an `m`-bi-ideal `B`, and nonempty `X ⊆ A`,
`downClosure (B * X)` is nonempty, lower-closed, and satisfies
`(B * X] * A^m * (B * X] ⊆ (B * X]`. -/
theorem downClosure_mBiIdeal_mul_closure_law {m : ℕ} (hm : 1 ≤ m)
    {B X : Set A} (hB : IsMBiIdeal m B) (hX : X.Nonempty) :
    (downClosure (B * X)).Nonempty ∧ IsLowerSet (downClosure (B * X)) ∧
      downClosure (B * X) * setPow (Set.univ : Set A) m * downClosure (B * X) ⊆
        downClosure (B * X) := by
  refine ⟨(hB.nonempty.mul hX).mono (subset_downClosure _), isLowerSet_downClosure _, ?_⟩
  refine (downClosure_mul_mid_mul_downClosure_subset (B * X)
    (setPow (Set.univ : Set A) m)).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨b₁, hb₁, x₁, _, rfl⟩, u, hu, rfl⟩, _, ⟨b₂, hb₂, x₂, hx₂, rfl⟩, rfl⟩
  dsimp only
  have hassoc : ((b₁ * x₁) * u) * (b₂ * x₂) = (b₁ * (x₁ * u) * b₂) * x₂ := by simp only [mul_assoc]
  rw [hassoc]
  have hxu : x₁ * u ∈ setPow (Set.univ : Set A) (1 + m) := by
    rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ x₁) hu
  exact Set.mul_mem_mul (hB.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁
    (setPow_univ_anti hm (by omega) hxu)) hb₂)) hx₂

/-- Repaired Proposition 3.5(2): for `1 ≤ m`, an `m`-bi-ideal `B`, and nonempty `X ⊆ A`,
`downClosure (X * B)` is nonempty, lower-closed, and satisfies
`(X * B] * A^m * (X * B] ⊆ (X * B]`. -/
theorem downClosure_mul_mBiIdeal_closure_law {m : ℕ} (hm : 1 ≤ m)
    {B X : Set A} (hB : IsMBiIdeal m B) (hX : X.Nonempty) :
    (downClosure (X * B)).Nonempty ∧ IsLowerSet (downClosure (X * B)) ∧
      downClosure (X * B) * setPow (Set.univ : Set A) m * downClosure (X * B) ⊆
        downClosure (X * B) := by
  refine ⟨(hX.mul hB.nonempty).mono (subset_downClosure _), isLowerSet_downClosure _, ?_⟩
  refine (downClosure_mul_mid_mul_downClosure_subset (X * B)
    (setPow (Set.univ : Set A) m)).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨x₁, hx₁, b₁, hb₁, rfl⟩, u, hu, rfl⟩, _, ⟨x₂, _, b₂, hb₂, rfl⟩, rfl⟩
  dsimp only
  have hassoc : ((x₁ * b₁) * u) * (x₂ * b₂) = x₁ * (b₁ * (u * x₂) * b₂) := by simp only [mul_assoc]
  rw [hassoc]
  have hux : u * x₂ ∈ setPow (Set.univ : Set A) (m + 1) := by
    rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hu (Set.mem_univ x₂)
  exact Set.mul_mem_mul hx₁ (hB.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁
    (setPow_univ_anti hm (Nat.le_succ m) hux)) hb₂))

/-- When `B` is a `1`-bi-ideal and `X.Nonempty`, `downClosure (B * X)` is a `1`-bi-ideal of `A`.
-/
theorem isMBiIdeal_downClosure_mul_of_one {B X : Set A} (hB : IsMBiIdeal 1 B) (hX : X.Nonempty) :
    IsMBiIdeal 1 (downClosure (B * X)) := by
  obtain ⟨hne, hlow, hbi⟩ := downClosure_mBiIdeal_mul_closure_law le_rfl hB hX
  refine ⟨⟨hne, ?_⟩, hlow, hbi⟩
  refine (downClosure_mul_downClosure_subset (B * X) (B * X)).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨b₁, hb₁, x₁, _, rfl⟩, _, ⟨b₂, hb₂, x₂, hx₂, rfl⟩, rfl⟩
  dsimp only
  have hassoc : (b₁ * x₁) * (b₂ * x₂) = (b₁ * x₁ * b₂) * x₂ := by simp only [mul_assoc]
  rw [hassoc]
  exact Set.mul_mem_mul
    (hB.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁ (Set.mem_univ x₁)) hb₂)) hx₂

/-- When `B` is a `1`-bi-ideal and `X.Nonempty`, `downClosure (X * B)` is a `1`-bi-ideal of `A`.
-/
theorem isMBiIdeal_mul_downClosure_of_one {B X : Set A} (hB : IsMBiIdeal 1 B) (hX : X.Nonempty) :
    IsMBiIdeal 1 (downClosure (X * B)) := by
  obtain ⟨hne, hlow, hbi⟩ := downClosure_mul_mBiIdeal_closure_law le_rfl hB hX
  refine ⟨⟨hne, ?_⟩, hlow, hbi⟩
  refine (downClosure_mul_downClosure_subset (X * B) (X * B)).trans (downClosure_mono ?_)
  rintro _ ⟨_, ⟨x₁, hx₁, b₁, hb₁, rfl⟩, _, ⟨x₂, _, b₂, hb₂, rfl⟩, rfl⟩
  dsimp only
  have hassoc : (x₁ * b₁) * (x₂ * b₂) = x₁ * (b₁ * x₂ * b₂) := by simp only [mul_assoc]
  rw [hassoc]
  exact Set.mul_mem_mul hx₁
    (hB.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁ (Set.mem_univ x₂)) hb₂))

end MBiIdealProducts

section MBiIdealProductsMonoid

variable {A : Type*} [Monoid A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Proposition 3.4 under `[Monoid A]`: in an ordered monoid, `lowerMul B₁ B₂` is a
`max m₁ m₂`-bi-ideal for any `m₁`-bi-ideal `B₁` (`1 ≤ m₁`) and `m₂`-bi-ideal `B₂` (`1 ≤ m₂`). -/
theorem isMBiIdeal_lowerMul_of_monoid {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {B₁ B₂ : Set A} (hB₁ : IsMBiIdeal m₁ B₁) (hB₂ : IsMBiIdeal m₂ B₂) :
    IsMBiIdeal (max m₁ m₂) (lowerMul B₁ B₂) := by
  have hB₁' : IsMBiIdeal 1 B₁ := by
    refine ⟨hB₁.isSubsemigroupSet, hB₁.isLowerSet, ?_⟩
    simpa [setPow_univ_eq_univ hm₁] using hB₁.mul_subset
  exact isMBiIdeal_lowerMul_of_one_left (le_trans hm₁ (le_max_left m₁ m₂)) hB₁'
    (hB₂.of_le hm₂ (le_max_right m₁ m₂))

/-- Proposition 3.5(1) under `[Monoid A]`: for `1 ≤ m`, an `m`-bi-ideal `B`, and nonempty
`X ⊆ A`, `downClosure (B * X)` is an `m`-bi-ideal of `A`. -/
theorem isMBiIdeal_downClosure_mul_of_monoid {m : ℕ} (hm : 1 ≤ m)
    {B X : Set A} (hB : IsMBiIdeal m B) (hX : X.Nonempty) :
    IsMBiIdeal m (downClosure (B * X)) := by
  have hB₁ : IsMBiIdeal 1 B := by
    refine ⟨hB.isSubsemigroupSet, hB.isLowerSet, ?_⟩
    simpa [setPow_univ_eq_univ hm] using hB.mul_subset
  exact (isMBiIdeal_downClosure_mul_of_one hB₁ hX).of_le le_rfl hm

/-- Proposition 3.5(2) under `[Monoid A]`: for `1 ≤ m`, an `m`-bi-ideal `B`, and nonempty
`X ⊆ A`, `downClosure (X * B)` is an `m`-bi-ideal of `A`. -/
theorem isMBiIdeal_mul_downClosure_of_monoid {m : ℕ} (hm : 1 ≤ m)
    {B X : Set A} (hB : IsMBiIdeal m B) (hX : X.Nonempty) :
    IsMBiIdeal m (downClosure (X * B)) := by
  have hB₁ : IsMBiIdeal 1 B := by
    refine ⟨hB.isSubsemigroupSet, hB.isLowerSet, ?_⟩
    simpa [setPow_univ_eq_univ hm] using hB.mul_subset
  exact (isMBiIdeal_mul_downClosure_of_one hB₁ hX).of_le le_rfl hm

end MBiIdealProductsMonoid

/-! ### Section 4 (Part 1): `m`-Quasi-Ideals and `m`-Intersection Property -/

section MQuasiIdealDefs

variable {A : Type*} [Semigroup A] [Preorder A]

/-- Definition 4.1: a subsemigroup `Q ⊆ A` is an `m`-quasi-ideal of `A` if
`(A^m * Q] ∩ (Q * A^m] ⊆ Q` and `IsLowerSet Q`. -/
@[expose] def IsMQuasiIdeal (m : ℕ) (Q : Set A) : Prop :=
  IsSubsemigroupSet Q ∧ IsLowerSet Q ∧
    downClosure (setPow (Set.univ : Set A) m * Q) ∩
      downClosure (Q * setPow (Set.univ : Set A) m) ⊆ Q

/-- Definitional formula for `IsMQuasiIdeal`. -/
theorem isMQuasiIdeal_def (m : ℕ) (Q : Set A) :
    IsMQuasiIdeal m Q = (IsSubsemigroupSet Q ∧ IsLowerSet Q ∧
      downClosure (setPow (Set.univ : Set A) m * Q) ∩
        downClosure (Q * setPow (Set.univ : Set A) m) ⊆ Q) := rfl

@[simp, grind =] theorem isMQuasiIdeal_iff {m : ℕ} {Q : Set A} :
    IsMQuasiIdeal m Q ↔ IsSubsemigroupSet Q ∧ IsLowerSet Q ∧
      downClosure (setPow (Set.univ : Set A) m * Q) ∩
        downClosure (Q * setPow (Set.univ : Set A) m) ⊆ Q := Iff.rfl

theorem IsMQuasiIdeal.isSubsemigroupSet {m : ℕ} {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    IsSubsemigroupSet Q := hQ.1

theorem IsMQuasiIdeal.nonempty {m : ℕ} {Q : Set A} (hQ : IsMQuasiIdeal m Q) : Q.Nonempty :=
  hQ.1.nonempty

theorem IsMQuasiIdeal.isLowerSet {m : ℕ} {Q : Set A} (hQ : IsMQuasiIdeal m Q) : IsLowerSet Q :=
  hQ.2.1

theorem IsMQuasiIdeal.inter_subset {m : ℕ} {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    downClosure (setPow (Set.univ : Set A) m * Q) ∩
      downClosure (Q * setPow (Set.univ : Set A) m) ⊆ Q := hQ.2.2

/-- Every `m`-quasi-ideal equals its downward closure. -/
theorem IsMQuasiIdeal.downClosure_eq {m : ℕ} {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    downClosure Q = Q := hQ.isLowerSet.downClosure_eq

/-- In a nonempty ordered semigroup `A`, `Set.univ` is an `m`-quasi-ideal for any `m : ℕ`. -/
theorem isMQuasiIdeal_univ [Nonempty A] (m : ℕ) : IsMQuasiIdeal m (Set.univ : Set A) :=
  ⟨isSubsemigroupSet_univ, isLowerSet_univ, Set.subset_univ _⟩

/-- Theorem 4.2: every classical quasi-ideal is an `m`-quasi-ideal for every `1 ≤ m`. -/
theorem IsQuasiIdeal.isMQuasiIdeal {Q : Set A} (hQ : IsQuasiIdeal Q) {m : ℕ} (hm : 1 ≤ m) :
    IsMQuasiIdeal m Q := by
  refine ⟨hQ.isSubsemigroupSet, hQ.isLowerSet, ?_⟩
  have h1 : downClosure (setPow (Set.univ : Set A) m * Q) ⊆ downClosure (Set.univ * Q) :=
    downClosure_mono (Set.mul_subset_mul_right (setPow_univ_anti le_rfl hm))
  have h2 : downClosure (Q * setPow (Set.univ : Set A) m) ⊆ downClosure (Q * Set.univ) :=
    downClosure_mono (Set.mul_subset_mul_left (setPow_univ_anti le_rfl hm))
  exact fun _ hx ↦ hQ.2.2 ⟨h2 hx.2, h1 hx.1⟩

/-- Corollary 4.3: every `m`-quasi-ideal is an `n`-quasi-ideal for all `1 ≤ m ≤ n`. -/
theorem IsMQuasiIdeal.of_le {m n : ℕ} {Q : Set A} (hQ : IsMQuasiIdeal m Q)
    (hm : 1 ≤ m) (hmn : m ≤ n) : IsMQuasiIdeal n Q := by
  refine ⟨hQ.isSubsemigroupSet, hQ.isLowerSet, ?_⟩
  have h1 : downClosure (setPow (Set.univ : Set A) n * Q) ⊆
      downClosure (setPow (Set.univ : Set A) m * Q) :=
    downClosure_mono (Set.mul_subset_mul_right (setPow_univ_anti hm hmn))
  have h2 : downClosure (Q * setPow (Set.univ : Set A) n) ⊆
      downClosure (Q * setPow (Set.univ : Set A) m) :=
    downClosure_mono (Set.mul_subset_mul_left (setPow_univ_anti hm hmn))
  exact (Set.inter_subset_inter h1 h2).trans hQ.inter_subset

/-- Theorem 4.4(1): every `m`-left ideal is an `m`-quasi-ideal. -/
theorem IsMLeftIdeal.isMQuasiIdeal {m : ℕ} {L : Set A} (hL : IsMLeftIdeal m L) :
    IsMQuasiIdeal m L :=
  ⟨hL.isSubsemigroupSet, hL.isLowerSet,
    Set.inter_subset_left.trans ((downClosure_subset_iff hL.isLowerSet).mpr hL.mul_subset)⟩

/-- Theorem 4.4(2): every `m`-right ideal is an `m`-quasi-ideal. -/
theorem IsMRightIdeal.isMQuasiIdeal {m : ℕ} {R : Set A} (hR : IsMRightIdeal m R) :
    IsMQuasiIdeal m R :=
  ⟨hR.isSubsemigroupSet, hR.isLowerSet,
    Set.inter_subset_right.trans ((downClosure_subset_iff hR.isLowerSet).mpr hR.mul_subset)⟩

/-- Theorem 4.4(3): every `m`-two-sided ideal is an `m`-quasi-ideal. -/
theorem IsMTwoSidedIdeal.isMQuasiIdeal {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    IsMQuasiIdeal m I :=
  hI.1.isMQuasiIdeal

/-- Theorem 4.5 (fixed quasipotency): any nonempty intersection of `m`-quasi-ideals is an
`m`-quasi-ideal. -/
theorem isMQuasiIdeal_iInter {ι : Sort*} {m : ℕ} {Q : ι → Set A}
    (hQ : ∀ i, IsMQuasiIdeal m (Q i)) (hne : (⋂ i, Q i).Nonempty) :
    IsMQuasiIdeal m (⋂ i, Q i) := by
  refine ⟨isSubsemigroupSet_iInter (fun i ↦ (hQ i).isSubsemigroupSet) hne,
    isLowerSet_iInter fun i ↦ (hQ i).isLowerSet, ?_⟩
  refine Set.subset_iInter fun i ↦ (Set.inter_subset_inter ?_ ?_).trans (hQ i).inter_subset
  · exact downClosure_mono (Set.mul_subset_mul_left (Set.iInter_subset Q i))
  · exact downClosure_mono (Set.mul_subset_mul_right (Set.iInter_subset Q i))

/-- Theorem 4.5 (finite varying quasipotency): any nonempty finite family of `t_i`-quasi-ideals
(`1 ≤ t_i`) intersects in a `Finset.univ.sup t`-quasi-ideal with `1 ≤ Finset.univ.sup t`. -/
theorem isMQuasiIdeal_iInter_fin {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℕ}
    {Q : ι → Set A} (ht : ∀ i, 1 ≤ t i) (hQ : ∀ i, IsMQuasiIdeal (t i) (Q i))
    (hne : (⋂ i, Q i).Nonempty) :
    1 ≤ Finset.univ.sup t ∧ IsMQuasiIdeal (Finset.univ.sup t) (⋂ i, Q i) :=
  ⟨(ht (Classical.arbitrary ι)).trans (Finset.le_sup (f := t) (Finset.mem_univ _)),
    isMQuasiIdeal_iInter
      (fun i ↦ (hQ i).of_le (ht i) (Finset.le_sup (f := t) (Finset.mem_univ i))) hne⟩

/-- Lemma 4.6: for `1 ≤ m`, if `R` is an `m`-right ideal and `L` is an `m`-left ideal of `A`, then
`R ∩ L` is an `m`-quasi-ideal of `A`. -/
theorem IsMRightIdeal.inter_isMQuasiIdeal {m : ℕ} (hm : 1 ≤ m) {R L : Set A}
    (hR : IsMRightIdeal m R) (hL : IsMLeftIdeal m L) : IsMQuasiIdeal m (R ∩ L) := by
  obtain ⟨r, hr⟩ := hR.nonempty
  obtain ⟨l, hl⟩ := hL.nonempty
  have hne : (R ∩ L).Nonempty := by
    refine ⟨elemPow r m * elemPow l m, ?_, ?_⟩
    · exact hR.mul_subset (Set.mul_mem_mul (hR.isSubsemigroupSet.elemPow_mem hr hm)
        (elemPow_mem_setPow (Set.mem_univ l) hm))
    · exact hL.mul_subset (Set.mul_mem_mul (elemPow_mem_setPow (Set.mem_univ r) hm)
        (hL.isSubsemigroupSet.elemPow_mem hl hm))
  have hι : ∀ b : Bool, IsMQuasiIdeal m (cond b R L) := fun b ↦
    match b with | true => hR.isMQuasiIdeal | false => hL.isMQuasiIdeal
  have hinter : (⋂ b : Bool, cond b R L) = R ∩ L := by
    ext x; simp [and_comm]
  rw [← hinter]
  exact isMQuasiIdeal_iInter hι (hinter ▸ hne)

/-- Definition 4.7: a subsemigroup `P ⊆ A` has the `m`-intersection property if `P = R ∩ L` for
some `m`-right ideal `R` and `m`-left ideal `L` of `A`. -/
@[expose] def HasMIntersectionProperty (m : ℕ) (P : Set A) : Prop :=
  IsSubsemigroupSet P ∧ ∃ R L : Set A, IsMRightIdeal m R ∧ IsMLeftIdeal m L ∧ P = R ∩ L

/-- Definitional formula for `HasMIntersectionProperty`. -/
theorem hasMIntersectionProperty_def (m : ℕ) (P : Set A) :
    HasMIntersectionProperty m P =
      (IsSubsemigroupSet P ∧ ∃ R L : Set A, IsMRightIdeal m R ∧ IsMLeftIdeal m L ∧ P = R ∩ L) :=
  rfl

/-- Every `m`-left ideal has the `m`-intersection property. -/
theorem IsMLeftIdeal.hasMIntersectionProperty {m : ℕ} {L : Set A}
    (hL : IsMLeftIdeal m L) : HasMIntersectionProperty m L :=
  let ⟨a, _⟩ := hL.nonempty
  ⟨hL.isSubsemigroupSet, Set.univ, L, (@isMTwoSidedIdeal_univ A _ _ ⟨a⟩ m).2, hL,
    (Set.univ_inter L).symm⟩

/-- Every `m`-right ideal has the `m`-intersection property. -/
theorem IsMRightIdeal.hasMIntersectionProperty {m : ℕ} {R : Set A}
    (hR : IsMRightIdeal m R) : HasMIntersectionProperty m R :=
  let ⟨a, _⟩ := hR.nonempty
  ⟨hR.isSubsemigroupSet, R, Set.univ, hR, (@isMTwoSidedIdeal_univ A _ _ ⟨a⟩ m).1,
    (Set.inter_univ R).symm⟩

/-- Theorem 4.11: if an `m`-quasi-ideal `Q` satisfies `A^m * Q ⊆ Q * A^m` or
`Q * A^m ⊆ A^m * Q`, then `Q` has the `m`-intersection property. -/
theorem IsMQuasiIdeal.hasMIntersectionProperty_of_mul_subset {m : ℕ} {Q : Set A}
    (hQ : IsMQuasiIdeal m Q)
    (h : setPow (Set.univ : Set A) m * Q ⊆ Q * setPow (Set.univ : Set A) m ∨
         Q * setPow (Set.univ : Set A) m ⊆ setPow (Set.univ : Set A) m * Q) :
    HasMIntersectionProperty m Q := by
  rcases h with h1 | h2
  · have hL : IsMLeftIdeal m Q := ⟨hQ.isSubsemigroupSet, hQ.isLowerSet, fun x hx ↦
      hQ.inter_subset ⟨subset_downClosure _ hx, subset_downClosure _ (h1 hx)⟩⟩
    exact hL.hasMIntersectionProperty
  · have hR : IsMRightIdeal m Q := ⟨hQ.isSubsemigroupSet, hQ.isLowerSet, fun x hx ↦
      hQ.inter_subset ⟨subset_downClosure _ (h2 hx), subset_downClosure _ hx⟩⟩
    exact hR.hasMIntersectionProperty

/-- Theorem 4.12: every `m`-quasi-ideal of `A` is an `m`-bi-ideal of `A`. -/
theorem IsMQuasiIdeal.isMBiIdeal {m : ℕ} (hm : 1 ≤ m) {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    IsMBiIdeal m Q := by
  refine ⟨hQ.isSubsemigroupSet, hQ.isLowerSet, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, q₂, hq₂, rfl⟩ := Set.mem_mul.mp hz
  obtain ⟨q₁, hq₁, u, hu, rfl⟩ := Set.mem_mul.mp hw
  refine hQ.inter_subset ⟨subset_downClosure _ ?_, subset_downClosure _ ?_⟩
  · have hq₁u : q₁ * u ∈ setPow (Set.univ : Set A) (1 + m) := by
      rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ q₁) hu
    exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) hq₁u) hq₂
  · rw [mul_assoc]
    have huq₂ : u * q₂ ∈ setPow (Set.univ : Set A) (m + 1) := by
      rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hu (Set.mem_univ q₂)
    exact Set.mul_mem_mul hq₁ (setPow_univ_anti hm (Nat.le_succ m) huq₂)

/-- The least `m`-quasi-ideal of `A` containing a subset `X ⊆ A`. -/
@[expose] def mQuasiIdealGen (m : ℕ) (X : Set A) : Set A :=
  ⋂₀ {Q : Set A | IsMQuasiIdeal m Q ∧ X ⊆ Q}

/-- Definitional formula for `mQuasiIdealGen`. -/
theorem mQuasiIdealGen_def (m : ℕ) (X : Set A) :
    mQuasiIdealGen m X = ⋂₀ {Q : Set A | IsMQuasiIdeal m Q ∧ X ⊆ Q} := rfl

/-- Every subset `X ⊆ A` is contained in `mQuasiIdealGen m X`. -/
theorem subset_mQuasiIdealGen (m : ℕ) (X : Set A) : X ⊆ mQuasiIdealGen m X :=
  fun _ hx _ hQ ↦ hQ.2 hx

/-- Minimality of `mQuasiIdealGen m X` among `m`-quasi-ideals containing `X`. -/
theorem mQuasiIdealGen_minimal {m : ℕ} {X Q : Set A} (hQ : IsMQuasiIdeal m Q) (hXQ : X ⊆ Q) :
    mQuasiIdealGen m X ⊆ Q :=
  Set.sInter_subset_of_mem ⟨hQ, hXQ⟩

/-- For any nonempty subset `X ⊆ A`, `mQuasiIdealGen m X` is an `m`-quasi-ideal of `A`. -/
theorem isMQuasiIdeal_mQuasiIdealGen {m : ℕ} {X : Set A} (hX : X.Nonempty) :
    IsMQuasiIdeal m (mQuasiIdealGen m X) := by
  have hsub : IsSubsemigroupSet (mQuasiIdealGen m X) := by
    refine ⟨hX.mono (subset_mQuasiIdealGen m X), Set.mul_subset_iff.mpr fun _ hx _ hy Q hQ ↦ ?_⟩
    exact hQ.1.isSubsemigroupSet.mul_mem (hx Q hQ) (hy Q hQ)
  refine ⟨hsub, isLowerSet_sInter fun _ hQ ↦ hQ.1.isLowerSet, ?_⟩
  refine Set.subset_sInter fun Q ⟨hQ, hXQ⟩ ↦ ?_
  refine (Set.inter_subset_inter ?_ ?_).trans hQ.inter_subset
  · exact downClosure_mono (Set.mul_subset_mul_left (mQuasiIdealGen_minimal hQ hXQ))
  · exact downClosure_mono (Set.mul_subset_mul_right (mQuasiIdealGen_minimal hQ hXQ))

end MQuasiIdealDefs

section MQuasiIdealGenMono

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Theorem 4.8: for `1 ≤ m`, an `m`-quasi-ideal `Q` has the
`m`-intersection property if and only if `(Q ∪ A^m * Q] ∩ (Q ∪ Q * A^m] = Q`. -/
theorem hasMIntersectionProperty_iff {m : ℕ} (hm : 1 ≤ m) {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    HasMIntersectionProperty m Q ↔
      downClosure (Q ∪ setPow (Set.univ : Set A) m * Q) ∩
        downClosure (Q ∪ Q * setPow (Set.univ : Set A) m) = Q := by
  constructor
  · rintro ⟨-, R, L, hR, hL, rfl⟩
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (Set.subset_union_left.trans (subset_downClosure _))
        (Set.subset_union_left.trans (subset_downClosure _)))
    have h1 : downClosure ((R ∩ L) ∪ setPow Set.univ m * (R ∩ L)) ⊆ L :=
      (downClosure_subset_iff hL.isLowerSet).mpr (Set.union_subset Set.inter_subset_right
        ((Set.mul_subset_mul_left Set.inter_subset_right).trans hL.mul_subset))
    have h2 : downClosure ((R ∩ L) ∪ (R ∩ L) * setPow Set.univ m) ⊆ R :=
      (downClosure_subset_iff hR.isLowerSet).mpr (Set.union_subset Set.inter_subset_left
        ((Set.mul_subset_mul_right Set.inter_subset_left).trans hR.mul_subset))
    exact fun x hx ↦ ⟨h2 hx.2, h1 hx.1⟩
  · intro heq
    refine ⟨hQ.isSubsemigroupSet,
      downClosure (Q ∪ Q * setPow Set.univ m),
      downClosure (Q ∪ setPow Set.univ m * Q),
      ?_, ?_, heq.symm.trans (Set.inter_comm _ _)⟩
    · rw [← mRightIdealGen_eq hm hQ.isSubsemigroupSet]
      exact isMRightIdeal_mRightIdealGen hQ.nonempty
    · rw [← mLeftIdealGen_eq hm hQ.isSubsemigroupSet]
      exact isMLeftIdeal_mLeftIdealGen hQ.nonempty

/-- Lemma 4.9: every `m`-quasi-ideal `Q` (`1 ≤ m`) equals
`mLeftIdealGen m Q ∩ mRightIdealGen m Q = (Q ∪ A^m * Q] ∩ (Q ∪ Q * A^m]`. -/
theorem IsMQuasiIdeal.eq_mLeftIdealGen_inter_mRightIdealGen {m : ℕ} (hm : 1 ≤ m)
    {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    Q = mLeftIdealGen m Q ∩ mRightIdealGen m Q ∧
      mLeftIdealGen m Q ∩ mRightIdealGen m Q =
        downClosure (Q ∪ setPow (Set.univ : Set A) m * Q) ∩
          downClosure (Q ∪ Q * setPow (Set.univ : Set A) m) := by
  have heq : downClosure (Q ∪ setPow (Set.univ : Set A) m * Q) ∩
      downClosure (Q ∪ Q * setPow (Set.univ : Set A) m) = Q := by
    rw [downClosure_union, downClosure_union, hQ.downClosure_eq,
      ← Set.union_inter_distrib_left]
    exact Set.union_eq_left.mpr hQ.inter_subset
  rw [mLeftIdealGen_eq hm hQ.isSubsemigroupSet, mRightIdealGen_eq hm hQ.isSubsemigroupSet]
  exact ⟨heq.symm, rfl⟩

/-- Corollary 4.10 (subsemigroup case, `1 ≤ m`): for any subsemigroup subset `K ⊆ A`,
`mQuasiIdealGen m K = mLeftIdealGen m K ∩ mRightIdealGen m K = (K ∪ A^m * K] ∩ (K ∪ K * A^m]`.
-/
theorem mQuasiIdealGen_eq_of_isSubsemigroupSet {m : ℕ} (hm : 1 ≤ m)
    {K : Set A} (hK : IsSubsemigroupSet K) :
    mQuasiIdealGen m K =
      downClosure (K ∪ setPow (Set.univ : Set A) m * K) ∩
        downClosure (K ∪ K * setPow (Set.univ : Set A) m) := by
  have hL : IsMLeftIdeal m (mLeftIdealGen m K) := isMLeftIdeal_mLeftIdealGen hK.nonempty
  have hR : IsMRightIdeal m (mRightIdealGen m K) := isMRightIdeal_mRightIdealGen hK.nonempty
  have hRL : IsMQuasiIdeal m (mRightIdealGen m K ∩ mLeftIdealGen m K) :=
    hR.inter_isMQuasiIdeal hm hL
  have hsub1 : mQuasiIdealGen m K ⊆ mLeftIdealGen m K ∩ mRightIdealGen m K := by
    rw [Set.inter_comm]
    exact mQuasiIdealGen_minimal hRL (Set.subset_inter (subset_mRightIdealGen m K)
      (subset_mLeftIdealGen m K))
  have hsub2 : mLeftIdealGen m K ∩ mRightIdealGen m K ⊆ mQuasiIdealGen m K := by
    have hQ : IsMQuasiIdeal m (mQuasiIdealGen m K) := isMQuasiIdeal_mQuasiIdealGen hK.nonempty
    calc mLeftIdealGen m K ∩ mRightIdealGen m K
        ⊆ mLeftIdealGen m (mQuasiIdealGen m K) ∩ mRightIdealGen m (mQuasiIdealGen m K) :=
          Set.inter_subset_inter
            (fun z hz L hL' ↦ hz L ⟨hL'.1, (subset_mQuasiIdealGen m K).trans hL'.2⟩)
            (fun z hz R hR' ↦ hz R ⟨hR'.1, (subset_mQuasiIdealGen m K).trans hR'.2⟩)
      _ = mQuasiIdealGen m K := (hQ.eq_mLeftIdealGen_inter_mRightIdealGen hm).1.symm
  rw [Set.Subset.antisymm hsub1 hsub2, mLeftIdealGen_eq hm hK, mRightIdealGen_eq hm hK]

/-- Corollary 4.10(2) (general nonempty subset, `1 ≤ m`): for any nonempty `X ⊆ A`,
`mQuasiIdealGen m X = (K ∪ A^m * K] ∩ (K ∪ K * A^m]` where `K = Subsemigroup.closure X`. -/
theorem mQuasiIdealGen_eq_closure {m : ℕ} (hm : 1 ≤ m) {X : Set A} (hX : X.Nonempty) :
    mQuasiIdealGen m X =
      downClosure ((Subsemigroup.closure X : Set A) ∪
        setPow (Set.univ : Set A) m * (Subsemigroup.closure X : Set A)) ∩
      downClosure ((Subsemigroup.closure X : Set A) ∪
        (Subsemigroup.closure X : Set A) * setPow (Set.univ : Set A) m) := by
  have heq : mQuasiIdealGen m X = mQuasiIdealGen m (Subsemigroup.closure X : Set A) := by
    refine Set.Subset.antisymm (fun z hz Q hQ ↦ hz Q ⟨hQ.1, ?_⟩) (fun z hz Q hQ ↦ hz Q ⟨hQ.1, ?_⟩)
    · exact Subsemigroup.subset_closure.trans hQ.2
    · exact Subsemigroup.closure_le (S := hQ.1.isSubsemigroupSet.toSubsemigroup).mpr hQ.2
  rw [heq, mQuasiIdealGen_eq_of_isSubsemigroupSet hm (isSubsemigroupSet_closure hX)]

/-- Corollary 4.10(1) (`1 ≤ m`): for any `x : A`,
`mQuasiIdealGen m {x} = (K ∪ A^m * K] ∩ (K ∪ K * A^m]` where `K = Subsemigroup.closure {x}`. -/
theorem mQuasiIdealGen_singleton_eq {m : ℕ} (hm : 1 ≤ m) (x : A) :
    mQuasiIdealGen m {x} =
      downClosure ((Subsemigroup.closure ({x} : Set A) : Set A) ∪
        setPow (Set.univ : Set A) m * (Subsemigroup.closure ({x} : Set A) : Set A)) ∩
      downClosure ((Subsemigroup.closure ({x} : Set A) : Set A) ∪
        (Subsemigroup.closure ({x} : Set A) : Set A) * setPow (Set.univ : Set A) m) :=
  mQuasiIdealGen_eq_closure hm (Set.singleton_nonempty x)

end MQuasiIdealGenMono

end Papers.arxiv_2203_10389
