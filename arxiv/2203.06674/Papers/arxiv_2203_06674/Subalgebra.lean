module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2203_06674.QuasiSemilattice

/-!
# Congruences and Subsemilattice $\delta$-Classes of Network Quasi-Semilattices

Formalization of Section 3.1 and the $\delta$-class subsemilattice results of Section 3.2 of
Yanhui Wang and Dazhi Meng, *Quasi-semilattices on networks*
(`arXiv:2203.06674v1`).

Two equivalence relations on the tensor-chain magma `NetworkChain Γ` are defined: `sizeRel`
($\sigma$, equality of tensor cardinalities $|P_1| = |P_2|$) and `tensorSetRel` ($\delta$, equality
of generating tensor sets $P_1 = P_2$). While `sizeRel` fails to be a congruence whenever
`T` is nontrivial (`not_isCongruence_sizeRel_of_nontrivial`), `tensorSetRel` yields a congruence
`deltaCon Γ`. Each $\delta$-class `deltaClass Γ l` forms a subsemilattice (an idempotent
commutative semigroup) under reducing (`isSubsemilattice_deltaClass`, `instSemigroupDeltaClass`).
Isomorphisms between $\delta$-classes, the quotient quasi-semilattice `(deltaCon Γ).Quotient`,
and the canonical epimorphism `chiHom Γ` are formalized in
`Papers.arxiv_2203_06674.SubalgebraQuotient`.

## Main declarations

* `Papers.arxiv_2203_06674.sizeRel`, `Papers.arxiv_2203_06674.tensorSetRel`: the tensor-size
  relation $\sigma$ and tensor-set relation $\delta$, with `sizeSetoid` and `tensorSetSetoid`.
* `Papers.arxiv_2203_06674.not_isCongruence_sizeRel_of_nontrivial`,
  `Papers.arxiv_2203_06674.isCongruence_sizeRel_of_subsingleton`,
  `Papers.arxiv_2203_06674.not_isCongruence_sizeRel_iff_nontrivial`: $\sigma$ is a congruence if
  and only if `T` is subsingleton (`[Nontrivial T]` refutes congruence; `[Subsingleton T]` gives
  `sizeRel Γ ↔ tensorSetRel Γ`).
* `Papers.arxiv_2203_06674.deltaCon`: congruence relation $\delta$ on `NetworkChain Γ`.
* `Papers.arxiv_2203_06674.IsSubsemilattice`, `Papers.arxiv_2203_06674.deltaClass`,
  `Papers.arxiv_2203_06674.isSubsemilattice_deltaClass`,
  `Papers.arxiv_2203_06674.instSemigroupDeltaClass`: every $\delta$-class is a subsemilattice
  and carries a `CommSemigroup` structure under reducing.

## Source correspondence

* `main.tex` (`arXiv:2203.06674v1`):
  * Definition 3.1 (lines 308–314): `sizeRel`, `tensorSetRel`.
  * Lemma 3.2 (lines 318–327): `equivalence_sizeRel`,
    `equivalence_tensorSetRel`, `sizeSetoid`, `tensorSetSetoid`.
  * Section 3.1 congruences (lines 329–340): `not_isCongruence_sizeRel_of_nontrivial`,
    `isCongruence_sizeRel_of_subsingleton`, `not_isCongruence_sizeRel_iff_nontrivial`, and
    Lemma 3.3 (lines 333–338) `deltaCon`.
  * Definition 3.4 and Proposition 3.5 (lines 346–357):
    `IsSubsemilattice`, `deltaClass`, `isSubsemilattice_deltaClass`, `instSemigroupDeltaClass`.

## Formalization Notes

* In `main.tex` (`arXiv:2203.06674v1`, Section 3.1, line 331), the proof that $\sigma$ (`sizeRel`)
  is not a congruence selects three chains $l_1, l_2, l_3$ with $(l_1, l_2) \in \sigma$,
  $l_3 \mathring{\cup} l_1 = \emptyset$, and $l_3 \mathring{\cup} l_2 \neq \emptyset$. This
  implicitly requires at least two distinct tensors (`[Nontrivial T]`): indeed, `sizeRel Γ` fails
  to be a congruence if and only if `Nontrivial T` (`not_isCongruence_sizeRel_iff_nontrivial`).
  Whenever `[Subsingleton T]` (witnessed by `singleEdgeNetwork` on `Fin 1`), `sizeRel Γ` coincides
  with `tensorSetRel Γ` and is a congruence (`isCongruence_sizeRel_of_subsingleton`,
  `isCongruence_sizeRel_singleEdgeNetwork`). See also `README.md#formalization-notes` and
  `Papers.arxiv_2203_06674.SubalgebraQuotient`.
-/

public section

namespace Papers.arxiv_2203_06674

universe u v

/-! ### Section 3.1: Equivalence Relations and Congruences -/

section Congruences

variable {V : Type u} {T : Type v}

/-- The tensor-cardinality equivalence relation $\sigma$ on `NetworkChain Γ`, relating two chains
when their generating tensor sets have the same cardinality (`Cardinal.mk ↥l₁.tensorSet =
Cardinal.mk ↥l₂.tensorSet`, coinciding with `l₁.tensorCard = l₂.tensorCard` when `[Finite T]`). -/
@[expose] def sizeRel (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) : Prop :=
  Cardinal.mk ↥l₁.tensorSet = Cardinal.mk ↥l₂.tensorSet

/-- Definitional expansion of `sizeRel`. -/
theorem sizeRel_def (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    sizeRel Γ l₁ l₂ = (Cardinal.mk ↥l₁.tensorSet = Cardinal.mk ↥l₂.tensorSet) :=
  rfl

@[simp, grind =]
theorem sizeRel_iff (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    sizeRel Γ l₁ l₂ ↔ Cardinal.mk ↥l₁.tensorSet = Cardinal.mk ↥l₂.tensorSet :=
  Iff.rfl

/-- Two chains satisfy `sizeRel Γ` if and only if their generating tensor sets are in bijection. -/
theorem sizeRel_iff_nonempty_equiv (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    sizeRel Γ l₁ l₂ ↔ Nonempty (↥l₁.tensorSet ≃ ↥l₂.tensorSet) :=
  Cardinal.eq

/-- On a finite-tensor network `[Finite T]`, `sizeRel Γ l₁ l₂` coincides with equality of finite
tensor counts `l₁.tensorCard = l₂.tensorCard`. -/
theorem sizeRel_iff_tensorCard_eq [Finite T] (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    sizeRel Γ l₁ l₂ ↔ l₁.tensorCard = l₂.tensorCard := by
  rw [sizeRel_iff_nonempty_equiv, NetworkChain.tensorCard_def, NetworkChain.tensorCard_def]
  constructor
  · rintro ⟨e⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  · intro h
    let _ : Fintype ↥l₁.tensorSet := Fintype.ofFinite ↥l₁.tensorSet
    let _ : Fintype ↥l₂.tensorSet := Fintype.ofFinite ↥l₂.tensorSet
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact ⟨Fintype.equivOfCardEq h⟩

/-- The empty chain `.empty` is `sizeRel`-related only to `.empty` (never to any non-empty or
infinite chain). -/
theorem sizeRel_empty_right_iff (Γ : GeneralNetwork V T) (l : NetworkChain Γ) :
    sizeRel Γ l .empty ↔ l = .empty := by
  rw [sizeRel_iff_nonempty_equiv]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Equiv.refl _⟩⟩
  rw [← NetworkChain.tensorSet_eq_empty_iff]
  ext t
  exact ⟨fun ht ↦ (e ⟨t, ht⟩).2, False.elim⟩

/-- The empty chain `.empty` on the left is `sizeRel`-related only to `.empty`. -/
theorem sizeRel_empty_left_iff (Γ : GeneralNetwork V T) (l : NetworkChain Γ) :
    sizeRel Γ .empty l ↔ l = .empty := by
  rw [sizeRel_iff, eq_comm, ← sizeRel_iff, sizeRel_empty_right_iff]

/-- The tensor-set equivalence relation $\delta$ on `NetworkChain Γ`, relating two chains when they
are generated by the same set of tensors (`l₁.tensorSet = l₂.tensorSet`). -/
@[expose] def tensorSetRel (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) : Prop :=
  l₁.tensorSet = l₂.tensorSet

/-- Definitional expansion of `tensorSetRel`. -/
theorem tensorSetRel_def (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    tensorSetRel Γ l₁ l₂ = (l₁.tensorSet = l₂.tensorSet) :=
  rfl

@[simp, grind =]
theorem tensorSetRel_iff (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    tensorSetRel Γ l₁ l₂ ↔ l₁.tensorSet = l₂.tensorSet :=
  Iff.rfl

/-- The relation `sizeRel Γ` is an equivalence relation on `NetworkChain Γ`. -/
theorem equivalence_sizeRel (Γ : GeneralNetwork V T) : Equivalence (sizeRel Γ) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The relation `tensorSetRel Γ` is an equivalence relation on `NetworkChain Γ`. -/
theorem equivalence_tensorSetRel (Γ : GeneralNetwork V T) : Equivalence (tensorSetRel Γ) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The `Setoid` on `NetworkChain Γ` induced by `sizeRel Γ`. -/
@[expose] def sizeSetoid (Γ : GeneralNetwork V T) : Setoid (NetworkChain Γ) where
  r := sizeRel Γ
  iseqv := equivalence_sizeRel Γ

@[simp]
theorem sizeSetoid_rel (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    (sizeSetoid Γ).r l₁ l₂ ↔ sizeRel Γ l₁ l₂ :=
  Iff.rfl

/-- The `Setoid` on `NetworkChain Γ` induced by `tensorSetRel Γ`. -/
@[expose] def tensorSetSetoid (Γ : GeneralNetwork V T) : Setoid (NetworkChain Γ) where
  r := tensorSetRel Γ
  iseqv := equivalence_tensorSetRel Γ

@[simp]
theorem tensorSetSetoid_rel (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    (tensorSetSetoid Γ).r l₁ l₂ ↔ tensorSetRel Γ l₁ l₂ :=
  Iff.rfl

/-- Whenever the tensor type `T` has at least two distinct tensors, `sizeRel Γ` is not a
congruence on `NetworkChain Γ`: `ofTensor t₁` and `ofTensor t₂` have equal tensor cardinality
`1`, yet multiplying on the left by `ofTensor t₁` yields `ofTensor t₁` (cardinality `1`) versus
`.empty` (cardinality `0`). -/
theorem not_isCongruence_sizeRel_of_nontrivial (Γ : GeneralNetwork V T) [Nontrivial T] :
    ¬ ∃ c : Con (NetworkChain Γ), ∀ x y, c x y ↔ sizeRel Γ x y := by
  rintro ⟨c, hc⟩
  obtain ⟨t₁, t₂, hne⟩ := exists_pair_ne T
  have hrel : sizeRel Γ (.ofTensor t₂) (.ofTensor t₁) := by
    simp
  have hmul : c (.ofTensor t₁ * .ofTensor t₂) (.ofTensor t₁ * .ofTensor t₁) :=
    c.mul (c.refl (.ofTensor t₁)) ((hc _ _).mpr hrel)
  have hcard := (hc _ _).mp hmul
  rw [NetworkChain.ofTensor_mul_ofTensor_of_ne hne, NetworkChain.mul_self,
    sizeRel_empty_left_iff] at hcard
  exact NetworkChain.ofTensor_ne_empty t₁ hcard

/-- Multiplying tensor chains preserves equality of generating tensor sets. -/
theorem tensorSet_mul_congr {Γ : GeneralNetwork V T} {w x y z : NetworkChain Γ}
    (hwx : w.tensorSet = x.tensorSet) (hyz : y.tensorSet = z.tensorSet) :
    (w * y).tensorSet = (x * z).tensorSet := by
  by_cases hne : (w.tensorSet ∩ y.tensorSet).Nonempty
  · have hne' : (x.tensorSet ∩ z.tensorSet).Nonempty := by rwa [← hwx, ← hyz]
    rw [NetworkChain.tensorSet_mul_of_nonempty hne,
      NetworkChain.tensorSet_mul_of_nonempty hne', hwx, hyz]
  · have hd₁ : Disjoint w.tensorSet y.tensorSet :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    have hd₂ : Disjoint x.tensorSet z.tensorSet := by rwa [← hwx, ← hyz]
    rw [NetworkChain.mul_eq_empty_iff.mpr hd₁, NetworkChain.mul_eq_empty_iff.mpr hd₂]

/-- The tensor-set equivalence relation $\delta$ as a multiplicative congruence `deltaCon Γ` on
`NetworkChain Γ`. -/
@[expose] def deltaCon (Γ : GeneralNetwork V T) : Con (NetworkChain Γ) where
  toSetoid := tensorSetSetoid Γ
  mul' h₁ h₂ := tensorSet_mul_congr h₁ h₂

@[simp, grind =]
theorem deltaCon_iff (Γ : GeneralNetwork V T) (l₁ l₂ : NetworkChain Γ) :
    deltaCon Γ l₁ l₂ ↔ tensorSetRel Γ l₁ l₂ :=
  Iff.rfl

/-- Sharpness witness: when the tensor type `T` is `Subsingleton`, every non-empty tensor set
coincides with `Set.univ`, so `sizeRel Γ` coincides with `tensorSetRel Γ` and is therefore
represented by the congruence `deltaCon Γ`. -/
theorem isCongruence_sizeRel_of_subsingleton (Γ : GeneralNetwork V T) [Subsingleton T] :
    ∃ c : Con (NetworkChain Γ), ∀ x y, c x y ↔ sizeRel Γ x y := by
  refine ⟨deltaCon Γ, fun x y ↦ ?_⟩
  rw [deltaCon_iff, tensorSetRel_iff]
  constructor
  · intro h
    rw [sizeRel_iff, h]
  · intro hcard
    by_cases hx : x = .empty
    · subst hx
      rw [(sizeRel_empty_left_iff Γ y).mp hcard]
    · by_cases hy : y = .empty
      · subst hy
        exact absurd (sizeRel_empty_right_iff Γ x |>.mp hcard) hx
      · obtain ⟨tx, _⟩ := NetworkChain.tensorSet_nonempty_iff.mpr hx
        obtain ⟨ty, _⟩ := NetworkChain.tensorSet_nonempty_iff.mpr hy
        ext t
        exact ⟨fun _ ↦ by rwa [Subsingleton.elim t ty], fun _ ↦ by rwa [Subsingleton.elim t tx]⟩

/-- Concrete sharpness witness: on `singleEdgeNetwork` (whose tensor type `Fin 1` is
subsingleton), `sizeRel` is a congruence. -/
theorem isCongruence_sizeRel_singleEdgeNetwork :
    ∃ c : Con (NetworkChain singleEdgeNetwork),
      ∀ x y, c x y ↔ sizeRel singleEdgeNetwork x y :=
  isCongruence_sizeRel_of_subsingleton singleEdgeNetwork

/-- Exact characterization: `sizeRel Γ` fails to be a congruence on `NetworkChain Γ` if and only
if `T` is nontrivial (`[Nontrivial T]`). -/
theorem not_isCongruence_sizeRel_iff_nontrivial (Γ : GeneralNetwork V T) :
    (¬ ∃ c : Con (NetworkChain Γ), ∀ x y, c x y ↔ sizeRel Γ x y) ↔ Nontrivial T :=
  ⟨fun h ↦ by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact h (isCongruence_sizeRel_of_subsingleton Γ),
    fun _ ↦ not_isCongruence_sizeRel_of_nontrivial Γ⟩

/-- Reducing two $k$-chains whose tensor sets intersect in `m > 0` tensors produces a
`(2 * k - m)`-chain (showing $\sigma$-classes are not closed under reducing when `0 < m < k`). -/
theorem isKChain_mul_of_inter_ncard {Γ : GeneralNetwork V T} {k m : ℕ} {l₁ l₂ : NetworkChain Γ}
    (h₁ : l₁.IsKChain k) (h₂ : l₂.IsKChain k) (hm0 : 0 < m)
    (hm : (l₁.tensorSet ∩ l₂.tensorSet).ncard = m) :
    (l₁ * l₂).IsKChain (2 * k - m) := by
  have hinter : (l₁.tensorSet ∩ l₂.tensorSet).Nonempty := by
    rw [← Set.ncard_pos (h₁.finite_tensorSet.inter_of_left _), hm]
    exact hm0
  refine ⟨NetworkChain.mul_ne_empty_iff.mpr hinter, ?_, ?_⟩
  · rw [NetworkChain.tensorSet_mul_of_nonempty hinter]
    exact h₁.finite_tensorSet.union h₂.finite_tensorSet
  · rw [NetworkChain.tensorSet_mul_of_nonempty hinter]
    have hunion := Set.ncard_union_add_ncard_inter l₁.tensorSet l₂.tensorSet
      h₁.finite_tensorSet h₂.finite_tensorSet
    rw [h₁.2.2, h₂.2.2, hm] at hunion
    omega

/-- When two $k$-chains intersect in `m` tensors with `0 < m < k`, their product `l₁ * l₂` does
not belong to their $\sigma$-equivalence class (`¬ sizeRel Γ (l₁ * l₂) l₁`). -/
theorem not_sizeRel_mul_of_inter_ncard_lt {Γ : GeneralNetwork V T} {k m : ℕ}
    {l₁ l₂ : NetworkChain Γ} (h₁ : l₁.IsKChain k) (h₂ : l₂.IsKChain k) (hm0 : 0 < m)
    (hmk : m < k) (hm : (l₁.tensorSet ∩ l₂.tensorSet).ncard = m) :
    ¬ sizeRel Γ (l₁ * l₂) l₁ := by
  intro hrel
  have hprod := isKChain_mul_of_inter_ncard h₁ h₂ hm0 hm
  have hcard : (l₁ * l₂).tensorSet.ncard = l₁.tensorSet.ncard := by
    rw [sizeRel_iff, Cardinal.eq] at hrel
    obtain ⟨e⟩ := hrel
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_congr e
  rw [hprod.2.2, h₁.2.2] at hcard
  omega

end Congruences

/-! ### Section 3.2A: Subsemilattices and $\delta$-Classes -/

section Subsemilattice

variable {V : Type u} {T : Type v}

/-- A subset `H` of a magma `(Y, *)` is a *sub-semilattice* if it is non-empty, closed under `*`,
and every element of `H` is idempotent, commutative, and associative under `*`. -/
@[expose] def IsSubsemilattice {Y : Type*} [Mul Y] (H : Set Y) : Prop :=
  H.Nonempty ∧
    (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧
    (∀ x ∈ H, x * x = x) ∧
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
    (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, (x * y) * z = x * (y * z))

/-- Definitional expansion of `IsSubsemilattice`. -/
theorem isSubsemilattice_def {Y : Type*} [Mul Y] (H : Set Y) :
    IsSubsemilattice H =
      (H.Nonempty ∧
        (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧
        (∀ x ∈ H, x * x = x) ∧
        (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
        (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, (x * y) * z = x * (y * z))) :=
  rfl

@[simp, grind =]
theorem isSubsemilattice_iff {Y : Type*} [Mul Y] (H : Set Y) :
    IsSubsemilattice H ↔
      H.Nonempty ∧
        (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧
        (∀ x ∈ H, x * x = x) ∧
        (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
        (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, (x * y) * z = x * (y * z)) :=
  Iff.rfl

/-- The $\delta$-equivalence class $l\delta$ of a tensor chain `l : NetworkChain Γ`. -/
@[expose] def deltaClass (Γ : GeneralNetwork V T) (l : NetworkChain Γ) : Set (NetworkChain Γ) :=
  {l' | deltaCon Γ l' l}

/-- Definitional expansion of `deltaClass`. -/
theorem deltaClass_def (Γ : GeneralNetwork V T) (l : NetworkChain Γ) :
    deltaClass Γ l = {l' | deltaCon Γ l' l} :=
  rfl

@[simp, grind =]
theorem mem_deltaClass_iff (Γ : GeneralNetwork V T) (l l' : NetworkChain Γ) :
    l' ∈ deltaClass Γ l ↔ deltaCon Γ l' l :=
  Iff.rfl

/-- Every tensor chain belongs to its own $\delta$-class. -/
theorem self_mem_deltaClass (Γ : GeneralNetwork V T) (l : NetworkChain Γ) :
    l ∈ deltaClass Γ l :=
  (deltaCon Γ).refl l

/-- The $\delta$-class of `.empty` is the singleton `{.empty}`. -/
@[simp]
theorem deltaClass_empty (Γ : GeneralNetwork V T) :
    deltaClass Γ .empty = {.empty} := by
  ext l'
  simp [NetworkChain.tensorSet_eq_empty_iff]

/-- Two $\delta$-classes with distinct generating tensor sets are disjoint. -/
theorem disjoint_deltaClass_of_ne_tensorSet {Γ : GeneralNetwork V T} {l₁ l₂ : NetworkChain Γ}
    (hne : l₁.tensorSet ≠ l₂.tensorSet) :
    Disjoint (deltaClass Γ l₁) (deltaClass Γ l₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((hx₁.symm.trans hx₂))

/-- Every $\delta$-class is closed under reducing `*`. -/
theorem mul_mem_deltaClass {Γ : GeneralNetwork V T} {l x y : NetworkChain Γ}
    (hx : x ∈ deltaClass Γ l) (hy : y ∈ deltaClass Γ l) :
    x * y ∈ deltaClass Γ l := by
  simp only [mem_deltaClass_iff] at hx hy ⊢
  have hmul : deltaCon Γ (x * y) (l * l) := (deltaCon Γ).mul hx hy
  simpa [NetworkChain.mul_self] using hmul

/-- Reducing is associative within any $\delta$-class. -/
theorem mul_assoc_deltaClass {Γ : GeneralNetwork V T} {l x y z : NetworkChain Γ}
    (hx : x ∈ deltaClass Γ l) (hy : y ∈ deltaClass Γ l) (hz : z ∈ deltaClass Γ l) :
    (x * y) * z = x * (y * z) := by
  simp only [mem_deltaClass_iff, deltaCon_iff, tensorSetRel_iff] at hx hy hz
  by_cases hl : l = .empty
  · subst hl
    rw [NetworkChain.tensorSet_empty, NetworkChain.tensorSet_eq_empty_iff] at hx hy hz
    subst hx; subst hy; subst hz
    simp
  · have hne : l.tensorSet.Nonempty := NetworkChain.tensorSet_nonempty_iff.mpr hl
    have hxy : (x.tensorSet ∩ y.tensorSet).Nonempty := by simpa [hx, hy] using hne
    have hyz : (y.tensorSet ∩ z.tensorSet).Nonempty := by simpa [hy, hz] using hne
    have hxy_z : ((x * y).tensorSet ∩ z.tensorSet).Nonempty := by
      rw [NetworkChain.tensorSet_mul_of_nonempty hxy]
      simpa [hx, hy, hz] using hne
    have hx_yz : (x.tensorSet ∩ (y * z).tensorSet).Nonempty := by
      rw [NetworkChain.tensorSet_mul_of_nonempty hyz]
      simpa [hx, hy, hz] using hne
    refine NetworkChain.ext ?_ ?_
    · rw [NetworkChain.tensorSet_mul_of_nonempty hxy_z,
        NetworkChain.tensorSet_mul_of_nonempty hxy,
        NetworkChain.tensorSet_mul_of_nonempty hx_yz,
        NetworkChain.tensorSet_mul_of_nonempty hyz,
        Set.union_assoc]
    · rw [NetworkChain.twoChainSet_mul_of_nonempty hxy_z,
        NetworkChain.twoChainSet_mul_of_nonempty hxy,
        NetworkChain.twoChainSet_mul_of_nonempty hx_yz,
        NetworkChain.twoChainSet_mul_of_nonempty hyz,
        Set.union_assoc]

/-- Each $\delta$-class of `NetworkChain Γ` is a subsemilattice with respect to reducing. -/
theorem isSubsemilattice_deltaClass (Γ : GeneralNetwork V T) (l : NetworkChain Γ) :
    IsSubsemilattice (deltaClass Γ l) :=
  ⟨⟨l, self_mem_deltaClass Γ l⟩,
    fun _ hx _ hy ↦ mul_mem_deltaClass hx hy,
    fun x _ ↦ NetworkChain.mul_self x,
    fun x _ y _ ↦ NetworkChain.mul_comm x y,
    fun _ hx _ hy _ hz ↦ mul_assoc_deltaClass hx hy hz⟩

/-- Every $\delta$-class `deltaClass Γ l` forms a commutative semigroup under reducing. -/
noncomputable instance instSemigroupDeltaClass (Γ : GeneralNetwork V T) (l : NetworkChain Γ) :
    CommSemigroup (deltaClass Γ l) where
  mul x y := ⟨x.1 * y.1, mul_mem_deltaClass x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (mul_assoc_deltaClass x.2 y.2 z.2)
  mul_comm x y := Subtype.ext (NetworkChain.mul_comm x.1 y.1)

@[simp, norm_cast]
theorem deltaClass_coe_mul {Γ : GeneralNetwork V T} {l : NetworkChain Γ}
    (x y : deltaClass Γ l) :
    ((x * y : deltaClass Γ l) : NetworkChain Γ) = (x : NetworkChain Γ) * (y : NetworkChain Γ) :=
  rfl

/-- Every element of a $\delta$-class is idempotent under the induced multiplication. -/
@[simp]
theorem deltaClass_mul_self {Γ : GeneralNetwork V T} {l : NetworkChain Γ}
    (x : deltaClass Γ l) : x * x = x :=
  Subtype.ext (NetworkChain.mul_self x.1)

/-- Every $\delta$-class is a commutative idempotent magma. -/
noncomputable instance instIsCommIdempMagmaDeltaClass (Γ : GeneralNetwork V T)
    (l : NetworkChain Γ) : IsCommIdempMagma (deltaClass Γ l) where
  mul_idem := deltaClass_mul_self
  mul_comm := mul_comm

end Subsemilattice

end Papers.arxiv_2203_06674
