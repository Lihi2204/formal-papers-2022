module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Yu Xiu and Yu-Xiu Jiang, "New
   structures for uninorms on bounded lattices", arXiv:2208.06254 (2022-08-07),
   https://arxiv.org/abs/2208.06254. Original paper copyright (c) 2022 Zhen-Yu Xiu and
   Yu-Xiu Jiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.BoundedAggregation

/-!
# Intervals, Auxiliary Subsets, and Uninorm Constructions on Bounded Lattices

This module defines the boundary pair sets (`dSet`, `dPrimeSet`, `eSet`, `ePrimeSet`), restricted
$t$-subnorm/$t$-subconorm predicates (`IsSubnormOn`, `IsSubconormOn`), order-dual interval
adapters, and all piecewise uninorm operators appearing in Sections 2–4 of Zhen-Yu Xiu and
Yu-Xiu Jiang, *New structures for uninorms on bounded lattices* (`arXiv:2208.06254`,
`main.tex`), together with exact `Order.dualOp` duality identities.

## Main declarations

- `Papers.arxiv_2208_06254.dSet`, `dPrimeSet`, `eSet`, `ePrimeSet`: the subsets $D(e)$, $D(e)'$,
  $E(e)$, $E(e)' \subseteq L \times L$ from Definition `de2.2`.
- `Papers.arxiv_2208_06254.IsSubnormOn`, `IsSubconormOn`: restricted $t$-subnorm and
  $t$-subconorm predicates on subsets $S \subseteq L$ (used for $L \setminus [0, e]$ and
  $L \setminus [e, 1]$ in Theorem `th2.3`), with exact duality under `OrderDual`.
- `Papers.arxiv_2208_06254.uTe`, `uSe`, `u1e`, `u2e`, `uRe`, `uFe`, `uR`, `uF`, `uInf`, `uSup`,
  `uDisj`, `uConj`: Section 2 operators (`th2.0`–`th2.5`).
- `Papers.arxiv_2208_06254.u1`, `u2`, `u3`, `u4`, `u5`, `u6`: Section 3 operators (`th3.1`,
  `th3.3`, `th3.5`).

## Source correspondence

From `main.tex`:

- –: `Order.IsLatticeTNorm`, `Order.IsLatticeTConorm`,
  `Order.IsUninorm`, `Order.IsTSubnorm`, `Order.IsTSubconorm`, `dSet`, `dPrimeSet`, `eSet`,
  `ePrimeSet`
- , , , :
  `Order.IsUninorm.isLatticeTNorm_restrictIic`, `Order.IsUninorm.isLatticeTConorm_restrictIci`,
  `Order.associative_of_isAltAssoc_blocks`, `Order.sup_mem_incompSet_or_eq_top`,
  `Order.inf_mem_incompSet_or_eq_bot`, `remark28_1`–`remark28_4`

## Formalization Notes

See `README.md#formalization-notes` for `th2.0` ($S_e$ $t$-norm vs $t$-conorm), `th2.5`
(domain and parameter $a$), and `th3.2`–`th3.4` (sharp necessity conditions).
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section DualHelpers

variable {L : Type*}

private lemma ofDual_eq_iff {x : Lᵒᵈ} {y : L} :
    OrderDual.ofDual x = y ↔ x = OrderDual.toDual y :=
  ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by rw [h]; rfl⟩

private lemma bot_lt_ofDual_iff [Preorder L] [OrderBot L] {x : Lᵒᵈ} :
    (⊥ : L) < OrderDual.ofDual x ↔ x < (⊤ : Lᵒᵈ) := Iff.rfl

private lemma ofDual_lt_top_iff [Preorder L] [OrderTop L] {x : Lᵒᵈ} :
    OrderDual.ofDual x < (⊤ : L) ↔ (⊥ : Lᵒᵈ) < x := Iff.rfl

/-- Helper: `OrderDual.ofDual x ∈ incompSet e ↔ x ∈ incompSet (OrderDual.toDual e)`. -/
lemma mem_incompSet_ofDual_iff [LE L] {e : L} {x : Lᵒᵈ} :
    OrderDual.ofDual x ∈ incompSet e ↔ x ∈ incompSet (OrderDual.toDual e) := by
  simp only [mem_incompSet_iff, OrderDual.le_toDual, OrderDual.toDual_le, and_comm]

private lemma ofDual_eq_top_iff [LE L] [OrderTop L] {x : Lᵒᵈ} :
    OrderDual.ofDual x = (⊤ : L) ↔ x = (⊥ : Lᵒᵈ) :=
  ofDual_eq_iff

private lemma ofDual_eq_bot_iff [LE L] [OrderBot L] {x : Lᵒᵈ} :
    OrderDual.ofDual x = (⊥ : L) ↔ x = (⊤ : Lᵒᵈ) :=
  ofDual_eq_iff

/-- Six-region decomposition of a bounded lattice relative to `e`. -/
lemma six_way_partition [PartialOrder L] [BoundedOrder L] (e x : L) :
    x = ⊥ ∨ (⊥ < x ∧ x < e) ∨ x = e ∨ (e < x ∧ x < ⊤) ∨ x = ⊤ ∨ x ∈ incompSet e := by
  by_cases hxe : x ≤ e
  · by_cases hx_eq : x = e
    · exact Or.inr (Or.inr (Or.inl hx_eq))
    · by_cases hbot : x = ⊥
      · exact Or.inl hbot
      · exact Or.inr (Or.inl ⟨bot_lt_iff_ne_bot.mpr hbot, lt_of_le_of_ne hxe hx_eq⟩)
  · by_cases hex : e ≤ x
    · by_cases htop : x = ⊤
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htop))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_le_not_ge hex hxe,
          lt_top_iff_ne_top.mpr htop⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxe, hex⟩))))

end DualHelpers

section SetsAndDuality

variable {L : Type*} [Preorder L]

/-- The boundary pair set $D(e) \subseteq L \times L$ from Definition `de2.2`:
$(I_e \times \{1\}) \cup (\{1\} \times I_e) \cup ([0, e] \times \{1\}) \cup (\{1\} \times [0, e])
\cup ([e, 1] \times \{e\}) \cup (\{e\} \times [e, 1])$. -/
def dSet [OrderTop L] (e : L) : Set (L × L) :=
  incompSet e ×ˢ {⊤} ∪ {⊤} ×ˢ incompSet e ∪
  Set.Iic e ×ˢ {⊤} ∪ {⊤} ×ˢ Set.Iic e ∪
  Set.Ici e ×ˢ {e} ∪ {e} ×ˢ Set.Ici e

/-- Definitional expansion of `dSet`. -/
lemma dSet_def [OrderTop L] (e : L) :
    dSet e =
      incompSet e ×ˢ {⊤} ∪ {⊤} ×ˢ incompSet e ∪
      Set.Iic e ×ˢ {⊤} ∪ {⊤} ×ˢ Set.Iic e ∪
      Set.Ici e ×ˢ {e} ∪ {e} ×ˢ Set.Ici e := by
  unfold dSet; rfl

/-- Membership characterization for `dSet`. -/
@[simp, grind =]
lemma mem_dSet_iff [OrderTop L] {e x y : L} :
    (x, y) ∈ dSet e ↔
      (x ∈ incompSet e ∧ y = ⊤) ∨ (x = ⊤ ∧ y ∈ incompSet e) ∨
      (x ≤ e ∧ y = ⊤) ∨ (x = ⊤ ∧ y ≤ e) ∨
      (e ≤ x ∧ y = e) ∨ (x = e ∧ e ≤ y) := by
  simp only [dSet, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic, Set.mem_Ici,
    or_assoc]

/-- The open-boundary pair set $D(e)' \subseteq L \times L$ from Definition `de2.2`:
$(I_e \times \{1\}) \cup (\{1\} \times I_e) \cup (]0, e[ \times \{1\}) \cup (\{1\} \times ]0, e[)
\cup (]e, 1] \times \{e\}) \cup (\{e\} \times ]e, 1])$. -/
def dPrimeSet [OrderBot L] [OrderTop L] (e : L) : Set (L × L) :=
  incompSet e ×ˢ {⊤} ∪ {⊤} ×ˢ incompSet e ∪
  Set.Ioo ⊥ e ×ˢ {⊤} ∪ {⊤} ×ˢ Set.Ioo ⊥ e ∪
  Set.Ioc e ⊤ ×ˢ {e} ∪ {e} ×ˢ Set.Ioc e ⊤

/-- Definitional expansion of `dPrimeSet`. -/
lemma dPrimeSet_def [OrderBot L] [OrderTop L] (e : L) :
    dPrimeSet e =
      incompSet e ×ˢ {⊤} ∪ {⊤} ×ˢ incompSet e ∪
      Set.Ioo ⊥ e ×ˢ {⊤} ∪ {⊤} ×ˢ Set.Ioo ⊥ e ∪
      Set.Ioc e ⊤ ×ˢ {e} ∪ {e} ×ˢ Set.Ioc e ⊤ := by
  unfold dPrimeSet; rfl

/-- Membership characterization for `dPrimeSet`. -/
@[simp, grind =]
lemma mem_dPrimeSet_iff [OrderBot L] [OrderTop L] {e x y : L} :
    (x, y) ∈ dPrimeSet e ↔
      (x ∈ incompSet e ∧ y = ⊤) ∨ (x = ⊤ ∧ y ∈ incompSet e) ∨
      (⊥ < x ∧ x < e ∧ y = ⊤) ∨ (x = ⊤ ∧ ⊥ < y ∧ y < e) ∨
      (e < x ∧ y = e) ∨ (x = e ∧ e < y) := by
  simp only [dPrimeSet, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioo,
    Set.mem_Ioc, or_assoc]
  constructor
  · rintro (h | h | h | h | ⟨⟨hx, _⟩, hy⟩ | ⟨hx, ⟨hy, _⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))))
  · rintro (h | h | ⟨hx1, hx2, hy⟩ | ⟨hx, hy1, hy2⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hx1, hx2⟩, hy⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, ⟨hy1, hy2⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hx, le_top⟩, hy⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, ⟨hy, le_top⟩⟩))))

/-- The dual boundary pair set $E(e) \subseteq L \times L$ from Definition `de2.2`:
$(I_e \times \{0\}) \cup (\{0\} \times I_e) \cup ([e, 1] \times \{0\}) \cup (\{0\} \times [e, 1])
\cup ([0, e] \times \{e\}) \cup (\{e\} \times [0, e])$. -/
def eSet [OrderBot L] (e : L) : Set (L × L) :=
  incompSet e ×ˢ {⊥} ∪ {⊥} ×ˢ incompSet e ∪
  Set.Ici e ×ˢ {⊥} ∪ {⊥} ×ˢ Set.Ici e ∪
  Set.Iic e ×ˢ {e} ∪ {e} ×ˢ Set.Iic e

/-- Definitional expansion of `eSet`. -/
lemma eSet_def [OrderBot L] (e : L) :
    eSet e =
      incompSet e ×ˢ {⊥} ∪ {⊥} ×ˢ incompSet e ∪
      Set.Ici e ×ˢ {⊥} ∪ {⊥} ×ˢ Set.Ici e ∪
      Set.Iic e ×ˢ {e} ∪ {e} ×ˢ Set.Iic e := by
  unfold eSet; rfl

/-- Membership characterization for `eSet`. -/
@[simp, grind =]
lemma mem_eSet_iff [OrderBot L] {e x y : L} :
    (x, y) ∈ eSet e ↔
      (x ∈ incompSet e ∧ y = ⊥) ∨ (x = ⊥ ∧ y ∈ incompSet e) ∨
      (e ≤ x ∧ y = ⊥) ∨ (x = ⊥ ∧ e ≤ y) ∨
      (x ≤ e ∧ y = e) ∨ (x = e ∧ y ≤ e) := by
  simp only [eSet, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_Iic,
    or_assoc]

/-- The dual open-boundary pair set $E(e)' \subseteq L \times L$ from Definition `de2.2`:
$(I_e \times \{0\}) \cup (\{0\} \times I_e) \cup (]e, 1[ \times \{0\}) \cup (\{0\} \times ]e, 1[)
\cup ([0, e[ \times \{e\}) \cup (\{e\} \times [0, e[)$. -/
def ePrimeSet [OrderBot L] [OrderTop L] (e : L) : Set (L × L) :=
  incompSet e ×ˢ {⊥} ∪ {⊥} ×ˢ incompSet e ∪
  Set.Ioo e ⊤ ×ˢ {⊥} ∪ {⊥} ×ˢ Set.Ioo e ⊤ ∪
  Set.Ico ⊥ e ×ˢ {e} ∪ {e} ×ˢ Set.Ico ⊥ e

/-- Definitional expansion of `ePrimeSet`. -/
lemma ePrimeSet_def [OrderBot L] [OrderTop L] (e : L) :
    ePrimeSet e =
      incompSet e ×ˢ {⊥} ∪ {⊥} ×ˢ incompSet e ∪
      Set.Ioo e ⊤ ×ˢ {⊥} ∪ {⊥} ×ˢ Set.Ioo e ⊤ ∪
      Set.Ico ⊥ e ×ˢ {e} ∪ {e} ×ˢ Set.Ico ⊥ e := by
  unfold ePrimeSet; rfl

/-- Membership characterization for `ePrimeSet`. -/
@[simp, grind =]
lemma mem_ePrimeSet_iff [OrderBot L] [OrderTop L] {e x y : L} :
    (x, y) ∈ ePrimeSet e ↔
      (x ∈ incompSet e ∧ y = ⊥) ∨ (x = ⊥ ∧ y ∈ incompSet e) ∨
      (e < x ∧ x < ⊤ ∧ y = ⊥) ∨ (x = ⊥ ∧ e < y ∧ y < ⊤) ∨
      (x < e ∧ y = e) ∨ (x = e ∧ y < e) := by
  simp only [ePrimeSet, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioo,
    Set.mem_Ico, or_assoc]
  constructor
  · rintro (h | h | h | h | ⟨⟨_, hx⟩, hy⟩ | ⟨hx, ⟨_, hy⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))))
  · rintro (h | h | ⟨hx1, hx2, hy⟩ | ⟨hx, hy1, hy2⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hx1, hx2⟩, hy⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, ⟨hy1, hy2⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨bot_le, hx⟩, hy⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, ⟨bot_le, hy⟩⟩))))

/-- Order duality exchanges `dSet` and `eSet` (in `ofDual` form). -/
lemma mem_dSet_ofDual_iff [OrderTop L] {e : L} {x y : Lᵒᵈ} :
    (OrderDual.ofDual x, OrderDual.ofDual y) ∈ dSet e ↔ (x, y) ∈ eSet (OrderDual.toDual e) := by
  simp only [mem_dSet_iff, mem_eSet_iff, mem_incompSet_ofDual_iff, ofDual_eq_iff]
  rfl

/-- Order duality exchanges `dPrimeSet` and `ePrimeSet` (in `ofDual` form). -/
lemma mem_dPrimeSet_ofDual_iff [OrderBot L] [OrderTop L] {e : L} {x y : Lᵒᵈ} :
    (OrderDual.ofDual x, OrderDual.ofDual y) ∈ dPrimeSet e ↔
      (x, y) ∈ ePrimeSet (OrderDual.toDual e) := by
  simp only [mem_dPrimeSet_iff, mem_ePrimeSet_iff, mem_incompSet_ofDual_iff,
    bot_lt_ofDual_iff, ofDual_eq_iff]
  tauto

/-- Symmetry of `dSet`. -/
lemma mem_dSet_comm [OrderTop L] {e x y : L} :
    (x, y) ∈ dSet e ↔ (y, x) ∈ dSet e := by
  simp only [mem_dSet_iff]; tauto

/-- Symmetry of `dPrimeSet`. -/
lemma mem_dPrimeSet_comm [OrderBot L] [OrderTop L] {e x y : L} :
    (x, y) ∈ dPrimeSet e ↔ (y, x) ∈ dPrimeSet e := by
  simp only [mem_dPrimeSet_iff]; tauto

/-- Symmetry of `eSet`. -/
lemma mem_eSet_comm [OrderBot L] {e x y : L} :
    (x, y) ∈ eSet e ↔ (y, x) ∈ eSet e := by
  simp only [mem_eSet_iff]; tauto

/-- Symmetry of `ePrimeSet`. -/
lemma mem_ePrimeSet_comm [OrderBot L] [OrderTop L] {e x y : L} :
    (x, y) ∈ ePrimeSet e ↔ (y, x) ∈ ePrimeSet e := by
  simp only [mem_ePrimeSet_iff]; tauto

end SetsAndDuality

section Remark28

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- `Remark 2.8` part (1): under `x ∥ y` on `incompSet e × Set.Ico e ⊤`,
`x ⊔ y ∈ I_e ∨ x ⊔ y = ⊤` for all `x, y ∈ I_e`. -/
lemma remark28_1 {e : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    x ⊔ y ∈ incompSet e ∨ x ⊔ y = ⊤ :=
  sup_mem_incompSet_or_eq_top h_incomp hx hy

/-- `Remark 2.8` part (2): under `x ∥ y` on `incompSet e × Set.Ioc ⊥ e`,
`x ⊓ y ∈ I_e ∨ x ⊓ y = ⊥` for all `x, y ∈ I_e`. -/
lemma remark28_2 {e : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    x ⊓ y ∈ incompSet e ∨ x ⊓ y = ⊥ :=
  inf_mem_incompSet_or_eq_bot h_incomp hx hy

/-- `Remark 2.8` part (3): under `x ∥ y` on `incompSet e × Set.Ico e ⊤`,
`R x y ∈ I_e ∨ R x y = ⊤` for any $t$-subconorm `R`. -/
lemma remark28_3 {e : L} {R : L → L → L} (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    R x y ∈ incompSet e ∨ R x y = ⊤ :=
  hR.mem_incompSet_or_eq_top h_incomp hx hy

/-- `Remark 2.8` part (4): under `x ∥ y` on `incompSet e × Set.Ioc ⊥ e`,
`F x y ∈ I_e ∨ F x y = ⊥` for any $t$-subnorm `F`. -/
lemma remark28_4 {e : L} {F : L → L → L} (hF : IsTSubnorm F)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    F x y ∈ incompSet e ∨ F x y = ⊥ :=
  hF.mem_incompSet_or_eq_bot h_incomp hx hy

end Remark28

section SubsetSubnormsAndDualAdapters

variable {L : Type*}

/-- Complement of $[0, e]$ in `L`: $L \setminus [0, e] = \{x \in L \mid \neg (x \le e)\}$. -/
@[expose] def notIicSet [LE L] (e : L) : Set L := {x | ¬ x ≤ e}

/-- Membership characterization for `notIicSet`. -/
@[simp, grind =]
lemma mem_notIicSet_iff [LE L] {e x : L} : x ∈ notIicSet e ↔ ¬ x ≤ e := Iff.rfl

/-- Complement of $[e, 1]$ in `L`: $L \setminus [e, 1] = \{x \in L \mid \neg (e \le x)\}$. -/
@[expose] def notIciSet [LE L] (e : L) : Set L := {x | ¬ e ≤ x}

/-- Membership characterization for `notIciSet`. -/
@[simp, grind =]
lemma mem_notIciSet_iff [LE L] {e x : L} : x ∈ notIciSet e ↔ ¬ e ≤ x := Iff.rfl

/-- A binary operation `F` on a subset `S : Set L` is a $t$-subnorm on `S` if it is associative,
commutative, monotone in both arguments, and satisfies `F x y ≤ x ⊓ y` inside `L`. -/
def IsSubnormOn [Lattice L] (S : Set L) (F : S → S → S) : Prop :=
  (∀ x y z, F (F x y) z = F x (F y z)) ∧
  (∀ x y, F x y = F y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
  (∀ x y : S, (F x y : L) ≤ (x : L) ⊓ (y : L))

/-- Definitional unfolding of `IsSubnormOn`. -/
@[simp, grind =]
lemma isSubnormOn_iff [Lattice L] {S : Set L} {F : S → S → S} :
    IsSubnormOn S F ↔
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x y, F x y = F y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x y : S, (F x y : L) ≤ (x : L) ⊓ (y : L)) := Iff.rfl

lemma IsSubnormOn.assoc [Lattice L] {S : Set L} {F : S → S → S} (hF : IsSubnormOn S F)
    (x y z : S) : F (F x y) z = F x (F y z) := (isSubnormOn_iff.mp hF).1 x y z

lemma IsSubnormOn.comm [Lattice L] {S : Set L} {F : S → S → S} (hF : IsSubnormOn S F)
    (x y : S) : F x y = F y x := (isSubnormOn_iff.mp hF).2.1 x y

lemma IsSubnormOn.mono [Lattice L] {S : Set L} {F : S → S → S} (hF : IsSubnormOn S F)
    {x₁ x₂ y₁ y₂ : S} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : F x₁ y₁ ≤ F x₂ y₂ :=
  (isSubnormOn_iff.mp hF).2.2.1 hx hy

lemma IsSubnormOn.le_inf [Lattice L] {S : Set L} {F : S → S → S} (hF : IsSubnormOn S F)
    (x y : S) : (F x y : L) ≤ (x : L) ⊓ (y : L) := (isSubnormOn_iff.mp hF).2.2.2 x y

/-- A binary operation `R` on a subset `S : Set L` is a $t$-subconorm on `S` if it is associative,
commutative, monotone in both arguments, and satisfies `x ⊔ y ≤ R x y` inside `L`. -/
def IsSubconormOn [Lattice L] (S : Set L) (R : S → S → S) : Prop :=
  (∀ x y z, R (R x y) z = R x (R y z)) ∧
  (∀ x y, R x y = R y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → R x₁ y₁ ≤ R x₂ y₂) ∧
  (∀ x y : S, (x : L) ⊔ (y : L) ≤ (R x y : L))

/-- Definitional unfolding of `IsSubconormOn`. -/
@[simp, grind =]
lemma isSubconormOn_iff [Lattice L] {S : Set L} {R : S → S → S} :
    IsSubconormOn S R ↔
      (∀ x y z, R (R x y) z = R x (R y z)) ∧
      (∀ x y, R x y = R y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → R x₁ y₁ ≤ R x₂ y₂) ∧
      (∀ x y : S, (x : L) ⊔ (y : L) ≤ (R x y : L)) := Iff.rfl

lemma IsSubconormOn.assoc [Lattice L] {S : Set L} {R : S → S → S} (hR : IsSubconormOn S R)
    (x y z : S) : R (R x y) z = R x (R y z) := (isSubconormOn_iff.mp hR).1 x y z

lemma IsSubconormOn.comm [Lattice L] {S : Set L} {R : S → S → S} (hR : IsSubconormOn S R)
    (x y : S) : R x y = R y x := (isSubconormOn_iff.mp hR).2.1 x y

lemma IsSubconormOn.mono [Lattice L] {S : Set L} {R : S → S → S} (hR : IsSubconormOn S R)
    {x₁ x₂ y₁ y₂ : S} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : R x₁ y₁ ≤ R x₂ y₂ :=
  (isSubconormOn_iff.mp hR).2.2.1 hx hy

lemma IsSubconormOn.sup_le [Lattice L] {S : Set L} {R : S → S → S} (hR : IsSubconormOn S R)
    (x y : S) : (x : L) ⊔ (y : L) ≤ (R x y : L) := (isSubconormOn_iff.mp hR).2.2.2 x y

/-- Restricting a global `IsTSubconorm R` on `L` to `notIicSet e` (`L \ [0, e]`). -/
def restrictTSubconormCompl [Lattice L] {e : L} {R : L → L → L} (hR : IsTSubconorm R)
    (x y : notIicSet e) : notIicSet e :=
  ⟨R x y, fun hle ↦ x.2 ((hR.left_le x y).trans hle)⟩

@[simp, grind =]
lemma coe_restrictTSubconormCompl [Lattice L] {e : L} {R : L → L → L} (hR : IsTSubconorm R)
    (x y : notIicSet e) : (restrictTSubconormCompl hR x y : L) = R x y := by
  unfold restrictTSubconormCompl; rfl

lemma isSubconormOn_restrictTSubconormCompl [Lattice L] {e : L} {R : L → L → L}
    (hR : IsTSubconorm R) : IsSubconormOn (notIicSet e) (restrictTSubconormCompl hR) :=
  ⟨fun x y z ↦ Subtype.ext (hR.assoc x y z), fun x y ↦ Subtype.ext (hR.comm x y),
   fun _ _ _ _ hx hy ↦ hR.mono hx hy, fun x y ↦ hR.sup_le x y⟩

/-- Restricting a global `IsTSubnorm F` on `L` to `notIciSet e` (`L \ [e, 1]`). -/
def restrictTSubnormCompl [Lattice L] {e : L} {F : L → L → L} (hF : IsTSubnorm F)
    (x y : notIciSet e) : notIciSet e :=
  ⟨F x y, fun hle ↦ x.2 (hle.trans (hF.le_left x y))⟩

@[simp, grind =]
lemma coe_restrictTSubnormCompl [Lattice L] {e : L} {F : L → L → L} (hF : IsTSubnorm F)
    (x y : notIciSet e) : (restrictTSubnormCompl hF x y : L) = F x y := by
  unfold restrictTSubnormCompl; rfl

lemma isSubnormOn_restrictTSubnormCompl [Lattice L] {e : L} {F : L → L → L}
    (hF : IsTSubnorm F) : IsSubnormOn (notIciSet e) (restrictTSubnormCompl hF) :=
  ⟨fun x y z ↦ Subtype.ext (hF.assoc x y z), fun x y ↦ Subtype.ext (hF.comm x y),
   fun _ _ _ _ hx hy ↦ hF.mono hx hy, fun x y ↦ hF.le_inf x y⟩

/-- Pull back a $t$-norm `T` on `Set.Iic e` to a $t$-conorm on `Set.Ici (OrderDual.toDual e)`. -/
def tNormToDualConorm [Preorder L] (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (x y : Set.Ici (OrderDual.toDual e)) : Set.Ici (OrderDual.toDual e) :=
  ⟨OrderDual.toDual (T ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L),
    (T ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩).2⟩

@[simp, grind =]
lemma coe_tNormToDualConorm [Preorder L] (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (x y : Set.Ici (OrderDual.toDual e)) :
    (tNormToDualConorm e T x y : Lᵒᵈ) =
      OrderDual.toDual (T ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L) := by
  unfold tNormToDualConorm; rfl

/-- Pull back a $t$-conorm `S` on `Set.Ici e` to a $t$-norm on `Set.Iic (OrderDual.toDual e)`. -/
def tConormToDualTNorm [Preorder L] (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e)
    (x y : Set.Iic (OrderDual.toDual e)) : Set.Iic (OrderDual.toDual e) :=
  ⟨OrderDual.toDual (S ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L),
    (S ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩).2⟩

@[simp, grind =]
lemma coe_tConormToDualTNorm [Preorder L] (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e)
    (x y : Set.Iic (OrderDual.toDual e)) :
    (tConormToDualTNorm e S x y : Lᵒᵈ) =
      OrderDual.toDual (S ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L) := by
  unfold tConormToDualTNorm; rfl

private lemma dual_subtype_op_laws [Preorder L] {P : L → Prop}
    {f : {x : L // P x} → {x : L // P x} → {x : L // P x}}
    {g : {x : Lᵒᵈ // P (OrderDual.ofDual x)} → {x : Lᵒᵈ // P (OrderDual.ofDual x)} →
      {x : Lᵒᵈ // P (OrderDual.ofDual x)}}
    (hfg : ∀ x y, (g x y : Lᵒᵈ) =
      OrderDual.toDual (f ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L)) :
    ((∀ x y z, g (g x y) z = g x (g y z)) ∧
      (∀ x y, g x y = g y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → g x₁ y₁ ≤ g x₂ y₂)) ↔
    ((∀ x y z, f (f x y) z = f x (f y z)) ∧
      (∀ x y, f x y = f y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ ≤ f x₂ y₂)) := by
  constructor
  · rintro ⟨hass, hcomm, hmono⟩
    refine ⟨fun x y z ↦ Subtype.ext (OrderDual.toDual.injective ?_),
      fun x y ↦ Subtype.ext (OrderDual.toDual.injective ?_),
      fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
    · have h := congrArg Subtype.val
        (hass ⟨OrderDual.toDual x, x.2⟩ ⟨OrderDual.toDual y, y.2⟩ ⟨OrderDual.toDual z, z.2⟩)
      simpa only [hfg, OrderDual.ofDual_toDual, Subtype.coe_eta] using h
    · have h := congrArg Subtype.val (hcomm ⟨OrderDual.toDual x, x.2⟩ ⟨OrderDual.toDual y, y.2⟩)
      simpa only [hfg, OrderDual.ofDual_toDual, Subtype.coe_eta] using h
    · have h := hmono (x₁ := ⟨OrderDual.toDual x₂, x₂.2⟩) (x₂ := ⟨OrderDual.toDual x₁, x₁.2⟩)
        (y₁ := ⟨OrderDual.toDual y₂, y₂.2⟩) (y₂ := ⟨OrderDual.toDual y₁, y₁.2⟩) hx hy
      change (g ⟨OrderDual.toDual x₂, x₂.2⟩ ⟨OrderDual.toDual y₂, y₂.2⟩ : Lᵒᵈ) ≤
        (g ⟨OrderDual.toDual x₁, x₁.2⟩ ⟨OrderDual.toDual y₁, y₁.2⟩ : Lᵒᵈ) at h
      simpa only [hfg, OrderDual.ofDual_toDual, Subtype.coe_eta,
        OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe] using h
  · rintro ⟨hass, hcomm, hmono⟩
    refine ⟨fun x y z ↦ Subtype.ext ?_, fun x y ↦ Subtype.ext ?_, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
    · simp only [hfg]
      exact congrArg (OrderDual.toDual ∘ Subtype.val)
        (hass ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ ⟨OrderDual.ofDual z, z.2⟩)
    · simp only [hfg]
      exact congrArg (OrderDual.toDual ∘ Subtype.val)
        (hcomm ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩)
    · change (g x₁ y₁ : Lᵒᵈ) ≤ (g x₂ y₂ : Lᵒᵈ)
      simp only [hfg]
      exact hmono hx hy

/-- `tNormToDualConorm` sends a $t$-norm on `Set.Iic e` to a $t$-conorm on
`Set.Ici (OrderDual.toDual e)`. -/
lemma isLatticeTConorm_tNormToDualConorm_iff [Preorder L] {e : L}
    {T : Set.Iic e → Set.Iic e → Set.Iic e} :
    IsLatticeTConorm (tNormToDualConorm e T) ↔ IsLatticeTNorm T := by
  rw [isLatticeTConorm_iff, isLatticeTNorm_iff]
  have hcore := dual_subtype_op_laws (P := fun x : L ↦ x ≤ e) (f := T)
    (g := tNormToDualConorm e T) (coe_tNormToDualConorm e T)
  have hneut : (∀ x : Set.Ici (OrderDual.toDual e), tNormToDualConorm e T ⊥ x = x) ↔
      (∀ x : Set.Iic e, T ⊤ x = x) := by
    simp only [Subtype.ext_iff, coe_tNormToDualConorm]
    exact ⟨fun h x ↦ OrderDual.toDual.injective (h ⟨OrderDual.toDual x, x.2⟩),
      fun h x ↦ congrArg OrderDual.toDual (h ⟨OrderDual.ofDual x, x.2⟩)⟩
  tauto

/-- `tConormToDualTNorm` sends a $t$-conorm on `Set.Ici e` to a $t$-norm on
`Set.Iic (OrderDual.toDual e)`. -/
lemma isLatticeTNorm_tConormToDualTNorm_iff [Preorder L] {e : L}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} :
    IsLatticeTNorm (tConormToDualTNorm e S) ↔ IsLatticeTConorm S := by
  rw [isLatticeTNorm_iff, isLatticeTConorm_iff]
  have hcore := dual_subtype_op_laws (P := fun x : L ↦ e ≤ x) (f := S)
    (g := tConormToDualTNorm e S) (coe_tConormToDualTNorm e S)
  have hneut : (∀ x : Set.Iic (OrderDual.toDual e), tConormToDualTNorm e S ⊤ x = x) ↔
      (∀ x : Set.Ici e, S ⊥ x = x) := by
    simp only [Subtype.ext_iff, coe_tConormToDualTNorm]
    exact ⟨fun h x ↦ OrderDual.toDual.injective (h ⟨OrderDual.toDual x, x.2⟩),
      fun h x ↦ congrArg OrderDual.toDual (h ⟨OrderDual.ofDual x, x.2⟩)⟩
  tauto

/-- Pull back a `IsSubconormOn (notIicSet e) R` to `IsSubnormOn (notIciSet (toDual e))`. -/
def subconormToDualSubnorm [LE L] (e : L) (R : notIicSet e → notIicSet e → notIicSet e)
    (x y : notIciSet (OrderDual.toDual e)) : notIciSet (OrderDual.toDual e) :=
  ⟨OrderDual.toDual (R ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L),
    (R ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩).2⟩

@[simp, grind =]
lemma coe_subconormToDualSubnorm [LE L] (e : L)
    (R : notIicSet e → notIicSet e → notIicSet e) (x y : notIciSet (OrderDual.toDual e)) :
    (subconormToDualSubnorm e R x y : Lᵒᵈ) =
      OrderDual.toDual (R ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L) := by
  unfold subconormToDualSubnorm; rfl

/-- `subconormToDualSubnorm` sends `IsSubconormOn (notIicSet e) R` to
`IsSubnormOn (notIciSet (OrderDual.toDual e))`. -/
lemma isSubnormOn_subconormToDualSubnorm_iff [Lattice L] {e : L}
    {R : notIicSet e → notIicSet e → notIicSet e} :
    IsSubnormOn (notIciSet (OrderDual.toDual e)) (subconormToDualSubnorm e R) ↔
      IsSubconormOn (notIicSet e) R := by
  rw [isSubnormOn_iff, isSubconormOn_iff]
  have hcore := dual_subtype_op_laws (P := fun x : L ↦ ¬ x ≤ e) (f := R)
    (g := subconormToDualSubnorm e R) (coe_subconormToDualSubnorm e R)
  have hbnd : (∀ x y : notIciSet (OrderDual.toDual e),
        (subconormToDualSubnorm e R x y : Lᵒᵈ) ≤ (x : Lᵒᵈ) ⊓ (y : Lᵒᵈ)) ↔
      (∀ x y : notIicSet e, (x : L) ⊔ (y : L) ≤ (R x y : L)) :=
    ⟨fun h x y ↦ h ⟨OrderDual.toDual x, x.2⟩ ⟨OrderDual.toDual y, y.2⟩,
      fun h x y ↦ h ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩⟩
  tauto

/-- Pull back a `IsSubnormOn (notIciSet e) F` to `IsSubconormOn (notIicSet (toDual e))`. -/
def subnormToDualSubconorm [LE L] (e : L) (F : notIciSet e → notIciSet e → notIciSet e)
    (x y : notIicSet (OrderDual.toDual e)) : notIicSet (OrderDual.toDual e) :=
  ⟨OrderDual.toDual (F ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L),
    (F ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩).2⟩

@[simp, grind =]
lemma coe_subnormToDualSubconorm [LE L] (e : L)
    (F : notIciSet e → notIciSet e → notIciSet e) (x y : notIicSet (OrderDual.toDual e)) :
    (subnormToDualSubconorm e F x y : Lᵒᵈ) =
      OrderDual.toDual (F ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L) := by
  unfold subnormToDualSubconorm; rfl

lemma isSubconormOn_subnormToDualSubconorm_iff [Lattice L] {e : L}
    {F : notIciSet e → notIciSet e → notIciSet e} :
    IsSubconormOn (notIicSet (OrderDual.toDual e)) (subnormToDualSubconorm e F) ↔
      IsSubnormOn (notIciSet e) F := by
  rw [isSubconormOn_iff, isSubnormOn_iff]
  have hcore := dual_subtype_op_laws (P := fun x : L ↦ ¬ e ≤ x) (f := F)
    (g := subnormToDualSubconorm e F) (coe_subnormToDualSubconorm e F)
  have hbnd : (∀ x y : notIicSet (OrderDual.toDual e),
        (x : Lᵒᵈ) ⊔ (y : Lᵒᵈ) ≤ (subnormToDualSubconorm e F x y : Lᵒᵈ)) ↔
      (∀ x y : notIciSet e, (F x y : L) ≤ (x : L) ⊓ (y : L)) :=
    ⟨fun h x y ↦ h ⟨OrderDual.toDual x, x.2⟩ ⟨OrderDual.toDual y, y.2⟩,
      fun h x y ↦ h ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩⟩
  tauto

end SubsetSubnormsAndDualAdapters

section Section2LatticeOperators

variable {L : Type*} [Lattice L]

/-- The uninorm construction $U_{(T, e)}$ from Theorem `th2.0` (`[YD20]`). -/
noncomputable def uTe (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if x ∈ incompSet e ∧ y ≤ e then x
    else if x ≤ e ∧ y ∈ incompSet e then y
    else x ⊔ y ⊔ e

/-- The dual uninorm construction $U_{(S, e)}$ from Theorem `th2.0` (`[YD20]`). -/
noncomputable def uSe (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if x ∈ incompSet e ∧ e ≤ y then x
    else if e ≤ x ∧ y ∈ incompSet e then y
    else x ⊓ y ⊓ e

/-- `uSe` is the order-dual operation of `uTe`. -/
lemma dualOp_uTe (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) :
    dualOp (uTe e T) = uSe (OrderDual.toDual e) (tNormToDualConorm e T) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [uTe, uSe, tNormToDualConorm]
  rw [apply_dite OrderDual.toDual]
  refine dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  rw [apply_ite OrderDual.toDual]
  refine if_congr (and_congr mem_incompSet_ofDual_iff Iff.rfl) rfl ?_
  rw [apply_ite OrderDual.toDual]
  exact if_congr (and_congr Iff.rfl mem_incompSet_ofDual_iff) rfl rfl

/-- `uTe` is the order-dual operation of `uSe`. -/
lemma dualOp_uSe (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) :
    dualOp (uSe e S) = uTe (OrderDual.toDual e) (tConormToDualTNorm e S) := by
  exact (congrArg dualOp (dualOp_uTe (OrderDual.toDual e) (tConormToDualTNorm e S))).symm

/-- The uninorm $U_R$ from Theorem `th2.3(i)` (`[HP21]`), using a $t$-subconorm `R` on
`notIicSet e` ($L \setminus [0, e]$). -/
noncomputable def uR (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (R : notIicSet e → notIicSet e → notIicSet e) (x y : L) : L := by
  classical exact
    if hx : x ≤ e then
      if hy : y ≤ e then (T ⟨x, hx⟩ ⟨y, hy⟩ : L)
      else if x < e then x
      else y
    else if hy : y ≤ e then
      if y < e then y
      else x
    else (R ⟨x, hx⟩ ⟨y, hy⟩ : L)

/-- The uninorm $U_F$ from Theorem `th2.3(ii)` (`[HP21]`), using a $t$-subnorm `F` on
`notIciSet e` ($L \setminus [e, 1]$). -/
noncomputable def uF (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e)
    (F : notIciSet e → notIciSet e → notIciSet e) (x y : L) : L := by
  classical exact
    if hx : e ≤ x then
      if hy : e ≤ y then (S ⟨x, hx⟩ ⟨y, hy⟩ : L)
      else if e < x then x
      else y
    else if hy : e ≤ y then
      if e < y then y
      else x
    else (F ⟨x, hx⟩ ⟨y, hy⟩ : L)

/-- `uF` is the order-dual operation of `uR`. -/
lemma dualOp_uR (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (R : notIicSet e → notIicSet e → notIicSet e) :
    dualOp (uR e T R) =
      uF (OrderDual.toDual e) (tNormToDualConorm e T) (subconormToDualSubnorm e R) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [uR, uF, tNormToDualConorm, subconormToDualSubnorm]
  rw [apply_dite OrderDual.toDual]
  refine dite_congr rfl (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [apply_dite OrderDual.toDual]
    refine dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
    rw [apply_ite OrderDual.toDual]
    exact if_congr Iff.rfl rfl rfl
  · rw [apply_dite OrderDual.toDual]
    refine dite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
    rw [apply_ite OrderDual.toDual]
    exact if_congr Iff.rfl rfl rfl

/-- `uR` is the order-dual operation of `uF`. -/
lemma dualOp_uF (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e)
    (F : notIciSet e → notIciSet e → notIciSet e) :
    dualOp (uF e S F) =
      uR (OrderDual.toDual e) (tConormToDualTNorm e S) (subnormToDualSubconorm e F) := by
  exact (congrArg dualOp
    (dualOp_uR (OrderDual.toDual e) (tConormToDualTNorm e S) (subnormToDualSubconorm e F))).symm

/-- The uninorm $U_\wedge$ from Theorem `th2.4(i)` (`[GD21]`). -/
noncomputable def uInf (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if (x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
        (x < e ∧ e ≤ y) ∨ (e ≤ x ∧ y < e) then x ⊓ y
    else if x = e ∧ y ∈ incompSet e then y
    else if x ∈ incompSet e ∧ y = e then x
    else x ⊔ y

/-- The uninorm $U_\vee$ from Theorem `th2.4(ii)` (`[GD21]`). -/
noncomputable def uSup (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if (e < x ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ e < y) ∨
        (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊔ y
    else if x = e ∧ y ∈ incompSet e then y
    else if x ∈ incompSet e ∧ y = e then x
    else x ⊓ y

/-- `uSup` is the order-dual operation of `uInf`. -/
lemma dualOp_uInf (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) :
    dualOp (uInf e T) = uSup (OrderDual.toDual e) (tNormToDualConorm e T) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [uInf, uSup, tNormToDualConorm]
  rw [apply_dite OrderDual.toDual]
  refine dite_congr rfl (fun _ ↦ rfl) (fun hne ↦ ?_)
  rw [apply_ite OrderDual.toDual]
  refine if_congr ?_ rfl ?_
  · simp only [mem_incompSet_ofDual_iff]
    constructor
    · rintro (h | h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le (show y ≤ OrderDual.toDual e from hy) with rfl | hylt
        · exfalso; exact hne ⟨le_of_lt hx, le_rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hylt⟩))
      · rcases eq_or_lt_of_le (show x ≤ OrderDual.toDual e from hx) with rfl | hxlt
        · exfalso; exact hne ⟨le_rfl, le_of_lt hy⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hxlt, hy⟩))
    · rintro (h | h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨le_of_lt hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx, le_of_lt hy⟩))
  · rw [apply_ite OrderDual.toDual]
    refine if_congr (and_congr ofDual_eq_iff mem_incompSet_ofDual_iff) rfl ?_
    rw [apply_ite OrderDual.toDual]
    exact if_congr (and_congr mem_incompSet_ofDual_iff ofDual_eq_iff) rfl rfl

/-- `uInf` is the order-dual operation of `uSup`. -/
lemma dualOp_uSup (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) :
    dualOp (uSup e S) = uInf (OrderDual.toDual e) (tConormToDualTNorm e S) := by
  exact (congrArg dualOp (dualOp_uInf (OrderDual.toDual e) (tConormToDualTNorm e S))).symm

/-- The disjunctive-type uninorm $U_d$ from Theorem `th2.5` (`[YD20]`), taking a $t$-norm on
`[0, e]` and a $t$-conorm on `[e, 1]`. -/
noncomputable def uDisj (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if h' : e < x ∧ e < y then (S ⟨x, le_of_lt h'.1⟩ ⟨y, le_of_lt h'.2⟩ : L)
    else if (x ∈ incompSet e ∨ e < x) ∧ y ≤ e then x
    else if x ≤ e ∧ (y ∈ incompSet e ∨ e < y) then y
    else (S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩ : L)

/-- The conjunctive-type uninorm $U_c$ from Theorem `th2.5` (`[YD20]`), taking a $t$-norm on
`[0, e]` and a $t$-conorm on `[e, 1]`. -/
noncomputable def uConj (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : x < e ∧ y < e then (T ⟨x, le_of_lt h.1⟩ ⟨y, le_of_lt h.2⟩ : L)
    else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
    else if (x ∈ incompSet e ∨ x < e) ∧ e ≤ y then x
    else if e ≤ x ∧ (y ∈ incompSet e ∨ y < e) then y
    else (T ⟨x ⊓ e, inf_le_right⟩ ⟨y ⊓ e, inf_le_right⟩ : L)

/-- `uConj` is the order-dual operation of `uDisj`. -/
lemma dualOp_uDisj (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) :
    dualOp (uDisj e T S) =
      uConj (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [uDisj, uConj, tConormToDualTNorm, tNormToDualConorm]
  by_cases h1 : OrderDual.ofDual x ≤ e ∧ OrderDual.ofDual y ≤ e
  · have h1' : OrderDual.toDual e ≤ x ∧ OrderDual.toDual e ≤ y := h1
    have h2' : ¬ (x < OrderDual.toDual e ∧ y < OrderDual.toDual e) :=
      fun h ↦ not_lt_of_ge h1'.1 h.1
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2'),
      dite_eq_left_of_eq_true (eq_true h1')]
  · have h1' : ¬ (OrderDual.toDual e ≤ x ∧ OrderDual.toDual e ≤ y) := h1
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : e < OrderDual.ofDual x ∧ e < OrderDual.ofDual y
    · have h2' : x < OrderDual.toDual e ∧ y < OrderDual.toDual e := h2
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2')]
    · have h2' : ¬ (x < OrderDual.toDual e ∧ y < OrderDual.toDual e) := h2
      rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2'),
        dite_eq_right_of_eq_false (eq_false h1')]
      rw [apply_ite OrderDual.toDual]
      refine if_congr (and_congr (or_congr mem_incompSet_ofDual_iff Iff.rfl) Iff.rfl) rfl ?_
      rw [apply_ite OrderDual.toDual]
      exact if_congr (and_congr Iff.rfl (or_congr mem_incompSet_ofDual_iff Iff.rfl)) rfl rfl

/-- `uDisj` is the order-dual operation of `uConj`. -/
lemma dualOp_uConj (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) :
    dualOp (uConj e T S) =
      uDisj (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) := by
  exact (congrArg dualOp
    (dualOp_uDisj (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T))).symm

end Section2LatticeOperators

section Section2BoundedOperators

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The uninorm $U_1^e$ from Theorems `th2.1(i)` and `th3.2(i)`. -/
noncomputable def u1e (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
    else if x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e)) then x
    else if ((e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e)) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊤) ∨
        (x = ⊤ ∧ y ∈ incompSet e) ∨ (⊥ < x ∧ x < e ∧ y = ⊤) ∨ (x = ⊤ ∧ ⊥ < y ∧ y < e) then x ⊔ y
    else x ⊓ y

/-- The uninorm $U_2^e$ from Theorems `th2.1(ii)` and `th3.2(ii)`. -/
noncomputable def u2e (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
    else if x ∈ incompSet e ∧ ((e < y ∧ y < ⊤) ∨ (⊥ < y ∧ y ≤ e)) then x
    else if ((e < x ∧ x < ⊤) ∨ (⊥ < x ∧ x ≤ e)) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊥) ∨
        (x = ⊥ ∧ y ∈ incompSet e) ∨ (e < x ∧ x < ⊤ ∧ y = ⊥) ∨ (x = ⊥ ∧ e < y ∧ y < ⊤) then x ⊓ y
    else x ⊔ y

/-- `u2e` is the order-dual operation of `u1e` whenever `T` is a $t$-norm on `[0, e]` and `S` is a
$t$-conorm on `[e, 1]`. -/
lemma dualOp_u1e {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) :
    dualOp (u1e e T S) =
      u2e (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [u1e, u2e, tConormToDualTNorm, tNormToDualConorm]
  by_cases hle : OrderDual.ofDual x ≤ e ∧ OrderDual.ofDual y ≤ e
  · have hle' : OrderDual.toDual e ≤ x ∧ OrderDual.toDual e ≤ y := hle
    rw [dite_eq_left_of_eq_true (eq_true hle)]
    by_cases hge : e ≤ OrderDual.ofDual x ∧ e ≤ OrderDual.ofDual y
    · have hge' : x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e := hge
      rw [dite_eq_left_of_eq_true (eq_true hge')]
      have hx : OrderDual.ofDual x = e := le_antisymm hle.1 hge.1
      have hy : OrderDual.ofDual y = e := le_antisymm hle.2 hge.2
      have hTe : (T ⟨OrderDual.ofDual x, hle.1⟩ ⟨OrderDual.ofDual y, hle.2⟩ : L) = e := by
        have h1' : (⟨OrderDual.ofDual x, hle.1⟩ : Set.Iic e) = ⊤ := Subtype.ext hx
        have h2' : (⟨OrderDual.ofDual y, hle.2⟩ : Set.Iic e) = ⊤ := Subtype.ext hy
        rw [h1', h2', hT.top_left]; rfl
      have hSe : (S ⟨OrderDual.ofDual x, hge.1⟩ ⟨OrderDual.ofDual y, hge.2⟩ : L) = e := by
        have h1' : (⟨OrderDual.ofDual x, hge.1⟩ : Set.Ici e) = ⊥ := Subtype.ext hx
        have h2' : (⟨OrderDual.ofDual y, hge.2⟩ : Set.Ici e) = ⊥ := Subtype.ext hy
        rw [h1', h2', hS.bot_left]; rfl
      rw [hTe, hSe]
    · have hge' : ¬ (x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e) := hge
      rw [dite_eq_right_of_eq_false (eq_false hge'), dite_eq_left_of_eq_true (eq_true hle')]
  · have hle' : ¬ (OrderDual.toDual e ≤ x ∧ OrderDual.toDual e ≤ y) := hle
    rw [dite_eq_right_of_eq_false (eq_false hle)]
    by_cases hge : e ≤ OrderDual.ofDual x ∧ e ≤ OrderDual.ofDual y
    · have hge' : x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e := hge
      rw [dite_eq_left_of_eq_true (eq_true hge), dite_eq_left_of_eq_true (eq_true hge')]
    · have hge' : ¬ (x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e) := hge
      rw [dite_eq_right_of_eq_false (eq_false hge), dite_eq_right_of_eq_false (eq_false hge'),
        dite_eq_right_of_eq_false (eq_false hle')]
      rw [apply_ite OrderDual.toDual]
      refine if_congr ?_ rfl ?_
      · exact and_congr mem_incompSet_ofDual_iff
          ((or_congr (and_congr Iff.rfl ofDual_lt_top_iff)
            (and_congr bot_lt_ofDual_iff Iff.rfl)).trans
            (or_comm.trans (or_congr and_comm and_comm)))
      · rw [apply_ite OrderDual.toDual]
        refine if_congr ?_ rfl ?_
        · exact and_congr ((or_congr (and_congr Iff.rfl ofDual_lt_top_iff)
              (and_congr bot_lt_ofDual_iff Iff.rfl)).trans
              (or_comm.trans (or_congr and_comm and_comm))) mem_incompSet_ofDual_iff
        · rw [apply_ite OrderDual.toDual]
          refine if_congr ?_ rfl rfl
          exact or_congr (and_congr mem_incompSet_ofDual_iff mem_incompSet_ofDual_iff)
            (or_congr (and_congr mem_incompSet_ofDual_iff ofDual_eq_top_iff)
              (or_congr (and_congr ofDual_eq_top_iff mem_incompSet_ofDual_iff)
                (or_congr
                  ((and_congr bot_lt_ofDual_iff (and_congr Iff.rfl ofDual_eq_top_iff)).trans
                    (by exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩,
                      fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩))
                  (and_congr ofDual_eq_top_iff
                    (and_congr bot_lt_ofDual_iff Iff.rfl |>.trans and_comm)))))

/-- `u1e` is the order-dual operation of `u2e` whenever `T` is a $t$-norm on `[0, e]` and `S` is a
$t$-conorm on `[e, 1]`. -/
lemma dualOp_u2e {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) :
    dualOp (u2e e T S) =
      u1e (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) := by
  exact (congrArg dualOp (dualOp_u1e (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
    (isLatticeTConorm_tNormToDualConorm_iff.mpr hT))).symm

/-- The uninorm $U_R^e$ from Theorems `th2.2(i)` and `th3.4(i)`. -/
noncomputable def uRe (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L)
    (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if x ∈ incompSet e ∧ (y ≤ e ∨ (e ≤ y ∧ y < ⊤)) then x
    else if (x ≤ e ∨ (e ≤ x ∧ x < ⊤)) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (e < x ∧ e < y) then R x y
    else if (x, y) ∈ dSet e then x ⊔ y
    else x ⊓ y

/-- The uninorm $U_F^e$ from Theorems `th2.2(ii)` and `th3.4(ii)`. -/
noncomputable def uFe (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L)
    (x y : L) : L := by
  classical exact
    if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if x ∈ incompSet e ∧ ((⊥ < y ∧ y ≤ e) ∨ e ≤ y) then x
    else if ((⊥ < x ∧ x ≤ e) ∨ e ≤ x) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x < e ∧ y < e) then F x y
    else if (x, y) ∈ eSet e then x ⊓ y
    else x ⊔ y

/-- `uFe` is the order-dual operation of `uRe`. -/
lemma dualOp_uRe (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) :
    dualOp (uRe e T R) = uFe (OrderDual.toDual e) (tNormToDualConorm e T) (dualOp R) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [uRe, uFe, tNormToDualConorm]
  rw [apply_dite OrderDual.toDual]
  refine dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  rw [apply_ite OrderDual.toDual]
  refine if_congr ?_ rfl ?_
  · exact and_congr mem_incompSet_ofDual_iff
      ((or_congr Iff.rfl (and_congr Iff.rfl ofDual_lt_top_iff)).trans
        (or_comm.trans (or_congr and_comm Iff.rfl)))
  · rw [apply_ite OrderDual.toDual]
    refine if_congr ?_ rfl ?_
    · exact and_congr ((or_congr Iff.rfl (and_congr Iff.rfl ofDual_lt_top_iff)).trans
        (or_comm.trans (or_congr and_comm Iff.rfl))) mem_incompSet_ofDual_iff
    · rw [apply_ite OrderDual.toDual]
      refine if_congr (or_congr (and_congr mem_incompSet_ofDual_iff mem_incompSet_ofDual_iff)
        Iff.rfl) rfl ?_
      rw [apply_ite OrderDual.toDual]
      exact if_congr mem_dSet_ofDual_iff rfl rfl

/-- `uRe` is the order-dual operation of `uFe`. -/
lemma dualOp_uFe (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) :
    dualOp (uFe e S F) = uRe (OrderDual.toDual e) (tConormToDualTNorm e S) (dualOp F) := by
  exact (congrArg dualOp
    (dualOp_uRe (OrderDual.toDual e) (tConormToDualTNorm e S) (dualOp F))).symm

end Section2BoundedOperators

section Section3Operators

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The new uninorm construction $U_1$ from Theorem `th3.1(i)`. -/
noncomputable def u1 (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
    else if x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ y < e) then x
    else if ((e ≤ x ∧ x < ⊤) ∨ x < e) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊤) ∨
        (x = ⊤ ∧ y ∈ incompSet e) ∨ (x < e ∧ y = ⊤) ∨ (x = ⊤ ∧ y < e) then x ⊔ y
    else x ⊓ y

/-- The new uninorm construction $U_2$ from Theorem `th3.1(ii)`. -/
noncomputable def u2 (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
    else if x ∈ incompSet e ∧ (e < y ∨ (⊥ < y ∧ y ≤ e)) then x
    else if (e < x ∨ (⊥ < x ∧ x ≤ e)) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊥) ∨
        (x = ⊥ ∧ y ∈ incompSet e) ∨ (e < x ∧ y = ⊥) ∨ (x = ⊥ ∧ e < y) then x ⊓ y
    else x ⊔ y

/-- `u2` is the order-dual operation of `u1` whenever `T` is a $t$-norm on `[0, e]` and `S` is a
$t$-conorm on `[e, 1]`. -/
lemma dualOp_u1 {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) :
    dualOp (u1 e T S) =
      u2 (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [u1, u2, tConormToDualTNorm, tNormToDualConorm]
  by_cases hle : OrderDual.ofDual x ≤ e ∧ OrderDual.ofDual y ≤ e
  · have hle' : OrderDual.toDual e ≤ x ∧ OrderDual.toDual e ≤ y := hle
    rw [dite_eq_left_of_eq_true (eq_true hle)]
    by_cases hge : e ≤ OrderDual.ofDual x ∧ e ≤ OrderDual.ofDual y
    · have hge' : x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e := hge
      rw [dite_eq_left_of_eq_true (eq_true hge')]
      have hx : OrderDual.ofDual x = e := le_antisymm hle.1 hge.1
      have hy : OrderDual.ofDual y = e := le_antisymm hle.2 hge.2
      have hTe : (T ⟨OrderDual.ofDual x, hle.1⟩ ⟨OrderDual.ofDual y, hle.2⟩ : L) = e := by
        have h1' : (⟨OrderDual.ofDual x, hle.1⟩ : Set.Iic e) = ⊤ := Subtype.ext hx
        have h2' : (⟨OrderDual.ofDual y, hle.2⟩ : Set.Iic e) = ⊤ := Subtype.ext hy
        rw [h1', h2', hT.top_left]; rfl
      have hSe : (S ⟨OrderDual.ofDual x, hge.1⟩ ⟨OrderDual.ofDual y, hge.2⟩ : L) = e := by
        have h1' : (⟨OrderDual.ofDual x, hge.1⟩ : Set.Ici e) = ⊥ := Subtype.ext hx
        have h2' : (⟨OrderDual.ofDual y, hge.2⟩ : Set.Ici e) = ⊥ := Subtype.ext hy
        rw [h1', h2', hS.bot_left]; rfl
      rw [hTe, hSe]
    · have hge' : ¬ (x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e) := hge
      rw [dite_eq_right_of_eq_false (eq_false hge'), dite_eq_left_of_eq_true (eq_true hle')]
  · have hle' : ¬ (OrderDual.toDual e ≤ x ∧ OrderDual.toDual e ≤ y) := hle
    rw [dite_eq_right_of_eq_false (eq_false hle)]
    by_cases hge : e ≤ OrderDual.ofDual x ∧ e ≤ OrderDual.ofDual y
    · have hge' : x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e := hge
      rw [dite_eq_left_of_eq_true (eq_true hge), dite_eq_left_of_eq_true (eq_true hge')]
    · have hge' : ¬ (x ≤ OrderDual.toDual e ∧ y ≤ OrderDual.toDual e) := hge
      rw [dite_eq_right_of_eq_false (eq_false hge), dite_eq_right_of_eq_false (eq_false hge'),
        dite_eq_right_of_eq_false (eq_false hle')]
      rw [apply_ite OrderDual.toDual]
      refine if_congr ?_ rfl ?_
      · exact and_congr mem_incompSet_ofDual_iff
          ((or_congr (and_congr Iff.rfl ofDual_lt_top_iff) Iff.rfl).trans
            (or_comm.trans (or_congr Iff.rfl and_comm)))
      · rw [apply_ite OrderDual.toDual]
        refine if_congr ?_ rfl ?_
        · exact and_congr ((or_congr (and_congr Iff.rfl ofDual_lt_top_iff) Iff.rfl).trans
            (or_comm.trans (or_congr Iff.rfl and_comm))) mem_incompSet_ofDual_iff
        · rw [apply_ite OrderDual.toDual]
          refine if_congr ?_ rfl rfl
          exact or_congr (and_congr mem_incompSet_ofDual_iff mem_incompSet_ofDual_iff)
            (or_congr (and_congr mem_incompSet_ofDual_iff ofDual_eq_top_iff)
              (or_congr (and_congr ofDual_eq_top_iff mem_incompSet_ofDual_iff)
                (or_congr (and_congr Iff.rfl ofDual_eq_top_iff)
                  (and_congr ofDual_eq_top_iff Iff.rfl))))

/-- `u1` is the order-dual operation of `u2` whenever `T` is a $t$-norm on `[0, e]` and `S` is a
$t$-conorm on `[e, 1]`. -/
lemma dualOp_u2 {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) :
    dualOp (u2 e T S) =
      u1 (OrderDual.toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) := by
  exact (congrArg dualOp (dualOp_u1 (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
    (isLatticeTConorm_tNormToDualConorm_iff.mpr hT))).symm

/-- The new uninorm construction $U_3$ from Theorem `th3.3(i)`. -/
noncomputable def u3 (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L)
    (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if x ∈ incompSet e ∧ ((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤)) then x
    else if ((⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤)) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (e < x ∧ e < y) then R x y
    else if (x, y) ∈ dPrimeSet e then x ⊔ y
    else x ⊓ y

/-- The new uninorm construction $U_4$ from Theorem `th3.3(ii)`. -/
noncomputable def u4 (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L)
    (x y : L) : L := by
  classical exact
    if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e)) then x
    else if ((e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e)) ∧ y ∈ incompSet e then y
    else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x < e ∧ y < e) then F x y
    else if (x, y) ∈ ePrimeSet e then x ⊓ y
    else x ⊔ y

/-- `u4` is the order-dual operation of `u3`. -/
lemma dualOp_u3 (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) :
    dualOp (u3 e T R) = u4 (OrderDual.toDual e) (tNormToDualConorm e T) (dualOp R) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [u3, u4, tNormToDualConorm]
  rw [apply_dite OrderDual.toDual]
  refine dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  rw [apply_ite OrderDual.toDual]
  refine if_congr ?_ rfl ?_
  · exact and_congr mem_incompSet_ofDual_iff
      (or_congr (and_congr bot_lt_ofDual_iff Iff.rfl |>.trans and_comm)
        (and_congr Iff.rfl ofDual_lt_top_iff |>.trans and_comm))
  · rw [apply_ite OrderDual.toDual]
    refine if_congr ?_ rfl ?_
    · exact and_congr (or_congr (and_congr bot_lt_ofDual_iff Iff.rfl |>.trans and_comm)
        (and_congr Iff.rfl ofDual_lt_top_iff |>.trans and_comm)) mem_incompSet_ofDual_iff
    · rw [apply_ite OrderDual.toDual]
      refine if_congr (or_congr (and_congr mem_incompSet_ofDual_iff mem_incompSet_ofDual_iff)
        Iff.rfl) rfl ?_
      rw [apply_ite OrderDual.toDual]
      exact if_congr mem_dPrimeSet_ofDual_iff rfl rfl

/-- `u3` is the order-dual operation of `u4`. -/
lemma dualOp_u4 (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) :
    dualOp (u4 e S F) = u3 (OrderDual.toDual e) (tConormToDualTNorm e S) (dualOp F) := by
  exact (congrArg dualOp
    (dualOp_u3 (OrderDual.toDual e) (tConormToDualTNorm e S) (dualOp F))).symm

/-- The new uninorm construction $U_5$ from Theorem `th3.5(i)`. -/
noncomputable def u5 (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L)
    (x y : L) : L := by
  classical exact
    if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if (x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
        (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊓ y
    else if x = e ∧ (y ∈ incompSet e ∨ e < y) then y
    else if (x ∈ incompSet e ∨ e < x) ∧ y = e then x
    else if x ∈ incompSet e ∧ y ∈ incompSet e then R x y
    else ⊤

/-- The new uninorm construction $U_6$ from Theorem `th3.5(ii)`. -/
noncomputable def u6 (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L)
    (x y : L) : L := by
  classical exact
    if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
    else if (e < x ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ e < y) ∨
        (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊔ y
    else if x = e ∧ (y ∈ incompSet e ∨ y < e) then y
    else if (x ∈ incompSet e ∨ x < e) ∧ y = e then x
    else if x ∈ incompSet e ∧ y ∈ incompSet e then F x y
    else ⊥

/-- `u6` is the order-dual operation of `u5`. -/
lemma dualOp_u5 (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) :
    dualOp (u5 e T R) = u6 (OrderDual.toDual e) (tNormToDualConorm e T) (dualOp R) := by
  classical
  ext x y
  simp only [dualOp_apply]; dsimp only [u5, u6, tNormToDualConorm]
  rw [apply_dite OrderDual.toDual]
  refine dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  rw [apply_ite OrderDual.toDual]
  refine if_congr ?_ rfl ?_
  · exact or_congr (and_congr Iff.rfl mem_incompSet_ofDual_iff)
      (or_congr (and_congr mem_incompSet_ofDual_iff Iff.rfl) or_comm)
  · rw [apply_ite OrderDual.toDual]
    refine if_congr (and_congr ofDual_eq_iff (or_congr mem_incompSet_ofDual_iff Iff.rfl)) rfl ?_
    rw [apply_ite OrderDual.toDual]
    refine if_congr (and_congr (or_congr mem_incompSet_ofDual_iff Iff.rfl) ofDual_eq_iff) rfl ?_
    rw [apply_ite OrderDual.toDual]
    exact if_congr (and_congr mem_incompSet_ofDual_iff mem_incompSet_ofDual_iff) rfl rfl

/-- `u5` is the order-dual operation of `u6`. -/
lemma dualOp_u6 (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) :
    dualOp (u6 e S F) = u5 (OrderDual.toDual e) (tConormToDualTNorm e S) (dualOp F) := by
  exact (congrArg dualOp
    (dualOp_u5 (OrderDual.toDual e) (tConormToDualTNorm e S) (dualOp F))).symm

end Section3Operators

section OperatorApply

variable {L : Type*} [Lattice L]

/-- Evaluation formula for `uTe`. -/
lemma uTe_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (x y : L) :
    uTe e T x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if x ∈ incompSet e ∧ y ≤ e then x
        else if x ≤ e ∧ y ∈ incompSet e then y
        else x ⊔ y ⊔ e := by
  unfold uTe; rfl

/-- Evaluation formula for `uSe`. -/
lemma uSe_apply (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    uSe e S x y = by
      classical exact
        if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if x ∈ incompSet e ∧ e ≤ y then x
        else if e ≤ x ∧ y ∈ incompSet e then y
        else x ⊓ y ⊓ e := by
  unfold uSe; rfl

/-- Evaluation formula for `uR`. -/
lemma uR_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (R : notIicSet e → notIicSet e → notIicSet e) (x y : L) :
    uR e T R x y = by
      classical exact
        if hx : x ≤ e then
          if hy : y ≤ e then (T ⟨x, hx⟩ ⟨y, hy⟩ : L)
          else if x < e then x
          else y
        else if hy : y ≤ e then
          if y < e then y
          else x
        else (R ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  unfold uR; rfl

/-- Evaluation formula for `uF`. -/
lemma uF_apply (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e)
    (F : notIciSet e → notIciSet e → notIciSet e) (x y : L) :
    uF e S F x y = by
      classical exact
        if hx : e ≤ x then
          if hy : e ≤ y then (S ⟨x, hx⟩ ⟨y, hy⟩ : L)
          else if e < x then x
          else y
        else if hy : e ≤ y then
          if e < y then y
          else x
        else (F ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  unfold uF; rfl

/-- Evaluation formula for `uInf`. -/
lemma uInf_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (x y : L) :
    uInf e T x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if (x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
            (x < e ∧ e ≤ y) ∨ (e ≤ x ∧ y < e) then x ⊓ y
        else if x = e ∧ y ∈ incompSet e then y
        else if x ∈ incompSet e ∧ y = e then x
        else x ⊔ y := by
  unfold uInf; rfl

/-- Evaluation formula for `uSup`. -/
lemma uSup_apply (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    uSup e S x y = by
      classical exact
        if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if (e < x ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ e < y) ∨
            (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊔ y
        else if x = e ∧ y ∈ incompSet e then y
        else if x ∈ incompSet e ∧ y = e then x
        else x ⊓ y := by
  unfold uSup; rfl

/-- Evaluation formula for `uDisj`. -/
lemma uDisj_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    uDisj e T S x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if h' : e < x ∧ e < y then (S ⟨x, le_of_lt h'.1⟩ ⟨y, le_of_lt h'.2⟩ : L)
        else if (x ∈ incompSet e ∨ e < x) ∧ y ≤ e then x
        else if x ≤ e ∧ (y ∈ incompSet e ∨ e < y) then y
        else (S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩ : L) := by
  unfold uDisj; rfl

/-- Evaluation formula for `uConj`. -/
lemma uConj_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    uConj e T S x y = by
      classical exact
        if h : x < e ∧ y < e then (T ⟨x, le_of_lt h.1⟩ ⟨y, le_of_lt h.2⟩ : L)
        else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
        else if (x ∈ incompSet e ∨ x < e) ∧ e ≤ y then x
        else if e ≤ x ∧ (y ∈ incompSet e ∨ y < e) then y
        else (T ⟨x ⊓ e, inf_le_right⟩ ⟨y ⊓ e, inf_le_right⟩ : L) := by
  unfold uConj; rfl

variable [BoundedOrder L]

/-- Evaluation formula for `u1e`. -/
lemma u1e_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    u1e e T S x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
        else if x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e)) then x
        else if ((e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e)) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊤) ∨
            (x = ⊤ ∧ y ∈ incompSet e) ∨ (⊥ < x ∧ x < e ∧ y = ⊤) ∨
            (x = ⊤ ∧ ⊥ < y ∧ y < e) then x ⊔ y
        else x ⊓ y := by
  unfold u1e; rfl

/-- Evaluation formula for `u2e`. -/
lemma u2e_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    u2e e T S x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
        else if x ∈ incompSet e ∧ ((e < y ∧ y < ⊤) ∨ (⊥ < y ∧ y ≤ e)) then x
        else if ((e < x ∧ x < ⊤) ∨ (⊥ < x ∧ x ≤ e)) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊥) ∨
            (x = ⊥ ∧ y ∈ incompSet e) ∨ (e < x ∧ x < ⊤ ∧ y = ⊥) ∨
            (x = ⊥ ∧ e < y ∧ y < ⊤) then x ⊓ y
        else x ⊔ y := by
  unfold u2e; rfl

/-- Evaluation formula for `uRe`. -/
lemma uRe_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) (x y : L) :
    uRe e T R x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if x ∈ incompSet e ∧ (y ≤ e ∨ (e ≤ y ∧ y < ⊤)) then x
        else if (x ≤ e ∨ (e ≤ x ∧ x < ⊤)) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (e < x ∧ e < y) then R x y
        else if (x, y) ∈ dSet e then x ⊔ y
        else x ⊓ y := by
  unfold uRe; rfl

/-- Evaluation formula for `uFe`. -/
lemma uFe_apply (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) (x y : L) :
    uFe e S F x y = by
      classical exact
        if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if x ∈ incompSet e ∧ ((⊥ < y ∧ y ≤ e) ∨ e ≤ y) then x
        else if ((⊥ < x ∧ x ≤ e) ∨ e ≤ x) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x < e ∧ y < e) then F x y
        else if (x, y) ∈ eSet e then x ⊓ y
        else x ⊔ y := by
  unfold uFe; rfl

/-- Evaluation formula for `u1`. -/
lemma u1_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    u1 e T S x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
        else if x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ y < e) then x
        else if ((e ≤ x ∧ x < ⊤) ∨ x < e) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊤) ∨
            (x = ⊤ ∧ y ∈ incompSet e) ∨ (x < e ∧ y = ⊤) ∨ (x = ⊤ ∧ y < e) then x ⊔ y
        else x ⊓ y := by
  unfold u1; rfl

/-- Evaluation formula for `u2`. -/
lemma u2_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    u2 e T S x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
        else if x ∈ incompSet e ∧ (e < y ∨ (⊥ < y ∧ y ≤ e)) then x
        else if (e < x ∨ (⊥ < x ∧ x ≤ e)) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y = ⊥) ∨
            (x = ⊥ ∧ y ∈ incompSet e) ∨ (e < x ∧ y = ⊥) ∨ (x = ⊥ ∧ e < y) then x ⊓ y
        else x ⊔ y := by
  unfold u2; rfl

/-- Evaluation formula for `u3`. -/
lemma u3_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) (x y : L) :
    u3 e T R x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if x ∈ incompSet e ∧ ((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤)) then x
        else if ((⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤)) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (e < x ∧ e < y) then R x y
        else if (x, y) ∈ dPrimeSet e then x ⊔ y
        else x ⊓ y := by
  unfold u3; rfl

/-- Evaluation formula for `u4`. -/
lemma u4_apply (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) (x y : L) :
    u4 e S F x y = by
      classical exact
        if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e)) then x
        else if ((e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e)) ∧ y ∈ incompSet e then y
        else if (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (x < e ∧ y < e) then F x y
        else if (x, y) ∈ ePrimeSet e then x ⊓ y
        else x ⊔ y := by
  unfold u4; rfl

/-- Evaluation formula for `u5`. -/
lemma u5_apply (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) (x y : L) :
    u5 e T R x y = by
      classical exact
        if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if (x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
            (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊓ y
        else if x = e ∧ (y ∈ incompSet e ∨ e < y) then y
        else if (x ∈ incompSet e ∨ e < x) ∧ y = e then x
        else if x ∈ incompSet e ∧ y ∈ incompSet e then R x y
        else ⊤ := by
  unfold u5; rfl

/-- Evaluation formula for `u6`. -/
lemma u6_apply (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) (x y : L) :
    u6 e S F x y = by
      classical exact
        if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
        else if (e < x ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ e < y) ∨
            (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊔ y
        else if x = e ∧ (y ∈ incompSet e ∨ y < e) then y
        else if (x ∈ incompSet e ∨ x < e) ∧ y = e then x
        else if x ∈ incompSet e ∧ y ∈ incompSet e then F x y
        else ⊥ := by
  unfold u6; rfl

end OperatorApply

end Papers.arxiv_2208_06254
