module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Yu Xiu and Yu-Xiu Jiang, "New
   structures for uninorms on bounded lattices", arXiv:2208.06254 (2022-08-07),
   https://arxiv.org/abs/2208.06254. Original paper copyright (c) 2022 Zhen-Yu Xiu and
   Yu-Xiu Jiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06254.PrelimTheorems
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.LatticeIntervals

/-!
# Iterated Constructions of Uninorms on Bounded Lattices (Section 5)

Formalization of Section 5 of Zhen-Yu Xiu and Yu-Xiu Jiang, *New structures for uninorms on
bounded lattices* (`arXiv:2208.06254v2`, `main.tex`):

- `incompInIic`, `incompAboveInIic`, `incompBothInIic` and duals `incompInIci`,
  `incompBelowInIci`, `incompBothInIci`: the interval-relative incomparability sets
  $I_e^{a_k}$, $I_{a_k}^e$, $I_{e, a_k}$ and duals from Theorem `th3.0`.
- `extendUninormStep`, `isUninorm_extendUninormStep` and duals `extendUninormStepDual`,
  `isUninorm_extendUninormStepDual`: single-step extension of a uninorm on $[0, b]$ (resp.
  $[b', 1]$) by a $t$-conorm on $[b, c]$ (resp. $t$-norm on $[c', b']$).
- `iterUninormS`, `isUninorm_iterUninormS`, `iterUninormS_two_eq_uDisj` (**Theorem `th3.0(i)`**).
- `iterUninormT`, `isUninorm_iterUninormT`, `iterUninormT_two_eq_uConj` (**Theorem `th3.0(ii)`**).

See `Papers/arxiv_2208_06254/IteratedCorollaries.lean` for Corollary `co3.01(i)–(ii)`, the
unlabelled $i = 2$ specialization corollary (`main.tex:2109-2113`), and the `LIter` positive
witnesses.
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section IntervalIncompSets

variable {L : Type*} [Preorder L]

/-- The set $I_e^b = \{x \le b \mid x \in I_e\}$ of elements below $b$ incomparable with $e$. -/
def incompInIic (e b : L) : Set L := {x ∈ Set.Iic b | x ∈ incompSet e}

/-- The set $I_b^e = \{x \le c \mid x \in I_b \wedge e \le x\}$ from Theorem `th3.0(i)`. -/
def incompAboveInIic (e b c : L) : Set L := {x ∈ Set.Iic c | x ∈ incompSet b ∧ e ≤ x}

/-- The set $I_{e, b} = \{x \le c \mid x \in I_b \wedge x \in I_e\}$ from Theorem `th3.0(i)`. -/
def incompBothInIic (e b c : L) : Set L := {x ∈ Set.Iic c | x ∈ incompSet b ∧ x ∈ incompSet e}

/-- The dual set $I_e^b = \{x \ge b \mid x \in I_e\}$. -/
def incompInIci (e b : L) : Set L := {x ∈ Set.Ici b | x ∈ incompSet e}

/-- The dual set $I_b^e = \{x \ge c \mid x \in I_b \wedge x \le e\}$ from Theorem `th3.0(ii)`. -/
def incompBelowInIci (e b c : L) : Set L := {x ∈ Set.Ici c | x ∈ incompSet b ∧ x ≤ e}

/-- The dual set $I_{e, b} = \{x \ge c \mid x \in I_b \wedge x \in I_e\}$ from
Theorem `th3.0(ii)`. -/
def incompBothInIci (e b c : L) : Set L := {x ∈ Set.Ici c | x ∈ incompSet b ∧ x ∈ incompSet e}

@[simp, grind =]
lemma mem_incompInIic_iff {e b x : L} : x ∈ incompInIic e b ↔ x ≤ b ∧ x ∈ incompSet e := Iff.rfl

@[simp, grind =]
lemma mem_incompAboveInIic_iff {e b c x : L} :
    x ∈ incompAboveInIic e b c ↔ x ≤ c ∧ x ∈ incompSet b ∧ e ≤ x := Iff.rfl

@[simp, grind =]
lemma mem_incompBothInIic_iff {e b c x : L} :
    x ∈ incompBothInIic e b c ↔ x ≤ c ∧ x ∈ incompSet b ∧ x ∈ incompSet e := Iff.rfl

@[simp, grind =]
lemma mem_incompInIci_iff {e b x : L} : x ∈ incompInIci e b ↔ b ≤ x ∧ x ∈ incompSet e := Iff.rfl

@[simp, grind =]
lemma mem_incompBelowInIci_iff {e b c x : L} :
    x ∈ incompBelowInIci e b c ↔ c ≤ x ∧ x ∈ incompSet b ∧ x ≤ e := Iff.rfl

@[simp, grind =]
lemma mem_incompBothInIci_iff {e b c x : L} :
    x ∈ incompBothInIci e b c ↔ c ≤ x ∧ x ∈ incompSet b ∧ x ∈ incompSet e := Iff.rfl

end IntervalIncompSets

section SingleStepExtension

variable {L : Type*} [Lattice L]

/-- Single-step extension $U_{k+1}^S : [0, c]^2 \to [0, c]$ from Theorem `th3.0(i)` extending a
uninorm $U$ on $[0, b]$ (with neutral element $e \le b$) by a $t$-conorm $S$ on $[b, c]$
($b \le c$). -/
noncomputable def extendUninormStep (e b c : L) (_heb : e ≤ b) (hbc : b ≤ c)
    (U : Set.Iic b → Set.Iic b → Set.Iic b)
    (S : Set.Icc b c → Set.Icc b c → Set.Icc b c)
    (x y : Set.Iic c) : Set.Iic c := by
  classical exact
    if h1 : x.1 ≤ b ∧ y.1 ≤ b then
      let u := U ⟨x.1, Set.mem_Iic.mpr h1.1⟩ ⟨y.1, Set.mem_Iic.mpr h1.2⟩
      ⟨u.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp u.2).trans hbc)⟩
    else if h2 : b < x.1 ∧ b < y.1 then
      ⟨(S ⟨x.1, Set.mem_Icc.mpr ⟨h2.1.le, Set.mem_Iic.mp x.2⟩⟩
          ⟨y.1, Set.mem_Icc.mpr ⟨h2.2.le, Set.mem_Iic.mp y.2⟩⟩).1,
        Set.mem_Iic.mpr (Set.mem_Icc.mp
          (S ⟨x.1, Set.mem_Icc.mpr ⟨h2.1.le, Set.mem_Iic.mp x.2⟩⟩
            ⟨y.1, Set.mem_Icc.mpr ⟨h2.2.le, Set.mem_Iic.mp y.2⟩⟩).2).2⟩
    else if (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
        (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) then
      x ⊔ y
    else if x.1 ∈ incompBothInIic e b c ∧ y.1 ≤ e then
      x
    else if x.1 ≤ e ∧ y.1 ∈ incompBothInIic e b c then
      y
    else
      ⟨(S ⟨x.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp x.2) hbc⟩⟩
          ⟨y.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp y.2) hbc⟩⟩).1,
        Set.mem_Iic.mpr (Set.mem_Icc.mp
          (S ⟨x.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp x.2) hbc⟩⟩
            ⟨y.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp y.2) hbc⟩⟩).2).2⟩

private lemma not_le_partition_Iic {e b c x : L} (heb : e ≤ b) (hxc : x ≤ c) (hxb : ¬ x ≤ b) :
    x ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∪ incompBothInIic e b c := by
  by_cases hbx : b ≤ x
  · exact Or.inl (Or.inr ⟨lt_of_le_of_ne hbx (fun h ↦ hxb (h ▸ le_rfl)), hxc⟩)
  · have hincb : x ∈ incompSet b := ⟨hxb, hbx⟩
    by_cases hex : e ≤ x
    · exact Or.inl (Or.inl ⟨hxc, hincb, hex⟩)
    · exact Or.inr ⟨hxc, hincb, ⟨fun h ↦ hxb (h.trans heb), hex⟩⟩

private lemma le_of_mem_above_or_Ioc {e b c x : L} (heb : e ≤ b)
    (hx : x ∈ incompAboveInIic e b c ∪ Set.Ioc b c) : e ≤ x ∧ ¬ x ≤ b := by
  rcases hx with ⟨_, hinc, hex⟩ | ⟨hbx, _⟩
  · exact ⟨hex, hinc.1⟩
  · exact ⟨le_of_lt (lt_of_le_of_lt heb hbx), not_le_of_gt hbx⟩

/-- Four-branch characterization of `extendUninormStep` on `Set.Iic c` for `e ≤ b ≤ c`. -/
lemma extendUninormStep_eq_four_branch {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    (U : Set.Iic b → Set.Iic b → Set.Iic b)
    (S : Set.Icc b c → Set.Icc b c → Set.Icc b c)
    (x y : Set.Iic c) :
    (extendUninormStep e b c heb hbc U S x y).1 = by
      classical exact
        if h1 : x.1 ≤ b ∧ y.1 ≤ b then
          (U ⟨x.1, Set.mem_Iic.mpr h1.1⟩ ⟨y.1, Set.mem_Iic.mpr h1.2⟩).1
        else if ¬ x.1 ≤ b ∧ y.1 ≤ e then x.1
        else if x.1 ≤ e ∧ ¬ y.1 ≤ b then y.1
        else (S ⟨x.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp x.2) hbc⟩⟩
          ⟨y.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp y.2) hbc⟩⟩).1 := by
  classical
  dsimp only [extendUninormStep]
  by_cases h1 : x.1 ≤ b ∧ y.1 ≤ b
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : b < x.1 ∧ b < y.1
    · have h2a : ¬ (¬ x.1 ≤ b ∧ y.1 ≤ e) :=
        fun ⟨_, hye⟩ ↦ not_le_of_gt h2.2 (hye.trans heb)
      have h2b : ¬ (x.1 ≤ e ∧ ¬ y.1 ≤ b) :=
        fun ⟨hxe, _⟩ ↦ not_le_of_gt h2.1 (hxe.trans heb)
      rw [dite_eq_left h2, ite_eq_right h2a, ite_eq_right h2b]
      have hbx : x.1 ⊔ b = x.1 := sup_eq_left.mpr h2.1.le
      have hby : y.1 ⊔ b = y.1 := sup_eq_left.mpr h2.2.le
      exact congrArg Subtype.val (congrArg₂ S (Subtype.ext hbx.symm) (Subtype.ext hby.symm))
    · rw [dite_eq_right h2]
      by_cases hA : ¬ x.1 ≤ b ∧ y.1 ≤ e
      · rw [ite_eq_left hA]
        rcases not_le_partition_Iic heb (Set.mem_Iic.mp x.2) hA.1 with (hx | hx) | hx
        · have h3 : (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
              (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) :=
            Or.inr ⟨Or.inl hx, hA.2⟩
          rw [ite_eq_left h3]
          exact sup_eq_left.mpr (hA.2.trans (le_of_mem_above_or_Ioc heb (Or.inl hx)).1)
        · have h3 : (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
              (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) :=
            Or.inr ⟨Or.inr hx, hA.2⟩
          rw [ite_eq_left h3]
          exact sup_eq_left.mpr (hA.2.trans (le_of_mem_above_or_Ioc heb (Or.inr hx)).1)
        · have h3 : ¬ ((x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
              (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e)) := by
            rintro (⟨hxe, _⟩ | ⟨hx', _⟩)
            · exact hA.1 (hxe.trans heb)
            · exact hx.2.2.2 (le_of_mem_above_or_Ioc heb hx').1
          rw [ite_eq_right h3, ite_eq_left ⟨hx, hA.2⟩]
      · rw [ite_eq_right hA]
        by_cases hB : x.1 ≤ e ∧ ¬ y.1 ≤ b
        · rw [ite_eq_left hB]
          rcases not_le_partition_Iic heb (Set.mem_Iic.mp y.2) hB.2 with (hy | hy) | hy
          · have h3 : (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
                (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) :=
              Or.inl ⟨hB.1, Or.inl hy⟩
            rw [ite_eq_left h3]
            exact sup_eq_right.mpr (hB.1.trans (le_of_mem_above_or_Ioc heb (Or.inl hy)).1)
          · have h3 : (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
                (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) :=
              Or.inl ⟨hB.1, Or.inr hy⟩
            rw [ite_eq_left h3]
            exact sup_eq_right.mpr (hB.1.trans (le_of_mem_above_or_Ioc heb (Or.inr hy)).1)
          · have h3 : ¬ ((x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
                (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e)) := by
              rintro (⟨_, hy'⟩ | ⟨_, hye⟩)
              · exact hy.2.2.2 (le_of_mem_above_or_Ioc heb hy').1
              · exact hB.2 (hye.trans heb)
            have h4 : ¬ (x.1 ∈ incompBothInIic e b c ∧ y.1 ≤ e) :=
              fun ⟨_, hye⟩ ↦ hB.2 (hye.trans heb)
            rw [ite_eq_right h3, ite_eq_right h4, ite_eq_left ⟨hB.1, hy⟩]
        · rw [ite_eq_right hB]
          have h3 : ¬ ((x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
              (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e)) := by
            rintro (⟨hxe, hy⟩ | ⟨hx, hye⟩)
            · exact hB ⟨hxe, (le_of_mem_above_or_Ioc heb hy).2⟩
            · exact hA ⟨(le_of_mem_above_or_Ioc heb hx).2, hye⟩
          have h4 : ¬ (x.1 ∈ incompBothInIic e b c ∧ y.1 ≤ e) :=
            fun ⟨hx, hye⟩ ↦ hA ⟨hx.2.1.1, hye⟩
          have h5 : ¬ (x.1 ≤ e ∧ y.1 ∈ incompBothInIic e b c) :=
            fun ⟨hxe, hy⟩ ↦ hB ⟨hxe, hy.2.1.1⟩
          rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

/-- Inductive invariant for `extendUninormStep`: `U'(x, y) ≤ e ↔ x ≤ e ∧ y ≤ e`. -/
lemma extendUninormStep_le_e_iff {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    {U : Set.Iic b → Set.Iic b → Set.Iic b}
    {S : Set.Icc b c → Set.Icc b c → Set.Icc b c}
    (hinv : ∀ u v : Set.Iic b, (U u v).1 ≤ e ↔ u.1 ≤ e ∧ v.1 ≤ e)
    (hS : let : Fact (b ≤ c) := ⟨hbc⟩; IsLatticeTConorm S)
    (x y : Set.Iic c) :
    (extendUninormStep e b c heb hbc U S x y).1 ≤ e ↔ x.1 ≤ e ∧ y.1 ≤ e := by
  classical
  let : Fact (b ≤ c) := ⟨hbc⟩; rw [extendUninormStep_eq_four_branch]
  by_cases h1 : x.1 ≤ b ∧ y.1 ≤ b
  · rw [dite_eq_left h1]
    exact hinv ⟨x.1, Set.mem_Iic.mpr h1.1⟩ ⟨y.1, Set.mem_Iic.mpr h1.2⟩
  · rw [dite_eq_right h1]
    by_cases h2 : ¬ x.1 ≤ b ∧ y.1 ≤ e
    · rw [ite_eq_left h2]
      exact ⟨fun h ↦ absurd (h.trans heb) h2.1, fun h ↦ absurd (h.1.trans heb) h2.1⟩
    · rw [ite_eq_right h2]
      by_cases h3 : x.1 ≤ e ∧ ¬ y.1 ≤ b
      · rw [ite_eq_left h3]
        exact ⟨fun h ↦ absurd (h.trans heb) h3.2, fun h ↦ absurd (h.2.trans heb) h3.2⟩
      · rw [ite_eq_right h3]
        constructor
        · intro hle
          let lx : Set.Icc b c :=
            ⟨x.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp x.2) hbc⟩⟩
          let ly : Set.Icc b c :=
            ⟨y.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp y.2) hbc⟩⟩
          exact ⟨(le_sup_left.trans (hS.left_le lx ly)).trans hle,
            (le_sup_left.trans (hS.right_le lx ly)).trans hle⟩
        · intro ⟨hxe, hye⟩
          exact absurd ⟨hxe.trans heb, hye.trans heb⟩ h1

private lemma extendUninormStep_comm {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    {U : Set.Iic b → Set.Iic b → Set.Iic b}
    {S : Set.Icc b c → Set.Icc b c → Set.Icc b c}
    (hUc : ∀ u v : Set.Iic b, U u v = U v u)
    (hSc : ∀ u v : Set.Icc b c, S u v = S v u)
    (x y : Set.Iic c) :
    extendUninormStep e b c heb hbc U S x y = extendUninormStep e b c heb hbc U S y x := by
  classical
  ext
  simp only [extendUninormStep_eq_four_branch]
  by_cases h1 : x.1 ≤ b ∧ y.1 ≤ b
  · rw [dite_eq_left h1, dite_eq_left ⟨h1.2, h1.1⟩]
    exact congrArg Subtype.val (hUc ⟨x.1, Set.mem_Iic.mpr h1.1⟩ ⟨y.1, Set.mem_Iic.mpr h1.2⟩)
  · have h1' : ¬ (y.1 ≤ b ∧ x.1 ≤ b) := fun ⟨hy, hx⟩ ↦ h1 ⟨hx, hy⟩
    rw [dite_eq_right h1, dite_eq_right h1']
    by_cases h2 : ¬ x.1 ≤ b ∧ y.1 ≤ e
    · have h2' : ¬ (¬ y.1 ≤ b ∧ x.1 ≤ e) := fun ⟨_, hxe⟩ ↦ h2.1 (hxe.trans heb)
      rw [ite_eq_left h2, ite_eq_right h2', ite_eq_left ⟨h2.2, h2.1⟩]
    · rw [ite_eq_right h2]
      by_cases h3 : x.1 ≤ e ∧ ¬ y.1 ≤ b
      · rw [ite_eq_left h3, ite_eq_left ⟨h3.2, h3.1⟩]
      · have h3' : ¬ (¬ y.1 ≤ b ∧ x.1 ≤ e) := fun ⟨hy, hx⟩ ↦ h3 ⟨hx, hy⟩
        have h2' : ¬ (y.1 ≤ e ∧ ¬ x.1 ≤ b) := fun ⟨hy, hx⟩ ↦ h2 ⟨hx, hy⟩
        rw [ite_eq_right h3, ite_eq_right h3', ite_eq_right h2']
        exact congrArg Subtype.val (hSc _ _)

private lemma extendUninormStep_neut {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    {U : Set.Iic b → Set.Iic b → Set.Iic b}
    {S : Set.Icc b c → Set.Icc b c → Set.Icc b c}
    (hUn : ∀ u : Set.Iic b, U ⟨e, Set.mem_Iic.mpr heb⟩ u = u)
    (x : Set.Iic c) :
    extendUninormStep e b c heb hbc U S ⟨e, Set.mem_Iic.mpr (heb.trans hbc)⟩ x = x := by
  classical
  ext
  simp only [extendUninormStep_eq_four_branch]
  by_cases hxb : x.1 ≤ b
  · rw [dite_eq_left ⟨heb, hxb⟩]
    exact congrArg Subtype.val (hUn ⟨x.1, Set.mem_Iic.mpr hxb⟩)
  · have h1 : ¬ (e ≤ b ∧ x.1 ≤ b) := fun ⟨_, hx⟩ ↦ hxb hx
    have h2 : ¬ (¬ e ≤ b ∧ x.1 ≤ e) := fun ⟨hne, _⟩ ↦ hne heb
    rw [dite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨le_rfl, hxb⟩]

private lemma extendUninormStep_mono_left {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    {U : Set.Iic b → Set.Iic b → Set.Iic b}
    {S : Set.Icc b c → Set.Icc b c → Set.Icc b c}
    (hU : IsUninorm ⟨e, Set.mem_Iic.mpr heb⟩ U)
    (hS : let : Fact (b ≤ c) := ⟨hbc⟩; IsLatticeTConorm S)
    {x₁ x₂ : Set.Iic c} (hx : x₁ ≤ x₂) (z : Set.Iic c) :
    extendUninormStep e b c heb hbc U S x₁ z ≤ extendUninormStep e b c heb hbc U S x₂ z := by
  classical
  let : Fact (b ≤ c) := ⟨hbc⟩
  let sub : ∀ {u : Set.Iic c}, u.1 ≤ b → Set.Iic b := fun {u} hu ↦ ⟨u.1, Set.mem_Iic.mpr hu⟩
  let lift : Set.Iic c → Set.Icc b c :=
    fun u ↦ ⟨u.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp u.2) hbc⟩⟩
  change (extendUninormStep e b c heb hbc U S x₁ z).1 ≤
    (extendUninormStep e b c heb hbc U S x₂ z).1
  simp only [extendUninormStep_eq_four_branch]
  have hx' : x₁.1 ≤ x₂.1 := hx
  by_cases hx2b : x₂.1 ≤ b
  · have hx1b : x₁.1 ≤ b := hx'.trans hx2b
    by_cases hzb : z.1 ≤ b
    · rw [dite_eq_left ⟨hx1b, hzb⟩, dite_eq_left ⟨hx2b, hzb⟩]
      exact hU.mono (Subtype.mk_le_mk.mpr hx') le_rfl
    · have h1z : ¬ (x₁.1 ≤ b ∧ z.1 ≤ b) := fun ⟨_, hz⟩ ↦ hzb hz
      have h2z : ¬ (x₂.1 ≤ b ∧ z.1 ≤ b) := fun ⟨_, hz⟩ ↦ hzb hz
      have h1a : ¬ (¬ x₁.1 ≤ b ∧ z.1 ≤ e) := fun ⟨hx1, _⟩ ↦ hx1 hx1b
      have h2a : ¬ (¬ x₂.1 ≤ b ∧ z.1 ≤ e) := fun ⟨hx2, _⟩ ↦ hx2 hx2b
      rw [dite_eq_right h1z, dite_eq_right h2z, ite_eq_right h1a, ite_eq_right h2a]
      by_cases hx2e : x₂.1 ≤ e
      · have hx1e : x₁.1 ≤ e := hx'.trans hx2e
        rw [ite_eq_left ⟨hx1e, hzb⟩, ite_eq_left ⟨hx2e, hzb⟩]
      · have h2b : ¬ (x₂.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨hx2, _⟩ ↦ hx2e hx2
        rw [ite_eq_right h2b]
        have hSval : (S (lift x₂) (lift z)).1 = z.1 ⊔ b := by
          have hbot : lift x₂ = ⊥ := Subtype.ext (sup_eq_right.mpr hx2b); rw [hbot, hS.bot_left]
        rw [hSval]
        by_cases hx1e : x₁.1 ≤ e
        · rw [ite_eq_left ⟨hx1e, hzb⟩]; exact le_sup_left
        · have h1b : ¬ (x₁.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨hx1, _⟩ ↦ hx1e hx1
          rw [ite_eq_right h1b]
          have hbot : (⟨x₁.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right,
              sup_le (Set.mem_Iic.mp x₁.2) hbc⟩⟩ : Set.Icc b c) = ⊥ :=
            Subtype.ext (sup_eq_right.mpr hx1b)
          rw [hbot, hS.bot_left]
  · by_cases hx1b : x₁.1 ≤ b
    · by_cases hzb : z.1 ≤ b
      · have h2z : ¬ (x₂.1 ≤ b ∧ z.1 ≤ b) := fun ⟨hx2, _⟩ ↦ hx2b hx2
        rw [dite_eq_left ⟨hx1b, hzb⟩, dite_eq_right h2z]
        by_cases hze : z.1 ≤ e
        · rw [ite_eq_left ⟨hx2b, hze⟩]
          have hle : (U (sub hx1b) (sub hzb)).1 ≤ (U (sub hx1b) ⟨e, Set.mem_Iic.mpr heb⟩).1 :=
            hU.mono le_rfl (Subtype.mk_le_mk.mpr hze)
          rw [hU.comm (sub hx1b) ⟨e, Set.mem_Iic.mpr heb⟩, hU.neut_left] at hle
          exact hle.trans hx'
        · have h2a : ¬ (¬ x₂.1 ≤ b ∧ z.1 ≤ e) := fun ⟨_, hz⟩ ↦ hze hz
          have h2b : ¬ (x₂.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨_, hz⟩ ↦ hz hzb
          rw [ite_eq_right h2a, ite_eq_right h2b]
          have hle_b : (U (sub hx1b) (sub hzb)).1 ≤ b := Set.mem_Iic.mp (U (sub hx1b) (sub hzb)).2
          have hSge : x₂.1 ⊔ b ≤ (S (lift x₂) (lift z)).1 := hS.left_le (lift x₂) (lift z)
          exact hle_b.trans (le_sup_right.trans hSge)
      · have h1z : ¬ (x₁.1 ≤ b ∧ z.1 ≤ b) := fun ⟨_, hz⟩ ↦ hzb hz
        have h2z : ¬ (x₂.1 ≤ b ∧ z.1 ≤ b) := fun ⟨_, hz⟩ ↦ hzb hz
        have h1a : ¬ (¬ x₁.1 ≤ b ∧ z.1 ≤ e) := fun ⟨hx1, _⟩ ↦ hx1 hx1b
        have h2a : ¬ (¬ x₂.1 ≤ b ∧ z.1 ≤ e) := fun ⟨_, hze⟩ ↦ hzb (hze.trans heb)
        have h2b : ¬ (x₂.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨hx2, _⟩ ↦ hx2b (hx2.trans heb)
        rw [dite_eq_right h1z, dite_eq_right h2z, ite_eq_right h1a,
          ite_eq_right h2a, ite_eq_right h2b]
        have hSge : z.1 ⊔ b ≤ (S (lift x₂) (lift z)).1 := hS.right_le (lift x₂) (lift z)
        by_cases hx1e : x₁.1 ≤ e
        · rw [ite_eq_left ⟨hx1e, hzb⟩]; exact le_sup_left.trans hSge
        · have h1b : ¬ (x₁.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨hx1, _⟩ ↦ hx1e hx1
          rw [ite_eq_right h1b]
          have hbot : (⟨x₁.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right,
              sup_le (Set.mem_Iic.mp x₁.2) hbc⟩⟩ : Set.Icc b c) = ⊥ :=
            Subtype.ext (sup_eq_right.mpr hx1b)
          rw [hbot, hS.bot_left]; exact hSge
    · have h1z : ¬ (x₁.1 ≤ b ∧ z.1 ≤ b) := fun ⟨hx1, _⟩ ↦ hx1b hx1
      have h2z : ¬ (x₂.1 ≤ b ∧ z.1 ≤ b) := fun ⟨hx2, _⟩ ↦ hx2b hx2
      rw [dite_eq_right h1z, dite_eq_right h2z]
      by_cases hze : z.1 ≤ e
      · rw [ite_eq_left ⟨hx1b, hze⟩, ite_eq_left ⟨hx2b, hze⟩]
        exact hx'
      · have h1a : ¬ (¬ x₁.1 ≤ b ∧ z.1 ≤ e) := fun ⟨_, hz⟩ ↦ hze hz
        have h1b : ¬ (x₁.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨hx1, _⟩ ↦ hx1b (hx1.trans heb)
        have h2a : ¬ (¬ x₂.1 ≤ b ∧ z.1 ≤ e) := fun ⟨_, hz⟩ ↦ hze hz
        have h2b : ¬ (x₂.1 ≤ e ∧ ¬ z.1 ≤ b) := fun ⟨hx2, _⟩ ↦ hx2b (hx2.trans heb)
        rw [ite_eq_right h1a, ite_eq_right h1b, ite_eq_right h2a, ite_eq_right h2b]
        exact hS.mono (Subtype.mk_le_mk.mpr (sup_le_sup_right hx' b)) le_rfl

private lemma extendUninormStep_assoc {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    {U : Set.Iic b → Set.Iic b → Set.Iic b}
    {S : Set.Icc b c → Set.Icc b c → Set.Icc b c}
    (hU : IsUninorm ⟨e, Set.mem_Iic.mpr heb⟩ U)
    (hinv : ∀ u v : Set.Iic b, (U u v).1 ≤ e ↔ u.1 ≤ e ∧ v.1 ≤ e)
    (hS : let : Fact (b ≤ c) := ⟨hbc⟩; IsLatticeTConorm S) :
    ∀ x y z : Set.Iic c,
      extendUninormStep e b c heb hbc U S (extendUninormStep e b c heb hbc U S x y) z =
        extendUninormStep e b c heb hbc U S x (extendUninormStep e b c heb hbc U S y z) := by
  classical
  let : Fact (b ≤ c) := ⟨hbc⟩
  let sub : ∀ {u : Set.Iic c}, u.1 ≤ b → Set.Iic b := fun {u} hu ↦ ⟨u.1, Set.mem_Iic.mpr hu⟩
  let lift : Set.Iic c → Set.Icc b c :=
    fun u ↦ ⟨u.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp u.2) hbc⟩⟩
  let H := extendUninormStep e b c heb hbc U S
  have hcomm : ∀ u v : Set.Iic c, H u v = H v u :=
    extendUninormStep_comm heb hbc hU.comm hS.comm
  have hsub_val : ∀ {u v : Set.Iic c}, (hu : u.1 ≤ b) → (hv : v.1 ≤ b) →
      (H u v).1 = (U (sub hu) (sub hv)).1 := by
    intro u v hu hv
    simp only [H, extendUninormStep_eq_four_branch]; exact dite_eq_left ⟨hu, hv⟩
  have h00 : ∀ {u v : Set.Iic c}, u.1 ≤ b → v.1 ≤ b → (H u v).1 ≤ b :=
    fun hu hv ↦ (hsub_val hu hv) ▸ Set.mem_Iic.mp (U (sub hu) (sub hv)).2
  have h11 : ∀ {u v : Set.Iic c}, ¬ u.1 ≤ b → ¬ v.1 ≤ b →
      (H u v).1 = (S (lift u) (lift v)).1 ∧ ¬ (H u v).1 ≤ b := by
    intro u v hu hv
    have hev : (H u v).1 = (S (lift u) (lift v)).1 := by
      simp only [H, extendUninormStep_eq_four_branch]
      have hn1 : ¬ (u.1 ≤ b ∧ v.1 ≤ b) := fun ⟨hu', _⟩ ↦ hu hu'
      have hn2 : ¬ (¬ u.1 ≤ b ∧ v.1 ≤ e) := fun ⟨_, hve⟩ ↦ hv (hve.trans heb)
      have hn3 : ¬ (u.1 ≤ e ∧ ¬ v.1 ≤ b) := fun ⟨hue, _⟩ ↦ hu (hue.trans heb)
      rw [dite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3]
    refine ⟨hev, fun hle ↦ hu ?_⟩
    have hge : u.1 ⊔ b ≤ (H u v).1 := by rw [hev]; exact hS.left_le (lift u) (lift v)
    exact le_sup_left.trans (hge.trans hle)
  have h01_le : ∀ {u v : Set.Iic c}, u.1 ≤ e → ¬ v.1 ≤ b → H u v = v := by
    intro u v hu hv; ext
    simp only [H, extendUninormStep_eq_four_branch]
    have hn1 : ¬ (u.1 ≤ b ∧ v.1 ≤ b) := fun ⟨_, hv'⟩ ↦ hv hv'
    have hn2 : ¬ (¬ u.1 ≤ b ∧ v.1 ≤ e) := fun ⟨_, hve⟩ ↦ hv (hve.trans heb)
    rw [dite_eq_right hn1, ite_eq_right hn2, ite_eq_left ⟨hu, hv⟩]
  have h01_gt : ∀ {u v : Set.Iic c}, u.1 ≤ b → ¬ u.1 ≤ e → ¬ v.1 ≤ b →
      (H u v).1 = v.1 ⊔ b ∧ ¬ (H u v).1 ≤ b := by
    intro u v hub hue hv
    have hev : (H u v).1 = v.1 ⊔ b := by
      simp only [H, extendUninormStep_eq_four_branch]
      have hn1 : ¬ (u.1 ≤ b ∧ v.1 ≤ b) := fun ⟨_, hv'⟩ ↦ hv hv'
      have hn2 : ¬ (¬ u.1 ≤ b ∧ v.1 ≤ e) := fun ⟨_, hve⟩ ↦ hv (hve.trans heb)
      have hn3 : ¬ (u.1 ≤ e ∧ ¬ v.1 ≤ b) := fun ⟨hue', _⟩ ↦ hue hue'
      rw [dite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3]
      have hbot : (⟨u.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right,
          sup_le (Set.mem_Iic.mp u.2) hbc⟩⟩ : Set.Icc b c) = ⊥ :=
        Subtype.ext (sup_eq_right.mpr hub)
      rw [hbot, hS.bot_left]
    exact ⟨hev, fun hle ↦ hv (le_sup_left.trans (hev ▸ hle))⟩
  let A : Bool → Set (Set.Iic c) := fun i ↦ if i then {x | ¬ x.1 ≤ b} else {x | x.1 ≤ b}
  have hmem : ∀ w : Set.Iic c, w ∈ ⋃ i, A i := fun w ↦ by
    by_cases hwb : w.1 ≤ b
    · exact Set.mem_iUnion.mpr ⟨false, hwb⟩
    · exact Set.mem_iUnion.mpr ⟨true, hwb⟩
  have h000 : IsAltAssoc H (A false) (A false) (A false) := fun x hx y hy z hz ↦ by
    have hx' : x.1 ≤ b := hx; have hy' : y.1 ≤ b := hy; have hz' : z.1 ≤ b := hz
    have hxy := h00 hx' hy'; have hyz := h00 hy' hz'; have hxz := h00 hx' hz'
    have hsub_eq : ∀ {u v : Set.Iic c} (hu : u.1 ≤ b) (hv : v.1 ≤ b),
        sub (h00 hu hv) = U (sub hu) (sub hv) := fun hu hv ↦ Subtype.ext (hsub_val hu hv)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hsub_val hx' hyz, hsub_val hxy hz', hsub_eq hy' hz', hsub_eq hx' hy']
      exact congrArg Subtype.val (hU.assoc (sub hx') (sub hy') (sub hz')).symm
    · rw [hsub_val hxy hz', hsub_val hy' hxz, hsub_eq hx' hy', hsub_eq hx' hz']
      calc
        (U (U (sub hx') (sub hy')) (sub hz')).1
            = (U (sub hx') (U (sub hy') (sub hz'))).1 :=
              congrArg Subtype.val (hU.assoc (sub hx') (sub hy') (sub hz'))
        _ = (U (sub hx') (U (sub hz') (sub hy'))).1 := by rw [hU.comm (sub hy') (sub hz')]
        _ = (U (U (sub hx') (sub hz')) (sub hy')).1 :=
              congrArg Subtype.val (hU.assoc (sub hx') (sub hz') (sub hy')).symm
        _ = (U (sub hy') (U (sub hx') (sub hz'))).1 := by rw [hU.comm]
  have h111 : IsAltAssoc H (A true) (A true) (A true) := fun x hx y hy z hz ↦ by
    have hx' : ¬ x.1 ≤ b := hx; have hy' : ¬ y.1 ≤ b := hy; have hz' : ¬ z.1 ≤ b := hz
    obtain ⟨hyz_eq, hyz_nb⟩ := h11 hy' hz'; obtain ⟨hxy_eq, hxy_nb⟩ := h11 hx' hy'
    obtain ⟨hxz_eq, hxz_nb⟩ := h11 hx' hz'
    have hsup_eq : ∀ {w : Set.Iic c} {u v : Set.Icc b c}, w.1 = (S u v).1 → lift w = S u v := by
      intro w u v hw; ext; dsimp only [lift]
      rw [hw, sup_eq_left.mpr (Set.mem_Icc.mp (S u v).2).1]
    have hx_yz := (h11 hx' hyz_nb).1; have hxy_z := (h11 hxy_nb hz').1
    have hy_xz := (h11 hy' hxz_nb).1
    rw [hsup_eq hyz_eq] at hx_yz; rw [hsup_eq hxy_eq] at hxy_z; rw [hsup_eq hxz_eq] at hy_xz
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hx_yz, hxy_z, hS.assoc]
    · rw [hxy_z, hy_xz, hS.assoc, hS.comm (lift y), ← hS.assoc, hS.comm _ (lift y)]
  refine fun x y z ↦ associative_of_isAltAssoc_blocks hcomm A ?_ ?_ ?_ ?_
    x (hmem x) y (hmem y) z (hmem z)
  · intro i j k hij hjk; exfalso; revert hij hjk; cases i <;> cases j <;> cases k <;> decide
  · intro i j hij x hx y hy z hz
    have hi : i = false := by revert hij; cases i <;> cases j <;> decide
    have hj : j = true := by revert hij; cases i <;> cases j <;> decide
    subst hi hj
    have hx' : x.1 ≤ b := hx; have hy' : y.1 ≤ b := hy; have hz' : ¬ z.1 ≤ b := hz
    have hxy_val : (H x y).1 = (U (sub hx') (sub hy')).1 := hsub_val hx' hy'
    have hxy_b : (H x y).1 ≤ b := h00 hx' hy'
    by_cases hxe : x.1 ≤ e
    · by_cases hye : y.1 ≤ e
      · have hxye : (H x y).1 ≤ e := hxy_val ▸ (hinv _ _).mpr ⟨hxe, hye⟩
        simp [h01_le hye hz', h01_le hxe hz', h01_le hxye hz']
      · have hxye : ¬ (H x y).1 ≤ e := fun h ↦ hye ((hinv _ _).mp (hxy_val ▸ h)).2
        obtain ⟨hyz_eq, hyz_nb⟩ := h01_gt hy' hye hz'
        obtain ⟨hxyz_eq, _⟩ := h01_gt hxy_b hxye hz'
        have hx_yz := congrArg Subtype.val (h01_le hxe hyz_nb)
        refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
        · rw [hx_yz, hyz_eq, hxyz_eq]
        · rw [h01_le hxe hz', hxyz_eq, hyz_eq]
    · by_cases hye : y.1 ≤ e
      · have hxye : ¬ (H x y).1 ≤ e := fun h ↦ hxe ((hinv _ _).mp (hxy_val ▸ h)).1
        obtain ⟨hxz_eq, hxz_nb⟩ := h01_gt hx' hxe hz'
        obtain ⟨hxyz_eq, _⟩ := h01_gt hxy_b hxye hz'
        have hy_xz := congrArg Subtype.val (h01_le hye hxz_nb)
        refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
        · rw [h01_le hye hz', hxz_eq, hxyz_eq]
        · rw [hxyz_eq, hy_xz, hxz_eq]
      · have hxye : ¬ (H x y).1 ≤ e := fun h ↦ hxe ((hinv _ _).mp (hxy_val ▸ h)).1
        obtain ⟨hyz_eq, hyz_nb⟩ := h01_gt hy' hye hz'
        obtain ⟨hxz_eq, hxz_nb⟩ := h01_gt hx' hxe hz'
        obtain ⟨hx_yz, _⟩ := h01_gt hx' hxe hyz_nb; obtain ⟨hxyz_eq, _⟩ := h01_gt hxy_b hxye hz'
        obtain ⟨hy_xz, _⟩ := h01_gt hy' hye hxz_nb; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
        · rw [hx_yz, hyz_eq, hxyz_eq, sup_assoc, sup_idem]
        · rw [hxyz_eq, hy_xz, hxz_eq, sup_assoc, sup_idem]
  · intro i j hij x hx y hy z hz
    have hi : i = false := by revert hij; cases i <;> cases j <;> decide
    have hj : j = true := by revert hij; cases i <;> cases j <;> decide
    subst hi hj
    have hx' : x.1 ≤ b := hx; have hy' : ¬ y.1 ≤ b := hy; have hz' : ¬ z.1 ≤ b := hz
    obtain ⟨hyz_eq, hyz_nb⟩ := h11 hy' hz'
    by_cases hxe : x.1 ≤ e
    · simp [h01_le hxe hyz_nb, h01_le hxe hy', h01_le hxe hz']
    · obtain ⟨hxy_eq, hxy_nb⟩ := h01_gt hx' hxe hy'
      obtain ⟨hxz_eq, hxz_nb⟩ := h01_gt hx' hxe hz'; obtain ⟨hx_yz, _⟩ := h01_gt hx' hxe hyz_nb
      obtain ⟨hxy_z, _⟩ := h11 hxy_nb hz'; obtain ⟨hy_xz, _⟩ := h11 hy' hxz_nb
      have hsup_yb : lift (H x y) = lift y := by
        ext; dsimp only [lift]; rw [hxy_eq, sup_assoc, sup_idem]
      have hsup_zb : lift (H x z) = lift z := by
        ext; dsimp only [lift]; rw [hxz_eq, sup_assoc, sup_idem]
      rw [hyz_eq, sup_eq_left.mpr (Set.mem_Icc.mp (S (lift y) (lift z)).2).1] at hx_yz
      rw [hsup_yb] at hxy_z; rw [hsup_zb] at hy_xz; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hx_yz, hxy_z]
      · rw [hxy_z, hy_xz]
  · intro i
    cases i
    · exact h000
    · exact h111

/-- Single-step extension preserves the uninorm property (`th3.0(i)` inductive step). -/
theorem isUninorm_extendUninormStep {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    {U : Set.Iic b → Set.Iic b → Set.Iic b}
    {S : Set.Icc b c → Set.Icc b c → Set.Icc b c}
    (hU : IsUninorm ⟨e, Set.mem_Iic.mpr heb⟩ U)
    (hinv : ∀ u v : Set.Iic b, (U u v).1 ≤ e ↔ u.1 ≤ e ∧ v.1 ≤ e)
    (hS : let : Fact (b ≤ c) := ⟨hbc⟩; IsLatticeTConorm S) :
    IsUninorm ⟨e, Set.mem_Iic.mpr (heb.trans hbc)⟩ (extendUninormStep e b c heb hbc U S) := by
  let : Fact (b ≤ c) := ⟨hbc⟩
  refine ⟨extendUninormStep_assoc heb hbc hU hinv hS,
    extendUninormStep_comm heb hbc hU.comm hS.comm, ?_,
    extendUninormStep_neut heb hbc hU.neut_left⟩
  intro x₁ x₂ y₁ y₂ hx hy; exact (extendUninormStep_mono_left heb hbc hU hS hx y₁).trans
    (by rw [extendUninormStep_comm heb hbc hU.comm hS.comm x₂ y₁,
      extendUninormStep_comm heb hbc hU.comm hS.comm x₂ y₂]
        exact extendUninormStep_mono_left heb hbc hU hS hy x₂)

/-- Evaluation formula for `extendUninormStep` on the underlying lattice. -/
@[simp]
lemma extendUninormStep_apply {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    (U : Set.Iic b → Set.Iic b → Set.Iic b)
    (S : Set.Icc b c → Set.Icc b c → Set.Icc b c)
    (x y : Set.Iic c) :
    (extendUninormStep e b c heb hbc U S x y).1 = by
      classical exact
        if h1 : x.1 ≤ b ∧ y.1 ≤ b then
          (U ⟨x.1, Set.mem_Iic.mpr h1.1⟩ ⟨y.1, Set.mem_Iic.mpr h1.2⟩).1
        else if h2 : b < x.1 ∧ b < y.1 then
          (S ⟨x.1, Set.mem_Icc.mpr ⟨h2.1.le, Set.mem_Iic.mp x.2⟩⟩
            ⟨y.1, Set.mem_Icc.mpr ⟨h2.2.le, Set.mem_Iic.mp y.2⟩⟩).1
        else if (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
            (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) then
          (x ⊔ y).1
        else if x.1 ∈ incompBothInIic e b c ∧ y.1 ≤ e then
          x.1
        else if x.1 ≤ e ∧ y.1 ∈ incompBothInIic e b c then
          y.1
        else
          (S ⟨x.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp x.2) hbc⟩⟩
            ⟨y.1 ⊔ b, Set.mem_Icc.mpr ⟨le_sup_right, sup_le (Set.mem_Iic.mp y.2) hbc⟩⟩).1 := by
  unfold extendUninormStep
  classical
  split_ifs <;> rfl

/-- Dual single-step extension $U_{k+1}^T : [c', 1]^2 \to [c', 1]$ from Theorem `th3.0(ii)`
extending a uninorm $U$ on $[b', 1]$ (with neutral element $e \ge b'$) by a $t$-norm $T$ on
$[c', b']$ ($c' \le b'$). -/
noncomputable def extendUninormStepDual (e b' c' : L) (hc'b' : c' ≤ b') (_hb'e : b' ≤ e)
    (U : Set.Ici b' → Set.Ici b' → Set.Ici b')
    (T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b')
    (x y : Set.Ici c') : Set.Ici c' := by
  classical exact
    if h1 : b' ≤ x.1 ∧ b' ≤ y.1 then
      let u := U ⟨x.1, Set.mem_Ici.mpr h1.1⟩ ⟨y.1, Set.mem_Ici.mpr h1.2⟩
      ⟨u.1, Set.mem_Ici.mpr (hc'b'.trans (Set.mem_Ici.mp u.2))⟩
    else if h2 : x.1 < b' ∧ y.1 < b' then
      ⟨(T ⟨x.1, Set.mem_Icc.mpr ⟨Set.mem_Ici.mp x.2, h2.1.le⟩⟩
          ⟨y.1, Set.mem_Icc.mpr ⟨Set.mem_Ici.mp y.2, h2.2.le⟩⟩).1,
        Set.mem_Ici.mpr (Set.mem_Icc.mp
          (T ⟨x.1, Set.mem_Icc.mpr ⟨Set.mem_Ici.mp x.2, h2.1.le⟩⟩
            ⟨y.1, Set.mem_Icc.mpr ⟨Set.mem_Ici.mp y.2, h2.2.le⟩⟩).2).1⟩
    else if (e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
        (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1) then
      x ⊓ y
    else if x.1 ∈ incompBothInIci e b' c' ∧ e ≤ y.1 then
      x
    else if e ≤ x.1 ∧ y.1 ∈ incompBothInIci e b' c' then
      y
    else
      ⟨(T ⟨x.1 ⊓ b', Set.mem_Icc.mpr ⟨le_inf (Set.mem_Ici.mp x.2) hc'b', inf_le_right⟩⟩
          ⟨y.1 ⊓ b', Set.mem_Icc.mpr ⟨le_inf (Set.mem_Ici.mp y.2) hc'b', inf_le_right⟩⟩).1,
        Set.mem_Ici.mpr (Set.mem_Icc.mp
          (T ⟨x.1 ⊓ b', Set.mem_Icc.mpr ⟨le_inf (Set.mem_Ici.mp x.2) hc'b', inf_le_right⟩⟩
            ⟨y.1 ⊓ b', Set.mem_Icc.mpr ⟨le_inf (Set.mem_Ici.mp y.2) hc'b', inf_le_right⟩⟩).2).1⟩

private def dualIciToIic {c' : L} (x : Set.Ici c') : Set.Iic (OrderDual.toDual c') :=
  ⟨OrderDual.toDual x.1, Set.mem_Iic.mpr (OrderDual.toDual_le_toDual.mpr (Set.mem_Ici.mp x.2))⟩

private def dualIicToIci {c' : L} (x : Set.Iic (OrderDual.toDual c')) : Set.Ici c' :=
  ⟨OrderDual.ofDual x.1, Set.mem_Ici.mpr (OrderDual.toDual_le_toDual.mp (Set.mem_Iic.mp x.2))⟩

private def dualStepConorm {c' b' : L} (T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b')
    (u v : Set.Icc (OrderDual.toDual b') (OrderDual.toDual c')) :
    Set.Icc (OrderDual.toDual b') (OrderDual.toDual c') :=
  let res := T ⟨OrderDual.ofDual u.1,
      Set.mem_Icc.mpr ⟨OrderDual.toDual_le_toDual.mp (Set.mem_Icc.mp u.2).2,
        OrderDual.toDual_le_toDual.mp (Set.mem_Icc.mp u.2).1⟩⟩
    ⟨OrderDual.ofDual v.1,
      Set.mem_Icc.mpr ⟨OrderDual.toDual_le_toDual.mp (Set.mem_Icc.mp v.2).2,
        OrderDual.toDual_le_toDual.mp (Set.mem_Icc.mp v.2).1⟩⟩
  ⟨OrderDual.toDual res.1,
    Set.mem_Icc.mpr ⟨OrderDual.toDual_le_toDual.mpr (Set.mem_Icc.mp res.2).2,
      OrderDual.toDual_le_toDual.mpr (Set.mem_Icc.mp res.2).1⟩⟩

private lemma isLatticeTConorm_dualStepConorm {c' b' : L} (hc'b' : c' ≤ b')
    {T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b'}
    (hT : let : Fact (c' ≤ b') := ⟨hc'b'⟩; IsLatticeTNorm T) :
    let : Fact (OrderDual.toDual b' ≤ OrderDual.toDual c') :=
      ⟨OrderDual.toDual_le_toDual.mpr hc'b'⟩
    IsLatticeTConorm (dualStepConorm T) := by
  let : Fact (c' ≤ b') := ⟨hc'b'⟩
  let : Fact (OrderDual.toDual b' ≤ OrderDual.toDual c') :=
    ⟨OrderDual.toDual_le_toDual.mpr hc'b'⟩
  refine ⟨fun u v w ↦ ?_, fun u v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, fun u ↦ ?_⟩
  · ext
    change OrderDual.toDual (T _ _).1 = OrderDual.toDual (T _ _).1
    exact congrArg OrderDual.toDual (congrArg Subtype.val (hT.assoc _ _ _))
  · ext
    change OrderDual.toDual (T _ _).1 = OrderDual.toDual (T _ _).1
    exact congrArg OrderDual.toDual (congrArg Subtype.val (hT.comm _ _))
  · change OrderDual.toDual (T _ _).1 ≤ OrderDual.toDual (T _ _).1
    exact hT.mono (Subtype.mk_le_mk.mpr hu) (Subtype.mk_le_mk.mpr hv)
  · ext
    have htop : (⟨OrderDual.ofDual (⊥ : Set.Icc (OrderDual.toDual b') (OrderDual.toDual c')).1,
        Set.mem_Icc.mpr ⟨(⊥ : Set.Icc (OrderDual.toDual b') (OrderDual.toDual c')).2.2,
          (⊥ : Set.Icc (OrderDual.toDual b') (OrderDual.toDual c')).2.1⟩⟩ : Set.Icc c' b') = ⊤ :=
      Subtype.ext rfl
    change OrderDual.toDual (T _ _).1 = u.1
    rw [htop, hT.top_left]; rfl

private lemma extendUninormStepDual_toDual {e b' c' : L} (hc'b' : c' ≤ b') (hb'e : b' ≤ e)
    (U : Set.Ici b' → Set.Ici b' → Set.Ici b')
    (T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b')
    (x y : Set.Ici c') :
    OrderDual.toDual (extendUninormStepDual e b' c' hc'b' hb'e U T x y).1 =
      (extendUninormStep (L := Lᵒᵈ) (OrderDual.toDual e) (OrderDual.toDual b')
        (OrderDual.toDual c') (OrderDual.toDual_le_toDual.mpr hb'e)
        (OrderDual.toDual_le_toDual.mpr hc'b')
        (fun u v ↦ dualIciToIic (U (dualIicToIci u) (dualIicToIci v)))
        (dualStepConorm T) (dualIciToIic x) (dualIciToIic y)).1 := by
  classical
  have h_ico : ∀ w : Set.Ici c', w.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ↔
      OrderDual.toDual w.1 ∈ incompAboveInIic (OrderDual.toDual e) (OrderDual.toDual b')
        (OrderDual.toDual c') ∪ Set.Ioc (OrderDual.toDual b') (OrderDual.toDual c') := fun w ↦ by
    simp only [Set.mem_union, mem_incompBelowInIci_iff, mem_incompAboveInIic_iff,
      Set.mem_Ico, Set.mem_Ioc, mem_incompSet_toDual_iff, OrderDual.toDual_le_toDual,
      OrderDual.toDual_lt_toDual]
    tauto
  have h_both : ∀ w : Set.Ici c', w.1 ∈ incompBothInIci e b' c' ↔
      OrderDual.toDual w.1 ∈ incompBothInIic (OrderDual.toDual e) (OrderDual.toDual b')
        (OrderDual.toDual c') := fun w ↦ by
    simp only [mem_incompBothInIci_iff, mem_incompBothInIic_iff, mem_incompSet_toDual_iff,
      OrderDual.toDual_le_toDual]
  dsimp only [extendUninormStepDual, extendUninormStep, dualIciToIic, dualIicToIci, dualStepConorm]
  by_cases h1 : b' ≤ x.1 ∧ b' ≤ y.1
  · have h1' : OrderDual.toDual x.1 ≤ OrderDual.toDual b' ∧
        OrderDual.toDual y.1 ≤ OrderDual.toDual b' :=
      ⟨OrderDual.toDual_le_toDual.mpr h1.1, OrderDual.toDual_le_toDual.mpr h1.2⟩
    rw [dite_eq_left h1, dite_eq_left h1']; rfl
  · have h1' : ¬ (OrderDual.toDual x.1 ≤ OrderDual.toDual b' ∧
        OrderDual.toDual y.1 ≤ OrderDual.toDual b') :=
      fun ⟨hx, hy⟩ ↦ h1 ⟨OrderDual.toDual_le_toDual.mp hx, OrderDual.toDual_le_toDual.mp hy⟩
    rw [dite_eq_right h1, dite_eq_right h1']
    by_cases h2 : x.1 < b' ∧ y.1 < b'
    · have h2' : OrderDual.toDual b' < OrderDual.toDual x.1 ∧
          OrderDual.toDual b' < OrderDual.toDual y.1 :=
        ⟨OrderDual.toDual_lt_toDual.mpr h2.1, OrderDual.toDual_lt_toDual.mpr h2.2⟩
      rw [dite_eq_left h2, dite_eq_left h2']; rfl
    · have h2' : ¬ (OrderDual.toDual b' < OrderDual.toDual x.1 ∧
          OrderDual.toDual b' < OrderDual.toDual y.1) :=
        fun ⟨hx, hy⟩ ↦ h2 ⟨OrderDual.toDual_lt_toDual.mp hx, OrderDual.toDual_lt_toDual.mp hy⟩
      rw [dite_eq_right h2, dite_eq_right h2']
      have h3_iff : ((e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
          (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1)) ↔
          ((OrderDual.toDual x.1 ≤ OrderDual.toDual e ∧
            OrderDual.toDual y.1 ∈ incompAboveInIic (OrderDual.toDual e) (OrderDual.toDual b')
              (OrderDual.toDual c') ∪ Set.Ioc (OrderDual.toDual b') (OrderDual.toDual c')) ∨
          (OrderDual.toDual x.1 ∈ incompAboveInIic (OrderDual.toDual e) (OrderDual.toDual b')
            (OrderDual.toDual c') ∪ Set.Ioc (OrderDual.toDual b') (OrderDual.toDual c') ∧
            OrderDual.toDual y.1 ≤ OrderDual.toDual e)) :=
        or_congr (and_congr OrderDual.toDual_le_toDual.symm (h_ico y))
          (and_congr (h_ico x) OrderDual.toDual_le_toDual.symm)
      by_cases h3 : (e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
          (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1)
      · rw [ite_eq_left h3, ite_eq_left (h3_iff.mp h3)]; rfl
      · rw [ite_eq_right h3, ite_eq_right (mt h3_iff.mpr h3)]
        have h4_iff : (x.1 ∈ incompBothInIci e b' c' ∧ e ≤ y.1) ↔
            (OrderDual.toDual x.1 ∈ incompBothInIic (OrderDual.toDual e) (OrderDual.toDual b')
              (OrderDual.toDual c') ∧ OrderDual.toDual y.1 ≤ OrderDual.toDual e) :=
          and_congr (h_both x) OrderDual.toDual_le_toDual.symm
        by_cases h4 : x.1 ∈ incompBothInIci e b' c' ∧ e ≤ y.1
        · rw [ite_eq_left h4, ite_eq_left (h4_iff.mp h4)]
        · rw [ite_eq_right h4, ite_eq_right (mt h4_iff.mpr h4)]
          have h5_iff : (e ≤ x.1 ∧ y.1 ∈ incompBothInIci e b' c') ↔
              (OrderDual.toDual x.1 ≤ OrderDual.toDual e ∧
                OrderDual.toDual y.1 ∈ incompBothInIic (OrderDual.toDual e) (OrderDual.toDual b')
                  (OrderDual.toDual c')) :=
            and_congr OrderDual.toDual_le_toDual.symm (h_both y)
          by_cases h5 : e ≤ x.1 ∧ y.1 ∈ incompBothInIci e b' c'
          · rw [ite_eq_left h5, ite_eq_left (h5_iff.mp h5)]
          · rw [ite_eq_right h5, ite_eq_right (mt h5_iff.mpr h5)]; rfl

/-- Dual inductive invariant for `extendUninormStepDual`: `e ≤ U'(x, y) ↔ e ≤ x ∧ e ≤ y`. -/
lemma extendUninormStepDual_ge_e_iff {e b' c' : L} (hc'b' : c' ≤ b') (hb'e : b' ≤ e)
    {U : Set.Ici b' → Set.Ici b' → Set.Ici b'}
    {T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b'}
    (hinv : ∀ u v : Set.Ici b', e ≤ (U u v).1 ↔ e ≤ u.1 ∧ e ≤ v.1)
    (hT : let : Fact (c' ≤ b') := ⟨hc'b'⟩; IsLatticeTNorm T)
    (x y : Set.Ici c') :
    e ≤ (extendUninormStepDual e b' c' hc'b' hb'e U T x y).1 ↔ e ≤ x.1 ∧ e ≤ y.1 := by
  have heq := extendUninormStepDual_toDual hc'b' hb'e U T x y
  have h1 : e ≤ (extendUninormStepDual e b' c' hc'b' hb'e U T x y).1 ↔
      OrderDual.toDual (extendUninormStepDual e b' c' hc'b' hb'e U T x y).1 ≤
        OrderDual.toDual e := Iff.rfl
  rw [h1, heq]; exact extendUninormStep_le_e_iff (L := Lᵒᵈ) (e := OrderDual.toDual e)
    (b := OrderDual.toDual b') (c := OrderDual.toDual c')
    (OrderDual.toDual_le_toDual.mpr hb'e) (OrderDual.toDual_le_toDual.mpr hc'b')
    (fun u v ↦ hinv (dualIicToIci u) (dualIicToIci v))
    (isLatticeTConorm_dualStepConorm hc'b' hT) (dualIciToIic x) (dualIciToIic y)

/-- Dual single-step extension preserves the uninorm property (`th3.0(ii)` inductive step). -/
theorem isUninorm_extendUninormStepDual {e b' c' : L} (hc'b' : c' ≤ b') (hb'e : b' ≤ e)
    {U : Set.Ici b' → Set.Ici b' → Set.Ici b'}
    {T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b'}
    (hU : IsUninorm ⟨e, hb'e⟩ U)
    (hinv : ∀ u v : Set.Ici b', e ≤ (U u v).1 ↔ e ≤ u.1 ∧ e ≤ v.1)
    (hT : let : Fact (c' ≤ b') := ⟨hc'b'⟩; IsLatticeTNorm T) :
    IsUninorm ⟨e, hc'b'.trans hb'e⟩ (extendUninormStepDual e b' c' hc'b' hb'e U T) := by
  let U_dual : Set.Iic (OrderDual.toDual b') → Set.Iic (OrderDual.toDual b') →
      Set.Iic (OrderDual.toDual b') :=
    fun u v ↦ dualIciToIic (U (dualIicToIci u) (dualIicToIci v))
  have hU_dual : IsUninorm ⟨OrderDual.toDual e, OrderDual.toDual_le_toDual.mpr hb'e⟩ U_dual := by
    refine ⟨fun u v w ↦ Subtype.ext ?_, fun u v ↦ Subtype.ext ?_,
      fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, fun u ↦ Subtype.ext ?_⟩
    · exact congrArg (OrderDual.toDual ∘ Subtype.val)
        (hU.assoc (dualIicToIci u) (dualIicToIci v) (dualIicToIci w))
    · exact congrArg (OrderDual.toDual ∘ Subtype.val)
        (hU.comm (dualIicToIci u) (dualIicToIci v))
    · exact hU.mono (Subtype.mk_le_mk.mpr hu) (Subtype.mk_le_mk.mpr hv)
    · exact congrArg (OrderDual.toDual ∘ Subtype.val) (hU.neut_left (dualIicToIci u))
  have hstep := isUninorm_extendUninormStep (L := Lᵒᵈ) (e := OrderDual.toDual e)
    (b := OrderDual.toDual b') (c := OrderDual.toDual c')
    (OrderDual.toDual_le_toDual.mpr hb'e) (OrderDual.toDual_le_toDual.mpr hc'b') hU_dual
    (fun u v ↦ hinv (dualIicToIci u) (dualIicToIci v))
    (isLatticeTConorm_dualStepConorm hc'b' hT)
  have heq := extendUninormStepDual_toDual hc'b' hb'e U T
  have h_dual : ∀ u v, dualIciToIic (extendUninormStepDual e b' c' hc'b' hb'e U T u v) =
      extendUninormStep (L := Lᵒᵈ) (OrderDual.toDual e) (OrderDual.toDual b')
        (OrderDual.toDual c') (OrderDual.toDual_le_toDual.mpr hb'e)
        (OrderDual.toDual_le_toDual.mpr hc'b') U_dual (dualStepConorm T)
        (dualIciToIic u) (dualIciToIic v) := fun u v ↦ Subtype.ext (heq u v)
  refine ⟨fun x y z ↦ Subtype.ext (OrderDual.toDual.injective ?_),
    fun x y ↦ Subtype.ext (OrderDual.toDual.injective ?_),
    fun x₁ x₂ y₁ y₂ hx hy ↦ ?_, fun x ↦ Subtype.ext (OrderDual.toDual.injective ?_)⟩
  · rw [heq, heq, h_dual, h_dual]; exact congrArg Subtype.val (hstep.assoc _ _ _)
  · rw [heq, heq]; exact congrArg Subtype.val (hstep.comm _ _)
  · have hmono := hstep.mono (x₁ := dualIciToIic x₂) (x₂ := dualIciToIic x₁)
      (y₁ := dualIciToIic y₂) (y₂ := dualIciToIic y₁) hx hy
    change OrderDual.toDual (extendUninormStepDual e b' c' hc'b' hb'e U T x₂ y₂).1 ≤
      OrderDual.toDual (extendUninormStepDual e b' c' hc'b' hb'e U T x₁ y₁).1
    rw [heq, heq]; exact hmono
  · rw [heq]; exact congrArg Subtype.val (hstep.neut_left _)

/-- Evaluation formula for `extendUninormStepDual` on the underlying lattice. -/
@[simp]
lemma extendUninormStepDual_apply {e b' c' : L} (hc'b' : c' ≤ b') (hb'e : b' ≤ e)
    (U : Set.Ici b' → Set.Ici b' → Set.Ici b')
    (T : Set.Icc c' b' → Set.Icc c' b' → Set.Icc c' b')
    (x y : Set.Ici c') :
    (extendUninormStepDual e b' c' hc'b' hb'e U T x y).1 = by
      classical exact
        if h1 : b' ≤ x.1 ∧ b' ≤ y.1 then
          (U ⟨x.1, Set.mem_Ici.mpr h1.1⟩ ⟨y.1, Set.mem_Ici.mpr h1.2⟩).1
        else if h2 : x.1 < b' ∧ y.1 < b' then
          (T ⟨x.1, Set.mem_Icc.mpr ⟨Set.mem_Ici.mp x.2, h2.1.le⟩⟩
            ⟨y.1, Set.mem_Icc.mpr ⟨Set.mem_Ici.mp y.2, h2.2.le⟩⟩).1
        else if (e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
            (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1) then
          (x ⊓ y).1
        else if x.1 ∈ incompBothInIci e b' c' ∧ e ≤ y.1 then
          x.1
        else if e ≤ x.1 ∧ y.1 ∈ incompBothInIci e b' c' then
          y.1
        else
          (T ⟨x.1 ⊓ b', Set.mem_Icc.mpr ⟨le_inf (Set.mem_Ici.mp x.2) hc'b', inf_le_right⟩⟩
            ⟨y.1 ⊓ b', Set.mem_Icc.mpr ⟨le_inf (Set.mem_Ici.mp y.2) hc'b', inf_le_right⟩⟩).1 := by
  unfold extendUninormStepDual
  classical
  split_ifs <;> rfl

end SingleStepExtension

section IteratedOperators

variable {L : Type*} [Lattice L]

/-- Iterated uninorm $U_i^S : [0, a_i]^2 \to [0, a_i]$ from Theorem `th3.0(i)` along a chain
$a_0 \le a_1 \le \dots \le a_n$, starting from $U_1^S = T_e$ on $[0, a_1]$ and extending at each
step by a $t$-conorm $S_k$ on $[a_{k-1}, a_k]$. -/
noncomputable def iterUninormS {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩))
    (S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩)) :
    (i : ℕ) → (hi1 : 1 ≤ i) → (hin : i ≤ n) →
      Set.Iic (a ⟨i, by omega⟩) → Set.Iic (a ⟨i, by omega⟩) → Set.Iic (a ⟨i, by omega⟩)
  | 0, hi1, _ => absurd hi1 (by omega)
  | 1, _, _ => Te
  | k + 2, _, hin =>
    extendUninormStep (a ⟨1, by omega⟩) (a ⟨k + 1, by omega⟩) (a ⟨k + 2, by omega⟩)
      (ha (Fin.mk_le_mk.mpr (by omega))) (ha (Fin.mk_le_mk.mpr (by omega)))
      (iterUninormS hn a ha Te S (k + 1) (by omega) (by omega))
      (S (k + 2) (by omega) hin)

@[simp]
lemma iterUninormS_one {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩))
    (S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩))
    (hin : 1 ≤ n) :
    iterUninormS hn a ha Te S 1 le_rfl hin = Te := by
  unfold iterUninormS; rfl

@[simp]
lemma iterUninormS_succ {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩))
    (S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩))
    (k : ℕ) (hk : k + 2 ≤ n) :
    iterUninormS hn a ha Te S (k + 2) (by omega) hk =
      extendUninormStep (a ⟨1, by omega⟩) (a ⟨k + 1, by omega⟩) (a ⟨k + 2, by omega⟩)
        (ha (Fin.mk_le_mk.mpr (by omega))) (ha (Fin.mk_le_mk.mpr (by omega)))
        (iterUninormS hn a ha Te S (k + 1) (by omega) (by omega))
        (S (k + 2) (by omega) hk) := (rfl)

private lemma isUninorm_iterUninormS_aux {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    {Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩)}
    {S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩)}
    (hTe : IsLatticeTNorm Te)
    (hS : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n),
      let : Fact (a ⟨i - 1, by omega⟩ ≤ a ⟨i, by omega⟩) :=
        ⟨ha (Fin.mk_le_mk.mpr (by omega))⟩
      IsLatticeTConorm (S i hi2 hin)) :
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n),
      IsUninorm ⟨a ⟨1, by omega⟩, ha (Fin.mk_le_mk.mpr (by omega))⟩
        (iterUninormS hn a ha Te S i hi1 hin) ∧
      (∀ x y : Set.Iic (a ⟨i, by omega⟩),
        (iterUninormS hn a ha Te S i hi1 hin x y).1 ≤ a ⟨1, by omega⟩ ↔
          x.1 ≤ a ⟨1, by omega⟩ ∧ y.1 ≤ a ⟨1, by omega⟩)
  | 0, hi1, _ => absurd hi1 (by omega)
  | 1, _, _ =>
    ⟨⟨hTe.assoc, hTe.comm, fun _ _ _ _ hx hy ↦ hTe.mono hx hy, fun x ↦ hTe.top_left x⟩,
      fun x y ↦ ⟨fun _ ↦ ⟨x.2, y.2⟩, fun _ ↦ (Te x y).2⟩⟩
  | k + 2, _, hin => by
    obtain ⟨hU, hinv⟩ := isUninorm_iterUninormS_aux hn a ha hTe hS (k + 1) (by omega) (by omega)
    exact ⟨isUninorm_extendUninormStep _ _ hU hinv (hS (k + 2) (by omega) hin),
      extendUninormStep_le_e_iff _ _ hinv (hS (k + 2) (by omega) hin)⟩

/-- Monotone-chain form of Theorem `th3.0(i)`: `iterUninormS` is a uninorm on `[0, a_i]` with
neutral element `a_1` for every `1 ≤ i ≤ n`. -/
theorem isUninorm_iterUninormS_of_monotone {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    {Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩)}
    {S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩)}
    (hTe : IsLatticeTNorm Te)
    (hS : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n),
      let : Fact (a ⟨i - 1, by omega⟩ ≤ a ⟨i, by omega⟩) :=
        ⟨ha (Fin.mk_le_mk.mpr (by omega))⟩
      IsLatticeTConorm (S i hi2 hin))
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    IsUninorm ⟨a ⟨1, by omega⟩, ha (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormS hn a ha Te S i hi1 hin) :=
  (isUninorm_iterUninormS_aux hn a ha hTe hS i hi1 hin).1

/-- **Theorem `th3.0(i)`**: Let $0_L = a_0 < a_1 < \dots < a_n = 1_L$ be a finite chain in $L$,
$T_e$ a $t$-norm on $[0, a_1]$, and $S_i$ a $t$-conorm on $[a_{i-1}, a_i]$ for
$i \in \{2, \dots, n\}$. Then $U_i^S$ is a uninorm on $[0, a_i]$ with neutral element $a_1$
for each $i \in \{2, \dots, n\}$. -/
theorem isUninorm_iterUninormS [BoundedOrder L] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin (n + 1) → L) (_ha0 : a 0 = ⊥) (_han : a (Fin.last n) = ⊤) (ha : StrictMono a)
    {Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩)}
    {S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩)}
    (hTe : IsLatticeTNorm Te)
    (hS : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n),
      let : Fact (a ⟨i - 1, by omega⟩ ≤ a ⟨i, by omega⟩) :=
        ⟨ha.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      IsLatticeTConorm (S i hi2 hin))
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    IsUninorm ⟨a ⟨1, by omega⟩, ha.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormS (by omega) a ha.monotone Te S i (by omega) hin) :=
  isUninorm_iterUninormS_of_monotone (by omega) a ha.monotone hTe hS i (by omega) hin

/-- At $n = 2$ and $i = 2$ (with $a_0 = 0$, $a_1 = e$, $a_2 = 1$), $U_2^S$ coincides with the
disjunctive uninorm $U_d$ of Theorem `th2.5` (`main.tex:1662`). -/
theorem iterUninormS_two_eq_uDisj [BoundedOrder L] {e : L} (a : Fin 3 → L) (ha : Monotone a)
    (_ha0 : a 0 = ⊥) (ha1 : a 1 = e) (ha2 : a 2 = ⊤)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩))
    (S : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ 2) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩) →
      Set.Icc (a ⟨i - 1, by omega⟩) (a ⟨i, by omega⟩))
    (Te' : Set.Iic e → Set.Iic e → Set.Iic e)
    (S' : Set.Ici e → Set.Ici e → Set.Ici e)
    (hTe_eq : ∀ u v : Set.Iic e,
      (Te' u v).1 = (Te ⟨u.1, Set.mem_Iic.mpr (le_of_le_of_eq u.2 ha1.symm)⟩
        ⟨v.1, Set.mem_Iic.mpr (le_of_le_of_eq v.2 ha1.symm)⟩).1)
    (hS_eq : ∀ u v : Set.Ici e,
      (S' u v).1 = (S 2 (by omega) le_rfl
        ⟨u.1, Set.mem_Icc.mpr ⟨le_of_eq_of_le ha1 u.2, le_of_le_of_eq le_top ha2.symm⟩⟩
        ⟨v.1, Set.mem_Icc.mpr ⟨le_of_eq_of_le ha1 v.2, le_of_le_of_eq le_top ha2.symm⟩⟩).1)
    (x y : L) :
    (iterUninormS (n := 2) (by decide) a ha Te S 2 (by omega) le_rfl
      ⟨x, Set.mem_Iic.mpr (le_of_le_of_eq le_top ha2.symm)⟩
      ⟨y, Set.mem_Iic.mpr (le_of_le_of_eq le_top ha2.symm)⟩).1 =
        uDisj e Te' S' x y := by
  classical
  have ha1' : a ⟨1, by omega⟩ = e := ha1
  unfold iterUninormS
  rw [uDisj_apply, extendUninormStep_eq_four_branch]
  have hor : ∀ w : L, (w ∈ incompSet e ∨ e < w) ↔ ¬ w ≤ e := fun w ↦ by
    constructor
    · rintro (hw | hw)
      · exact hw.1
      · exact not_le_of_gt hw
    · intro hw
      by_cases hew : e ≤ w
      · exact Or.inr (lt_of_le_of_ne hew (fun h ↦ hw (h ▸ le_rfl)))
      · exact Or.inl ⟨hw, hew⟩
  by_cases h1 : x ≤ e ∧ y ≤ e
  · have h1' : x ≤ a ⟨1, by omega⟩ ∧ y ≤ a ⟨1, by omega⟩ := ha1' ▸ h1
    rw [dite_eq_left h1', dite_eq_left h1]
    exact (congrArg Subtype.val (congrArg₂ Te (Subtype.ext rfl) (Subtype.ext rfl))).trans
      (hTe_eq ⟨x, Set.mem_Iic.mpr h1.1⟩ ⟨y, Set.mem_Iic.mpr h1.2⟩).symm
  · have h1' : ¬ (x ≤ a ⟨1, by omega⟩ ∧ y ≤ a ⟨1, by omega⟩) := ha1' ▸ h1
    rw [dite_eq_right h1', dite_eq_right h1]
    by_cases h2 : e < x ∧ e < y
    · have h2a : ¬ (¬ x ≤ a ⟨1, by omega⟩ ∧ y ≤ a ⟨1, by omega⟩) :=
        fun ⟨_, hye⟩ ↦ not_le_of_gt h2.2 (ha1' ▸ hye)
      have h2b : ¬ (x ≤ a ⟨1, by omega⟩ ∧ ¬ y ≤ a ⟨1, by omega⟩) :=
        fun ⟨hxe, _⟩ ↦ not_le_of_gt h2.1 (ha1' ▸ hxe)
      rw [ite_eq_right h2a, ite_eq_right h2b, dite_eq_left h2]
      exact (congrArg Subtype.val (congrArg₂ (S 2 (by omega) le_rfl)
        (Subtype.ext (sup_eq_left.mpr (ha1' ▸ h2.1.le)))
        (Subtype.ext (sup_eq_left.mpr (ha1' ▸ h2.2.le))))).trans
        (hS_eq ⟨x, Set.mem_Ici.mpr h2.1.le⟩ ⟨y, Set.mem_Ici.mpr h2.2.le⟩).symm
    · rw [dite_eq_right h2]
      by_cases hA : ¬ x ≤ e ∧ y ≤ e
      · have hA' : ¬ x ≤ a ⟨1, by omega⟩ ∧ y ≤ a ⟨1, by omega⟩ := ha1' ▸ hA
        have hAd : (x ∈ incompSet e ∨ e < x) ∧ y ≤ e := ⟨(hor x).mpr hA.1, hA.2⟩
        rw [ite_eq_left hA', ite_eq_left hAd]
      · have hA' : ¬ (¬ x ≤ a ⟨1, by omega⟩ ∧ y ≤ a ⟨1, by omega⟩) := ha1' ▸ hA
        have hAd : ¬ ((x ∈ incompSet e ∨ e < x) ∧ y ≤ e) :=
          fun ⟨hx, hye⟩ ↦ hA ⟨(hor x).mp hx, hye⟩
        rw [ite_eq_right hA', ite_eq_right hAd]
        by_cases hB : x ≤ e ∧ ¬ y ≤ e
        · have hB' : x ≤ a ⟨1, by omega⟩ ∧ ¬ y ≤ a ⟨1, by omega⟩ := ha1' ▸ hB
          have hBd : x ≤ e ∧ (y ∈ incompSet e ∨ e < y) := ⟨hB.1, (hor y).mpr hB.2⟩
          rw [ite_eq_left hB', ite_eq_left hBd]
        · have hB' : ¬ (x ≤ a ⟨1, by omega⟩ ∧ ¬ y ≤ a ⟨1, by omega⟩) := ha1' ▸ hB
          have hBd : ¬ (x ≤ e ∧ (y ∈ incompSet e ∨ e < y)) :=
            fun ⟨hxe, hy⟩ ↦ hB ⟨hxe, (hor y).mp hy⟩
          rw [ite_eq_right hB', ite_eq_right hBd]
          exact (congrArg Subtype.val (congrArg₂ (S 2 (by omega) le_rfl)
            (Subtype.ext (by dsimp only; rw [ha1']))
            (Subtype.ext (by dsimp only; rw [ha1'])))).trans
            (hS_eq ⟨x ⊔ e, Set.mem_Ici.mpr le_sup_right⟩
              ⟨y ⊔ e, Set.mem_Ici.mpr le_sup_right⟩).symm

/-- Dual iterated uninorm $U_i^T : [b_i, 1]^2 \to [b_i, 1]$ from Theorem `th3.0(ii)` along an
antitone chain $b_0 \ge b_1 \ge \dots \ge b_n$, starting from $U_1^T = S_e$ on $[b_1, 1]$ and
extending at each step by a $t$-norm $T_k$ on $[b_k, b_{k-1}]$. -/
noncomputable def iterUninormT {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩))
    (T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩)) :
    (i : ℕ) → (hi1 : 1 ≤ i) → (hin : i ≤ n) →
      Set.Ici (b ⟨i, by omega⟩) → Set.Ici (b ⟨i, by omega⟩) → Set.Ici (b ⟨i, by omega⟩)
  | 0, hi1, _ => absurd hi1 (by omega)
  | 1, _, _ => Se
  | k + 2, _, hin =>
    extendUninormStepDual (b ⟨1, by omega⟩) (b ⟨k + 1, by omega⟩) (b ⟨k + 2, by omega⟩)
      (hb (Fin.mk_le_mk.mpr (by omega))) (hb (Fin.mk_le_mk.mpr (by omega)))
      (iterUninormT hn b hb Se T (k + 1) (by omega) (by omega))
      (T (k + 2) (by omega) hin)

@[simp]
lemma iterUninormT_one {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩))
    (T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩))
    (hin : 1 ≤ n) :
    iterUninormT hn b hb Se T 1 le_rfl hin = Se := by
  unfold iterUninormT; rfl

@[simp]
lemma iterUninormT_succ {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩))
    (T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩))
    (k : ℕ) (hk : k + 2 ≤ n) :
    iterUninormT hn b hb Se T (k + 2) (by omega) hk =
      extendUninormStepDual (b ⟨1, by omega⟩) (b ⟨k + 1, by omega⟩) (b ⟨k + 2, by omega⟩)
        (hb (Fin.mk_le_mk.mpr (by omega))) (hb (Fin.mk_le_mk.mpr (by omega)))
        (iterUninormT hn b hb Se T (k + 1) (by omega) (by omega))
        (T (k + 2) (by omega) hk) := (rfl)

private lemma isUninorm_iterUninormT_aux {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    {Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩)}
    {T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩)}
    (hSe : IsLatticeTConorm Se)
    (hT : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n),
      let : Fact (b ⟨i, by omega⟩ ≤ b ⟨i - 1, by omega⟩) :=
        ⟨hb (Fin.mk_le_mk.mpr (by omega))⟩
      IsLatticeTNorm (T i hi2 hin)) :
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n),
      IsUninorm ⟨b ⟨1, by omega⟩, hb (Fin.mk_le_mk.mpr (by omega))⟩
        (iterUninormT hn b hb Se T i hi1 hin) ∧
      (∀ x y : Set.Ici (b ⟨i, by omega⟩),
        b ⟨1, by omega⟩ ≤ (iterUninormT hn b hb Se T i hi1 hin x y).1 ↔
          b ⟨1, by omega⟩ ≤ x.1 ∧ b ⟨1, by omega⟩ ≤ y.1)
  | 0, hi1, _ => absurd hi1 (by omega)
  | 1, _, _ =>
    ⟨⟨hSe.assoc, hSe.comm, fun _ _ _ _ hx hy ↦ hSe.mono hx hy, fun x ↦ hSe.bot_left x⟩,
      fun x y ↦ ⟨fun _ ↦ ⟨x.2, y.2⟩, fun _ ↦ (Se x y).2⟩⟩
  | k + 2, _, hin => by
    obtain ⟨hU, hinv⟩ := isUninorm_iterUninormT_aux hn b hb hSe hT (k + 1) (by omega) (by omega)
    exact ⟨isUninorm_extendUninormStepDual _ _ hU hinv (hT (k + 2) (by omega) hin),
      extendUninormStepDual_ge_e_iff _ _ hinv (hT (k + 2) (by omega) hin)⟩

/-- Antitone-chain form of Theorem `th3.0(ii)`: `iterUninormT` is a uninorm on `[b_i, 1]` with
neutral element `b_1` for every `1 ≤ i ≤ n`. -/
theorem isUninorm_iterUninormT_of_antitone {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    {Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩)}
    {T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩)}
    (hSe : IsLatticeTConorm Se)
    (hT : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n),
      let : Fact (b ⟨i, by omega⟩ ≤ b ⟨i - 1, by omega⟩) :=
        ⟨hb (Fin.mk_le_mk.mpr (by omega))⟩
      IsLatticeTNorm (T i hi2 hin))
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    IsUninorm ⟨b ⟨1, by omega⟩, hb (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormT hn b hb Se T i hi1 hin) :=
  (isUninorm_iterUninormT_aux hn b hb hSe hT i hi1 hin).1

/-- **Theorem `th3.0(ii)`**: Let $0_L = b_n \le b_{n-1} \le \dots \le b_0 = 1_L$ be a finite chain
in $L$, $S_e$ a $t$-conorm on $[b_1, 1]$, and $T_i$ a $t$-norm on $[b_i, b_{i-1}]$ for
$i \in \{2, \dots, n\}$. Then $U_i^T$ is a uninorm on $[b_i, 1]$ with neutral element $b_1$
for each $i \in \{2, \dots, n\}$. -/
theorem isUninorm_iterUninormT [BoundedOrder L] {n : ℕ} (hn : 2 ≤ n)
    (b : Fin (n + 1) → L) (_hb0 : b 0 = ⊤) (_hbn : b (Fin.last n) = ⊥) (hb : Antitone b)
    {Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩)}
    {T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ n) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩)}
    (hSe : IsLatticeTConorm Se)
    (hT : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n),
      let : Fact (b ⟨i, by omega⟩ ≤ b ⟨i - 1, by omega⟩) :=
        ⟨hb (Fin.mk_le_mk.mpr (by omega))⟩
      IsLatticeTNorm (T i hi2 hin))
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    IsUninorm ⟨b ⟨1, by omega⟩, hb (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormT (by omega) b hb Se T i (by omega) hin) :=
  isUninorm_iterUninormT_of_antitone (by omega) b hb hSe hT i (by omega) hin

/-- At $n = 2$ and $i = 2$ (with $b_0 = 1$, $b_1 = e$, $b_2 = 0$), $U_2^T$ coincides with the
conjunctive uninorm $U_c$ of Theorem `th2.5`. -/
theorem iterUninormT_two_eq_uConj [BoundedOrder L] {e : L} (b : Fin 3 → L) (hb : Antitone b)
    (hb0 : b 0 = ⊤) (hb1 : b 1 = e) (hb2 : b 2 = ⊥)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩))
    (T : (i : ℕ) → (hi2 : 2 ≤ i) → (hin : i ≤ 2) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩) →
      Set.Icc (b ⟨i, by omega⟩) (b ⟨i - 1, by omega⟩))
    (T' : Set.Iic e → Set.Iic e → Set.Iic e)
    (Se' : Set.Ici e → Set.Ici e → Set.Ici e)
    (hSe_eq : ∀ u v : Set.Ici e,
      (Se' u v).1 = (Se ⟨u.1, Set.mem_Ici.mpr (le_of_eq_of_le hb1 u.2)⟩
        ⟨v.1, Set.mem_Ici.mpr (le_of_eq_of_le hb1 v.2)⟩).1)
    (hT_eq : ∀ u v : Set.Iic e,
      (T' u v).1 = (T 2 (by omega) le_rfl
        ⟨u.1, Set.mem_Icc.mpr ⟨le_of_eq_of_le hb2 bot_le, le_of_le_of_eq u.2 hb1.symm⟩⟩
        ⟨v.1, Set.mem_Icc.mpr ⟨le_of_eq_of_le hb2 bot_le, le_of_le_of_eq v.2 hb1.symm⟩⟩).1)
    (x y : L) :
    (iterUninormT (n := 2) (by decide) b hb Se T 2 (by omega) le_rfl
      ⟨x, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩
      ⟨y, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩).1 =
        uConj e T' Se' x y := by
  have hb' : Monotone (OrderDual.toDual ∘ b : Fin 3 → Lᵒᵈ) := fun i j hij ↦ hb hij
  have heq := extendUninormStepDual_toDual (e := b ⟨1, by omega⟩)
    (b' := b ⟨1, by omega⟩) (c' := b ⟨2, by omega⟩)
    (hb (Fin.mk_le_mk.mpr (by omega))) le_rfl Se (T 2 (by omega) le_rfl)
    ⟨x, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩
    ⟨y, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩
  have hS := iterUninormS_two_eq_uDisj (L := Lᵒᵈ) (e := OrderDual.toDual e)
    (OrderDual.toDual ∘ b) hb' (congrArg OrderDual.toDual hb0)
    (congrArg OrderDual.toDual hb1) (congrArg OrderDual.toDual hb2)
    (fun u v ↦ dualIciToIic (Se (dualIicToIci u) (dualIicToIci v)))
    (fun i hi2 hin ↦ by
      have hi : i = 2 := by omega
      subst hi
      exact dualStepConorm (T 2 (by omega) le_rfl))
    (tConormToDualTNorm e Se') (tNormToDualConorm e T')
    (fun u v ↦ (coe_tConormToDualTNorm e Se' u v).trans
      (congrArg OrderDual.toDual (hSe_eq
        ⟨OrderDual.ofDual u.1,
          Set.mem_Ici.mpr (OrderDual.toDual_le_toDual.mp (Set.mem_Iic.mp u.2))⟩
        ⟨OrderDual.ofDual v.1,
          Set.mem_Ici.mpr (OrderDual.toDual_le_toDual.mp (Set.mem_Iic.mp v.2))⟩)))
    (fun u v ↦ (coe_tNormToDualConorm e T' u v).trans
      (congrArg OrderDual.toDual (hT_eq
        ⟨OrderDual.ofDual u.1,
          Set.mem_Iic.mpr (OrderDual.toDual_le_toDual.mp (Set.mem_Ici.mp u.2))⟩
        ⟨OrderDual.ofDual v.1,
          Set.mem_Iic.mpr (OrderDual.toDual_le_toDual.mp (Set.mem_Ici.mp v.2))⟩)))
    (OrderDual.toDual x) (OrderDual.toDual y)
  have hdu := congrFun (congrFun (dualOp_uConj e T' Se') (OrderDual.toDual x))
    (OrderDual.toDual y)
  simp only [dualOp_apply, OrderDual.ofDual_toDual] at hdu
  dsimp only [iterUninormS] at hS
  exact OrderDual.toDual.injective (heq.trans (hS.trans hdu.symm))

end IteratedOperators

end Papers.arxiv_2208_06254
