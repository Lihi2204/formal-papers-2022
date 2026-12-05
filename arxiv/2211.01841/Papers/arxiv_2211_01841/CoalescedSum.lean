module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémie Koenig, "Grounding Game Semantics
   in Categorical Algebra", arXiv:2211.01841, https://arxiv.org/abs/2211.01841, DOI:
   https://doi.org/10.4204/EPTCS.372.26. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01841.PointedDCPO

/-!
# Coalesced Sums in $\mathbf{DCPO}_{\bot!}$

Indexed and binary coalesced sums (coproducts) in the category $\mathbf{DCPO}_{\bot!}$ of pointed
directed-complete partial orders and strict Scott-continuous maps (`main.tex:1128-1130, 1177-1187`).

## Main definitions

- `Papers.arxiv_2211_01841.CoalescedSum` and `PointedDCPO.coalescedSum`: indexed coalesced sum
  $\bigoplus_{i \in I} A_i$ with injections `coalescedInj` and cotupling `coalescedDesc`.
- `Papers.arxiv_2211_01841.CoalescedBinSum` and `PointedDCPO.coalescedBinSum`: binary coalesced
  sum $A \oplus B$ with injections `binInl`, `binInr` and cotupling `binDesc`.

## Main results

- `Papers.arxiv_2211_01841.PointedDCPO.coalescedInj_comp_desc` and
  `Papers.arxiv_2211_01841.PointedDCPO.coalescedDesc_unique`: coproduct universal property of
  the indexed coalesced sum.
- `Papers.arxiv_2211_01841.PointedDCPO.binInl_comp_desc`,
  `Papers.arxiv_2211_01841.PointedDCPO.binInr_comp_desc`, and
  `Papers.arxiv_2211_01841.PointedDCPO.binDesc_unique`: coproduct universal property of the
  binary coalesced sum.
-/

public section

universe u

namespace Papers.arxiv_2211_01841

open CategoryTheory

/-! ### Indexed Coalesced Sum $\bigoplus_{i \in I} A_i$ -/

/-- Indexed coalesced sum $\bigoplus_{i \in I} A_i$ identifying all bottom elements
(`main.tex:1128-1130, 1183-1185`). -/
inductive CoalescedSum {ι : Type u} (A : ι → PointedDCPO.{u}) : Type u
  | bot : CoalescedSum A
  | inl (i : ι) (a : A i) (ha : a ≠ ⊥) : CoalescedSum A

namespace CoalescedSum

variable {ι : Type u} {A : ι → PointedDCPO.{u}}

/-- Order relation on `CoalescedSum A`: `bot` is least and distinct summands are incomparable. -/
inductive Le : CoalescedSum A → CoalescedSum A → Prop
  | bot (y : CoalescedSum A) : Le .bot y
  | inl {i : ι} {a b : A i} {ha : a ≠ ⊥} {hb : b ≠ ⊥} (h : a ≤ b) :
      Le (.inl i a ha) (.inl i b hb)

instance : LE (CoalescedSum A) :=
  ⟨Le⟩

instance : PartialOrder (CoalescedSum A) where
  le_refl x := by
    cases x with
    | bot => exact Le.bot _
    | inl _ _ _ => exact Le.inl le_rfl
  le_trans x y z hxy hyz := by
    cases hxy with
    | bot _ => exact Le.bot _
    | inl hab =>
      cases hyz with
      | inl hbc => exact Le.inl (hab.trans hbc)
  le_antisymm x y hxy hyx := by
    cases hxy with
    | bot _ =>
      cases hyx
      rfl
    | inl hab =>
      cases hyx with
      | inl hba =>
        have h : _ = _ := hab.antisymm hba
        subst h
        rfl

instance : OrderBot (CoalescedSum A) where
  bot := CoalescedSum.bot
  bot_le := Le.bot

@[simp]
lemma bot_eq : (⊥ : CoalescedSum A) = CoalescedSum.bot :=
  rfl

/-- Slice of a subset `D : Set (CoalescedSum A)` at index `i`. -/
@[expose]
def slice (D : Set (CoalescedSum A)) (i : ι) : Set (A i) :=
  { a | ∃ ha : a ≠ ⊥, CoalescedSum.inl i a ha ∈ D }

lemma slice_nonempty_unique {D : Set (CoalescedSum A)} (hD : DirectedOn (· ≤ ·) D)
    {i j : ι} {a : A i} {b : A j} {ha : a ≠ ⊥} {hb : b ≠ ⊥}
    (h1 : CoalescedSum.inl i a ha ∈ D) (h2 : CoalescedSum.inl j b hb ∈ D) :
    i = j := by
  obtain ⟨z, _, hz1, hz2⟩ := hD _ h1 _ h2
  cases hz1
  cases hz2
  rfl

lemma directedOn_slice {D : Set (CoalescedSum A)} (hD : DirectedOn (· ≤ ·) D) (i : ι) :
    DirectedOn (· ≤ ·) (slice D i) := by
  intro a ⟨ha, haD⟩ b ⟨hb, hbD⟩
  obtain ⟨z, hzD, haz, hbz⟩ := hD _ haD _ hbD
  cases haz with
  | inl hac =>
    cases hbz with
    | inl hbc => exact ⟨_, ⟨_, hzD⟩, hac, hbc⟩

noncomputable instance : SupSet (CoalescedSum A) where
  sSup D := by
    classical
    exact if h : ∃ i, (slice D i).Nonempty then
      let i := Classical.choose h
      if hne : sSup (slice D i) ≠ ⊥ then CoalescedSum.inl i (sSup (slice D i)) hne
      else CoalescedSum.bot
    else CoalescedSum.bot

/-- Directed supremum of a subset containing an element in summand `i`. -/
theorem sSup_eq_inl_of_directed {D : Set (CoalescedSum A)} (hD : DirectedOn (· ≤ ·) D)
    {i : ι} {a₀ : A i} {ha₀ : a₀ ≠ ⊥} (hmem : CoalescedSum.inl i a₀ ha₀ ∈ D) :
    ∃ hne : sSup (slice D i) ≠ ⊥, sSup D = CoalescedSum.inl i (sSup (slice D i)) hne := by
  classical
  have hEx : ∃ j, (slice D j).Nonempty := ⟨i, a₀, ha₀, hmem⟩
  have hdir := directedOn_slice hD i
  have hle : a₀ ≤ sSup (slice D i) := hdir.le_sSup ⟨ha₀, hmem⟩
  have hne : sSup (slice D i) ≠ ⊥ := fun hbot ↦ ha₀ (le_bot_iff.mp (hbot ▸ hle))
  refine ⟨hne, ?_⟩
  change (if h : ∃ j, (slice D j).Nonempty then
      let j := Classical.choose h
      if hne' : sSup (slice D j) ≠ ⊥ then CoalescedSum.inl j (sSup (slice D j)) hne'
      else CoalescedSum.bot
    else CoalescedSum.bot) = CoalescedSum.inl i (sSup (slice D i)) hne
  rw [dite_eq_left_of_eq_true (eq_true hEx)]
  dsimp only []
  have hEq : Classical.choose hEx = i := by
    obtain ⟨b, hb, hbD⟩ := Classical.choose_spec hEx
    exact slice_nonempty_unique hD hbD hmem
  generalize Classical.choose hEx = j at hEq ⊢
  subst hEq
  rw [dite_eq_left_of_eq_true (eq_true hne)]

/-- Supremum of a subset with no non-bottom elements is `⊥`. -/
theorem sSup_eq_bot_of_no_inl {D : Set (CoalescedSum A)}
    (hnone : ¬ ∃ i, (slice D i).Nonempty) :
    sSup D = ⊥ := by
  classical
  change (if h : ∃ j, (slice D j).Nonempty then
      let j := Classical.choose h
      if hne' : sSup (slice D j) ≠ ⊥ then CoalescedSum.inl j (sSup (slice D j)) hne'
      else CoalescedSum.bot
    else CoalescedSum.bot) = CoalescedSum.bot
  split_ifs
  rfl

noncomputable instance : CompletePartialOrder (CoalescedSum A) where
  lubOfDirected D hD := by
    by_cases hEx : ∃ i, (slice D i).Nonempty
    · obtain ⟨i, a₀, ha₀, hmem⟩ := hEx
      obtain ⟨hne, hsEq⟩ := sSup_eq_inl_of_directed hD hmem
      rw [hsEq]
      have hdir := directedOn_slice hD i
      refine ⟨?_, ?_⟩
      · intro x hx
        cases x with
        | bot => exact Le.bot _
        | inl j b hb =>
          have hij : j = i := slice_nonempty_unique hD hx hmem
          subst hij
          exact Le.inl (hdir.le_sSup ⟨hb, hx⟩)
      · intro y hy
        have hy₀ : CoalescedSum.inl i a₀ ha₀ ≤ y := hy hmem
        cases hy₀ with
        | inl _ =>
          refine Le.inl (hdir.sSup_le ?_)
          rintro b ⟨hb, hbD⟩
          cases hy hbD
          assumption
    · rw [sSup_eq_bot_of_no_inl hEx]
      refine ⟨?_, fun _ _ ↦ bot_le⟩
      intro x hx
      cases x with
      | bot => exact bot_le
      | inl i a ha => exact (hEx ⟨i, a, ha, hx⟩).elim

end CoalescedSum

/-- Indexed coalesced sum $\bigoplus_{i \in I} A_i$ in `PointedDCPO`
(`main.tex:1128-1130, 1183-1185`). -/
noncomputable abbrev PointedDCPO.coalescedSum {ι : Type u} (A : ι → PointedDCPO.{u}) :
    PointedDCPO.{u} :=
  PointedDCPO.of (CoalescedSum A)

/-- Canonical injection $\iota_i : A_i \to \bigoplus_j A_j$ into an indexed coalesced sum. -/
@[expose]
noncomputable def PointedDCPO.coalescedInj {ι : Type u} (A : ι → PointedDCPO.{u}) (i : ι) :
    A i ⟶ PointedDCPO.coalescedSum A where
  toFun a := by
    classical
    exact if ha : a = ⊥ then CoalescedSum.bot else CoalescedSum.inl i a ha
  map_bot' := by
    classical
    simp
  scottContinuous' := by
    classical
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    dsimp only []
    split_ifs with hbot
    · refine ⟨?_, fun _ _ ↦ bot_le⟩
      rintro _ ⟨a, ha, rfl⟩
      have hab : a = ⊥ := le_bot_iff.mp (hbot ▸ hD.le_sSup ha)
      dsimp only []
      split_ifs
      exact bot_le
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        dsimp only []
        split_ifs with hab
        · exact bot_le
        · exact CoalescedSum.Le.inl (hD.le_sSup ha)
      · intro y hy
        have hex : ∃ a ∈ D, a ≠ ⊥ := by
          by_contra hall
          push Not at hall
          exact hbot (le_bot_iff.mp (hD.sSup_le fun a ha ↦ (hall a ha).le))
        obtain ⟨a₀, ha₀D, ha₀⟩ := hex
        have hy₀ : CoalescedSum.inl i a₀ ha₀ ≤ y := by
          have hmem := hy ⟨a₀, ha₀D, rfl⟩
          dsimp only [] at hmem
          split_ifs at hmem with h
          · exact (ha₀ h).elim
          · exact hmem
        cases hy₀ with
        | inl _ =>
          refine CoalescedSum.Le.inl (hD.sSup_le fun a ha ↦ ?_)
          by_cases hab : a = ⊥
          · rw [hab]; exact bot_le
          · have hmem := hy ⟨a, ha, rfl⟩
            dsimp only [] at hmem
            split_ifs at hmem
            cases hmem; assumption

/-- Value of `coalescedInj` on a non-bottom element. -/
theorem PointedDCPO.coalescedInj_of_ne_bot {ι : Type u} (A : ι → PointedDCPO.{u}) (i : ι)
    {a : A i} (ha : a ≠ ⊥) :
    PointedDCPO.coalescedInj A i a = CoalescedSum.inl i a ha := by
  classical
  change (if h : a = ⊥ then CoalescedSum.bot else CoalescedSum.inl i a h) = _
  split_ifs with h
  · exact (ha h).elim
  · rfl

/-- Coproduct cotupling $[f_i]_{i \in I} : \bigoplus_i A_i \to B$ in `PointedDCPO`. -/
@[expose]
def PointedDCPO.coalescedDesc {ι : Type u} {A : ι → PointedDCPO.{u}} {B : PointedDCPO.{u}}
    (f : ∀ i, A i ⟶ B) : PointedDCPO.coalescedSum A ⟶ B where
  toFun
    | .bot => ⊥
    | .inl i a _ => f i a
  map_bot' := rfl
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    by_cases hEx : ∃ i, (CoalescedSum.slice D i).Nonempty
    · obtain ⟨i, a₀, ha₀, hmem⟩ := hEx
      obtain ⟨hne, hsEq⟩ := CoalescedSum.sSup_eq_inl_of_directed hD hmem
      rw [hsEq]
      change IsLUB _ (f i (sSup (CoalescedSum.slice D i)))
      have hdir := CoalescedSum.directedOn_slice hD i
      have hflub : IsLUB (f i '' CoalescedSum.slice D i) (f i (sSup (CoalescedSum.slice D i))) :=
        (CompletePartialOrder.scottContinuous.mp (PointedDCPO.hom_scottContinuous (f i)))
          ⟨a₀, ha₀, hmem⟩ hdir
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        cases x with
        | bot => exact bot_le
        | inl j b hb =>
          have hij : j = i := CoalescedSum.slice_nonempty_unique hD hx hmem
          subst hij
          exact hflub.1 ⟨b, ⟨hb, hx⟩, rfl⟩
      · intro y hy
        apply hflub.2
        rintro _ ⟨b, ⟨hb, hbD⟩, rfl⟩
        exact hy ⟨CoalescedSum.inl i b hb, hbD, rfl⟩
    · rw [CoalescedSum.sSup_eq_bot_of_no_inl hEx]
      refine ⟨?_, fun _ _ ↦ bot_le⟩
      rintro _ ⟨x, hx, rfl⟩
      cases x with
      | bot => exact bot_le
      | inl i a ha => exact (hEx ⟨i, a, ha, hx⟩).elim

@[simp]
lemma PointedDCPO.coalescedDesc_bot {ι : Type u} {A : ι → PointedDCPO.{u}} {B : PointedDCPO.{u}}
    (f : ∀ i, A i ⟶ B) : PointedDCPO.coalescedDesc f CoalescedSum.bot = ⊥ :=
  rfl

@[simp]
lemma PointedDCPO.coalescedDesc_inl {ι : Type u} {A : ι → PointedDCPO.{u}} {B : PointedDCPO.{u}}
    (f : ∀ i, A i ⟶ B) (i : ι) (a : A i) (ha : a ≠ ⊥) :
    PointedDCPO.coalescedDesc f (CoalescedSum.inl i a ha) = f i a :=
  rfl

/-- Universal property (computation rule) for `coalescedDesc`. -/
theorem PointedDCPO.coalescedInj_comp_desc {ι : Type u} {A : ι → PointedDCPO.{u}}
    {B : PointedDCPO.{u}} (f : ∀ i, A i ⟶ B) (i : ι) :
    PointedDCPO.coalescedInj A i ≫ PointedDCPO.coalescedDesc f = f i := by
  ext a
  by_cases ha : a = ⊥
  · rw [ha]; simp
  · rw [PointedDCPO.comp_apply, PointedDCPO.coalescedInj_of_ne_bot A i ha,
      PointedDCPO.coalescedDesc_inl]

/-- Universal property (uniqueness rule) for `coalescedDesc`. -/
theorem PointedDCPO.coalescedDesc_unique {ι : Type u} {A : ι → PointedDCPO.{u}}
    {B : PointedDCPO.{u}} (f : ∀ i, A i ⟶ B) (g : PointedDCPO.coalescedSum A ⟶ B)
    (hg : ∀ i, PointedDCPO.coalescedInj A i ≫ g = f i) :
    g = PointedDCPO.coalescedDesc f := by
  ext x
  cases x with
  | bot => exact PointedDCPO.hom_map_bot g
  | inl i a ha =>
    have h := DFunLike.congr_fun (hg i) a
    rw [PointedDCPO.comp_apply, PointedDCPO.coalescedInj_of_ne_bot A i ha] at h
    exact h

/-! ### Binary Coalesced Sum $A \oplus B$ -/

/-- Binary coalesced sum $A \oplus B$ identifying $\iota_1(\bot_A) = \iota_2(\bot_B) = \bot$
(`main.tex:1128-1130`). -/
inductive CoalescedBinSum (A B : PointedDCPO.{u}) : Type u
  | bot : CoalescedBinSum A B
  | inl (a : A) (ha : a ≠ ⊥) : CoalescedBinSum A B
  | inr (b : B) (hb : b ≠ ⊥) : CoalescedBinSum A B

namespace CoalescedBinSum

variable {A B : PointedDCPO.{u}}

/-- Order relation on `CoalescedBinSum A B`. -/
inductive Le : CoalescedBinSum A B → CoalescedBinSum A B → Prop
  | bot (y : CoalescedBinSum A B) : Le .bot y
  | inl {a₁ a₂ : A} {h₁ : a₁ ≠ ⊥} {h₂ : a₂ ≠ ⊥} (h : a₁ ≤ a₂) : Le (.inl a₁ h₁) (.inl a₂ h₂)
  | inr {b₁ b₂ : B} {h₁ : b₁ ≠ ⊥} {h₂ : b₂ ≠ ⊥} (h : b₁ ≤ b₂) : Le (.inr b₁ h₁) (.inr b₂ h₂)

instance : LE (CoalescedBinSum A B) :=
  ⟨Le⟩

instance : PartialOrder (CoalescedBinSum A B) where
  le_refl x := by
    cases x with
    | bot => exact Le.bot _
    | inl _ _ => exact Le.inl le_rfl
    | inr _ _ => exact Le.inr le_rfl
  le_trans x y z hxy hyz := by
    cases hxy with
    | bot _ => exact Le.bot _
    | inl h1 =>
      cases hyz with
      | inl h2 => exact Le.inl (h1.trans h2)
    | inr h1 =>
      cases hyz with
      | inr h2 => exact Le.inr (h1.trans h2)
  le_antisymm x y hxy hyx := by
    cases hxy with
    | bot _ => cases hyx; rfl
    | inl h1 =>
      cases hyx with
      | inl h2 =>
        have h := h1.antisymm h2
        subst h; rfl
    | inr h1 =>
      cases hyx with
      | inr h2 =>
        have h := h1.antisymm h2
        subst h; rfl

instance : OrderBot (CoalescedBinSum A B) where
  bot := .bot
  bot_le := Le.bot

@[simp]
lemma bot_eq : (⊥ : CoalescedBinSum A B) = CoalescedBinSum.bot :=
  rfl

/-- Left slice of `D : Set (CoalescedBinSum A B)`. -/
@[expose]
def leftSlice (D : Set (CoalescedBinSum A B)) : Set A :=
  { a | ∃ ha : a ≠ ⊥, CoalescedBinSum.inl a ha ∈ D }

/-- Right slice of `D : Set (CoalescedBinSum A B)`. -/
@[expose]
def rightSlice (D : Set (CoalescedBinSum A B)) : Set B :=
  { b | ∃ hb : b ≠ ⊥, CoalescedBinSum.inr b hb ∈ D }

lemma not_both_slices {D : Set (CoalescedBinSum A B)} (hD : DirectedOn (· ≤ ·) D)
    {a : A} {ha : a ≠ ⊥} {b : B} {hb : b ≠ ⊥}
    (h1 : CoalescedBinSum.inl a ha ∈ D) (h2 : CoalescedBinSum.inr b hb ∈ D) :
    False := by
  obtain ⟨z, _, hz1, hz2⟩ := hD _ h1 _ h2
  cases hz1
  cases hz2

lemma directedOn_leftSlice {D : Set (CoalescedBinSum A B)} (hD : DirectedOn (· ≤ ·) D) :
    DirectedOn (· ≤ ·) (leftSlice D) := by
  intro a₁ ⟨h₁, h₁D⟩ a₂ ⟨h₂, h₂D⟩
  obtain ⟨z, hzD, hz1, hz2⟩ := hD _ h₁D _ h₂D
  cases hz1 with
  | inl hc1 =>
    cases hz2 with
    | inl hc2 => exact ⟨_, ⟨_, hzD⟩, hc1, hc2⟩

lemma directedOn_rightSlice {D : Set (CoalescedBinSum A B)} (hD : DirectedOn (· ≤ ·) D) :
    DirectedOn (· ≤ ·) (rightSlice D) := by
  intro b₁ ⟨h₁, h₁D⟩ b₂ ⟨h₂, h₂D⟩
  obtain ⟨z, hzD, hz1, hz2⟩ := hD _ h₁D _ h₂D
  cases hz1 with
  | inr hc1 =>
    cases hz2 with
    | inr hc2 => exact ⟨_, ⟨_, hzD⟩, hc1, hc2⟩

noncomputable instance : SupSet (CoalescedBinSum A B) where
  sSup D := by
    classical
    exact if (leftSlice D).Nonempty then
      if hne : sSup (leftSlice D) ≠ ⊥ then CoalescedBinSum.inl (sSup (leftSlice D)) hne
      else CoalescedBinSum.bot
    else if (rightSlice D).Nonempty then
      if hne : sSup (rightSlice D) ≠ ⊥ then CoalescedBinSum.inr (sSup (rightSlice D)) hne
      else CoalescedBinSum.bot
    else CoalescedBinSum.bot

private lemma sSup_def (D : Set (CoalescedBinSum A B)) :
    sSup D = by
      classical
      exact if (leftSlice D).Nonempty then
        if h : sSup (leftSlice D) ≠ ⊥ then CoalescedBinSum.inl (sSup (leftSlice D)) h
        else CoalescedBinSum.bot
      else if (rightSlice D).Nonempty then
        if h : sSup (rightSlice D) ≠ ⊥ then CoalescedBinSum.inr (sSup (rightSlice D)) h
        else CoalescedBinSum.bot
      else CoalescedBinSum.bot :=
  rfl

/-- Directed supremum when the left slice is nonempty. -/
theorem sSup_eq_inl_of_directed {D : Set (CoalescedBinSum A B)} (hD : DirectedOn (· ≤ ·) D)
    {a₀ : A} {ha₀ : a₀ ≠ ⊥} (hmem : CoalescedBinSum.inl a₀ ha₀ ∈ D) :
    ∃ hne : sSup (leftSlice D) ≠ ⊥, sSup D = CoalescedBinSum.inl (sSup (leftSlice D)) hne := by
  classical
  have hneL : (leftSlice D).Nonempty := ⟨a₀, ha₀, hmem⟩
  have hdir := directedOn_leftSlice hD
  have hne : sSup (leftSlice D) ≠ ⊥ := fun hbot ↦
    ha₀ (le_bot_iff.mp (hbot ▸ hdir.le_sSup ⟨ha₀, hmem⟩))
  refine ⟨hne, ?_⟩
  rw [sSup_def]
  split_ifs
  rfl

/-- Directed supremum when the right slice is nonempty. -/
theorem sSup_eq_inr_of_directed {D : Set (CoalescedBinSum A B)} (hD : DirectedOn (· ≤ ·) D)
    {b₀ : B} {hb₀ : b₀ ≠ ⊥} (hmem : CoalescedBinSum.inr b₀ hb₀ ∈ D) :
    ∃ hne : sSup (rightSlice D) ≠ ⊥, sSup D = CoalescedBinSum.inr (sSup (rightSlice D)) hne := by
  classical
  have hnotL : ¬ (leftSlice D).Nonempty := fun ⟨_, _, haD⟩ ↦ not_both_slices hD haD hmem
  have hneR : (rightSlice D).Nonempty := ⟨b₀, hb₀, hmem⟩
  have hdir := directedOn_rightSlice hD
  have hne : sSup (rightSlice D) ≠ ⊥ := fun hbot ↦
    hb₀ (le_bot_iff.mp (hbot ▸ hdir.le_sSup ⟨hb₀, hmem⟩))
  refine ⟨hne, ?_⟩
  rw [sSup_def]
  split_ifs
  rfl

/-- Supremum when both slices are empty is `⊥`. -/
theorem sSup_eq_bot_of_empty_slices {D : Set (CoalescedBinSum A B)}
    (hL : ¬ (leftSlice D).Nonempty) (hR : ¬ (rightSlice D).Nonempty) :
    sSup D = ⊥ := by
  classical
  rw [sSup_def]
  split_ifs
  rfl

noncomputable instance : CompletePartialOrder (CoalescedBinSum A B) where
  lubOfDirected D hD := by
    by_cases hL : (leftSlice D).Nonempty
    · obtain ⟨a₀, ha₀, hmem⟩ := hL
      obtain ⟨hne, hsEq⟩ := sSup_eq_inl_of_directed hD hmem
      rw [hsEq]
      have hdir := directedOn_leftSlice hD
      refine ⟨?_, ?_⟩
      · intro x hx
        cases x with
        | bot => exact Le.bot _
        | inl a ha => exact Le.inl (hdir.le_sSup ⟨ha, hx⟩)
        | inr b hb => exact (not_both_slices hD hmem hx).elim
      · intro y hy
        have hy₀ := hy hmem
        cases hy₀ with
        | inl _ =>
          refine Le.inl (hdir.sSup_le ?_)
          rintro a ⟨ha, haD⟩
          cases hy haD
          assumption
    · by_cases hR : (rightSlice D).Nonempty
      · obtain ⟨b₀, hb₀, hmem⟩ := hR
        obtain ⟨hne, hsEq⟩ := sSup_eq_inr_of_directed hD hmem
        rw [hsEq]
        have hdir := directedOn_rightSlice hD
        refine ⟨?_, ?_⟩
        · intro x hx
          cases x with
          | bot => exact Le.bot _
          | inl a ha => exact (hL ⟨a, ha, hx⟩).elim
          | inr b hb => exact Le.inr (hdir.le_sSup ⟨hb, hx⟩)
        · intro y hy
          have hy₀ := hy hmem
          cases hy₀ with
          | inr _ =>
            refine Le.inr (hdir.sSup_le ?_)
            rintro b ⟨hb, hbD⟩
            cases hy hbD
            assumption
      · rw [sSup_eq_bot_of_empty_slices hL hR]
        refine ⟨?_, fun _ _ ↦ bot_le⟩
        intro x hx
        cases x with
        | bot => exact bot_le
        | inl a ha => exact (hL ⟨a, ha, hx⟩).elim
        | inr b hb => exact (hR ⟨b, hb, hx⟩).elim

end CoalescedBinSum

/-- Binary coalesced sum $A \oplus B$ in `PointedDCPO` (`main.tex:1128-1130`). -/
noncomputable abbrev PointedDCPO.coalescedBinSum (A B : PointedDCPO.{u}) : PointedDCPO.{u} :=
  PointedDCPO.of (CoalescedBinSum A B)

/-- Left injection $A \to A \oplus B$ into the binary coalesced sum. -/
@[expose]
noncomputable def PointedDCPO.binInl (A B : PointedDCPO.{u}) :
    A ⟶ PointedDCPO.coalescedBinSum A B where
  toFun a := by
    classical
    exact if ha : a = ⊥ then CoalescedBinSum.bot else CoalescedBinSum.inl a ha
  map_bot' := by
    classical
    simp
  scottContinuous' := by
    classical
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    dsimp only []
    split_ifs with hbot
    · refine ⟨?_, fun _ _ ↦ bot_le⟩
      rintro _ ⟨a, ha, rfl⟩
      have hab : a = ⊥ := le_bot_iff.mp (hbot ▸ hD.le_sSup ha)
      dsimp only []
      split_ifs
      exact bot_le
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        dsimp only []
        split_ifs with hab
        · exact bot_le
        · exact CoalescedBinSum.Le.inl (hD.le_sSup ha)
      · intro y hy
        have hex : ∃ a ∈ D, a ≠ ⊥ := by
          by_contra hall
          push Not at hall
          exact hbot (le_bot_iff.mp (hD.sSup_le fun a ha ↦ (hall a ha).le))
        obtain ⟨a₀, ha₀D, ha₀⟩ := hex
        have hy₀ : CoalescedBinSum.inl a₀ ha₀ ≤ y := by
          have hmem := hy ⟨a₀, ha₀D, rfl⟩
          dsimp only [] at hmem
          split_ifs at hmem with h
          · exact (ha₀ h).elim
          · exact hmem
        cases hy₀ with
        | inl _ =>
          refine CoalescedBinSum.Le.inl (hD.sSup_le fun a ha ↦ ?_)
          by_cases hab : a = ⊥
          · rw [hab]; exact bot_le
          · have hmem := hy ⟨a, ha, rfl⟩
            dsimp only [] at hmem
            split_ifs at hmem
            cases hmem; assumption

/-- Value of `binInl` on a non-bottom element. -/
theorem PointedDCPO.binInl_of_ne_bot (A B : PointedDCPO.{u}) {a : A} (ha : a ≠ ⊥) :
    PointedDCPO.binInl A B a = CoalescedBinSum.inl a ha := by
  classical
  change (if h : a = ⊥ then CoalescedBinSum.bot else CoalescedBinSum.inl a h) = _
  split_ifs with h
  · exact (ha h).elim
  · rfl

/-- Right injection $B \to A \oplus B$ into the binary coalesced sum. -/
@[expose]
noncomputable def PointedDCPO.binInr (A B : PointedDCPO.{u}) :
    B ⟶ PointedDCPO.coalescedBinSum A B where
  toFun b := by
    classical
    exact if hb : b = ⊥ then CoalescedBinSum.bot else CoalescedBinSum.inr b hb
  map_bot' := by
    classical
    simp
  scottContinuous' := by
    classical
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    dsimp only []
    split_ifs with hbot
    · refine ⟨?_, fun _ _ ↦ bot_le⟩
      rintro _ ⟨b, hb, rfl⟩
      have hbb : b = ⊥ := le_bot_iff.mp (hbot ▸ hD.le_sSup hb)
      dsimp only []
      split_ifs
      exact bot_le
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨b, hb, rfl⟩
        dsimp only []
        split_ifs with hbb
        · exact bot_le
        · exact CoalescedBinSum.Le.inr (hD.le_sSup hb)
      · intro y hy
        have hex : ∃ b ∈ D, b ≠ ⊥ := by
          by_contra hall
          push Not at hall
          exact hbot (le_bot_iff.mp (hD.sSup_le fun b hb ↦ (hall b hb).le))
        obtain ⟨b₀, hb₀D, hb₀⟩ := hex
        have hy₀ : CoalescedBinSum.inr b₀ hb₀ ≤ y := by
          have hmem := hy ⟨b₀, hb₀D, rfl⟩
          dsimp only [] at hmem
          split_ifs at hmem with h
          · exact (hb₀ h).elim
          · exact hmem
        cases hy₀ with
        | inr _ =>
          refine CoalescedBinSum.Le.inr (hD.sSup_le fun b hb ↦ ?_)
          by_cases hbb : b = ⊥
          · rw [hbb]; exact bot_le
          · have hmem := hy ⟨b, hb, rfl⟩
            dsimp only [] at hmem
            split_ifs at hmem
            cases hmem; assumption

/-- Value of `binInr` on a non-bottom element. -/
theorem PointedDCPO.binInr_of_ne_bot (A B : PointedDCPO.{u}) {b : B} (hb : b ≠ ⊥) :
    PointedDCPO.binInr A B b = CoalescedBinSum.inr b hb := by
  classical
  change (if h : b = ⊥ then CoalescedBinSum.bot else CoalescedBinSum.inr b h) = _
  split_ifs with h
  · exact (hb h).elim
  · rfl

/-- Binary coproduct cotupling $[f, g] : A \oplus B \to C$ in `PointedDCPO`. -/
@[expose]
def PointedDCPO.binDesc {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    PointedDCPO.coalescedBinSum A B ⟶ C where
  toFun
    | .bot => ⊥
    | .inl a _ => f a
    | .inr b _ => g b
  map_bot' := rfl
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    by_cases hL : (CoalescedBinSum.leftSlice D).Nonempty
    · obtain ⟨a₀, ha₀, hmem⟩ := hL
      obtain ⟨hne, hsEq⟩ := CoalescedBinSum.sSup_eq_inl_of_directed hD hmem
      rw [hsEq]
      have hdir := CoalescedBinSum.directedOn_leftSlice hD
      have hflub : IsLUB (f '' CoalescedBinSum.leftSlice D)
          (f (sSup (CoalescedBinSum.leftSlice D))) :=
        (CompletePartialOrder.scottContinuous.mp (PointedDCPO.hom_scottContinuous f))
          ⟨a₀, ha₀, hmem⟩ hdir
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        cases x with
        | bot => exact bot_le
        | inl a ha => exact hflub.1 ⟨a, ⟨ha, hx⟩, rfl⟩
        | inr b hb => exact (CoalescedBinSum.not_both_slices hD hmem hx).elim
      · intro y hy
        apply hflub.2
        rintro _ ⟨a, ⟨ha, haD⟩, rfl⟩
        exact hy ⟨.inl a ha, haD, rfl⟩
    · by_cases hR : (CoalescedBinSum.rightSlice D).Nonempty
      · obtain ⟨b₀, hb₀, hmem⟩ := hR
        obtain ⟨hne, hsEq⟩ := CoalescedBinSum.sSup_eq_inr_of_directed hD hmem
        rw [hsEq]
        have hdir := CoalescedBinSum.directedOn_rightSlice hD
        have hglub : IsLUB (g '' CoalescedBinSum.rightSlice D)
            (g (sSup (CoalescedBinSum.rightSlice D))) :=
          (CompletePartialOrder.scottContinuous.mp (PointedDCPO.hom_scottContinuous g))
            ⟨b₀, hb₀, hmem⟩ hdir
        refine ⟨?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          cases x with
          | bot => exact bot_le
          | inl a ha => exact (hL ⟨a, ha, hx⟩).elim
          | inr b hb => exact hglub.1 ⟨b, ⟨hb, hx⟩, rfl⟩
        · intro y hy
          apply hglub.2
          rintro _ ⟨b, ⟨hb, hbD⟩, rfl⟩
          exact hy ⟨.inr b hb, hbD, rfl⟩
      · rw [CoalescedBinSum.sSup_eq_bot_of_empty_slices hL hR]
        refine ⟨?_, fun _ _ ↦ bot_le⟩
        rintro _ ⟨x, hx, rfl⟩
        cases x with
        | bot => exact bot_le
        | inl a ha => exact (hL ⟨a, ha, hx⟩).elim
        | inr b hb => exact (hR ⟨b, hb, hx⟩).elim

@[simp]
lemma PointedDCPO.binDesc_bot {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    PointedDCPO.binDesc f g CoalescedBinSum.bot = ⊥ :=
  rfl

@[simp]
lemma PointedDCPO.binDesc_inl {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (a : A) (ha : a ≠ ⊥) :
    PointedDCPO.binDesc f g (CoalescedBinSum.inl a ha) = f a :=
  rfl

@[simp]
lemma PointedDCPO.binDesc_inr {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (b : B) (hb : b ≠ ⊥) :
    PointedDCPO.binDesc f g (CoalescedBinSum.inr b hb) = g b :=
  rfl

/-- Left universal property for `binDesc`. -/
theorem PointedDCPO.binInl_comp_desc {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    PointedDCPO.binInl A B ≫ PointedDCPO.binDesc f g = f := by
  ext a
  by_cases ha : a = ⊥
  · rw [ha]; simp
  · rw [PointedDCPO.comp_apply, PointedDCPO.binInl_of_ne_bot A B ha, PointedDCPO.binDesc_inl]

/-- Right universal property for `binDesc`. -/
theorem PointedDCPO.binInr_comp_desc {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    PointedDCPO.binInr A B ≫ PointedDCPO.binDesc f g = g := by
  ext b
  by_cases hb : b = ⊥
  · rw [hb]; simp
  · rw [PointedDCPO.comp_apply, PointedDCPO.binInr_of_ne_bot A B hb, PointedDCPO.binDesc_inr]

/-- Uniqueness universal property for `binDesc`. -/
theorem PointedDCPO.binDesc_unique {A B C : PointedDCPO.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (h : PointedDCPO.coalescedBinSum A B ⟶ C)
    (hl : PointedDCPO.binInl A B ≫ h = f) (hr : PointedDCPO.binInr A B ≫ h = g) :
    h = PointedDCPO.binDesc f g := by
  ext x
  cases x with
  | bot => exact PointedDCPO.hom_map_bot h
  | inl a ha =>
    have h1 := DFunLike.congr_fun hl a
    rw [PointedDCPO.comp_apply, PointedDCPO.binInl_of_ne_bot A B ha] at h1
    exact h1
  | inr b hb =>
    have h2 := DFunLike.congr_fun hr b
    rw [PointedDCPO.comp_apply, PointedDCPO.binInr_of_ne_bot A B hb] at h2
    exact h2

/-- Action of binary coalesced sum on morphisms. -/
@[expose]
noncomputable def PointedDCPO.binMap {A₁ A₂ B₁ B₂ : PointedDCPO.{u}}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    PointedDCPO.coalescedBinSum A₁ B₁ ⟶ PointedDCPO.coalescedBinSum A₂ B₂ :=
  PointedDCPO.binDesc (f ≫ PointedDCPO.binInl A₂ B₂) (g ≫ PointedDCPO.binInr A₂ B₂)

end Papers.arxiv_2211_01841
