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
import Mathlib.Order.Fin.Basic

/-!
# New Uninorm Constructions on Bounded Lattices (Theorems `th3.1` and `th3.3`)

Formalizes Theorems `th3.1` (`isUninorm_u1_iff`, `isUninorm_u2_iff`) and `th3.3`
(`isUninorm_u3_iff_sharp`, `isUninorm_u3_of`, `isUninorm_u4_iff_sharp`, `isUninorm_u4_of`) from
Section 3 of Zhen-Yu Xiu and Yu-Xiu Jiang, *New structures for uninorms on bounded lattices*
(`arXiv:2208.06254v2`, `main.tex`). See
`README.md#formalization-notes` for Theorem `th3.3` when `I_e ∪ ]0, e[` or `I_e ∪ ]e, 1[` is
empty.
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section SharedHelpers
private def threeBlock {α : Type*} (S₀ S₁ S₂ : Set α) : Fin 3 → Set α
  | 0 => S₀ | 1 => S₁ | 2 => S₂
private lemma fin3_lt_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) ⦃i j : Fin 3⦄ (hij : i < j) : P i j := by
  have hij' : i.1 < j.1 := hij
  rcases (by omega : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 0 ∧ j.1 = 2) ∨
    (i.1 = 1 ∧ j.1 = 2)) with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  exacts [Fin.ext (b := 0) hi ▸ Fin.ext (b := 1) hj ▸ h01,
    Fin.ext (b := 0) hi ▸ Fin.ext (b := 2) hj ▸ h02,
    Fin.ext (b := 1) hi ▸ Fin.ext (b := 2) hj ▸ h12]
private lemma altAssoc_of_assoc_comm {α : Type*} {f : α → α → α}
    (hass : ∀ x y z, f (f x y) z = f x (f y z)) (hcomm : ∀ x y, f x y = f y x)
    (x y z : α) : f x (f y z) = f (f x y) z ∧ f (f x y) z = f y (f x z) :=
  ⟨(hass x y z).symm, by rw [hass, hcomm x (f y z), hass, hcomm z x]⟩
private lemma subtype_altAssoc {α : Type*} {P : α → Prop}
    {f : {x // P x} → {x // P x} → {x // P x}} {H : α → α → α}
    (hass : ∀ x y z, f (f x y) z = f x (f y z)) (hcomm : ∀ x y, f x y = f y x)
    (hH : ∀ {a b : α}, (ha : P a) → (hb : P b) → H a b = (f ⟨a, ha⟩ ⟨b, hb⟩ : α))
    {x y z : α} (hx : P x) (hy : P y) (hz : P z) :
    H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z) := by
  have hxy : P (H x y) := by rw [hH hx hy]; exact (f ⟨x, hx⟩ ⟨y, hy⟩).2
  have hyz : P (H y z) := by rw [hH hy hz]; exact (f ⟨y, hy⟩ ⟨z, hz⟩).2
  have hxz : P (H x z) := by rw [hH hx hz]; exact (f ⟨x, hx⟩ ⟨z, hz⟩).2
  rw [hH hx hyz, hH hxy hz, hH hy hxz,
    show (⟨H y z, hyz⟩ : {w // P w}) = f ⟨y, hy⟩ ⟨z, hz⟩ from Subtype.ext (hH hy hz),
    show (⟨H x y, hxy⟩ : {w // P w}) = f ⟨x, hx⟩ ⟨y, hy⟩ from Subtype.ext (hH hx hy),
    show (⟨H x z, hxz⟩ : {w // P w}) = f ⟨x, hx⟩ ⟨z, hz⟩ from Subtype.ext (hH hx hz)]
  have h := altAssoc_of_assoc_comm hass hcomm ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
private lemma mono_of_comm_left {α : Type*} [Preorder α] {H : α → α → α}
    (hcomm : ∀ x y, H x y = H y x) (hleft : ∀ ⦃x y : α⦄, x ≤ y → ∀ z, H x z ≤ H y z)
    ⦃x₁ x₂ y₁ y₂ : α⦄ (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : H x₁ y₁ ≤ H x₂ y₂ :=
  (hleft hx y₁).trans (by rw [hcomm x₂ y₁, hcomm x₂ y₂]; exact hleft hy x₂)
private lemma mem_threeBlock_Iio {L : Type*} [PartialOrder L] [OrderTop L] {e w : L}
    (hwe : w ≠ e) (hwt : w ≠ ⊤) :
    w ∈ ⋃ i, threeBlock (Set.Iio e) (incompSet e) (Set.Ioo e ⊤) i := by
  rw [Set.mem_iUnion]
  rcases eq_or_lt_or_mem_incompSet e w with hwle | hwgt | hwinc
  exacts [⟨0, lt_of_le_of_ne hwle hwe⟩, ⟨2, hwgt, lt_top_iff_ne_top.mpr hwt⟩, ⟨1, hwinc⟩]
private lemma assoc_three_blocks_generic {L : Type*} [Lattice L] [OrderTop L] {e : L}
    {H : L → L → L} (hcomm : ∀ a b, H a b = H b a) (A₀ : Set L)
    (h0_closed : ∀ x ∈ A₀, ∀ y ∈ A₀, H x y ∈ A₀)
    (h2_closed : (incompSet e ∪ A₀).Nonempty →
      ∀ x ∈ Set.Ioo e ⊤, ∀ y ∈ Set.Ioo e ⊤, H x y ∈ Set.Ioo e ⊤)
    (h01 : ∀ x ∈ A₀, ∀ y ∈ incompSet e, H x y = y)
    (h02 : ∀ x ∈ A₀, ∀ y ∈ Set.Ioo e ⊤, H x y = x)
    (h12 : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioo e ⊤, H x y = x)
    (h011 : ∀ x ∈ A₀, ∀ y ∈ incompSet e, ∀ z ∈ incompSet e, H x (H y z) = H y z)
    (h112 : ∀ x ∈ incompSet e, ∀ y ∈ incompSet e, ∀ z ∈ Set.Ioo e ⊤, H (H x y) z = H x y)
    (h000 : IsAltAssoc H A₀ A₀ A₀) (h111 : IsAltAssoc H (incompSet e) (incompSet e) (incompSet e))
    (h222 : IsAltAssoc H (Set.Ioo e ⊤) (Set.Ioo e ⊤) (Set.Ioo e ⊤)) :
    ∀ x ∈ ⋃ i, threeBlock A₀ (incompSet e) (Set.Ioo e ⊤) i,
      ∀ y ∈ ⋃ i, threeBlock A₀ (incompSet e) (Set.Ioo e ⊤) i,
      ∀ z ∈ ⋃ i, threeBlock A₀ (incompSet e) (Set.Ioo e ⊤) i, H (H x y) z = H x (H y z) := by
  let A := threeBlock A₀ (incompSet e) (Set.Ioo e ⊤)
  refine associative_of_isAltAssoc_blocks hcomm A ?_ (fin3_lt_cases ?_ ?_ ?_)
    (fin3_lt_cases ?_ ?_ ?_) (fun i ↦ by
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
      exacts [Fin.ext (b := 0) h ▸ h000, Fin.ext (b := 1) h ▸ h111, Fin.ext (b := 2) h ▸ h222])
  · intro i j k hij hjk x hx y hy z hz
    have hi0 : i = 0 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    have hk2 : k = 2 := Fin.ext (by omega)
    subst hi0 hj1 hk2
    rw [h12 y hy z hz, h01 x hx y hy, h02 x hx z hz, h12 y hy z hz, hcomm y x, h01 x hx y hy]
    exact ⟨rfl, rfl⟩
  · exact fun x hx y hy z hz ↦ by
      rw [h01 y hy z hz, h01 _ (h0_closed x hx y hy) z hz, h01 x hx z hz, h01 y hy z hz]
      exact ⟨rfl, rfl⟩
  · exact fun x hx y hy z hz ↦ by
      rw [h02 y hy z hz, h02 _ (h0_closed x hx y hy) z hz, h02 x hx z hz, hcomm y x]
      exact ⟨rfl, rfl⟩
  · exact fun x hx y hy z hz ↦ by
      rw [h12 y hy z hz, h112 x hx y hy z hz, h12 x hx z hz, hcomm y x]; exact ⟨rfl, rfl⟩
  · exact fun x hx y hy z hz ↦ by
      rw [h011 x hx y hy z hz, h01 x hx y hy, h01 x hx z hz]; exact ⟨rfl, rfl⟩
  · exact fun x hx y hy z hz ↦ by
      have hxy := h02 x hx y hy
      rw [h02 x hx _ (h2_closed ⟨x, Or.inr hx⟩ y hy z hz), hxy, h02 x hx z hz, hcomm y x, hxy]
      exact ⟨rfl, rfl⟩
  · exact fun x hx y hy z hz ↦ by
      have hxy := h12 x hx y hy
      rw [h12 x hx _ (h2_closed ⟨x, Or.inl hx⟩ y hy z hz), hxy, h12 x hx z hz, hcomm y x, hxy]
      exact ⟨rfl, rfl⟩
private lemma mono_mid_of_incomp {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    (M : L → Prop) {T : Set.Iic e → Set.Iic e → Set.Iic e} {H : L → L → L}
    (hT : IsLatticeTNorm T) (hcomm : ∀ a b, H a b = H b a) (hneut : ∀ a, H e a = a)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hT_eq : ∀ {a b : L}, (ha : a ≤ e) → (hb : b ≤ e) → H a b = (T ⟨a, ha⟩ ⟨b, hb⟩ : L))
    (h_lt_gt : ∀ x z : L, x < e → e < z → z < ⊤ → H x z = x)
    (h_inc_lt : ∀ x z : L, x ∈ incompSet e → M z → z < e → H x z = x)
    (h_inc_gt : ∀ x z : L, x ∈ incompSet e → e < z → z < ⊤ → H x z = x)
    (h_not_inc : ∀ w z : L, M w → w < ⊤ → w ∉ incompSet e → z ∈ incompSet e → H w z = z)
    (h_inc_mono : ∀ x y z : L, x ≤ y → x ∈ incompSet e → y ∈ incompSet e → z ∈ incompSet e →
      H x z ≤ H y z)
    (h_inc_ge : ∀ y z : L, y ∈ incompSet e → z ∈ incompSet e → z ≤ H y z)
    (h_ge_gt_mono : ∀ x y z : L, x ≤ y → e ≤ x → y < ⊤ → e < z → z < ⊤ → H x z ≤ H y z)
    (h_ge_gt_le : ∀ y z : L, e ≤ y → y < ⊤ → e < z → z < ⊤ → y ≤ H y z)
    ⦃x y : L⦄ (hxy : x ≤ y) (hxM : M x) (hyM : M y) (hx_top : x < ⊤) (hy_top : y < ⊤)
    {z : L} (hzM : M z) (hz_top : z < ⊤) : H x z ≤ H y z := by
  rcases eq_or_lt_or_mem_incompSet e z with hzle | hzgt | hzinc
  · rcases eq_or_lt_of_le hzle with hze | hzlt
    · rw [hze, hcomm x e, hcomm y e, hneut x, hneut y]; exact hxy
    · rcases eq_or_lt_or_mem_incompSet e y with hyle | hygt | hyinc
      · rw [hT_eq (hxy.trans hyle) hzle, hT_eq hyle hzle]; exact hT.mono hxy le_rfl
      · rw [hcomm y z, h_lt_gt z y hzlt hygt hy_top]
        rcases eq_or_lt_or_mem_incompSet e x with hxle | hxgt | hxinc
        · rw [hT_eq hxle hzle]; exact hT.le_right ⟨x, hxle⟩ ⟨z, hzle⟩
        · rw [hcomm x z, h_lt_gt z x hzlt hxgt hx_top]
        · exact absurd hxy (h_incomp x hxinc y ⟨le_of_lt hygt, hy_top⟩).1
      · rw [h_inc_lt y z hyinc hzM hzlt]
        rcases eq_or_lt_or_mem_incompSet e x with hxle | hxgt | hxinc
        · rw [hT_eq hxle hzle]
          exact (show (T ⟨x, hxle⟩ ⟨z, hzle⟩ : L) ≤ x from hT.le_left _ _).trans hxy
        · exact absurd ((le_of_lt hxgt).trans hxy) hyinc.2
        · rw [h_inc_lt x z hxinc hzM hzlt]; exact hxy
  · have h_not_ge : ∀ {w : L}, ¬ e ≤ w → H w z = w := fun {w} hnw ↦ by
      rcases eq_or_lt_or_mem_incompSet e w with hwle | hwgt | hwinc
      · exact h_lt_gt w z (lt_of_le_of_ne hwle (fun h ↦ hnw (le_of_eq h.symm))) hzgt hz_top
      · exact absurd (le_of_lt hwgt) hnw
      · exact h_inc_gt w z hwinc hzgt hz_top
    by_cases hex : e ≤ x
    · exact h_ge_gt_mono x y z hxy hex hy_top hzgt hz_top
    · rw [h_not_ge hex]
      by_cases hey : e ≤ y
      · exact hxy.trans (h_ge_gt_le y z hey hy_top hzgt hz_top)
      · rw [h_not_ge hey]; exact hxy
  · by_cases hxinc : x ∈ incompSet e
    · rcases eq_or_lt_or_mem_incompSet e y with hyle | hygt | hyinc
      · exact absurd (hxy.trans hyle) hxinc.1
      · exact absurd hxy (h_incomp x hxinc y ⟨le_of_lt hygt, hy_top⟩).1
      · exact h_inc_mono x y z hxy hxinc hyinc hzinc
    · rw [h_not_inc x z hxM hx_top hxinc hzinc]
      by_cases hyinc : y ∈ incompSet e
      · exact h_inc_ge y z hyinc hzinc
      · rw [h_not_inc y z hyM hy_top hyinc hzinc]
private lemma dual_incomp_Ico {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ∀ x ∈ incompSet (OrderDual.toDual e), ∀ y ∈ Set.Ico (OrderDual.toDual e) ⊤,
      ¬ x ≤ y ∧ ¬ y ≤ x :=
  fun x hx y hy ↦ (h_incomp (OrderDual.ofDual x) (mem_incompSet_ofDual_iff.mp hx)
    (OrderDual.ofDual y) ⟨hy.2, hy.1⟩).symm
private lemma dual_tNorm_lt_top {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    {T : Set.Iic e → Set.Iic e → Set.Iic e} (x y : Set.Ici (OrderDual.toDual e)) :
    (tNormToDualConorm e T x y : OrderDual L) < ⊤ ↔
      ⊥ < (T ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L) := by
  rw [coe_tNormToDualConorm]; exact OrderDual.toDual_lt_toDual
private lemma dual_tConorm_pos {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (x y : Set.Iic (OrderDual.toDual e)) :
    ⊥ < (tConormToDualTNorm e S x y : OrderDual L) ↔
      (S ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ : L) < ⊤ := by
  rw [coe_tConormToDualTNorm]; exact OrderDual.toDual_lt_toDual
end SharedHelpers

section U1Helpers
variable {L : Type*} [Lattice L] [BoundedOrder L]
variable {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}

private lemma u1_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    u1 e T S x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp only [u1_apply, hx, hy, and_self, ↓reduceDIte]
private lemma u1_of_ge_ge (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    {x y : L} (hx : e ≤ x) (hy : e ≤ y) : u1 e T S x y = (S ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical
  rw [u1_apply]
  by_cases hle : x ≤ e ∧ y ≤ e
  · have h1 : (⟨x, hle.1⟩ : Set.Iic e) = ⊤ ∧ (⟨y, hle.2⟩ : Set.Iic e) = ⊤ :=
      ⟨Subtype.ext (le_antisymm hle.1 hx), Subtype.ext (le_antisymm hle.2 hy)⟩
    have h2 : (⟨x, hx⟩ : Set.Ici e) = ⊥ ∧ (⟨y, hy⟩ : Set.Ici e) = ⊥ :=
      ⟨Subtype.ext (le_antisymm hle.1 hx), Subtype.ext (le_antisymm hle.2 hy)⟩
    simp only [hle, and_self, ↓reduceDIte, h1.1, h1.2, h2.1, h2.2, hT.top_left, hS.bot_left]; rfl
  · simp only [hle, ↓reduceDIte, hx, hy, and_self]
private lemma u1_of_incomp_left {x y : L} (hx : x ∈ incompSet e) (hy : (e ≤ y ∧ y < ⊤) ∨ y < e) :
    u1 e T S x y = x := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hx.1 h.1
  have h2 : ¬ (e ≤ x ∧ e ≤ y) := fun h ↦ hx.2 h.1
  simp only [u1_apply, h1, h2, ↓reduceDIte, hx, hy, and_self, ↓reduceIte]
private lemma u1_of_incomp_right {x y : L} (hx : (e ≤ x ∧ x < ⊤) ∨ x < e) (hy : y ∈ incompSet e) :
    u1 e T S x y = y := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hy.1 h.2
  have h2 : ¬ (e ≤ x ∧ e ≤ y) := fun h ↦ hy.2 h.2
  have h3 : ¬ (x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ y < e)) := fun h ↦
    hx.elim (fun h' ↦ h.1.2 h'.1) (fun h' ↦ h.1.1 h'.le)
  simp only [u1_apply, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hx, hy, and_self]
private lemma u1_of_incomp_incomp {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    u1 e T S x y = x ⊔ y := by
  classical
  rw [u1_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [absurd c1.1 hx.1, absurd c2.1 hx.2,
    c3.2.elim (fun h ↦ absurd h.1 hy.2) (fun h ↦ absurd (le_of_lt h) hy.1),
    c4.1.elim (fun h ↦ absurd h.1 hx.2) (fun h ↦ absurd (le_of_lt h) hx.1),
    rfl, absurd (Or.inl ⟨hx, hy⟩) c5]
private lemma u1_top_left (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (a : L) : u1 e T S ⊤ a = ⊤ := by
  classical
  by_cases ha : e ≤ a
  · rw [u1_of_ge_ge hT hS le_top ha]; exact congrArg Subtype.val (hS.top_left ⟨a, ha⟩)
  · rw [u1_apply]; split_ifs with c1 c2 c3 c4 c5
    exacts [absurd (top_le_iff.mp c1.1) he1, absurd c2.2 ha, absurd c3.1 (not_top_mem_incompSet e),
      c4.1.elim (fun h ↦ absurd h.2 (lt_irrefl ⊤)) (fun h ↦ absurd (top_le_iff.mp h.le) he1),
      top_sup_eq a, False.elim (by
        rcases eq_or_lt_or_mem_incompSet e a with hale | halt | hainc
        · exact c5 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, lt_of_le_of_ne hale (fun h ↦ ha h.ge)⟩))))
        · exact ha halt.le
        · exact c5 (Or.inr (Or.inr (Or.inl ⟨rfl, hainc⟩))))]
private lemma u1_of_lt_Ioo {x y : L} (hx : x < e) (hy : e < y) (hyt : y < ⊤) :
    u1 e T S x y = x := by
  classical
  rw [u1_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [absurd c1.2 (not_le_of_gt hy), absurd c2.1 (not_le_of_gt hx), absurd hx.le c3.1.1,
    absurd hy.le c4.2.2, by rcases c5 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> (first
      | exact absurd hx.le h.1 | exact absurd h hyt.ne
      | exact absurd h (hx.trans (hy.trans hyt)).ne),
    inf_of_le_left (hx.le.trans hy.le)]
private lemma u1_comm (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) (x y : L) :
    u1 e T S x y = u1 e T S y x := by
  classical
  by_cases h1 : x ≤ e ∧ y ≤ e
  · rw [u1_of_le_le h1.1 h1.2, u1_of_le_le h1.2 h1.1]; exact congrArg Subtype.val (hT.comm _ _)
  · by_cases h2 : e ≤ x ∧ e ≤ y
    · rw [u1_of_ge_ge hT hS h2.1 h2.2, u1_of_ge_ge hT hS h2.2 h2.1]
      exact congrArg Subtype.val (hS.comm _ _)
    · by_cases h3 : x ∈ incompSet e ∧ ((e ≤ y ∧ y < ⊤) ∨ y < e)
      · rw [u1_of_incomp_left h3.1 h3.2, u1_of_incomp_right h3.2 h3.1]
      · by_cases h4 : ((e ≤ x ∧ x < ⊤) ∨ x < e) ∧ y ∈ incompSet e
        · rw [u1_of_incomp_right h4.1 h4.2, u1_of_incomp_left h4.2 h4.1]
        · simp only [u1_apply, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte,
            show ¬ (y ≤ e ∧ x ≤ e) from fun h ↦ h1 ⟨h.2, h.1⟩,
            show ¬ (e ≤ y ∧ e ≤ x) from fun h ↦ h2 ⟨h.2, h.1⟩,
            show ¬ (y ∈ incompSet e ∧ ((e ≤ x ∧ x < ⊤) ∨ x < e)) from fun h ↦ h4 ⟨h.2, h.1⟩,
            show ¬ (((e ≤ y ∧ y < ⊤) ∨ y < e) ∧ x ∈ incompSet e) from fun h ↦ h3 ⟨h.2, h.1⟩]
          refine if_congr ?_ (sup_comm x y) (inf_comm x y)
          constructor <;> rintro (h | h | h | h | h) <;>
            simp only [h.1, h.2, and_self, or_true, true_or]
private lemma u1_neut_left (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) (x : L) :
    u1 e T S e x = x := by
  rcases eq_or_lt_or_mem_incompSet e x with hle | hgt | hinc
  · rw [u1_of_le_le le_rfl hle]; exact congrArg Subtype.val (hT.top_left ⟨x, hle⟩)
  · rw [u1_of_ge_ge hT hS le_rfl hgt.le]; exact congrArg Subtype.val (hS.bot_left ⟨x, hgt.le⟩)
  · exact u1_of_incomp_right
      (Or.inl ⟨le_rfl, lt_top_iff_ne_top.mpr (fun h ↦ hinc.1 (h ▸ le_top))⟩) hinc
private lemma u1_mono (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ∀ ⦃x₁ x₂ y₁ y₂ : L⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → u1 e T S x₁ y₁ ≤ u1 e T S x₂ y₂ := by
  have hcomm := u1_comm hT hS
  refine mono_of_comm_left hcomm ?_
  intro x y hxy z
  by_cases hyt : y = ⊤
  · subst hyt; rw [u1_top_left he1 hT hS z]; exact le_top
  · by_cases hzt : z = ⊤
    · subst hzt; rw [hcomm x ⊤, hcomm y ⊤, u1_top_left he1 hT hS x, u1_top_left he1 hT hS y]
    · have hyt' := lt_top_iff_ne_top.mpr hyt
      have hzt' := lt_top_iff_ne_top.mpr hzt
      have hxt' := lt_of_le_of_lt hxy hyt'
      refine mono_mid_of_incomp (fun w ↦ w < ⊤) hT hcomm (u1_neut_left hT hS) h_incomp
        u1_of_le_le (fun _ _ ↦ u1_of_lt_Ioo) (fun _ _ hx _ hz ↦ u1_of_incomp_left hx (Or.inr hz))
        (fun _ _ hx hy hyt ↦ u1_of_incomp_left hx (Or.inl ⟨hy.le, hyt⟩))
        (fun w z _ hwt hw hz ↦ by
          rcases eq_or_lt_or_mem_incompSet e w with hle | hgt | hi
          · exact (eq_or_lt_of_le hle).elim
              (fun he ↦ u1_of_incomp_right (Or.inl ⟨he ▸ le_rfl, he ▸ hwt⟩) hz)
              (fun hlt ↦ u1_of_incomp_right (Or.inr hlt) hz)
          · exact u1_of_incomp_right (Or.inl ⟨hgt.le, hwt⟩) hz
          · exact absurd hi hw)
        (fun a b c hab ha hb hc ↦ by
          rw [u1_of_incomp_incomp ha hc, u1_of_incomp_incomp hb hc]; exact sup_le_sup_right hab c)
        (fun b c hb hc ↦ by rw [u1_of_incomp_incomp hb hc]; exact le_sup_right)
        (fun a b c hab ha _ hc _ ↦ by
          rw [u1_of_ge_ge hT hS ha hc.le, u1_of_ge_ge hT hS (ha.trans hab) hc.le]
          exact hS.mono (show (⟨a, ha⟩ : Set.Ici e) ≤ ⟨b, ha.trans hab⟩ from hab) le_rfl)
        (fun b c hb _ hc _ ↦ by
          rw [u1_of_ge_ge hT hS hb hc.le]; exact hS.left_le ⟨b, hb⟩ ⟨c, hc.le⟩)
        hxy hxt' hyt' hxt' hyt' hzt' hzt'
private lemma u1_assoc_blocks (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hS_lt : ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) :
    ∀ x y z : L, u1 e T S (u1 e T S x y) z = u1 e T S x (u1 e T S y z) := by
  have hcomm := u1_comm hT hS
  have hneut := u1_neut_left hT hS
  have htop := u1_top_left he1 hT hS
  refine assoc_of_ne_neut_top hcomm hneut htop ?_
  have h_sup_ne : ∀ {x y z : L}, x ∈ incompSet e → y ∈ incompSet e →
      ((e ≤ z ∧ z < ⊤) ∨ z < e) → u1 e T S z (x ⊔ y) = x ⊔ y := fun hx hy hz ↦
    (sup_mem_incompSet_or_eq_top h_incomp hx hy).elim (u1_of_incomp_right hz)
      (fun h ↦ by rw [h, hcomm _ ⊤, htop _])
  have h_sup_inc : ∀ {x y z : L}, x ∈ incompSet e → y ∈ incompSet e →
      z ∈ incompSet e → u1 e T S z (x ⊔ y) = z ⊔ (x ⊔ y) := fun hx hy hz ↦
    (sup_mem_incompSet_or_eq_top h_incomp hx hy).elim (u1_of_incomp_incomp hz)
      (fun h ↦ by rw [h, hcomm _ ⊤, htop _, sup_top_eq])
  intro x y z hxe hxt hye hyt hze hzt
  refine assoc_three_blocks_generic hcomm (Set.Iio e)
    (fun a ha b hb ↦ by
      rw [u1_of_le_le ha.le hb.le]
      exact (show (T ⟨a, ha.le⟩ ⟨b, hb.le⟩ : L) ≤ a from hT.le_left _ _).trans_lt ha)
    (fun _ a ha b hb ↦ by
      rw [u1_of_ge_ge hT hS ha.1.le hb.1.le]
      exact ⟨ha.1.trans_le (hS.left_le ⟨a, ha.1.le⟩ _), hS_lt ⟨a, ha.1.le⟩ ⟨b, hb.1.le⟩ ha.2 hb.2⟩)
    (fun _ hx _ hy ↦ u1_of_incomp_right (Or.inr hx) hy)
    (fun _ hx _ hy ↦ u1_of_lt_Ioo hx hy.1 hy.2)
    (fun _ hx _ hy ↦ u1_of_incomp_left hx (Or.inl ⟨hy.1.le, hy.2⟩))
    (fun _ hx _ hy _ hz ↦ by rw [u1_of_incomp_incomp hy hz, h_sup_ne hy hz (Or.inr hx)])
    (fun a ha b hb _ hc ↦ by
      rw [u1_of_incomp_incomp ha hb, hcomm (a ⊔ b) _]
      exact h_sup_ne ha hb (Or.inl ⟨hc.1.le, hc.2⟩))
    (fun a ha b hb c hc ↦ subtype_altAssoc hT.assoc hT.comm u1_of_le_le ha.le hb.le hc.le)
    (fun a ha b hb c hc ↦ by
      rw [u1_of_incomp_incomp hb hc, h_sup_inc hb hc ha, u1_of_incomp_incomp ha hb,
        hcomm (a ⊔ b) c, h_sup_inc ha hb hc, u1_of_incomp_incomp ha hc, h_sup_inc ha hc hb,
        sup_comm c (a ⊔ b)]
      exact altAssoc_of_assoc_comm sup_assoc sup_comm a b c)
    (fun a ha b hb c hc ↦
      subtype_altAssoc hS.assoc hS.comm (u1_of_ge_ge hT hS) ha.1.le hb.1.le hc.1.le)
    x (mem_threeBlock_Iio hxe hxt) y (mem_threeBlock_Iio hye hyt) z (mem_threeBlock_Iio hze hzt)
end U1Helpers

section Th31
/-- **Theorem `th3.1(i)` ($U_1$)**: Let $e \in L \setminus \{\bot, \top\}$, $T_e$ a $t$-norm on
$[0, e]$, and $S_e$ a $t$-conorm on $[e, 1]$, and assume every $x \in I_e$ is incomparable with
every $y \in [e, \top)$. Then `u1 e T S` is a uninorm with neutral element $e$ iff
$S_e(x, y) < \top$ for all $x, y \in [e, \top)$. -/
theorem isUninorm_u1_iff {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u1 e T S) ↔
      ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤ := by
  constructor
  · intro hU x y hx hy
    by_contra hnot
    have htop_eq : (S x y : L) = ⊤ := by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)
    have hxe : e < (x : L) := lt_of_le_of_ne x.2 fun heq ↦ by
      rw [show x = ⊥ from Subtype.ext heq.symm, hS.bot_left] at htop_eq; exact hy.ne htop_eq
    have hye : e < (y : L) := lt_of_le_of_ne y.2 fun heq ↦ by
      rw [show y = ⊥ from Subtype.ext heq.symm, hS.bot_right] at htop_eq; exact hx.ne htop_eq
    have heb : (⊥ : L) < e := bot_lt_iff_ne_bot.mpr he0
    have hL : u1 e T S (u1 e T S x y) ⊥ = ⊤ := by
      rw [u1_of_ge_ge hT hS x.2 y.2, htop_eq, u1_top_left he1 hT hS ⊥]
    have hR : u1 e T S x (u1 e T S y ⊥) = ⊥ := by
      rw [u1_comm hT hS (y : L) ⊥, u1_of_lt_Ioo heb hye hy,
        u1_comm hT hS (x : L) ⊥, u1_of_lt_Ioo heb hxe hx]
    exact ne_of_gt (heb.trans (lt_top_iff_ne_top.mpr he1))
      (hL.symm.trans ((hU.assoc (x : L) (y : L) ⊥).trans hR))
  · intro hS_lt; exact ⟨u1_assoc_blocks he1 hT hS h_incomp hS_lt, u1_comm hT hS,
      u1_mono he1 hT hS h_incomp, u1_neut_left hT hS⟩
/-- **Theorem `th3.1(ii)` ($U_2$)**: Order-dual of `isUninorm_u1_iff`. -/
theorem isUninorm_u2_iff {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u2 e T S) ↔
      ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L) := by
  rw [← isUninorm_dualOp_iff, dualOp_u2 hT hS,
    isUninorm_u1_iff (e := OrderDual.toDual e) he1 he0
      (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
      (isLatticeTConorm_tNormToDualConorm_iff.mpr hT) (dual_incomp_Ico h_incomp)]
  exact ⟨fun h x y hx hy ↦
      (dual_tNorm_lt_top ⟨OrderDual.toDual x.1, x.2⟩ ⟨OrderDual.toDual y.1, y.2⟩).mp
        (h ⟨OrderDual.toDual x.1, x.2⟩ ⟨OrderDual.toDual y.1, y.2⟩ hx hy),
    fun h x y hx hy ↦ (dual_tNorm_lt_top x y).mpr
      (h ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ hx hy)⟩
end Th31
section U3Helpers
variable {L : Type*} [Lattice L] [BoundedOrder L]
variable {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
private lemma u3_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    u3 e T R x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp only [u3_apply, hx, hy, and_self, ↓reduceDIte]
private lemma u3_of_incomp_mid {x y : L} (hx : x ∈ incompSet e)
    (hy : (⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤)) : u3 e T R x y = x := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hx.1 h.1
  simp only [u3_apply, h1, ↓reduceDIte, hx, hy, and_self, ↓reduceIte]
private lemma u3_of_mid_incomp {x y : L} (hx : (⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤))
    (hy : y ∈ incompSet e) : u3 e T R x y = y := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hy.1 h.2
  have h2 : ¬ (x ∈ incompSet e ∧ ((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤))) := fun h ↦
    hx.elim (fun h' ↦ h.1.1 h'.2) (fun h' ↦ h.1.2 h'.1.le)
  simp only [u3_apply, h1, h2, ↓reduceDIte, ↓reduceIte, hx, hy, and_self]
private lemma u3_of_incomp_incomp {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    u3 e T R x y = R x y := by
  classical
  rw [u3_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [absurd c1.1 hx.1,
    c2.2.elim (fun h ↦ absurd h.2 hy.1) (fun h ↦ absurd h.1.le hy.2),
    c3.1.elim (fun h ↦ absurd h.2 hx.1) (fun h ↦ absurd h.1.le hx.2),
    rfl, absurd (Or.inl ⟨hx, hy⟩) c4, absurd (Or.inl ⟨hx, hy⟩) c4]
private lemma u3_of_gt_gt {x y : L} (hx : e < x) (hy : e < y) : u3 e T R x y = R x y := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ not_le_of_gt hx h.1
  have h2 : x ∉ incompSet e := fun h ↦ h.2 hx.le
  have h3 : y ∉ incompSet e := fun h ↦ h.2 hy.le
  simp only [u3_apply, h1, ↓reduceDIte, h2, false_and, ↓reduceIte, h3, and_false, hx, hy,
    and_self, or_true]
private lemma u3_of_e_gt {y : L} (hy : e < y) : u3 e T R e y = y := by
  classical
  rw [u3_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [absurd c1.2 (not_le_of_gt hy), absurd c2.1 (not_mem_incompSet_self e),
    c3.1.elim (fun _ ↦ rfl) (fun h ↦ absurd h.1 (lt_irrefl e)),
    c4.elim (fun h ↦ absurd h.1 (not_mem_incompSet_self e)) (fun h ↦ absurd h.1 (lt_irrefl e)),
    sup_of_le_right hy.le,
    absurd (mem_dPrimeSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩)))))) c5]
private lemma u3_of_Ioo_Ioo {x y : L} (hxe : x < e) (hey : e < y) (hyt : y < ⊤) :
    u3 e T R x y = x := by
  classical
  rw [u3_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [absurd c1.2 (not_le_of_gt hey), absurd hxe.le c2.1.1, absurd hey.le c3.2.2,
    c4.elim (fun h ↦ absurd hxe.le h.1.1) (fun h ↦ absurd hxe.le (not_le_of_gt h.1)),
    by exfalso; rcases mem_dPrimeSet_iff.mp c5 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ <;> (first
      | exact h.1 hxe.le | exact h.2 hey.le | exact hyt.ne h
      | exact (hxe.trans (hey.trans hyt)).ne h | exact not_le_of_gt hxe h.le | exact hxe.ne h),
    inf_of_le_left (hxe.le.trans hey.le)]
private lemma u3_comm (hT : IsLatticeTNorm T) (hR : IsTSubconorm R) (x y : L) :
    u3 e T R x y = u3 e T R y x := by
  classical
  by_cases h1 : x ≤ e ∧ y ≤ e
  · rw [u3_of_le_le h1.1 h1.2, u3_of_le_le h1.2 h1.1]; exact congrArg Subtype.val (hT.comm _ _)
  · by_cases h2 : x ∈ incompSet e ∧ ((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤))
    · rw [u3_of_incomp_mid h2.1 h2.2, u3_of_mid_incomp h2.2 h2.1]
    · by_cases h3 : ((⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤)) ∧ y ∈ incompSet e
      · rw [u3_of_mid_incomp h3.1 h3.2, u3_of_incomp_mid h3.2 h3.1]
      · simp only [u3_apply, h1, h2, h3, ↓reduceDIte, ↓reduceIte,
          show ¬ (y ≤ e ∧ x ≤ e) from fun h ↦ h1 ⟨h.2, h.1⟩,
          show ¬ (y ∈ incompSet e ∧ ((⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤))) from fun h ↦ h3 ⟨h.2, h.1⟩,
          show ¬ (((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤)) ∧ x ∈ incompSet e) from fun h ↦ h2 ⟨h.2, h.1⟩]
        exact if_congr (by simp only [and_comm]) (hR.comm x y)
          (if_congr mem_dPrimeSet_comm (sup_comm x y) (inf_comm x y))
private lemma u3_neut_left (hT : IsLatticeTNorm T) (a : L) : u3 e T R e a = a := by
  rcases eq_or_lt_or_mem_incompSet e a with hale | halt | hainc
  · rw [u3_of_le_le le_rfl hale]; exact congrArg Subtype.val (hT.top_left ⟨a, hale⟩)
  · exact u3_of_e_gt halt
  · exact u3_of_mid_incomp
      (Or.inl ⟨bot_lt_iff_ne_bot.mpr (fun h ↦ hainc.2 (h ▸ bot_le)), le_rfl⟩) hainc
private lemma u3_bot_left (he0 : e ≠ ⊥) (hT : IsLatticeTNorm T) (a : L) : u3 e T R ⊥ a = ⊥ := by
  classical
  have hbt : (⊥ : L) < ⊤ := (bot_lt_iff_ne_bot.mpr he0).trans_le le_top
  rw [u3_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [by rw [show (⟨⊥, c1.1⟩ : Set.Iic e) = ⊥ from rfl, hT.bot_left]; rfl,
    absurd c2.1 (not_bot_mem_incompSet e),
    c3.1.elim (fun h ↦ absurd h.1 (not_lt_of_ge bot_le))
      (fun h ↦ absurd h.1 (not_lt_of_ge bot_le)),
    c4.elim (fun h ↦ absurd h.1 (not_bot_mem_incompSet e))
      (fun h ↦ absurd h.1 (not_lt_of_ge bot_le)),
    by exfalso; rcases mem_dPrimeSet_iff.mp c5 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ <;> (first
      | exact not_bot_mem_incompSet e h | exact hbt.ne h | exact lt_irrefl ⊥ h
      | exact not_lt_of_ge bot_le h | exact he0 h.symm),
    bot_inf_eq a]
private lemma u3_top_left (he1 : e ≠ ⊤) (hR : IsTSubconorm R) {a : L} (ha : a ≠ ⊥) :
    u3 e T R ⊤ a = ⊤ := by
  classical
  rw [u3_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [absurd (top_le_iff.mp c1.1) he1, absurd c2.1 (not_top_mem_incompSet e),
    c3.1.elim (fun h ↦ absurd (top_le_iff.mp h.2) he1) (fun h ↦ absurd h.2 (lt_irrefl ⊤)),
    c4.elim (fun h ↦ absurd h.1 (not_top_mem_incompSet e)) (fun _ ↦ hR.top_left a),
    top_sup_eq a, False.elim (by
      rcases eq_or_lt_or_mem_incompSet e a with hale | halt | hainc
      · exact c5 (mem_dPrimeSet_iff.mpr ((eq_or_lt_of_le hale).elim
          (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_top_iff_ne_top.mpr he1, h⟩)))))
          (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, bot_lt_iff_ne_bot.mpr ha, h⟩))))))
      · exact c4 (Or.inr ⟨lt_top_iff_ne_top.mpr he1, halt⟩)
      · exact c5 (mem_dPrimeSet_iff.mpr (Or.inr (Or.inl ⟨rfl, hainc⟩))))]
private lemma u3_ne_bot (hR : IsTSubconorm R)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    {a b : L} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : u3 e T R a b ≠ ⊥ := by
  classical
  have hab := bot_lt_iff_ne_bot.mpr ha
  have hbb := bot_lt_iff_ne_bot.mpr hb
  rw [u3_apply]; split_ifs with c1 c2 c3 c4 c5
  exacts [ne_of_gt (hT_pos ⟨a, c1.1⟩ ⟨b, c1.2⟩ hab hbb), ha, hb,
    ne_of_gt (hab.trans_le (hR.left_le a b)), ne_of_gt (hab.trans_le le_sup_left),
    fun hinf ↦ by
      have hcases : a ≤ b ∨ b ≤ a := by
        rcases eq_or_lt_or_mem_incompSet e a with hae | hagt | hainc <;>
          rcases eq_or_lt_or_mem_incompSet e b with hbe | hbgt | hbinc
        · exact absurd ⟨hae, hbe⟩ c1
        · exact Or.inl (hae.trans hbgt.le)
        · exact absurd ⟨Or.inl ⟨hab, hae⟩, hbinc⟩ c3
        · exact Or.inr (hbe.trans hagt.le)
        · exact absurd (Or.inr ⟨hagt, hbgt⟩) c4
        · by_cases hat : a = ⊤
          · subst hat; exact absurd (mem_dPrimeSet_iff.mpr (Or.inr (Or.inl ⟨rfl, hbinc⟩))) c5
          · exact absurd ⟨Or.inr ⟨hagt, lt_top_iff_ne_top.mpr hat⟩, hbinc⟩ c3
        · exact absurd ⟨hainc, Or.inl ⟨hbb, hbe⟩⟩ c2
        · by_cases hbt : b = ⊤
          · subst hbt; exact absurd (mem_dPrimeSet_iff.mpr (Or.inl ⟨hainc, rfl⟩)) c5
          · exact absurd ⟨hainc, Or.inr ⟨hbgt, lt_top_iff_ne_top.mpr hbt⟩⟩ c2
        · exact absurd (Or.inl ⟨hainc, hbinc⟩) c4
      rcases hcases with h | h
      · rw [inf_of_le_left h] at hinf; exact ha hinf
      · rw [inf_of_le_right h] at hinf; exact hb hinf]
private lemma u3_mono (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T) (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ∀ ⦃x₁ x₂ y₁ y₂ : L⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → u3 e T R x₁ y₁ ≤ u3 e T R x₂ y₂ := by
  have hcomm := u3_comm hT hR
  refine mono_of_comm_left hcomm ?_
  intro x y hxy z
  by_cases hxb : x = ⊥
  · subst hxb; rw [u3_bot_left he0 hT z]; exact bot_le
  · by_cases hzb : z = ⊥
    · subst hzb; rw [hcomm x ⊥, hcomm y ⊥, u3_bot_left he0 hT x, u3_bot_left he0 hT y]
    · by_cases hyt : y = ⊤
      · subst hyt; rw [u3_top_left he1 hR hzb]; exact le_top
      · have hyb : y ≠ ⊥ := fun h ↦ hxb (le_antisymm (hxy.trans (le_of_eq h)) bot_le)
        by_cases hzt : z = ⊤
        · subst hzt; rw [hcomm x ⊤, hcomm y ⊤, u3_top_left he1 hR hxb, u3_top_left he1 hR hyb]
        · have hyt' := lt_top_iff_ne_top.mpr hyt
          have hxM : ⊥ < x ∧ x < ⊤ := ⟨bot_lt_iff_ne_bot.mpr hxb, lt_of_le_of_lt hxy hyt'⟩
          have hyM : ⊥ < y ∧ y < ⊤ := ⟨bot_lt_iff_ne_bot.mpr hyb, hyt'⟩
          have hzM : ⊥ < z ∧ z < ⊤ := ⟨bot_lt_iff_ne_bot.mpr hzb, lt_top_iff_ne_top.mpr hzt⟩
          refine mono_mid_of_incomp (fun w ↦ ⊥ < w ∧ w < ⊤) hT hcomm (u3_neut_left hT) h_incomp
            u3_of_le_le (fun _ _ ↦ u3_of_Ioo_Ioo)
            (fun _ _ hx hz hzlt ↦ u3_of_incomp_mid hx (Or.inl ⟨hz.1, hzlt.le⟩))
            (fun _ _ hx hy hyt ↦ u3_of_incomp_mid hx (Or.inr ⟨hy, hyt⟩))
            (fun w z hM _ hw hz ↦ by
              rcases eq_or_lt_or_mem_incompSet e w with hle | hgt | hi
              · exact u3_of_mid_incomp (Or.inl ⟨hM.1, hle⟩) hz
              · exact u3_of_mid_incomp (Or.inr ⟨hgt, hM.2⟩) hz
              · exact absurd hi hw)
            (fun a b c hab ha hb hc ↦
              u3_of_incomp_incomp ha hc ▸ u3_of_incomp_incomp hb hc ▸ hR.mono hab le_rfl)
            (fun b c hb hc ↦ u3_of_incomp_incomp hb hc ▸ hR.right_le b c)
            (fun a b c hab ha _ hc _ ↦ (eq_or_lt_of_le ha).elim
              (fun hae ↦ (eq_or_lt_of_le (ha.trans hab)).elim
                (fun hbe ↦ by rw [← hae, ← hbe])
                (fun hbgt ↦ by
                  rw [← hae, u3_neut_left hT c, u3_of_gt_gt hbgt hc]; exact hR.right_le b c))
              (fun hagt ↦ by
                rw [u3_of_gt_gt hagt hc, u3_of_gt_gt (hagt.trans_le hab) hc]
                exact hR.mono hab le_rfl))
            (fun b c hb _ hc _ ↦ (eq_or_lt_of_le hb).elim
              (fun h ↦ by rw [← h, u3_neut_left hT c]; exact hc.le)
              (fun h ↦ by rw [u3_of_gt_gt h hc]; exact hR.left_le b c))
            hxy hxM hyM hxM.2 hyM.2 hzM hzM.2
private lemma u3_assoc_blocks (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    (hT : IsLatticeTNorm T) (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    (hR_lt : (incompSet e ∪ Set.Ioo ⊥ e).Nonempty →
      ∀ x ∈ Set.Ioo e ⊤, ∀ y ∈ Set.Ioo e ⊤, R x y < ⊤) :
    ∀ x y z : L, u3 e T R (u3 e T R x y) z = u3 e T R x (u3 e T R y z) := by
  have hcomm := u3_comm hT hR
  have htop : ∀ a, a ≠ ⊥ → u3 e T R ⊤ a = ⊤ := fun a ha ↦ u3_top_left he1 hR ha
  refine assoc_of_ne_neut_bot_top hcomm (u3_neut_left hT) (u3_bot_left he0 hT) htop
    (fun a b ha hb ↦ u3_ne_bot hR hT_pos ha hb) ?_
  have hunion : ∀ w : L, w ≠ ⊥ → w ≠ e → w ≠ ⊤ →
      w ∈ ⋃ i, threeBlock (Set.Ioo ⊥ e) (incompSet e) (Set.Ioo e ⊤) i := fun w hwb hwe hwt ↦
    Set.mem_iUnion.mpr (by
      rcases eq_or_lt_or_mem_incompSet e w with hwle | hwgt | hwinc
      exacts [⟨0, bot_lt_iff_ne_bot.mpr hwb, lt_of_le_of_ne hwle hwe⟩,
        ⟨2, hwgt, lt_top_iff_ne_top.mpr hwt⟩, ⟨1, hwinc⟩])
  have h_incomp_R_mid : ∀ {x y z : L}, x ∈ incompSet e → y ∈ incompSet e →
      ((⊥ < z ∧ z ≤ e) ∨ (e < z ∧ z < ⊤)) → u3 e T R (R x y) z = R x y := fun hx hy hz ↦
    (remark28_3 hR h_incomp hx hy).elim (fun hRinc ↦ u3_of_incomp_mid hRinc hz) (fun hRtop ↦ by
      rw [hRtop]
      exact hz.elim (fun h1 ↦ htop _ h1.1.ne')
        (fun h2 ↦ htop _ ((bot_lt_iff_ne_bot.mpr he0).trans h2.1).ne'))
  have h_incomp_R_incomp : ∀ {x y z : L}, x ∈ incompSet e → y ∈ incompSet e →
      z ∈ incompSet e → u3 e T R z (R x y) = R z (R x y) := fun {x y z} hx hy hz ↦
    (remark28_3 hR h_incomp hx hy).elim (u3_of_incomp_incomp hz) (fun hRtop ↦ by
      rw [hRtop, hcomm z ⊤, htop z (mem_incompSet_bounds hz).1.ne', hR.top_right z])
  intro x y z hxb hxe hxt hyb hye hyt hzb hze hzt
  refine assoc_three_blocks_generic hcomm (Set.Ioo ⊥ e)
    (fun a ha b hb ↦ by
      rw [u3_of_le_le ha.2.le hb.2.le]
      exact ⟨hT_pos ⟨a, ha.2.le⟩ ⟨b, hb.2.le⟩ ha.1 hb.1,
        (show (T ⟨a, ha.2.le⟩ ⟨b, hb.2.le⟩ : L) ≤ a from hT.le_left _ _).trans_lt ha.2⟩)
    (fun hne a ha b hb ↦ by
      rw [u3_of_gt_gt ha.1 hb.1]; exact ⟨ha.1.trans_le (hR.left_le a b), hR_lt hne a ha b hb⟩)
    (fun _ hx _ hy ↦ u3_of_mid_incomp (Or.inl ⟨hx.1, hx.2.le⟩) hy)
    (fun _ hx _ hy ↦ u3_of_Ioo_Ioo hx.2 hy.1 hy.2)
    (fun _ hx _ hy ↦ u3_of_incomp_mid hx (Or.inr hy))
    (fun a ha _ hb _ hc ↦ u3_of_incomp_incomp hb hc ▸ hcomm a (R _ _) ▸
      h_incomp_R_mid hb hc (Or.inl ⟨ha.1, ha.2.le⟩))
    (fun _ ha _ hb _ hc ↦ u3_of_incomp_incomp ha hb ▸ h_incomp_R_mid ha hb (Or.inr hc))
    (fun a ha b hb c hc ↦ subtype_altAssoc hT.assoc hT.comm u3_of_le_le ha.2.le hb.2.le hc.2.le)
    (fun a ha b hb c hc ↦ by
      rw [u3_of_incomp_incomp hb hc, h_incomp_R_incomp hb hc ha, u3_of_incomp_incomp ha hb,
        hcomm (R a b) c, h_incomp_R_incomp ha hb hc, u3_of_incomp_incomp ha hc,
        h_incomp_R_incomp ha hc hb, hR.comm c (R a b)]
      exact altAssoc_of_assoc_comm hR.assoc hR.comm a b c)
    (fun a ha b hb c hc ↦ by
      have hgt : ∀ {u v : L}, e < u → e < v → e < u3 e T R u v := fun {u v} hu hv ↦ by
        rw [u3_of_gt_gt hu hv]; exact hu.trans_le (hR.left_le u v)
      rw [u3_of_gt_gt ha.1 (hgt hb.1 hc.1), u3_of_gt_gt (hgt ha.1 hb.1) hc.1,
        u3_of_gt_gt hb.1 (hgt ha.1 hc.1), u3_of_gt_gt hb.1 hc.1,
        u3_of_gt_gt ha.1 hb.1, u3_of_gt_gt ha.1 hc.1]
      exact altAssoc_of_assoc_comm hR.assoc hR.comm a b c)
    x (hunion x hxb hxe hxt) y (hunion y hyb hye hyt) z (hunion z hzb hze hzt)
private lemma isUninorm_u3_suff (hT : IsLatticeTNorm T) (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    (hR_lt : (incompSet e ∪ Set.Ioo ⊥ e).Nonempty →
      ∀ x ∈ Set.Ioo e ⊤, ∀ y ∈ Set.Ioo e ⊤, R x y < ⊤) : IsUninorm e (u3 e T R) := by
  by_cases he0 : e = ⊥
  · subst he0
    have hcomm := u3_comm hT hR (e := (⊥ : L)) (R := R)
    have hneut := u3_neut_left hT (e := (⊥ : L)) (R := R)
    refine ⟨assoc_of_ne_neut hcomm hneut (fun x y z hxb hyb hzb ↦ by
      have hx := bot_lt_iff_ne_bot.mpr hxb
      have hy := bot_lt_iff_ne_bot.mpr hyb
      have hz := bot_lt_iff_ne_bot.mpr hzb
      rw [u3_of_gt_gt hx hy, u3_of_gt_gt (hx.trans_le (hR.left_le x y)) hz, u3_of_gt_gt hy hz,
        u3_of_gt_gt hx (hy.trans_le (hR.left_le y z))]
      exact hR.assoc x y z), hcomm, mono_of_comm_left hcomm (fun x y hxy z ↦ by
      by_cases hzb : z = ⊥
      · subst hzb; rw [hcomm x ⊥, hcomm y ⊥, hneut x, hneut y]; exact hxy
      · have hz := bot_lt_iff_ne_bot.mpr hzb
        by_cases hxb : x = ⊥
        · subst hxb; rw [hneut z]
          exact (eq_or_ne y ⊥).elim (fun hy ↦ hy ▸ (hneut z).ge)
            (fun hyb ↦ (u3_of_gt_gt (bot_lt_iff_ne_bot.mpr hyb) hz).symm ▸ hR.right_le y z)
        · rw [u3_of_gt_gt (bot_lt_iff_ne_bot.mpr hxb) hz,
            u3_of_gt_gt ((bot_lt_iff_ne_bot.mpr hxb).trans_le hxy) hz]
          exact hR.mono hxy le_rfl), hneut⟩
  · by_cases he1 : e = ⊤
    · subst he1
      have heq : ∀ a b : L, u3 (⊤ : L) T R a b = (T ⟨a, le_top⟩ ⟨b, le_top⟩ : L) :=
        fun _ _ ↦ u3_of_le_le le_top le_top
      refine ⟨fun x y z ↦ by simp only [heq]; exact isLatticeTNorm_assoc_three hT _ _ _,
        fun x y ↦ by simp only [heq]; exact congrArg Subtype.val (hT.comm _ _),
        fun x₁ x₂ y₁ y₂ hx hy ↦ by simp only [heq]; exact hT.mono hx hy, u3_neut_left hT⟩
    · exact ⟨u3_assoc_blocks he0 he1 hT hR h_incomp hT_pos hR_lt, u3_comm hT hR,
        u3_mono he0 he1 hT hR h_incomp, u3_neut_left hT⟩
end U3Helpers

section Th33
/-- **Theorem `th3.3(i)` ($U_3$, sharp form)**: Let $e \in L \setminus \{\bot, \top\}$, $T_e$ a
$t$-norm on $[0, e]$, and $R$ a $t$-subconorm on $L$, and assume every $x \in I_e$ is incomparable
with every $y \in [e, \top)$. Then `u3 e T R` is a uninorm with neutral element $e$ iff
$T_e(x, y) > \bot$ for all $x, y \in (\bot, e]$ and, whenever $I_e \cup (\bot, e)$ is nonempty,
$R(x, y) < \top$ for all $x, y \in (e, \top)$. -/
theorem isUninorm_u3_iff_sharp {L : Type*} [Lattice L] [BoundedOrder L] {e : L} (he0 : e ≠ ⊥)
    (he1 : e ≠ ⊤) {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L} (hT : IsLatticeTNorm T)
    (hR : IsTSubconorm R) (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u3 e T R) ↔
      (∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L)) ∧
      ((incompSet e ∪ Set.Ioo ⊥ e).Nonempty →
        ∀ x ∈ Set.Ioo e ⊤, ∀ y ∈ Set.Ioo e ⊤, R x y < ⊤) := by
  constructor
  · intro hU
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      by_contra hnot
      have hbot_eq : (T x y : L) = ⊥ := by_contra fun hne ↦ hnot (bot_lt_iff_ne_bot.mpr hne)
      have hL : u3 e T R (u3 e T R x y) ⊤ = ⊥ := by
        rw [u3_of_le_le x.2 y.2, hbot_eq, u3_bot_left he0 hT ⊤]
      have hR' : u3 e T R x (u3 e T R y ⊤) = ⊤ := by
        rw [u3_comm hT hR (y : L) ⊤, u3_top_left he1 hR hy.ne',
          u3_comm hT hR (x : L) ⊤, u3_top_left he1 hR hx.ne']
      exact ne_of_lt ((bot_lt_iff_ne_bot.mpr he0).trans (lt_top_iff_ne_top.mpr he1))
        (hL.symm.trans ((hU.assoc (x : L) (y : L) ⊤).trans hR'))
    · rintro ⟨z, hz⟩ x hx y hy
      by_contra hnot
      have htop_eq : R x y = ⊤ := by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)
      have hz_ne_bot : z ≠ ⊥ := hz.elim (fun h ↦ (mem_incompSet_bounds h).1.ne') (fun h ↦ h.1.ne')
      have hz_lt_top : z < ⊤ :=
        hz.elim (fun h ↦ (mem_incompSet_bounds h).2) (fun h ↦ h.2.trans (lt_top_iff_ne_top.mpr he1))
      have hL : u3 e T R (u3 e T R x y) z = ⊤ := by
        rw [u3_of_gt_gt hx.1 hy.1, htop_eq, u3_top_left he1 hR hz_ne_bot]
      have hR_eval : ∀ w ∈ Set.Ioo e ⊤, u3 e T R w z = z := fun w hw ↦ hz.elim
        (fun h ↦ u3_of_mid_incomp (Or.inr hw) h)
        (fun h ↦ by rw [u3_comm hT hR w z]; exact u3_of_Ioo_Ioo h.2 hw.1 hw.2)
      exact hz_lt_top.ne
        (hL.symm.trans ((hU.assoc x y z).trans (by rw [hR_eval y hy, hR_eval x hx]))).symm
  · rintro ⟨hT_pos, hR_lt⟩; exact isUninorm_u3_suff hT hR h_incomp hT_pos hR_lt
/-- **Theorem `th3.3(i)` ($U_3$, sufficiency)**: Let $T_e$ be a $t$-norm on $[0, e]$ with
$T_e(x, y) > \bot$ for $x, y > \bot$ and $R$ a $t$-subconorm on $L$ with $R(x, y) < \top$ for
$x, y < \top$. If every $x \in I_e$ is incomparable with every $y \in [e, \top)$, then `u3 e T R`
is a uninorm with neutral element $e$. -/
theorem isUninorm_u3_of {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L} (hT : IsLatticeTNorm T)
    (hR : IsTSubconorm R) (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    (hR_lt : ∀ x y : L, x < ⊤ → y < ⊤ → R x y < ⊤) : IsUninorm e (u3 e T R) :=
  isUninorm_u3_suff hT hR h_incomp hT_pos (fun _ x hx y hy ↦ hR_lt x y hx.2 hy.2)
/-- **Theorem `th3.3(ii)` ($U_4$, sharp form)**: Order-dual of `isUninorm_u3_iff_sharp`. -/
theorem isUninorm_u4_iff_sharp {L : Type*} [Lattice L] [BoundedOrder L] {e : L} (he0 : e ≠ ⊥)
    (he1 : e ≠ ⊤) {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L} (hS : IsLatticeTConorm S)
    (hF : IsTSubnorm F) (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u4 e S F) ↔
      (∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) ∧
      ((incompSet e ∪ Set.Ioo e ⊤).Nonempty →
        ∀ x ∈ Set.Ioo ⊥ e, ∀ y ∈ Set.Ioo ⊥ e, ⊥ < F x y) := by
  rw [← isUninorm_dualOp_iff, dualOp_u4,
    isUninorm_u3_iff_sharp (e := OrderDual.toDual e) he1 he0
      (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS) (isTSubconorm_dualOp_iff.mpr hF)
      (dual_incomp_Ico h_incomp)]
  exact ⟨fun ⟨hS_lt, hF_pos⟩ ↦ ⟨fun x y hx hy ↦
        (dual_tConorm_pos ⟨OrderDual.toDual x.1, x.2⟩ ⟨OrderDual.toDual y.1, y.2⟩).mp
          (hS_lt ⟨OrderDual.toDual x.1, x.2⟩ ⟨OrderDual.toDual y.1, y.2⟩ hx hy),
      fun ⟨w, hw⟩ x hx y hy ↦ hF_pos ⟨OrderDual.toDual w, hw.elim
        (fun h ↦ Or.inl (mem_incompSet_toDual_iff.mpr h)) (fun h ↦ Or.inr ⟨h.2, h.1⟩)⟩
        (OrderDual.toDual x) ⟨hx.2, hx.1⟩ (OrderDual.toDual y) ⟨hy.2, hy.1⟩⟩,
    fun ⟨hS_lt, hF_pos⟩ ↦ ⟨fun x y hx hy ↦ (dual_tConorm_pos x y).mpr
          (hS_lt ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ hx hy),
      fun ⟨w, hw⟩ x hx y hy ↦ hF_pos ⟨OrderDual.ofDual w, hw.elim
        (fun h ↦ Or.inl (mem_incompSet_ofDual_iff.mp h)) (fun h ↦ Or.inr ⟨h.2, h.1⟩)⟩
        (OrderDual.ofDual x) ⟨hx.2, hx.1⟩ (OrderDual.ofDual y) ⟨hy.2, hy.1⟩⟩⟩
/-- **Theorem `th3.3(ii)` ($U_4$, sufficiency)**: Order-dual of `isUninorm_u3_of`. -/
theorem isUninorm_u4_of {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L} (hS : IsLatticeTConorm S)
    (hF : IsTSubnorm F) (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hF_pos : ∀ x y : L, ⊥ < x → ⊥ < y → ⊥ < F x y)
    (hS_lt : ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) :
    IsUninorm e (u4 e S F) := by
  rw [← isUninorm_dualOp_iff, dualOp_u4]
  exact isUninorm_u3_of (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
    (isTSubconorm_dualOp_iff.mpr hF) (dual_incomp_Ico h_incomp)
    (fun x y hx hy ↦ (dual_tConorm_pos x y).mpr
      (hS_lt ⟨OrderDual.ofDual x, x.2⟩ ⟨OrderDual.ofDual y, y.2⟩ hx hy))
    (fun x y hx hy ↦ hF_pos (OrderDual.ofDual x) (OrderDual.ofDual y) hx hy)
end Th33

end Papers.arxiv_2208_06254
