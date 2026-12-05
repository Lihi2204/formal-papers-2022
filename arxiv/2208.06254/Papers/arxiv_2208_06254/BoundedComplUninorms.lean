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

/-!
# Bounded-Complement Uninorms and Order Comparisons (Section 3)

This module formalizes Theorem `th3.5` and Corollaries `co3.1` and `co3.2` of Zhen-Yu Xiu and
Yu-Xiu Jiang, *New structures for uninorms on bounded lattices* (`arXiv:2208.06254`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2208_06254.isUninorm_u5_iff`, `isUninorm_u6_iff`: characterization of when
  $U_5$ and $U_6$ are uninorms on a bounded lattice (`th3.5`).
- `Papers.arxiv_2208_06254.u5_ge_uR`, `u5_ge_uR_restrict`, `u5_ge_uInf`: pointwise lower
  bounds $U_R \le U_5$ and $U_\wedge \le U_5$ (`co3.1`).
- `Papers.arxiv_2208_06254.u6_le_uF`, `u6_le_uF_restrict`, `u6_le_uSup`: dual pointwise
  upper bounds $U_6 \le U_F$ and $U_6 \le U_\vee$ (`co3.2`).

## Source correspondence

- : `isUninorm_u5_iff`, `isUninorm_u6_iff`
- : `u5_ge_uR`, `u5_ge_uR_restrict`, `u5_ge_uInf`
- : `u6_le_uF`, `u6_le_uF_restrict`, `u6_le_uSup`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section AuxUR

variable {L : Type*} [Lattice L] {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
  {R : notIicSet e → notIicSet e → notIicSet e}

private lemma uR_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    uR e T R x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp only [uR_apply, hx, hy, ↓reduceDIte]

private lemma uR_of_lt_not_le {x y : L} (hx : x < e) (hy : ¬ y ≤ e) : uR e T R x y = x := by
  classical simp only [uR_apply, le_of_lt hx, hy, hx, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_not_le_lt {x y : L} (hx : ¬ x ≤ e) (hy : y < e) : uR e T R x y = y := by
  classical simp only [uR_apply, hx, le_of_lt hy, hy, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_e_not_le {y : L} (hy : ¬ y ≤ e) : uR e T R e y = y := by
  classical simp only [uR_apply, le_rfl, hy, lt_irrefl e, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_not_le_e {x : L} (hx : ¬ x ≤ e) : uR e T R x e = x := by
  classical simp only [uR_apply, hx, le_rfl, lt_irrefl e, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_not_le_not_le {x y : L} (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) :
    uR e T R x y = (R ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp only [uR_apply, hx, hy, ↓reduceDIte]

end AuxUR

section AuxUInf

variable {L : Type*} [Lattice L] {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}

private lemma uInf_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    uInf e T x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp only [uInf_apply, hx, hy, and_self, ↓reduceDIte]

private lemma uInf_of_lt_not_le {x y : L} (hx : x < e) (hy : ¬ y ≤ e) : uInf e T x y = x ⊓ y := by
  classical
  rw [uInf_apply, dite_eq_right (fun h ↦ hy h.2), ite_eq_left ?_]
  by_cases hey : e ≤ y
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hey⟩))
  · exact Or.inl ⟨hx, ⟨hy, hey⟩⟩

private lemma uInf_of_not_le_lt {x y : L} (hx : ¬ x ≤ e) (hy : y < e) : uInf e T x y = x ⊓ y := by
  classical
  rw [uInf_apply, dite_eq_right (fun h ↦ hx h.1), ite_eq_left ?_]
  by_cases hex : e ≤ x
  · exact Or.inr (Or.inr (Or.inr ⟨hex, hy⟩))
  · exact Or.inr (Or.inl ⟨⟨hx, hex⟩, hy⟩)

private lemma uInf_of_e_not_le {y : L} (hy : ¬ y ≤ e) : uInf e T e y = y := by
  classical
  rw [uInf_apply]
  split_ifs with h1 h2 h3 h4
  · exact absurd h1.2 hy
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first
      | exact absurd h (lt_irrefl e)
      | exact absurd h (not_mem_incompSet_self e)
      | exact absurd (le_of_lt h) hy
  · rfl
  · exact absurd h4.1 (not_mem_incompSet_self e)
  · exact sup_of_le_right (by by_contra h; exact h3 ⟨rfl, ⟨hy, h⟩⟩)

private lemma uInf_of_not_le_e {x : L} (hx : ¬ x ≤ e) : uInf e T x e = x := by
  classical
  rw [uInf_apply]
  split_ifs with h1 h2 h3 h4
  · exact absurd h1.1 hx
  · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first
      | exact absurd h (not_mem_incompSet_self e)
      | exact absurd h (lt_irrefl e)
      | exact absurd (le_of_lt h) hx
  · exact absurd h3.2 (not_mem_incompSet_self e)
  · rfl
  · exact sup_of_le_left (by by_contra h; exact h4 ⟨⟨hx, h⟩, rfl⟩)

private lemma uInf_of_not_le_not_le {x y : L} (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) :
    uInf e T x y = x ⊔ y := by
  classical
  rw [uInf_apply, dite_eq_right (fun h ↦ hx h.1), ite_eq_right ?_,
    ite_eq_right (fun h ↦ hx (le_of_eq h.1)), ite_eq_right (fun h ↦ hy (le_of_eq h.2))]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;>
    first | exact hx (le_of_lt h) | exact hy (le_of_lt h)

end AuxUInf

section Th35

variable {L : Type*} [Lattice L] [BoundedOrder L]

private lemma lt_of_lt_of_not_le {e x y : L}
    (h_lt : ∀ a ∈ incompSet e, ∀ b ∈ Set.Ico ⊥ e, b < a) (hx : x < e) (hy : ¬ y ≤ e) :
    x < y := by
  by_cases hey : e ≤ y
  · exact lt_of_lt_of_le hx hey
  · exact h_lt y ⟨hy, hey⟩ x ⟨bot_le, hx⟩

section AuxU5

variable {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}

private lemma u5_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    u5 e T R x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp only [u5_apply, hx, hy, and_self, ↓reduceDIte]

private lemma u5_of_lt_not_le {x y : L} (hx : x < e) (hy : ¬ y ≤ e) : u5 e T R x y = x ⊓ y := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ hy h.2), ite_eq_left ?_]
  by_cases hey : e ≤ y
  · exact Or.inr (Or.inr (Or.inl ⟨hx, lt_of_le_not_ge hey hy⟩))
  · exact Or.inl ⟨hx, ⟨hy, hey⟩⟩

private lemma u5_of_not_le_lt {x y : L} (hx : ¬ x ≤ e) (hy : y < e) : u5 e T R x y = x ⊓ y := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ hx h.1), ite_eq_left ?_]
  by_cases hex : e ≤ x
  · exact Or.inr (Or.inr (Or.inr ⟨lt_of_le_not_ge hex hx, hy⟩))
  · exact Or.inr (Or.inl ⟨⟨hx, hex⟩, hy⟩)

private lemma u5_of_e_not_le {y : L} (hy : ¬ y ≤ e) : u5 e T R e y = y := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ hy h.2), ite_eq_right ?_, ite_eq_left ?_]
  · rcases eq_or_lt_or_mem_incompSet e y with h | h | h
    · exact absurd h hy
    · exact ⟨rfl, Or.inr h⟩
    · exact ⟨rfl, Or.inl h⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
      first | exact lt_irrefl e h | exact not_mem_incompSet_self e h

private lemma u5_of_not_le_e {x : L} (hx : ¬ x ≤ e) : u5 e T R x e = x := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ hx h.1), ite_eq_right ?_,
    ite_eq_right (fun h ↦ h.2.elim (not_mem_incompSet_self e) (lt_irrefl e)), ite_eq_left ?_]
  · rcases eq_or_lt_or_mem_incompSet e x with h | h | h
    · exact absurd h hx
    · exact ⟨Or.inr h, rfl⟩
    · exact ⟨Or.inl h, rfl⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
      first | exact lt_irrefl e h | exact not_mem_incompSet_self e h

private lemma u5_of_incomp_incomp {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    u5 e T R x y = R x y := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ hx.1 h.1), ite_eq_right ?_,
    ite_eq_right (fun h ↦ hx.1 (le_of_eq h.1)), ite_eq_right (fun h ↦ hy.1 (le_of_eq h.2)),
    ite_eq_left ⟨hx, hy⟩]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;>
    first | exact hx.1 (le_of_lt h) | exact hy.1 (le_of_lt h)

private lemma u5_of_gt_not_le {x y : L} (hx : e < x) (hy : ¬ y ≤ e) : u5 e T R x y = ⊤ := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ not_le_of_gt hx h.1), ite_eq_right ?_,
    ite_eq_right (fun h ↦ ne_of_gt hx h.1), ite_eq_right (fun h ↦ hy (le_of_eq h.2)),
    ite_eq_right (fun h ↦ h.1.2 (le_of_lt hx))]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;>
    first | exact not_lt_of_gt hx h | exact hy (le_of_lt h)

private lemma u5_of_not_le_gt {x y : L} (hx : ¬ x ≤ e) (hy : e < y) : u5 e T R x y = ⊤ := by
  classical
  rw [u5_apply, dite_eq_right (fun h ↦ hx h.1), ite_eq_right ?_,
    ite_eq_right (fun h ↦ hx (le_of_eq h.1)), ite_eq_right (fun h ↦ ne_of_gt hy h.2),
    ite_eq_right (fun h ↦ h.2.2 (le_of_lt hy))]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;>
    first | exact hx (le_of_lt h) | exact not_lt_of_gt hy h

private lemma u5_of_lt_not_le_eq (h_lt : ∀ a ∈ incompSet e, ∀ b ∈ Set.Ico ⊥ e, b < a)
    {x y : L} (hx : x < e) (hy : ¬ y ≤ e) : u5 e T R x y = x := by
  rw [u5_of_lt_not_le hx hy, inf_of_le_left (le_of_lt (lt_of_lt_of_not_le h_lt hx hy))]

private lemma u5_of_not_le_lt_eq (h_lt : ∀ a ∈ incompSet e, ∀ b ∈ Set.Ico ⊥ e, b < a)
    {x y : L} (hx : ¬ x ≤ e) (hy : y < e) : u5 e T R x y = y := by
  rw [u5_of_not_le_lt hx hy, inf_of_le_right (le_of_lt (lt_of_lt_of_not_le h_lt hy hx))]

private lemma u5_comm (hT : IsLatticeTNorm T) (hR : IsTSubconorm R) (x y : L) :
    u5 e T R x y = u5 e T R y x := by
  by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
  · rw [u5_of_le_le hx hy, u5_of_le_le hy hx]; exact congrArg Subtype.val (hT.comm _ _)
  · rcases eq_or_lt_of_le hx with rfl | hxlt
    · rw [u5_of_e_not_le hy, u5_of_not_le_e hy]
    · rw [u5_of_lt_not_le hxlt hy, u5_of_not_le_lt hy hxlt, inf_comm]
  · rcases eq_or_lt_of_le hy with rfl | hylt
    · rw [u5_of_not_le_e hx, u5_of_e_not_le hx]
    · rw [u5_of_not_le_lt hx hylt, u5_of_lt_not_le hylt hx, inf_comm]
  · rcases eq_or_lt_or_mem_incompSet e x with h | hxgt | hxi
    · exact absurd h hx
    · rw [u5_of_gt_not_le hxgt hy, u5_of_not_le_gt hy hxgt]
    · rcases eq_or_lt_or_mem_incompSet e y with h | hygt | hyi
      · exact absurd h hy
      · rw [u5_of_not_le_gt hx hygt, u5_of_gt_not_le hygt hx]
      · rw [u5_of_incomp_incomp hxi hyi, u5_of_incomp_incomp hyi hxi, hR.comm]

private lemma le_u5_of_not_le_not_le (hR : IsTSubconorm R) {x y : L}
    (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) : x ≤ u5 e T R x y ∧ y ≤ u5 e T R x y := by
  rcases eq_or_lt_or_mem_incompSet e x with h | hxgt | hxi
  · exact absurd h hx
  · rw [u5_of_gt_not_le hxgt hy]; exact ⟨le_top, le_top⟩
  · rcases eq_or_lt_or_mem_incompSet e y with h | hygt | hyi
    · exact absurd h hy
    · rw [u5_of_not_le_gt hx hygt]; exact ⟨le_top, le_top⟩
    · rw [u5_of_incomp_incomp hxi hyi]; exact ⟨hR.left_le x y, hR.right_le x y⟩

private lemma u5_assoc_not_le (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    {x y z : L} (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) (hz : ¬ z ≤ e) :
    u5 e T R (u5 e T R x y) z = u5 e T R x (u5 e T R y z) := by
  have hnxy : ¬ u5 e T R x y ≤ e := fun h ↦ hx ((le_u5_of_not_le_not_le hR hx hy).1.trans h)
  have hnyz : ¬ u5 e T R y z ≤ e := fun h ↦ hy ((le_u5_of_not_le_not_le hR hy hz).1.trans h)
  rcases eq_or_lt_or_mem_incompSet e x with h | hxgt | hxi
  · exact absurd h hx
  · have het : e < ⊤ := lt_of_lt_of_le hxgt le_top
    rw [u5_of_gt_not_le hxgt hy, u5_of_gt_not_le het hz, u5_of_gt_not_le hxgt hnyz]
  · rcases eq_or_lt_or_mem_incompSet e y with h | hygt | hyi
    · exact absurd h hy
    · have het : e < ⊤ := lt_of_lt_of_le hygt le_top
      rw [u5_of_not_le_gt hx hygt, u5_of_gt_not_le het hz, u5_of_gt_not_le hygt hz,
        u5_of_not_le_gt hx het]
    · rcases eq_or_lt_or_mem_incompSet e z with h | hzgt | hzi
      · exact absurd h hz
      · have het : e < ⊤ := lt_of_lt_of_le hzgt le_top
        rw [u5_of_not_le_gt hnxy hzgt, u5_of_not_le_gt hy hzgt, u5_of_not_le_gt hx het]
      · have hstepR : u5 e T R x (u5 e T R y z) = R x (R y z) := by
          have het : e < ⊤ := lt_top_iff_ne_top.mpr (fun h ↦ hxi.1 (h ▸ le_top))
          rw [u5_of_incomp_incomp hyi hzi]
          rcases remark28_3 hR h_incomp hyi hzi with hryz | hryz
          · exact u5_of_incomp_incomp hxi hryz
          · rw [hryz, u5_of_not_le_gt hxi.1 het, hR.top_right]
        have hstepL : u5 e T R (u5 e T R x y) z = R (R x y) z := by
          have het : e < ⊤ := lt_top_iff_ne_top.mpr (fun h ↦ hzi.1 (h ▸ le_top))
          rw [u5_of_incomp_incomp hxi hyi]
          rcases remark28_3 hR h_incomp hxi hyi with hrxy | hrxy
          · exact u5_of_incomp_incomp hrxy hzi
          · rw [hrxy, u5_of_gt_not_le het hzi.1, hR.top_left]
        rw [hstepL, hstepR, hR.assoc]

end AuxU5

/-- **Theorem `th3.5(i)` ($U_5$)**: Let $T_e$ be a $t$-norm on $[0, e]$ and $R$ a $t$-subconorm on
$L$. Suppose $e \neq \top$ and $x \parallel y$ for all $x \in I_e$ and $y \in [e, 1[$. Then $U_5$
is a uninorm on $L$ with neutral element $e$ iff $y < x$ for all $x \in I_e$ and
$y \in [0, e[$. -/
theorem isUninorm_u5_iff {e : L} (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
    (hT : IsLatticeTNorm T) (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u5 e T R) ↔ ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico ⊥ e, y < x := by
  constructor
  · intro hU x hx y hy
    have het : e < ⊤ := lt_top_iff_ne_top.mpr he1
    have h1 : u5 e T R y (u5 e T R x ⊤) = y := by
      rw [u5_of_not_le_gt hx.1 het, u5_of_lt_not_le hy.2 (not_le_of_gt het), inf_top_eq]
    have h2 : u5 e T R (u5 e T R y x) ⊤ = y ⊓ x := by
      have hlt : y ⊓ x < e := lt_of_le_of_lt inf_le_left hy.2
      rw [u5_of_lt_not_le hy.2 hx.1, u5_of_lt_not_le hlt (not_le_of_gt het), inf_top_eq]
    have hass : y = y ⊓ x := h1.symm.trans ((hU.assoc y x ⊤).symm.trans h2)
    have hyx : y ≤ x := hass ▸ inf_le_right
    exact lt_of_le_of_ne hyx (fun heq ↦ hx.1 (heq ▸ le_of_lt hy.2))
  · intro h_lt
    have hcomm : ∀ x y, u5 e T R x y = u5 e T R y x := u5_comm hT hR
    have hneut : ∀ x, u5 e T R e x = x := fun x ↦ by
      by_cases hx : x ≤ e
      · rw [u5_of_le_le le_rfl hx]; exact congrArg Subtype.val (hT.top_left ⟨x, hx⟩)
      · rw [u5_of_e_not_le hx]
    have hmono : ∀ ⦃x₁ x₂ y₁ y₂ : L⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → u5 e T R x₁ y₁ ≤ u5 e T R x₂ y₂ := by
      suffices h : ∀ ⦃x y : L⦄, x ≤ y → ∀ z, u5 e T R x z ≤ u5 e T R y z by
        intro x₁ x₂ y₁ y₂ hx hy
        exact (h hx y₁).trans (by rw [hcomm x₂ y₁, hcomm x₂ y₂]; exact h hy x₂)
      intro x y hxy z
      by_cases hx : x ≤ e <;> by_cases hy : y ≤ e <;> by_cases hz : z ≤ e
      · rw [u5_of_le_le hx hz, u5_of_le_le hy hz]
        exact hT.mono (show (⟨x, hx⟩ : Set.Iic e) ≤ ⟨y, hy⟩ from hxy) le_rfl
      · rcases eq_or_lt_of_le hx with rfl | hxlt <;> rcases eq_or_lt_of_le hy with rfl | hylt
        · rw [u5_of_e_not_le hz]
        · exact absurd hxy (not_le_of_gt hylt)
        · rw [u5_of_lt_not_le_eq h_lt hxlt hz, u5_of_e_not_le hz]
          exact le_of_lt (lt_of_lt_of_not_le h_lt hxlt hz)
        · rw [u5_of_lt_not_le_eq h_lt hxlt hz, u5_of_lt_not_le_eq h_lt hylt hz]; exact hxy
      · rcases eq_or_lt_of_le hz with rfl | hzlt
        · rw [u5_of_le_le hx le_rfl, u5_of_not_le_e hy]
          exact (congrArg Subtype.val (hT.top_right ⟨x, hx⟩)).symm ▸ hxy
        · rw [u5_of_le_le hx (le_of_lt hzlt), u5_of_not_le_lt_eq h_lt hy hzlt]
          exact hT.le_right ⟨x, hx⟩ ⟨z, le_of_lt hzlt⟩
      · have hle_rhs : z ≤ u5 e T R y z := (le_u5_of_not_le_not_le hR hy hz).2
        rcases eq_or_lt_of_le hx with rfl | hxlt
        · rw [u5_of_e_not_le hz]; exact hle_rhs
        · rw [u5_of_lt_not_le_eq h_lt hxlt hz]
          exact (le_of_lt (lt_of_lt_of_not_le h_lt hxlt hz)).trans hle_rhs
      · exact absurd (hxy.trans hy) hx
      · exact absurd (hxy.trans hy) hx
      · rcases eq_or_lt_of_le hz with rfl | hzlt
        · rw [u5_of_not_le_e hx, u5_of_not_le_e hy]; exact hxy
        · rw [u5_of_not_le_lt_eq h_lt hx hzlt, u5_of_not_le_lt_eq h_lt hy hzlt]
      · rcases eq_or_lt_or_mem_incompSet e x with h | hxgt | hxi
        · exact absurd h hx
        · rw [u5_of_gt_not_le hxgt hz, u5_of_gt_not_le (lt_of_lt_of_le hxgt hxy) hz]
        · rcases eq_or_lt_or_mem_incompSet e y with h | hygt | hyi
          · exact absurd h hy
          · rw [u5_of_gt_not_le hygt hz]; exact le_top
          · rcases eq_or_lt_or_mem_incompSet e z with h | hzgt | hzi
            · exact absurd h hz
            · rw [u5_of_not_le_gt hx hzgt, u5_of_not_le_gt hy hzgt]
            · rw [u5_of_incomp_incomp hxi hzi, u5_of_incomp_incomp hyi hzi]
              exact hR.mono hxy le_rfl
    refine ⟨?_, hcomm, hmono, hneut⟩
    refine assoc_of_ne_neut hcomm hneut ?_
    let A : Bool → Set L := fun b ↦ bif b then notIicSet e else Set.Iio e
    have hunion : ∀ w, w ≠ e → w ∈ ⋃ i, A i := by
      intro w hwe
      rw [Set.mem_iUnion]
      by_cases hw : w ≤ e
      · exact ⟨false, lt_of_le_of_ne hw hwe⟩
      · exact ⟨true, hw⟩
    intro x y z hxe hye hze
    refine associative_of_isAltAssoc hcomm A ?_ x (hunion x hxe) y (hunion y hye) z (hunion z hze)
    intro i j k hij hjk
    cases i <;> cases j <;> cases k
    · intro x hx y hy z hz
      simp only [A, Bool.cond_false, Set.mem_Iio] at hx hy hz
      have hx' := le_of_lt hx; have hy' := le_of_lt hy; have hz' := le_of_lt hz
      have hxy : u5 e T R x y ≤ e := by rw [u5_of_le_le hx' hy']; exact (T ⟨x, hx'⟩ ⟨y, hy'⟩).2
      have hyz : u5 e T R y z ≤ e := by rw [u5_of_le_le hy' hz']; exact (T ⟨y, hy'⟩ ⟨z, hz'⟩).2
      have hxz : u5 e T R x z ≤ e := by rw [u5_of_le_le hx' hz']; exact (T ⟨x, hx'⟩ ⟨z, hz'⟩).2
      have h1 : (⟨u5 e T R y z, hyz⟩ : Set.Iic e) = T ⟨y, hy'⟩ ⟨z, hz'⟩ :=
        Subtype.ext (u5_of_le_le hy' hz')
      have h2 : (⟨u5 e T R x y, hxy⟩ : Set.Iic e) = T ⟨x, hx'⟩ ⟨y, hy'⟩ :=
        Subtype.ext (u5_of_le_le hx' hy')
      have h3 : (⟨u5 e T R x z, hxz⟩ : Set.Iic e) = T ⟨x, hx'⟩ ⟨z, hz'⟩ :=
        Subtype.ext (u5_of_le_le hx' hz')
      refine ⟨?_, ?_⟩
      · rw [u5_of_le_le hx' hyz, u5_of_le_le hxy hz', h1, h2]
        exact (isLatticeTNorm_assoc_three hT hx' hy' hz').symm
      · rw [u5_of_le_le hxy hz', u5_of_le_le hy' hxz, h2, h3]
        apply congrArg Subtype.val
        calc T (T ⟨x, hx'⟩ ⟨y, hy'⟩) ⟨z, hz'⟩
            = T ⟨x, hx'⟩ (T ⟨y, hy'⟩ ⟨z, hz'⟩) := hT.assoc _ _ _
          _ = T (T ⟨y, hy'⟩ ⟨z, hz'⟩) ⟨x, hx'⟩ := hT.comm _ _
          _ = T ⟨y, hy'⟩ (T ⟨z, hz'⟩ ⟨x, hx'⟩) := hT.assoc _ _ _
          _ = T ⟨y, hy'⟩ (T ⟨x, hx'⟩ ⟨z, hz'⟩) := by congr 1; exact hT.comm _ _
    · intro x hx y hy z hz
      simp only [A, Bool.cond_false, Bool.cond_true, Set.mem_Iio, mem_notIicSet_iff] at hx hy hz
      have hxy : u5 e T R x y < e := by
        rw [u5_of_le_le (le_of_lt hx) (le_of_lt hy)]
        exact lt_of_le_of_lt (hT.le_left ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩) hx
      rw [u5_of_lt_not_le_eq h_lt hy hz, u5_of_lt_not_le_eq h_lt hxy hz,
        u5_of_lt_not_le_eq h_lt hx hz, u5_of_le_le (le_of_lt hx) (le_of_lt hy),
        u5_of_le_le (le_of_lt hy) (le_of_lt hx)]
      exact ⟨rfl, congrArg Subtype.val (hT.comm _ _)⟩
    · exact absurd hjk (by decide)
    · intro x hx y hy z hz
      simp only [A, Bool.cond_false, Bool.cond_true, Set.mem_Iio, mem_notIicSet_iff] at hx hy hz
      have hnyz : ¬ u5 e T R y z ≤ e := fun h ↦ hy ((le_u5_of_not_le_not_le hR hy hz).1.trans h)
      rw [u5_of_lt_not_le_eq h_lt hx hnyz, u5_of_lt_not_le_eq h_lt hx hy,
        u5_of_lt_not_le_eq h_lt hx hz, u5_of_not_le_lt_eq h_lt hy hx]
      exact ⟨rfl, rfl⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hjk (by decide)
    · intro x hx y hy z hz
      simp only [A, Bool.cond_true, mem_notIicSet_iff] at hx hy hz
      refine ⟨(u5_assoc_not_le hR h_incomp hx hy hz).symm, ?_⟩
      calc u5 e T R (u5 e T R x y) z = u5 e T R x (u5 e T R y z) :=
            u5_assoc_not_le hR h_incomp hx hy hz
        _ = u5 e T R (u5 e T R y z) x := hcomm _ _
        _ = u5 e T R y (u5 e T R z x) := u5_assoc_not_le hR h_incomp hy hz hx
        _ = u5 e T R y (u5 e T R x z) := by rw [hcomm z x]

/-- **Theorem `th3.5(ii)` ($U_6$)**: Dual to `isUninorm_u5_iff`. Let $S_e$ be a $t$-conorm on
$[e, 1]$ and $F$ a $t$-subnorm on $L$. Suppose $e \neq \bot$ and $x \parallel y$ for all
$x \in I_e$ and $y \in ]0, e]$. Then $U_6$ is a uninorm on $L$ with neutral element $e$ iff
$x < y$ for all $x \in I_e$ and $y \in ]e, 1]$. -/
theorem isUninorm_u6_iff {e : L} (he0 : e ≠ ⊥)
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L}
    (hS : IsLatticeTConorm S) (hF : IsTSubnorm F)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u6 e S F) ↔ ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc e ⊤, x < y := by
  rw [← isUninorm_dualOp_iff, dualOp_u6,
    isUninorm_u5_iff (e := OrderDual.toDual e) (fun h ↦ he0 (congrArg OrderDual.ofDual h))
      (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
      (isTSubconorm_dualOp_iff.mpr hF) ?_]
  · constructor
    · intro h x hx y hy
      exact h (OrderDual.toDual x) (mem_incompSet_toDual_iff.mpr hx) (OrderDual.toDual y)
        ⟨bot_le, OrderDual.toDual_lt_toDual.mpr hy.1⟩
    · intro h x hx y hy
      exact h (OrderDual.ofDual x) (mem_incompSet_ofDual_iff.mpr hx) (OrderDual.ofDual y)
        ⟨hy.2, hy.1⟩
  · intro x hx y hy
    exact (and_comm.mp (h_incomp (OrderDual.ofDual x) (mem_incompSet_ofDual_iff.mpr hx)
      (OrderDual.ofDual y) ⟨hy.2, hy.1⟩))

end Th35

section Corollaries31And32

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **Corollary `co3.1` (comparison with $U_R$)**: When $y < x$ for all $x \in I_e$ and
$y \in [0, e[$, and $(R'(x, y) : L) \le R(x, y)$ on $L \setminus [0, e]$, we have
$U_R(x, y) \le U_5(x, y)$ for all $x, y \in L$. -/
theorem u5_ge_uR {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
    (h_lt : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico ⊥ e, y < x)
    {R' : notIicSet e → notIicSet e → notIicSet e}
    (hR'_le : ∀ x y : notIicSet e, (R' x y : L) ≤ R x y) :
    ∀ x y : L, uR e T R' x y ≤ u5 e T R x y := by
  intro x y
  by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
  · rw [uR_of_le_le hx hy, u5_of_le_le hx hy]
  · rcases eq_or_lt_of_le hx with rfl | hxlt
    · rw [uR_of_e_not_le hy, u5_of_e_not_le hy]
    · rw [uR_of_lt_not_le hxlt hy, u5_of_lt_not_le_eq h_lt hxlt hy]
  · rcases eq_or_lt_of_le hy with rfl | hylt
    · rw [uR_of_not_le_e hx, u5_of_not_le_e hx]
    · rw [uR_of_not_le_lt hx hylt, u5_of_not_le_lt_eq h_lt hx hylt]
  · rw [uR_of_not_le_not_le hx hy]
    rcases eq_or_lt_or_mem_incompSet e x with h | hxgt | hxi
    · exact absurd h hx
    · rw [u5_of_gt_not_le hxgt hy]; exact le_top
    · rcases eq_or_lt_or_mem_incompSet e y with h | hygt | hyi
      · exact absurd h hy
      · rw [u5_of_not_le_gt hx hygt]; exact le_top
      · rw [u5_of_incomp_incomp hxi hyi]; exact hR'_le ⟨x, hx⟩ ⟨y, hy⟩

/-- **Corollary `co3.1` (restricted $t$-subconorm specialization)**: Under `hR : IsTSubconorm R`
and $y < x$ for all $x \in I_e$ and $y \in [0, e[$, $U_R$ formed with the restriction of $R$ to
$L \setminus [0, e]$ satisfies $U_R \le U_5$. -/
theorem u5_ge_uR_restrict {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
    (hR : IsTSubconorm R) (h_lt : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico ⊥ e, y < x) :
    ∀ x y : L, uR e T (restrictTSubconormCompl hR) x y ≤ u5 e T R x y :=
  u5_ge_uR h_lt (fun x y ↦ (coe_restrictTSubconormCompl hR x y).le)

/-- **Corollary `co3.1` (comparison with $U_\wedge$)**: For any $t$-subconorm $R$ on $L$, we have
$U_\wedge(x, y) \le U_5(x, y)$ for all $x, y \in L$. -/
theorem u5_ge_uInf {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
    (hR : IsTSubconorm R) : ∀ x y : L, uInf e T x y ≤ u5 e T R x y := by
  intro x y
  by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
  · rw [uInf_of_le_le hx hy, u5_of_le_le hx hy]
  · rcases eq_or_lt_of_le hx with rfl | hxlt
    · rw [uInf_of_e_not_le hy, u5_of_e_not_le hy]
    · rw [uInf_of_lt_not_le hxlt hy, u5_of_lt_not_le hxlt hy]
  · rcases eq_or_lt_of_le hy with rfl | hylt
    · rw [uInf_of_not_le_e hx, u5_of_not_le_e hx]
    · rw [uInf_of_not_le_lt hx hylt, u5_of_not_le_lt hx hylt]
  · rw [uInf_of_not_le_not_le hx hy]
    rcases eq_or_lt_or_mem_incompSet e x with h | hxgt | hxi
    · exact absurd h hx
    · rw [u5_of_gt_not_le hxgt hy]; exact le_top
    · rcases eq_or_lt_or_mem_incompSet e y with h | hygt | hyi
      · exact absurd h hy
      · rw [u5_of_not_le_gt hx hygt]; exact le_top
      · rw [u5_of_incomp_incomp hxi hyi]; exact hR.sup_le x y

/-- **Corollary `co3.2` (comparison with $U_F$)**: Dual to `u5_ge_uR`. When $x < y$ for all
$x \in I_e$ and $y \in ]e, 1]$, and $F(x, y) \le (F'(x, y) : L)$ on $L \setminus [e, 1]$, we have
$U_6(x, y) \le U_F(x, y)$ for all $x, y \in L$. -/
theorem u6_le_uF {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L}
    (h_lt : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc e ⊤, x < y)
    {F' : notIciSet e → notIciSet e → notIciSet e}
    (hF'_ge : ∀ x y : notIciSet e, F x y ≤ (F' x y : L)) :
    ∀ x y : L, u6 e S F x y ≤ uF e S F' x y := by
  intro x y
  change dualOp (uF e S F') (OrderDual.toDual x) (OrderDual.toDual y) ≤
    dualOp (u6 e S F) (OrderDual.toDual x) (OrderDual.toDual y)
  rw [dualOp_uF, dualOp_u6]
  refine u5_ge_uR (fun a ha b hb ↦ ?_) (fun a b ↦ ?_) (OrderDual.toDual x) (OrderDual.toDual y)
  · exact h_lt (OrderDual.ofDual a) (mem_incompSet_ofDual_iff.mpr ha) (OrderDual.ofDual b)
      ⟨hb.2, hb.1⟩
  · rw [coe_subnormToDualSubconorm, dualOp_apply]
    exact hF'_ge ⟨OrderDual.ofDual a, a.2⟩ ⟨OrderDual.ofDual b, b.2⟩

/-- **Corollary `co3.2` (restricted $t$-subnorm specialization)**: Dual to `u5_ge_uR_restrict`.
Under `hF : IsTSubnorm F` and $x < y$ for all $x \in I_e$ and $y \in ]e, 1]$, $U_F$ formed with
the restriction of $F$ to $L \setminus [e, 1]$ satisfies $U_6 \le U_F$. -/
theorem u6_le_uF_restrict {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L}
    (hF : IsTSubnorm F) (h_lt : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc e ⊤, x < y) :
    ∀ x y : L, u6 e S F x y ≤ uF e S (restrictTSubnormCompl hF) x y :=
  u6_le_uF h_lt (fun x y ↦ (coe_restrictTSubnormCompl hF x y).ge)

/-- **Corollary `co3.2` (comparison with $U_\vee$)**: Dual to `u5_ge_uInf`. For any $t$-subnorm
$F$ on $L$, we have $U_6(x, y) \le U_\vee(x, y)$ for all $x, y \in L$. -/
theorem u6_le_uSup {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L}
    (hF : IsTSubnorm F) : ∀ x y : L, u6 e S F x y ≤ uSup e S x y := by
  intro x y
  change dualOp (uSup e S) (OrderDual.toDual x) (OrderDual.toDual y) ≤
    dualOp (u6 e S F) (OrderDual.toDual x) (OrderDual.toDual y)
  rw [dualOp_uSup, dualOp_u6]
  exact u5_ge_uInf (isTSubconorm_dualOp_iff.mpr hF) (OrderDual.toDual x) (OrderDual.toDual y)

end Corollaries31And32

end Papers.arxiv_2208_06254
