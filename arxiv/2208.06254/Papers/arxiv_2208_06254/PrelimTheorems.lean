module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Yu Xiu and Yu-Xiu Jiang, "New
   structures for uninorms on bounded lattices", arXiv:2208.06254 (2022-08-07),
   https://arxiv.org/abs/2208.06254. Original paper copyright (c) 2022 Zhen-Yu Xiu and
   Yu-Xiu Jiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06254.Defs

/-!
# Preliminary Uninorm Constructions on Bounded Lattices (Section 2)

This module formalizes Theorems `th2.0`, `th2.3`, `th2.4`, and `th2.5` recalled in Section 2
of Zhen-Yu Xiu and Yu-Xiu Jiang, *New structures for uninorms on bounded lattices*
(`arXiv:2208.06254`), while Theorems `th2.1` and `th2.2` are established alongside their
refinements in `Papers.arxiv_2208_06254.ModifiedUninorms`.

## Main declarations

- `Papers.arxiv_2208_06254.isUninorm_uDisj`, `isUninorm_uConj`: Dan–Hu (2020) disjunctive
  and conjunctive uninorms $U_d$ and $U_c$ (`th2.5`, with $T$ on $[0, e]$, $S$ on $[e, 1]$,
  and $a = e$).
- `Papers.arxiv_2208_06254.isUninorm_uTe`, `isUninorm_uSe`: Dan–Hu (2020) uninorms $U_{(T, e)}$
  and $U_{(S, e)}$ (`th2.0`, with $S_e$ a $t$-conorm on $[e, 1]$).
- `Papers.arxiv_2208_06254.isUninorm_uR_iff`, `isUninorm_uF_iff`: Zhang et al. (2021) iff
  characterizations of $U_R$ and $U_F$ (`th2.3`).
- `Papers.arxiv_2208_06254.isUninorm_uInf_iff`, `isUninorm_uSup_iff`: Çaylı (2021) iff
  characterizations of $U_\wedge$ and $U_\vee$ (`th2.4`).

## Source correspondence

- : `isUninorm_uTe`, `isUninorm_uSe`
- : `isUninorm_uR_iff`, `isUninorm_uF_iff`
- : `isUninorm_uInf_iff`, `isUninorm_uSup_iff`
- : `isUninorm_uDisj`, `isUninorm_uConj`

## Formalization Notes

See `README.md#formalization-notes` for Theorem `th2.0` (`S_e` $t$-norm vs $t$-conorm) and
Theorem `th2.5` (operator domain and parameter $a$).
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section SharedHelpers

/-- Helper: if `¬ v ≤ e` and `¬ e < v`, then `v ∈ incompSet e`. -/
lemma mem_incompSet_of_not_le_of_not_gt {L : Type*} [Preorder L] {e v : L}
    (h1 : ¬ v ≤ e) (h2 : ¬ e < v) : v ∈ incompSet e :=
  ⟨h1, fun hev ↦ h2 (lt_of_le_not_ge hev h1)⟩

/-- Associativity helper using `IsUninorm` boundary reduction: if `H` is commutative with
neutral `e`, and `H` is associative whenever `x, y, z ≠ e`, then `H` is associative everywhere. -/
lemma assoc_of_ne_neut {L : Type*} {e : L} {H : L → L → L} (hcomm : ∀ a b, H a b = H b a)
    (hneut : ∀ a, H e a = a)
    (hint : ∀ x y z, x ≠ e → y ≠ e → z ≠ e → H (H x y) z = H x (H y z)) :
    ∀ x y z, H (H x y) z = H x (H y z) := by
  intro x y z
  by_cases hx : x = e
  · subst hx; rw [hneut, hneut]
  · by_cases hy : y = e
    · subst hy; rw [hcomm x _, hneut, hneut]
    · by_cases hz : z = e
      · subst hz; rw [hcomm _ _, hneut, hcomm y _, hneut]
      · exact hint x y z hx hy hz

/-- Associativity helper when `e` is neutral and `⊤` is absorbing. -/
lemma assoc_of_ne_neut_top {L : Type*} [PartialOrder L] [OrderTop L] {e : L} {H : L → L → L}
    (hcomm : ∀ a b, H a b = H b a) (hneut : ∀ a, H e a = a) (htop : ∀ a, H ⊤ a = ⊤)
    (hint : ∀ x y z, x ≠ e → x ≠ ⊤ → y ≠ e → y ≠ ⊤ → z ≠ e → z ≠ ⊤ →
      H (H x y) z = H x (H y z)) :
    ∀ x y z, H (H x y) z = H x (H y z) := by
  refine assoc_of_ne_neut hcomm hneut ?_
  intro x y z hxe hye hze
  by_cases hxt : x = ⊤
  · subst hxt; rw [htop, htop, htop]
  · by_cases hyt : y = ⊤
    · subst hyt; rw [hcomm x ⊤, htop, htop, hcomm x ⊤, htop]
    · by_cases hzt : z = ⊤
      · subst hzt; rw [hcomm (H x y) ⊤, htop, hcomm y ⊤, htop, hcomm x ⊤, htop]
      · exact hint x y z hxe hxt hye hyt hze hzt

/-- Associativity helper when `e` is neutral, `⊥` is absorbing everywhere, `⊤` is absorbing on
`L \ {⊥}`, and `H` avoids `⊥` off `{⊥}`. -/
lemma assoc_of_ne_neut_bot_top {L : Type*} [PartialOrder L] [BoundedOrder L] {e : L}
    {H : L → L → L} (hcomm : ∀ a b, H a b = H b a) (hneut : ∀ a, H e a = a)
    (hbot : ∀ a, H ⊥ a = ⊥) (htop : ∀ a, a ≠ ⊥ → H ⊤ a = ⊤)
    (hne_bot : ∀ a b, a ≠ ⊥ → b ≠ ⊥ → H a b ≠ ⊥)
    (hint : ∀ x y z, x ≠ ⊥ → x ≠ e → x ≠ ⊤ → y ≠ ⊥ → y ≠ e → y ≠ ⊤ →
      z ≠ ⊥ → z ≠ e → z ≠ ⊤ → H (H x y) z = H x (H y z)) :
    ∀ x y z, H (H x y) z = H x (H y z) := by
  refine assoc_of_ne_neut hcomm hneut ?_
  intro x y z hxe hye hze
  by_cases hxb : x = ⊥
  · subst hxb; rw [hbot, hbot, hbot]
  · by_cases hyb : y = ⊥
    · subst hyb; rw [hcomm x ⊥, hbot, hbot, hcomm x ⊥, hbot]
    · by_cases hzb : z = ⊥
      · subst hzb; rw [hcomm (H x y) ⊥, hbot, hcomm y ⊥, hbot, hcomm x ⊥, hbot]
      · by_cases hxt : x = ⊤
        · subst hxt
          rw [htop y hyb, htop (H y z) (hne_bot y z hyb hzb), htop z hzb]
        · by_cases hyt : y = ⊤
          · subst hyt
            rw [hcomm x ⊤, htop x hxb, htop z hzb, hcomm x ⊤, htop x hxb]
          · by_cases hzt : z = ⊤
            · subst hzt
              rw [hcomm (H x y) ⊤, htop (H x y) (hne_bot x y hxb hyb),
                hcomm y ⊤, htop y hyb, hcomm x ⊤, htop x hxb]
            · exact hint x y z hxb hxe hxt hyb hye hyt hzb hze hzt

variable {L : Type*} [Lattice L]

/-- Shared 3-case associativity lemma for `T`-operations on `[0, e]`. -/
lemma isLatticeTNorm_assoc_three {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    (hT : IsLatticeTNorm T) {x y z : L} (hx : x ≤ e) (hy : y ≤ e) (hz : z ≤ e) :
    (T ⟨(T ⟨x, hx⟩ ⟨y, hy⟩ : L), (T ⟨x, hx⟩ ⟨y, hy⟩).2⟩ ⟨z, hz⟩ : L) =
    (T ⟨x, hx⟩ ⟨(T ⟨y, hy⟩ ⟨z, hz⟩ : L), (T ⟨y, hy⟩ ⟨z, hz⟩).2⟩ : L) :=
  congrArg Subtype.val (hT.assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)

/-- Shared 3-case associativity lemma for `S`-operations on `[e, 1]`. -/
lemma isLatticeTConorm_assoc_three {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hS : IsLatticeTConorm S) {x y z : L} (hx : e ≤ x) (hy : e ≤ y) (hz : e ≤ z) :
    (S ⟨(S ⟨x, hx⟩ ⟨y, hy⟩ : L), (S ⟨x, hx⟩ ⟨y, hy⟩).2⟩ ⟨z, hz⟩ : L) =
    (S ⟨x, hx⟩ ⟨(S ⟨y, hy⟩ ⟨z, hz⟩ : L), (S ⟨y, hy⟩ ⟨z, hz⟩).2⟩ : L) :=
  congrArg Subtype.val (hS.assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)

end SharedHelpers

section Th25AndTh20

variable {L : Type*} [Lattice L]

private lemma uDisj_of_le_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    uDisj e T S x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical
  simp only [uDisj_apply, hx, hy, and_self, ↓reduceDIte]

private lemma uDisj_of_gt_gt {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {x y : L} (hx : e < x) (hy : e < y) :
    uDisj e T S x y = (S ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩ : L) := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ not_le_of_gt hx h.1
  simp only [uDisj_apply, h1, ↓reduceDIte, hx, hy, and_self]

private lemma uDisj_of_not_le_of_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {x y : L} (hx : ¬ x ≤ e) (hy : y ≤ e) :
    uDisj e T S x y = x := by
  classical
  have h1 : (x ≤ e ∧ y ≤ e) = False := eq_false (fun h ↦ hx h.1)
  have h2 : (e < x ∧ e < y) = False := eq_false (fun h ↦ not_lt_of_ge hy h.2)
  have h3 : ((x ∈ incompSet e ∨ e < x) ∧ y ≤ e) = True := eq_true (by
    by_cases hex : e ≤ x
    · exact ⟨Or.inr (lt_of_le_not_ge hex hx), hy⟩
    · exact ⟨Or.inl ⟨hx, hex⟩, hy⟩)
  rw [uDisj_apply]
  simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]

private lemma uDisj_of_le_of_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {x y : L} (hx : x ≤ e) (hy : ¬ y ≤ e) :
    uDisj e T S x y = y := by
  classical
  have h1 : (x ≤ e ∧ y ≤ e) = False := eq_false (fun h ↦ hy h.2)
  have h2 : (e < x ∧ e < y) = False := eq_false (fun h ↦ not_lt_of_ge hx h.1)
  have h3 : ((x ∈ incompSet e ∨ e < x) ∧ y ≤ e) = False := eq_false (fun h ↦ hy h.2)
  have h4 : (x ≤ e ∧ (y ∈ incompSet e ∨ e < y)) = True := eq_true (by
    by_cases hey : e ≤ y
    · exact ⟨hx, Or.inr (lt_of_le_not_ge hey hy)⟩
    · exact ⟨hx, Or.inl ⟨hy, hey⟩⟩)
  rw [uDisj_apply]
  simp only [h1, ↓reduceDIte, h2, h3, h4, ↓reduceIte]

private lemma uDisj_of_not_le_any {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {x y : L} (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) :
    uDisj e T S x y = (S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩ : L) := by
  classical
  by_cases hgt : e < x ∧ e < y
  · rw [uDisj_of_gt_gt hgt.1 hgt.2]
    exact congrArg Subtype.val
      (congrArg₂ S (Subtype.ext (sup_eq_left.mpr (le_of_lt hgt.1)).symm)
        (Subtype.ext (sup_eq_left.mpr (le_of_lt hgt.2)).symm))
  · have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hx h.1
    have h3 : ¬ ((x ∈ incompSet e ∨ e < x) ∧ y ≤ e) := fun h ↦ hy h.2
    have h4 : ¬ (x ≤ e ∧ (y ∈ incompSet e ∨ e < y)) := fun h ↦ hx h.1
    simp only [uDisj_apply, h1, ↓reduceDIte, hgt, h3, ↓reduceIte, h4]

private lemma uDisj_comm {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) (x y : L) :
    uDisj e T S x y = uDisj e T S y x := by
  by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
  · rw [uDisj_of_le_le hx hy, uDisj_of_le_le hy hx]; exact congrArg Subtype.val (hT.comm _ _)
  · rw [uDisj_of_le_of_not_le hx hy, uDisj_of_not_le_of_le hy hx]
  · rw [uDisj_of_not_le_of_le hx hy, uDisj_of_le_of_not_le hy hx]
  · rw [uDisj_of_not_le_any hx hy, uDisj_of_not_le_any hy hx]
    exact congrArg Subtype.val (hS.comm _ _)

/-- **Theorem `th2.5` (disjunctive part $U_d$)**: Given a $t$-norm `T` on `[0, e]` and a $t$-conorm
`S` on `[e, 1]`, $U_d$ (with parameter $a = e$) is a uninorm on `L` with neutral element `e`. -/
theorem isUninorm_uDisj {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) :
    IsUninorm e (uDisj e T S) := by
  have hcomm : ∀ x y, uDisj e T S x y = uDisj e T S y x := uDisj_comm hT hS
  have hneut : ∀ x, uDisj e T S e x = x := by
    intro x
    by_cases hx : x ≤ e
    · rw [uDisj_of_le_le le_rfl hx]
      exact congrArg Subtype.val (hT.top_left ⟨x, hx⟩)
    · rw [uDisj_of_le_of_not_le le_rfl hx]
  have hmono : ∀ ⦃x₁ x₂ y₁ y₂ : L⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      uDisj e T S x₁ y₁ ≤ uDisj e T S x₂ y₂ := by
    suffices h : ∀ ⦃x y : L⦄, x ≤ y → ∀ z, uDisj e T S x z ≤ uDisj e T S y z by
      intro x₁ x₂ y₁ y₂ hx hy
      exact (h hx y₁).trans (by rw [hcomm x₂ y₁, hcomm x₂ y₂]; exact h hy x₂)
    intro x y hxy z
    by_cases hx : x ≤ e <;> by_cases hy : y ≤ e <;> by_cases hz : z ≤ e
    · rw [uDisj_of_le_le hx hz, uDisj_of_le_le hy hz]
      exact hT.mono (show (⟨x, hx⟩ : Set.Iic e) ≤ ⟨y, hy⟩ from hxy) le_rfl
    · rw [uDisj_of_le_of_not_le hx hz, uDisj_of_le_of_not_le hy hz]
    · rw [uDisj_of_le_le hx hz, uDisj_of_not_le_of_le hy hz]
      exact (show (T ⟨x, hx⟩ ⟨z, hz⟩ : L) ≤ x from hT.le_left ⟨x, hx⟩ ⟨z, hz⟩).trans hxy
    · rw [uDisj_of_le_of_not_le hx hz, uDisj_of_not_le_any hy hz]
      have hz' : z ≤ (⟨z ⊔ e, le_sup_right⟩ : Set.Ici e).1 := le_sup_left
      exact hz'.trans (hS.right_le ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩)
    · exfalso; exact hx (hxy.trans hy)
    · exfalso; exact hx (hxy.trans hy)
    · rw [uDisj_of_not_le_of_le hx hz, uDisj_of_not_le_of_le hy hz]; exact hxy
    · rw [uDisj_of_not_le_any hx hz, uDisj_of_not_le_any hy hz]
      exact hS.mono (show (⟨x ⊔ e, le_sup_right⟩ : Set.Ici e) ≤ ⟨y ⊔ e, le_sup_right⟩ from
        sup_le_sup_right hxy e) le_rfl
  refine ⟨?_, hcomm, hmono, hneut⟩
  let A : Bool → Set L := fun b ↦ bif b then notIicSet e else Set.Iic e
  have hunion : ∀ w : L, w ∈ ⋃ i, A i := by
    intro w
    rw [Set.mem_iUnion]
    by_cases hw : w ≤ e
    · exact ⟨false, hw⟩
    · exact ⟨true, hw⟩
  intro x y z
  refine associative_of_isAltAssoc hcomm A ?_ x (hunion x) y (hunion y) z (hunion z)
  intro i j k hij hjk
  cases i <;> cases j <;> cases k
  · intro x hx y hy z hz
    simp only [A, Bool.cond_false, Set.mem_Iic] at hx hy hz
    have hxy : uDisj e T S x y ≤ e := by rw [uDisj_of_le_le hx hy]; exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
    have hyz : uDisj e T S y z ≤ e := by rw [uDisj_of_le_le hy hz]; exact (T ⟨y, hy⟩ ⟨z, hz⟩).2
    have hxz : uDisj e T S x z ≤ e := by rw [uDisj_of_le_le hx hz]; exact (T ⟨x, hx⟩ ⟨z, hz⟩).2
    refine ⟨?_, ?_⟩
    · have hL : uDisj e T S x (uDisj e T S y z) =
          (T ⟨x, hx⟩ ⟨uDisj e T S y z, hyz⟩ : L) := uDisj_of_le_le hx hyz
      have hL' : (⟨uDisj e T S y z, hyz⟩ : Set.Iic e) = T ⟨y, hy⟩ ⟨z, hz⟩ :=
        Subtype.ext (uDisj_of_le_le hy hz)
      have hR1 : uDisj e T S (uDisj e T S x y) z =
          (T ⟨uDisj e T S x y, hxy⟩ ⟨z, hz⟩ : L) := uDisj_of_le_le hxy hz
      have hR1' : (⟨uDisj e T S x y, hxy⟩ : Set.Iic e) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (uDisj_of_le_le hx hy)
      rw [hL, hL', hR1, hR1']
      exact congrArg Subtype.val (hT.assoc _ _ _).symm
    · have hL : uDisj e T S (uDisj e T S x y) z =
          (T ⟨uDisj e T S x y, hxy⟩ ⟨z, hz⟩ : L) := uDisj_of_le_le hxy hz
      have hL' : (⟨uDisj e T S x y, hxy⟩ : Set.Iic e) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (uDisj_of_le_le hx hy)
      have hR1 : uDisj e T S y (uDisj e T S x z) =
          (T ⟨y, hy⟩ ⟨uDisj e T S x z, hxz⟩ : L) := uDisj_of_le_le hy hxz
      have hR1' : (⟨uDisj e T S x z, hxz⟩ : Set.Iic e) = T ⟨x, hx⟩ ⟨z, hz⟩ :=
        Subtype.ext (uDisj_of_le_le hx hz)
      rw [hL, hL', hR1, hR1']
      apply congrArg Subtype.val
      calc T (T ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩
          = T ⟨x, hx⟩ (T ⟨y, hy⟩ ⟨z, hz⟩) := hT.assoc _ _ _
        _ = T (T ⟨y, hy⟩ ⟨z, hz⟩) ⟨x, hx⟩ := hT.comm _ _
        _ = T ⟨y, hy⟩ (T ⟨z, hz⟩ ⟨x, hx⟩) := hT.assoc _ _ _
        _ = T ⟨y, hy⟩ (T ⟨x, hx⟩ ⟨z, hz⟩) := by congr 1; exact hT.comm _ _
  · intro x hx y hy z hz
    simp only [A, Bool.cond_false, Bool.cond_true, Set.mem_Iic, mem_notIicSet_iff] at hx hy hz
    have hxy : uDisj e T S x y ≤ e := by rw [uDisj_of_le_le hx hy]; exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
    rw [uDisj_of_le_of_not_le hy hz, uDisj_of_le_of_not_le hx hz,
      uDisj_of_le_of_not_le hxy hz, uDisj_of_le_of_not_le hy hz]
    exact ⟨rfl, rfl⟩
  · exact absurd hjk (by decide)
  · intro x hx y hy z hz
    simp only [A, Bool.cond_false, Bool.cond_true, Set.mem_Iic, mem_notIicSet_iff] at hx hy hz
    have hyz_nle : ¬ uDisj e T S y z ≤ e := by
      rw [uDisj_of_not_le_any hy hz]
      intro hle
      have h1 : (y ⊔ e : L) ≤ (S ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩ : L) :=
        hS.left_le ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩
      exact hy (le_sup_left.trans (h1.trans hle))
    rw [uDisj_of_le_of_not_le hx hyz_nle, uDisj_of_le_of_not_le hx hy,
      uDisj_of_le_of_not_le hx hz]
    exact ⟨rfl, rfl⟩
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hjk (by decide)
  · intro x hx y hy z hz
    simp only [A, Bool.cond_true, mem_notIicSet_iff] at hx hy hz
    have hxy_nle : ¬ uDisj e T S x y ≤ e := by
      rw [uDisj_of_not_le_any hx hy]
      intro hle
      have h1 : (x ⊔ e : L) ≤ (S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩ : L) :=
        hS.left_le ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩
      exact hx (le_sup_left.trans (h1.trans hle))
    have hyz_nle : ¬ uDisj e T S y z ≤ e := by
      rw [uDisj_of_not_le_any hy hz]
      intro hle
      have h1 : (y ⊔ e : L) ≤ (S ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩ : L) :=
        hS.left_le ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩
      exact hy (le_sup_left.trans (h1.trans hle))
    have hxz_nle : ¬ uDisj e T S x z ≤ e := by
      rw [uDisj_of_not_le_any hx hz]
      intro hle
      have h1 : (x ⊔ e : L) ≤ (S ⟨x ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩ : L) :=
        hS.left_le ⟨x ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩
      exact hx (le_sup_left.trans (h1.trans hle))
    have hxy_ge : e ≤ uDisj e T S x y := by
      rw [uDisj_of_not_le_any hx hy]
      exact (S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩).2
    have hyz_ge : e ≤ uDisj e T S y z := by
      rw [uDisj_of_not_le_any hy hz]
      exact (S ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩).2
    have hxz_ge : e ≤ uDisj e T S x z := by
      rw [uDisj_of_not_le_any hx hz]
      exact (S ⟨x ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩).2
    have hL1 : uDisj e T S x (uDisj e T S y z) =
        (S ⟨x ⊔ e, le_sup_right⟩ ⟨uDisj e T S y z ⊔ e, le_sup_right⟩ : L) :=
      uDisj_of_not_le_any hx hyz_nle
    have hS1 : (⟨uDisj e T S y z ⊔ e, le_sup_right⟩ : Set.Ici e) =
        S ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩ :=
      Subtype.ext ((sup_eq_left.mpr hyz_ge).trans (uDisj_of_not_le_any hy hz))
    have hR1 : uDisj e T S (uDisj e T S x y) z =
        (S ⟨uDisj e T S x y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩ : L) :=
      uDisj_of_not_le_any hxy_nle hz
    have hS2 : (⟨uDisj e T S x y ⊔ e, le_sup_right⟩ : Set.Ici e) =
        S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩ :=
      Subtype.ext ((sup_eq_left.mpr hxy_ge).trans (uDisj_of_not_le_any hx hy))
    have hR2 : uDisj e T S y (uDisj e T S x z) =
        (S ⟨y ⊔ e, le_sup_right⟩ ⟨uDisj e T S x z ⊔ e, le_sup_right⟩ : L) :=
      uDisj_of_not_le_any hy hxz_nle
    have hS3 : (⟨uDisj e T S x z ⊔ e, le_sup_right⟩ : Set.Ici e) =
        S ⟨x ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩ :=
      Subtype.ext ((sup_eq_left.mpr hxz_ge).trans (uDisj_of_not_le_any hx hz))
    refine ⟨?_, ?_⟩
    · rw [hL1, hR1, hS1, hS2]
      exact congrArg Subtype.val (hS.assoc _ _ _).symm
    · rw [hR1, hR2, hS2, hS3]
      apply congrArg Subtype.val
      calc S (S ⟨x ⊔ e, le_sup_right⟩ ⟨y ⊔ e, le_sup_right⟩) ⟨z ⊔ e, le_sup_right⟩
          = S ⟨x ⊔ e, le_sup_right⟩ (S ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩) :=
            hS.assoc _ _ _
        _ = S (S ⟨y ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩) ⟨x ⊔ e, le_sup_right⟩ :=
            hS.comm _ _
        _ = S ⟨y ⊔ e, le_sup_right⟩ (S ⟨z ⊔ e, le_sup_right⟩ ⟨x ⊔ e, le_sup_right⟩) :=
            hS.assoc _ _ _
        _ = S ⟨y ⊔ e, le_sup_right⟩ (S ⟨x ⊔ e, le_sup_right⟩ ⟨z ⊔ e, le_sup_right⟩) := by
            congr 1; exact hS.comm _ _

/-- **Theorem `th2.5` (conjunctive part $U_c$)**: Dual to `isUninorm_uDisj`. -/
theorem isUninorm_uConj {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {S : Set.Ici e → Set.Ici e → Set.Ici e} (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) :
    IsUninorm e (uConj e T S) := by
  rw [← isUninorm_dualOp_iff, dualOp_uConj]
  exact isUninorm_uDisj (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
    (isLatticeTConorm_tNormToDualConorm_iff.mpr hT)

private lemma uTe_eq_uDisj_sup (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) :
    uTe e T = uDisj e T (fun x y : Set.Ici e ↦ x ⊔ y) := by
  classical
  ext x y
  by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
  · rw [uDisj_of_le_le hx hy, uTe_apply]
    simp only [hx, hy, and_self, ↓reduceDIte]
  · rw [uDisj_of_le_of_not_le hx hy, uTe_apply]
    by_cases hyi : y ∈ incompSet e
    · simp only [hx, hy, and_false, ↓reduceDIte, hyi, and_self, ↓reduceIte]
    · have hey : e ≤ y := by by_contra h; exact hyi ⟨hy, h⟩
      simp only [hx, hy, and_false, ↓reduceDIte, hyi, and_false, ↓reduceIte]
      change x ⊔ y ⊔ e = y
      rw [sup_of_le_right (hx.trans hey), sup_of_le_left hey]
  · rw [uDisj_of_not_le_of_le hx hy, uTe_apply]
    by_cases hxi : x ∈ incompSet e
    · simp only [hx, hy, false_and, ↓reduceDIte, hxi, and_self, ↓reduceIte]
    · have hex : e ≤ x := by by_contra h; exact hxi ⟨hx, h⟩
      simp only [hx, hy, false_and, ↓reduceDIte, hxi, ↓reduceIte]
      change x ⊔ y ⊔ e = x
      rw [sup_of_le_left (hy.trans hex), sup_of_le_left hex]
  · rw [uDisj_of_not_le_any hx hy, uTe_apply]
    have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hx h.1
    have h2 : ¬ (x ∈ incompSet e ∧ y ≤ e) := fun h ↦ hy h.2
    have h3 : ¬ (x ≤ e ∧ y ∈ incompSet e) := fun h ↦ hx h.1
    simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
    change x ⊔ y ⊔ e = (x ⊔ e) ⊔ (y ⊔ e)
    ac_rfl

/-- **Theorem `th2.0` ($U_{(T, e)}$)**: Let $T_e$ be a $t$-norm on $[0, e]$. Then $U_{(T, e)}$ is a
uninorm on $L$ with neutral element $e$. -/
theorem isUninorm_uTe {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} (hT : IsLatticeTNorm T) :
    IsUninorm e (uTe e T) := by
  rw [uTe_eq_uDisj_sup]
  exact isUninorm_uDisj hT sup_isLatticeTConorm

/-- **Theorem `th2.0` ($U_{(S, e)}$)**: Let $S_e$ be a $t$-conorm on $[e, 1]$. Then $U_{(S, e)}$ is
a uninorm on $L$ with neutral element $e$. -/
theorem isUninorm_uSe {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e} (hS : IsLatticeTConorm S) :
    IsUninorm e (uSe e S) := by
  rw [← isUninorm_dualOp_iff, dualOp_uSe]
  exact isUninorm_uTe (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)

end Th25AndTh20

section Th23

variable {L : Type*} [Lattice L]

private lemma uR_of_le_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e} {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    uR e T R x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical
  simp only [uR_apply, hx, hy, ↓reduceDIte]

private lemma uR_of_lt_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e} {x y : L} (hx : x < e) (hy : ¬ y ≤ e) :
    uR e T R x y = x := by
  classical
  simp only [uR_apply, le_of_lt hx, hy, hx, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_not_le_lt {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e} {x y : L} (hx : ¬ x ≤ e) (hy : y < e) :
    uR e T R x y = y := by
  classical
  simp only [uR_apply, hx, le_of_lt hy, hy, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_e_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e} {y : L} (hy : ¬ y ≤ e) :
    uR e T R e y = y := by
  classical
  simp only [uR_apply, le_rfl, hy, lt_irrefl e, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_not_le_e {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e} {x : L} (hx : ¬ x ≤ e) :
    uR e T R x e = x := by
  classical
  simp only [uR_apply, hx, le_rfl, lt_irrefl e, ↓reduceDIte, ↓reduceIte]

private lemma uR_of_not_le_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e} {x y : L} (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) :
    uR e T R x y = (R ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical
  simp only [uR_apply, hx, hy, ↓reduceDIte]

variable [BoundedOrder L]

/-- **Theorem `th2.3(i)` ($U_R$)**: Let $T_e$ be a $t$-norm on $[0, e]$ and $R$ a $t$-subconorm on
$L \setminus [0, e]$. Then $U_R$ is a uninorm on $L$ with neutral element $e$ iff $y < x$ for all
$x \in I_e$ and $y \in ]0, e[$. -/
theorem isUninorm_uR_iff {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    {R : notIicSet e → notIicSet e → notIicSet e}
    (hT : IsLatticeTNorm T) (hR : IsSubconormOn (notIicSet e) R) :
    IsUninorm e (uR e T R) ↔ ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioo ⊥ e, y < x := by
  constructor
  · intro hU x hx y hy
    have hmono := hU.mono (le_of_lt hy.2) (le_refl x)
    rw [uR_of_lt_not_le hy.2 hx.1, uR_of_e_not_le hx.1] at hmono
    exact lt_of_le_of_ne hmono (fun heq ↦ hx.1 (heq ▸ le_of_lt hy.2))
  · intro h_lt
    have h_lt_bot : ∀ x ∈ notIicSet e, ∀ y : L, y < e → y < x := by
      intro x hx y hy
      by_cases hxe : e ≤ x
      · exact lt_of_lt_of_le hy hxe
      · have hxi : x ∈ incompSet e := ⟨hx, hxe⟩
        by_cases hyb : y = ⊥
        · subst hyb
          exact bot_lt_iff_ne_bot.mpr (fun hxb ↦ hx (hxb ▸ bot_le))
        · exact h_lt x hxi y ⟨bot_lt_iff_ne_bot.mpr hyb, hy⟩
    have hcomm : ∀ x y, uR e T R x y = uR e T R y x := by
      intro x y
      by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
      · rw [uR_of_le_le hx hy, uR_of_le_le hy hx]; exact congrArg Subtype.val (hT.comm _ _)
      · rcases eq_or_lt_of_le hx with rfl | hxlt
        · rw [uR_of_e_not_le hy, uR_of_not_le_e hy]
        · rw [uR_of_lt_not_le hxlt hy, uR_of_not_le_lt hy hxlt]
      · rcases eq_or_lt_of_le hy with rfl | hylt
        · rw [uR_of_not_le_e hx, uR_of_e_not_le hx]
        · rw [uR_of_not_le_lt hx hylt, uR_of_lt_not_le hylt hx]
      · rw [uR_of_not_le_not_le hx hy, uR_of_not_le_not_le hy hx]
        exact congrArg Subtype.val (hR.comm _ _)
    have hneut : ∀ x, uR e T R e x = x := by
      intro x
      by_cases hx : x ≤ e
      · rw [uR_of_le_le le_rfl hx]; exact congrArg Subtype.val (hT.top_left ⟨x, hx⟩)
      · rw [uR_of_e_not_le hx]
    have hmono : ∀ ⦃x₁ x₂ y₁ y₂ : L⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → uR e T R x₁ y₁ ≤ uR e T R x₂ y₂ := by
      suffices h : ∀ ⦃x y : L⦄, x ≤ y → ∀ z, uR e T R x z ≤ uR e T R y z by
        intro x₁ x₂ y₁ y₂ hx hy
        exact (h hx y₁).trans (by rw [hcomm x₂ y₁, hcomm x₂ y₂]; exact h hy x₂)
      intro x y hxy z
      by_cases hx : x ≤ e <;> by_cases hy : y ≤ e <;> by_cases hz : z ≤ e
      · rw [uR_of_le_le hx hz, uR_of_le_le hy hz]
        exact hT.mono (show (⟨x, hx⟩ : Set.Iic e) ≤ ⟨y, hy⟩ from hxy) le_rfl
      · rcases eq_or_lt_of_le hx with rfl | hxlt <;> rcases eq_or_lt_of_le hy with rfl | hylt
        · rw [uR_of_e_not_le hz]
        · exfalso; exact not_lt_of_ge hxy hylt
        · rw [uR_of_lt_not_le hxlt hz, uR_of_e_not_le hz]
          exact le_of_lt (h_lt_bot z hz x hxlt)
        · rw [uR_of_lt_not_le hxlt hz, uR_of_lt_not_le hylt hz]; exact hxy
      · rcases eq_or_lt_of_le hz with hzeq | hzlt
        · subst hzeq
          rw [uR_of_le_le hx le_rfl, uR_of_not_le_e hy]
          have h1 : (T ⟨x, hx⟩ ⟨z, le_rfl⟩ : L) = x := by
            have hztop : (⟨z, le_rfl⟩ : Set.Iic z) = ⊤ := Subtype.ext rfl
            rw [hztop]
            exact congrArg Subtype.val (hT.top_right ⟨x, hx⟩)
          rw [h1]; exact hxy
        · rw [uR_of_le_le hx (le_of_lt hzlt), uR_of_not_le_lt hy hzlt]
          exact hT.le_right ⟨x, hx⟩ ⟨z, le_of_lt hzlt⟩
      · rcases eq_or_lt_of_le hx with rfl | hxlt
        · rw [uR_of_e_not_le hz, uR_of_not_le_not_le hy hz]
          exact le_sup_right.trans (hR.sup_le ⟨y, hy⟩ ⟨z, hz⟩)
        · rw [uR_of_lt_not_le hxlt hz, uR_of_not_le_not_le hy hz]
          exact (le_of_lt (h_lt_bot z hz x hxlt)).trans
            (le_sup_right.trans (hR.sup_le ⟨y, hy⟩ ⟨z, hz⟩))
      · exfalso; exact hx (hxy.trans hy)
      · exfalso; exact hx (hxy.trans hy)
      · rcases eq_or_lt_of_le hz with rfl | hzlt
        · rw [uR_of_not_le_e hx, uR_of_not_le_e hy]; exact hxy
        · rw [uR_of_not_le_lt hx hzlt, uR_of_not_le_lt hy hzlt]
      · rw [uR_of_not_le_not_le hx hz, uR_of_not_le_not_le hy hz]
        exact hR.mono (show (⟨x, hx⟩ : notIicSet e) ≤ ⟨y, hy⟩ from hxy) le_rfl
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
      have hxy : uR e T R x y ≤ e := by
        rw [uR_of_le_le (le_of_lt hx) (le_of_lt hy)]; exact (T ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩).2
      have hyz : uR e T R y z ≤ e := by
        rw [uR_of_le_le (le_of_lt hy) (le_of_lt hz)]; exact (T ⟨y, le_of_lt hy⟩ ⟨z, le_of_lt hz⟩).2
      have hxz : uR e T R x z ≤ e := by
        rw [uR_of_le_le (le_of_lt hx) (le_of_lt hz)]; exact (T ⟨x, le_of_lt hx⟩ ⟨z, le_of_lt hz⟩).2
      refine ⟨?_, ?_⟩
      · have hL : uR e T R x (uR e T R y z) =
            (T ⟨x, le_of_lt hx⟩ ⟨uR e T R y z, hyz⟩ : L) :=
          uR_of_le_le (le_of_lt hx) hyz
        have hL' : (⟨uR e T R y z, hyz⟩ : Set.Iic e) = T ⟨y, le_of_lt hy⟩ ⟨z, le_of_lt hz⟩ :=
          Subtype.ext (uR_of_le_le (le_of_lt hy) (le_of_lt hz))
        have hR1 : uR e T R (uR e T R x y) z =
            (T ⟨uR e T R x y, hxy⟩ ⟨z, le_of_lt hz⟩ : L) :=
          uR_of_le_le hxy (le_of_lt hz)
        have hR1' : (⟨uR e T R x y, hxy⟩ : Set.Iic e) = T ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩ :=
          Subtype.ext (uR_of_le_le (le_of_lt hx) (le_of_lt hy))
        rw [hL, hL', hR1, hR1']
        exact congrArg Subtype.val (hT.assoc _ _ _).symm
      · have hL : uR e T R (uR e T R x y) z =
            (T ⟨uR e T R x y, hxy⟩ ⟨z, le_of_lt hz⟩ : L) :=
          uR_of_le_le hxy (le_of_lt hz)
        have hL' : (⟨uR e T R x y, hxy⟩ : Set.Iic e) = T ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩ :=
          Subtype.ext (uR_of_le_le (le_of_lt hx) (le_of_lt hy))
        have hR1 : uR e T R y (uR e T R x z) =
            (T ⟨y, le_of_lt hy⟩ ⟨uR e T R x z, hxz⟩ : L) :=
          uR_of_le_le (le_of_lt hy) hxz
        have hR1' : (⟨uR e T R x z, hxz⟩ : Set.Iic e) = T ⟨x, le_of_lt hx⟩ ⟨z, le_of_lt hz⟩ :=
          Subtype.ext (uR_of_le_le (le_of_lt hx) (le_of_lt hz))
        rw [hL, hL', hR1, hR1']
        apply congrArg Subtype.val
        calc T (T ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩) ⟨z, le_of_lt hz⟩
            = T ⟨x, le_of_lt hx⟩ (T ⟨y, le_of_lt hy⟩ ⟨z, le_of_lt hz⟩) := hT.assoc _ _ _
          _ = T (T ⟨y, le_of_lt hy⟩ ⟨z, le_of_lt hz⟩) ⟨x, le_of_lt hx⟩ := hT.comm _ _
          _ = T ⟨y, le_of_lt hy⟩ (T ⟨z, le_of_lt hz⟩ ⟨x, le_of_lt hx⟩) := hT.assoc _ _ _
          _ = T ⟨y, le_of_lt hy⟩ (T ⟨x, le_of_lt hx⟩ ⟨z, le_of_lt hz⟩) := by
              congr 1; exact hT.comm _ _
    · intro x hx y hy z hz
      simp only [A, Bool.cond_false, Bool.cond_true, Set.mem_Iio, mem_notIicSet_iff] at hx hy hz
      have hxy : uR e T R x y < e := by
        rw [uR_of_le_le (le_of_lt hx) (le_of_lt hy)]
        exact lt_of_le_of_lt (hT.le_left ⟨x, le_of_lt hx⟩ ⟨y, le_of_lt hy⟩) hx
      rw [uR_of_lt_not_le hy hz, uR_of_lt_not_le hxy hz, uR_of_lt_not_le hx hz,
        uR_of_le_le (le_of_lt hx) (le_of_lt hy), uR_of_le_le (le_of_lt hy) (le_of_lt hx)]
      exact ⟨rfl, congrArg Subtype.val (hT.comm _ _)⟩
    · exact absurd hjk (by decide)
    · intro x hx y hy z hz
      simp only [A, Bool.cond_false, Bool.cond_true, Set.mem_Iio, mem_notIicSet_iff] at hx hy hz
      have hyz : uR e T R y z ∈ notIicSet e := by
        rw [uR_of_not_le_not_le hy hz]
        exact (R ⟨y, hy⟩ ⟨z, hz⟩).2
      rw [uR_of_lt_not_le hx hyz, uR_of_lt_not_le hx hy, uR_of_lt_not_le hx hz,
        uR_of_not_le_lt hy hx]
      exact ⟨rfl, rfl⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hjk (by decide)
    · intro x hx y hy z hz
      simp only [A, Bool.cond_true, mem_notIicSet_iff] at hx hy hz
      have hxy : uR e T R x y ∈ notIicSet e := by
        rw [uR_of_not_le_not_le hx hy]; exact (R ⟨x, hx⟩ ⟨y, hy⟩).2
      have hyz : uR e T R y z ∈ notIicSet e := by
        rw [uR_of_not_le_not_le hy hz]; exact (R ⟨y, hy⟩ ⟨z, hz⟩).2
      have hxz : uR e T R x z ∈ notIicSet e := by
        rw [uR_of_not_le_not_le hx hz]; exact (R ⟨x, hx⟩ ⟨z, hz⟩).2
      refine ⟨?_, ?_⟩
      · have hL : uR e T R x (uR e T R y z) = (R ⟨x, hx⟩ ⟨uR e T R y z, hyz⟩ : L) :=
          uR_of_not_le_not_le hx hyz
        have hL' : (⟨uR e T R y z, hyz⟩ : notIicSet e) = R ⟨y, hy⟩ ⟨z, hz⟩ :=
          Subtype.ext (uR_of_not_le_not_le hy hz)
        have hR1 : uR e T R (uR e T R x y) z = (R ⟨uR e T R x y, hxy⟩ ⟨z, hz⟩ : L) :=
          uR_of_not_le_not_le hxy hz
        have hR1' : (⟨uR e T R x y, hxy⟩ : notIicSet e) = R ⟨x, hx⟩ ⟨y, hy⟩ :=
          Subtype.ext (uR_of_not_le_not_le hx hy)
        rw [hL, hL', hR1, hR1']
        exact congrArg Subtype.val (hR.assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).symm
      · have hL : uR e T R (uR e T R x y) z = (R ⟨uR e T R x y, hxy⟩ ⟨z, hz⟩ : L) :=
          uR_of_not_le_not_le hxy hz
        have hL' : (⟨uR e T R x y, hxy⟩ : notIicSet e) = R ⟨x, hx⟩ ⟨y, hy⟩ :=
          Subtype.ext (uR_of_not_le_not_le hx hy)
        have hR1 : uR e T R y (uR e T R x z) = (R ⟨y, hy⟩ ⟨uR e T R x z, hxz⟩ : L) :=
          uR_of_not_le_not_le hy hxz
        have hR1' : (⟨uR e T R x z, hxz⟩ : notIicSet e) = R ⟨x, hx⟩ ⟨z, hz⟩ :=
          Subtype.ext (uR_of_not_le_not_le hx hz)
        rw [hL, hL', hR1, hR1']
        apply congrArg Subtype.val
        calc R (R ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩
            = R ⟨x, hx⟩ (R ⟨y, hy⟩ ⟨z, hz⟩) := hR.assoc _ _ _
          _ = R (R ⟨y, hy⟩ ⟨z, hz⟩) ⟨x, hx⟩ := hR.comm _ _
          _ = R ⟨y, hy⟩ (R ⟨z, hz⟩ ⟨x, hx⟩) := hR.assoc _ _ _
          _ = R ⟨y, hy⟩ (R ⟨x, hx⟩ ⟨z, hz⟩) := by congr 1; exact hR.comm _ _

/-- **Theorem `th2.3(ii)` ($U_F$)**: Dual to `isUninorm_uR_iff`. -/
theorem isUninorm_uF_iff {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    {F : notIciSet e → notIciSet e → notIciSet e}
    (hS : IsLatticeTConorm S) (hF : IsSubnormOn (notIciSet e) F) :
    IsUninorm e (uF e S F) ↔ ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioo e ⊤, x < y := by
  rw [← isUninorm_dualOp_iff, dualOp_uF,
    isUninorm_uR_iff (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
      (isSubconormOn_subnormToDualSubconorm_iff.mpr hF)]
  constructor
  · intro h x hx y hy
    have hlt : OrderDual.toDual y < OrderDual.toDual x :=
      h (OrderDual.toDual x) (mem_incompSet_toDual_iff.mpr hx) (OrderDual.toDual y)
        ⟨OrderDual.toDual_lt_toDual.mpr hy.2, OrderDual.toDual_lt_toDual.mpr hy.1⟩
    exact OrderDual.toDual_lt_toDual.mp hlt
  · intro h x hx y hy
    exact h (OrderDual.ofDual x) (mem_incompSet_ofDual_iff.mpr hx) (OrderDual.ofDual y) ⟨hy.2, hy.1⟩

end Th23

section Th24

variable {L : Type*} [Lattice L]

private lemma uInf_of_le_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {x y : L}
    (hx : x ≤ e) (hy : y ≤ e) : uInf e T x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical
  simp only [uInf_apply, hx, hy, and_self, ↓reduceDIte]

private lemma uInf_of_lt_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {x y : L}
    (hx : x < e) (hy : ¬ y ≤ e) : uInf e T x y = x ⊓ y := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hy h.2
  have h2 : (x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
      (x < e ∧ e ≤ y) ∨ (e ≤ x ∧ y < e) := by
    by_cases hey : e ≤ y
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hey⟩))
    · exact Or.inl ⟨hx, ⟨hy, hey⟩⟩
  simp only [uInf_apply, h1, ↓reduceDIte, h2, ↓reduceIte]

private lemma uInf_of_not_le_lt {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {x y : L}
    (hx : ¬ x ≤ e) (hy : y < e) : uInf e T x y = x ⊓ y := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hx h.1
  have h2 : (x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
      (x < e ∧ e ≤ y) ∨ (e ≤ x ∧ y < e) := by
    by_cases hex : e ≤ x
    · exact Or.inr (Or.inr (Or.inr ⟨hex, hy⟩))
    · exact Or.inr (Or.inl ⟨⟨hx, hex⟩, hy⟩)
  simp only [uInf_apply, h1, ↓reduceDIte, h2, ↓reduceIte]

private lemma uInf_of_e_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {y : L}
    (hy : ¬ y ≤ e) : uInf e T e y = y := by
  classical
  rw [uInf_apply]
  split_ifs with h1 h2 h3 h4
  · exact absurd h1.2 hy
  · rcases h2 with h2 | h2 | h2 | h2
    · exact absurd h2.1 (lt_irrefl e)
    · exact absurd h2.1 (not_mem_incompSet_self e)
    · exact absurd h2.1 (lt_irrefl e)
    · exact absurd (le_of_lt h2.2) hy
  · rfl
  · exact absurd h4.1 (not_mem_incompSet_self e)
  · have hey : e ≤ y := by by_contra h; exact h3 ⟨rfl, ⟨hy, h⟩⟩
    exact sup_of_le_right hey

private lemma uInf_of_not_le_e {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {x : L}
    (hx : ¬ x ≤ e) : uInf e T x e = x := by
  classical
  rw [uInf_apply]
  split_ifs with h1 h2 h3 h4
  · exact absurd h1.1 hx
  · rcases h2 with h2 | h2 | h2 | h2
    · exact absurd h2.2 (not_mem_incompSet_self e)
    · exact absurd h2.2 (lt_irrefl e)
    · exact absurd (le_of_lt h2.1) hx
    · exact absurd h2.2 (lt_irrefl e)
  · exact absurd h3.2 (not_mem_incompSet_self e)
  · rfl
  · have hex : e ≤ x := by by_contra h; exact h4 ⟨⟨hx, h⟩, rfl⟩
    exact sup_of_le_left hex

private lemma uInf_of_not_le_not_le {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {x y : L}
    (hx : ¬ x ≤ e) (hy : ¬ y ≤ e) : uInf e T x y = x ⊔ y := by
  classical
  have h1 : ¬ (x ≤ e ∧ y ≤ e) := fun h ↦ hx h.1
  have h2 : ¬ ((x < e ∧ y ∈ incompSet e) ∨ (x ∈ incompSet e ∧ y < e) ∨
      (x < e ∧ e ≤ y) ∨ (e ≤ x ∧ y < e)) := by
    rintro (h | h | h | h)
    · exact hx (le_of_lt h.1)
    · exact hy (le_of_lt h.2)
    · exact hx (le_of_lt h.1)
    · exact hy (le_of_lt h.2)
  have h3 : ¬ (x = e ∧ y ∈ incompSet e) := fun h ↦ hx (le_of_eq h.1)
  have h4 : ¬ (x ∈ incompSet e ∧ y = e) := fun h ↦ hy (le_of_eq h.2)
  simp only [uInf_apply, h1, ↓reduceDIte, h2, ↓reduceIte, h3, h4]

variable [BoundedOrder L]

/-- **Theorem `th2.4(i)` ($U_\wedge$)**: Let $T_e$ be a $t$-norm on $[0, e]$. Then $U_\wedge$ is a
uninorm on $L$ with neutral element $e$ iff $x > y$ for all $x \in I_e$ and $y \in [0, e[$. -/
theorem isUninorm_uInf_iff {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e}
    (hT : IsLatticeTNorm T) :
    IsUninorm e (uInf e T) ↔ ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico ⊥ e, y < x := by
  have h_eq : ∀ (h_lt : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico ⊥ e, y < x),
      uInf e T =
        uR e T (fun x y : notIicSet e ↦ ⟨x.1 ⊔ y.1, fun hle ↦ x.2 (le_sup_left.trans hle)⟩) := by
    intro h_lt
    ext x y
    by_cases hx : x ≤ e <;> by_cases hy : y ≤ e
    · rw [uInf_of_le_le hx hy, uR_of_le_le hx hy]
    · rcases eq_or_lt_of_le hx with rfl | hxlt
      · rw [uInf_of_e_not_le hy, uR_of_e_not_le hy]
      · rw [uInf_of_lt_not_le hxlt hy, uR_of_lt_not_le hxlt hy]
        have hxy : x ≤ y := by
          by_cases hey : e ≤ y
          · exact (le_of_lt hxlt).trans hey
          · exact le_of_lt (h_lt y ⟨hy, hey⟩ x ⟨bot_le, hxlt⟩)
        exact inf_of_le_left hxy
    · rcases eq_or_lt_of_le hy with rfl | hylt
      · rw [uInf_of_not_le_e hx, uR_of_not_le_e hx]
      · rw [uInf_of_not_le_lt hx hylt, uR_of_not_le_lt hx hylt]
        have hyx : y ≤ x := by
          by_cases hex : e ≤ x
          · exact (le_of_lt hylt).trans hex
          · exact le_of_lt (h_lt x ⟨hx, hex⟩ y ⟨bot_le, hylt⟩)
        exact inf_of_le_right hyx
    · rw [uInf_of_not_le_not_le hx hy, uR_of_not_le_not_le hx hy]
  constructor
  · intro hU x hx y hy
    by_cases hyb : y = ⊥
    · subst hyb
      exact bot_lt_iff_ne_bot.mpr (fun hxb ↦ hx.1 (hxb ▸ bot_le))
    · by_contra hnot
      have htop_nle : ¬ (⊤ : L) ≤ e := fun h ↦ hx.1 (le_top.trans h)
      have h1 : uInf e T y (uInf e T x ⊤) = y ⊓ ⊤ := by
        rw [uInf_of_not_le_not_le hx.1 htop_nle, sup_top_eq, uInf_of_lt_not_le hy.2 htop_nle]
      have h2 : uInf e T (uInf e T y x) ⊤ = (y ⊓ x) ⊓ ⊤ := by
        have hlt : y ⊓ x < e := lt_of_le_of_lt inf_le_left hy.2
        rw [uInf_of_lt_not_le hy.2 hx.1, uInf_of_lt_not_le hlt htop_nle]
      have hass : uInf e T y (uInf e T x ⊤) = uInf e T (uInf e T y x) ⊤ := (hU.assoc y x ⊤).symm
      rw [h1, h2, inf_top_eq, inf_top_eq] at hass
      have hyx : y ≤ x := hass.symm ▸ inf_le_right
      exact hnot (lt_of_le_of_ne hyx (fun heq ↦ hx.1 (heq ▸ le_of_lt hy.2)))
  · intro h_lt
    rw [h_eq h_lt]
    refine (isUninorm_uR_iff hT ?_).mpr ?_
    · exact isSubconormOn_iff.mpr ⟨fun x y z ↦ Subtype.ext (sup_assoc _ _ _),
        fun x y ↦ Subtype.ext (sup_comm _ _),
        fun _ _ _ _ hx hy ↦ sup_le_sup hx hy, fun _ _ ↦ le_rfl⟩
    · intro x hx y hy; exact h_lt x hx y ⟨bot_le, hy.2⟩

/-- **Theorem `th2.4(ii)` ($U_\vee$)**: Dual to `isUninorm_uInf_iff`. -/
theorem isUninorm_uSup_iff {e : L} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hS : IsLatticeTConorm S) :
    IsUninorm e (uSup e S) ↔ ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc e ⊤, x < y := by
  rw [← isUninorm_dualOp_iff, dualOp_uSup,
    isUninorm_uInf_iff (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)]
  constructor
  · intro h x hx y hy
    exact h (OrderDual.toDual x) (mem_incompSet_toDual_iff.mpr hx) (OrderDual.toDual y)
      ⟨OrderDual.toDual_le_toDual.mpr hy.2, OrderDual.toDual_lt_toDual.mpr hy.1⟩
  · intro h x hx y hy
    exact h (OrderDual.ofDual x) (mem_incompSet_ofDual_iff.mpr hx) (OrderDual.ofDual y) ⟨hy.2, hy.1⟩

end Th24

end Papers.arxiv_2208_06254
