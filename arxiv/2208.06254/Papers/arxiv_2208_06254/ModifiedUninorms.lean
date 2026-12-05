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
# Modified Uninorms on Bounded Lattices (Sections 2 and 3)

Formalization of Theorems `th2.1`, `th2.2`, `th3.2`, `th3.4` and Remarks `411`, `412`, `re3.3`,
`re3.4` from Zhen-Yu Xiu and Yu-Xiu Jiang, *New structures for uninorms on bounded lattices*
(`arXiv:2208.06254v1`, `main.tex`): sharp characterizations and
sufficient conditions for $U_1^e$, $U_2^e$, $U_R^e$, $U_F^e$ (`isUninorm_u1e*`, `isUninorm_u2e*`,
`isUninorm_uRe*`, `isUninorm_uFe*`) and boundary comparisons (`Remark 412`, `Remark re3.4`). -/

public section
namespace Papers.arxiv_2208_06254
open Order OrderDual
section SharedHelpers
variable {L : Type*}
private lemma ne_bot_inc [Preorder L] [OrderBot L] {e x : L} (hx : x ∈ incompSet e) : e ≠ ⊥ :=
  fun h ↦ hx.2 (h ▸ bot_le)
private lemma bot_ne_top_of [PartialOrder L] [BoundedOrder L] {e : L} (he0 : e ≠ ⊥) : (⊥ : L) ≠ ⊤ :=
  fun h ↦ he0 (le_antisymm (le_top.trans h.symm.le) bot_le)
private lemma td_ne0 [LE L] [OrderTop L] {e : L} (he1 : e ≠ ⊤) : toDual e ≠ ⊥ :=
  (he1 <| congrArg ofDual ·)
private lemma td_ne1 [LE L] [OrderBot L] {e : L} (he0 : e ≠ ⊥) : toDual e ≠ ⊤ :=
  (he0 <| congrArg ofDual ·)
private lemma nb_inc [LE L] [OrderBot L] {e x : L} (hx : x ∈ incompSet e) : x ≠ ⊥ :=
  fun h ↦ hx.1 (h ▸ bot_le)
private lemma nt_inc [LE L] [OrderTop L] {e x : L} (hx : x ∈ incompSet e) : x ≠ ⊤ :=
  fun h ↦ hx.2 (h ▸ le_top)
private lemma ne_of_eqs {a b u v : L} (ha : a = u) (hb : b = v) (h : u ≠ v) : a ≠ b :=
  fun hab ↦ h (ha.symm.trans (hab.trans hb))
private lemma mono_of_comm [Preorder L] {H : L → L → L} (hc : ∀ a b, H a b = H b a)
    (hl : ∀ ⦃x y : L⦄, x ≤ y → ∀ z, H x z ≤ H y z) ⦃x₁ x₂ y₁ y₂ : L⦄ (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    H x₁ y₁ ≤ H x₂ y₂ := (hl hx y₁).trans (by rw [hc x₂ y₁, hc x₂ y₂]; exact hl hy x₂)
private lemma alt_of_ac {f : L → L → L} (ha : ∀ a b c, f (f a b) c = f a (f b c))
    (hc : ∀ a b, f a b = f b a) (x y z : L) :
    f x (f y z) = f (f x y) z ∧ f (f x y) z = f y (f x z) :=
  ⟨(ha x y z).symm, by rw [ha, hc x (f y z), ha, hc z x]⟩
private lemma alt_sub {P : L → Prop} {f : Subtype P → Subtype P → Subtype P}
    {H : L → L → L} (hass : ∀ a b c, f (f a b) c = f a (f b c)) (hc : ∀ a b, f a b = f b a)
    (hH : ∀ {a b : L}, (ha : P a) → (hb : P b) → H a b = (f ⟨a, ha⟩ ⟨b, hb⟩ : L)) {x y z : L}
    (hx : P x) (hy : P y) (hz : P z) : H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z) := by
  have hp : ∀ {a b}, (ha : P a) → (hb : P b) → P (H a b) := fun ha hb ↦ (hH ha hb).symm ▸ (f _ _).2
  have he : ∀ {a b} (ha : P a) (hb : P b), (⟨H a b, hp ha hb⟩ : Subtype P) = f ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun ha hb ↦ Subtype.ext (hH ha hb); have h := alt_of_ac hass hc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  rw [hH hx (hp hy hz), hH (hp hx hy) hz, hH hy (hp hx hz), he hy hz, he hx hy, he hx hz]
  exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
private lemma alt_incomp [Lattice L] [BoundedOrder L] {e : L} {H R : L → L → L}
    (hc : ∀ a b, H a b = H b a) (hRa : ∀ a b c, R (R a b) c = R a (R b c))
    (hRc : ∀ a b, R a b = R b a) (hRt : ∀ a, R a ⊤ = ⊤) (ht : ∀ a ∈ incompSet e, H ⊤ a = ⊤)
    (hii : ∀ {a b}, a ∈ incompSet e → b ∈ incompSet e → H a b = R a b)
    (hsp : ∀ {a b}, a ∈ incompSet e → b ∈ incompSet e → R a b ∈ incompSet e ∨ R a b = ⊤) :
    IsAltAssoc H (incompSet e) (incompSet e) (incompSet e) := fun a ha b hb c hd ↦ by
  have hs : ∀ {p q r}, p ∈ incompSet e → q ∈ incompSet e → r ∈ incompSet e →
      H p (H q r) = R p (R q r) := fun hp hq hr ↦ by
    rw [hii hq hr]; exact (hsp hq hr).elim (hii hp) (fun m ↦ by rw [m, hc, ht _ hp, hRt])
  rw [hs ha hb hd, hc (H a b) c, hs hd ha hb, hs hb ha hd, hRc c (R a b)]
  exact alt_of_ac hRa hRc a b c
private lemma three_block_assoc_uninorm [Lattice L] [BoundedOrder L] {e : L} {H R₁ : L → L → L}
    {S₀ : Set L} (hc : ∀ a b, H a b = H b a) {x y z : L} (hx : x ∈ S₀ ∪ incompSet e ∪ Set.Ioo e ⊤)
    (hy : y ∈ S₀ ∪ incompSet e ∪ Set.Ioo e ⊤) (hz : z ∈ S₀ ∪ incompSet e ∪ Set.Ioo e ⊤)
    (ht0 : ∀ w ∈ S₀, H ⊤ w = ⊤) (ht2 : ∀ w ∈ Set.Ioo e ⊤, H ⊤ w = ⊤) (h000 : IsAltAssoc H S₀ S₀ S₀)
    (h111 : IsAltAssoc H (incompSet e) (incompSet e) (incompSet e))
    (h222 : IsAltAssoc H (Set.Ioo e ⊤) (Set.Ioo e ⊤) (Set.Ioo e ⊤))
    (h00 : ∀ a ∈ S₀, ∀ b ∈ S₀, H a b ∈ S₀)
    (h22 : ∀ a ∈ Set.Ioo e ⊤, ∀ b ∈ Set.Ioo e ⊤, H a b ∈ Set.Ioo e ⊤)
    (h01 : ∀ a ∈ S₀, ∀ b ∈ incompSet e, H a b = b) (h02 : ∀ a ∈ S₀, ∀ b ∈ Set.Ioo e ⊤, H a b = a)
    (h12 : ∀ a ∈ incompSet e, ∀ b ∈ Set.Ioo e ⊤, H a b = a)
    (h11 : ∀ a ∈ incompSet e, ∀ b ∈ incompSet e, H a b = R₁ a b)
    (hR : ∀ a ∈ incompSet e, ∀ b ∈ incompSet e, R₁ a b = R₁ b a)
    (hsp : ∀ a ∈ incompSet e, ∀ b ∈ incompSet e, R₁ a b ∈ incompSet e ∨ R₁ a b = ⊤) :
    H (H x y) z = H x (H y z) := by
  let A : ℕ → Set L | 0 => S₀ | 1 => incompSet e | 2 => Set.Ioo e ⊤ | _ => ∅
  have hm : ∀ w ∈ S₀ ∪ incompSet e ∪ Set.Ioo e ⊤, w ∈ ⋃ i, A i := fun w hw ↦
    Set.mem_iUnion.mpr <| hw.elim (·.elim (⟨0, ·⟩) (⟨1, ·⟩)) (⟨2, ·⟩)
  have hem : ∀ {n} {w : L}, 3 ≤ n → w ∈ A n → ∀ {P : Prop}, P := fun {n _} hn hw ↦ by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact False.elim hw
  refine associative_of_isAltAssoc_blocks hc A ?_ ?_ ?_ ?_ x (hm x hx) y (hm y hy) z (hm z hz)
  · rintro i j k hij hjk a ha b hb c hd; rcases (by omega : i = 0 ∧ j = 1 ∧ k = 2 ∨ 3 ≤ k) with
      ⟨rfl, rfl, rfl⟩ | hk
    exacts [by simp only [h12 b hb c hd, h01 a ha b hb, h02 a ha c hd, hc b a, and_self], hem hk hd]
  · rintro i j hij a ha b hb c hd; rcases (by omega :
      i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 ∨ 3 ≤ j) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | hj
    · simp only [h01 b hb c hd, h01 _ (h00 a ha b hb) c hd, h01 a ha c hd, and_self]
    · simp only [h02 b hb c hd, h02 _ (h00 a ha b hb) c hd, h02 a ha c hd]; exact ⟨trivial, hc a b⟩
    · rw [h12 b hb c hd, h12 a ha c hd, h11 a ha b hb, h11 b hb a ha]
      exact (hsp a ha b hb).elim (fun m ↦ by rw [h12 _ m c hd]; exact ⟨rfl, hR a ha b hb⟩)
        (fun m ↦ by rw [m, ht2 c hd, hR b hb a ha, m]; exact ⟨rfl, rfl⟩)
    · exact hem hj hd
  · rintro i j hij a ha b hb c hd; rcases (by omega :
      i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 ∨ 3 ≤ j) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | hj
    · simp only [h11 b hb c hd, h01 a ha b hb, h01 a ha c hd]
      exact (hsp b hb c hd).elim (⟨h01 a ha _ ·, trivial⟩) fun m ↦ by rw [m, hc, ht0 a ha]; trivial
    · simp only [h02 a ha _ (h22 b hb c hd), h02 a ha b hb, h02 a ha c hd, hc b a, and_self]
    · simp only [h12 a ha _ (h22 b hb c hd), h12 a ha b hb, h12 a ha c hd, hc b a, and_self]
    · exact hem hj hd
  · rintro (_ | _ | _ | _); exacts [h000, h111, h222, fun _ h _ _ _ _ ↦ False.elim h]
private lemma mono_left_inner [Lattice L] [BoundedOrder L] {e : L}
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {H R₁ R₂ : L → L → L} (hT : IsLatticeTNorm T)
    (hc : ∀ a b, H a b = H b a) (he : ∀ z, H e z = z)
    (h_inc : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (h_le : ∀ {a b}, (ha : a ≤ e) → (hb : b ≤ e) → H a b = (T ⟨a, ha⟩ ⟨b, hb⟩ : L))
    (h_ni : ∀ {w z}, ⊥ < w → w < ⊤ → w ∉ incompSet e → z ∈ incompSet e → H w z = z)
    (h_lt : ∀ {a b}, a < e → e < b → b < ⊤ → H a b = a)
    (h_ii : ∀ {a b}, a ∈ incompSet e → b ∈ incompSet e → H a b = R₁ a b)
    (h_gt : ∀ {a b}, e < a → e < b → H a b = R₂ a b)
    (hR_ii : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → R₁ a₁ b₁ ≤ R₁ a₂ b₂) (hR_ge : ∀ a b, b ≤ R₁ a b)
    (hR_gt : ∀ ⦃a₁ a₂ b₁ b₂⦄, e < a₁ → e < b₁ → a₁ ≤ a₂ → b₁ ≤ b₂ → R₂ a₁ b₁ ≤ R₂ a₂ b₂)
    (hgt_ge : ∀ a b, e < a → e < b → a ≤ R₂ a b ∧ b ≤ R₂ a b) {x y z : L} (hxy : x ≤ y)
    (hx0 : ⊥ < x) (hx1 : x < ⊤) (hy1 : y < ⊤) (hz0 : ⊥ < z) (hz1 : z < ⊤) : H x z ≤ H y z := by
  have hm : ∀ w, w ∉ incompSet e → w ≤ e ∨ e < w := fun w hw ↦
    (eq_or_lt_or_mem_incompSet e w).elim Or.inl (·.elim Or.inr (absurd · hw))
  have hmi : ∀ {a b}, a ∈ incompSet e → a ≤ b → b < ⊤ → b ∈ incompSet e := fun {a b} ha hab hb1 ↦
    (eq_or_lt_or_mem_incompSet e b).elim (fun h ↦ absurd (hab.trans h) ha.1)
      (·.elim (fun h ↦ absurd hab (h_inc a ha b ⟨h.le, hb1⟩).1) id)
  by_cases hzi : z ∈ incompSet e
  · by_cases hyi : y ∈ incompSet e
    · rw [h_ii hyi hzi]; by_cases hxi : x ∈ incompSet e
      exacts [by rw [h_ii hxi hzi]; exact hR_ii hxy le_rfl,
        by rw [h_ni hx0 hx1 hxi hzi]; exact hR_ge y z]
    · rw [h_ni hx0 hx1 (hyi <| hmi · hxy hy1) hzi, h_ni (hx0.trans_le hxy) hy1 hyi hzi]
  · by_cases hxi : x ∈ incompSet e
    · rw [hc x z, hc y z, h_ni hz0 hz1 hzi hxi, h_ni hz0 hz1 hzi (hmi hxi hxy hy1)]; exact hxy
    · by_cases hyi : y ∈ incompSet e
      · have hxe := (hm x hxi).resolve_right (fun hex ↦ hyi.2 (hex.le.trans hxy))
        rw [hc y z, h_ni hz0 hz1 hzi hyi]; rcases hm z hzi with hze | hez
        exacts [by rw [h_le hxe hze]; exact Subtype.coe_le_coe.mpr (hT.le_left _ _) |>.trans hxy,
          by rw [h_lt (lt_of_le_of_ne hxe (hyi.2 <| · ▸ hxy)) hez hz1]; exact hxy]
      · rcases hm z hzi with hze | hez
        · rcases hze.eq_or_lt with rfl | hzlt; · rw [hc x z, hc y z, he x, he y]; exact hxy
          rcases hm y hyi with hye | hey
          · have hxe' := hxy.trans hye; rw [h_le hxe' hze, h_le hye hze]
            exact hT.mono (show (⟨x, hxe'⟩ : Set.Iic e) ≤ ⟨y, hye⟩ from hxy) le_rfl
          · rw [hc y z, h_lt hzlt hey hy1]; rcases hm x hxi with hxe | hex
            exacts [by rw [h_le hxe hze]; exact hT.le_right ⟨x, hxe⟩ ⟨z, hze⟩,
              by rw [hc x z, h_lt hzlt hex hx1]]
        · rcases hm y hyi with hye | hey
          · have hxe' := hxy.trans hye; rcases hye.eq_or_lt with rfl | hylt
            · rw [he z]; rcases hxe'.eq_or_lt with rfl | hxlt
              exacts [by rw [he z], by rw [h_lt hxlt hez hz1]; exact hxlt.le.trans hez.le]
            · rw [h_lt (hxy.trans_lt hylt) hez hz1, h_lt hylt hez hz1]; exact hxy
          · rw [h_gt hey hez]; rcases hm x hxi with hxe | hex
            · rcases hxe.eq_or_lt with rfl | hxlt
              exacts [by rw [he z]; exact (hgt_ge y z hey hez).2,
                by rw [h_lt hxlt hez hz1]; exact hxy.trans (hgt_ge y z hey hez).1]
            · rw [h_gt hex hez]; exact hR_gt hex hez hxy le_rfl
private lemma dual_incomp_Ico [Preorder L] [BoundedOrder L] {e : L}
    (h : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ∀ x ∈ incompSet (toDual e), ∀ y ∈ Set.Ico (toDual e) ⊤, ¬ x ≤ y ∧ ¬ y ≤ x := fun x hx y hy ↦
  (h (ofDual x) (mem_incompSet_ofDual_iff.mp hx) (ofDual y) ⟨hy.2, hy.1⟩).symm
private lemma bot_lt_td [Preorder L] [OrderTop L] {a : L} : (⊥ : Lᵒᵈ) < toDual a ↔ a < ⊤ :=
  toDual_top (α := L) ▸ toDual_lt_toDual
private lemma td_lt_top [Preorder L] [OrderBot L] {a : L} : toDual a < (⊤ : Lᵒᵈ) ↔ ⊥ < a :=
  toDual_bot (α := L) ▸ toDual_lt_toDual
private lemma of_dual {f : L → L → L} {g : Lᵒᵈ → Lᵒᵈ → Lᵒᵈ} (hfg : dualOp f = g) {a b c : L}
    (h : g (toDual a) (toDual b) = toDual c) : f a b = c :=
  toDual.injective ((congrFun₂ hfg _ _).trans h)
private lemma comm_off_core [Lattice L] {e : L} (P : L → Prop) {Q₁ Q₂ : Prop} {x y : L}
    {d1 d2 d3 d4 d5 d6} (hQ : Q₁ ↔ Q₂) (hPQ : ∀ a, a ∈ incompSet e → ¬ P a) :
    @ite _ (x ∈ incompSet e ∧ P y) d1 x (@ite _ (P x ∧ y ∈ incompSet e) d2 y
      (@ite _ Q₁ d3 (x ⊔ y) (x ⊓ y))) = @ite _ (y ∈ incompSet e ∧ P x) d4 y
      (@ite _ (P y ∧ x ∈ incompSet e) d5 x (@ite _ Q₂ d6 (y ⊔ x) (y ⊓ x))) := by
  by_cases h1 : x ∈ incompSet e ∧ P y
  · rw [ite_eq_left h1, ite_eq_right (fun h ↦ hPQ y h.1 h1.2), ite_eq_left ⟨h1.2, h1.1⟩]
  by_cases h2 : P x ∧ y ∈ incompSet e
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩]
  simp only [h1, h2, show ¬ (y ∈ incompSet e ∧ P x) from fun h ↦ h2 ⟨h.2, h.1⟩,
    show ¬ (P y ∧ x ∈ incompSet e) from fun h ↦ h1 ⟨h.2, h.1⟩, ↓reduceIte,
    if_congr hQ (sup_comm x y) (inf_comm x y)]
end SharedHelpers
section U1eAndU2e
variable {L : Type*} [Lattice L] [BoundedOrder L]
section U1eHelpers
variable {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
private lemma u1e_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    u1e e T S x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by classical simp [u1e_apply, hx, hy]
private lemma u1e_of_ge_ge (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) {x y : L}
    (hx : e ≤ x) (hy : e ≤ y) : u1e e T S x y = (S ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical rw [u1e_apply]; by_cases h1 : x ≤ e ∧ y ≤ e
  · obtain rfl : e = x := le_antisymm hx h1.1; obtain rfl : e = y := le_antisymm hy h1.2
    simp only [h1, and_self, ↓reduceDIte, show (⟨e, h1.1⟩ : Set.Iic e) = ⊤ from rfl,
      show (⟨e, hx⟩ : Set.Ici e) = ⊥ from rfl, hT.top_left, hS.bot_left]; rfl
  · simp only [h1, ↓reduceDIte, hx, hy, and_self]
private lemma u1e_incomp_mid {x y : L} (hx : x ∈ incompSet e)
    (hy : (e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e)) : u1e e T S x y = x := by
  classical rw [u1e_apply, dite_eq_right (hx.1 ·.1), dite_eq_right (hx.2 ·.1), ite_eq_left ⟨hx, hy⟩]
private lemma u1e_mid_incomp {x y : L} (hx : (e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e))
    (hy : y ∈ incompSet e) : u1e e T S x y = y := by
  classical rw [u1e_apply, dite_eq_right (hy.1 ·.2), dite_eq_right (hy.2 ·.2),
    ite_eq_right (fun h ↦ hx.elim (h.1.2 ·.1) (h.1.1 ·.2.le)), ite_eq_left ⟨hx, hy⟩]
private lemma u1e_incomp_incomp {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    u1e e T S x y = x ⊔ y := by
  classical rw [u1e_apply, dite_eq_right (hx.1 ·.1), dite_eq_right (hx.2 ·.1), ite_eq_right
    (·.2.elim (hy.2 ·.1) (hy.1 ·.2.le)), ite_eq_right (·.1.elim (hx.2 ·.1) (hx.1 ·.2.le)),
    ite_eq_left (Or.inl ⟨hx, hy⟩)]
private lemma u1e_comm_off {x y : L} (h1 : ¬ (x ≤ e ∧ y ≤ e)) (h2 : ¬ (e ≤ x ∧ e ≤ y)) :
    u1e e T S x y = u1e e T S y x := by
  classical rw [u1e_apply, u1e_apply, dite_eq_right h1, dite_eq_right h2,
    dite_eq_right (fun h ↦ h1 ⟨h.2, h.1⟩), dite_eq_right (fun h ↦ h2 ⟨h.2, h.1⟩)]
  refine comm_off_core (e := e) (fun a ↦ (e ≤ a ∧ a < ⊤) ∨ (⊥ < a ∧ a < e)) ?_
    (fun _ ha h ↦ h.elim (ha.2 ·.1) (ha.1 ·.2.le))
  constructor <;> rintro (h | h | h | h | h) <;> simp only [h.1, h.2, and_self, or_true, true_or]
private lemma u1e_comm (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) (x y : L) :
    u1e e T S x y = u1e e T S y x := by
  by_cases h1 : x ≤ e ∧ y ≤ e
  · rw [u1e_of_le_le h1.1 h1.2, u1e_of_le_le h1.2 h1.1]; exact congrArg Subtype.val (hT.comm _ _)
  by_cases h2 : e ≤ x ∧ e ≤ y
  · rw [u1e_of_ge_ge hT hS h2.1 h2.2, u1e_of_ge_ge hT hS h2.2 h2.1]; exact congrArg _ (hS.comm _ _)
  exact u1e_comm_off h1 h2
private lemma u1e_bot_of_not_le {x : L} (hx : ¬ x ≤ e) (he0 : e ≠ ⊥) : u1e e T S x ⊥ = ⊥ := by
  classical rw [u1e_apply, dite_eq_right (hx ·.1), dite_eq_right (he0 <| le_bot_iff.mp ·.2),
    ite_eq_right ?_, ite_eq_right (not_bot_mem_incompSet e ·.2), ite_eq_right ?_, inf_bot_eq]
  · rintro (h | h | h | h | h); exacts [not_bot_mem_incompSet e h.2, bot_ne_top_of he0 h.2,
      not_bot_mem_incompSet e h.2, bot_ne_top_of he0 h.2.2, lt_irrefl ⊥ h.2.1]
  · rintro ⟨_, h | h⟩; exacts [he0 (le_bot_iff.mp h.1), lt_irrefl ⊥ h.1]
private lemma u1e_bot (hT : IsLatticeTNorm T) (he0 : e ≠ ⊥) (y : L) : u1e e T S ⊥ y = ⊥ := by
  by_cases hy : y ≤ e
  · rw [u1e_of_le_le bot_le hy, show (⟨⊥, bot_le⟩ : Set.Iic e) = ⊥ from rfl, hT.bot_left]; rfl
  · exact (u1e_comm_off (hy ·.2) (he0 <| le_bot_iff.mp ·.1)).trans (u1e_bot_of_not_le hy he0)
private lemma u1e_top (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) (he1 : e ≠ ⊤) {y : L}
    (hy : y ≠ ⊥) : u1e e T S ⊤ y = ⊤ := by
  classical by_cases hey : e ≤ y
  · rw [u1e_of_ge_ge hT hS le_top hey, show (⟨⊤, le_top⟩ : Set.Ici e) = ⊤ from rfl, hS.top_left]
    rfl
  · rw [u1e_apply, dite_eq_right (he1 <| top_le_iff.mp ·.1), dite_eq_right (hey ·.2),
      ite_eq_right (not_top_mem_incompSet e ·.1), ite_eq_right ?_, ite_eq_left ?_, top_sup_eq]
    · rcases eq_or_lt_or_mem_incompSet e y with hye | h | hyi
      exacts [Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, bot_lt_iff_ne_bot.mpr hy,
        lt_of_le_not_ge hye hey⟩))), absurd h.le hey, Or.inr (Or.inr (Or.inl ⟨rfl, hyi⟩))]
    · rintro ⟨h | h, _⟩; exacts [lt_irrefl ⊤ h.2, he1 (top_le_iff.mp h.2.le)]
private lemma u1e_e (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) (he1 : e ≠ ⊤) (y : L) :
    u1e e T S e y = y := by
  rcases eq_or_lt_or_mem_incompSet e y with hy | hy | hy
  · rw [u1e_of_le_le le_rfl hy, show (⟨e, le_rfl⟩ : Set.Iic e) = ⊤ from rfl, hT.top_left]
  · rw [u1e_of_ge_ge hT hS le_rfl hy.le, show (⟨e, le_rfl⟩ : Set.Ici e) = ⊥ from rfl, hS.bot_left]
  · exact u1e_mid_incomp (Or.inl ⟨le_rfl, lt_top_iff_ne_top.mpr he1⟩) hy
private lemma u1e_lt_Ioo {x y : L} (hx : x < e) (hy1 : e < y) (hy2 : y < ⊤) :
    u1e e T S x y = x := by
  classical rw [u1e_apply, dite_eq_right (not_lt_of_ge ·.2 hy1),
    dite_eq_right (not_lt_of_ge ·.1 hx), ite_eq_right (·.1.1 hx.le), ite_eq_right
    (·.2.2 hy1.le), ite_eq_right ?_, inf_of_le_left (hx.le.trans hy1.le)]
  rintro (h | h | h | h | h); exacts [h.1.1 hx.le, h.1.1 hx.le, h.2.2 hy1.le,
    hy2.ne h.2.2, (hx.trans (hy1.trans hy2)).ne h.1]
private lemma u1e_not_incomp_incomp (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S) {w z : L}
    (hw0 : ⊥ < w) (hw1 : w < ⊤) (hw : w ∉ incompSet e) (hz : z ∈ incompSet e) :
    u1e e T S w z = z :=
  (eq_or_lt_or_mem_incompSet e w).elim (fun h ↦ h.eq_or_lt.elim
    (fun hew ↦ by subst hew; exact u1e_e hT hS hw1.ne z)
    (fun hlt ↦ u1e_mid_incomp (Or.inr ⟨hw0, hlt⟩) hz))
    (·.elim (fun hew ↦ u1e_mid_incomp (Or.inl ⟨hew.le, hw1⟩) hz) (absurd · hw))
private lemma u1e_mono_left (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T)
    (hS : IsLatticeTConorm S) (h_inc : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    ⦃x y : L⦄ (hxy : x ≤ y) (z : L) : u1e e T S x z ≤ u1e e T S y z := by
  by_cases hxb : x = ⊥; · subst hxb; rw [u1e_bot hT he0 z]; exact bot_le
  by_cases hzb : z = ⊥
  · subst hzb; rw [u1e_comm hT hS x ⊥, u1e_comm hT hS y ⊥, u1e_bot hT he0, u1e_bot hT he0]
  by_cases hyt : y = ⊤; · subst hyt; rw [u1e_top hT hS he1 hzb]; exact le_top
  by_cases hzt : z = ⊤
  · subst hzt; rw [u1e_comm hT hS x ⊤, u1e_comm hT hS y ⊤, u1e_top hT hS he1 hxb,
      u1e_top hT hS he1 (hxb <| le_bot_iff.mp <| · ▸ hxy)]
  refine mono_left_inner (R₂ := u1e e T S) hT (u1e_comm hT hS) (u1e_e hT hS he1) h_inc
    u1e_of_le_le (u1e_not_incomp_incomp hT hS) u1e_lt_Ioo u1e_incomp_incomp (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ sup_le_sup) (fun _ _ ↦ le_sup_right) (fun _ _ _ _ ha1 hb1 ha hb ↦ by
      rw [u1e_of_ge_ge hT hS ha1.le hb1.le, u1e_of_ge_ge hT hS (ha1.trans_le ha).le
        (hb1.trans_le hb).le]; exact hS.mono ha hb)
    (fun a b ha hb ↦ (u1e_of_ge_ge hT hS ha.le hb.le).symm ▸
      ⟨hS.left_le ⟨a, ha.le⟩ ⟨b, hb.le⟩, hS.right_le ⟨a, ha.le⟩ ⟨b, hb.le⟩⟩) hxy
    (bot_lt_iff_ne_bot.mpr hxb) (lt_of_le_of_lt hxy (lt_top_iff_ne_top.mpr hyt))
    (lt_top_iff_ne_top.mpr hyt) (bot_lt_iff_ne_bot.mpr hzb) (lt_top_iff_ne_top.mpr hzt)
private lemma u1e_assoc_nonempty (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T)
    (hS : IsLatticeTConorm S) (h_inc : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    (hS_lt : ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) :
    ∀ x y z : L, u1e e T S (u1e e T S x y) z = u1e e T S x (u1e e T S y z) := by
  have hc := u1e_comm hT hS; have hn := u1e_e hT hS he1; have hb := u1e_bot (S := S) hT he0
  have ht : ∀ {y : L}, y ≠ ⊥ → u1e e T S ⊤ y = ⊤ := u1e_top hT hS he1
  have hnb : ∀ a b : L, a ≠ ⊥ → b ≠ ⊥ → u1e e T S a b ≠ ⊥ := fun a b ha hb ↦ by
    by_cases hat : a = ⊤; · subst hat; rw [ht hb]; exact (bot_ne_top_of he0).symm
    by_cases hbt : b = ⊤; · subst hbt; rw [hc, ht ha]; exact (bot_ne_top_of he0).symm
    have ha0 := bot_lt_iff_ne_bot.mpr ha; have hb0 := bot_lt_iff_ne_bot.mpr hb
    have ha1 := lt_top_iff_ne_top.mpr hat; have hb1 := lt_top_iff_ne_top.mpr hbt
    rcases eq_or_lt_or_mem_incompSet e a with hae | hea | hai <;>
      rcases eq_or_lt_or_mem_incompSet e b with hbe | heb | hbi
    · rw [u1e_of_le_le hae hbe]; exact (hT_pos _ _ ha0 hb0).ne'
    · rcases hae.eq_or_lt with rfl | h <;> [rw [hn]; rw [u1e_lt_Ioo h heb hb1]] <;> assumption
    · rw [u1e_not_incomp_incomp hT hS ha0 ha1 (·.1 hae) hbi]; exact hb
    · rcases hbe.eq_or_lt with rfl | h <;>
        [rw [hc, hn]; rw [hc, u1e_lt_Ioo h hea ha1]] <;> assumption
    · rw [u1e_of_ge_ge hT hS hea.le heb.le]; exact (he0 <| le_bot_iff.mp <| (S _ _).2.trans_eq ·)
    · rw [u1e_mid_incomp (Or.inl ⟨hea.le, ha1⟩) hbi]; exact hb
    · rw [hc, u1e_not_incomp_incomp hT hS hb0 hb1 (·.1 hbe) hai]; exact ha
    · rw [u1e_incomp_mid hai (Or.inl ⟨heb.le, hb1⟩)]; exact ha
    · rw [u1e_incomp_incomp hai hbi]; exact (ha <| le_bot_iff.mp <| le_sup_left.trans_eq ·)
  refine assoc_of_ne_neut_bot_top hc hn hb (fun _ ↦ ht) hnb fun x y z hxb hxe hxt hyb hye hyt hzb
    hze hzt ↦ ?_
  have hu : ∀ w : L, w ≠ ⊥ → w ≠ e → w ≠ ⊤ → w ∈ Set.Ioo ⊥ e ∪ incompSet e ∪ Set.Ioo e ⊤ :=
    fun w hwb hwe hwt ↦ (eq_or_lt_or_mem_incompSet e w).elim
      (fun hw ↦ Or.inl (Or.inl ⟨bot_lt_iff_ne_bot.mpr hwb, lt_of_le_of_ne hw hwe⟩))
      (·.elim (fun hw ↦ Or.inr ⟨hw, lt_top_iff_ne_top.mpr hwt⟩) (Or.inl ∘ Or.inr))
  exact three_block_assoc_uninorm hc (hu x hxb hxe hxt) (hu y hyb hye hyt) (hu z hzb hze hzt)
    (fun _ ha ↦ ht ha.1.ne') (fun _ ha ↦ ht ((bot_lt_iff_ne_bot.mpr he0).trans ha.1).ne')
    (fun _ ha _ hb _ hd ↦ alt_sub hT.assoc hT.comm u1e_of_le_le ha.2.le hb.2.le hd.2.le)
    (alt_incomp hc sup_assoc sup_comm sup_top_eq (fun _ ha ↦ ht (nb_inc ha)) u1e_incomp_incomp
      (sup_mem_incompSet_or_eq_top h_inc))
    (fun _ ha _ hb _ hd ↦ alt_sub hS.assoc hS.comm (u1e_of_ge_ge hT hS) ha.1.le hb.1.le hd.1.le)
    (fun _ ha _ hb ↦ ⟨(u1e_of_le_le ha.2.le hb.2.le).symm ▸ hT_pos _ _ ha.1 hb.1,
      (u1e_of_le_le ha.2.le hb.2.le).symm ▸ lt_of_le_of_lt (hT.le_left _ _) ha.2⟩)
    (fun _ ha _ hb ↦ ⟨(u1e_of_ge_ge hT hS ha.1.le hb.1.le).symm ▸ lt_of_lt_of_le ha.1
      (hS.left_le ⟨_, ha.1.le⟩ ⟨_, hb.1.le⟩), (u1e_of_ge_ge hT hS ha.1.le hb.1.le).symm ▸
      hS_lt _ _ ha.2 hb.2⟩) (fun _ ha _ hb ↦ u1e_mid_incomp (Or.inr ha) hb)
    (fun _ ha _ hb ↦ u1e_lt_Ioo ha.2 hb.1 hb.2) (fun _ ha _ hb ↦ u1e_incomp_mid ha
      (Or.inl ⟨hb.1.le, hb.2⟩)) (fun _ ha _ hb ↦ u1e_incomp_incomp ha hb)
    (fun a _ b _ ↦ sup_comm a b) (fun _ ha _ hb ↦ sup_mem_incompSet_or_eq_top h_inc ha hb)
end U1eHelpers
/-- Sharp characterization of when $U_1^e$ is a uninorm with neutral element `e`. -/
theorem isUninorm_u1e_iff_sharp {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u1e e T S) ↔ (∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L)) ∧
      ((incompSet e ∪ Set.Ioo ⊥ e).Nonempty →
        ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) := by
  refine ⟨fun hU ↦ ⟨fun x y hx hy ↦ ?_, fun ⟨z, hz⟩ x y hx hy ↦ ?_⟩, fun ⟨hT_pos, hS_lt⟩ ↦ ?_⟩
  · by_contra hnot; have hbot : (T x y : L) = ⊥ := by_contra (hnot <| bot_lt_iff_ne_bot.mpr ·)
    have h1 : u1e e T S (x : L) (u1e e T S (y : L) ⊤) = ⊤ := by
      rw [u1e_comm hT hS (y : L) ⊤, u1e_top hT hS he1 hy.ne',
        u1e_comm hT hS (x : L) ⊤, u1e_top hT hS he1 hx.ne']
    have h2 : u1e e T S (u1e e T S (x : L) (y : L)) ⊤ = ⊥ := by
      rw [u1e_of_le_le x.2 y.2, hbot, u1e_bot hT he0 ⊤]
    exact bot_ne_top_of he0 (h1.symm.trans ((hU.assoc x y ⊤).symm.trans h2)).symm
  · by_contra hnot; have htop : (S x y : L) = ⊤ := by_contra (hnot <| lt_top_iff_ne_top.mpr ·)
    have hzb : z ≠ ⊥ := hz.elim nb_inc (ne_of_gt ·.1)
    have h1 : u1e e T S (x : L) (u1e e T S (y : L) z) = z := by
      rcases hz with hz | hz
      · rw [u1e_mid_incomp (Or.inl ⟨y.2, hy⟩) hz, u1e_mid_incomp (Or.inl ⟨x.2, hx⟩) hz]
      · have hxgt : e < (x : L) := lt_of_le_of_ne x.2 fun h ↦ hy.ne
          (by rw [show x = ⊥ from Subtype.ext h.symm, hS.bot_left] at htop; exact htop)
        have hygt : e < (y : L) := lt_of_le_of_ne y.2 fun h ↦ hx.ne
          (by rw [show y = ⊥ from Subtype.ext h.symm, hS.bot_right] at htop; exact htop)
        rw [u1e_comm hT hS (y : L) z, u1e_lt_Ioo hz.2 hygt hy,
          u1e_comm hT hS (x : L) z, u1e_lt_Ioo hz.2 hxgt hx]
    have h2 : u1e e T S (u1e e T S (x : L) (y : L)) z = ⊤ := by
      rw [u1e_of_ge_ge hT hS x.2 y.2, htop, u1e_top hT hS he1 hzb]
    have hass : z = ⊤ := h1.symm.trans ((hU.assoc x y z).symm.trans h2)
    exact hz.elim (nt_inc · hass) (he1 <| top_le_iff.mp <| hass ▸ ·.2.le)
  · refine ⟨?_, u1e_comm hT hS, mono_of_comm (u1e_comm hT hS)
      (fun ⦃_ _⦄ h ↦ u1e_mono_left he0 he1 hT hS h_incomp h), u1e_e hT hS he1⟩
    by_cases hne : (incompSet e ∪ Set.Ioo ⊥ e).Nonempty
    · exact u1e_assoc_nonempty he0 he1 hT hS h_incomp hT_pos (hS_lt hne)
    · have hall : ∀ w : L, w = ⊥ ∨ e ≤ w := fun w ↦ (six_way_partition e w).elim Or.inl
        (·.elim (fun h ↦ absurd ⟨w, Or.inr h⟩ hne) (·.elim (fun h ↦ Or.inr h.ge)
          (·.elim (fun h ↦ Or.inr h.1.le) (·.elim (fun h ↦ Or.inr (h ▸ le_top))
            (fun h ↦ absurd ⟨w, Or.inl h⟩ hne)))))
      have hbl := u1e_bot (S := S) hT he0
      have hbr : ∀ w, u1e e T S w ⊥ = ⊥ := fun w ↦ by rw [u1e_comm hT hS, hbl]
      intro x y z; rcases hall x with rfl | hx; · rw [hbl, hbl, hbl]
      rcases hall y with rfl | hy; · rw [hbr x, hbl, hbr x]
      rcases hall z with rfl | hz; · rw [hbr y, hbr x, hbr (u1e e T S x y)]
      exact (alt_sub hS.assoc hS.comm (u1e_of_ge_ge hT hS) hx hy hz).1.symm
/-- **Theorem `th3.2(i)`**: When $I_e \neq \emptyset$, $U_1^e$ is a uninorm iff $T > 0, S < 1$. -/
theorem isUninorm_u1e_iff {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hIe : (incompSet e).Nonempty) : IsUninorm e (u1e e T S) ↔
      (∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L)) ∧
      (∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) := by
  rw [isUninorm_u1e_iff_sharp he0 he1 hT hS h_incomp]
  exact ⟨fun h ↦ ⟨h.1, h.2 ⟨hIe.some, Or.inl hIe.some_mem⟩⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩
/-- **Theorem `th2.1(i)`**: Sufficient conditions for `U_1^e` to be a uninorm with neutral `e`. -/
theorem isUninorm_u1e {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    (hS_lt : ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u1e e T S) :=
  (isUninorm_u1e_iff_sharp he0 he1 hT hS h_incomp).mpr ⟨hT_pos, fun _ ↦ hS_lt⟩
/-- Sharp characterization of when $U_2^e$ is a uninorm with neutral element `e`. -/
theorem isUninorm_u2e_iff_sharp {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u2e e T S) ↔ (∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) ∧
      ((incompSet e ∪ Set.Ioo e ⊤).Nonempty →
        ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L)) := by
  rw [← isUninorm_dualOp_iff, dualOp_u2e hT hS, isUninorm_u1e_iff_sharp (td_ne0 he1) (td_ne1 he0)
    (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
    (isLatticeTConorm_tNormToDualConorm_iff.mpr hT) (dual_incomp_Ico h_incomp)]
  refine ⟨fun ⟨hS', hT'⟩ ↦ ⟨fun x y hx hy ↦ ?_, fun ⟨z, hz⟩ x y hx hy ↦ ?_⟩,
    fun ⟨hS', hT'⟩ ↦ ⟨fun x y hx hy ↦ ?_, fun ⟨z, hz⟩ x y hx hy ↦ ?_⟩⟩
  · simpa only [coe_tConormToDualTNorm, ofDual_toDual, Subtype.coe_eta, bot_lt_td] using
      hS' ⟨toDual (x : L), x.2⟩ ⟨toDual (y : L), y.2⟩ hx hy
  · simpa only [coe_tNormToDualConorm, ofDual_toDual, Subtype.coe_eta, td_lt_top] using
      hT' ⟨toDual z, hz.elim (Or.inl ∘ mem_incompSet_toDual_iff.mpr) (fun h ↦ Or.inr ⟨h.2, h.1⟩)⟩
        ⟨toDual (x : L), x.2⟩ ⟨toDual (y : L), y.2⟩ hx hy
  · simpa only [coe_tConormToDualTNorm, bot_lt_td] using
      hS' ⟨ofDual (x : Lᵒᵈ), x.2⟩ ⟨ofDual (y : Lᵒᵈ), y.2⟩ hx hy
  · simpa only [coe_tNormToDualConorm, td_lt_top] using
      hT' ⟨ofDual z, hz.elim (Or.inl ∘ mem_incompSet_ofDual_iff.mp) (fun h ↦ Or.inr ⟨h.2, h.1⟩)⟩
        ⟨ofDual (x : Lᵒᵈ), x.2⟩ ⟨ofDual (y : Lᵒᵈ), y.2⟩ hx hy
/-- **Theorem `th3.2(ii)`**: When $I_e \neq \emptyset$, $U_2^e$ is a uninorm iff $T > 0, S < 1$. -/
theorem isUninorm_u2e_iff {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hIe : (incompSet e).Nonempty) : IsUninorm e (u2e e T S) ↔
      (∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L)) ∧
      (∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤) := by
  rw [isUninorm_u2e_iff_sharp he0 he1 hT hS h_incomp]
  exact ⟨fun h ↦ ⟨h.2 ⟨hIe.some, Or.inl hIe.some_mem⟩, h.1⟩, fun h ↦ ⟨h.2, fun _ ↦ h.1⟩⟩
/-- **Theorem `th2.1(ii)`**: Sufficient conditions for `U_2^e` to be a uninorm with neutral `e`. -/
theorem isUninorm_u2e {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
    (hT : IsLatticeTNorm T) (hS : IsLatticeTConorm S)
    (hT_pos : ∀ x y : Set.Iic e, ⊥ < (x : L) → ⊥ < (y : L) → ⊥ < (T x y : L))
    (hS_lt : ∀ x y : Set.Ici e, (x : L) < ⊤ → (y : L) < ⊤ → (S x y : L) < ⊤)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (u2e e T S) :=
  (isUninorm_u2e_iff_sharp he0 he1 hT hS h_incomp).mpr ⟨hS_lt, fun _ ↦ hT_pos⟩
end U1eAndU2e
section Remark412
variable {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
  {T : Set.Iic e → Set.Iic e → Set.Iic e} {S : Set.Ici e → Set.Ici e → Set.Ici e}
private lemma u1_comm_off {x y : L} (h1 : ¬ (x ≤ e ∧ y ≤ e)) (h2 : ¬ (e ≤ x ∧ e ≤ y)) :
    u1 e T S x y = u1 e T S y x := by
  classical rw [u1_apply, u1_apply, dite_eq_right h1, dite_eq_right h2,
    dite_eq_right (fun h ↦ h1 ⟨h.2, h.1⟩), dite_eq_right (fun h ↦ h2 ⟨h.2, h.1⟩)]
  refine comm_off_core (e := e) (fun a ↦ (e ≤ a ∧ a < ⊤) ∨ a < e) ?_
    (fun _ ha h ↦ h.elim (ha.2 ·.1) (ha.1 ·.le))
  constructor <;> rintro (h | h | h | h | h) <;> simp only [h.1, h.2, and_self, or_true, true_or]
private lemma dual_off_eq {L' : Type*} {f g : L' → L' → L'} {f' g' : L'ᵒᵈ → L'ᵒᵈ → L'ᵒᵈ}
    {x y z : L'} (hf : dualOp f (toDual x) (toDual y) = f' (toDual x) (toDual y))
    (h1 : f x y = g x y) (h2 : f' (toDual x) (toDual y) = g' (toDual x) (toDual y))
    (h : g' (toDual x) (toDual y) = toDual z) : g x y = z :=
  toDual.injective (h1 ▸ hf.trans (h2.trans h))
private lemma u2_eq_of {x y z : L} (h1 : ¬ (x ≤ e ∧ y ≤ e)) (h2 : ¬ (e ≤ x ∧ e ≤ y))
    (h : u1 (toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) (toDual x) (toDual y) =
      toDual z) : u2 e T S x y = z := by
  classical refine dual_off_eq (congrFun₂ (dualOp_u2 (e := e)
    inf_isLatticeTNorm sup_isLatticeTConorm) (toDual x) (toDual y)) ?_ ?_ h <;> simp only [
    u2_apply, u1_apply, dite_eq_right h1, dite_eq_right h2, dite_eq_right (show ¬ (toDual x ≤
    toDual e ∧ toDual y ≤ toDual e) from h2), dite_eq_right (show ¬ (toDual e ≤ toDual x ∧
    toDual e ≤ toDual y) from h1)]
private lemma u2e_eq_of {x y z : L} (h1 : ¬ (x ≤ e ∧ y ≤ e)) (h2 : ¬ (e ≤ x ∧ e ≤ y))
    (h : u1e (toDual e) (tConormToDualTNorm e S) (tNormToDualConorm e T) (toDual x) (toDual y) =
      toDual z) : u2e e T S x y = z := by
  classical refine dual_off_eq (congrFun₂ (dualOp_u2e (e := e)
    inf_isLatticeTNorm sup_isLatticeTConorm) (toDual x) (toDual y)) ?_ ?_ h <;> simp only [
    u2e_apply, u1e_apply, dite_eq_right h1, dite_eq_right h2, dite_eq_right (show ¬ (toDual x ≤
    toDual e ∧ toDual y ≤ toDual e) from h2), dite_eq_right (show ¬ (toDual e ≤ toDual x ∧
    toDual e ≤ toDual y) from h1)]
private lemma off_bt (he1 : e ≠ ⊤) : ¬ ((⊥ : L) ≤ e ∧ (⊤ : L) ≤ e) := (he1 <| top_le_iff.mp ·.2)
private lemma off_tb (he1 : e ≠ ⊤) : ¬ ((⊤ : L) ≤ e ∧ (⊥ : L) ≤ e) := (he1 <| top_le_iff.mp ·.1)
private lemma off_ge_bt (he0 : e ≠ ⊥) : ¬ (e ≤ (⊥ : L) ∧ e ≤ (⊤ : L)) := (he0 <| le_bot_iff.mp ·.1)
private lemma off_ge_tb (he0 : e ≠ ⊥) : ¬ (e ≤ (⊤ : L) ∧ e ≤ (⊥ : L)) := (he0 <| le_bot_iff.mp ·.2)
/-- **Remark `412`**: Boundary values comparing $U_1$ and $U_1^e$ at $0$ against $I_e$ and $1$. -/
lemma u1_eq_left_of_incomp_bot {x : L} (hx : x ∈ incompSet e) : u1 e T S x ⊥ = x := by
  classical rw [u1_apply, dite_eq_right (hx.1 ·.1), dite_eq_right (hx.2 ·.1),
    ite_eq_left ⟨hx, Or.inr (bot_lt_iff_ne_bot.mpr (ne_bot_inc hx))⟩]
lemma u1e_eq_bot_of_incomp_bot {x : L} (hx : x ∈ incompSet e) : u1e e T S x ⊥ = ⊥ :=
  u1e_bot_of_not_le hx.1 (ne_bot_inc hx)
lemma u1_ne_u1e_of_incomp_bot {x : L} (hx : x ∈ incompSet e) : u1 e T S x ⊥ ≠ u1e e T S x ⊥ :=
  ne_of_eqs (u1_eq_left_of_incomp_bot hx) (u1e_eq_bot_of_incomp_bot hx) (nb_inc hx)
lemma u1_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u1 e T S ⊤ ⊥ = ⊤ := by
  classical rw [u1_apply, dite_eq_right (off_tb he1), dite_eq_right (off_ge_tb he0), ite_eq_right
    (not_top_mem_incompSet e ·.1), ite_eq_right (not_bot_mem_incompSet e ·.2), ite_eq_left
    (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, bot_lt_iff_ne_bot.mpr he0⟩), top_sup_eq]
lemma u1e_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u1e e T S ⊤ ⊥ = ⊥ :=
  u1e_bot_of_not_le (he1 ∘ eq_top_iff.mpr) he0
lemma u1_ne_u1e_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u1 e T S ⊤ ⊥ ≠ u1e e T S ⊤ ⊥ :=
  ne_of_eqs (u1_top_bot he0 he1) (u1e_top_bot he0 he1) (bot_ne_top_of he0).symm
lemma u1_eq_right_of_bot_incomp {y : L} (hy : y ∈ incompSet e) : u1 e T S ⊥ y = y :=
  (u1_comm_off (hy.1 ·.2) (hy.2 ·.2)).trans (u1_eq_left_of_incomp_bot hy)
lemma u1e_eq_bot_of_bot_incomp {y : L} (hy : y ∈ incompSet e) : u1e e T S ⊥ y = ⊥ :=
  (u1e_comm_off (hy.1 ·.2) (hy.2 ·.2)).trans (u1e_eq_bot_of_incomp_bot hy)
lemma u1_ne_u1e_of_bot_incomp {y : L} (hy : y ∈ incompSet e) : u1 e T S ⊥ y ≠ u1e e T S ⊥ y :=
  ne_of_eqs (u1_eq_right_of_bot_incomp hy) (u1e_eq_bot_of_bot_incomp hy) (nb_inc hy)
lemma u1_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u1 e T S ⊥ ⊤ = ⊤ :=
  (u1_comm_off (off_bt he1) (off_ge_bt he0)).trans (u1_top_bot he0 he1)
lemma u1e_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u1e e T S ⊥ ⊤ = ⊥ :=
  (u1e_comm_off (off_bt he1) (off_ge_bt he0)).trans (u1e_top_bot he0 he1)
lemma u1_ne_u1e_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u1 e T S ⊥ ⊤ ≠ u1e e T S ⊥ ⊤ :=
  ne_of_eqs (u1_bot_top he0 he1) (u1e_bot_top he0 he1) (bot_ne_top_of he0).symm
/-- **Remark `412`** (dual): Boundary values comparing $U_2$ and $U_2^e$ at $1$ vs. $I_e, 0$. -/
lemma u2_eq_left_of_incomp_top {x : L} (hx : x ∈ incompSet e) : u2 e T S x ⊤ = x :=
  u2_eq_of (hx.1 ·.1) (hx.2 ·.1) (u1_eq_left_of_incomp_bot (mem_incompSet_toDual_iff.mpr hx))
lemma u2e_eq_top_of_incomp_top {x : L} (hx : x ∈ incompSet e) : u2e e T S x ⊤ = ⊤ :=
  u2e_eq_of (hx.1 ·.1) (hx.2 ·.1) (u1e_eq_bot_of_incomp_bot (mem_incompSet_toDual_iff.mpr hx))
lemma u2_ne_u2e_of_incomp_top {x : L} (hx : x ∈ incompSet e) : u2 e T S x ⊤ ≠ u2e e T S x ⊤ :=
  ne_of_eqs (u2_eq_left_of_incomp_top hx) (u2e_eq_top_of_incomp_top hx) (nt_inc hx)
lemma u2_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u2 e T S ⊥ ⊤ = ⊥ :=
  u2_eq_of (off_bt he1) (off_ge_bt he0) (u1_top_bot (td_ne0 he1) (td_ne1 he0))
lemma u2e_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u2e e T S ⊥ ⊤ = ⊤ :=
  u2e_eq_of (off_bt he1) (off_ge_bt he0) (u1e_top_bot (td_ne0 he1) (td_ne1 he0))
lemma u2_ne_u2e_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u2 e T S ⊥ ⊤ ≠ u2e e T S ⊥ ⊤ :=
  ne_of_eqs (u2_bot_top he0 he1) (u2e_bot_top he0 he1) (bot_ne_top_of he0)
lemma u2_eq_right_of_top_incomp {y : L} (hy : y ∈ incompSet e) : u2 e T S ⊤ y = y :=
  u2_eq_of (hy.1 ·.2) (hy.2 ·.2) (u1_eq_right_of_bot_incomp (mem_incompSet_toDual_iff.mpr hy))
lemma u2e_eq_top_of_top_incomp {y : L} (hy : y ∈ incompSet e) : u2e e T S ⊤ y = ⊤ :=
  u2e_eq_of (hy.1 ·.2) (hy.2 ·.2) (u1e_eq_bot_of_bot_incomp (mem_incompSet_toDual_iff.mpr hy))
lemma u2_ne_u2e_of_top_incomp {y : L} (hy : y ∈ incompSet e) : u2 e T S ⊤ y ≠ u2e e T S ⊤ y :=
  ne_of_eqs (u2_eq_right_of_top_incomp hy) (u2e_eq_top_of_top_incomp hy) (nt_inc hy)
lemma u2_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u2 e T S ⊤ ⊥ = ⊥ :=
  u2_eq_of (off_tb he1) (off_ge_tb he0) (u1_bot_top (td_ne0 he1) (td_ne1 he0))
lemma u2e_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u2e e T S ⊤ ⊥ = ⊤ :=
  u2e_eq_of (off_tb he1) (off_ge_tb he0) (u1e_bot_top (td_ne0 he1) (td_ne1 he0))
lemma u2_ne_u2e_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u2 e T S ⊤ ⊥ ≠ u2e e T S ⊤ ⊥ :=
  ne_of_eqs (u2_top_bot he0 he1) (u2e_top_bot he0 he1) (bot_ne_top_of he0)
end Remark412
section UReAndUFe
variable {L : Type*} [Lattice L] [BoundedOrder L]
section UReHelpers
variable {e : L} {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
private lemma uRe_of_le_le {x y : L} (hx : x ≤ e) (hy : y ≤ e) :
    uRe e T R x y = (T ⟨x, hx⟩ ⟨y, hy⟩ : L) := by classical simp [uRe_apply, hx, hy]
private lemma uRe_incomp_mid {x y : L} (hx : x ∈ incompSet e) (hy : y ≤ e ∨ (e ≤ y ∧ y < ⊤)) :
    uRe e T R x y = x := by classical rw [uRe_apply, dite_eq_right (hx.1 ·.1), ite_eq_left ⟨hx, hy⟩]
private lemma uRe_mid_incomp {x y : L} (hx : x ≤ e ∨ (e ≤ x ∧ x < ⊤)) (hy : y ∈ incompSet e) :
    uRe e T R x y = y := by classical rw [uRe_apply, dite_eq_right (hy.1 ·.2),
    ite_eq_right (fun h ↦ hx.elim h.1.1 (h.1.2 ·.1)), ite_eq_left ⟨hx, hy⟩]
private lemma uRe_incomp_incomp {x y : L} (hx : x ∈ incompSet e) (hy : y ∈ incompSet e) :
    uRe e T R x y = R x y := by
  classical rw [uRe_apply, dite_eq_right (hx.1 ·.1), ite_eq_right (·.2.elim hy.1 (hy.2 ·.1)),
    ite_eq_right (·.1.elim hx.1 (hx.2 ·.1)), ite_eq_left (Or.inl ⟨hx, hy⟩)]
private lemma uRe_gt_gt {x y : L} (hx : e < x) (hy : e < y) : uRe e T R x y = R x y := by
  classical rw [uRe_apply, dite_eq_right (not_lt_of_ge ·.1 hx), ite_eq_right (·.1.2 hx.le),
    ite_eq_right (·.2.2 hy.le), ite_eq_left (Or.inr ⟨hx, hy⟩)]
private lemma uRe_lt_Ioo {x y : L} (hx : x < e) (hy1 : e < y) (hy2 : y < ⊤) :
    uRe e T R x y = x := by
  classical rw [uRe_apply, dite_eq_right (not_lt_of_ge ·.2 hy1), ite_eq_right (·.1.1 hx.le),
    ite_eq_right (·.2.2 hy1.le), ite_eq_right ?_, ite_eq_right ?_,
    inf_of_le_left (hx.le.trans hy1.le)]
  · rw [mem_dSet_iff]; rintro (h | h | h | h | h | h); exacts [hy2.ne h.2,
      (hx.trans (hy1.trans hy2)).ne h.1, hy2.ne h.2, (hx.trans (hy1.trans hy2)).ne h.1,
      hy1.ne' h.2, hx.ne h.1]
  · rintro (h | h); exacts [h.1.1 hx.le, not_lt_of_gt hx h.1]
private lemma uRe_comm_off {x y : L} (h1 : ¬ (x ≤ e ∧ y ≤ e)) (h4 : ¬ ((x ∈ incompSet e ∧
    y ∈ incompSet e) ∨ (e < x ∧ e < y))) : uRe e T R x y = uRe e T R y x := by
  classical rw [uRe_apply, uRe_apply, dite_eq_right h1, dite_eq_right (fun h ↦ h1 ⟨h.2, h.1⟩)]
  simp only [h4, show ¬ ((y ∈ incompSet e ∧ x ∈ incompSet e) ∨ (e < y ∧ e < x)) from
    (h4 <| ·.elim (fun a ↦ Or.inl ⟨a.2, a.1⟩) (fun a ↦ Or.inr ⟨a.2, a.1⟩)), ↓reduceIte]
  exact comm_off_core (e := e) (fun a ↦ a ≤ e ∨ (e ≤ a ∧ a < ⊤)) mem_dSet_comm
    (fun _ ha h ↦ h.elim ha.1 (ha.2 ·.1))
private lemma uRe_comm (hT : IsLatticeTNorm T) (hR : IsTSubconorm R) (x y : L) :
    uRe e T R x y = uRe e T R y x := by
  by_cases h1 : x ≤ e ∧ y ≤ e
  · rw [uRe_of_le_le h1.1 h1.2, uRe_of_le_le h1.2 h1.1]; exact congrArg Subtype.val (hT.comm _ _)
  by_cases h4 : (x ∈ incompSet e ∧ y ∈ incompSet e) ∨ (e < x ∧ e < y)
  · exact h4.elim (fun ⟨hx, hy⟩ ↦ by rw [uRe_incomp_incomp hx hy, uRe_incomp_incomp hy hx, hR.comm])
      (fun ⟨hx, hy⟩ ↦ by rw [uRe_gt_gt hx hy, uRe_gt_gt hy hx, hR.comm])
  exact uRe_comm_off h1 h4
private lemma uRe_e (hT : IsLatticeTNorm T) (y : L) : uRe e T R e y = y := by
  classical rcases eq_or_lt_or_mem_incompSet e y with hy | hy | hy
  · rw [uRe_of_le_le le_rfl hy, show (⟨e, le_rfl⟩ : Set.Iic e) = ⊤ from rfl, hT.top_left]
  · rw [uRe_apply, dite_eq_right (not_lt_of_ge ·.2 hy), ite_eq_right
      (not_mem_incompSet_self e ·.1), ite_eq_right (·.2.2 hy.le), ite_eq_right (·.elim
      (not_mem_incompSet_self e ·.1) (lt_irrefl e ·.1)), ite_eq_left (mem_dSet_iff.mpr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, hy.le⟩), sup_of_le_right hy.le]
  · exact uRe_mid_incomp (Or.inl le_rfl) hy
private lemma uRe_top (hR : IsTSubconorm R) (he1 : e ≠ ⊤) (y : L) : uRe e T R ⊤ y = ⊤ := by
  classical rw [uRe_apply, dite_eq_right (he1 <| top_le_iff.mp ·.1),
    ite_eq_right (not_top_mem_incompSet e ·.1),
    ite_eq_right (·.1.elim (he1 <| top_le_iff.mp ·) (lt_irrefl ⊤ ·.2))]
  by_cases h4 : (⊤ ∈ incompSet e ∧ y ∈ incompSet e) ∨ (e < ⊤ ∧ e < y)
  · rw [ite_eq_left h4]; exact hR.top_left y
  · rw [ite_eq_right h4, ite_eq_left ?_, top_sup_eq]
    rcases eq_or_lt_or_mem_incompSet e y with hy | hy | hy
    exacts [mem_dSet_iff.mpr (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, hy⟩),
      absurd (Or.inr ⟨lt_top_iff_ne_top.mpr he1, hy⟩) h4,
      mem_dSet_iff.mpr (Or.inr <| Or.inl ⟨rfl, hy⟩)]
private lemma uRe_not_incomp_incomp {w z : L} (hw1 : w < ⊤) (hw : w ∉ incompSet e)
    (hz : z ∈ incompSet e) : uRe e T R w z = z :=
  (eq_or_lt_or_mem_incompSet e w).elim (fun h ↦ uRe_mid_incomp (Or.inl h) hz)
    (·.elim (fun hew ↦ uRe_mid_incomp (Or.inr ⟨hew.le, hw1⟩) hz) (absurd · hw))
private lemma uRe_mono_left (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) (hT : IsLatticeTNorm T)
    (hR : IsTSubconorm R) (h_inc : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    ⦃x y : L⦄ (hxy : x ≤ y) (z : L) : uRe e T R x z ≤ uRe e T R y z := by
  by_cases hyt : y = ⊤; · subst hyt; rw [uRe_top hR he1 z]; exact le_top
  by_cases hzt : z = ⊤
  · subst hzt; rw [uRe_comm hT hR x ⊤, uRe_comm hT hR y ⊤, uRe_top hR he1, uRe_top hR he1]
  have hy1 := lt_top_iff_ne_top.mpr hyt; have hz1 := lt_top_iff_ne_top.mpr hzt
  by_cases hxb : x = ⊥
  · subst hxb; rcases eq_or_lt_or_mem_incompSet e z with hze | hez | hzi
    · rw [uRe_of_le_le bot_le hze, show (⟨⊥, bot_le⟩ : Set.Iic e) = ⊥ from rfl, hT.bot_left]; simp
    · rw [uRe_lt_Ioo (bot_lt_iff_ne_bot.mpr he0) hez hz1]; exact bot_le
    · rw [uRe_not_incomp_incomp hy1.bot_lt (not_bot_mem_incompSet e) hzi]
      by_cases hyi : y ∈ incompSet e
      exacts [by rw [uRe_incomp_incomp hyi hzi]; exact hR.right_le y z,
        by rw [uRe_not_incomp_incomp hy1 hyi hzi]]
  by_cases hzb : z = ⊥
  · subst hzb; rcases eq_or_lt_or_mem_incompSet e x with hxe | hex | hxi
    · rw [uRe_of_le_le hxe bot_le, show (⟨⊥, bot_le⟩ : Set.Iic e) = ⊥ from rfl, hT.bot_right]; simp
    · rw [uRe_comm hT hR x ⊥, uRe_lt_Ioo (bot_lt_iff_ne_bot.mpr he0) hex (hxy.trans_lt hy1)]; simp
    · have hyi : y ∈ incompSet e := (eq_or_lt_or_mem_incompSet e y).elim
        (fun hye ↦ absurd (hxy.trans hye) hxi.1)
        (·.elim (fun hey ↦ absurd hxy (h_inc x hxi y ⟨hey.le, hy1⟩).1) id)
      rw [uRe_incomp_mid hxi (Or.inl bot_le), uRe_incomp_mid hyi (Or.inl bot_le)]; exact hxy
  exact mono_left_inner hT (uRe_comm hT hR) (uRe_e hT) h_inc uRe_of_le_le
    (fun _ ↦ uRe_not_incomp_incomp) uRe_lt_Ioo uRe_incomp_incomp uRe_gt_gt
    (fun _ _ _ _ ↦ hR.mono) hR.right_le (fun _ _ _ _ _ _ ↦ hR.mono)
    (fun a b _ _ ↦ ⟨hR.left_le a b, hR.right_le a b⟩) hxy (bot_lt_iff_ne_bot.mpr hxb)
    (hxy.trans_lt hy1) hy1 (bot_lt_iff_ne_bot.mpr hzb) hz1
end UReHelpers
/-- Sharp characterization of when $U_R^e$ is a uninorm with neutral element `e`. -/
theorem isUninorm_uRe_iff_sharp {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L} (hT : IsLatticeTNorm T)
    (hR : IsTSubconorm R) (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (uRe e T R) ↔ ∀ x ∈ Set.Ioo e ⊤, ∀ y ∈ Set.Ioo e ⊤, R x y < ⊤ := by
  refine ⟨fun hU x hx y hy ↦ ?_, fun hR_lt ↦ ?_⟩
  · by_contra hnot; have htop : R x y = ⊤ := by_contra (hnot <| lt_top_iff_ne_top.mpr ·)
    have hbe := bot_lt_iff_ne_bot.mpr he0; have h1 : uRe e T R x (uRe e T R y ⊥) = ⊥ := by
      rw [uRe_comm hT hR y ⊥, uRe_lt_Ioo hbe hy.1 hy.2,
        uRe_comm hT hR x ⊥, uRe_lt_Ioo hbe hx.1 hx.2]
    have h2 : uRe e T R (uRe e T R x y) ⊥ = ⊤ := by rw [uRe_gt_gt hx.1 hy.1, htop, uRe_top hR he1 ⊥]
    exact bot_ne_top_of he0 (h1.symm.trans ((hU.assoc x y ⊥).symm.trans h2))
  · have hc := uRe_comm (e := e) hT hR; have hn := uRe_e (R := R) hT
    have ht := uRe_top (T := T) hR he1
    refine ⟨assoc_of_ne_neut_top hc hn ht fun x y z hxe hxt hye hyt hze hzt ↦ ?_, hc,
      mono_of_comm hc (fun ⦃_ _⦄ h ↦ uRe_mono_left he0 he1 hT hR h_incomp h), hn⟩
    have hu : ∀ w : L, w ≠ e → w ≠ ⊤ → w ∈ Set.Iio e ∪ incompSet e ∪ Set.Ioo e ⊤ := fun w hwe hwt ↦
      (eq_or_lt_or_mem_incompSet e w).elim (Or.inl ∘ Or.inl ∘ (lt_of_le_of_ne · hwe))
        (·.elim (fun hw ↦ Or.inr ⟨hw, lt_top_iff_ne_top.mpr hwt⟩) (Or.inl ∘ Or.inr))
    exact three_block_assoc_uninorm hc (hu x hxe hxt) (hu y hye hyt) (hu z hze hzt)
      (fun _ _ ↦ ht _) (fun _ _ ↦ ht _)
      (fun _ ha _ hb _ hd ↦ alt_sub hT.assoc hT.comm uRe_of_le_le ha.le hb.le hd.le)
      (alt_incomp hc hR.assoc hR.comm hR.top_right (fun _ _ ↦ ht _) uRe_incomp_incomp
        (hR.mem_incompSet_or_eq_top h_incomp))
      (fun _ ha _ hb _ hd ↦ alt_sub (P := (e < ·)) (f := fun u v ↦ ⟨R u v, u.2.trans_le
        (hR.left_le _ _)⟩) (fun _ _ _ ↦ Subtype.ext (hR.assoc _ _ _)) (fun _ _ ↦ Subtype.ext
        (hR.comm _ _)) uRe_gt_gt ha.1 hb.1 hd.1)
      (fun _ ha _ hb ↦ (uRe_of_le_le ha.le hb.le).symm ▸ lt_of_le_of_lt (hT.le_left _ _) ha)
      (fun _ ha _ hb ↦ ⟨(uRe_gt_gt ha.1 hb.1).symm ▸ lt_of_lt_of_le ha.1 (hR.left_le _ _),
        (uRe_gt_gt ha.1 hb.1).symm ▸ hR_lt _ ha _ hb⟩) (fun _ ha _ hb ↦ uRe_mid_incomp
      (Or.inl ha.le) hb) (fun _ ha _ hb ↦ uRe_lt_Ioo ha hb.1 hb.2) (fun _ ha _ hb ↦ uRe_incomp_mid
      ha (Or.inr ⟨hb.1.le, hb.2⟩)) (fun _ ha _ hb ↦ uRe_incomp_incomp ha hb) (fun a _ b _ ↦
      hR.comm a b) (fun _ ha _ hb ↦ hR.mem_incompSet_or_eq_top h_incomp ha hb)
/-- **Theorem `th2.2(i)`**: Sufficient conditions for $U_R^e$ to be a uninorm with neutral `e`. -/
theorem isUninorm_uRe_of {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L} (hT : IsLatticeTNorm T)
    (hR : IsTSubconorm R) (hR_lt : ∀ x y : L, x < ⊤ → y < ⊤ → R x y < ⊤)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (uRe e T R) :=
  (isUninorm_uRe_iff_sharp he0 he1 hT hR h_incomp).mpr (fun x hx y hy ↦ hR_lt x y hx.2 hy.2)
/-- Sharp characterization of when $U_F^e$ is a uninorm with neutral element `e`. -/
theorem isUninorm_uFe_iff_sharp {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L} (hS : IsLatticeTConorm S)
    (hF : IsTSubnorm F) (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (uFe e S F) ↔ ∀ x ∈ Set.Ioo ⊥ e, ∀ y ∈ Set.Ioo ⊥ e, ⊥ < F x y := by
  rw [← isUninorm_dualOp_iff, dualOp_uFe, isUninorm_uRe_iff_sharp (td_ne0 he1) (td_ne1 he0)
    (isLatticeTNorm_tConormToDualTNorm_iff.mpr hS)
    (isTSubconorm_dualOp_iff.mpr hF) (dual_incomp_Ico h_incomp)]
  exact ⟨fun h x hx y hy ↦ h (toDual x) ⟨hx.2, hx.1⟩ (toDual y) ⟨hy.2, hy.1⟩,
    fun h x hx y hy ↦ h (ofDual x) ⟨hx.2, hx.1⟩ (ofDual y) ⟨hy.2, hy.1⟩⟩
/-- **Theorem `th2.2(ii)`**: Sufficient conditions for $U_F^e$ to be a uninorm with neutral `e`. -/
theorem isUninorm_uFe_of {e : L} (he0 : e ≠ ⊥) (he1 : e ≠ ⊤)
    {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L} (hS : IsLatticeTConorm S)
    (hF : IsTSubnorm F) (hF_pos : ∀ x y : L, ⊥ < x → ⊥ < y → ⊥ < F x y)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsUninorm e (uFe e S F) :=
  (isUninorm_uFe_iff_sharp he0 he1 hS hF h_incomp).mpr (fun x hx y hy ↦ hF_pos x y hx.1 hy.1)
end UReAndUFe
section RemarkRe34
variable {L : Type*} [Lattice L] [BoundedOrder L] {e : L}
  {T : Set.Iic e → Set.Iic e → Set.Iic e} {R : L → L → L}
  {S : Set.Ici e → Set.Ici e → Set.Ici e} {F : L → L → L}
private lemma u3_comm_off {x y : L} (h1 : ¬ (x ≤ e ∧ y ≤ e)) (h4 : ¬ ((x ∈ incompSet e ∧
    y ∈ incompSet e) ∨ (e < x ∧ e < y))) : u3 e T R x y = u3 e T R y x := by
  classical rw [u3_apply, u3_apply, dite_eq_right h1, dite_eq_right (fun h ↦ h1 ⟨h.2, h.1⟩)]
  simp only [h4, show ¬ ((y ∈ incompSet e ∧ x ∈ incompSet e) ∨ (e < y ∧ e < x)) from
    (h4 <| ·.elim (fun a ↦ Or.inl ⟨a.2, a.1⟩) (fun a ↦ Or.inr ⟨a.2, a.1⟩)), ↓reduceIte]
  exact comm_off_core (e := e) (fun a ↦ (⊥ < a ∧ a ≤ e) ∨ (e < a ∧ a < ⊤)) mem_dPrimeSet_comm
    (fun _ ha h ↦ h.elim (ha.1 ·.2) (ha.2 ·.1.le))
private lemma u3_bot_of_not_le {x : L} (hx : ¬ x ≤ e) (he0 : e ≠ ⊥) : u3 e T R x ⊥ = ⊥ := by
  classical rw [u3_apply, dite_eq_right (hx ·.1), ite_eq_right ?_, ite_eq_right
    (not_bot_mem_incompSet e ·.2), ite_eq_right ?_, ite_eq_right ?_, inf_bot_eq]
  · rw [mem_dPrimeSet_iff]; rintro (h | h | h | h | h | h); exacts [bot_ne_top_of he0 h.2,
      not_bot_mem_incompSet e h.2, bot_ne_top_of he0 h.2.2, lt_irrefl ⊥ h.2.1, he0 h.2.symm,
      not_lt_of_ge bot_le h.2]
  · rintro (h | h); exacts [not_bot_mem_incompSet e h.2, not_lt_of_ge bot_le h.2]
  · rintro ⟨_, h | h⟩; exacts [lt_irrefl ⊥ h.1, not_lt_of_ge bot_le h.1]
private lemma not_b4 {x : L} : ¬ ((⊥ ∈ incompSet e ∧ x ∈ incompSet e) ∨ (e < ⊥ ∧ e < x)) :=
  (·.elim (nb_inc ·.1 rfl) (not_lt_of_ge bot_le ·.1))
/-- **Remark `re3.4`**: Boundary values comparing $U_3$ and $U_R^e$ at $0$ against $I_e$ and $1$. -/
lemma u3_eq_bot_of_incomp_bot {x : L} (hx : x ∈ incompSet e) : u3 e T R x ⊥ = ⊥ :=
  u3_bot_of_not_le hx.1 (ne_bot_inc hx)
lemma uRe_eq_left_of_incomp_bot {x : L} (hx : x ∈ incompSet e) : uRe e T R x ⊥ = x :=
  uRe_incomp_mid hx (Or.inl bot_le)
lemma u3_ne_uRe_of_incomp_bot {x : L} (hx : x ∈ incompSet e) : u3 e T R x ⊥ ≠ uRe e T R x ⊥ :=
  ne_of_eqs (u3_eq_bot_of_incomp_bot hx) (uRe_eq_left_of_incomp_bot hx) (nb_inc hx).symm
lemma u3_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u3 e T R ⊤ ⊥ = ⊥ :=
  u3_bot_of_not_le (he1 ∘ eq_top_iff.mpr) he0
lemma uRe_top_bot (he1 : e ≠ ⊤) : uRe e T R ⊤ ⊥ = ⊤ := by
  classical rw [uRe_apply, dite_eq_right (off_tb he1), ite_eq_right
    (not_top_mem_incompSet e ·.1), ite_eq_right (not_bot_mem_incompSet e ·.2), ite_eq_right
    (·.elim (not_top_mem_incompSet e ·.1) (not_lt_of_ge bot_le ·.2)), ite_eq_left
    (mem_dSet_iff.mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, bot_le⟩), top_sup_eq]
lemma u3_ne_uRe_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u3 e T R ⊤ ⊥ ≠ uRe e T R ⊤ ⊥ :=
  ne_of_eqs (u3_top_bot he0 he1) (uRe_top_bot he1) (bot_ne_top_of he0)
lemma u3_eq_bot_of_bot_incomp {y : L} (hy : y ∈ incompSet e) : u3 e T R ⊥ y = ⊥ :=
  (u3_comm_off (hy.1 ·.2) not_b4).trans (u3_eq_bot_of_incomp_bot hy)
lemma uRe_eq_right_of_bot_incomp {y : L} (hy : y ∈ incompSet e) : uRe e T R ⊥ y = y :=
  uRe_mid_incomp (Or.inl bot_le) hy
lemma u3_ne_uRe_of_bot_incomp {y : L} (hy : y ∈ incompSet e) : u3 e T R ⊥ y ≠ uRe e T R ⊥ y :=
  ne_of_eqs (u3_eq_bot_of_bot_incomp hy) (uRe_eq_right_of_bot_incomp hy) (nb_inc hy).symm
lemma u3_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u3 e T R ⊥ ⊤ = ⊥ :=
  (u3_comm_off (off_bt he1) not_b4).trans (u3_top_bot he0 he1)
lemma uRe_bot_top (he1 : e ≠ ⊤) : uRe e T R ⊥ ⊤ = ⊤ :=
  (uRe_comm_off (off_bt he1) not_b4).trans (uRe_top_bot he1)
lemma u3_ne_uRe_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u3 e T R ⊥ ⊤ ≠ uRe e T R ⊥ ⊤ :=
  ne_of_eqs (u3_bot_top he0 he1) (uRe_bot_top he1) (bot_ne_top_of he0)
/-- **Remark `re3.4`** (dual): Boundary values comparing $U_4$ and $U_F^e$ at $1$ vs. $I_e, 0$. -/
lemma u4_eq_top_of_incomp_top {x : L} (hx : x ∈ incompSet e) : u4 e S F x ⊤ = ⊤ :=
  of_dual (dualOp_u4 e S F) (u3_eq_bot_of_incomp_bot (mem_incompSet_toDual_iff.mpr hx))
lemma uFe_eq_left_of_incomp_top {x : L} (hx : x ∈ incompSet e) : uFe e S F x ⊤ = x :=
  of_dual (dualOp_uFe e S F) (uRe_eq_left_of_incomp_bot (mem_incompSet_toDual_iff.mpr hx))
lemma u4_ne_uFe_of_incomp_top {x : L} (hx : x ∈ incompSet e) : u4 e S F x ⊤ ≠ uFe e S F x ⊤ :=
  ne_of_eqs (u4_eq_top_of_incomp_top hx) (uFe_eq_left_of_incomp_top hx) (nt_inc hx).symm
lemma u4_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u4 e S F ⊥ ⊤ = ⊤ :=
  of_dual (dualOp_u4 e S F) (u3_top_bot (td_ne0 he1) (td_ne1 he0))
lemma uFe_bot_top (he0 : e ≠ ⊥) : uFe e S F ⊥ ⊤ = ⊥ :=
  of_dual (dualOp_uFe e S F) (uRe_top_bot (td_ne1 he0))
lemma u4_ne_uFe_bot_top (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u4 e S F ⊥ ⊤ ≠ uFe e S F ⊥ ⊤ :=
  ne_of_eqs (u4_bot_top he0 he1) (uFe_bot_top he0) (bot_ne_top_of he0).symm
lemma u4_eq_top_of_top_incomp {y : L} (hy : y ∈ incompSet e) : u4 e S F ⊤ y = ⊤ :=
  of_dual (dualOp_u4 e S F) (u3_eq_bot_of_bot_incomp (mem_incompSet_toDual_iff.mpr hy))
lemma uFe_eq_right_of_top_incomp {y : L} (hy : y ∈ incompSet e) : uFe e S F ⊤ y = y :=
  of_dual (dualOp_uFe e S F) (uRe_eq_right_of_bot_incomp (mem_incompSet_toDual_iff.mpr hy))
lemma u4_ne_uFe_of_top_incomp {y : L} (hy : y ∈ incompSet e) : u4 e S F ⊤ y ≠ uFe e S F ⊤ y :=
  ne_of_eqs (u4_eq_top_of_top_incomp hy) (uFe_eq_right_of_top_incomp hy) (nt_inc hy).symm
lemma u4_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u4 e S F ⊤ ⊥ = ⊤ :=
  of_dual (dualOp_u4 e S F) (u3_bot_top (td_ne0 he1) (td_ne1 he0))
lemma uFe_top_bot (he0 : e ≠ ⊥) : uFe e S F ⊤ ⊥ = ⊥ :=
  of_dual (dualOp_uFe e S F) (uRe_bot_top (td_ne1 he0))
lemma u4_ne_uFe_top_bot (he0 : e ≠ ⊥) (he1 : e ≠ ⊤) : u4 e S F ⊤ ⊥ ≠ uFe e S F ⊤ ⊥ :=
  ne_of_eqs (u4_top_bot he0 he1) (uFe_top_bot he0) (bot_ne_top_of he0).symm
end RemarkRe34
end Papers.arxiv_2208_06254
