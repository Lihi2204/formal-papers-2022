module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Yu Xiu and Yu-Xiu Jiang, "New
   structures for uninorms on bounded lattices", arXiv:2208.06254 (2022-08-07),
   https://arxiv.org/abs/2208.06254. Original paper copyright (c) 2022 Zhen-Yu Xiu and
   Yu-Xiu Jiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06254.IteratedUninorms

/-!
# Join/Meet Iterated Corollaries and Non-Vacuity Witnesses (Section 5)

Formalization of Corollary `co3.01(i)–(ii)` and the unlabelled $i = 2$ specialization corollary
(`main.tex:2109-2113`) of Zhen-Yu Xiu and Yu-Xiu Jiang, *New structures for uninorms on bounded
lattices* (`arXiv:2208.06254v1`, `main.tex`), together with an
8-element bounded lattice `LIter` witnessing simultaneous nonemptiness of all six partition
regions for $n = 3$.

## Main declarations

- `extendUninormSupStep`, `iterUninormSup`, `iterUninormSup_eq_iterUninormS`,
  `isUninorm_iterUninormSup`: **Corollary `co3.01(i)`**.
- `extendUninormInfStep`, `iterUninormInf`, `iterUninormInf_eq_iterUninormT`,
  `isUninorm_iterUninormInf`: **Corollary `co3.01(ii)`**.
- `iterUninormSup_two_eq_uTe`, `iterUninormInf_two_eq_uSe`: **Unlabelled Corollary**
  (`main.tex:2109-2113`).
- `LIter`, `lIterAsc`, `lIterDesc`, `lIter_all_regions_nonempty`,
  `witness_iterUninormS_LIter`, `witness_iterUninormT_LIter`,
  `witness_iterUninormSup_LIter`, `witness_iterUninormInf_LIter`: positive witnesses.
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section JoinAndMeetCorollaries

variable {L : Type*} [Lattice L]

/-- Single-step join specialization $U_{k+1}^\vee : [0, c]^2 \to [0, c]$ from
Corollary `co3.01(i)`. -/
noncomputable def extendUninormSupStep (e b c : L) (_heb : e ≤ b) (hbc : b ≤ c)
    (U : Set.Iic b → Set.Iic b → Set.Iic b) (x y : Set.Iic c) : Set.Iic c := by
  classical exact
    if h1 : x.1 ≤ b ∧ y.1 ≤ b then
      let u := U ⟨x.1, Set.mem_Iic.mpr h1.1⟩ ⟨y.1, Set.mem_Iic.mpr h1.2⟩
      ⟨u.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp u.2).trans hbc)⟩
    else if (b < x.1 ∧ b < y.1) ∨
        (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
        (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e) then
      x ⊔ y
    else if x.1 ∈ incompBothInIic e b c ∧ y.1 ≤ e then
      x
    else if x.1 ≤ e ∧ y.1 ∈ incompBothInIic e b c then
      y
    else
      ⟨x.1 ⊔ y.1 ⊔ b,
        Set.mem_Iic.mpr (sup_le (sup_le (Set.mem_Iic.mp x.2) (Set.mem_Iic.mp y.2)) hbc)⟩

private lemma extendUninormSupStep_eq_extendUninormStep {e b c : L} (heb : e ≤ b) (hbc : b ≤ c)
    (U : Set.Iic b → Set.Iic b → Set.Iic b) (x y : Set.Iic c) :
    extendUninormSupStep e b c heb hbc U x y =
      extendUninormStep e b c heb hbc U (fun u v ↦ u ⊔ v) x y := by
  classical
  ext; rw [extendUninormStep_apply]; dsimp only [extendUninormSupStep]
  by_cases h1 : x.1 ≤ b ∧ y.1 ≤ b
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : b < x.1 ∧ b < y.1
    · rw [ite_eq_left (Or.inl h2), dite_eq_left h2]; rfl
    · rw [dite_eq_right h2]
      by_cases h3 : (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
          (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e)
      · rw [ite_eq_left (Or.inr h3), ite_eq_left h3]
      · have h23 : ¬ ((b < x.1 ∧ b < y.1) ∨
            (x.1 ≤ e ∧ y.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c) ∨
            (x.1 ∈ incompAboveInIic e b c ∪ Set.Ioc b c ∧ y.1 ≤ e)) :=
          fun h ↦ h.elim h2 h3
        rw [ite_eq_right h23, ite_eq_right h3]
        by_cases h4 : x.1 ∈ incompBothInIic e b c ∧ y.1 ≤ e
        · rw [ite_eq_left h4, ite_eq_left h4]
        · rw [ite_eq_right h4, ite_eq_right h4]
          by_cases h5 : x.1 ≤ e ∧ y.1 ∈ incompBothInIic e b c
          · rw [ite_eq_left h5, ite_eq_left h5]
          · rw [ite_eq_right h5, ite_eq_right h5]
            change x.1 ⊔ y.1 ⊔ b = (x.1 ⊔ b) ⊔ (y.1 ⊔ b); ac_rfl

/-- Iterated uninorm $U_i^\vee : [0, a_i]^2 \to [0, a_i]$ from Corollary `co3.01(i)` taking
$S_k = S_\vee$ on $[a_{k-1}, a_k]$. -/
noncomputable def iterUninormSup {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩)) :
    (i : ℕ) → (hi1 : 1 ≤ i) → (hin : i ≤ n) →
      Set.Iic (a ⟨i, by omega⟩) → Set.Iic (a ⟨i, by omega⟩) → Set.Iic (a ⟨i, by omega⟩)
  | 0, hi1, _ => absurd hi1 (by omega)
  | 1, _, _ => Te
  | k + 2, _, hin =>
    extendUninormSupStep (a ⟨1, by omega⟩) (a ⟨k + 1, by omega⟩) (a ⟨k + 2, by omega⟩)
      (ha (Fin.mk_le_mk.mpr (by omega))) (ha (Fin.mk_le_mk.mpr (by omega)))
      (iterUninormSup hn a ha Te (k + 1) (by omega) (by omega))

/-- `iterUninormSup` coincides pointwise with `iterUninormS` instantiated with
$S_k = (\cdot \sqcup \cdot)$. -/
theorem iterUninormSup_eq_iterUninormS {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩)) :
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) (x y : Set.Iic (a ⟨i, by omega⟩)),
      iterUninormSup hn a ha Te i hi1 hin x y =
        iterUninormS hn a ha Te (fun _ _ _ u v ↦ u ⊔ v) i hi1 hin x y
  | 0, hi1, _, _, _ => absurd hi1 (by omega)
  | 1, _, _, _, _ => by rw [iterUninormSup, iterUninormS_one]
  | k + 2, _, hin, x, y => by
    rw [iterUninormSup, iterUninormS_succ, extendUninormSupStep_eq_extendUninormStep]
    congr 1; ext u v
    exact congrArg Subtype.val
      (iterUninormSup_eq_iterUninormS hn a ha Te (k + 1) (by omega) (by omega) u v)

/-- **Corollary `co3.01(i)`**: Taking $S_i = S_\vee$ on $[a_{i-1}, a_i]$ in Theorem `th3.0(i)`
yields a uninorm $U_i^\vee$ on $[0, a_i]$ with neutral element $a_1$. -/
theorem isUninorm_iterUninormSup {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → L) (ha : Monotone a)
    {Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩)}
    (hTe : IsLatticeTNorm Te)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    IsUninorm ⟨a ⟨1, by omega⟩, ha (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormSup hn a ha Te i hi1 hin) := by
  have heq : iterUninormSup hn a ha Te i hi1 hin =
      iterUninormS hn a ha Te (fun _ _ _ u v ↦ u ⊔ v) i hi1 hin := by
    ext x y; exact congrArg Subtype.val (iterUninormSup_eq_iterUninormS hn a ha Te i hi1 hin x y)
  rw [heq]; exact isUninorm_iterUninormS_of_monotone hn a ha hTe
    (fun k hk2 hkn ↦ by
      let : Fact (a ⟨k - 1, by omega⟩ ≤ a ⟨k, by omega⟩) :=
        ⟨ha (Fin.mk_le_mk.mpr (by omega))⟩
      exact sup_isLatticeTConorm)
    i hi1 hin

/-- Single-step meet specialization $U_{k+1}^\wedge : [c', 1]^2 \to [c', 1]$ from
Corollary `co3.01(ii)`. -/
noncomputable def extendUninormInfStep (e b' c' : L) (hc'b' : c' ≤ b') (_hb'e : b' ≤ e)
    (U : Set.Ici b' → Set.Ici b' → Set.Ici b') (x y : Set.Ici c') : Set.Ici c' := by
  classical exact
    if h1 : b' ≤ x.1 ∧ b' ≤ y.1 then
      let u := U ⟨x.1, Set.mem_Ici.mpr h1.1⟩ ⟨y.1, Set.mem_Ici.mpr h1.2⟩
      ⟨u.1, Set.mem_Ici.mpr (hc'b'.trans (Set.mem_Ici.mp u.2))⟩
    else if (x.1 < b' ∧ y.1 < b') ∨
        (e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
        (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1) then
      x ⊓ y
    else if x.1 ∈ incompBothInIci e b' c' ∧ e ≤ y.1 then
      x
    else if e ≤ x.1 ∧ y.1 ∈ incompBothInIci e b' c' then
      y
    else
      ⟨x.1 ⊓ y.1 ⊓ b',
        Set.mem_Ici.mpr (le_inf (le_inf (Set.mem_Ici.mp x.2) (Set.mem_Ici.mp y.2)) hc'b')⟩

private lemma extendUninormInfStep_eq_extendUninormStepDual {e b' c' : L}
    (hc'b' : c' ≤ b') (hb'e : b' ≤ e)
    (U : Set.Ici b' → Set.Ici b' → Set.Ici b') (x y : Set.Ici c') :
    extendUninormInfStep e b' c' hc'b' hb'e U x y =
      extendUninormStepDual e b' c' hc'b' hb'e U (fun u v ↦ u ⊓ v) x y := by
  classical
  ext; rw [extendUninormStepDual_apply]; dsimp only [extendUninormInfStep]
  by_cases h1 : b' ≤ x.1 ∧ b' ≤ y.1
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : x.1 < b' ∧ y.1 < b'
    · rw [ite_eq_left (Or.inl h2), dite_eq_left h2]; rfl
    · rw [dite_eq_right h2]
      by_cases h3 : (e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
          (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1)
      · rw [ite_eq_left (Or.inr h3), ite_eq_left h3]
      · have h23 : ¬ ((x.1 < b' ∧ y.1 < b') ∨
            (e ≤ x.1 ∧ y.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b') ∨
            (x.1 ∈ incompBelowInIci e b' c' ∪ Set.Ico c' b' ∧ e ≤ y.1)) :=
          fun h ↦ h.elim h2 h3
        rw [ite_eq_right h23, ite_eq_right h3]
        by_cases h4 : x.1 ∈ incompBothInIci e b' c' ∧ e ≤ y.1
        · rw [ite_eq_left h4, ite_eq_left h4]
        · rw [ite_eq_right h4, ite_eq_right h4]
          by_cases h5 : e ≤ x.1 ∧ y.1 ∈ incompBothInIci e b' c'
          · rw [ite_eq_left h5, ite_eq_left h5]
          · rw [ite_eq_right h5, ite_eq_right h5]
            change x.1 ⊓ y.1 ⊓ b' = (x.1 ⊓ b') ⊓ (y.1 ⊓ b'); ac_rfl

/-- Iterated uninorm $U_i^\wedge : [b_i, 1]^2 \to [b_i, 1]$ from Corollary `co3.01(ii)` taking
$T_k = T_\wedge$ on $[b_k, b_{k-1}]$. -/
noncomputable def iterUninormInf {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩)) :
    (i : ℕ) → (hi1 : 1 ≤ i) → (hin : i ≤ n) →
      Set.Ici (b ⟨i, by omega⟩) → Set.Ici (b ⟨i, by omega⟩) → Set.Ici (b ⟨i, by omega⟩)
  | 0, hi1, _ => absurd hi1 (by omega)
  | 1, _, _ => Se
  | k + 2, _, hin =>
    extendUninormInfStep (b ⟨1, by omega⟩) (b ⟨k + 1, by omega⟩) (b ⟨k + 2, by omega⟩)
      (hb (Fin.mk_le_mk.mpr (by omega))) (hb (Fin.mk_le_mk.mpr (by omega)))
      (iterUninormInf hn b hb Se (k + 1) (by omega) (by omega))

/-- `iterUninormInf` coincides pointwise with `iterUninormT` instantiated with
$T_k = (\cdot \sqcap \cdot)$. -/
theorem iterUninormInf_eq_iterUninormT {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩)) :
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) (x y : Set.Ici (b ⟨i, by omega⟩)),
      iterUninormInf hn b hb Se i hi1 hin x y =
        iterUninormT hn b hb Se (fun _ _ _ u v ↦ u ⊓ v) i hi1 hin x y
  | 0, hi1, _, _, _ => absurd hi1 (by omega)
  | 1, _, _, _, _ => by rw [iterUninormInf, iterUninormT_one]
  | k + 2, _, hin, x, y => by
    rw [iterUninormInf, iterUninormT_succ, extendUninormInfStep_eq_extendUninormStepDual]
    congr 1; ext u v
    exact congrArg Subtype.val
      (iterUninormInf_eq_iterUninormT hn b hb Se (k + 1) (by omega) (by omega) u v)

/-- **Corollary `co3.01(ii)`**: Taking $T_i = T_\wedge$ on $[b_i, b_{i-1}]$ in Theorem `th3.0(ii)`
yields a uninorm $U_i^\wedge$ on $[b_i, 1]$ with neutral element $b_1$. -/
theorem isUninorm_iterUninormInf {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → L) (hb : Antitone b)
    {Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩)}
    (hSe : IsLatticeTConorm Se)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    IsUninorm ⟨b ⟨1, by omega⟩, hb (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormInf hn b hb Se i hi1 hin) := by
  have heq : iterUninormInf hn b hb Se i hi1 hin =
      iterUninormT hn b hb Se (fun _ _ _ u v ↦ u ⊓ v) i hi1 hin := by
    ext x y; exact congrArg Subtype.val (iterUninormInf_eq_iterUninormT hn b hb Se i hi1 hin x y)
  rw [heq]; exact isUninorm_iterUninormT_of_antitone hn b hb hSe
    (fun k hk2 hkn ↦ by
      let : Fact (b ⟨k, by omega⟩ ≤ b ⟨k - 1, by omega⟩) :=
        ⟨hb (Fin.mk_le_mk.mpr (by omega))⟩
      exact inf_isLatticeTNorm)
    i hi1 hin

/-- **Unlabelled Corollary (`main.tex:2109-2113`, part (i))**: Taking $i = 2$ ($n = 2$, $a_1 = e$,
$a_2 = 1$) in Corollary `co3.01(i)` yields $U_{(T, e)}$ from Theorem `th2.0`. -/
theorem iterUninormSup_two_eq_uTe [BoundedOrder L] {e : L} (a : Fin 3 → L) (ha : Monotone a)
    (ha0 : a 0 = ⊥) (ha1 : a 1 = e) (ha2 : a 2 = ⊤)
    (Te : Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩) → Set.Iic (a ⟨1, by omega⟩))
    (Te' : Set.Iic e → Set.Iic e → Set.Iic e)
    (hTe_eq : ∀ u v : Set.Iic e,
      (Te' u v).1 = (Te ⟨u.1, Set.mem_Iic.mpr (le_of_le_of_eq u.2 ha1.symm)⟩
        ⟨v.1, Set.mem_Iic.mpr (le_of_le_of_eq v.2 ha1.symm)⟩).1)
    (x y : L) :
    (iterUninormSup (n := 2) (by decide) a ha Te 2 (by omega) le_rfl
      ⟨x, Set.mem_Iic.mpr (le_of_le_of_eq le_top ha2.symm)⟩
      ⟨y, Set.mem_Iic.mpr (le_of_le_of_eq le_top ha2.symm)⟩).1 =
        uTe e Te' x y := by
  classical
  rw [iterUninormSup_eq_iterUninormS,
    iterUninormS_two_eq_uDisj a ha ha0 ha1 ha2 Te (fun _ _ _ u v ↦ u ⊔ v)
      Te' (fun u v ↦ u ⊔ v) hTe_eq (fun _ _ ↦ rfl) x y,
    uDisj_apply, uTe_apply]
  by_cases h1 : x ≤ e ∧ y ≤ e
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : e < x ∧ e < y
    · have h2a : ¬ (x ∈ incompSet e ∧ y ≤ e) := fun ⟨hx, _⟩ ↦ hx.2 h2.1.le
      have h2b : ¬ (x ≤ e ∧ y ∈ incompSet e) := fun ⟨_, hy⟩ ↦ hy.2 h2.2.le
      rw [dite_eq_left h2, ite_eq_right h2a, ite_eq_right h2b]
      exact (sup_eq_left.mpr (le_sup_of_le_left h2.1.le)).symm
    · rw [dite_eq_right h2]
      by_cases h3 : (x ∈ incompSet e ∨ e < x) ∧ y ≤ e
      · rw [ite_eq_left h3]
        rcases h3 with ⟨hx | hx, hye⟩
        · rw [ite_eq_left ⟨hx, hye⟩]
        · have h3a : ¬ (x ∈ incompSet e ∧ y ≤ e) := fun ⟨hx', _⟩ ↦ hx'.2 hx.le
          have h3b : ¬ (x ≤ e ∧ y ∈ incompSet e) := fun ⟨hxe, _⟩ ↦ not_le_of_gt hx hxe
          rw [ite_eq_right h3a, ite_eq_right h3b]
          exact le_antisymm (le_sup_of_le_left le_sup_left)
            (sup_le (sup_le le_rfl (hye.trans hx.le)) hx.le)
      · rw [ite_eq_right h3]
        by_cases h4 : x ≤ e ∧ (y ∈ incompSet e ∨ e < y)
        · rw [ite_eq_left h4]
          rcases h4 with ⟨hxe, hy | hy⟩
          · have h4a : ¬ (x ∈ incompSet e ∧ y ≤ e) := fun ⟨_, hye⟩ ↦ hy.1 hye
            rw [ite_eq_right h4a, ite_eq_left ⟨hxe, hy⟩]
          · have h4a : ¬ (x ∈ incompSet e ∧ y ≤ e) := fun ⟨_, hye⟩ ↦ not_le_of_gt hy hye
            have h4b : ¬ (x ≤ e ∧ y ∈ incompSet e) := fun ⟨_, hy'⟩ ↦ hy'.2 hy.le
            rw [ite_eq_right h4a, ite_eq_right h4b]
            exact le_antisymm (le_sup_of_le_left le_sup_right)
              (sup_le (sup_le (hxe.trans hy.le) le_rfl) hy.le)
        · have h4a : ¬ (x ∈ incompSet e ∧ y ≤ e) := fun ⟨hx, hye⟩ ↦ h3 ⟨Or.inl hx, hye⟩
          have h4b : ¬ (x ≤ e ∧ y ∈ incompSet e) := fun ⟨hxe, hy⟩ ↦ h4 ⟨hxe, Or.inl hy⟩
          rw [ite_eq_right h4, ite_eq_right h4a, ite_eq_right h4b]
          change (x ⊔ e) ⊔ (y ⊔ e) = x ⊔ y ⊔ e; ac_rfl

/-- **Unlabelled Corollary (`main.tex:2109-2113`, part (ii))**: Taking $i = 2$ ($n = 2$, $b_1 = e$,
$b_2 = 0$) in Corollary `co3.01(ii)` yields $U_{(S, e)}$ from Theorem `th2.0`. -/
theorem iterUninormInf_two_eq_uSe [BoundedOrder L] {e : L} (b : Fin 3 → L) (hb : Antitone b)
    (hb0 : b 0 = ⊤) (hb1 : b 1 = e) (hb2 : b 2 = ⊥)
    (Se : Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩) → Set.Ici (b ⟨1, by omega⟩))
    (Se' : Set.Ici e → Set.Ici e → Set.Ici e)
    (hSe_eq : ∀ u v : Set.Ici e,
      (Se' u v).1 = (Se ⟨u.1, Set.mem_Ici.mpr (le_of_eq_of_le hb1 u.2)⟩
        ⟨v.1, Set.mem_Ici.mpr (le_of_eq_of_le hb1 v.2)⟩).1)
    (x y : L) :
    (iterUninormInf (n := 2) (by decide) b hb Se 2 (by omega) le_rfl
      ⟨x, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩
      ⟨y, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩).1 =
        uSe e Se' x y := by
  classical
  have hInf := iterUninormInf_eq_iterUninormT (n := 2) (by decide) b hb Se 2 (by omega) le_rfl
    ⟨x, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩
    ⟨y, Set.mem_Ici.mpr (le_of_eq_of_le hb2 bot_le)⟩
  rw [hInf, iterUninormT_two_eq_uConj b hb hb0 hb1 hb2 Se (fun _ _ _ u v ↦ u ⊓ v)
    (fun u v ↦ u ⊓ v) Se' hSe_eq (fun _ _ ↦ rfl) x y, uConj_apply, uSe_apply]
  by_cases h1 : x < e ∧ y < e
  · have h1a : ¬ (e ≤ x ∧ e ≤ y) := fun ⟨hxe, _⟩ ↦ not_le_of_gt h1.1 hxe
    have h1b : ¬ (x ∈ incompSet e ∧ e ≤ y) := fun ⟨_, hye⟩ ↦ not_le_of_gt h1.2 hye
    have h1c : ¬ (e ≤ x ∧ y ∈ incompSet e) := fun ⟨hxe, _⟩ ↦ not_le_of_gt h1.1 hxe
    rw [dite_eq_left h1, dite_eq_right h1a, ite_eq_right h1b, ite_eq_right h1c]
    exact (inf_eq_left.mpr (inf_le_of_left_le h1.1.le)).symm
  · rw [dite_eq_right h1]
    by_cases h2 : e ≤ x ∧ e ≤ y
    · rw [dite_eq_left h2, dite_eq_left h2]
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases h3 : (x ∈ incompSet e ∨ x < e) ∧ e ≤ y
      · rw [ite_eq_left h3]
        rcases h3 with ⟨hx | hx, hye⟩
        · rw [ite_eq_left ⟨hx, hye⟩]
        · have h3a : ¬ (x ∈ incompSet e ∧ e ≤ y) := fun ⟨hx', _⟩ ↦ hx'.1 hx.le
          have h3b : ¬ (e ≤ x ∧ y ∈ incompSet e) := fun ⟨hxe, _⟩ ↦ not_le_of_gt hx hxe
          rw [ite_eq_right h3a, ite_eq_right h3b]
          exact le_antisymm (le_inf (le_inf le_rfl (hx.le.trans hye)) hx.le)
            (inf_le_of_left_le inf_le_left)
      · rw [ite_eq_right h3]
        by_cases h4 : e ≤ x ∧ (y ∈ incompSet e ∨ y < e)
        · rw [ite_eq_left h4]
          rcases h4 with ⟨hxe, hy | hy⟩
          · have h4a : ¬ (x ∈ incompSet e ∧ e ≤ y) := fun ⟨_, hye⟩ ↦ hy.2 hye
            rw [ite_eq_right h4a, ite_eq_left ⟨hxe, hy⟩]
          · have h4a : ¬ (x ∈ incompSet e ∧ e ≤ y) := fun ⟨_, hye⟩ ↦ not_le_of_gt hy hye
            have h4b : ¬ (e ≤ x ∧ y ∈ incompSet e) := fun ⟨_, hy'⟩ ↦ hy'.1 hy.le
            rw [ite_eq_right h4a, ite_eq_right h4b]
            exact le_antisymm (le_inf (le_inf (hy.le.trans hxe) le_rfl) hy.le)
              (inf_le_of_left_le inf_le_right)
        · have h4a : ¬ (x ∈ incompSet e ∧ e ≤ y) := fun ⟨hx, hye⟩ ↦ h3 ⟨Or.inl hx, hye⟩
          have h4b : ¬ (e ≤ x ∧ y ∈ incompSet e) := fun ⟨hxe, hy⟩ ↦ h4 ⟨hxe, Or.inl hy⟩
          rw [ite_eq_right h4, ite_eq_right h4a, ite_eq_right h4b]
          change (x ⊓ e) ⊓ (y ⊓ e) = x ⊓ y ⊓ e; ac_rfl

end JoinAndMeetCorollaries

section PositiveWitness

/-- The 8-element bounded lattice `{bot, a, e, b, c, d, f, top}` with `bot < a < e < b < top`,
`a < c < b` (`c ∈ I_e^b`), `e < d < top` (`d ∈ I_b^e`), and `a < f < top` (`f ∈ I_{e, b}`). -/
inductive LIter : Type
  | bot | a | e | b | c | d | f | top
  deriving DecidableEq

/-- Order decision table for `LIter`. -/
@[expose] def LIter.leBool : LIter → LIter → Bool
  | .bot, _ | _, .top => true
  | .a, .a | .a, .e | .a, .b | .a, .c | .a, .d | .a, .f => true
  | .e, .e | .e, .b | .e, .d | .c, .c | .c, .b | .b, .b | .d, .d | .f, .f => true
  | _, _ => false

/-- Join table for `LIter`. -/
@[expose] def LIter.supFun : LIter → LIter → LIter
  | .top, _ | _, .top => .top
  | .bot, y | y, .bot => y
  | .a, y | y, .a => y
  | .e, .e => .e | .c, .c => .c | .f, .f => .f
  | .e, .b | .b, .e | .e, .c | .c, .e | .c, .b | .b, .c | .b, .b => .b
  | .e, .d | .d, .e | .d, .d => .d
  | _, _ => .top

/-- Meet table for `LIter`. -/
@[expose] def LIter.infFun : LIter → LIter → LIter
  | .bot, _ | _, .bot => .bot
  | .top, y | y, .top => y
  | .b, .b => .b | .d, .d => .d | .f, .f => .f
  | .b, .c | .c, .b | .c, .c => .c
  | .e, .e | .e, .b | .b, .e | .e, .d | .d, .e | .b, .d | .d, .b => .e
  | _, _ => .a

instance instLatticeLIter : Lattice LIter where
  le x y := x.leBool y = true; lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  sup := LIter.supFun; inf := LIter.infFun
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instDecidableLELIter : DecidableRel (· ≤ · : LIter → LIter → Prop) := fun x y ↦
  inferInstanceAs (Decidable (x.leBool y = true))

instance instDecidableLTLIter : DecidableRel (· < · : LIter → LIter → Prop) := fun x y ↦
  inferInstanceAs (Decidable (x.leBool y = true ∧ ¬ y.leBool x = true))

instance instBoundedOrderLIter : BoundedOrder LIter where
  top := .top; bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- Ascending 4-element chain `bot < e < b < top` in `LIter`. -/
@[expose] def lIterAsc : Fin 4 → LIter | 0 => .bot | 1 => .e | 2 => .b | 3 => .top

/-- Descending 4-element chain `top ≥ b ≥ e ≥ bot` in `LIter`. -/
@[expose] def lIterDesc : Fin 4 → LIter | 0 => .top | 1 => .b | 2 => .e | 3 => .bot

/-- `lIterAsc` is strictly increasing. -/
lemma lIterAsc_strictMono : StrictMono lIterAsc := fun i j hij ↦ by
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | j, hj⟩
  all_goals simp only [Fin.mk_lt_mk, lIterAsc] at hij ⊢
  all_goals first | omega | decide

/-- `lIterDesc` is antitone. -/
lemma lIterDesc_antitone : Antitone lIterDesc := fun i j hij ↦ by
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | j, hj⟩
  all_goals simp only [Fin.mk_le_mk, lIterDesc] at hij ⊢
  all_goals first | omega | decide

/-- Non-degeneracy witness for `LIter` along `bot < e < b < top`: every region
`[0, e]`, `I_e^b`, `]e, b]`, `I_b^e`, `I_{e, b}`, and `]b, 1]` is simultaneously nonempty. -/
theorem lIter_all_regions_nonempty :
    StrictMono lIterAsc ∧ (Set.Ioo (⊥ : LIter) .e).Nonempty ∧
      (incompInIic LIter.e .b).Nonempty ∧ (Set.Ioc LIter.e .b).Nonempty ∧
      (incompAboveInIic LIter.e .b .top).Nonempty ∧
      (incompBothInIic LIter.e .b .top).Nonempty ∧ (Set.Ioc LIter.b .top).Nonempty :=
  ⟨lIterAsc_strictMono, ⟨.a, Set.mem_Ioo.mpr (by decide)⟩,
    ⟨.c, mem_incompInIic_iff.mpr ⟨by decide, mem_incompSet_iff.mpr (by decide)⟩⟩,
    ⟨.b, Set.mem_Ioc.mpr (by decide)⟩,
    ⟨.d, mem_incompAboveInIic_iff.mpr ⟨by decide, mem_incompSet_iff.mpr (by decide), by decide⟩⟩,
    ⟨.f, mem_incompBothInIic_iff.mpr ⟨by decide, mem_incompSet_iff.mpr (by decide),
      mem_incompSet_iff.mpr (by decide)⟩⟩, ⟨.top, Set.mem_Ioc.mpr (by decide)⟩⟩

/-- Positive witness for `isUninorm_iterUninormS` (`th3.0(i)`) at $n = 3, i = 3$. -/
theorem witness_iterUninormS_LIter :
    IsUninorm ⟨lIterAsc ⟨1, by omega⟩, lIterAsc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormS (by omega) lIterAsc lIterAsc_strictMono.monotone
        (fun u v ↦ u ⊓ v) (fun _ _ _ u v ↦ u ⊔ v) 3 (by omega) le_rfl) :=
  isUninorm_iterUninormS (by omega) lIterAsc rfl rfl lIterAsc_strictMono inf_isLatticeTNorm
    (fun k _ _ ↦ let : Fact (lIterAsc ⟨k - 1, by omega⟩ ≤ lIterAsc ⟨k, by omega⟩) :=
      ⟨lIterAsc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))⟩; sup_isLatticeTConorm)
    3 (by omega) le_rfl

/-- Positive witness for `isUninorm_iterUninormT` (`th3.0(ii)`) at $n = 3, i = 3$. -/
theorem witness_iterUninormT_LIter :
    IsUninorm ⟨lIterDesc ⟨1, by omega⟩, lIterDesc_antitone (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormT (by omega) lIterDesc lIterDesc_antitone
        (fun u v ↦ u ⊔ v) (fun _ _ _ u v ↦ u ⊓ v) 3 (by omega) le_rfl) :=
  isUninorm_iterUninormT (by omega) lIterDesc rfl rfl lIterDesc_antitone sup_isLatticeTConorm
    (fun k _ _ ↦ let : Fact (lIterDesc ⟨k, by omega⟩ ≤ lIterDesc ⟨k - 1, by omega⟩) :=
      ⟨lIterDesc_antitone (Fin.mk_le_mk.mpr (by omega))⟩; inf_isLatticeTNorm)
    3 (by omega) le_rfl

/-- Positive witness for `isUninorm_iterUninormSup` (`co3.01(i)`) at $n = 3, i = 3$. -/
theorem witness_iterUninormSup_LIter :
    IsUninorm ⟨lIterAsc ⟨1, by omega⟩, lIterAsc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormSup (by omega) lIterAsc lIterAsc_strictMono.monotone
        (fun u v ↦ u ⊓ v) 3 (by omega) le_rfl) :=
  isUninorm_iterUninormSup (by omega) lIterAsc lIterAsc_strictMono.monotone
    inf_isLatticeTNorm 3 (by omega) le_rfl

/-- Positive witness for `isUninorm_iterUninormInf` (`co3.01(ii)`) at $n = 3, i = 3$. -/
theorem witness_iterUninormInf_LIter :
    IsUninorm ⟨lIterDesc ⟨1, by omega⟩, lIterDesc_antitone (Fin.mk_le_mk.mpr (by omega))⟩
      (iterUninormInf (by omega) lIterDesc lIterDesc_antitone
        (fun u v ↦ u ⊔ v) 3 (by omega) le_rfl) :=
  isUninorm_iterUninormInf (by omega) lIterDesc lIterDesc_antitone
    sup_isLatticeTConorm 3 (by omega) le_rfl

end PositiveWitness

end Papers.arxiv_2208_06254
