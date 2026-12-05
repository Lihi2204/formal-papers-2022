module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import «Papers».arxiv_2202_10180.MSOLowerBound.Encoding

/-!
# MSO Lower Bounds for Definability, Löwenheim–Skolem, and Hanf Numbers

This module formalizes the exponential-tower lower bounds from Section 5 (`\label{mso}`) of
Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO*
(`arXiv:2202.10180v1`):

- Soundness of decoding level-$j$ brace pairs into `HFSet (j + 1)`, yielding
  $\mathrm{tower}(i) \le |w|$ for every model of $V_{i+1}(x_1, x_2)$
  (`ntower_le_len_of_univPair`).
- Shortlex-least model selection via `Word.wellFounded_lexLt`, showing $\psi_i$ defines a unique
  word `wStar i` with $\mathrm{tower}(i) \le |\mathrm{wStar}(i + 1)|$.
- **Theorem 4** (`mso_defNum_lower_bound`) and **Corollary 7**
  (`mso_lsNum_and_hanfNum_lower_bound`).

## Main declarations

- `Papers.«arxiv-2202.10180».ntower_le_len_of_univPair`
- `Papers.«arxiv-2202.10180».msoPsi_sat_iff`
- `Papers.«arxiv-2202.10180».wStar`
- `Papers.«arxiv-2202.10180».definesWordMSO_msoPsi`
- `Papers.«arxiv-2202.10180».ntower_le_len_wStar_succ`
- `Papers.«arxiv-2202.10180».mso_defNum_lower_bound` (Theorem 4)
- `Papers.«arxiv-2202.10180».mso_lsNum_and_hanfNum_lower_bound` (Corollary 7)

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 5 (`\label{mso}`), lines 489–517: shortlex-least formula $\psi_i$, Theorem 4, and
    Corollary 7.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Decoding Level-$j$ Brace Pairs and Exponential-Tower Length Lower Bound -/

private theorem setPair_right_unique {w : Word} :
    ∀ {k : ℕ} {L : Fin (k + 1) → Set (Fin w.len)} {x₁ x₂ x₂' : Fin w.len},
      IsSetPair w k L x₁ x₂ → IsSetPair w k L x₁ x₂' → x₂ = x₂'
  | 0, _, x₁, x₂, x₂', h1, h2 => by
    have h1' := (isSetPair_zero _ _ _ _).mp h1
    have h2' := (isSetPair_zero _ _ _ _).mp h2
    rcases lt_trichotomy x₂ x₂' with hlt | rfl | hgt
    · exact absurd ⟨h1'.1, hlt⟩ (h2'.2.1 x₂)
    · rfl
    · exact absurd ⟨h2'.1, hgt⟩ (h1'.2.1 x₂')
  | k + 1, _, _, x₂, x₂', h1, h2 => by
    have h1' := (isSetPair_succ _ _ _ _ _).mp h1
    have h2' := (isSetPair_succ _ _ _ _ _).mp h2
    rcases lt_trichotomy x₂ x₂' with hlt | rfl | hgt
    · exact absurd h1'.2.2.2.2.1 (h2'.2.2.2.2.2 x₂ h1'.1 hlt)
    · rfl
    · exact absurd h2'.2.2.2.2.1 (h1'.2.2.2.2.2 x₂' h2'.1 hgt)

private theorem setPair_left_unique {w : Word} :
    ∀ {k : ℕ} {L : Fin (k + 1) → Set (Fin w.len)} {x₁ x₁' x₂ : Fin w.len},
      IsSetPair w k L x₁ x₂ → IsSetPair w k L x₁' x₂ → x₁ = x₁'
  | 0, _, x₁, x₁', x₂, h1, h2 => by
    have h1' := (isSetPair_zero _ _ _ _).mp h1
    have h2' := (isSetPair_zero _ _ _ _).mp h2
    rcases lt_trichotomy x₁ x₁' with hlt | rfl | hgt
    · exact absurd ⟨hlt, h2'.1⟩ (h1'.2.1 x₁')
    · rfl
    · exact absurd ⟨hgt, h1'.1⟩ (h2'.2.1 x₁)
  | k + 1, _, x₁, x₁', x₂, h1, h2 => by
    have h1' := (isSetPair_succ _ _ _ _ _).mp h1
    have h2' := (isSetPair_succ _ _ _ _ _).mp h2
    rcases lt_trichotomy x₁ x₁' with hlt | rfl | hgt
    · exact absurd h2'.2.2.2.1 (h1'.2.2.2.2.2 x₁' hlt h2'.1)
    · rfl
    · exact absurd h1'.2.2.2.1 (h2'.2.2.2.2.2 x₁ hgt h1'.1)

private theorem even_len_of_isLevelPartition {w : Word} {i : ℕ}
    {L : Fin (i + 1) → Set (Fin w.len)} (hpart : IsLevelPartition w i L) :
    Even w.len := by
  obtain ⟨hp1, _, hp3, hp4⟩ := (isLevelPartition_def w i L).mp hpart
  have hsp_char : ∀ {k : ℕ} {Lk : Fin (k + 1) → Set (Fin w.len)} {x₁ x₂ : Fin w.len},
      IsSetPair w k Lk x₁ x₂ → w.charAt x₁ = .l ∧ w.charAt x₂ = .r := by
    intro k
    cases k with
    | zero =>
      intro Lk x₁ x₂ h
      have h' := (isSetPair_zero _ _ _ _).mp h
      exact ⟨h'.2.2.1, h'.2.2.2.1⟩
    | succ m =>
      intro Lk x₁ x₂ h
      have h' := (isSetPair_succ _ _ _ _ _).mp h
      exact ⟨h'.2.1, h'.2.2.1⟩
  let lvl : Fin w.len → Fin (i + 1) := fun x ↦ Classical.choose (hp1 x).1
  have hlvl : ∀ x : Fin w.len, x ∈ L (lvl x) := fun x ↦ Classical.choose_spec (hp1 x).1
  have hlvl_eq : ∀ (x : Fin w.len) (j : Fin (i + 1)), x ∈ L j → lvl x = j := by
    intro x j hxj
    by_contra hne
    exact (hp1 x).2 (lvl x) j hne ⟨hlvl x, hxj⟩
  let mate : Fin w.len → Fin w.len := fun x ↦
    if hl : w.charAt x = .l then
      Classical.choose (hp3 x (lvl x) hl (hlvl x))
    else
      have hr : w.charAt x = .r := by
        cases hc : w.charAt x
        · exact absurd hc hl
        · rfl
      Classical.choose (hp4 x (lvl x) hr (hlvl x))
  have hmate_ne : ∀ x : Fin w.len, mate x ≠ x := by
    intro x
    dsimp only [mate]
    split_ifs with hl
    · have hsp := Classical.choose_spec (hp3 x (lvl x) hl (hlvl x))
      have hlt := (isSetPair_lt_and_mem hsp).1
      exact ne_of_gt hlt
    · have hsp := Classical.choose_spec (hp4 x (lvl x) (by
        cases hc : w.charAt x
        · exact absurd hc hl
        · rfl) (hlvl x))
      have hlt := (isSetPair_lt_and_mem hsp).1
      exact ne_of_lt hlt
  have hmate_inv : ∀ x : Fin w.len, mate (mate x) = x := by
    intro x
    by_cases hl : w.charAt x = .l
    · have hex1 := hp3 x (lvl x) hl (hlvl x)
      have hm1 : mate x = Classical.choose hex1 := by simp only [mate, hl, ↓reduceDIte]
      have hsp : IsSetPair w (lvl x).val (restrictLevels L (lvl x)) x (mate x) := by
        rw [hm1]; exact Classical.choose_spec hex1
      have hy_r : w.charAt (mate x) = .r := (hsp_char hsp).2
      have hy_mem : mate x ∈ L (lvl x) := (isSetPair_lt_and_mem hsp).2.2
      have hly : lvl (mate x) = lvl x := hlvl_eq (mate x) (lvl x) hy_mem
      have hny_l : ¬ w.charAt (mate x) = .l := by rw [hy_r]; intro h; cases h
      have hex2 := hp4 (mate x) (lvl (mate x)) hy_r (hlvl (mate x))
      have hm2 : mate (mate x) = Classical.choose hex2 := by simp only [mate, hny_l, ↓reduceDIte]
      have hsp2 : IsSetPair w (lvl (mate x)).val (restrictLevels L (lvl (mate x)))
          (mate (mate x)) (mate x) := by
        rw [hm2]; exact Classical.choose_spec hex2
      rw [hly] at hsp2
      exact setPair_left_unique hsp2 hsp
    · have hr : w.charAt x = .r := by
        cases hc : w.charAt x
        · exact absurd hc hl
        · rfl
      have hex1 := hp4 x (lvl x) hr (hlvl x)
      have hm1 : mate x = Classical.choose hex1 := by simp only [mate, hl, ↓reduceDIte]
      have hsp : IsSetPair w (lvl x).val (restrictLevels L (lvl x)) (mate x) x := by
        rw [hm1]; exact Classical.choose_spec hex1
      have hy_l : w.charAt (mate x) = .l := (hsp_char hsp).1
      have hy_mem : mate x ∈ L (lvl x) := (isSetPair_lt_and_mem hsp).2.1
      have hly : lvl (mate x) = lvl x := hlvl_eq (mate x) (lvl x) hy_mem
      have hex2 := hp3 (mate x) (lvl (mate x)) hy_l (hlvl (mate x))
      have hm2 : mate (mate x) = Classical.choose hex2 := by simp only [mate, hy_l, ↓reduceDIte]
      have hsp2 : IsSetPair w (lvl (mate x)).val (restrictLevels L (lvl (mate x)))
          (mate x) (mate (mate x)) := by
        rw [hm2]; exact Classical.choose_spec hex2
      rw [hly] at hsp2
      exact setPair_right_unique hsp2 hsp
  have heven_finset : ∀ (n : ℕ) (s : Finset (Fin w.len)),
      s.card = n → (∀ x ∈ s, mate x ∈ s) → Even n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp only [Finset.card_empty] at hcard; subst hcard; exact Even.zero
      · have hmx : mate x ∈ s := hclosed x hx
        have hne : mate x ≠ x := hmate_ne x
        let s' : Finset (Fin w.len) := (s.erase x).erase (mate x)
        have hmx_erase : mate x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hmx⟩
        have hcard1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have hcard2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hmx_erase
        have hclosed' : ∀ y ∈ s', mate y ∈ s' := by
          intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hy2.2⟩⟩
          · intro hmy
            apply hy2.1
            have := congrArg mate hmy
            rw [hmate_inv, hmate_inv] at this
            exact this
          · intro hmy
            apply hy1.1
            have := congrArg mate hmy
            rw [hmate_inv] at this
            exact this
        have hlt : s'.card < n := by omega
        obtain ⟨k, hk⟩ := ih s'.card hlt s' rfl hclosed'
        refine ⟨k + 1, by omega⟩
  simpa using heven_finset (Finset.univ : Finset (Fin w.len)).card Finset.univ rfl
    (fun x _ ↦ Finset.mem_univ _)

private noncomputable def decodeSet (w : Word) :
    ∀ (k : ℕ), (Fin (k + 1) → Set (Fin w.len)) → Fin w.len → HFSet (k + 1)
  | 0, _, _ => ∅
  | k + 1, L, x₁ =>
    let := Classical.propDecidable
    if h : ∃ x₂, IsSetPair w (k + 1) L x₁ x₂ then
      let x₂ := Classical.choose h
      Finset.univ.filter fun a : HFSet (k + 1) ↦
        ∃ y₁ y₂ : Fin w.len,
          IsSetPair w k (fun m ↦ L m.castSucc) y₁ y₂ ∧
          x₁ < y₁ ∧ y₂ < x₂ ∧
          decodeSet w k (fun m ↦ L m.castSucc) y₁ = a
    else ∅

private theorem mem_decodeSet_iff {w : Word} {k : ℕ}
    {L : Fin (k + 1 + 1) → Set (Fin w.len)} {x₁ x₂ : Fin w.len}
    (hpair : IsSetPair w (k + 1) L x₁ x₂) (a : HFSet (k + 1)) :
    a ∈ decodeSet w (k + 1) L x₁ ↔
      ∃ y₁ y₂ : Fin w.len,
        IsSetPair w k (fun m ↦ L m.castSucc) y₁ y₂ ∧
        x₁ < y₁ ∧ y₂ < x₂ ∧
        decodeSet w k (fun m ↦ L m.castSucc) y₁ = a := by
  have hex : ∃ z, IsSetPair w (k + 1) L x₁ z := ⟨x₂, hpair⟩
  have hch : Classical.choose hex = x₂ :=
    setPair_right_unique (Classical.choose_spec hex) hpair
  simp only [decodeSet, hex, ↓reduceDIte, hch, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem decodeSet_eq_of_simPair {w : Word} :
    ∀ (k : ℕ) (L : Fin (k + 1) → Set (Fin w.len)) (x₁ x₂ y₁ y₂ : Fin w.len),
      IsSetPair w k L x₁ x₂ → IsSetPair w k L y₁ y₂ →
      SimPair w k L x₁ x₂ y₁ y₂ →
      decodeSet w k L x₁ = decodeSet w k L y₁
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, L, x₁, x₂, y₁, y₂, hx, hy, hsim => by
    have hsim' := (simPair_succ _ _ _ _ _ _ _).mp hsim
    ext a
    rw [mem_decodeSet_iff hx, mem_decodeSet_iff hy]
    constructor
    · rintro ⟨a₁, a₂, ha, ha1, ha2, rfl⟩
      obtain ⟨b₁, b₂, hb, hpq, _, hsub⟩ := hsim' a₁ a₂ ha
      obtain ⟨hb1, hb2⟩ := hpq ⟨ha1, ha2⟩
      exact ⟨b₁, b₂, hb, hb1, hb2,
        (decodeSet_eq_of_simPair k (fun m ↦ L m.castSucc) a₁ a₂ b₁ b₂ ha hb hsub).symm⟩
    · rintro ⟨a₁, a₂, ha, ha1, ha2, rfl⟩
      obtain ⟨b₁, b₂, hb, _, hqp, hsub⟩ := hsim' a₁ a₂ ha
      obtain ⟨hb1, hb2⟩ := hqp ⟨ha1, ha2⟩
      exact ⟨b₁, b₂, hb, hb1, hb2,
        (decodeSet_eq_of_simPair k (fun m ↦ L m.castSucc) a₁ a₂ b₁ b₂ ha hb hsub).symm⟩

private theorem decodeSet_eq_insert_of_addPair {w : Word} (k : ℕ)
    (L : Fin (k + 2) → Set (Fin w.len))
    (x₁ x₂ y₁ y₂ z₁ z₂ : Fin w.len)
    (hx : IsSetPair w (k + 1) L x₁ x₂)
    (hy : IsSetPair w (k + 1) L y₁ y₂)
    (hz : IsSetPair w k (fun m ↦ L m.castSucc) z₁ z₂)
    (hadd : AddPair w (k + 1) L x₁ x₂ y₁ y₂ z₁ z₂) :
    decodeSet w (k + 1) L x₁ =
      insert (decodeSet w k (fun m ↦ L m.castSucc) z₁) (decodeSet w (k + 1) L y₁) := by
  obtain ⟨hsub, c₁, c₂, hc, hc1, hc2, hsimcz, hrest⟩ := (addPair_succ _ _ _ _ _ _ _ _ _).mp hadd
  ext a
  rw [Finset.mem_insert, mem_decodeSet_iff hx, mem_decodeSet_iff hy]
  constructor
  · rintro ⟨d₁, d₂, hd, hd1, hd2, rfl⟩
    by_cases hdc : d₁ = c₁
    · left
      have hdc2 : d₂ = c₂ := setPair_right_unique (hdc ▸ hd) hc
      have hdeq : decodeSet w k (fun m ↦ L m.castSucc) d₁ =
          decodeSet w k (fun m ↦ L m.castSucc) c₁ := by rw [hdc]
      exact hdeq.trans (decodeSet_eq_of_simPair k _ c₁ c₂ z₁ z₂ hc hz hsimcz)
    · right
      obtain ⟨e₁, e₂, he, he1, he2, hsimed⟩ := hrest d₁ d₂ hd ⟨hd1, hd2⟩ hdc
      exact ⟨e₁, e₂, he, he1, he2, decodeSet_eq_of_simPair k _ e₁ e₂ d₁ d₂ he hd hsimed⟩
  · rintro (rfl | ⟨a₁, a₂, ha, ha1, ha2, rfl⟩)
    · exact ⟨c₁, c₂, hc, hc1, hc2, decodeSet_eq_of_simPair k _ c₁ c₂ z₁ z₂ hc hz hsimcz⟩
    · obtain ⟨b₁, b₂, hb, hb1, hb2, hsimab⟩ := hsub a₁ a₂ ha ⟨ha1, ha2⟩
      exact ⟨b₁, b₂, hb, hb1, hb2, (decodeSet_eq_of_simPair k _ a₁ a₂ b₁ b₂ ha hb hsimab).symm⟩

private theorem decodeSet_eq_univ_of_univPair {w : Word} :
    ∀ (k : ℕ) (L : Fin (k + 1) → Set (Fin w.len)) (x₁ x₂ : Fin w.len),
      UnivPair w k L x₁ x₂ →
      decodeSet w k L x₁ = Finset.univ
  | 0, _, _, _, _ => Finset.ext fun a ↦ a.elim
  | k + 1, L, x₁, x₂, huniv => by
    obtain ⟨hx, ⟨a₁, a₂, ha, ha1, ha2, _, hno⟩, ⟨b₁, b₂, hb, hb1, hb2, hclosed⟩⟩ :=
      (univPair_succ _ _ _ _ _).mp huniv
    have hemp_mem : (∅ : HFSet (k + 1)) ∈ decodeSet w (k + 1) L x₁ := by
      rw [mem_decodeSet_iff hx]
      refine ⟨a₁, a₂, ha, ha1, ha2, ?_⟩
      cases k with
      | zero => rfl
      | succ m =>
        ext u
        simp only [Finset.notMem_empty, iff_false]
        rw [mem_decodeSet_iff ha]
        rintro ⟨y₁, y₂, hy, hy1, hy2, _⟩
        have hylt := (isSetPair_lt_and_mem hy).1
        exact hno ⟨y₁, hy1, hylt.trans hy2⟩
    have huniv_b := decodeSet_eq_univ_of_univPair k (fun m ↦ L m.castSucc) b₁ b₂ hb
    ext s
    simp only [Finset.mem_univ, iff_true]
    induction s using Finset.induction_on with
    | empty => exact hemp_mem
    | @insert d c _ ihc =>
      rw [mem_decodeSet_iff hx] at ihc
      obtain ⟨c₁, c₂, hc, hc1, hc2, hceq⟩ := ihc
      have hd_univ : d ∈ decodeSet w k (fun m ↦ L m.castSucc) b₁ := by
        rw [huniv_b]; exact Finset.mem_univ d
      cases k with
      | zero => exact absurd hd_univ (Finset.notMem_empty d)
      | succ m =>
        have hb_set : IsSetPair w (m + 1) (fun r ↦ L r.castSucc) b₁ b₂ :=
          ((univPair_succ _ _ _ _ _).mp hb).1
        rw [mem_decodeSet_iff hb_set] at hd_univ
        obtain ⟨d₁, d₂, hd, hd1, hd2, hdeq⟩ := hd_univ
        obtain ⟨e₁, e₂, he, he1, he2, hadd⟩ := hclosed c₁ c₂ d₁ d₂ hc ⟨hc1, hc2⟩ hd ⟨hd1, hd2⟩
        rw [mem_decodeSet_iff hx]
        refine ⟨e₁, e₂, he, he1, he2, ?_⟩
        rw [decodeSet_eq_insert_of_addPair m (fun r ↦ L r.castSucc) e₁ e₂ c₁ c₂ d₁ d₂ he hc
          (by convert hd using 2) hadd, hdeq, hceq]

/-- Any word containing a witness to $V_{i+1}(x_1, x_2)$ has length at least $\mathrm{tower}(i)$
(Section 5). -/
theorem ntower_le_len_of_univPair {w : Word} {i : ℕ} {L : Fin (i + 2) → Set (Fin w.len)}
    {x₁ x₂ : Fin w.len} (huniv : UnivPair w (i + 1) L x₁ x₂) :
    ntower i ≤ w.len := by
  have heq := decodeSet_eq_univ_of_univPair (i + 1) L x₁ x₂ huniv
  have hx := ((univPair_succ _ _ _ _ _).mp huniv).1
  have hsurj : Function.Surjective (decodeSet w i (fun m ↦ L m.castSucc)) := by
    intro a
    have ha : a ∈ decodeSet w (i + 1) L x₁ := by rw [heq]; exact Finset.mem_univ a
    rw [mem_decodeSet_iff hx] at ha
    obtain ⟨y₁, _, _, _, _, rfl⟩ := ha
    exact ⟨y₁, rfl⟩
  have hcard := Fintype.card_le_of_surjective _ hsurj
  rw [card_hfSet i, Fintype.card_fin] at hcard
  exact hcard

/-! ### Shortlex-Least Model Selection and Definability of `wStar` -/

private def wordOfFn {n : ℕ} (hn : 0 < n) (f : Fin n → Letter) : Word where
  letters := List.ofFn f
  nonempty := by simp [hn.ne']

private theorem len_wordOfFn {n : ℕ} (hn : 0 < n) (f : Fin n → Letter) :
    (wordOfFn hn f).len = n := by
  simp [wordOfFn, Word.len]

private theorem charAt_wordOfFn {n : ℕ} (hn : 0 < n) (f : Fin n → Letter) (k : ℕ)
    (hk : k < (wordOfFn hn f).len) :
    (wordOfFn hn f).charAt ⟨k, hk⟩ = f ⟨k, (len_wordOfFn hn f) ▸ hk⟩ := by
  simp [wordOfFn, Word.charAt]

private theorem restrict_prefix_satisfiesPhi {u : Word} {i : ℕ}
    {L : Fin (i + 1) → Set (Fin u.len)}
    (hpart : IsLevelPartition u i L)
    {y' : Fin u.len}
    (huniv : UnivPair u i L ⟨0, u.len_pos⟩ y') :
    SatisfiesPhi i (wordOfFn (Nat.succ_pos y'.val)
      (fun p : Fin (y'.val + 1) ↦
        u.charAt ⟨p.val, by have := p.isLt; have := y'.isLt; omega⟩)) := by
  let g : Fin (y'.val + 1) → Letter :=
    fun p ↦ u.charAt ⟨p.val, by have := p.isLt; have := y'.isLt; omega⟩
  let u' : Word := wordOfFn (Nat.succ_pos y'.val) g
  have hu'_len : u'.len = y'.val + 1 := len_wordOfFn (Nat.succ_pos y'.val) g
  have hu'_char : ∀ (k : ℕ) (hk : k < u'.len),
      u'.charAt ⟨k, hk⟩ = g ⟨k, hu'_len ▸ hk⟩ := charAt_wordOfFn (Nat.succ_pos y'.val) g
  let L' : Fin (i + 1) → Set (Fin u'.len) := fun j ↦
    {p : Fin u'.len | (⟨p.val, by have := p.isLt; have := y'.isLt; omega⟩ : Fin u.len) ∈ L j}
  have hy'_set : IsSetPair u i L ⟨0, u.len_pos⟩ y' := by
    cases i with
    | zero => exact (univPair_zero _ _ _ _).mp huniv
    | succ m => exact ((univPair_succ _ _ _ _ _).mp huniv).1
  have hy'_last : y' ∈ L (Fin.last i) := (isSetPair_lt_and_mem hy'_set).2.2
  have hiso : SubwordIso u' u i L' L ⟨0, u.len_pos⟩ y'
      (by have := hu'_len; dsimp only; omega) := by
    refine ⟨fun p ↦ ?_, fun m p ↦ ?_, fun m q _ hq2 _ ↦ ?_⟩
    · have hc := hu'_char p.val p.isLt
      rw [hc]
      simp only [g]
      congr 1
      exact Fin.ext (Nat.zero_add p.val)
    · simp only [L', Set.mem_ofPred_eq]
      exact iff_of_eq (congrArg (· ∈ L m) (Fin.ext (Nat.zero_add p.val).symm))
    · exact ⟨⟨q.val, by have := hu'_len; omega⟩, by dsimp only; omega⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := (isLevelPartition_def u i L).mp hpart
  rw [satisfiesPhi_iff]
  refine ⟨L', (isLevelPartition_def u' i L').mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact ⟨(hp1 ⟨x.val, by have := x.isLt; have := y'.isLt; have := hu'_len; omega⟩).1,
      fun j k hjk ⟨hj, hk⟩ ↦
        (hp1 ⟨x.val, by have := x.isLt; have := y'.isLt; have := hu'_len; omega⟩).2
          j k hjk ⟨hj, hk⟩⟩
  · intro j p₁ p₂ hp z hz1 hz2
    have hp_u := (subwordIso_isSetPair hiso j.val j.isLt p₁ p₂).mp hp
    have hp1_eq : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + p₁.val,
        by have := y'.isLt; have := p₁.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
        ⟨p₁.val, by have := p₁.isLt; have := y'.isLt; have := hu'_len; omega⟩ :=
      Fin.ext (Nat.zero_add p₁.val)
    have hp2_eq : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + p₂.val,
        by have := y'.isLt; have := p₂.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
        ⟨p₂.val, by have := p₂.isLt; have := y'.isLt; have := hu'_len; omega⟩ :=
      Fin.ext (Nat.zero_add p₂.val)
    rw [hp1_eq, hp2_eq] at hp_u
    obtain ⟨k, hzk⟩ := hp2 j
      ⟨p₁.val, by have := p₁.isLt; have := y'.isLt; have := hu'_len; omega⟩
      ⟨p₂.val, by have := p₂.isLt; have := y'.isLt; have := hu'_len; omega⟩ hp_u
      ⟨z.val, by have := z.isLt; have := y'.isLt; have := hu'_len; omega⟩
      (by change p₁.val < z.val; exact hz1) (by change z.val < p₂.val; exact hz2)
    exact ⟨k, hzk⟩
  · intro p₁ j hchar hp1m
    have hp1_lt_u : p₁.val < u.len := by
      have := p₁.isLt; have := y'.isLt; have := hu'_len; omega
    have hchar_u : u.charAt ⟨p₁.val, hp1_lt_u⟩ = .l := by
      have h1 := hiso.1 p₁
      have hfin : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + p₁.val,
          by have := y'.isLt; have := p₁.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
          ⟨p₁.val, hp1_lt_u⟩ := Fin.ext (Nat.zero_add p₁.val)
      rw [hfin] at h1
      exact h1.trans hchar
    obtain ⟨q₂, hq₂⟩ := hp3 ⟨p₁.val, hp1_lt_u⟩ j hchar_u hp1m
    have hq₂_le : q₂.val ≤ y'.val := by
      by_cases hp0 : p₁.val = 0
      · have hp_eq0 : (⟨p₁.val, hp1_lt_u⟩ : Fin u.len) = ⟨0, u.len_pos⟩ := Fin.ext hp0
        have h0_mem : (⟨0, u.len_pos⟩ : Fin u.len) ∈ L j := hp_eq0 ▸ hp1m
        have hj_last : j = Fin.last i := by
          by_contra hne
          exact (hp1 ⟨0, u.len_pos⟩).2 j (Fin.last i) hne
            ⟨h0_mem, (isSetPair_lt_and_mem hy'_set).2.1⟩
        subst hj_last
        rw [hp_eq0] at hq₂
        have hq_eq_y := setPair_right_unique hq₂ hy'_set
        rw [hq_eq_y]
      · by_contra hgt
        push Not at hgt
        have hp_ne_y : p₁.val ≠ y'.val := by
          intro heq
          have hy_eq : (⟨p₁.val, hp1_lt_u⟩ : Fin u.len) = y' := Fin.ext heq
          have hy_r : u.charAt y' = .r := by
            cases i with
            | zero => exact ((isSetPair_zero _ _ _ _).mp hy'_set).2.2.2.1
            | succ m => exact ((isSetPair_succ _ _ _ _ _).mp hy'_set).2.2.1
          rw [hy_eq, hy_r] at hchar_u
          cases hchar_u
        have hp_lt_y : (⟨p₁.val, hp1_lt_u⟩ : Fin u.len) < y' := by
          change p₁.val < y'.val; have := p₁.isLt; have := hu'_len; omega
        obtain ⟨k, hpk⟩ := hp2 (Fin.last i) ⟨0, u.len_pos⟩ y' hy'_set
          ⟨p₁.val, hp1_lt_u⟩ (by change 0 < p₁.val; omega) hp_lt_y
        have hkj : (⟨k.val, Nat.lt_trans k.isLt (Fin.last i).isLt⟩ : Fin (i + 1)) = j := by
          by_contra hne
          exact (hp1 ⟨p₁.val, hp1_lt_u⟩).2 _ j hne ⟨hpk, hp1m⟩
        have hj_val : j.val = k.val := (congrArg Fin.val hkj).symm
        obtain ⟨m, hym⟩ := hp2 j ⟨p₁.val, hp1_lt_u⟩ q₂ hq₂ y' hp_lt_y hgt
        have hm_ne : (⟨m.val, Nat.lt_trans m.isLt j.isLt⟩ : Fin (i + 1)) ≠ Fin.last i := by
          intro heq
          have hval : m.val = i := congrArg Fin.val heq
          have hmlt := m.isLt
          have hklt := k.isLt
          simp only [Fin.val_last] at hklt
          omega
        exact (hp1 y').2 _ (Fin.last i) hm_ne ⟨hym, hy'_last⟩
    refine ⟨⟨q₂.val, by have := hu'_len; omega⟩,
      (subwordIso_isSetPair hiso j.val j.isLt p₁ ⟨q₂.val, by have := hu'_len; omega⟩).mpr ?_⟩
    have hq1_eq : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + p₁.val,
        by have := y'.isLt; have := p₁.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
        ⟨p₁.val, hp1_lt_u⟩ := Fin.ext (Nat.zero_add p₁.val)
    have hq2_eq : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + q₂.val,
        by have := y'.isLt; dsimp only; omega⟩ : Fin u.len) = q₂ := Fin.ext (Nat.zero_add q₂.val)
    rw [hq1_eq, hq2_eq]
    exact hq₂
  · intro p₁ j hchar hp1m
    have hp1_lt_u : p₁.val < u.len := by
      have := p₁.isLt; have := y'.isLt; have := hu'_len; omega
    have hchar_u : u.charAt ⟨p₁.val, hp1_lt_u⟩ = .r := by
      have h1 := hiso.1 p₁
      have hfin : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + p₁.val,
          by have := y'.isLt; have := p₁.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
          ⟨p₁.val, hp1_lt_u⟩ := Fin.ext (Nat.zero_add p₁.val)
      rw [hfin] at h1
      exact h1.trans hchar
    obtain ⟨q₂, hq₂⟩ := hp4 ⟨p₁.val, hp1_lt_u⟩ j hchar_u hp1m
    have hq2_lt := (isSetPair_lt_and_mem hq₂).1
    change q₂.val < p₁.val at hq2_lt
    refine ⟨⟨q₂.val, by have := p₁.isLt; omega⟩,
      (subwordIso_isSetPair hiso j.val j.isLt ⟨q₂.val, by have := p₁.isLt; omega⟩ p₁).mpr ?_⟩
    have hq1_eq : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + q₂.val,
        by have := y'.isLt; have := p₁.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
        q₂ := Fin.ext (Nat.zero_add q₂.val)
    have hq2_eq : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + p₁.val,
        by have := y'.isLt; have := p₁.isLt; have := hu'_len; dsimp only; omega⟩ : Fin u.len) =
        ⟨p₁.val, hp1_lt_u⟩ := Fin.ext (Nat.zero_add p₁.val)
    rw [hq1_eq, hq2_eq]
    exact hq₂
  · have hub := (subwordIso_univPair hiso i (Nat.lt_succ_self i)
      ⟨0, u'.len_pos⟩ ⟨u'.len - 1, Nat.sub_lt u'.len_pos Nat.zero_lt_one⟩).mpr
      (by
        have hx1 : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val + (⟨0, u'.len_pos⟩ : Fin u'.len).val,
            by have := y'.isLt; have := u'.len_pos; have := hu'_len; dsimp only; omega⟩ :
            Fin u.len) = ⟨0, u.len_pos⟩ :=
          Fin.ext rfl
        have hx2 : (⟨(⟨0, u.len_pos⟩ : Fin u.len).val +
              (⟨u'.len - 1, Nat.sub_lt u'.len_pos Nat.zero_lt_one⟩ : Fin u'.len).val,
            by have := y'.isLt; have := u'.len_pos; have := hu'_len; dsimp only; omega⟩ :
            Fin u.len) = y' := by
          ext; have := hu'_len; dsimp only; omega
        rw [hx1, hx2]
        exact huniv)
    exact hub

/-- $\psi_i$ holds in $w$ iff $w$ satisfies $\phi_i$ and no word $u <_{\mathrm{shortlex}} w$
satisfies $\phi_i$ (Section 5, lines 493–496). -/
theorem msoPsi_sat_iff (i : ℕ) (w : Word) :
    (msoPsi i).Sat w ↔ SatisfiesPhi i w ∧ ∀ u : Word, Word.LexLt u w → ¬ SatisfiesPhi i u := by
  rw [msoPsi_eval i w]
  constructor
  · rintro ⟨x, y, hbounds, ⟨L, hpart, huniv⟩, hmin⟩
    have hx0 : x = ⟨0, w.len_pos⟩ := by
      have h := (hbounds ⟨0, w.len_pos⟩).1
      change x.val ≤ 0 at h
      ext; change x.val = 0; omega
    have hy_last : y = ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩ := by
      have h := (hbounds ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩).2
      change w.len - 1 ≤ y.val at h
      ext; change y.val = w.len - 1; have := y.isLt; omega
    subst hx0 hy_last
    have hw_even : Even w.len := even_len_of_isLevelPartition hpart
    refine ⟨(satisfiesPhi_iff i w).mpr ⟨L, hpart, huniv⟩, fun u hlex hu ↦ ?_⟩
    obtain ⟨Lu, hpart_u, huniv_u⟩ := (satisfiesPhi_iff i u).mp hu
    rcases hlex with hlen_lt | ⟨hlen_eq, z, hagree, huz, hwz⟩
    · have hu_even : Even u.len := even_len_of_isLevelPartition hpart_u
      let P₁ : Set (Fin w.len) := {p : Fin w.len |
        if hp : p.val < u.len then u.charAt ⟨p.val, hp⟩ = .l else (p.val - u.len) % 2 = 0}
      let P₂ : Set (Fin w.len) := {p : Fin w.len |
        if hp : p.val < u.len then u.charAt ⟨p.val, hp⟩ = .r else (p.val - u.len) % 2 ≠ 0}
      have hpartP : ∀ p : Fin w.len, (p ∈ P₁ ∨ p ∈ P₂) ∧ ¬ (p ∈ P₁ ∧ p ∈ P₂) := by
        intro p
        by_cases hp : p.val < u.len
        · cases hc : u.charAt ⟨p.val, hp⟩ <;> simp [P₁, P₂, hp, hc]
        · by_cases hmod : (p.val - u.len) % 2 = 0
          · simp [P₁, P₂, hp, hmod]
          · simp only [P₁, P₂, Set.mem_ofPred_eq, hp, ↓reduceDIte]
            exact ⟨Or.inr hmod, fun ⟨h1, _⟩ ↦ hmod h1⟩
      let y' : Fin w.len := ⟨u.len - 1, by have := u.len_pos; omega⟩
      have hy'_lt : y' < ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩ := by
        change u.len - 1 < w.len - 1; have := u.len_pos; omega
      apply hmin P₁ P₂ hpartP y' (Or.inl hy'_lt)
      let f : Fin w.len → Letter := fun p ↦
        if hp : p.val < u.len then u.charAt ⟨p.val, hp⟩
        else if (p.val - u.len) % 2 = 0 then .l else .r
      let w' : Word := wordOfFn w.len_pos f
      have hw'_len : w'.len = w.len := len_wordOfFn w.len_pos f
      have hw'_char : ∀ (k : ℕ) (hk : k < w'.len),
          w'.charAt ⟨k, hk⟩ = f ⟨k, hw'_len ▸ hk⟩ := charAt_wordOfFn w.len_pos f
      have hP₁' : ∀ p : Fin w.len, p ∈ P₁ ↔ w'.charAt (p.cast hw'_len.symm) = .l := by
        intro p
        have hc := hw'_char p.val (p.cast hw'_len.symm).isLt
        change w'.charAt (p.cast hw'_len.symm) = f p at hc
        rw [hc]
        simp only [P₁, Set.mem_ofPred_eq, f]
        split_ifs with hp hmod
        · rfl
        · simp [hmod]
        · simp [hmod]
      have hP₂' : ∀ p : Fin w.len, p ∈ P₂ ↔ w'.charAt (p.cast hw'_len.symm) = .r := by
        intro p
        have hc := hw'_char p.val (p.cast hw'_len.symm).isLt
        change w'.charAt (p.cast hw'_len.symm) = f p at hc
        rw [hc]
        simp only [P₂, Set.mem_ofPred_eq, f]
        split_ifs with hp hmod
        · rfl
        · simp [hmod]
        · simp [hmod]
      rw [msoPhiPrime,
        substLR_eval hw'_len.symm (0 : Fin 2) (1 : Fin 2) (Fin.snoc (Fin.snoc Fin.elim0 P₁) P₂)
          hP₁' hP₂',
        msoPhi_eval]
      let Lw' : Fin (i + 1) → Set (Fin w'.len) := fun j ↦
        {p : Fin w'.len | if hp : p.val < u.len then (⟨p.val, hp⟩ : Fin u.len) ∈ Lu j else j = 0}
      have hiso_uw' : SubwordIso u w' i Lu Lw' ⟨0, w'.len_pos⟩ (y'.cast hw'_len.symm)
          (by simp only [y', Fin.val_cast]; have := u.len_pos; have := hw'_len; omega) := by
        refine ⟨fun p ↦ ?_, fun m p ↦ ?_, fun m q _ hq2 _ ↦ ?_⟩
        · have hc := hw'_char (0 + p.val)
            (by have := p.isLt; have := y'.isLt; have := hw'_len; dsimp only [y'] at *; omega)
          rw [hc]
          have harg : (⟨0 + p.val, by have := p.isLt; omega⟩ : Fin w.len) =
              ⟨p.val, by have := p.isLt; omega⟩ :=
            Fin.ext (Nat.zero_add p.val)
          rw [harg]
          simp only [f, p.isLt, ↓reduceDIte]
        · simp only [Lw', Set.mem_ofPred_eq, Nat.zero_add, p.isLt, ↓reduceDIte]
        · have hq2' : q.val ≤ y'.val := hq2
          dsimp only [y'] at hq2'
          exact ⟨⟨q.val, by have := u.len_pos; omega⟩, by dsimp only; omega⟩
      obtain ⟨hu1, hu2, hu3, hu4⟩ := (isLevelPartition_def u i Lu).mp hpart_u
      refine ⟨Lw', (isLevelPartition_def w' i Lw').mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro p
        by_cases hp : p.val < u.len
        · refine ⟨?_, fun j k hjk ⟨hj, hk⟩ ↦ ?_⟩
          · obtain ⟨j, hj⟩ := (hu1 ⟨p.val, hp⟩).1
            exact ⟨j, by simp only [Lw', Set.mem_ofPred_eq, hp, ↓reduceDIte]; exact hj⟩
          · simp only [Lw', Set.mem_ofPred_eq, hp, ↓reduceDIte] at hj hk
            exact (hu1 ⟨p.val, hp⟩).2 j k hjk ⟨hj, hk⟩
        · exact ⟨⟨0, by simp [Lw', hp]⟩, fun j k hjk ⟨hj, hk⟩ ↦ by
            simp only [Lw', Set.mem_ofPred_eq, hp, ↓reduceDIte] at hj hk
            exact hjk (hj.trans hk.symm)⟩
      · intro j p₁ p₂ hp q hq1 hq2
        cases j using Fin.cases with
        | zero =>
          exact absurd ⟨hq1, hq2⟩ (((isSetPair_zero _ _ _ _).mp hp).2.1 q)
        | succ m =>
          have hp' := isSetPair_lt_and_mem hp
          have hp2_lt : p₂.val < u.len := by
            have hp2m := hp'.2.2
            dsimp only [restrictLevels, Lw'] at hp2m
            simp only [Set.mem_ofPred_eq] at hp2m
            split_ifs at hp2m with hlt
            · exact hlt
            · exact absurd (congrArg Fin.val hp2m) (Nat.succ_ne_zero _)
          change p₁.val < q.val at hq1; change q.val < p₂.val at hq2
          have hp1_eq : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + p₁.val,
              by have := p₁.isLt; dsimp only; omega⟩ : Fin w'.len) = p₁ :=
            Fin.ext (Nat.zero_add p₁.val)
          have hp2_eq : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + p₂.val,
              by have := p₂.isLt; dsimp only; omega⟩ : Fin w'.len) = p₂ :=
            Fin.ext (Nat.zero_add p₂.val)
          have hp_u := (subwordIso_isSetPair hiso_uw' m.succ.val m.succ.isLt
            ⟨p₁.val, by omega⟩ ⟨p₂.val, hp2_lt⟩).mpr (by rw [hp1_eq, hp2_eq]; exact hp)
          obtain ⟨k, hqk⟩ := hu2 m.succ ⟨p₁.val, by omega⟩ ⟨p₂.val, hp2_lt⟩ hp_u
            ⟨q.val, by omega⟩ (by change p₁.val < q.val; omega) (by change q.val < p₂.val; omega)
          exact ⟨k, by simp [Lw', show q.val < u.len by omega, hqk]⟩
      · intro p₁ j hchar hp1m
        by_cases hp1_lt : p₁.val < u.len
        · simp only [Lw', Set.mem_ofPred_eq, hp1_lt, ↓reduceDIte] at hp1m
          have hchar_u : u.charAt ⟨p₁.val, hp1_lt⟩ = .l := by
            have h1 := hiso_uw'.1 ⟨p₁.val, hp1_lt⟩
            have hfin : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + p₁.val,
                by have := p₁.isLt; dsimp only; omega⟩ : Fin w'.len) = p₁ :=
              Fin.ext (Nat.zero_add p₁.val)
            rw [hfin] at h1
            exact h1.symm.trans hchar
          obtain ⟨q₂, hq₂⟩ := hu3 ⟨p₁.val, hp1_lt⟩ j hchar_u hp1m
          have hsub := (subwordIso_isSetPair hiso_uw' j.val j.isLt ⟨p₁.val, hp1_lt⟩ q₂).mp hq₂
          have hfin1 : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + (⟨p₁.val, hp1_lt⟩ : Fin u.len).val,
              by have := p₁.isLt; dsimp only; omega⟩ : Fin w'.len) = p₁ :=
            Fin.ext (Nat.zero_add p₁.val)
          have hfin2 : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + q₂.val,
              by have := q₂.isLt; dsimp only; omega⟩ : Fin w'.len) =
              ⟨q₂.val, by have := q₂.isLt; omega⟩ :=
            Fin.ext (Nat.zero_add q₂.val)
          rw [hfin1, hfin2] at hsub
          exact ⟨⟨q₂.val, by have := q₂.isLt; omega⟩, hsub⟩
        · have hj0 : j = 0 := by
            simp only [Lw', Set.mem_ofPred_eq, hp1_lt, ↓reduceDIte] at hp1m; exact hp1m
          subst hj0
          have hc := hw'_char p₁.val p₁.isLt
          rw [hc] at hchar
          simp only [f, hp1_lt, ↓reduceDIte] at hchar
          have hmod0 : (p₁.val - u.len) % 2 = 0 := by
            by_contra hne
            simp [hne] at hchar
          obtain ⟨kw, hkw⟩ := hw_even
          obtain ⟨ku, hku⟩ := hu_even
          have hp1_isLt := p₁.isLt
          have hsucc_lt : p₁.val + 1 < w'.len := by omega
          refine ⟨⟨p₁.val + 1, hsucc_lt⟩, (isSetPair_zero _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          · change p₁.val < p₁.val + 1; omega
          · intro z ⟨hz1, hz2⟩
            change p₁.val < z.val at hz1; change z.val < p₁.val + 1 at hz2; omega
          · rw [hw'_char p₁.val p₁.isLt]
            simp [f, hp1_lt, hmod0]
          · rw [hw'_char (p₁.val + 1) hsucc_lt]
            have hmod1 : ¬ (p₁.val + 1 - u.len) % 2 = 0 := by omega
            have hge1 : ¬ p₁.val + 1 < u.len := by omega
            simp [f, hge1, hmod1]
          · dsimp only [restrictLevels, Lw']
            simp only [Set.mem_ofPred_eq, hp1_lt, ↓reduceDIte]
            exact Fin.ext rfl
          · have hge1 : ¬ p₁.val + 1 < u.len := by omega
            dsimp only [restrictLevels, Lw']
            simp only [Set.mem_ofPred_eq, hge1, ↓reduceDIte]
            exact Fin.ext rfl
      · intro p₁ j hchar hp1m
        by_cases hp1_lt : p₁.val < u.len
        · simp only [Lw', Set.mem_ofPred_eq, hp1_lt, ↓reduceDIte] at hp1m
          have hchar_u : u.charAt ⟨p₁.val, hp1_lt⟩ = .r := by
            have h1 := hiso_uw'.1 ⟨p₁.val, hp1_lt⟩
            have hfin : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + p₁.val,
                by have := p₁.isLt; dsimp only; omega⟩ : Fin w'.len) = p₁ :=
              Fin.ext (Nat.zero_add p₁.val)
            rw [hfin] at h1
            exact h1.symm.trans hchar
          obtain ⟨q₂, hq₂⟩ := hu4 ⟨p₁.val, hp1_lt⟩ j hchar_u hp1m
          have hsub := (subwordIso_isSetPair hiso_uw' j.val j.isLt q₂ ⟨p₁.val, hp1_lt⟩).mp hq₂
          have hfin1 : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + q₂.val,
              by have := q₂.isLt; dsimp only; omega⟩ : Fin w'.len) =
              ⟨q₂.val, by have := q₂.isLt; omega⟩ :=
            Fin.ext (Nat.zero_add q₂.val)
          have hfin2 : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + (⟨p₁.val, hp1_lt⟩ : Fin u.len).val,
              by have := p₁.isLt; dsimp only; omega⟩ : Fin w'.len) = p₁ :=
            Fin.ext (Nat.zero_add p₁.val)
          rw [hfin1, hfin2] at hsub
          exact ⟨⟨q₂.val, by have := q₂.isLt; omega⟩, hsub⟩
        · have hj0 : j = 0 := by
            simp only [Lw', Set.mem_ofPred_eq, hp1_lt, ↓reduceDIte] at hp1m; exact hp1m
          subst hj0
          have hc := hw'_char p₁.val p₁.isLt
          rw [hc] at hchar
          simp only [f, hp1_lt, ↓reduceDIte] at hchar
          have hmod1 : (p₁.val - u.len) % 2 ≠ 0 := by
            intro heq
            simp [heq] at hchar
          have hp1_gt : u.len < p₁.val := by omega
          have hpred_lt : p₁.val - 1 < w'.len := by have := p₁.isLt; omega
          refine ⟨⟨p₁.val - 1, hpred_lt⟩, (isSetPair_zero _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          · change p₁.val - 1 < p₁.val; omega
          · intro z ⟨hz1, hz2⟩
            change p₁.val - 1 < z.val at hz1; change z.val < p₁.val at hz2; omega
          · rw [hw'_char (p₁.val - 1) hpred_lt]
            have hge0 : ¬ p₁.val - 1 < u.len := by omega
            have hmod0 : (p₁.val - 1 - u.len) % 2 = 0 := by omega
            simp [f, hge0, hmod0]
          · rw [hw'_char p₁.val p₁.isLt]
            simp [f, hp1_lt, hmod1]
          · have hge0 : ¬ p₁.val - 1 < u.len := by omega
            dsimp only [restrictLevels, Lw']
            simp only [Set.mem_ofPred_eq, hge0, ↓reduceDIte]
            exact Fin.ext rfl
          · dsimp only [restrictLevels, Lw']
            simp only [Set.mem_ofPred_eq, hp1_lt, ↓reduceDIte]
            exact Fin.ext rfl
      · have hub := (subwordIso_univPair hiso_uw' i (Nat.lt_succ_self i)
          ⟨0, u.len_pos⟩ ⟨u.len - 1, Nat.sub_lt u.len_pos Nat.zero_lt_one⟩).mp huniv_u
        have hx1 : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val + (⟨0, u.len_pos⟩ : Fin u.len).val,
            by have := w'.len_pos; omega⟩ : Fin w'.len) =
            (![⟨0, w.len_pos⟩, ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩, y']
              (var2_1 0).castSucc).cast hw'_len.symm := Fin.ext rfl
        have hx2 : (⟨(⟨0, w'.len_pos⟩ : Fin w'.len).val +
              (⟨u.len - 1, Nat.sub_lt u.len_pos Nat.zero_lt_one⟩ : Fin u.len).val,
            by have := y'.isLt; have := hw'_len; dsimp only [y'] at *; omega⟩ : Fin w'.len) =
            (![⟨0, w.len_pos⟩, ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩, y']
              (Fin.last 2)).cast hw'_len.symm := by
          ext
          change (⟨0, w'.len_pos⟩ : Fin w'.len).val +
            (⟨u.len - 1, Nat.sub_lt u.len_pos Nat.zero_lt_one⟩ : Fin u.len).val = y'.val
          dsimp only [y']
          omega
        rw [hx1, hx2] at hub
        exact hub
    · let P₁ : Set (Fin w.len) := {p : Fin w.len | u.charAt (p.cast hlen_eq.symm) = .l}
      let P₂ : Set (Fin w.len) := {p : Fin w.len | u.charAt (p.cast hlen_eq.symm) = .r}
      have hpartP : ∀ p : Fin w.len, (p ∈ P₁ ∨ p ∈ P₂) ∧ ¬ (p ∈ P₁ ∧ p ∈ P₂) := by
        intro p; cases hc : u.charAt (p.cast hlen_eq.symm) <;> simp [P₁, P₂, hc]
      apply hmin P₁ P₂ hpartP ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩ (Or.inr
        ⟨z.cast hlen_eq, fun a ha ↦ ?_, by simp [P₁, huz], hwz⟩)
      · rw [msoPhiPrime,
          substLR_eval hlen_eq.symm (0 : Fin 2) (1 : Fin 2) (Fin.snoc (Fin.snoc Fin.elim0 P₁) P₂)
            (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl),
          msoPhi_eval]
        refine ⟨Lu, hpart_u, ?_⟩
        let yLast : Fin w.len := ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩
        have hx1 : (⟨0, u.len_pos⟩ : Fin u.len) =
            (![⟨0, w.len_pos⟩, yLast, yLast] (var2_1 0).castSucc).cast hlen_eq.symm :=
          Fin.ext rfl
        have hx2 : (⟨u.len - 1, Nat.sub_lt u.len_pos Nat.zero_lt_one⟩ : Fin u.len) =
            (![⟨0, w.len_pos⟩, yLast, yLast] (Fin.last 2)).cast hlen_eq.symm := by
          ext
          change u.len - 1 = w.len - 1
          omega
        rw [hx1, hx2] at huniv_u
        exact huniv_u
      · have ha' : a.cast hlen_eq.symm < z := ha
        have hag := hagree (a.cast hlen_eq.symm) ha'
        have hcast : (a.cast hlen_eq.symm).cast hlen_eq = a := Fin.ext rfl
        rw [hcast] at hag
        cases hc : w.charAt a <;> cases hcu : u.charAt (a.cast hlen_eq.symm) <;>
          simp [P₁, P₂, hc, hcu] at hag ⊢
  · intro hsat
    obtain ⟨hu_phi, hleast⟩ := hsat
    obtain ⟨L, hpart, huniv⟩ := (satisfiesPhi_iff i w).mp hu_phi
    refine ⟨⟨0, w.len_pos⟩, ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩,
      fun z ↦ ⟨by change 0 ≤ z.val; omega, by change z.val ≤ w.len - 1; have := z.isLt; omega⟩,
      ⟨L, hpart, huniv⟩, fun P₁ P₂ hpartP y' hcond hphi' ↦ ?_⟩
    let := Classical.propDecidable
    let g : Fin w.len → Letter := fun p ↦ if p ∈ P₁ then .l else .r
    let u : Word := wordOfFn w.len_pos g
    have hu_len : u.len = w.len := len_wordOfFn w.len_pos g
    have hu_char : ∀ (k : ℕ) (hk : k < u.len),
        u.charAt ⟨k, hk⟩ = g ⟨k, hu_len ▸ hk⟩ := charAt_wordOfFn w.len_pos g
    have hP₁ : ∀ p : Fin w.len, p ∈ P₁ ↔ u.charAt (p.cast hu_len.symm) = .l := by
      intro p
      have hc := hu_char p.val (p.cast hu_len.symm).isLt
      change u.charAt (p.cast hu_len.symm) = g p at hc
      rw [hc]
      simp only [g]
      split_ifs with hp <;> simp [hp]
    have hP₂ : ∀ p : Fin w.len, p ∈ P₂ ↔ u.charAt (p.cast hu_len.symm) = .r := by
      intro p
      obtain ⟨hor, hnand⟩ := hpartP p
      have hp1 := hP₁ p
      have hc := hu_char p.val (p.cast hu_len.symm).isLt
      change u.charAt (p.cast hu_len.symm) = g p at hc
      constructor
      · intro hp2
        have hnp1 : p ∉ P₁ := fun hp1m ↦ hnand ⟨hp1m, hp2⟩
        rw [hc]
        simp only [g, hnp1, ↓reduceIte]
      · intro hr
        have hnp1 : p ∉ P₁ := fun hp1m ↦ by
          have hl := hp1.mp hp1m
          rw [hl] at hr
          cases hr
        exact hor.resolve_left hnp1
    rw [msoPhiPrime,
      substLR_eval hu_len.symm (0 : Fin 2) (1 : Fin 2) (Fin.snoc (Fin.snoc Fin.elim0 P₁) P₂)
        hP₁ hP₂,
      msoPhi_eval] at hphi'
    obtain ⟨Lu, hpart_u, huniv_u⟩ := hphi'
    have hprefix_contra : y'.val < w.len - 1 → False := by
      intro hy'_lt
      have hy'_succ_le : y'.val + 1 ≤ w.len := Nat.succ_le_of_lt y'.isLt
      let u' := wordOfFn (Nat.succ_pos y'.val)
        (fun p : Fin (y'.val + 1) ↦
          g ⟨p.val, Nat.lt_of_lt_of_le p.isLt hy'_succ_le⟩)
      have hu'_len : u'.len = y'.val + 1 := len_wordOfFn (Nat.succ_pos y'.val) _
      have hu'_eq : u' = wordOfFn (Nat.succ_pos y'.val)
          (fun p : Fin (y'.val + 1) ↦
            u.charAt ⟨p.val, hu_len.symm ▸ Nat.lt_of_lt_of_le p.isLt hy'_succ_le⟩) := by
        dsimp only [u']
        congr 1
        funext p
        exact (hu_char p.val (hu_len.symm ▸ Nat.lt_of_lt_of_le p.isLt hy'_succ_le)).symm
      have hphi_u' : SatisfiesPhi i u' := by
        rw [hu'_eq]
        exact restrict_prefix_satisfiesPhi hpart_u huniv_u
      have hu'_lt_w : u'.len < w.len :=
        hu'_len ▸ Nat.lt_of_lt_of_le (Nat.succ_lt_succ hy'_lt) (Nat.sub_add_cancel w.len_pos).le
      exact hleast u' (Or.inl hu'_lt_w) hphi_u'
    rcases hcond with hy'_lt | ⟨z, hagree, hz1, hz2⟩
    · exact hprefix_contra hy'_lt
    · by_cases hy'_lt : y'.val < w.len - 1
      · exact hprefix_contra hy'_lt
      · have hy'_eq : y'.val = w.len - 1 :=
          Nat.le_antisymm (Nat.le_sub_one_of_lt y'.isLt) (Nat.not_lt.mp hy'_lt)
        have hx1 : (⟨0, u.len_pos⟩ : Fin u.len) =
            (![⟨0, w.len_pos⟩, ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩, y']
              (var2_1 0).castSucc).cast hu_len.symm :=
          Fin.ext rfl
        have hx2 : (⟨u.len - 1, Nat.sub_lt u.len_pos Nat.zero_lt_one⟩ : Fin u.len) =
            (![⟨0, w.len_pos⟩, ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩, y']
              (Fin.last 2)).cast hu_len.symm := by
          ext
          change u.len - 1 = y'.val
          rw [hu_len, hy'_eq]
        rw [← hx1, ← hx2] at huniv_u
        have hlex_uw : Word.LexLt u w := by
          refine Or.inr ⟨hu_len, z.cast hu_len.symm, ?_, (hP₁ z).mp hz1, hz2⟩
          intro j hj
          have hj' : j.cast hu_len < z := hj
          obtain ⟨hL_eq, hR_eq⟩ := hagree (j.cast hu_len) hj'
          have hcast : (j.cast hu_len).cast hu_len.symm = j := Fin.ext rfl
          cases hcj : u.charAt j
          · have hp1 : j.cast hu_len ∈ P₁ := (hP₁ (j.cast hu_len)).mpr (by rw [hcast]; exact hcj)
            exact (hL_eq.mpr hp1).symm
          · have hp2 : j.cast hu_len ∈ P₂ := (hP₂ (j.cast hu_len)).mpr (by rw [hcast]; exact hcj)
            exact (hR_eq.mpr hp2).symm
        exact hleast u hlex_uw ((satisfiesPhi_iff i u).mpr ⟨Lu, hpart_u, huniv_u⟩)

/-- The unique shortlex-least word `wStar i` satisfying $\phi_i(0, |w| - 1)$ (Section 5). -/
noncomputable def wStar (i : ℕ) : Word :=
  WellFounded.min Word.wellFounded_lexLt {w : Word | SatisfiesPhi i w}
    ⟨encodeUniverse i, encodeUniverse_satisfiesPhi i⟩

/-- $\psi_i$ defines the single word `wStar i` (Section 5, lines 491–497). -/
theorem definesWordMSO_msoPsi (i : ℕ) : DefinesWordMSO (msoPsi i) (wStar i) := by
  have hne : {w : Word | SatisfiesPhi i w}.Nonempty :=
    ⟨encodeUniverse i, encodeUniverse_satisfiesPhi i⟩
  have hmem : SatisfiesPhi i (wStar i) :=
    WellFounded.min_mem Word.wellFounded_lexLt {w : Word | SatisfiesPhi i w} hne
  have hmin : ∀ u : Word, Word.LexLt u (wStar i) → ¬ SatisfiesPhi i u :=
    fun u hlt hu ↦ WellFounded.not_lt_min Word.wellFounded_lexLt {w : Word | SatisfiesPhi i w}
      hu hlt
  refine ⟨(msoPsi_sat_iff i (wStar i)).mpr ⟨hmem, hmin⟩, fun w hw ↦ ?_⟩
  obtain ⟨hw_phi, hw_min⟩ := (msoPsi_sat_iff i w).mp hw
  rcases Word.lexLt_trichotomy w (wStar i) with hlt | rfl | hgt
  · exact absurd hw_phi (hmin w hlt)
  · rfl
  · exact absurd hmem (hw_min (wStar i) hgt)

/-- Every `wStar (i + 1)` has length at least $\mathrm{tower}(i)$ (Section 5). -/
theorem ntower_le_len_wStar_succ (i : ℕ) : ntower i ≤ (wStar (i + 1)).len := by
  obtain ⟨_, _, huniv⟩ := (satisfiesPhi_iff (i + 1) (wStar (i + 1))).mp
    ((msoPsi_sat_iff (i + 1) (wStar (i + 1))).mp (definesWordMSO_msoPsi (i + 1)).1).1
  exact ntower_le_len_of_univPair huniv

/-! ### Finiteness of $\mathrm{MSO}[n]$, Theorem 4, and Corollary 7 -/

private def msoFormulasOfSize : ℕ → ∀ (r s : ℕ), Finset (MSOFormula r s)
  | 0, _, _ => ∅
  | b + 1, r, s =>
    let prev := msoFormulasOfSize b r s
    (Finset.univ.image fun p : Fin s × Fin s ↦ .eq p.1 p.2) ∪
    ((Finset.univ.image fun p : Fin s × Fin s ↦ .lt p.1 p.2) ∪
    ((Finset.univ.image .predL) ∪
    ((Finset.univ.image .predR) ∪
    ((Finset.univ.image fun p : Fin r × Fin s ↦ .mem p.1 p.2) ∪
    (({.top, .bot} : Finset (MSOFormula r s)) ∪
    ((prev.image .not) ∪
    (((prev.product prev).image fun p ↦ .and p.1 p.2) ∪
    (((prev.product prev).image fun p ↦ .or p.1 p.2) ∪
    (((prev.product prev).image fun p ↦ .imp p.1 p.2) ∪
    (((msoFormulasOfSize b r (s + 1)).image .exFO) ∪
    (((msoFormulasOfSize b r (s + 1)).image .allFO) ∪
    (((msoFormulasOfSize b (r + 1) s).image .exSO) ∪
    ((msoFormulasOfSize b (r + 1) s).image .allSO)))))))))))))

private theorem mem_msoFormulasOfSize :
    ∀ {r s : ℕ} (φ : MSOFormula r s) {b : ℕ}, φ.size ≤ b → φ ∈ msoFormulasOfSize b r s
  | _, _, .eq i j, 0, h => by simp [MSOFormula.size] at h
  | _, _, .eq i j, b + 1, _ =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  | _, _, .lt i j, 0, h => by simp [MSOFormula.size] at h
  | _, _, .lt i j, b + 1, _ =>
    Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  | _, _, .predL i, 0, h => by simp [MSOFormula.size] at h
  | _, _, .predL i, b + 1, _ =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  | _, _, .predR i, 0, h => by simp [MSOFormula.size] at h
  | _, _, .predR i, b + 1, _ =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
  | _, _, .mem X i, 0, h => by simp [MSOFormula.size] at h
  | _, _, .mem X i, b + 1, _ =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(X, i), Finset.mem_univ _, rfl⟩)))))
  | _, _, .top, 0, h => by simp [MSOFormula.size] at h
  | _, _, .top, b + 1, _ =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_insert_self _ _))))))
  | _, _, .bot, 0, h => by simp [MSOFormula.size] at h
  | _, _, .bot, b + 1, _ =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
  | _, _, .not φ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .not φ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨φ, mem_msoFormulasOfSize φ (by omega), rfl⟩)))))))
  | _, _, .and φ ψ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .and φ ψ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(φ, ψ), Finset.mem_product.mpr
            ⟨mem_msoFormulasOfSize φ (by omega), mem_msoFormulasOfSize ψ (by omega)⟩, rfl⟩))))))))
  | _, _, .or φ ψ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .or φ ψ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(φ, ψ), Finset.mem_product.mpr
            ⟨mem_msoFormulasOfSize φ (by omega), mem_msoFormulasOfSize ψ (by omega)⟩, rfl⟩)))))))))
  | _, _, .imp φ ψ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .imp φ ψ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(φ, ψ), Finset.mem_product.mpr
            ⟨mem_msoFormulasOfSize φ (by omega), mem_msoFormulasOfSize ψ (by omega)⟩, rfl⟩))))))))))
  | _, _, .exFO φ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .exFO φ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨φ, mem_msoFormulasOfSize φ (by omega), rfl⟩)))))))))))
  | _, _, .allFO φ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .allFO φ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨φ, mem_msoFormulasOfSize φ (by omega), rfl⟩))))))))))))
  | _, _, .exSO φ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .exSO φ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨φ, mem_msoFormulasOfSize φ (by omega), rfl⟩)))))))))))))
  | _, _, .allSO φ, 0, h => by simp [MSOFormula.size] at h
  | _, _, .allSO φ, b + 1, h => by
    simp only [MSOFormula.size] at h
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨φ, mem_msoFormulasOfSize φ (by omega), rfl⟩)))))))))))))

private theorem finite_msoFragment (m : ℕ) : (MSOFragment m).Finite :=
  (msoFormulasOfSize m 0 0).finite_toSet.subset fun _ hφ ↦ mem_msoFormulasOfSize _ hφ

private theorem bddAbove_defSetMSO_lens (m : ℕ) :
    BddAbove {n : ℕ | ∃ w ∈ DefSetMSO (MSOFragment m), w.len = n} := by
  classical
  let f : MSOFormula 0 0 → ℕ := fun φ ↦
    if h : ∃ w, DefinesWordMSO φ w then (Classical.choose h).len else 0
  refine ((finite_msoFragment m).image f).bddAbove.mono ?_
  rintro n ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  refine ⟨φ, hφ, ?_⟩
  have hex : ∃ v, DefinesWordMSO φ v := ⟨w, hdef⟩
  simp only [f, hex, ↓reduceDIte]
  exact congrArg Word.len (hdef.2 _ (Classical.choose_spec hex).1)

/-- **Theorem 4 (`singlewords.tex`, lines 503–508)**: there exists a constant $c > 0$ such that
for infinitely many $n \in \mathbb{N}$,
$\mathrm{DN}(\mathrm{MSO}[n]) \ge \mathrm{tower}(\sqrt{n / c})$. -/
theorem mso_defNum_lower_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      tower (Real.sqrt ((n : ℝ) / (c : ℝ))) ≤ defNumMSO (MSOFragment n) := by
  obtain ⟨c_mso, _, hc_mso⟩ := size_msoPsi_le
  let c := c_mso + 1
  refine ⟨c, Nat.succ_pos c_mso, fun N₀ ↦ ?_⟩
  let i := N₀ + 1
  let n := c * i ^ 2
  have hi_pos : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le N₀)
  have hN₀_le : N₀ ≤ n := by
    have h1 : i ≤ i ^ 2 := by nlinarith
    have h2 : i ^ 2 ≤ c * i ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos c_mso)
    omega
  have hmem_frag : msoPsi (i + 1) ∈ MSOFragment n := by
    change (msoPsi (i + 1)).size ≤ c * i ^ 2
    have h1 := hc_mso i hi_pos
    have h2 : c_mso * i ^ 2 ≤ c * i ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ c_mso)
    omega
  have hdef_mem : (wStar (i + 1)).len ∈ {k : ℕ | ∃ w ∈ DefSetMSO (MSOFragment n), w.len = k} :=
    ⟨wStar (i + 1), ⟨msoPsi (i + 1), hmem_frag, definesWordMSO_msoPsi (i + 1)⟩, rfl⟩
  have hle_defNum : (wStar (i + 1)).len ≤ defNumMSO (MSOFragment n) :=
    le_csSup (bddAbove_defSetMSO_lens n) hdef_mem
  have hdiv : ((n : ℝ) / (c : ℝ)) = (i : ℝ) ^ 2 := by
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c_mso)
    simp only [n, Nat.cast_mul, Nat.cast_pow]
    exact mul_div_cancel_left₀ _ hc_ne
  have hsqrt : Real.sqrt ((n : ℝ) / (c : ℝ)) = (i : ℝ) := by
    rw [hdiv, Real.sqrt_sq (Nat.cast_nonneg i)]
  refine ⟨n, hN₀_le, ?_⟩
  rw [hsqrt, tower_natCast]
  exact (ntower_le_len_wStar_succ i).trans hle_defNum

/-- **Corollary 7 (`singlewords.tex`, lines 512–517)**: there exists a constant $c > 0$ such that
for infinitely many $n \in \mathbb{N}$,
$\mathrm{LS}(\mathrm{MSO}[n]), \mathrm{H}(\mathrm{MSO}[n]) \ge \mathrm{tower}(\sqrt{n / c})$. -/
theorem mso_lsNum_and_hanfNum_lower_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      tower (Real.sqrt ((n : ℝ) / (c : ℝ))) ≤ lsNumMSO (MSOFragment n) ∧
      tower (Real.sqrt ((n : ℝ) / (c : ℝ))) ≤ hanfNumMSO (MSOFragment n) := by
  obtain ⟨c, hc, hdn⟩ := mso_defNum_lower_bound
  refine ⟨c, hc, fun N₀ ↦ ?_⟩
  obtain ⟨n, hN₀, hbound⟩ := hdn N₀
  exact ⟨n, hN₀,
    hbound.trans (defNumMSO_le_lsNumMSO ((finite_msoFragment n).image minModelLenMSO).bddAbove),
    hbound.trans (defNumMSO_le_hanfNumMSO ((finite_msoFragment n).image maxModelLenMSO).bddAbove)⟩

end Papers.arxiv_2202_10180
