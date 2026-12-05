module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2202_14032.MaxInduced

/-!
# Max-Induced Pattern Ranking, Trimming, and Splitting (`arXiv:2202.14032v2`, §2.1)

Canonical rank patterns, interval pigeonhole/trimming, left-property permutation splitting,
splicing, and the length `≤ 2` base case for the max-induced Erdős–Hajnal dichotomy of
Dubroff–Girão–Hurley–Yap (`arXiv:2202.14032v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### 1. Canonical Pattern Ranking and Reversal Helpers -/

/-- Canonical rank pattern `rankPattern p : Fin k → Fin k` sending each position `i` to the number
of positions `j` with `p j < p i`. Two patterns are order-isomorphic iff they have the same
canonical rank pattern. -/
def rankPattern {k : ℕ} {α : Type*} [LinearOrder α] (p : Fin k → α) : Fin k → Fin k :=
  fun i => ⟨(Finset.univ.filter fun j : Fin k => p j < p i).card, by
    have hlt : (Finset.univ.filter fun j : Fin k => p j < p i).card <
        (Finset.univ : Finset (Fin k)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : Fin k => p j < p i) := by
        rw [heq]; exact Finset.mem_univ i
      simp at hi
    simpa using hlt⟩

/-- Evaluation formula for `(rankPattern p i).val`. -/
lemma rankPattern_val {k : ℕ} {α : Type*} [LinearOrder α] (p : Fin k → α) (i : Fin k) :
    (rankPattern p i).val = (Finset.univ.filter fun j : Fin k => p j < p i).card := by rfl

/-- Every pattern `p : Fin k → α` is order-isomorphic to its canonical rank `rankPattern p`. -/
lemma isOrderIsomorphic_rankPattern {k : ℕ} {α : Type*} [LinearOrder α] (p : Fin k → α) :
    IsOrderIsomorphic p (rankPattern p) := by
  rw [isOrderIsomorphic_def]
  intro i j
  change p i < p j ↔ (rankPattern p i).val < (rankPattern p j).val
  rw [rankPattern_val, rankPattern_val]
  constructor
  · intro hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun t ht => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht.trans hij
    · have hi : i ∈ Finset.univ.filter (fun t : Fin k => p t < p j) := by simp [hij]
      rw [← heq] at hi
      simp at hi
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub : (Finset.univ.filter fun t : Fin k => p t < p j) ⊆
        (Finset.univ.filter fun t : Fin k => p t < p i) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact lt_of_lt_of_le ht hge
    have hcard := Finset.card_le_card hsub
    omega

/-- Two patterns of the same length are order-isomorphic iff their canonical ranks coincide. -/
lemma isOrderIsomorphic_iff_rankPattern_eq {k : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : Fin k → α) (q : Fin k → β) :
    IsOrderIsomorphic p q ↔ rankPattern p = rankPattern q := by
  constructor
  · intro h
    ext i
    rw [rankPattern_val, rankPattern_val]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isOrderIsomorphic_def p q).mp h j i
  · intro h
    have hp := isOrderIsomorphic_rankPattern p
    have hq := isOrderIsomorphic_rankPattern q
    rw [h] at hp
    exact hp.trans hq.symm

/-- `rankPattern` is idempotent. -/
lemma rankPattern_idempotent {k : ℕ} {α : Type*} [LinearOrder α] (p : Fin k → α) :
    rankPattern (rankPattern p) = rankPattern p :=
  ((isOrderIsomorphic_iff_rankPattern_eq _ _).mp (isOrderIsomorphic_rankPattern p)).symm

/-- On any permutation `p : Equiv.Perm (Fin k)`, `rankPattern p` is `p` itself. -/
lemma rankPattern_perm {k : ℕ} (p : Equiv.Perm (Fin k)) :
    rankPattern (p : Fin k → Fin k) = p := by
  ext i
  rw [rankPattern_val]
  have hbij : (Finset.univ.filter fun j : Fin k => p j < p i).card =
      (Finset.univ.filter fun y : Fin k => y < p i).card := by
    refine Finset.card_bij (fun j _ => p j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h; exact p.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨p.symm y, by simp [hy], p.apply_symm_apply y⟩
  rw [hbij]
  have hEq : (Finset.univ.filter fun y : Fin k => y < p i) = Finset.Iio (p i) := by
    ext y; simp [Finset.mem_Iio]
  rw [hEq, Fin.card_Iio]

/-- The permutation of `Fin k` order-isomorphic to an injective sequence `p : Fin k → α`. -/
noncomputable def permOfInjective {k : ℕ} {α : Type*} [LinearOrder α]
    {p : Fin k → α} (hp : Function.Injective p) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (rankPattern p) <| (Finite.injective_iff_bijective).mp <|
    (IsOrderIsomorphic.injective_iff (isOrderIsomorphic_rankPattern p)).mp hp

lemma isOrderIsomorphic_permOfInjective {k : ℕ} {α : Type*} [LinearOrder α]
    {p : Fin k → α} (hp : Function.Injective p) :
    IsOrderIsomorphic p (permOfInjective hp : Fin k → Fin k) :=
  isOrderIsomorphic_rankPattern p

/-- Reversal of an order embedding `idx : Fin m ↪o Fin n` via `Fin.rev` on both domain and
codomain. -/
def revOrderEmb {n m : ℕ} (idx : Fin m ↪o Fin n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => Fin.rev (idx (Fin.rev i))) fun _ _ hij =>
    Fin.rev_lt_rev.mpr (idx.strictMono (Fin.rev_lt_rev.mpr hij))

lemma isMaxInduced_revOrderEmb {n m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} {idx : Fin m ↪o Fin n}
    (hm : IsMaxInduced (a ∘ Fin.rev) idx) :
    IsMaxInduced a (revOrderEmb idx) := by
  rw [isMaxInduced_iff] at hm ⊢
  intro j hj r hr1 hr2
  let j' : Fin m := ⟨m - 1 - (j.val + 1), by omega⟩
  have hj' : j'.val + 1 < m := by simp [j']; omega
  have h1 : Fin.rev ⟨j.val + 1, hj⟩ = j' := by
    ext; simp [j', Fin.val_rev]; omega
  have h2 : Fin.rev j = ⟨j'.val + 1, hj'⟩ := by
    ext; simp [j', Fin.val_rev]; omega
  have hstep := hm j' hj' (Fin.rev r)
    (by
      have : r ≤ Fin.rev (idx (Fin.rev ⟨j.val + 1, hj⟩)) := hr2
      rw [h1] at this
      exact Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using this))
    (by
      have : Fin.rev (idx (Fin.rev j)) ≤ r := hr1
      rw [h2] at this
      exact Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using this))
  simp only [Function.comp_apply, Fin.rev_rev] at hstep
  change a r ≤ max (a (Fin.rev (idx (Fin.rev j))))
    (a (Fin.rev (idx (Fin.rev ⟨j.val + 1, hj⟩))))
  rw [h1, h2, max_comm]
  exact hstep

lemma isHomogeneous_revOrderEmb {n m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} {idx : Fin m ↪o Fin n}
    (hh : IsHomogeneous ((a ∘ Fin.rev) ∘ idx)) :
    IsHomogeneous (a ∘ revOrderEmb idx) := by
  have heq : a ∘ revOrderEmb idx = ((a ∘ Fin.rev) ∘ idx) ∘ Fin.rev := by
    ext i; rfl
  rw [heq, isHomogeneous_rev_iff]
  exact hh

/-! ### 2. Combinatorial Tools: Interval Pigeonhole, Top-`K` Subset, and Trimming -/

/-- Splitting a half-open interval `[a, b)` by a forbidden set `W` yields a subinterval `[u, v)`
disjoint from `W` capturing at least `(P \ W).card / (W.card + 1)` elements of `P`. -/
lemma interval_pigeonhole {n : ℕ} (a b : ℕ) (hab : a ≤ b)
    (P W : Finset (Fin n))
    (hP : ∀ x ∈ P, a ≤ x.val ∧ x.val < b)
    (hW : ∀ x ∈ W, a ≤ x.val ∧ x.val < b) :
    ∃ u v : ℕ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
      (∀ x ∈ W, ¬ (u ≤ x.val ∧ x.val < v)) ∧
      (P \ W).card ≤ (P.filter fun x => u ≤ x.val ∧ x.val < v).card * (W.card + 1) := by
  induction hcard : W.card generalizing a P W with
  | zero =>
    have hWempty : W = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨a, b, le_rfl, hab, le_rfl, ?_, ?_⟩
    · intro x hx; rw [hWempty] at hx; exact (Finset.notMem_empty _ hx).elim
    · rw [hWempty, Finset.sdiff_empty, Nat.zero_add, mul_one]
      have hEq : (P.filter fun x => a ≤ x.val ∧ x.val < b) = P :=
        Finset.filter_true_of_mem hP
      rw [hEq]
  | succ k ih =>
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    let w : Fin n := W.min' hWne
    have hwW : w ∈ W := Finset.min'_mem W hWne
    have hwa : a ≤ w.val := (hW w hwW).1
    have hwb : w.val < b := (hW w hwW).2
    let W' : Finset (Fin n) := W.erase w
    let P' : Finset (Fin n) := P.filter fun x => w.val + 1 ≤ x.val ∧ x.val < b
    have hW'card : W'.card = k := by
      rw [Finset.card_erase_of_mem hwW, hcard]; omega
    have hW' : ∀ x ∈ W', w.val + 1 ≤ x.val ∧ x.val < b := by
      intro x hx
      have hxW : x ∈ W := Finset.mem_of_mem_erase hx
      have hne : x ≠ w := Finset.ne_of_mem_erase hx
      have hle : w ≤ x := Finset.min'_le W x hxW
      have hlt : w.val < x.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
      exact ⟨by omega, (hW x hxW).2⟩
    have hP' : ∀ x ∈ P', w.val + 1 ≤ x.val ∧ x.val < b :=
      fun x hx => (Finset.mem_filter.mp hx).2
    obtain ⟨u₂, v₂, hu₂, huv₂, hv₂, hdisj₂, hbound₂⟩ :=
      ih (w.val + 1) (by omega) P' W' hP' hW' hW'card
    have hsub : P \ W ⊆ (P.filter fun x => a ≤ x.val ∧ x.val < w.val) ∪ (P' \ W') := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter]
      have hne : x ≠ w := fun heq => hx.2 (heq ▸ hwW)
      have hxa := (hP x hx.1).1
      have hxb := (hP x hx.1).2
      by_cases hlt : x.val < w.val
      · exact Or.inl ⟨hx.1, hxa, hlt⟩
      · have hgt : w.val + 1 ≤ x.val := by
          have : x.val ≠ w.val := fun h => hne (Fin.ext h)
          omega
        exact Or.inr ⟨⟨hx.1, hgt, hxb⟩, fun h => hx.2 (Finset.mem_of_mem_erase h)⟩
    have hcard_le : (P \ W).card ≤
        (P.filter fun x => a ≤ x.val ∧ x.val < w.val).card + (P' \ W').card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hP'filter : (P'.filter fun x => u₂ ≤ x.val ∧ x.val < v₂) =
        (P.filter fun x => u₂ ≤ x.val ∧ x.val < v₂) := by
      ext x
      simp only [P', Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxP, -⟩, h1, h2⟩; exact ⟨hxP, h1, h2⟩
      · rintro ⟨hxP, h1, h2⟩; exact ⟨⟨hxP, by omega, by omega⟩, h1, h2⟩
    rw [hP'filter] at hbound₂
    set c₁ := (P.filter fun x => a ≤ x.val ∧ x.val < w.val).card
    set c₂ := (P.filter fun x => u₂ ≤ x.val ∧ x.val < v₂).card
    by_cases hcmp : c₂ ≤ c₁
    · refine ⟨a, w.val, le_rfl, hwa, hwb.le, ?_, ?_⟩
      · intro x hx ⟨_, hlt⟩
        have hle : w.val ≤ x.val := Finset.min'_le W x hx
        omega
      · have h1 : (P' \ W').card ≤ c₁ * (k + 1) :=
          hbound₂.trans (Nat.mul_le_mul_right _ hcmp)
        calc (P \ W).card ≤ c₁ + (P' \ W').card := hcard_le
          _ ≤ c₁ + c₁ * (k + 1) := Nat.add_le_add_left h1 c₁
          _ = c₁ * (k + 1 + 1) := by ring
    · push Not at hcmp
      refine ⟨u₂, v₂, by omega, huv₂, hv₂, ?_, ?_⟩
      · intro x hx ⟨h1, h2⟩
        by_cases hxw : x = w
        · subst hxw; omega
        · exact hdisj₂ x (Finset.mem_erase.mpr ⟨hxw, hx⟩) ⟨h1, h2⟩
      · calc (P \ W).card ≤ c₁ + (P' \ W').card := hcard_le
          _ ≤ c₂ + c₂ * (k + 1) := Nat.add_le_add hcmp.le hbound₂
          _ = c₂ * (k + 1 + 1) := by ring

/-- Every finite set `S` of size `≥ K` has a `K`-subset `M ⊆ S` whose elements are all `≥` every
element of `S \ M` under `s`. -/
lemma exists_top_subset {α : Type*} (S : Finset α) (s : α → ℕ)
    (K : ℕ) (hK : K ≤ S.card) :
    ∃ M ⊆ S, M.card = K ∧ ∀ u ∈ M, ∀ v ∈ S, v ∉ M → s v ≤ s u := by
  classical
  induction K with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, Finset.card_empty,
      fun _ hu => (Finset.notMem_empty _ hu).elim⟩
  | succ K ih =>
    obtain ⟨M', hM'sub, hM'card, hM'top⟩ := ih (Nat.le_of_succ_le hK)
    have hdiff_ne : (S \ M').Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : S ⊆ M' := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨x, hxmem, hxmax⟩ := (S \ M').exists_max_image s hdiff_ne
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxmem).1
    have hxM' : x ∉ M' := (Finset.mem_sdiff.mp hxmem).2
    refine ⟨insert x M', Finset.insert_subset hxS hM'sub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxM', hM'card]
    · intro u hu v hvS hvM
      have hvM' : v ∉ M' := fun h => hvM (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hu with rfl | huM'
      · exact hxmax v (Finset.mem_sdiff.mpr ⟨hvS, hvM'⟩)
      · exact hM'top u huM' v hvS hvM'

private def snocEmb {n ml : ℕ} (fl : Fin ml ↪o Fin n) (j : Fin n)
    (hgt : ∀ t : Fin ml, fl t < j) : Fin (ml + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => if h : i.val < ml then fl ⟨i.val, h⟩ else j)
    (fun i₁ i₂ h12 => by
      dsimp only
      split_ifs with h1 h2 h2
      · exact fl.strictMono h12
      · exact hgt ⟨i₁.val, h1⟩
      · omega
      · omega)

private lemma snocEmb_apply {n ml : ℕ} (fl : Fin ml ↪o Fin n) (j : Fin n)
    (hgt : ∀ t : Fin ml, fl t < j) (i : Fin (ml + 1)) :
    snocEmb fl j hgt i = if h : i.val < ml then fl ⟨i.val, h⟩ else j := rfl

private def consEmb {n mr : ℕ} (j : Fin n) (fr : Fin mr ↪o Fin n)
    (hlt : ∀ t : Fin mr, j < fr t) : Fin (mr + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => if h : i.val = 0 then j else fr ⟨i.val - 1, by omega⟩)
    (fun i₁ i₂ h12 => by
      dsimp only
      split_ifs with h1 h2 h2
      · omega
      · exact hlt ⟨i₂.val - 1, by omega⟩
      · omega
      · exact fr.strictMono (by change i₁.val - 1 < i₂.val - 1; omega))

private lemma consEmb_apply {n mr : ℕ} (j : Fin n) (fr : Fin mr ↪o Fin n)
    (hlt : ∀ t : Fin mr, j < fr t) (i : Fin (mr + 1)) :
    consEmb j fr hlt i = if h : i.val = 0 then j else fr ⟨i.val - 1, by omega⟩ := rfl

private lemma trim_interval_aux {n : ℕ} (s : Fin n → ℕ) (T : ℕ) (hT : 1 ≤ T)
    (X : ℝ) (hTX : 2 * X * (T : ℝ) ≤ (n : ℝ)) :
    ∀ d l r : ℕ, r - l = d → l ≤ r → r ≤ n →
      ∀ (ml : ℕ) (fl : Fin ml ↪o Fin n),
        IsMaxInduced s fl → Antitone (s ∘ fl) →
        (∀ t : Fin ml, (fl t).val < l) →
        (∀ hml : 0 < ml, (fl ⟨ml - 1, by omega⟩).val + 1 = l ∧
          ∀ i : Fin n, l ≤ i.val → i.val < r → s i ≤ s (fl ⟨ml - 1, by omega⟩)) →
      ∀ (mr : ℕ) (fr : Fin mr ↪o Fin n),
        IsMaxInduced s fr → Monotone (s ∘ fr) →
        (∀ t : Fin mr, r ≤ (fr t).val) →
        (∀ hmr : 0 < mr, (fr ⟨0, hmr⟩).val = r ∧
          ∀ i : Fin n, l ≤ i.val → i.val < r → s i ≤ s (fr ⟨0, hmr⟩)) →
      l + (n - r) ≤ (ml + mr) * T →
      (∃ (m : ℕ) (idx : Fin m ↪o Fin n),
        IsMaxInduced s idx ∧ IsHomogeneous (s ∘ idx) ∧ X ≤ (m : ℝ)) ∨
      ∃ (l' r' : ℕ) (j : Fin n),
        l' ≤ j.val ∧ j.val < r' ∧ r' ≤ n ∧
        (∀ i : Fin n, l' ≤ i.val → i.val < r' → s i ≤ s j) ∧
        T ≤ j.val - l' ∧ T ≤ r' - 1 - j.val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hlr hrn ml fl hfl_max hfl_anti hfl_lt hfl_last
      mr fr hfr_max hfr_mono hfr_ge hfr_first hcnt
    by_cases heq : l = r
    · left
      have hnsum : n ≤ (ml + mr) * T := by omega
      have hreal : (n : ℝ) ≤ ((ml : ℝ) + (mr : ℝ)) * (T : ℝ) := by exact_mod_cast hnsum
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      have h2X : 2 * X ≤ (ml : ℝ) + (mr : ℝ) := by nlinarith
      by_cases hml : X ≤ (ml : ℝ)
      · exact ⟨ml, fl, hfl_max, isHomogeneous_iff.mpr (Or.inr hfl_anti), hml⟩
      · exact ⟨mr, fr, hfr_max, isHomogeneous_iff.mpr (Or.inl hfr_mono), by linarith⟩
    · have hlt : l < r := lt_of_le_of_ne hlr heq
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => l ≤ i.val ∧ i.val < r
      have hSne : S.Nonempty := ⟨⟨l, by omega⟩, by simp [S, hlt]⟩
      obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image s hSne
      have hjl : l ≤ j.val := (Finset.mem_filter.mp hjS).2.1
      have hjr : j.val < r := (Finset.mem_filter.mp hjS).2.2
      have hjmax' : ∀ i : Fin n, l ≤ i.val → i.val < r → s i ≤ s j :=
        fun i h1 h2 => hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      by_cases hgapL : j.val - l < T
      · let fl' := snocEmb fl j (fun t => Fin.lt_def.mpr (by have := hfl_lt t; omega))
        have hfl'_max : IsMaxInduced s fl' := by
          rw [isMaxInduced_iff]
          intro i hi x hx1 hx2
          by_cases hlt1 : i.val + 1 < ml
          · have hlt0 : i.val < ml := by omega
            have h1 : fl' i = fl ⟨i.val, hlt0⟩ := by simp [fl', snocEmb_apply, hlt0]
            have h2 : fl' ⟨i.val + 1, hi⟩ = fl ⟨i.val + 1, hlt1⟩ := by
              simp [fl', snocEmb_apply, hlt1]
            rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
            exact (isMaxInduced_iff.mp hfl_max) ⟨i.val, hlt0⟩ hlt1 x hx1 hx2
          · have heqi : i.val = ml - 1 := by omega
            have hmlpos : 0 < ml := by omega
            have h1 : fl' i = fl ⟨ml - 1, by omega⟩ := by
              rw [show fl' i = fl ⟨i.val, by omega⟩ by
                simp [fl', snocEmb_apply, show i.val < ml by omega]]
              congr 1; exact Fin.ext heqi
            have h2 : fl' ⟨i.val + 1, hi⟩ = j := by
              simp [fl', snocEmb_apply, show ¬ (i.val + 1 < ml) by omega]
            rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
            rcases eq_or_lt_of_le hx1 with hxeq | hxgt
            · rw [← hxeq]; exact le_max_left _ _
            · have hlast := (hfl_last hmlpos).1
              have hxl : l ≤ x.val := by
                have : (fl ⟨ml - 1, by omega⟩).val < x.val := hxgt; omega
              have hxr : x.val < r := by have : x.val ≤ j.val := hx2; omega
              exact (hjmax' x hxl hxr).trans (le_max_right _ _)
        have hfl'_anti : Antitone (s ∘ fl') := by
          intro i₁ i₂ h12
          simp only [Function.comp_apply, fl', snocEmb_apply]
          split_ifs with h1 h2 h2
          · exact hfl_anti h12
          · omega
          · have hmlpos : 0 < ml := by omega
            have hle1 : s j ≤ s (fl ⟨ml - 1, by omega⟩) := (hfl_last hmlpos).2 j hjl hjr
            exact hle1.trans (hfl_anti (Fin.mk_le_mk.mpr (by omega)))
          · exact le_rfl
        have hfl'_lt : ∀ t : Fin (ml + 1), (fl' t).val < j.val + 1 := by
          intro t
          simp only [fl', snocEmb_apply]
          split_ifs with ht
          · have := hfl_lt ⟨t.val, ht⟩; omega
          · omega
        have hfl'_last : ∀ h : 0 < ml + 1,
            (fl' ⟨ml + 1 - 1, by omega⟩).val + 1 = j.val + 1 ∧
            ∀ i : Fin n, j.val + 1 ≤ i.val → i.val < r →
              s i ≤ s (fl' ⟨ml + 1 - 1, by omega⟩) := by
          intro _
          have heval : fl' ⟨ml + 1 - 1, by omega⟩ = j := by simp [fl', snocEmb_apply]
          rw [heval]
          exact ⟨rfl, fun i h1 h2 => hjmax' i (by omega) h2⟩
        exact ih (r - (j.val + 1)) (by omega) (j.val + 1) r rfl (by omega) hrn
          (ml + 1) fl' hfl'_max hfl'_anti hfl'_lt hfl'_last
          mr fr hfr_max hfr_mono hfr_ge
          (fun hmr => ⟨(hfr_first hmr).1, fun i h1 h2 => (hfr_first hmr).2 i (by omega) h2⟩)
          (by
            have hmul : (ml + 1 + mr) * T = (ml + mr) * T + T := by ring
            omega)
      · by_cases hgapR : r - 1 - j.val < T
        · let fr' := consEmb j fr (fun t => Fin.lt_def.mpr (by have := hfr_ge t; omega))
          have hfr'_max : IsMaxInduced s fr' := by
            rw [isMaxInduced_iff]
            intro i hi x hx1 hx2
            by_cases hi0 : i.val = 0
            · have hmrpos : 0 < mr := by omega
              have h1 : fr' i = j := by simp [fr', consEmb_apply, hi0]
              have h2 : fr' ⟨i.val + 1, hi⟩ = fr ⟨0, hmrpos⟩ := by
                rw [show fr' ⟨i.val + 1, hi⟩ = fr ⟨i.val + 1 - 1, by omega⟩ by
                  simp [fr', consEmb_apply]]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
              rcases eq_or_lt_of_le hx2 with rfl | hxlt
              · exact le_max_right _ _
              · have hfirst := (hfr_first hmrpos).1
                have hxl : l ≤ x.val := by have : j.val ≤ x.val := hx1; omega
                have hxr : x.val < r := by
                  have : x.val < (fr ⟨0, hmrpos⟩).val := hxlt; omega
                exact (hjmax' x hxl hxr).trans (le_max_left _ _)
            · have h1 : fr' i = fr ⟨i.val - 1, by omega⟩ := by
                simp [fr', consEmb_apply, hi0]
              have h2 : fr' ⟨i.val + 1, hi⟩ = fr ⟨i.val, by omega⟩ := by
                simp [fr', consEmb_apply]
              rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
              have hm := (isMaxInduced_iff.mp hfr_max) ⟨i.val - 1, by omega⟩ (by dsimp; omega) x hx1
                (by convert hx2 using 2; exact Fin.ext (by dsimp; omega))
              convert hm using 2
              congr 2; exact Fin.ext (by dsimp; omega)
          have hfr'_mono : Monotone (s ∘ fr') := by
            intro i₁ i₂ h12
            simp only [Function.comp_apply, fr', consEmb_apply]
            split_ifs with h1 h2 h2
            · exact le_rfl
            · have hmrpos : 0 < mr := by omega
              have hle1 : s j ≤ s (fr ⟨0, hmrpos⟩) := (hfr_first hmrpos).2 j hjl hjr
              exact hle1.trans (hfr_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
            · omega
            · exact hfr_mono (Fin.mk_le_mk.mpr (by omega))
          have hfr'_ge : ∀ t : Fin (mr + 1), j.val ≤ (fr' t).val := by
            intro t
            simp only [fr', consEmb_apply]
            split_ifs with ht
            · exact le_rfl
            · have := hfr_ge ⟨t.val - 1, by omega⟩; omega
          have hfr'_first : ∀ h : 0 < mr + 1,
              (fr' ⟨0, h⟩).val = j.val ∧
              ∀ i : Fin n, l ≤ i.val → i.val < j.val → s i ≤ s (fr' ⟨0, h⟩) := by
            intro h
            have heval : fr' ⟨0, h⟩ = j := by simp [fr', consEmb_apply]
            rw [heval]
            exact ⟨rfl, fun i h1 h2 => hjmax' i h1 (by omega)⟩
          exact ih (j.val - l) (by omega) l j.val rfl hjl (by omega)
            ml fl hfl_max hfl_anti hfl_lt
            (fun hml => ⟨(hfl_last hml).1, fun i h1 h2 => (hfl_last hml).2 i h1 (by omega)⟩)
            (mr + 1) fr' hfr'_max hfr'_mono hfr'_ge hfr'_first
            (by
              have hmul : (ml + (mr + 1)) * T = (ml + mr) * T + T := by ring
              omega)
        · right
          exact ⟨l, r, j, hjl, hjr, hrn, hjmax', by omega, by omega⟩

lemma trim_interval_or_homogeneous {n : ℕ} (s : Fin n → ℕ) (T : ℕ) (hT : 1 ≤ T)
    (X : ℝ) (hTX : 2 * X * (T : ℝ) ≤ (n : ℝ)) :
    (∃ (m : ℕ) (idx : Fin m ↪o Fin n),
      IsMaxInduced s idx ∧ IsHomogeneous (s ∘ idx) ∧ X ≤ (m : ℝ)) ∨
    ∃ (l r : ℕ) (j : Fin n),
      l ≤ j.val ∧ j.val < r ∧ r ≤ n ∧
      (∀ i : Fin n, l ≤ i.val → i.val < r → s i ≤ s j) ∧
      T ≤ j.val - l ∧ T ≤ r - 1 - j.val := by
  let emptyEmb : Fin 0 ↪o Fin n := OrderEmbedding.ofStrictMono Fin.elim0 fun i => i.elim0
  exact trim_interval_aux s T hT X hTX n 0 n (by omega) (Nat.zero_le n) le_rfl
    0 emptyEmb
    (isMaxInduced_iff.mpr fun j => j.elim0)
    (fun i => i.elim0) (fun t => t.elim0) (fun h => by omega)
    0 emptyEmb
    (isMaxInduced_iff.mpr fun j => j.elim0)
    (fun i => i.elim0) (fun t => t.elim0) (fun h => by omega)
    (by simp)

/-! ### 3. Splitting Left-Property Permutations, Splicing, and Base Cases -/

private lemma card_Ioi_fin {a : ℕ} (x : Fin a) : (Finset.Ioi x).card = a - 1 - x.val := by
  have h : (Finset.Ioi x).card + (Finset.Iic x).card = a := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : Finset.Ioi x ∪ Finset.Iic x = Finset.univ := by
        ext y; simp [Finset.mem_Ioi, Finset.mem_Iic, lt_or_ge]
      rw [hu, Finset.card_fin]
    · rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_Ioi, Finset.mem_Iic] at h1 h2; exact not_lt_of_ge h2 h1
  rw [Fin.card_Iic] at h; omega

lemma leftPerm_split_bounds {a : ℕ} (ha : 0 < a) (L : Equiv.Perm (Fin a))
    (hL : HasLeftProperty L) :
    let kmax := L.symm ⟨a - 1, by omega⟩
    let a₂ := a - 1 - kmax.val
    (∀ i : Fin a, kmax.val < i.val → (L i).val < a₂) ∧
    (∀ i : Fin a, i.val < kmax.val → a₂ ≤ (L i).val ∧ (L i).val < a - 1) := by
  intro kmax a₂
  have hkmax : L kmax = ⟨a - 1, by omega⟩ := L.apply_symm_apply _
  have hgt : ∀ i j : Fin a, i < kmax → kmax < j → L j < L i := by
    intro i j hi hj
    have hle := (hasLeftProperty_iff.mp hL) ⟨0, ha⟩ ⟨a - 1, by omega⟩ kmax
      (Fin.mk_le_mk.mpr (Nat.zero_le _)) (Fin.mk_le_mk.mpr (by omega))
      (fun k _ _ => by rw [hkmax]; exact Fin.mk_le_mk.mpr (by omega))
      i j (Fin.mk_le_mk.mpr (Nat.zero_le _)) hi hj (Fin.mk_le_mk.mpr (by omega))
    exact lt_of_le_of_ne hle (fun heq => ne_of_lt (hi.trans hj) (L.injective heq).symm)
  have hlt_max : ∀ i : Fin a, i ≠ kmax → (L i).val < a - 1 := by
    intro i hi
    have hne : L i ≠ L kmax := fun h => hi (L.injective h)
    have hlt := (L i).isLt
    have : (L i).val ≠ a - 1 := fun h => hne (Fin.ext (by rw [hkmax]; exact h))
    omega
  constructor
  · intro j hj
    by_contra hge
    push Not at hge
    have himg : (Finset.Iic kmax).image L ⊆ Finset.Ioi (L j) := by
      intro y hy
      obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Iic] at hiA
      rw [Finset.mem_Ioi]
      rcases eq_or_lt_of_le hiA with rfl | hlt
      · rw [hkmax]; exact Fin.lt_def.mpr (hlt_max j (fun h => by subst h; omega))
      · exact hgt i j hlt hj
    have hle := (Finset.card_image_of_injective _ L.injective).symm.le.trans
      (Finset.card_le_card himg)
    rw [Fin.card_Iic, card_Ioi_fin] at hle
    omega
  · intro i hi
    refine ⟨?_, hlt_max i (fun h => by subst h; omega)⟩
    by_contra hlt
    push Not at hlt
    have himg : (Finset.Ioi kmax).image L ⊆ Finset.Iio (L i) := by
      intro y hy
      obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Ioi] at hjA
      exact Finset.mem_Iio.mpr (hgt i j hi hjA)
    have hle := (Finset.card_image_of_injective _ L.injective).symm.le.trans
      (Finset.card_le_card himg)
    rw [card_Ioi_fin, Fin.card_Iio] at hle
    omega

/-- The left sub-permutation obtained by splitting a left-property permutation `L` at its maximum
entry `a - 1`. -/
noncomputable def splitLeftL {a : ℕ} (ha : 0 < a) (L : Equiv.Perm (Fin a))
    (hL : HasLeftProperty L) : Equiv.Perm (Fin (L.symm ⟨a - 1, by omega⟩).val) :=
  let kmax := L.symm ⟨a - 1, by omega⟩
  let a₂ := a - 1 - kmax.val
  let hb := (leftPerm_split_bounds ha L hL).2
  let f : Fin kmax.val → Fin kmax.val := fun i =>
    ⟨(L ⟨i.val, by omega⟩).val - a₂, by have h := hb ⟨i.val, by omega⟩ i.isLt; omega⟩
  Equiv.ofBijective f <| (Finite.injective_iff_bijective).mp <| by
    intro i₁ i₂ heq
    have h1 := hb ⟨i₁.val, by omega⟩ i₁.isLt
    have h2 := hb ⟨i₂.val, by omega⟩ i₂.isLt
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    have hLeq : L ⟨i₁.val, by omega⟩ = L ⟨i₂.val, by omega⟩ := Fin.ext (by omega)
    have hidx := congrArg Fin.val (L.injective hLeq)
    exact Fin.ext hidx

/-- The right sub-permutation obtained by splitting a left-property permutation `L` at its maximum
entry `a - 1`. -/
noncomputable def splitLeftR {a : ℕ} (ha : 0 < a) (L : Equiv.Perm (Fin a))
    (hL : HasLeftProperty L) : Equiv.Perm (Fin (a - 1 - (L.symm ⟨a - 1, by omega⟩).val)) :=
  let kmax := L.symm ⟨a - 1, by omega⟩
  let hb := (leftPerm_split_bounds ha L hL).1
  let f : Fin (a - 1 - kmax.val) → Fin (a - 1 - kmax.val) := fun i =>
    ⟨(L ⟨kmax.val + 1 + i.val, by omega⟩).val,
      hb ⟨kmax.val + 1 + i.val, by omega⟩ (by dsimp; omega)⟩
  Equiv.ofBijective f <| (Finite.injective_iff_bijective).mp <| by
    intro i₁ i₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    have hLeq : L ⟨kmax.val + 1 + i₁.val, by omega⟩ = L ⟨kmax.val + 1 + i₂.val, by omega⟩ :=
      Fin.ext hv
    have hidx := congrArg Fin.val (L.injective hLeq)
    dsimp only at hidx
    exact Fin.ext (by omega)

lemma splitLeftL_hasLeftProperty {a : ℕ} (ha : 0 < a) (L : Equiv.Perm (Fin a))
    (hL : HasLeftProperty L) : HasLeftProperty (splitLeftL ha L hL) := by
  let kmax := L.symm ⟨a - 1, by omega⟩
  let emb : Fin kmax.val ↪o Fin a :=
    OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by omega⟩) fun _ _ h => h
  have hiso : IsOrderIsomorphic (L ∘ emb) (splitLeftL ha L hL) := by
    rw [isOrderIsomorphic_def]
    intro i j
    have hi := (leftPerm_split_bounds ha L hL).2 ⟨i.val, by omega⟩ i.isLt
    have hj := (leftPerm_split_bounds ha L hL).2 ⟨j.val, by omega⟩ j.isLt
    change (L ⟨i.val, by omega⟩).val < (L ⟨j.val, by omega⟩).val ↔
      (L ⟨i.val, by omega⟩).val - (a - 1 - kmax.val) <
      (L ⟨j.val, by omega⟩).val - (a - 1 - kmax.val)
    omega
  exact (IsOrderIsomorphic.hasLeftProperty_iff hiso).mp (hL.comp_strictMono L.injective emb)

lemma splitLeftR_hasLeftProperty {a : ℕ} (ha : 0 < a) (L : Equiv.Perm (Fin a))
    (hL : HasLeftProperty L) : HasLeftProperty (splitLeftR ha L hL) := by
  let kmax := L.symm ⟨a - 1, by omega⟩
  let emb : Fin (a - 1 - kmax.val) ↪o Fin a :=
    OrderEmbedding.ofStrictMono (fun i => ⟨kmax.val + 1 + i.val, by omega⟩) fun _ _ h => by
      change kmax.val + 1 + _ < kmax.val + 1 + _; omega
  have hiso : IsOrderIsomorphic (L ∘ emb) (splitLeftR ha L hL) := by
    rw [isOrderIsomorphic_def]
    intro i j; rfl
  exact (IsOrderIsomorphic.hasLeftProperty_iff hiso).mp (hL.comp_strictMono L.injective emb)

private lemma containsMaxInduced_pair {n : ℕ} (s : Fin n → ℕ) (P : Equiv.Perm (Fin 2))
    (i : Fin n) (hi : i.val + 1 < n)
    (hord : (s i < s ⟨i.val + 1, hi⟩ ↔ P 0 < P 1) ∧
            (s ⟨i.val + 1, hi⟩ < s i ↔ P 1 < P 0)) :
    ContainsMaxInducedPattern s P := by
  let emb : Fin 2 ↪o Fin n :=
    OrderEmbedding.ofStrictMono
      (fun k => if k = 0 then i else ⟨i.val + 1, hi⟩)
      (fun k₁ k₂ h12 => by
        fin_cases k₁ <;> fin_cases k₂
        · exact absurd h12 (lt_irrefl _)
        · exact Fin.lt_def.mpr (by dsimp; omega)
        · exact absurd h12 (by decide)
        · exact absurd h12 (lt_irrefl _))
  have hemb : ∀ k, emb k = if k = 0 then i else ⟨i.val + 1, hi⟩ := fun _ => rfl
  refine containsMaxInducedPattern_iff.mpr ⟨emb, ?_, ?_⟩
  · rw [isMaxInduced_iff]
    intro j hj r hr1 hr2
    have hj0 : j.val = 0 := by omega
    have h1 : emb j = i := by
      have : j = 0 := Fin.ext hj0; simp [hemb, this]
    have h2 : emb ⟨j.val + 1, hj⟩ = ⟨i.val + 1, hi⟩ := by
      have : (⟨j.val + 1, hj⟩ : Fin 2) ≠ 0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hemb, this]
    rw [h1] at hr1 ⊢; rw [h2] at hr2 ⊢
    rcases eq_or_lt_of_le (Fin.le_def.mp hr1) with h | h
    · rw [show r = i from Fin.ext h.symm]; exact le_max_left _ _
    · rw [show r = ⟨i.val + 1, hi⟩ from Fin.ext (by
        have h' := Fin.le_def.mp hr2; dsimp at h' ⊢; omega)]
      exact le_max_right _ _
  · rw [isOrderIsomorphic_def]
    intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂
    · simp
    · exact hord.1
    · exact hord.2
    · simp

/-- Base case of the dichotomy: any permutation of length `≤ 2` satisfies the dichotomy for every
exponent `0 < ε ≤ 1`. -/
lemma maxInduced_of_le_two {a n : ℕ} (ha : a ≤ 2) (P : Equiv.Perm (Fin a))
    (s : Fin n → ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ContainsMaxInducedPattern s P ∨
    ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
      IsMaxInduced s idx ∧ IsHomogeneous (s ∘ idx) ∧ (n : ℝ) ^ ε ≤ (m : ℝ) := by
  rcases a with _ | _ | _ | a
  · left
    exact containsMaxInducedPattern_iff.mpr
      ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0),
        isMaxInduced_iff.mpr (fun j => j.elim0),
        (isOrderIsomorphic_def _ _).mpr (fun i => i.elim0)⟩
  · rcases n with _ | n
    · right
      refine ⟨0, OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0),
        isMaxInduced_iff.mpr (fun j => j.elim0),
        isHomogeneous_iff.mpr (Or.inl fun i => i.elim0), ?_⟩
      simp [Real.zero_rpow (ne_of_gt hε0)]
    · left
      exact containsMaxInducedPattern_iff.mpr
        ⟨OrderEmbedding.ofStrictMono (fun _ => (0 : Fin (n + 1))) (fun i j h => by omega),
          isMaxInduced_iff.mpr (fun j hj => by omega),
          (isOrderIsomorphic_def _ _).mpr (fun i j => by
            have : i = j := Fin.ext (by omega); subst this; simp)⟩
  · by_cases hP : ContainsMaxInducedPattern s P
    · exact Or.inl hP
    · right
      refine ⟨n, RelEmbedding.refl (· ≤ ·), ?_, ?_, ?_⟩
      · rw [isMaxInduced_iff]
        intro j hj r hr1 hr2
        simp only [RelEmbedding.refl_apply] at hr1 hr2 ⊢
        rcases eq_or_lt_of_le (Fin.le_def.mp hr1) with h | h
        · rw [show r = j from Fin.ext h.symm]; exact le_max_left _ _
        · rw [show r = ⟨j.val + 1, hj⟩ from Fin.ext (by
            have h' := Fin.le_def.mp hr2; dsimp at h' ⊢; omega)]
          exact le_max_right _ _
      · have hne : P 0 ≠ P 1 := fun h => absurd (P.injective h) (by decide)
        rcases lt_or_gt_of_ne hne with hinc | hdec
        · have hstep : ∀ i : Fin n, ∀ hi : i.val + 1 < n, s ⟨i.val + 1, hi⟩ ≤ s i := by
            intro i hi; by_contra hlt; push Not at hlt
            exact hP (containsMaxInduced_pair s P i hi
              ⟨by simp [hinc, hlt], by simp [not_lt_of_gt hinc, not_lt_of_gt hlt]⟩)
          have hchain : ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d → s j ≤ s i := by
            intro d; induction d with
            | zero => intro i j hd; rw [show j = i from Fin.ext (by omega)]
            | succ d ihd =>
              intro i j hd
              have hprev : i.val + d < n := by omega
              have h1 := hstep ⟨i.val + d, hprev⟩ (by dsimp; omega)
              rw [show (⟨(⟨i.val + d, hprev⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = j
                from Fin.ext (by dsimp; omega)] at h1
              exact h1.trans (ihd i ⟨i.val + d, hprev⟩ rfl)
          rw [isHomogeneous_iff]; right
          intro i j hij
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
          exact hchain d i j hd
        · have hstep : ∀ i : Fin n, ∀ hi : i.val + 1 < n, s i ≤ s ⟨i.val + 1, hi⟩ := by
            intro i hi; by_contra hlt; push Not at hlt
            exact hP (containsMaxInduced_pair s P i hi
              ⟨by simp [not_lt_of_gt hdec, not_lt_of_gt hlt], by simp [hdec, hlt]⟩)
          have hchain : ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d → s i ≤ s j := by
            intro d; induction d with
            | zero => intro i j hd; rw [show j = i from Fin.ext (by omega)]
            | succ d ihd =>
              intro i j hd
              have hprev : i.val + d < n := by omega
              have h1 := hstep ⟨i.val + d, hprev⟩ (by dsimp; omega)
              rw [show (⟨(⟨i.val + d, hprev⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = j
                from Fin.ext (by dsimp; omega)] at h1
              exact (ihd i ⟨i.val + d, hprev⟩ rfl).trans h1
          rw [isHomogeneous_iff]; left
          intro i j hij
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
          exact hchain d i j hd
      · rcases n with _ | n
        · simp [Real.zero_rpow (ne_of_gt hε0)]
        · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          calc ((n + 1 : ℕ) : ℝ) ^ ε ≤ ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1 hε1
            _ = ((n + 1 : ℕ) : ℝ) := Real.rpow_one _
  · omega


/-- Splicing a max-induced copy of `splitLeftL` in `A`, the maximum `j`, and a max-induced copy
of `splitLeftR` in `B` yields a max-induced copy of `L` in `s`. -/
lemma splice_leftPerm {a n : ℕ} (ha : 0 < a) (L : Equiv.Perm (Fin a))
    (hL : HasLeftProperty L) (s : Fin n → ℕ) (l r : ℕ) (j : Fin n)
    (hjl : l ≤ j.val) (hjr : j.val < r)
    (hjmax : ∀ i : Fin n, l ≤ i.val → i.val < r → s i ≤ s j)
    (fA : Fin (L.symm ⟨a - 1, by omega⟩).val ↪o Fin n)
    (fB : Fin (a - 1 - (L.symm ⟨a - 1, by omega⟩).val) ↪o Fin n)
    (hfA_max : IsMaxInduced s fA) (hfB_max : IsMaxInduced s fB)
    (hfA_iso : IsOrderIsomorphic (s ∘ fA) (splitLeftL ha L hL))
    (hfB_iso : IsOrderIsomorphic (s ∘ fB) (splitLeftR ha L hL))
    (hfA_rng : ∀ i, l ≤ (fA i).val ∧ (fA i).val < j.val)
    (hfB_rng : ∀ i, j.val < (fB i).val ∧ (fB i).val < r)
    (hval_Aj : ∀ i, s (fA i) < s j)
    (hval_Bj : ∀ i, s (fB i) < s j)
    (hval_BA : ∀ i₁ i₂, s (fB i₂) < s (fA i₁)) :
    ContainsMaxInducedPattern s L := by
  let kmax := L.symm ⟨a - 1, by omega⟩
  let a₁ := kmax.val
  let a₂ := a - 1 - kmax.val
  have hkmax : L kmax = ⟨a - 1, by omega⟩ := L.apply_symm_apply _
  have hbounds := leftPerm_split_bounds ha L hL
  let fFun : Fin a → Fin n := fun i =>
    if h1 : i.val < a₁ then fA ⟨i.val, h1⟩
    else if h2 : i.val = a₁ then j
    else fB ⟨i.val - a₁ - 1, by omega⟩
  let f : Fin a ↪o Fin n := OrderEmbedding.ofStrictMono fFun fun i₁ i₂ h12 => by
    dsimp only [fFun]
    split_ifs with h1 h2 h2' h1' h2 h2' h2 h2'
    · exact fA.strictMono h12
    · exact Fin.lt_def.mpr (hfA_rng ⟨i₁.val, h1⟩).2
    · exact Fin.lt_def.mpr ((hfA_rng ⟨i₁.val, h1⟩).2.trans (hfB_rng _).1)
    · omega
    · omega
    · exact Fin.lt_def.mpr (hfB_rng _).1
    · omega
    · omega
    · exact fB.strictMono (by change i₁.val - a₁ - 1 < i₂.val - a₁ - 1; omega)
  have hf : ∀ x, f x = fFun x := fun _ => rfl
  refine containsMaxInducedPattern_iff.mpr ⟨f, ?_, ?_⟩
  · rw [isMaxInduced_iff]
    intro i hi x hx1 hx2
    by_cases hlt1 : i.val + 1 < a₁
    · have hlt0 : i.val < a₁ := by omega
      have h1 : f i = fA ⟨i.val, hlt0⟩ := by simp [hf, fFun, hlt0]
      have h2 : f ⟨i.val + 1, hi⟩ = fA ⟨i.val + 1, hlt1⟩ := by simp [hf, fFun, hlt1]
      rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
      exact (isMaxInduced_iff.mp hfA_max) ⟨i.val, hlt0⟩ hlt1 x hx1 hx2
    · by_cases heq1 : i.val + 1 = a₁
      · have hlt0 : i.val < a₁ := by omega
        have h1 : f i = fA ⟨i.val, hlt0⟩ := by simp [hf, fFun, hlt0]
        have h2 : f ⟨i.val + 1, hi⟩ = j := by simp [hf, fFun, heq1]
        rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
        have hxl : l ≤ x.val := le_trans (hfA_rng _).1 hx1
        have hxr : x.val < r := lt_of_le_of_lt hx2 hjr
        exact (hjmax x hxl hxr).trans (le_max_right _ _)
      · by_cases heq0 : i.val = a₁
        · have h1 : f i = j := by simp [hf, fFun, heq0]
          have h2 : f ⟨i.val + 1, hi⟩ = fB ⟨0, by omega⟩ := by
            simp only [hf, fFun, show ¬ (i.val + 1 < a₁) by omega,
              show i.val + 1 ≠ a₁ by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
          have hxl : l ≤ x.val := le_trans hjl hx1
          have hxr : x.val < r := lt_of_le_of_lt hx2 (hfB_rng _).2
          exact (hjmax x hxl hxr).trans (le_max_left _ _)
        · have h1 : f i = fB ⟨i.val - a₁ - 1, by omega⟩ := by
            simp [hf, fFun, show ¬ (i.val < a₁) by omega, heq0]
          have h2 : f ⟨i.val + 1, hi⟩ = fB ⟨i.val - a₁, by omega⟩ := by
            simp only [hf, fFun, show ¬ (i.val + 1 < a₁) by omega, heq1, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [h1] at hx1 ⊢; rw [h2] at hx2 ⊢
          have hm := (isMaxInduced_iff.mp hfB_max) ⟨i.val - a₁ - 1, by omega⟩ (by dsimp; omega)
            x hx1 (by convert hx2 using 2; exact Fin.ext (by dsimp; omega))
          convert hm using 2
          congr 2; exact Fin.ext (by dsimp; omega)
  · rw [isOrderIsomorphic_def]
    intro i₁ i₂
    simp only [Function.comp_apply, hf, fFun]
    split_ifs with h1 h2 h2' h1' h2 h2' h2 h2'
    · have hA := (isOrderIsomorphic_def _ _).mp hfA_iso ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩
      simp only [Function.comp_apply] at hA
      rw [hA]
      have hb1 := hbounds.2 i₁ h1
      have hb2 := hbounds.2 i₂ h2
      change (L i₁).val - a₂ < (L i₂).val - a₂ ↔ (L i₁).val < (L i₂).val
      omega
    · have hi2 : i₂ = kmax := Fin.ext h2'
      have hb1 := hbounds.2 i₁ h1
      rw [hi2, hkmax]
      exact ⟨fun _ => Fin.mk_lt_mk.mpr hb1.2, fun _ => hval_Aj ⟨i₁.val, h1⟩⟩
    · have hb1 := hbounds.2 i₁ h1
      have hb2 := hbounds.1 i₂ (by omega)
      have hs : ¬ s (fA ⟨i₁.val, h1⟩) < s (fB ⟨i₂.val - a₁ - 1, by omega⟩) :=
        not_lt_of_gt (hval_BA ⟨i₁.val, h1⟩ ⟨i₂.val - a₁ - 1, by omega⟩)
      have hLlt : ¬ L i₁ < L i₂ := by
        change ¬ (L i₁).val < (L i₂).val; omega
      exact ⟨fun h => (hs h).elim, fun h => (hLlt h).elim⟩
    · have hi1 : i₁ = kmax := Fin.ext h1'
      have hb2 := hbounds.2 i₂ h2
      rw [hi1, hkmax]
      have hs : ¬ s j < s (fA ⟨i₂.val, h2⟩) := not_lt_of_gt (hval_Aj ⟨i₂.val, h2⟩)
      have hLlt : ¬ (⟨a - 1, by omega⟩ : Fin a) < L i₂ := by
        change ¬ a - 1 < (L i₂).val; omega
      exact ⟨fun h => (hs h).elim, fun h => (hLlt h).elim⟩
    · have hEq : i₁ = i₂ := Fin.ext (by omega)
      subst hEq; simp
    · have hi1 : i₁ = kmax := Fin.ext h1'
      have hb2 := hbounds.1 i₂ (by omega)
      rw [hi1, hkmax]
      have hs : ¬ s j < s (fB ⟨i₂.val - a₁ - 1, by omega⟩) :=
        not_lt_of_gt (hval_Bj ⟨i₂.val - a₁ - 1, by omega⟩)
      have hLlt : ¬ (⟨a - 1, by omega⟩ : Fin a) < L i₂ := by
        change ¬ a - 1 < (L i₂).val; omega
      exact ⟨fun h => (hs h).elim, fun h => (hLlt h).elim⟩
    · have hb1 := hbounds.1 i₁ (by omega)
      have hb2 := hbounds.2 i₂ h2
      exact ⟨fun _ => Fin.lt_def.mpr (by omega),
        fun _ => hval_BA ⟨i₂.val, h2⟩ ⟨i₁.val - a₁ - 1, by omega⟩⟩
    · have hi2 : i₂ = kmax := Fin.ext h2'
      have hb1 := hbounds.1 i₁ (by omega)
      rw [hi2, hkmax]
      exact ⟨fun _ => Fin.lt_def.mpr (by dsimp; omega),
        fun _ => hval_Bj ⟨i₁.val - a₁ - 1, by omega⟩⟩
    · have hB := (isOrderIsomorphic_def _ _).mp hfB_iso
        ⟨i₁.val - a₁ - 1, by omega⟩ ⟨i₂.val - a₁ - 1, by omega⟩
      simp only [Function.comp_apply] at hB
      rw [hB]
      have heq1 : (⟨a₁ + 1 + (i₁.val - a₁ - 1), by omega⟩ : Fin a) = i₁ :=
        Fin.ext (by dsimp; omega)
      have heq2 : (⟨a₁ + 1 + (i₂.val - a₁ - 1), by omega⟩ : Fin a) = i₂ :=
        Fin.ext (by dsimp; omega)
      change (L ⟨a₁ + 1 + (i₁.val - a₁ - 1), by omega⟩).val <
        (L ⟨a₁ + 1 + (i₂.val - a₁ - 1), by omega⟩).val ↔ (L i₁).val < (L i₂).val
      rw [heq1, heq2]


end Papers.arxiv_2202_14032

end
