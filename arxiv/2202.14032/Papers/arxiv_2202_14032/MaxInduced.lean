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

public import Papers.arxiv_2202_14032.Defs
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Max-Induced Subsequences and Erdős–Hajnal Characterization (`arXiv:2202.14032v2`, §2.1)

Formalizes the monotonic subsequence and max-induced pattern theory of Section 2.1 of
Dubroff–Girão–Hurley–Yap (`arXiv:2202.14032v2`):

* Characterizations of `HasLeftProperty` (`132`-avoiding permutations via
  `hasLeftProperty_iff_avoidsPattern_perm132`), `HasRightProperty` (`231`-avoiding permutations
  via `hasRightProperty_iff_avoidsPattern_perm231`), `HasUniqueLocalMin`, and reversal symmetry
  (`reversePerm`), together with `pattern132` and `pattern231`.
* Lemma `231_avoiding` (`exists_perm_avoiding_231`, with max-induced consequence
  `exists_perm_avoiding_231_maxInduced`): explicit recursive `231`-avoiding permutations
  `avoidingSeq k` of length `2 ^ (k + 1) - 1` with no max-induced monotonic (homogeneous)
  subsequence of length `> k + 1`.
* Downstream modules `MaxInducedEH.lean` and `MaxInducedCatalan.lean` build on these predicates
  and Lemma `231_avoiding` to prove Theorem `thm:indEHfam`, Corollary `cor: maxEH`, and
  Corollary `cat`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### 1. Basic API for Left/Right Property, Unique Local Minimum, and Reversal -/

/-- The permutation pattern `(2, 3, 1)` represented in 0-based `ℕ` values as `![1, 2, 0]`. -/
def pattern231 : Fin 3 → ℕ := ![1, 2, 0]

/-- Unfolding lemma for `pattern231`. -/
lemma pattern231_def : pattern231 = ![1, 2, 0] := by rfl

/-- Evaluation of `pattern231` at `0`. -/
@[simp]
lemma pattern231_zero : pattern231 0 = 1 := by rfl

/-- Evaluation of `pattern231` at `1`. -/
@[simp]
lemma pattern231_one : pattern231 1 = 2 := by rfl

/-- Evaluation of `pattern231` at `2`. -/
@[simp]
lemma pattern231_two : pattern231 2 = 0 := by rfl

/-- The permutation pattern `(1, 3, 2)` represented in 0-based `ℕ` values as `![0, 2, 1]`. -/
def pattern132 : Fin 3 → ℕ := ![0, 2, 1]

/-- Unfolding lemma for `pattern132`. -/
lemma pattern132_def : pattern132 = ![0, 2, 1] := by rfl

/-- Evaluation of `pattern132` at `0`. -/
@[simp]
lemma pattern132_zero : pattern132 0 = 0 := by rfl

/-- Evaluation of `pattern132` at `1`. -/
@[simp]
lemma pattern132_one : pattern132 1 = 2 := by rfl

/-- Evaluation of `pattern132` at `2`. -/
@[simp]
lemma pattern132_two : pattern132 2 = 1 := by rfl

/-- Order-isomorphism preserves `≤` on linear orders. -/
private lemma IsOrderIsomorphic.le_iff {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : ι → α} {b : ι → β} (h : IsOrderIsomorphic a b) (i j : ι) :
    a i ≤ a j ↔ b i ≤ b j := by
  rw [← not_lt, ← not_lt, (isOrderIsomorphic_def a b).mp h j i]

/-- Order-isomorphism preserves equality on linear orders. -/
private lemma IsOrderIsomorphic.eq_iff {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : ι → α} {b : ι → β} (h : IsOrderIsomorphic a b) (i j : ι) :
    a i = a j ↔ b i = b j := by
  simp only [le_antisymm_iff, IsOrderIsomorphic.le_iff h]

/-- Order-isomorphism preserves injectivity on linear orders. -/
lemma IsOrderIsomorphic.injective_iff {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : ι → α} {b : ι → β} (h : IsOrderIsomorphic a b) :
    Function.Injective a ↔ Function.Injective b := by
  constructor <;> intro hinj i j hij
  · exact hinj ((IsOrderIsomorphic.eq_iff h i j).mpr hij)
  · exact hinj ((IsOrderIsomorphic.eq_iff h i j).mp hij)

/-- Order-isomorphism invariance of `HasLeftProperty`. -/
lemma IsOrderIsomorphic.hasLeftProperty_iff {m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {p : Fin m → α} {q : Fin m → β}
    (h : IsOrderIsomorphic p q) :
    HasLeftProperty p ↔ HasLeftProperty q := by
  simp only [Papers.arxiv_2202_14032.hasLeftProperty_iff, IsOrderIsomorphic.le_iff h]

/-- Order-isomorphism invariance of `HasRightProperty`. -/
lemma IsOrderIsomorphic.hasRightProperty_iff {m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {p : Fin m → α} {q : Fin m → β}
    (h : IsOrderIsomorphic p q) :
    HasRightProperty p ↔ HasRightProperty q := by
  simp only [Papers.arxiv_2202_14032.hasRightProperty_iff, IsOrderIsomorphic.le_iff h]

/-- Order-isomorphism invariance of `ContainsMaxInducedPattern` in the pattern argument. -/
lemma IsOrderIsomorphic.containsMaxInducedPattern_iff_right {n m : ℕ} {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {a : Fin n → α} {p : Fin m → β}
    {q : Fin m → γ} (h : IsOrderIsomorphic p q) :
    ContainsMaxInducedPattern a p ↔ ContainsMaxInducedPattern a q := by
  simp only [containsMaxInducedPattern_iff]
  exact ⟨fun ⟨idx, hm, hi⟩ => ⟨idx, hm, hi.trans h⟩,
    fun ⟨idx, hm, hi⟩ => ⟨idx, hm, hi.trans h.symm⟩⟩

/-- Order-isomorphism invariance of `ContainsMaxInducedPattern` in the host sequence. -/
lemma IsOrderIsomorphic.containsMaxInducedPattern_iff_left {n m : ℕ} {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {a : Fin n → α} {b : Fin n → β}
    {p : Fin m → γ} (h : IsOrderIsomorphic a b) :
    ContainsMaxInducedPattern a p ↔ ContainsMaxInducedPattern b p := by
  have hmax : ∀ idx : Fin m ↪o Fin n, IsMaxInduced a idx ↔ IsMaxInduced b idx := by
    intro idx
    simp only [isMaxInduced_iff, le_max_iff, IsOrderIsomorphic.le_iff h]
  simp only [containsMaxInducedPattern_iff]
  exact ⟨fun ⟨idx, hm, hi⟩ => ⟨idx, (hmax idx).mp hm, (h.symm.comp idx).trans hi⟩,
    fun ⟨idx, hm, hi⟩ => ⟨idx, (hmax idx).mpr hm, (h.comp idx).trans hi⟩⟩

/-- Order-isomorphism between `p : Fin m → Fin k` and its `ℕ`-valued coercion
`fun i => (p i).val`. -/
lemma isOrderIsomorphic_finVal {m k : ℕ} (p : Fin m → Fin k) :
    IsOrderIsomorphic (fun i => (p i).val) p := by
  rw [isOrderIsomorphic_def]
  intro i j
  rfl

/-- `HasRightProperty p` holds for an injective sequence `p` iff `p` avoids `(2, 3, 1)` as an
ordinary subsequence. -/
lemma hasRightProperty_iff_avoids_231 {m : ℕ} {α : Type*} [LinearOrder α]
    {p : Fin m → α} (hp : Function.Injective p) :
    HasRightProperty p ↔ ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧ p k < p i ∧ p i < p j := by
  rw [hasRightProperty_iff]
  constructor
  · rintro hR ⟨i, j, k, hij, hjk, hki, hijp⟩
    let S : Finset (Fin m) := Finset.Icc i k
    have hSne : S.Nonempty := ⟨i, Finset.left_mem_Icc.mpr (hij.trans hjk).le⟩
    obtain ⟨mIdx, hmS, hmMax⟩ := S.exists_max_image p hSne
    have hm_le : i ≤ mIdx ∧ mIdx ≤ k := Finset.mem_Icc.mp hmS
    have hpm : p j ≤ p mIdx := hmMax j (Finset.mem_Icc.mpr ⟨hij.le, hjk.le⟩)
    have hi_lt_m : i < mIdx := by
      rcases eq_or_lt_of_le hm_le.1 with rfl | hlt
      · exact (not_lt_of_ge hpm hijp).elim
      · exact hlt
    have hm_lt_k : mIdx < k := by
      rcases eq_or_lt_of_le hm_le.2 with rfl | hlt
      · exact (not_lt_of_ge hpm (hki.trans hijp)).elim
      · exact hlt
    have hle := hR i k mIdx hm_le.1 hm_le.2
      (fun t ht1 ht2 => hmMax t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩))
      i k le_rfl hi_lt_m hm_lt_k le_rfl
    exact not_lt_of_ge hle hki
  · intro hno l r mIdx hlm hmr hmax i j hli him hmj hjr
    by_contra hlt
    push Not at hlt
    have hi_le : p i ≤ p mIdx := hmax i hli (him.le.trans hmr)
    have hi_lt : p i < p mIdx := lt_of_le_of_ne hi_le (fun heq => ne_of_lt him (hp heq))
    exact hno ⟨i, mIdx, j, him, hmj, hlt, hi_lt⟩

/-- `HasLeftProperty p` holds for an injective sequence `p` iff `p` avoids `(1, 3, 2)` as an
ordinary subsequence. -/
lemma hasLeftProperty_iff_avoids_132 {m : ℕ} {α : Type*} [LinearOrder α]
    {p : Fin m → α} (hp : Function.Injective p) :
    HasLeftProperty p ↔ ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧ p i < p k ∧ p k < p j := by
  rw [hasLeftProperty_iff]
  constructor
  · rintro hL ⟨i, j, k, hij, hjk, hik, hkj⟩
    let S : Finset (Fin m) := Finset.Icc i k
    have hSne : S.Nonempty := ⟨i, Finset.left_mem_Icc.mpr (hij.trans hjk).le⟩
    obtain ⟨mIdx, hmS, hmMax⟩ := S.exists_max_image p hSne
    have hm_le : i ≤ mIdx ∧ mIdx ≤ k := Finset.mem_Icc.mp hmS
    have hpm : p j ≤ p mIdx := hmMax j (Finset.mem_Icc.mpr ⟨hij.le, hjk.le⟩)
    have hi_lt_m : i < mIdx := by
      rcases eq_or_lt_of_le hm_le.1 with rfl | hlt
      · exact (not_lt_of_ge hpm (hik.trans hkj)).elim
      · exact hlt
    have hm_lt_k : mIdx < k := by
      rcases eq_or_lt_of_le hm_le.2 with rfl | hlt
      · exact (not_lt_of_ge hpm hkj).elim
      · exact hlt
    have hle := hL i k mIdx hm_le.1 hm_le.2
      (fun t ht1 ht2 => hmMax t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩))
      i k le_rfl hi_lt_m hm_lt_k le_rfl
    exact not_lt_of_ge hle hik
  · intro hno l r mIdx hlm hmr hmax i j hli him hmj hjr
    by_contra hlt
    push Not at hlt
    have hj_le : p j ≤ p mIdx := hmax j (hlm.trans hmj.le) hjr
    have hj_lt : p j < p mIdx := lt_of_le_of_ne hj_le (fun heq => ne_of_gt hmj (hp heq))
    exact hno ⟨i, mIdx, j, him, hmj, hlt, hj_lt⟩

/-- A permutation has `HasLeftProperty` iff it avoids `PatternPerm.perm132`. -/
theorem hasLeftProperty_iff_avoidsPattern_perm132 {m : ℕ} (p : Equiv.Perm (Fin m)) :
    HasLeftProperty p ↔ p.AvoidsPattern PatternPerm.perm132 := by
  rw [hasLeftProperty_iff_avoids_132 p.injective, Equiv.Perm.avoidsPattern_perm132_iff p]
  constructor
  · intro h i j k hij hjk ⟨hik, hkj⟩
    exact h ⟨i, j, k, hij, hjk, hik, hkj⟩
  · rintro h ⟨i, j, k, hij, hjk, hik, hkj⟩
    exact h i j k hij hjk ⟨hik, hkj⟩

/-- A permutation has `HasRightProperty` iff it avoids `PatternPerm.perm231`. -/
theorem hasRightProperty_iff_avoidsPattern_perm231 {m : ℕ} (p : Equiv.Perm (Fin m)) :
    HasRightProperty p ↔ p.AvoidsPattern PatternPerm.perm231 := by
  rw [hasRightProperty_iff_avoids_231 p.injective, Equiv.Perm.avoidsPattern_perm231_iff p]
  constructor
  · intro h i j k hij hjk ⟨hki, hijp⟩
    exact h ⟨i, j, k, hij, hjk, hki, hijp⟩
  · rintro h ⟨i, j, k, hij, hjk, hki, hijp⟩
    exact h i j k hij hjk ⟨hki, hijp⟩

/-- A permutation has both the left and right properties iff it has a unique local minimum. -/
lemma hasLeftProperty_and_hasRightProperty_iff_hasUniqueLocalMin {m : ℕ}
    (p : Equiv.Perm (Fin m)) :
    HasLeftProperty p ∧ HasRightProperty p ↔ HasUniqueLocalMin p := by
  rw [hasUniqueLocalMin_iff]
  constructor
  · rintro ⟨hL, hR⟩
    rcases m with _ | m
    · exact Or.inl rfl
    · right
      let idx : Fin (m + 1) := p.symm ⟨0, Nat.succ_pos m⟩
      refine ⟨idx, ?_, ?_⟩
      · intro i j hij hjidx
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · by_contra hgt
          push Not at hgt
          rcases eq_or_lt_of_le hjidx with rfl | hjlt
          · have h0 : p idx = ⟨0, Nat.succ_pos m⟩ := p.apply_symm_apply _
            have : (p i).val < (p idx).val := hgt
            rw [h0] at this
            exact Nat.not_lt_zero _ this
          · have h0 : p idx = ⟨0, Nat.succ_pos m⟩ := p.apply_symm_apply _
            have hki : p idx < p i := by
              have hne : p idx ≠ p i := fun heq => ne_of_lt (hlt.trans hjlt) (p.injective heq).symm
              exact lt_of_le_of_ne (by rw [h0]; exact Fin.zero_le _) hne
            exact (hasRightProperty_iff_avoids_231 p.injective).mp hR
              ⟨i, j, idx, hlt, hjlt, hki, hgt⟩
      · intro i j hidx hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · by_contra hgt
          push Not at hgt
          rcases eq_or_lt_of_le hidx with rfl | hilt
          · have h0 : p idx = ⟨0, Nat.succ_pos m⟩ := p.apply_symm_apply _
            have : (p j).val < (p idx).val := hgt
            rw [h0] at this
            exact Nat.not_lt_zero _ this
          · have h0 : p idx = ⟨0, Nat.succ_pos m⟩ := p.apply_symm_apply _
            have hkj : p idx < p j := by
              have hne : p idx ≠ p j := fun heq => ne_of_lt (hilt.trans hlt) (p.injective heq)
              exact lt_of_le_of_ne (by rw [h0]; exact Fin.zero_le _) hne
            exact (hasLeftProperty_iff_avoids_132 p.injective).mp hL
              ⟨idx, i, j, hilt, hlt, hkj, hgt⟩
  · rintro (rfl | ⟨idx, hdec, hinc⟩)
    · exact ⟨hasLeftProperty_iff.mpr fun l => l.elim0, hasRightProperty_iff.mpr fun l => l.elim0⟩
    · constructor
      · rw [hasLeftProperty_iff_avoids_132 p.injective]
        rintro ⟨i, j, k, hij, hjk, hik, hkj⟩
        by_cases hj : j ≤ idx
        · exact not_lt_of_ge (hdec i j hij.le hj) (hik.trans hkj)
        · push Not at hj
          exact not_lt_of_ge (hinc j k hj.le hjk.le) hkj
      · rw [hasRightProperty_iff_avoids_231 p.injective]
        rintro ⟨i, j, k, hij, hjk, hki, hijp⟩
        by_cases hj : j ≤ idx
        · exact not_lt_of_ge (hdec i j hij.le hj) hijp
        · push Not at hj
          exact not_lt_of_ge (hinc j k hj.le hjk.le) (hki.trans hijp)

/-- Reversal of a permutation `p : Equiv.Perm (Fin m)` obtained by reversing its input indices. -/
def reversePerm {m : ℕ} (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  Fin.revPerm.trans p

/-- Evaluation formula for `reversePerm`. -/
@[simp]
lemma reversePerm_apply {m : ℕ} (p : Equiv.Perm (Fin m)) (i : Fin m) :
    reversePerm p i = p (Fin.rev i) := by rfl

/-- `reversePerm` is an involution. -/
@[simp]
lemma reversePerm_reversePerm {m : ℕ} (p : Equiv.Perm (Fin m)) :
    reversePerm (reversePerm p) = p := by
  ext i
  simp [Fin.rev_rev]

/-- `reversePerm` is injective. -/
lemma reversePerm_injective {m : ℕ} : Function.Injective (@reversePerm m) :=
  Function.LeftInverse.injective reversePerm_reversePerm

/-- Reversing a sequence swaps `HasLeftProperty` and `HasRightProperty`. -/
lemma hasLeftProperty_rev_iff {m : ℕ} {α : Type*} [LinearOrder α] (p : Fin m → α) :
    HasLeftProperty (p ∘ Fin.rev) ↔ HasRightProperty p := by
  simp only [hasLeftProperty_iff, hasRightProperty_iff, Function.comp_apply]
  constructor
  · intro hL l r mIdx hlm hmr hmax i j hli him hmj hjr
    have hrev := hL (Fin.rev r) (Fin.rev l) (Fin.rev mIdx)
      (Fin.rev_le_rev.mpr hmr) (Fin.rev_le_rev.mpr hlm)
      (fun k hk1 hk2 => by
        rw [Fin.rev_rev]
        exact hmax (Fin.rev k) (Fin.rev_le_rev.mp (by simpa using hk2))
          (Fin.rev_le_rev.mp (by simpa using hk1)))
      (Fin.rev j) (Fin.rev i)
      (Fin.rev_le_rev.mpr hjr) (Fin.rev_lt_rev.mpr hmj)
      (Fin.rev_lt_rev.mpr him) (Fin.rev_le_rev.mpr hli)
    simpa [Fin.rev_rev] using hrev
  · intro hR l r mIdx hlm hmr hmax i j hli him hmj hjr
    exact hR (Fin.rev r) (Fin.rev l) (Fin.rev mIdx)
      (Fin.rev_le_rev.mpr hmr) (Fin.rev_le_rev.mpr hlm)
      (fun k hk1 hk2 => by
        have hk := hmax (Fin.rev k) (Fin.rev_le_rev.mp (by simpa using hk2))
          (Fin.rev_le_rev.mp (by simpa using hk1))
        simpa [Fin.rev_rev] using hk)
      (Fin.rev j) (Fin.rev i)
      (Fin.rev_le_rev.mpr hjr) (Fin.rev_lt_rev.mpr hmj)
      (Fin.rev_lt_rev.mpr him) (Fin.rev_le_rev.mpr hli)

/-- Reversing a permutation swaps `HasLeftProperty` and `HasRightProperty`. -/
lemma hasLeftProperty_reversePerm_iff {m : ℕ} (p : Equiv.Perm (Fin m)) :
    HasLeftProperty (reversePerm p) ↔ HasRightProperty p :=
  hasLeftProperty_rev_iff p

/-- Reversing a permutation swaps `HasRightProperty` and `HasLeftProperty`. -/
lemma hasRightProperty_reversePerm_iff {m : ℕ} (p : Equiv.Perm (Fin m)) :
    HasRightProperty (reversePerm p) ↔ HasLeftProperty p := by
  rw [← hasLeftProperty_reversePerm_iff, reversePerm_reversePerm]

/-- Reversing an order embedding `idx : Fin m ↪o Fin n` yields an order embedding. -/
private def revEmb {n m : ℕ} (idx : Fin m ↪o Fin n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => Fin.rev (idx (Fin.rev i))) fun _ _ hij =>
    Fin.rev_lt_rev.mpr (idx.strictMono (Fin.rev_lt_rev.mpr hij))

private lemma revEmb_apply {n m : ℕ} (idx : Fin m ↪o Fin n) (i : Fin m) :
    revEmb idx i = Fin.rev (idx (Fin.rev i)) := rfl

private lemma isMaxInduced_rev_iff {n m : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (idx : Fin m ↪o Fin n) :
    IsMaxInduced (a ∘ Fin.rev) (revEmb idx) ↔ IsMaxInduced a idx := by
  simp only [isMaxInduced_iff, Function.comp_apply, revEmb_apply, Fin.rev_rev]
  constructor
  · intro h j hj r hr1 hr2
    let j' : Fin m := ⟨m - 1 - (j.val + 1), by omega⟩
    have hj' : j'.val + 1 < m := by simp [j']; omega
    have h1 : Fin.rev j' = ⟨j.val + 1, hj⟩ := by
      ext; simp [j', Fin.val_rev]; omega
    have h2 : Fin.rev ⟨j'.val + 1, hj'⟩ = j := by
      ext; simp [j', Fin.val_rev]; omega
    have hstep := h j' hj' (Fin.rev r)
      (by rw [h1]; exact Fin.rev_le_rev.mpr hr2)
      (by rw [h2]; exact Fin.rev_le_rev.mpr hr1)
    rw [h1, h2, Fin.rev_rev, max_comm] at hstep
    exact hstep
  · intro h j hj r hr1 hr2
    let j' : Fin m := ⟨m - 1 - (j.val + 1), by omega⟩
    have hj' : j'.val + 1 < m := by simp [j']; omega
    have h1 : j' = Fin.rev ⟨j.val + 1, hj⟩ := by
      ext; simp [j', Fin.val_rev]; omega
    have h2 : (⟨j'.val + 1, hj'⟩ : Fin m) = Fin.rev j := by
      ext; simp [j', Fin.val_rev]; omega
    have hstep := h j' hj' (Fin.rev r)
      (by rw [h1]; exact Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hr2))
      (by rw [h2]; exact Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hr1))
    rw [h2, h1, max_comm] at hstep
    exact hstep

/-- Reversal invariance of `ContainsMaxInducedPattern`. -/
lemma containsMaxInducedPattern_rev_iff {n m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] (a : Fin n → α) (p : Fin m → β) :
    ContainsMaxInducedPattern (a ∘ Fin.rev) (p ∘ Fin.rev) ↔ ContainsMaxInducedPattern a p := by
  simp only [containsMaxInducedPattern_iff]
  constructor
  · rintro ⟨idx, hm, hi⟩
    refine ⟨revEmb idx, ?_, ?_⟩
    · have hrev : revEmb (revEmb idx) = idx := by
        ext i; simp [revEmb_apply, Fin.rev_rev]
      rw [← isMaxInduced_rev_iff]
      simpa [hrev] using hm
    · rw [isOrderIsomorphic_def] at hi ⊢
      intro i j
      simpa [revEmb_apply, Fin.rev_rev] using hi (Fin.rev i) (Fin.rev j)
  · rintro ⟨idx, hm, hi⟩
    refine ⟨revEmb idx, (isMaxInduced_rev_iff a idx).mpr hm, ?_⟩
    rw [isOrderIsomorphic_def] at hi ⊢
    intro i j
    simpa [revEmb_apply, Fin.rev_rev] using hi (Fin.rev i) (Fin.rev j)

/-- Reversing a homogeneous sequence keeps it homogeneous. -/
lemma isHomogeneous_rev_iff {n : ℕ} {α : Type*} [LinearOrder α] (a : Fin n → α) :
    IsHomogeneous (a ∘ Fin.rev) ↔ IsHomogeneous a := by
  simp only [isHomogeneous_iff, Monotone, Antitone, Function.comp_apply]
  constructor
  · rintro (h | h)
    · right; intro i j hij; simpa [Fin.rev_rev] using h (Fin.rev_le_rev.mpr hij)
    · left; intro i j hij; simpa [Fin.rev_rev] using h (Fin.rev_le_rev.mpr hij)
  · rintro (h | h)
    · right; intro i j hij; exact h (Fin.rev_le_rev.mpr hij)
    · left; intro i j hij; exact h (Fin.rev_le_rev.mpr hij)

/-- `HasRightProperty` is inherited by every subsequence. -/
lemma HasRightProperty.comp_strictMono {n m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (ha : HasRightProperty a) (hinj : Function.Injective a)
    (idx : Fin m ↪o Fin n) :
    HasRightProperty (a ∘ idx) := by
  rw [hasRightProperty_iff_avoids_231 (hinj.comp idx.injective)]
  rw [hasRightProperty_iff_avoids_231 hinj] at ha
  rintro ⟨i, j, k, hij, hjk, hki, hijp⟩
  exact ha ⟨idx i, idx j, idx k, idx.strictMono hij, idx.strictMono hjk, hki, hijp⟩

/-- `HasLeftProperty` is inherited by every subsequence. -/
lemma HasLeftProperty.comp_strictMono {n m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (ha : HasLeftProperty a) (hinj : Function.Injective a)
    (idx : Fin m ↪o Fin n) :
    HasLeftProperty (a ∘ idx) := by
  rw [hasLeftProperty_iff_avoids_132 (hinj.comp idx.injective)]
  rw [hasLeftProperty_iff_avoids_132 hinj] at ha
  rintro ⟨i, j, k, hij, hjk, hik, hkj⟩
  exact ha ⟨idx i, idx j, idx k, idx.strictMono hij, idx.strictMono hjk, hik, hkj⟩

/-! ### 2. Lemma `231_avoiding`: Recursive `(2, 3, 1)`-Avoiding Permutations -/

private def avoidingSeqFun : ∀ k : ℕ, Fin (2 ^ (k + 1) - 1) → Fin (2 ^ (k + 1) - 1)
  | 0 => id
  | k + 1 => fun i =>
    let half := 2 ^ (k + 1) - 1
    if h1 : i.val < half then
      ⟨(avoidingSeqFun k ⟨i.val, h1⟩).val, by
        have hlt := (avoidingSeqFun k ⟨i.val, h1⟩).isLt
        have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega⟩
    else if h2 : i.val = half then
      ⟨2 ^ (k + 2) - 2, by
        have hp : 2 ≤ 2 ^ (k + 2) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.sub_lt_sub_left (by omega) (by norm_num)⟩
    else
      ⟨(avoidingSeqFun k ⟨i.val - 2 ^ (k + 1), by
          have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          have := i.isLt
          omega⟩).val + half, by
        have hlt := (avoidingSeqFun k ⟨i.val - 2 ^ (k + 1), by
          have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          have := i.isLt
          omega⟩).isLt
        have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega⟩

private lemma avoidingSeqFun_injective : ∀ k : ℕ, Function.Injective (avoidingSeqFun k)
  | 0 => Function.injective_id
  | k + 1 => by
    have ih := avoidingSeqFun_injective k
    intro i j hij
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hval := congrArg Fin.val hij
    simp only [avoidingSeqFun] at hval
    by_cases hi1 : i.val < 2 ^ (k + 1) - 1
    · by_cases hj1 : j.val < 2 ^ (k + 1) - 1
      · simp only [hi1, hj1, ↓reduceDIte] at hval
        have heq := congrArg Fin.val (ih (Fin.ext hval))
        exact Fin.ext heq
      · by_cases hj2 : j.val = 2 ^ (k + 1) - 1
        · rw [dite_eq_left hi1, dite_eq_right hj1, dite_eq_left hj2] at hval; dsimp only at hval
          have hlt := (avoidingSeqFun k ⟨i.val, hi1⟩).isLt; omega
        · rw [dite_eq_left hi1, dite_eq_right hj1, dite_eq_right hj2] at hval; dsimp only at hval
          have hlt := (avoidingSeqFun k ⟨i.val, hi1⟩).isLt; omega
    · by_cases hi2 : i.val = 2 ^ (k + 1) - 1
      · by_cases hj1 : j.val < 2 ^ (k + 1) - 1
        · rw [dite_eq_right hi1, dite_eq_left hi2, dite_eq_left hj1] at hval; dsimp only at hval
          have hlt := (avoidingSeqFun k ⟨j.val, hj1⟩).isLt; omega
        · by_cases hj2 : j.val = 2 ^ (k + 1) - 1
          · exact Fin.ext (by omega)
          · rw [dite_eq_right hi1, dite_eq_left hi2,
                dite_eq_right hj1, dite_eq_right hj2] at hval; dsimp only at hval
            have hlt := (avoidingSeqFun k ⟨j.val - 2 ^ (k + 1), by omega⟩).isLt; omega
      · by_cases hj1 : j.val < 2 ^ (k + 1) - 1
        · rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hj1] at hval; dsimp only at hval
          have hlt := (avoidingSeqFun k ⟨j.val, hj1⟩).isLt; omega
        · by_cases hj2 : j.val = 2 ^ (k + 1) - 1
          · rw [dite_eq_right hi1, dite_eq_right hi2,
                dite_eq_right hj1, dite_eq_left hj2] at hval; dsimp only at hval
            have hlt := (avoidingSeqFun k ⟨i.val - 2 ^ (k + 1), by omega⟩).isLt; omega
          · rw [dite_eq_right hi1, dite_eq_right hi2,
                dite_eq_right hj1, dite_eq_right hj2] at hval; dsimp only at hval
            have hsub : avoidingSeqFun k ⟨i.val - 2 ^ (k + 1), by omega⟩ =
                avoidingSeqFun k ⟨j.val - 2 ^ (k + 1), by omega⟩ := Fin.ext (by omega)
            have heq := congrArg Fin.val (ih hsub)
            dsimp only at heq
            exact Fin.ext (by omega)

/-- The recursive permutation `S_k` of length `2 ^ (k + 1) - 1` from Lemma `231_avoiding`. -/
noncomputable def avoidingSeq (k : ℕ) : Equiv.Perm (Fin (2 ^ (k + 1) - 1)) :=
  Equiv.ofBijective (avoidingSeqFun k)
    ((Finite.injective_iff_bijective).mp (avoidingSeqFun_injective k))

/-- Left-half evaluation of `avoidingSeq (k + 1)`. -/
lemma avoidingSeq_succ_lt (k : ℕ) (i : Fin (2 ^ (k + 2) - 1)) (hi : i.val < 2 ^ (k + 1) - 1) :
    (avoidingSeq (k + 1) i).val = (avoidingSeq k ⟨i.val, hi⟩).val := by
  simp [avoidingSeq, avoidingSeqFun, hi]

/-- Middle-element evaluation of `avoidingSeq (k + 1)` (the global maximum). -/
lemma avoidingSeq_succ_mid (k : ℕ) (i : Fin (2 ^ (k + 2) - 1)) (hi : i.val = 2 ^ (k + 1) - 1) :
    (avoidingSeq (k + 1) i).val = 2 ^ (k + 2) - 2 := by
  simp [avoidingSeq, avoidingSeqFun, hi]

/-- Right-half evaluation of `avoidingSeq (k + 1)`. -/
lemma avoidingSeq_succ_gt (k : ℕ) (i : Fin (2 ^ (k + 2) - 1)) (hi : 2 ^ (k + 1) - 1 < i.val) :
    (avoidingSeq (k + 1) i).val =
      (avoidingSeq k ⟨i.val - 2 ^ (k + 1), by
        have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have := i.isLt
        omega⟩).val + (2 ^ (k + 1) - 1) := by
  have h1 : ¬ i.val < 2 ^ (k + 1) - 1 := by omega
  have h2 : i.val ≠ 2 ^ (k + 1) - 1 := by omega
  simp [avoidingSeq, avoidingSeqFun, h1, h2]

/-- Every `avoidingSeq k` has the right property (hence avoids `(2, 3, 1)`). -/
theorem avoidingSeq_hasRightProperty (k : ℕ) : HasRightProperty (avoidingSeq k) := by
  induction k with
  | zero =>
    rw [hasRightProperty_iff_avoids_231 (avoidingSeq 0).injective]
    rintro ⟨i, j, l, hij, hjl, -, -⟩
    omega
  | succ k ih =>
    rw [hasRightProperty_iff_avoids_231 (avoidingSeq (k + 1)).injective]
    rw [hasRightProperty_iff_avoids_231 (avoidingSeq k).injective] at ih
    rintro ⟨i, j, l, hij, hjl, hli, hijp⟩
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    set mid := 2 ^ (k + 1) - 1
    by_cases hl : l.val < mid
    · have hi : i.val < mid := lt_trans (lt_trans hij hjl) hl
      have hj : j.val < mid := lt_trans hjl hl
      have hli' : (avoidingSeq k ⟨l.val, hl⟩) < (avoidingSeq k ⟨i.val, hi⟩) := by
        change (avoidingSeq k ⟨l.val, hl⟩).val < (avoidingSeq k ⟨i.val, hi⟩).val
        rw [← avoidingSeq_succ_lt k l hl, ← avoidingSeq_succ_lt k i hi]; exact hli
      have hij' : (avoidingSeq k ⟨i.val, hi⟩) < (avoidingSeq k ⟨j.val, hj⟩) := by
        change (avoidingSeq k ⟨i.val, hi⟩).val < (avoidingSeq k ⟨j.val, hj⟩).val
        rw [← avoidingSeq_succ_lt k i hi, ← avoidingSeq_succ_lt k j hj]; exact hijp
      exact ih ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, ⟨l.val, hl⟩, hij, hjl, hli', hij'⟩
    · by_cases hi : mid < i.val
      · have hj : mid < j.val := lt_trans hi hij
        have hl' : mid < l.val := lt_trans hj hjl
        have hli' : (avoidingSeq k ⟨l.val - 2 ^ (k + 1), by omega⟩) <
            (avoidingSeq k ⟨i.val - 2 ^ (k + 1), by omega⟩) := by
          change (avoidingSeq k _).val < (avoidingSeq k _).val
          have hv1 := avoidingSeq_succ_gt k l hl'
          have hv2 := avoidingSeq_succ_gt k i hi
          have : (avoidingSeq (k + 1) l).val < (avoidingSeq (k + 1) i).val := hli
          omega
        have hij' : (avoidingSeq k ⟨i.val - 2 ^ (k + 1), by omega⟩) <
            (avoidingSeq k ⟨j.val - 2 ^ (k + 1), by omega⟩) := by
          change (avoidingSeq k _).val < (avoidingSeq k _).val
          have hv1 := avoidingSeq_succ_gt k i hi
          have hv2 := avoidingSeq_succ_gt k j hj
          have : (avoidingSeq (k + 1) i).val < (avoidingSeq (k + 1) j).val := hijp
          omega
        exact ih ⟨⟨i.val - 2 ^ (k + 1), by omega⟩, ⟨j.val - 2 ^ (k + 1), by omega⟩,
          ⟨l.val - 2 ^ (k + 1), by omega⟩,
          by change i.val - 2 ^ (k + 1) < j.val - 2 ^ (k + 1); omega,
          by change j.val - 2 ^ (k + 1) < l.val - 2 ^ (k + 1); omega, hli', hij'⟩
      · have hi_le : i.val ≤ mid := not_lt.mp hi
        have hl_ge : mid ≤ l.val := not_lt.mp hl
        rcases eq_or_lt_of_le hi_le with hi_eq | hi_lt
        · have hv := avoidingSeq_succ_mid k i hi_eq
          have hjlt : (avoidingSeq (k + 1) j).val < 2 ^ (k + 2) - 1 := (avoidingSeq (k + 1) j).isLt
          have : (avoidingSeq (k + 1) i).val < (avoidingSeq (k + 1) j).val := hijp
          omega
        · have hvi := avoidingSeq_succ_lt k i hi_lt
          have hvi_lt : (avoidingSeq (k + 1) i).val < mid := by
            rw [hvi]; exact (avoidingSeq k ⟨i.val, hi_lt⟩).isLt
          rcases eq_or_lt_of_le hl_ge with hl_eq | hl_gt
          · have hvl := avoidingSeq_succ_mid k l hl_eq.symm
            have : (avoidingSeq (k + 1) l).val < (avoidingSeq (k + 1) i).val := hli
            omega
          · have hvl := avoidingSeq_succ_gt k l hl_gt
            have : (avoidingSeq (k + 1) l).val < (avoidingSeq (k + 1) i).val := hli
            omega

/-- Any max-induced homogeneous subsequence of `avoidingSeq k` has length at most `k + 1`. -/
theorem avoidingSeq_no_long_homogeneous (k : ℕ) {m : ℕ}
    (idx : Fin m ↪o Fin (2 ^ (k + 1) - 1))
    (hmax : IsMaxInduced (fun i => (avoidingSeq k i).val) idx)
    (hhom : IsHomogeneous ((fun i => (avoidingSeq k i).val) ∘ idx)) :
    m ≤ k + 1 := by
  induction k generalizing m with
  | zero =>
    have hcard := Fintype.card_le_of_injective idx idx.injective
    simpa using hcard
  | succ k ih =>
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    set mid : ℕ := 2 ^ (k + 1) - 1
    have hmid_lt : mid < 2 ^ (k + 2) - 1 := by omega
    let midFin : Fin (2 ^ (k + 2) - 1) := ⟨mid, hmid_lt⟩
    -- No max-induced subsequence can contain indices both strictly below and strictly above `mid`
    have hside : (∀ t : Fin m, (idx t).val ≤ mid) ∨ (∀ t : Fin m, mid ≤ (idx t).val) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨t2, ht2⟩, ⟨t1, ht1⟩⟩ := hboth
      -- Find largest `t` with `(idx t).val < mid`
      let Lset := Finset.univ.filter (fun t : Fin m => (idx t).val < mid)
      have hLne : Lset.Nonempty := ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩⟩
      let j := Lset.max' hLne
      have hj_lt : (idx j).val < mid := (Finset.mem_filter.mp (Finset.max'_mem Lset hLne)).2
      have hj_lt_t2 : j < t2 := by
        by_contra hge
        push Not at hge
        have : (idx t2).val ≤ (idx j).val := idx.monotone hge
        omega
      have hj_succ : j.val + 1 < m := by have := t2.isLt; omega
      let j1 : Fin m := ⟨j.val + 1, hj_succ⟩
      have hj1_ge : mid ≤ (idx j1).val := by
        by_contra hlt
        push Not at hlt
        have hmem : j1 ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.le_max' Lset j1 hmem
        change j.val + 1 ≤ j.val at hle
        omega
      rcases eq_or_lt_of_le hj1_ge with hj1_eq | hj1_gt
      · -- `idx j1 = mid`, so `t2 > j1` gives `(idx j1) = mid` strictly between `idx j` and `idx t2`
        have hj1_lt_t2 : j1 < t2 := by
          by_contra hge
          push Not at hge
          have : (idx t2).val ≤ (idx j1).val := idx.monotone hge
          omega
        -- In `avoidingSeq (k+1)`, `val (idx j) < val (idx j1)` and `val (idx t2) < val (idx j1)`
        have hvj : (avoidingSeq (k + 1) (idx j)).val < 2 ^ (k + 2) - 2 := by
          rw [avoidingSeq_succ_lt k (idx j) hj_lt]
          have := (avoidingSeq k ⟨(idx j).val, hj_lt⟩).isLt; omega
        have hvj1 : (avoidingSeq (k + 1) (idx j1)).val = 2 ^ (k + 2) - 2 :=
          avoidingSeq_succ_mid k (idx j1) hj1_eq.symm
        have hvt2 : (avoidingSeq (k + 1) (idx t2)).val < 2 ^ (k + 2) - 2 := by
          rw [avoidingSeq_succ_gt k (idx t2) ht2]
          have := (avoidingSeq k ⟨(idx t2).val - 2 ^ (k + 1), by omega⟩).isLt; omega
        rcases isHomogeneous_iff.mp hhom with hmono | hanti
        · have h1 := hmono hj1_lt_t2.le; simp only [Function.comp_apply] at h1; omega
        · have h1 : (avoidingSeq (k + 1) (idx j1)).val ≤ (avoidingSeq (k + 1) (idx j)).val :=
            hanti (show j ≤ j1 by change j.val ≤ j.val + 1; omega)
          omega
      · -- `idx j < mid < idx j1`, contradicting `IsMaxInduced`
        have hm := (isMaxInduced_iff.mp hmax) j hj_succ midFin
          (Fin.mk_le_mk.mpr hj_lt.le) (Fin.mk_le_mk.mpr hj1_gt.le)
        have hvmid : (avoidingSeq (k + 1) midFin).val = 2 ^ (k + 2) - 2 :=
          avoidingSeq_succ_mid k midFin rfl
        have hvj : (avoidingSeq (k + 1) (idx j)).val < 2 ^ (k + 2) - 2 := by
          rw [avoidingSeq_succ_lt k (idx j) hj_lt]
          have := (avoidingSeq k ⟨(idx j).val, hj_lt⟩).isLt; omega
        have hvj1 : (avoidingSeq (k + 1) (idx j1)).val < 2 ^ (k + 2) - 2 := by
          rw [avoidingSeq_succ_gt k (idx j1) hj1_gt]
          have := (avoidingSeq k ⟨(idx j1).val - 2 ^ (k + 1), by omega⟩).isLt; omega
        change (avoidingSeq (k + 1) midFin).val ≤
          max (avoidingSeq (k + 1) (idx j)).val (avoidingSeq (k + 1) (idx j1)).val at hm
        omega
    -- Now reduce to one half after dropping at most one element (`mid`)
    rcases m with _ | m
    · omega
    · rcases hside with hleft | hright
      · -- All indices `≤ mid`; indices `0 .. m - 1` have `< mid`
        have hstrict : ∀ t : Fin m, (idx t.castSucc).val < mid := fun t => by
          have hlt : idx t.castSucc < idx (Fin.last m) :=
            idx.strictMono (Fin.castSucc_lt_last t)
          have hle := hleft (Fin.last m)
          exact lt_of_lt_of_le hlt hle
        let idx' : Fin m ↪o Fin (2 ^ (k + 1) - 1) :=
          OrderEmbedding.ofStrictMono (fun t => ⟨(idx t.castSucc).val, hstrict t⟩) fun s t hst =>
            idx.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hst)
        have hval_eq : ∀ t : Fin m,
            (avoidingSeq k (idx' t)).val = (avoidingSeq (k + 1) (idx t.castSucc)).val := fun t =>
          (avoidingSeq_succ_lt k (idx t.castSucc) (hstrict t)).symm
        have hmax' : IsMaxInduced (fun i => (avoidingSeq k i).val) idx' := by
          rw [isMaxInduced_iff]
          intro j hj r hr1 hr2
          let r' : Fin (2 ^ (k + 2) - 1) := ⟨r.val, by omega⟩
          have hm := (isMaxInduced_iff.mp hmax) j.castSucc (by simp) r' hr1 hr2
          have hstep : (⟨j.castSucc.val + 1, by simp⟩ : Fin (m + 1)) =
              (⟨j.val + 1, hj⟩ : Fin m).castSucc := by ext; simp
          rw [hstep] at hm
          rw [← avoidingSeq_succ_lt k r' r.isLt, hval_eq j, hval_eq ⟨j.val + 1, hj⟩]
          exact hm
        have hhom' : IsHomogeneous ((fun i => (avoidingSeq k i).val) ∘ idx') := by
          rw [isHomogeneous_iff]
          rcases isHomogeneous_iff.mp hhom with hmono | hanti
          · left; intro s t hst
            simp only [Function.comp_apply, hval_eq]
            exact hmono (Fin.castSucc_le_castSucc_iff.mpr hst)
          · right; intro s t hst
            simp only [Function.comp_apply, hval_eq]
            exact hanti (Fin.castSucc_le_castSucc_iff.mpr hst)
        have hle := ih idx' hmax' hhom'
        omega
      · -- All indices `≥ mid`; indices `1 .. m` have `> mid`
        have hstrict : ∀ t : Fin m, mid < (idx t.succ).val := fun t => by
          have hlt : idx 0 < idx t.succ := idx.strictMono (Fin.succ_pos t)
          have hle := hright 0
          exact lt_of_le_of_lt hle hlt
        let idx' : Fin m ↪o Fin (2 ^ (k + 1) - 1) :=
          OrderEmbedding.ofStrictMono
            (fun t => ⟨(idx t.succ).val - 2 ^ (k + 1), by
              have := (idx t.succ).isLt; have := hstrict t; omega⟩)
            fun s t hst => by
              have hlt : (idx s.succ).val < (idx t.succ).val :=
                idx.strictMono (Fin.succ_lt_succ_iff.mpr hst)
              have hs := hstrict s
              change (idx s.succ).val - 2 ^ (k + 1) < (idx t.succ).val - 2 ^ (k + 1)
              omega
        have hval_eq : ∀ t : Fin m,
            (avoidingSeq (k + 1) (idx t.succ)).val = (avoidingSeq k (idx' t)).val + mid := fun t =>
          avoidingSeq_succ_gt k (idx t.succ) (hstrict t)
        have hmax' : IsMaxInduced (fun i => (avoidingSeq k i).val) idx' := by
          rw [isMaxInduced_iff]
          intro j hj r hr1 hr2
          let r' : Fin (2 ^ (k + 2) - 1) := ⟨r.val + 2 ^ (k + 1), by omega⟩
          have hr'_gt : mid < r'.val := by simp [r']; omega
          have hm := (isMaxInduced_iff.mp hmax) j.succ (by simp; omega) r'
            (by
              have hjgt := hstrict j
              change (idx j.succ).val ≤ r.val + 2 ^ (k + 1)
              have : (idx j.succ).val - 2 ^ (k + 1) ≤ r.val := hr1
              omega)
            (by
              have hj1gt := hstrict ⟨j.val + 1, hj⟩
              change r.val + 2 ^ (k + 1) ≤ (idx ⟨j.succ.val + 1, by simp; omega⟩).val
              have hstep : (⟨j.succ.val + 1, by simp; omega⟩ : Fin (m + 1)) =
                  (⟨j.val + 1, hj⟩ : Fin m).succ := by ext; simp
              rw [hstep]
              have : r.val ≤ (idx (⟨j.val + 1, hj⟩ : Fin m).succ).val - 2 ^ (k + 1) := hr2
              omega)
          have hstep : (⟨j.succ.val + 1, by simp; omega⟩ : Fin (m + 1)) =
              (⟨j.val + 1, hj⟩ : Fin m).succ := by ext; simp
          rw [hstep] at hm
          have hvr' : (avoidingSeq (k + 1) r').val = (avoidingSeq k r).val + mid := by
            have h1 := avoidingSeq_succ_gt k r' hr'_gt
            have hr_eq : (⟨r'.val - 2 ^ (k + 1), by
                have := r'.isLt; omega⟩ : Fin (2 ^ (k + 1) - 1)) = r := by
              ext; simp [r']
            rw [h1, hr_eq]
          rw [hvr', hval_eq j, hval_eq ⟨j.val + 1, hj⟩] at hm
          omega
        have hhom' : IsHomogeneous ((fun i => (avoidingSeq k i).val) ∘ idx') := by
          rw [isHomogeneous_iff]
          rcases isHomogeneous_iff.mp hhom with hmono | hanti
          · left; intro s t hst
            have h := hmono (Fin.succ_le_succ_iff.mpr hst)
            simp only [Function.comp_apply, hval_eq] at h ⊢
            omega
          · right; intro s t hst
            have h := hanti (Fin.succ_le_succ_iff.mpr hst)
            simp only [Function.comp_apply, hval_eq] at h ⊢
            omega
        have hle := ih idx' hmax' hhom'
        omega

/-- **Lemma `231_avoiding` (`v2`)**: For every `k : ℕ` (in particular every `k ≥ 1`), there
exists a `231`-avoiding permutation `S` of length `2 ^ (k + 1) - 1` that does not contain a
max-induced monotonic subsequence of length greater than `k + 1`. -/
theorem exists_perm_avoiding_231 (k : ℕ) :
    ∃ S : Equiv.Perm (Fin (2 ^ (k + 1) - 1)),
      S.AvoidsPattern PatternPerm.perm231 ∧
      ∀ (m : ℕ) (idx : Fin m ↪o Fin (2 ^ (k + 1) - 1)),
        IsMaxInduced (fun i => (S i).val) idx →
        IsHomogeneous ((fun i => (S i).val) ∘ idx) → m ≤ k + 1 :=
  ⟨avoidingSeq k,
    (hasRightProperty_iff_avoidsPattern_perm231 _).mp (avoidingSeq_hasRightProperty k),
    fun _ idx hm hh => avoidingSeq_no_long_homogeneous k idx hm hh⟩

/-- Max-induced consequence of `exists_perm_avoiding_231` (Lemma `231_avoiding`): for every
`k : ℕ` (in particular every `k ≥ 1`), there exists a permutation of length `2 ^ (k + 1) - 1`
avoiding `(2, 3, 1)` as a max-induced pattern and having no max-induced homogeneous subsequence
of length greater than `k + 1`. -/
theorem exists_perm_avoiding_231_maxInduced (k : ℕ) :
    ∃ S : Equiv.Perm (Fin (2 ^ (k + 1) - 1)),
      ¬ ContainsMaxInducedPattern (fun i => (S i).val) pattern231 ∧
      ∀ (m : ℕ) (idx : Fin m ↪o Fin (2 ^ (k + 1) - 1)),
        IsMaxInduced (fun i => (S i).val) idx →
        IsHomogeneous ((fun i => (S i).val) ∘ idx) → m ≤ k + 1 := by
  refine ⟨avoidingSeq k, ?_, fun m idx hm hh => avoidingSeq_no_long_homogeneous k idx hm hh⟩
  rw [containsMaxInducedPattern_iff]
  rintro ⟨idx, -, hiso⟩
  have hR := avoidingSeq_hasRightProperty k
  rw [hasRightProperty_iff_avoids_231 (avoidingSeq k).injective] at hR
  have h1 : (avoidingSeq k (idx 2)).val < (avoidingSeq k (idx 0)).val :=
    ((isOrderIsomorphic_def _ _).mp hiso 2 0).mpr (by simp)
  have h2 : (avoidingSeq k (idx 0)).val < (avoidingSeq k (idx 1)).val :=
    ((isOrderIsomorphic_def _ _).mp hiso 0 1).mpr (by simp)
  exact hR ⟨idx 0, idx 1, idx 2, idx.strictMono (by decide), idx.strictMono (by decide), h1, h2⟩

end Papers.arxiv_2202_14032
