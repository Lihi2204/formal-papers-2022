module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Interval valued
   $(\alpha,\beta)$-fuzzy hyperideals in Krasner $(m,n)$-hyperrings", arXiv:2208.14190 (v1),
   https://arxiv.org/abs/2208.14190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.KrasnerMN
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperideal
public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Topology.UnitInterval

/-!
# Krasner $(m, n)$-Hyperrings, Hyperideals, and Fuzzy Hyperideals

This module develops the foundational API for Krasner $(m, n)$-hyperrings, subhyperrings,
hyperideals, and $[0, 1]$-valued fuzzy hyperideals on top of the canonical `Hyperstructure` and
`FuzzySet` carriers (`Hyperstructure.KrasnerMNHyperring`, `Hyperstructure.CanonicalMAryHypergroup`,
`Hyperstructure.IsMArySubhypergroup`, `Hyperstructure.Hyperideal`, and `FuzzySet.LFuzzySet`):

1. **Arity and algebraic lemmas**: `finAddNonempty`, `finMulNonempty`, uniqueness of the absorbing
   zero element (`hmul_zero_unique`), and quasihypergroup solvability (`hadd_quasi`).
2. **Subhyperrings and hyperideals**: `IsSubhyperringMN`, `IsHyperidealMN`, zero and negation
   closure (`zero_mem_of_isHyperidealMN`, `neg_mem_of_isHyperidealMN`), the standard
   characterization `isHyperidealMN_iff`, intersection/extremal closure (`isHyperidealMN_inter`,
   `isHyperidealMN_iInter`, `isHyperidealMN_bot`, `isHyperidealMN_top`), and the bridge
   `hyperideal_coe_isHyperidealMN` from bundled commutative `Hyperstructure.Hyperideal`s.
3. **Fuzzy hyperideals and level-subset characterization**: `IsFuzzyHyperideal` and its level-cut
   characterization `isFuzzyHyperideal_iff_levelSubset`.

All results are proved under standard Lean axioms.

## Source correspondence
- Specification file: `main.tex` (`arXiv:2208.14190v1`):
  - Section 2 (Preliminaries, lines 247–258): Definition of a fuzzy hyperideal
    (`IsFuzzyHyperideal`).
  - Section 2 (Preliminaries, lines 259–260): Recalled Davvaz Theorem 5.6 characterizing fuzzy
    hyperideals via nonempty level subsets (`isFuzzyHyperideal_iff_levelSubset`).
  - Section 2 (Preliminaries, lines 333–368): Uniqueness of zero (`hmul_zero_unique`),
    quasihypergroup solvability (`hadd_quasi`), subhyperrings (`IsSubhyperringMN`), and
    hyperideals (`IsHyperidealMN`, `isHyperidealMN_iff`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2208_14190

open Hyperstructure

section BasicAPI

/-- The additive arity index set `Fin m` is nonempty in every Krasner $(m, n)$-hyperring. -/
lemma finAddNonempty {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] :
    (Finset.univ : Finset (Fin m)).Nonempty := by
  have hm : 2 ≤ m := CanonicalMAryHypergroup.two_le (m := m) (H := R)
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- The multiplicative arity index set `Fin n` is nonempty in every Krasner $(m, n)$-hyperring. -/
lemma finMulNonempty {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] :
    (Finset.univ : Finset (Fin n)).Nonempty := by
  have hn : 2 ≤ n := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Uniqueness of the absorbing zero element in a Krasner $(m, n)$-hyperring. -/
theorem hmul_zero_unique {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] {z : R}
    (hz : ∀ (i : Fin n) (v : Fin n → R), v i = z → KrasnerMNHyperring.hmul m v = z) :
    z = 0 := by
  have hn : 2 ≤ n := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  let v : Fin n → R := fun j ↦ if j.1 = 0 then z else 0
  have h1 : KrasnerMNHyperring.hmul m v = z := hz ⟨0, by omega⟩ v (by simp [v])
  have h2 : KrasnerMNHyperring.hmul m v = 0 :=
    KrasnerMNHyperring.hmul_zero (m := m) v ⟨1, by omega⟩ (by simp [v])
  exact h1.symm.trans h2

/-- Quasihypergroup solvability of $m$-ary hyperaddition in a canonical $m$-ary hypergroup. -/
theorem hadd_quasi {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H]
    (i : Fin m) (v : Fin m → H) (y : H) :
    ∃ x : H, y ∈ CanonicalMAryHypergroup.hadd (Function.update v i x) := by
  let z : Fin m → H := Function.update (fun j ↦ -(v j)) i y
  obtain ⟨x, hx⟩ := CanonicalMAryHypergroup.hadd_nonempty z
  refine ⟨x, ?_⟩
  have hrev := CanonicalMAryHypergroup.hadd_rev x z i hx
  rw [show z i = y by simp [z]] at hrev
  have hupd : Function.update (fun j ↦ -(z j)) i x = Function.update v i x := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [z, hji, CanonicalMAryHypergroup.neg_neg' (m := m)]
  rwa [hupd] at hrev

end BasicAPI

section SubhyperringsAndHyperideals

/-- A subhyperring `S` of a Krasner $(m, n)$-hyperring `R`: an $m$-ary subhypergroup containing
`0`, closed under additive negation, and closed under the $n$-ary multiplication. -/
def IsSubhyperringMN {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (S : Set R) : Prop :=
  IsMArySubhypergroup (m := m) S ∧
    (0 : R) ∈ S ∧
    (∀ b ∈ S, -b ∈ S) ∧
    (∀ v : Fin n → R, (∀ i, v i ∈ S) → KrasnerMNHyperring.hmul m v ∈ S)

/-- Definitional unfolding of `IsSubhyperringMN`. -/
lemma isSubhyperringMN_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (S : Set R) :
    IsSubhyperringMN (m := m) (n := n) S =
      (IsMArySubhypergroup (m := m) S ∧
        (0 : R) ∈ S ∧
        (∀ b ∈ S, -b ∈ S) ∧
        (∀ v : Fin n → R, (∀ i, v i ∈ S) → KrasnerMNHyperring.hmul m v ∈ S)) := by rfl

/-- Characterization of `IsSubhyperringMN`. -/
@[grind =] lemma isSubhyperringMN_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {S : Set R} :
    IsSubhyperringMN (m := m) (n := n) S ↔
      IsMArySubhypergroup (m := m) S ∧
        (0 : R) ∈ S ∧
        (∀ b ∈ S, -b ∈ S) ∧
        (∀ v : Fin n → R, (∀ i, v i ∈ S) → KrasnerMNHyperring.hmul m v ∈ S) := by rfl

/-- A hyperideal `I` of a Krasner $(m, n)$-hyperring `R`: an $m$-ary subhypergroup of `(R, hadd)`
absorbing the $n$-ary multiplication in every coordinate. -/
def IsHyperidealMN {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (I : Set R) : Prop :=
  IsMArySubhypergroup (m := m) I ∧
    ∀ (i : Fin n) (v : Fin n → R), v i ∈ I → KrasnerMNHyperring.hmul m v ∈ I

/-- Definitional unfolding of `IsHyperidealMN`. -/
lemma isHyperidealMN_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (I : Set R) :
    IsHyperidealMN (m := m) (n := n) I =
      (IsMArySubhypergroup (m := m) I ∧
        ∀ (i : Fin n) (v : Fin n → R), v i ∈ I → KrasnerMNHyperring.hmul m v ∈ I) := by rfl

private lemma zero_mem_of_nonempty_mul {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {I : Set R} (hne : I.Nonempty)
    (hmul : ∀ (i : Fin n) (v : Fin n → R), v i ∈ I → KrasnerMNHyperring.hmul m v ∈ I) :
    (0 : R) ∈ I := by
  have hn : 2 ≤ n := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  obtain ⟨a, ha⟩ := hne
  let v : Fin n → R := fun j ↦ if j.1 = 0 then a else 0
  have hv0 : v ⟨0, by omega⟩ ∈ I := by simpa [v] using ha
  have hmem : KrasnerMNHyperring.hmul m v ∈ I := hmul ⟨0, by omega⟩ v hv0
  rwa [KrasnerMNHyperring.hmul_zero (m := m) v ⟨1, by omega⟩ (by simp [v])] at hmem

/-- Every hyperideal of a Krasner $(m, n)$-hyperring contains `0`. -/
theorem zero_mem_of_isHyperidealMN {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {I : Set R} (hI : IsHyperidealMN (m := m) (n := n) I) : (0 : R) ∈ I := by
  rw [isHyperidealMN_def, isMArySubhypergroup_def] at hI
  exact zero_mem_of_nonempty_mul (m := m) (n := n) hI.1.1 hI.2

/-- Every hyperideal of a Krasner $(m, n)$-hyperring is closed under additive negation. -/
theorem neg_mem_of_isHyperidealMN {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {I : Set R} (hI : IsHyperidealMN (m := m) (n := n) I) {b : R} (hb : b ∈ I) : -b ∈ I := by
  have hm : 2 ≤ m := CanonicalMAryHypergroup.two_le (m := m) (H := R)
  have h0 : (0 : R) ∈ I := zero_mem_of_isHyperidealMN (m := m) (n := n) hI
  have hrep := ((isMArySubhypergroup_def (m := m) I).mp hI.1).2.2
  have hv : ∀ j : Fin m, j ≠ ⟨1, by omega⟩ → pairPad (m := m) (0 : R) b 0 j ∈ I := by
    intro j hj
    rw [pairPad_apply]
    split_ifs with hj0 hj1
    · exact hb
    · exact h0
    · exact h0
  obtain ⟨x, hxI, hx0⟩ := hrep 0 (pairPad (m := m) (0 : R) b 0) ⟨1, by omega⟩ h0 hv
  have hupd : Function.update (pairPad (m := m) (0 : R) b 0) ⟨1, by omega⟩ x =
      pairPad (m := m) (0 : R) b x := by
    funext k
    by_cases hk1 : k = ⟨1, by omega⟩
    · subst hk1; simp [pairPad_apply]
    · rw [Function.update_of_ne hk1]
      have hk1' : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      simp [pairPad_apply, hk1']
  rw [hupd] at hx0
  rwa [CanonicalMAryHypergroup.neg_unique b x hx0] at hxI

/-- Characterization of hyperideals in a Krasner $(m, n)$-hyperring by nonemptiness, closure under
`hadd`, closure under negation, and coordinatewise absorption under `hmul`. -/
theorem isHyperidealMN_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] {I : Set R} :
    IsHyperidealMN (m := m) (n := n) I ↔
      I.Nonempty ∧
        (∀ v : Fin m → R, (∀ i, v i ∈ I) → CanonicalMAryHypergroup.hadd v ⊆ I) ∧
        (∀ b ∈ I, -b ∈ I) ∧
        (∀ (i : Fin n) (v : Fin n → R), v i ∈ I → KrasnerMNHyperring.hmul m v ∈ I) := by
  constructor
  · intro hI
    have hsub := (isMArySubhypergroup_def (m := m) I).mp hI.1
    exact ⟨hsub.1, hsub.2.1, fun _ hb ↦ neg_mem_of_isHyperidealMN (m := m) (n := n) hI hb, hI.2⟩
  · rintro ⟨hne, hhadd, hneg, hhmul⟩
    rw [isHyperidealMN_def, isMArySubhypergroup_def]
    refine ⟨⟨hne, hhadd, fun a x i ha hx ↦ ?_⟩, hhmul⟩
    obtain ⟨y, hy⟩ := hadd_quasi i x a
    refine ⟨y, ?_, hy⟩
    have hrev := CanonicalMAryHypergroup.hadd_rev a (Function.update x i y) i hy
    rw [Function.update_self] at hrev
    refine hhadd _ (fun j ↦ ?_) hrev
    by_cases hji : j = i
    · subst hji; simpa using ha
    · simpa [Function.update_of_ne hji] using hneg _ (hx j hji)

/-- The intersection of two hyperideals of a Krasner $(m, n)$-hyperring is a hyperideal. -/
theorem isHyperidealMN_inter {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {I J : Set R} (hI : IsHyperidealMN (m := m) (n := n) I)
    (hJ : IsHyperidealMN (m := m) (n := n) J) :
    IsHyperidealMN (m := m) (n := n) (I ∩ J) := by
  have h0I := zero_mem_of_isHyperidealMN (m := m) (n := n) hI
  have h0J := zero_mem_of_isHyperidealMN (m := m) (n := n) hJ
  rw [isHyperidealMN_iff] at hI hJ ⊢
  exact ⟨⟨0, h0I, h0J⟩,
    fun v hv _ hz ↦ ⟨hI.2.1 v (fun i ↦ (hv i).1) hz, hJ.2.1 v (fun i ↦ (hv i).2) hz⟩,
    fun b hb ↦ ⟨hI.2.2.1 b hb.1, hJ.2.2.1 b hb.2⟩,
    fun i v hv ↦ ⟨hI.2.2.2 i v hv.1, hJ.2.2.2 i v hv.2⟩⟩

/-- Any indexed intersection of hyperideals of a Krasner $(m, n)$-hyperring is a hyperideal. -/
theorem isHyperidealMN_iInter {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {ι : Sort*} (I : ι → Set R) (hI : ∀ k, IsHyperidealMN (m := m) (n := n) (I k)) :
    IsHyperidealMN (m := m) (n := n) (⋂ k, I k) := by
  rw [isHyperidealMN_iff]
  refine ⟨⟨0, Set.mem_iInter.mpr fun k ↦ zero_mem_of_isHyperidealMN (m := m) (n := n) (hI k)⟩,
    fun v hv _ hz ↦ Set.mem_iInter.mpr fun k ↦
      (isHyperidealMN_iff.mp (hI k)).2.1 v (fun i ↦ Set.mem_iInter.mp (hv i) k) hz,
    fun b hb ↦ Set.mem_iInter.mpr fun k ↦
      neg_mem_of_isHyperidealMN (m := m) (n := n) (hI k) (Set.mem_iInter.mp hb k),
    fun i v hv ↦ Set.mem_iInter.mpr fun k ↦
      (hI k).2 i v (Set.mem_iInter.mp hv k)⟩

/-- The zero singleton `{0}` is a hyperideal in every Krasner $(m, n)$-hyperring. -/
theorem isHyperidealMN_bot {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] :
    IsHyperidealMN (m := m) (n := n) ({0} : Set R) := by
  rw [isHyperidealMN_iff]
  refine ⟨⟨0, rfl⟩, fun v hv z hz ↦ ?_, fun b hb ↦ ?_, fun i v hv ↦ ?_⟩
  · have hsing : v = singlePad (m := m) (0 : R) 0 := by
      funext j
      rw [singlePad_apply, Set.mem_singleton_iff.mp (hv j)]
      split_ifs <;> rfl
    rw [hsing, CanonicalMAryHypergroup.hadd_zero] at hz
    exact hz
  · rw [Set.mem_singleton_iff.mp hb, CanonicalMAryHypergroup.neg_zero' (m := m)]
    rfl
  · exact Set.mem_singleton_iff.mpr
      (KrasnerMNHyperring.hmul_zero (m := m) v i (Set.mem_singleton_iff.mp hv))

/-- The full carrier `Set.univ` is a hyperideal in every Krasner $(m, n)$-hyperring. -/
theorem isHyperidealMN_top {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] :
    IsHyperidealMN (m := m) (n := n) (Set.univ : Set R) := by
  rw [isHyperidealMN_iff]
  exact ⟨⟨0, trivial⟩, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The underlying set of a bundled commutative `Hyperstructure.Hyperideal` is a hyperideal in
the sense of `IsHyperidealMN`. -/
theorem hyperideal_coe_isHyperidealMN {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]
    (I : Hyperideal m n R) : IsHyperidealMN (m := m) (n := n) (I : Set R) := by
  rw [isHyperidealMN_iff]
  exact ⟨⟨0, I.zero_mem⟩, fun _ hv ↦ I.hadd_mem hv, fun _ hb ↦ I.neg_mem hb,
    fun i _ hv ↦ I.hmul_mem i hv⟩

end SubhyperringsAndHyperideals

section FuzzyHyperideals

/-- A fuzzy hyperideal of a Krasner $(m, n)$-hyperring: a $[0, 1]$-valued fuzzy subset `A`
satisfying the additive minimum bound on $m$-ary hypersums, invariance under negation, and the
multiplicative maximum bound on $n$-ary products. -/
def IsFuzzyHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : FuzzySet.LFuzzySet unitInterval R) : Prop :=
  (∀ (a : Fin m → R) (c : R), c ∈ CanonicalMAryHypergroup.hadd a →
    Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤ A c) ∧
  (∀ a : R, A a ≤ A (-a)) ∧
  (∀ a : Fin n → R,
    Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (a j)) ≤
      A (KrasnerMNHyperring.hmul m a))

/-- Definitional unfolding of `IsFuzzyHyperideal`. -/
lemma isFuzzyHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : FuzzySet.LFuzzySet unitInterval R) :
    IsFuzzyHyperideal (m := m) (n := n) A =
      ((∀ (a : Fin m → R) (c : R), c ∈ CanonicalMAryHypergroup.hadd a →
          Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤ A c) ∧
        (∀ a : R, A a ≤ A (-a)) ∧
        (∀ a : Fin n → R,
          Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (a j)) ≤
            A (KrasnerMNHyperring.hmul m a))) := by rfl

/-- Characterization of `IsFuzzyHyperideal`. -/
@[grind =] lemma isFuzzyHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : FuzzySet.LFuzzySet unitInterval R} :
    IsFuzzyHyperideal (m := m) (n := n) A ↔
      (∀ (a : Fin m → R) (c : R), c ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤ A c) ∧
      (∀ a : R, A a ≤ A (-a)) ∧
      (∀ a : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (a j)) ≤
          A (KrasnerMNHyperring.hmul m a)) := by rfl

/-- A fuzzy subset of a Krasner $(m, n)$-hyperring is a fuzzy hyperideal if and only if every
nonempty level subset (`weakCut`) is a hyperideal. -/
theorem isFuzzyHyperideal_iff_levelSubset {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : FuzzySet.LFuzzySet unitInterval R} :
    IsFuzzyHyperideal (m := m) (n := n) A ↔
      ∀ t : unitInterval, (A.weakCut t).Nonempty →
        IsHyperidealMN (m := m) (n := n) (A.weakCut t) := by
  constructor
  · intro hA t hne
    rw [isFuzzyHyperideal_iff] at hA
    rw [isHyperidealMN_iff]
    refine ⟨hne, fun v hv c hc ↦ ?_, fun b hb ↦ ?_, fun i v hv ↦ ?_⟩
    · rw [FuzzySet.LFuzzySet.mem_weakCut_iff]
      exact (Finset.le_inf' _ _ fun i _ ↦ (FuzzySet.LFuzzySet.mem_weakCut_iff).mp (hv i)).trans
        (hA.1 v c hc)
    · rw [FuzzySet.LFuzzySet.mem_weakCut_iff] at hb ⊢
      exact hb.trans (hA.2.1 b)
    · rw [FuzzySet.LFuzzySet.mem_weakCut_iff] at hv ⊢
      exact (hv.trans (Finset.le_sup' (fun j ↦ A (v j)) (Finset.mem_univ i))).trans (hA.2.2 v)
  · intro hcut
    rw [isFuzzyHyperideal_iff]
    refine ⟨fun a c hc ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · set t := Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i))
      have ha : ∀ i : Fin m, a i ∈ A.weakCut t := fun i ↦
        (FuzzySet.LFuzzySet.mem_weakCut_iff).mpr
          (Finset.inf'_le (fun j ↦ A (a j)) (Finset.mem_univ i))
      obtain ⟨i₀, _⟩ := finAddNonempty (m := m) (n := n) (R := R)
      have hne : (A.weakCut t).Nonempty := ⟨a i₀, ha i₀⟩
      exact (FuzzySet.LFuzzySet.mem_weakCut_iff).mp
        ((isHyperidealMN_iff.mp (hcut t hne)).2.1 a ha hc)
    · have ha : a ∈ A.weakCut (A a) := (FuzzySet.LFuzzySet.mem_weakCut_iff).mpr le_rfl
      exact (FuzzySet.LFuzzySet.mem_weakCut_iff).mp
        (neg_mem_of_isHyperidealMN (m := m) (n := n) (hcut (A a) ⟨a, ha⟩) ha)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have haj : a j ∈ A.weakCut (A (a j)) := (FuzzySet.LFuzzySet.mem_weakCut_iff).mpr le_rfl
      exact (FuzzySet.LFuzzySet.mem_weakCut_iff).mp
        ((hcut (A (a j)) ⟨a j, haj⟩).2 j a haj)

end FuzzyHyperideals

end Papers.arxiv_2208_14190

end
