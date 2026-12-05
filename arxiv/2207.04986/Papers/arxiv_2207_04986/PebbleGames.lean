module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Hintikka
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame
public import Papers.arxiv_2207_04986.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Two-Pebble, Counting-Pebble, and First-Order Ehrenfeucht–Fraïssé Games (`arXiv:2207.04986`)

This module formalizes the two-pebble Ehrenfeucht–Fraïssé game from Section 4.1 (`sec:EF`,
Theorem `th:EF`) and the bounded-set counting pebble game from Section 5 (`sec:counting`),
together with the Hintikka-formula bridge to first-order definability from Section 2.2 (`sec:main`)
of Julien Grange, *"Order-Invariance in the Two-Variable Fragment of First-Order Logic"*
(`arXiv:2207.04986`).

## Main definitions

* `TwoPebbleWins`, `TwoPebbleGameWins`: the `r`-round two-pebble Ehrenfeucht–Fraïssé game with
  constants (matching Section 4.1).
* `CountingPebbleWins`, `CountingPebbleGameWins`: the `r`-round bounded-index counting pebble game
  in which Spoiler chooses subsets of cardinality at most `m` (matching Section 5).
* `RelFOEquiv`: Ehrenfeucht–Fraïssé `r`-round equivalence over the relationalization `relLang L`.

## Main results

* `TwoPebbleWins.realize_iff` and `fo2Equiv_of_twoPebbleGameWins` (`th:EF`): soundness of the
  two-pebble Ehrenfeucht–Fraïssé game for `FO²`.
* `twoPebbleWins_iff_cslibPebbleWins`: exact agreement with `Cslib.Logic.FO.PebbleWins` on
  constant-free signatures.
* `CountingPebbleWins.realize_iff` and `c2Equiv_of_countingPebbleGameWins`: soundness of the
  bounded-index counting pebble game for `C²`.
* `relFOEquiv_of_foEquiv` and `foDefinableOn_of_relFOEquiv_closed`: bridge between `FOEquiv`,
  `DuplicatorWins (relLang L)`, and `FODefinableOn` via `Cslib.Logic.FO.hintikka`.
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable

universe u v w w'

/-! ### Two-pebble Ehrenfeucht–Fraïssé game (`sec:EF`, `th:EF`) -/

/-- Duplicator wins `r` rounds of the two-pebble Ehrenfeucht–Fraïssé game from the placed
pebble positions `a : Fin 2 → M` and `b : Fin 2 → N` over a relation-and-constant signature `L`. -/
def TwoPebbleWins (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : ℕ → (Fin 2 → M) → (Fin 2 → N) → Prop
  | 0, a, b => ConstPartialIso L a b
  | r + 1, a, b => ConstPartialIso L a b ∧
      (∀ (i : Fin 2) (c : M), ∃ d : N,
        TwoPebbleWins L r (Function.update a i c) (Function.update b i d)) ∧
      (∀ (i : Fin 2) (d : N), ∃ c : M,
        TwoPebbleWins L r (Function.update a i c) (Function.update b i d))

/-- Duplicator has a winning strategy in the `k`-round two-pebble Ehrenfeucht–Fraïssé game on `M`
and `N` (Section 4.1 of `arXiv:2207.04986`): she places the two pebbles initially on `M` and `N`
and wins the subsequent `k` rounds. -/
def TwoPebbleGameWins (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∃ (a : Fin 2 → M) (b : Fin 2 → N), TwoPebbleWins L k a b

theorem twoPebbleWins_zero {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {a : Fin 2 → M} {b : Fin 2 → N} :
    TwoPebbleWins L 0 a b ↔ ConstPartialIso L a b := by
  rfl

theorem twoPebbleWins_succ {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} {a : Fin 2 → M} {b : Fin 2 → N} :
    TwoPebbleWins L (r + 1) a b ↔ ConstPartialIso L a b ∧
      (∀ (i : Fin 2) (c : M), ∃ d : N,
        TwoPebbleWins L r (Function.update a i c) (Function.update b i d)) ∧
      (∀ (i : Fin 2) (d : N), ∃ c : M,
        TwoPebbleWins L r (Function.update a i c) (Function.update b i d)) := by
  rfl

theorem twoPebbleGameWins_iff {L : Language.{u, v}} {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    TwoPebbleGameWins L k M N ↔ ∃ (a : Fin 2 → M) (b : Fin 2 → N), TwoPebbleWins L k a b := by
  rfl

theorem TwoPebbleWins.partialIso {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} {a : Fin 2 → M} {b : Fin 2 → N}
    (h : TwoPebbleWins L r a b) : ConstPartialIso L a b := by
  cases r with
  | zero => exact h
  | succ _ => exact h.1

/-- On constant-free signatures, `TwoPebbleWins L r a b` coincides with
`Cslib.Logic.FO.PebbleWins L r Set.univ a b`. -/
theorem twoPebbleWins_iff_cslibPebbleWins {L : Language.{u, v}} [IsEmpty L.Constants]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {r : ℕ} {a : Fin 2 → M} {b : Fin 2 → N},
      TwoPebbleWins L r a b ↔ PebbleWins L r Set.univ a b := by
  have hpi : ∀ {a : Fin 2 → M} {b : Fin 2 → N},
      ConstPartialIso L a b ↔ PartialIsoOn L Set.univ a b := by
    intro a b
    constructor
    · intro h
      refine ⟨fun i _ j _ => by simpa only [evalVarOrConst_inl] using h.eq_iff (.inl i) (.inl j),
        fun R f _ => ?_⟩
      have ha : (evalVarOrConst (L := L) a ∘ fun t => .inl (f t)) = a ∘ f :=
        funext fun t => evalVarOrConst_inl (L := L) a (f t)
      have hb : (evalVarOrConst (L := L) b ∘ fun t => .inl (f t)) = b ∘ f :=
        funext fun t => evalVarOrConst_inl (L := L) b (f t)
      simpa only [ha, hb] using h.relMap_iff R (fun t => .inl (f t))
    · intro h
      refine ⟨fun t₁ t₂ => ?_, fun R f => ?_⟩
      · rcases t₁ with i | c
        · rcases t₂ with j | c'
          · simpa only [evalVarOrConst_inl] using h.eq_iff i trivial j trivial
          · exact isEmptyElim c'
        · exact isEmptyElim c
      · let f' : Fin _ → Fin 2 := fun t =>
          match f t with
          | .inl i => i
          | .inr c => isEmptyElim c
        have ha : evalVarOrConst a ∘ f = a ∘ f' := funext fun t => by
          cases hft : f t with
          | inl i => simp [f', hft]
          | inr c => exact isEmptyElim c
        have hb : evalVarOrConst b ∘ f = b ∘ f' := funext fun t => by
          cases hft : f t with
          | inl i => simp [f', hft]
          | inr c => exact isEmptyElim c
        rw [ha, hb]
        exact h.relMap_iff R f' fun _ => trivial
  intro r
  induction r with
  | zero =>
    intro a b
    rw [twoPebbleWins_zero, pebbleWins_zero]
    exact hpi
  | succ r ih =>
    intro a b
    rw [twoPebbleWins_succ, pebbleWins_succ]
    refine and_congr hpi (and_congr ?_ ?_)
    · exact forall_congr' fun i => forall_congr' fun c => exists_congr fun d => by
        rw [Set.insert_eq_of_mem (Set.mem_univ i)]
        exact ih
    · exact forall_congr' fun i => forall_congr' fun d => exists_congr fun c => by
        rw [Set.insert_eq_of_mem (Set.mem_univ i)]
        exact ih

/-- Winning `r` rounds of the two-pebble game from `(a, b)` implies `a` and `b` agree on all
`FO²`-formulas of quantifier rank at most `r`. -/
theorem TwoPebbleWins.realize_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} {a : Fin 2 → M} {b : Fin 2 → N}
    (h : TwoPebbleWins L r a b) {φ : FO2Formula L} (hr : φ.quantifierRank ≤ r) :
    φ.Realize a ↔ φ.Realize b := by
  induction φ generalizing r a b with
  | falsum => simp only [ConstGenFormula.realize_falsum]
  | equal t₁ t₂ =>
    simp only [ConstGenFormula.realize_equal]
    exact h.partialIso.eq_iff t₁ t₂
  | rel R f =>
    simp only [ConstGenFormula.realize_rel]
    exact h.partialIso.relMap_iff R f
  | imp φ ψ ihφ ihψ =>
    simp only [ConstGenFormula.quantifierRank_imp, max_le_iff] at hr
    simp only [ConstGenFormula.realize_imp]
    exact imp_congr (ihφ h hr.1) (ihψ h hr.2)
  | quant q i φ ih =>
    cases q
    simp only [ConstGenFormula.quantifierRank_quant] at hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [ConstGenFormula.realize_quant, ExistentialQuant.eval_ex]
    exact ⟨fun ⟨c, hc⟩ => let ⟨d, hd⟩ := (twoPebbleWins_succ.1 h).2.1 i c;
        ⟨d, (ih hd (by omega)).1 hc⟩,
      fun ⟨d, hd⟩ => let ⟨c, hc⟩ := (twoPebbleWins_succ.1 h).2.2 i d;
        ⟨c, (ih hc (by omega)).2 hd⟩⟩

/-- **Theorem `th:EF` (`main.tex:888-891`)**: If Duplicator has a winning strategy in the
`k`-round two-pebble Ehrenfeucht–Fraïssé game on `A` and `B`, then `A ≡^{FO²}_k B`. -/
theorem fo2Equiv_of_twoPebbleGameWins {L : Language.{u, v}} {k : ℕ}
    {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L}
    (h : TwoPebbleGameWins L k A.carrier B.carrier) : FO2Equiv k A B := by
  rw [fo2Equiv_iff]
  obtain ⟨a, b, hab⟩ := h
  intro φ hsent hrank
  rw [ConstGenFormula.sentenceRealize_iff_realize hsent a,
    ConstGenFormula.sentenceRealize_iff_realize hsent b]
  exact hab.realize_iff hrank

/-! ### Bounded-index counting pebble game (`sec:counting`) -/

/-- Duplicator wins `r` rounds of the `m`-bounded two-pebble counting Ehrenfeucht–Fraïssé game
from `(a, b)` (Section 5, `main.tex:1182`): in each round Spoiler picks a structure, a pebble `i`,
and a subset `P` of size at most `m`; Duplicator responds with a subset `Q` of the same
cardinality in the other structure; Spoiler picks an element of `Q`, and Duplicator matches it
with an element of `P` to win the remaining rounds. -/
def CountingPebbleWins (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : ℕ → ℕ → (Fin 2 → M) → (Fin 2 → N) → Prop
  | 0, _, a, b => ConstPartialIso L a b
  | r + 1, m, a, b => ConstPartialIso L a b ∧
      (∀ (i : Fin 2) (P₀ : Finset M), P₀.card ≤ m →
        ∃ P₁ : Finset N, P₁.card = P₀.card ∧
          ∀ d ∈ P₁, ∃ c ∈ P₀,
            CountingPebbleWins L r m (Function.update a i c) (Function.update b i d)) ∧
      (∀ (i : Fin 2) (P₁ : Finset N), P₁.card ≤ m →
        ∃ P₀ : Finset M, P₀.card = P₁.card ∧
          ∀ c ∈ P₀, ∃ d ∈ P₁,
            CountingPebbleWins L r m (Function.update a i c) (Function.update b i d))

/-- Duplicator has a winning strategy in the `k`-round `m`-bounded counting two-pebble game on
`M` and `N`. -/
def CountingPebbleGameWins (L : Language.{u, v}) (k m : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∃ (a : Fin 2 → M) (b : Fin 2 → N), CountingPebbleWins L k m a b

theorem countingPebbleWins_zero {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {m : ℕ} {a : Fin 2 → M} {b : Fin 2 → N} :
    CountingPebbleWins L 0 m a b ↔ ConstPartialIso L a b := by
  rfl

theorem countingPebbleWins_succ {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r m : ℕ} {a : Fin 2 → M} {b : Fin 2 → N} :
    CountingPebbleWins L (r + 1) m a b ↔ ConstPartialIso L a b ∧
      (∀ (i : Fin 2) (P₀ : Finset M), P₀.card ≤ m →
        ∃ P₁ : Finset N, P₁.card = P₀.card ∧
          ∀ d ∈ P₁, ∃ c ∈ P₀,
            CountingPebbleWins L r m (Function.update a i c) (Function.update b i d)) ∧
      (∀ (i : Fin 2) (P₁ : Finset N), P₁.card ≤ m →
        ∃ P₀ : Finset M, P₀.card = P₁.card ∧
          ∀ c ∈ P₀, ∃ d ∈ P₁,
            CountingPebbleWins L r m (Function.update a i c) (Function.update b i d)) := by
  rfl

theorem countingPebbleGameWins_iff {L : Language.{u, v}} {k m : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    CountingPebbleGameWins L k m M N ↔
      ∃ (a : Fin 2 → M) (b : Fin 2 → N), CountingPebbleWins L k m a b := by
  rfl

theorem CountingPebbleWins.partialIso {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r m : ℕ} {a : Fin 2 → M} {b : Fin 2 → N}
    (h : CountingPebbleWins L r m a b) : ConstPartialIso L a b := by
  cases r with
  | zero => exact h
  | succ _ => exact h.1

/-- Extract a finite subset of cardinality `q` from any set of `encard` at least `q`. -/
private theorem exists_finset_card_eq_of_le_encard {α : Type w} {S : Set α} :
    ∀ {q : ℕ}, (q : ℕ∞) ≤ S.encard → ∃ P : Finset α, P.card = q ∧ ∀ x ∈ P, x ∈ S
  | 0, _ => ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | q + 1, hq => by
    classical
    have hne : S.Nonempty := by
      rw [← Set.one_le_encard_iff_nonempty]
      exact le_trans (by exact_mod_cast (Nat.succ_pos q : 1 ≤ q + 1)) hq
    obtain ⟨x, hx⟩ := hne
    have hdiff : (q : ℕ∞) ≤ (S \ {x}).encard := by
      have hins : insert x (S \ {x}) = S := Set.insert_sdiff_self_of_mem hx
      have hxnot : x ∉ S \ {x} := fun hm => hm.2 rfl
      have hcard : S.encard = (S \ {x}).encard + 1 := by
        rw [← Set.encard_insert_of_notMem hxnot, hins]
      rw [hcard, Nat.cast_add, Nat.cast_one] at hq
      exact WithTop.le_of_add_le_add_right (ENat.natCast_ne_top 1) hq
    obtain ⟨P, hPcard, hPsub⟩ := exists_finset_card_eq_of_le_encard hdiff
    have hxP : x ∉ P := fun hmem => (hPsub x hmem).2 rfl
    refine ⟨insert x P, by rw [Finset.card_insert_of_notMem hxP, hPcard], fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hyP
    · exact hx
    · exact (hPsub y hyP).1

/-- Soundness of the `m`-bounded counting two-pebble game for `C²`-formulas of quantifier rank
at most `r` and counting indexes at most `m` (Section 5 of `arXiv:2207.04986`). -/
theorem CountingPebbleWins.realize_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r m : ℕ} {a : Fin 2 → M} {b : Fin 2 → N}
    (h : CountingPebbleWins L r m a b) {φ : C2Formula L}
    (hr : φ.quantifierRank ≤ r) (hm : maxCountingIndex φ ≤ m) :
    φ.Realize a ↔ φ.Realize b := by
  induction φ generalizing r a b with
  | falsum => simp only [ConstGenFormula.realize_falsum]
  | equal t₁ t₂ =>
    simp only [ConstGenFormula.realize_equal]
    exact h.partialIso.eq_iff t₁ t₂
  | rel R f =>
    simp only [ConstGenFormula.realize_rel]
    exact h.partialIso.relMap_iff R f
  | imp φ ψ ihφ ihψ =>
    simp only [ConstGenFormula.quantifierRank_imp, max_le_iff] at hr
    simp only [maxCountingIndex_imp, max_le_iff] at hm
    simp only [ConstGenFormula.realize_imp]
    exact imp_congr (ihφ h hr.1 hm.1) (ihψ h hr.2 hm.2)
  | quant q i φ ih =>
    rcases q with ⟨q⟩
    simp only [ConstGenFormula.quantifierRank_quant] at hr
    simp only [maxCountingIndex_quant, max_le_iff] at hm
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [ConstGenFormula.realize_quant, CountingQuant.eval_atLeast]
    constructor
    · intro hM
      obtain ⟨P₀, hP₀card, hP₀sub⟩ := exists_finset_card_eq_of_le_encard hM
      obtain ⟨P₁, hP₁card, hP₁win⟩ := (countingPebbleWins_succ.1 h).2.1 i P₀ (hP₀card.symm ▸ hm.1)
      have hsub : (P₁ : Set N) ⊆ {d : N | φ.Realize (Function.update b i d)} := by
        intro d hd
        obtain ⟨c, hc, hwin⟩ := hP₁win d hd
        exact (ih hwin (by omega) hm.2).1 (hP₀sub c hc)
      calc (q : ℕ∞) = (P₁.card : ℕ∞) := by rw [hP₁card, hP₀card]
        _ = (P₁ : Set N).encard := (Set.encard_coe_eq_coe_finsetCard P₁).symm
        _ ≤ {d : N | φ.Realize (Function.update b i d)}.encard := Set.encard_le_encard hsub
    · intro hN
      obtain ⟨P₁, hP₁card, hP₁sub⟩ := exists_finset_card_eq_of_le_encard hN
      obtain ⟨P₀, hP₀card, hP₀win⟩ := (countingPebbleWins_succ.1 h).2.2 i P₁ (hP₁card.symm ▸ hm.1)
      have hsub : (P₀ : Set M) ⊆ {c : M | φ.Realize (Function.update a i c)} := by
        intro c hc
        obtain ⟨d, hd, hwin⟩ := hP₀win c hc
        exact (ih hwin (by omega) hm.2).2 (hP₁sub d hd)
      calc (q : ℕ∞) = (P₀.card : ℕ∞) := by rw [hP₀card, hP₁card]
        _ = (P₀ : Set M).encard := (Set.encard_coe_eq_coe_finsetCard P₀).symm
        _ ≤ {c : M | φ.Realize (Function.update a i c)}.encard := Set.encard_le_encard hsub

/-- If Duplicator wins the `k`-round `m`-bounded counting two-pebble game on `A` and `B`, then
`A ≡^{C²}_{k, m} B`. -/
theorem c2Equiv_of_countingPebbleGameWins {L : Language.{u, v}} {k m : ℕ}
    {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L}
    (h : CountingPebbleGameWins L k m A.carrier B.carrier) : C2Equiv k m A B := by
  rw [c2Equiv_iff]
  obtain ⟨a, b, hab⟩ := h
  intro φ hsent hrank hidx
  rw [ConstGenFormula.sentenceRealize_iff_realize hsent a,
    ConstGenFormula.sentenceRealize_iff_realize hsent b]
  exact hab.realize_iff hrank hidx

/-! ### Bridge between `FOEquiv`, `DuplicatorWins (relLang L)`, and `FODefinableOn` -/

/-- `r`-round Ehrenfeucht–Fraïssé equivalence of `A` and `B` over the relationalization
`relLang L`. -/
def RelFOEquiv {L : Language.{u, v}} (r : ℕ) (A : FinStruct.{u, v, w} L)
    (B : FinStruct.{u, v, w'} L) : Prop :=
  @DuplicatorWins (relLang L) A.carrier B.carrier (relStruct L A.carrier)
    (relStruct L B.carrier) r 0 default default

theorem relFOEquiv_iff {L : Language.{u, v}} {r : ℕ}
    {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L} :
    RelFOEquiv r A B ↔
      @DuplicatorWins (relLang L) A.carrier B.carrier (relStruct L A.carrier)
        (relStruct L B.carrier) r 0 default default := by
  rfl

theorem RelFOEquiv.symm {L : Language.{u, v}} {r : ℕ}
    {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L}
    (h : RelFOEquiv r A B) : RelFOEquiv r B A := by
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  exact DuplicatorWins.symm h

theorem RelFOEquiv.mono {L : Language.{u, v}} {r₁ r₂ : ℕ}
    {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L}
    (hle : r₁ ≤ r₂) (h : RelFOEquiv r₂ A B) : RelFOEquiv r₁ A B := by
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  exact DuplicatorWins.mono hle h

/-- `FO`-similarity at depth `r` over `L` implies `r`-round Ehrenfeucht–Fraïssé equivalence over
`relLang L` (using `Cslib.Logic.FO.duplicatorWins_of_forall_realize_iff`). -/
theorem relFOEquiv_of_foEquiv {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {r : ℕ}
    {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L}
    (h : FOEquiv r A B) : RelFOEquiv r A B := by
  rw [relFOEquiv_iff]
  rw [foEquiv_iff] at h
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  refine duplicatorWins_of_forall_realize_iff fun φ hφ => ?_
  have hL := h (ofRelFormula φ) (by rwa [quantifierRank_ofRelFormula])
  rw [Sentence.Realize, Sentence.Realize, Formula.Realize, Formula.Realize,
    realize_ofRelFormula, realize_ofRelFormula] at hL
  exact hL

/-- Any property `P ⊆ C` that is a union of `RelFOEquiv r` equivalence classes on `C` is
first-order definable on `C` by a finite disjunction of Hintikka sentences of quantifier rank
at most `r` (Section 2.2 of `arXiv:2207.04986`). -/
theorem foDefinableOn_of_relFOEquiv_closed {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {C P : Set (FinStruct.{u, v, w} L)} {r : ℕ}
    (hPC : P ⊆ C)
    (hclosed : ∀ A ∈ C, ∀ B ∈ C, RelFOEquiv r A B → (A ∈ P → B ∈ P)) :
    FODefinableOn C P := by
  rw [foDefinableOn_iff]
  let S : Set (RankType (relLang L) r 0) :=
    {T | ∃ A ∈ P, @rankType (relLang L) A.carrier (relStruct L A.carrier) r 0 default = T}
  let ψrel : (relLang L).Sentence := BoundedFormula.iSup fun T : S => hintikka T.1
  refine ⟨ofRelFormula ψrel, ?_⟩
  ext B
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hB
    refine ⟨hPC hB, ?_⟩
    rw [Sentence.Realize, Formula.Realize, realize_ofRelFormula]
    let _ := relStruct L B.carrier
    simp only [ψrel, BoundedFormula.realize_iSup, realize_hintikka, Subtype.exists]
    exact ⟨@rankType (relLang L) B.carrier (relStruct L B.carrier) r 0 default,
      ⟨B, hB, rfl⟩, rfl⟩
  · rintro ⟨hBC, hsat⟩
    rw [Sentence.Realize, Formula.Realize, realize_ofRelFormula] at hsat
    let _ := relStruct L B.carrier
    simp only [ψrel, BoundedFormula.realize_iSup, realize_hintikka, Subtype.exists] at hsat
    obtain ⟨T, ⟨A, hAP, hAT⟩, hBT⟩ := hsat
    have heq : RelFOEquiv r A B := by
      rw [relFOEquiv_iff]
      let _ := relStruct L A.carrier
      exact rankType_eq_iff.1 (hAT.trans hBT.symm)
    exact hclosed A (hPC hAP) B hBC heq hAP

/-- Build an isomorphism of ordered expansions from an `L`-isomorphism and order-preserving
linear orders. -/
private def equivOrderedOfLift {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (loM : LinearOrder M) (loN : LinearOrder N)
    (hlt : ∀ x y : M, loN.lt (e x) (e y) ↔ loM.lt x y) :
    @FirstOrder.Language.Equiv (withOrder L) M N
      (orderedStructure loM) (orderedStructure loN) :=
  let _ := orderedStructure (L := L) loM
  let _ := orderedStructure (L := L) loN
  { toEquiv := e.toEquiv
    map_fun' := fun f x =>
      (congrArg e.toFun (orderedStructure_funMap (L := L) loM f x)).trans
        ((e.map_fun' f x).trans (orderedStructure_funMap (L := L) loN f (e.toFun ∘ x)).symm)
    map_rel' := by
      intro n R x
      cases R with
      | base R' =>
        change @Structure.RelMap (withOrder L) N (orderedStructure loN) _ (OrderRel.base R')
          (e ∘ x) ↔ @Structure.RelMap (withOrder L) M (orderedStructure loM) _ (OrderRel.base R') x
        rw [orderedStructure_relMap_base loN, orderedStructure_relMap_base loM]
        exact e.map_rel' R' x
      | lt =>
        change @Structure.RelMap (withOrder L) N (orderedStructure loN) 2 OrderRel.lt (e ∘ x) ↔
          @Structure.RelMap (withOrder L) M (orderedStructure loM) 2 OrderRel.lt x
        rw [orderedStructure_relMap_lt loN, orderedStructure_relMap_lt loM]
        exact hlt (x 0) (x 1) }

/-- Isomorphic finite structures agree on all order-invariant `FO²`-sentences. -/
theorem oifo2Equiv_of_equiv {L : Language.{u, v}} {k : ℕ}
    {A B : FinStruct.{u, v, w} L} (e : A.carrier ≃[L] B.carrier) :
    OIFO2Equiv k A B := by
  rw [oifo2Equiv_iff]
  intro φ hinv _
  rw [isOrderInvariant_iff] at hinv
  rw [orderInvRealize_iff_exists hinv (Set.mem_univ A),
    orderInvRealize_iff_exists hinv (Set.mem_univ B)]
  constructor
  · rintro ⟨loA, hA⟩
    let loB : LinearOrder B.carrier := LinearOrder.lift' e.symm e.symm.injective
    refine ⟨loB, ?_⟩
    let _ := orderedStructure (L := L) loA
    let _ := orderedStructure (L := L) loB
    let eOrd := equivOrderedOfLift e loA loB (fun x y => by
      change loA.lt (e.symm (e x)) (e.symm (e y)) ↔ loA.lt x y
      simp)
    exact (ConstGenFormula.sentenceRealize_iff_of_equiv
      (fun q f pM pN h => by cases q; exact f.exists_congr h) eOrd φ).1 hA
  · rintro ⟨loB, hB⟩
    let loA : LinearOrder A.carrier := LinearOrder.lift' e e.injective
    refine ⟨loA, ?_⟩
    let _ := orderedStructure (L := L) loA
    let _ := orderedStructure (L := L) loB
    let eOrd := equivOrderedOfLift e loA loB (fun _ _ => Iff.rfl)
    exact (ConstGenFormula.sentenceRealize_iff_of_equiv
      (fun q f pM pN h => by cases q; exact f.exists_congr h) eOrd φ).2 hB

/-- Isomorphic finite structures agree on all order-invariant `C²`-sentences. -/
theorem oic2Equiv_of_equiv {L : Language.{u, v}} {k m : ℕ}
    {A B : FinStruct.{u, v, w} L} (e : A.carrier ≃[L] B.carrier) :
    OIC2Equiv k m A B := by
  rw [oic2Equiv_iff]
  intro φ hinv _ _
  rw [isOrderInvariant_iff] at hinv
  rw [orderInvRealize_iff_exists hinv (Set.mem_univ A),
    orderInvRealize_iff_exists hinv (Set.mem_univ B)]
  constructor
  · rintro ⟨loA, hA⟩
    let loB : LinearOrder B.carrier := LinearOrder.lift' e.symm e.symm.injective
    refine ⟨loB, ?_⟩
    let _ := orderedStructure (L := L) loA
    let _ := orderedStructure (L := L) loB
    let eOrd := equivOrderedOfLift e loA loB (fun x y => by
      change loA.lt (e.symm (e x)) (e.symm (e y)) ↔ loA.lt x y
      simp)
    exact (ConstGenFormula.sentenceRealize_iff_of_equiv
      (fun q f pM pN h => CountingQuant.eval_iff_of_equiv q f h) eOrd φ).1 hA
  · rintro ⟨loB, hB⟩
    let loA : LinearOrder A.carrier := LinearOrder.lift' e e.injective
    refine ⟨loA, ?_⟩
    let _ := orderedStructure (L := L) loA
    let _ := orderedStructure (L := L) loB
    let eOrd := equivOrderedOfLift e loA loB (fun _ _ => Iff.rfl)
    exact (ConstGenFormula.sentenceRealize_iff_of_equiv
      (fun q f pM pN h => CountingQuant.eval_iff_of_equiv q f h) eOrd φ).2 hB

end Papers.arxiv_2207_04986
