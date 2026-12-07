module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.OrthogonalCharThree.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric Embedding Bounds for Orthogonal 3-Transposition Groups over $\mathbb{F}_3$

This module establishes the symmetric embedding bounds $\varphi(G)$ and $PO_6^{+,+}(3)$ chain
extension properties for orthogonal 3-transposition groups over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$
from Section 4 of `arXiv:2203.10801`:

1. **Proposition 4** (`symEmbedBound_projOrthPlusPlusF3`, `symEmbedBound_pglOrthPlusPlusF3`,
   `symEmbedBound_orthReflectionGroupF3_plus_eq`):
   for $n \ge 3$, $\varphi(PO_n^{+,+}(3)) = \varphi(O_n^{+,+}(3)) = n$ if $n \equiv 1 \pmod 3$,
   and $n + 1$ otherwise.
2. **Proposition 5** (`symEmbedBound_projOrthMinusPlusF3`, `symEmbedBound_pglOrthMinusPlusF3`,
   `symEmbedBound_orthReflectionGroupF3_minus_eq`): for $n \ge 4$,
   $\varphi(PO_n^{-,+}(3)) = \varphi(O_n^{-,+}(3)) = n$ if $n \equiv 0 \pmod 3$, $n + 1$ if
   $n \equiv 2 \pmod 3$, and $n + 2$ if $n \equiv 1 \pmod 3$.
3. **Proposition 8** (`symEmbedBound_projOrthPlusPlusF3_one` through
   `symEmbedBound_pglOrthMinusPlusF3_three`): small-dimension formulas for $n \le 3$, resolving
   the unprojectivized reflection groups, the scalar projective quotients $O / (O \cap \{\pm I\})$,
   and the trivial central quotients $O / Z(O)$.
4. **$PO_6^{+,+}(3)$ 5-chain & 6-chain structure for Lemma 5**:
   - `existsUnique_extend_orthPlusPlusF3SixIndepFiveChain` and
     `existsUnique_prepend_orthPlusPlusF3SixIndepFiveChain`: every $\mathbb{F}_3$-linearly
     independent 5-chain in $PO_6^{+,+}(3)$ extends uniquely on the right and on the left
     (`k_6 = 1`).
   - `card_orthPlusPlusF3SixChains_six_eq_indepFive`: $|C_6(PO_6^{+,+}(3))|$ equals the number of
     $\mathbb{F}_3$-linearly independent 5-chains.
   - `exists_orthPlusPlusF3_six_fiveChain_no_extend`: explicit $\mathbb{F}_3$-linearly dependent
     5-chain in $PO_6^{+,+}(3)$ admitting neither a right nor a left extension to a 6-chain.

## Main declarations

- `Papers.arxiv_2203_10801.symEmbedBound_projOrthPlusPlusF3`,
  `Papers.arxiv_2203_10801.symEmbedBound_pglOrthPlusPlusF3`
- `Papers.arxiv_2203_10801.symEmbedBound_projOrthMinusPlusF3`,
  `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3`
- `Papers.arxiv_2203_10801.symEmbedBound_orthReflectionGroupF3_plus_eq`,
  `Papers.arxiv_2203_10801.symEmbedBound_orthReflectionGroupF3_minus_eq`
- `Papers.arxiv_2203_10801.symEmbedBound_pglOrthPlusPlusF3_one`,
  `Papers.arxiv_2203_10801.symEmbedBound_pglOrthPlusPlusF3_two`,
  `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3_one`,
  `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3_two`,
  `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3_three`
- `Papers.arxiv_2203_10801.existsUnique_extend_orthPlusPlusF3SixIndepFiveChain`
- `Papers.arxiv_2203_10801.existsUnique_prepend_orthPlusPlusF3SixIndepFiveChain`
- `Papers.arxiv_2203_10801.card_orthPlusPlusF3SixChains_six_eq_indepFive`
- `Papers.arxiv_2203_10801.exists_orthPlusPlusF3_six_fiveChain_no_extend`

## Source correspondence

- `main.tex`:
  - Proposition 4 (lines 156–168): `symEmbedBound_projOrthPlusPlusF3`,
    `symEmbedBound_pglOrthPlusPlusF3`.
  - Proposition 5 (lines 169–188): `symEmbedBound_projOrthMinusPlusF3`,
    `symEmbedBound_pglOrthMinusPlusF3`.
  - Proposition 8, $\mathbb{F}_3$ cases (lines 231–235): `symEmbedBound_projOrthPlusPlusF3_one`,
    `symEmbedBound_pglOrthPlusPlusF3_one`, `symEmbedBound_orthPlusPlusF3_two_group`,
    `symEmbedBound_projOrthPlusPlusF3_two`, `symEmbedBound_pglOrthPlusPlusF3_two`,
    `symEmbedBound_orthMinusPlusF3_one_group`, `symEmbedBound_projOrthMinusPlusF3_one`,
    `symEmbedBound_pglOrthMinusPlusF3_one`, `symEmbedBound_orthMinusPlusF3_two_group`,
    `symEmbedBound_projOrthMinusPlusF3_two`, `symEmbedBound_pglOrthMinusPlusF3_two`,
    `symEmbedBound_orthMinusPlusF3_three_group`, `symEmbedBound_projOrthMinusPlusF3_three`,
    `symEmbedBound_pglOrthMinusPlusF3_three`.
  - Lemma 5 $PO_6^{+,+}(3)$ counting step (lines 256–258):
    `existsUnique_extend_orthPlusPlusF3SixIndepFiveChain`,
    `existsUnique_prepend_orthPlusPlusF3SixIndepFiveChain`,
    `card_orthPlusPlusF3SixChains_six_eq_indepFive`,
    `exists_orthPlusPlusF3_six_fiveChain_no_extend`.

## Implementation notes

- `main.tex:231–235` (Proposition 8): we distinguish the scalar projective orthogonal group
  `pglOrthGroupF3` ($O / (O \cap \{\pm I\})$) from the central quotient `projOrthGroupF3`
  ($O / Z(O)$). For $n \ge 3$ ($\mu = +$) and $n \ge 4$ ($\mu = -$), $Z(O) = O \cap \{\pm I\}$
  so the two quotients are canonically isomorphic. For $(n, \mu) \in \{(2, +), (2, -), (3, -)\}$,
  the scalar quotient `pglOrthGroupF3` satisfies Proposition 8's $\varphi = 2$ verbatim, while
  only $PO_1^{-,+}(3) = O_1^{-,+}(3) / \{\pm I\} = \{1\}$ drops to $\varphi = 1$ (whereas the
  central quotient `projOrthGroupF3` is trivial with $\varphi = 1$ for all four abelian cases
  $(2, +), (1, -), (2, -), (3, -)$).
- `main.tex:256–258` (Lemma 5): in $PO_6^{+,+}(3)$, $\mathbb{F}_3$-linearly independent 5-chains
  extend uniquely to 6-chains (`k_6 = 1`), whereas $\mathbb{F}_3$-linearly dependent 5-chains
  (`exists_orthPlusPlusF3_six_fiveChain_no_extend`) have `0` extensions.
-/

public section

namespace Papers.arxiv_2203_10801

private local instance instFiniteOrthGrpF3 (n : ℕ) (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3)) :
    Finite (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  Finite.of_injective (fun g ↦ (g.1 : (Fin n → ZMod 3) → (Fin n → ZMod 3)))
    (fun _ _ h ↦ Subtype.ext (LinearEquiv.ext (congrFun h)))

section ChainBoundsHelpers

private abbrev OrthGrp {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) :=
  TauCeti.QuadraticMap.orthogonalGroup Q

/-- When `QuotientGroup.mk : G → G ⧸ N` is injective on `D` and avoids `1` in a finite
3-transposition group `(G, D)`, quotienting by `N` preserves `symEmbedBound`. -/
theorem symEmbedBound_quotient_eq_of_injOn {G : Type*} [Group G] [Finite G] {D : Set G}
    (hG : PaperLib.Group.IsThreeTranspositionGroup G D) (N : Subgroup G) [N.Normal]
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ N) D)
    (hone : (1 : G ⧸ N) ∉ QuotientGroup.mk '' D) :
    PaperLib.Group.symEmbedBound G D =
      PaperLib.Group.symEmbedBound (G ⧸ N) (QuotientGroup.mk '' D) := by
  have hQ := isThreeTranspositionGroup_quotient_of_one_notMem hG N hone
  rw [PaperLib.Group.symEmbedBound_eq_maxChainLength_add_one hG
      (PaperLib.Group.hasBoundedChainLength_of_finite D),
    PaperLib.Group.symEmbedBound_eq_maxChainLength_add_one hQ
      (PaperLib.Group.hasBoundedChainLength_of_finite (QuotientGroup.mk '' D)),
    PaperLib.Group.maxChainLength_def, PaperLib.Group.maxChainLength_def]
  congr 2; ext m
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨QuotientGroup.mk ∘ c,
      (isTranspositionChain_quotient_iff_of_injOn hG.conj_mem N hinj hc.1).mpr hc⟩,
    fun ⟨c', hc'⟩ ↦ by
      obtain ⟨c, _, hc⟩ := exists_lift_transpositionChain_of_injOn hG.conj_mem N hinj hc'
      exact ⟨c, hc⟩⟩

private lemma orthReflectionChainOfVecs {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {Q : QuadraticForm (ZMod 3) V}
    (hinj : Set.InjOn (QuotientGroup.mk : orthReflectionGroupF3 Q 1 → projOrthGroupF3 Q 1)
      (orthReflectionGenSetF3 Q 1))
    {m : ℕ} (v : Fin m → V) (hv : ∀ i, Q (v i) = 1)
    (hne : ∀ i j : Fin m, i ≠ j → v i ≠ v j ∧ v i ≠ -v j)
    (hchain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 Q 1)
      (fun i ↦ QuotientGroup.mk (orthReflectionGenF3 Q (v i) (hv i))) := by
  rw [projOrthReflectionSetF3_def, show (fun i ↦ QuotientGroup.mk
    (orthReflectionGenF3 Q (π := 1) (v i) (hv i))) = QuotientGroup.mk ∘ fun i ↦
    orthReflectionGenF3 Q (π := 1) (v i) (hv i) from rfl,
    isTranspositionChain_quotient_iff_of_injOn (conj_mem_orthReflectionGenSetF3 Q 1) _ hinj
    (fun i ↦ orthReflectionGenF3_mem Q (π := 1) (v i) (hv i)),
    PaperLib.Group.isTranspositionChain_iff]
  refine ⟨fun i ↦ orthReflectionGenF3_mem Q (π := 1) (v i) (hv i),
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 := congrArg (fun g : orthReflectionGroupF3 Q 1 ↦ (g : OrthGrp Q)) hij
    rcases (orthReflectionF3_eq_iff Q (π := 1) (hv i) (hv j)).mp h1 with h | h <;>
      [by_contra hij_ne; by_contra hij_ne]
    · exact (hne i j hij_ne).1 h
    · exact (hne i j hij_ne).2 h
  · have hne' : orthReflectionF3 Q (π := 1) (v i) (hv i) ≠
        orthReflectionF3 Q (π := 1) (v j) (hv j) := fun h ↦ by
      rcases (orthReflectionF3_eq_iff Q (π := 1) (hv i) (hv j)).mp h with h0 | h0
      · exact (hne i j hij).1 h0
      · exact (hne i j hij).2 h0
    have hcomm_iff : Commute (orthReflectionGenF3 Q (π := 1) (v i) (hv i))
        (orthReflectionGenF3 Q (π := 1) (v j) (hv j)) ↔
        Commute (orthReflectionF3 Q (π := 1) (v i) (hv i))
          (orthReflectionF3 Q (π := 1) (v j) (hv j)) :=
      ⟨fun hc ↦ Subtype.ext_iff.mp hc.eq, fun hc ↦ Subtype.ext hc.eq⟩
    rw [hcomm_iff, commute_orthReflectionF3_iff_of_ne Q (hv i) (hv j) hne', hchain i j hij]

private lemma exists_normOneVecChain_of_chain {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {Q : QuadraticForm (ZMod 3) V}
    (hinj : Set.InjOn (QuotientGroup.mk : orthReflectionGroupF3 Q 1 → projOrthGroupF3 Q 1)
      (orthReflectionGenSetF3 Q 1))
    {m : ℕ} {c : Fin m → projOrthGroupF3 Q 1}
    (hc : PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 Q 1) c) :
    ∃ (v : Fin m → V) (hv : ∀ i, Q (v i) = 1),
      (∀ i, c i = QuotientGroup.mk (orthReflectionGenF3 Q (π := 1) (v i) (hv i))) ∧
      (∀ i j : Fin m, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) ∧
      (∀ i j : Fin m, i ≠ j →
        (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) := by
  rw [projOrthReflectionSetF3_def] at hc
  obtain ⟨d, hmk, hd⟩ := exists_lift_transpositionChain_of_injOn
    (conj_mem_orthReflectionGenSetF3 Q 1) _ hinj hc
  choose v hv hdv using fun i ↦ hd.1 i
  refine ⟨v, hv, fun i ↦ (hmk i).symm.trans (congrArg QuotientGroup.mk (Subtype.ext (hdv i))),
    fun i j hij ↦ ⟨fun h ↦ hij (hd.2.1 (Subtype.ext (by
        rw [hdv i, hdv j]
        exact (orthReflectionF3_eq_iff Q (π := 1) (hv i) (hv j)).mpr (.inl h)))),
      fun h ↦ hij (hd.2.1 (Subtype.ext (by
        rw [hdv i, hdv j]
        exact (orthReflectionF3_eq_iff Q (π := 1) (hv i) (hv j)).mpr (.inr h))))⟩,
    fun i j hij ↦ ?_⟩
  have hne : orthReflectionF3 Q (π := 1) (v i) (hv i) ≠
      orthReflectionF3 Q (π := 1) (v j) (hv j) := by
    rw [← hdv i, ← hdv j]; exact fun h ↦ hij (hd.2.1 (Subtype.ext h))
  have hcomm_iff : Commute (d i) (d j) ↔
      Commute (orthReflectionF3 Q (π := 1) (v i) (hv i))
        (orthReflectionF3 Q (π := 1) (v j) (hv j)) :=
    ⟨fun hc0 ↦ by
       have h1 := congrArg (fun g : orthReflectionGroupF3 Q 1 ↦ (g : OrthGrp Q)) hc0.eq
       simp only [Subgroup.coe_mul, hdv] at h1; exact h1,
     fun hc0 ↦ Subtype.ext (by
       change (d i : OrthGrp Q) * d j = d j * d i; rw [hdv i, hdv j]; exact hc0)⟩
  rw [← commute_orthReflectionF3_iff_of_ne Q (π := 1) (hv i) (hv j) hne, ← hcomm_iff]
  exact hd.2.2 i j hij

private lemma hne_of_f3Chain {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {Q : QuadraticForm (ZMod 3) V} {m : ℕ} (hm : 3 ≤ m) {v : Fin m → V} (hv : ∀ i, Q (v i) = 1)
    (hchain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    ∀ i j : Fin m, i ≠ j → v i ≠ v j ∧ v i ≠ -v j := by
  have hwit : ∀ {i j : Fin m} (k : Fin m), k ≠ i → k ≠ j →
      (Q.polarBilin (v k) (v i) = 0 ↔ ¬ Q.polarBilin (v k) (v j) = 0) →
      v i ≠ v j ∧ v i ≠ -v j := fun {i j} k _ _ hiff ↦
    ⟨fun h ↦ by
       rw [h] at hiff
       exact (fun hp ↦ hiff.mp hp hp) (hiff.mpr fun hp ↦ hiff.mp hp hp),
     fun h ↦ by
       rw [h, map_neg, neg_eq_zero] at hiff
       exact (fun hp ↦ hiff.mp hp hp) (hiff.mpr fun hp ↦ hiff.mp hp hp)⟩
  intro i j hij
  by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  · wlog hlt : i.1 < j.1 generalizing i j
    · obtain ⟨h1, h2⟩ := this j i hij.symm hadj.symm (by omega)
      exact ⟨h1.symm, fun h ↦ h2 (neg_eq_iff_eq_neg.mp h.symm)⟩
    by_cases hi0 : i.1 = 0
    · exact hwit ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))
        (by rw [hchain ⟨2, by omega⟩ i (Fin.ne_of_val_ne (by simp; omega)),
          hchain ⟨2, by omega⟩ j (Fin.ne_of_val_ne (by simp; omega))]; simp; omega)
    · exact hwit ⟨i.1 - 1, by omega⟩ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))
        (by rw [hchain ⟨i.1 - 1, by omega⟩ i (Fin.ne_of_val_ne (by simp; omega)),
          hchain ⟨i.1 - 1, by omega⟩ j (Fin.ne_of_val_ne (by simp; omega))]; simp; omega)
  · have hb0 := (hchain i j hij).mpr ⟨fun h ↦ hadj (.inl h), fun h ↦ hadj (.inr h)⟩
    have hdiag : Q.polarBilin (v i) (v i) ≠ 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat, hv]; decide
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := hb0; rw [← h] at h1; exact hdiag h1
    · have h1 := hb0
      rw [show v j = -v i from neg_eq_iff_eq_neg.mp h.symm, map_neg, neg_eq_zero] at h1
      exact hdiag h1

private lemma f3Chain_snoc {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {Q : QuadraticForm (ZMod 3) V} {m : ℕ} {v : Fin m → V}
    (hchain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    {w : V} (hadj : ∀ (hm : 1 ≤ m), Q.polarBilin (v ⟨m - 1, by omega⟩) w ≠ 0)
    (horth : ∀ i : Fin m, i.1 + 1 < m → Q.polarBilin (v i) w = 0) :
    ∀ i j : Fin (m + 1), i ≠ j →
      (Q.polarBilin ((Fin.snoc v w : Fin (m + 1) → V) i)
        ((Fin.snoc v w : Fin (m + 1) → V) j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
  have hlast : ∀ i : Fin m, Q.polarBilin (v i) w = 0 ↔ i.1 + 1 ≠ m ∧ m + 1 ≠ i.1 := fun i ↦ by
    by_cases him : i.1 + 1 = m
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact ⟨fun h0 ↦ absurd (hi_eq ▸ h0) (hadj (by omega)), fun h ↦ absurd him h.1⟩
    · exact ⟨fun _ ↦ ⟨him, by omega⟩, fun _ ↦ horth i (by omega)⟩
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact absurd rfl hij
  · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q w (v j')]
    simpa [QuadraticMap.polarBilin_apply_apply, and_comm] using hlast j'
  · simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last] using hlast i'
  · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
      hchain i' j' fun h ↦ hij (congrArg Fin.castSucc h)

private lemma no_projOrthChain_of_dim_lt {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Module.Finite (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V}
    (hinj : Set.InjOn (QuotientGroup.mk : orthReflectionGroupF3 Q 1 → projOrthGroupF3 Q 1)
      (orthReflectionGenSetF3 Q 1))
    {m : ℕ} (hm : Module.finrank (ZMod 3) V < m) (c : Fin (m + 1) → projOrthGroupF3 Q 1) :
    ¬ PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 Q 1) c := by
  intro hc; obtain ⟨v, _, _, _, hv_chain⟩ := exists_normOneVecChain_of_chain hinj hc
  have hli := linearIndependent_of_bilinChain Q.polarBilin v
    (fun i j hij ↦ (hv_chain i j (Fin.ne_of_val_ne (by omega))).mpr ⟨by omega, by omega⟩)
    (fun i h0 ↦ ((hv_chain i.castSucc i.succ (Fin.ne_of_val_ne (by simp))).mp h0).1 (by simp))
  have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega

private lemma linearIndependent_of_f3Chain_not_mod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] {m : ℕ} (hm : m % 3 ≠ 2) {Q : QuadraticForm (ZMod 3) V}
    {v : Fin m → V} (hv : ∀ i, Q (v i) = 1)
    (hv_chain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    LinearIndependent (ZMod 3) v := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h3 : (3 : ZMod 3) = 0 := rfl
  have hpair : ∀ t : Fin m, ∑ i : Fin m, c i * Q.polarBilin (v i) (v t) = 0 := fun t ↦ by
    have h0 : Q.polarBilin (∑ i : Fin m, c i • v i) (v t) = 0 := by
      rw [hc, map_zero, LinearMap.zero_apply]
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using h0
  have hb_ne : ∀ k (hk : k + 1 < m), Q.polarBilin (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) ≠ 0 :=
    fun k hk h0 ↦ ((hv_chain ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.ne_of_val_ne (by simp))).mp h0).1 rfl
  have hb_sq : ∀ k (hk : k + 1 < m), Q.polarBilin (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) ^ 2 = 1 :=
    fun k hk ↦ by rcases zmod3_cases (Q.polarBilin (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩)) with
      h0 | h1 | hm1 <;> [exact absurd h0 (hb_ne k hk); rw [h1]; rw [hm1]] <;> decide
  have hdiag : ∀ i : Fin m, Q.polarBilin (v i) (v i) = 2 := fun i ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat, hv, mul_one]
  have hsymm : ∀ i j : Fin m, Q.polarBilin (v j) (v i) = Q.polarBilin (v i) (v j) :=
    fun i j ↦ QuadraticMap.polar_comm Q (v j) (v i)
  have hstep : ∀ (a : ℕ) (ha : a + 1 < m),
      (a = 0 ∨ ∃ (ha0 : a ≠ 0), c ⟨a - 1, by omega⟩ = 0) →
      c ⟨a, by omega⟩ = Q.polarBilin (v ⟨a, by omega⟩) (v ⟨a + 1, ha⟩) * c ⟨a + 1, ha⟩ := by
    intro a ha hprev; have ht := hpair ⟨a, by omega⟩
    rw [sum_fin_f3 (insert (⟨a - 1, by omega⟩ : Fin m) ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset _)) _
      fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
        rw [(hv_chain i ⟨a, by omega⟩ (Fin.ne_of_val_ne hi.2.1)).mpr
          ⟨by dsimp only; omega, by dsimp only; omega⟩, mul_zero]] at ht
    rcases hprev with rfl | ⟨ha0, hca0⟩
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _),
        Finset.sum_pair (Fin.ne_of_val_ne (by simp)), hdiag, hsymm ⟨0, by omega⟩ ⟨1, ha⟩] at ht
      set b := Q.polarBilin (v ⟨0, by omega⟩) (v ⟨1, ha⟩)
      linear_combination 2 * ht - (c ⟨0, by omega⟩ + b * c ⟨1, ha⟩) * h3
    · rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_pair (Fin.ne_of_val_ne (by simp)), hca0, zero_mul, zero_add,
        hdiag, hsymm ⟨a, by omega⟩ ⟨a + 1, ha⟩] at ht
      set b := Q.polarBilin (v ⟨a, by omega⟩) (v ⟨a + 1, ha⟩)
      linear_combination 2 * ht - (c ⟨a, by omega⟩ + b * c ⟨a + 1, ha⟩) * h3
  have hzero_succ : ∀ (a : ℕ) (ha2 : a + 2 < m),
      c ⟨a, by omega⟩ =
        Q.polarBilin (v ⟨a, by omega⟩) (v ⟨a + 1, by omega⟩) * c ⟨a + 1, by omega⟩ →
      c ⟨a + 2, ha2⟩ = 0 := by
    intro a ha2 h01; have ht := hpair ⟨a + 1, by omega⟩
    rw [sum_fin_f3 ({⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, ha2⟩} : Finset (Fin m)) _
      fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
        rw [(hv_chain i ⟨a + 1, by omega⟩ (Fin.ne_of_val_ne hi.2.1)).mpr
          ⟨by dsimp only; omega, by dsimp only; omega⟩, mul_zero],
      Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (Fin.ne_of_val_ne (by simp)),
      hdiag, hsymm ⟨a + 1, by omega⟩ ⟨a + 2, ha2⟩, h01] at ht
    have hmul0 : c ⟨a + 2, ha2⟩ * Q.polarBilin (v ⟨a + 1, by omega⟩) (v ⟨a + 2, ha2⟩) = 0 := by
      have hb02 := hb_sq a (by omega)
      linear_combination ht - c ⟨a + 1, by omega⟩ * hb02 - c ⟨a + 1, by omega⟩ * h3
    exact (mul_eq_zero.mp hmul0).resolve_right (hb_ne (a + 1) ha2)
  have hrec : ∀ q : ℕ,
      (∀ (hk : 3 * q + 1 < m), c ⟨3 * q, by omega⟩ =
        Q.polarBilin (v ⟨3 * q, by omega⟩) (v ⟨3 * q + 1, hk⟩) * c ⟨3 * q + 1, hk⟩) ∧
      (∀ (hk : 3 * q + 2 < m), c ⟨3 * q + 2, hk⟩ = 0) := by
    intro q; induction q with
    | zero =>
      have h01 := fun hk ↦ hstep 0 hk (Or.inl rfl)
      exact ⟨h01, fun hk ↦ hzero_succ 0 hk (h01 (by omega))⟩
    | succ q ih =>
      have h01 := fun hk ↦ hstep (3 * (q + 1)) hk
        (Or.inr ⟨by omega, by simpa [Nat.mul_add] using ih.2 (by omega)⟩)
      exact ⟨h01, fun hk ↦ hzero_succ (3 * (q + 1)) hk (h01 (by omega))⟩
  by_contra hne; push Not at hne
  let S := Finset.univ.filter (fun i : Fin m ↦ c i ≠ 0)
  have hS : S.Nonempty := ⟨hne.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  let k := S.max' hS
  have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hgt : ∀ i : Fin m, k < i → c i = 0 := fun i hi ↦ by_contra fun hci ↦
    not_lt_of_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) hi
  by_cases hmod2 : k.1 % 3 = 2
  · exact hk_ne (by
      rw [show k = ⟨3 * (k.1 / 3) + 2, by omega⟩ from Fin.ext (by simp; omega)]
      exact (hrec (k.1 / 3)).2 (by omega))
  · by_cases hmod1 : k.1 % 3 = 1
    · have hk1 : k.1 + 1 < m := by omega
      have ht := hpair ⟨k.1 + 1, hk1⟩
      rw [Fintype.sum_eq_single k fun i hik ↦ by
        rcases lt_or_gt_of_ne hik with hlt | hgt'
        · rw [(hv_chain i ⟨k.1 + 1, hk1⟩ (Fin.ne_of_val_ne (by simp; omega))).mpr
            ⟨by simp; omega, by simp; omega⟩, mul_zero]
        · rw [hgt i hgt', zero_mul]] at ht
      exact hk_ne ((mul_eq_zero.mp ht).resolve_right (hb_ne k.1 hk1))
    · have ht := hpair k
      rw [Fintype.sum_eq_single k fun i hik ↦ by
        rcases lt_or_gt_of_ne hik with hlt | hgt'
        · by_cases hpred : i.1 + 1 = k.1
          · rw [show i = ⟨3 * (k.1 / 3 - 1) + 2, by omega⟩ from Fin.ext (by simp; omega),
              (hrec (k.1 / 3 - 1)).2 (by omega), zero_mul]
          · rw [(hv_chain i k hik).mpr ⟨by simp; omega, by simp; omega⟩, mul_zero]
        · rw [hgt i hgt', zero_mul], hdiag] at ht
      exact hk_ne (by linear_combination 2 * ht - c k * h3)

private lemma not_isometryEquiv_orthFormPlusF3_orthFormMinusF3 {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty ((orthFormPlusF3 n).IsometryEquiv (orthFormMinusF3 n)) := by
  refine ⟨fun e ↦ ?_⟩
  let M : Matrix (Fin n) (Fin n) (ZMod 3) := Matrix.of fun i j ↦ e (Pi.single j 1) i
  let D : Matrix (Fin n) (Fin n) (ZMod 3) :=
    Matrix.diagonal fun i : Fin n ↦ if i.1 + 1 = n then (-1 : ZMod 3) else 1
  have hmat : M.transpose * D * M = 1 := by
    ext j k
    calc (M.transpose * D * M) j k
        = ∑ i : Fin n, (if i.1 + 1 = n then (-1 : ZMod 3) else 1) *
            e (Pi.single j 1) i * e (Pi.single k 1) i := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single i
            (fun b _ hb ↦ by simp [D, Matrix.diagonal_apply_ne _ hb])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
          simp only [M, D, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
          ring
      _ = (orthFormMinusF3 n).polarBilin (e (Pi.single j 1)) (e (Pi.single k 1)) :=
          (orthFormMinusF3_polarBilin_apply n _ _).symm
      _ = (orthFormPlusF3 n).polarBilin (Pi.single j 1) (Pi.single k 1) := by
          simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, e.map_app]
      _ = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) j k := by
          rw [orthFormPlusF3_polarBilin_apply, Matrix.one_apply,
            Fintype.sum_eq_single j fun i hij ↦ by simp [Pi.single_apply, hij]]
          by_cases hjk : j = k <;> simp [hjk]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_one]
    at hdet
  have hprod : (∏ i : Fin n, (if i.1 + 1 = n then (-1 : ZMod 3) else 1)) = -1 := by
    rw [Finset.prod_eq_single ⟨n - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hn]
    · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simp; omega)) hi
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod] at hdet; rcases zmod3_cases M.det with h | h | h <;> rw [h] at hdet <;> contradiction

private lemma not_exists_chain_of_not_isometryEquiv {n : ℕ} (hn3 : n % 3 ≠ 2)
    {Q₁ Q₂ : QuadraticForm (ZMod 3) (Fin n → ZMod 3)} (hno_iso : IsEmpty (Q₁.IsometryEquiv Q₂))
    {v : Fin n → (Fin n → ZMod 3)} (hv : ∀ i, Q₁ (v i) = 1)
    (hv_chain : ∀ i j : Fin n, i ≠ j →
      (Q₁.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    {w : Fin n → (Fin n → ZMod 3)} (hw : ∀ j, Q₂ (w j) = 1)
    (hw_chain : ∀ i j : Fin n, i ≠ j →
      (Q₂.polarBilin (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) : False := by
  have hv_li := linearIndependent_of_f3Chain_not_mod2 hn3 hv hv_chain
  have hw_li := linearIndependent_of_f3Chain_not_mod2 hn3 hw hw_chain
  let s := signSeqF3 Q₁ Q₂ (le_refl n) v w
  let w' : Fin n → (Fin n → ZMod 3) := fun i ↦ s i.1 • w i
  have hw'_li := linearIndependent_smul_pm_f3 hw_li (fun i ↦ signSeqF3_pm Q₁ Q₂ (le_refl n) v w i.1)
  have hw'_bilin := signSeqF3_polarBilin Q₁ Q₂ (le_refl n) hv hv_chain hw hw_chain
  let bv := Module.Basis.mk hv_li (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hv_li).trans (by simp))).ge
  let bw' := Module.Basis.mk hw'_li (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hw'_li).trans (by simp))).ge
  let Φ := bv.equiv bw' (Equiv.refl (Fin n))
  have hΦ_bv : ∀ i : Fin n, Φ (bv i) = w' i := fun i ↦ by
    simp only [Φ, Module.Basis.equiv_apply, Equiv.refl_apply]
    exact Module.Basis.mk_apply hw'_li _ i
  have hbilin : ∀ x y, Q₂.polarBilin (Φ x) (Φ y) = Q₁.polarBilin x y := fun x y ↦ by
    have hx : x = ∑ i, bv.repr x i • bv i := (bv.sum_repr x).symm
    have hy : y = ∑ j, bv.repr y j • bv j := (bv.sum_repr y).symm
    have hΦx : Φ x = ∑ i, bv.repr x i • w' i := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hΦ_bv]
    have hΦy : Φ y = ∑ j, bv.repr y j • w' j := by
      conv_lhs => rw [hy, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hΦ_bv]
    rw [hΦx, hΦy]; conv_rhs => rw [hx, hy]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      bv, Module.Basis.coe_mk]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (bv.repr y i * ·)
      (Finset.sum_congr rfl fun j _ ↦ by dsimp only [w']; rw [hw'_bilin j i])
  refine hno_iso.false ⟨Φ, fun x ↦ ?_⟩
  have hxx := hbilin x x
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
    Nat.cast_ofNat] at hxx
  have h3 : (3 : ZMod 3) = 0 := rfl; linear_combination 2 * hxx - (Q₂ (Φ x) - Q₁ x) * h3

end ChainBoundsHelpers

section Prop4AndProp5

private lemma natCast_zmod3_eq (m : ℕ) : (m : ZMod 3) = ((m % 3 : ℕ) : ZMod 3) := by
  calc (m : ZMod 3) = ((3 * (m / 3) + m % 3 : ℕ) : ZMod 3) :=
        congrArg Nat.cast (Nat.div_add_mod m 3).symm
    _ = ((m % 3 : ℕ) : ZMod 3) := by
        push_cast; rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, zero_add]

private lemma sum_ite_lt_f3 (n k : ℕ) (hk : k ≤ n) :
    (∑ j : Fin n, if j.1 < k then (1 : ZMod 3) else 0) = (k : ZMod 3) := by
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).card =
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
  simp at hcard; simp [hcard]

private lemma sum_split_last2_f3 {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ZMod 3) :
    ∑ j : Fin n, f j =
      (∑ j : Fin n, if j.1 < n - 2 then f j else 0) +
        f ⟨n - 2, by omega⟩ + f ⟨n - 1, by omega⟩ := by
  let a : Fin n := ⟨n - 2, by omega⟩; let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b]; omega)
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, f j =
      ∑ j : Fin n, if j.1 < n - 2 then f j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun j ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff, a, b]
    omega
  rw [hrest]; ring

private def vecLast2F3 (n : ℕ) (c x y : ZMod 3) : Fin n → ZMod 3 :=
  fun j ↦ if j.1 < n - 2 then c else if j.1 = n - 2 then x else y

private lemma orthFormPlusF3_vecLast2 {n : ℕ} (hn : 2 ≤ n) (c x y : ZMod 3) :
    orthFormPlusF3 n (vecLast2F3 n c x y) =
      -(((n - 2 : ℕ) : ZMod 3) * c ^ 2 + x ^ 2 + y ^ 2) := by
  rw [orthFormPlusF3_apply, sum_split_last2_f3 hn]
  have hinit : (∑ j : Fin n, if j.1 < n - 2 then (vecLast2F3 n c x y j) ^ 2 else 0) =
      ((n - 2 : ℕ) : ZMod 3) * c ^ 2 := by
    rw [← sum_ite_lt_f3 n (n - 2) (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 < n - 2 <;> simp [vecLast2F3, hj]
  rw [hinit]; simp [vecLast2F3, show ¬ (n - 1 < n - 2) by omega, show n - 1 ≠ n - 2 by omega]

private lemma orthFormMinusF3_vecLast2 {n : ℕ} (hn : 2 ≤ n) (c x y : ZMod 3) :
    orthFormMinusF3 n (vecLast2F3 n c x y) =
      -(((n - 2 : ℕ) : ZMod 3) * c ^ 2 + x ^ 2 - y ^ 2) := by
  rw [orthFormMinusF3_apply_eq (by omega), orthFormPlusF3_vecLast2 hn]
  simp only [vecLast2F3, show ¬ (n - 1 < n - 2) by omega, show n - 1 ≠ n - 2 by omega, ↓reduceIte]
  ring

private lemma polar_minus_vecLast2 {n : ℕ} (hn : 2 ≤ n) (c₁ x₁ y₁ c₂ x₂ y₂ : ZMod 3) :
    (orthFormMinusF3 n).polarBilin (vecLast2F3 n c₁ x₁ y₁) (vecLast2F3 n c₂ x₂ y₂) =
      ((n - 2 : ℕ) : ZMod 3) * (c₁ * c₂) + x₁ * x₂ - y₁ * y₂ := by
  rw [orthFormMinusF3_polarBilin_apply, sum_split_last2_f3 hn]
  have hinit : (∑ j : Fin n, if j.1 < n - 2 then
        (if j.1 + 1 = n then (-1 : ZMod 3) else 1) *
          vecLast2F3 n c₁ x₁ y₁ j * vecLast2F3 n c₂ x₂ y₂ j else 0) =
      ((n - 2 : ℕ) : ZMod 3) * (c₁ * c₂) := by
    rw [← sum_ite_lt_f3 n (n - 2) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < n - 2
    · simp [vecLast2F3, hj, show ¬ (j.1 + 1 = n) by omega]
    · simp [hj]
  rw [hinit]; simp [vecLast2F3, show ¬ (n - 1 < n - 2) by omega, show n - 1 ≠ n - 2 by omega,
    show ¬ (n - 2 + 1 = n) by omega, show n - 1 + 1 = n by omega]; ring

private lemma polar_plus_diff_vecLast2 {n k : ℕ} (hk : k + 1 < n) (c x y : ZMod 3) :
    (orthFormPlusF3 n).polarBilin (diffF3 n k) (vecLast2F3 n c x y) =
      if k + 3 < n then 0 else if k + 3 = n then c - x else x - y := by
  rw [polar_diag_diffF3_left hk _ (fun _ ↦ 1)
    (fun a b ↦ by rw [orthFormPlusF3_polarBilin_apply]; simp) rfl rfl]
  simp only [vecLast2F3]; split_ifs <;> first | omega | ring

private lemma polar_minus_diff_vecLast2 {n k : ℕ} (hk : k + 2 < n) (c x y : ZMod 3) :
    (orthFormMinusF3 n).polarBilin (diffF3 n k) (vecLast2F3 n c x y) =
      if k + 3 < n then 0 else c - x := by
  rw [polar_diag_diffF3_left (by omega) _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
    (orthFormMinusF3_polarBilin_apply n) (by simp; omega) (by simp; omega)]
  simp only [vecLast2F3]; split_ifs <;> first | omega | ring

private def baseDiffPlus (n : ℕ) : Fin (n - 1) → (Fin n → ZMod 3) := fun k ↦ diffF3 n k.1
private def baseDiffMinus (n : ℕ) : Fin (n - 2) → (Fin n → ZMod 3) := fun k ↦ diffF3 n k.1

private lemma baseDiffPlus_chain {n : ℕ} :
    ∀ i j : Fin (n - 1), i ≠ j →
      ((orthFormPlusF3 n).polarBilin (baseDiffPlus n i) (baseDiffPlus n j) = 0 ↔
        i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
  intro i j hij; simp only [baseDiffPlus]
  by_cases h1 : j.1 = i.1 + 1
  · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h1, polar_plus_diffF3_succ n i.1 (by omega)]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim (h.1 rfl)⟩
  · by_cases h2 : i.1 = j.1 + 1
    · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply, show i = ⟨j.1 + 1, by omega⟩ from Fin.ext h2,
        polar_plus_diffF3_succ n j.1 (by omega)]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim (h.2 rfl)⟩
    · have hb : (orthFormPlusF3 n).polarBilin (diffF3 n i.1) (diffF3 n j.1) = 0 := by
        rw [polar_diag_diffF3_left (by omega) _ (fun _ ↦ 1)
          (fun a b ↦ by rw [orthFormPlusF3_polarBilin_apply]; simp) rfl rfl]
        simp [show i.1 ≠ j.1 from Fin.val_ne_of_ne hij,
          show i.1 ≠ j.1 + 1 by omega, show i.1 + 1 ≠ j.1 by omega]
      exact ⟨fun _ ↦ ⟨fun h ↦ h1 h.symm, fun h ↦ h2 h.symm⟩, fun _ ↦ hb⟩

private lemma baseDiffMinus_chain {n : ℕ} :
    ∀ i j : Fin (n - 2), i ≠ j →
      ((orthFormMinusF3 n).polarBilin (baseDiffMinus n i) (baseDiffMinus n j) = 0 ↔
        i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
  intro i j hij; simp only [baseDiffMinus]
  by_cases h1 : j.1 = i.1 + 1
  · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h1, polar_minus_diffF3_succ n i.1 (by omega)]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim (h.1 rfl)⟩
  · by_cases h2 : i.1 = j.1 + 1
    · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply, show i = ⟨j.1 + 1, by omega⟩ from Fin.ext h2,
        polar_minus_diffF3_succ n j.1 (by omega)]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim (h.2 rfl)⟩
    · have hb : (orthFormMinusF3 n).polarBilin (diffF3 n i.1) (diffF3 n j.1) = 0 := by
        rw [polar_diag_diffF3_left (by omega) _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
          (orthFormMinusF3_polarBilin_apply n) (by simp; omega) (by simp; omega)]
        simp [show i.1 ≠ j.1 from Fin.val_ne_of_ne hij,
          show i.1 ≠ j.1 + 1 by omega, show i.1 + 1 ≠ j.1 by omega]
      exact ⟨fun _ ↦ ⟨fun h ↦ h1 h.symm, fun h ↦ h2 h.symm⟩, fun _ ↦ hb⟩

private lemma exists_plus_chain_last {n : ℕ} (hn : 3 ≤ n) (y : ZMod 3)
    (hw_norm : orthFormPlusF3 n (vecLast2F3 n 1 1 y) = 1) (hy_ne : (1 : ZMod 3) ≠ y) :
    ∃ (v : Fin n → (Fin n → ZMod 3)) (_ : ∀ i, orthFormPlusF3 n (v i) = 1),
      ∀ i j : Fin n, i ≠ j →
        ((orthFormPlusF3 n).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
  let w := vecLast2F3 n 1 1 y
  have hsnoc := f3Chain_snoc (v := baseDiffPlus n) baseDiffPlus_chain (w := w)
    (fun _ ↦ by
      dsimp [baseDiffPlus, w]; rw [polar_plus_diff_vecLast2 (by omega)]
      simp only [show ¬ (n - 1 - 1 + 3 < n) by omega, show ¬ (n - 1 - 1 + 3 = n) by omega,
        ↓reduceIte]; exact sub_ne_zero.mpr hy_ne)
    (fun i hi ↦ by
      dsimp [baseDiffPlus, w]; rw [polar_plus_diff_vecLast2 (by omega)]
      split_ifs <;> first | omega | ring)
  let raw : Fin (n - 1 + 1) → (Fin n → ZMod 3) := Fin.snoc (baseDiffPlus n) w
  have hlen : n = n - 1 + 1 := by omega
  have hraw_n : ∀ k : Fin (n - 1 + 1), orthFormPlusF3 n (raw k) = 1 :=
    Fin.lastCases (by simpa [raw] using hw_norm)
      (fun j ↦ by simpa [raw, baseDiffPlus] using orthFormPlusF3_diffF3 n j.1 (by omega))
  refine ⟨fun i ↦ raw (i.cast hlen), fun i ↦ hraw_n (i.cast hlen), fun i j hij ↦ by
    simpa [raw] using hsnoc (i.cast hlen) (j.cast hlen) ((Fin.cast_injective hlen).ne hij)⟩

private lemma exists_plus_chain_mod0 {n : ℕ} (hn : 3 ≤ n) (hm : n % 3 = 0) :
    ∃ (v : Fin n → (Fin n → ZMod 3)) (_ : ∀ i, orthFormPlusF3 n (v i) = 1),
      ∀ i j : Fin n, i ≠ j →
        ((orthFormPlusF3 n).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) :=
  exists_plus_chain_last hn 0 (by
    rw [orthFormPlusF3_vecLast2 (by omega), natCast_zmod3_eq, show (n - 2) % 3 = 1 by omega]
    decide) (by decide)

private lemma exists_minus_chain_mod1 {n : ℕ} (hn : 4 ≤ n) (hm : n % 3 = 1) :
    ∃ (v : Fin (n + 1) → (Fin n → ZMod 3)) (_ : ∀ i, orthFormMinusF3 n (v i) = 1),
      ∀ i j : Fin (n + 1), i ≠ j →
        ((orthFormMinusF3 n).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
  have hcast : ((n - 2 : ℕ) : ZMod 3) = 2 := by
    rw [natCast_zmod3_eq, show (n - 2) % 3 = 2 by omega]; rfl
  let w₁ := vecLast2F3 n 1 (-1) 1; let w₂ := vecLast2F3 n 1 1 (-1); let w₃ := vecLast2F3 n 1 1 1
  have hw₁_n : orthFormMinusF3 n w₁ = 1 := by
    rw [orthFormMinusF3_vecLast2 (by omega), hcast]; decide
  have hw₂_n : orthFormMinusF3 n w₂ = 1 := by
    rw [orthFormMinusF3_vecLast2 (by omega), hcast]; decide
  have hw₃_n : orthFormMinusF3 n w₃ = 1 := by
    rw [orthFormMinusF3_vecLast2 (by omega), hcast]; decide
  have hc1 := f3Chain_snoc (v := baseDiffMinus n) baseDiffMinus_chain (w := w₁)
    (fun _ ↦ by
      dsimp [baseDiffMinus, w₁]; rw [polar_minus_diff_vecLast2 (by omega)]
      suffices (1 : ZMod 3) + 1 ≠ 0 by
        simpa [show ¬ (n - 2 - 1 + 3 < n) by omega, show n - 2 - 1 + 3 = n by omega] using this
      decide)
    (fun i hi ↦ by
      dsimp [baseDiffMinus, w₁]; rw [polar_minus_diff_vecLast2 (by omega)]
      rw [ite_eq_left_iff.mpr (by omega)])
  let raw1 : Fin (n - 2 + 1) → (Fin n → ZMod 3) := Fin.snoc (baseDiffMinus n) w₁
  have hc2 := f3Chain_snoc (v := raw1) hc1 (w := w₂)
    (fun _ ↦ by
      have hl : (⟨n - 2 + 1 - 1, by omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) := Fin.ext rfl
      rw [hl]; dsimp [raw1, w₁, w₂]; rw [Fin.snoc_last, polar_minus_vecLast2 (by omega), hcast]
      decide)
    (Fin.lastCases (fun h ↦ by simp at h) fun i' hi' ↦ by
      dsimp [raw1]; rw [Fin.snoc_castSucc]; dsimp [baseDiffMinus, w₂]
      rw [polar_minus_diff_vecLast2 (by omega)]; split_ifs <;> first | omega | ring)
  let raw2 : Fin (n - 2 + 1 + 1) → (Fin n → ZMod 3) := Fin.snoc raw1 w₂
  have hc3 := f3Chain_snoc (v := raw2) hc2 (w := w₃)
    (fun _ ↦ by
      have hl : (⟨n - 2 + 1 + 1 - 1, by omega⟩ : Fin (n - 2 + 1 + 1)) = Fin.last (n - 2 + 1) :=
        Fin.ext rfl
      rw [hl]; dsimp [raw2, w₂, w₃]; rw [Fin.snoc_last, polar_minus_vecLast2 (by omega), hcast]
      decide)
    (Fin.lastCases (fun h ↦ by simp at h) fun i' hi' ↦ by
      dsimp [raw2]; rw [Fin.snoc_castSucc]
      revert hi'
      refine Fin.lastCases (fun _ ↦ ?_) (fun i'' hi'' ↦ ?_) i'
      · dsimp [raw1, w₁, w₃]; rw [Fin.snoc_last, polar_minus_vecLast2 (by omega), hcast]; decide
      · dsimp [raw1]; rw [Fin.snoc_castSucc]; dsimp [baseDiffMinus, w₃]
        rw [polar_minus_diff_vecLast2 (by omega)]; split_ifs <;> first | omega | ring)
  let raw : Fin (n - 2 + 1 + 1 + 1) → (Fin n → ZMod 3) := Fin.snoc raw2 w₃
  have hlen : n + 1 = n - 2 + 1 + 1 + 1 := by omega
  have hraw_n : ∀ k : Fin (n - 2 + 1 + 1 + 1), orthFormMinusF3 n (raw k) = 1 :=
    Fin.lastCases (by simpa [raw] using hw₃_n)
      (Fin.lastCases (by simpa [raw, raw2] using hw₂_n)
        (Fin.lastCases (by simpa [raw, raw2, raw1] using hw₁_n) fun j ↦ by
          simpa [raw, raw2, raw1, baseDiffMinus] using orthFormMinusF3_diffF3 n j.1 (by omega)))
  refine ⟨fun i ↦ raw (i.cast hlen), fun i ↦ hraw_n (i.cast hlen), fun i j hij ↦ by
    simpa [raw] using hc3 (i.cast hlen) (j.cast hlen) (Fin.cast_injective hlen |>.ne hij)⟩

/-- **Proposition 4** (`main.tex`, lines 156–168):
for `G = PO_n^{+,+}(3)` with `n ≥ 3`, `symEmbedBound G D = n` if `n % 3 = 1`, and `n + 1`
otherwise. -/
theorem symEmbedBound_projOrthPlusPlusF3 {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormPlusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) =
    if n % 3 = 1 then n else n + 1 := by
  have hG := isThreeTranspositionGroup_projOrthGroupF3_plus hn
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simpa [Module.finrank_pi] using hn) (orthFormPlusF3 n)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar hn hz)
  by_cases hm1 : n % 3 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
    have hlen : n - 1 + 1 = n := by omega
    conv_rhs => rw [← hlen]
    change symEmbedBound _ _ = n - 1 + 1
    refine symEmbedBound_eq_of_chain_bounds hG
      ⟨fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 n) (π := 1) (baseDiffPlus n i)
        (orthFormPlusF3_diffF3 n i.1 (by omega))),
        orthReflectionChainOfVecs hinj (baseDiffPlus n)
          (fun i ↦ orthFormPlusF3_diffF3 n i.1 (by omega))
          (hne_of_f3Chain (by omega) (fun i ↦ orthFormPlusF3_diffF3 n i.1 (by omega))
            baseDiffPlus_chain)
          baseDiffPlus_chain⟩
      fun c hc ↦ ?_
    let c' : Fin n → projOrthGroupF3 (orthFormPlusF3 n) 1 := fun i ↦ c (i.cast hlen.symm)
    have hc' : IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) c' :=
      ⟨fun i ↦ hc.1 _, fun i j hij ↦ (Fin.cast_injective hlen.symm) (hc.2.1 hij),
       fun i j hij ↦ hc.2.2 _ _ ((Fin.cast_injective hlen.symm).ne hij)⟩
    obtain ⟨v, hv, _, _, hv_chain⟩ := exists_normOneVecChain_of_chain hinj hc'
    obtain ⟨w, hw, hw_chain⟩ := exists_minus_chain_mod1 (by omega : 4 ≤ n) hm1
    exact not_exists_chain_of_not_isometryEquiv (by omega : n % 3 ≠ 2)
      (not_isometryEquiv_orthFormPlusF3_orthFormMinusF3 (by omega)) hv hv_chain
      (fun i ↦ hw i.castSucc) (fun i j hij ↦ by
        simpa using hw_chain i.castSucc j.castSucc (Fin.castSucc_inj.ne.mpr hij))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]
    have hex : ∃ (v : Fin n → (Fin n → ZMod 3)) (_ : ∀ i, orthFormPlusF3 n (v i) = 1),
        ∀ i j : Fin n, i ≠ j →
          ((orthFormPlusF3 n).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 2) with hm0 | hm2
      · exact exists_plus_chain_mod0 hn hm0
      · exact exists_plus_chain_last hn (-1) (by
          rw [orthFormPlusF3_vecLast2 (by omega), natCast_zmod3_eq,
            show (n - 2) % 3 = 0 by omega]; decide) (by decide)
    obtain ⟨v, hv, hv_chain⟩ := hex
    change symEmbedBound _ _ = n + 1
    refine symEmbedBound_eq_of_chain_bounds hG
      ⟨fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 n) (π := 1) (v i) (hv i)),
        orthReflectionChainOfVecs hinj v hv (hne_of_f3Chain hn hv hv_chain) hv_chain⟩
      fun c hc ↦ ?_
    obtain ⟨u, hu, _, _, hu_chain⟩ := exists_normOneVecChain_of_chain hinj hc
    have hcard :=
      (linearIndependent_of_f3Chain_not_mod2 (by omega : (n + 1) % 3 ≠ 2) hu
        hu_chain).fintype_card_le_finrank
    simp at hcard

/-- Unprojectivized reflection group `O_n^{+,+}(3)` (`n ≥ 3`) has the same `symEmbedBound` as
`PO_n^{+,+}(3)`. -/
theorem symEmbedBound_orthReflectionGroupF3_plus_eq {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormPlusF3 n) 1)
      (orthReflectionGenSetF3 (orthFormPlusF3 n) 1) =
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormPlusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) := by
  obtain ⟨hinj, hone⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simpa [Module.finrank_pi] using hn) (orthFormPlusF3 n)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar hn hz)
  rw [projOrthReflectionSetF3_def] at hone ⊢
  exact symEmbedBound_quotient_eq_of_injOn
    (isThreeTranspositionGroup_orthReflectionGroupF3 (orthFormPlusF3 n) 1) _ hinj hone

/-- **Proposition 4** (scalar projective quotient `PO_n^{+,+}(3) = O_n^{+,+}(3) / (O ∩ {±I})`,
`main.tex`, lines 156–168): for `n ≥ 3`,
`symEmbedBound = n` if `n % 3 = 1`, and `n + 1` otherwise. -/
theorem symEmbedBound_pglOrthPlusPlusF3 {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormPlusF3 n) 1)
      (pglOrthReflectionSetF3 (orthFormPlusF3 n) 1) =
    if n % 3 = 1 then n else n + 1 :=
  (transpositionMulEquiv_pglOrthPlusF3 hn).symEmbedBound_eq.trans
    (symEmbedBound_projOrthPlusPlusF3 hn)

/-- **Proposition 5** (`main.tex`, lines 169–188):
for `G = PO_n^{-,+}(3)` with `n ≥ 4`, `symEmbedBound G D = n` if `n % 3 = 0`,
`n + 1` if `n % 3 = 2`, and `n + 2` if `n % 3 = 1`. -/
theorem symEmbedBound_projOrthMinusPlusF3 {n : ℕ} (hn : 4 ≤ n) :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormMinusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) =
    if n % 3 = 0 then n else if n % 3 = 2 then n + 1 else n + 2 := by
  have hG := isThreeTranspositionGroup_projOrthGroupF3_minus hn
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simpa [Module.finrank_pi] using (by omega : 3 ≤ n)) (orthFormMinusF3 n)
    (fun _ hz ↦ center_orthReflectionGroupF3_minus_eq_scalar hn hz)
  by_cases hm0 : n % 3 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)]
    conv_rhs => rw [show n = (n - 1) + 1 by omega]
    have hcast : ((n - 2 : ℕ) : ZMod 3) = 1 := by
      rw [natCast_zmod3_eq, show (n - 2) % 3 = 1 by omega]; rfl
    let w := vecLast2F3 n 1 (-1) 0
    have hw_n : orthFormMinusF3 n w = 1 := by
      rw [orthFormMinusF3_vecLast2 (by omega), hcast]; decide
    have hsnoc := f3Chain_snoc (v := baseDiffMinus n) baseDiffMinus_chain (w := w)
      (fun _ ↦ by
        dsimp [baseDiffMinus, w]; rw [polar_minus_diff_vecLast2 (by omega)]
        suffices (1 : ZMod 3) + 1 ≠ 0 by
          simpa [show ¬ (n - 2 - 1 + 3 < n) by omega, show n - 2 - 1 + 3 = n by omega] using this
        decide)
      (fun i hi ↦ by
        dsimp [baseDiffMinus, w]; rw [polar_minus_diff_vecLast2 (by omega)]
        rw [ite_eq_left_iff.mpr (by omega)])
    let raw : Fin (n - 2 + 1) → (Fin n → ZMod 3) := Fin.snoc (baseDiffMinus n) w
    have hlen : n - 1 = n - 2 + 1 := by omega
    have hraw_n : ∀ k : Fin (n - 2 + 1), orthFormMinusF3 n (raw k) = 1 :=
      Fin.lastCases (by simpa [raw] using hw_n) fun j ↦ by
        simpa [raw, baseDiffMinus] using orthFormMinusF3_diffF3 n j.1 (by omega)
    have hraw_ch : ∀ i j : Fin (n - 1), i ≠ j →
        ((orthFormMinusF3 n).polarBilin (raw (i.cast hlen)) (raw (j.cast hlen)) = 0 ↔
          i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := fun i j hij ↦ by
      simpa [raw] using hsnoc (i.cast hlen) (j.cast hlen) ((Fin.cast_injective hlen).ne hij)
    change symEmbedBound _ _ = n - 1 + 1
    refine symEmbedBound_eq_of_chain_bounds hG
      ⟨fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormMinusF3 n) (π := 1)
          (raw (i.cast hlen)) (hraw_n _)),
        orthReflectionChainOfVecs hinj (fun i ↦ raw (i.cast hlen)) (fun i ↦ hraw_n _)
          (hne_of_f3Chain (by omega) (fun i ↦ hraw_n (i.cast hlen)) hraw_ch) hraw_ch⟩
      fun c hc ↦ ?_
    let c' : Fin n → projOrthGroupF3 (orthFormMinusF3 n) 1 :=
      fun i ↦ c (i.cast (by omega))
    have hc' : IsTranspositionChain (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) c' :=
      ⟨fun i ↦ hc.1 _, fun i j hij ↦ (Fin.cast_injective (by omega)) (hc.2.1 hij),
       fun i j hij ↦ hc.2.2 _ _ ((Fin.cast_injective (by omega)).ne hij)⟩
    obtain ⟨v, hv, _, _, hv_chain⟩ := exists_normOneVecChain_of_chain hinj hc'
    obtain ⟨u, hu, hu_chain⟩ := exists_plus_chain_mod0 (by omega) hm0
    exact not_exists_chain_of_not_isometryEquiv (by omega : n % 3 ≠ 2)
      (not_isometryEquiv_orthFormPlusF3_orthFormMinusF3 (by omega)) hu hu_chain hv hv_chain
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
    by_cases hm2 : n % 3 = 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h)]
      have hcast : ((n - 2 : ℕ) : ZMod 3) = 0 := by
        rw [natCast_zmod3_eq, show (n - 2) % 3 = 0 by omega]; rfl
      let w₁ := vecLast2F3 n 1 0 1; let w₂ := vecLast2F3 n 0 0 1
      have hw₁_n : orthFormMinusF3 n w₁ = 1 := by
        rw [orthFormMinusF3_vecLast2 (by omega), hcast]; decide
      have hw₂_n : orthFormMinusF3 n w₂ = 1 := by
        rw [orthFormMinusF3_vecLast2 (by omega), hcast]; decide
      have hc1 := f3Chain_snoc (v := baseDiffMinus n) baseDiffMinus_chain (w := w₁)
        (fun _ ↦ by
          dsimp [baseDiffMinus, w₁]; rw [polar_minus_diff_vecLast2 (by omega)]
          simp [show ¬ (n - 2 - 1 + 3 < n) by omega])
        (fun i hi ↦ by
          dsimp [baseDiffMinus, w₁]; rw [polar_minus_diff_vecLast2 (by omega)]
          rw [ite_eq_left_iff.mpr (by omega)])
      let raw1 : Fin (n - 2 + 1) → (Fin n → ZMod 3) := Fin.snoc (baseDiffMinus n) w₁
      have hc2 := f3Chain_snoc (v := raw1) hc1 (w := w₂)
        (fun _ ↦ by
          have hl : (⟨n - 2 + 1 - 1, by omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) := Fin.ext rfl
          rw [hl]; dsimp [raw1, w₁, w₂]; rw [Fin.snoc_last, polar_minus_vecLast2 (by omega), hcast]
          decide)
        (Fin.lastCases (fun h ↦ by simp at h) fun i' hi' ↦ by
          dsimp [raw1]; rw [Fin.snoc_castSucc]; dsimp [baseDiffMinus, w₂]
          rw [polar_minus_diff_vecLast2 (by omega)]; split_ifs <;> first | omega | ring)
      let raw : Fin (n - 2 + 1 + 1) → (Fin n → ZMod 3) := Fin.snoc raw1 w₂
      have hlen : n = n - 2 + 1 + 1 := by omega
      have hraw_n : ∀ k : Fin (n - 2 + 1 + 1), orthFormMinusF3 n (raw k) = 1 :=
        Fin.lastCases (by simpa [raw] using hw₂_n) (Fin.lastCases (by simpa [raw, raw1] using hw₁_n)
          fun j ↦ by simpa [raw, raw1, baseDiffMinus] using orthFormMinusF3_diffF3 n j.1 (by omega))
      have hraw_ch : ∀ i j : Fin n, i ≠ j →
          ((orthFormMinusF3 n).polarBilin (raw (i.cast hlen)) (raw (j.cast hlen)) = 0 ↔
            i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := fun i j hij ↦ by
        simpa [raw] using hc2 (i.cast hlen) (j.cast hlen) ((Fin.cast_injective hlen).ne hij)
      change symEmbedBound _ _ = n + 1
      refine symEmbedBound_eq_of_chain_bounds hG
        ⟨fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormMinusF3 n) (π := 1)
            (raw (i.cast hlen)) (hraw_n _)),
          orthReflectionChainOfVecs hinj (fun i ↦ raw (i.cast hlen))
            (fun i ↦ hraw_n (i.cast hlen))
            (hne_of_f3Chain (by omega) (fun i ↦ hraw_n (i.cast hlen)) hraw_ch) hraw_ch⟩
        fun c hc ↦ ?_
      obtain ⟨v, hv, _, _, hv_chain⟩ := exists_normOneVecChain_of_chain hinj hc
      have hcard :=
        (linearIndependent_of_f3Chain_not_mod2 (by omega : (n + 1) % 3 ≠ 2) hv
          hv_chain).fintype_card_le_finrank
      simp at hcard
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2)]
      obtain ⟨v, hv, hv_chain⟩ := exists_minus_chain_mod1 hn (by omega)
      exact symEmbedBound_eq_of_chain_bounds hG
        ⟨fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormMinusF3 n) (π := 1) (v i) (hv i)),
          orthReflectionChainOfVecs hinj v hv (hne_of_f3Chain (by omega) hv hv_chain) hv_chain⟩
        (no_projOrthChain_of_dim_lt hinj (by simp))

/-- Unprojectivized reflection group `O_n^{-,+}(3)` (`n ≥ 4`) has the same `symEmbedBound` as
`PO_n^{-,+}(3)`. -/
theorem symEmbedBound_orthReflectionGroupF3_minus_eq {n : ℕ} (hn : 4 ≤ n) :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormMinusF3 n) 1)
      (orthReflectionGenSetF3 (orthFormMinusF3 n) 1) =
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormMinusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) := by
  obtain ⟨hinj, hone⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simpa [Module.finrank_pi] using (by omega : 3 ≤ n)) (orthFormMinusF3 n)
    (fun _ hz ↦ center_orthReflectionGroupF3_minus_eq_scalar hn hz)
  rw [projOrthReflectionSetF3_def] at hone ⊢
  exact symEmbedBound_quotient_eq_of_injOn
    (isThreeTranspositionGroup_orthReflectionGroupF3 (orthFormMinusF3 n) 1) _ hinj hone

/-- **Proposition 5** (scalar projective quotient `PO_n^{-,+}(3) = O_n^{-,+}(3) / (O ∩ {±I})`,
`main.tex`, lines 169–188): for `n ≥ 4`,
`symEmbedBound = n` if `n % 3 = 0`, `n + 1` if `n % 3 = 2`, and `n + 2` if `n % 3 = 1`. -/
theorem symEmbedBound_pglOrthMinusPlusF3 {n : ℕ} (hn : 4 ≤ n) :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormMinusF3 n) 1)
      (pglOrthReflectionSetF3 (orthFormMinusF3 n) 1) =
    if n % 3 = 0 then n else if n % 3 = 2 then n + 1 else n + 2 :=
  (transpositionMulEquiv_pglOrthMinusF3 hn).symEmbedBound_eq.trans
    (symEmbedBound_projOrthMinusPlusF3 hn)

end Prop4AndProp5

section Prop8

private lemma symEmbedBound_of_subsingleton {G : Type*} [Group G] [Subsingleton G] (D : Set G) :
    PaperLib.Group.symEmbedBound G D = 1 := by
  rw [PaperLib.Group.symEmbedBound_def]; apply le_antisymm
  · refine csSup_le ⟨0, 1, fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ ⟨a, _, _, _⟩ ↦ a.elim0⟩ fun n ⟨ψ, hinj, _⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    have hsw : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ = 1 :=
      hinj (Subsingleton.elim _ _)
    have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).1) hsw
    simp at h0
  · refine le_csSup ⟨1, fun n ⟨ψ, hinj, _⟩ ↦ by
        by_contra hlt; push Not at hlt
        have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).1)
          (hinj (Subsingleton.elim (ψ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) (ψ 1)))
        simp at h0⟩ ?_
    exact ⟨1, fun _ _ _ ↦ Subsingleton.elim _ _,
      fun τ ⟨a, b, hab, _⟩ ↦ absurd (Subsingleton.elim a b) hab⟩

private lemma symEmbedBound_quotient_of_eq_top {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : N = ⊤) (D : Set (G ⧸ N)) : PaperLib.Group.symEmbedBound (G ⧸ N) D = 1 :=
  let _ : Subsingleton (G ⧸ N) :=
    ⟨fun a b ↦ QuotientGroup.induction_on a fun _ ↦ QuotientGroup.induction_on b fun _ ↦
      QuotientGroup.eq.mpr (hN ▸ Subgroup.mem_top _)⟩
  symEmbedBound_of_subsingleton D

private lemma commute_orthReflectionGenSetF3_of_all_polar_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V)
    (hortho : ∀ v u : V, Q v = 1 → Q u = 1 → v ≠ u → v ≠ -u → Q.polarBilin v u = 0)
    (d₁ : orthReflectionGroupF3 Q 1) (hd₁ : d₁ ∈ orthReflectionGenSetF3 Q 1)
    (d₂ : orthReflectionGroupF3 Q 1) (hd₂ : d₂ ∈ orthReflectionGenSetF3 Q 1) :
    Commute d₁ d₂ := by
  obtain ⟨v₁, hv₁, h₁⟩ := hd₁; obtain ⟨v₂, hv₂, h₂⟩ := hd₂
  by_cases heq : orthReflectionF3 Q (π := 1) v₁ hv₁ = orthReflectionF3 Q (π := 1) v₂ hv₂
  · rw [Subtype.ext (h₁.trans (heq.trans h₂.symm))]
  · have hc := (commute_orthReflectionF3_iff_of_ne Q (π := 1) hv₁ hv₂ heq).mpr
      (hortho v₁ v₂ hv₁ hv₂
        (fun h ↦ heq ((orthReflectionF3_eq_iff Q (π := 1) hv₁ hv₂).mpr (.inl h)))
        (fun h ↦ heq ((orthReflectionF3_eq_iff Q (π := 1) hv₁ hv₂).mpr (.inr h))))
    rw [← h₁, ← h₂] at hc; exact Subtype.ext hc.eq

private lemma symEmbedBound_orth_and_proj_of_all_polar_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V)
    (hne : ∃ v : V, Q v = 1)
    (hortho : ∀ v u : V, Q v = 1 → Q u = 1 → v ≠ u → v ≠ -u → Q.polarBilin v u = 0) :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 Q 1) (orthReflectionGenSetF3 Q 1) = 2 ∧
    PaperLib.Group.symEmbedBound (projOrthGroupF3 Q 1) (projOrthReflectionSetF3 Q 1) = 1 := by
  obtain ⟨v₀, hv₀⟩ := hne
  have h3 := isThreeTranspositionGroup_orthReflectionGroupF3 Q 1
  have hcomm := commute_orthReflectionGenSetF3_of_all_polar_zero Q hortho
  have hcent_top : Subgroup.center (orthReflectionGroupF3 Q 1) = ⊤ := eq_top_iff.mpr fun x _ ↦
    Subgroup.mem_center_iff.mpr fun y ↦ (Subgroup.closure_induction (p := fun y _ ↦ Commute y x)
      (fun b hb ↦ Subgroup.closure_induction (p := fun x _ ↦ Commute b x)
        (fun a ha ↦ hcomm b hb a ha) (Commute.one_right b)
        (fun _ _ _ _ ih1 ih2 ↦ Commute.mul_right ih1 ih2) (fun _ _ ih ↦ Commute.inv_right ih)
        (h3.closure_eq_top ▸ Subgroup.mem_top x))
      (Commute.one_left x) (fun _ _ _ _ ih1 ih2 ↦ Commute.mul_left ih1 ih2)
      (fun _ _ ih ↦ Commute.inv_left ih) (h3.closure_eq_top ▸ Subgroup.mem_top y)).eq
  refine ⟨symEmbedBound_eq_of_chain_bounds h3
      ⟨fun _ : Fin 1 ↦ orthReflectionGenF3 Q (π := 1) v₀ hv₀,
        ⟨fun _ ↦ orthReflectionGenF3_mem Q (π := 1) v₀ hv₀, fun i j _ ↦ Subsingleton.elim i j,
         fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩
      (fun c hc ↦ ((hc.2.2 0 1 (by decide)).mp (hcomm _ (hc.1 0) _ (hc.1 1))).1 rfl),
    symEmbedBound_quotient_of_eq_top _ hcent_top _⟩

private lemma symEmbedBound_pglOrth_eq_two_of_all_polar_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V)
    (hne : ∃ v : V, Q v = 1)
    (hortho : ∀ v u : V, Q v = 1 → Q u = 1 → v ≠ u → v ≠ -u → Q.polarBilin v u = 0)
    (hno_scalar : ∀ v : V, Q v = 1 → ∃ x : V, Q.polarBilin v x = 0 ∧ x ≠ 0) :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 Q 1) (pglOrthReflectionSetF3 Q 1) = 2 := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hone : (1 : pglOrthGroupF3 Q 1) ∉ pglOrthReflectionSetF3 Q 1 := by
    rintro ⟨d, ⟨v, hv, hdv⟩, h1⟩
    obtain ⟨ε, hε, hscal⟩ := (QuotientGroup.eq_one_iff d).mp h1
    rcases hε with rfl | rfl
    · exact orthReflectionF3_ne_one Q v hv (by rw [← hdv]; ext y; simpa [one_smul] using hscal y)
    · obtain ⟨x, hx0, hxne⟩ := hno_scalar v hv
      have hfix : ((d : OrthGrp Q) : V ≃ₗ[ZMod 3] V) x = x := by
        rw [hdv, orthReflectionF3_apply, hx0, mul_zero, zero_smul, sub_zero]
      exact hxne (eq_zero_of_neg_eq_self_f3
        (by simpa [neg_smul, one_smul] using (hscal x).symm.trans hfix))
  refine symEmbedBound_eq_of_chain_bounds
    (isThreeTranspositionGroup_quotient_of_one_notMem
      (isThreeTranspositionGroup_orthReflectionGroupF3 Q 1) _ hone)
    ⟨fun _ : Fin 1 ↦ QuotientGroup.mk (orthReflectionGenF3 Q (π := 1) v₀ hv₀),
      ⟨fun _ ↦ ⟨_, orthReflectionGenF3_mem Q (π := 1) v₀ hv₀, rfl⟩,
       fun i j _ ↦ Subsingleton.elim i j, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩
    fun c hc ↦ ?_
  obtain ⟨d₀, hd₀, h0⟩ := hc.1 0; obtain ⟨d₁, hd₁, h1⟩ := hc.1 1
  exact ((hc.2.2 0 1 (by decide)).mp (h0 ▸ h1 ▸
    (commute_orthReflectionGenSetF3_of_all_polar_zero Q hortho d₀ hd₀ d₁ hd₁).map
      (QuotientGroup.mk' _))).1 rfl

private lemma symEmbedBound_quotient_plus_one
    (N : Subgroup (orthReflectionGroupF3 (orthFormPlusF3 1) 1)) [N.Normal]
    (D : Set (orthReflectionGroupF3 (orthFormPlusF3 1) 1 ⧸ N)) :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormPlusF3 1) 1 ⧸ N) D = 1 := by
  have hbot : orthReflectionGroupF3 (orthFormPlusF3 1) 1 = ⊥ := eq_bot_iff.mpr fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem _ hy => obtain ⟨v, hv, -⟩ := hy; exfalso; revert hv; revert v; decide
    | one => exact one_mem _
    | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
    | inv _ _ ih => exact inv_mem ih
  exact symEmbedBound_quotient_of_eq_top N (eq_top_iff.mpr fun x _ ↦ by
    rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.mp ((SetLike.ext_iff.mp hbot x.1).mp x.2))]
    exact one_mem N) D

/-- **Proposition 8** (`main.tex`, line 231):
`symEmbedBound (PO_1^{+,+}(3)) = 1`. -/
theorem symEmbedBound_projOrthPlusPlusF3_one :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormPlusF3 1) 1)
      (projOrthReflectionSetF3 (orthFormPlusF3 1) 1) = 1 :=
  symEmbedBound_quotient_plus_one _ _

/-- **Proposition 8** (scalar projective quotient `PO_1^{+,+}(3) = O_1^{+,+}(3) / (O ∩ {±I})`,
`main.tex`, line 231): `symEmbedBound = 1`. -/
theorem symEmbedBound_pglOrthPlusPlusF3_one :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormPlusF3 1) 1)
      (pglOrthReflectionSetF3 (orthFormPlusF3 1) 1) = 1 :=
  symEmbedBound_quotient_plus_one _ _

/-- **Proposition 8** (`main.tex`, line 232):
`symEmbedBound (O_2^{+,+}(3)) = 2`. -/
theorem symEmbedBound_orthPlusPlusF3_two_group :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormPlusF3 2) 1)
      (orthReflectionGenSetF3 (orthFormPlusF3 2) 1) = 2 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormPlusF3 2)
    ⟨![1, 1], by decide⟩ (by decide)).1

/-- **Proposition 8** (`main.tex`, line 232):
central quotient `PO_2^{+,+}(3) = O_2^{+,+}(3) ⧸ Z(O_2^{+,+}(3))` has `symEmbedBound = 1`. -/
theorem symEmbedBound_projOrthPlusPlusF3_two :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormPlusF3 2) 1)
      (projOrthReflectionSetF3 (orthFormPlusF3 2) 1) = 1 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormPlusF3 2)
    ⟨![1, 1], by decide⟩ (by decide)).2

/-- **Proposition 8** (scalar projective quotient `PO_2^{+,+}(3) = O_2^{+,+}(3) / (O ∩ {±I})`,
`main.tex`, line 232): `symEmbedBound = 2`. -/
theorem symEmbedBound_pglOrthPlusPlusF3_two :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormPlusF3 2) 1)
      (pglOrthReflectionSetF3 (orthFormPlusF3 2) 1) = 2 :=
  symEmbedBound_pglOrth_eq_two_of_all_polar_zero (orthFormPlusF3 2)
    ⟨![1, 1], by decide⟩ (by decide) (by decide)

/-- **Proposition 8** (`main.tex`, line 233):
`symEmbedBound (O_1^{-,+}(3)) = 2` (for `O_1^{-,+}(3) ≃ ℤ/2ℤ`). -/
theorem symEmbedBound_orthMinusPlusF3_one_group :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormMinusF3 1) 1)
      (orthReflectionGenSetF3 (orthFormMinusF3 1) 1) = 2 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormMinusF3 1)
    ⟨![1], by decide⟩ (by decide)).1

/-- **Proposition 8** (`main.tex`, line 233):
central quotient `PO_1^{-,+}(3) = O_1^{-,+}(3) ⧸ Z(O_1^{-,+}(3))` has `symEmbedBound = 1`. -/
theorem symEmbedBound_projOrthMinusPlusF3_one :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormMinusF3 1) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 1) 1) = 1 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormMinusF3 1)
    ⟨![1], by decide⟩ (by decide)).2

/-- **Proposition 8** (scalar projective quotient `PO_1^{-,+}(3) = O_1^{-,+}(3) / (O ∩ {±I})`,
`main.tex`, line 233): `O_1^{-,+}(3) = {±I}` is purely scalar, so
its scalar projective quotient is trivial with `symEmbedBound = 1`. -/
theorem symEmbedBound_pglOrthMinusPlusF3_one :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormMinusF3 1) 1)
      (pglOrthReflectionSetF3 (orthFormMinusF3 1) 1) = 1 :=
  symEmbedBound_quotient_of_eq_top _ (eq_top_iff.mpr fun g _ ↦ by
    let e := ((g : OrthGrp (orthFormMinusF3 1)) : (Fin 1 → ZMod 3) ≃ₗ[ZMod 3] (Fin 1 → ZMod 3))
    let ε : ZMod 3 := e (fun _ ↦ 1) 0
    have hε_ne : ε ≠ 0 := fun h0 ↦ (by decide : (1 : ZMod 3) ≠ 0) (congrFun (e.injective
      (by ext i; rw [Fin.eq_zero i, map_zero]; exact h0 : e (fun _ ↦ 1) = e 0)) 0)
    refine ⟨ε, (zmod3_cases ε).resolve_left hε_ne, fun x ↦ ?_⟩
    have hx : x = x 0 • (fun _ : Fin 1 ↦ (1 : ZMod 3)) := by ext i; simp [Fin.eq_zero i]
    change e x = ε • x; rw [hx, map_smul]; ext i; simp [Fin.eq_zero i, ε, mul_comm]) _

/-- **Proposition 8** (`main.tex`, line 234):
`symEmbedBound (O_2^{-,+}(3)) = 2`. -/
theorem symEmbedBound_orthMinusPlusF3_two_group :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormMinusF3 2) 1)
      (orthReflectionGenSetF3 (orthFormMinusF3 2) 1) = 2 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormMinusF3 2)
    ⟨![0, 1], by decide⟩ (by decide)).1

/-- **Proposition 8** (`main.tex`, line 234):
central quotient `PO_2^{-,+}(3) = O_2^{-,+}(3) ⧸ Z(O_2^{-,+}(3))` has `symEmbedBound = 1`. -/
theorem symEmbedBound_projOrthMinusPlusF3_two :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormMinusF3 2) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 2) 1) = 1 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormMinusF3 2)
    ⟨![0, 1], by decide⟩ (by decide)).2

/-- **Proposition 8** (scalar projective quotient `PO_2^{-,+}(3) = O_2^{-,+}(3) / (O ∩ {±I})`,
`main.tex`, line 234): `symEmbedBound = 2`. -/
theorem symEmbedBound_pglOrthMinusPlusF3_two :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormMinusF3 2) 1)
      (pglOrthReflectionSetF3 (orthFormMinusF3 2) 1) = 2 :=
  symEmbedBound_pglOrth_eq_two_of_all_polar_zero (orthFormMinusF3 2)
    ⟨![0, 1], by decide⟩ (by decide) (by decide)

/-- **Proposition 8** (`main.tex`, line 235):
`symEmbedBound (O_3^{-,+}(3)) = 2` (for the abelian reflection group `O_3^{-,+}(3) ≃ (ℤ/2ℤ)³`). -/
theorem symEmbedBound_orthMinusPlusF3_three_group :
    PaperLib.Group.symEmbedBound (orthReflectionGroupF3 (orthFormMinusF3 3) 1)
      (orthReflectionGenSetF3 (orthFormMinusF3 3) 1) = 2 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormMinusF3 3)
    ⟨![0, 0, 1], by decide⟩ (by decide)).1

/-- **Proposition 8** (`main.tex`, line 235):
central quotient `PO_3^{-,+}(3) = O_3^{-,+}(3) ⧸ Z(O_3^{-,+}(3))` has `symEmbedBound = 1`. -/
theorem symEmbedBound_projOrthMinusPlusF3_three :
    PaperLib.Group.symEmbedBound (projOrthGroupF3 (orthFormMinusF3 3) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 3) 1) = 1 :=
  (symEmbedBound_orth_and_proj_of_all_polar_zero (orthFormMinusF3 3)
    ⟨![0, 0, 1], by decide⟩ (by decide)).2

/-- **Proposition 8** (scalar projective quotient `PO_3^{-,+}(3) = O_3^{-,+}(3) / (O ∩ {±I})`,
`main.tex`, line 235): `symEmbedBound = 2`. -/
theorem symEmbedBound_pglOrthMinusPlusF3_three :
    PaperLib.Group.symEmbedBound (pglOrthGroupF3 (orthFormMinusF3 3) 1)
      (pglOrthReflectionSetF3 (orthFormMinusF3 3) 1) = 2 :=
  symEmbedBound_pglOrth_eq_two_of_all_polar_zero (orthFormMinusF3 3)
    ⟨![0, 0, 1], by decide⟩ (by decide) (by decide)

end Prop8

section PO6ChainCount

/-- Transposition chains of length `r` in `PO_6^{+,+}(3)`. -/
@[expose] def orthPlusPlusF3SixChains (r : ℕ) : Type :=
  {c : Fin r → projOrthGroupF3 (orthFormPlusF3 6) 1 //
    PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c}

/-- Transposition chains of length `5` in `PO_6^{+,+}(3)` whose lifted vectors are linearly
independent over `𝔽₃` (whose extensions to length `6` are counted by `k_6 = 1` in Lemma 5). -/
@[expose] def orthPlusPlusF3SixIndepFiveChains : Type :=
  {c : orthPlusPlusF3SixChains 5 //
    ∃ (v : Fin 5 → (Fin 6 → ZMod 3)) (hv : ∀ i, orthFormPlusF3 6 (v i) = 1),
      (∀ i, c.1 i = QuotientGroup.mk
        (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i))) ∧
      LinearIndependent (ZMod 3) v}

/-- Finiteness of `r`-chains in $PO_6^{+,+}(3)$. -/
noncomputable local instance instFintypeOrthPlusPlusF3SixChains (r : ℕ) :
    Fintype (orthPlusPlusF3SixChains r) := by
  let _ : Finite (orthReflectionGroupF3 (orthFormPlusF3 6) 1) :=
    Finite.of_injective
      (fun g : orthReflectionGroupF3 (orthFormPlusF3 6) 1 ↦
        ((g.1 : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) :
          (Fin 6 → ZMod 3) → (Fin 6 → ZMod 3)))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext (congrFun h))))
  let _ : Finite (projOrthGroupF3 (orthFormPlusF3 6) 1) :=
    Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  let _ : Fintype (projOrthGroupF3 (orthFormPlusF3 6) 1) := Fintype.ofFinite _
  exact @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Finiteness of linearly independent 5-chains in $PO_6^{+,+}(3)$. -/
noncomputable local instance instFintypeOrthPlusPlusF3SixIndepFiveChains :
    Fintype orthPlusPlusF3SixIndepFiveChains :=
  @Subtype.fintype _ _ (Classical.decPred _) (instFintypeOrthPlusPlusF3SixChains 5)

/-- **Unique right 6-chain extension (`k_6 = 1`) in `PO_6^{+,+}(3)`**
(`main.tex`, lines 256–258): every linearly independent 5-chain
in `PO_6^{+,+}(3)` extends uniquely on the right to a 6-chain. -/
theorem existsUnique_extend_orthPlusPlusF3SixIndepFiveChain
    (c : orthPlusPlusF3SixIndepFiveChains) :
    ∃! d₆ : projOrthGroupF3 (orthFormPlusF3 6) 1,
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.snoc c.1.1 d₆) := by
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormPlusF3 6)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar (by omega) hz)
  obtain ⟨v, hv, hc_eq, hv_li⟩ := c.2
  have hv_chain : ∀ i j : Fin 5, i ≠ j →
      ((orthFormPlusF3 6).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
    have h1 := c.1.2
    rw [show c.1.1 = fun i ↦ QuotientGroup.mk
      (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i))
      from funext hc_eq] at h1
    obtain ⟨w, hw, hw_eq, _, hw_ch⟩ := exists_normOneVecChain_of_chain hinj h1
    intro i j hij
    have hpm : ∀ k : Fin 5, w k = v k ∨ w k = -v k := fun k ↦
      (orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) (hw k) (hv k)).mp <|
        Subtype.ext_iff.mp (hinj (orthReflectionGenF3_mem _ _ _)
          (orthReflectionGenF3_mem _ _ _) (hw_eq k).symm)
    rcases hpm i with hi | hi <;> rcases hpm j with hj | hj <;>
      simpa [hi, hj] using hw_ch i j hij
  let v₀ : Fin 5 → (Fin 6 → ZMod 3) := baseDiffPlus 6
  have hv₀ : ∀ i, orthFormPlusF3 6 (v₀ i) = 1 := fun i ↦ orthFormPlusF3_diffF3 6 i.1 (by omega)
  let u₀ : Fin 6 → ZMod 3 := vecLast2F3 6 1 1 0
  have hu₀_norm : orthFormPlusF3 6 u₀ = 1 := by rw [orthFormPlusF3_vecLast2 (by omega)]; decide
  have hsnoc_v₀ := f3Chain_snoc (v := v₀) (baseDiffPlus_chain (n := 6)) (w := u₀)
    (fun _ ↦ by dsimp [v₀, baseDiffPlus, u₀]; rw [polar_plus_diff_vecLast2 (by omega)]; decide)
    (fun i hi ↦ by
      dsimp [v₀, baseDiffPlus, u₀]; rw [polar_plus_diff_vecLast2 (by omega)]
      split_ifs <;> first | omega | decide)
  have hv₀_li : LinearIndependent (ZMod 3) v₀ := by
    have hli := linearIndependent_of_bilinChain (orthFormPlusF3 6).polarBilin (Fin.snoc v₀ u₀)
      (fun i j hij ↦ (hsnoc_v₀ i j (Fin.ne_of_val_ne (by omega))).mpr ⟨by omega, by omega⟩)
      (fun i h0 ↦ ((hsnoc_v₀ i.castSucc i.succ (Fin.ne_of_val_ne (by simp))).mp h0).1 (by simp))
    simpa [Fin.snoc_castSucc] using hli
  obtain ⟨g, s, hs_pm, hgv⟩ := exists_extend_orthF3Chain (orthFormPlusF3 6)
    (nondegenerate_orthFormPlusF3_polarBilin 6) (le_refl 5) hv₀ hv₀_li (baseDiffPlus_chain (n := 6))
    hv hv_chain hv_li
  let gInv : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6) := g⁻¹
  let u : Fin 6 → ZMod 3 := (gInv : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) u₀
  have hu_norm : orthFormPlusF3 6 u = 1 :=
    (TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup gInv.2 u₀).trans hu₀_norm
  have hs_sq : ∀ i : Fin 5, s i * s i = 1 := fun i ↦ by
    rcases hs_pm i with h | h <;> rw [h] <;> decide
  have hs_ne : ∀ i : Fin 5, s i ≠ 0 := fun i ↦ by
    rcases hs_pm i with h | h <;> rw [h] <;> decide
  have hgv_symm : ∀ i : Fin 5,
      (gInv : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) (v₀ i) = s i • v i := fun i ↦ by
    have h1 := congrArg (fun x ↦ (gInv : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) (s i • x))
      (hgv i)
    have hinv_apply : (gInv : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3))
        ((g : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) (v i)) = v i :=
      congrArg (fun f : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6) ↦
        (f : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) (v i)) (inv_mul_cancel g)
    simp only [map_smul, hinv_apply, smul_smul, hs_sq i, one_smul] at h1
    exact h1.symm
  have hsnoc_v := f3Chain_snoc (v := v) hv_chain (w := u)
    (fun _ ↦ by
      have hpres := TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup gInv.2 (v₀ 4) u₀
      rw [hgv_symm 4, QuadraticMap.polar_smul_left, smul_eq_mul,
        ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply] at hpres
      have h4 : (orthFormPlusF3 6).polarBilin (v₀ 4) u₀ ≠ 0 := by
        dsimp [v₀, baseDiffPlus, u₀]; rw [polar_plus_diff_vecLast2 (by omega)]; decide
      intro h0
      change (orthFormPlusF3 6).polarBilin (v 4) ((gInv : _ ≃ₗ[ZMod 3] _) u₀) = 0 at h0
      rw [h0, mul_zero] at hpres; exact h4 hpres.symm)
    (fun i hi ↦ by
      have hpres := TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup gInv.2 (v₀ i) u₀
      rw [hgv_symm i, QuadraticMap.polar_smul_left, smul_eq_mul,
        ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply] at hpres
      have hi0 : (orthFormPlusF3 6).polarBilin (v₀ i) u₀ = 0 := by
        dsimp [v₀, baseDiffPlus, u₀]; rw [polar_plus_diff_vecLast2 (by omega)]
        split_ifs <;> first | omega | decide
      rw [hi0] at hpres
      exact (mul_eq_zero.mp hpres).resolve_left (hs_ne i))
  let v_ext : Fin 6 → (Fin 6 → ZMod 3) := Fin.snoc v u
  have hsnoc_hv : ∀ i : Fin 6, orthFormPlusF3 6 (v_ext i) = 1 := by
    intro i; dsimp only [v_ext]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]; exact hu_norm
    · intro j; rw [Fin.snoc_castSucc]; exact hv j
  let d₀ : projOrthGroupF3 (orthFormPlusF3 6) 1 :=
    QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) u hu_norm)
  have hd₀_chain :
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
      (Fin.snoc c.1.1 d₀) := by
    have h1 := orthReflectionChainOfVecs hinj v_ext hsnoc_hv
      (hne_of_f3Chain (by omega) hsnoc_hv hsnoc_v) hsnoc_v
    convert h1 using 1; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; dsimp only [d₀]
      have hlast_eq : u = v_ext (Fin.last 5) := by dsimp only [v_ext]; rw [Fin.snoc_last]
      exact congrArg QuotientGroup.mk (Subtype.ext
        ((orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) hu_norm
          (hsnoc_hv (Fin.last 5))).mpr (.inl hlast_eq)))
    · rw [Fin.snoc_castSucc, hc_eq j]
      have hcast_eq : v j = v_ext j.castSucc := by dsimp only [v_ext]; rw [Fin.snoc_castSucc]
      exact congrArg QuotientGroup.mk (Subtype.ext
        ((orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) (hv j)
          (hsnoc_hv j.castSucc)).mpr (.inl hcast_eq)))
  refine ⟨d₀, hd₀_chain, fun d' hd' ↦ ?_⟩
  obtain ⟨w, hw, hw_eq, _, hw_ch⟩ := exists_normOneVecChain_of_chain hinj hd'
  let y := (g : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) (w (Fin.last 5))
  have hy_norm : orthFormPlusF3 6 y = 1 :=
    (TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup g.2 _).trans (hw (Fin.last 5))
  have hw_init : ∀ i : Fin 5, w i.castSucc = v i ∨ w i.castSucc = -v i := fun i ↦ by
    have hmk : (QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w i.castSucc)
        (hw i.castSucc)) : projOrthGroupF3 (orthFormPlusF3 6) 1) =
        QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i)) := by
      rw [← hw_eq i.castSucc, Fin.snoc_castSucc, hc_eq i]
    exact (orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) (hw i.castSucc) (hv i)).mp
      (Subtype.ext_iff.mp
        (hinj (orthReflectionGenF3_mem _ _ _) (orthReflectionGenF3_mem _ _ _) hmk))
  have hy_polar : ∀ i : Fin 5,
      (orthFormPlusF3 6).polarBilin (v₀ i) y = 0 ↔ i.1 ≠ 4 := fun i ↦ by
    have hpres := TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup g.2
      (w i.castSucc) (w (Fin.last 5))
    obtain ⟨t, ht_ne, hgw⟩ : ∃ t : ZMod 3, t ≠ 0 ∧
        (g : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) (w i.castSucc) = t • v₀ i := by
      rcases hw_init i with h | h
      · exact ⟨s i, hs_ne i, by rw [h, hgv i]⟩
      · exact ⟨-s i, neg_ne_zero.mpr (hs_ne i), by rw [h, map_neg, hgv i, neg_smul]⟩
    rw [hgw, QuadraticMap.polar_smul_left, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply] at hpres
    have hch := hw_ch i.castSucc (Fin.last 5) (Fin.ne_of_val_ne (by simp; omega))
    simp only [Fin.val_castSucc, Fin.val_last] at hch
    have hpres' : (orthFormPlusF3 6).polarBilin (w i.castSucc) (w (Fin.last 5)) =
        t * (orthFormPlusF3 6).polarBilin (v₀ i) y := hpres.symm
    rw [hpres', mul_eq_zero, or_iff_right ht_ne] at hch
    rw [hch]; omega
  have hy_diff : ∀ i : Fin 5, (orthFormPlusF3 6).polarBilin (v₀ i) y =
      y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ := fun i ↦
    polar_diag_diffF3_left (by omega) _ (fun _ ↦ 1)
      (fun a b ↦ by rw [orthFormPlusF3_polarBilin_apply]; simp) rfl rfl y
  have hy01 : y 0 = y 1 := sub_eq_zero.mp ((hy_diff 0).symm.trans ((hy_polar 0).mpr (by decide)))
  have hy12 : y 1 = y 2 := sub_eq_zero.mp ((hy_diff 1).symm.trans ((hy_polar 1).mpr (by decide)))
  have hy23 : y 2 = y 3 := sub_eq_zero.mp ((hy_diff 2).symm.trans ((hy_polar 2).mpr (by decide)))
  have hy34 : y 3 = y 4 := sub_eq_zero.mp ((hy_diff 3).symm.trans ((hy_polar 3).mpr (by decide)))
  have hy1 : y 1 = y 0 := hy01.symm
  have hy2 : y 2 = y 0 := hy12.symm.trans hy1
  have hy3 : y 3 = y 0 := hy23.symm.trans hy2
  have hy4 : y 4 = y 0 := hy34.symm.trans hy3
  have hy_eq_u₀ : y = u₀ ∨ y = -u₀ := by
    have hsq : -(y 0 ^ 2 + y 0 ^ 2 + y 0 ^ 2 + y 0 ^ 2 + y 0 ^ 2 + y 5 ^ 2) = 1 := by
      have h := hy_norm
      rw [orthFormPlusF3_apply, Fin.sum_univ_six, hy1, hy2, hy3, hy4] at h; exact h
    have hcases : ∀ a b : ZMod 3, -(a ^ 2 + a ^ 2 + a ^ 2 + a ^ 2 + a ^ 2 + b ^ 2) = 1 →
        (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) := by decide
    rcases hcases (y 0) (y 5) hsq with ⟨h0, h5⟩ | ⟨h0, h5⟩
    · left; ext j
      fin_cases j <;> dsimp [u₀, vecLast2F3] <;>
        first | exact h0 | exact hy1.trans h0 | exact hy2.trans h0 |
          exact hy3.trans h0 | exact hy4.trans h0 | exact h5
    · right; ext j
      fin_cases j <;> dsimp [u₀, vecLast2F3] <;>
        first | exact h0 | exact hy1.trans h0 | exact hy2.trans h0 |
          exact hy3.trans h0 | exact hy4.trans h0 | exact h5.trans neg_zero.symm
  have hgu_eq : (g : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) u = u₀ :=
    congrArg (fun f : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6) ↦
      (f : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)) u₀) (mul_inv_cancel g)
  have hw_u : w (Fin.last 5) = u ∨ w (Fin.last 5) = -u := by
    rcases hy_eq_u₀ with hy1 | hy2
    · left; exact (g : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)).injective
        (hy1.trans hgu_eq.symm)
    · right; exact (g : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3)).injective (by
        rw [map_neg]; exact hy2.trans (congrArg Neg.neg hgu_eq).symm)
  have hlast := hw_eq (Fin.last 5); simp only [Fin.snoc_last] at hlast; rw [hlast]
  exact congrArg QuotientGroup.mk (Subtype.ext
    ((orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) (hw (Fin.last 5)) hu_norm).mpr hw_u))

private lemma isTranspositionChain_comp_rev_iff {G : Type*} [Group G] {D : Set G}
    {m : ℕ} (c : Fin m → G) :
    PaperLib.Group.IsTranspositionChain D (c ∘ Fin.rev) ↔
      PaperLib.Group.IsTranspositionChain D c := by
  have hrev : ∀ {f : Fin m → G}, PaperLib.Group.IsTranspositionChain D f →
      PaperLib.Group.IsTranspositionChain D (f ∘ Fin.rev) := fun {f} hf ↦
    ⟨fun i ↦ hf.1 (Fin.rev i), hf.2.1.comp Fin.rev_injective, fun i j hij ↦ by
      rw [Function.comp_apply, Function.comp_apply, hf.2.2 _ _ (Fin.rev_injective.ne hij),
        Fin.val_rev, Fin.val_rev]
      have := i.isLt; have := j.isLt; omega⟩
  exact ⟨fun h ↦ by simpa [Function.comp_def, Fin.rev_rev] using hrev h, hrev⟩

/-- **Unique left 6-chain extension (`k_6 = 1`) in `PO_6^{+,+}(3)`**: every linearly independent
5-chain in `PO_6^{+,+}(3)` extends uniquely on the left (`Fin.cons`) to a 6-chain. -/
theorem existsUnique_prepend_orthPlusPlusF3SixIndepFiveChain
    (c : orthPlusPlusF3SixIndepFiveChains) :
    ∃! d₀ : projOrthGroupF3 (orthFormPlusF3 6) 1,
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.cons d₀ c.1.1) := by
  obtain ⟨v, hv, hc_eq, hv_li⟩ := c.2
  let crev : orthPlusPlusF3SixIndepFiveChains :=
    ⟨⟨c.1.1 ∘ Fin.rev, (isTranspositionChain_comp_rev_iff c.1.1).mpr c.1.2⟩,
     v ∘ Fin.rev, fun i ↦ hv (Fin.rev i), fun i ↦ hc_eq (Fin.rev i),
     hv_li.comp Fin.rev Fin.rev_injective⟩
  have hcons_rev : ∀ d₀ : projOrthGroupF3 (orthFormPlusF3 6) 1,
      (Fin.cons d₀ c.1.1) ∘ Fin.rev = Fin.snoc crev.1.1 d₀ := fun d₀ ↦ by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Function.comp_apply, Fin.rev_last, Fin.cons_zero, Fin.snoc_last]
    · simp [crev, Fin.rev_castSucc]
  have hiff : ∀ d₀,
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.cons d₀ c.1.1) ↔
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.snoc crev.1.1 d₀) := fun d₀ ↦ by
    rw [← isTranspositionChain_comp_rev_iff (Fin.cons d₀ c.1.1), hcons_rev]
  simpa only [hiff] using existsUnique_extend_orthPlusPlusF3SixIndepFiveChain crev

/-- **Equality of 6-chain and linearly independent 5-chain counts in `PO_6^{+,+}(3)`**
(`main.tex`, lines 256–258, `k_6 = 1` for Lemma 5). -/
theorem card_orthPlusPlusF3SixChains_six_eq_indepFive :
    Fintype.card (orthPlusPlusF3SixChains 6) = Fintype.card orthPlusPlusF3SixIndepFiveChains := by
  classical
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormPlusF3 6)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar (by omega) hz)
  let toIndep : orthPlusPlusF3SixChains 6 → orthPlusPlusF3SixIndepFiveChains := fun c ↦
    ⟨⟨Fin.init c.1, ⟨fun i ↦ c.2.1 i.castSucc, fun i j hij ↦ Fin.castSucc_inj.mp (c.2.2.1 hij),
      fun i j hij ↦ c.2.2.2 i.castSucc j.castSucc (Fin.castSucc_inj.ne.mpr hij)⟩⟩, by
      obtain ⟨v, hv, hc_eq, _, hv_ch⟩ := exists_normOneVecChain_of_chain hinj c.2
      refine ⟨fun i ↦ v i.castSucc, fun i ↦ hv i.castSucc, fun i ↦ hc_eq i.castSucc, ?_⟩
      exact linearIndependent_of_bilinChain (orthFormPlusF3 6).polarBilin v
        (fun i j hij ↦ (hv_ch i j (Fin.ne_of_val_ne (by omega))).mpr ⟨by omega, by omega⟩)
        (fun i h0 ↦ ((hv_ch i.castSucc i.succ (Fin.ne_of_val_ne (by simp))).mp h0).1 (by simp))⟩
  refine Fintype.card_congr
    { toFun := toIndep
      invFun := fun c ↦
        ⟨Fin.snoc c.1.1 (existsUnique_extend_orthPlusPlusF3SixIndepFiveChain c).choose,
         (existsUnique_extend_orthPlusPlusF3SixIndepFiveChain c).choose_spec.1⟩
      left_inv := fun c ↦ Subtype.ext (by
        dsimp only
        have hsnoc : Fin.snoc (toIndep c).1.1 (c.1 (Fin.last 5)) = c.1 := Fin.snoc_init_self c.1
        rw [(existsUnique_extend_orthPlusPlusF3SixIndepFiveChain (toIndep c)).unique
          (existsUnique_extend_orthPlusPlusF3SixIndepFiveChain (toIndep c)).choose_spec.1
          (hsnoc.symm ▸ c.2), hsnoc])
      right_inv := fun c ↦ Subtype.ext (Subtype.ext (by
        dsimp only [toIndep]; exact Fin.init_snoc _ _)) }

/-- **Boundary witness for Lemma 5 in `PO_6^{+,+}(3)`**: there exists a 5-chain in `PO_6^{+,+}(3)`
(whose lifted vectors are `𝔽₃`-linearly dependent, generating `S_6 ≅ PO_4^{-,+}(3)`) that admits
neither a right extension (`Fin.snoc`) nor a left extension (`Fin.cons`) to a 6-chain. -/
theorem exists_orthPlusPlusF3_six_fiveChain_no_extend :
    ∃ c : Fin 5 → projOrthGroupF3 (orthFormPlusF3 6) 1,
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c ∧
      (∀ d₆, ¬ PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.snoc c d₆)) ∧
      (∀ d₀, ¬ PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.cons d₀ c)) := by
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormPlusF3 6)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar (by omega) hz)
  let v : Fin 5 → (Fin 6 → ZMod 3) :=
    ![diffF3 6 0, diffF3 6 1, diffF3 6 2, diffF3 6 3, ![1, 1, 1, 1, -1, 0]]
  have hv : ∀ i, orthFormPlusF3 6 (v i) = 1 := by decide
  have hv_ch : ∀ i j : Fin 5, i ≠ j →
      ((orthFormPlusF3 6).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by decide
  let c : Fin 5 → projOrthGroupF3 (orthFormPlusF3 6) 1 :=
    fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i))
  have hc : PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c :=
    orthReflectionChainOfVecs hinj v hv (hne_of_f3Chain (by omega) hv hv_ch) hv_ch
  have hv_dep4 : v 4 = v 0 + (2 : ZMod 3) • v 1 + v 3 := by decide
  have hv_dep0 : v 0 = v 4 - (2 : ZMod 3) • v 1 - v 3 := by decide
  refine ⟨c, hc, fun d₆ hd₆ ↦ ?_, fun d₀ hd₀ ↦ ?_⟩
  · obtain ⟨w, hw, hw_eq, _, hw_ch⟩ := exists_normOneVecChain_of_chain hinj hd₆
    have hpm : ∀ i : Fin 5, w i.castSucc = v i ∨ w i.castSucc = -v i := fun i ↦ by
      have hmk : (QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w i.castSucc)
          (hw i.castSucc)) : projOrthGroupF3 (orthFormPlusF3 6) 1) =
          QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i)) := by
        simpa [c] using (hw_eq i.castSucc).symm
      exact (orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) (hw i.castSucc) (hv i)).mp
        (Subtype.ext_iff.mp
          (hinj (orthReflectionGenF3_mem _ _ _) (orthReflectionGenF3_mem _ _ _) hmk))
    have h0 : ∀ (i : Fin 5) (_ : i.1 < 4),
        (orthFormPlusF3 6).polarBilin (v i) (w (Fin.last 5)) = 0 := fun i hi ↦ by
      have hw0 := (hw_ch i.castSucc (Fin.last 5)
        (Fin.ne_of_val_ne (by dsimp [Fin.last]; omega))).mpr
        ⟨by dsimp [Fin.last]; omega, by dsimp [Fin.last]; omega⟩
      rcases hpm i with hp | hn
      · rwa [← hp]
      · have hv_eq : v i = -w i.castSucc := neg_eq_iff_eq_neg.mp hn.symm
        rw [hv_eq, map_neg, LinearMap.neg_apply, neg_eq_zero]; exact hw0
    have h4_zero : (orthFormPlusF3 6).polarBilin (v 4) (w (Fin.last 5)) = 0 := by
      rw [hv_dep4]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [h0 0 (by decide), h0 1 (by decide), h0 3 (by decide)]; simp
    have h4_ne : (orthFormPlusF3 6).polarBilin (w (4 : Fin 6)) (w (Fin.last 5)) ≠ 0 :=
      fun hz ↦ ((hw_ch 4 (Fin.last 5) (by decide)).mp hz).1 rfl
    have h4_w : (orthFormPlusF3 6).polarBilin (w (4 : Fin 6)) (w (Fin.last 5)) = 0 := by
      rcases hpm 4 with hp | hn
      · rw [show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl, hp]; exact h4_zero
      · rw [show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl, hn, map_neg,
          LinearMap.neg_apply, neg_eq_zero]
        exact h4_zero
    exact h4_ne h4_w
  · obtain ⟨w, hw, hw_eq, _, hw_ch⟩ := exists_normOneVecChain_of_chain hinj hd₀
    have hpm : ∀ i : Fin 5, w i.succ = v i ∨ w i.succ = -v i := fun i ↦ by
      have hmk : (QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w i.succ)
          (hw i.succ)) : projOrthGroupF3 (orthFormPlusF3 6) 1) =
          QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i)) := by
        simpa [c] using (hw_eq i.succ).symm
      exact (orthReflectionF3_eq_iff (orthFormPlusF3 6) (π := 1) (hw i.succ) (hv i)).mp
        (Subtype.ext_iff.mp
          (hinj (orthReflectionGenF3_mem _ _ _) (orthReflectionGenF3_mem _ _ _) hmk))
    have h0 : ∀ (i : Fin 5) (_ : 0 < i.1),
        (orthFormPlusF3 6).polarBilin (v i) (w 0) = 0 := fun i hi ↦ by
      have hw0 := (hw_ch i.succ 0 (Fin.ne_of_val_ne (by dsimp; omega))).mpr
        ⟨by dsimp; omega, by dsimp; omega⟩
      rcases hpm i with hp | hn
      · rwa [← hp]
      · have hv_eq : v i = -w i.succ := neg_eq_iff_eq_neg.mp hn.symm
        rw [hv_eq, map_neg, LinearMap.neg_apply, neg_eq_zero]; exact hw0
    have h0_zero : (orthFormPlusF3 6).polarBilin (v 0) (w 0) = 0 := by
      rw [hv_dep0]; simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [h0 4 (by decide), h0 1 (by decide), h0 3 (by decide)]; simp
    have h0_ne : (orthFormPlusF3 6).polarBilin (w 1) (w 0) ≠ 0 :=
      fun hz ↦ ((hw_ch 1 0 (by decide)).mp hz).2 rfl
    have h0_w : (orthFormPlusF3 6).polarBilin (w 1) (w 0) = 0 := by
      rcases hpm 0 with hp | hn
      · rw [show (1 : Fin 6) = (0 : Fin 5).succ from rfl, hp]; exact h0_zero
      · rw [show (1 : Fin 6) = (0 : Fin 5).succ from rfl, hn, map_neg,
          LinearMap.neg_apply, neg_eq_zero]
        exact h0_zero
    exact h0_ne h0_w

end PO6ChainCount

end Papers.arxiv_2203_10801
