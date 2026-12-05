module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2203_13836.GradedXDivisibility

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Inversions

/-!
# Follow-the-Algebra Binomial Matching (`gauss 000`)

Formalizes Section 6 ("Mode d'emploi") and the Appendix (`gauss 000`) of Peter G. Doyle,
*Let's reinvent subtraction* (`arXiv:2203.13836`):

1. Complementary `(k, n - k)` subset separations `ChooseSep n k` (`choose(n, k)`), their canonical
   equivalence with `powersetCard k`, cardinality `n.choose k`, and the standard complement
   bijection `complementSep`.
2. Computable relative-rank permutation compression `compressPerm` (`compress`), the split and
   concatenate maps `binomFun` / `monibFun` bundled into `binomEquiv` backing
   $\binom{n}{k} k! (n - k)! = n!$, and the factor swap `flipklEquiv` (`flipkl`).
3. Extreme-division inputs `binomF` (`F`), `binomG` (`G`), `binomG_eq_symm` (`G = F⁻¹`), and
   `binomOmega` (`ω = (1, 1)`).
4. Permutation and separation inversion counts `permInv` and `chooseSepInv`, the block-cross
   inversion decomposition `permInv_monib`, general inversion-graded X-divisibility
   `binom_isXDivisible` for all `k ≤ n`, and the resulting bijection `followAlgebraMatch`
   (`match(n, k)`).
5. Fast level-by-level `xdivEvalLoopF` verification of all 10 rows of the `n = 5, k = 2` matching
   table (`followAlgebraMatch_five_two_table`) and `followAlgebraMatch_five_two_ne_complementSep`.

## Main declarations

- `Papers.arxiv_2203_13836.ChooseSep`, `Papers.arxiv_2203_13836.chooseSepEquivPowersetCard`,
  `Papers.arxiv_2203_13836.card_chooseSep`, `Papers.arxiv_2203_13836.complementSep`
- `Papers.arxiv_2203_13836.sortedEmb`, `Papers.arxiv_2203_13836.compressPerm`,
  `Papers.arxiv_2203_13836.binomFun`, `Papers.arxiv_2203_13836.monibFun`,
  `Papers.arxiv_2203_13836.binomEquiv`, `Papers.arxiv_2203_13836.flipklEquiv`
- `Papers.arxiv_2203_13836.binomF`, `Papers.arxiv_2203_13836.binomG`,
  `Papers.arxiv_2203_13836.binomG_eq_symm`, `Papers.arxiv_2203_13836.binomOmega`
- `Papers.arxiv_2203_13836.permInv`, `Papers.arxiv_2203_13836.chooseSepInv`,
  `Papers.arxiv_2203_13836.permInv_eq_zero_iff`, `Papers.arxiv_2203_13836.permInv_monib`,
  `Papers.arxiv_2203_13836.binom_isXDivisible`, `Papers.arxiv_2203_13836.followAlgebraMatch`,
  `Papers.arxiv_2203_13836.chooseSepInv_followAlgebraMatch`
- `Papers.arxiv_2203_13836.fiveTwoTable`,
  `Papers.arxiv_2203_13836.followAlgebraMatch_five_two_table`,
  `Papers.arxiv_2203_13836.followAlgebraMatch_five_two_ne_complementSep`

## Source correspondence

- `lrs.tex:625-680` (Section 6, "follow the algebra" matching on $\binom{n}{k}$ and the `n = 5,
  k = 2` table)
- `lrs.tex:687-798` (Appendix `gauss 000`: `choose`, `compress`, `binom`, `monib`, `flipkl`,
  `F`, `G`, `omega`, `match`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13836

section Separations

/-- Complementary `(k, n - k)` subset separation of `Fin n` (`choose(n, k)`, `lrs.tex:718-724`). -/
@[ext]
structure ChooseSep (n k : ℕ) where
  /-- Selected `k`-element subset of `Fin n`. -/
  fst : Finset (Fin n)
  /-- Complementary `(n - k)`-element subset of `Fin n`. -/
  snd : Finset (Fin n)
  /-- `fst` has cardinality `k`. -/
  card_fst : fst.card = k
  /-- `snd` is the complement of `fst` in `Fin n`. -/
  snd_eq_compl : snd = fstᶜ

theorem ChooseSep.ext_fst {n k : ℕ} {s₁ s₂ : ChooseSep n k} (h : s₁.fst = s₂.fst) : s₁ = s₂ :=
  ChooseSep.ext h (by rw [s₁.snd_eq_compl, s₂.snd_eq_compl, h])

instance instDecidableEqChooseSep (n k : ℕ) : DecidableEq (ChooseSep n k) :=
  fun s₁ s₂ ↦ decidable_of_iff (∀ x : Fin n, x ∈ s₁.fst ↔ x ∈ s₂.fst)
    ⟨fun h ↦ ChooseSep.ext_fst (Finset.ext h), fun h x ↦ by rw [h]⟩

@[simp]
theorem ChooseSep.card_snd {n k : ℕ} (s : ChooseSep n k) : s.snd.card = n - k := by
  rw [s.snd_eq_compl, Finset.card_compl, Fintype.card_fin, s.card_fst]

theorem ChooseSep.fst_eq_compl_snd {n k : ℕ} (s : ChooseSep n k) : s.fst = s.sndᶜ := by
  rw [s.snd_eq_compl, compl_compl]

theorem ChooseSep.mem_snd_iff {n k : ℕ} (s : ChooseSep n k) {x : Fin n} :
    x ∈ s.snd ↔ x ∉ s.fst := by
  rw [s.snd_eq_compl, Finset.mem_compl]

/-- Canonical equivalence between `ChooseSep n k` and `k`-element subsets of `Fin n`. -/
def chooseSepEquivPowersetCard (n k : ℕ) :
    ChooseSep n k ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun s := ⟨s.fst, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.card_fst⟩⟩
  invFun A := ⟨A.1, A.1ᶜ, (Finset.mem_powersetCard.mp A.2).2, rfl⟩
  left_inv _ := ChooseSep.ext_fst rfl
  right_inv _ := Subtype.ext rfl

@[simp]
theorem chooseSepEquivPowersetCard_apply_coe {n k : ℕ} (s : ChooseSep n k) :
    (chooseSepEquivPowersetCard n k s : Finset (Fin n)) = s.fst := by
  rfl

@[simp]
theorem chooseSepEquivPowersetCard_symm_fst {n k : ℕ}
    (A : (Finset.univ : Finset (Fin n)).powersetCard k) :
    ((chooseSepEquivPowersetCard n k).symm A).fst = A.1 := by
  rfl

instance instFintypeChooseSep (n k : ℕ) : Fintype (ChooseSep n k) :=
  Fintype.ofEquiv _ (chooseSepEquivPowersetCard n k).symm

/-- `ChooseSep n k` has cardinality `n.choose k` (`lrs.tex:627, 718-724`). -/
theorem card_chooseSep (n k : ℕ) : Fintype.card (ChooseSep n k) = n.choose k := by
  rw [Fintype.card_congr (chooseSepEquivPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Standard complement bijection `(a, b) ↦ (b, a)` matching `ChooseSep n k` with
`ChooseSep n (n - k)` (`lrs.tex:633-634, 678`). -/
def complementSep {n k : ℕ} (hkn : k ≤ n) : ChooseSep n k ≃ ChooseSep n (n - k) where
  toFun s := ⟨s.snd, s.fst, s.card_snd, s.fst_eq_compl_snd⟩
  invFun t := ⟨t.snd, t.fst, by rw [t.card_snd, Nat.sub_sub_self hkn], t.fst_eq_compl_snd⟩
  left_inv _ := ChooseSep.ext_fst rfl
  right_inv _ := ChooseSep.ext_fst rfl

@[simp]
theorem complementSep_fst {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k) :
    (complementSep hkn s).fst = s.snd := by
  rfl

@[simp]
theorem complementSep_snd {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k) :
    (complementSep hkn s).snd = s.fst := by
  rfl

end Separations

section BinomMonib

/-- Strictly increasing enumeration (`sorted(l)`) of the image of `u : Fin m ↪ Fin n`. -/
def sortedEmb {m n : ℕ} (u : Fin m ↪ Fin n) : Fin m ↪o Fin n :=
  ((Finset.univ : Finset (Fin m)).map u).orderEmbOfFin (by simp)

private def finsetSortedList {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x ↦ decide (x ∈ S))

private lemma mem_finsetSortedList_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ finsetSortedList S ↔ x ∈ S := by
  simp [finsetSortedList]

private lemma nodup_finsetSortedList {n : ℕ} (S : Finset (Fin n)) :
    (finsetSortedList S).Nodup :=
  (List.nodup_finRange n).filter _

private lemma pairwise_lt_finsetSortedList {n : ℕ} (S : Finset (Fin n)) :
    List.Pairwise (· < ·) (finsetSortedList S) :=
  (List.pairwise_lt_finRange n).filter _

private lemma length_finsetSortedList {n : ℕ} (S : Finset (Fin n)) :
    (finsetSortedList S).length = S.card := by
  have hto : (finsetSortedList S).toFinset = S := by
    ext x
    simp [mem_finsetSortedList_iff]
  rw [← List.toFinset_card_of_nodup (nodup_finsetSortedList S), hto]

private def finsetOrderEquiv {m n : ℕ} (S : Finset (Fin n)) (hS : S.card = m) :
    Fin m ≃ ↥S where
  toFun i :=
    ⟨(finsetSortedList S)[i.1]'(by rw [length_finsetSortedList, hS]; exact i.2),
      mem_finsetSortedList_iff.mp (List.getElem_mem _)⟩
  invFun x :=
    ⟨(finsetSortedList S).idxOf x.1,
      by rw [← hS, ← length_finsetSortedList, List.idxOf_lt_length_iff,
          mem_finsetSortedList_iff]; exact x.2⟩
  left_inv i := Fin.ext ((nodup_finsetSortedList S).idxOf_getElem i.1 _)
  right_inv x := Subtype.ext (List.getElem_idxOf _)

private lemma coe_finsetOrderEquiv_apply {m n : ℕ} (S : Finset (Fin n)) (hS : S.card = m)
    (i : Fin m) : ((finsetOrderEquiv S hS i) : Fin n) = S.orderEmbOfFin hS i := by
  have hfn : (fun j : Fin m ↦ ((finsetOrderEquiv S hS j) : Fin n)) = S.orderEmbOfFin hS := by
    apply Finset.orderEmbOfFin_unique hS (fun j ↦ (finsetOrderEquiv S hS j).2)
    intro j₁ j₂ hj
    exact List.pairwise_iff_getElem.mp (pairwise_lt_finsetSortedList S) j₁.1 j₂.1 _ _
      (Fin.lt_def.mp hj)
  exact congrFun hfn i

private def embRangeEquiv {m n : ℕ} (u : Fin m ↪ Fin n) :
    Fin m ≃ ↥((Finset.univ : Finset (Fin m)).map u) where
  toFun i := ⟨u i, Finset.mem_map_of_mem u (Finset.mem_univ i)⟩
  invFun y :=
    ⟨((List.finRange m).map u).idxOf y.1, by
      have hy : y.1 ∈ (List.finRange m).map u := by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp y.2
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩
      have hlt := List.idxOf_lt_length_iff.mpr hy
      simpa using hlt⟩
  left_inv i := by
    ext
    have hnodup : ((List.finRange m).map u).Nodup := (List.nodup_finRange m).map u.injective
    have hget : ((List.finRange m).map u)[i.1]'(by simp [i.2]) = u i := by simp
    dsimp only
    rw [← hget]
    exact hnodup.idxOf_getElem i.1 (by simp [i.2])
  right_inv y := by
    apply Subtype.ext
    have hy : y.1 ∈ (List.finRange m).map u := by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp y.2
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩
    have hlt : ((List.finRange m).map u).idxOf y.1 < ((List.finRange m).map u).length :=
      List.idxOf_lt_length_iff.mpr hy
    have hidx := List.getElem_idxOf hlt
    rw [List.getElem_map, List.getElem_finRange] at hidx
    exact hidx

/-- Computable relative-rank permutation (`compress(l)`, `lrs.tex:730-732`) sending each index
`i : Fin m` to the rank of `u i` inside `{u j | j : Fin m}`. -/
def compressPerm {m n : ℕ} (u : Fin m ↪ Fin n) : Equiv.Perm (Fin m) :=
  (embRangeEquiv u).trans (finsetOrderEquiv ((Finset.univ : Finset (Fin m)).map u) (by simp)).symm

/-- `sublist(sorted(l), compress(l)) = l` (`lrs.tex:730-732, 749`). -/
@[simp]
theorem sortedEmb_compressPerm_apply {m n : ℕ} (u : Fin m ↪ Fin n) (i : Fin m) :
    sortedEmb u (compressPerm u i) = u i := by
  dsimp only [sortedEmb, compressPerm, Equiv.trans_apply]
  rw [← coe_finsetOrderEquiv_apply, Equiv.apply_symm_apply]
  rfl

private lemma map_univ_eq_of_subset {m n : ℕ} (u : Fin m ↪ Fin n) {S : Finset (Fin n)}
    (hS : S.card = m) (hu : ∀ i : Fin m, u i ∈ S) :
    (Finset.univ : Finset (Fin m)).map u = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact hu i
  · simp [hS]

private lemma compressPerm_orderEmb_comp {m n : ℕ} {S : Finset (Fin n)} (hS : S.card = m)
    (c : Equiv.Perm (Fin m)) :
    compressPerm (c.toEmbedding.trans (S.orderEmbOfFin hS).toEmbedding) = c := by
  set u : Fin m ↪ Fin n := c.toEmbedding.trans (S.orderEmbOfFin hS).toEmbedding
  have hsub : ∀ x : Fin m, sortedEmb u x ∈ S := by
    intro x
    have hmem : sortedEmb u x ∈ (Finset.univ : Finset (Fin m)).map u :=
      Finset.orderEmbOfFin_mem _ _ x
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
    rw [← hi]
    exact Finset.orderEmbOfFin_mem S hS (c i)
  have hsort : sortedEmb u = S.orderEmbOfFin hS := Finset.orderEmbOfFin_unique' hS hsub
  apply Equiv.ext
  intro i
  apply (S.orderEmbOfFin hS).injective
  have key := sortedEmb_compressPerm_apply u i
  rw [hsort] at key
  exact key

private def prefixEmb {n k : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) : Fin k ↪ Fin n where
  toFun i := σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩
  inj' i₁ i₂ h := Fin.ext (by simpa using congrArg Fin.val (σ.injective h))

private def suffixEmb {n k : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin (n - k) ↪ Fin n where
  toFun j := σ ⟨k + j.1, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by
    have hval := congrArg Fin.val (σ.injective h)
    dsimp only at hval
    omega)

private lemma suffix_map_eq_compl_prefix_map {n k : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Fin (n - k))).map (suffixEmb hkn σ) =
      ((Finset.univ : Finset (Fin k)).map (prefixEmb hkn σ))ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_compl]
    intro hy'
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy'
    have hval := congrArg Fin.val (σ.injective hi)
    dsimp only [prefixEmb, suffixEmb] at hval
    omega
  · rw [Finset.card_compl, Fintype.card_fin]
    simp

/-- Forward splitting map `binom(sigma, k)` (`lrs.tex:738-741`) decomposing `σ : Perm (Fin n)`
into its separated image sets and compressed prefix/suffix permutations. -/
def binomFun {n k : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    ChooseSep n k × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :=
  (⟨(Finset.univ : Finset (Fin k)).map (prefixEmb hkn σ),
    (Finset.univ : Finset (Fin (n - k))).map (suffixEmb hkn σ),
    by simp, suffix_map_eq_compl_prefix_map hkn σ⟩,
   (compressPerm (prefixEmb hkn σ), compressPerm (suffixEmb hkn σ)))

private def finSplitEquiv {n k : ℕ} (hkn : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n - k) where
  toFun x := if hx : x.1 < k then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1 - k, by omega⟩
  invFun
    | Sum.inl i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩
    | Sum.inr j => ⟨k + j.1, by omega⟩
  left_inv x := by
    dsimp only
    split_ifs with hx
    · ext; dsimp only
    · ext; dsimp only; omega
  right_inv s := by
    rcases s with i | j <;> dsimp only
    · split_ifs with h
      · rfl
      · exact absurd i.2 h
    · split_ifs with h
      · omega
      · congr 1
        ext
        dsimp only
        omega

private def chooseSepSumEquiv {n k : ℕ} (s : ChooseSep n k) : ↥s.fst ⊕ ↥s.snd ≃ Fin n where
  toFun
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  invFun y := if hy : y ∈ s.fst then Sum.inl ⟨y, hy⟩ else Sum.inr ⟨y, s.mem_snd_iff.mpr hy⟩
  left_inv
    | Sum.inl ⟨y, hy⟩ => by simp [hy]
    | Sum.inr ⟨y, hy⟩ => by
      have hnot : y ∉ s.fst := s.mem_snd_iff.mp hy
      simp [hnot]
  right_inv y := by
    dsimp only
    split_ifs <;> rfl

/-- Concatenation map `monib(abcd) = sublist(a, c) + sublist(b, d)` (`lrs.tex:747-749`). -/
def monibFun {n k : ℕ} (hkn : k ≤ n)
    (p : ChooseSep n k × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)))) :
    Equiv.Perm (Fin n) :=
  (finSplitEquiv hkn).trans
    ((Equiv.sumCongr p.2.1 p.2.2).trans
      ((Equiv.sumCongr (finsetOrderEquiv p.1.fst p.1.card_fst)
          (finsetOrderEquiv p.1.snd p.1.card_snd)).trans
        (chooseSepSumEquiv p.1)))

@[simp]
theorem monibFun_apply_lt {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k)
    (c : Equiv.Perm (Fin k)) (d : Equiv.Perm (Fin (n - k))) (i : Fin k) :
    monibFun hkn (s, (c, d)) ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ =
      s.fst.orderEmbOfFin s.card_fst (c i) := by
  dsimp only [monibFun, Equiv.trans_apply, finSplitEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · dsimp only [Equiv.sumCongr_apply, Sum.map_inl, chooseSepSumEquiv, Equiv.coe_fn_mk]
    exact coe_finsetOrderEquiv_apply s.fst s.card_fst (c i)
  · exact absurd i.2 h

@[simp]
theorem monibFun_apply_add {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k)
    (c : Equiv.Perm (Fin k)) (d : Equiv.Perm (Fin (n - k))) (j : Fin (n - k)) :
    monibFun hkn (s, (c, d)) ⟨k + j.1, by omega⟩ =
      s.snd.orderEmbOfFin s.card_snd (d j) := by
  dsimp only [monibFun, Equiv.trans_apply, finSplitEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · omega
  · dsimp only [Equiv.sumCongr_apply, Sum.map_inr, chooseSepSumEquiv, Equiv.coe_fn_mk]
    have hj : ∀ hlt, (⟨k + j.1 - k, hlt⟩ : Fin (n - k)) = j :=
      fun _ ↦ Fin.ext (Nat.add_sub_cancel_left k j.1)
    rw [hj]
    exact coe_finsetOrderEquiv_apply s.snd s.card_snd (d j)

/-- Computable bijection `binom` / `monib` (`lrs.tex:650-652, 738-750`) witnessing
$\binom{n}{k} k! (n - k)! = n!$. -/
def binomEquiv {n k : ℕ} (hkn : k ≤ n) :
    Equiv.Perm (Fin n) ≃ ChooseSep n k × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) where
  toFun := binomFun hkn
  invFun := monibFun hkn
  left_inv σ := by
    ext x
    by_cases hx : x.1 < k
    · let i : Fin k := ⟨x.1, hx⟩
      have hxi : x = ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ := rfl
      rw [hxi, binomFun, monibFun_apply_lt]
      exact congrArg Fin.val (sortedEmb_compressPerm_apply (prefixEmb hkn σ) i)
    · let j : Fin (n - k) := ⟨x.1 - k, by omega⟩
      have hxj : x = ⟨k + j.1, by omega⟩ := by ext; dsimp only [j]; omega
      rw [hxj, binomFun, monibFun_apply_add]
      exact congrArg Fin.val (sortedEmb_compressPerm_apply (suffixEmb hkn σ) j)
  right_inv := by
    rintro ⟨s, ⟨c, d⟩⟩
    set σ := monibFun hkn (s, (c, d))
    have hpre :
        prefixEmb hkn σ = c.toEmbedding.trans (s.fst.orderEmbOfFin s.card_fst).toEmbedding := by
      ext i
      exact congrArg Fin.val (monibFun_apply_lt hkn s c d i)
    have hsuf :
        suffixEmb hkn σ = d.toEmbedding.trans (s.snd.orderEmbOfFin s.card_snd).toEmbedding := by
      ext j
      exact congrArg Fin.val (monibFun_apply_add hkn s c d j)
    refine Prod.ext (ChooseSep.ext_fst ?_) (Prod.ext ?_ ?_)
    · exact map_univ_eq_of_subset (prefixEmb hkn σ) s.card_fst (fun i ↦ by
        change σ ⟨i.1, _⟩ ∈ s.fst
        rw [monibFun_apply_lt]
        exact Finset.orderEmbOfFin_mem s.fst s.card_fst (c i))
    · dsimp only [binomFun]
      rw [hpre, compressPerm_orderEmb_comp]
    · dsimp only [binomFun]
      rw [hsuf, compressPerm_orderEmb_comp]

@[simp]
theorem binomEquiv_apply {n k : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    binomEquiv hkn σ = binomFun hkn σ := by
  rfl

@[simp]
theorem binomEquiv_symm_apply {n k : ℕ} (hkn : k ≤ n)
    (p : ChooseSep n k × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)))) :
    (binomEquiv hkn).symm p = monibFun hkn p := by
  rfl

/-- Factor-swapping bijection `flipkl` sending `(s, (c, d)) ↦ (s, (d, c))` (`lrs.tex:758-760`). -/
def flipklEquiv (n k : ℕ) :
    ChooseSep n (n - k) × (Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k)) ≃
      ChooseSep n (n - k) × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

@[simp]
theorem flipklEquiv_apply (n k : ℕ) (s : ChooseSep n (n - k))
    (c : Equiv.Perm (Fin (n - k))) (d : Equiv.Perm (Fin k)) :
    flipklEquiv n k (s, (c, d)) = (s, (d, c)) := by
  rfl

@[simp]
theorem flipklEquiv_symm_apply (n k : ℕ) (s : ChooseSep n (n - k))
    (d : Equiv.Perm (Fin k)) (c : Equiv.Perm (Fin (n - k))) :
    (flipklEquiv n k).symm (s, (d, c)) = (s, (c, d)) := by
  rfl

end BinomMonib

section BinomialXDivSetup

private def subSubPermCongr {n k : ℕ} (hkn : k ≤ n) :
    ChooseSep n (n - k) × (Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin (n - (n - k)))) ≃
      ChooseSep n (n - k) × (Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k)) :=
  Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.permCongr (finCongr (Nat.sub_sub_self hkn))))

/-- Forward matching `F(abcd) = flipkl(binom(monib(abcd), n - k))` backing
$\binom{n}{k} k! (n - k)! = \binom{n}{n - k} k! (n - k)!$ (`lrs.tex:650-657, 766-770`). -/
def binomF {n k : ℕ} (hkn : k ≤ n) :
    ChooseSep n k × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) ≃
      ChooseSep n (n - k) × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :=
  (binomEquiv hkn).symm.trans
    (((binomEquiv (Nat.sub_le n k)).trans (subSubPermCongr hkn)).trans (flipklEquiv n k))

/-- Backward matching `G(abcd) = binom(monib(flipkl(abcd)), k)` (`lrs.tex:772-776`). -/
def binomG {n k : ℕ} (hkn : k ≤ n) :
    ChooseSep n (n - k) × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) ≃
      ChooseSep n k × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :=
  (flipklEquiv n k).symm.trans
    ((subSubPermCongr hkn).symm.trans ((binomEquiv (Nat.sub_le n k)).symm.trans (binomEquiv hkn)))

/-- `binomG` is the exact inverse equivalence of `binomF` (`lrs.tex:537, 766-776`). -/
theorem binomG_eq_symm {n k : ℕ} (hkn : k ≤ n) : binomG hkn = (binomF hkn).symm :=
  Equiv.ext fun _ ↦ rfl

/-- Identity-pair extreme point `omega(n, k) = [num(k), num(n - k)]` (`lrs.tex:778`). -/
def binomOmega (n k : ℕ) : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) :=
  (1, 1)

@[simp]
theorem binomOmega_fst (n k : ℕ) : (binomOmega n k).1 = 1 := by
  rfl

@[simp]
theorem binomOmega_snd (n k : ℕ) : (binomOmega n k).2 = 1 := by
  rfl

end BinomialXDivSetup

section InversionGrading

/-- Number of inversions `|{(i, j) | i < j ∧ σ j < σ i}|` of `σ : Perm (Fin m)`, defined via
`Finset.inversions`. -/
def permInv {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin m)).inversions σ).card

/-- Characterization of `permInv` as a filtered product `Finset.card`. -/
theorem permInv_eq_card_filter {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permInv σ =
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card := by
  rw [permInv, Finset.inversions_univ]

/-- Number of cross-inversions `|{(a, b) ∈ s.fst × s.snd | b < a}|` of `s : ChooseSep n k`. -/
def chooseSepInv {n k : ℕ} (s : ChooseSep n k) : ℕ :=
  ((s.fst ×ˢ s.snd).filter (fun p ↦ p.2 < p.1)).card

private lemma strictMono_id_le {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ i : Fin m, i ≤ f i := by
  suffices h : ∀ (v : ℕ) (hv : v < m), (⟨v, hv⟩ : Fin m) ≤ f ⟨v, hv⟩ from fun i ↦ h i.1 i.2
  intro v
  induction v with
  | zero => intro hv; exact Fin.le_def.mpr (Nat.zero_le _)
  | succ v ih =>
    intro hv
    have hprev : v ≤ (f ⟨v, Nat.lt_of_succ_lt hv⟩).1 :=
      Fin.le_def.mp (ih (Nat.lt_of_succ_lt hv))
    have hstep : (f ⟨v, Nat.lt_of_succ_lt hv⟩).1 < (f ⟨v + 1, hv⟩).1 :=
      Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self v)))
    apply Fin.le_def.mpr
    change v + 1 ≤ (f ⟨v + 1, hv⟩).1
    omega

/-- A permutation of `Fin m` has `0` inversions if and only if it is the identity (`1`). -/
theorem permInv_eq_zero_iff {m : ℕ} {σ : Equiv.Perm (Fin m)} :
    permInv σ = 0 ↔ σ = 1 := by
  rw [permInv_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hno
    have hmono : StrictMono σ := by
      intro i j hij
      have hle : σ i ≤ σ j := not_lt.mp fun hji ↦ hno (Finset.mem_univ (i, j)) ⟨hij, hji⟩
      exact lt_of_le_of_ne hle fun heq ↦ ne_of_lt hij (σ.injective heq)
    have hsymm : StrictMono σ.symm := by
      intro a b hab
      by_contra hnot
      have hle : σ.symm b ≤ σ.symm a := not_lt.mp hnot
      have hba : b ≤ a := by
        simpa [σ.apply_symm_apply] using hmono.monotone hle
      exact not_lt_of_ge hba hab
    apply Equiv.ext
    intro i
    have h1 : i ≤ σ i := strictMono_id_le hmono i
    have h2 : σ i ≤ i := by simpa [σ.symm_apply_apply] using strictMono_id_le hsymm (σ i)
    exact le_antisymm h2 h1
  · rintro rfl ⟨i, j⟩ _ ⟨hij, hji⟩
    exact lt_asymm hij hji

private lemma permInv_permCongr_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ : Equiv.Perm (Fin m₁)) :
    permInv (Equiv.permCongr (finCongr h) σ) = permInv σ := by
  subst h
  have hid : Equiv.permCongr (finCongr rfl) σ = σ := Equiv.ext fun _ ↦ rfl
  rw [hid]

/-- Inversion decomposition of `monib`: the inversions of `monib(s, (c, d))` decompose into the
cross-inversions of `s` plus the internal inversions of `c` and `d`. -/
theorem permInv_monib {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k)
    (cd : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :
    permInv ((binomEquiv hkn).symm (s, cd)) =
      chooseSepInv s + (permInv cd.1 + permInv cd.2) := by
  rcases cd with ⟨c, d⟩
  change permInv (monibFun hkn (s, (c, d))) = chooseSepInv s + (permInv c + permInv d)
  simp only [permInv_eq_card_filter]
  set I := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 < p.2 ∧ monibFun hkn (s, (c, d)) p.2 < monibFun hkn (s, (c, d)) p.1)
  have hsplit1 : (I.filter (fun p ↦ p.1.1 < k)).card +
      (I.filter (fun p ↦ ¬ p.1.1 < k)).card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) (fun p ↦ p.1.1 < k)
  set Ilt := I.filter (fun p ↦ p.1.1 < k)
  have hsplit2 : (Ilt.filter (fun p ↦ p.2.1 < k)).card +
      (Ilt.filter (fun p ↦ ¬ p.2.1 < k)).card = Ilt.card :=
    Finset.card_filter_add_card_filter_not (s := Ilt) (fun p ↦ p.2.1 < k)
  have hc_card : (Ilt.filter (fun p ↦ p.2.1 < k)).card =
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ q.1 < q.2 ∧ c q.2 < c q.1)).card := by
    symm
    refine Finset.card_bij
      (fun (q : Fin k × Fin k) _ ↦
        ((⟨q.1.1, Nat.lt_of_lt_of_le q.1.2 hkn⟩, ⟨q.2.1, Nat.lt_of_lt_of_le q.2.2 hkn⟩) :
          Fin n × Fin n))
      ?_ ?_ ?_
    · intro ⟨i₁, i₂⟩ hq
      rw [Finset.mem_filter] at hq
      obtain ⟨_, h12, hc12⟩ := hq
      simp only [Ilt, I, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨⟨Fin.lt_def.mpr (Fin.lt_def.mp h12), ?_⟩, i₁.2⟩, i₂.2⟩
      rw [monibFun_apply_lt, monibFun_apply_lt]
      exact (s.fst.orderEmbOfFin s.card_fst).lt_iff_lt.mpr hc12
    · intro ⟨i₁, i₂⟩ _ ⟨i₁', i₂'⟩ _ heq
      exact Prod.ext (Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq))
        (Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq))
    · intro ⟨x, y⟩ hp
      simp only [Ilt, I, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨⟨hxy, hσ⟩, hx⟩, hy⟩ := hp
      let i₁ : Fin k := ⟨x.1, hx⟩
      let i₂ : Fin k := ⟨y.1, hy⟩
      have hx_eq : x = ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 hkn⟩ := rfl
      have hy_eq : y = ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hkn⟩ := rfl
      refine ⟨(i₁, i₂), ?_, Prod.ext hx_eq.symm hy_eq.symm⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Fin.lt_def.mpr (Fin.lt_def.mp hxy), ?_⟩
      rw [hx_eq, hy_eq, monibFun_apply_lt, monibFun_apply_lt] at hσ
      exact (s.fst.orderEmbOfFin s.card_fst).lt_iff_lt.mp hσ
  have hd_card : (I.filter (fun p ↦ ¬ p.1.1 < k)).card =
      ((Finset.univ : Finset (Fin (n - k) × Fin (n - k))).filter
        (fun q ↦ q.1 < q.2 ∧ d q.2 < d q.1)).card := by
    symm
    refine Finset.card_bij
      (fun (q : Fin (n - k) × Fin (n - k)) _ ↦
        ((⟨k + q.1.1, by omega⟩, ⟨k + q.2.1, by omega⟩) : Fin n × Fin n))
      ?_ ?_ ?_
    · intro ⟨j₁, j₂⟩ hq
      rw [Finset.mem_filter] at hq
      obtain ⟨_, h12, hd12⟩ := hq
      have h12_val : j₁.1 < j₂.1 := Fin.lt_def.mp h12
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨Fin.lt_def.mpr (by change k + j₁.1 < k + j₂.1; omega), ?_⟩,
        by omega⟩
      rw [monibFun_apply_add, monibFun_apply_add]
      exact (s.snd.orderEmbOfFin s.card_snd).lt_iff_lt.mpr hd12
    · intro ⟨j₁, j₂⟩ _ ⟨j₁', j₂'⟩ _ heq
      have h1 : k + j₁.1 = k + j₁'.1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
      have h2 : k + j₂.1 = k + j₂'.1 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · intro ⟨x, y⟩ hp
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hxy, hσ⟩, hx⟩ := hp
      have hxy_val : x.1 < y.1 := Fin.lt_def.mp hxy
      let j₁ : Fin (n - k) := ⟨x.1 - k, by omega⟩
      let j₂ : Fin (n - k) := ⟨y.1 - k, by omega⟩
      have hxj : x = ⟨k + j₁.1, by omega⟩ := by ext; dsimp only [j₁]; omega
      have hyj : y = ⟨k + j₂.1, by omega⟩ := by ext; dsimp only [j₂]; omega
      refine ⟨(j₁, j₂), ?_, Prod.ext hxj.symm hyj.symm⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Fin.lt_def.mpr (by change j₁.1 < j₂.1; dsimp only [j₁, j₂]; omega),
        ?_⟩
      rw [hxj, hyj, monibFun_apply_add, monibFun_apply_add] at hσ
      exact (s.snd.orderEmbOfFin s.card_snd).lt_iff_lt.mp hσ
  have hcross_card : (Ilt.filter (fun p ↦ ¬ p.2.1 < k)).card = chooseSepInv s := by
    unfold chooseSepInv
    refine Finset.card_bij
      (fun (p : Fin n × Fin n) _ ↦
        (monibFun hkn (s, (c, d)) p.1, monibFun hkn (s, (c, d)) p.2))
      ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Ilt, I, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨⟨_, hσ⟩, hx⟩, hy⟩ := hp
      rw [Finset.mem_filter, Finset.mem_product]
      let i : Fin k := ⟨x.1, hx⟩
      have hxi : x = ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ := rfl
      have hx_mem : monibFun hkn (s, (c, d)) x ∈ s.fst := by
        rw [hxi, monibFun_apply_lt]
        exact Finset.orderEmbOfFin_mem s.fst s.card_fst (c i)
      let j : Fin (n - k) := ⟨y.1 - k, by omega⟩
      have hyj : y = ⟨k + j.1, by omega⟩ := by ext; dsimp only [j]; omega
      have hy_mem : monibFun hkn (s, (c, d)) y ∈ s.snd := by
        rw [hyj, monibFun_apply_add]
        exact Finset.orderEmbOfFin_mem s.snd s.card_snd (d j)
      exact ⟨⟨hx_mem, hy_mem⟩, hσ⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      exact Prod.ext ((monibFun hkn (s, (c, d))).injective (congrArg Prod.fst heq))
        ((monibFun hkn (s, (c, d))).injective (congrArg Prod.snd heq))
    · intro ⟨u, v⟩ huv
      rw [Finset.mem_filter, Finset.mem_product] at huv
      obtain ⟨⟨hu, hv⟩, hvu⟩ := huv
      let i : Fin k := c.symm ((s.fst.orderIsoOfFin s.card_fst).symm ⟨u, hu⟩)
      let j : Fin (n - k) := d.symm ((s.snd.orderIsoOfFin s.card_snd).symm ⟨v, hv⟩)
      let x : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩
      let y : Fin n := ⟨k + j.1, by omega⟩
      have hσx : monibFun hkn (s, (c, d)) x = u := by
        dsimp only [x]
        rw [monibFun_apply_lt, c.apply_symm_apply, ← Finset.coe_orderIsoOfFin_apply,
          OrderIso.apply_symm_apply]
      have hσy : monibFun hkn (s, (c, d)) y = v := by
        dsimp only [y]
        rw [monibFun_apply_add, d.apply_symm_apply, ← Finset.coe_orderIsoOfFin_apply,
          OrderIso.apply_symm_apply]
      refine ⟨(x, y), ?_, Prod.ext hσx hσy⟩
      simp only [Ilt, I, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨⟨Fin.lt_def.mpr (by dsimp only [x, y]; omega), ?_⟩, i.2⟩,
        by dsimp only [y]; omega⟩
      rw [hσx, hσy]
      exact hvu
  omega

/-- `binomF hkn` preserves total inversion degree. -/
theorem binomF_deg_eq {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k)
    (cd : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :
    chooseSepInv (binomF hkn (s, cd)).1 +
        (permInv (binomF hkn (s, cd)).2.1 + permInv (binomF hkn (s, cd)).2.2) =
      chooseSepInv s + (permInv cd.1 + permInv cd.2) := by
  have h₁ := permInv_monib hkn s cd
  set σ := (binomEquiv hkn).symm (s, cd)
  set q := binomEquiv (Nat.sub_le n k) σ
  have hσq : σ = (binomEquiv (Nat.sub_le n k)).symm q := (Equiv.symm_apply_apply _ σ).symm
  have h₂ := permInv_monib (Nat.sub_le n k) q.1 q.2
  rw [← hσq] at h₂
  have h12 : chooseSepInv q.1 + (permInv q.2.1 + permInv q.2.2) =
      chooseSepInv s + (permInv cd.1 + permInv cd.2) := h₂.symm.trans h₁
  have hF : binomF hkn (s, cd) =
      (q.1, (Equiv.permCongr (finCongr (Nat.sub_sub_self hkn)) q.2.2, q.2.1)) := rfl
  rw [hF]
  dsimp only
  rw [permInv_permCongr_finCongr]
  omega

/-- `binomG hkn` preserves total inversion degree. -/
theorem binomG_deg_eq {n k : ℕ} (hkn : k ≤ n) (t : ChooseSep n (n - k))
    (cd : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :
    chooseSepInv (binomG hkn (t, cd)).1 +
        (permInv (binomG hkn (t, cd)).2.1 + permInv (binomG hkn (t, cd)).2.2) =
      chooseSepInv t + (permInv cd.1 + permInv cd.2) := by
  let p := binomG hkn (t, cd)
  have hp : binomF hkn p = (t, cd) := by
    change binomF hkn (binomG hkn (t, cd)) = (t, cd)
    rw [binomG_eq_symm, Equiv.apply_symm_apply]
  have h := binomF_deg_eq hkn p.1 p.2
  rw [Prod.mk.eta, hp] at h
  exact h.symm

/-- For all `k ≤ n`, `(binomF hkn, binomG hkn)` is X-divisible for `binomOmega n k = (1, 1)`
(`lrs.tex:581-585, 650-663, 780`). -/
theorem binom_isXDivisible {n k : ℕ} (hkn : k ≤ n) :
    IsXDivisible (binomF hkn) (binomG hkn) (binomOmega n k) := by
  let degC : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) → ℕ :=
    fun cd ↦ permInv cd.1 + permInv cd.2
  let ℓ : ℕ →+ ℝ := ⟨⟨fun m : ℕ ↦ -(m : ℝ), by simp⟩, fun a b ↦ by push_cast; ring⟩
  refine isXDivisible_of_graded chooseSepInv chooseSepInv degC (binomF hkn) (binomG hkn)
    (binomOmega n k) (binomF_deg_eq hkn) (binomG_deg_eq hkn) ℓ ?_
  intro cd hne
  have hω0 : degC (binomOmega n k) = 0 := by
    dsimp only [degC, binomOmega]
    rw [permInv_eq_zero_iff.mpr rfl, zero_add, permInv_eq_zero_iff.mpr rfl]
  have hpos : 0 < degC cd := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hc0 : permInv cd.1 = 0 := by dsimp only [degC] at h0; omega
    have hd0 : permInv cd.2 = 0 := by dsimp only [degC] at h0; omega
    exact hne (Prod.ext (permInv_eq_zero_iff.mp hc0) (permInv_eq_zero_iff.mp hd0))
  have hposR : (0 : ℝ) < (degC cd : ℝ) := Nat.cast_pos.mpr hpos
  change -(degC cd : ℝ) < -(degC (binomOmega n k) : ℝ)
  rw [hω0, Nat.cast_zero, neg_zero]
  linarith

/-- Follow-the-algebra binomial bijection `match(n, k) : ChooseSep n k ≃ ChooseSep n (n - k)`
produced by extreme division (`lrs.tex:660-663, 780`). -/
noncomputable def followAlgebraMatch {n k : ℕ} (hkn : k ≤ n) :
    ChooseSep n k ≃ ChooseSep n (n - k) :=
  xdivEquiv (binomF hkn) (binomOmega n k) (binomG_eq_symm hkn ▸ binom_isXDivisible hkn)

theorem followAlgebraMatch_xdivF {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k) :
    XDivF (binomF hkn) (binomF hkn).symm (binomOmega n k) s (followAlgebraMatch hkn s) :=
  mem_xdivF_iff.mp
    (xdivEquiv_apply_mem (binomF hkn) (binomOmega n k)
      (binomG_eq_symm hkn ▸ binom_isXDivisible hkn) s)

theorem followAlgebraMatch_eq_of_xdivF {n k : ℕ} (hkn : k ≤ n) {s : ChooseSep n k}
    {t : ChooseSep n (n - k)}
    (h : XDivF (binomF hkn) (binomF hkn).symm (binomOmega n k) s t) :
    followAlgebraMatch hkn s = t :=
  xdivF_unique (followAlgebraMatch_xdivF hkn s) h

/-- `followAlgebraMatch` preserves separation cross-inversions for all `k ≤ n`. -/
theorem chooseSepInv_followAlgebraMatch {n k : ℕ} (hkn : k ≤ n) (s : ChooseSep n k) :
    chooseSepInv (followAlgebraMatch hkn s) = chooseSepInv s := by
  have hG : ∀ (t : ChooseSep n (n - k)) (cd : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))),
      chooseSepInv ((binomF hkn).symm (t, cd)).1 +
          (permInv ((binomF hkn).symm (t, cd)).2.1 + permInv ((binomF hkn).symm (t, cd)).2.2) =
        chooseSepInv t + (permInv cd.1 + permInv cd.2) := by
    rw [← binomG_eq_symm hkn]
    exact binomG_deg_eq hkn
  exact (xdivF_deg_eq (degA := chooseSepInv) (degB := chooseSepInv)
    (degC := fun cd ↦ permInv cd.1 + permInv cd.2) (F := binomF hkn) (G := (binomF hkn).symm)
    (ω := binomOmega n k) (binomF_deg_eq hkn) hG (followAlgebraMatch_xdivF hkn s)).symm

end InversionGrading

section FiveTwoTable

/-- Helper constructing a `ChooseSep n k` from explicit `fst` and `snd` finsets. -/
def mkChooseSep {n k : ℕ} (fst snd : Finset (Fin n)) (hc : fst.card = k := by decide)
    (hs : ∀ x : Fin n, x ∈ snd ↔ x ∉ fst := by decide) : ChooseSep n k :=
  ⟨fst, snd, hc, Finset.ext fun x ↦ (hs x).trans Finset.mem_compl.symm⟩

/-- Explicit 10-row `(ChooseSep 5 2 × ChooseSep 5 3)` matching table from `lrs.tex:666-675`. -/
def fiveTwoTable : List (ChooseSep 5 2 × ChooseSep 5 3) :=
  [(mkChooseSep {0, 1} {2, 3, 4}, mkChooseSep {0, 1, 2} {3, 4}),
   (mkChooseSep {0, 2} {1, 3, 4}, mkChooseSep {0, 1, 3} {2, 4}),
   (mkChooseSep {0, 3} {1, 2, 4}, mkChooseSep {0, 2, 3} {1, 4}),
   (mkChooseSep {0, 4} {1, 2, 3}, mkChooseSep {1, 2, 3} {0, 4}),
   (mkChooseSep {1, 2} {0, 3, 4}, mkChooseSep {0, 1, 4} {2, 3}),
   (mkChooseSep {1, 3} {0, 2, 4}, mkChooseSep {0, 2, 4} {1, 3}),
   (mkChooseSep {1, 4} {0, 2, 3}, mkChooseSep {1, 2, 4} {0, 3}),
   (mkChooseSep {2, 3} {0, 1, 4}, mkChooseSep {0, 3, 4} {1, 2}),
   (mkChooseSep {2, 4} {0, 1, 3}, mkChooseSep {1, 3, 4} {0, 2}),
   (mkChooseSep {3, 4} {0, 1, 2}, mkChooseSep {2, 3, 4} {0, 1})]

private def gTable52 (y : ChooseSep 5 3) : Option (ChooseSep 5 2) :=
  (fiveTwoTable.find? (fun p ↦ p.2 == y)).map Prod.fst

private def gLt52 (m : ℕ) (y : ChooseSep 5 3) : Option (ChooseSep 5 2) :=
  if chooseSepInv y < m then gTable52 y else none

private lemma gTable52_mem {y : ChooseSep 5 3} {x' : ChooseSep 5 2}
    (h : gTable52 y = some x') : (x', y) ∈ fiveTwoTable := by
  unfold gTable52 at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b⟩, hfind, hx⟩ := h
  dsimp only at hx
  subst hx
  have hmem : (a, b) ∈ fiveTwoTable := List.mem_of_find?_eq_some hfind
  have hbeq : (b == y) = true :=
    List.find?_some (p := fun p : ChooseSep 5 2 × ChooseSep 5 3 ↦ p.2 == y) hfind
  have hby : b = y := eq_of_beq hbeq
  subst hby
  exact hmem

private lemma fiveTwoTable_loop_levels :
    ∀ m ∈ List.range 7, ∀ p ∈ fiveTwoTable,
      chooseSepInv p.2 = m →
        xdivEvalLoopF (binomF (by decide : 2 ≤ 5)) (binomOmega 5 2) (gLt52 m) 16
          (binomF (by decide : 2 ≤ 5) (p.1, binomOmega 5 2)) = some p.2 := by
  decide +kernel

private lemma fiveTwoTable_inv_lt_seven :
    ∀ p ∈ fiveTwoTable, chooseSepInv p.2 < 7 := by
  decide

private lemma fiveTwoTable_xdivG_upto :
    ∀ m : ℕ, m ≤ 7 →
      ∀ p ∈ fiveTwoTable, chooseSepInv p.2 < m →
        XDivG (binomF (by decide : 2 ≤ 5)) (binomF (by decide : 2 ≤ 5)).symm
          (binomOmega 5 2) p.2 p.1 := by
  intro m
  induction m with
  | zero =>
    intro _ p _ hlt
    exact absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm p hp hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · exact ih (Nat.le_of_succ_le hm) p hp hlt'
    · have hg_sound : ∀ (y : ChooseSep 5 3) (x' : ChooseSep 5 2),
          gLt52 m y = some x' →
            XDivG (binomF (by decide : 2 ≤ 5)) (binomF (by decide : 2 ≤ 5)).symm
              (binomOmega 5 2) y x' := by
        intro y x' hg
        unfold gLt52 at hg
        by_cases hlt_y : chooseSepInv y < m
        · simp only [hlt_y, ↓reduceIte] at hg
          exact ih (Nat.le_of_succ_le hm) (x', y) (gTable52_mem hg) hlt_y
        · simp only [hlt_y, ↓reduceIte] at hg
          cases hg
      have hm_mem : m ∈ List.range 7 := List.mem_range.mpr (Nat.lt_of_succ_le hm)
      have hloop := fiveTwoTable_loop_levels m hm_mem p hp heq
      have hw := xdivEvalLoopF_sound hg_sound 16
        (binomF (by decide : 2 ≤ 5) (p.1, binomOmega 5 2)) p.2 hloop
      exact xdivF_symm_iff_xdivG.mp (XDivF.intro hw)

/-- Exact verification of all 10 rows of `followAlgebraMatch (by decide : 2 ≤ 5)` against
`lrs.tex:666-675` (together with exhaustiveness over `ChooseSep 5 2`). -/
theorem followAlgebraMatch_five_two_table :
    (∀ p ∈ fiveTwoTable, followAlgebraMatch (by decide : 2 ≤ 5) p.1 = p.2) ∧
      (∀ s : ChooseSep 5 2, (s, followAlgebraMatch (by decide : 2 ≤ 5) s) ∈ fiveTwoTable) := by
  have hrows : ∀ p ∈ fiveTwoTable, followAlgebraMatch (by decide : 2 ≤ 5) p.1 = p.2 := by
    intro p hp
    have hg := fiveTwoTable_xdivG_upto 7 le_rfl p hp (fiveTwoTable_inv_lt_seven p hp)
    exact followAlgebraMatch_eq_of_xdivF (by decide : 2 ≤ 5) (xdivF_symm_iff_xdivG.mpr hg)
  have hall : ∀ s : ChooseSep 5 2, ∃ t : ChooseSep 5 3, (s, t) ∈ fiveTwoTable := by
    decide
  refine ⟨hrows, fun s ↦ ?_⟩
  obtain ⟨t, ht⟩ := hall s
  have hst : followAlgebraMatch (by decide : 2 ≤ 5) s = t := hrows (s, t) ht
  rwa [hst]

/-- The follow-the-algebra matching for `n = 5, k = 2` differs from taking the complementary set
(`lrs.tex:677-678`). -/
theorem followAlgebraMatch_five_two_ne_complementSep :
    followAlgebraMatch (by decide : 2 ≤ 5) ≠ complementSep (by decide : 2 ≤ 5) := by
  intro heq
  let s₀ : ChooseSep 5 2 := mkChooseSep {0, 1} {2, 3, 4}
  let t₀ : ChooseSep 5 3 := mkChooseSep {0, 1, 2} {3, 4}
  have hmem : (s₀, t₀) ∈ fiveTwoTable := by decide
  have hf : followAlgebraMatch (by decide : 2 ≤ 5) s₀ = t₀ :=
    followAlgebraMatch_five_two_table.1 (s₀, t₀) hmem
  rw [heq] at hf
  have hfst : (complementSep (by decide : 2 ≤ 5) s₀).fst = t₀.fst := congrArg ChooseSep.fst hf
  have hne : (complementSep (by decide : 2 ≤ 5) s₀).fst ≠ t₀.fst := by decide
  exact hne hfst

end FiveTwoTable

end Papers.arxiv_2203_13836
