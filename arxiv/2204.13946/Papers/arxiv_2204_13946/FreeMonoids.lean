module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.BuchiSenger

/-!
# Free Monoids: Büchi–Senger Theorem and Constraint Implications

Formalization of the free-monoid part of Section 3 (lines 550–594) of
Laura Ciobanu and Albert Garreta, *Group equations with abelian predicates*
(`main__1_.tex`).

## Main declarations

- **Büchi–Senger theorem and Erratum #1 (Theorem 3.1)**:
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_ab`,
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_count`,
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_erratum_disproof_empty`,
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_subsingleton_comm_and_ab_inj`.
- **Free-monoid constraint implications (Lemma 3.2(b))**:
  `Papers.arxiv_2204_13946.FreeMonoids.dp_implications_monoid_count_iff_ab`,
  `Papers.arxiv_2204_13946.FreeMonoids.LinearLengthConstraint`,
  `Papers.arxiv_2204_13946.FreeMonoids.EqSystemSatisfiableLength`,
  `Papers.arxiv_2204_13946.FreeMonoids.computablePred_eqSystemSatisfiableLength_of_ab`.

## Source correspondence

Anchored to `main__1_.tex` (Section 3, lines 550–594):

- Theorem 3.1: `Papers.arxiv_2204_13946.FreeMonoids.buchi1_ab`,
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_count`,
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_erratum_disproof_empty` (Erratum #1 disproof),
  `Papers.arxiv_2204_13946.FreeMonoids.buchi1_subsingleton_comm_and_ab_inj`.
- Lemma 3.2(b): `Papers.arxiv_2204_13946.FreeMonoids.dp_implications_monoid_count_iff_ab`,
  `Papers.arxiv_2204_13946.FreeMonoids.computablePred_eqSystemSatisfiableLength_of_ab`.

## Formalization notes

- **Erratum #1 (Section 3, Theorem 3.1, lines 555–557)**: Theorem 3.1 omits the
  non-triviality hypothesis `|Σ| ≥ 2` (`2 ≤ Nat.card A`), whereas on the empty alphabet `Empty`
  both `FreeMonoid.EqSystemSatisfiableAb` and `FreeMonoid.EqSystemSatisfiableCount` are
  decidable (`Papers.arxiv_2204_13946.FreeMonoids.buchi1_erratum_disproof_empty`), and for
  `Subsingleton A` the free monoid
  is commutative and `FreeMonoid.abelianize` is injective
  (`Papers.arxiv_2204_13946.FreeMonoids.buchi1_subsingleton_comm_and_ab_inj`). The repaired theorems
  `buchi1_ab` and
  `buchi1_count` assume `2 ≤ Nat.card A`.
-/

public section

open Encodable FreeMonoid

namespace Papers.arxiv_2204_13946.FreeMonoids

section BuchiSenger

/-- **Repaired Theorem 3.1 (abelianization constraints)**: over any finite
`Primcodable` alphabet `A` with `2 ≤ Nat.card A`, satisfiability of word equations with
abelianization constraints in `FreeMonoid A` is undecidable. -/
theorem buchi1_ab (A : Type*) [Finite A] [Primcodable A] (hcard : 2 ≤ Nat.card A) :
    ¬ ComputablePred (EqSystemSatisfiableAb (α := A)) :=
  not_computablePred_eqSystemSatisfiableAb hcard

/-- **Repaired Theorem 3.1 (letter-count constraints)**: over any finite
`Primcodable` alphabet `A` with `2 ≤ Nat.card A`, satisfiability of word equations with
letter-count constraints in `FreeMonoid A` is undecidable. -/
theorem buchi1_count (A : Type*) [Finite A] [Primcodable A] (hcard : 2 ≤ Nat.card A) :
    ¬ ComputablePred (EqSystemSatisfiableCount (α := A)) :=
  not_computablePred_eqSystemSatisfiableCount hcard

/-- **Erratum #1 disproof (Theorem 3.1)**: without `2 ≤ Nat.card A`, Theorem 3.1 fails on
`Empty` because both `EqSystemSatisfiableAb` and `EqSystemSatisfiableCount` are decidable
(`ComputablePred`). -/
theorem buchi1_erratum_disproof_empty :
    ComputablePred (EqSystemSatisfiableAb (α := Empty)) ∧
      ComputablePred (EqSystemSatisfiableCount (α := Empty)) :=
  ⟨computablePred_eqSystemSatisfiableAb_of_isEmpty,
   computablePred_eqSystemSatisfiableCount_of_isEmpty⟩

/-- On subsingleton alphabets (`Nat.card A ≤ 1`), `FreeMonoid A` is commutative and
`FreeMonoid.abelianize` is injective. -/
theorem buchi1_subsingleton_comm_and_ab_inj (A : Type*) [Subsingleton A] :
    (∀ u v : FreeMonoid A, u * v = v * u) ∧ Function.Injective (abelianize (α := A)) :=
  ⟨mul_comm_of_subsingleton, abelianize_injective_of_subsingleton⟩

/-- **Lemma 3.2(b), Part 1**: on any finite `Primcodable` alphabet
`A`, decidability of word equations with letter-count constraints is equivalent to decidability
of word equations with abelianization constraints. -/
theorem dp_implications_monoid_count_iff_ab (A : Type*) [Finite A] [Primcodable A] :
    ComputablePred (EqSystemSatisfiableCount (α := A)) ↔
      ComputablePred (EqSystemSatisfiableAb (α := A)) :=
  computablePred_eqSystemSatisfiableCount_iff_ab

end BuchiSenger

section LinearLengthConstraints

/-- A linear integer constraint `∑ (c, v) ∈ lhs, c * |X_v| = rhs` on word lengths in
`FreeMonoid A`. -/
abbrev LinearLengthConstraint := List (ℤ × ℕ) × ℤ

/-- Satisfaction of a linear integer constraint on lengths under `σ : ℕ → FreeMonoid A`. -/
@[expose]
def LinearLengthConstraint.Satisfies {A : Type*} (σ : ℕ → FreeMonoid A)
    (q : LinearLengthConstraint) : Prop :=
  (q.1.map fun p ↦ p.1 * ((σ p.2).toList.length : ℤ)).sum = q.2

/-- Definitional unfolding of `LinearLengthConstraint.Satisfies`. -/
theorem LinearLengthConstraint.satisfies_def {A : Type*} (σ : ℕ → FreeMonoid A)
    (q : LinearLengthConstraint) :
    q.Satisfies σ = ((q.1.map fun p ↦ p.1 * ((σ p.2).toList.length : ℤ)).sum = q.2) := rfl

/-- Satisfiability of a finite system of word equations over `FreeMonoid A` augmented with linear
integer length constraints (`DP(A*, Length)`). -/
@[expose]
def EqSystemSatisfiableLength {A : Type*}
    (sys : List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint) :
    Prop :=
  ∃ σ : ℕ → FreeMonoid A,
    (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
    (∀ q ∈ sys.2, q.Satisfies σ)

/-- Definitional unfolding of `Papers.arxiv_2204_13946.FreeMonoids.EqSystemSatisfiableLength`. -/
theorem eqSystemSatisfiableLength_def {A : Type*}
    (sys : List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint) :
    EqSystemSatisfiableLength sys =
      (∃ σ : ℕ → FreeMonoid A,
        (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
        (∀ q ∈ sys.2, q.Satisfies σ)) := rfl

private lemma primrec_foldr_max_fm : Primrec (fun L : List ℕ ↦ L.foldr max 0) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun L ↦ by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [List.foldr_cons]

private lemma le_foldr_max_fm {a : ℕ} {L : List ℕ} (ha : a ∈ L) : a ≤ L.foldr max 0 := by
  induction L with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

private def fmWordVarBound {A : Type*} (w : FreeMonoid (A ⊕ ℕ)) : ℕ :=
  (w.toList.map fun x ↦ match x with | .inl _ => 0 | .inr v => v + 1).foldr max 0

private def lenSysVarBound {A : Type*}
    (sys : List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint) : ℕ :=
  max
    ((sys.1.map fun p ↦ max (fmWordVarBound p.1) (fmWordVarBound p.2)).foldr max 0)
    ((sys.2.map fun q ↦ (q.1.map fun t ↦ t.2 + 1).foldr max 0).foldr max 0)

private lemma primrec_fmWordVarBound {A : Type*} [Primcodable A] :
    Primrec (fmWordVarBound (A := A)) := by
  have helim : Primrec fun x : A ⊕ ℕ ↦ match x with | .inl _ => 0 | .inr v => v + 1 :=
    (Primrec.sumCasesOn Primrec.id (Primrec.const 0).to₂
      (Primrec.succ.comp Primrec.snd).to₂).of_eq fun x ↦ by cases x <;> rfl
  exact primrec_foldr_max_fm.comp
    (Primrec.list_map FreeMonoid.primrec_toList (helim.comp Primrec.snd).to₂)

private lemma primrec_lenSysVarBound {A : Type*} [Primcodable A] :
    Primrec (lenSysVarBound (A := A)) := by
  have h1 : Primrec fun sys :
      List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
      (sys.1.map fun p ↦ max (fmWordVarBound p.1) (fmWordVarBound p.2)).foldr max 0 :=
    primrec_foldr_max_fm.comp
      (Primrec.list_map Primrec.fst
        (Primrec.nat_max.comp
          ((primrec_fmWordVarBound (A := A)).comp (Primrec.fst.comp Primrec.snd))
          ((primrec_fmWordVarBound (A := A)).comp (Primrec.snd.comp Primrec.snd))).to₂)
  have h2 : Primrec fun sys :
      List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
      (sys.2.map fun q ↦ (q.1.map fun t ↦ t.2 + 1).foldr max 0).foldr max 0 :=
    primrec_foldr_max_fm.comp
      (Primrec.list_map Primrec.snd
        (primrec_foldr_max_fm.comp
          (Primrec.list_map (Primrec.fst.comp Primrec.snd)
            (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)).to₂)).to₂)
  exact Primrec.nat_max.comp h1 h2

private lemma lt_lenSysVarBound_of_len {A : Type*}
    {sys : List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint}
    {q : LinearLengthConstraint} (hq : q ∈ sys.2) {t : ℤ × ℕ} (ht : t ∈ q.1) :
    t.2 < lenSysVarBound sys := by
  have h1 : t.2 + 1 ≤ (q.1.map fun u ↦ u.2 + 1).foldr max 0 :=
    le_foldr_max_fm (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have h2 : (q.1.map fun u ↦ u.2 + 1).foldr max 0 ≤ lenSysVarBound sys :=
    (le_foldr_max_fm (L := sys.2.map fun q ↦ (q.1.map fun t ↦ t.2 + 1).foldr max 0)
      (List.mem_map.mpr ⟨q, hq, rfl⟩)).trans (le_max_right _ _)
  omega

private lemma sum_map_eq_one_of_mem_nodup {A : Type*} [DecidableEq A] {L : List A}
    (hnd : L.Nodup) {x : A} (hx : x ∈ L) :
    (L.map fun s ↦ if s = x then 1 else 0).sum = 1 := by
  induction L with
  | nil => cases hx
  | cons hd tl ih =>
    obtain ⟨hdtl, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h0 : (tl.map fun s ↦ if s = x then 1 else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro y hy
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
        have hne : s ≠ x := fun h ↦ hdtl (h ▸ hs)
        simp [hne]
      simp [h0]
    · have hne : hd ≠ x := fun h ↦ hdtl (h ▸ hx')
      simp [hne, ih hnd' hx']

private lemma length_eq_sum_letterCount {A : Type*} (L : List A) (hnd : L.Nodup)
    (hl : ∀ s : A, s ∈ L) (w : FreeMonoid A) :
    w.toList.length = (L.map fun s ↦ letterCount s w).sum := by
  classical
  have hlist : ∀ l : List A, l.length = (L.map fun s ↦ l.count s).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.count_cons, beq_iff_eq]
      have hsplit : (L.map fun s ↦ xs.count s + if x = s then 1 else 0).sum =
          (L.map fun s ↦ xs.count s).sum + (L.map fun s ↦ if x = s then 1 else 0).sum := by
        clear ih
        induction L with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          by_cases hyx : y = x
          · subst hyx; simp; omega
          · have hxy : x ≠ y := Ne.symm hyx
            simp [hxy]; omega
      rw [hsplit, ← ih, show (L.map fun s ↦ if x = s then 1 else 0).sum = 1 by
        simpa [eq_comm] using sum_map_eq_one_of_mem_nodup hnd (hl x)]
  simpa [letterCount_eq_count] using hlist w.toList

private lemma sum_pos_sub_sum_neg_eq (l : List (ℤ × ℕ)) (f : ℕ → ℕ) :
    ((l.map fun p ↦ if 0 < p.1 then p.1.natAbs * f p.2 else 0).sum : ℤ) -
      ((l.map fun p ↦ if p.1 < 0 then p.1.natAbs * f p.2 else 0).sum : ℤ) =
    (l.map fun p ↦ p.1 * (f p.2 : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hhd : (if 0 < hd.1 then ((hd.1.natAbs * f hd.2 : ℕ) : ℤ) else 0) -
        (if hd.1 < 0 then ((hd.1.natAbs * f hd.2 : ℕ) : ℤ) else 0) =
        hd.1 * (f hd.2 : ℤ) := by
      rcases lt_trichotomy hd.1 0 with hlt | hz | hgt
      · have hnot : ¬ (0 < hd.1) := by omega
        have habs : (hd.1.natAbs : ℤ) = -hd.1 := Int.ofNat_natAbs_of_nonpos hlt.le
        simp [hnot, hlt, Nat.cast_mul, habs]
      · simp [hz]
      · have hnot : ¬ (hd.1 < 0) := by omega
        have habs : (hd.1.natAbs : ℤ) = hd.1 := Int.natAbs_of_nonneg hgt.le
        simp [hgt, hnot, Nat.cast_mul, habs]
    have hlhs : ((if 0 < hd.1 then hd.1.natAbs * f hd.2 else 0 : ℕ) : ℤ) =
        if 0 < hd.1 then ((hd.1.natAbs * f hd.2 : ℕ) : ℤ) else 0 := by
      split_ifs <;> simp
    have hrhs : ((if hd.1 < 0 then hd.1.natAbs * f hd.2 else 0 : ℕ) : ℤ) =
        if hd.1 < 0 then ((hd.1.natAbs * f hd.2 : ℕ) : ℤ) else 0 := by
      split_ifs <;> simp
    rw [hlhs, hrhs]
    omega

private def fmPow {A : Type*} (w : FreeMonoid (A ⊕ ℕ)) : ℕ → FreeMonoid (A ⊕ ℕ)
  | 0 => 1
  | n + 1 => fmPow w n * w

private lemma fmPow_eq_pow {A : Type*} (w : FreeMonoid (A ⊕ ℕ)) (n : ℕ) :
    fmPow w n = w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fmPow, ih, pow_succ]

private lemma primrec₂_fmPow {A : Type*} [Primcodable A] :
    Primrec₂ (fmPow (A := A)) := by
  have hmul : Primrec₂ ((· * ·) : FreeMonoid (A ⊕ ℕ) → FreeMonoid (A ⊕ ℕ) → FreeMonoid (A ⊕ ℕ)) :=
    (FreeMonoid.primrec_ofList.comp (Primrec.list_append.comp
      (FreeMonoid.primrec_toList.comp Primrec.fst)
      (FreeMonoid.primrec_toList.comp Primrec.snd))).to₂.of_eq fun _ _ ↦ rfl
  refine Primrec₂.mk <| (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (hmul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂).of_eq
    fun q ↦ ?_
  induction q.2 with
  | zero => rfl
  | succ n ih => simp [fmPow, ← ih]

private lemma map_fst_zipIdx {α : Type*} (l : List α) (k : ℕ) :
    (l.zipIdx k).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons hd tl ih => simp [List.zipIdx_cons, ih]

private lemma wordEval_listProd {A : Type*} (σ : ℕ → FreeMonoid A)
    (l : List (FreeMonoid (A ⊕ ℕ))) :
    wordEval σ l.prod = (l.map (wordEval σ)).prod := map_list_prod _ _

private lemma letterCount_listProd_fm {A : Type*} (s : A) (l : List (FreeMonoid A)) :
    letterCount s l.prod = (l.map (letterCount s)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- **Lemma 3.2(b), Part 2**: on any finite `Primcodable` alphabet
`A`, decidability of `DP(A*, ab)` implies decidability of `DP(A*, Length)`. -/
theorem computablePred_eqSystemSatisfiableLength_of_ab (A : Type*) [Finite A] [Primcodable A]
    (h : ComputablePred (EqSystemSatisfiableAb (α := A))) :
    ComputablePred (EqSystemSatisfiableLength (A := A)) := by
  by_cases hne : Nonempty A
  · obtain ⟨a⟩ := hne
    classical
    let _ : Fintype A := Fintype.ofFinite A
    let L : List A := Finset.univ.toList
    have hnd : L.Nodup := Finset.nodup_toList _
    have hl : ∀ s : A, s ∈ L := fun s ↦ Finset.mem_toList.mpr (Finset.mem_univ s)
    let Lidx : List (A × ℕ) := L.zipIdx
    let M : ℕ := L.length
    let K : ℕ := 2 + 2 * M
    let varW : ℕ → FreeMonoid (A ⊕ ℕ) := fun k ↦ FreeMonoid.of (.inr k)
    let constW : A → FreeMonoid (A ⊕ ℕ) := fun s ↦ FreeMonoid.of (.inl s)
    let shiftScale : FreeMonoid (A ⊕ ℕ) → FreeMonoid (A ⊕ ℕ) :=
      FreeMonoid.map (Sum.map id (fun v ↦ v * K))
    let varEqs (v : ℕ) : List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) :=
      (varW (v * K + 1) * constW a, constW a * varW (v * K + 1)) ::
      (varW (v * K + 1), (Lidx.map fun p ↦ varW (v * K + 2 + 2 * p.2 + 1)).prod) ::
      Lidx.flatMap fun p ↦
        if p.1 = a then
          [(varW (v * K + 2 + 2 * p.2) * constW a, constW a * varW (v * K + 2 + 2 * p.2)),
           (varW (v * K + 2 + 2 * p.2 + 1), varW (v * K + 2 + 2 * p.2))]
        else
          [(varW (v * K + 2 + 2 * p.2) * (constW a * constW p.1),
            (constW a * constW p.1) * varW (v * K + 2 + 2 * p.2)),
           (varW (v * K + 2 + 2 * p.2 + 1) * constW a,
            constW a * varW (v * K + 2 + 2 * p.2 + 1))]
    let varCnts (v : ℕ) : List (A × FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) :=
      Lidx.flatMap fun p ↦
        if p.1 = a then
          [(a, varW (v * K + 2 + 2 * p.2), varW (v * K))]
        else
          [(p.1, varW (v * K + 2 + 2 * p.2), varW (v * K)),
           (a, varW (v * K + 2 + 2 * p.2 + 1), varW (v * K + 2 + 2 * p.2))]
    let posTerm (p : ℤ × ℕ) : FreeMonoid (A ⊕ ℕ) :=
      if 0 < p.1 then fmPow (varW (p.2 * K + 1)) p.1.natAbs else 1
    let negTerm (p : ℤ × ℕ) : FreeMonoid (A ⊕ ℕ) :=
      if p.1 < 0 then fmPow (varW (p.2 * K + 1)) p.1.natAbs else 1
    let lenEq (q : LinearLengthConstraint) : FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ) :=
      let rPos : ℕ := if 0 ≤ q.2 then q.2.natAbs else 0
      let rNeg : ℕ := if q.2 < 0 then q.2.natAbs else 0
      ((q.1.map posTerm).prod * fmPow (constW a) rNeg,
       (q.1.map negTerm).prod * fmPow (constW a) rPos)
    let red :
        List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint →
        List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) ×
          List (A × FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) := fun sys ↦
      let B := lenSysVarBound sys
      let eq1 := sys.1.map fun p ↦ (shiftScale p.1, shiftScale p.2)
      let eq2 := (List.range B).flatMap varEqs
      let eq3 := sys.2.map lenEq
      (eq1 ++ eq2 ++ eq3, (List.range B).flatMap varCnts)
    have hfmMul : Primrec₂ ((· * ·) :
        FreeMonoid (A ⊕ ℕ) → FreeMonoid (A ⊕ ℕ) → FreeMonoid (A ⊕ ℕ)) :=
      (FreeMonoid.primrec_ofList.comp (Primrec.list_append.comp
        (FreeMonoid.primrec_toList.comp Primrec.fst)
        (FreeMonoid.primrec_toList.comp Primrec.snd))).to₂.of_eq fun _ _ ↦ rfl
    have hfmProd : Primrec (List.prod : List (FreeMonoid (A ⊕ ℕ)) → FreeMonoid (A ⊕ ℕ)) :=
      (Primrec.list_foldr Primrec.id (Primrec.const 1)
        (hfmMul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
        fun l ↦ by
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            change hd * List.foldr (fun x acc ↦ x * acc) 1 tl = (hd :: tl).prod
            rw [List.prod_cons]
            congr 1
    have hvarW : Primrec varW :=
      (FreeMonoid.primrec_ofList.comp
        (Primrec.list_cons.comp Primrec.sumInr (Primrec.const []))).of_eq fun _ ↦ rfl
    have hshiftScale : Primrec shiftScale := by
      let mapElem : A ⊕ ℕ → A ⊕ ℕ := Sum.map id (fun v ↦ v * K)
      have hmapElem : Primrec mapElem :=
        (Primrec.sumCasesOn Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂
          (Primrec.sumInr.comp (Primrec.nat_mul.comp Primrec.snd
            (Primrec.const K))).to₂).of_eq fun x ↦ by cases x <;> rfl
      exact (FreeMonoid.primrec_ofList.comp
        (Primrec.list_map FreeMonoid.primrec_toList (hmapElem.comp Primrec.snd).to₂)).of_eq
        fun _ ↦ rfl
    have hvarEqs : Primrec varEqs := by
      have hmap : Primrec fun v : ℕ ↦ Lidx.map fun p ↦ varW (v * K + 2 + 2 * p.2 + 1) :=
        Primrec.list_map (Primrec.const Lidx)
          (hvarW.comp (Primrec.succ.comp (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const K))
              (Primrec.const 2))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))).to₂
      have hstep : Primrec₂ fun (v : ℕ) (p : A × ℕ) ↦
          if p.1 = a then
            [(varW (v * K + 2 + 2 * p.2) * constW a, constW a * varW (v * K + 2 + 2 * p.2)),
             (varW (v * K + 2 + 2 * p.2 + 1), varW (v * K + 2 + 2 * p.2))]
          else
            [(varW (v * K + 2 + 2 * p.2) * (constW a * constW p.1),
              (constW a * constW p.1) * varW (v * K + 2 + 2 * p.2)),
             (varW (v * K + 2 + 2 * p.2 + 1) * constW a,
              constW a * varW (v * K + 2 + 2 * p.2 + 1))] := by
        refine Primrec₂.mk ?_
        have hcond : PrimrecPred fun q : ℕ × (A × ℕ) ↦ q.2.1 = a :=
          Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const a)
        let fn_v0 : ℕ × (A × ℕ) → FreeMonoid (A ⊕ ℕ) := fun q ↦ varW (q.1 * K + 2 + 2 * q.2.2)
        let fn_v1 : ℕ × (A × ℕ) → FreeMonoid (A ⊕ ℕ) := fun q ↦ varW (q.1 * K + 2 + 2 * q.2.2 + 1)
        let fn_cp : ℕ × (A × ℕ) → FreeMonoid (A ⊕ ℕ) := fun q ↦ constW q.2.1
        have hv0 : Primrec fn_v0 :=
          hvarW.comp (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const K))
              (Primrec.const 2))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
        have hv1 : Primrec fn_v1 :=
          hvarW.comp (Primrec.succ.comp (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const K))
              (Primrec.const 2))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))
        have hcp : Primrec fn_cp :=
          (FreeMonoid.primrec_ofList.comp
            (Primrec.list_cons.comp (Primrec.sumInl.comp (Primrec.fst.comp Primrec.snd))
              (Primrec.const []))).of_eq fun _ ↦ rfl
        have ht : Primrec fun q : ℕ × (A × ℕ) ↦
            [(fn_v0 q * constW a, constW a * fn_v0 q), (fn_v1 q, fn_v0 q)] :=
          Primrec.list_cons.comp
            (Primrec.pair (hfmMul.comp hv0 (Primrec.const (constW a)))
              (hfmMul.comp (Primrec.const (constW a)) hv0))
            (Primrec.list_cons.comp (Primrec.pair hv1 hv0) (Primrec.const []))
        have hf : Primrec fun q : ℕ × (A × ℕ) ↦
            [(fn_v0 q * (constW a * fn_cp q), (constW a * fn_cp q) * fn_v0 q),
             (fn_v1 q * constW a, constW a * fn_v1 q)] :=
          Primrec.list_cons.comp
            (Primrec.pair (hfmMul.comp hv0 (hfmMul.comp (Primrec.const (constW a)) hcp))
              (hfmMul.comp (hfmMul.comp (Primrec.const (constW a)) hcp) hv0))
            (Primrec.list_cons.comp
              (Primrec.pair (hfmMul.comp hv1 (Primrec.const (constW a)))
                (hfmMul.comp (Primrec.const (constW a)) hv1))
              (Primrec.const []))
        exact Primrec.ite hcond ht hf
      have hflat : Primrec fun v : ℕ ↦ Lidx.flatMap fun p ↦
          if p.1 = a then
            [(varW (v * K + 2 + 2 * p.2) * constW a, constW a * varW (v * K + 2 + 2 * p.2)),
             (varW (v * K + 2 + 2 * p.2 + 1), varW (v * K + 2 + 2 * p.2))]
          else
            [(varW (v * K + 2 + 2 * p.2) * (constW a * constW p.1),
              (constW a * constW p.1) * varW (v * K + 2 + 2 * p.2)),
             (varW (v * K + 2 + 2 * p.2 + 1) * constW a,
              constW a * varW (v * K + 2 + 2 * p.2 + 1))] :=
        Primrec.list_flatMap (Primrec.const Lidx) hstep
      have hvk1 : Primrec fun v : ℕ ↦ varW (v * K + 1) :=
        hvarW.comp (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.id (Primrec.const K)))
      exact Primrec.list_cons.comp
        (Primrec.pair (hfmMul.comp hvk1 (Primrec.const (constW a)))
          (hfmMul.comp (Primrec.const (constW a)) hvk1))
        (Primrec.list_cons.comp (Primrec.pair hvk1 (hfmProd.comp hmap)) hflat)
    have hvarCnts : Primrec varCnts := by
      have hstep : Primrec₂ fun (v : ℕ) (p : A × ℕ) ↦
          if p.1 = a then
            [(a, varW (v * K + 2 + 2 * p.2), varW (v * K))]
          else
            [(p.1, varW (v * K + 2 + 2 * p.2), varW (v * K)),
             (a, varW (v * K + 2 + 2 * p.2 + 1), varW (v * K + 2 + 2 * p.2))] := by
        refine Primrec₂.mk ?_
        have hcond : PrimrecPred fun q : ℕ × (A × ℕ) ↦ q.2.1 = a :=
          Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const a)
        let fn_vk : ℕ × (A × ℕ) → FreeMonoid (A ⊕ ℕ) := fun q ↦ varW (q.1 * K)
        let fn_v0 : ℕ × (A × ℕ) → FreeMonoid (A ⊕ ℕ) := fun q ↦ varW (q.1 * K + 2 + 2 * q.2.2)
        let fn_v1 : ℕ × (A × ℕ) → FreeMonoid (A ⊕ ℕ) := fun q ↦ varW (q.1 * K + 2 + 2 * q.2.2 + 1)
        have hvk : Primrec fn_vk :=
          hvarW.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const K))
        have hv0 : Primrec fn_v0 :=
          hvarW.comp (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const K))
              (Primrec.const 2))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
        have hv1 : Primrec fn_v1 :=
          hvarW.comp (Primrec.succ.comp (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const K))
              (Primrec.const 2))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))
        have ht : Primrec fun q : ℕ × (A × ℕ) ↦ [(a, fn_v0 q, fn_vk q)] :=
          Primrec.list_cons.comp (Primrec.pair (Primrec.const a) (Primrec.pair hv0 hvk))
            (Primrec.const [])
        have hf : Primrec fun q : ℕ × (A × ℕ) ↦
            [(q.2.1, fn_v0 q, fn_vk q), (a, fn_v1 q, fn_v0 q)] :=
          Primrec.list_cons.comp
            (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair hv0 hvk))
            (Primrec.list_cons.comp
              (Primrec.pair (Primrec.const a) (Primrec.pair hv1 hv0))
              (Primrec.const []))
        exact Primrec.ite hcond ht hf
      exact Primrec.list_flatMap (Primrec.const Lidx) hstep
    have hint_nonneg : PrimrecPred fun c : ℤ ↦ 0 ≤ c :=
      (Primrec.eq.comp (Computability.primrec_int_ofNat.comp Computability.primrec_int_natAbs)
        Primrec.id).of_eq fun c ↦
        ⟨fun h ↦ by
          have hc : ((c.natAbs : ℕ) : ℤ) = c := h
          rw [← hc]
          exact Int.natCast_nonneg _,
         fun hc ↦ Int.natAbs_of_nonneg hc⟩
    have hint_neg : PrimrecPred fun c : ℤ ↦ c < 0 :=
      hint_nonneg.not.of_eq fun _ ↦ not_le
    have hint_pos : PrimrecPred fun c : ℤ ↦ 0 < c :=
      (hint_nonneg.and (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ))).not).of_eq
        fun _ ↦ ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨le_of_lt h, ne_of_gt h⟩⟩
    have hposTerm : Primrec posTerm :=
      Primrec.ite (hint_pos.comp Primrec.fst)
        (primrec₂_fmPow.comp
          (hvarW.comp (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.const K))))
          (Computability.primrec_int_natAbs.comp Primrec.fst))
        (Primrec.const 1)
    have hnegTerm : Primrec negTerm :=
      Primrec.ite (hint_neg.comp Primrec.fst)
        (primrec₂_fmPow.comp
          (hvarW.comp (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.const K))))
          (Computability.primrec_int_natAbs.comp Primrec.fst))
        (Primrec.const 1)
    have hlenEq : Primrec lenEq := by
      have hrPos : Primrec fun q : LinearLengthConstraint ↦ if 0 ≤ q.2 then q.2.natAbs else 0 :=
        Primrec.ite (hint_nonneg.comp Primrec.snd)
          (Computability.primrec_int_natAbs.comp Primrec.snd) (Primrec.const 0)
      have hrNeg : Primrec fun q : LinearLengthConstraint ↦ if q.2 < 0 then q.2.natAbs else 0 :=
        Primrec.ite (hint_neg.comp Primrec.snd)
          (Computability.primrec_int_natAbs.comp Primrec.snd) (Primrec.const 0)
      exact Primrec.pair
        (hfmMul.comp (hfmProd.comp (Primrec.list_map Primrec.fst (hposTerm.comp Primrec.snd).to₂))
          (primrec₂_fmPow.comp (Primrec.const (constW a)) hrNeg))
        (hfmMul.comp (hfmProd.comp (Primrec.list_map Primrec.fst (hnegTerm.comp Primrec.snd).to₂))
          (primrec₂_fmPow.comp (Primrec.const (constW a)) hrPos))
    have hred : Primrec red := by
      have hB : Primrec (lenSysVarBound (A := A)) := primrec_lenSysVarBound
      have heq1 : Primrec fun sys :
          List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
          sys.1.map fun p ↦ (shiftScale p.1, shiftScale p.2) :=
        Primrec.list_map Primrec.fst
          (Primrec.pair (hshiftScale.comp (Primrec.fst.comp Primrec.snd))
            (hshiftScale.comp (Primrec.snd.comp Primrec.snd))).to₂
      have heq2 : Primrec fun sys :
          List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
          (List.range (lenSysVarBound sys)).flatMap varEqs :=
        Primrec.list_flatMap (Primrec.list_range.comp hB) (hvarEqs.comp Primrec.snd).to₂
      have heq3 : Primrec fun sys :
          List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
          sys.2.map lenEq :=
        Primrec.list_map Primrec.snd (hlenEq.comp Primrec.snd).to₂
      have hcnts : Primrec fun sys :
          List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
          (List.range (lenSysVarBound sys)).flatMap varCnts :=
        Primrec.list_flatMap (Primrec.list_range.comp hB) (hvarCnts.comp Primrec.snd).to₂
      exact Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp heq1 heq2) heq3)
        hcnts
    have hcount := computablePred_eqSystemSatisfiableCount_of_ab h
    refine ComputablePred.computable_of_manyOneReducible ⟨red, hred.to_comp, fun sys ↦ ?_⟩ hcount
    constructor
    · rintro ⟨σ₀, heqs, hlen⟩
      let σ : ℕ → FreeMonoid A := fun n ↦
        let v := n / K
        let r := n % K
        if r = 0 then σ₀ v
        else if r = 1 then (FreeMonoid.of a) ^ (σ₀ v).toList.length
        else
          let j := (r - 2) / 2
          match L[j]? with
          | none => 1
          | some s =>
            if (r - 2) % 2 = 0 then
              if s = a then (FreeMonoid.of a) ^ (letterCount a (σ₀ v))
              else (FreeMonoid.of a * FreeMonoid.of s) ^ (letterCount s (σ₀ v))
            else (FreeMonoid.of a) ^ (letterCount s (σ₀ v))
      have hKpos : 0 < K := by omega
      have hσ_v (v : ℕ) : σ (v * K) = σ₀ v := by
        have hr0 : (v * K) % K = 0 := Nat.mul_mod_left v K
        have hq : (v * K) / K = v := Nat.mul_div_cancel v hKpos
        simp [σ, hr0, hq]
      have hσ_w (v : ℕ) : σ (v * K + 1) = (FreeMonoid.of a) ^ (σ₀ v).toList.length := by
        have hKgt : 1 < K := by omega
        have hr : (v * K + 1) % K = 1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hKgt]
        have hq : (v * K + 1) / K = v := by
          rw [Nat.mul_comm v K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hKgt, add_zero]
        simp [σ, hr, hq]
      have hσ_uv (v : ℕ) {p : A × ℕ} (hp : p ∈ Lidx) (off : ℕ) (hoff : off ≤ 1) :
          σ (v * K + 2 + 2 * p.2 + off) =
            if off = 0 then
              if p.1 = a then (FreeMonoid.of a) ^ (letterCount a (σ₀ v))
              else (FreeMonoid.of a * FreeMonoid.of p.1) ^ (letterCount p.1 (σ₀ v))
            else (FreeMonoid.of a) ^ (letterCount p.1 (σ₀ v)) := by
        have hp_lt : p.2 < L.length := by
          have hz := List.mem_zipIdx hp
          omega
        have hp_get : L[p.2]? = some p.1 := by
          have hz := List.mem_zipIdx hp
          rw [List.getElem?_eq_getElem hp_lt]
          congr 1
          simpa using hz.2.2.symm
        have hrem_lt : 2 + 2 * p.2 + off < K := by dsimp [K, M]; omega
        have hadd : v * K + 2 + 2 * p.2 + off = v * K + (2 + 2 * p.2 + off) := by omega
        have hr : (v * K + 2 + 2 * p.2 + off) % K = 2 + 2 * p.2 + off := by
          rw [hadd, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt hrem_lt]
        have hq : (v * K + 2 + 2 * p.2 + off) / K = v := by
          rw [hadd, Nat.mul_comm v K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hrem_lt, add_zero]
        have hr0 : 2 + 2 * p.2 + off ≠ 0 := by omega
        have hr1 : 2 + 2 * p.2 + off ≠ 1 := by omega
        have hj : (2 + 2 * p.2 + off - 2) / 2 = p.2 := by omega
        have hmod : (2 + 2 * p.2 + off - 2) % 2 = off := by omega
        simp only [σ, hr, hq, hr0, hr1, ↓reduceIte, hj, hp_get, hmod]
      refine ⟨σ, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · rcases List.mem_append.mp hp with hp12 | hp3
        · rcases List.mem_append.mp hp12 with hp1 | hp2
          · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp1
            have hev : ∀ u, wordEval σ (shiftScale u) = wordEval σ₀ u := fun u ↦ by
              simp only [shiftScale, wordEval_map_sumMap]
              exact congrArg (fun f ↦ wordEval f u) (funext hσ_v)
            rw [hev, hev]
            exact heqs p₀ hp₀
          · obtain ⟨v, _, hpv⟩ := List.mem_flatMap.mp hp2
            dsimp only [varEqs] at hpv
            rcases List.mem_cons.mp hpv with rfl | hpv'
            · simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl, hσ_w]
              exact (mul_of_eq_of_mul_iff a _).mpr ⟨(σ₀ v).toList.length, rfl⟩
            · rcases List.mem_cons.mp hpv' with rfl | hpv''
              · simp only [varW, wordEval_of_inr, hσ_w, wordEval_listProd, List.map_map]
                have hmap : (Lidx.map (wordEval σ ∘ fun p ↦ varW (v * K + 2 + 2 * p.2 + 1))) =
                    L.map (fun s ↦ (FreeMonoid.of a) ^ (letterCount s (σ₀ v))) := by
                  have hL : Lidx.map Prod.fst = L := map_fst_zipIdx L 0
                  conv_rhs => rw [← hL, List.map_map]
                  refine List.map_congr_left fun p hpL ↦ ?_
                  simp only [Function.comp_def]
                  exact hσ_uv v hpL 1 (by omega)
                rw [hmap]
                have hpow_sum (l : List ℕ) : (l.map fun n ↦ (FreeMonoid.of a) ^ n).prod =
                    (FreeMonoid.of a) ^ l.sum := by
                  induction l with
                  | nil => simp
                  | cons hd tl ih => simp [ih, pow_add]
                have hmap2 : (L.map fun s ↦ (FreeMonoid.of a) ^ (letterCount s (σ₀ v))) =
                    (L.map fun s ↦ letterCount s (σ₀ v)).map (fun n ↦ (FreeMonoid.of a) ^ n) := by
                  simp [List.map_map]
                rw [hmap2, hpow_sum, ← length_eq_sum_letterCount L hnd hl (σ₀ v)]
              · obtain ⟨p₀, hp₀, hp₀_m⟩ := List.mem_flatMap.mp hpv''
                by_cases hpa : p₀.1 = a
                · simp only [hpa, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp₀_m
                  have h0 := hσ_uv v hp₀ 0 (by omega)
                  simp only [add_zero, hpa, ↓reduceIte] at h0
                  have h1 := hσ_uv v hp₀ 1 (by omega)
                  simp only [Nat.one_ne_zero, ↓reduceIte, hpa] at h1
                  rcases hp₀_m with rfl | rfl
                  · simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl, h0]
                    exact (mul_of_eq_of_mul_iff a _).mpr ⟨letterCount a (σ₀ v), rfl⟩
                  · simp only [varW, wordEval_of_inr, h1, h0]
                · simp only [hpa, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp₀_m
                  have h0 := hσ_uv v hp₀ 0 (by omega)
                  simp only [add_zero, hpa, ↓reduceIte] at h0
                  have h1 := hσ_uv v hp₀ 1 (by omega)
                  simp only [Nat.one_ne_zero, ↓reduceIte] at h1
                  rcases hp₀_m with rfl | rfl
                  · simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl, h0]
                    have hne_ap : a ≠ p₀.1 := Ne.symm hpa
                    have hcomm := (comm_of_pow_mul_of_ne hne_ap 1
                      ((FreeMonoid.of a * FreeMonoid.of p₀.1) ^ letterCount p₀.1 (σ₀ v))).mpr
                      ⟨letterCount p₀.1 (σ₀ v), by simp⟩
                    simpa using hcomm
                  · simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl, h1]
                    exact (mul_of_eq_of_mul_iff a _).mpr ⟨letterCount p₀.1 (σ₀ v), rfl⟩
        · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hp3
          have hqsat := hlen q₀ hq₀
          rw [LinearLengthConstraint.satisfies_def] at hqsat
          have hLHS_pow : wordEval σ ((q₀.1.map posTerm).prod *
              fmPow (constW a) (if q₀.2 < 0 then q₀.2.natAbs else 0)) =
              (FreeMonoid.of a) ^
                ((q₀.1.map fun p ↦
                    if 0 < p.1 then p.1.natAbs * (σ₀ p.2).toList.length else 0).sum
                  + (if q₀.2 < 0 then q₀.2.natAbs else 0)) := by
            have h1 : wordEval σ (q₀.1.map posTerm).prod = (FreeMonoid.of a) ^
                (q₀.1.map fun p ↦
                  if 0 < p.1 then p.1.natAbs * (σ₀ p.2).toList.length else 0).sum := by
              clear hqsat
              induction q₀.1 with
              | nil => simp
              | cons hd tl ih =>
                simp only [List.map_cons, List.prod_cons, List.sum_cons, wordEval_mul, ih]
                by_cases hgt : 0 < hd.1
                · simp only [posTerm, hgt, ↓reduceIte, fmPow_eq_pow, wordEval_pow, wordEval_of_inr,
                    varW, hσ_w, ← pow_mul, mul_comm (σ₀ hd.2).toList.length hd.1.natAbs, ← pow_add]
                · simp [posTerm, hgt]
            rw [wordEval_mul, h1, fmPow_eq_pow, wordEval_pow, wordEval_of_inl, ← pow_add]
          have hRHS_pow : wordEval σ ((q₀.1.map negTerm).prod *
              fmPow (constW a) (if 0 ≤ q₀.2 then q₀.2.natAbs else 0)) =
              (FreeMonoid.of a) ^
                ((q₀.1.map fun p ↦
                    if p.1 < 0 then p.1.natAbs * (σ₀ p.2).toList.length else 0).sum
                  + (if 0 ≤ q₀.2 then q₀.2.natAbs else 0)) := by
            have h1 : wordEval σ (q₀.1.map negTerm).prod = (FreeMonoid.of a) ^
                (q₀.1.map fun p ↦
                  if p.1 < 0 then p.1.natAbs * (σ₀ p.2).toList.length else 0).sum := by
              clear hqsat
              induction q₀.1 with
              | nil => simp
              | cons hd tl ih =>
                simp only [List.map_cons, List.prod_cons, List.sum_cons, wordEval_mul, ih]
                by_cases hlt : hd.1 < 0
                · simp only [negTerm, hlt, ↓reduceIte, fmPow_eq_pow, wordEval_pow, wordEval_of_inr,
                    varW, hσ_w, ← pow_mul, mul_comm (σ₀ hd.2).toList.length hd.1.natAbs, ← pow_add]
                · simp [negTerm, hlt]
            rw [wordEval_mul, h1, fmPow_eq_pow, wordEval_pow, wordEval_of_inl, ← pow_add]
          dsimp only [lenEq]
          rw [hLHS_pow, hRHS_pow]
          congr 1
          have hsum := sum_pos_sub_sum_neg_eq q₀.1 (fun v ↦ (σ₀ v).toList.length)
          rw [hqsat] at hsum
          rcases lt_trichotomy q₀.2 0 with hlt | hz | hgt
          · have hnot : ¬ (0 ≤ q₀.2) := by omega
            have habs : (q₀.2.natAbs : ℤ) = -q₀.2 := Int.ofNat_natAbs_of_nonpos hlt.le
            simp only [hlt, ↓reduceIte, hnot]; omega
          · simp only [hz, lt_irrefl, ↓reduceIte, le_refl, Int.natAbs_zero]; omega
          · have hnot : ¬ (q₀.2 < 0) := by omega
            have habs : (q₀.2.natAbs : ℤ) = q₀.2 := Int.natAbs_of_nonneg hgt.le
            simp only [hgt.le, ↓reduceIte, hnot]; omega
      · obtain ⟨v, _, hqv⟩ := List.mem_flatMap.mp hq
        obtain ⟨p₀, hp₀, hp₀_m⟩ := List.mem_flatMap.mp hqv
        have h0 := hσ_uv v hp₀ 0 (by omega)
        simp only [add_zero] at h0
        have h1 := hσ_uv v hp₀ 1 (by omega)
        simp only [Nat.one_ne_zero, ↓reduceIte] at h1
        by_cases hpa : p₀.1 = a
        · simp only [hpa, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp₀_m h0
          subst hp₀_m
          simp only [varW, wordEval_of_inr, h0, hσ_v, letterCount_pow, letterCount_of_self, mul_one]
        · simp only [hpa, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp₀_m h0
          rcases hp₀_m with rfl | rfl
          · simp only [varW, wordEval_of_inr, h0, hσ_v, letterCount_pow, letterCount_mul,
              letterCount_of_self, letterCount_of_ne (Ne.symm hpa), zero_add, mul_one]
          · simp only [varW, wordEval_of_inr, h1, h0, letterCount_pow,
              letterCount_mul, letterCount_of_self, letterCount_of_ne hpa, add_zero, mul_one]
    · rintro ⟨σ, heqs, hcnts⟩
      refine ⟨fun v ↦ σ (v * K), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · have hmem : (shiftScale p.1, shiftScale p.2) ∈ (red sys).1 :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        simpa [shiftScale, Function.comp_def] using heqs _ hmem
      · have hw_len (v : ℕ) (hv : v < lenSysVarBound sys) :
            σ (v * K + 1) = (FreeMonoid.of a) ^ (σ (v * K)).toList.length := by
          have hv_mem : v ∈ List.range (lenSysVarBound sys) := List.mem_range.mpr hv
          have hw_eq : (varW (v * K + 1),
              (Lidx.map fun p ↦ varW (v * K + 2 + 2 * p.2 + 1)).prod) ∈ (red sys).1 := by
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            exact List.mem_flatMap.mpr ⟨v, hv_mem, by simp [varEqs]⟩
          have hprod := heqs _ hw_eq
          simp only [varW, wordEval_of_inr, wordEval_listProd, List.map_map] at hprod
          have hstep_v (p : A × ℕ) (hpL : p ∈ Lidx) :
              σ (v * K + 2 + 2 * p.2 + 1) =
                (FreeMonoid.of a) ^ (letterCount p.1 (σ (v * K))) := by
            by_cases hpa : p.1 = a
            · have he1 : (varW (v * K + 2 + 2 * p.2) * constW a,
                  constW a * varW (v * K + 2 + 2 * p.2)) ∈ (red sys).1 := by
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                exact List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩))⟩
              have he2 : (varW (v * K + 2 + 2 * p.2 + 1),
                  varW (v * K + 2 + 2 * p.2)) ∈ (red sys).1 := by
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                exact List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩))⟩
              have hc : (a, varW (v * K + 2 + 2 * p.2), varW (v * K)) ∈ (red sys).2 :=
                List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩⟩
              have he1' := heqs _ he1
              simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl] at he1'
              obtain ⟨k, hk⟩ := (mul_of_eq_of_mul_iff a _).mp he1'
              have hc' := hcnts _ hc
              simp only [varW, wordEval_of_inr, hk, letterCount_pow, letterCount_of_self,
                mul_one] at hc'
              have he2' := heqs _ he2
              simp only [varW, wordEval_of_inr] at he2'
              rw [he2', hk, hc', hpa]
            · have he1 : (varW (v * K + 2 + 2 * p.2) * (constW a * constW p.1),
                  (constW a * constW p.1) * varW (v * K + 2 + 2 * p.2)) ∈ (red sys).1 := by
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                exact List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩))⟩
              have he2 : (varW (v * K + 2 + 2 * p.2 + 1) * constW a,
                  constW a * varW (v * K + 2 + 2 * p.2 + 1)) ∈ (red sys).1 := by
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                exact List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩))⟩
              have hc1 : (p.1, varW (v * K + 2 + 2 * p.2), varW (v * K)) ∈ (red sys).2 :=
                List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩⟩
              have hc2 : (a, varW (v * K + 2 + 2 * p.2 + 1),
                  varW (v * K + 2 + 2 * p.2)) ∈ (red sys).2 :=
                List.mem_flatMap.mpr ⟨v, hv_mem,
                  List.mem_flatMap.mpr ⟨p, hpL, by simp [hpa]⟩⟩
              have he1' := heqs _ he1
              simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl] at he1'
              obtain ⟨t, ht⟩ := (comm_of_pow_mul_of_ne (Ne.symm hpa) 1 _).mp (by simpa using he1')
              have hc1' := hcnts _ hc1
              simp only [varW, wordEval_of_inr, ht, letterCount_pow, letterCount_mul,
                letterCount_of_self, letterCount_of_ne (Ne.symm hpa), mul_zero, zero_add,
                mul_one] at hc1'
              have he2' := heqs _ he2
              simp only [varW, constW, wordEval_mul, wordEval_of_inr, wordEval_of_inl] at he2'
              obtain ⟨k, hk⟩ := (mul_of_eq_of_mul_iff a _).mp he2'
              have hc2' := hcnts _ hc2
              simp only [varW, wordEval_of_inr, hk, ht, letterCount_pow, letterCount_mul,
                letterCount_of_self, letterCount_of_ne hpa, add_zero, mul_one] at hc2'
              rw [hk, hc2', hc1']
          have hmap : (Lidx.map (fun p ↦ σ (v * K + 2 + 2 * p.2 + 1))) =
              L.map (fun s ↦ (FreeMonoid.of a) ^ (letterCount s (σ (v * K)))) := by
            have hL : Lidx.map Prod.fst = L := map_fst_zipIdx L 0
            conv_rhs => rw [← hL, List.map_map]
            exact List.map_congr_left fun p hpL ↦ hstep_v p hpL
          have hpow_sum (l : List ℕ) : (l.map fun n ↦ (FreeMonoid.of a) ^ n).prod =
              (FreeMonoid.of a) ^ l.sum := by
            induction l with
            | nil => simp
            | cons hd tl ih => simp [ih, pow_add]
          have hmap2 : (L.map fun s ↦ (FreeMonoid.of a) ^ (letterCount s (σ (v * K)))) =
              (L.map fun s ↦ letterCount s (σ (v * K))).map (fun n ↦ (FreeMonoid.of a) ^ n) := by
            simp [List.map_map]
          rw [hprod]
          change (Lidx.map (fun p ↦ σ (v * K + 2 + 2 * p.2 + 1))).prod = _
          rw [hmap, hmap2, hpow_sum, ← length_eq_sum_letterCount L hnd hl (σ (v * K))]
        have hlen_mem : lenEq q ∈ (red sys).1 :=
          List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
        have hlen_eq := congrArg (letterCount a) (heqs _ hlen_mem)
        have hLHS_cnt : letterCount a (wordEval σ (lenEq q).1) =
            (q.1.map fun p ↦ if 0 < p.1 then p.1.natAbs * (σ (p.2 * K)).toList.length else 0).sum
              + (if q.2 < 0 then q.2.natAbs else 0) := by
          dsimp only [lenEq]
          rw [wordEval_mul, letterCount_mul, fmPow_eq_pow, wordEval_pow, wordEval_of_inl,
            letterCount_pow, letterCount_of_self, mul_one, wordEval_listProd,
            letterCount_listProd_fm, List.map_map]
          congr 1
          have haux : ∀ l : List (ℤ × ℕ), (∀ p ∈ l, p.2 < lenSysVarBound sys) →
              ((l.map posTerm).map (letterCount a ∘ wordEval σ)).sum =
                (l.map fun p ↦
                  if 0 < p.1 then p.1.natAbs * (σ (p.2 * K)).toList.length else 0).sum := by
            intro l hl_sub
            induction l with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [ih (fun p hp ↦ hl_sub p (List.mem_cons_of_mem _ hp))]
              congr 1
              by_cases hgt : 0 < hd.1
              · simp only [Function.comp_apply, posTerm, hgt, ↓reduceIte, fmPow_eq_pow,
                  wordEval_pow, wordEval_of_inr, varW, hw_len hd.2 (hl_sub hd List.mem_cons_self),
                  letterCount_pow, letterCount_of_self, mul_one]
              · simp [posTerm, hgt]
          exact haux q.1 (fun p hp ↦ lt_lenSysVarBound_of_len hq hp)
        have hRHS_cnt : letterCount a (wordEval σ (lenEq q).2) =
            (q.1.map fun p ↦ if p.1 < 0 then p.1.natAbs * (σ (p.2 * K)).toList.length else 0).sum
              + (if 0 ≤ q.2 then q.2.natAbs else 0) := by
          dsimp only [lenEq]
          rw [wordEval_mul, letterCount_mul, fmPow_eq_pow, wordEval_pow, wordEval_of_inl,
            letterCount_pow, letterCount_of_self, mul_one, wordEval_listProd,
            letterCount_listProd_fm, List.map_map]
          congr 1
          have haux : ∀ l : List (ℤ × ℕ), (∀ p ∈ l, p.2 < lenSysVarBound sys) →
              ((l.map negTerm).map (letterCount a ∘ wordEval σ)).sum =
                (l.map fun p ↦
                  if p.1 < 0 then p.1.natAbs * (σ (p.2 * K)).toList.length else 0).sum := by
            intro l hl_sub
            induction l with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [ih (fun p hp ↦ hl_sub p (List.mem_cons_of_mem _ hp))]
              congr 1
              by_cases hlt : hd.1 < 0
              · simp only [Function.comp_apply, negTerm, hlt, ↓reduceIte, fmPow_eq_pow,
                  wordEval_pow, wordEval_of_inr, varW, hw_len hd.2 (hl_sub hd List.mem_cons_self),
                  letterCount_pow, letterCount_of_self, mul_one]
              · simp [negTerm, hlt]
          exact haux q.1 (fun p hp ↦ lt_lenSysVarBound_of_len hq hp)
        rw [hLHS_cnt, hRHS_cnt] at hlen_eq
        have hsum := sum_pos_sub_sum_neg_eq q.1 (fun v ↦ (σ (v * K)).toList.length)
        rw [LinearLengthConstraint.satisfies_def, ← hsum]
        rcases lt_trichotomy q.2 0 with hlt | hz | hgt
        · have hnot : ¬ (0 ≤ q.2) := by omega
          have habs : (q.2.natAbs : ℤ) = -q.2 := Int.ofNat_natAbs_of_nonpos hlt.le
          simp only [hlt, ↓reduceIte, hnot] at hlen_eq
          omega
        · simp only [hz, lt_irrefl, ↓reduceIte, le_refl, Int.natAbs_zero] at hlen_eq
          omega
        · have hnot : ¬ (q.2 < 0) := by omega
          have habs : (q.2.natAbs : ℤ) = q.2 := Int.natAbs_of_nonneg hgt.le
          simp only [hnot, ↓reduceIte, hgt.le] at hlen_eq
          omega
  · have : IsEmpty A := not_nonempty_iff.mp hne
    have hpred : ComputablePred fun sys :
        List (FreeMonoid (A ⊕ ℕ) × FreeMonoid (A ⊕ ℕ)) × List LinearLengthConstraint ↦
        ∀ q ∈ sys.2, q.2 = (0 : ℤ) :=
      ComputablePred.forall_mem_list Computable.snd
        ((Computable.snd.comp Computable.snd).computablePred_eq (Computable.const (0 : ℤ)))
    refine hpred.of_eq fun sys ↦ ?_
    have hfm_eq_one (w : FreeMonoid A) : w = 1 := by
      apply FreeMonoid.ext
      cases h : w.toList with
      | nil => rfl
      | cons x _ => exact False.elim (IsEmpty.false x)
    constructor
    · intro hq
      refine ⟨fun _ ↦ 1, fun p _ ↦ (hfm_eq_one _).trans (hfm_eq_one _).symm, fun q hqm ↦ ?_⟩
      simp [LinearLengthConstraint.satisfies_def, hq q hqm]
    · rintro ⟨σ, _, hlen⟩ q hqm
      have hs := hlen q hqm
      rw [LinearLengthConstraint.satisfies_def] at hs
      have h0 : (q.1.map fun p ↦ p.1 * ((σ p.2).toList.length : ℤ)).sum = 0 := by
        refine List.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
        rw [hfm_eq_one (σ p.2)]
        simp
      exact hs.symm.trans h0

end LinearLengthConstraints

end Papers.arxiv_2204_13946.FreeMonoids

end
