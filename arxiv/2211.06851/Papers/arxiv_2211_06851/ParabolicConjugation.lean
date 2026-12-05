module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_06851.StandardRichardson

/-!
# Constructive Parabolic Conjugation to the Standard Richardson Element

Constructs an explicit block-upper-triangular invertible matrix $G \in P$ conjugating the
standard Richardson element `stdRichardson c ℂ` to the canonical slice element
`zOne c = e + ι(1)` by column-by-column induction on the completed composition tableau
$\mathscr{T}(\infty)$.

## Main declarations

- `zOne`, `zOne_def`.
- `exists_blockTriangular_conj_stdRichardson_eq_zOne`.

## Source correspondence (`main.tex`)

- §5.9 (L1009–1018): conjugacy of the canonical slice point $e + \iota(1)$ to a Richardson element
  under the parabolic subgroup $P$.
-/

public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear
  (NilradicalIdx nilradicalToMatrix nilradicalToMatrix_apply)

/-! ### Constructive Parabolic Conjugation to the Standard Richardson Element -/

section ParabolicConjugation

variable {n : ℕ}

/-- The canonical slice element $e + \iota(1) \in \mathfrak{m}$ represented as a matrix. -/
noncomputable def zOne (c : Composition n) : Matrix (Fin n) (Fin n) ℂ :=
  nilradicalToMatrix c ℂ (eCoord c ℂ + starIncl c ℂ (fun _ ↦ 1))

/-- Defining formula for `zOne c`. -/
lemma zOne_def (c : Composition n) :
    zOne c = nilradicalToMatrix c ℂ (eCoord c ℂ + starIncl c ℂ (fun _ ↦ 1)) := by
  rfl

private def optVec : Option (Fin n) → (Fin n → ℂ)
  | some x => Pi.single x 1
  | none => 0

@[simp] private lemma optVec_none : optVec (n := n) none = 0 := rfl
@[simp] private lemma optVec_some (x : Fin n) : optVec (some x) = Pi.single x 1 := rfl

private lemma mulVec_single_one (A : Matrix (Fin n) (Fin n) ℂ) (x a : Fin n) :
    A.mulVec (Pi.single x 1) a = A a x := by
  simp [Matrix.mulVec_single]

private lemma stdRichardson_mulVec_single (c : Composition n) (x : Fin n) :
    (stdRichardson c ℂ).mulVec (Pi.single x 1) = optVec (prevBox? c x) := by
  ext a; simp only [mulVec_single_one, stdRichardson_apply, nextBox?_eq_some_iff_prevBox?]
  cases prevBox? c x <;> simp [Pi.single_apply, eq_comm]

private lemma zOne_entry (c : Composition n) (a b : Fin n) :
    zOne c a b = (if oneLine c a b then (1 : ℂ) else 0) + (if starLine c a b then 1 else 0) := by
  dsimp only [zOne]; rw [nilradicalToMatrix_apply]
  by_cases hlt : c.index a < c.index b
  · simp only [hlt, ↓reduceDIte, Pi.add_apply, eCoord_apply, starIncl_apply]; congr 1
    by_cases hs : starLine c a b
    · rcases (starLine_iff c a b).mp hs with ⟨s, rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn, Finset.sum_eq_single s]
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd (Subtype.ext rfl) hn
      · intro s' _ hne; split_ifs with heq
        · exact absurd (starTarget_injective c (congrArg (fun p : NilradicalIdx c ↦ p.1.2) heq)) hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      refine Finset.sum_eq_zero fun s _ ↦ by
        split_ifs with heq
        · exact absurd ⟨s, congrArg (fun p : NilradicalIdx c ↦ p.1.1) heq,
            congrArg (fun p : NilradicalIdx c ↦ p.1.2) heq⟩ hs
        · rfl
  · simp only [hlt, ↓reduceDIte]
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd (oneLine_index_lt h1) hlt,
      ite_eq_right_iff.mpr fun hs ↦ absurd (starLine_index_lt hs) hlt, add_zero]

private lemma zOne_mulVec_single_zero (c : Composition n) {b : Fin n} (hb : (colOf c b).val = 0) :
    (zOne c).mulVec (Pi.single b 1) = 0 := by
  ext a; rw [mulVec_single_one, zOne_entry, Pi.zero_apply]
  have h1 : ¬ oneLine c a b := fun h ↦ by
    have : (colOf c a).val < (colOf c b).val := oneLine_col_lt h; omega
  have h2 : ¬ starLine c a b := fun h ↦ by
    have : (colOf c a).val < (colOf c b).val := starLine_col_lt h; omega
  simp only [h1, h2, ↓reduceIte, add_zero]

private lemma zOne_mulVec_single_succ (c : Composition n) {k : ℕ} (hk : k + 1 < c.length)
    (r : Fin (c.blocksFun ⟨k + 1, hk⟩)) :
    let j : Fin c.length := ⟨k + 1, hk⟩
    let j_prev : Fin c.length := ⟨k, Nat.lt_of_succ_lt hk⟩
    (zOne c).mulVec (Pi.single (c.embedding j r) 1) =
      optVec (compTableauInf c j_prev r.val) +
        if r.val + 1 = c.blocksFun j ∧ HasLeftNeighbour c j then
          optVec (compTableauInf c j_prev (r.val + 1)) else 0 := by
  intro j j_prev; let b := c.embedding j r
  have hcolb : colOf c b = j := colOf_embedding c j r
  have hrowb : rowOf c b = r.val := rowOf_embedding c j r
  have hprev_eq : (⟨(colOf c b).val - 1, by rw [hcolb]; dsimp [j]; omega⟩ : Fin c.length) =
      j_prev := Fin.ext (by change (colOf c b).val - 1 = k; rw [hcolb]; rfl)
  have hopt : ∀ (o : Option (Fin n)) (a : Fin n),
      optVec o a = if o = some a then (1 : ℂ) else 0 := fun o a ↦ by
    cases o <;> simp [Pi.single_apply, eq_comm]
  ext a; rw [mulVec_single_one, zOne_entry, Pi.add_apply]
  by_cases hcase : r.val + 1 = c.blocksFun j ∧ HasLeftNeighbour c j
  · obtain ⟨hr_top, hln⟩ := hcase; let s : StarIdx c := ⟨j, hln⟩
    have hb_eq : b = starTarget c s := by
      dsimp only [b]; rw [starTarget_def]; congr 1; exact Fin.ext (by dsimp [s]; omega)
    have hprev_s : compTableauInf c j_prev r.val = some (starSource c s) := by
      have h := compTableauInf_prev_starSource c s
      have hreq : c.blocksFun s.1 - 1 = r.val := by dsimp [s]; omega
      rwa [hreq] at h
    have hsucc_s : compTableauInf c j (r.val + 1) = some (starSource c s) := by
      rw [hr_top]; exact compTableauInf_self_starSource c s
    have hstar : starLine c a b ↔ compTableauInf c j_prev r.val = some a := by
      rw [starLine_iff]; constructor
      · rintro ⟨s', rfl, ht⟩; rw [starTarget_injective c (ht.trans hb_eq)]; exact hprev_s
      · intro htab; rw [hprev_s] at htab; exact ⟨s, Option.some.inj htab, hb_eq.symm⟩
    have hone : oneLine c a b ↔ compTableauInf c j_prev (r.val + 1) = some a := by
      rw [oneLine_to_iff_cases]; constructor
      · rintro ⟨_, hdisj⟩; rw [hprev_eq, hrowb, hcolb] at hdisj
        rcases hdisj with ⟨h1, h2⟩ | ⟨_, _, _, h3⟩
        · rw [hprev_s] at h1; exact absurd (Option.some.inj h1 ▸ hsucc_s) h2
        · exact h3
      · intro htab; refine ⟨by rw [hcolb]; dsimp [j]; omega, ?_⟩
        rw [hprev_eq, hrowb, hcolb]; exact Or.inr ⟨starSource c s, hprev_s, hsucc_s, htab⟩
    have hcond : (if r.val + 1 = c.blocksFun j ∧ HasLeftNeighbour c j then
        optVec (compTableauInf c j_prev (r.val + 1)) else 0) a =
        optVec (compTableauInf c j_prev (r.val + 1)) a := by
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hr_top, hln⟩ hn]
    rw [hcond, hopt, hopt, add_comm]
    change (if starLine c a b then (1 : ℂ) else 0) + (if oneLine c a b then 1 else 0) = _
    simp only [hstar, hone]
  · simp only [hcase, ↓reduceIte, Pi.zero_apply, add_zero, hopt]
    have hnostar : ¬ starLine c a b := by
      rintro ⟨s, _, ht⟩
      have hcs : s.1 = j := by rw [← colOf_starTarget c s, ht, hcolb]
      have hrs : c.blocksFun s.1 - 1 = r.val := by rw [← rowOf_starTarget c s, ht, hrowb]
      have := c.one_le_blocksFun j; exact hcase ⟨by rw [hcs] at hrs; omega, hcs ▸ s.2⟩
    have hnot_succ : ∀ t, compTableauInf c j_prev r.val = some t →
        compTableauInf c j (r.val + 1) ≠ some t := fun t ht hs2 ↦ by
      rw [compTableauInf_succ_col] at hs2; split_ifs at hs2 with hlt heq hln
      · rw [boxAt_eq_some_iff] at hs2
        have h1 : (colOf c t).val = k + 1 := congrArg Fin.val hs2.1
        have h2 : (colOf c t).val ≤ k := (compTableauInf_mem_implies_colOf_le c ht).1; omega
      · exact hcase ⟨heq, hln⟩
      · have := compTableauInf_col_injective c j_prev hs2 ht; omega
      · have := compTableauInf_col_injective c j_prev hs2 ht; omega
    have hone : oneLine c a b ↔ compTableauInf c j_prev r.val = some a := by
      rw [oneLine_to_iff_cases]; constructor
      · rintro ⟨_, hdisj⟩; rw [hprev_eq, hrowb, hcolb] at hdisj
        rcases hdisj with ⟨h1, _⟩ | ⟨s, hs1, hs2, _⟩
        · exact h1
        · exact absurd hs2 (hnot_succ s hs1)
      · intro htab; refine ⟨by rw [hcolb]; dsimp [j]; omega, Or.inl ?_⟩
        rw [hprev_eq, hrowb, hcolb]; exact ⟨htab, hnot_succ a htab⟩
    rw [ite_eq_right_iff.mpr (fun hs ↦ absurd hs hnostar), add_zero]
    exact if_congr hone rfl rfl

private def colsBelow (c : Composition n) (m r : ℕ) : Finset (Fin c.length) :=
  Finset.univ.filter fun j : Fin c.length ↦ j.val < m ∧ r < c.blocksFun j

private noncomputable def lastBox? (c : Composition n) (m r : ℕ) : Option (Fin n) :=
  if h : (colsBelow c m r).Nonempty then
    some (c.embedding ((colsBelow c m r).max' h)
      ⟨r, (Finset.mem_filter.mp (Finset.max'_mem _ h)).2.2⟩)
  else none

private lemma lastBox?_eq_some_iff (c : Composition n) (m r : ℕ) (b : Fin n) :
    lastBox? c m r = some b ↔
      (colOf c b).val < m ∧ rowOf c b = r ∧
      ∀ j : Fin c.length, colOf c b < j → j.val < m → c.blocksFun j ≤ r := by
  constructor
  · intro h; dsimp only [lastBox?] at h; split_ifs at h with hne
    cases Option.some.inj h
    have hm := (Finset.mem_filter.mp (Finset.max'_mem (colsBelow c m r) hne)).2
    refine ⟨by rw [colOf_embedding]; exact hm.1, by rw [rowOf_embedding], fun j hj₁ hj₂ ↦
      by_contra fun hlt ↦ absurd (Finset.le_max' (colsBelow c m r) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂, not_le.mp hlt⟩))
        (not_le.mpr (by rwa [colOf_embedding] at hj₁))⟩
  · rintro ⟨hcm, hrow, hmax⟩
    have hmem : colOf c b ∈ colsBelow c m r := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hcm, hrow ▸ rowOf_lt_blocksFun c b⟩
    have hne : (colsBelow c m r).Nonempty := ⟨colOf c b, hmem⟩
    have hmx : (colsBelow c m r).max' hne = colOf c b := le_antisymm
      (by_contra fun hlt ↦ let hm := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2;
        absurd (hmax _ (not_le.mp hlt) hm.1) (not_le.mpr hm.2))
      (Finset.le_max' (colsBelow c m r) _ hmem)
    dsimp only [lastBox?]; rw [dite_eq_left hne]; congr 1
    exact eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, hmx])
      (by rw [rowOf_embedding]; exact hrow.symm)

private lemma lastBox?_isSome_iff (c : Composition n) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (lastBox? c m r).isSome ↔ r < prefixMaxHeight c (m - 1) := by
  have h1 : (lastBox? c m r).isSome ↔ (colsBelow c m r).Nonempty := by
    dsimp only [lastBox?]; split_ifs with h <;> simp [h]
  rw [h1]; constructor
  · rintro ⟨j, hj⟩; have hjm := (Finset.mem_filter.mp hj).2
    exact lt_of_lt_of_le hjm.2 (blocksFun_le_prefixMaxHeight c (by omega))
  · intro hr; by_contra hemp
    have hle : prefixMaxHeight c (m - 1) ≤ r := by
      rw [prefixMaxHeight_def]; refine Finset.sup_le fun j hj ↦ by_contra fun hlt ↦ hemp
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : j.val ≤ m - 1 := (Finset.mem_filter.mp hj).2; omega, not_le.mp hlt⟩⟩
    omega

private lemma prevBox?_embedding_eq_lastBox? (c : Composition n) (j : Fin c.length)
    (r : Fin (c.blocksFun j)) : prevBox? c (c.embedding j r) = lastBox? c j.val r.val := by
  cases h : lastBox? c j.val r.val with
  | none =>
    cases hp : prevBox? c (c.embedding j r) with
    | none => rfl
    | some y =>
      obtain ⟨⟨hrow, ⟨hlt, hmid⟩ | ⟨hlt', _⟩⟩, hlt2⟩ := (prevBox?_eq_some_iff c _ y).mp hp
      · rw [colOf_embedding] at hlt; rw [rowOf_embedding] at hrow
        have hlb : lastBox? c j.val r.val = some y := (lastBox?_eq_some_iff c j.val r.val y).mpr
          ⟨hlt, hrow, fun k hk1 hk2 ↦ by
            have := hmid k hk1 (by rw [colOf_embedding]; exact hk2); omega⟩
        rw [h] at hlb; cases hlb
      · exact absurd (lt_trans hlt' hlt2) (lt_irrefl _)
  | some y =>
    obtain ⟨hcy, hry, hmax⟩ := (lastBox?_eq_some_iff c j.val r.val y).mp h
    exact (prevBox?_eq_some_iff c _ y).mpr
      ⟨⟨hry.trans (rowOf_embedding c j r).symm, Or.inl ⟨by rw [colOf_embedding]; exact hcy,
        fun k hk1 hk2 ↦ by rw [colOf_embedding] at hk2; rw [hry]; exact hmax k hk1 hk2⟩⟩,
       by rw [colOf_embedding]; exact hcy⟩

private lemma lastBox?_succ_of_lt (c : Composition n) {m : ℕ} (hm : m < c.length) {r : ℕ}
    (hr : r < c.blocksFun ⟨m, hm⟩) :
    lastBox? c (m + 1) r = some (c.embedding ⟨m, hm⟩ ⟨r, hr⟩) := by
  rw [lastBox?_eq_some_iff]
  refine ⟨by rw [colOf_embedding]; dsimp; omega, by rw [rowOf_embedding], fun j hj1 hj2 ↦ ?_⟩
  rw [colOf_embedding] at hj1; have : m < j.val := hj1; omega

private lemma lastBox?_succ_of_ge (c : Composition n) {m : ℕ} (hm : m < c.length) {r : ℕ}
    (hr : c.blocksFun ⟨m, hm⟩ ≤ r) : lastBox? c (m + 1) r = lastBox? c m r := by
  have hcol : colsBelow c (m + 1) r = colsBelow c m r := by
    ext j; simp only [colsBelow, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hjm, hjr⟩ ↦ ⟨by_contra fun hge ↦ ?_, hjr⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    have hjeq : j = ⟨m, hm⟩ := Fin.ext (by dsimp; omega); rw [hjeq] at hjr; omega
  by_cases h1 : (colsBelow c (m + 1) r).Nonempty
  · have h2 : (colsBelow c m r).Nonempty := hcol ▸ h1
    dsimp only [lastBox?]
    rw [dite_eq_left h1, dite_eq_left h2]; congr 1
    exact eq_of_colOf_eq_of_rowOf_eq c (by simp only [colOf_embedding, hcol])
      (by simp only [rowOf_embedding])
  · have h2 : ¬ (colsBelow c m r).Nonempty := hcol ▸ h1
    dsimp only [lastBox?]
    rw [dite_eq_right h1, dite_eq_right h2]

private def rightCount (c : Composition n) (m : ℕ) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin c.length ↦
    colOf c x < j ∧ j.val < m ∧ rowOf c x < c.blocksFun j).card

private lemma rightCount_eq_zero_iff (c : Composition n) (m : ℕ) {x : Fin n}
    (hx : (colOf c x).val < m) :
    rightCount c m x = 0 ↔ lastBox? c m (rowOf c x) = some x := by
  rw [rightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, lastBox?_eq_some_iff]
  simp only [Finset.mem_univ, true_implies, not_and, not_lt, hx, true_and]

private lemma rightCount_lt_card_colsBelow (c : Composition n) (m : ℕ) {x : Fin n}
    (hx : (colOf c x).val < m) : rightCount c m x < (colsBelow c m (rowOf c x)).card :=
  Finset.card_lt_card ⟨fun _ hj ↦ let h := (Finset.mem_filter.mp hj).2;
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2⟩,
    fun hsub ↦ lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hx, rowOf_lt_blocksFun c x⟩))).2.1⟩

private lemma rightCount_prevBox (c : Composition n) (m : ℕ) {x x' : Fin n}
    (hx : (colOf c x).val < m) (hpr : prevBox? c x = some x') :
    rightCount c m x' = rightCount c m x + 1 := by
  obtain ⟨⟨hrow, ⟨hlt, hmid⟩ | ⟨hlt', _⟩⟩, hlt2⟩ := (prevBox?_eq_some_iff c x x').mp hpr
  · rw [rightCount, rightCount]
    have hins : (Finset.univ.filter fun j : Fin c.length ↦
        colOf c x' < j ∧ j.val < m ∧ rowOf c x' < c.blocksFun j) =
      insert (colOf c x) (Finset.univ.filter fun j : Fin c.length ↦
        colOf c x < j ∧ j.val < m ∧ rowOf c x < c.blocksFun j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hrow]
      constructor
      · rintro ⟨hj1, hj2, hj3⟩; rcases lt_trichotomy j (colOf c x) with h1 | rfl | h2
        · exact absurd (hmid j hj1 h1) (not_le.mpr (by omega))
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, hj2, hj3⟩
      · rintro (rfl | ⟨hj1, hj2, hj3⟩)
        · exact ⟨hlt, hx, rowOf_lt_blocksFun c x⟩
        · exact ⟨lt_trans hlt hj1, hj2, hj3⟩
    rw [hins, Finset.card_insert_of_notMem]; simp
  · exact absurd (lt_trans hlt' hlt2) (lt_irrefl _)

private lemma shiftPair_col_le (c : Composition n) (m : ℕ) {r r' : ℕ} (hrr' : r < r')
    {x' x : Fin n} (hx' : (colOf c x').val < m) (hr' : rowOf c x' = r') (hr : rowOf c x = r)
    (hrc : rightCount c m x' = rightCount c m x) : colOf c x' ≤ colOf c x := by
  by_contra hlt; have hgt : colOf c x < colOf c x' := not_le.mp hlt
  have hcard : rightCount c m x' < rightCount c m x := Finset.card_lt_card
    ⟨fun j hj ↦ let h := (Finset.mem_filter.mp hj).2;
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hgt h.1, h.2.1, by omega⟩,
     fun hsub ↦ lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hgt, hx', lt_trans (hr ▸ hr' ▸ hrr') (rowOf_lt_blocksFun c x')⟩))).2.1⟩
  omega

private abbrev shiftPair (c : Composition n) (m r r' : ℕ) (x' x : Fin n) : Prop :=
  (colOf c x').val < m ∧ (colOf c x).val < m ∧ rowOf c x' = r' ∧ rowOf c x = r ∧
  rightCount c m x' = rightCount c m x

private noncomputable def rowShiftMat (c : Composition n) (m r r' : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun x' x ↦ if shiftPair c m r r' x' x then 1 else 0

private lemma rowShiftMat_mul_self (c : Composition n) (m : ℕ) {r r' : ℕ} (hrr' : r < r') :
    rowShiftMat c m r r' * rowShiftMat c m r r' = 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ by
    dsimp only [rowShiftMat, Matrix.of_apply]; split_ifs with h1 h2
    · exfalso; have := h1.2.2.2.1; have := h2.2.2.1; omega
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

private noncomputable def rowShiftGL (c : Composition n) (m : ℕ) {r r' : ℕ} (hrr' : r < r')
    (α : ℂ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ⟨1 + α • rowShiftMat c m r r', 1 - α • rowShiftMat c m r r', by
      rw [mul_sub, add_mul, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, one_mul, rowShiftMat_mul_self c m hrr', smul_zero, smul_zero]; abel,
    by
      rw [mul_add, sub_mul, sub_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, one_mul, rowShiftMat_mul_self c m hrr', smul_zero, smul_zero]; abel⟩

private lemma rowShiftGL_blockTriangular (c : Composition n) (m : ℕ) {r r' : ℕ} (hrr' : r < r')
    (α : ℂ) : (rowShiftGL c m hrr' α).val.BlockTriangular c.index := by
  intro a b hab; change (1 + α • rowShiftMat c m r r') a b = 0
  have hne : a ≠ b := fun h ↦ absurd (h ▸ hab) (lt_irrefl _)
  simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add, Matrix.smul_apply,
    smul_eq_mul, rowShiftMat, Matrix.of_apply]
  split_ifs with hsp
  · exact absurd (shiftPair_col_le c m hrr' hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2)
      (not_le.mpr hab)
  · exact mul_zero _

private lemma rowShiftGL_eq_one_of_ge (c : Composition n) (m : ℕ) {r r' : ℕ} (hrr' : r < r')
    (α : ℂ) {a b : Fin n} (hb : m ≤ (colOf c b).val) :
    (rowShiftGL c m hrr' α).val a b = if a = b then 1 else 0 := by
  change (1 + α • rowShiftMat c m r r') a b = _
  have hnot : ¬ shiftPair c m r r' a b := fun h ↦ absurd h.2.1 (not_lt.mpr hb)
  simp [rowShiftMat, Matrix.one_apply, hnot]

private lemma rowShiftMat_comm_stdRichardson (c : Composition n) (m : ℕ) {r r' : ℕ} (hrr' : r < r')
    (a b : Fin n) (hb : (colOf c b).val < m) :
    (stdRichardson c ℂ * rowShiftMat c m r r') a b =
      (rowShiftMat c m r r' * stdRichardson c ℂ) a b := by
  rw [stdRichardson_mul_apply, mul_stdRichardson_apply]
  have hL : (match nextBox? c a with | some a' => rowShiftMat c m r r' a' b | none => 0) =
      if (colOf c a).val < m ∧ rowOf c a = r' ∧ rowOf c b = r ∧
          rightCount c m a = rightCount c m b + 1 then (1 : ℂ) else 0 := by
    cases hnx : nextBox? c a with
    | none =>
      symm; split_ifs with hc
      · exfalso; obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < rightCount c m a by omega)
        have hj' := (Finset.mem_filter.mp hj).2
        exact absurd hj'.2.2 (not_lt.mpr ((nextBox?_eq_none_iff c a).mp hnx j hj'.1))
      · rfl
    | some a' =>
      obtain ⟨hadj, hlt⟩ := (nextBox?_eq_some_iff c a a').mp hnx
      have hpr := (nextBox?_eq_some_iff_prevBox? c a a').mp hnx
      dsimp only [rowShiftMat, Matrix.of_apply]; refine if_congr ⟨fun hsp ↦ ?_, fun hc ↦ ?_⟩ rfl rfl
      · exact ⟨lt_trans hlt hsp.1, hadj.1.trans hsp.2.2.1, hsp.2.2.2.1,
          by rw [rightCount_prevBox c m hsp.1 hpr, hsp.2.2.2.2]⟩
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < rightCount c m a by omega)
        have hj' := (Finset.mem_filter.mp hj).2
        have ha'_lt : (colOf c a').val < m := by
          rcases hadj.2 with ⟨_, hmid⟩ | ⟨hgt, _⟩
          · exact by_contra fun hge ↦ absurd
              (hmid j hj'.1 (show j < colOf c a' by change j.val < (colOf c a').val; omega))
              (not_le.mpr hj'.2.2)
          · exact absurd (lt_trans hgt hlt) (lt_irrefl _)
        have hrc := rightCount_prevBox c m ha'_lt hpr
        exact ⟨ha'_lt, hb, hadj.1.symm.trans hc.2.1, hc.2.2.1, by omega⟩
  have hR : (match prevBox? c b with | some b' => rowShiftMat c m r r' a b' | none => 0) =
      if (colOf c a).val < m ∧ rowOf c a = r' ∧ rowOf c b = r ∧
          rightCount c m a = rightCount c m b + 1 then (1 : ℂ) else 0 := by
    cases hpr : prevBox? c b with
    | none =>
      symm; split_ifs with hc
      · exfalso
        have hrc_b : rightCount c m b + 1 = (colsBelow c m r).card := by
          rw [rightCount, colsBelow]
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin c.length ↦
              colOf c b < j ∧ j.val < m ∧ rowOf c b < c.blocksFun j) {colOf c b} := by simp
          have hunion : (Finset.univ.filter fun j : Fin c.length ↦
              colOf c b < j ∧ j.val < m ∧ rowOf c b < c.blocksFun j) ∪ {colOf c b} =
              Finset.univ.filter fun j : Fin c.length ↦ j.val < m ∧ r < c.blocksFun j := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hc.2.2.1]
            refine ⟨fun h ↦ h.elim (fun h' ↦ ⟨h'.2.1, h'.2.2⟩)
              (fun heq ↦ heq ▸ ⟨hb, hc.2.2.1 ▸ rowOf_lt_blocksFun c b⟩), fun ⟨h2, h3⟩ ↦ ?_⟩
            rcases lt_trichotomy j (colOf c b) with h1 | rfl | h1
            · exfalso
              exact absurd (hc.2.2.1.symm ▸ h3)
                (not_lt.mpr ((prevBox?_eq_none_iff c b).mp hpr j h1))
            · exact Or.inr rfl
            · exact Or.inl ⟨h1, h2, h3⟩
          rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        have hle_card : (colsBelow c m r').card ≤ (colsBelow c m r).card :=
          Finset.card_le_card fun j hj ↦ let h := (Finset.mem_filter.mp hj).2;
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, lt_trans hrr' h.2⟩
        have hlt_a := hc.2.1 ▸ rightCount_lt_card_colsBelow c m hc.1; omega
      · rfl
    | some b' =>
      obtain ⟨hadj, hlt⟩ := (prevBox?_eq_some_iff c b b').mp hpr
      have hrc := rightCount_prevBox c m hb hpr
      dsimp only [rowShiftMat, Matrix.of_apply]; refine if_congr ⟨fun hsp ↦ ?_, fun hc ↦ ?_⟩ rfl rfl
      · exact ⟨hsp.1, hsp.2.2.1, hadj.1.symm.trans hsp.2.2.2.1, by rw [hsp.2.2.2.2, hrc]⟩
      · exact ⟨hc.1, lt_trans hlt hb, hc.2.1, hadj.1.trans hc.2.2.1, by rw [hrc, hc.2.2.2]⟩
  exact hL.trans hR.symm

private lemma rowShiftGL_comm_stdRichardson_mulVec (c : Composition n) (m : ℕ) {r r' : ℕ}
    (hrr' : r < r') (α : ℂ) {b : Fin n} (hb : (colOf c b).val < m) :
    (stdRichardson c ℂ).mulVec ((rowShiftGL c m hrr' α).val.mulVec (Pi.single b 1)) =
      (rowShiftGL c m hrr' α).val.mulVec ((stdRichardson c ℂ).mulVec (Pi.single b 1)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; ext a
  rw [mulVec_single_one, mulVec_single_one]
  change (stdRichardson c ℂ * (1 + α • rowShiftMat c m r r')) a b =
    ((1 + α • rowShiftMat c m r r') * stdRichardson c ℂ) a b
  rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    rowShiftMat_comm_stdRichardson c m hrr' a b hb]

private lemma rowShiftGL_inv_mulVec_lastBox_ne (c : Composition n) (m : ℕ) {r r' : ℕ}
    (hrr' : r < r') (α : ℂ) (w : Fin n → ℂ) {s : ℕ} (hs : s ≠ r') {b_s : Fin n}
    (hb : lastBox? c m s = some b_s) :
    ((rowShiftGL c m hrr' α)⁻¹.val.mulVec w) b_s = w b_s := by
  have hrow := ((lastBox?_eq_some_iff c m s b_s).mp hb).2.1
  change ((1 - α • rowShiftMat c m r r').mulVec w) b_s = w b_s
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have hz : ∑ x : Fin n, rowShiftMat c m r r' b_s x * w x = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      dsimp only [rowShiftMat, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hrow.symm.trans h.2.2.1) hs, zero_mul]
  rw [hz, mul_zero, sub_zero]

private lemma rowShiftGL_inv_mulVec_lastBox_eq (c : Composition n) (m : ℕ) {r r' : ℕ}
    (hrr' : r < r') (α : ℂ) (w : Fin n → ℂ) {b_r b_r' : Fin n}
    (hbr : lastBox? c m r = some b_r) (hbr' : lastBox? c m r' = some b_r') :
    ((rowShiftGL c m hrr' α)⁻¹.val.mulVec w) b_r' = w b_r' - α * w b_r := by
  have hbr_p := (lastBox?_eq_some_iff c m r b_r).mp hbr
  have hbr'_p := (lastBox?_eq_some_iff c m r' b_r').mp hbr'
  have hrc_r : rightCount c m b_r = 0 :=
    (rightCount_eq_zero_iff c m hbr_p.1).mpr (hbr_p.2.1.symm ▸ hbr)
  have hrc_r' : rightCount c m b_r' = 0 :=
    (rightCount_eq_zero_iff c m hbr'_p.1).mpr (hbr'_p.2.1.symm ▸ hbr')
  change ((1 - α • rowShiftMat c m r r').mulVec w) b_r' = w b_r' - α * w b_r
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]; congr 2
  rw [Finset.sum_eq_single b_r]
  · dsimp only [rowShiftMat, Matrix.of_apply]
    have hsp : shiftPair c m r r' b_r' b_r :=
      ⟨hbr'_p.1, hbr_p.1, hbr'_p.2.1, hbr_p.2.1, hrc_r'.trans hrc_r.symm⟩
    simp [hsp]
  · intro x _ hne; dsimp only [rowShiftMat, Matrix.of_apply]; split_ifs with hsp
    · exfalso
      have hlbx := (rightCount_eq_zero_iff c m hsp.2.1).mp (hsp.2.2.2.2.symm.trans hrc_r')
      rw [hsp.2.2.2.1, hbr] at hlbx; exact hne (Option.some.inj hlbx.symm)
    · exact zero_mul _
  · intro hnot; exact absurd (Finset.mem_univ b_r) hnot

private structure ConjInv (c : Composition n) (m : ℕ) (G : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Prop where
  bt : G.val.BlockTriangular c.index
  id_ge : ∀ i j : Fin n, m ≤ (colOf c j).val → G.val i j = if i = j then 1 else 0
  conj : ∀ b : Fin n, (colOf c b).val < m →
    (zOne c).mulVec (G.val.mulVec (Pi.single b 1)) =
      G.val.mulVec ((stdRichardson c ℂ).mulVec (Pi.single b 1))
  tab : ∀ (hm0 : 0 < m) (hm : m ≤ c.length) (r : ℕ) (t : Fin n),
    compTableauInf c ⟨m - 1, by omega⟩ r = some t →
      (∀ r' < r, ∀ b', lastBox? c m r' = some b' → (G⁻¹.val.mulVec (Pi.single t 1)) b' = 0) ∧
      (∀ b_r, lastBox? c m r = some b_r → (G⁻¹.val.mulVec (Pi.single t 1)) b_r ≠ 0)

private lemma conjInv_inv_bt {c : Composition n} {m : ℕ} {G : Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hG : ConjInv c m G) : G⁻¹.val.BlockTriangular c.index := by
  have : Invertible G.val := G.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hG.bt

private lemma conjInv_mulVec_eq_self {c : Composition n} {m : ℕ}
    {G : Matrix.GeneralLinearGroup (Fin n) ℂ} (hG : ConjInv c m G) {b : Fin n}
    (hb : m ≤ (colOf c b).val) : G.val.mulVec (Pi.single b 1) = Pi.single b 1 := by
  ext a; rw [mulVec_single_one, hG.id_ge a b hb, Pi.single_apply]

private lemma conjInv_inv_mulVec_eq_self {c : Composition n} {m : ℕ}
    {G : Matrix.GeneralLinearGroup (Fin n) ℂ} (hG : ConjInv c m G) {b : Fin n}
    (hb : m ≤ (colOf c b).val) : G⁻¹.val.mulVec (Pi.single b 1) = Pi.single b 1 := by
  have h := congrArg G⁻¹.val.mulVec (conjInv_mulVec_eq_self hG hb)
  rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec] at h
  exact h.symm

private lemma conjInv_conj_of_supp {c : Composition n} {m : ℕ}
    {G : Matrix.GeneralLinearGroup (Fin n) ℂ} (hG : ConjInv c m G) {v : Fin n → ℂ}
    (hv : ∀ b : Fin n, m ≤ (colOf c b).val → v b = 0) :
    (zOne c).mulVec (G.val.mulVec v) = G.val.mulVec ((stdRichardson c ℂ).mulVec v) := by
  have hdecomp : v = ∑ b : Fin n, v b • Pi.single b 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : (colOf c b).val < m
  · rw [hG.conj b hb]
  · rw [hv b (not_lt.mp hb), zero_smul, zero_smul]

private lemma conjInv_mul_rowShift {c : Composition n} {m : ℕ}
    {G : Matrix.GeneralLinearGroup (Fin n) ℂ} (hG : ConjInv c m G)
    {r r' : ℕ} (hrr' : r < r') (α : ℂ) :
    ConjInv c m (G * rowShiftGL c m hrr' α) := by
  let S := rowShiftGL c m hrr' α
  have hSbt := rowShiftGL_blockTriangular c m hrr' α
  refine ⟨hG.bt.mul hSbt, fun i j hj ↦ ?_, fun b hb ↦ ?_, fun hm0 hm q t htab ↦ ?_⟩
  · change (G.val * S.val) i j = if i = j then 1 else 0
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [rowShiftGL_eq_one_of_ge c m hrr' α hj, ite_eq_left rfl, mul_one, hG.id_ge i j hj]
    · intro k _ hne; rw [rowShiftGL_eq_one_of_ge c m hrr' α hj, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · have hsupp : ∀ x : Fin n, m ≤ (colOf c x).val → (S.val.mulVec (Pi.single b 1)) x = 0 :=
      fun x hx ↦ by rw [mulVec_single_one]; exact hSbt (show c.index b < c.index x by
        change (colOf c b).val < (colOf c x).val; omega)
    change (zOne c).mulVec ((G.val * S.val).mulVec (Pi.single b 1)) =
      (G.val * S.val).mulVec ((stdRichardson c ℂ).mulVec (Pi.single b 1))
    rw [← Matrix.mulVec_mulVec, conjInv_conj_of_supp hG hsupp,
      rowShiftGL_comm_stdRichardson_mulVec c m hrr' α hb, Matrix.mulVec_mulVec]
  · obtain ⟨h0, hne⟩ := hG.tab hm0 hm q t htab
    have hinv : (G * S)⁻¹.val = S⁻¹.val * G⁻¹.val := by rw [mul_inv_rev]; rfl
    rw [hinv, ← Matrix.mulVec_mulVec]
    refine ⟨fun s hs b_s hbs ↦ ?_, fun b_q hbq ↦ ?_⟩
    · by_cases hsr' : s = r'
      · subst hsr'
        have hr_lt : r < prefixMaxHeight c (m - 1) :=
          lt_trans hrr' ((lastBox?_isSome_iff c hm0 s).mp (by simp [hbs]))
        obtain ⟨b_r, hbr⟩ := Option.isSome_iff_exists.mp ((lastBox?_isSome_iff c hm0 r).mpr hr_lt)
        rw [rowShiftGL_inv_mulVec_lastBox_eq c m hrr' α _ hbr hbs,
          h0 s hs b_s hbs, h0 r (lt_trans hrr' hs) b_r hbr, mul_zero, sub_zero]
      · rw [rowShiftGL_inv_mulVec_lastBox_ne c m hrr' α _ hsr' hbs, h0 s hs b_s hbs]
    · by_cases hqr' : q = r'
      · subst hqr'
        have hr_lt : r < prefixMaxHeight c (m - 1) :=
          lt_trans hrr' ((lastBox?_isSome_iff c hm0 q).mp (by simp [hbq]))
        obtain ⟨b_r, hbr⟩ := Option.isSome_iff_exists.mp ((lastBox?_isSome_iff c hm0 r).mpr hr_lt)
        rw [rowShiftGL_inv_mulVec_lastBox_eq c m hrr' α _ hbr hbq,
          h0 r hrr' b_r hbr, mul_zero, sub_zero]; exact hne b_q hbq
      · rw [rowShiftGL_inv_mulVec_lastBox_ne c m hrr' α _ hqr' hbq]; exact hne b_q hbq

private def colModMat (c : Composition n) (j : Fin c.length)
    (d : Fin (c.blocksFun j) → ℂ) (u : Fin (c.blocksFun j) → Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun x y ↦
    if hy : colOf c y = j then
      let r : Fin (c.blocksFun j) := ⟨rowOf c y, by rw [← hy]; exact rowOf_lt_blocksFun c y⟩
      if x = y then d r else u r x
    else if x = y then 1 else 0

private lemma colModMat_single_ne (c : Composition n) (j : Fin c.length)
    (d : Fin (c.blocksFun j) → ℂ) (u : Fin (c.blocksFun j) → Fin n → ℂ)
    {y : Fin n} (hy : colOf c y ≠ j) :
    (colModMat c j d u).mulVec (Pi.single y 1) = Pi.single y 1 := by
  ext x; rw [mulVec_single_one]; dsimp only [colModMat, Matrix.of_apply]
  simp [hy, Pi.single_apply]

private lemma colModMat_of_supp (c : Composition n) (j : Fin c.length)
    (d : Fin (c.blocksFun j) → ℂ) (u : Fin (c.blocksFun j) → Fin n → ℂ)
    {v : Fin n → ℂ} (hv : ∀ y : Fin n, j.val ≤ (colOf c y).val → v y = 0) :
    (colModMat c j d u).mulVec v = v := by
  ext x; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · by_cases hx : colOf c x = j
    · rw [hv x (by rw [hx]), mul_zero]
    · dsimp only [colModMat, Matrix.of_apply]; simp [hx]
  · intro y _ hne
    by_cases hy : (colOf c y).val < j.val
    · have hyj : colOf c y ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      dsimp only [colModMat, Matrix.of_apply]; simp [hyj, hne.symm]
    · rw [hv y (not_lt.mp hy), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

private lemma colModMat_single_eq (c : Composition n) (j : Fin c.length)
    (d : Fin (c.blocksFun j) → ℂ) (u : Fin (c.blocksFun j) → Fin n → ℂ)
    (hu : ∀ r, u r (c.embedding j r) = 0) (r : Fin (c.blocksFun j)) :
    (colModMat c j d u).mulVec (Pi.single (c.embedding j r) 1) =
      d r • Pi.single (c.embedding j r) 1 + u r := by
  ext x; rw [mulVec_single_one, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  dsimp only [colModMat, Matrix.of_apply]
  have hcol : colOf c (c.embedding j r) = j := colOf_embedding c j r
  simp only [hcol, ↓reduceDIte]
  have hreq : (⟨rowOf c (c.embedding j r), by rw [rowOf_embedding]; exact r.isLt⟩ :
      Fin (c.blocksFun j)) = r := Fin.ext (rowOf_embedding c j r)
  rw [hreq]; by_cases hx : x = c.embedding j r
  · subst hx; simp [hu r]
  · simp [hx]

private lemma conjInv_step (c : Composition n) {m : ℕ} (hm : m < c.length)
    {G : Matrix.GeneralLinearGroup (Fin n) ℂ} (hG : ConjInv c m G) :
    ∃ G' : Matrix.GeneralLinearGroup (Fin n) ℂ, ConjInv c (m + 1) G' := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, Matrix.blockTriangular_one, fun _ _ _ ↦ Matrix.one_apply, fun b hb ↦ ?_,
      fun _ _ r t htab ↦ ?_⟩
    · have hb0 : (colOf c b).val = 0 := by omega
      rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, zOne_mulVec_single_zero c hb0,
        stdRichardson_mulVec_single]
      have hpr : prevBox? c b = none := by
        cases h : prevBox? c b with
        | none => rfl
        | some y =>
          have : (colOf c y).val < (colOf c b).val := ((prevBox?_eq_some_iff c b y).mp h).2
          omega
      rw [hpr, optVec_none, Matrix.one_mulVec]
    · rw [compTableauInf_zero_col, boxAt_eq_some_iff] at htab
      refine ⟨fun r' hr' b' hb' ↦ ?_, fun b_r hbr ↦ ?_⟩
      · have hne : b' ≠ t := fun h ↦ by
          have := ((lastBox?_eq_some_iff c 1 r' b').mp hb').2.1; rw [h, htab.2] at this; omega
        simp [hne]
      · have hbrp := (lastBox?_eq_some_iff c 1 r b_r).mp hbr
        have heq : b_r = t := eq_of_colOf_eq_of_rowOf_eq c
          (Fin.ext (by rw [htab.1]; dsimp; omega)) (hbrp.2.1.trans htab.2.symm)
        simp [heq]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let j : Fin c.length := ⟨m, hm⟩; let j_prev : Fin c.length := ⟨m - 1, by omega⟩
  have hj_succ : (m - 1) + 1 < c.length := by omega
  have hj_eq : j = ⟨(m - 1) + 1, hj_succ⟩ := Fin.ext (by dsimp [j]; omega)
  let h := c.blocksFun j; let P := prefixMaxHeight c (m - 1)
  let vVec : Fin h → (Fin n → ℂ) := fun r ↦ (zOne c).mulVec (Pi.single (c.embedding j r) 1)
  have hvVec_eq : ∀ r : Fin h,
      vVec r = optVec (compTableauInf c j_prev r.val) +
        if r.val + 1 = h ∧ HasLeftNeighbour c j then
          optVec (compTableauInf c j_prev (r.val + 1)) else 0 := fun r ↦ by
    dsimp only [vVec]
    have h1 := zOne_mulVec_single_succ c hj_succ ⟨r.val, by rw [← hj_eq]; exact r.isLt⟩
    have h2 : c.embedding ⟨m - 1 + 1, hj_succ⟩ ⟨r.val, by rw [← hj_eq]; exact r.isLt⟩ =
        c.embedding j r := eq_of_colOf_eq_of_rowOf_eq c
      (by rw [colOf_embedding, colOf_embedding, hj_eq]) (by rw [rowOf_embedding, rowOf_embedding])
    dsimp only at h1; rw [h2] at h1; rw [h1]; congr 1
    exact if_congr (by rw [← hj_eq]) rfl rfl
  have hvVec_tab : ∀ (H : Matrix.GeneralLinearGroup (Fin n) ℂ), ConjInv c m H →
      ∀ (r : Fin h),
        (∀ s < r.val, ∀ b_s, lastBox? c m s = some b_s → (H⁻¹.val.mulVec (vVec r)) b_s = 0) ∧
        (∀ b_r, lastBox? c m r.val = some b_r → (H⁻¹.val.mulVec (vVec r)) b_r ≠ 0) := by
    intro H hH r; rw [hvVec_eq r, Matrix.mulVec_add]
    have hopt_lt : ∀ q s b_s, s < q → lastBox? c m s = some b_s →
        (H⁻¹.val.mulVec (optVec (compTableauInf c j_prev q))) b_s = 0 := fun q s b_s hsq hbs ↦ by
      cases ht : compTableauInf c j_prev q with
      | none => simp
      | some t => exact (hH.tab hm_pos (le_of_lt hm) q t ht).1 s hsq b_s hbs
    refine ⟨fun s hs b_s hbs ↦ ?_, fun b_r hbr ↦ ?_⟩
    · rw [Pi.add_apply, hopt_lt r.val s b_s hs hbs, zero_add]
      split_ifs
      · exact hopt_lt (r.val + 1) s b_s (by omega) hbs
      · simp
    · have hr_lt : r.val < P := (lastBox?_isSome_iff c hm_pos r.val).mp (by simp [hbr])
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
        (compTableauInf_isSome_of_lt_prefixMaxHeight c j_prev hr_lt)
      rw [Pi.add_apply, ht, optVec_some]
      have hsec : (H⁻¹.val.mulVec (if r.val + 1 = h ∧ HasLeftNeighbour c j then
          optVec (compTableauInf c j_prev (r.val + 1)) else 0)) b_r = 0 := by
        split_ifs
        · exact hopt_lt (r.val + 1) r.val b_r (Nat.lt_succ_self _) hbr
        · simp
      rw [hsec, add_zero]; exact (hH.tab hm_pos (le_of_lt hm) r.val t ht).2 b_r hbr
  have hex_G1 : ∀ k ≤ min h P, ∃ G₁ : Matrix.GeneralLinearGroup (Fin n) ℂ, ConjInv c m G₁ ∧
      ∀ (r : Fin h), r.val < k → ∀ (s : ℕ), s ≠ r.val → ∀ b_s, lastBox? c m s = some b_s →
        (G₁⁻¹.val.mulVec (vVec r)) b_s = 0 := by
    intro k; induction k with
    | zero => intro _; exact ⟨G, hG, fun _ hr ↦ by omega⟩
    | succ k ih =>
      intro hk; obtain ⟨G₀, hG₀, hzero₀⟩ := ih (by omega)
      let rk : Fin h := ⟨k, by omega⟩
      obtain ⟨b_k, hbk⟩ := Option.isSome_iff_exists.mp
        ((lastBox?_isSome_iff c hm_pos k).mpr (by omega))
      have hinner : ∀ d, k + 1 + d ≤ P → ∃ G₁ : Matrix.GeneralLinearGroup (Fin n) ℂ,
          ConjInv c m G₁ ∧
          (∀ (r : Fin h), r.val < k → ∀ s, s ≠ r.val → ∀ b_s, lastBox? c m s = some b_s →
            (G₁⁻¹.val.mulVec (vVec r)) b_s = 0) ∧
          (∀ s, k < s → s < k + 1 + d → ∀ b_s, lastBox? c m s = some b_s →
            (G₁⁻¹.val.mulVec (vVec rk)) b_s = 0) := by
        intro d; induction d with
        | zero => intro _; exact ⟨G₀, hG₀, hzero₀, fun _ h1 h2 ↦ by omega⟩
        | succ d ihd =>
          intro hd; obtain ⟨Ga, hGa, hza, hzk⟩ := ihd (by omega)
          let r' := k + 1 + d; have hkr' : k < r' := by omega
          obtain ⟨b_r', hbr'⟩ := Option.isSome_iff_exists.mp
            ((lastBox?_isSome_iff c hm_pos r').mpr (by omega))
          have hck_ne := (hvVec_tab Ga hGa rk).2 b_k hbk
          let α : ℂ := (Ga⁻¹.val.mulVec (vVec rk)) b_r' / (Ga⁻¹.val.mulVec (vVec rk)) b_k
          let S := rowShiftGL c m hkr' α
          have hinv : (Ga * S)⁻¹.val = S⁻¹.val * Ga⁻¹.val := by rw [mul_inv_rev]; rfl
          refine ⟨Ga * S, conjInv_mul_rowShift hGa hkr' α, fun r hr s hs b_s hbs ↦ ?_,
            fun s hs1 hs2 b_s hbs ↦ ?_⟩
          · rw [hinv, ← Matrix.mulVec_mulVec]
            by_cases hsr' : s = r'
            · subst hsr'; rw [rowShiftGL_inv_mulVec_lastBox_eq c m hkr' α _ hbk hbs,
                hza r hr r' hs b_s hbs, hza r hr k (by omega) b_k hbk, mul_zero, sub_zero]
            · rw [rowShiftGL_inv_mulVec_lastBox_ne c m hkr' α _ hsr' hbs, hza r hr s hs b_s hbs]
          · rw [hinv, ← Matrix.mulVec_mulVec]
            by_cases hsr' : s = r'
            · subst hsr'; cases Option.some.inj (hbs.symm.trans hbr')
              rw [rowShiftGL_inv_mulVec_lastBox_eq c m hkr' α _ hbk hbr']
              dsimp only [α]; rw [div_mul_cancel₀ _ hck_ne, sub_self]
            · rw [rowShiftGL_inv_mulVec_lastBox_ne c m hkr' α _ hsr' hbs]
              exact hzk s hs1 (by omega) b_s hbs
      obtain ⟨G₁, hG₁, hz₁, hzk₁⟩ := hinner (P - (k + 1)) (by omega)
      refine ⟨G₁, hG₁, fun r hr s hs b_s hbs ↦ ?_⟩
      by_cases hrk : r.val < k
      · exact hz₁ r hrk s hs b_s hbs
      · have hreq : r = rk := Fin.ext (by dsimp [rk]; omega); subst hreq
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · exact (hvVec_tab G₁ hG₁ rk).1 s hlt b_s hbs
        · have hsP : s < P := (lastBox?_isSome_iff c hm_pos s).mp (by simp [hbs])
          exact hzk₁ s hgt (by omega) b_s hbs
  obtain ⟨G₁, hG₁, hG₁_zero⟩ := hex_G1 (min h P) le_rfl
  have hG₁_zero_all : ∀ (r : Fin h) s, s ≠ r.val → ∀ b_s, lastBox? c m s = some b_s →
      (G₁⁻¹.val.mulVec (vVec r)) b_s = 0 := fun r s hs b_s hbs ↦ by
    by_cases hrP : r.val < P
    · exact hG₁_zero r (lt_min r.isLt hrP) s hs b_s hbs
    · have hsP : s < P := (lastBox?_isSome_iff c hm_pos s).mp (by simp [hbs])
      exact (hvVec_tab G₁ hG₁ r).1 s (by omega) b_s hbs
  let eps : Fin h → ℂ := fun r ↦
    match lastBox? c m r.val with | some b_r => (G₁⁻¹.val.mulVec (vVec r)) b_r | none => 1
  have heps_ne : ∀ r : Fin h, eps r ≠ 0 := fun r ↦ by
    dsimp only [eps]; cases hbr : lastBox? c m r.val with
    | none => exact one_ne_zero
    | some b_r => exact (hvVec_tab G₁ hG₁ r).2 b_r hbr
  let wVec : Fin h → (Fin n → ℂ) := fun r ↦
    G₁⁻¹.val.mulVec (vVec r) - eps r • optVec (lastBox? c m r.val)
  have hwVec_supp : ∀ (r : Fin h) (x : Fin n), m ≤ (colOf c x).val → wVec r x = 0 := fun r x hx ↦ by
    have hv_supp : ∀ y : Fin n, m ≤ (colOf c y).val → vVec r y = 0 := fun y hy ↦ by
      dsimp only [vVec]; rw [mulVec_single_one, zOne_entry]
      have h1 : ¬ oneLine c y (c.embedding j r) := fun h1 ↦ by
        have hlt := oneLine_col_lt h1; rw [colOf_embedding] at hlt
        have : (colOf c y).val < m := hlt; omega
      have h2 : ¬ starLine c y (c.embedding j r) := fun hs ↦ by
        have hlt := starLine_col_lt hs; rw [colOf_embedding] at hlt
        have : (colOf c y).val < m := hlt; omega
      simp only [h1, h2, ↓reduceIte, add_zero]
    have hG1v : (G₁⁻¹.val.mulVec (vVec r)) x = 0 := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : (colOf c y).val < m
      · rw [conjInv_inv_bt hG₁ (show c.index y < c.index x by
          change (colOf c y).val < (colOf c x).val; omega), zero_mul]
      · rw [hv_supp y (not_lt.mp hy), mul_zero]
    have hlbx : optVec (lastBox? c m r.val) x = 0 := by
      cases hlb : lastBox? c m r.val with
      | none => rfl
      | some b_r =>
        have hne : x ≠ b_r := fun h ↦ by
          have := ((lastBox?_eq_some_iff c m r.val b_r).mp hlb).1; rw [h] at hx; omega
        simp [hne]
    simp only [wVec, Pi.sub_apply, Pi.smul_apply, hG1v, hlbx, smul_zero, sub_zero]
  have hwVec_last : ∀ (r : Fin h) s b_s, lastBox? c m s = some b_s → wVec r b_s = 0 :=
    fun r s b_s hbs ↦ by
      dsimp only [wVec]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hsr : s = r.val
      · subst hsr; dsimp only [eps]; rw [hbs, optVec_some, Pi.single_eq_same, mul_one, sub_self]
      · rw [hG₁_zero_all r s hsr b_s hbs]
        cases hlb : lastBox? c m r.val with
        | none => simp
        | some b_r =>
          have hne : b_s ≠ b_r := fun h ↦ hsr <|
            (((lastBox?_eq_some_iff c m s b_s).mp hbs).2.1).symm.trans
              (h ▸ ((lastBox?_eq_some_iff c m r.val b_r).mp hlb).2.1)
          simp [hne]
  let uVec : Fin h → (Fin n → ℂ) := fun r x ↦
    if (colOf c x).val < m then match prevBox? c x with | some x' => wVec r x' | none => 0 else 0
  have huVec_supp : ∀ (r : Fin h) (x : Fin n), m ≤ (colOf c x).val → uVec r x = 0 :=
    fun r x hx ↦ by dsimp only [uVec]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hZstd_uVec : ∀ r : Fin h, (stdRichardson c ℂ).mulVec (uVec r) = wVec r := fun r ↦ by
    ext y
    have hmul : ((stdRichardson c ℂ).mulVec (uVec r)) y =
        match nextBox? c y with | some x => uVec r x | none => 0 := by
      rw [Matrix.mulVec, dotProduct]; cases hnx : nextBox? c y with
      | none =>
        refine Finset.sum_eq_zero fun x _ ↦ by
          rw [stdRichardson_apply, hnx]; simp
      | some x =>
        rw [Finset.sum_eq_single x]
        · rw [stdRichardson_apply, hnx]; simp
        · intro k _ hne; rw [stdRichardson_apply, hnx]; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ x) hnot
    rw [hmul]; by_cases hym : (colOf c y).val < m
    · by_cases hlb : lastBox? c m (rowOf c y) = some y
      · rw [hwVec_last r (rowOf c y) y hlb]; cases hnx : nextBox? c y with
        | none => rfl
        | some x =>
          obtain ⟨hadj, hlt⟩ := (nextBox?_eq_some_iff c y x).mp hnx
          exact huVec_supp r x (by_contra fun hltm ↦ by
            have hle := ((lastBox?_eq_some_iff c m (rowOf c y) y).mp hlb).2.2
              (colOf c x) hlt (not_le.mp hltm)
            have hrx := hadj.1 ▸ rowOf_lt_blocksFun c x; omega)
      · obtain ⟨k, hk⟩ := Finset.card_pos.mp
          (Nat.pos_of_ne_zero fun h0 ↦ hlb ((rightCount_eq_zero_iff c m hym).mp h0))
        have hk' := (Finset.mem_filter.mp hk).2
        have hne_nx : nextBox? c y ≠ none := fun hnone ↦
          absurd hk'.2.2 (not_lt.mpr ((nextBox?_eq_none_iff c y).mp hnone k hk'.1))
        obtain ⟨x, hnx⟩ := Option.ne_none_iff_exists'.mp hne_nx
        obtain ⟨hadj, hlt_yx⟩ := (nextBox?_eq_some_iff c y x).mp hnx
        have hxm : (colOf c x).val < m := by
          rcases hadj.2 with ⟨_, hmid⟩ | ⟨hgt, _⟩
          · exact by_contra fun hge ↦ absurd
              (hmid k hk'.1 (show k < colOf c x by change k.val < (colOf c x).val; omega))
              (not_le.mpr hk'.2.2)
          · exact absurd (lt_trans hgt hlt_yx) (lt_irrefl _)
        rw [hnx]; dsimp only [uVec]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hxm h, (nextBox?_eq_some_iff_prevBox? c y x).mp hnx]
    · rw [hwVec_supp r y (not_lt.mp hym)]; cases hnx : nextBox? c y with
      | none => rfl
      | some x =>
        have : (colOf c y).val < (colOf c x).val := ((nextBox?_eq_some_iff c y x).mp hnx).2
        exact huVec_supp r x (by omega)
  let Tmat := colModMat c j (fun r ↦ (eps r)⁻¹) (fun r x ↦ -(eps r)⁻¹ * uVec r x)
  let Tinv := colModMat c j eps uVec
  have hu_diag : ∀ r : Fin h, uVec r (c.embedding j r) = 0 :=
    fun r ↦ huVec_supp r _ (by rw [colOf_embedding])
  have hTmat_eq : ∀ r : Fin h,
      Tmat.mulVec (Pi.single (c.embedding j r) 1) =
        (eps r)⁻¹ • (Pi.single (c.embedding j r) 1 - uVec r) := fun r ↦ by
    rw [colModMat_single_eq c j _ _ (fun r' ↦ by rw [hu_diag r', mul_zero]) r]
    ext x; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hTinv_eq : ∀ r : Fin h,
      Tinv.mulVec (Pi.single (c.embedding j r) 1) =
        eps r • Pi.single (c.embedding j r) 1 + uVec r :=
    colModMat_single_eq c j eps uVec hu_diag
  have hTTinv : Tmat * Tinv = 1 := by
    ext x y
    have hmv : (Tmat * Tinv).mulVec (Pi.single y 1) = Pi.single y 1 := by
      rw [← Matrix.mulVec_mulVec]; by_cases hy : colOf c y = j
      · let r : Fin h := ⟨rowOf c y, by dsimp only [h]; rw [← hy]; exact rowOf_lt_blocksFun c y⟩
        have hy_eq : y = c.embedding j r := eq_of_colOf_eq_of_rowOf_eq c
          (hy.trans (colOf_embedding c j r).symm) (by rw [rowOf_embedding])
        rw [hy_eq, hTinv_eq r, Matrix.mulVec_add, Matrix.mulVec_smul, hTmat_eq r,
          colModMat_of_supp c j _ _ (huVec_supp r), smul_smul, mul_inv_cancel₀ (heps_ne r),
          one_smul, sub_add_cancel]
      · rw [colModMat_single_ne c j _ _ hy, colModMat_single_ne c j _ _ hy]
    have hx := congrFun hmv x; simpa [mulVec_single_one, Pi.single_apply, Matrix.one_apply] using hx
  have hTinvT : Tinv * Tmat = 1 := by
    ext x y
    have hmv : (Tinv * Tmat).mulVec (Pi.single y 1) = Pi.single y 1 := by
      rw [← Matrix.mulVec_mulVec]; by_cases hy : colOf c y = j
      · let r : Fin h := ⟨rowOf c y, by dsimp only [h]; rw [← hy]; exact rowOf_lt_blocksFun c y⟩
        have hy_eq : y = c.embedding j r := eq_of_colOf_eq_of_rowOf_eq c
          (hy.trans (colOf_embedding c j r).symm) (by rw [rowOf_embedding])
        rw [hy_eq, hTmat_eq r, Matrix.mulVec_smul, Matrix.mulVec_sub, hTinv_eq r,
          colModMat_of_supp c j _ _ (huVec_supp r), add_sub_cancel_right, smul_smul,
          inv_mul_cancel₀ (heps_ne r), one_smul]
      · rw [colModMat_single_ne c j _ _ hy, colModMat_single_ne c j _ _ hy]
    have hx := congrFun hmv x; simpa [mulVec_single_one, Pi.single_apply, Matrix.one_apply] using hx
  let T : Matrix.GeneralLinearGroup (Fin n) ℂ := ⟨Tmat, Tinv, hTTinv, hTinvT⟩
  have hTbt : T.val.BlockTriangular c.index := fun x y hlt ↦ by
    have hne : x ≠ y := fun heq ↦ absurd (heq ▸ hlt) (lt_irrefl _)
    change Tmat x y = 0; dsimp only [Tmat, colModMat, Matrix.of_apply]
    split_ifs with hy
    · have : (colOf c y).val < (colOf c x).val := hlt
      rw [hy] at this; rw [huVec_supp _ x (by dsimp [j] at this; omega), mul_zero]
    · rfl
  refine ⟨G₁ * T, hG₁.bt.mul hTbt, fun x y hy ↦ ?_, fun b hb ↦ ?_, fun _ _ q t htab ↦ ?_⟩
  · have hyj : colOf c y ≠ j := fun heq ↦ by have := congrArg Fin.val heq; dsimp [j] at this; omega
    have hmv := congrFun (show (G₁.val * T.val).mulVec (Pi.single y 1) = Pi.single y 1 by
      rw [← Matrix.mulVec_mulVec]; change G₁.val.mulVec (Tmat.mulVec (Pi.single y 1)) = _
      rw [colModMat_single_ne c j _ _ hyj, conjInv_mulVec_eq_self hG₁ (by omega)]) x
    simpa [mulVec_single_one, Pi.single_apply] using hmv
  · change (zOne c).mulVec ((G₁.val * Tmat).mulVec (Pi.single b 1)) =
      (G₁.val * Tmat).mulVec ((stdRichardson c ℂ).mulVec (Pi.single b 1))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases hbm : (colOf c b).val < m
    · have hbj : colOf c b ≠ j := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j] at this; omega
      have hstd_supp : ∀ x : Fin n, m ≤ (colOf c x).val →
          ((stdRichardson c ℂ).mulVec (Pi.single b 1)) x = 0 := fun x hx ↦ by
        rw [mulVec_single_one]; exact stdRichardson_apply_of_le c ℂ
          (show c.index b ≤ c.index x by change (colOf c b).val ≤ (colOf c x).val; omega)
      rw [colModMat_single_ne c j _ _ hbj, colModMat_of_supp c j _ _ hstd_supp, hG₁.conj b hbm]
    · have hbj : colOf c b = j := Fin.ext (by dsimp [j]; omega)
      let r : Fin h := ⟨rowOf c b, by dsimp only [h]; rw [← hbj]; exact rowOf_lt_blocksFun c b⟩
      have hb_eq : b = c.embedding j r := eq_of_colOf_eq_of_rowOf_eq c
        (hbj.trans (colOf_embedding c j r).symm) (by rw [rowOf_embedding])
      rw [hb_eq, hTmat_eq r, Matrix.mulVec_smul, Matrix.mulVec_sub,
        conjInv_mulVec_eq_self hG₁ (by rw [colOf_embedding]),
        Matrix.mulVec_smul, Matrix.mulVec_sub, conjInv_conj_of_supp hG₁ (huVec_supp r),
        hZstd_uVec r]
      have hG1w : G₁.val.mulVec (wVec r) =
          vVec r - eps r • G₁.val.mulVec (optVec (lastBox? c m r.val)) := by
        dsimp only [wVec]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
      change (eps r)⁻¹ • (vVec r - G₁.val.mulVec (wVec r)) = _
      rw [hG1w, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (heps_ne r), one_smul,
        stdRichardson_mulVec_single, prevBox?_embedding_eq_lastBox?]
      refine (congrArg G₁.val.mulVec (colModMat_of_supp c j _ _ fun x hx ↦ ?_)).symm
      cases hlb : lastBox? c m r.val with
      | none => rfl
      | some b_r =>
        have hne : x ≠ b_r := fun heq ↦ by
          have := ((lastBox?_eq_some_iff c m r.val b_r).mp hlb).1; rw [heq] at hx; omega
        simp [hne]
  · have hinv : (G₁ * T)⁻¹.val = Tinv * G₁⁻¹.val := by rw [mul_inv_rev]; rfl
    rw [hinv, ← Matrix.mulVec_mulVec]
    have htab_j : compTableauInf c j q = some t := htab
    by_cases hqh : q < h
    · rw [compTableauInf_subtableau c j hqh, boxAt_of_lt c j hqh] at htab_j
      cases Option.some.inj htab_j; let rq : Fin h := ⟨q, hqh⟩
      rw [conjInv_inv_mulVec_eq_self hG₁ (by rw [colOf_embedding]), hTinv_eq rq]
      refine ⟨fun s hs b_s hbs ↦ ?_, fun b_q hbq ↦ ?_⟩
      · have hs_lt : s < h := lt_trans hs hqh
        rw [lastBox?_succ_of_lt c hm hs_lt] at hbs; cases Option.some.inj hbs
        have hne : c.embedding j ⟨s, hs_lt⟩ ≠ c.embedding j rq := fun heq ↦ by
          have := congrArg Fin.val ((c.embedding j).injective heq); dsimp [rq] at this; omega
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ite_eq_right hne, smul_zero, zero_add,
          huVec_supp rq _ (by rw [colOf_embedding])]
      · rw [lastBox?_succ_of_lt c hm hqh] at hbq; cases Option.some.inj hbq
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          huVec_supp rq _ (by rw [colOf_embedding]), add_zero]; exact heps_ne rq
    · have hge : h ≤ q := not_lt.mp hqh
      have ht_lt : (colOf c t).val < m := by
        rw [hj_eq, compTableauInf_succ_col] at htab_j
        have hq_not : ¬ q < c.blocksFun ⟨m - 1 + 1, hj_succ⟩ := by rw [← hj_eq]; exact hqh
        simp only [hq_not, ↓reduceIte] at htab_j
        split_ifs at htab_j
        all_goals
          have : (colOf c t).val ≤ m - 1 := (compTableauInf_mem_implies_colOf_le c htab_j).1; omega
      have hG1t_supp : ∀ x : Fin n, m ≤ (colOf c x).val →
          (G₁⁻¹.val.mulVec (Pi.single t 1)) x = 0 := fun x hx ↦ by
        rw [mulVec_single_one]
        exact conjInv_inv_bt hG₁ (show c.index t < c.index x by
          change (colOf c t).val < (colOf c x).val; omega)
      rw [colModMat_of_supp c j _ _ hG1t_supp]
      refine ⟨fun s hs b_s hbs ↦ ?_, fun b_q hbq ↦ ?_⟩
      · by_cases hsh : s < h
        · rw [lastBox?_succ_of_lt c hm hsh] at hbs; cases Option.some.inj hbs
          exact hG1t_supp _ (by rw [colOf_embedding])
        · rw [lastBox?_succ_of_ge c hm (not_lt.mp hsh)] at hbs
          have hprev : compTableauInf c j_prev q = some t := by
            rw [hj_eq, compTableauInf_succ_col] at htab_j
            have h1 : ¬ q < c.blocksFun ⟨m - 1 + 1, hj_succ⟩ := by rw [← hj_eq]; omega
            have h2 : q ≠ c.blocksFun ⟨m - 1 + 1, hj_succ⟩ := by rw [← hj_eq]; omega
            simp only [h1, h2, ↓reduceIte] at htab_j; exact htab_j
          exact (hG₁.tab hm_pos (le_of_lt hm) q t hprev).1 s hs b_s hbs
      · rw [lastBox?_succ_of_ge c hm hge] at hbq
        by_cases hq_eq : q = h ∧ HasLeftNeighbour c j
        · rcases hq_eq with ⟨rfl, hln⟩
          have hh_pos := c.one_le_blocksFun j; let r_top : Fin h := ⟨h - 1, by omega⟩
          have hprev_t : compTableauInf c j_prev (h - 1) = some t := by
            rw [hj_eq, compTableauInf_succ_col] at htab_j
            have h2 : h = c.blocksFun ⟨m - 1 + 1, hj_succ⟩ := by rw [← hj_eq]
            have h3 : HasLeftNeighbour c ⟨m - 1 + 1, hj_succ⟩ := by rw [← hj_eq]; exact hln
            simp only [← h2, lt_irrefl, h3, ↓reduceIte] at htab_j; exact htab_j
          obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp
            (compTableauInf_isSome_of_lt_prefixMaxHeight c j_prev
              ((lastBox?_isSome_iff c hm_pos h).mp (by simp [hbq])))
          have hv_top : vVec r_top = Pi.single t 1 + Pi.single t₂ 1 := by
            rw [hvVec_eq r_top]
            have h1 : r_top.val + 1 = h := by dsimp [r_top]; omega
            have hr1 : r_top.val = h - 1 := rfl
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h1, hln⟩ hn), hr1, hprev_t,
              show h - 1 + 1 = h by omega, ht₂, optVec_some, optVec_some]
          have hzero := hG₁_zero_all r_top h (by dsimp [r_top]; omega) b_q hbq
          rw [hv_top, Matrix.mulVec_add, Pi.add_apply] at hzero
          have hne_t₂ := (hG₁.tab hm_pos (le_of_lt hm) h t₂ ht₂).2 b_q hbq
          intro ht0; rw [ht0, zero_add] at hzero; exact hne_t₂ hzero
        · have hprev : compTableauInf c j_prev q = some t := by
            rw [hj_eq, compTableauInf_succ_col] at htab_j
            have h1 : ¬ q < c.blocksFun ⟨m - 1 + 1, hj_succ⟩ := by rw [← hj_eq]; omega
            simp only [h1, ↓reduceIte] at htab_j
            by_cases h2 : q = c.blocksFun ⟨m - 1 + 1, hj_succ⟩
            · have h2' : q = h := by rw [← hj_eq] at h2; exact h2
              have h3 : ¬ HasLeftNeighbour c ⟨m - 1 + 1, hj_succ⟩ := fun hln ↦
                hq_eq ⟨h2', hj_eq.symm ▸ hln⟩
              simp only [h2, h3, ↓reduceIte] at htab_j; rwa [← h2] at htab_j
            · simp only [h2, ↓reduceIte] at htab_j; exact htab_j
          exact (hG₁.tab hm_pos (le_of_lt hm) q t hprev).2 b_q hbq

/-- The slice matrix `zOne c` is conjugate to `stdRichardson c ℂ` by a block-upper-triangular
invertible matrix. -/
theorem exists_blockTriangular_conj_stdRichardson_eq_zOne (c : Composition n) :
    ∃ G : Matrix.GeneralLinearGroup (Fin n) ℂ,
      G.val.BlockTriangular c.index ∧ zOne c * G.val = G.val * stdRichardson c ℂ := by
  have hind : ∀ m ≤ c.length, ∃ G : Matrix.GeneralLinearGroup (Fin n) ℂ, ConjInv c m G := by
    intro m; induction m with
    | zero =>
      intro _; exact ⟨1, Matrix.blockTriangular_one, fun _ _ _ ↦ Matrix.one_apply,
        fun _ hb ↦ by omega, fun hm0 ↦ by omega⟩
    | succ m ih =>
      intro hm; obtain ⟨G, hG⟩ := ih (Nat.le_of_succ_le hm)
      exact conjInv_step c (Nat.lt_of_succ_le hm) hG
  obtain ⟨G, hG⟩ := hind c.length le_rfl
  refine ⟨G, hG.bt, ?_⟩; ext a b
  have h := congrFun (hG.conj b (colOf c b).isLt) a
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h

end ParabolicConjugation

end Papers.arxiv_2211_06851
