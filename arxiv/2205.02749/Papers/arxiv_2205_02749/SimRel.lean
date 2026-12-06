module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Encoding
public import Papers.arxiv_2205_02749.ProofSearch
public import Papers.arxiv_2205_02749.SimMachine

import Papers.arxiv_2205_02749.SimTables

/-!
# Bit-String State Invariants and Subformula Indexing for `proveVerifierBits`

Defines the decoded component coloring `coloringOfBits` and state invariant `StateRel` relating
`SearchSequent ℕ S` to the flat Boolean state vector of `SimMachine.lean`, and proves
preservation under `simInitState`, `setDoneBits`, `addFormulasBits`, and `newNestBits` alongside
clash, child-indexing, and lexicographic `firstLT` selection bridges.

## Main declarations

- `Papers.arxiv_2205_02749.coloringOfBits`: decodes a Boolean witness `w : List Bool` into a
  `ComponentColoring ℕ S`.
- `Papers.arxiv_2205_02749.StateRel`: invariant linking `SearchSequent ℕ S` to the bit state.
- `Papers.arxiv_2205_02749.simInitState_rel`, `simHasClash_iff`, `stateRel_setDoneBits`,
  `stateRel_addFormulasBits`, `stateRel_newNestBits`: initialization, clash, and update specs.
- `Papers.arxiv_2205_02749.rightChildAt_eq`, `child_unary_eq`, `repAt_eq_coloringIdx`,
  `findSome_lex1`, `findSome_lex2`, `findSome_lex3`: AST-indexing and lexicographic search
  correspondences.

## Source correspondence

- `proof-search.tex` (Corollary 1, item 3, lines 354--366):
  data-structure representation and invariant lemmas for the polynomial-time verifier.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

/-- Decodes a Boolean witness string `w : List Bool` into a `ComponentColoring ℕ S` by indexing
component `comp` and canonical first AST occurrence index of each subformula `χ`. -/
noncomputable def coloringOfBits (S : Type) (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool) : ComponentColoring ℕ S := by
  classical
  let ψ := (I.normalizeStar star).succedent
  exact fun comp χ ↦
    let idx := firstLT (fun _ ↦ ψ.astSize)
      (fun (_, v) ↦ decide (ψ.subformulaList[v]? = some χ)) ()
    w.getD (comp * ψ.astSize + idx) false

lemma coloringOfBits_def (S : Type) (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool) :
    coloringOfBits S star I w = by
      classical
      let ψ := (I.normalizeStar star).succedent
      exact fun comp χ ↦
        let idx := firstLT (fun _ ↦ ψ.astSize)
          (fun (_, v) ↦ decide (ψ.subformulaList[v]? = some χ)) ()
        w.getD (comp * ψ.astSize + idx) false := by rfl

private lemma simStateLen_eq (k m : ℕ) :
    2 + (1 + k + m) * (1 + k + m) = 2 + (1 + k + m) + (1 + k + m) * k + (1 + k + m) * m := by
  ring

private lemma div_mod_mul_add_gen {m a b : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  have hm : 0 < m := Nat.zero_lt_of_lt hb
  exact ⟨by rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero],
    by rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

private lemma getD_map_range {α : Type*} (n i : ℕ) (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

lemma simK_enc (S : Type) [Fintype S] (I : StandpointImplication ℕ S) :
    simK (Fintype.card S) (encodeStandpointImplication S I) =
      1 + Fintype.card S + I.succedent.astSize := by
  rw [simK_def, astLen_encodeStandpointImplication S I]

lemma simStateLen_enc (S : Type) [Fintype S] (I : StandpointImplication ℕ S) :
    simStateLen (Fintype.card S) (encodeStandpointImplication S I) =
      2 + (1 + Fintype.card S + I.succedent.astSize) *
        (1 + Fintype.card S + I.succedent.astSize) := by
  rw [simStateLen_def, simK_enc S I]

private lemma idx_act_lt {k m i : ℕ} (hi : i < 1 + k + m) :
    2 + i < 2 + (1 + k + m) * (1 + k + m) := by
  rw [simStateLen_eq]; nlinarith

private lemma idx_sp_lt {k m i s : ℕ} (hi : i < 1 + k + m) (hs : s < k) :
    2 + (1 + k + m) + i * k + s < 2 + (1 + k + m) + (1 + k + m) * k ∧
      2 + (1 + k + m) + i * k + s < 2 + (1 + k + m) * (1 + k + m) := by
  have h1 : i * k + s < (1 + k + m) * k := by nlinarith
  rw [simStateLen_eq]; omega

private lemma idx_in_lt {k m i u : ℕ} (hi : i < 1 + k + m) (hu : u < m) :
    2 + (1 + k + m) + (1 + k + m) * k + i * m + u < 2 + (1 + k + m) * (1 + k + m) := by
  have h1 : i * m + u < (1 + k + m) * m := by nlinarith
  rw [simStateLen_eq]; omega

private lemma subformulaList_head? {P S : Type*} (a : Formula P S) :
    a.subformulaList[0]? = some a := by cases a <;> simp

private lemma isSome_of_ne_none {α : Type*} {o : Option α} (h : o ≠ none) :
    o.isSome = true := by
  cases o <;> simp_all

lemma rightChildAt_eq (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) {u : ℕ} (hu : u < I.succedent.astSize)
    {a b : Formula ℕ S}
    (hab : (I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]) = .or a b ∨
      (I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]) = .and a b) :
    u + 1 < I.succedent.astSize ∧ u + 1 + a.astSize < I.succedent.astSize ∧
      rightChildAt (Fintype.card S) (encodeStandpointImplication S I) (simTables S star I) u =
        u + 1 + a.astSize ∧
      (I.normalizeStar star).succedent.subformulaList[u + 1]? = some a ∧
      (I.normalizeStar star).succedent.subformulaList[u + 1 + a.astSize]? = some b := by
  let ψ := (I.normalizeStar star).succedent
  have hmψ : ψ.astSize = I.succedent.astSize := StandpointImplication.astSize_normalizeStar star I
  have huψ : u < ψ.astSize := hmψ.symm ▸ hu
  have ha1 : 1 ≤ a.astSize := a.one_le_astSize; have hb1 : 1 ≤ b.astSize := b.one_le_astSize
  obtain ⟨hle, hslice, _⟩ := Formula.subformulaList_slice_spec (standpointEquivFin S) ψ huψ
  have hlenu : u < ψ.subformulaList.length := by rw [Formula.length_subformulaList]; exact huψ
  have hast : (ψ.subformulaList[u]'hlenu).astSize = 1 + a.astSize + b.astSize := by
    rcases hab with h | h <;> rw [h] <;> rfl
  have hsub_eq : (ψ.subformulaList[u]'hlenu).subformulaList =
      (ψ.subformulaList[u]'hlenu) :: (a.subformulaList ++ b.subformulaList) := by
    rcases hab with h | h <;> rw [h] <;> simp
  rw [hast, hmψ] at hle
  have hu1 : u + 1 < I.succedent.astSize := by omega
  have hu2 : u + 1 + a.astSize < I.succedent.astSize := by omega
  have h1 := hslice 1 (by rw [hast]; omega)
  have h2 := hslice (a.astSize + 1) (by rw [hast]; omega)
  simp only [hsub_eq, List.getElem?_cons_succ] at h1 h2
  rw [List.getElem?_append_left (by simp; omega), subformulaList_head?] at h1
  rw [List.getElem?_append_right (by simp), show a.astSize - a.subformulaList.length = 0 by simp,
    subformulaList_head?] at h2
  have h2' : ψ.subformulaList[u + 1 + a.astSize]? = some b := by
    rw [show u + 1 + a.astSize = u + (a.astSize + 1) by omega]; exact h2
  have ha_get : ψ.subformulaList[u + 1]'(by
      rw [Formula.length_subformulaList, hmψ]; exact hu1) = a :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
  have heq_end : rightChildAt (Fintype.card S) (encodeStandpointImplication S I)
      (simTables S star I) u = u + 1 + a.astSize := by
    let enc := encodeStandpointImplication S I; let t := simTables S star I
    have hex : ∃ j < astLen (Fintype.card S) enc + 1,
        t.isEndMat.getD ((u + 1) * (astLen (Fintype.card S) enc + 1) + j) false = true :=
      ⟨u + 1 + a.astSize, by rw [astLen_encodeStandpointImplication]; omega, by
        rw [astLen_encodeStandpointImplication, isEndMat_getD_iff S star I hu1 (by omega), ha_get]⟩
    obtain ⟨hlt, htrue, _⟩ := firstLT_spec
      (bound := fun p : (List Bool × SimTables) × ℕ ↦ astLen (Fintype.card S) p.1.1 + 1)
      (P := fun r ↦ r.1.1.2.isEndMat.getD ((r.1.2 + 1) *
        (astLen (Fintype.card S) r.1.1.1 + 1) + r.2) false) (x := ((enc, t), u)) hex
    rw [rightChildAt_def]
    rw [astLen_encodeStandpointImplication] at hlt htrue
    rw [isEndMat_getD_iff S star I hu1 (Nat.le_of_lt_succ hlt), ha_get] at htrue
    exact htrue
  exact ⟨hu1, hu2, heq_end, h1, h2'⟩

lemma child_unary_eq (S : Type) [Finite S] (star : S)
    (I : StandpointImplication ℕ S) {u : ℕ} (hu : u < I.succedent.astSize)
    {s : S} {a : Formula ℕ S}
    (hsa : (I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]) = .box s a ∨
      (I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]) = .dia s a) :
    u + 1 < I.succedent.astSize ∧
      (I.normalizeStar star).succedent.subformulaList[u + 1]? = some a := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let ψ := (I.normalizeStar star).succedent
  have hmψ : ψ.astSize = I.succedent.astSize := StandpointImplication.astSize_normalizeStar star I
  have huψ : u < ψ.astSize := hmψ.symm ▸ hu
  obtain ⟨hle, hslice, _⟩ := Formula.subformulaList_slice_spec (standpointEquivFin S) ψ huψ
  have hlenu : u < ψ.subformulaList.length := by rw [Formula.length_subformulaList]; exact huψ
  have hast : (ψ.subformulaList[u]'hlenu).astSize = 1 + a.astSize := by
    rcases hsa with h | h <;> rw [h] <;> rfl
  have hsub_eq : (ψ.subformulaList[u]'hlenu).subformulaList =
      (ψ.subformulaList[u]'hlenu) :: a.subformulaList := by
    rcases hsa with h | h <;> rw [h] <;> simp
  have ha1 : 1 ≤ a.astSize := a.one_le_astSize
  rw [hast, hmψ] at hle
  have h1 := hslice 1 (by rw [hast]; omega)
  simp only [hsub_eq, List.getElem?_cons_succ, subformulaList_head?] at h1
  exact ⟨by omega, h1⟩

lemma repAt_eq_coloringIdx (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) {u : ℕ} (hu : u < I.succedent.astSize) :
    repAt (Fintype.card S) (encodeStandpointImplication S I) (simTables S star I) u =
      firstLT (fun _ ↦ (I.normalizeStar star).succedent.astSize)
        (fun (_, v) ↦ by
          classical exact decide ((I.normalizeStar star).succedent.subformulaList[v]? =
            some ((I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu])))) () := by
  classical
  have hm := astLen_encodeStandpointImplication S I
  have hmψ : (I.normalizeStar star).succedent.astSize = I.succedent.astSize :=
    StandpointImplication.astSize_normalizeStar star I
  rw [repAt_def, firstLT_def, firstLT_def]; dsimp only
  simp only [hm, hmψ]; congr 1
  refine List.filter_congr fun idx hidx ↦ Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  have hj_lt : j < I.succedent.astSize := by
    have := List.mem_range.mp hidx; omega
  have heq_iff : (simTables S star I).eqMat.getD (u * I.succedent.astSize + j) false = true ↔
      decide ((I.normalizeStar star).succedent.subformulaList[j]? =
        some ((I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]))) = true := by
    rw [eqMat_getD_iff S star I hu hj_lt,
      List.getElem?_eq_getElem (by simp [hj_lt] :
        j < (I.normalizeStar star).succedent.subformulaList.length),
      decide_eq_true_eq, Option.some.injEq]
    exact ⟨Eq.symm, Eq.symm⟩
  have hb : (simTables S star I).eqMat.getD (u * I.succedent.astSize + j) false =
      decide ((I.normalizeStar star).succedent.subformulaList[j]? =
        some ((I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]))) :=
    Bool.eq_iff_iff.mpr heq_iff
  rw [hb]

/-- Invariant relating a `SearchSequent ℕ S` to the flat bit-vector state `st` maintained by
`simStepBits`. -/
def StateRel (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S)
    (Φ : SearchSequent ℕ S) (st : List Bool) : Prop :=
  let k := Fintype.card S; let eS := standpointEquivFin S
  let m := I.succedent.astSize; let K := 1 + k + m
  let offSp := 2 + K; let offIn := offSp + K * k
  st.length = 2 + K * K ∧
  st.getD 0 false = false ∧
  (∀ i < K, st.getD (2 + i) false = true ↔ i < Φ.nestings.length + 1) ∧
  (∀ i < K, ∀ s < k, st.getD (offSp + i * k + s) false = true ↔
    ∃ (j : ℕ) (hj : j < Φ.nestings.length),
      i = j + 1 ∧ (eS (Φ.nestings[j]'hj).standpoint).1 = s) ∧
  (∀ i < K, ∀ (u : ℕ) (hu : u < m), st.getD (offIn + i * m + u) false = true ↔
    ∃ (hi : i < Φ.nestings.length + 1),
      (I.normalizeStar star).succedent.subformulaList[u]'(by simp [m, hu]) ∈
        Φ.component ⟨i, hi⟩)

lemma stateRel_iff (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S)
    (Φ : SearchSequent ℕ S) (st : List Bool) :
    StateRel S star I Φ st ↔
      let k := Fintype.card S; let eS := standpointEquivFin S
      let m := I.succedent.astSize; let K := 1 + k + m
      let offSp := 2 + K; let offIn := offSp + K * k
      st.length = 2 + K * K ∧
      st.getD 0 false = false ∧
      (∀ i < K, st.getD (2 + i) false = true ↔ i < Φ.nestings.length + 1) ∧
      (∀ i < K, ∀ s < k, st.getD (offSp + i * k + s) false = true ↔
        ∃ (j : ℕ) (hj : j < Φ.nestings.length),
          i = j + 1 ∧ (eS (Φ.nestings[j]'hj).standpoint).1 = s) ∧
      (∀ i < K, ∀ (u : ℕ) (hu : u < m), st.getD (offIn + i * m + u) false = true ↔
        ∃ (hi : i < Φ.nestings.length + 1),
          (I.normalizeStar star).succedent.subformulaList[u]'(by simp [m, hu]) ∈
            Φ.component ⟨i, hi⟩) := by
  rfl

lemma simInitState_rel (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool) :
    StateRel S star I
      (SearchSequent.initial (I.normalizeStar star).antecedent (I.normalizeStar star).succedent)
      (simInitState (Fintype.card S)
        ((encodeStandpointImplication S I, w), simTables S star I)) := by
  have hm := astLen_encodeStandpointImplication S I
  have hK := simK_enc S I; have hL := simStateLen_enc S I
  have hm0 : 0 < I.succedent.astSize := I.succedent.one_le_astSize
  refine ⟨by rw [simInitState_def, List.length_map, List.length_range, hL], ?_, ?_, ?_, ?_⟩
  · rw [simInitState_def, getD_map_range _ 0 _ _ (by rw [hL]; nlinarith)]; dsimp only; rw [hK]
    simp [show ¬ (2 + (1 + Fintype.card S + I.succedent.astSize) +
      (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S ≤ 0) by omega]
  · intro i hi
    rw [simInitState_def, getD_map_range _ (2 + i) _ _ (by rw [hL]; exact idx_act_lt hi)]
    dsimp only; rw [hK]
    have hlt : ¬ (2 + (1 + Fintype.card S + I.succedent.astSize) +
        (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S ≤ 2 + i) := by nlinarith
    by_cases h2 : i = 0
    · subst h2; simp
    · simp [h2, hlt]
  · intro i hi s hs
    have ⟨hlt, hidx⟩ := idx_sp_lt hi hs
    rw [simInitState_def, getD_map_range _ _ _ _ (by rw [hL]; exact hidx)]
    dsimp only; rw [hK]
    simp [show 2 + (1 + Fintype.card S + I.succedent.astSize) + i * Fintype.card S + s ≠ 2 by
      omega, show ¬ (2 + (1 + Fintype.card S + I.succedent.astSize) +
      (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S ≤
      2 + (1 + Fintype.card S + I.succedent.astSize) + i * Fintype.card S + s) by omega]
  · intro i hi u hu
    rw [simInitState_def, getD_map_range _ _ _ _ (by rw [hL]; exact idx_in_lt hi hu)]
    dsimp only; rw [hK, hm]
    obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen hu (a := i)
    set offIn := 2 + (1 + Fintype.card S + I.succedent.astSize) +
      (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S
    have hne2 : offIn + i * I.succedent.astSize + u ≠ 2 := by omega
    have hle : offIn ≤ offIn + i * I.succedent.astSize + u := by omega
    have hsub : offIn + i * I.succedent.astSize + u - offIn =
        i * I.succedent.astSize + u := by omega
    simp only [hne2, decide_false, Bool.false_eq_true, ↓reduceIte, hle, decide_true,
      hsub, hdiv, hmod, Bool.and_eq_true, decide_eq_true_eq]
    have heq0 := eqMat_getD_iff S star I hm0 hu
    simp only [Nat.zero_mul, Nat.zero_add] at heq0
    rw [heq0]
    have h0eq : (I.normalizeStar star).succedent.subformulaList[0]'(by
        simp [StandpointImplication.astSize_normalizeStar, hm0]) =
        (I.normalizeStar star).succedent :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (subformulaList_head? _))
    rw [h0eq]
    constructor
    · rintro ⟨rfl, heq⟩; exact ⟨by simp, by simpa using heq.symm⟩
    · rintro ⟨hi0, hmem⟩
      simp only [SearchSequent.initial_nestings, List.length_nil] at hi0
      obtain rfl : i = 0 := by omega
      change _ ∈ (SearchSequent.initial _ _).component 0 at hmem
      rw [SearchSequent.component_zero, SearchSequent.initial_root, Multiset.mem_singleton] at hmem
      exact ⟨rfl, hmem.symm⟩

private lemma mem_component_subformulas {P S : Type*} [DecidableEq P] [DecidableEq S]
    {ψ : Formula P S} {Φ : SearchSequent P S}
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) χ, χ ∈ Φ.component i → χ ∈ ψ.subformulas)
    {i : Fin (Φ.nestings.length + 1)} {χ : Formula P S} (hχ : χ ∈ Φ.component i) :
    ∃ (u : ℕ) (hu : u < ψ.astSize), ψ.subformulaList[u]'(by simp [hu]) = χ := by
  rcases List.mem_iff_getElem.mp ((Formula.mem_subformulaList_iff χ ψ).mpr (hU i χ hχ)) with
    ⟨u, hu, heq⟩
  exact ⟨u, by simpa using hu, heq⟩

lemma findSome?_eq_none_of_forall {α γ : Type*} (xs : List α) (g : α → Option γ)
    (h : ∀ x ∈ xs, g x = none) : xs.findSome? g = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x (List.mem_cons_self ..)]
    exact ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

private lemma findSome?_eq_of_min {α γ : Type*} :
    ∀ (xs : List α) (g : α → Option γ) (k : ℕ) (hk : k < xs.length),
      (∀ (j : ℕ) (hj : j < k), g (xs[j]'(hj.trans hk)) = none) →
      (g (xs[k]'hk)).isSome = true →
      xs.findSome? g = g (xs[k]'hk)
  | [], _, k, hk, _, _ => by simp at hk
  | x :: _, g, 0, _, _, hcur => by
    simp only [List.findSome?_cons, List.getElem_cons_zero] at hcur ⊢
    cases hx : g x <;> simp_all
  | x :: xs, g, k + 1, hk, hpre, hcur => by
    have h0 : g x = none := hpre 0 (Nat.zero_lt_succ k)
    simp only [List.findSome?_cons, h0]
    exact findSome?_eq_of_min xs g k (by simpa using hk)
      (fun j hj ↦ hpre (j + 1) (Nat.succ_lt_succ hj)) hcur

lemma simHasClash_iff (S : Type) [Fintype S] [DecidableEq S] (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool) {Φ : SearchSequent ℕ S} {st : List Bool}
    (hrel : StateRel S star I Φ st)
    (hK : Φ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize)
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) χ,
      χ ∈ Φ.component i → χ ∈ (I.normalizeStar star).succedent.subformulas) :
    simHasClash (Fintype.card S) (((encodeStandpointImplication S I, w), simTables S star I), st) =
      true ↔ Φ.HasClash := by
  rcases hrel with ⟨_, _, hact, _, hin⟩
  have hm := astLen_encodeStandpointImplication S I; have hKs := simK_enc S I
  rw [simHasClash_def]; dsimp only; simp only [getAct_def, getIn_def]; rw [hKs, hm]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    SearchSequent.hasClash_iff]
  constructor
  · rintro ⟨i, hiK, hacti, u, hu, ⟨htagu, hinu⟩, v, hv, ⟨htagv, hpl⟩, hinv⟩
    have hiΦ := (hact i hiK).mp hacti
    have hmemU := ((hin i hiK u hu).mp hinu).2; have hmemV := ((hin i hiK v hv).mp hinv).2
    have hnpU := normPayloadAt_encodeStandpointImplication S star I hu
    have hnpV := normPayloadAt_encodeStandpointImplication S star I hv
    rw [tagAt_encodeStandpointImplication S star I hu] at htagu
    rw [tagAt_encodeStandpointImplication S star I hv] at htagv
    cases hψU : (I.normalizeStar star).succedent.subformulaList[u]'(by simp [hu]) with
    | atom p =>
      cases hψV : (I.normalizeStar star).succedent.subformulaList[v]'(by simp [hv]) with
      | negAtom q =>
        have htgU : tagAt (Fintype.card S) (encodeStandpointImplication S I) u = 0 := by
          rw [tagAt_encodeStandpointImplication S star I hu, hψU, Formula.headTag_atom]
        have htgV : tagAt (Fintype.card S) (encodeStandpointImplication S I) v = 1 := by
          rw [tagAt_encodeStandpointImplication S star I hv, hψV, Formula.headTag_negAtom]
        rw [normPayloadAt_def] at hnpU hnpV; dsimp only at hnpU hnpV
        rw [htgU] at hnpU; rw [htgV] at hnpV
        simp only [hψU, Formula.headPayload_atom,
          show (decide (0 = 4) || decide (0 = 5)) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at hnpU
        simp only [hψV, Formula.headPayload_negAtom,
          show (decide (1 = 4) || decide (1 = 5)) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at hnpV
        obtain rfl : p = q := by omega
        exact ⟨⟨i, hiΦ⟩, p, hψU ▸ hmemU, hψV ▸ hmemV⟩
      | atom _ | or _ _ | and _ _ | box _ _ | dia _ _ => simp [hψV] at htagv
    | negAtom _ | or _ _ | and _ _ | box _ _ | dia _ _ => simp [hψU] at htagu
  · rintro ⟨i, p, hp, hnp⟩
    obtain ⟨u, huψ, hequ⟩ := mem_component_subformulas hU hp
    obtain ⟨v, hvψ, heqv⟩ := mem_component_subformulas hU hnp
    have hu : u < I.succedent.astSize := by simpa using huψ
    have hv : v < I.succedent.astSize := by simpa using hvψ
    have hnpU := normPayloadAt_encodeStandpointImplication S star I hu
    have hnpV := normPayloadAt_encodeStandpointImplication S star I hv
    have htgU : tagAt (Fintype.card S) (encodeStandpointImplication S I) u = 0 := by
      rw [tagAt_encodeStandpointImplication S star I hu, hequ, Formula.headTag_atom]
    have htgV : tagAt (Fintype.card S) (encodeStandpointImplication S I) v = 1 := by
      rw [tagAt_encodeStandpointImplication S star I hv, heqv, Formula.headTag_negAtom]
    rw [normPayloadAt_def] at hnpU hnpV; dsimp only at hnpU hnpV
    rw [htgU] at hnpU; rw [htgV] at hnpV
    simp only [hequ, Formula.headPayload_atom,
      show (decide (0 = 4) || decide (0 = 5)) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hnpU
    simp only [heqv, Formula.headPayload_negAtom,
      show (decide (1 = 4) || decide (1 = 5)) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hnpV
    have hiK : i.1 < 1 + Fintype.card S + I.succedent.astSize := lt_of_lt_of_le i.2 hK
    exact ⟨i.1, hiK, (hact i.1 hiK).mpr i.2, u, hu,
      ⟨htgU, (hin i.1 hiK u hu).mpr ⟨i.2, by simpa [hequ] using hp⟩⟩, v, hv,
      ⟨htgV, hnpU.trans hnpV.symm |>.symm⟩, (hin i.1 hiK v hv).mpr ⟨i.2, by simpa [heqv] using hnp⟩⟩

lemma stateRel_setDoneBits (S : Type) [Fintype S] (I : StandpointImplication ℕ S)
    (st : List Bool) (acc : Bool) :
    (setDoneBits (Fintype.card S) (encodeStandpointImplication S I) st acc).getD 0 false = true ∧
    (setDoneBits (Fintype.card S) (encodeStandpointImplication S I) st acc).getD 1 false = acc := by
  have hlen : 2 ≤ simStateLen (Fintype.card S) (encodeStandpointImplication S I) := by
    rw [simStateLen_enc]; omega
  rw [setDoneBits_def, getD_map_range _ 0 _ _ (by omega), getD_map_range _ 1 _ _ (by omega)]
  simp

private lemma mem_component_addFormulas_iff {P S : Type*} {Φ : SearchSequent P S}
    (i₀ : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S))
    {i : ℕ} (hi : i < (Φ.addFormulas i₀ Δ).nestings.length + 1)
    (hi0 : i < Φ.nestings.length + 1) (χ : Formula P S) :
    χ ∈ (Φ.addFormulas i₀ Δ).component ⟨i, hi⟩ ↔
      (i = i₀.1 ∧ χ ∈ Δ) ∨ χ ∈ Φ.component ⟨i, hi0⟩ := by
  refine Fin.cases (fun h0 ↦ ?_) (fun j hj ↦ ?_) i₀ hi
  · cases i with
    | zero =>
      change χ ∈ (Φ.addFormulas 0 Δ).component 0 ↔ _
      simp [Multiset.mem_add]
    | succ m =>
      have hm : m < Φ.nestings.length := by
        simp only [SearchSequent.addFormulas_zero] at h0; omega
      rw [show (⟨m + 1, h0⟩ : Fin ((Φ.addFormulas 0 Δ).nestings.length + 1)) =
          Fin.succ ⟨m, by simp [SearchSequent.addFormulas_zero, hm]⟩ from rfl,
        SearchSequent.component_succ,
        show (⟨m + 1, hi0⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨m, hm⟩ from rfl,
        SearchSequent.component_succ]
      simp [SearchSequent.addFormulas_zero, List.get_eq_getElem]
  · cases i with
    | zero => change χ ∈ (Φ.addFormulas j.succ Δ).component 0 ↔ _; simp
    | succ m =>
      have hm : m < Φ.nestings.length := Nat.lt_of_succ_lt_succ hi0
      change χ ∈ (Φ.addFormulas j.succ Δ).component (Fin.succ ⟨m, by simpa using hm⟩) ↔
        (m + 1 = j.1 + 1 ∧ χ ∈ Δ) ∨ χ ∈ Φ.component (Fin.succ ⟨m, hm⟩)
      simp only [SearchSequent.addFormulas_succ, SearchSequent.component_succ,
        List.get_eq_getElem, List.getElem_set, Nat.succ.injEq]
      by_cases hjm : j.1 = m
      · subst hjm; simp [Multiset.mem_add]
      · simp [hjm, Ne.symm hjm]

lemma stateRel_addFormulasBits (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) {Φ : SearchSequent ℕ S} {st : List Bool}
    (hrel : StateRel S star I Φ st)
    (i₀ : Fin (Φ.nestings.length + 1)) (has2 : Bool) {n1 n2 : ℕ}
    (hn1 : n1 < I.succedent.astSize) (hn2 : has2 = true → n2 < I.succedent.astSize) :
    let ψ := (I.normalizeStar star).succedent
    let c1 := ψ.subformulaList[n1]'(by simp [ψ, hn1])
    let Δ := if h : has2 = true then c1 ::ₘ {ψ.subformulaList[n2]'(by simp [ψ, hn2 h])} else {c1}
    StateRel S star I (Φ.addFormulas i₀ Δ)
      (addFormulasBits (Fintype.card S) (encodeStandpointImplication S I)
        (simTables S star I) st i₀.1 has2 n1 n2) := by
  rcases hrel with ⟨_, hd0, hact, hsp, hin⟩
  have hm := astLen_encodeStandpointImplication S I
  have hKs := simK_enc S I; have hL := simStateLen_enc S I
  refine ⟨by rw [addFormulasBits_def, List.length_map, List.length_range, hL], ?_, ?_, ?_, ?_⟩
  · rw [addFormulasBits_def, getD_map_range _ 0 _ _ (by rw [hL]; nlinarith)]
    dsimp only; rw [hKs]
    simp only [show ¬ (2 + (1 + Fintype.card S + I.succedent.astSize) +
      (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S ≤ 0) by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, hd0]
  · intro i hi
    rw [addFormulasBits_def, getD_map_range _ (2 + i) _ _ (by rw [hL]; exact idx_act_lt hi)]
    dsimp only; rw [hKs]
    have hlt : ¬ (2 + (1 + Fintype.card S + I.succedent.astSize) +
        (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S ≤ 2 + i) := by nlinarith
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hact i hi,
      SearchSequent.length_nestings_addFormulas]
  · intro i hi s hs
    have ⟨hlt, hidx⟩ := idx_sp_lt hi hs
    rw [addFormulasBits_def, getD_map_range _ _ _ _ (by rw [hL]; exact hidx)]
    dsimp only; rw [hKs]
    simp only [show ¬ (2 + (1 + Fintype.card S + I.succedent.astSize) +
      (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S ≤
      2 + (1 + Fintype.card S + I.succedent.astSize) + i * Fintype.card S + s) by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, hsp i hi s hs]
    refine Fin.cases (by simp only [SearchSequent.addFormulas_zero]) (fun j ↦ ?_) i₀
    simp only [SearchSequent.addFormulas_succ, List.length_set]
    constructor <;> rintro ⟨r, hr, rfl, hstand⟩ <;> refine ⟨r, hr, rfl, ?_⟩ <;>
      by_cases hjr : j.1 = r
    · subst hjr; simpa using hstand
    · simpa [List.getElem_set, hjr] using hstand
    · subst hjr; simpa using hstand
    · simpa [List.getElem_set, hjr] using hstand
  · intro i hi u hu
    rw [addFormulasBits_def, getD_map_range _ _ _ _ (by rw [hL]; exact idx_in_lt hi hu)]
    dsimp only; rw [hKs, hm]
    obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen hu (a := i)
    set offIn := 2 + (1 + Fintype.card S + I.succedent.astSize) +
      (1 + Fintype.card S + I.succedent.astSize) * Fintype.card S
    have hle : offIn ≤ offIn + i * I.succedent.astSize + u := by omega
    have hsub : offIn + i * I.succedent.astSize + u - offIn =
        i * I.succedent.astSize + u := by omega
    simp only [hle, decide_true, ↓reduceIte, hsub, hdiv, hmod,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hin i hi u hu]
    constructor
    · rintro (⟨hiΦ, hmem⟩ | ⟨rfl, heq1 | ⟨h2, heq2⟩⟩)
      · exact ⟨by simpa using hiΦ,
          (mem_component_addFormulas_iff i₀ _ (by simpa using hiΦ) hiΦ _).mpr (Or.inr hmem)⟩
      · rw [eqMat_getD_iff S star I hn1 hu] at heq1
        refine ⟨by simpa using i₀.2,
          (mem_component_addFormulas_iff i₀ _ (by simpa using i₀.2) i₀.2 _).mpr (Or.inl ⟨rfl, ?_⟩)⟩
        by_cases h2 : has2 = true <;> simp [h2, heq1]
      · rw [eqMat_getD_iff S star I (hn2 h2) hu] at heq2
        refine ⟨by simpa using i₀.2,
          (mem_component_addFormulas_iff i₀ _ (by simpa using i₀.2) i₀.2 _).mpr (Or.inl ⟨rfl, ?_⟩)⟩
        simp [h2, heq2]
    · rintro ⟨hi', hmem⟩
      have hiΦ : i < Φ.nestings.length + 1 := by simpa using hi'
      rcases (mem_component_addFormulas_iff i₀ _ hi' hiΦ _).mp hmem with ⟨rfl, hΔ⟩ | hold
      · right; refine ⟨rfl, ?_⟩
        by_cases h2 : has2 = true
        · simp only [h2, ↓reduceDIte, Multiset.mem_cons, Multiset.mem_singleton] at hΔ
          rcases hΔ with h | h
          · left; exact (eqMat_getD_iff S star I hn1 hu).mpr h.symm
          · right; exact ⟨h2, (eqMat_getD_iff S star I (hn2 h2) hu).mpr h.symm⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceDIte, Multiset.mem_singleton] at hΔ
          left; exact (eqMat_getD_iff S star I hn1 hu).mpr hΔ.symm
      · left; exact ⟨hiΦ, hold⟩

lemma stateRel_newNestBits (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) {Φ : SearchSequent ℕ S} {st : List Bool}
    (hrel : StateRel S star I Φ st)
    (hK_lt : Φ.nestings.length + 1 < 1 + Fintype.card S + I.succedent.astSize)
    (s₀ : S) (hasF : Bool) {n1 : ℕ} (hn1 : hasF = true → n1 < I.succedent.astSize) :
    let ψ := (I.normalizeStar star).succedent
    let newComp := simNewComp (Fintype.card S)
      (((encodeStandpointImplication S I, ([] : List Bool)), simTables S star I), st)
    let Δ : Multiset (Formula ℕ S) :=
      if h : hasF = true then {ψ.subformulaList[n1]'(by simp [ψ, hn1 h])} else 0
    StateRel S star I (Φ.appendNesting s₀ Δ Φ.freshLabel)
      (newNestBits (Fintype.card S) (encodeStandpointImplication S I) (simTables S star I) st
        newComp (standpointEquivFin S s₀).1 hasF n1) := by
  rcases hrel with ⟨_, hd0, hact, hsp, hin⟩
  have hm := astLen_encodeStandpointImplication S I
  have hKs := simK_enc S I; have hL := simStateLen_enc S I
  let nc := simNewComp (Fintype.card S)
    (((encodeStandpointImplication S I, ([] : List Bool)), simTables S star I), st)
  have hnc : nc = Φ.nestings.length + 1 := by
    have hex : ∃ j < simK (Fintype.card S) (encodeStandpointImplication S I),
        !(getAct st j) = true :=
      ⟨Φ.nestings.length + 1, by rw [hKs]; exact hK_lt, by
        simp only [getAct_def, Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr fun h ↦ by have := (hact _ hK_lt).mp h; omega⟩
    obtain ⟨hlt, htrue, hmin⟩ := firstLT_spec
      (bound := fun q : SimInput × List Bool ↦ simK (Fintype.card S) q.1.1.1)
      (P := fun r ↦ !(getAct r.1.2 r.2))
      (x := (((encodeStandpointImplication S I, ([] : List Bool)), simTables S star I), st)) hex
    rw [← simNewComp_def] at hlt htrue hmin
    dsimp only at hlt htrue hmin
    change nc < _ at hlt; change (!getAct st nc) = true at htrue
    change ∀ j < nc, (!getAct st j) = false at hmin
    rw [hKs] at hlt
    have hge : Φ.nestings.length + 1 ≤ nc := by
      by_contra hlt2
      have h1 := (hact nc hlt).mpr (by omega)
      rw [getAct_def, h1] at htrue
      simp at htrue
    have hle : nc ≤ Φ.nestings.length + 1 := by
      by_contra hgt
      have h1 := hmin (Φ.nestings.length + 1) (by omega)
      simp only [Bool.not_eq_false', getAct_def] at h1
      have := (hact _ hK_lt).mp h1; omega
    omega
  let ψ := (I.normalizeStar star).succedent
  let Δ : Multiset (Formula ℕ S) :=
    if h : hasF = true then {ψ.subformulaList[n1]'(by simp [ψ, hn1 h])} else 0
  change StateRel S star I (Φ.appendNesting s₀ Δ Φ.freshLabel)
    (newNestBits (Fintype.card S) (encodeStandpointImplication S I) (simTables S star I) st
      nc (standpointEquivFin S s₀).1 hasF n1)
  rw [hnc]
  refine ⟨by rw [newNestBits_def, List.length_map, List.length_range, hL], ?_, ?_, ?_, ?_⟩
  · rw [newNestBits_def, getD_map_range _ 0 _ _ (by rw [hL]; nlinarith)]; dsimp only; rw [hKs]
    set K := 1 + Fintype.card S + I.succedent.astSize
    have h0 : ¬ (2 ≤ 0) := by omega
    have h1 : ¬ (2 + K ≤ 0) := by omega
    have h2 : ¬ (2 + K + K * Fintype.card S ≤ 0) := by omega
    simp only [h0, h1, h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hd0]
  · intro i hi
    rw [newNestBits_def, getD_map_range _ (2 + i) _ _ (by rw [hL]; exact idx_act_lt hi)]
    dsimp only; rw [hKs]
    set K := 1 + Fintype.card S + I.succedent.astSize
    have h1 : 2 ≤ 2 + i := by omega
    have h2 : 2 + i < 2 + K := by omega
    simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, Nat.add_sub_cancel_left,
      decide_eq_true_eq, SearchSequent.appendNesting_nestings,
      List.length_append, List.length_singleton]
    by_cases heq : i = Φ.nestings.length + 1
    · simp [heq]
    · simp only [heq, ↓reduceIte, hact i hi]; omega
  · intro i hi s hs
    have ⟨hlt, hidx⟩ := idx_sp_lt hi hs
    rw [newNestBits_def, getD_map_range _ _ _ _ (by rw [hL]; exact hidx)]
    dsimp only; rw [hKs]
    set K := 1 + Fintype.card S + I.succedent.astSize; set offSp := 2 + K
    obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen hs (a := i)
    have hge : offSp ≤ offSp + i * Fintype.card S + s := by omega
    have hnot : ¬ (offSp + i * Fintype.card S + s < offSp) := by omega
    have hsub : offSp + i * Fintype.card S + s - offSp = i * Fintype.card S + s := by omega
    simp only [hnot, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hge, hlt, decide_true, Bool.and_self, hsub, hdiv, hmod,
      SearchSequent.appendNesting_nestings, List.length_append, List.length_singleton]
    by_cases heq : i = Φ.nestings.length + 1
    · subst heq
      simp only [decide_true, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hse; exact ⟨Φ.nestings.length, by omega, rfl, by simpa using hse.symm⟩
      · rintro ⟨j, hj, hij, hstand⟩
        have hjl : j = Φ.nestings.length := by omega
        subst hjl; simpa using hstand.symm
    · simp only [decide_eq_true_eq, heq, ↓reduceIte, hsp i hi s hs]
      constructor
      · rintro ⟨j, hj, rfl, hstand⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl, by simpa [List.getElem_append_left hj] using hstand⟩
      · rintro ⟨j, hj, rfl, hstand⟩
        have hj' : j < Φ.nestings.length := by omega
        exact ⟨j, hj', rfl, by simpa [List.getElem_append_left hj'] using hstand⟩
  · intro i hi u hu
    rw [newNestBits_def, getD_map_range _ _ _ _ (by rw [hL]; exact idx_in_lt hi hu)]
    dsimp only; rw [hKs, hm]
    set K := 1 + Fintype.card S + I.succedent.astSize; set offSp := 2 + K
    set offIn := offSp + K * Fintype.card S
    obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen hu (a := i)
    have hsub : offIn + i * I.succedent.astSize + u - offIn =
        i * I.succedent.astSize + u := by omega
    have hnot1 : ¬ (offIn + i * I.succedent.astSize + u < offSp) := by omega
    have hnot2 : ¬ (offIn + i * I.succedent.astSize + u < offIn) := by omega
    have hge : offIn ≤ offIn + i * I.succedent.astSize + u := by omega
    simp only [hnot1, hnot2, hge, decide_false, decide_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hsub, hdiv, hmod]
    by_cases heq : i = Φ.nestings.length + 1
    · subst heq
      simp only [decide_true, ↓reduceIte, Bool.and_eq_true]
      have hcomp_new : ∀ hi : Φ.nestings.length + 1 <
          (Φ.appendNesting s₀ Δ Φ.freshLabel).nestings.length + 1,
          (Φ.appendNesting s₀ Δ Φ.freshLabel).component
            ⟨Φ.nestings.length + 1, hi⟩ = Δ := by
        intro hi'
        have hfin : (⟨Φ.nestings.length + 1, hi'⟩ :
            Fin ((Φ.appendNesting s₀ Δ Φ.freshLabel).nestings.length + 1)) =
            Fin.succ ⟨Φ.nestings.length, Nat.lt_of_succ_lt_succ hi'⟩ := rfl
        rw [hfin, SearchSequent.component_succ]
        simp [List.get_eq_getElem]
      by_cases hF : hasF = true
      · simp only [hF, true_and]
        rw [eqMat_getD_iff S star I (hn1 hF) hu]
        constructor
        · intro heqF
          refine ⟨by simp, ?_⟩
          rw [hcomp_new]; dsimp only [Δ, ψ]; simp [hF, heqF.symm]
        · rintro ⟨hi', hmem⟩
          rw [hcomp_new hi'] at hmem
          dsimp only [Δ, ψ] at hmem; simp only [hF, ↓reduceDIte, Multiset.mem_singleton] at hmem
          exact hmem.symm
      · simp only [hF, Bool.false_eq_true, false_and, false_iff, not_exists]
        intro hi' hmem
        rw [hcomp_new hi'] at hmem
        dsimp only [Δ, ψ] at hmem; simp [hF] at hmem
    · simp only [decide_eq_true_eq, heq, ↓reduceIte, hin i hi u hu]
      have hcomp_eq : ∀ (hi₁ : i < Φ.nestings.length + 1)
          (hi₂ : i < (Φ.appendNesting s₀ Δ Φ.freshLabel).nestings.length + 1),
          (Φ.appendNesting s₀ Δ Φ.freshLabel).component ⟨i, hi₂⟩ = Φ.component ⟨i, hi₁⟩ := by
        intro hi₁ hi₂
        cases i with
        | zero =>
          change (Φ.appendNesting s₀ Δ Φ.freshLabel).component 0 = Φ.component 0
          simp [SearchSequent.component_zero]
        | succ r =>
          have hr : r < Φ.nestings.length := Nat.lt_of_succ_lt_succ hi₁
          have h1 : (⟨r + 1, hi₁⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨r, hr⟩ := rfl
          have h2 : (⟨r + 1, hi₂⟩ :
              Fin ((Φ.appendNesting s₀ Δ Φ.freshLabel).nestings.length + 1)) =
              Fin.succ ⟨r, Nat.lt_of_succ_lt_succ hi₂⟩ := rfl
          rw [h1, h2, SearchSequent.component_succ, SearchSequent.component_succ]
          simp [List.get_eq_getElem, List.getElem_append_left hr]
      constructor
      · rintro ⟨hi₁, hmem⟩
        exact ⟨by simp [Nat.lt_succ_of_lt hi₁], by rw [hcomp_eq hi₁]; exact hmem⟩
      · rintro ⟨hi₂, hmem⟩
        have hlen : (Φ.appendNesting s₀ Δ Φ.freshLabel).nestings.length =
            Φ.nestings.length + 1 := by simp
        have hi₁ : i < Φ.nestings.length + 1 := by omega
        exact ⟨hi₁, by rw [← hcomp_eq hi₁ hi₂]; exact hmem⟩

lemma findSome_lex1 {S β : Type*} [Fintype S]
    (eS : S ≃ Fin (Fintype.card S)) (pred : ℕ → Bool) (f : S → Option β)
    (hpf : ∀ (s : ℕ) (hs : s < Fintype.card S),
      pred s = true ↔ (f (eS.symm ⟨s, hs⟩)).isSome = true) :
    let k := Fintype.card S
    let r := firstLT (fun _ : Unit ↦ k) (fun (_, idx) ↦ pred idx) ()
    (r < k → ∃ hr : r < k, ((List.finRange k).map eS.symm).findSome? f = f (eS.symm ⟨r, hr⟩)) ∧
    (k ≤ r → ((List.finRange k).map eS.symm).findSome? f = none) := by
  intro k r; constructor
  · intro hr
    obtain ⟨_, hpr, hmin⟩ := firstLT_spec (firstLT_lt_iff_exists.mp hr)
    refine ⟨hr, findSome?_eq_of_min ((List.finRange k).map eS.symm) f r (by simp [hr])
      (fun j hj ↦ by_contra fun hne ↦ by
        have his := isSome_of_ne_none hne
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at his
        have := hmin j hj; simp [(hpf j (hj.trans hr)).mpr his] at this)
      (by simpa using (hpf r hr).mp hpr) |>.trans (by simp)⟩
  · intro hge
    have hall : ∀ s < k, pred s = false := fun s hs ↦ Bool.eq_false_iff.mpr fun ht ↦ by
      have : r < k := firstLT_lt_iff_exists.mpr ⟨s, hs, ht⟩; omega
    refine findSome?_eq_none_of_forall _ _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨⟨s, hs⟩, _, rfl⟩
    by_contra hne
    have := hall s hs; simp [(hpf s hs).mpr (isSome_of_ne_none hne)] at this

lemma findSome_lex2 {α β : Type*} (K m n : ℕ) (hm0 : 0 < m) (hnK : n ≤ K)
    (xs : List α) (hxs : xs.length = m) (pred : ℕ → Bool) (f : Fin n → α → Option β)
    (hpf : ∀ (i : ℕ) (_hiK : i < K) (u : ℕ) (hu : u < m),
      pred (i * m + u) = true ↔ ∃ hi : i < n, (f ⟨i, hi⟩ (xs[u]'(hxs ▸ hu))).isSome = true) :
    let r := firstLT (fun _ : Unit ↦ K * m) (fun (_, idx) ↦ pred idx) ()
    (r < K * m → ∃ (hi : r / m < n) (hu : r % m < m),
      (List.finRange n).findSome? (fun i ↦ xs.findSome? (f i)) =
        f ⟨r / m, hi⟩ (xs[r % m]'(hxs ▸ hu))) ∧
    (K * m ≤ r → (List.finRange n).findSome? (fun i ↦ xs.findSome? (f i)) = none) := by
  intro r; constructor
  · intro hr
    obtain ⟨_, hpr, hmin⟩ := firstLT_spec (firstLT_lt_iff_exists.mp hr)
    have hrm : r / m < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    have hu : r % m < m := Nat.mod_lt _ hm0
    have hrm_eq : (r / m) * m + (r % m) = r := by
      have := Nat.div_add_mod r m; rw [Nat.mul_comm m (r / m)] at this; omega
    obtain ⟨hi, hsome⟩ := (hpf (r / m) hrm (r % m) hu).mp (hrm_eq.symm ▸ hpr)
    have hrow_none : ∀ (j : ℕ) (hj : j < r / m), xs.findSome? (f ⟨j, hj.trans hi⟩) = none :=
      fun j hj ↦ findSome?_eq_none_of_forall _ _ fun x hx ↦ by
        rcases List.mem_iff_getElem.mp hx with ⟨u', hu', rfl⟩
        have hidx' : j * m + u' < r := by
          calc j * m + u' < j * m + m := Nat.add_lt_add_left (hxs ▸ hu') _
            _ = (j + 1) * m := by rw [Nat.succ_mul]
            _ ≤ (r / m) * m := Nat.mul_le_mul_right m hj
            _ ≤ r := Nat.div_mul_le_self r m
        by_contra hne
        have := hmin (j * m + u') hidx'
        simp [(hpf j ((hj.trans hi).trans_le hnK) u' (hxs ▸ hu')).mpr
          ⟨hj.trans hi, isSome_of_ne_none hne⟩] at this
    have hcol_none : ∀ (u' : ℕ) (hu' : u' < r % m),
        f ⟨r / m, hi⟩ (xs[u']'(hxs ▸ hu'.trans hu)) = none := fun u' hu' ↦ by_contra fun hne ↦ by
      have := hmin ((r / m) * m + u') (by omega)
      simp [(hpf (r / m) hrm u' (hu'.trans hu)).mpr ⟨hi, isSome_of_ne_none hne⟩] at this
    have hrow_some : xs.findSome? (f ⟨r / m, hi⟩) = f ⟨r / m, hi⟩ (xs[r % m]'(hxs ▸ hu)) :=
      findSome?_eq_of_min xs (f ⟨r / m, hi⟩) (r % m) (hxs ▸ hu) hcol_none hsome
    have houter := findSome?_eq_of_min (List.finRange n)
      (fun i ↦ xs.findSome? (f i)) (r / m) (by simpa using hi)
      (fun j hj ↦ by simpa using hrow_none j hj) (by simpa [hrow_some] using hsome)
    simp only [List.getElem_finRange, Fin.cast_mk] at houter
    exact ⟨hi, hu, houter.trans hrow_some⟩
  · intro hge
    have hall : ∀ idx < K * m, pred idx = false := fun idx hidx ↦ Bool.eq_false_iff.mpr fun ht ↦ by
      have : r < K * m := firstLT_lt_iff_exists.mpr ⟨idx, hidx, ht⟩; omega
    refine findSome?_eq_none_of_forall _ _ fun i _ ↦ findSome?_eq_none_of_forall _ _ fun x hx ↦ ?_
    rcases List.mem_iff_getElem.mp hx with ⟨u, hu', rfl⟩
    by_contra hne
    have := hall (i.1 * m + u) (by nlinarith [i.2.trans_le hnK, hxs ▸ hu'])
    simp [(hpf i.1 (i.2.trans_le hnK) u (hxs ▸ hu')).mpr ⟨i.2, isSome_of_ne_none hne⟩] at this

lemma findSome_lex3 {α β : Type*} (K m n nJ : ℕ) (hm0 : 0 < m) (hK0 : 0 < K)
    (hnK : n ≤ K) (hnJK : nJ ≤ K) (xs : List α) (hxs : xs.length = m) (pred : ℕ → Bool)
    (f : Fin n → α → Fin nJ → Option β)
    (hpf : ∀ (i : ℕ) (_hiK : i < K) (u : ℕ) (hu : u < m) (j : ℕ) (_hjK : j < K),
      pred (i * (m * K) + u * K + j) = true ↔
        ∃ (hi : i < n) (hj : j < nJ), (f ⟨i, hi⟩ (xs[u]'(hxs ▸ hu)) ⟨j, hj⟩).isSome = true) :
    let r := firstLT (fun _ : Unit ↦ K * m * K) (fun (_, idx) ↦ pred idx) ()
    (r < K * m * K → ∃ (hi : r / (m * K) < n) (hu : (r / K) % m < m) (hj : r % K < nJ),
      (List.finRange n).findSome?
        (fun i ↦ xs.findSome? fun x ↦ (List.finRange nJ).findSome? (f i x)) =
        f ⟨r / (m * K), hi⟩ (xs[(r / K) % m]'(hxs ▸ hu)) ⟨r % K, hj⟩) ∧
    (K * m * K ≤ r →
      (List.finRange n).findSome?
        (fun i ↦ xs.findSome? fun x ↦ (List.finRange nJ).findSome? (f i x)) = none) := by
  intro r; constructor
  · intro hr
    obtain ⟨_, hpr, hmin⟩ := firstLT_spec (firstLT_lt_iff_exists.mp hr)
    have hiK : r / (m * K) < K :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (m * K) K]; rwa [Nat.mul_assoc] at hr)
    have hu : (r / K) % m < m := Nat.mod_lt _ hm0
    have hjK : r % K < K := Nat.mod_lt _ hK0
    have hdecomp : r / (m * K) * (m * K) + (r / K) % m * K + r % K = r := by
      have h1 : (r / K) / m = r / (m * K) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
      have h2 := Nat.div_add_mod (r / K) m; have h3 := Nat.div_add_mod r K; rw [h1] at h2; nlinarith
    obtain ⟨hi, hj, hsome⟩ :=
      (hpf (r / (m * K)) hiK ((r / K) % m) hu (r % K) hjK).mp (hdecomp.symm ▸ hpr)
    have hnone_of : ∀ (i' u' j' : ℕ) (hi' : i' < n) (hu' : u' < m) (hj' : j' < nJ),
        i' * (m * K) + u' * K + j' < r →
        f ⟨i', hi'⟩ (xs[u']'(hxs ▸ hu')) ⟨j', hj'⟩ = none := by
      intro i' u' j' hi' hu' hj' hlt; by_contra hne
      have := hmin (i' * (m * K) + u' * K + j') hlt
      simp [(hpf i' (hi'.trans_le hnK) u' hu' j' (hj'.trans_le hnJK)).mpr
        ⟨hi', hj', isSome_of_ne_none hne⟩] at this
    have hrow_none : ∀ (i' : ℕ) (hi' : i' < r / (m * K)),
        xs.findSome? (fun x ↦ (List.finRange nJ).findSome? (f ⟨i', hi'.trans hi⟩ x)) = none :=
      fun i' hi' ↦ findSome?_eq_none_of_forall _ _ fun x hx ↦
        findSome?_eq_none_of_forall _ _ fun j' _ ↦ by
          rcases List.mem_iff_getElem.mp hx with ⟨u', hu', rfl⟩
          have hrem : u' * K + j'.1 < m * K := by nlinarith [j'.2.trans_le hnJK, hxs ▸ hu']
          have hlt : i' * (m * K) + u' * K + j'.1 < r := by
            calc i' * (m * K) + u' * K + j'.1 < (i' + 1) * (m * K) := by nlinarith
              _ ≤ (r / (m * K)) * (m * K) := Nat.mul_le_mul_right _ hi'
              _ ≤ r := Nat.div_mul_le_self r (m * K)
          exact hnone_of i' u' j'.1 (hi'.trans hi) (hxs ▸ hu') j'.2 hlt
    have hcol_none : ∀ (u' : ℕ) (hu' : u' < (r / K) % m),
        (List.finRange nJ).findSome? (f ⟨r / (m * K), hi⟩ (xs[u']'(hxs ▸ hu'.trans hu))) =
          none := fun u' hu' ↦ findSome?_eq_none_of_forall _ _ fun j' _ ↦ by
      have h1 : u' * K + j'.1 < (r / K) % m * K := by nlinarith [j'.2.trans_le hnJK]
      exact hnone_of _ u' j'.1 hi (hu'.trans hu) j'.2 (by omega)
    have hcell_some : (List.finRange nJ).findSome?
        (f ⟨r / (m * K), hi⟩ (xs[(r / K) % m]'(hxs ▸ hu))) =
        f ⟨r / (m * K), hi⟩ (xs[(r / K) % m]'(hxs ▸ hu)) ⟨r % K, hj⟩ := by
      have h1 := findSome?_eq_of_min (List.finRange nJ)
        (f ⟨r / (m * K), hi⟩ (xs[(r / K) % m]'(hxs ▸ hu))) (r % K) (by simpa using hj)
        (fun j' hj' ↦ by simpa using hnone_of _ _ j' hi hu (hj'.trans hj) (by omega))
        (by simpa using hsome)
      simpa using h1
    have hcol_some : xs.findSome?
        (fun x ↦ (List.finRange nJ).findSome? (f ⟨r / (m * K), hi⟩ x)) =
        f ⟨r / (m * K), hi⟩ (xs[(r / K) % m]'(hxs ▸ hu)) ⟨r % K, hj⟩ :=
      (findSome?_eq_of_min xs _ ((r / K) % m) (hxs ▸ hu) hcol_none
        (by rw [hcell_some]; exact hsome)).trans hcell_some
    have houter := findSome?_eq_of_min (List.finRange n)
      (fun i ↦ xs.findSome? fun x ↦ (List.finRange nJ).findSome? (f i x))
      (r / (m * K)) (by simpa using hi) (fun i' hi' ↦ by simpa using hrow_none i' hi')
      (by simpa [hcol_some] using hsome)
    simp only [List.getElem_finRange, Fin.cast_mk] at houter
    exact ⟨hi, hu, hj, houter.trans hcol_some⟩
  · intro hge
    have hall : ∀ idx < K * m * K, pred idx = false := fun idx hidx ↦
      Bool.eq_false_iff.mpr fun ht ↦ by
        have : r < K * m * K := firstLT_lt_iff_exists.mpr ⟨idx, hidx, ht⟩; omega
    refine findSome?_eq_none_of_forall _ _ fun i _ ↦
      findSome?_eq_none_of_forall _ _ fun x hx ↦ findSome?_eq_none_of_forall _ _ fun j _ ↦ ?_
    rcases List.mem_iff_getElem.mp hx with ⟨u, hu', rfl⟩
    have hidx : i.1 * (m * K) + u * K + j.1 < K * m * K := by
      have h1 : u * K + j.1 < m * K := by nlinarith [j.2.trans_le hnJK, hxs ▸ hu']
      have h2 : i.1 * (m * K) + m * K ≤ K * (m * K) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (i.2.trans_le hnK)
      linarith
    by_contra hne
    have := hall (i.1 * (m * K) + u * K + j.1) hidx
    simp [(hpf i.1 (i.2.trans_le hnK) u (hxs ▸ hu') j.1 (j.2.trans_le hnJK)).mpr
      ⟨i.2, j.2, isSome_of_ne_none hne⟩] at this

end Papers.arxiv_2205_02749
