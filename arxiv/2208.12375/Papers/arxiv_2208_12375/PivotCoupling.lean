module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12375.PivotAlgorithm
public import Papers.arxiv_2208_12375.RestrictedGrowthEquiv

/-!
# Step-by-Step Coupling Between Restricted Growth and the Pivot Algorithm

This module establishes the step-by-step invariant linking the $O(n^2)$ list-reduction algorithm
`resGrowthState` to the intermediate planar network pivot algorithm
`pivotAlgState`, following Section 3.2 of Galvin and Zhang
(`main.tex`).

## Main declarations

- `Papers.arxiv_2208_12375.firstGEIdx`, `Papers.arxiv_2208_12375.firstGEIdx_def`,
  `Papers.arxiv_2208_12375.firstGEIdx_nil`, `Papers.arxiv_2208_12375.firstGEIdx_cons`,
  `Papers.arxiv_2208_12375.firstGEIdx_eq_length_of_none`,
  `Papers.arxiv_2208_12375.firstGEIdx_eq_prefix_len`,
  `Papers.arxiv_2208_12375.firstGEIdx_lt_length_of_some`:
  $0$-based index of the first list element `≥ x`.
- `Papers.arxiv_2208_12375.resGrowth_pivotAlg_coupling`:
  step-by-step correspondence between `resGrowthList a e k` and the `(k, k)` subtriangle of
  `(pivotAlgState a e k).1`.
- `Papers.arxiv_2208_12375.pivotAlgReport_notTnn_of_not_isRestrictedGrowth`,
  `Papers.arxiv_2208_12375.pivotAlgState_snd_eq_none_iff`,
  `Papers.arxiv_2208_12375.pivotAlgReport_tnn_iff_isRestrictedGrowth`:
  halting and active-state equivalences between `resGrowthState` and `pivotAlgReport`.

## Source correspondence

- `main.tex`, Section 3.2 (`main.tex:620-630`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

/-! ### First-element-at-least index helper -/

section FirstGEIdx

variable {R : Type*} [LinearOrder R]

/-- `0`-based index of the first element `y` of `X` satisfying `x ≤ y`, or `X.length` if none. -/
def firstGEIdx (x : R) : List R → ℕ
  | [] => 0
  | y :: ys => if x ≤ y then 0 else 1 + firstGEIdx x ys

lemma firstGEIdx_def (x : R) (X : List R) :
    firstGEIdx x X = match X with
      | [] => 0
      | y :: ys => if x ≤ y then 0 else 1 + firstGEIdx x ys := by
  cases X <;> rfl

@[simp, grind =]
theorem firstGEIdx_nil (x : R) : firstGEIdx x ([] : List R) = 0 := rfl

@[simp, grind =]
theorem firstGEIdx_cons (x y : R) (ys : List R) :
    firstGEIdx x (y :: ys) = if x ≤ y then 0 else 1 + firstGEIdx x ys := rfl

/-- When `removeFirstGE x X = none`, `firstGEIdx x X` equals `X.length`. -/
theorem firstGEIdx_eq_length_of_none {x : R} {X : List R} (h : removeFirstGE x X = none) :
    firstGEIdx x X = X.length := by
  induction X with
  | nil => simp
  | cons y ys ih =>
    have hlt := (removeFirstGE_none_iff x (y :: ys)).mp h
    rw [firstGEIdx_cons, ite_eq_right (not_le_of_gt (hlt y List.mem_cons_self)),
      List.length_cons, ih ((removeFirstGE_none_iff x ys).mpr fun z hz ↦
        hlt z (List.mem_cons_of_mem y hz)), Nat.add_comm]

/-- When `X = pref ++ e' :: suff` with all elements of `pref` strictly below `x` and `x ≤ e'`,
`firstGEIdx x X = pref.length`. -/
theorem firstGEIdx_eq_prefix_len {x e' : R} {X pref suff : List R}
    (h : X = pref ++ e' :: suff) (hpref : ∀ z ∈ pref, z < x) (hle : x ≤ e') :
    firstGEIdx x X = pref.length := by
  subst h
  induction pref with
  | nil => simp [hle]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at hpref
    rw [List.cons_append, firstGEIdx_cons, ite_eq_right (not_le_of_gt hpref.1),
      List.length_cons, ih hpref.2, Nat.add_comm]

/-- When `removeFirstGE x X = some (e', rest)`, `firstGEIdx x X < X.length`. -/
theorem firstGEIdx_lt_length_of_some {x e' : R} {X rest : List R}
    (h : removeFirstGE x X = some (e', rest)) : firstGEIdx x X < X.length := by
  obtain ⟨pref, suff, hX, hpref, hle, _⟩ := (removeFirstGE_eq_some_iff x X e' rest).mp h
  rw [firstGEIdx_eq_prefix_len hX hpref hle, hX]; simp

end FirstGEIdx

/-! ### Coupling between `resGrowthState` and `pivotAlgState` -/

section CouplingInvariant

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma list_ofFn_dropLast_eq {α : Type*} {d m : ℕ} (hd : d = m + 1) {g : Fin d → α}
    {L : List α} (hL : List.ofFn g = L) :
    List.ofFn (fun i : Fin m ↦ g ⟨i.1, by omega⟩) = L.dropLast := by
  subst hL
  refine List.ext_getElem (by simp [List.length_dropLast, hd]) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn, List.getElem_dropLast hi2, List.getElem_ofFn]

private lemma list_ofFn_skip_eq {α : Type*} {d m : ℕ} (hd : d = m + 1) {g : Fin d → α}
    {pref suff : List α} {e' : α} (hL : List.ofFn g = pref ++ e' :: suff) :
    List.ofFn (fun i : Fin m ↦
      if i.1 < pref.length then g ⟨i.1, by omega⟩ else g ⟨i.1 + 1, by omega⟩) =
      pref ++ suff := by
  have hlen : pref.length + 1 + suff.length = m + 1 := by
    have := congrArg List.length hL
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this; omega
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.length_ofFn] at hi1
  simp only [List.length_append] at hi2
  rw [List.getElem_ofFn]; dsimp only
  by_cases hid : i < pref.length
  · rw [ite_eq_left hid, List.getElem_append_left hid]
    have hg := congrArg (fun L : List α ↦ L[i]?) hL
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
      List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons]; omega),
      List.getElem_append_left hid] at hg
    exact Option.some.inj hg
  · rw [ite_eq_right hid, List.getElem_append_right (Nat.le_of_not_lt hid)]
    have hg := congrArg (fun L : List α ↦ L[i + 1]?) hL
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
      List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons]; omega),
      List.getElem_append_right (by omega : pref.length ≤ i + 1)] at hg
    have hsub : i + 1 - pref.length = (i - pref.length) + 1 := by omega
    simp only [hsub, List.getElem_cons_succ, Option.some.injEq] at hg
    exact hg

/-- Core step-by-step coupling invariant between `resGrowthState` and `pivotAlgState`:
for every `k ≤ n`, whenever `resGrowthState a e k` has not halted, `pivotAlgState a e k` has not
halted either, and if `k < n`, the `(k, k)` subtriangle of `(pivotAlgState a e k).1` is an
instance of `(a_{k + ·}, g)` where `List.ofFn g = resGrowthList a e k`. -/
theorem resGrowth_pivotAlg_coupling (a e : Fin n → R) :
    ∀ k ≤ n, (resGrowthState a e k).2 = none →
      (pivotAlgState a e k).2 = none ∧
        (∀ hk : k < n, ∃ g : Fin (n - k) → R,
          List.ofFn g = resGrowthList a e k ∧
          IsTriangleInstance (pivotAlgState a e k).1 ⟨k, hk⟩ ⟨k, hk⟩
            (fun l ↦ a ⟨k + l.1, by have := l.isLt; dsimp only at this; omega⟩) g)
  | 0, _, _ => ⟨rfl, fun h0 ↦ ⟨fun l ↦ e ⟨l.1, by omega⟩, by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp only [resGrowthList_zero, List.getElem_ofFn],
      by simpa [Nat.zero_add] using origArray_isTriangleInstance_zero a e h0⟩⟩
  | k + 1, hk1_le, hnone => by
    have hk : k < n := hk1_le
    have hnone_k := resGrowthState_snd_eq_none_of_le (Nat.le_succ k) hnone
    obtain ⟨hpiv_k, htri_ex⟩ := resGrowth_pivotAlg_coupling a e k hk.le hnone_k
    obtain ⟨g, hg_list, hT⟩ := htri_ex hk
    set A := (pivotAlgState a e k).1
    have hcol_eq : ∀ i : Fin n, ⟨k, hk⟩ ≤ i →
        A i ⟨k, hk⟩ = a ⟨k, hk⟩ - g ⟨i.1 - k, by omega⟩ := fun i hki ↦ by
      have hki' : k ≤ i.1 := hki
      have he := hT.entry_eq (l₁ := ⟨i.1 - k, by dsimp only; omega⟩)
        (l₂ := ⟨0, by dsimp only; omega⟩) (Nat.zero_le _)
      have hi_eq : (⟨(⟨k, hk⟩ : Fin n).1 + (i.1 - k), by dsimp only; omega⟩ : Fin n) = i :=
        Fin.ext (by simp; omega)
      have hk_eq : (⟨(⟨k, hk⟩ : Fin n).1 + 0, by dsimp only; omega⟩ : Fin n) = ⟨k, hk⟩ :=
        Fin.ext (by simp)
      have ha_eq : (⟨k + 0, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by simp)
      rw [hi_eq, hk_eq] at he; simpa [ha_eq] using he
    cases hrem : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) with
    | none =>
      have hlt_all := (removeFirstGE_none_iff _ _).mp hrem
      have hpos : ∀ i : Fin n, ⟨k, hk⟩ ≤ i → 0 < A i ⟨k, hk⟩ := fun i hki ↦ by
        have hki' : k ≤ i.1 := hki
        rw [hcol_eq i hki, sub_pos]
        have hg_mem : g ⟨i.1 - k, by omega⟩ ∈ resGrowthList a e k := by
          rw [← hg_list]; exact List.mem_ofFn.mpr ⟨⟨i.1 - k, by omega⟩, rfl⟩
        exact hlt_all _ hg_mem
      have hscan := (firstNonPosInCol_none_iff A ⟨k, hk⟩).mpr hpos
      have hpiv_step := pivotAlgState_succ_of_firstNonPos_none hpiv_k hk hscan
      have hres_list := resGrowthList_succ_of_removeFirstGE_none hnone_k hk hrem
      refine ⟨by rw [hpiv_step], fun hk1 ↦ ⟨fun l ↦ g ⟨l.1, by omega⟩, ?_, ?_⟩⟩
      · rw [hres_list]; exact list_ofFn_dropLast_eq (by omega) hg_list
      · rw [hpiv_step]
        convert hT.succ hk1 using 2
        exact congrArg a (Fin.ext (by dsimp only; omega))
    | some p =>
      rcases p with ⟨e', rest⟩
      obtain ⟨pref, suff, hX, hpref, hle_e', hrest⟩ :=
        (removeFirstGE_eq_some_iff _ _ _ _).mp hrem
      have hg_len : pref.length + 1 + suff.length = n - k := by
        have := congrArg List.length (hg_list.trans hX)
        simp only [List.length_ofFn, List.length_append, List.length_cons] at this; omega
      let m : Fin n := ⟨k + pref.length, by omega⟩
      have hkm : ⟨k, hk⟩ ≤ m := Fin.le_def.mpr (by simp [m])
      have hg_at : ∀ d : Fin (n - k),
          g d = (pref ++ e' :: suff)[d.1]'(by simp; omega) := fun d ↦ by
        have := congrArg (fun L : List R ↦ L[d.1]?) (hg_list.trans hX)
        rw [List.getElem?_ofFn, dite_eq_left d.isLt,
          List.getElem?_eq_getElem (by simp; omega)] at this
        exact Option.some.inj this
      have habove : ∀ i : Fin n, ⟨k, hk⟩ ≤ i → i < m → 0 < A i ⟨k, hk⟩ := fun i hki him ↦ by
        have hid : i.1 - k < pref.length := by
          simp [m, Fin.lt_def] at him; have : k ≤ i.1 := hki; omega
        have hki' : k ≤ i.1 := hki
        rw [hcol_eq i hki, sub_pos, hg_at ⟨i.1 - k, by omega⟩, List.getElem_append_left hid]
        exact hpref _ (List.getElem_mem hid)
      have hm_eq : A m ⟨k, hk⟩ = a ⟨k, hk⟩ - e' := by
        rw [hcol_eq m hkm, hg_at ⟨m.1 - k, by omega⟩]
        have hidx : m.1 - k = pref.length := by simp [m]
        simp [hidx]
      by_cases heq : e' = a ⟨k, hk⟩
      · have hm_zero : A m ⟨k, hk⟩ = 0 := by rw [hm_eq, heq, sub_self]
        have hscan := ((firstNonPosInCol_some_iff A ⟨k, hk⟩ m).mpr ⟨hkm, hm_zero.le, habove⟩).2
        have htri := (isTriangleInstanceCheck_eq_true_iff A m ⟨k, hk⟩).mpr
          ⟨_, _, hT.restrict_row hkm⟩
        have hpiv_step := pivotAlgState_succ_of_firstNonPos_zero hk hpiv_k hscan hm_zero htri
        have hres_list := resGrowthList_succ_of_removeFirstGE_some_eq hnone_k hk hrem heq
        refine ⟨by rw [hpiv_step], fun hk1 ↦ ⟨fun d ↦ if d.1 < pref.length then
            g ⟨d.1, by omega⟩ else g ⟨d.1 + 1, by omega⟩, ?_, ?_⟩⟩
        · rw [hres_list, hrest]
          exact list_ofFn_skip_eq (by omega) (hg_list.trans hX)
        · rw [hpiv_step]
          have hsub_eq : m.1 - (⟨k, hk⟩ : Fin n).1 = pref.length := by simp [m]
          convert (hT.pivotArray_subtriangle hkm hk1).2 using 2
          · exact congrArg a (Fin.ext (by dsimp only; omega))
          · simp only [hsub_eq]
      · have hlt := lt_of_le_of_ne hle_e' (Ne.symm heq)
        have hsnd := congrArg Prod.snd
          (resGrowthState_succ_of_removeFirstGE_some_lt hnone_k hk hrem hlt)
        rw [hnone] at hsnd; cases hsnd

/-- Halting coupling: whenever `¬ IsRestrictedGrowth a e`, stopping at step `k₀` with
`e' > a k₀` at offset `firstGEIdx (a k₀) (resGrowthList a e k₀.1)` makes
`pivotAlgReport a e = .notTnn (pivotAlgState a e k₀.1).1 m₀ k₀`. -/
theorem pivotAlgReport_notTnn_of_not_isRestrictedGrowth {a e : Fin n → R}
    (hnot : ¬ IsRestrictedGrowth a e) :
    ∃ k₀ m₀ : Fin n, ∃ (e' : R) (rest : List R),
      resGrowthReport a e = k₀.1 + 1 ∧
      k₀ ≤ m₀ ∧
      removeFirstGE (a k₀) (resGrowthList a e k₀.1) = some (e', rest) ∧
      a k₀ < e' ∧
      m₀.1 - k₀.1 = firstGEIdx (a k₀) (resGrowthList a e k₀.1) ∧
      pivotAlgReport a e = .notTnn (pivotAlgState a e k₀.1).1 m₀ k₀ := by
  obtain ⟨k₀, hrep, hnone_all, _, e', rest, hrem, hlt⟩ :=
    exists_step_of_not_isRestrictedGrowth hnot
  have hnone_k0 := hnone_all k₀.1 le_rfl
  obtain ⟨hpiv_k0, htri_ex⟩ := resGrowth_pivotAlg_coupling a e k₀.1 k₀.2.le hnone_k0
  obtain ⟨g, hg_list, hT⟩ := htri_ex k₀.2
  obtain ⟨pref, suff, hX, hpref, hle_e', _⟩ :=
    (removeFirstGE_eq_some_iff _ _ _ _).mp hrem
  have hg_len : pref.length + 1 + suff.length = n - k₀.1 := by
    have := congrArg List.length (hg_list.trans hX)
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this; omega
  let m₀ : Fin n := ⟨k₀.1 + pref.length, by omega⟩
  have hkm : k₀ ≤ m₀ := Fin.le_def.mpr (by simp [m₀])
  set A := (pivotAlgState a e k₀.1).1
  have hcol_eq : ∀ i : Fin n, k₀ ≤ i →
      A i k₀ = a k₀ - g ⟨i.1 - k₀.1, by omega⟩ := fun i hki ↦ by
    have hki' : k₀.1 ≤ i.1 := hki
    have he := hT.entry_eq (l₁ := ⟨i.1 - k₀.1, by dsimp only; omega⟩)
      (l₂ := ⟨0, by dsimp only; omega⟩) (Nat.zero_le _)
    have hi_eq : (⟨(⟨k₀.1, k₀.2⟩ : Fin n).1 + (i.1 - k₀.1), by dsimp only; omega⟩ : Fin n) = i :=
      Fin.ext (by simp; omega)
    have hk_eq : (⟨(⟨k₀.1, k₀.2⟩ : Fin n).1 + 0, by dsimp only; omega⟩ : Fin n) = k₀ :=
      Fin.ext (by simp)
    rw [hi_eq, hk_eq] at he; exact he
  have hg_at : ∀ d : Fin (n - k₀.1),
      g d = (pref ++ e' :: suff)[d.1]'(by simp; omega) := fun d ↦ by
    have := congrArg (fun L : List R ↦ L[d.1]?) (hg_list.trans hX)
    rw [List.getElem?_ofFn, dite_eq_left d.isLt,
      List.getElem?_eq_getElem (by simp; omega)] at this
    exact Option.some.inj this
  have habove : ∀ i : Fin n, k₀ ≤ i → i < m₀ → 0 < A i k₀ := fun i hki him ↦ by
    have hid : i.1 - k₀.1 < pref.length := by
      simp [m₀, Fin.lt_def] at him; have : k₀.1 ≤ i.1 := hki; omega
    have hki' : k₀.1 ≤ i.1 := hki
    rw [hcol_eq i hki, sub_pos, hg_at ⟨i.1 - k₀.1, by omega⟩, List.getElem_append_left hid]
    exact hpref _ (List.getElem_mem hid)
  have hm_neg : A m₀ k₀ < 0 := by
    have hkm' : k₀.1 ≤ m₀.1 := hkm
    rw [hcol_eq m₀ hkm, hg_at ⟨m₀.1 - k₀.1, by omega⟩]
    have hidx : m₀.1 - k₀.1 = pref.length := by simp [m₀]
    simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    exact sub_lt_zero.mpr hlt
  have hscan := ((firstNonPosInCol_some_iff A k₀ m₀).mpr ⟨hkm, hm_neg.le, habove⟩).2
  have hpiv_succ := pivotAlgState_succ_of_firstNonPos_neg k₀.2 hpiv_k0 hscan hm_neg
  have hpiv_n := (pivotAlgState_of_le_of_some k₀.2 (congrArg Prod.snd hpiv_succ)).trans hpiv_succ
  exact ⟨k₀, m₀, e', rest, hrep, hkm, hrem, hlt,
    by simp [m₀, firstGEIdx_eq_prefix_len hX hpref hle_e'],
    (pivotAlgReport_notTnn_iff a e A m₀ k₀).mpr hpiv_n⟩

/-- Active-state equivalence: `(pivotAlgState a e n).2 = none` iff `IsRestrictedGrowth a e`. -/
theorem pivotAlgState_snd_eq_none_iff (a e : Fin n → R) :
    (pivotAlgState a e n).2 = none ↔ IsRestrictedGrowth a e := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨_, m₀, _, _, _, _, _, _, _, hrep⟩ :=
      pivotAlgReport_notTnn_of_not_isRestrictedGrowth hnot
    rw [pivotAlgReport_notTnn_iff] at hrep
    have hs := congrArg Prod.snd hrep
    rw [h] at hs; cases hs
  · intro h
    exact (resGrowth_pivotAlg_coupling a e n le_rfl
      ((isRestrictedGrowth_iff_snd_eq_none a e).mp h)).1

/-- Report equivalence: `pivotAlgReport a e = .tnn (pivotAlgState a e n).1` iff
`IsRestrictedGrowth a e`. -/
theorem pivotAlgReport_tnn_iff_isRestrictedGrowth (a e : Fin n → R) :
    pivotAlgReport a e = .tnn (pivotAlgState a e n).1 ↔ IsRestrictedGrowth a e := by
  rw [pivotAlgReport_tnn_iff, ← pivotAlgState_snd_eq_none_iff]
  exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext rfl h⟩

end CouplingInvariant

end Papers.arxiv_2208_12375
