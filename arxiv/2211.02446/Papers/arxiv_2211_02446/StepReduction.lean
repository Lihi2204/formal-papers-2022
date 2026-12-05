module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_02446.Defs
public import Papers.arxiv_2211_02446.StepFunctions

/-!
# Step-Function Reductions for Symmetrized Coherent Families

This module establishes the two analytic reduction propositions linking symmetrized
bounded-cardinality coherent families `\mathcal{C}'(n, m)` to the step-function classes
`\Lambda(n)` and `\Lambda^\delta(n)` for Stanisław Cichomski and Adam Osękowski,
*"Contradictory predictions with multiple agents"* (`arXiv:2211.02446v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».prop_lamb`: reduction from symmetrized coherent families
  `\mathcal{C}'(n, m)` to step-function pairs in `\Lambda(n)`.
- `Papers.«arxiv-2211.02446».prop_lambDelta`: reduction from `\Lambda(n)` to the gap-free
  and tight-threshold subclass `\Lambda^\delta(n)`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 2, Proposition 2.5 (`\label{LAMB}`): `prop_lamb`.
  - Section 2, Proposition 2.6 (`\label{LAMBdelta}`): `prop_lambDelta`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Block Construction for `prop_lamb` -/

section BlockConstruction

private structure StepBlock where
  len : ℝ
  hVal : ℝ
  lVal : ℝ
  len_pos : 0 < len
  l_nonneg : 0 ≤ lVal
  l_le_half : lVal ≤ 1 / 2
  half_le_h : 1 / 2 ≤ hVal
  h_le_one : hVal ≤ 1

private noncomputable def evalBlocks : List StepBlock → ℝ → ℝ × ℝ
  | [], _ => (1 / 2, 1 / 2)
  | b :: bs, x => if x < b.len then (b.hVal, b.lVal) else evalBlocks bs (x - b.len)

private lemma evalBlocks_bounds (bs : List StepBlock) (x : ℝ) :
    0 ≤ (evalBlocks bs x).2 ∧ (evalBlocks bs x).2 ≤ 1 / 2 ∧
      1 / 2 ≤ (evalBlocks bs x).1 ∧ (evalBlocks bs x).1 ≤ 1 := by
  induction bs generalizing x with
  | nil =>
      simp [evalBlocks]
      norm_num
  | cons b bs ih =>
      rw [evalBlocks]
      split_ifs
      · exact ⟨b.l_nonneg, b.l_le_half, b.half_le_h, b.h_le_one⟩
      · exact ih (x - b.len)

private lemma evalBlocks_common_grid (bs : List StepBlock) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      (∀ r : Fin m, ∃ cH cL,
        ∀ x ∈ Set.Ico (t r.castSucc) (t r.succ),
          (evalBlocks bs x).1 = cH ∧ (evalBlocks bs x).2 = cL) ∧
      (∃ cH cL, ∀ x ∈ Set.Ici (t (Fin.last m)),
        (evalBlocks bs x).1 = cH ∧ (evalBlocks bs x).2 = cL) := by
  induction bs with
  | nil =>
      refine ⟨0, fun _ ↦ 0, fun i j hij ↦ absurd hij (by omega), rfl,
        fun r ↦ Fin.elim0 r, 1 / 2, 1 / 2, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | cons b bs ih =>
      obtain ⟨m, t, ht_mono, ht0, hstep, cH_inf, cL_inf, htail⟩ := ih
      let t' : Fin (m + 2) → ℝ := Fin.cases 0 (fun i ↦ b.len + t i)
      have ht'_mono : StrictMono t' := by
        intro i j hij
        induction i using Fin.cases with
        | zero =>
            induction j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j' =>
                simp only [t', Fin.cases_zero, Fin.cases_succ]
                have hj0 : 0 ≤ t j' := ht0 ▸ ht_mono.monotone (Fin.zero_le j')
                linarith [b.len_pos]
        | succ i' =>
            induction j using Fin.cases with
            | zero => exact absurd hij (Fin.not_lt_zero _)
            | succ j' =>
                simp only [t', Fin.cases_succ]
                linarith [ht_mono (Fin.succ_lt_succ_iff.mp hij)]
      refine ⟨m + 1, t', ht'_mono, rfl, fun r ↦ ?_, cH_inf, cL_inf, fun x hx ↦ ?_⟩
      · induction r using Fin.cases with
        | zero =>
            refine ⟨b.hVal, b.lVal, fun x hx ↦ ?_⟩
            have h0 : t' (Fin.castSucc 0) = 0 := rfl
            have h1 : t' (Fin.succ 0) = b.len := by
              change Fin.cases (0 : ℝ) (fun i ↦ b.len + t i) (0 : Fin (m + 1)).succ = b.len
              rw [Fin.cases_succ, ht0, add_zero]
            rw [h0, h1, Set.mem_Ico] at hx
            simp [evalBlocks, hx.2]
        | succ r' =>
            obtain ⟨cH, cL, hc⟩ := hstep r'
            refine ⟨cH, cL, fun x hx ↦ ?_⟩
            have hcs : t' r'.succ.castSucc = b.len + t r'.castSucc := by
              rw [Fin.castSucc_succ]
              exact Fin.cases_succ r'.castSucc
            have hsc : t' r'.succ.succ = b.len + t r'.succ :=
              Fin.cases_succ r'.succ
            rw [hcs, hsc, Set.mem_Ico] at hx
            have h0 : 0 ≤ t r'.castSucc := ht0 ▸ ht_mono.monotone (Fin.zero_le r'.castSucc)
            have hle : b.len ≤ x := by linarith [hx.1]
            have hnot : ¬ x < b.len := not_lt.mpr hle
            have hmem : x - b.len ∈ Set.Ico (t r'.castSucc) (t r'.succ) :=
              ⟨by linarith [hx.1], by linarith [hx.2]⟩
            simp only [evalBlocks, hnot, ↓reduceIte]
            exact hc (x - b.len) hmem
      · have hlast : t' (Fin.last (m + 1)) = b.len + t (Fin.last m) := by
          rw [← Fin.succ_last m]
          exact Fin.cases_succ (Fin.last m)
        rw [hlast, Set.mem_Ici] at hx
        have h0 : 0 ≤ t (Fin.last m) := ht0 ▸ ht_mono.monotone (Fin.zero_le (Fin.last m))
        have hle : b.len ≤ x := by linarith
        have hnot : ¬ x < b.len := not_lt.mpr hle
        simp only [evalBlocks, hnot, ↓reduceIte]
        exact htail (x - b.len) (by change t (Fin.last m) ≤ x - b.len; linarith)

private lemma isRightContStepFun_evalBlocks_fst (bs : List StepBlock) :
    IsRightContStepFun (fun x ↦ (evalBlocks bs x).1) := by
  obtain ⟨m, t, ht_mono, ht0, hstep, cH_inf, _, htail⟩ := evalBlocks_common_grid bs
  exact ⟨m, t, ht_mono, ht0,
    fun r ↦ let ⟨cH, _, hc⟩ := hstep r; ⟨cH, fun x hx ↦ (hc x hx).1⟩,
    ⟨cH_inf, fun x hx ↦ (htail x hx).1⟩⟩

private lemma isRightContStepFun_evalBlocks_snd (bs : List StepBlock) :
    IsRightContStepFun (fun x ↦ (evalBlocks bs x).2) := by
  obtain ⟨m, t, ht_mono, ht0, hstep, _, cL_inf, htail⟩ := evalBlocks_common_grid bs
  exact ⟨m, t, ht_mono, ht0,
    fun r ↦ let ⟨_, cL, hc⟩ := hstep r; ⟨cL, fun x hx ↦ (hc x hx).2⟩,
    ⟨cL_inf, fun x hx ↦ (htail x hx).2⟩⟩

private lemma list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf a (List.mem_cons_self))
        (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))

private lemma volume_evalBlocks (bs : List StepBlock) (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hP : ¬ P (1 / 2, 1 / 2)) :
    volume {x : ℝ | 0 ≤ x ∧ P (evalBlocks bs x)} =
      ENNReal.ofReal (bs.map fun b ↦ if P (b.hVal, b.lVal) then b.len else 0).sum := by
  classical
  induction bs with
  | nil =>
      have hempty : {x : ℝ | 0 ≤ x ∧ P (evalBlocks [] x)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hP hx.2
      rw [hempty]
      simp
  | cons b bs ih =>
      let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ P (evalBlocks (b :: bs) x)}
      let S₁ : Set ℝ := S ∩ Set.Ico 0 b.len
      let S₂ : Set ℝ := S ∩ Set.Ici b.len
      have hS_eq : S = S₁ ∪ S₂ := by
        ext x
        simp only [S, S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Ico, Set.mem_Ici]
        constructor
        · rintro ⟨hx0, hxP⟩
          by_cases hlt : x < b.len
          · exact Or.inl ⟨⟨hx0, hxP⟩, hx0, hlt⟩
          · exact Or.inr ⟨⟨hx0, hxP⟩, not_lt.mp hlt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint S₁ S₂ :=
        Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ hx1.2.not_ge hx2
      have hS₁_eq : S₁ = if P (b.hVal, b.lVal) then Set.Ico 0 b.len else ∅ := by
        ext x
        split_ifs with hPb
        · simp only [S₁, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
          constructor
          · rintro ⟨_, hx⟩
            exact hx
          · rintro ⟨hx0, hlt⟩
            refine ⟨⟨hx0, ?_⟩, hx0, hlt⟩
            simpa [evalBlocks, hlt] using hPb
        · simp only [S₁, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨_, hxP⟩ _ hlt
          simp only [evalBlocks, hlt, ↓reduceIte] at hxP
          exact hPb hxP
      have hS₁_meas : MeasurableSet S₁ := by
        rw [hS₁_eq]
        split_ifs
        · exact measurableSet_Ico
        · exact MeasurableSet.empty
      have hS₁_vol : volume S₁ =
          ENNReal.ofReal (if P (b.hVal, b.lVal) then b.len else 0) := by
        rw [hS₁_eq]
        split_ifs
        · rw [Real.volume_Ico, sub_zero]
        · simp
      have hS₂_eq : S₂ = (fun x ↦ x + (-b.len)) ⁻¹' {y : ℝ | 0 ≤ y ∧ P (evalBlocks bs y)} := by
        ext x
        simp only [S₂, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici,
          Set.mem_preimage, ← sub_eq_add_neg]
        constructor
        · rintro ⟨⟨_, hxP⟩, hle⟩
          have hnot : ¬ x < b.len := not_lt.mpr hle
          simp only [evalBlocks, hnot, ↓reduceIte] at hxP
          exact ⟨sub_nonneg.mpr hle, hxP⟩
        · rintro ⟨hsub, hxP⟩
          have hle : b.len ≤ x := sub_nonneg.mp hsub
          have hnot : ¬ x < b.len := not_lt.mpr hle
          refine ⟨⟨b.len_pos.le.trans hle, ?_⟩, hle⟩
          simpa [evalBlocks, hnot] using hxP
      have hS₂_vol : volume S₂ = volume {y : ℝ | 0 ≤ y ∧ P (evalBlocks bs y)} := by
        rw [hS₂_eq]
        exact measure_preimage_add_right volume (-b.len) _
      have hhead_nn : 0 ≤ (if P (b.hVal, b.lVal) then b.len else 0) := by
        split_ifs
        · exact b.len_pos.le
        · exact le_rfl
      have htail_nn : 0 ≤ (bs.map fun b ↦ if P (b.hVal, b.lVal) then b.len else 0).sum := by
        refine list_map_sum_nonneg bs _ fun c _ ↦ ?_
        split_ifs
        · exact c.len_pos.le
        · exact le_rfl
      change volume S = _
      rw [hS_eq, measure_union' hdisj hS₁_meas, hS₁_vol, hS₂_vol, ih]
      simp only [List.map_cons, List.sum_cons]
      exact (ENNReal.ofReal_add hhead_nn htail_nn).symm

private lemma volume_real_evalBlocks (bs : List StepBlock) (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hP : ¬ P (1 / 2, 1 / 2)) :
    volume.real {x : ℝ | 0 ≤ x ∧ P (evalBlocks bs x)} =
      (bs.map fun b ↦ if P (b.hVal, b.lVal) then b.len else 0).sum := by
  have hnn : 0 ≤ (bs.map fun b ↦ if P (b.hVal, b.lVal) then b.len else 0).sum := by
    refine list_map_sum_nonneg bs _ fun c _ ↦ ?_
    split_ifs
    · exact c.len_pos.le
    · exact le_rfl
  rw [measureReal_def, volume_evalBlocks bs P hP, ENNReal.toReal_ofReal hnn]

@[reducible]
private noncomputable def ungluedBlock (p : ℝ) (hp : 0 < p) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    StepBlock where
  len := p
  hVal := max v (1 / 2)
  lVal := min v (1 / 2)
  len_pos := hp
  l_nonneg := le_min hv.1 (by norm_num)
  l_le_half := min_le_right _ _
  half_le_h := le_max_right _ _
  h_le_one := max_le hv.2 (by norm_num)

private lemma ungluedBlock_not_gap {p : ℝ} {hp : 0 < p} {v : ℝ} {hv : v ∈ Set.Icc (0 : ℝ) 1}
    {δ : ℝ} (hδ : 1 / 2 < δ) :
    ¬ ((ungluedBlock p hp v hv).lVal + δ ≤ (ungluedBlock p hp v hv).hVal) := by
  rw [not_le]
  rcases le_total v (1 / 2) with hle | hle
  · have h1 : (ungluedBlock p hp v hv).lVal = v := min_eq_left hle
    have h2 : (ungluedBlock p hp v hv).hVal = 1 / 2 := max_eq_right hle
    linarith [hv.1]
  · have h1 : (ungluedBlock p hp v hv).lVal = 1 / 2 := min_eq_right hle
    have h2 : (ungluedBlock p hp v hv).hVal = v := max_eq_left hle
    linarith [hv.2]

private lemma ungluedBlock_half_sum_le (p : ℝ) (hp : 0 < p) (v : ℝ)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (if 1 / 2 < (ungluedBlock p hp v hv).hVal then (ungluedBlock p hp v hv).len else 0) +
      (if (ungluedBlock p hp v hv).lVal < 1 / 2 then (ungluedBlock p hp v hv).len else 0) ≤
      p := by
  change (if 1 / 2 < max v (1 / 2) then p else 0) + (if min v (1 / 2) < 1 / 2 then p else 0) ≤ p
  simp only [lt_max_iff, lt_self_iff_false, or_false, min_lt_iff]
  split_ifs <;> linarith

private lemma ungluedBlock_eq_sum {p : ℝ} {hp : 0 < p} {v : ℝ} {hv : v ∈ Set.Icc (0 : ℝ) 1}
    {y : ℝ} (hy : y ≠ 1 / 2) :
    (if (ungluedBlock p hp v hv).hVal = y then (ungluedBlock p hp v hv).len else 0) +
      (if (ungluedBlock p hp v hv).lVal = y then (ungluedBlock p hp v hv).len else 0) =
      if v = y then p else 0 := by
  change (if max v (1 / 2) = y then p else 0) + (if min v (1 / 2) = y then p else 0) =
    if v = y then p else 0
  by_cases h12 : (1 / 2 : ℝ) = y
  · exact absurd h12.symm hy
  · rcases lt_trichotomy v (1 / 2) with hlt | rfl | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le]
      split_ifs <;> ring
    · rw [max_self, min_self]
      split_ifs
      ring
    · rw [max_eq_left hgt.le, min_eq_right hgt.le]
      split_ifs <;> ring

private noncomputable def pickGluedPair {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) (δ : ℝ)
    (h : δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) ()) : Fin n × Fin n := by
  classical
  have hex := (le_maxDiff_iff hn (fun j (_ : Unit) ↦ u j) () δ).mp h
  exact if u hex.choose_spec.choose ≤ u hex.choose then
    (hex.choose, hex.choose_spec.choose)
  else
    (hex.choose_spec.choose, hex.choose)

private lemma pickGluedPair_spec {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) (δ : ℝ)
    (h : δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) ()) :
    (pickGluedPair hn u δ h).1 ≠ (pickGluedPair hn u δ h).2 ∧
      u (pickGluedPair hn u δ h).2 + δ ≤ u (pickGluedPair hn u δ h).1 := by
  classical
  dsimp only [pickGluedPair]
  set hex := (le_maxDiff_iff hn (fun j (_ : Unit) ↦ u j) () δ).mp h
  have hij_lt : hex.choose < hex.choose_spec.choose := hex.choose_spec.choose_spec.1
  have hij_δ : δ ≤ |u hex.choose - u hex.choose_spec.choose| := hex.choose_spec.choose_spec.2
  split_ifs with hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hij_δ
    exact ⟨hij_lt.ne, by linarith⟩
  · have hlt : u hex.choose < u hex.choose_spec.choose := lt_of_not_ge hle
    rw [abs_of_neg (sub_neg.mpr hlt)] at hij_δ
    exact ⟨hij_lt.ne.symm, by linarith⟩

private noncomputable def blocksOfTuple (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 1 / 2 < δ)
    (u : Fin n → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : 0 < p) :
    List StepBlock := by
  classical
  exact
    if h : δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) () then
      let pr := pickGluedPair hn u δ h
      have hgap := (pickGluedPair_spec hn u δ h).2
      have hi₁_ge : 1 / 2 ≤ u pr.1 := by linarith [(hu pr.2).1]
      have hi₂_le : u pr.2 ≤ 1 / 2 := by linarith [(hu pr.1).2]
      let glued : StepBlock :=
        ⟨p, u pr.1, u pr.2, hp, (hu pr.2).1, hi₂_le, hi₁_ge, (hu pr.1).2⟩
      let rest := ((Finset.univ.erase pr.1).erase pr.2).attach.toList.map
        fun s ↦ ungluedBlock p hp (u s.1) (hu s.1)
      glued :: rest
    else
      (Finset.univ : Finset (Fin n)).attach.toList.map
        fun s ↦ ungluedBlock p hp (u s.1) (hu s.1)

private lemma sum_toList_attach {α : Type*} (s : Finset α) (f : {x // x ∈ s} → ℝ) :
    (s.attach.toList.map f).sum = ∑ x ∈ s.attach, f x := by
  simp

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

private lemma blocksOfTuple_half_sum_le (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 1 / 2 < δ)
    (u : Fin n → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : 0 < p) :
    ((blocksOfTuple n hn δ hδ u hu p hp).map
        fun b ↦ if 1 / 2 < b.hVal then b.len else 0).sum +
      ((blocksOfTuple n hn δ hδ u hu p hp).map
        fun b ↦ if b.lVal < 1 / 2 then b.len else 0).sum ≤
      (n : ℝ) * p := by
  classical
  rw [blocksOfTuple]
  split_ifs with h
  · set pr := pickGluedPair hn u δ h
    have hi₁₂ : pr.1 ≠ pr.2 := (pickGluedPair_spec hn u δ h).1
    let Srest : Finset (Fin n) := (Finset.univ.erase pr.1).erase pr.2
    have hcard : Srest.card + 2 = n := by
      have hi₂_mem : pr.2 ∈ Finset.univ.erase pr.1 :=
        Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
      omega
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      sum_toList_attach]
    have hrest_le :
        (∑ s ∈ Srest.attach,
          if 1 / 2 < (ungluedBlock p hp (u s.1) (hu s.1)).hVal then
            (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) +
        (∑ s ∈ Srest.attach,
          if (ungluedBlock p hp (u s.1) (hu s.1)).lVal < 1 / 2 then
            (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) ≤
        (Srest.card : ℝ) * p := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s ∈ Srest.attach,
            ((if 1 / 2 < (ungluedBlock p hp (u s.1) (hu s.1)).hVal then
                (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) +
              (if (ungluedBlock p hp (u s.1) (hu s.1)).lVal < 1 / 2 then
                (ungluedBlock p hp (u s.1) (hu s.1)).len else 0))
          ≤ ∑ _s ∈ Srest.attach, p :=
              Finset.sum_le_sum fun s _ ↦ ungluedBlock_half_sum_le p hp (u s.1) (hu s.1)
        _ = (Srest.card : ℝ) * p := by simp
    have hglued_le :
        (if 1 / 2 < u pr.1 then p else 0) + (if u pr.2 < 1 / 2 then p else 0) ≤ 2 * p := by
      have h1 : (if 1 / 2 < u pr.1 then p else 0) ≤ p := by split_ifs <;> linarith
      have h2 : (if u pr.2 < 1 / 2 then p else 0) ≤ p := by split_ifs <;> linarith
      linarith
    have hn_eq : ((Srest.card : ℝ) + 2) * p = (n : ℝ) * p := by
      have : (Srest.card : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hcard
      rw [this]
    linarith
  · simp only [List.map_map, Function.comp_def, sum_toList_attach, ← Finset.sum_add_distrib]
    calc ∑ s ∈ (Finset.univ : Finset (Fin n)).attach,
          ((if 1 / 2 < (ungluedBlock p hp (u s.1) (hu s.1)).hVal then
              (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) +
            (if (ungluedBlock p hp (u s.1) (hu s.1)).lVal < 1 / 2 then
              (ungluedBlock p hp (u s.1) (hu s.1)).len else 0))
        ≤ ∑ _s ∈ (Finset.univ : Finset (Fin n)).attach, p :=
            Finset.sum_le_sum fun s _ ↦ ungluedBlock_half_sum_le p hp (u s.1) (hu s.1)
      _ = (n : ℝ) * p := by simp

private lemma blocksOfTuple_gap_sum (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 1 / 2 < δ)
    (u : Fin n → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : 0 < p) :
    ((blocksOfTuple n hn δ hδ u hu p hp).map
        fun b ↦ if b.lVal + δ ≤ b.hVal then b.len else 0).sum =
      if δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) () then p else 0 := by
  classical
  rw [blocksOfTuple]
  split_ifs with h
  · set pr := pickGluedPair hn u δ h
    have hgap : u pr.2 + δ ≤ u pr.1 := (pickGluedPair_spec hn u δ h).2
    simp only [List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, sum_toList_attach]
    have hrest0 :
        ∑ s ∈ ((Finset.univ.erase pr.1).erase pr.2).attach,
          (if (ungluedBlock p hp (u s.1) (hu s.1)).lVal + δ ≤
              (ungluedBlock p hp (u s.1) (hu s.1)).hVal then
            (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      exact ite_eq_right_iff.mpr fun hle ↦
        absurd hle (ungluedBlock_not_gap (p := p) (hp := hp) (v := u s.1) (hv := hu s.1) hδ)
    rw [hrest0, add_zero, ite_eq_left_iff.mpr fun hnot ↦ absurd hgap hnot]
  · simp only [List.map_map, Function.comp_def, sum_toList_attach]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hle ↦
      absurd hle (ungluedBlock_not_gap (p := p) (hp := hp) (v := u s.1) (hv := hu s.1) hδ)

private lemma blocksOfTuple_eq_sum (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 1 / 2 < δ)
    (u : Fin n → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : 0 < p)
    {y : ℝ} (hy : y ≠ 1 / 2) :
    ((blocksOfTuple n hn δ hδ u hu p hp).map
        fun b ↦ if b.hVal = y then b.len else 0).sum +
      ((blocksOfTuple n hn δ hδ u hu p hp).map
        fun b ↦ if b.lVal = y then b.len else 0).sum =
      ∑ s : Fin n, if u s = y then p else 0 := by
  classical
  rw [blocksOfTuple]
  split_ifs with h
  · set pr := pickGluedPair hn u δ h
    have hi₁₂ : pr.1 ≠ pr.2 := (pickGluedPair_spec hn u δ h).1
    let Srest : Finset (Fin n) := (Finset.univ.erase pr.1).erase pr.2
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      sum_toList_attach]
    have hrest_eq :
        (∑ s ∈ Srest.attach,
          if (ungluedBlock p hp (u s.1) (hu s.1)).hVal = y then
            (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) +
        (∑ s ∈ Srest.attach,
          if (ungluedBlock p hp (u s.1) (hu s.1)).lVal = y then
            (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) =
        ∑ s ∈ Srest, if u s = y then p else 0 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s ∈ Srest.attach,
            ((if (ungluedBlock p hp (u s.1) (hu s.1)).hVal = y then
                (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) +
              (if (ungluedBlock p hp (u s.1) (hu s.1)).lVal = y then
                (ungluedBlock p hp (u s.1) (hu s.1)).len else 0))
          = ∑ s ∈ Srest.attach, (if u s.1 = y then p else 0) :=
              Finset.sum_congr rfl fun s _ ↦ ungluedBlock_eq_sum hy
        _ = ∑ s ∈ Srest, if u s = y then p else 0 :=
              Finset.sum_attach Srest fun s ↦ if u s = y then p else 0
    have hi₂_mem : pr.2 ∈ Finset.univ.erase pr.1 :=
      Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ _⟩
    have hsplit : ∑ s : Fin n, (if u s = y then p else 0) =
        (if u pr.1 = y then p else 0) + (if u pr.2 = y then p else 0) +
          ∑ s ∈ Srest, (if u s = y then p else 0) := by
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ if u s = y then p else 0)
        (Finset.mem_univ pr.1)]
      rw [← Finset.add_sum_erase (Finset.univ.erase pr.1) (fun s ↦ if u s = y then p else 0)
        hi₂_mem]
      ring
    linarith
  · simp only [List.map_map, Function.comp_def, sum_toList_attach, ← Finset.sum_add_distrib]
    calc ∑ s ∈ (Finset.univ : Finset (Fin n)).attach,
          ((if (ungluedBlock p hp (u s.1) (hu s.1)).hVal = y then
              (ungluedBlock p hp (u s.1) (hu s.1)).len else 0) +
            (if (ungluedBlock p hp (u s.1) (hu s.1)).lVal = y then
              (ungluedBlock p hp (u s.1) (hu s.1)).len else 0))
        = ∑ s ∈ (Finset.univ : Finset (Fin n)).attach, (if u s.1 = y then p else 0) :=
            Finset.sum_congr rfl fun s _ ↦ ungluedBlock_eq_sum hy
      _ = ∑ s : Fin n, if u s = y then p else 0 :=
            Finset.sum_attach Finset.univ fun s ↦ if u s = y then p else 0

private def tupleAtom {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (A : Set Ω)
    (u : Fin n → ℝ) : Set Ω :=
  {ω | ∀ j, X j ω = u j} ∩ A

private lemma measurableSet_tupleAtom {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) {A : Set Ω} (hA : MeasurableSet A)
    (u : Fin n → ℝ) :
    MeasurableSet (tupleAtom X A u) := by
  have heq : {ω | ∀ j, X j ω = u j} = ⋂ j : Fin n, (X j) ⁻¹' {u j} := by
    ext ω
    simp
  rw [tupleAtom, heq]
  exact (MeasurableSet.iInter fun j ↦ (hX j) (measurableSet_singleton (u j))).inter hA

private lemma pairwiseDisjoint_tupleAtom {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (A : Set Ω)
    (U : Finset (Fin n → ℝ)) :
    Set.Pairwise (U : Set (Fin n → ℝ))
      (fun u v ↦ Disjoint (tupleAtom X A u) (tupleAtom X A v)) := by
  intro u _ v _ huv
  rw [Set.disjoint_left]
  intro ω ⟨hu, _⟩ ⟨hv, _⟩
  apply huv
  ext j
  exact (hu j).symm.trans (hv j)

/-- Reduction from symmetrized bounded-cardinality coherent families `\mathcal{C}'(n, m)` to
analytic step-function pairs `\Lambda(n)`. -/
theorem prop_lamb {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 1 / 2 < δ) :
    symmProbSup n δ ≤ lambdaProbSup n δ := by
  classical
  refine csSup_le (symmProbSup_nonempty n δ) ?_
  rintro r ⟨Ω, mΩ, P, hprob, m, _, X, A, hSymm, rfl⟩
  obtain ⟨hW, hCard, hPA, hSymmEq⟩ := hSymm
  have hA_meas : MeasurableSet A := hW.choose_spec.2.2.1
  have hCoh : IsCoherent P X := ⟨hW.choose, A, hW.choose_spec⟩
  have hX_meas : ∀ j, Measurable (X j) := hCoh.measurable
  choose S _ hS_mem using hCard
  let piS : Finset (Fin n → ℝ) := Fintype.piFinset S
  let U : Finset (Fin n → ℝ) := piS.filter (fun u ↦ 0 < P.real (tupleAtom X A u))
  have hzero_of_not_mem : ∀ u ∈ piS, u ∉ U → P.real (tupleAtom X A u) = 0 := by
    intro u hu hnot
    simp only [U, Finset.mem_filter, hu, true_and, not_lt] at hnot
    exact le_antisymm hnot measureReal_nonneg
  have hsum_filter_eq : ∀ (q : (Fin n → ℝ) → Prop) [DecidablePred q],
      ∑ u ∈ piS.filter q, P.real (tupleAtom X A u) =
        ∑ u ∈ U.filter q, P.real (tupleAtom X A u) := by
    intro q _
    have hsub : U.filter q ⊆ piS.filter q :=
      Finset.filter_subset_filter q (Finset.filter_subset _ piS)
    rw [← Finset.sum_sdiff hsub]
    have h0 : ∑ u ∈ piS.filter q \ U.filter q, P.real (tupleAtom X A u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, not_and] at hu
      exact hzero_of_not_mem u hu.1.1 (fun hU ↦ hu.2 hU hu.1.2)
    rw [h0, zero_add]
  have hA_biUnion : (⋃ u ∈ piS, tupleAtom X A u) = A := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, tupleAtom, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, _, hωA⟩
      exact hωA
    · intro hωA
      refine ⟨fun j ↦ X j ω, Fintype.mem_piFinset.mpr fun j ↦ hS_mem j ω, fun _ ↦ rfl, hωA⟩
  have hU_sum : ∑ u ∈ U, P.real (tupleAtom X A u) = 1 / 2 := by
    have hpi_sum : ∑ u ∈ piS, P.real (tupleAtom X A u) = P.real A := by
      conv_rhs => rw [← hA_biUnion]
      rw [measureReal_biUnion_finset (pairwiseDisjoint_tupleAtom X A piS)
        (fun u _ ↦ measurableSet_tupleAtom hX_meas hA_meas u)]
    have hU_eq : ∑ u ∈ U, P.real (tupleAtom X A u) = ∑ u ∈ piS, P.real (tupleAtom X A u) := by
      simpa using (hsum_filter_eq (fun _ ↦ True)).symm
    rw [hU_eq, hpi_sum, measureReal_def, hPA]
    norm_num
  have hU_Icc : ∀ u ∈ U, ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    have hpos : 0 < P.real (tupleAtom X A u) := (Finset.mem_filter.mp hu).2
    have hne0 : P (tupleAtom X A u) ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have hae : ∀ᵐ ω ∂P, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hCoh.ae_mem_Icc
    have hnull : P {ω | ¬ ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hae
    have hex : ∃ ω ∈ tupleAtom X A u, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra! hnot
      have hsub : tupleAtom X A u ⊆ {ω | ¬ ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1} := by
        intro ω hω
        simpa using hnot ω hω
      exact hne0 (measure_mono_null hsub hnull)
    obtain ⟨ω, ⟨hωu, _⟩, hωIcc⟩ := hex
    intro j
    rw [← hωu j]
    exact hωIcc j
  let bs : List StepBlock := U.attach.toList.flatMap fun ⟨u, hu⟩ ↦
    blocksOfTuple n hn δ hδ u (hU_Icc u hu) (P.real (tupleAtom X A u))
      (Finset.mem_filter.mp hu).2
  let H : ℝ → ℝ := fun x ↦ (evalBlocks bs x).1
  let L : ℝ → ℝ := fun x ↦ (evalBlocks bs x).2
  have hHL_pair : IsLambdaPair n H L := by
    refine ⟨fun x _ ↦ evalBlocks_bounds bs x, isRightContStepFun_evalBlocks_fst bs,
      isRightContStepFun_evalBlocks_snd bs, ?_, fun y hy ↦ ?_⟩
    · have hH_vol : volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} =
          ENNReal.ofReal (bs.map fun b ↦ if 1 / 2 < b.hVal then b.len else 0).sum :=
        volume_evalBlocks bs (fun p ↦ 1 / 2 < p.1) (lt_irrefl _)
      have hL_vol : volume {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} =
          ENNReal.ofReal (bs.map fun b ↦ if b.lVal < 1 / 2 then b.len else 0).sum :=
        volume_evalBlocks bs (fun p ↦ p.2 < 1 / 2) (lt_irrefl _)
      have hH_nn : 0 ≤ (bs.map fun b ↦ if 1 / 2 < b.hVal then b.len else 0).sum :=
        list_map_sum_nonneg bs _ fun b _ ↦ by split_ifs <;> [exact b.len_pos.le; exact le_rfl]
      have hL_nn : 0 ≤ (bs.map fun b ↦ if b.lVal < 1 / 2 then b.len else 0).sum :=
        list_map_sum_nonneg bs _ fun b _ ↦ by split_ifs <;> [exact b.len_pos.le; exact le_rfl]
      have hsum_le :
          (bs.map fun b ↦ if 1 / 2 < b.hVal then b.len else 0).sum +
            (bs.map fun b ↦ if b.lVal < 1 / 2 then b.len else 0).sum ≤
            (n : ℝ) / 2 := by
        simp only [bs, sum_map_flatMap, sum_toList_attach]
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ U.attach,
              (((blocksOfTuple n hn δ hδ u.1 (hU_Icc u.1 u.2)
                  (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2).map
                  fun b ↦ if 1 / 2 < b.hVal then b.len else 0).sum +
                ((blocksOfTuple n hn δ hδ u.1 (hU_Icc u.1 u.2)
                  (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2).map
                  fun b ↦ if b.lVal < 1 / 2 then b.len else 0).sum)
            ≤ ∑ u ∈ U.attach, (n : ℝ) * P.real (tupleAtom X A u.1) :=
                Finset.sum_le_sum fun u _ ↦
                  blocksOfTuple_half_sum_le n hn δ hδ u.1 (hU_Icc u.1 u.2)
                    (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2
          _ = (n : ℝ) * ∑ u ∈ U.attach, P.real (tupleAtom X A u.1) :=
                (Finset.mul_sum _ _ _).symm
          _ = (n : ℝ) * ∑ u ∈ U, P.real (tupleAtom X A u) := by
                rw [Finset.sum_attach U (fun u ↦ P.real (tupleAtom X A u))]
          _ = (n : ℝ) / 2 := by
                rw [hU_sum]
                ring
      rw [hH_vol, hL_vol, ← ENNReal.ofReal_add hH_nn hL_nn]
      have hn_div : (n : ℝ≥0∞) / 2 = ENNReal.ofReal ((n : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      rw [hn_div]
      exact ENNReal.ofReal_le_ofReal hsum_le
    · by_cases hyhalf : y = 1 / 2
      · subst hyhalf
        norm_num
      · have hy1half : 1 - y ≠ 1 / 2 := fun h ↦ hyhalf (by linarith)
        have hval_sum : ∀ z : ℝ, z ≠ 1 / 2 →
            volume.real {x : ℝ | 0 ≤ x ∧ H x = z} +
              volume.real {x : ℝ | 0 ≤ x ∧ L x = z} =
              ∑ i : Fin n, P.real ({ω | X i ω = z} ∩ A) := by
          intro z hz
          rw [volume_real_evalBlocks bs (fun p ↦ p.1 = z) (Ne.symm hz),
            volume_real_evalBlocks bs (fun p ↦ p.2 = z) (Ne.symm hz)]
          simp only [bs, sum_map_flatMap, sum_toList_attach]
          rw [← Finset.sum_add_distrib]
          have h1 :
              ∑ u ∈ U.attach,
                (((blocksOfTuple n hn δ hδ u.1 (hU_Icc u.1 u.2)
                    (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2).map
                    fun b ↦ if b.hVal = z then b.len else 0).sum +
                  ((blocksOfTuple n hn δ hδ u.1 (hU_Icc u.1 u.2)
                    (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2).map
                    fun b ↦ if b.lVal = z then b.len else 0).sum) =
              ∑ u ∈ U.attach, ∑ s : Fin n, if u.1 s = z then P.real (tupleAtom X A u.1) else 0 :=
            Finset.sum_congr rfl fun u _ ↦ blocksOfTuple_eq_sum n hn δ hδ u.1 (hU_Icc u.1 u.2)
              (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2 hz
          rw [h1, Finset.sum_attach U (fun u ↦ ∑ s : Fin n,
            if u s = z then P.real (tupleAtom X A u) else 0), Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hset : {ω | X i ω = z} ∩ A =
              ⋃ u ∈ piS.filter (fun u ↦ u i = z), tupleAtom X A u := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
              Finset.mem_filter, exists_prop, tupleAtom]
            constructor
            · rintro ⟨hXi, hωA⟩
              exact ⟨fun j ↦ X j ω, ⟨Fintype.mem_piFinset.mpr fun j ↦ hS_mem j ω, hXi⟩,
                fun _ ↦ rfl, hωA⟩
            · rintro ⟨u, ⟨_, rfl⟩, hωu, hωA⟩
              exact ⟨hωu i, hωA⟩
          rw [hset, measureReal_biUnion_finset
            ((pairwiseDisjoint_tupleAtom X A piS).mono
              (Finset.coe_subset.mpr (Finset.filter_subset _ piS)))
            (fun u _ ↦ measurableSet_tupleAtom hX_meas hA_meas u),
            hsum_filter_eq (fun u ↦ u i = z), ← Finset.sum_filter]
        rw [hval_sum y hyhalf, hval_sum (1 - y) hy1half]
        exact hSymmEq y hy
  have hprob_eq : P.real ({ω | δ ≤ maxDiff X ω} ∩ A) =
      volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} := by
    have hnot_half : ¬ ((1 / 2 : ℝ) + δ ≤ 1 / 2) := by linarith
    rw [volume_real_evalBlocks bs (fun p ↦ p.2 + δ ≤ p.1) hnot_half]
    simp only [bs, sum_map_flatMap, sum_toList_attach]
    have h1 :
        ∑ u ∈ U.attach,
          ((blocksOfTuple n hn δ hδ u.1 (hU_Icc u.1 u.2)
              (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2).map
              fun b ↦ if b.lVal + δ ≤ b.hVal then b.len else 0).sum =
        ∑ u ∈ U.attach,
          if δ ≤ maxDiff (fun j (_ : Unit) ↦ u.1 j) () then
            P.real (tupleAtom X A u.1) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ blocksOfTuple_gap_sum n hn δ hδ u.1 (hU_Icc u.1 u.2)
        (P.real (tupleAtom X A u.1)) (Finset.mem_filter.mp u.2).2
    rw [h1, Finset.sum_attach U (fun u ↦
      if δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) () then P.real (tupleAtom X A u) else 0),
      ← Finset.sum_filter,
      ← hsum_filter_eq (fun u ↦ δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) ())]
    have hset : {ω | δ ≤ maxDiff X ω} ∩ A =
        ⋃ u ∈ piS.filter (fun u ↦ δ ≤ maxDiff (fun j (_ : Unit) ↦ u j) ()),
          tupleAtom X A u := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        exists_prop, tupleAtom]
      constructor
      · rintro ⟨hmax, hωA⟩
        refine ⟨fun j ↦ X j ω, ⟨Fintype.mem_piFinset.mpr fun j ↦ hS_mem j ω, ?_⟩,
          fun _ ↦ rfl, hωA⟩
        simpa [maxDiff_def] using hmax
      · rintro ⟨u, ⟨_, hu_max⟩, hωu, hωA⟩
        refine ⟨?_, hωA⟩
        have heq_md : maxDiff X ω = maxDiff (fun j (_ : Unit) ↦ u j) () := by
          simp only [maxDiff_def]
          split_ifs with h
          · exact Finset.sup'_congr h rfl fun p _ ↦ by rw [hωu p.1, hωu p.2]
          · rfl
        rwa [heq_md]
    rw [hset, measureReal_biUnion_finset
      ((pairwiseDisjoint_tupleAtom X A piS).mono
        (Finset.coe_subset.mpr (Finset.filter_subset _ piS)))
      (fun u _ ↦ measurableSet_tupleAtom hX_meas hA_meas u)]
  rw [hprob_eq]
  exact le_csSup (lambdaProbSup_bddAbove n hδ) ⟨H, L, hHL_pair, rfl⟩

end BlockConstruction

/-! ### Reduction from `\Lambda(n)` to `\Lambda^\delta(n)` -/

section LambdaDeltaReduction

private lemma truncStep_spec (n : ℕ) {δ : ℝ} (hδ1 : 1 / 2 < δ) {H L : ℝ → ℝ}
    (hHL : IsLambdaPair n H L) :
    let H₁ : ℝ → ℝ := fun x ↦ if 1 / 2 < H x ∧ H x < δ then 1 / 2 else H x
    let L₁ : ℝ → ℝ := fun x ↦ if 1 - δ < L x ∧ L x < 1 / 2 then 1 / 2 else L x
    IsLambdaPair n H₁ L₁ ∧
      (∀ x, 0 ≤ x → ¬ (1 / 2 < H₁ x ∧ H₁ x < δ)) ∧
      (∀ x, 0 ≤ x → ¬ (1 - δ < L₁ x ∧ L₁ x < 1 / 2)) ∧
      volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ≤
        volume.real {x : ℝ | 0 ≤ x ∧ L₁ x + δ ≤ H₁ x} := by
  intro H₁ L₁
  have hH_gap : ∀ x, 0 ≤ x → ¬ (1 / 2 < H₁ x ∧ H₁ x < δ) := by
    intro x _
    dsimp only [H₁]
    split_ifs with h
    · exact fun hbad ↦ lt_irrefl _ hbad.1
    · exact h
  have hL_gap : ∀ x, 0 ≤ x → ¬ (1 - δ < L₁ x ∧ L₁ x < 1 / 2) := by
    intro x _
    dsimp only [L₁]
    split_ifs with h
    · exact fun hbad ↦ lt_irrefl _ hbad.2
    · exact h
  have hbounds : ∀ x, 0 ≤ x → 0 ≤ L₁ x ∧ L₁ x ≤ 1 / 2 ∧ 1 / 2 ≤ H₁ x ∧ H₁ x ≤ 1 := by
    intro x hx
    obtain ⟨hL0, hL12, hH12, hH1⟩ := hHL.1 x hx
    dsimp only [H₁, L₁]
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hpair₁ : IsLambdaPair n H₁ L₁ := by
    refine ⟨hbounds,
      hHL.2.1.update_pred (fun y ↦ 1 / 2 < y ∧ y < δ) (1 / 2),
      hHL.2.2.1.update_pred (fun y ↦ 1 - δ < y ∧ y < 1 / 2) (1 / 2),
      ?_, fun y hy ↦ ?_⟩
    · have hsubH : {x : ℝ | 0 ≤ x ∧ 1 / 2 < H₁ x} ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
        intro x ⟨hx0, hxH⟩
        refine ⟨hx0, ?_⟩
        dsimp only [H₁] at hxH
        split_ifs at hxH
        · exact absurd hxH (lt_irrefl _)
        · exact hxH
      have hsubL : {x : ℝ | 0 ≤ x ∧ L₁ x < 1 / 2} ⊆ {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} := by
        intro x ⟨hx0, hxL⟩
        refine ⟨hx0, ?_⟩
        dsimp only [L₁] at hxL
        split_ifs at hxL
        · exact absurd hxL (lt_irrefl _)
        · exact hxL
      exact (add_le_add (measure_mono hsubH) (measure_mono hsubL)).trans hHL.2.2.2.1
    · have hH_empty_of_gap : ∀ z, 1 / 2 < z ∧ z < δ →
          {x : ℝ | 0 ≤ x ∧ H₁ x = z} = ∅ :=
        fun z hz ↦ Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxz⟩ ↦
          hH_gap x hx0 (hxz ▸ hz)
      have hL_empty_of_gap : ∀ z, 1 - δ < z ∧ z < 1 / 2 →
          {x : ℝ | 0 ≤ x ∧ L₁ x = z} = ∅ :=
        fun z hz ↦ Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxz⟩ ↦
          hL_gap x hx0 (hxz ▸ hz)
      have hH_eq_of_not : ∀ z, ¬ (1 / 2 < z ∧ z < δ) → z ≠ 1 / 2 →
          {x : ℝ | 0 ≤ x ∧ H₁ x = z} = {x : ℝ | 0 ≤ x ∧ H x = z} := by
        intro z hz_gap hz12
        ext x
        simp only [Set.mem_ofPred_eq, and_congr_right_iff, H₁]
        intro _
        split_ifs with h
        · exact ⟨fun h12 ↦ absurd h12.symm hz12, fun hxz ↦ absurd (hxz ▸ h) hz_gap⟩
        · rfl
      have hL_eq_of_not : ∀ z, ¬ (1 - δ < z ∧ z < 1 / 2) → z ≠ 1 / 2 →
          {x : ℝ | 0 ≤ x ∧ L₁ x = z} = {x : ℝ | 0 ≤ x ∧ L x = z} := by
        intro z hz_gap hz12
        ext x
        simp only [Set.mem_ofPred_eq, and_congr_right_iff, L₁]
        intro _
        split_ifs with h
        · exact ⟨fun h12 ↦ absurd h12.symm hz12, fun hxz ↦ absurd (hxz ▸ h) hz_gap⟩
        · rfl
      by_cases hy12 : y = 1 / 2
      · subst hy12
        norm_num
      · by_cases hyH : 1 / 2 < y ∧ y < δ
        · have h1yL : 1 - δ < 1 - y ∧ 1 - y < 1 / 2 := ⟨by linarith [hyH.2], by linarith [hyH.1]⟩
          have hLy_empty : {x : ℝ | 0 ≤ x ∧ L₁ x = y} = ∅ :=
            Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxy⟩ ↦ by
              linarith [(hbounds x hx0).2.1, hyH.1]
          have hH1y_empty : {x : ℝ | 0 ≤ x ∧ H₁ x = 1 - y} = ∅ :=
            Set.eq_empty_of_forall_notMem fun x ⟨hx0, hx1y⟩ ↦ by
              linarith [(hbounds x hx0).2.2.1, h1yL.2]
          rw [hH_empty_of_gap y hyH, hLy_empty, hH1y_empty, hL_empty_of_gap (1 - y) h1yL]
          simp [measureReal_def]
        · by_cases hyL : 1 - δ < y ∧ y < 1 / 2
          · have h1yH : 1 / 2 < 1 - y ∧ 1 - y < δ := ⟨by linarith [hyL.2], by linarith [hyL.1]⟩
            have hHy_empty : {x : ℝ | 0 ≤ x ∧ H₁ x = y} = ∅ :=
              Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxy⟩ ↦ by
                linarith [(hbounds x hx0).2.2.1, hyL.2]
            have hL1y_empty : {x : ℝ | 0 ≤ x ∧ L₁ x = 1 - y} = ∅ :=
              Set.eq_empty_of_forall_notMem fun x ⟨hx0, hx1y⟩ ↦ by
                linarith [(hbounds x hx0).2.1, h1yH.1]
            rw [hHy_empty, hL_empty_of_gap y hyL, hH_empty_of_gap (1 - y) h1yH, hL1y_empty]
            simp [measureReal_def]
          · have h1y12 : 1 - y ≠ 1 / 2 := fun h ↦ hy12 (by linarith)
            have h1yH : ¬ (1 / 2 < 1 - y ∧ 1 - y < δ) :=
              fun h ↦ hyL ⟨by linarith [h.2], by linarith [h.1]⟩
            have h1yL : ¬ (1 - δ < 1 - y ∧ 1 - y < 1 / 2) :=
              fun h ↦ hyH ⟨by linarith [h.2], by linarith [h.1]⟩
            rw [hH_eq_of_not y hyH hy12, hL_eq_of_not y hyL hy12,
              hH_eq_of_not (1 - y) h1yH h1y12, hL_eq_of_not (1 - y) h1yL h1y12]
            exact hHL.2.2.2.2 y hy
  refine ⟨hpair₁, hH_gap, hL_gap, ?_⟩
  have hsub : {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ⊆ {x : ℝ | 0 ≤ x ∧ L₁ x + δ ≤ H₁ x} := by
    intro x ⟨hx0, hx⟩
    refine ⟨hx0, ?_⟩
    obtain ⟨hL0, _, _, hH1⟩ := hHL.1 x hx0
    have hnotH : ¬ (1 / 2 < H x ∧ H x < δ) := fun h ↦ by linarith
    have hnotL : ¬ (1 - δ < L x ∧ L x < 1 / 2) := fun h ↦ by linarith
    have hH_eq : H₁ x = H x := ite_eq_right_iff.mpr fun h ↦ absurd h hnotH
    have hL_eq : L₁ x = L x := ite_eq_right_iff.mpr fun h ↦ absurd h hnotL
    rw [hH_eq, hL_eq]
    exact hx
  have hfin : volume {x : ℝ | 0 ≤ x ∧ L₁ x + δ ≤ H₁ x} ≠ ⊤ := by
    have hsubH : {x : ℝ | 0 ≤ x ∧ L₁ x + δ ≤ H₁ x} ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H₁ x} :=
      fun x ⟨hx0, hx⟩ ↦ ⟨hx0, by linarith [(hpair₁.1 x hx0).1]⟩
    exact ne_top_of_le_ne_top hpair₁.volume_H_gt_ne_top (measure_mono hsubH)
  exact measureReal_mono hsub hfin

private noncomputable def badLVals (δ : ℝ) (H L : ℝ → ℝ) (hL : IsRightContStepFun L) :
    Finset ℝ := by
  classical
  exact hL.finite_range_on_Ici.choose.filter
    (fun γ ↦ ∃ x, 0 ≤ x ∧ L x = γ ∧ L x < 1 / 2 ∧ H x < L x + δ)

private lemma mem_badLVals_iff (δ : ℝ) (H L : ℝ → ℝ) (hL : IsRightContStepFun L) (γ : ℝ) :
    γ ∈ badLVals δ H L hL ↔ ∃ x, 0 ≤ x ∧ L x = γ ∧ L x < 1 / 2 ∧ H x < L x + δ := by
  classical
  rw [badLVals, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨x, hx0, rfl, _, _⟩
  exact hL.finite_range_on_Ici.choose_spec x hx0

private lemma measureReal_sdiff_eq {A C : Set ℝ} (hAC : A ⊆ C)
    (hA : MeasurableSet A) (hC_fin : volume C ≠ ⊤) :
    volume.real (C \ A) = volume.real C - volume.real A := by
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hC_fin (measure_mono hAC)
  rw [measureReal_def, measureReal_def, measureReal_def,
    measure_sdiff hAC hA.nullMeasurableSet hA_fin,
    ENNReal.toReal_sub_of_le (measure_mono hAC) hC_fin]

private lemma badLVal_pos (n : ℕ) {H L : ℝ → ℝ} (hHL : IsLambdaPair n H L)
    {x₀ γ : ℝ} (hx₀0 : 0 ≤ x₀) (hx₀_eq : L x₀ = γ) :
    0 < γ := by
  have h0le : 0 ≤ γ := hx₀_eq ▸ (hHL.1 x₀ hx₀0).1
  rcases eq_or_lt_of_le h0le with hzero | hpos
  · exfalso
    obtain ⟨S, M, _, _, hS_cov, hS_const, hS_tail⟩ := hHL.exists_interval_partition
    have hx₀_ltM : x₀ < M := by
      by_contra! hleM
      linarith only [(hS_tail x₀ hleM).2, hx₀_eq, hzero]
    have hx₀_mem : x₀ ∈ ⋃ I ∈ S, I.toSet := hS_cov ▸ ⟨hx₀0, hx₀_ltM⟩
    rw [Set.mem_iUnion] at hx₀_mem
    obtain ⟨I₀, hI₀_mem⟩ := hx₀_mem
    rw [Set.mem_iUnion] at hI₀_mem
    obtain ⟨hI₀S, hx₀I₀⟩ := hI₀_mem
    obtain ⟨_, cL₀, hc₀⟩ := hS_const I₀ hI₀S
    have hcL0 : cL₀ = 0 := by linarith only [(hc₀ x₀ hx₀I₀).2, hx₀_eq, hzero]
    have hI₀_sub : I₀.toSet ⊆ {x : ℝ | 0 ≤ x ∧ L x = 0} :=
      fun x hx ↦ ⟨I₀.toSet_subset_Ici hx, (hc₀ x hx).2.trans hcL0⟩
    have hL0_sub : {x : ℝ | 0 ≤ x ∧ L x = 0} ⊆ {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} :=
      fun x ⟨hx0, hxL⟩ ↦ ⟨hx0, by linarith only [hxL]⟩
    have hL0_fin : volume {x : ℝ | 0 ≤ x ∧ L x = 0} ≠ ⊤ :=
      ne_top_of_le_ne_top hHL.volume_L_lt_ne_top (measure_mono hL0_sub)
    have hlen_le : I₀.len ≤ volume.real {x : ℝ | 0 ≤ x ∧ L x = 0} := by
      rw [← I₀.volume_real_toSet]
      exact measureReal_mono hI₀_sub hL0_fin
    have hcond4 := hHL.2.2.2.2 1 ⟨zero_lt_one, le_rfl⟩
    simp only [sub_self, zero_div, zero_mul] at hcond4
    have hL0_zero : volume.real {x : ℝ | 0 ≤ x ∧ L x = 0} = 0 := by
      linarith only [hcond4,
        measureReal_nonneg (μ := volume) (s := {x : ℝ | 0 ≤ x ∧ H x = 0}),
        measureReal_nonneg (μ := volume) (s := {x : ℝ | 0 ≤ x ∧ L x = 0})]
    linarith only [I₀.len_pos, hlen_le, hL0_zero]
  · exact hpos

private lemma update_pair_cond4 (n : ℕ) {H L : ℝ → ℝ} (hHL : IsLambdaPair n H L)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt_half : γ < 1 / 2)
    {UB UT : Set ℝ} (hUB_meas : MeasurableSet UB) (hUT_meas : MeasurableSet UT)
    (hUB_sub_L : UB ⊆ {x : ℝ | 0 ≤ x ∧ L x = γ})
    (hUT_sub_SH : UT ⊆ {x : ℝ | 0 ≤ x ∧ H x = 1 - γ})
    (hUT_vol_eq : volume.real UT = ((1 - γ) / γ) * volume.real UB) :
    let H' : ℝ → ℝ := fun x ↦ @ite ℝ (x ∈ UT) (Classical.propDecidable _) 1 (H x)
    let L' : ℝ → ℝ := fun x ↦ @ite ℝ (x ∈ UB) (Classical.propDecidable _) (1 / 2) (L x)
    ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ((1 - y) / y) *
          (volume.real {x : ℝ | 0 ≤ x ∧ H' x = y} +
            volume.real {x : ℝ | 0 ≤ x ∧ L' x = y}) =
        volume.real {x : ℝ | 0 ≤ x ∧ H' x = 1 - y} +
          volume.real {x : ℝ | 0 ≤ x ∧ L' x = 1 - y} := by
  classical
  intro H' L'
  have h1mγ_gt : 1 / 2 < 1 - γ := by linarith only [hγ_lt_half]
  have h1mγ_lt : 1 - γ < 1 := by linarith only [hγ_pos]
  have hγ_ioc : γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hγ_pos, by linarith only [hγ_lt_half]⟩
  have hL'_other : ∀ z, z ≠ 1 / 2 → z ≠ γ →
      {x : ℝ | 0 ≤ x ∧ L' x = z} = {x : ℝ | 0 ≤ x ∧ L x = z} := by
    intro z hz12 hzγ
    ext x
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    by_cases hxUB : x ∈ UB
    · have heq : L' x = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hxUB h
      have hLx : L x = γ := (hUB_sub_L hxUB).2
      rw [heq, hLx]
      exact ⟨fun h ↦ absurd h.symm hz12, fun h ↦ absurd h.symm hzγ⟩
    · have heq : L' x = L x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUB
      rw [heq]
  have hL'_γ_set : {x : ℝ | 0 ≤ x ∧ L' x = γ} = {x : ℝ | 0 ≤ x ∧ L x = γ} \ UB := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    by_cases hxUB : x ∈ UB
    · have heq : L' x = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hxUB h
      rw [heq]
      exact ⟨fun ⟨_, h⟩ ↦ absurd h hγ_lt_half.ne', fun ⟨_, h⟩ ↦ absurd hxUB h⟩
    · have heq : L' x = L x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUB
      rw [heq]
      exact ⟨fun h ↦ ⟨h, hxUB⟩, fun h ↦ h.1⟩
  have hL'_γ_vol : volume.real {x : ℝ | 0 ≤ x ∧ L' x = γ} =
      volume.real {x : ℝ | 0 ≤ x ∧ L x = γ} - volume.real UB := by
    have hLγ_fin : volume {x : ℝ | 0 ≤ x ∧ L x = γ} ≠ ⊤ :=
      ne_top_of_le_ne_top hHL.volume_L_lt_ne_top
        (measure_mono fun x ⟨hx0, hxL⟩ ↦ ⟨hx0, hxL ▸ hγ_lt_half⟩)
    rw [hL'_γ_set, measureReal_sdiff_eq hUB_sub_L hUB_meas hLγ_fin]
  have hH'_other : ∀ z, z ≠ 1 → z ≠ 1 - γ →
      {x : ℝ | 0 ≤ x ∧ H' x = z} = {x : ℝ | 0 ≤ x ∧ H x = z} := by
    intro z hz1 hz1mγ
    ext x
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    by_cases hxUT : x ∈ UT
    · have heq : H' x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hxUT h
      have hHx : H x = 1 - γ := (hUT_sub_SH hxUT).2
      rw [heq, hHx]
      exact ⟨fun h ↦ absurd h.symm hz1, fun h ↦ absurd h.symm hz1mγ⟩
    · have heq : H' x = H x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUT
      rw [heq]
  have hH'_1mγ_set :
      {x : ℝ | 0 ≤ x ∧ H' x = 1 - γ} = {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} \ UT := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    by_cases hxUT : x ∈ UT
    · have heq : H' x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hxUT h
      rw [heq]
      exact ⟨fun ⟨_, h⟩ ↦ absurd h.symm h1mγ_lt.ne, fun ⟨_, h⟩ ↦ absurd hxUT h⟩
    · have heq : H' x = H x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUT
      rw [heq]
      exact ⟨fun h ↦ ⟨h, hxUT⟩, fun h ↦ h.1⟩
  have hH'_1mγ_vol : volume.real {x : ℝ | 0 ≤ x ∧ H' x = 1 - γ} =
      volume.real {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} - volume.real UT := by
    have hH1mγ_fin : volume {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} ≠ ⊤ :=
      ne_top_of_le_ne_top hHL.volume_H_gt_ne_top
        (measure_mono fun x ⟨hx0, hxH⟩ ↦ ⟨hx0, hxH ▸ h1mγ_gt⟩)
    rw [hH'_1mγ_set, measureReal_sdiff_eq hUT_sub_SH hUT_meas hH1mγ_fin]
  intro y hy
  by_cases hy12 : y = 1 / 2
  · rw [hy12]
    norm_num
  · by_cases hy1 : y = 1
    · rw [hy1]
      simp only [sub_self, zero_div, zero_mul]
      rw [hH'_other 0 (by norm_num) (by linarith only [h1mγ_gt]),
        hL'_other 0 (by norm_num) hγ_pos.ne]
      have h1 := hHL.2.2.2.2 1 ⟨zero_lt_one, le_rfl⟩
      simpa using h1
    · by_cases hyγ : y = γ
      · rw [hyγ,
          hH'_other γ (by linarith only [hγ_lt_half]) (by linarith only [hγ_lt_half]),
          hL'_γ_vol, hH'_1mγ_vol,
          hL'_other (1 - γ) (by linarith only [h1mγ_gt]) (by linarith only [hγ_lt_half])]
        have hcond4 := hHL.2.2.2.2 γ hγ_ioc
        have hexp : ((1 - γ) / γ) * (volume.real {x : ℝ | 0 ≤ x ∧ H x = γ} +
            (volume.real {x : ℝ | 0 ≤ x ∧ L x = γ} - volume.real UB)) =
          ((1 - γ) / γ) * (volume.real {x : ℝ | 0 ≤ x ∧ H x = γ} +
            volume.real {x : ℝ | 0 ≤ x ∧ L x = γ}) -
          ((1 - γ) / γ) * volume.real UB := by ring
        linarith only [hcond4, hUT_vol_eq, hexp]
      · by_cases hy1mγ : y = 1 - γ
        · have h1m : 1 - (1 - γ) = γ := by ring
          rw [hy1mγ, hH'_1mγ_vol, hL'_other (1 - γ) (by linarith only [h1mγ_gt])
              (by linarith only [hγ_lt_half]),
            h1m, hH'_other γ (by linarith only [hγ_lt_half]) (by linarith only [hγ_lt_half]),
            hL'_γ_vol]
          have hcond4 := hHL.2.2.2.2 (1 - γ) ⟨by linarith only [h1mγ_gt], by linarith only [hγ_pos]⟩
          rw [h1m] at hcond4
          have hmul : (γ / (1 - γ)) * volume.real UT = volume.real UB := by
            rw [hUT_vol_eq]
            have hγ0 : γ ≠ 0 := hγ_pos.ne'
            have h1mγ0 : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith only [hγ_lt_half]))
            field_simp
          have hexp :
              (γ / (1 - γ)) *
                  ((volume.real {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} - volume.real UT) +
                    volume.real {x : ℝ | 0 ≤ x ∧ L x = 1 - γ}) =
                (γ / (1 - γ)) *
                  (volume.real {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} +
                    volume.real {x : ℝ | 0 ≤ x ∧ L x = 1 - γ}) -
                (γ / (1 - γ)) * volume.real UT := by
            ring
          linarith only [hcond4, hmul, hexp]
        · have h1y_lt1 : 1 - y < 1 := by linarith only [hy.1]
          rw [hH'_other y hy1 (fun h ↦ hy1mγ (by linarith only [h])),
            hL'_other y hy12 hyγ,
            hH'_other (1 - y) h1y_lt1.ne (fun h ↦ hyγ (by linarith only [h])),
            hL'_other (1 - y) (fun h ↦ hy12 (by linarith only [h]))
              (fun h ↦ hy1mγ (by linarith only [h]))]
          exact hHL.2.2.2.2 y hy

private lemma fixOneBadVal (n : ℕ) {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1)
    {H L : ℝ → ℝ} (hHL : IsLambdaPair n H L)
    (hH_gap : ∀ x, 0 ≤ x → ¬ (1 / 2 < H x ∧ H x < δ))
    (hL_gap : ∀ x, 0 ≤ x → ¬ (1 - δ < L x ∧ L x < 1 / 2))
    {γ : ℝ} (hγ : γ ∈ badLVals δ H L hHL.2.2.1) :
    ∃ (H' L' : ℝ → ℝ) (hHL' : IsLambdaPair n H' L'),
      (∀ x, 0 ≤ x → ¬ (1 / 2 < H' x ∧ H' x < δ)) ∧
      (∀ x, 0 ≤ x → ¬ (1 - δ < L' x ∧ L' x < 1 / 2)) ∧
      volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ≤
        volume.real {x : ℝ | 0 ≤ x ∧ L' x + δ ≤ H' x} ∧
      (badLVals δ H' L' hHL'.2.2.1).card < (badLVals δ H L hHL.2.2.1).card := by
  classical
  obtain ⟨x₀, hx₀0, hx₀_eq, hx₀L, _⟩ := (mem_badLVals_iff δ H L hHL.2.2.1 γ).mp hγ
  have hγ_lt_half : γ < 1 / 2 := hx₀_eq ▸ hx₀L
  have hγ_pos : 0 < γ := badLVal_pos n hHL hx₀0 hx₀_eq
  obtain ⟨S, M, _, hS_disj, hS_cov, hS_const, hS_tail⟩ := hHL.exists_interval_partition
  let cH : HalfOpenInterval → ℝ := fun I ↦ if h : I ∈ S then (hS_const I h).choose else 0
  let cL : HalfOpenInterval → ℝ := fun I ↦
    if h : I ∈ S then (hS_const I h).choose_spec.choose else 0
  have hc_val : ∀ I ∈ S, ∀ x ∈ I.toSet, H x = cH I ∧ L x = cL I := by
    intro I hI x hx
    have hcH : cH I = (hS_const I hI).choose := by
      dsimp only [cH]
      split_ifs
      rfl
    have hcL : cL I = (hS_const I hI).choose_spec.choose := by
      dsimp only [cL]
      split_ifs
      rfl
    rw [hcH, hcL]
    exact (hS_const I hI).choose_spec.choose_spec x hx
  have h1mγ_gt : 1 / 2 < 1 - γ := by linarith only [hγ_lt_half]
  have hγ_ioc : γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hγ_pos, by linarith only [hγ_lt_half]⟩
  let B : Finset HalfOpenInterval := S.filter (fun I ↦ cL I = γ ∧ cH I < γ + δ)
  let S_H : Finset HalfOpenInterval := S.filter (fun I ↦ cH I = 1 - γ)
  have hB_disj : Set.Pairwise (B : Set HalfOpenInterval) (fun A₁ A₂ ↦ Disjoint A₁.toSet A₂.toSet) :=
    hS_disj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
  have hSH_disj :
      Set.Pairwise (S_H : Set HalfOpenInterval) (fun A₁ A₂ ↦ Disjoint A₁.toSet A₂.toSet) :=
    hS_disj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
  have hB_biUnion : (⋃ I ∈ B, I.toSet) = {x : ℝ | 0 ≤ x ∧ L x = γ ∧ H x < γ + δ} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop, Set.mem_ofPred_eq, B]
    constructor
    · rintro ⟨I, ⟨hIS, hcL, hcH⟩, hxI⟩
      obtain ⟨hxH, hxL⟩ := hc_val I hIS x hxI
      exact ⟨I.toSet_subset_Ici hxI, hxL.trans hcL, hxH ▸ hcH⟩
    · rintro ⟨hx0, hxL, hxH⟩
      have hx_ltM : x < M := by
        by_contra! hleM
        linarith only [(hS_tail x hleM).2, hxL, hγ_lt_half]
      have hx_mem : x ∈ ⋃ I ∈ S, I.toSet := hS_cov ▸ ⟨hx0, hx_ltM⟩
      rw [Set.mem_iUnion] at hx_mem
      obtain ⟨I, hI_mem⟩ := hx_mem
      rw [Set.mem_iUnion] at hI_mem
      obtain ⟨hIS, hxI⟩ := hI_mem
      obtain ⟨hcH_eq, hcL_eq⟩ := hc_val I hIS x hxI
      exact ⟨I, ⟨hIS, hcL_eq ▸ hxL, hcH_eq ▸ hxH⟩, hxI⟩
  have hSH_biUnion : (⋃ I ∈ S_H, I.toSet) = {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop, Set.mem_ofPred_eq, S_H]
    constructor
    · rintro ⟨I, ⟨hIS, hcH⟩, hxI⟩
      exact ⟨I.toSet_subset_Ici hxI, (hc_val I hIS x hxI).1.trans hcH⟩
    · rintro ⟨hx0, hxH⟩
      have hx_ltM : x < M := by
        by_contra! hleM
        linarith only [(hS_tail x hleM).1, hxH, h1mγ_gt]
      have hx_mem : x ∈ ⋃ I ∈ S, I.toSet := hS_cov ▸ ⟨hx0, hx_ltM⟩
      rw [Set.mem_iUnion] at hx_mem
      obtain ⟨I, hI_mem⟩ := hx_mem
      rw [Set.mem_iUnion] at hI_mem
      obtain ⟨hIS, hxI⟩ := hI_mem
      exact ⟨I, ⟨hIS, (hc_val I hIS x hxI).1 ▸ hxH⟩, hxI⟩
  have hB_len_le : ∑ I ∈ B, I.len ≤ volume.real {x : ℝ | 0 ≤ x ∧ L x = γ} := by
    rw [← volume_real_biUnion_halfOpenInterval B (fun I ↦ I) hB_disj]
    have hsub : (⋃ I ∈ B, I.toSet) ⊆ {x : ℝ | 0 ≤ x ∧ L x = γ} := by
      rw [hB_biUnion]
      exact fun x ⟨hx0, hxL, _⟩ ↦ ⟨hx0, hxL⟩
    have hfin : volume {x : ℝ | 0 ≤ x ∧ L x = γ} ≠ ⊤ :=
      ne_top_of_le_ne_top hHL.volume_L_lt_ne_top
        (measure_mono fun x ⟨hx0, hxL⟩ ↦ ⟨hx0, hxL ▸ hγ_lt_half⟩)
    exact measureReal_mono hsub hfin
  have hSH_len_eq : ∑ I ∈ S_H, I.len = volume.real {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} := by
    rw [← volume_real_biUnion_halfOpenInterval S_H (fun I ↦ I) hSH_disj, hSH_biUnion]
  let targetLen : ℝ := ((1 - γ) / γ) * ∑ I ∈ B, I.len
  have htarget_nn : 0 ≤ targetLen :=
    mul_nonneg (div_nonneg (by linarith only [h1mγ_gt]) hγ_pos.le)
      (Finset.sum_nonneg fun I _ ↦ I.len_nonneg)
  have htarget_le : targetLen ≤ ∑ I ∈ S_H, I.len := by
    have hHγ_empty : {x : ℝ | 0 ≤ x ∧ H x = γ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxH⟩ ↦ by
        linarith only [(hHL.1 x hx0).2.2.1, hxH, hγ_lt_half]
    have hL1mγ_empty : {x : ℝ | 0 ≤ x ∧ L x = 1 - γ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxL⟩ ↦ by
        linarith only [(hHL.1 x hx0).2.1, hxL, h1mγ_gt]
    have hcond4 := hHL.2.2.2.2 γ hγ_ioc
    rw [hHγ_empty, hL1mγ_empty] at hcond4
    simp only [measureReal_empty, zero_add, add_zero] at hcond4
    rw [hSH_len_eq, ← hcond4]
    exact mul_le_mul_of_nonneg_left hB_len_le (div_nonneg (by linarith only [h1mγ_gt]) hγ_pos.le)
  let T : Finset HalfOpenInterval := HalfOpenInterval.selectMeasure S_H targetLen
  obtain ⟨hT_sub, hT_disj, hT_sum⟩ :=
    HalfOpenInterval.selectMeasure_spec hSH_disj htarget_nn htarget_le
  let UB : Set ℝ := ⋃ I ∈ B, I.toSet
  let UT : Set ℝ := ⋃ K ∈ T, K.toSet
  have hUB_meas : MeasurableSet UB :=
    Finset.measurableSet_biUnion B fun I _ ↦ I.measurableSet
  have hUT_meas : MeasurableSet UT :=
    Finset.measurableSet_biUnion T fun K _ ↦ K.measurableSet
  have hUT_vol_eq : volume.real UT = ((1 - γ) / γ) * volume.real UB := by
    rw [volume_real_biUnion_halfOpenInterval T (fun K ↦ K) hT_disj,
      volume_real_biUnion_halfOpenInterval B (fun I ↦ I) hB_disj, hT_sum]
  have hUT_sub_SH : UT ⊆ {x : ℝ | 0 ≤ x ∧ H x = 1 - γ} := by
    rw [← hSH_biUnion]
    intro x hx
    simp only [UT, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨K, hKT, hxK⟩ := hx
    obtain ⟨I, hISH, hKI⟩ := hT_sub K hKT
    exact ⟨I, hISH, hKI hxK⟩
  have hUB_sub_L : UB ⊆ {x : ℝ | 0 ≤ x ∧ L x = γ} := by
    change (⋃ I ∈ B, I.toSet) ⊆ {x : ℝ | 0 ≤ x ∧ L x = γ}
    rw [hB_biUnion]
    exact fun x ⟨hx0, hxL, _⟩ ↦ ⟨hx0, hxL⟩
  let H' : ℝ → ℝ := fun x ↦
    @ite ℝ (x ∈ ⋃ K ∈ T, K.toSet) (Classical.propDecidable _) 1 (H x)
  let L' : ℝ → ℝ := fun x ↦
    @ite ℝ (x ∈ ⋃ I ∈ B, I.toSet) (Classical.propDecidable _) (1 / 2) (L x)
  have hH'_step : IsRightContStepFun H' := hHL.2.1.update_finset_Ico T 1
  have hL'_step : IsRightContStepFun L' := hHL.2.2.1.update_finset_Ico B (1 / 2)
  have hbounds' : ∀ x, 0 ≤ x → 0 ≤ L' x ∧ L' x ≤ 1 / 2 ∧ 1 / 2 ≤ H' x ∧ H' x ≤ 1 := by
    intro x hx
    obtain ⟨hL0, hL12, hH12, hH1⟩ := hHL.1 x hx
    dsimp only [H', L']
    change (0 ≤ if x ∈ UB then (1 / 2 : ℝ) else L x) ∧
      (if x ∈ UB then (1 / 2 : ℝ) else L x) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) ≤ (if x ∈ UT then (1 : ℝ) else H x) ∧
      (if x ∈ UT then (1 : ℝ) else H x) ≤ 1
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hL0, hL12, hH12, hH1]
  have hH'_gap : ∀ x, 0 ≤ x → ¬ (1 / 2 < H' x ∧ H' x < δ) := by
    intro x hx
    dsimp only [H']
    change ¬ (1 / 2 < (if x ∈ UT then (1 : ℝ) else H x) ∧
      (if x ∈ UT then (1 : ℝ) else H x) < δ)
    split_ifs
    · exact fun hbad ↦ (not_lt.mpr hδ2) hbad.2
    · exact hH_gap x hx
  have hL'_gap : ∀ x, 0 ≤ x → ¬ (1 - δ < L' x ∧ L' x < 1 / 2) := by
    intro x hx
    dsimp only [L']
    change ¬ (1 - δ < (if x ∈ UB then (1 / 2 : ℝ) else L x) ∧
      (if x ∈ UB then (1 / 2 : ℝ) else L x) < 1 / 2)
    split_ifs
    · exact fun hbad ↦ lt_irrefl _ hbad.2
    · exact hL_gap x hx
  have hcond3' :
      volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H' x} + volume {x : ℝ | 0 ≤ x ∧ L' x < 1 / 2} ≤
        (n : ℝ≥0∞) / 2 := by
    have hsubH : {x : ℝ | 0 ≤ x ∧ 1 / 2 < H' x} ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
      intro x ⟨hx0, hxH⟩
      refine ⟨hx0, ?_⟩
      by_cases hxUT : x ∈ UT
      · exact (hUT_sub_SH hxUT).2 ▸ h1mγ_gt
      · have heq : H' x = H x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUT
        rwa [← heq]
    have hsubL : {x : ℝ | 0 ≤ x ∧ L' x < 1 / 2} ⊆ {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} := by
      intro x ⟨hx0, hxL⟩
      refine ⟨hx0, ?_⟩
      by_cases hxUB : x ∈ UB
      · have heq : L' x = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hxUB h
        rw [heq] at hxL
        exact absurd hxL (lt_irrefl _)
      · have heq : L' x = L x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUB
        rwa [← heq]
    exact (add_le_add (measure_mono hsubH) (measure_mono hsubL)).trans hHL.2.2.2.1
  have hcond4' := update_pair_cond4 n hHL hγ_pos hγ_lt_half hUB_meas hUT_meas
    hUB_sub_L hUT_sub_SH hUT_vol_eq
  have hHL' : IsLambdaPair n H' L' :=
    ⟨hbounds', hH'_step, hL'_step, hcond3', hcond4'⟩
  have hH_le_H' : ∀ x, 0 ≤ x → H x ≤ H' x := by
    intro x hx
    by_cases hxUT : x ∈ UT
    · have heq : H' x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hxUT h
      rw [heq]
      exact (hHL.1 x hx).2.2.2
    · have heq : H' x = H x := ite_eq_right_iff.mpr fun h ↦ absurd h hxUT
      rw [heq]
  have hvol_le : volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ≤
      volume.real {x : ℝ | 0 ≤ x ∧ L' x + δ ≤ H' x} := by
    have hsub : {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ⊆ {x : ℝ | 0 ≤ x ∧ L' x + δ ≤ H' x} := by
      intro x ⟨hx0, hx⟩
      refine ⟨hx0, ?_⟩
      have hx_not_UB : x ∉ UB := by
        intro hxUB
        change x ∈ ⋃ I ∈ B, I.toSet at hxUB
        rw [hB_biUnion] at hxUB
        linarith [hxUB.2.1, hxUB.2.2]
      have hLeq : L' x = L x := ite_eq_right_iff.mpr fun h ↦ absurd h hx_not_UB
      rw [hLeq]
      exact hx.trans (hH_le_H' x hx0)
    have hfin : volume {x : ℝ | 0 ≤ x ∧ L' x + δ ≤ H' x} ≠ ⊤ :=
      ne_top_of_le_ne_top hHL'.volume_H_gt_ne_top
        (measure_mono fun x ⟨hx0, hx⟩ ↦ ⟨hx0, by linarith [(hHL'.1 x hx0).1]⟩)
    exact measureReal_mono hsub hfin
  have hbad_lt :
      (badLVals δ H' L' hHL'.2.2.1).card < (badLVals δ H L hHL.2.2.1).card := by
    have hsub : badLVals δ H' L' hHL'.2.2.1 ⊆ (badLVals δ H L hHL.2.2.1).erase γ := by
      intro v hv
      obtain ⟨x, hx0, hLx, hv_lt, hHx⟩ := (mem_badLVals_iff δ H' L' hHL'.2.2.1 v).mp hv
      have hx_not_UB : x ∉ UB := by
        intro hxUB
        have heq : L' x = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hxUB h
        linarith
      have hLeq : L' x = L x := ite_eq_right_iff.mpr fun h ↦ absurd h hx_not_UB
      have hv_ne : v ≠ γ := by
        rintro rfl
        apply hx_not_UB
        change x ∈ ⋃ I ∈ B, I.toSet
        rw [hB_biUnion]
        exact ⟨hx0, hLeq ▸ hLx, (hH_le_H' x hx0).trans_lt (hLx ▸ hHx)⟩
      refine Finset.mem_erase.mpr ⟨hv_ne, (mem_badLVals_iff δ H L hHL.2.2.1 v).mpr ?_⟩
      exact ⟨x, hx0, hLeq ▸ hLx, hLeq ▸ hv_lt, (hH_le_H' x hx0).trans_lt (hLeq ▸ hHx)⟩
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hγ)
  exact ⟨H', L', hHL', hH'_gap, hL'_gap, hvol_le, hbad_lt⟩

private lemma fixBadValues (n : ℕ) {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    ∀ (k : ℕ) (H L : ℝ → ℝ) (hHL : IsLambdaPair n H L),
      (∀ x, 0 ≤ x → ¬ (1 / 2 < H x ∧ H x < δ)) →
      (∀ x, 0 ≤ x → ¬ (1 - δ < L x ∧ L x < 1 / 2)) →
      (badLVals δ H L hHL.2.2.1).card ≤ k →
      ∃ H' L' : ℝ → ℝ, IsLambdaDeltaPair δ n H' L' ∧
        volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ≤
          volume.real {x : ℝ | 0 ≤ x ∧ L' x + δ ≤ H' x} := by
  intro k
  induction k with
  | zero =>
      intro H L hHL hH_gap hL_gap hcard0
      have hempty : badLVals δ H L hHL.2.2.1 = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
      refine ⟨H, L, ⟨hHL, hH_gap, hL_gap, ?_⟩, le_rfl⟩
      ext x
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hx0
      constructor
      · intro hgap
        linarith [(hHL.1 x hx0).2.2.2]
      · intro hlt
        by_contra! hbad
        have hmem : L x ∈ badLVals δ H L hHL.2.2.1 :=
          (mem_badLVals_iff δ H L hHL.2.2.1 (L x)).mpr ⟨x, hx0, rfl, hlt, hbad⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
  | succ k ih =>
      intro H L hHL hH_gap hL_gap hcard_le
      by_cases hne : (badLVals δ H L hHL.2.2.1).Nonempty
      · obtain ⟨γ, hγ⟩ := hne
        obtain ⟨H₁, L₁, hHL₁, hH₁_gap, hL₁_gap, hvol₁, hcard₁⟩ :=
          fixOneBadVal n hδ1 hδ2 hHL hH_gap hL_gap hγ
        have hcard₁_le : (badLVals δ H₁ L₁ hHL₁.2.2.1).card ≤ k := by omega
        obtain ⟨H', L', hLD', hvol₂⟩ := ih H₁ L₁ hHL₁ hH₁_gap hL₁_gap hcard₁_le
        exact ⟨H', L', hLD', hvol₁.trans hvol₂⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨H, L, ⟨hHL, hH_gap, hL_gap, ?_⟩, le_rfl⟩
        ext x
        simp only [Set.mem_ofPred_eq, and_congr_right_iff]
        intro hx0
        constructor
        · intro hgap
          linarith [(hHL.1 x hx0).2.2.2]
        · intro hlt
          by_contra! hbad
          have hmem : L x ∈ badLVals δ H L hHL.2.2.1 :=
            (mem_badLVals_iff δ H L hHL.2.2.1 (L x)).mpr ⟨x, hx0, rfl, hlt, hbad⟩
          rw [hne] at hmem
          exact Finset.notMem_empty _ hmem

/-- Reduction from the analytic step-function class `\Lambda(n)` to the gap-free and
tight-threshold subclass `\Lambda^\delta(n)`. -/
theorem prop_lambDelta (n : ℕ) {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    lambdaProbSup n δ = lambdaDeltaProbSup n δ := by
  apply le_antisymm
  · refine csSup_le (lambdaProbSup_nonempty n δ) ?_
    rintro r ⟨H, L, hHL, rfl⟩
    obtain ⟨hHL₁, hH₁_gap, hL₁_gap, hvol₁⟩ := truncStep_spec n hδ1 hHL
    obtain ⟨H', L', hLD', hvol₂⟩ :=
      fixBadValues n hδ1 hδ2 _ _ _ hHL₁ hH₁_gap hL₁_gap le_rfl
    exact (hvol₁.trans hvol₂).trans
      (le_csSup (lambdaDeltaProbSup_bddAbove n hδ1) ⟨H', L', hLD', rfl⟩)
  · refine csSup_le (lambdaDeltaProbSup_nonempty n hδ1) ?_
    rintro r ⟨H, L, hLD, rfl⟩
    exact le_csSup (lambdaProbSup_bddAbove n hδ1) ⟨H, L, hLD.1, rfl⟩

end LambdaDeltaReduction

end Papers.arxiv_2211_02446
