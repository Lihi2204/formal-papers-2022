module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Notes on the complexity
   of coverings for Kronecker powers of symmetric matrices", arXiv:2212.01776,
   https://arxiv.org/abs/2212.01776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2212_01776.Characteristic
import Papers.arxiv_2212_01776.SynthesisDims
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synthesis Algorithm and Theorem 1

This module formalizes the synthesis algorithm and **Theorem 1** (`Теорема 1`, `main.tex`
`\label{main}`, lines 348–784) of Igor S. Sergeev,
*Notes on the complexity of coverings for Kronecker powers of symmetric matrices*
(`arXiv:2212.01776`, original Russian text), together with the semiring extension remarked in
Section 1 (`main.tex` lines 82–91).

## Main results

* `Papers.arxiv_2212_01776.theorem_main_of_exists_lambda`: unified synthesis bound
  `∃ C > 0, ∀ n, (L_2(A^{⊗n}) : ℝ) ≤ C * (r ^ n : ℝ) ^ log_r σ(F)` whenever there exists `λ < 0`
  with `χ_F(λ) < 0` and `σ(G) / σ(F) < μ_G^{2λ}`.
* `Papers.arxiv_2212_01776.theorem_main` and `Papers.arxiv_2212_01776.theorem_main_isBigO`:
  **Theorem 1** (`main.tex` `\label{main}`) for a two-sided compact `L`-covering `F` with real
  negative root `λ_F = lambdaRoot F` and a compact one-sided `L`-covering `G` satisfying
  `σ(G) ≥ σ(F)` and `σ(G) / σ(F) < μ_G^{2 λ_F}`.
* `Papers.arxiv_2212_01776.theorem_main_of_compact`: extended-real form of Theorem 1 valid for
  every compact `F` (both two-sided and one-sided) via `lambdaInf F : EReal`.
* `Papers.arxiv_2212_01776.theorem_main_oneSided`: one-sided compact specialization (no separate
  compensating covering `G` required).
* `Papers.arxiv_2212_01776.theorem_main_semiring`: extension of Theorem 1 to algebraic depth-2
  linear circuit complexity over an arbitrary commutative semiring `S` (`main.tex` lines 82–91).
-/

public section

namespace Papers.arxiv_2212_01776

open Finset Filter Asymptotics Matrix

/-! ### Boolean rectangle instantiation of the synthesis algorithm -/

private def rectOrient {α : Type*} (S : Rectangle α α) {t : ℕ}
    (R : Rectangle (Fin t → α) (Fin t → α)) : Rectangle α α :=
  if R.rows.card ≤ R.cols.card then S else S.transpose

private theorem rectOrient_dims {α : Type*} (S : Rectangle α α) {t : ℕ}
    (R : Rectangle (Fin t → α) (Fin t → α)) :
    ((rectOrient S R).consKronecker R |>.rows.card,
      (rectOrient S R).consKronecker R |>.cols.card) =
    dimOrient (S.rows.card, S.cols.card) (R.rows.card, R.cols.card) := by
  unfold rectOrient
  split_ifs with h
  · rw [dimOrient_of_le (s := (S.rows.card, S.cols.card)) (p := (R.rows.card, R.cols.card)) h]
    simp
  · rw [dimOrient_of_gt (s := (S.rows.card, S.cols.card)) (p := (R.rows.card, R.cols.card)) h]
    simp

private def unitRect (α : Type*) : Rectangle (Fin 0 → α) (Fin 0 → α) :=
  Rectangle.singleton Fin.elim0 Fin.elim0

private noncomputable def stepFBool {α : Type*} (Flist : List (Rectangle α α)) (tau : ℝ) {t : ℕ}
    (S : List (Rectangle (Fin t → α) (Fin t → α) × ℕ)) :
    List (Rectangle (Fin (t + 1) → α) (Fin (t + 1) → α) × ℕ) :=
  S.flatMap fun (R, m) ↦
    Flist.map fun s ↦
      ((rectOrient s R).consKronecker R,
        ((m : ℤ) - ⌊Real.logb tau ((s.rows.card : ℝ) / s.cols.card)⌋).toNat)

private noncomputable def stepGBool {α : Type*} (Glist : List (Rectangle α α)) (tau : ℝ) {t : ℕ}
    (S : List (Rectangle (Fin t → α) (Fin t → α) × ℤ)) :
    List (Rectangle (Fin (t + 1) → α) (Fin (t + 1) → α) × ℤ) :=
  S.flatMap fun (R, z) ↦
    Glist.map fun s ↦
      ((rectOrient s R).consKronecker R,
        z - ⌊Real.logb tau ((s.rows.card : ℝ) / s.cols.card)⌋)

private noncomputable def synthStateBool {α : Type*} (Flist Glist : List (Rectangle α α))
    (tau gamma : ℝ) (n : ℕ) :
    ∀ t : ℕ, List (Rectangle (Fin t → α) (Fin t → α) × ℕ) ×
      List (Rectangle (Fin t → α) (Fin t → α) × ℤ)
  | 0 => ([(unitRect α, 0)], [])
  | t + 1 =>
    let prev := synthStateBool Flist Glist tau gamma n t
    let fPre := stepFBool Flist tau prev.1
    let thr := synthThresh gamma n (t + 1)
    let migrated := fPre.filter fun q ↦ decide (thr ≤ q.2)
    let fPost := fPre.filter fun q ↦ decide (q.2 < thr)
    let gNext := stepGBool Glist tau prev.2 ++ migrated.map fun q ↦ (q.1, (q.2 : ℤ))
    (fPost, gNext)

/-- Projection of `synthStateBool` onto dimension pairs matches `synthStateDims` identically. -/
private theorem synthStateBool_dims {α : Type*} (Flist Glist : List (Rectangle α α))
    (tau gamma : ℝ) (n t : ℕ) :
    ((synthStateBool Flist Glist tau gamma n t).1.map fun q ↦
        ((q.1.rows.card, q.1.cols.card), q.2)) =
      (synthStateDims (Flist.map fun R ↦ (R.rows.card, R.cols.card))
        (Glist.map fun R ↦ (R.rows.card, R.cols.card)) tau gamma n t).1 ∧
    ((synthStateBool Flist Glist tau gamma n t).2.map fun q ↦
        ((q.1.rows.card, q.1.cols.card), q.2)) =
      (synthStateDims (Flist.map fun R ↦ (R.rows.card, R.cols.card))
        (Glist.map fun R ↦ (R.rows.card, R.cols.card)) tau gamma n t).2 := by
  let dF := Flist.map fun R ↦ (R.rows.card, R.cols.card)
  let dG := Glist.map fun R ↦ (R.rows.card, R.cols.card)
  have hmapF : ∀ {k : ℕ} (S : List (Rectangle (Fin k → α) (Fin k → α) × ℕ)),
      ((stepFBool Flist tau S).map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) =
        stepFDims dF tau (S.map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) := by
    intro k S
    unfold stepFBool
    rw [stepFDims_eq_flatMap, List.map_flatMap, List.flatMap_map]
    congr 1; funext ⟨R, m⟩
    dsimp only [dF]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ ↦ ?_
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    exact rectOrient_dims s R
  have hmapG : ∀ {k : ℕ} (S : List (Rectangle (Fin k → α) (Fin k → α) × ℤ)),
      ((stepGBool Glist tau S).map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) =
        stepGDims dG tau (S.map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) := by
    intro k S
    unfold stepGBool
    rw [stepGDims_eq_flatMap, List.map_flatMap, List.flatMap_map]
    congr 1; funext ⟨R, z⟩
    dsimp only [dG]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ ↦ ?_
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    exact rectOrient_dims s R
  induction t with
  | zero =>
    simp [synthStateBool, synthStateDims_zero, unitRect]
  | succ t ih =>
    simp only [synthStateBool, synthStateDims_succ, List.map_append]
    constructor
    · rw [← ih.1, ← hmapF, List.filter_map]; rfl
    · rw [hmapG, ih.2]
      congr 1
      rw [List.map_map]
      have h1 : ((stepFBool Flist tau (synthStateBool Flist Glist tau gamma n t).1).filter
          fun q ↦ decide (synthThresh gamma n (t + 1) ≤ q.2)).map
          ((fun q : Rectangle (Fin (t + 1) → α) (Fin (t + 1) → α) × ℤ ↦
            ((q.1.rows.card, q.1.cols.card), q.2)) ∘ fun q ↦ (q.1, (q.2 : ℤ))) =
          (((stepFBool Flist tau (synthStateBool Flist Glist tau gamma n t).1).filter
            fun q ↦ decide (synthThresh gamma n (t + 1) ≤ q.2)).map
            fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)).map fun q ↦ (q.1, (q.2 : ℤ)) := by
        rw [List.map_map]; rfl
      rw [h1]
      congr 1
      rw [← ih.1, ← hmapF, List.filter_map]
      rfl

private theorem list_nodup_map_fst_filter {α' β' : Type*} (L : List (α' × β'))
    (p : α' × β' → Bool) (hnd : (L.map Prod.fst).Nodup) :
    ((L.filter p).map Prod.fst).Nodup := by
  induction L with
  | nil => simp
  | cons a as ihl =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split_ifs
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ hnd.1 ?_, ihl hnd.2⟩
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, hba⟩
    · exact ihl hnd.2

private theorem list_eq_of_nodup_map_fst {α' β' : Type*} (L : List (α' × β'))
    (hnd : (L.map Prod.fst).Nodup) {x y : α' × β'} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : x.1 = y.1) : x = y := by
  induction L with
  | nil => nomatch hx
  | cons a as ihl =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
    · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
    · exact ihl hnd.2 hx' hy'

/-- Combined covering `F_post ∪ G_acc` at step `t` covers `A^{⊗t}` with no duplicate rectangles. -/
private theorem synthStateBool_covering {α : Type*} [DecidableEq α] {mode : CoveringMode}
    {A : Matrix α α Bool} (hSymm : A.IsSymm)
    {F G : Finset (Rectangle α α)} (hF : IsCovering mode A F) (hG : IsCovering mode A G)
    (tau gamma : ℝ) (n t : ℕ) :
    let st := synthStateBool F.toList G.toList tau gamma n t
    let rectsF := st.1.map Prod.fst
    let rectsG := st.2.map Prod.fst
    (rectsF ++ rectsG).Nodup ∧
    IsCovering mode (kroneckerPowBool A t) (rectsF ++ rectsG).toFinset := by
  have hFT : IsCovering mode A (transposeCovering F) := by
    have := hF.transpose
    rwa [hSymm.eq] at this
  have hGT : IsCovering mode A (transposeCovering G) := by
    have := hG.transpose
    rwa [hSymm.eq] at this
  induction t with
  | zero =>
    refine ⟨by simp [synthStateBool], ?_⟩
    have hsum : IsCovering .sum (kroneckerPowBool A 0) {unitRect α} := by
      intro x y
      rw [countCover_eq_sum, Finset.sum_singleton]
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      subst hx hy
      have hkp : kroneckerPowBool A 0 Fin.elim0 Fin.elim0 = true :=
        (kroneckerPowBool_apply A 0 Fin.elim0 Fin.elim0).mpr fun i ↦ i.elim0
      simp [unitRect, hkp]
    simpa [synthStateBool] using hsum.of_sum mode
  | succ t ih =>
    obtain ⟨hNodup_prev, hCov_prev⟩ := ih
    set st := synthStateBool F.toList G.toList tau gamma n t
    set prevF := st.1.map Prod.fst
    set prevG := st.2.map Prod.fst
    set H := (prevF ++ prevG).toFinset
    have hdisj_prev : ∀ R, ¬ (R ∈ prevF ∧ R ∈ prevG) := by
      intro R ⟨h1, h2⟩
      exact List.nodup_append.mp hNodup_prev |>.2.2 R h1 R h2 rfl
    have hnodupF_prev : prevF.Nodup := (List.nodup_append.mp hNodup_prev).1
    have hnodupG_prev : prevG.Nodup := (List.nodup_append.mp hNodup_prev).2.1
    let choose : Rectangle (Fin t → α) (Fin t → α) → Finset (Rectangle α α) := fun R ↦
      if R ∈ prevF then
        if R.rows.card ≤ R.cols.card then F else transposeCovering F
      else
        if R.rows.card ≤ R.cols.card then G else transposeCovering G
    have hchoose_cov : ∀ R ∈ H, IsCovering mode A (choose R) := by
      intro R _
      dsimp only [choose]
      split_ifs <;> assumption
    have hkr : IsCovering mode (kroneckerBool A (kroneckerPowBool A t))
        (kroneckerChoice choose H) := hCov_prev.kroneckerChoice_covering hchoose_cov
    have hreidx : IsCovering mode (kroneckerPowBool A (t + 1))
        (reindexCovering (Fin.consEquiv fun _ ↦ α) (Fin.consEquiv fun _ ↦ α)
          (kroneckerChoice choose H)) := by
      rw [kroneckerPowBool_succ]
      exact hkr.reindex _ _
    set fPre := stepFBool F.toList tau st.1
    set gStep := stepGBool G.toList tau st.2
    set thr := synthThresh gamma n (t + 1)
    set fPost := fPre.filter fun q ↦ decide (q.2 < thr)
    set migrated := fPre.filter fun q ↦ decide (thr ≤ q.2)
    have hnodup_step : ∀ (B : Finset (Rectangle α α)) {γ : Type}
        (L : List (Rectangle (Fin t → α) (Fin t → α) × γ)),
        (L.map Prod.fst).Nodup →
        ((L.flatMap fun x ↦ B.toList.map fun s ↦ (rectOrient s x.1).consKronecker x.1)).Nodup := by
      intro B _ L hLnodup
      rw [List.nodup_flatMap]
      refine ⟨fun x _ ↦ ?_, ?_⟩
      · refine List.Nodup.map ?_ (Finset.nodup_toList B)
        intro s₁ s₂ hEq
        have h1 := congrArg Prod.fst (Rectangle.consKronecker_injective
          (a₁ := (rectOrient s₁ x.1, x.1)) (a₂ := (rectOrient s₂ x.1, x.1)) hEq)
        unfold rectOrient at h1
        split_ifs at h1
        · exact h1
        · exact Rectangle.transpose_injective h1
      · refine (List.pairwise_map.mp hLnodup).imp fun hne ↦ ?_
        intro Q hQ1 hQ2
        obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp hQ1
        obtain ⟨s₂, _, hEq⟩ := List.mem_map.mp hQ2
        have h2 := congrArg Prod.snd (Rectangle.consKronecker_injective
          (a₁ := (rectOrient s₂ _, _)) (a₂ := (rectOrient s₁ _, _)) hEq)
        exact hne h2.symm
    have hfPre_nodup : (fPre.map Prod.fst).Nodup := by
      have heq : fPre.map Prod.fst =
          st.1.flatMap fun x ↦ F.toList.map fun s ↦ (rectOrient s x.1).consKronecker x.1 := by
        unfold fPre stepFBool
        rw [List.map_flatMap]
        congr 1; funext ⟨R, m⟩
        rw [List.map_map]; rfl
      rw [heq]
      exact hnodup_step F st.1 hnodupF_prev
    have hgStep_nodup : (gStep.map Prod.fst).Nodup := by
      have heq : gStep.map Prod.fst =
          st.2.flatMap fun x ↦ G.toList.map fun s ↦ (rectOrient s x.1).consKronecker x.1 := by
        unfold gStep stepGBool
        rw [List.map_flatMap]
        congr 1; funext ⟨R, z⟩
        rw [List.map_map]; rfl
      rw [heq]
      exact hnodup_step G st.2 hnodupG_prev
    have hdisj_FG : List.Disjoint (fPre.map Prod.fst) (gStep.map Prod.fst) := by
      intro Q hQ1 hQ2
      simp only [fPre, stepFBool, gStep, stepGBool, List.mem_map, List.mem_flatMap] at hQ1 hQ2
      obtain ⟨_, ⟨⟨R₁, _⟩, hR₁, s₁, _, rfl⟩, rfl⟩ := hQ1
      obtain ⟨_, ⟨⟨R₂, _⟩, hR₂, s₂, _, rfl⟩, hEq⟩ := hQ2
      have hR : R₂ = R₁ := congrArg Prod.snd (Rectangle.consKronecker_injective
        (a₁ := (rectOrient s₂ R₂, R₂)) (a₂ := (rectOrient s₁ R₁, R₁)) hEq)
      exact hdisj_prev R₁ ⟨List.mem_map.mpr ⟨(R₁, _), hR₁, rfl⟩,
        hR ▸ List.mem_map.mpr ⟨(R₂, _), hR₂, rfl⟩⟩
    have hdisj_split : List.Disjoint (fPost.map Prod.fst) (migrated.map Prod.fst) := by
      intro Q hQ1 hQ2
      obtain ⟨⟨R₁, m₁⟩, h1, rfl⟩ := List.mem_map.mp hQ1
      obtain ⟨⟨R₂, m₂⟩, h2, hEq⟩ := List.mem_map.mp hQ2
      simp only [fPost, migrated, List.mem_filter, decide_eq_true_eq] at h1 h2
      dsimp only at hEq
      subst hEq
      have hm_eq : m₁ = m₂ :=
        congrArg Prod.snd (list_eq_of_nodup_map_fst fPre hfPre_nodup h1.1 h2.1 rfl)
      omega
    have hfPost_nodup : (fPost.map Prod.fst).Nodup :=
      list_nodup_map_fst_filter fPre _ hfPre_nodup
    have hmig_nodup : (migrated.map Prod.fst).Nodup :=
      list_nodup_map_fst_filter fPre _ hfPre_nodup
    have hnext_nodup : ((synthStateBool F.toList G.toList tau gamma n (t + 1)).1.map Prod.fst ++
        (synthStateBool F.toList G.toList tau gamma n (t + 1)).2.map Prod.fst).Nodup := by
      change (fPost.map Prod.fst ++
        (gStep ++ migrated.map fun q ↦ (q.1, (q.2 : ℤ))).map Prod.fst).Nodup
      rw [List.map_append]
      have hmig_eq :
          (migrated.map fun q ↦ (q.1, (q.2 : ℤ))).map Prod.fst = migrated.map Prod.fst := by
        rw [List.map_map]; rfl
      rw [hmig_eq, List.nodup_append, List.nodup_append]
      refine ⟨hfPost_nodup,
        ⟨hgStep_nodup, hmig_nodup, fun Q₁ hQ1 Q₂ hQ2 hEq ↦ ?_⟩,
        fun Q₁ hQ1 Q₂ hQ2 hEq ↦ ?_⟩
      · subst hEq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hQ2
        exact hdisj_FG (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩) hQ1
      · subst hEq
        rcases List.mem_append.mp hQ2 with hQg | hQm
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hQ1
          exact hdisj_FG (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩) hQg
        · exact hdisj_split hQ1 hQm
    have hfinset_eq : ((synthStateBool F.toList G.toList tau gamma n (t + 1)).1.map Prod.fst ++
        (synthStateBool F.toList G.toList tau gamma n (t + 1)).2.map Prod.fst).toFinset =
        reindexCovering (Fin.consEquiv fun _ ↦ α) (Fin.consEquiv fun _ ↦ α)
          (kroneckerChoice choose H) := by
      ext Q
      simp only [List.mem_toFinset, List.mem_append, List.mem_map, mem_reindexCovering,
        mem_kroneckerChoice]
      constructor
      · intro hQ
        change (∃ a ∈ fPost, a.1 = Q) ∨
          (∃ a ∈ gStep ++ migrated.map fun q ↦ (q.1, (q.2 : ℤ)), a.1 = Q) at hQ
        have hF_or_G : (∃ a ∈ fPre, a.1 = Q) ∨ (∃ a ∈ gStep, a.1 = Q) := by
          rcases hQ with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
          · exact Or.inl ⟨a, (List.mem_filter.mp ha).1, rfl⟩
          · rcases List.mem_append.mp ha with haG | haM
            · exact Or.inr ⟨a, haG, rfl⟩
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haM
              exact Or.inl ⟨b, (List.mem_filter.mp hb).1, rfl⟩
        rcases hF_or_G with ⟨_, haF, rfl⟩ | ⟨_, haG, rfl⟩
        · simp only [fPre, stepFBool, List.mem_flatMap, List.mem_map] at haF
          obtain ⟨⟨R, m⟩, hRm, s, hs, rfl⟩ := haF
          have hRF : R ∈ prevF := List.mem_map.mpr ⟨(R, m), hRm, rfl⟩
          have hRH : R ∈ H := List.mem_toFinset.mpr (List.mem_append_left _ hRF)
          refine ⟨(rectOrient s R).kronecker R, ⟨R, hRH, rectOrient s R, ?_, rfl⟩, rfl⟩
          dsimp only [choose]
          simp only [hRF, ↓reduceIte]
          unfold rectOrient
          split_ifs
          · exact Finset.mem_toList.mp hs
          · exact mem_transposeCovering.mpr ⟨s, Finset.mem_toList.mp hs, rfl⟩
        · simp only [gStep, stepGBool, List.mem_flatMap, List.mem_map] at haG
          obtain ⟨⟨R, z⟩, hRz, s, hs, rfl⟩ := haG
          have hRG : R ∈ prevG := List.mem_map.mpr ⟨(R, z), hRz, rfl⟩
          have hnotF : R ∉ prevF := fun h ↦ hdisj_prev R ⟨h, hRG⟩
          have hRH : R ∈ H := List.mem_toFinset.mpr (List.mem_append_right _ hRG)
          refine ⟨(rectOrient s R).kronecker R, ⟨R, hRH, rectOrient s R, ?_, rfl⟩, rfl⟩
          dsimp only [choose]
          simp only [hnotF, ↓reduceIte]
          unfold rectOrient
          split_ifs
          · exact Finset.mem_toList.mp hs
          · exact mem_transposeCovering.mpr ⟨s, Finset.mem_toList.mp hs, rfl⟩
      · rintro ⟨_, ⟨R, hRH, S, hS, rfl⟩, rfl⟩
        have hmem_or := List.mem_append.mp (List.mem_toFinset.mp hRH)
        change (∃ a ∈ fPost, a.1 = S.consKronecker R) ∨
          (∃ a ∈ gStep ++ migrated.map fun q ↦ (q.1, (q.2 : ℤ)), a.1 = S.consKronecker R)
        rcases hmem_or with hRF | hRG
        · dsimp only [choose] at hS
          simp only [hRF, ↓reduceIte] at hS
          obtain ⟨⟨R', m⟩, hRm, rfl⟩ := List.mem_map.mp hRF
          have hs_ex : ∃ s ∈ F.toList, rectOrient s R' = S := by
            split_ifs at hS with hrc
            · exact ⟨S, Finset.mem_toList.mpr hS, by
                unfold rectOrient; simp only [hrc, ↓reduceIte]⟩
            · obtain ⟨s, hsF, rfl⟩ := mem_transposeCovering.mp hS
              exact ⟨s, Finset.mem_toList.mpr hsF, by
                unfold rectOrient; simp only [hrc, ↓reduceIte]⟩
          obtain ⟨s, hs, hS_eq⟩ := hs_ex
          let q := ((rectOrient s R').consKronecker R',
            ((m : ℤ) - ⌊Real.logb tau ((s.rows.card : ℝ) / s.cols.card)⌋).toNat)
          have hqF : q ∈ fPre := by
            simp only [fPre, stepFBool, List.mem_flatMap, List.mem_map]
            exact ⟨(R', m), hRm, s, hs, rfl⟩
          by_cases hlt : q.2 < thr
          · exact Or.inl ⟨q, List.mem_filter.mpr ⟨hqF, decide_eq_true hlt⟩, by simp [q, hS_eq]⟩
          · refine Or.inr ⟨(q.1, (q.2 : ℤ)), List.mem_append_right _ ?_, by simp [q, hS_eq]⟩
            exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqF, decide_eq_true (by omega)⟩, rfl⟩
        · have hnotF : R ∉ prevF := fun h ↦ hdisj_prev R ⟨h, hRG⟩
          dsimp only [choose] at hS
          simp only [hnotF, ↓reduceIte] at hS
          obtain ⟨⟨R', z⟩, hRz, rfl⟩ := List.mem_map.mp hRG
          have hs_ex : ∃ s ∈ G.toList, rectOrient s R' = S := by
            split_ifs at hS with hrc
            · exact ⟨S, Finset.mem_toList.mpr hS, by
                unfold rectOrient; simp only [hrc, ↓reduceIte]⟩
            · obtain ⟨s, hsG, rfl⟩ := mem_transposeCovering.mp hS
              exact ⟨s, Finset.mem_toList.mpr hsG, by
                unfold rectOrient; simp only [hrc, ↓reduceIte]⟩
          obtain ⟨s, hs, hS_eq⟩ := hs_ex
          refine Or.inr ⟨((rectOrient s R').consKronecker R',
              z - ⌊Real.logb tau ((s.rows.card : ℝ) / s.cols.card)⌋),
            List.mem_append_left _ ?_, by simp [hS_eq]⟩
          simp only [gStep, stepGBool, List.mem_flatMap, List.mem_map]
          exact ⟨(R', z), hRz, s, hs, rfl⟩
    exact ⟨hnext_nodup, hfinset_eq ▸ hreidx⟩

/-! ### Headline Boolean Theorem 1 statements (`main.tex` `\label{main}`, lines 348–358) -/

/-- Algebraic identity `(r ^ n : ℝ) ^ log_r σ = σ ^ n` for `2 ≤ r` and `0 < σ`. -/
theorem rpow_logb_eq_pow {r : ℕ} (hr : 2 ≤ r) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (((r ^ n : ℕ) : ℝ)) ^ (Real.logb (r : ℝ) σ) = σ ^ n := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  rw [Nat.cast_pow, ← Real.rpow_natCast (r : ℝ) n, ← Real.rpow_mul (by linarith),
    mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hr1.ne' hσ,
    Real.rpow_natCast]

/-- **Theorem 1 (existential-`λ` core form)** (`main.tex` `\label{main}`): given a symmetric
`r × r` Boolean matrix `A`, a compact `L`-covering `F`, and a compact one-sided `L`-covering `G`
with `σ(F) ≤ σ(G)`, if there exists `λ < 0` with `χ_F(λ) < 0` and `σ(G) / σ(F) < μ_G^{2λ}`,
then there exists `C > 0` such that `L_2(A^{⊗n}) ≤ C · (r^n)^{log_r σ(F)}` for every `n : ℕ`. -/
theorem theorem_main_of_exists_lambda {α : Type*} [Fintype α] {mode : CoveringMode}
    {A : Matrix α α Bool} (hSymm : A.IsSymm)
    {F G : Finset (Rectangle α α)}
    (hFcov : IsCovering mode A F) (hFcomp : IsCompact F)
    (hGcov : IsCovering mode A G) (hGcomp : IsCompact G) (hGone : IsOneSided G)
    (hσle : coveringSpectralWeight F ≤ coveringSpectralWeight G)
    (hcond : ∃ lam < 0, charFun F lam < 0 ∧
      coveringSpectralWeight G / coveringSpectralWeight F < (muCoeff G) ^ (2 * lam)) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kroneckerPowBool A n) : ℝ) ≤
        C * (((Fintype.card α ^ n : ℕ) : ℝ)) ^
          Real.logb (Fintype.card α : ℝ) (coveringSpectralWeight F) := by
  classical
  set r := Fintype.card α
  have hr2 : 2 ≤ r := hFcomp.two_le_card
  have hσF_pos : 0 < coveringSpectralWeight F := coveringSpectralWeight_pos hFcomp.nonempty
  let dF := F.toList.map fun R ↦ (R.rows.card, R.cols.card)
  let dG := G.toList.map fun R ↦ (R.rows.card, R.cols.card)
  have hposF : ∀ p ∈ dF, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp; exact ⟨R.rows_card_pos, R.cols_card_pos⟩
  have hFr : ∀ p ∈ dF, p.1 ≤ r ∧ p.2 ≤ r := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Finset.card_le_univ R.rows, Finset.card_le_univ R.cols⟩
  have hposG : ∀ p ∈ dG, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp; exact ⟨R.rows_card_pos, R.cols_card_pos⟩
  have hGr : ∀ p ∈ dG, p.1 ≤ r ∧ p.2 ≤ r := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Finset.card_le_univ R.rows, Finset.card_le_univ R.cols⟩
  have hOneG : ∀ p ∈ dG, p.2 ≤ p.1 := by
    intro p hp; obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hp; exact hGone R (Finset.mem_toList.mp hR)
  have hFne : dF ≠ [] := by
    obtain ⟨R, hR⟩ := hFcomp.nonempty
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨R, Finset.mem_toList.mpr hR, rfl⟩)
  have hGne : dG ≠ [] := by
    obtain ⟨R, hR⟩ := hGcomp.nonempty
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨R, Finset.mem_toList.mpr hR, rfl⟩)
  have hGgt : ∃ p ∈ dG, p.2 < p.1 := by
    obtain ⟨R, hR, hlt⟩ := hGcomp.exists_gt
    exact ⟨(R.rows.card, R.cols.card), List.mem_map.mpr ⟨R, Finset.mem_toList.mpr hR, rfl⟩, hlt⟩
  have hσF_eq : coveringSpectralWeight F = dimSpectralWeight dF :=
    coveringSpectralWeight_eq_dimSpectralWeight F
  have hσG_eq : coveringSpectralWeight G = dimSpectralWeight dG :=
    coveringSpectralWeight_eq_dimSpectralWeight G
  have hcond_dim : ∃ lam < 0, dimCharFun dF lam < 0 ∧
      dimSpectralWeight dG / dimSpectralWeight dF < (dimMuCoeff dG) ^ (2 * lam) := by
    obtain ⟨lam, h1, h2, h3⟩ := hcond
    rw [charFun_eq_dimCharFun] at h2
    rw [hσF_eq, hσG_eq, muCoeff_eq_dimMuCoeff] at h3
    exact ⟨lam, h1, h2, h3⟩
  obtain ⟨lam, tau, gamma, _, htau, hgamma, hchi_app, hpi_pos, hpi_lt1, hC0, hC1⟩ :=
    exists_dim_synthesis_params dF dG hposF hposG hFne hGne hGgt
      (by rwa [← hσF_eq, ← hσG_eq]) hcond_dim
  obtain ⟨C₀, hC₀_pos, hbound⟩ := synthStateDims_complexity_bound (by omega : 1 ≤ r)
    dF dG hposF hFr hposG hGr hOneG (hσF_eq ▸ hσF_pos) (by rwa [← hσF_eq, ← hσG_eq])
    htau hgamma hchi_app hpi_pos hpi_lt1 hC0 hC1
  refine ⟨max C₀ 2, lt_max_of_lt_left hC₀_pos, fun n ↦ ?_⟩
  rw [rpow_logb_eq_pow hr2 hσF_pos n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcov0 := (synthStateBool_covering hSymm hFcov hGcov tau gamma 0 0).2
    have hcomp0 : coveringComplexity
        ((synthStateBool F.toList G.toList tau gamma 0 0).1.map Prod.fst ++
          (synthStateBool F.toList G.toList tau gamma 0 0).2.map Prod.fst).toFinset = 2 := by
      rw [coveringComplexity_eq_sum]
      simp [synthStateBool, unitRect]
    have hle0 : (matrixComplexity mode (kroneckerPowBool A 0) : ℝ) ≤ 2 := by
      exact_mod_cast (hcov0.matrixComplexity_le.trans hcomp0.le)
    rw [pow_zero, mul_one]
    exact hle0.trans (le_max_right C₀ 2)
  · have hcov := synthStateBool_covering hSymm hFcov hGcov tau gamma n n
    have hfPost_empty : (synthStateBool F.toList G.toList tau gamma n n).1 = [] := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [synthStateBool, synthThresh_self, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro q _
      omega
    have hcovG : IsCovering mode (kroneckerPowBool A n)
        ((synthStateBool F.toList G.toList tau gamma n n).2.map Prod.fst).toFinset := by
      simpa [hfPost_empty] using hcov.2
    have hnodupG : ((synthStateBool F.toList G.toList tau gamma n n).2.map Prod.fst).Nodup := by
      simpa [hfPost_empty] using hcov.1
    have hcomp_eq : coveringComplexity
        ((synthStateBool F.toList G.toList tau gamma n n).2.map Prod.fst).toFinset =
        ((synthStateDims dF dG tau gamma n n).2.map fun q ↦ dimComp q.1).sum := by
      rw [coveringComplexity_eq_sum, List.sum_toFinset _ hnodupG,
        ← (synthStateBool_dims F.toList G.toList tau gamma n n).2, List.map_map, List.map_map]
      rfl
    have hle : (matrixComplexity mode (kroneckerPowBool A n) : ℝ) ≤
        C₀ * (dimSpectralWeight dF) ^ n := by
      have h1 : (matrixComplexity mode (kroneckerPowBool A n) : ℝ) ≤
          (((synthStateDims dF dG tau gamma n n).2.map fun q ↦ dimComp q.1).sum : ℝ) := by
        rw [← hcomp_eq]
        exact_mod_cast hcovG.matrixComplexity_le
      exact h1.trans (hbound n hn)
    rw [← hσF_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 2) (pow_nonneg hσF_pos.le n))

/-- **Theorem 1** (`Теорема 1`, `main.tex` `\label{main}`, lines 348–358) for a two-sided compact
`L`-covering `F` with real minimal negative root `λ_F = lambdaRoot F` and a compact one-sided
`L`-covering `G` of a symmetric `r × r` Boolean matrix `A`:
if `σ(G) ≥ σ(F)` and `σ(G) / σ(F) < μ_G^{2 λ_F}`, then `L_2(A^{⊗n}) ≤ C · (r^n)^{log_r σ(F)}`. -/
theorem theorem_main {α : Type*} [Fintype α] {mode : CoveringMode}
    {A : Matrix α α Bool} (hSymm : A.IsSymm)
    {F G : Finset (Rectangle α α)}
    (hFcov : IsCovering mode A F) (hFcomp : IsCompact F)
    (hFtwo : ∃ R ∈ F, R.rows.card < R.cols.card)
    (hGcov : IsCovering mode A G) (hGcomp : IsCompact G) (hGone : IsOneSided G)
    (hσle : coveringSpectralWeight F ≤ coveringSpectralWeight G)
    (hcond : coveringSpectralWeight G / coveringSpectralWeight F <
      (muCoeff G) ^ (2 * lambdaRoot F)) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kroneckerPowBool A n) : ℝ) ≤
        C * (((Fintype.card α ^ n : ℕ) : ℝ)) ^
          Real.logb (Fintype.card α : ℝ) (coveringSpectralWeight F) :=
  theorem_main_of_exists_lambda hSymm hFcov hFcomp hGcov hGcomp hGone hσle
    (exists_lambda_of_lambdaRoot_cond hFcomp hFtwo hGcomp hcond)

/-- Asymptotic `BigO` form of **Theorem 1** (`main.tex` eq. `L_2(A^{⊗n}) ⪯ N^{log_r σ(F)}`). -/
theorem theorem_main_isBigO {α : Type*} [Fintype α] {mode : CoveringMode}
    {A : Matrix α α Bool} (hSymm : A.IsSymm)
    {F G : Finset (Rectangle α α)}
    (hFcov : IsCovering mode A F) (hFcomp : IsCompact F)
    (hFtwo : ∃ R ∈ F, R.rows.card < R.cols.card)
    (hGcov : IsCovering mode A G) (hGcomp : IsCompact G) (hGone : IsOneSided G)
    (hσle : coveringSpectralWeight F ≤ coveringSpectralWeight G)
    (hcond : coveringSpectralWeight G / coveringSpectralWeight F <
      (muCoeff G) ^ (2 * lambdaRoot F)) :
    (fun n : ℕ ↦ (matrixComplexity mode (kroneckerPowBool A n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (((Fintype.card α ^ n : ℕ) : ℝ)) ^
        Real.logb (Fintype.card α : ℝ) (coveringSpectralWeight F)) := by
  obtain ⟨C, _, hC⟩ := theorem_main hSymm hFcov hFcomp hFtwo hGcov hGcomp hGone hσle hcond
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hC n

/-- Extended-real form of **Theorem 1** valid for ALL compact coverings `F` (both two-sided and
one-sided) via `lambdaInf F : EReal` (`main.tex` `\label{main}`). -/
theorem theorem_main_of_compact {α : Type*} [Fintype α] {mode : CoveringMode}
    {A : Matrix α α Bool} (hSymm : A.IsSymm)
    {F G : Finset (Rectangle α α)}
    (hFcov : IsCovering mode A F) (hFcomp : IsCompact F)
    (hGcov : IsCovering mode A G) (hGcomp : IsCompact G) (hGone : IsOneSided G)
    (hσle : coveringSpectralWeight F ≤ coveringSpectralWeight G)
    (hcond : ((coveringSpectralWeight G / coveringSpectralWeight F : ℝ) : EReal) <
      muPowEReal (muCoeff G) (lambdaInf F)) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kroneckerPowBool A n) : ℝ) ≤
        C * (((Fintype.card α ^ n : ℕ) : ℝ)) ^
          Real.logb (Fintype.card α : ℝ) (coveringSpectralWeight F) :=
  theorem_main_of_exists_lambda hSymm hFcov hFcomp hGcov hGcomp hGone hσle
    (exists_lambda_of_lambdaInf_cond hFcomp hGcomp hcond)

/-- One-sided compact specialization of **Theorem 1** (taking `G = F`, `main.tex` line 131). -/
theorem theorem_main_oneSided {α : Type*} [Fintype α] {mode : CoveringMode}
    {A : Matrix α α Bool} (hSymm : A.IsSymm)
    {F : Finset (Rectangle α α)}
    (hFcov : IsCovering mode A F) (hFcomp : IsCompact F) (hFone : IsOneSided F) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kroneckerPowBool A n) : ℝ) ≤
        C * (((Fintype.card α ^ n : ℕ) : ℝ)) ^
          Real.logb (Fintype.card α : ℝ) (coveringSpectralWeight F) := by
  refine theorem_main_of_compact hSymm hFcov hFcomp hFcov hFcomp hFone le_rfl ?_
  rw [lambdaInf_eq_bot_of_isOneSided hFcomp hFone]
  exact EReal.coe_lt_top _

/-! ### Semiring extension of Theorem 1 (`main.tex` lines 82–91) -/

private def wRectOrient {α S : Type*} [CommSemiring S] (s : WeightedRectangle α α S) {t : ℕ}
    (R : WeightedRectangle (Fin t → α) (Fin t → α) S) : WeightedRectangle α α S :=
  if R.rows.card ≤ R.cols.card then s else s.transpose

private theorem wRectOrient_dims {α S : Type*} [CommSemiring S]
    (s : WeightedRectangle α α S) {t : ℕ}
    (R : WeightedRectangle (Fin t → α) (Fin t → α) S) :
    ((wRectOrient s R).consKronecker R |>.rows.card,
      (wRectOrient s R).consKronecker R |>.cols.card) =
    dimOrient (s.rows.card, s.cols.card) (R.rows.card, R.cols.card) := by
  unfold wRectOrient
  split_ifs with h
  · rw [dimOrient_of_le (s := (s.rows.card, s.cols.card)) (p := (R.rows.card, R.cols.card)) h]
    simp
  · rw [dimOrient_of_gt (s := (s.rows.card, s.cols.card)) (p := (R.rows.card, R.cols.card)) h]
    simp

private def unitWRect (α S : Type*) [CommSemiring S] :
    WeightedRectangle (Fin 0 → α) (Fin 0 → α) S where
  rows := {Fin.elim0}
  cols := {Fin.elim0}
  rows_nonempty := singleton_nonempty _
  cols_nonempty := singleton_nonempty _
  rowVec _ := 1
  colVec _ := 1
  rowVec_eq_zero i hi := absurd (mem_singleton.mpr (Subsingleton.elim i Fin.elim0)) hi
  colVec_eq_zero j hj := absurd (mem_singleton.mpr (Subsingleton.elim j Fin.elim0)) hj

private noncomputable def stepFSemiring {α S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α α S)) (tau : ℝ) {t : ℕ}
    (L : List (WeightedRectangle (Fin t → α) (Fin t → α) S × ℕ)) :
    List (WeightedRectangle (Fin (t + 1) → α) (Fin (t + 1) → α) S × ℕ) :=
  L.flatMap fun (R, m) ↦
    F.map fun s ↦
      ((wRectOrient s R).consKronecker R,
        ((m : ℤ) - ⌊Real.logb tau ((s.rows.card : ℝ) / s.cols.card)⌋).toNat)

private noncomputable def stepGSemiring {α S : Type*} [CommSemiring S]
    (G : List (WeightedRectangle α α S)) (tau : ℝ) {t : ℕ}
    (L : List (WeightedRectangle (Fin t → α) (Fin t → α) S × ℤ)) :
    List (WeightedRectangle (Fin (t + 1) → α) (Fin (t + 1) → α) S × ℤ) :=
  L.flatMap fun (R, z) ↦
    G.map fun s ↦
      ((wRectOrient s R).consKronecker R,
        z - ⌊Real.logb tau ((s.rows.card : ℝ) / s.cols.card)⌋)

private noncomputable def synthStateSemiring {α S : Type*} [CommSemiring S]
    (F G : List (WeightedRectangle α α S)) (tau gamma : ℝ) (n : ℕ) :
    ∀ t : ℕ, List (WeightedRectangle (Fin t → α) (Fin t → α) S × ℕ) ×
      List (WeightedRectangle (Fin t → α) (Fin t → α) S × ℤ)
  | 0 => ([(unitWRect α S, 0)], [])
  | t + 1 =>
    let prev := synthStateSemiring F G tau gamma n t
    let fPre := stepFSemiring F tau prev.1
    let thr := synthThresh gamma n (t + 1)
    let migrated := fPre.filter fun q ↦ decide (thr ≤ q.2)
    let fPost := fPre.filter fun q ↦ decide (q.2 < thr)
    let gNext := stepGSemiring G tau prev.2 ++ migrated.map fun q ↦ (q.1, (q.2 : ℤ))
    (fPost, gNext)

private theorem synthStateSemiring_dims {α S : Type*} [CommSemiring S]
    (F G : List (WeightedRectangle α α S)) (tau gamma : ℝ) (n t : ℕ) :
    ((synthStateSemiring F G tau gamma n t).1.map fun q ↦
        ((q.1.rows.card, q.1.cols.card), q.2)) =
      (synthStateDims (F.map fun R ↦ (R.rows.card, R.cols.card))
        (G.map fun R ↦ (R.rows.card, R.cols.card)) tau gamma n t).1 ∧
    ((synthStateSemiring F G tau gamma n t).2.map fun q ↦
        ((q.1.rows.card, q.1.cols.card), q.2)) =
      (synthStateDims (F.map fun R ↦ (R.rows.card, R.cols.card))
        (G.map fun R ↦ (R.rows.card, R.cols.card)) tau gamma n t).2 := by
  let dF := F.map fun R ↦ (R.rows.card, R.cols.card)
  let dG := G.map fun R ↦ (R.rows.card, R.cols.card)
  have hmapF : ∀ {k : ℕ} (L : List (WeightedRectangle (Fin k → α) (Fin k → α) S × ℕ)),
      ((stepFSemiring F tau L).map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) =
        stepFDims dF tau (L.map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) := by
    intro k L
    unfold stepFSemiring
    rw [stepFDims_eq_flatMap, List.map_flatMap, List.flatMap_map]
    congr 1; funext ⟨R, m⟩
    dsimp only [dF]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ ↦ ?_
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    exact wRectOrient_dims s R
  have hmapG : ∀ {k : ℕ} (L : List (WeightedRectangle (Fin k → α) (Fin k → α) S × ℤ)),
      ((stepGSemiring G tau L).map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) =
        stepGDims dG tau (L.map fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)) := by
    intro k L
    unfold stepGSemiring
    rw [stepGDims_eq_flatMap, List.map_flatMap, List.flatMap_map]
    congr 1; funext ⟨R, z⟩
    dsimp only [dG]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ ↦ ?_
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    exact wRectOrient_dims s R
  induction t with
  | zero => simp [synthStateSemiring, synthStateDims_zero, unitWRect]
  | succ t ih =>
    simp only [synthStateSemiring, synthStateDims_succ, List.map_append]
    constructor
    · rw [← ih.1, ← hmapF, List.filter_map]; rfl
    · rw [hmapG, ih.2]
      congr 1
      rw [List.map_map]
      have h1 : ((stepFSemiring F tau (synthStateSemiring F G tau gamma n t).1).filter
          fun q ↦ decide (synthThresh gamma n (t + 1) ≤ q.2)).map
          ((fun q : WeightedRectangle (Fin (t + 1) → α) (Fin (t + 1) → α) S × ℤ ↦
            ((q.1.rows.card, q.1.cols.card), q.2)) ∘ fun q ↦ (q.1, (q.2 : ℤ))) =
          (((stepFSemiring F tau (synthStateSemiring F G tau gamma n t).1).filter
            fun q ↦ decide (synthThresh gamma n (t + 1) ≤ q.2)).map
            fun q ↦ ((q.1.rows.card, q.1.cols.card), q.2)).map fun q ↦ (q.1, (q.2 : ℤ)) := by
        rw [List.map_map]; rfl
      rw [h1]; congr 1; rw [← ih.1, ← hmapF, List.filter_map]; rfl

private theorem list_sum_matrix_apply {m n S : Type*} [AddCommMonoid S]
    (L : List (Matrix m n S)) (i : m) (j : n) :
    L.sum i j = (L.map fun M ↦ M i j).sum := by
  induction L with
  | nil => simp
  | cons M Ms ih => simp [ih]

private theorem synthStateSemiring_covering {α S : Type*} [CommSemiring S]
    {A : Matrix α α S} (hSymm : A.IsSymm)
    {F G : List (WeightedRectangle α α S)}
    (hF : IsSemiringCovering A F) (hG : IsSemiringCovering A G)
    (tau gamma : ℝ) (n t : ℕ) :
    IsSemiringCovering (A.kroneckerPow t)
      ((synthStateSemiring F G tau gamma n t).1.map Prod.fst ++
        (synthStateSemiring F G tau gamma n t).2.map Prod.fst) := by
  have hFT : (F.map fun s ↦ s.transpose.toMatrix).sum = A := by
    have : (F.map fun s ↦ s.transpose.toMatrix).sum =
        (F.map WeightedRectangle.toMatrix).sumᵀ := by
      ext i j
      rw [Matrix.transpose_apply, list_sum_matrix_apply, list_sum_matrix_apply, List.map_map,
        List.map_map]
      congr 1; refine List.map_congr_left fun s _ ↦ ?_
      simp [WeightedRectangle.toMatrix_transpose]
    rw [this, hF, hSymm.eq]
  have hGT : (G.map fun s ↦ s.transpose.toMatrix).sum = A := by
    have : (G.map fun s ↦ s.transpose.toMatrix).sum =
        (G.map WeightedRectangle.toMatrix).sumᵀ := by
      ext i j
      rw [Matrix.transpose_apply, list_sum_matrix_apply, list_sum_matrix_apply, List.map_map,
        List.map_map]
      congr 1; refine List.map_congr_left fun s _ ↦ ?_
      simp [WeightedRectangle.toMatrix_transpose]
    rw [this, hG, hSymm.eq]
  have hstep_sum : ∀ {k : ℕ} {γ : Type}
      (B : List (WeightedRectangle α α S))
      (hB : (B.map WeightedRectangle.toMatrix).sum = A)
      (hBT : (B.map fun s ↦ s.transpose.toMatrix).sum = A)
      (L : List (WeightedRectangle (Fin k → α) (Fin k → α) S × γ))
      (x y : Fin (k + 1) → α),
      (((L.flatMap fun (R, _) ↦ B.map fun s ↦ (wRectOrient s R).consKronecker R).map
        WeightedRectangle.toMatrix).sum) x y =
      A (x 0) (y 0) * ((L.map (WeightedRectangle.toMatrix ∘ Prod.fst)).sum)
        (Fin.tail x) (Fin.tail y) := by
    intro k _ B hB hBT L x y
    rw [list_sum_matrix_apply, list_sum_matrix_apply, List.map_map, List.map_map]
    induction L with
    | nil => simp
    | cons a as ihL =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, mul_add, ihL]
      congr 1
      rw [List.map_map]
      have hterm : (B.map (((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix) ∘
          fun s ↦ (wRectOrient s a.1).consKronecker a.1)).sum =
          (B.map fun s ↦ (wRectOrient s a.1).toMatrix (x 0) (y 0)).sum *
            a.1.toMatrix (Fin.tail x) (Fin.tail y) := by
        have hmul : ∀ (l : List (WeightedRectangle α α S)),
            (l.map fun s ↦ (wRectOrient s a.1).toMatrix (x 0) (y 0) *
              a.1.toMatrix (Fin.tail x) (Fin.tail y)).sum =
            (l.map fun s ↦ (wRectOrient s a.1).toMatrix (x 0) (y 0)).sum *
              a.1.toMatrix (Fin.tail x) (Fin.tail y) := by
          intro l
          induction l with
          | nil => simp
          | cons s ss ihs => simp only [List.map_cons, List.sum_cons, ihs, add_mul]
        rw [← hmul]
        congr 1; refine List.map_congr_left fun s _ ↦ ?_
        exact WeightedRectangle.consKronecker_toMatrix _ _ x y
      rw [hterm]
      congr 1
      unfold wRectOrient
      split_ifs
      · rw [← hB, list_sum_matrix_apply, List.map_map]; rfl
      · rw [← hBT, list_sum_matrix_apply, List.map_map]; rfl
  induction t with
  | zero =>
    rw [isSemiringCovering_iff]
    ext x y
    simp [synthStateSemiring, unitWRect, WeightedRectangle.toMatrix_apply,
      Matrix.kroneckerPow_apply]
  | succ t ih =>
    rw [isSemiringCovering_iff] at ih ⊢
    ext x y
    simp only [synthStateSemiring, List.map_append, List.sum_append, Matrix.add_apply]
    set st := synthStateSemiring F G tau gamma n t
    set fPre := stepFSemiring F tau st.1
    set thr := synthThresh gamma n (t + 1)
    have hsplit_filter : ∀ (L : List (WeightedRectangle (Fin (t + 1) → α)
        (Fin (t + 1) → α) S × ℕ)) (f : WeightedRectangle (Fin (t + 1) → α)
        (Fin (t + 1) → α) S → S),
        ((L.filter fun q ↦ decide (q.2 < thr)).map (f ∘ Prod.fst)).sum +
        ((L.filter fun q ↦ decide (thr ≤ q.2)).map (f ∘ Prod.fst)).sum =
        (L.map (f ∘ Prod.fst)).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons a as ihl =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hlt : a.2 < thr
        · have hge : ¬ (thr ≤ a.2) := by omega
          simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          rw [add_assoc, ihl]
        · have hge : thr ≤ a.2 := by omega
          simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          rw [← ihl]
          ac_rfl
    have hmig_map : (((fPre.filter fun q ↦ decide (thr ≤ q.2)).map fun q ↦ (q.1, (q.2 : ℤ))).map
        Prod.fst) = (fPre.filter fun q ↦ decide (thr ≤ q.2)).map Prod.fst := by
      rw [List.map_map]; rfl
    rw [hmig_map]
    simp only [list_sum_matrix_apply, List.map_map]
    have hassoc :
        ((fPre.filter fun q ↦ decide (q.2 < thr)).map
          ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum +
        (((stepGSemiring G tau st.2).map
          ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum +
        ((fPre.filter fun q ↦ decide (thr ≤ q.2)).map
          ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum) =
        ((fPre.map ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum) +
        ((stepGSemiring G tau st.2).map
          ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum := by
      have hs := hsplit_filter fPre ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix)
      calc _ = (((fPre.filter fun q ↦ decide (q.2 < thr)).map
            ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum +
          ((fPre.filter fun q ↦ decide (thr ≤ q.2)).map
            ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum) +
          ((stepGSemiring G tau st.2).map
            ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst)).sum := by
            ac_rfl
        _ = _ := congrArg (· + _) hs
    rw [hassoc]
    have hf_eq : (fPre.map ((fun M : Matrix _ _ S ↦ M x y) ∘
        WeightedRectangle.toMatrix ∘ Prod.fst)).sum =
        A (x 0) (y 0) * ((st.1.map (WeightedRectangle.toMatrix ∘ Prod.fst)).sum)
          (Fin.tail x) (Fin.tail y) := by
      have h1 := hstep_sum F hF hFT st.1 x y
      rw [list_sum_matrix_apply, List.map_map] at h1
      have h2 : fPre.map ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst) =
          (st.1.flatMap fun (R, _) ↦ F.map fun s ↦ (wRectOrient s R).consKronecker R).map
            ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix) := by
        unfold fPre stepFSemiring
        rw [List.map_flatMap, List.map_flatMap]
        congr 1; funext ⟨R, m⟩
        rw [List.map_map, List.map_map]; rfl
      rw [h2, h1]
    have hg_eq : ((stepGSemiring G tau st.2).map ((fun M : Matrix _ _ S ↦ M x y) ∘
        WeightedRectangle.toMatrix ∘ Prod.fst)).sum =
        A (x 0) (y 0) * ((st.2.map (WeightedRectangle.toMatrix ∘ Prod.fst)).sum)
          (Fin.tail x) (Fin.tail y) := by
      have h1 := hstep_sum G hG hGT st.2 x y
      rw [list_sum_matrix_apply, List.map_map] at h1
      have h2 : (stepGSemiring G tau st.2).map
            ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix ∘ Prod.fst) =
          (st.2.flatMap fun (R, _) ↦ G.map fun s ↦ (wRectOrient s R).consKronecker R).map
            ((fun M : Matrix _ _ S ↦ M x y) ∘ WeightedRectangle.toMatrix) := by
        unfold stepGSemiring
        rw [List.map_flatMap, List.map_flatMap]
        congr 1; funext ⟨R, z⟩
        rw [List.map_map, List.map_map]; rfl
      rw [h2, h1]
    rw [hf_eq, hg_eq, ← mul_add]
    have hih_apply :
        ((st.1.map (WeightedRectangle.toMatrix ∘ Prod.fst)).sum) (Fin.tail x) (Fin.tail y) +
        ((st.2.map (WeightedRectangle.toMatrix ∘ Prod.fst)).sum) (Fin.tail x) (Fin.tail y) =
        A.kroneckerPow t (Fin.tail x) (Fin.tail y) := by
      have h := congrFun (congrFun ih (Fin.tail x)) (Fin.tail y)
      simpa [List.map_append, List.sum_append, List.map_map] using h
    rw [hih_apply, Matrix.kroneckerPow_apply, Matrix.kroneckerPow_apply, Fin.prod_univ_succ]
    rfl

/-- **Semiring extension of Theorem 1** (`main.tex` remark, lines 82–91): for any symmetric matrix
`A : Matrix α α S` over a commutative semiring `S`, any compact semiring covering `F` and compact
one-sided semiring covering `G` with `σ(F) ≤ σ(G)` satisfying `∃ λ < 0, χ_F(λ) < 0 ∧
σ(G)/σ(F) < μ_G^{2λ}`, the depth-2 algebraic linear circuit complexity satisfies
`semiringComplexity (A.kroneckerPow n) ≤ C · (r^n)^{log_r σ(F)}`. -/
theorem theorem_main_semiring {α S : Type*} [Fintype α] [CommSemiring S]
    {A : Matrix α α S} (hSymm : A.IsSymm)
    {F G : List (WeightedRectangle α α S)}
    (hFcov : IsSemiringCovering A F) (hFcomp : IsSemiringCompact F)
    (hGcov : IsSemiringCovering A G) (hGone : IsSemiringOneSided G)
    (hGgt : ∃ R ∈ G, R.cols.card < R.rows.card)
    (hσle : semiringCoveringSpectralWeight F ≤ semiringCoveringSpectralWeight G)
    (hcond : ∃ lam < 0, semiringCharFun F lam < 0 ∧
      semiringCoveringSpectralWeight G / semiringCoveringSpectralWeight F <
        (semiringMuCoeff G) ^ (2 * lam)) :
    ∃ C > 0, ∀ n : ℕ,
      (semiringComplexity (A.kroneckerPow n) : ℝ) ≤
        C * (((Fintype.card α ^ n : ℕ) : ℝ)) ^
          Real.logb (Fintype.card α : ℝ) (semiringCoveringSpectralWeight F) := by
  set r := Fintype.card α
  let dF := F.map fun R ↦ (R.rows.card, R.cols.card)
  let dG := G.map fun R ↦ (R.rows.card, R.cols.card)
  have hposF : ∀ p ∈ dF, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨R.rows_nonempty.card_pos, R.cols_nonempty.card_pos⟩
  have hFr : ∀ p ∈ dF, p.1 ≤ r ∧ p.2 ≤ r := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Finset.card_le_univ R.rows, Finset.card_le_univ R.cols⟩
  have hposG : ∀ p ∈ dG, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨R.rows_nonempty.card_pos, R.cols_nonempty.card_pos⟩
  have hGr : ∀ p ∈ dG, p.1 ≤ r ∧ p.2 ≤ r := by
    intro p hp; obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Finset.card_le_univ R.rows, Finset.card_le_univ R.cols⟩
  have hOneG : ∀ p ∈ dG, p.2 ≤ p.1 := by
    intro p hp; obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hp; exact hGone R hR
  have hGgt' : ∃ p ∈ dG, p.2 < p.1 := by
    obtain ⟨R, hR, hlt⟩ := hGgt
    exact ⟨(R.rows.card, R.cols.card), List.mem_map.mpr ⟨R, hR, rfl⟩, hlt⟩
  have hr2 : 2 ≤ r := by
    obtain ⟨R, _, hlt⟩ := hGgt
    have h1 : 1 ≤ R.cols.card := R.cols_nonempty.card_pos
    have h2 : 2 ≤ R.rows.card := by omega
    exact h2.trans (Finset.card_le_univ R.rows)
  have hFne : dF ≠ [] := by
    intro hemp
    obtain ⟨x, _, hx⟩ := hFcomp
    have hF0 : F = [] := List.map_eq_nil_iff.mp hemp
    simp [hF0] at hx
  have hGne : dG ≠ [] := by
    obtain ⟨p, hp, _⟩ := hGgt'
    exact List.ne_nil_of_mem hp
  have hσF_eq : semiringCoveringSpectralWeight F = dimSpectralWeight dF :=
    semiringCoveringSpectralWeight_eq_dimSpectralWeight F
  have hσG_eq : semiringCoveringSpectralWeight G = dimSpectralWeight dG :=
    semiringCoveringSpectralWeight_eq_dimSpectralWeight G
  have hμ_eq : semiringMuCoeff G = dimMuCoeff dG :=
    semiringMuCoeff_eq_dimMuCoeff G
  have hσF_pos : 0 < dimSpectralWeight dF := by
    cases hd : dF with
    | nil => exact absurd hd hFne
    | cons p ps =>
      have hp := hposF p (hd ▸ List.mem_cons_self ..)
      have hhead : 0 < Real.sqrt ((p.1 : ℝ) * p.2) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hp.2))
      have htail : 0 ≤ dimSpectralWeight ps :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          exact Real.sqrt_nonneg _
      rw [dimSpectralWeight_cons]
      exact add_pos_of_pos_of_nonneg hhead htail
  have hcond_dim : ∃ lam < 0, dimCharFun dF lam < 0 ∧
      dimSpectralWeight dG / dimSpectralWeight dF < (dimMuCoeff dG) ^ (2 * lam) := by
    obtain ⟨lam, h1, h2, h3⟩ := hcond
    rw [hσF_eq, hσG_eq, hμ_eq] at h3
    exact ⟨lam, h1, h2, h3⟩
  obtain ⟨lam, tau, gamma, _, htau, hgamma, hchi_app, hpi_pos, hpi_lt1, hC0, hC1⟩ :=
    exists_dim_synthesis_params dF dG hposF hposG hFne hGne hGgt'
      (by rwa [← hσF_eq, ← hσG_eq]) hcond_dim
  obtain ⟨C₀, hC₀_pos, hbound⟩ := synthStateDims_complexity_bound (by omega : 1 ≤ r)
    dF dG hposF hFr hposG hGr hOneG hσF_pos (by rwa [← hσF_eq, ← hσG_eq])
    htau hgamma hchi_app hpi_pos hpi_lt1 hC0 hC1
  refine ⟨max C₀ 2, lt_max_of_lt_left hC₀_pos, fun n ↦ ?_⟩
  rw [rpow_logb_eq_pow hr2 (hσF_eq ▸ hσF_pos) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcov0 := synthStateSemiring_covering hSymm hFcov hGcov tau gamma 0 0
    have hcomp0 : semiringCoveringComplexity
        ((synthStateSemiring F G tau gamma 0 0).1.map Prod.fst ++
          (synthStateSemiring F G tau gamma 0 0).2.map Prod.fst) = 2 := by
      rw [semiringCoveringComplexity_eq_sum]
      simp [synthStateSemiring, unitWRect, WeightedRectangle.complexity_eq_add]
    have hle0 : (semiringComplexity (A.kroneckerPow 0) : ℝ) ≤ 2 := by
      exact_mod_cast (hcov0.semiringComplexity_le.trans hcomp0.le)
    rw [pow_zero, mul_one]
    exact hle0.trans (le_max_right C₀ 2)
  · have hcov := synthStateSemiring_covering hSymm hFcov hGcov tau gamma n n
    have hfPost_empty : (synthStateSemiring F G tau gamma n n).1 = [] := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [synthStateSemiring, synthThresh_self, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro q _
      omega
    have hcovG : IsSemiringCovering (A.kroneckerPow n)
        ((synthStateSemiring F G tau gamma n n).2.map Prod.fst) := by
      simpa [hfPost_empty] using hcov
    have hcomp_eq : semiringCoveringComplexity
        ((synthStateSemiring F G tau gamma n n).2.map Prod.fst) =
        ((synthStateDims dF dG tau gamma n n).2.map fun q ↦ dimComp q.1).sum := by
      rw [semiringCoveringComplexity_eq_sum,
        ← (synthStateSemiring_dims F G tau gamma n n).2, List.map_map, List.map_map]
      rfl
    have hle : (semiringComplexity (A.kroneckerPow n) : ℝ) ≤
        C₀ * (dimSpectralWeight dF) ^ n := by
      have h1 : (semiringComplexity (A.kroneckerPow n) : ℝ) ≤
          (((synthStateDims dF dG tau gamma n n).2.map fun q ↦ dimComp q.1).sum : ℝ) := by
        rw [← hcomp_eq]
        exact_mod_cast hcovG.semiringComplexity_le
      exact h1.trans (hbound n hn)
    rw [← hσF_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 2)
      (pow_nonneg (hσF_eq ▸ hσF_pos).le n))

end Papers.arxiv_2212_01776
