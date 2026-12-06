module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.IteratedAmbient

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Iterated Composite Ramsey Theorem for `arxiv-2210.14311`

This module formalizes Claim 4.6 (`claim_iterated_full`) and Proposition 4.5
(`prop_iterated_full`) from Section 4 of Matt Bowen's *Composite Ramsey theorems via trees*
over the positive polynomial spaces `PolySpace n` (re-exporting `prop_iterated_full_ambient`
from `IteratedAmbient`).

## Main declarations

- `Papers.«arxiv-2210.14311».propIterBaseFamily`: the level-indexed `k`-composite Ramsey
  family `{ {x * b, x + p'(b) : x ∈ X, b ∈ B, p' ∈ P'} : |X| = k, B ∈ ℬ m }` on `PolySpace m`.
- `Papers.«arxiv-2210.14311».claim_iterated_full`: **Claim 4.6 (`iterated full`)**, building the
  depth-`(R + 1)` forward color-focusing tree and shifted base families on `PolySpace (n + 1)`
  with `iterDenomSet` and `iterShiftPolySet`.
- `Papers.«arxiv-2210.14311».prop_iterated_full`: **Proposition 4.5 (`prop iterated full`)**,
  deduced from `claim_iterated_full` without extra nonemptiness assumptions on `ℬ`.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`, lines 478–516):
  - Proposition 4.5 (`prop iterated full`): `prop_iterated_full`.
  - Claim 4.6 (`iterated full`): `claim_iterated_full`.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-- The level-`m` `k`-composite Ramsey family
`{ {x * b, x + p'(b) : x ∈ X, b ∈ B, p' ∈ P'} : |X| = k, B ∈ ℬ m }`
inside `PolySpace m`. -/
def propIterBaseFamily (k : ℕ+) (ℬ : ∀ m : ℕ, Set (Finset (PolySpace m)))
    (m : ℕ) (P' : Finset (PolySpace (m + 1))) : Set (Finset (PolySpace m)) :=
  {C : Finset (PolySpace m) | ∃ (X B : Finset (PolySpace m))
    (evP' : PolySpace (m + 1) → PolySpace m → PolySpace m),
    X.card = (k : ℕ) ∧ B ∈ ℬ m ∧
    (∀ p' ∈ P', ∀ b ∈ B, evalFrac p'.1 b.1 = ambientToFrac m (evP' p' b).1) ∧
    (C : Set (PolySpace m)) =
      {y : PolySpace m | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
        {y : PolySpace m | ∃ x ∈ X, ∃ b ∈ B, ∃ p' ∈ P', y = x + evP' p' b}}

/-- Unfolding equivalence for `propIterBaseFamily`. -/
lemma propIterBaseFamily_iff (k : ℕ+) (ℬ : ∀ m : ℕ, Set (Finset (PolySpace m)))
    (m : ℕ) (P' : Finset (PolySpace (m + 1))) (C : Finset (PolySpace m)) :
    C ∈ propIterBaseFamily k ℬ m P' ↔
      ∃ (X B : Finset (PolySpace m))
        (evP' : PolySpace (m + 1) → PolySpace m → PolySpace m),
        X.card = (k : ℕ) ∧ B ∈ ℬ m ∧
        (∀ p' ∈ P', ∀ b ∈ B, evalFrac p'.1 b.1 = ambientToFrac m (evP' p' b).1) ∧
        (C : Set (PolySpace m)) =
          {y : PolySpace m | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
            {y : PolySpace m | ∃ x ∈ X, ∃ b ∈ B, ∃ p' ∈ P', y = x + evP' p' b} :=
  Iff.rfl

/-- **Claim 4.6 (`iterated full`)**: forward color-focusing tree of depth `R + 1` for an
evaluation-closed family `ℬ` whose `k`-composite families `propIterBaseFamily k ℬ m Q` are
Ramsey at every level. -/
theorem claim_iterated_full
    (k : ℕ+) {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))}
    (hℬ_eval : IsEvalClosedFamily ℬ)
    (hBase : ∀ (m : ℕ) (Q : Finset (PolySpace (m + 1))),
      IsFinsetRamseyOn (propIterBaseFamily k ℬ m Q))
    {n : ℕ} (P' P : Finset (PolySpace (n + 1))) {R : ℕ} (hR : 1 ≤ R)
    (c : PolySpace n → Fin R) :
    ∃ (P_fin W_fin : ℕ → Finset (PolySpace (n + 1))) (d : ℕ → PolySpace n)
      (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (A_tree : ∀ m : Fin (R + 2),
        LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Set (PolySpace n))
      (color_of : ∀ m : Fin (R + 2),
        LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Fin R),
      (∀ g : PolySpace (n + 1) → Fin R,
        ∃ S ∈ propIterBaseFamily k ℬ (n + 1) (iterShiftPolySet P' ∅),
          S ⊆ P_fin 0 ∧ ∃ col : Fin R, ∀ y ∈ S, g y = col) ∧
      (∀ r ≤ R, ∀ g : PolySpace (n + 1) → Fin R,
        ∃ (S X_r B_r W_B : Finset (PolySpace (n + 1)))
          (evQ : PolySpace (n + 2) → PolySpace (n + 1) → PolySpace (n + 1)) (γ : Fin R),
          S ⊆ P_fin r ∧ X_r.card = (k : ℕ) ∧ B_r ∈ ℬ (n + 1) ∧
          X_r ⊆ W_fin r ∧ B_r ⊆ W_B ∧ W_B ⊆ W_fin r ∧
          (∀ [DecidableEq (PolySpace n)] {d' : PolySpace n}
            {f : PolySpace (n + 1) → PolySpace n},
            (∀ w ∈ W_B, evalFrac w.1 d'.1 = ambientToFrac n (f w).1) →
            (∀ w ∈ W_B, ambientToFrac n (f w).1 ≠ 1) →
            Set.InjOn f (W_B : Set (PolySpace (n + 1))) → B_r.image f ∈ ℬ n) ∧
          (∀ p' ∈ P', ∀ b ∈ B_r, compPolySpace p' b ∈ W_fin r) ∧
          (∀ p' ∈ P', ∀ b ∈ B_r, ∀ D ∈ iterDenomSet P_fin ev r,
            divCompPolySpace p' b D ∈ W_fin r) ∧
          (∀ q' ∈ iterShiftPolySet P' (iterDenomSet P_fin ev r), ∀ b ∈ B_r,
            evalFrac q'.1 b.1 = ambientToFrac (n + 1) (evQ q' b).1) ∧
          (S : Set (PolySpace (n + 1))) =
            {y | ∃ x ∈ X_r, ∃ b ∈ B_r, y = x * b} ∪
              {y | ∃ x ∈ X_r, ∃ b ∈ B_r,
                ∃ q' ∈ iterShiftPolySet P' (iterDenomSet P_fin ev r), y = x + evQ q' b} ∧
          ∀ y ∈ S, g y = γ) ∧
      (∀ s ≤ R, P_fin s ⊆ W_fin s ∧
        (∀ p ∈ W_fin s, evalFrac p.1 (d s).1 = ambientToFrac n (ev s p).1 ∧
          ambientToFrac n (ev s p).1 ≠ 1) ∧
        Set.InjOn (ev s) (W_fin s : Set (PolySpace (n + 1)))) ∧
      (∀ m : Fin (R + 2), ∀ t, (A_tree m t).Infinite) ∧
      (∀ m : Fin (R + 2), ∀ t, ∀ x ∈ A_tree m t, c x = color_of m t) ∧
      (∀ (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) (k' : ℕ),
        m.1 ≤ k' → k' ≤ R →
        ∀ q : ℕ → PolySpace (n + 1), (∀ s, m.1 ≤ s → s ≤ k' → q s ∈ P_fin s) →
        ∀ x ∈ A_tree m t, ∀ p ∈ P, ∃ w : PolySpace n,
          evalFrac p.1 (intervalProd (fun s ↦ ev s (q s)) m.1 k').1 = ambientToFrac n w.1 ∧
          c (x + w) = color_of m t) ∧
      (∀ (m : ℕ) (hm : m < R + 1)
        (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩) (p : ↥(P_fin m)),
        (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
          A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p)) := by
  classical
  let Q_of : Finset (PolySpace n) → Finset (PolySpace (n + 2)) := fun 𝒟 ↦
    iterShiftPolySet P' 𝒟
  let getP : Finset (PolySpace n) → Finset (PolySpace (n + 1)) := fun 𝒟 ↦
    ((hBase (n + 1) (Q_of 𝒟)).exists_finset_ramsey hR).choose
  let getExtra : ∀ {𝒟} (S : Finset (PolySpace (n + 1))),
      S ∈ propIterBaseFamily k ℬ (n + 1) (Q_of 𝒟) → Finset (PolySpace (n + 1)) :=
    fun {𝒟} _ hS ↦
      let X := hS.choose; let B := hS.choose_spec.choose
      have hB : B ∈ ℬ (n + 1) := hS.choose_spec.choose_spec.choose_spec.2.1
      X ∪ ((isEvalClosedFamily_iff ℬ).mp hℬ_eval n B hB).choose ∪
        (P' ×ˢ B).image (fun pb ↦ compPolySpace pb.1 pb.2) ∪
        ((P' ×ˢ B) ×ˢ 𝒟).image (fun pbD ↦ divCompPolySpace pbD.1.1 pbD.1.2 pbD.2)
  let stepPair :
      Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1)) :=
    fun 𝒟 ↦ (getP 𝒟, getP 𝒟 ∪ ((getP 𝒟).powerset.biUnion fun S ↦
      if hS : S ∈ propIterBaseFamily k ℬ (n + 1) (Q_of 𝒟) then getExtra S hS else ∅))
  have hPair_sub : ∀ 𝒟, (stepPair 𝒟).1 ⊆ (stepPair 𝒟).2 := fun _ ↦
    Finset.subset_union_left
  let P_ext : Finset (PolyAmbient (n + 1)) := P.image Subtype.val
  obtain ⟨col₀, P_f, W_f, d, ev, w, A, A', hPW, hA'_ps, hA'_col, hA'_sub, hA'_A, hev_eq, hev_inj,
    hw_eq, hA_shift, hA'_mono⟩ :=
    buildFocusingTree_ne_one hR (Nat.succ_pos R) P_ext c stepPair
  have hPW_le : ∀ r ≤ R, (P_f r, W_f r) = stepPair (iterDenomSet P_f ev r) := fun r hr ↦
    hPW r (Nat.lt_succ_of_le hr)
  let A_empty : Set (PolySpace n) := A' R
  have hA_inf : A_empty.Infinite := by
    dsimp only [A_empty]
    exact isAddPiecewiseSyndeticSet_infinite hA'_ps
  let a₀ : PolySpace n := hA_inf.nonempty.some
  have ha₀ : a₀ ∈ A_empty := hA_inf.nonempty.some_mem
  let treeFn (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_f s.1)) m) (s : ℕ) : PolySpace n :=
    if hs : s < m.1 then ev s (t ⟨s, hs⟩).1 else polySpaceDefault n
  let treeProd (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_f s.1)) m) : PolySpace n :=
    intervalProd (treeFn m t) 0 (m.1 - 1)
  let A_tree (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_f s.1)) m) : Set (PolySpace n) :=
    if m.1 = 0 then A_empty else (fun a : PolySpace n ↦ treeProd m t * a) '' A_empty
  let color_of (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_f s.1)) m) : Fin R :=
    if m.1 = 0 then col₀ else c (a₀ * treeProd m t)
  have hProperty2 : ∀ r ≤ R, ∀ g : PolySpace (n + 1) → Fin R,
      ∃ (S X_r B_r W_B : Finset (PolySpace (n + 1)))
        (evQ : PolySpace (n + 2) → PolySpace (n + 1) → PolySpace (n + 1)) (γ : Fin R),
        S ⊆ P_f r ∧ X_r.card = (k : ℕ) ∧ B_r ∈ ℬ (n + 1) ∧
        X_r ⊆ W_f r ∧ B_r ⊆ W_B ∧ W_B ⊆ W_f r ∧
        (∀ [DecidableEq (PolySpace n)] {d' : PolySpace n}
          {f : PolySpace (n + 1) → PolySpace n},
          (∀ w ∈ W_B, evalFrac w.1 d'.1 = ambientToFrac n (f w).1) →
          (∀ w ∈ W_B, ambientToFrac n (f w).1 ≠ 1) →
          Set.InjOn f (W_B : Set (PolySpace (n + 1))) → B_r.image f ∈ ℬ n) ∧
        (∀ p' ∈ P', ∀ b ∈ B_r, compPolySpace p' b ∈ W_f r) ∧
        (∀ p' ∈ P', ∀ b ∈ B_r, ∀ D ∈ iterDenomSet P_f ev r,
          divCompPolySpace p' b D ∈ W_f r) ∧
        (∀ q' ∈ iterShiftPolySet P' (iterDenomSet P_f ev r), ∀ b ∈ B_r,
          evalFrac q'.1 b.1 = ambientToFrac (n + 1) (evQ q' b).1) ∧
        (S : Set (PolySpace (n + 1))) =
          {y | ∃ x ∈ X_r, ∃ b ∈ B_r, y = x * b} ∪
            {y | ∃ x ∈ X_r, ∃ b ∈ B_r,
              ∃ q' ∈ iterShiftPolySet P' (iterDenomSet P_f ev r), y = x + evQ q' b} ∧
        ∀ y ∈ S, g y = γ := by
    intro r hr g
    let 𝒟 := iterDenomSet P_f ev r
    obtain ⟨S, hS_fam, hSP, γ, hS_col⟩ :=
      ((hBase (n + 1) (Q_of 𝒟)).exists_finset_ramsey hR).choose_spec g
    let X := hS_fam.choose; let B := hS_fam.choose_spec.choose
    let evQ := hS_fam.choose_spec.choose_spec.choose
    obtain ⟨hXcard, hB, hEvQ, hS_eq⟩ := hS_fam.choose_spec.choose_spec.choose_spec
    obtain ⟨hBW, hWB⟩ := ((isEvalClosedFamily_iff ℬ).mp hℬ_eval n B hB).choose_spec
    have hPr_eq : P_f r = getP 𝒟 := congrArg Prod.fst (hPW_le r hr)
    have hWr_eq : W_f r = (stepPair 𝒟).2 := congrArg Prod.snd (hPW_le r hr)
    have hExtra_sub : getExtra S hS_fam ⊆ W_f r := by
      rw [hWr_eq]
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      have hbi := Finset.subset_biUnion_of_mem (fun S' ↦
        if hS' : S' ∈ propIterBaseFamily k ℬ (n + 1) (Q_of 𝒟) then getExtra S' hS' else ∅)
        (Finset.mem_powerset.mpr hSP)
      simpa only [hS_fam, ↓reduceDIte] using hbi
    refine ⟨S, X, B, ((isEvalClosedFamily_iff ℬ).mp hℬ_eval n B hB).choose, evQ, γ,
      hPr_eq ▸ hSP, hXcard, hB,
      fun x hx ↦ hExtra_sub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hx))),
      hBW,
      fun w hw ↦ hExtra_sub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hw))),
      hWB,
      fun p' hp' b hb ↦ hExtra_sub (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p', b), Finset.mem_product.mpr ⟨hp', hb⟩, rfl⟩))),
      fun p' hp' b hb D hD ↦ hExtra_sub (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((p', b), D), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp', hb⟩, hD⟩, rfl⟩)),
      hEvQ, hS_eq, hS_col⟩
  refine ⟨P_f, W_f, d, ev, A_tree, color_of, ?_, hProperty2, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨S, X₀, B₀, _, evQ, col, hSP, hXcard, hB, _, _, _, _, _, _, hEvQ, hSeq, hcol⟩ :=
      hProperty2 0 (Nat.zero_le R) g
    rw [iterDenomSet_zero] at hEvQ hSeq
    exact ⟨S, (propIterBaseFamily_iff k ℬ (n + 1) (iterShiftPolySet P' ∅) S).mpr
      ⟨X₀, B₀, evQ, hXcard, hB, hEvQ, hSeq⟩, hSP, col, hcol⟩
  · intro s hs
    have hsub : P_f s ⊆ W_f s := by
      have hPair := hPW_le s hs
      have hO := hPair_sub (iterDenomSet P_f ev s)
      rw [← hPair] at hO
      exact hO
    exact ⟨hsub, hev_eq s (Nat.lt_succ_of_le hs), hev_inj s (Nat.lt_succ_of_le hs)⟩
  · intro m t
    dsimp only [A_tree]
    split_ifs
    · exact hA_inf
    · exact hA_inf.image (mul_right_injective_polySpace (treeProd m t)).injOn
  · intro m t x hx
    dsimp only [A_tree, color_of] at hx ⊢
    split_ifs at hx ⊢ with hm0
    · exact hA'_col R (Nat.lt_succ_self R) hx
    · obtain ⟨a, ha, rfl⟩ := hx
      have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
      have hm1_lt : m.1 - 1 < R + 1 := by omega
      let q_t : Fin ((m.1 - 1) + 1) → PolySpace (n + 1) := fun j ↦
        (t ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hm_pos)⟩).1
      have hqt_mem : q_t ∈ prefixFinset P_f ((m.1 - 1) + 1) := by
        simp only [mem_prefixFinset_iff]
        intro j
        exact (t ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hm_pos)⟩).2
      have hProd : prefixProd ev q_t 0 (m.1 - 1) = treeProd m t := by
        rw [prefixProd_eq_intervalProd]
        dsimp only [treeProd]
        refine intervalProd_congr (Nat.zero_le _) fun s _ hs ↦ ?_
        have hsm : s < m.1 := by omega
        have hsm1 : s < (m.1 - 1) + 1 := by omega
        simp only [treeFn, hsm, hsm1, ↓reduceDIte, q_t]
      have ha_sub : a ∈ A' (m.1 - 1) := hA'_sub (m.1 - 1) R (by omega) (Nat.lt_succ_self R) ha
      have ha₀_sub : a₀ ∈ A' (m.1 - 1) := hA'_sub (m.1 - 1) R (by omega) (Nat.lt_succ_self R) ha₀
      have hmono := hA'_mono (m.1 - 1) hm1_lt a ha_sub a₀ ha₀_sub q_t hqt_mem
      rw [hProd] at hmono
      simpa only [mul_comm a] using hmono
  · intro m t k' hmk hkR q hq x hx p hp
    have hPR : k' < R + 1 := Nat.lt_succ_of_le hkR
    let q_pre : Fin k' → PolySpace (n + 1) := fun j ↦
      if hj : j.1 < m.1 then (t ⟨j.1, hj⟩).1 else q j.1
    have hq_pre_mem : q_pre ∈ prefixFinset P_f k' := by
      simp only [mem_prefixFinset_iff]
      intro j
      dsimp only [q_pre]
      split_ifs with hj
      · exact (t ⟨j.1, hj⟩).2
      · exact hq j.1 (by omega) (Nat.le_of_lt j.isLt)
    let p_clr := iterClearedTerm ev k' p.1 (q k') m.1 q_pre
    have hp_clr_mem : p_clr ∈ iterClearedSet P_ext P_f W_f ev k' :=
      mem_iterClearedSet_right (Finset.mem_image_of_mem _ hp) (hq k' hmk le_rfl) hmk hq_pre_mem
    obtain ⟨hw_eq_p, hw_pos_p⟩ := hw_eq k' hPR p_clr hp_clr_mem
    have hclr_pos : IsPosPoly p_clr := p.2.iterClearedTerm ev (q k') m.1 q_pre
    have hw_pos : IsPosPoly (w k' p_clr) := hw_pos_p hclr_pos
    have hev_qk : evalFrac (q k').1 (d k').1 = ambientToFrac n (ev k' (q k')).1 := by
      have hPair := hPW_le k' hkR
      have hsub := hPair_sub (iterDenomSet P_f ev k')
      rw [← hPair] at hsub
      exact (hev_eq k' hPR (q k') (hsub (hq k' hmk le_rfl))).1
    have hterm := evalFrac_iterClearedTerm ev hev_qk p.1 q_pre (a := m.1)
    have hprod_eq : (if m.1 < k' then prefixProd ev q_pre m.1 (k' - 1) * ev k' (q k')
        else ev k' (q k')) = intervalProd (fun s ↦ ev s (q s)) m.1 k' := by
      by_cases hlt : m.1 < k'
      · simp only [hlt, ↓reduceIte]
        have hk1 : k' = (k' - 1) + 1 := by omega
        have hsplit := intervalProd_succ_right (fun s ↦ ev s (q s)) (show m.1 ≤ k' - 1 by omega)
        rw [← hk1] at hsplit
        rw [hsplit]
        congr 1
        rw [prefixProd_eq_intervalProd]
        refine intervalProd_congr (by omega) fun s hms hsk ↦ ?_
        have hsk' : s < k' := by omega
        have hsm : ¬ s < m.1 := by omega
        simp only [hsk', hsm, ↓reduceDIte, q_pre]
      · have hmeq : m.1 = k' := le_antisymm hmk (by omega)
        simp only [hmeq, lt_irrefl, ↓reduceIte, intervalProd_self]
    rw [hprod_eq] at hterm
    by_cases hm0 : m.1 = 0
    · simp only [A_tree, hm0, ↓reduceIte] at hx
      have hx_Ak : x ∈ A k' := hA'_A k' hPR (hA'_sub k' R hkR (Nat.lt_succ_self R) hx)
      obtain ⟨b, hb, hbeq⟩ := hA_shift k' hPR x hx_Ak p_clr hp_clr_mem
      let w_out : PolySpace n := ⟨w k' p_clr, hw_pos⟩
      refine ⟨w_out, ?_, ?_⟩
      · rw [← hterm.1 hm0, hw_eq_p]
      · have hxb : x + w_out = b := Subtype.ext (by simp [w_out, hbeq])
        rw [hxb]
        simp only [color_of, hm0, ↓reduceIte]
        by_cases hk0 : k' = 0
        · simpa only [hk0, ↓reduceIte, Set.mem_ofPred_eq] using hb
        · exact hA'_col (k' - 1) (by omega) (by simpa only [hk0, ↓reduceIte] using hb)
    · have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
      have hk_pos : 0 < k' := lt_of_lt_of_le hm_pos hmk
      have hk_ne : k' ≠ 0 := Nat.ne_of_gt hk_pos
      simp only [A_tree, hm0, ↓reduceIte, Set.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      have hv_Ak : v ∈ A k' := hA'_A k' hPR (hA'_sub k' R hkR (Nat.lt_succ_self R) hv)
      obtain ⟨b, hb, hbeq⟩ := hA_shift k' hPR v hv_Ak p_clr hp_clr_mem
      have hb_sub : b ∈ A' (k' - 1) := by simpa only [hk_ne, ↓reduceIte] using hb
      have hD_eq : prefixProd ev q_pre 0 (m.1 - 1) = treeProd m t := by
        rw [prefixProd_eq_intervalProd]
        dsimp only [treeProd]
        refine intervalProd_congr (Nat.zero_le _) fun s _ hsm ↦ ?_
        have hsm' : s < m.1 := by omega
        have hsk' : s < k' := lt_of_lt_of_le hsm' hmk
        simp only [hsk', hsm', ↓reduceDIte, q_pre, treeFn]
      let D := treeProd m t
      let w_out : PolySpace n := D * ⟨w k' p_clr, hw_pos⟩
      refine ⟨w_out, ?_, ?_⟩
      · rw [← hterm.2 hm_pos, hD_eq, hw_eq_p, ← map_mul]
        rfl
      · have hxb : D * v + w_out = D * b := Subtype.ext (by
          simp only [w_out, polySpace_coe_add, polySpace_coe_mul, hbeq, mul_add])
        rw [hxb]
        simp only [color_of, hm0, ↓reduceIte]
        have hm1_lt : m.1 - 1 < R + 1 := by omega
        let q_t : Fin ((m.1 - 1) + 1) → PolySpace (n + 1) := fun j ↦
          (t ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hm_pos)⟩).1
        have hqt_mem : q_t ∈ prefixFinset P_f ((m.1 - 1) + 1) := by
          simp only [mem_prefixFinset_iff]
          intro j
          exact (t ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hm_pos)⟩).2
        have hProd : prefixProd ev q_t 0 (m.1 - 1) = D := by
          rw [prefixProd_eq_intervalProd]
          dsimp only [D, treeProd]
          refine intervalProd_congr (Nat.zero_le _) fun s _ hs ↦ ?_
          have hsm : s < m.1 := by omega
          have hsm1 : s < (m.1 - 1) + 1 := by omega
          simp only [treeFn, hsm, hsm1, ↓reduceDIte, q_t]
        have hb_m : b ∈ A' (m.1 - 1) := hA'_sub (m.1 - 1) (k' - 1) (by omega) (by omega) hb_sub
        have ha₀_m : a₀ ∈ A' (m.1 - 1) := hA'_sub (m.1 - 1) R (by omega) (Nat.lt_succ_self R) ha₀
        have hmono := hA'_mono (m.1 - 1) hm1_lt b hb_m a₀ ha₀_m q_t hqt_mem
        rw [hProd] at hmono
        simpa only [mul_comm b] using hmono
  · intro m hm t p
    dsimp only [A_tree]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, treeProd,
        intervalProd_self, treeFn, Nat.lt_succ_self, ↓reduceDIte, LevelTree.snoc_last]
    · have hProd : treeProd ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p) =
          treeProd ⟨m, by omega⟩ t * ev m p.1 := by
        dsimp only [treeProd]
        have hstep := intervalProd_succ_right
          (treeFn ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p)) (Nat.zero_le (m - 1))
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] at hstep
        rw [show (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (R + 2)).1 - 1 = m from rfl, hstep]
        refine congrArg₂ (· * ·) (intervalProd_congr (Nat.zero_le _) fun s _ hsm ↦ ?_) ?_
        · have hs1 : s < m := by omega
          have hs2 : s < m + 1 := by omega
          simp only [treeFn, hs1, hs2, ↓reduceDIte, LevelTree.snoc_castLT hm t p ⟨s, hs1⟩]
        · simp only [treeFn, Nat.lt_succ_self, ↓reduceDIte, LevelTree.snoc_last]
      simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hProd]
      rw [Set.image_image]
      simp only [mul_left_comm (ev m p.1) (treeProd ⟨m, by omega⟩ t), mul_assoc]

/-- Iterated composite Ramsey theorem (`prop iterated full`): if `ℬ` is evaluation-closed and for
every level `m` and finite `P' : Finset (PolySpace (m + 1))` the `k`-composite family
`propIterBaseFamily k ℬ m P'` is `PolySpace m`-Ramsey, then for every `n` and finite
`P' P : Finset (PolySpace (n + 1))`, the iterated composite family
`{ {x, x * c', x + p(c')} : x ∈ X, c' ∈ C, p ∈ P }` with `X` infinite and
`C ∈ propIterBaseFamily k ℬ n P'` is `PolySpace n`-Ramsey. -/
theorem prop_iterated_full
    (k : ℕ+) {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))}
    (hℬ_eval : IsEvalClosedFamily ℬ)
    (hBase : ∀ (m : ℕ) (Q : Finset (PolySpace (m + 1))),
      IsFinsetRamseyOn (propIterBaseFamily k ℬ m Q))
    {n : ℕ} (P' P : Finset (PolySpace (n + 1))) {r : ℕ} (hr : 1 ≤ r)
    (c : PolySpace n → Fin r) :
    ∃ (X : Set (PolySpace n)) (C : Finset (PolySpace n)) (col : Fin r)
      (evP : PolySpace (n + 1) → PolySpace n → PolySpace n),
      X.Infinite ∧ C ∈ propIterBaseFamily k ℬ n P' ∧
      (∀ x ∈ X, c x = col) ∧
      (∀ x ∈ X, ∀ c' ∈ C, c (x * c') = col) ∧
      (∀ p ∈ P, ∀ c' ∈ C, evalFrac p.1 c'.1 = ambientToFrac n (evP p c').1) ∧
      (∀ x ∈ X, ∀ c' ∈ C, ∀ p ∈ P, c (x + evP p c') = col) := by
  classical
  by_cases hEmpty : (∅ : Finset (PolySpace (n + 1))) ∈ ℬ (n + 1)
  · obtain ⟨W, _, hWB⟩ := (isEvalClosedFamily_iff ℬ).mp hℬ_eval n ∅ hEmpty
    obtain ⟨d, w, _, hinj, hclear, hne, _⟩ :=
      pvd_ambient_ne_one (W.image Subtype.val) (isAddPiecewiseSyndeticSet_univ_polySpace n) ∅
    let f : PolySpace (n + 1) → PolySpace n := fun p ↦
      if hp : p ∈ W then ⟨w p.1, (hclear p.1 (Finset.mem_image_of_mem _ hp)).2 p.2⟩
      else polySpaceDefault n
    have hf_eval : ∀ u ∈ W, evalFrac u.1 d.1 = ambientToFrac n (f u).1 := fun u hu ↦ by
      simp only [f, hu, ↓reduceDIte]
      exact (hclear u.1 (Finset.mem_image_of_mem _ hu)).1
    have hf_ne : ∀ u ∈ W, ambientToFrac n (f u).1 ≠ 1 := fun u hu ↦ by
      simp only [f, hu, ↓reduceDIte]
      exact hne u.1 (Finset.mem_image_of_mem _ hu)
    have hf_inj : Set.InjOn f (W : Set (PolySpace (n + 1))) := fun u₁ hu₁ u₂ hu₂ heq ↦
      Subtype.ext (hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu₁))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu₂))
        (by dsimp only; rw [hf_eval u₁ hu₁, hf_eval u₂ hu₂, heq]))
    have hEmpty_n : (∅ : Finset (PolySpace n)) ∈ ℬ n := by
      simpa using hWB hf_eval hf_ne hf_inj
    have hcov : (Set.univ : Set (PolySpace n)) ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin r)), {a : PolySpace n | c a = i} := fun a _ ↦
      Set.mem_iUnion₂.mpr ⟨c a, Finset.mem_univ _, rfl⟩
    obtain ⟨col₀, _, hcol₀_ps⟩ := lemma_tech (isAddPiecewiseSyndeticSet_univ_polySpace n) hcov
    let X : Set (PolySpace n) := Set.univ ∩ {a : PolySpace n | c a = col₀}
    have hX_inf : X.Infinite := isAddPiecewiseSyndeticSet_infinite hcol₀_ps
    obtain ⟨X₀, hX₀_card, _⟩ := infinite_exists_finset_card hX_inf (k : ℕ)
    have hC_empty : (∅ : Finset (PolySpace n)) ∈ propIterBaseFamily k ℬ n P' :=
      (propIterBaseFamily_iff k ℬ n P' ∅).mpr
        ⟨X₀, ∅, fun _ _ ↦ polySpaceDefault n, hX₀_card, hEmpty_n, by simp, by simp⟩
    exact ⟨X, ∅, col₀, fun _ _ ↦ polySpaceDefault n, hX_inf, hC_empty, fun _ hx ↦ hx.2,
      by simp, by simp, by simp⟩
  have hℬ_ne : ∀ {B : Finset (PolySpace (n + 1))}, B ∈ ℬ (n + 1) → B.Nonempty := fun hB ↦
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hEmpty (h ▸ hB)
  obtain ⟨P_f, W_f, d, ev, A_tree, color_of, _, hTwo, hEvalInj, hInf, hCol, hShift, hSnoc⟩ :=
    claim_iterated_full k hℬ_eval hBase P' P hr c
  have hP_ne : ∀ s : Fin (r + 1), Nonempty ↥(P_f s.1) := by
    intro s
    obtain ⟨S, X, B, _, _, _, hSP, hXcard, hB, _, _, _, _, _, _, _, hSeq, _⟩ :=
      hTwo s.1 (Nat.le_of_lt_succ s.isLt) (fun _ ↦ ⟨0, hr⟩)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hXcard ▸ k.pos)
    obtain ⟨b₀, hb₀⟩ := hℬ_ne hB
    exact ⟨⟨x₀ * b₀, hSP (Finset.mem_coe.mp (hSeq ▸ Set.mem_union_left _ ⟨x₀, hx₀, b₀, hb₀, rfl⟩))⟩⟩
  let p_def (s : Fin (r + 1)) : ↥(P_f s.1) := (hP_ne s).some
  let toTree (q_sp : ℕ → PolySpace (n + 1)) {u : ℕ} (hu : u ≤ r + 1) :
      LevelTree r (fun s ↦ ↥(P_f s.1)) ⟨u, by omega⟩ :=
    fun j ↦ if hj : q_sp j.1 ∈ P_f j.1 then ⟨q_sp j.1, hj⟩ else p_def ⟨j.1, by omega⟩
  let StepData (s : ℕ) (S X_s B_s W_B : Finset (PolySpace (n + 1)))
      (evQ : PolySpace (n + 2) → PolySpace (n + 1) → PolySpace (n + 1)) : Prop :=
    S ⊆ P_f s ∧ X_s.card = (k : ℕ) ∧ B_s ∈ ℬ (n + 1) ∧
    X_s ⊆ W_f s ∧ B_s ⊆ W_B ∧ W_B ⊆ W_f s ∧
    (∀ [DecidableEq (PolySpace n)] {d' : PolySpace n} {f : PolySpace (n + 1) → PolySpace n},
      (∀ w ∈ W_B, evalFrac w.1 d'.1 = ambientToFrac n (f w).1) →
      (∀ w ∈ W_B, ambientToFrac n (f w).1 ≠ 1) →
      Set.InjOn f (W_B : Set (PolySpace (n + 1))) → B_s.image f ∈ ℬ n) ∧
    (∀ p' ∈ P', ∀ b ∈ B_s, compPolySpace p' b ∈ W_f s) ∧
    (∀ p' ∈ P', ∀ b ∈ B_s, ∀ D ∈ iterDenomSet P_f ev s, divCompPolySpace p' b D ∈ W_f s) ∧
    (∀ q' ∈ iterShiftPolySet P' (iterDenomSet P_f ev s), ∀ b ∈ B_s,
      evalFrac q'.1 b.1 = ambientToFrac (n + 1) (evQ q' b).1) ∧
    ((S : Set (PolySpace (n + 1))) =
      {y | ∃ x ∈ X_s, ∃ b ∈ B_s, y = x * b} ∪
        {y | ∃ x ∈ X_s, ∃ b ∈ B_s,
          ∃ q' ∈ iterShiftPolySet P' (iterDenomSet P_f ev s), y = x + evQ q' b})
  have hStep : ∀ (u : ℕ) (hu : u ≤ r),
      ∃ (q_sp : ℕ → PolySpace (n + 1)) (γ : ℕ → Fin r)
        (S_sp : ℕ → Finset (PolySpace (n + 1))),
        ∀ s (hs : s < u),
          q_sp s ∈ S_sp s ∧
          (∃ X_s B_s W_B evQ, StepData s (S_sp s) X_s B_s W_B evQ) ∧
          (∀ p (hp : p ∈ P_f s), p ∈ S_sp s →
            color_of ⟨s + 1, by omega⟩
              (LevelTree.snoc (by omega) (toTree q_sp (by omega : s ≤ r + 1)) ⟨p, hp⟩) = γ s) := by
    intro u hu
    induction u with
    | zero =>
      exact ⟨fun _ ↦ (p_def ⟨0, Nat.succ_pos r⟩).1, fun _ ↦ ⟨0, hr⟩, fun _ ↦ ∅,
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨q_sp, γ, S_sp, hsp⟩ := ih (Nat.le_of_succ_le hu)
      let t_m := toTree q_sp (by omega : m ≤ r + 1)
      let g : PolySpace (n + 1) → Fin r := fun p ↦
        if hp : p ∈ P_f m then color_of ⟨m + 1, by omega⟩ (LevelTree.snoc (by omega) t_m ⟨p, hp⟩)
        else ⟨0, hr⟩
      obtain ⟨S_m, X_m, B_m, W_Bm, evQ_m, γ_m, hSP, hXcard, hB, hXW, hBW, hWB_W, hWB_eval,
        hComp, hDiv, hEvQ, hSeq, hcol⟩ := hTwo m (by omega) g
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hXcard ▸ k.pos)
      obtain ⟨b₀, hb₀⟩ := hℬ_ne hB
      let q_m : PolySpace (n + 1) := x₀ * b₀
      have hqm_mem : q_m ∈ S_m :=
        Finset.mem_coe.mp (hSeq ▸ Set.mem_union_left _ ⟨x₀, hx₀, b₀, hb₀, rfl⟩)
      refine ⟨fun s ↦ if s = m then q_m else q_sp s,
        fun s ↦ if s = m then γ_m else γ s,
        fun s ↦ if s = m then S_m else S_sp s, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · have hne : s ≠ m := Nat.ne_of_lt hlt
        obtain ⟨hq, hWit, hCol⟩ := hsp s hlt
        refine ⟨by simpa only [hne, ↓reduceIte] using hq,
          by simpa only [hne, ↓reduceIte] using hWit, fun p hp hpS ↦ ?_⟩
        have ht_eq : toTree (fun u ↦ if u = m then q_m else q_sp u) (by omega : s ≤ r + 1) =
            toTree q_sp (by omega : s ≤ r + 1) := by
          ext j
          have hjs : j.1 < s := j.isLt
          have hjm : j.1 ≠ m := by omega
          simp [toTree, hjm]
        rw [ht_eq]
        simpa only [hne, ↓reduceIte] using hCol p hp (by simpa only [hne, ↓reduceIte] using hpS)
      · have ht_eq : toTree (fun u ↦ if u = s then q_m else q_sp u) (by omega : s ≤ r + 1) =
            t_m := by
          ext j
          have hjs_lt : j.1 < s := j.isLt
          have hjs : j.1 ≠ s := by omega
          simp [toTree, t_m, hjs]
        refine ⟨by simpa only [↓reduceIte] using hqm_mem, ?_, fun p hp hpS ↦ ?_⟩
        · simp only [↓reduceIte]
          exact ⟨X_m, B_m, W_Bm, evQ_m, hSP, hXcard, hB, hXW, hBW,
            hWB_W, hWB_eval, hComp, hDiv, hEvQ, hSeq⟩
        · have hpS' : p ∈ S_m := by simpa only [↓reduceIte] using hpS
          rw [ht_eq]
          simpa only [g, hp, ↓reduceDIte, ↓reduceIte] using hcol p hpS'
  obtain ⟨q_sp, γ, S_sp, hsp⟩ := hStep r le_rfl
  let depthCol : Fin (r + 1) → Fin r := fun m ↦
    if hm : m.1 = 0 then color_of ⟨0, by omega⟩ (fun j ↦ absurd j.isLt (Nat.not_lt_zero _))
    else γ (m.1 - 1)
  obtain ⟨k₁, k₂, hne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt depthCol
    (by simp : Fintype.card (Fin r) < Fintype.card (Fin (r + 1)))
  have hk_wlog : ∃ i j : Fin (r + 1), i.1 < j.1 ∧ depthCol i = depthCol j := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h12 | h21
    exacts [⟨k₁, k₂, h12, hk_eq⟩, ⟨k₂, k₁, h21, hk_eq.symm⟩]
  obtain ⟨⟨i, hi_lt⟩, ⟨j, hj_lt⟩, hij_lt, hdepth_eq⟩ := hk_wlog
  have hij_lt' : i < j := hij_lt
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp hj_lt
  let j' : ℕ := j - 1
  have hij : i ≤ j' := by omega
  have hj'r : j' < r := by omega
  let col : Fin r := depthCol ⟨i, hi_lt⟩
  have hcol_j' : γ j' = col := by
    have hj0 : j ≠ 0 := by omega
    have hdj : depthCol ⟨j, hj_lt⟩ = γ j' := by simp [depthCol, hj0, j']
    exact hdj.symm.trans hdepth_eq.symm
  let t_i := toTree q_sp (by omega : i ≤ r + 1)
  let X_out : Set (PolySpace n) := A_tree ⟨i, by omega⟩ t_i
  have hX_inf : X_out.Infinite := hInf ⟨i, by omega⟩ t_i
  have hX_col : ∀ x ∈ X_out, c x = col := by
    intro x hx
    rw [hCol ⟨i, by omega⟩ t_i x hx]
    by_cases hi0 : i = 0
    · subst hi0
      have ht0 : t_i = fun z ↦ absurd z.isLt (Nat.not_lt_zero _) :=
        funext fun z ↦ absurd z.isLt (Nat.not_lt_zero _)
      simp [col, depthCol, ht0]
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hq_i : q_sp (i - 1) ∈ P_f (i - 1) :=
        (hsp (i - 1) (by omega)).2.1.choose_spec.choose_spec.choose_spec.choose_spec.1
          (hsp (i - 1) (by omega)).1
      have hSnoc_cast : ∀ (m₁ m₂ : Fin (r + 2)) (hm : m₁.1 = m₂.1)
          (t₁ : LevelTree r (fun s ↦ ↥(P_f s.1)) m₁)
          (t₂ : LevelTree r (fun s ↦ ↥(P_f s.1)) m₂),
          (∀ (j : ℕ) (hj₁ : j < m₁.1) (hj₂ : j < m₂.1), (t₁ ⟨j, hj₁⟩).1 = (t₂ ⟨j, hj₂⟩).1) →
          color_of m₁ t₁ = color_of m₂ t₂ := by
        intro m₁ m₂ hm t₁ t₂ ht
        have hm' : m₁ = m₂ := Fin.ext hm
        subst hm'
        exact congrArg (color_of m₁) (funext fun j ↦ Subtype.ext (ht j.1 j.isLt j.isLt))
      have hCast : color_of ⟨i, by omega⟩ t_i =
          color_of ⟨(i - 1) + 1, by omega⟩ (LevelTree.snoc (by omega : i - 1 < r + 1)
            (toTree q_sp (by omega : i - 1 ≤ r + 1)) ⟨q_sp (i - 1), hq_i⟩) := by
        refine hSnoc_cast _ _ (Nat.sub_add_cancel hi_pos).symm t_i _ fun s hs1 hs2 ↦ ?_
        have hsi : s < i := hs1
        by_cases hslt : s < i - 1
        · have hlt := LevelTree.snoc_castLT (by omega : i - 1 < r + 1)
            (toTree q_sp (by omega : i - 1 ≤ r + 1)) ⟨q_sp (i - 1), hq_i⟩ ⟨s, hslt⟩
          change (t_i ⟨s, hs1⟩).1 =
            (LevelTree.snoc (by omega : i - 1 < r + 1)
              (toTree q_sp (by omega : i - 1 ≤ r + 1)) ⟨q_sp (i - 1), hq_i⟩
              ⟨s, Nat.lt_succ_of_lt hslt⟩).1
          rw [hlt]
        · have hseq : s = i - 1 := by omega
          subst hseq
          have hlast := LevelTree.snoc_last (by omega : i - 1 < r + 1)
            (toTree q_sp (by omega : i - 1 ≤ r + 1)) ⟨q_sp (i - 1), hq_i⟩
          change (t_i ⟨i - 1, hs1⟩).1 =
            (LevelTree.snoc (by omega : i - 1 < r + 1)
              (toTree q_sp (by omega : i - 1 ≤ r + 1)) ⟨q_sp (i - 1), hq_i⟩
              ⟨i - 1, Nat.lt_succ_self (i - 1)⟩).1
          rw [hlast]
          simp only [t_i, toTree, hq_i, ↓reduceDIte]
      rw [hCast, (hsp (i - 1) (by omega)).2.2 (q_sp (i - 1)) hq_i (hsp (i - 1) (by omega)).1]
      simp [col, depthCol, hi0]
  obtain ⟨_, hWit_j', hCol_j'⟩ := hsp j' hj'r
  obtain ⟨X_j, B_j, W_B, evQ, hSP, hXj_card, _, hXj_W, hBW, hWB_W, hWB_eval,
    hComp, hDiv, hEvQ, hSj'_eq⟩ := hWit_j'
  obtain ⟨hPW_j', hev_eq, hev_inj⟩ := hEvalInj j' hj'r.le
  let M : PolySpace n := intervalProd (fun s ↦ ev s (q_sp s)) i (j' - 1)
  let scale : PolySpace n → PolySpace n := fun y ↦ if i < j' then M * y else y
  have hscale_inj : Function.Injective scale := by
    intro y₁ y₂ hy
    by_cases hij' : i < j'
    · simp only [scale, hij', ↓reduceIte] at hy
      exact mul_right_injective_polySpace M hy
    · simpa only [scale, hij', ↓reduceIte] using hy
  let X'_out : Finset (PolySpace n) := X_j.image fun x ↦ scale (ev j' x)
  let B_out : Finset (PolySpace n) := B_j.image (ev j')
  have hX'_card : X'_out.card = (k : ℕ) := by
    rw [Finset.card_image_of_injOn, hXj_card]
    intro x₁ hx₁ x₂ hx₂ heq
    exact hev_inj (hXj_W hx₁) (hXj_W hx₂) (hscale_inj heq)
  have hB_out : B_out ∈ ℬ n :=
    hWB_eval (fun w hw ↦ (hev_eq w (hWB_W hw)).1) (fun w hw ↦ (hev_eq w (hWB_W hw)).2)
      (hev_inj.mono (Finset.coe_subset.mpr hWB_W))
  have hM_mem : i < j' → M ∈ iterDenomSet P_f ev j' := fun hij' ↦ by
    rw [mem_iterDenomSet_iff]
    refine ⟨i, hij', q_sp, fun s hs ↦ ?_, rfl⟩
    have hsp_s := hsp s (lt_trans hs hj'r)
    exact hsp_s.2.1.choose_spec.choose_spec.choose_spec.choose_spec.1 hsp_s.1
  let evP' : PolySpace (n + 1) → PolySpace n → PolySpace n := fun p' z ↦
    if hz : ∃ b ∈ B_j, ev j' b = z then
      if i < j' then M * ev j' (divCompPolySpace p' hz.choose M)
      else ev j' (compPolySpace p' hz.choose)
    else polySpaceDefault n
  have hevP'_eval : ∀ p' ∈ P', ∀ b' ∈ B_out,
      evalFrac p'.1 b'.1 = ambientToFrac n (evP' p' b').1 := by
    intro p' hp' b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    have hz : ∃ b'' ∈ B_j, ev j' b'' = ev j' b := ⟨b, hb, rfl⟩
    have hch : hz.choose = b :=
      hev_inj (hWB_W (hBW hz.choose_spec.1)) (hWB_W (hBW hb)) hz.choose_spec.2
    have hcomp_eval : evalFrac (compAmbient p'.1 b.1) (d j').1 = evalFrac p'.1 (ev j' b).1 := by
      rw [evalFrac_compAmbient, (hev_eq b (hWB_W (hBW hb))).1, ← evalFrac_def]
    by_cases hij' : i < j'
    · have hud_ev := (hev_eq _ (hDiv p' hp' b hb M (hM_mem hij'))).1
      have hev_eq' : evP' p' (ev j' b) = M * ev j' (divCompPolySpace p' b M) := by
        simp only [evP', hz, ↓reduceDIte, hij', ↓reduceIte, hch]
      rw [hev_eq', polySpace_coe_mul, map_mul, ← hud_ev, divCompPolySpace_coe,
        evalFrac_smulPosDenom, ← mul_assoc,
        mul_inv_cancel₀ M.2.isPosFrac_ambientToFrac.ne_zero, one_mul, hcomp_eval]
    · have hub_ev := (hev_eq _ (hComp p' hp' b hb)).1
      have hev_eq' : evP' p' (ev j' b) = ev j' (compPolySpace p' b) := by
        simp only [evP', hz, ↓reduceDIte, hij', ↓reduceIte, hch]
      rw [hev_eq', ← hub_ev, compPolySpace_coe, hcomp_eval]
  have hAdd_match : ∀ x ∈ X_j, ∀ b ∈ B_j, ∀ p' ∈ P', ∃ s ∈ S_sp j',
      scale (ev j' s) = scale (ev j' x) + evP' p' (ev j' b) := by
    intro x hx b hb p' hp'
    have hz : ∃ b'' ∈ B_j, ev j' b'' = ev j' b := ⟨b, hb, rfl⟩
    have hch : hz.choose = b :=
      hev_inj (hWB_W (hBW hz.choose_spec.1)) (hWB_W (hBW hb)) hz.choose_spec.2
    have hxW : x ∈ W_f j' := hXj_W hx
    by_cases hij' : i < j'
    · have hM : M ∈ iterDenomSet P_f ev j' := hM_mem hij'
      let q' : PolySpace (n + 2) := divByLowerPosSpace (liftPolySpace p') M
      have hq' : q' ∈ iterShiftPolySet P' (iterDenomSet P_f ev j') :=
        (mem_iterShiftPolySet_iff P' (iterDenomSet P_f ev j') q').mpr (Or.inr ⟨p', hp', M, hM, rfl⟩)
      have hevQ_u : evQ q' b = divCompPolySpace p' b M := by
        apply Subtype.ext; apply ambientToFrac_injective (n + 1)
        rw [← hEvQ q' hq' b hb]
        exact evalFrac_divByLowerPosSpace_liftPolySpace p' b M
      let s : PolySpace (n + 1) := x + evQ q' b
      have hsS : s ∈ S_sp j' :=
        Finset.mem_coe.mp (hSj'_eq ▸ Set.mem_union_right _ ⟨x, hx, b, hb, q', hq', rfl⟩)
      have hev_s : ev j' s = ev j' x + ev j' (divCompPolySpace p' b M) := by
        apply Subtype.ext; apply ambientToFrac_injective n
        rw [← (hev_eq s (hPW_j' (hSP hsS))).1]
        change evalFrac (x.1 + (evQ q' b).1) (d j').1 = _
        rw [evalFrac_add, hevQ_u, (hev_eq x hxW).1, (hev_eq _ (hDiv p' hp' b hb M hM)).1,
          ← map_add]
        rfl
      refine ⟨s, hsS, ?_⟩
      have hevP_b : evP' p' (ev j' b) = M * ev j' (divCompPolySpace p' b M) := by
        simp only [evP', hz, ↓reduceDIte, hij', ↓reduceIte, hch]
      simp only [scale, hij', ↓reduceIte, hev_s, hevP_b]
      exact Subtype.ext (by simp [polySpace_coe_mul, mul_add])
    · let q' : PolySpace (n + 2) := liftPolySpace p'
      have hq' : q' ∈ iterShiftPolySet P' (iterDenomSet P_f ev j') :=
        (mem_iterShiftPolySet_iff P' (iterDenomSet P_f ev j') q').mpr (Or.inl ⟨p', hp', rfl⟩)
      have hevQ_u : evQ q' b = compPolySpace p' b := by
        apply Subtype.ext; apply ambientToFrac_injective (n + 1)
        rw [← hEvQ q' hq' b hb]
        exact evalFrac_liftPolySpace p' b
      let s : PolySpace (n + 1) := x + evQ q' b
      have hsS : s ∈ S_sp j' :=
        Finset.mem_coe.mp (hSj'_eq ▸ Set.mem_union_right _ ⟨x, hx, b, hb, q', hq', rfl⟩)
      have hev_s : ev j' s = ev j' x + ev j' (compPolySpace p' b) := by
        apply Subtype.ext; apply ambientToFrac_injective n
        rw [← (hev_eq s (hPW_j' (hSP hsS))).1]
        change evalFrac (x.1 + (evQ q' b).1) (d j').1 = _
        rw [evalFrac_add, hevQ_u, (hev_eq x hxW).1, (hev_eq _ (hComp p' hp' b hb)).1, ← map_add]
        rfl
      have hevP_b : evP' p' (ev j' b) = ev j' (compPolySpace p' b) := by
        simp only [evP', hz, ↓reduceDIte, hij', ↓reduceIte, hch]
      exact ⟨s, hsS, by simp only [scale, hij', ↓reduceIte, hev_s, hevP_b]⟩
  let C_out : Finset (PolySpace n) :=
    (X'_out ×ˢ B_out).image (fun xb ↦ xb.1 * xb.2) ∪
      ((X'_out ×ˢ B_out) ×ˢ P').image (fun xbp ↦ xbp.1.1 + evP' xbp.2 xbp.1.2)
  have hC_out_set : (C_out : Set (PolySpace n)) =
      {y | ∃ x' ∈ X'_out, ∃ b' ∈ B_out, y = x' * b'} ∪
        {y | ∃ x' ∈ X'_out, ∃ b' ∈ B_out, ∃ p' ∈ P', y = x' + evP' p' b'} := by
    ext z; simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq]; constructor
    · intro hz; rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hz1
        exact Or.inl ⟨xb.1, (Finset.mem_product.mp hxb).1, xb.2,
          (Finset.mem_product.mp hxb).2, rfl⟩
      · obtain ⟨xbp, hxbp, rfl⟩ := Finset.mem_image.mp hz2
        have h1 := Finset.mem_product.mp hxbp; have h2 := Finset.mem_product.mp h1.1
        exact Or.inr ⟨xbp.1.1, h2.1, xbp.1.2, h2.2, xbp.2, h1.2, rfl⟩
    · rintro (⟨x', hx', b', hb', rfl⟩ | ⟨x', hx', b', hb', p', hp', rfl⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(x', b'), Finset.mem_product.mpr ⟨hx', hb'⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨((x', b'), p'), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx', hb'⟩, hp'⟩, rfl⟩)
  have hC_out_rep : ∀ c' ∈ C_out, ∃ s ∈ S_sp j', c' = scale (ev j' s) := by
    intro c' hc'
    rcases (hC_out_set ▸ Finset.mem_coe.mpr hc') with
        ⟨x', hx', b', hb', rfl⟩ | ⟨x', hx', b', hb', p', hp', rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      have hxbS : x * b ∈ S_sp j' :=
        Finset.mem_coe.mp (hSj'_eq ▸ Set.mem_union_left _ ⟨x, hx, b, hb, rfl⟩)
      have hev_xb : ev j' (x * b) = ev j' x * ev j' b :=
        eval_mul_cancel rfl (hev_eq x (hXj_W hx)).1 (hev_eq b (hWB_W (hBW hb))).1
          (hev_eq (x * b) (hPW_j' (hSP hxbS))).1
      refine ⟨x * b, hxbS, ?_⟩
      rw [hev_xb]
      by_cases hij' : i < j'
      · simp only [scale, hij', ↓reduceIte]
        exact Subtype.ext (by simp [polySpace_coe_mul, mul_assoc])
      · simp only [scale, hij', ↓reduceIte]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨s, hsS, hs_eq⟩ := hAdd_match x hx b hb p' hp'
      exact ⟨s, hsS, hs_eq.symm⟩
  let q_of (s : PolySpace (n + 1)) (u : ℕ) : PolySpace (n + 1) := if u = j' then s else q_sp u
  have hq_of_mem (s : PolySpace (n + 1)) (hsS : s ∈ S_sp j') :
      ∀ u, i ≤ u → u ≤ j' → q_of s u ∈ P_f u := by
    intro u hiu huj
    dsimp only [q_of]
    by_cases huj' : u = j'
    · subst huj'; simp [hSP hsS]
    · simp only [huj', ↓reduceIte]
      have hsp_u := hsp u (by omega)
      exact hsp_u.2.1.choose_spec.choose_spec.choose_spec.choose_spec.1 hsp_u.1
  have hprod_of (s : PolySpace (n + 1)) :
      intervalProd (fun u ↦ ev u (q_of s u)) i j' = scale (ev j' s) := by
    by_cases hij' : i < j'
    · have hj'1 : j' = (j' - 1) + 1 := by omega
      have hle : i ≤ j' - 1 := by omega
      have hsplit := intervalProd_succ_right (fun u ↦ ev u (q_of s u)) hle
      rw [← hj'1] at hsplit
      rw [hsplit]
      simp only [q_of, ↓reduceIte, scale, hij', ↓reduceIte]
      congr 1
      refine intervalProd_congr hle fun u _ hu ↦ ?_
      have hne : u ≠ j' := by omega
      simp only [hne, ↓reduceIte]
    · have hij_eq : i = j' := le_antisymm hij (by omega)
      simp only [hij_eq, intervalProd_self, q_of, ↓reduceIte, scale, lt_irrefl]
  let evP : PolySpace (n + 1) → PolySpace n → PolySpace n := fun p c' ↦
    if h : ∃ w : PolySpace n, evalFrac p.1 c'.1 = ambientToFrac n w.1 then h.choose
    else polySpaceDefault n
  have hAdd_ex : ∀ c' ∈ C_out, ∀ x ∈ X_out, ∀ p ∈ P,
      ∃ w : PolySpace n, evalFrac p.1 c'.1 = ambientToFrac n w.1 ∧ c (x + w) = col := by
    intro c' hc' x hx p hp
    obtain ⟨s, hsS, rfl⟩ := hC_out_rep c' hc'
    rw [← hprod_of s]
    obtain ⟨w, hw_ev, hw_col⟩ :=
      hShift ⟨i, by omega⟩ t_i j' hij (by omega) (q_of s) (hq_of_mem s hsS) x hx p hp
    refine ⟨w, hw_ev, hw_col.trans ?_⟩
    rw [← hCol ⟨i, by omega⟩ t_i x hx]
    exact hX_col x hx
  refine ⟨X_out, C_out, col, evP, hX_inf, (propIterBaseFamily_iff k ℬ n P' C_out).mpr
      ⟨X'_out, B_out, evP', hX'_card, hB_out, hevP'_eval, hC_out_set⟩, hX_col, ?_, ?_, ?_⟩
  · intro x hx c' hc'
    obtain ⟨s, hsS, rfl⟩ := hC_out_rep c' hc'
    have hmem := iterated_extendTree_mul_mem hSnoc hij (by omega) t_i (q_of s) (hq_of_mem s hsS) hx
    have hsnoc_eq : iteratedExtendPrefix hij (by omega) t_i (q_of s) (hq_of_mem s hsS) =
        LevelTree.snoc (by omega : j' < r + 1)
          (toTree q_sp (by omega : j' ≤ r + 1)) ⟨s, hSP hsS⟩ := by
      refine iterated_levelTree_eq_snoc (by omega : j' < r + 1) _ _ _ (fun u hu ↦ ?_) ?_
      · rw [iteratedExtendPrefix_apply]
        dsimp only [toTree]
        by_cases hui : u < i
        · simp [t_i, toTree, hui]
        · have hne : u ≠ j' := by omega
          have hq_u : q_sp u ∈ P_f u :=
            (hsp u (by omega)).2.1.choose_spec.choose_spec.choose_spec.choose_spec.1
              (hsp u (by omega)).1
          simp [hui, q_of, hne, hq_u]
      · rw [iteratedExtendPrefix_apply]
        simp [q_of, show ¬ j' < i by omega]
    rw [hprod_of s, hsnoc_eq] at hmem
    rw [mul_comm x (scale (ev j' s)), hCol ⟨j' + 1, by omega⟩ _ _ hmem,
      hCol_j' s (hSP hsS) hsS, hcol_j']
  · intro p hp c' hc'
    obtain ⟨x₀, hx₀⟩ := hX_inf.nonempty
    obtain ⟨w, hw_ev, _⟩ := hAdd_ex c' hc' x₀ hx₀ p hp
    have hex : ∃ w' : PolySpace n, evalFrac p.1 c'.1 = ambientToFrac n w'.1 := ⟨w, hw_ev⟩
    simpa only [evP, hex, ↓reduceDIte] using hex.choose_spec
  · intro x hx c' hc' p hp
    obtain ⟨w, hw_ev, hw_col⟩ := hAdd_ex c' hc' x hx p hp
    have hex : ∃ w' : PolySpace n, evalFrac p.1 c'.1 = ambientToFrac n w'.1 := ⟨w, hw_ev⟩
    have hev_w : evP p c' = w := by
      apply Subtype.ext
      apply ambientToFrac_injective n
      simp only [evP, hex, ↓reduceDIte]
      exact hex.choose_spec.symm.trans hw_ev
    rw [hev_w]
    exact hw_col

end

end

end Papers.arxiv_2210_14311
