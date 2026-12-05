module

/-
Source paper attribution (adapted work):
- Title: "The H(n)-move is an unknotting operation for virtual and welded links"
- Creators: Danish Ali, Zhiqing Yang, Abid Hussain, Mohd Ibrahim Sheikh
- Source: arXiv:2211.00459 (v2), https://arxiv.org/abs/2211.00459,
  DOI: 10.1142/S021821652350061X
- Copyright © 2022–2025 Danish Ali, Zhiqing Yang, Abid Hussain, Mohd Ibrahim Sheikh.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Neither the authors nor any licensor endorses this adaptation.
-/

public import Papers.arxiv_2211_00459.Unknotting

/-!
# Single-Step Realization `H(m) → H(m + 1)` (`m ≥ 1`) and Monotonicity

Inserting a single Reidemeister I kink on one arc of an unoriented $H(m)$-move embeds the $m$-arc
cyclic rewiring into an $(m + 1)$-arc cyclic rewiring while preserving component count. This yields
single-step realization $H(m) \to H(m + 1)$ for all $m \ge 1$, monotonicity of `VirtualHmEquiv m`
for all $1 \le m \le m'$, same-parity monotonicity of `VirtualSHmEquiv m` (via $SH(m) \to SH(m+2)$),
and `VirtualSHmEquiv m → VirtualHmEquiv m'` for all $1 \le m \le m'$.

## Main declarations

* `Unoriented.IsHmMove.exists_isHmMove_add_one`, `Unoriented.VirtualHmEquiv.of_isHmMove_add_one`,
  `Unoriented.VirtualHmEquiv.of_le`: single-step realization and monotonicity for unoriented
  $H(m)$-equivalence.
* `Oriented.VirtualHmEquiv.of_isHmMove_add_one`, `Oriented.VirtualHmEquiv.of_le`: single-step
  realization and monotonicity for oriented $H(m)$-equivalence (`1 ≤ m ≤ m'`).
* `Oriented.VirtualSHmEquiv.of_le_of_same_parity`,
  `Oriented.VirtualSHmEquiv.toVirtualHmEquiv_of_le`: monotonicity for coherent $SH(m)$-equivalence
  across same-parity $1 \le m \le m'$ and into oriented $H(m')$-equivalence (`1 ≤ m ≤ m'`).
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

/-! ### Single-step realization `H(m) → H(m + 1)` -/

namespace Unoriented

open TauCeti.PDCode

private theorem finRotate_mk {m : ℕ} (k : ℕ) (hk : k < m) :
    finRotate m ⟨k, hk⟩ = if hlt : k + 1 < m then ⟨k + 1, hlt⟩ else ⟨0, by omega⟩ := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => apply Fin.ext; omega
    | succ m =>
      ext
      simp only [finRotate_apply, Fin.val_add, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < m + 1 + 1)]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have hk_eq : k + 1 = m + 2 := by omega
        simp [hk_eq]

private theorem finRotate_symm_zero {m : ℕ} (hm : 1 ≤ m) :
    (finRotate m).symm ⟨0, hm⟩ = ⟨m - 1, by omega⟩ := by
  rw [Equiv.symm_apply_eq, finRotate_mk, dite_eq_right (by omega)]

private theorem finRotate_symm_succ {m : ℕ} (k : ℕ) (hk : k + 1 < m) :
    (finRotate m).symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
  rw [Equiv.symm_apply_eq, finRotate_mk, dite_eq_left hk]

private theorem componentCount_reidemeisterOne_eq {n : ℕ} (D : PDCode n) (h : Fin (4 * n))
    (b : Bool) : (D.reidemeisterOne h b).componentCount = D.componentCount := by
  rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
    PDCode.crossingComponentCount_reidemeisterOne,
    PDCode.reidemeisterOne_crossinglessComponentCount]

private def hmLiftOneEmbedding {n m : ℕ} (hm : 1 ≤ m) (D : PDCode n)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) : Fin (m + 1) ↪ Fin (4 * (n + 1)) where
  toFun r :=
    if r.val = 0 then halfEdgeSuccEquiv n (.inl (h ⟨0, hm⟩))
    else if r.val = 1 then halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨0, hm⟩)))
    else halfEdgeSuccEquiv n (.inl (h ⟨r.val - 1, by omega⟩))
  inj' r s hrs := by
    dsimp only at hrs
    split_ifs at hrs with hr0 hs0 hs1 hr1 hs0' hs1' hr1' hs0''
    · ext; omega
    · exact absurd (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs))
        ((D.edgePair.apply_ne _).symm)
    · have hinj := h.injective (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs))
      have : (0 : ℕ) = s.val - 1 := congrArg Fin.val hinj
      omega
    · exact absurd (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs))
        (D.edgePair.apply_ne _)
    · ext; omega
    · have heq := Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs)
      exact absurd (D.edgePair.apply_eq_of_apply_eq heq)
        ((hasDistinctArcs_iff.mp hh) ⟨0, hm⟩ ⟨s.val - 1, by omega⟩).symm
    · have hinj := h.injective (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs))
      have : r.val - 1 = 0 := congrArg Fin.val hinj
      omega
    · have heq := Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs)
      exact absurd (D.edgePair.apply_eq_of_apply_eq heq.symm)
        ((hasDistinctArcs_iff.mp hh) ⟨0, hm⟩ ⟨r.val - 1, by omega⟩).symm
    · have hinj := h.injective (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hrs))
      have : r.val - 1 = s.val - 1 := congrArg Fin.val hinj
      ext; omega

private theorem hmLiftOneEmbedding_zero {n m : ℕ} (hm : 1 ≤ m) (D : PDCode n)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) :
    hmLiftOneEmbedding hm D h hh ⟨0, Nat.zero_lt_succ m⟩ =
      halfEdgeSuccEquiv n (.inl (h ⟨0, hm⟩)) := rfl

private theorem hmLiftOneEmbedding_one {n m : ℕ} (hm : 1 ≤ m) (D : PDCode n)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) :
    hmLiftOneEmbedding hm D h hh ⟨1, by omega⟩ =
      halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨0, hm⟩))) := rfl

private theorem hmLiftOneEmbedding_add_two {n m : ℕ} (hm : 1 ≤ m) (D : PDCode n)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (k : ℕ) (hk : k + 2 < m + 1) :
    hmLiftOneEmbedding hm D h hh ⟨k + 2, hk⟩ =
      halfEdgeSuccEquiv n (.inl (h ⟨k + 1, by omega⟩)) := by
  change (if k + 2 = 0 then halfEdgeSuccEquiv n (.inl (h ⟨0, hm⟩))
    else if k + 2 = 1 then halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨0, hm⟩)))
    else halfEdgeSuccEquiv n (.inl (h ⟨k + 2 - 1, by omega⟩))) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

private theorem hasDistinctArcs_hmLiftOneEmbedding {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (b : Bool) :
    HasDistinctArcs (D.reidemeisterOne (h ⟨0, hm⟩) b) (hmLiftOneEmbedding hm D h hh) := by
  set D₁ := D.reidemeisterOne (h ⟨0, hm⟩) b
  have hh' := hasDistinctArcs_iff.mp hh
  rw [hasDistinctArcs_iff]
  intro r s
  have hD₁_0 : D₁.edgePair.val (hmLiftOneEmbedding hm D h hh ⟨0, Nat.zero_lt_succ m⟩) =
      halfEdgeSuccEquiv n (.inr 0) := by
    rw [hmLiftOneEmbedding_zero]
    exact reidemeisterOne_edgePair_inl_self D (h ⟨0, hm⟩) b
  have hD₁_1 : D₁.edgePair.val (hmLiftOneEmbedding hm D h hh ⟨1, by omega⟩) =
      halfEdgeSuccEquiv n (.inr 1) := by
    rw [hmLiftOneEmbedding_one]
    exact reidemeisterOne_edgePair_inl_edgePair D (h ⟨0, hm⟩) b
  have hD₁_ge2 (k : ℕ) (hk : k + 2 < m + 1) :
      D₁.edgePair.val (hmLiftOneEmbedding hm D h hh ⟨k + 2, hk⟩) =
        halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨k + 1, by omega⟩))) := by
    rw [hmLiftOneEmbedding_add_two]
    refine reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b ?_ ?_
    · exact fun hc ↦ by
        have := congrArg Fin.val (h.injective hc)
        dsimp at this; omega
    · exact hh' ⟨k + 1, by omega⟩ ⟨0, hm⟩
  rcases r with ⟨_ | _ | r, hr⟩ <;> rcases s with ⟨_ | _ | s, hs⟩
  · rw [hD₁_0, hmLiftOneEmbedding_zero]; exact (halfEdgeSuccEquiv n).injective.ne Sum.inl_ne_inr
  · rw [hD₁_1, hmLiftOneEmbedding_zero]; exact (halfEdgeSuccEquiv n).injective.ne Sum.inl_ne_inr
  · rw [hD₁_ge2 s hs, hmLiftOneEmbedding_zero]
    exact (halfEdgeSuccEquiv n).injective.ne (Sum.inl_injective.ne (hh' ⟨0, hm⟩ ⟨s + 1, by omega⟩))
  · rw [hD₁_0, hmLiftOneEmbedding_one]; exact (halfEdgeSuccEquiv n).injective.ne Sum.inl_ne_inr
  · rw [hD₁_1, hmLiftOneEmbedding_one]; exact (halfEdgeSuccEquiv n).injective.ne Sum.inl_ne_inr
  · rw [hD₁_ge2 s hs, hmLiftOneEmbedding_one]
    intro hc
    have heq := D.edgePair.val.injective (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hc))
    have := congrArg Fin.val (h.injective heq)
    dsimp at this; omega
  · rw [hD₁_0, hmLiftOneEmbedding_add_two]
    exact (halfEdgeSuccEquiv n).injective.ne Sum.inl_ne_inr
  · rw [hD₁_1, hmLiftOneEmbedding_add_two]
    exact (halfEdgeSuccEquiv n).injective.ne Sum.inl_ne_inr
  · rw [hD₁_ge2 s hs, hmLiftOneEmbedding_add_two]
    exact (halfEdgeSuccEquiv n).injective.ne
      (Sum.inl_injective.ne (hh' ⟨r + 1, by omega⟩ ⟨s + 1, by omega⟩))

private theorem hmRewire_hmLiftOneEmbedding {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (b : Bool) :
    hmRewire (D.reidemeisterOne (h ⟨0, hm⟩) b) (hmLiftOneEmbedding hm D h hh)
        (hasDistinctArcs_hmLiftOneEmbedding D hm h hh b) =
      (hmRewire D h hh).reidemeisterOne (D.edgePair.val (h ⟨0, hm⟩)) b := by
  set D₁ := D.reidemeisterOne (h ⟨0, hm⟩) b
  set D' := hmRewire D h hh
  set D₁' := D'.reidemeisterOne (D.edgePair.val (h ⟨0, hm⟩)) b
  set h₁ := hmLiftOneEmbedding hm D h hh
  set hh₁ := hasDistinctArcs_hmLiftOneEmbedding D hm h hh b
  have hD'_e0 : D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) = h (finRotate m ⟨0, hm⟩) := by
    rw [hmRewire_edgePair, hmMatching_apply_edgePair_h]
  refine PDCode.ext
    (by simp [D₁', D', PDCode.reidemeisterOne_halfEdge])
    ?_
    (by simp [D₁', D'])
    (funext fun i ↦ by
      induction i using Fin.lastCases <;> simp [D₁', D'])
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  obtain ⟨u, rfl⟩ := (halfEdgeSuccEquiv n).surjective z
  rcases u with x | slot
  · by_cases hx0 : x = h ⟨0, hm⟩
    · subst x
      have h0eq : halfEdgeSuccEquiv n (.inl (h ⟨0, hm⟩)) = h₁ ⟨0, Nat.zero_lt_succ m⟩ := rfl
      rw [hmRewire_edgePair, h0eq, hmMatching_apply_h, finRotate_symm_zero]
      rcases m with _ | _ | k
      · omega
      · rw [hmLiftOneEmbedding_one]
        have hrot0 : finRotate (0 + 1) ⟨0, hm⟩ = ⟨0, hm⟩ := by ext; dsimp; omega
        have hD'_e0' : D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) = h ⟨0, hm⟩ := by
          rw [hD'_e0, hrot0]
        have hlhs : D₁.edgePair.val (halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨0, hm⟩)))) =
            halfEdgeSuccEquiv n (.inr 1) :=
          reidemeisterOne_edgePair_inl_edgePair D (h ⟨0, hm⟩) b
        have hrhs : D₁'.edgePair.val (h₁ ⟨0, Nat.zero_lt_succ _⟩) =
            halfEdgeSuccEquiv n (.inr 1) := by
          have hh0 : h₁ ⟨0, Nat.zero_lt_succ _⟩ =
              halfEdgeSuccEquiv n (.inl (D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)))) := by
            rw [hD'_e0']; rfl
          rw [hh0]
          exact reidemeisterOne_edgePair_inl_edgePair D' (D.edgePair.val (h ⟨0, hm⟩)) b
        exact hlhs.trans hrhs.symm
      · have hidx : hmLiftOneEmbedding hm D h hh ⟨k + 1 + 1 + 1 - 1, by omega⟩ =
            halfEdgeSuccEquiv n (.inl (h ⟨k + 1, by omega⟩)) := by
          convert hmLiftOneEmbedding_add_two hm D h hh k (by omega) using 2; rfl
        dsimp only [h₁, D₁, D₁']
        rw [hidx]
        change (D.reidemeisterOne (h ⟨0, hm⟩) b).edgePair.val
            (halfEdgeSuccEquiv n (.inl (h ⟨k + 1, by omega⟩))) =
          (D'.reidemeisterOne (D.edgePair.val (h ⟨0, hm⟩)) b).edgePair.val
            (halfEdgeSuccEquiv n (.inl (h ⟨0, hm⟩)))
        have hlast : (finRotate (k + 2)).symm ⟨0, hm⟩ = ⟨k + 1, by omega⟩ := by
          rw [finRotate_symm_zero hm]; rfl
        have hne1 : h ⟨0, hm⟩ ≠ D.edgePair.val (h ⟨0, hm⟩) := (D.edgePair.apply_ne _).symm
        have hne2 : h ⟨0, hm⟩ ≠ D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) := by
          rw [hD'_e0]
          exact fun hc ↦ by
            have := congrArg Fin.val (h.injective hc)
            rw [finRotate_mk 0 hm, dite_eq_left (by omega)] at this
            simp at this
        have hlhs := reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
          (fun hc ↦ absurd (congrArg Fin.val (h.injective hc)) (by simp))
          ((hasDistinctArcs_iff.mp hh) ⟨k + 1, by omega⟩ ⟨0, hm⟩)
        rw [hlhs,
          reidemeisterOne_edgePair_inl_of_ne D' (D.edgePair.val (h ⟨0, hm⟩)) b hne1 hne2,
          hmRewire_edgePair, hmMatching_apply_h, hlast]
    by_cases hxe0 : x = D.edgePair.val (h ⟨0, hm⟩)
    · subst x
      have h1eq : halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨0, hm⟩))) =
          h₁ ⟨1, by omega⟩ := rfl
      rw [hmRewire_edgePair, h1eq, hmMatching_apply_h, finRotate_symm_succ,
        hmLiftOneEmbedding_zero, hmLiftOneEmbedding_one]
      dsimp only [D₁, D₁']
      rw [reidemeisterOne_edgePair_inl_self, reidemeisterOne_edgePair_inl_self]
    by_cases hxr : ∃ k : ℕ, ∃ hk : k + 1 < m, x = h ⟨k + 1, hk⟩
    · obtain ⟨k, hk, rfl⟩ := hxr
      have hkeq : halfEdgeSuccEquiv n (.inl (h ⟨k + 1, hk⟩)) =
          h₁ ⟨k + 2, by omega⟩ := (hmLiftOneEmbedding_add_two hm D h hh k (by omega)).symm
      rw [hmRewire_edgePair, hkeq, hmMatching_apply_h, finRotate_symm_succ]
      rcases k with _ | k
      · rw [hmLiftOneEmbedding_one, hmLiftOneEmbedding_add_two]
        dsimp only [D₁, D₁']
        rw [reidemeisterOne_edgePair_inl_edgePair]
        have hrot0 : finRotate m ⟨0, hm⟩ = ⟨1, hk⟩ := by
          rw [finRotate_mk, dite_eq_left hk]
        have hD'_e0' : D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) = h ⟨1, hk⟩ := by
          rw [hD'_e0, hrot0]
        rw [← hD'_e0', reidemeisterOne_edgePair_inl_edgePair]
      · rw [hmLiftOneEmbedding_add_two, hmLiftOneEmbedding_add_two]
        dsimp only [D₁, D₁']
        have hrot_k : (finRotate m).symm ⟨k + 2, hk⟩ = ⟨k + 1, by omega⟩ :=
          finRotate_symm_succ (k + 1) hk
        have hne1 : h ⟨k + 2, hk⟩ ≠ D.edgePair.val (h ⟨0, hm⟩) :=
          (hasDistinctArcs_iff.mp hh) ⟨k + 2, hk⟩ ⟨0, hm⟩
        have hne2 : h ⟨k + 2, hk⟩ ≠ D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) := by
          rw [hD'_e0]
          exact fun hc ↦ by
            have := congrArg Fin.val (h.injective hc)
            rw [finRotate_mk, dite_eq_left (by omega)] at this
            dsimp at this; omega
        rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
              (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
              ((hasDistinctArcs_iff.mp hh) ⟨k + 1, by omega⟩ ⟨0, hm⟩),
            reidemeisterOne_edgePair_inl_of_ne D' (D.edgePair.val (h ⟨0, hm⟩)) b hne1 hne2,
            hmRewire_edgePair, hmMatching_apply_h, hrot_k]
    · push Not at hxr
      by_cases hxer : ∃ k : ℕ, ∃ hk : k + 1 < m, x = D.edgePair.val (h ⟨k + 1, hk⟩)
      · obtain ⟨k, hk, rfl⟩ := hxer
        have hkeq : halfEdgeSuccEquiv n (.inl (D.edgePair.val (h ⟨k + 1, hk⟩))) =
            D₁.edgePair.val (h₁ ⟨k + 2, by omega⟩) := by
          rw [hmLiftOneEmbedding_add_two]
          exact (reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
            (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
            ((hasDistinctArcs_iff.mp hh) ⟨k + 1, hk⟩ ⟨0, hm⟩)).symm
        rw [hmRewire_edgePair, hkeq, hmMatching_apply_edgePair_h, finRotate_mk]
        split_ifs with hlt
        · rw [hmLiftOneEmbedding_add_two, hmLiftOneEmbedding_add_two]
          dsimp only [D₁, D₁']
          have hrot_k : finRotate m ⟨k + 1, hk⟩ = ⟨k + 2, by omega⟩ := by
            rw [finRotate_mk, dite_eq_left (by omega)]
          have hne1 : D.edgePair.val (h ⟨k + 1, hk⟩) ≠ D.edgePair.val (h ⟨0, hm⟩) :=
            fun hc ↦ by
              have := congrArg Fin.val (h.injective (D.edgePair.val.injective hc))
              dsimp at this; omega
          have hne2 : D.edgePair.val (h ⟨k + 1, hk⟩) ≠
              D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) := by
            rw [hD'_e0]; exact ((hasDistinctArcs_iff.mp hh) _ ⟨k + 1, hk⟩).symm
          rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
                (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
                ((hasDistinctArcs_iff.mp hh) ⟨k + 1, hk⟩ ⟨0, hm⟩),
              reidemeisterOne_edgePair_inl_of_ne D' (D.edgePair.val (h ⟨0, hm⟩)) b hne1 hne2,
              hmRewire_edgePair, hmMatching_apply_edgePair_h, hrot_k]
        · rw [hmLiftOneEmbedding_zero, hmLiftOneEmbedding_add_two]
          dsimp only [D₁, D₁']
          have hrot_k : finRotate m ⟨k + 1, hk⟩ = ⟨0, hm⟩ := by
            rw [finRotate_mk, dite_eq_right (by omega)]
          have hne1 : D.edgePair.val (h ⟨k + 1, hk⟩) ≠ D.edgePair.val (h ⟨0, hm⟩) :=
            fun hc ↦ by
              have := congrArg Fin.val (h.injective (D.edgePair.val.injective hc))
              dsimp at this; omega
          have hne2 : D.edgePair.val (h ⟨k + 1, hk⟩) ≠
              D'.edgePair.val (D.edgePair.val (h ⟨0, hm⟩)) := by
            rw [hD'_e0]; exact ((hasDistinctArcs_iff.mp hh) _ ⟨k + 1, hk⟩).symm
          rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
                (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
                ((hasDistinctArcs_iff.mp hh) ⟨k + 1, hk⟩ ⟨0, hm⟩),
              reidemeisterOne_edgePair_inl_of_ne D' (D.edgePair.val (h ⟨0, hm⟩)) b hne1 hne2,
              hmRewire_edgePair, hmMatching_apply_edgePair_h, hrot_k]
      · push Not at hxer
        have hx_not_h : x ∉ Set.range h := by
          rintro ⟨⟨_ | k, hk⟩, rfl⟩
          · exact hx0 rfl
          · exact hxr k hk rfl
        have hx_not_eh : x ∉ Set.range (D.edgePair.val ∘ h) := by
          rintro ⟨⟨_ | k, hk⟩, rfl⟩
          · exact hxe0 rfl
          · exact hxer k hk rfl
        have hy₁ : halfEdgeSuccEquiv n (.inl x) ∉ Set.range h₁ := by
          rintro ⟨⟨_ | _ | k, hk⟩, hmem⟩
          · exact hx0 (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hmem)).symm
          · exact hxe0 (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hmem)).symm
          · rw [hmLiftOneEmbedding_add_two] at hmem
            exact hxr k (by omega) (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hmem)).symm
        have hy₂ : halfEdgeSuccEquiv n (.inl x) ∉ Set.range (D₁.edgePair.val ∘ h₁) := by
          rintro ⟨⟨_ | _ | k, hk⟩, hmem⟩
          · change D₁.edgePair.val (h₁ ⟨0, Nat.zero_lt_succ m⟩) = _ at hmem
            rw [hmLiftOneEmbedding_zero] at hmem
            dsimp only [D₁] at hmem
            rw [reidemeisterOne_edgePair_inl_self] at hmem
            exact Sum.inr_ne_inl ((halfEdgeSuccEquiv n).injective hmem)
          · change D₁.edgePair.val (h₁ ⟨1, by omega⟩) = _ at hmem
            rw [hmLiftOneEmbedding_one] at hmem
            dsimp only [D₁] at hmem
            rw [reidemeisterOne_edgePair_inl_edgePair] at hmem
            exact Sum.inr_ne_inl ((halfEdgeSuccEquiv n).injective hmem)
          · change D₁.edgePair.val (h₁ ⟨k + 2, hk⟩) = _ at hmem
            rw [hmLiftOneEmbedding_add_two] at hmem
            dsimp only [D₁] at hmem
            rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
              (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
              ((hasDistinctArcs_iff.mp hh) ⟨k + 1, by omega⟩ ⟨0, hm⟩)] at hmem
            exact hxer k (by omega) (Sum.inl.inj ((halfEdgeSuccEquiv n).injective hmem)).symm
        rw [hmRewire_edgePair, hmMatching_apply_of_notMem D₁ h₁ hh₁ hy₁ hy₂]
        dsimp only [D₁, D₁']
        rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b hx0 hxe0,
          reidemeisterOne_edgePair_inl_of_ne D' (D.edgePair.val (h ⟨0, hm⟩)) b hxe0
            (by rw [hD'_e0]; exact fun hc ↦ hx_not_h ⟨_, hc.symm⟩),
          hmRewire_edgePair, hmMatching_apply_of_notMem D h hh hx_not_h hx_not_eh]
  · fin_cases slot <;> dsimp only
    · have hs0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
      simp only [hs0]
      have h0eq : halfEdgeSuccEquiv n (.inr 0) =
          D₁.edgePair.val (h₁ ⟨0, Nat.zero_lt_succ m⟩) := by
        rw [hmLiftOneEmbedding_zero]
        exact (reidemeisterOne_edgePair_inl_self D (h ⟨0, hm⟩) b).symm
      rw [hmRewire_edgePair, h0eq, hmMatching_apply_edgePair_h]
      have hrot : finRotate (m + 1) ⟨0, Nat.zero_lt_succ m⟩ = ⟨1, by omega⟩ := by
        rw [finRotate_mk, dite_eq_left (by omega)]
      rw [hrot, hmLiftOneEmbedding_one, ← h0eq]
      dsimp only [D₁']
      rw [reidemeisterOne_edgePair_inr_zero]
    · have hs1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
      simp only [hs1]
      have h1eq : halfEdgeSuccEquiv n (.inr 1) =
          D₁.edgePair.val (h₁ ⟨1, by omega⟩) := by
        rw [hmLiftOneEmbedding_one]
        exact (reidemeisterOne_edgePair_inl_edgePair D (h ⟨0, hm⟩) b).symm
      rw [hmRewire_edgePair, h1eq, hmMatching_apply_edgePair_h, ← h1eq, finRotate_mk]
      split_ifs with hlt
      · rw [hmLiftOneEmbedding_add_two]
        dsimp only [D₁']
        have hrot0 : finRotate m ⟨0, hm⟩ = ⟨1, by omega⟩ := by
          rw [finRotate_mk, dite_eq_left (by omega)]
        rw [reidemeisterOne_edgePair_inr_one, hD'_e0, hrot0]
      · rw [hmLiftOneEmbedding_zero]
        dsimp only [D₁']
        have hrot0 : finRotate m ⟨0, hm⟩ = ⟨0, hm⟩ := by
          rw [finRotate_mk, dite_eq_right (by omega)]
        rw [reidemeisterOne_edgePair_inr_one, hD'_e0, hrot0]
    · have hs2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
      simp only [hs2]
      have hy₁ : halfEdgeSuccEquiv n (.inr 2) ∉ Set.range h₁ := by
        rintro ⟨⟨_ | _ | k, hk⟩, hmem⟩
        · exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
        · exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
        · rw [hmLiftOneEmbedding_add_two] at hmem
          exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
      have hy₂ : halfEdgeSuccEquiv n (.inr 2) ∉ Set.range (D₁.edgePair.val ∘ h₁) := by
        rintro ⟨⟨_ | _ | k, hk⟩, hmem⟩
        · change D₁.edgePair.val (h₁ ⟨0, Nat.zero_lt_succ m⟩) = _ at hmem
          rw [hmLiftOneEmbedding_zero] at hmem
          dsimp only [D₁] at hmem
          rw [reidemeisterOne_edgePair_inl_self] at hmem
          exact absurd (Sum.inr.inj ((halfEdgeSuccEquiv n).injective hmem)) (by decide)
        · change D₁.edgePair.val (h₁ ⟨1, by omega⟩) = _ at hmem
          rw [hmLiftOneEmbedding_one] at hmem
          dsimp only [D₁] at hmem
          rw [reidemeisterOne_edgePair_inl_edgePair] at hmem
          exact absurd (Sum.inr.inj ((halfEdgeSuccEquiv n).injective hmem)) (by decide)
        · change D₁.edgePair.val (h₁ ⟨k + 2, hk⟩) = _ at hmem
          rw [hmLiftOneEmbedding_add_two] at hmem
          dsimp only [D₁] at hmem
          rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
            (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
            ((hasDistinctArcs_iff.mp hh) ⟨k + 1, by omega⟩ ⟨0, hm⟩)] at hmem
          exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
      rw [hmRewire_edgePair, hmMatching_apply_of_notMem D₁ h₁ hh₁ hy₁ hy₂]
      simp [D₁, D₁']
    · have hs3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
      simp only [hs3]
      have hy₁ : halfEdgeSuccEquiv n (.inr 3) ∉ Set.range h₁ := by
        rintro ⟨⟨_ | _ | k, hk⟩, hmem⟩
        · exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
        · exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
        · rw [hmLiftOneEmbedding_add_two] at hmem
          exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
      have hy₂ : halfEdgeSuccEquiv n (.inr 3) ∉ Set.range (D₁.edgePair.val ∘ h₁) := by
        rintro ⟨⟨_ | _ | k, hk⟩, hmem⟩
        · change D₁.edgePair.val (h₁ ⟨0, Nat.zero_lt_succ m⟩) = _ at hmem
          rw [hmLiftOneEmbedding_zero] at hmem
          dsimp only [D₁] at hmem
          rw [reidemeisterOne_edgePair_inl_self] at hmem
          exact absurd (Sum.inr.inj ((halfEdgeSuccEquiv n).injective hmem)) (by decide)
        · change D₁.edgePair.val (h₁ ⟨1, by omega⟩) = _ at hmem
          rw [hmLiftOneEmbedding_one] at hmem
          dsimp only [D₁] at hmem
          rw [reidemeisterOne_edgePair_inl_edgePair] at hmem
          exact absurd (Sum.inr.inj ((halfEdgeSuccEquiv n).injective hmem)) (by decide)
        · change D₁.edgePair.val (h₁ ⟨k + 2, hk⟩) = _ at hmem
          rw [hmLiftOneEmbedding_add_two] at hmem
          dsimp only [D₁] at hmem
          rw [reidemeisterOne_edgePair_inl_of_ne D (h ⟨0, hm⟩) b
            (fun hc ↦ by have := congrArg Fin.val (h.injective hc); dsimp at this; omega)
            ((hasDistinctArcs_iff.mp hh) ⟨k + 1, by omega⟩ ⟨0, hm⟩)] at hmem
          exact Sum.inl_ne_inr ((halfEdgeSuccEquiv n).injective hmem)
      rw [hmRewire_edgePair, hmMatching_apply_of_notMem D₁ h₁ hh₁ hy₁ hy₂]
      simp [D₁, D₁']

/-- **Single-step realization $H(m) \to H(m + 1)$ (`m ≥ 1`)**: any unoriented $H(m)$-move
factors through one `reidemeisterOne` kink insertion on each side and one $H(m + 1)$-move. -/
theorem IsHmMove.exists_isHmMove_add_one {n m : ℕ} {D D' : PDCode n} (hm : 1 ≤ m)
    (hmove : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    ∃ (D₁ D₁' : PDCode (n + 1)),
      IsReidemeisterMove ⟨n, D⟩ ⟨n + 1, D₁⟩ ∧
      IsHmMove (m + 1) ⟨n + 1, D₁⟩ ⟨n + 1, D₁'⟩ ∧
      IsReidemeisterMove ⟨n, D'⟩ ⟨n + 1, D₁'⟩ := by
  obtain ⟨h, hh, hcomp, rfl⟩ := isHmMove_mk_iff.mp hmove
  refine ⟨D.reidemeisterOne (h ⟨0, hm⟩) true,
    (hmRewire D h hh).reidemeisterOne (D.edgePair.val (h ⟨0, hm⟩)) true,
    .reidemeisterOne D (h ⟨0, hm⟩) true,
    isHmMove_mk_iff.mpr ⟨hmLiftOneEmbedding hm D h hh,
      hasDistinctArcs_hmLiftOneEmbedding D hm h hh true,
      by rw [hmRewire_hmLiftOneEmbedding, componentCount_reidemeisterOne_eq,
        componentCount_reidemeisterOne_eq, hcomp],
      (hmRewire_hmLiftOneEmbedding D hm h hh true).symm⟩,
    .reidemeisterOne (hmRewire D h hh) (D.edgePair.val (h ⟨0, hm⟩)) true⟩

/-- Any `IsHmMove m` (`m ≥ 1`) is realized in `VirtualHmEquiv (m + 1)`. -/
theorem VirtualHmEquiv.of_isHmMove_add_one {n m : ℕ} {D D' : PDCode n} (hm : 1 ≤ m)
    (hmove : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) : VirtualHmEquiv (m + 1) D D' := by
  rw [virtualHmEquiv_def]
  obtain ⟨D₁, D₁', hr1, hhm, hr1'⟩ := IsHmMove.exists_isHmMove_add_one hm hmove
  have toVR {a b : Σ k, PDCode k} (hr : IsReidemeisterMove a b) :
      IsVirtualReidemeisterMove a b := by
    rcases hr with ⟨D₀, half, cross⟩ | ⟨D₀, i⟩ | ⟨D₀, h, b⟩ | ⟨D₀, b⟩ |
      ⟨D₀, p, q, b, hqp, hqe, _⟩ | ⟨D₀, p, b⟩ | ⟨D₀, b⟩ | ⟨D₀, c, htri⟩
    · exact .relabel D₀ half cross
    · exact .rotateCrossing D₀ i
    · exact .reidemeisterOne D₀ h b
    · exact .adjoinKink D₀ b
    · exact .insertClasp D₀ p q b hqp hqe
    · exact .insertCircleClasp D₀ p b
    · exact .adjoinTwoCircleClasp D₀ b
    · exact .reidemeisterThree D₀ c htri
  have s1 := Relation.EqvGen.rel
    (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + 1) x y)
    _ _ (Or.inl (toVR hr1))
  have s2 := Relation.EqvGen.rel
    (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + 1) x y)
    _ _ (Or.inr hhm)
  have s3 := Relation.EqvGen.rel
    (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + 1) x y)
    _ _ (Or.inl (toVR hr1'))
  exact Relation.EqvGen.trans _ _ _ s1
    (Relation.EqvGen.trans _ _ _ s2 (Relation.EqvGen.symm _ _ s3))

/-- Monotonicity of unoriented `VirtualHmEquiv m` for all `1 ≤ m ≤ m'`. -/
theorem VirtualHmEquiv.of_le {m m' n n' : ℕ} (hm : 1 ≤ m) (hle : m ≤ m')
    {D : PDCode n} {D' : PDCode n'} (h : VirtualHmEquiv m D D') : VirtualHmEquiv m' D D' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hm_d : 1 ≤ m + d := by omega
    have hprev : VirtualHmEquiv (m + d) D D' := ih (by omega)
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq, virtualHmEquiv_def]
    rw [virtualHmEquiv_def] at hprev
    suffices ∀ a b : Σ r, PDCode r,
        Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + d) x y) a b →
        Relation.EqvGen
          (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y) a b
      from this _ _ hprev
    intro a b hab
    induction hab with
    | rel _ _ hm' =>
      rcases hm' with hvr | hhm
      · exact Relation.EqvGen.rel _ _ (Or.inl hvr)
      · obtain ⟨r, A, emb, hh, hcomp, hx, hy⟩ := isHmMove_iff.mp hhm
        cases hx; cases hy
        exact (virtualHmEquiv_def _ _ _).mp (VirtualHmEquiv.of_isHmMove_add_one hm_d hhm)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih' => exact ih'.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      exact @Relation.EqvGen.trans _
        (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y)
        _ _ _ ih₁ ih₂

end Unoriented

/-! ### Oriented single-step realization and monotonicity -/

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- Any oriented `IsHmMove m` (`m ≥ 1`) is realized in `Oriented.VirtualHmEquiv (m + 1)`. -/
theorem VirtualHmEquiv.of_isHmMove_add_one {n m : ℕ} {D D' : OrientedPDCode n} (hm : 1 ≤ m)
    (hmove : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) : VirtualHmEquiv (m + 1) D D' := by
  rw [isHmMove_def] at hmove
  change Unoriented.IsHmMove m ⟨n, D.toPDCode⟩ ⟨n, D'.toPDCode⟩ at hmove
  obtain ⟨emb, hh, hcomp, hD'⟩ := Unoriented.isHmMove_mk_iff.mp hmove
  let O₁ : OrientedPDCode (n + 1) := D.reidemeisterOne (emb ⟨0, hm⟩) true
  let O₁' : OrientedPDCode (n + 1) :=
    D'.reidemeisterOne (D.toPDCode.edgePair.val (emb ⟨0, hm⟩)) true
  have hO₁ : O₁.toPDCode = D.toPDCode.reidemeisterOne (emb ⟨0, hm⟩) true := by
    dsimp only [O₁]; simp
  have hO₁' : O₁'.toPDCode =
      (hmRewire D.toPDCode emb hh).reidemeisterOne
        (D.toPDCode.edgePair.val (emb ⟨0, hm⟩)) true := by
    dsimp only [O₁']; rw [toPDCode_reidemeisterOne, hD']
  have hh₁ : HasDistinctArcs O₁.toPDCode (hmLiftOneEmbedding hm D.toPDCode emb hh) :=
    hO₁ ▸ hasDistinctArcs_hmLiftOneEmbedding D.toPDCode hm emb hh true
  have hrew : hmRewire O₁.toPDCode (hmLiftOneEmbedding hm D.toPDCode emb hh) hh₁ =
      O₁'.toPDCode := by
    have hcongr : hmRewire O₁.toPDCode (hmLiftOneEmbedding hm D.toPDCode emb hh) hh₁ =
        hmRewire (D.toPDCode.reidemeisterOne (emb ⟨0, hm⟩) true)
          (hmLiftOneEmbedding hm D.toPDCode emb hh)
          (hasDistinctArcs_hmLiftOneEmbedding D.toPDCode hm emb hh true) := by
      simp only [hO₁]
    rw [hcongr, hmRewire_hmLiftOneEmbedding, hO₁']
  have hhm1' : IsHmMove (m + 1) ⟨n + 1, O₁⟩ ⟨n + 1, O₁'⟩ := by
    rw [isHmMove_def]
    refine Unoriented.isHmMove_mk_iff.mpr
      ⟨hmLiftOneEmbedding hm D.toPDCode emb hh, hh₁, ?_, hrew.symm⟩
    rw [hrew, hO₁', hO₁, componentCount_reidemeisterOne_eq,
      componentCount_reidemeisterOne_eq, hcomp]
  rw [virtualHmEquiv_def]
  have s1 := Relation.EqvGen.rel
    (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + 1) x y)
    _ _ (Or.inl (.reidemeisterOne D (emb ⟨0, hm⟩) true))
  have s2 := Relation.EqvGen.rel
    (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + 1) x y)
    _ _ (Or.inr hhm1')
  have s3 := Relation.EqvGen.rel
    (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + 1) x y)
    _ _ (Or.inl (.reidemeisterOne D' (D.toPDCode.edgePair.val (emb ⟨0, hm⟩)) true))
  exact Relation.EqvGen.trans _ _ _ s1
    (Relation.EqvGen.trans _ _ _ s2 (Relation.EqvGen.symm _ _ s3))

/-- Same-parity monotonicity of `Oriented.VirtualSHmEquiv m` (`1 ≤ m ≤ m'`, `m % 2 = m' % 2`). -/
theorem VirtualSHmEquiv.of_le_of_same_parity {m m' n n' : ℕ} (hm : 1 ≤ m) (hle : m ≤ m')
    (hpar : m % 2 = m' % 2) {D : OrientedPDCode n} {D' : OrientedPDCode n'}
    (h : VirtualSHmEquiv m D D') : VirtualSHmEquiv m' D D' := by
  have hm_eq : m' = m + 2 * ((m' - m) / 2) := by omega
  rw [hm_eq]
  exact VirtualSHmEquiv.of_add_two_mul hm h

/-- Monotonicity of oriented `VirtualHmEquiv m` for all `1 ≤ m ≤ m'`. -/
theorem VirtualHmEquiv.of_le {m m' n n' : ℕ} (hm : 1 ≤ m) (hle : m ≤ m')
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : VirtualHmEquiv m D D') :
    VirtualHmEquiv m' D D' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hm_d : 1 ≤ m + d := by omega
    have hprev : VirtualHmEquiv (m + d) D D' := ih (by omega)
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq, virtualHmEquiv_def]
    rw [virtualHmEquiv_def] at hprev
    suffices ∀ a b : Σ r, OrientedPDCode r,
        Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove (m + d) x y) a b →
        Relation.EqvGen
          (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y) a b
      from this _ _ hprev
    intro a b hab
    induction hab with
    | rel a b hm' =>
      rcases hm' with hvr | hhm
      · exact Relation.EqvGen.rel _ _ (Or.inl hvr)
      · rcases a with ⟨r, A⟩; rcases b with ⟨r', B⟩
        have hlen : r = r' := hhm.crossing_eq
        subst hlen
        rw [isHmMove_def] at hhm
        change Unoriented.IsHmMove (m + d) ⟨r, A.toPDCode⟩ ⟨r, B.toPDCode⟩ at hhm
        obtain ⟨emb, hh, hcomp, hB⟩ := Unoriented.isHmMove_mk_iff.mp hhm
        let O₁ : OrientedPDCode (r + 1) := A.reidemeisterOne (emb ⟨0, hm_d⟩) true
        let O₁' : OrientedPDCode (r + 1) :=
          B.reidemeisterOne (A.toPDCode.edgePair.val (emb ⟨0, hm_d⟩)) true
        have hO₁ : O₁.toPDCode = A.toPDCode.reidemeisterOne (emb ⟨0, hm_d⟩) true := by
          dsimp only [O₁]; simp
        have hO₁' : O₁'.toPDCode =
            (hmRewire A.toPDCode emb hh).reidemeisterOne
              (A.toPDCode.edgePair.val (emb ⟨0, hm_d⟩)) true := by
          dsimp only [O₁']; rw [toPDCode_reidemeisterOne, hB]
        have hh₁ : HasDistinctArcs O₁.toPDCode (hmLiftOneEmbedding hm_d A.toPDCode emb hh) :=
          hO₁ ▸ hasDistinctArcs_hmLiftOneEmbedding A.toPDCode hm_d emb hh true
        have hrew : hmRewire O₁.toPDCode (hmLiftOneEmbedding hm_d A.toPDCode emb hh) hh₁ =
            O₁'.toPDCode := by
          have hcongr : hmRewire O₁.toPDCode (hmLiftOneEmbedding hm_d A.toPDCode emb hh) hh₁ =
              hmRewire (A.toPDCode.reidemeisterOne (emb ⟨0, hm_d⟩) true)
                (hmLiftOneEmbedding hm_d A.toPDCode emb hh)
                (hasDistinctArcs_hmLiftOneEmbedding A.toPDCode hm_d emb hh true) := by
            simp only [hO₁]
          rw [hcongr, hmRewire_hmLiftOneEmbedding, hO₁']
        have hhm1' : IsHmMove ((m + d) + 1) ⟨r + 1, O₁⟩ ⟨r + 1, O₁'⟩ := by
          rw [isHmMove_def]
          refine Unoriented.isHmMove_mk_iff.mpr
            ⟨hmLiftOneEmbedding hm_d A.toPDCode emb hh, hh₁, ?_, hrew.symm⟩
          rw [hrew, hO₁', hO₁, componentCount_reidemeisterOne_eq,
            componentCount_reidemeisterOne_eq, hcomp]
        have s1 := Relation.EqvGen.rel
          (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y)
          _ _ (Or.inl (.reidemeisterOne A (emb ⟨0, hm_d⟩) true))
        have s2 := Relation.EqvGen.rel
          (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y)
          _ _ (Or.inr hhm1')
        have s3 := Relation.EqvGen.rel
          (r := fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y)
          _ _ (Or.inl (.reidemeisterOne B (A.toPDCode.edgePair.val (emb ⟨0, hm_d⟩)) true))
        exact Relation.EqvGen.trans _ _ _ s1
          (Relation.EqvGen.trans _ _ _ s2 (Relation.EqvGen.symm _ _ s3))
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih' => exact ih'.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      exact @Relation.EqvGen.trans _
        (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove ((m + d) + 1) x y)
        _ _ _ ih₁ ih₂

/-- Any coherent `VirtualSHmEquiv m` (`m ≥ 1`) implies `VirtualHmEquiv m'` for all `m ≤ m'`. -/
theorem VirtualSHmEquiv.toVirtualHmEquiv_of_le {m m' n n' : ℕ} (hm : 1 ≤ m) (hle : m ≤ m')
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : VirtualSHmEquiv m D D') :
    VirtualHmEquiv m' D D' :=
  VirtualHmEquiv.of_le hm hle h.toVirtualHmEquiv

end Oriented

end Papers.arxiv_2211_00459
