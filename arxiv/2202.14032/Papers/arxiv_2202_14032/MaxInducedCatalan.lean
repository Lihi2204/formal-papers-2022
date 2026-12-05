module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2202_14032.MaxInducedEH

/-!
# Catalan Counting and Max-Induced Pattern Threshold (`arXiv:2202.14032v2`, §2.1)

Formalizes Corollary `cat` (`card_avoids132_perms_eq_catalan`, `card_avoids231_perms_eq_catalan`,
`card_leftProperty_perms_eq_catalan`, `card_rightProperty_perms_eq_catalan`,
`catalan_is_maxInducedPatternThreshold`) of Dubroff–Girão–Hurley–Yap: the exact max-induced
pattern threshold equals the Catalan number `C_k`, counting `132`- and `231`-avoiding permutations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### 6. Corollary `cat`: Catalan Counting and Max-Induced Pattern Threshold -/

private lemma leftPerm_split_bounds_at {n : ℕ} (i : Fin (n + 1))
    (p : Equiv.Perm (Fin (n + 1))) (hL : HasLeftProperty p)
    (hpos : p.symm ⟨n, by omega⟩ = i) :
    (∀ x : Fin (n + 1), i.val < x.val → (p x).val < n - i.val) ∧
    (∀ x : Fin (n + 1), x.val < i.val → n - i.val ≤ (p x).val ∧ (p x).val < n) := by
  have hb := leftPerm_split_bounds (Nat.succ_pos n) p hL
  have hpos' : p.symm ⟨n + 1 - 1, by omega⟩ = i := hpos
  dsimp only at hb
  rw [hpos'] at hb
  simpa using hb

private noncomputable def splitLeftLAt {n : ℕ} (i : Fin (n + 1))
    (p : Equiv.Perm (Fin (n + 1))) (hL : HasLeftProperty p)
    (hpos : p.symm ⟨n, by omega⟩ = i) : Equiv.Perm (Fin i.val) :=
  let hb := (leftPerm_split_bounds_at i p hL hpos).2
  let f : Fin i.val → Fin i.val := fun x =>
    ⟨(p ⟨x.val, by omega⟩).val - (n - i.val), by have := hb ⟨x.val, by omega⟩ x.isLt; omega⟩
  Equiv.ofBijective f <| (Finite.injective_iff_bijective).mp <| by
    intro x₁ x₂ heq
    have h1 := hb ⟨x₁.val, by omega⟩ x₁.isLt
    have h2 := hb ⟨x₂.val, by omega⟩ x₂.isLt
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    have hpeq : p ⟨x₁.val, by omega⟩ = p ⟨x₂.val, by omega⟩ := Fin.ext (by omega)
    have hidx := congrArg Fin.val (p.injective hpeq)
    exact Fin.ext hidx

private noncomputable def splitLeftRAt {n : ℕ} (i : Fin (n + 1))
    (p : Equiv.Perm (Fin (n + 1))) (hL : HasLeftProperty p)
    (hpos : p.symm ⟨n, by omega⟩ = i) : Equiv.Perm (Fin (n - i.val)) :=
  let hb := (leftPerm_split_bounds_at i p hL hpos).1
  let f : Fin (n - i.val) → Fin (n - i.val) := fun x =>
    ⟨(p ⟨i.val + 1 + x.val, by omega⟩).val,
      hb ⟨i.val + 1 + x.val, by omega⟩ (by dsimp; omega)⟩
  Equiv.ofBijective f <| (Finite.injective_iff_bijective).mp <| by
    intro x₁ x₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    have hpeq : p ⟨i.val + 1 + x₁.val, by omega⟩ = p ⟨i.val + 1 + x₂.val, by omega⟩ := Fin.ext hv
    have hidx := congrArg Fin.val (p.injective hpeq)
    dsimp only at hidx
    exact Fin.ext (by omega)

private lemma splitLeftLAt_val {n : ℕ} (i : Fin (n + 1)) (p : Equiv.Perm (Fin (n + 1)))
    (hL : HasLeftProperty p) (hpos : p.symm ⟨n, by omega⟩ = i) (x : Fin i.val) :
    (splitLeftLAt i p hL hpos x).val = (p ⟨x.val, by omega⟩).val - (n - i.val) := rfl

private lemma splitLeftRAt_val {n : ℕ} (i : Fin (n + 1)) (p : Equiv.Perm (Fin (n + 1)))
    (hL : HasLeftProperty p) (hpos : p.symm ⟨n, by omega⟩ = i) (x : Fin (n - i.val)) :
    (splitLeftRAt i p hL hpos x).val = (p ⟨i.val + 1 + x.val, by omega⟩).val := rfl

private lemma splitLeftLAt_hasLeftProperty {n : ℕ} (i : Fin (n + 1))
    (p : Equiv.Perm (Fin (n + 1))) (hL : HasLeftProperty p)
    (hpos : p.symm ⟨n, by omega⟩ = i) : HasLeftProperty (splitLeftLAt i p hL hpos) := by
  let emb : Fin i.val ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono (fun x => ⟨x.val, by omega⟩) fun _ _ h => h
  have hiso : IsOrderIsomorphic (p ∘ emb) (splitLeftLAt i p hL hpos) := by
    rw [isOrderIsomorphic_def]
    intro x y
    have hx := (leftPerm_split_bounds_at i p hL hpos).2 ⟨x.val, by omega⟩ x.isLt
    have hy := (leftPerm_split_bounds_at i p hL hpos).2 ⟨y.val, by omega⟩ y.isLt
    change (p ⟨x.val, by omega⟩).val < (p ⟨y.val, by omega⟩).val ↔
      (splitLeftLAt i p hL hpos x).val < (splitLeftLAt i p hL hpos y).val
    rw [splitLeftLAt_val, splitLeftLAt_val]
    omega
  exact (IsOrderIsomorphic.hasLeftProperty_iff hiso).mp (hL.comp_strictMono p.injective emb)

private lemma splitLeftRAt_hasLeftProperty {n : ℕ} (i : Fin (n + 1))
    (p : Equiv.Perm (Fin (n + 1))) (hL : HasLeftProperty p)
    (hpos : p.symm ⟨n, by omega⟩ = i) : HasLeftProperty (splitLeftRAt i p hL hpos) := by
  let emb : Fin (n - i.val) ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono (fun x => ⟨i.val + 1 + x.val, by omega⟩) fun _ _ h => by
      change i.val + 1 + _ < i.val + 1 + _; omega
  have hiso : IsOrderIsomorphic (p ∘ emb) (splitLeftRAt i p hL hpos) := by
    rw [isOrderIsomorphic_def]
    intro x y; rfl
  exact (IsOrderIsomorphic.hasLeftProperty_iff hiso).mp (hL.comp_strictMono p.injective emb)

/-- Inverse of `(splitLeftLAt, splitLeftRAt)`: joins two permutations of sizes `i` and `n - i`
around a maximum placed at position `i`. -/
private noncomputable def joinLeftPerm {n : ℕ} (i : Fin (n + 1))
    (pL : Equiv.Perm (Fin i.val)) (pR : Equiv.Perm (Fin (n - i.val))) :
    Equiv.Perm (Fin (n + 1)) :=
  let f : Fin (n + 1) → Fin (n + 1) := fun x =>
    if h1 : x.val < i.val then ⟨(pL ⟨x.val, h1⟩).val + (n - i.val), by omega⟩
    else if h2 : x.val = i.val then ⟨n, by omega⟩
    else ⟨(pR ⟨x.val - i.val - 1, by omega⟩).val, by omega⟩
  Equiv.ofBijective f <| (Finite.injective_iff_bijective).mp <| by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    dsimp only [f] at hv
    split_ifs at hv with h1 h2 h2 h3 h2 h3
    · dsimp only at hv
      have hEq : pL ⟨x.val, h1⟩ = pL ⟨y.val, h2⟩ := Fin.ext (by omega)
      have hidx := congrArg Fin.val (pL.injective hEq)
      exact Fin.ext hidx
    · dsimp only at hv; have := (pL ⟨x.val, h1⟩).isLt; omega
    · dsimp only at hv; have := (pR ⟨y.val - i.val - 1, by omega⟩).isLt; omega
    · dsimp only at hv; have := (pL ⟨y.val, h2⟩).isLt; omega
    · exact Fin.ext (by omega)
    · dsimp only at hv; have := (pR ⟨y.val - i.val - 1, by omega⟩).isLt; omega
    · dsimp only at hv; have := (pR ⟨x.val - i.val - 1, by omega⟩).isLt; omega
    · dsimp only at hv; have := (pR ⟨x.val - i.val - 1, by omega⟩).isLt; omega
    · dsimp only at hv
      have hEq : pR ⟨x.val - i.val - 1, by omega⟩ = pR ⟨y.val - i.val - 1, by omega⟩ :=
        Fin.ext hv
      have hidx := congrArg Fin.val (pR.injective hEq)
      dsimp only at hidx
      exact Fin.ext (by omega)

private lemma joinLeftPerm_val_lt {n : ℕ} (i : Fin (n + 1))
    (pL : Equiv.Perm (Fin i.val)) (pR : Equiv.Perm (Fin (n - i.val)))
    (x : Fin (n + 1)) (hx : x.val < i.val) :
    (joinLeftPerm i pL pR x).val = (pL ⟨x.val, hx⟩).val + (n - i.val) := by
  change (if h1 : x.val < i.val then (⟨(pL ⟨x.val, h1⟩).val + (n - i.val), _⟩ : Fin (n + 1))
    else if h2 : x.val = i.val then ⟨n, _⟩ else ⟨(pR ⟨x.val - i.val - 1, _⟩).val, _⟩).val = _
  split_ifs; rfl

private lemma joinLeftPerm_val_eq {n : ℕ} (i : Fin (n + 1))
    (pL : Equiv.Perm (Fin i.val)) (pR : Equiv.Perm (Fin (n - i.val)))
    (x : Fin (n + 1)) (hx : x.val = i.val) :
    (joinLeftPerm i pL pR x).val = n := by
  change (if h1 : x.val < i.val then (⟨(pL ⟨x.val, h1⟩).val + (n - i.val), _⟩ : Fin (n + 1))
    else if h2 : x.val = i.val then ⟨n, _⟩ else ⟨(pR ⟨x.val - i.val - 1, _⟩).val, _⟩).val = _
  split_ifs <;> first | rfl | omega

private lemma joinLeftPerm_val_gt {n : ℕ} (i : Fin (n + 1))
    (pL : Equiv.Perm (Fin i.val)) (pR : Equiv.Perm (Fin (n - i.val)))
    (x : Fin (n + 1)) (hx : i.val < x.val) :
    (joinLeftPerm i pL pR x).val = (pR ⟨x.val - i.val - 1, by omega⟩).val := by
  change (if h1 : x.val < i.val then (⟨(pL ⟨x.val, h1⟩).val + (n - i.val), _⟩ : Fin (n + 1))
    else if h2 : x.val = i.val then ⟨n, _⟩ else ⟨(pR ⟨x.val - i.val - 1, _⟩).val, _⟩).val = _
  split_ifs <;> first | rfl | omega

private lemma joinLeftPerm_max {n : ℕ} (i : Fin (n + 1))
    (pL : Equiv.Perm (Fin i.val)) (pR : Equiv.Perm (Fin (n - i.val))) :
    joinLeftPerm i pL pR i = ⟨n, by omega⟩ :=
  Fin.ext (joinLeftPerm_val_eq i pL pR i rfl)

private lemma joinLeftPerm_hasLeftProperty {n : ℕ} (i : Fin (n + 1))
    (pL : Equiv.Perm (Fin i.val)) (pR : Equiv.Perm (Fin (n - i.val)))
    (hL : HasLeftProperty pL) (hR : HasLeftProperty pR) :
    HasLeftProperty (joinLeftPerm i pL pR) := by
  rw [hasLeftProperty_iff_avoids_132 (joinLeftPerm i pL pR).injective]
  rw [hasLeftProperty_iff_avoids_132 pL.injective] at hL
  rw [hasLeftProperty_iff_avoids_132 pR.injective] at hR
  rintro ⟨x, y, z, hxy, hyz, hxz, hzy⟩
  by_cases hz : z.val < i.val
  · have hx : x.val < i.val := lt_trans (lt_trans hxy hyz) hz
    have hy : y.val < i.val := lt_trans hyz hz
    have hxz' : pL ⟨x.val, hx⟩ < pL ⟨z.val, hz⟩ := by
      have h : (joinLeftPerm i pL pR x).val < (joinLeftPerm i pL pR z).val := hxz
      rw [joinLeftPerm_val_lt i pL pR x hx, joinLeftPerm_val_lt i pL pR z hz] at h
      exact Fin.lt_def.mpr (by omega)
    have hzy' : pL ⟨z.val, hz⟩ < pL ⟨y.val, hy⟩ := by
      have h : (joinLeftPerm i pL pR z).val < (joinLeftPerm i pL pR y).val := hzy
      rw [joinLeftPerm_val_lt i pL pR z hz, joinLeftPerm_val_lt i pL pR y hy] at h
      exact Fin.lt_def.mpr (by omega)
    exact hL ⟨⟨x.val, hx⟩, ⟨y.val, hy⟩, ⟨z.val, hz⟩, hxy, hyz, hxz', hzy'⟩
  · by_cases hx : i.val < x.val
    · have hy : i.val < y.val := lt_trans hx hxy
      have hz' : i.val < z.val := lt_trans hy hyz
      have hxz' : pR ⟨x.val - i.val - 1, by omega⟩ < pR ⟨z.val - i.val - 1, by omega⟩ := by
        have h : (joinLeftPerm i pL pR x).val < (joinLeftPerm i pL pR z).val := hxz
        rw [joinLeftPerm_val_gt i pL pR x hx, joinLeftPerm_val_gt i pL pR z hz'] at h
        exact Fin.lt_def.mpr h
      have hzy' : pR ⟨z.val - i.val - 1, by omega⟩ < pR ⟨y.val - i.val - 1, by omega⟩ := by
        have h : (joinLeftPerm i pL pR z).val < (joinLeftPerm i pL pR y).val := hzy
        rw [joinLeftPerm_val_gt i pL pR z hz', joinLeftPerm_val_gt i pL pR y hy] at h
        exact Fin.lt_def.mpr h
      exact hR ⟨⟨x.val - i.val - 1, by omega⟩, ⟨y.val - i.val - 1, by omega⟩,
        ⟨z.val - i.val - 1, by omega⟩,
        Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), hxz', hzy'⟩
    · have hx_le : x.val ≤ i.val := not_lt.mp hx
      have hz_ge : i.val ≤ z.val := not_lt.mp hz
      rcases eq_or_lt_of_le hx_le with hxeq | hxlt
      · have hval := joinLeftPerm_val_eq i pL pR x hxeq
        have h : (joinLeftPerm i pL pR x).val < (joinLeftPerm i pL pR z).val := hxz
        have hzlt := (joinLeftPerm i pL pR z).isLt
        omega
      · rcases eq_or_lt_of_le hz_ge with hzeq | hzgt
        · have hval := joinLeftPerm_val_eq i pL pR z hzeq.symm
          have h : (joinLeftPerm i pL pR z).val < (joinLeftPerm i pL pR y).val := hzy
          have hylt := (joinLeftPerm i pL pR y).isLt
          omega
        · have hvx := joinLeftPerm_val_lt i pL pR x hxlt
          have hvz := joinLeftPerm_val_gt i pL pR z hzgt
          have hlt := (pR ⟨z.val - i.val - 1, by omega⟩).isLt
          have h : (joinLeftPerm i pL pR x).val < (joinLeftPerm i pL pR z).val := hxz
          omega

/-- The number of permutations of `Fin k` with the left property equals the Catalan number
`catalan k`. -/
theorem card_leftProperty_perms_eq_catalan (k : ℕ)
    [DecidablePred fun p : Equiv.Perm (Fin k) => HasLeftProperty p] :
    (Finset.univ.filter fun p : Equiv.Perm (Fin k) => HasLeftProperty p).card = catalan k := by
  classical
  suffices h : (@Finset.filter _ (fun p : Equiv.Perm (Fin k) => HasLeftProperty p)
      (Classical.decPred _) Finset.univ).card = catalan k by
    rw [← h]
    congr 1
    ext p
    simp
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | n
    · rw [catalan_zero]
      have hEq : (@Finset.filter _ (fun p : Equiv.Perm (Fin 0) => HasLeftProperty p)
          (Classical.decPred _) Finset.univ) = Finset.univ := by
        ext p; simp [hasLeftProperty_iff]
      rw [hEq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    · rw [catalan_succ]
      let S := @Finset.filter _ (fun p : Equiv.Perm (Fin (n + 1)) => HasLeftProperty p)
        (Classical.decPred _) Finset.univ
      have hpart : S.card = ∑ i : Fin (n + 1),
          (S.filter fun p => p.symm ⟨n, by omega⟩ = i).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun p : Equiv.Perm (Fin (n + 1)) => p.symm ⟨n, by omega⟩)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [hpart]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hLcard := ih i.val (by omega)
      have hRcard := ih (n - i.val) (by omega)
      rw [← hLcard, ← hRcard, ← Finset.card_product]
      refine Finset.card_bij
        (fun p hp =>
          let hLp : HasLeftProperty p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          let hpos : p.symm ⟨n, by omega⟩ = i := (Finset.mem_filter.mp hp).2
          (splitLeftLAt i p hLp hpos, splitLeftRAt i p hLp hpos))
        ?_ ?_ ?_
      · intro p hp
        have hLp : HasLeftProperty p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hpos : p.symm ⟨n, by omega⟩ = i := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, splitLeftLAt_hasLeftProperty i p hLp hpos⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, splitLeftRAt_hasLeftProperty i p hLp hpos⟩⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hLp₁ : HasLeftProperty p₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hLp₂ : HasLeftProperty p₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hpos₁ : p₁.symm ⟨n, by omega⟩ = i := (Finset.mem_filter.mp hp₁).2
        have hpos₂ : p₂.symm ⟨n, by omega⟩ = i := (Finset.mem_filter.mp hp₂).2
        have hL_eq := congrArg Prod.fst hEq
        have hR_eq := congrArg Prod.snd hEq
        ext x
        by_cases hx1 : x.val < i.val
        · have hv := congrArg (fun q : Equiv.Perm (Fin i.val) => (q ⟨x.val, hx1⟩).val) hL_eq
          dsimp only at hv
          rw [splitLeftLAt_val, splitLeftLAt_val] at hv
          have hx_eq : (⟨x.val, by omega⟩ : Fin (n + 1)) = x := rfl
          change (p₁ ⟨x.val, by omega⟩).val - (n - i.val) =
            (p₂ ⟨x.val, by omega⟩).val - (n - i.val) at hv
          rw [hx_eq] at hv
          have hb1 := (leftPerm_split_bounds_at i p₁ hLp₁ hpos₁).2 x hx1
          have hb2 := (leftPerm_split_bounds_at i p₂ hLp₂ hpos₂).2 x hx1
          omega
        · by_cases hx2 : x.val = i.val
          · have hxi : x = i := Fin.ext hx2
            rw [hxi, ← hpos₁, p₁.apply_symm_apply, hpos₁, ← hpos₂, p₂.apply_symm_apply]
          · have hx3 : x.val - i.val - 1 < n - i.val := by omega
            have hv := congrArg (fun q : Equiv.Perm (Fin (n - i.val)) =>
              (q ⟨x.val - i.val - 1, hx3⟩).val) hR_eq
            dsimp only at hv
            rw [splitLeftRAt_val, splitLeftRAt_val] at hv
            have heq : (⟨i.val + 1 + (x.val - i.val - 1), by omega⟩ : Fin (n + 1)) = x :=
              Fin.ext (by dsimp; omega)
            rw [heq] at hv
            exact hv
      · rintro ⟨pL, pR⟩ hmem
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
        obtain ⟨⟨-, hLpL⟩, ⟨-, hLpR⟩⟩ := hmem
        let p := joinLeftPerm i pL pR
        have hLp : HasLeftProperty p := joinLeftPerm_hasLeftProperty i pL pR hLpL hLpR
        have hpos : p.symm ⟨n, by omega⟩ = i :=
          p.injective (by rw [p.apply_symm_apply, joinLeftPerm_max])
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLp⟩, hpos⟩,
          ?_⟩
        ext x
        · dsimp only
          rw [splitLeftLAt_val, joinLeftPerm_val_lt i pL pR ⟨x.val, by omega⟩ x.isLt]
          change (pL x).val + (n - i.val) - (n - i.val) = (pL x).val
          omega
        · dsimp only
          rw [splitLeftRAt_val, joinLeftPerm_val_gt i pL pR ⟨i.val + 1 + x.val, by omega⟩
            (by dsimp; omega)]
          congr 2; exact Fin.ext (by dsimp; omega)

/-- The number of permutations of `Fin k` with the right property equals the Catalan number
`catalan k`. -/
theorem card_rightProperty_perms_eq_catalan (k : ℕ)
    [DecidablePred fun p : Equiv.Perm (Fin k) => HasRightProperty p] :
    (Finset.univ.filter fun p : Equiv.Perm (Fin k) => HasRightProperty p).card = catalan k := by
  classical
  rw [← card_leftProperty_perms_eq_catalan k]
  refine Finset.card_bij (fun p _ => reversePerm p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, (hasLeftProperty_reversePerm_iff p).mpr hp.2⟩
  · intro p₁ _ p₂ _ h; exact reversePerm_injective h
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨reversePerm q, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hasRightProperty_reversePerm_iff q).mpr hq.2⟩,
      reversePerm_reversePerm q⟩

/-- **Corollary `cat` (`v2`, `132`-avoiding count)**: The number of `132`-avoiding permutations
of `Fin k` equals `catalan k`. -/
theorem card_avoids132_perms_eq_catalan (k : ℕ) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin k) =>
      p.AvoidsPattern PatternPerm.perm132).card = catalan k := by
  classical
  rw [← card_leftProperty_perms_eq_catalan k]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  exact (hasLeftProperty_iff_avoidsPattern_perm132 p).symm

/-- **Corollary `cat` (`v2`, `231`-avoiding count)**: The number of `231`-avoiding permutations
of `Fin k` equals `catalan k`. -/
theorem card_avoids231_perms_eq_catalan (k : ℕ) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin k) =>
      p.AvoidsPattern PatternPerm.perm231).card = catalan k := by
  classical
  rw [← card_rightProperty_perms_eq_catalan k]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  exact (hasRightProperty_iff_avoidsPattern_perm231 p).symm

/-- Number of distinct canonical max-induced patterns of length `k` appearing in `a : Fin n → ℕ`.
Canonical patterns are represented as fixed points `p = rankPattern p` of `rankPattern`. -/
noncomputable def numMaxInducedPatterns {n : ℕ} (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  (@Finset.filter _ (fun p : Fin k → Fin k =>
    p = rankPattern p ∧ ContainsMaxInducedPattern a p) (Classical.decPred _) Finset.univ).card

/-- Unfolding lemma for `numMaxInducedPatterns`. -/
lemma numMaxInducedPatterns_def {n : ℕ} (a : Fin n → ℕ) (k : ℕ)
    [DecidablePred fun p : Fin k → Fin k =>
      p = rankPattern p ∧ ContainsMaxInducedPattern a p] :
    numMaxInducedPatterns a k =
      (Finset.univ.filter fun p : Fin k → Fin k =>
        p = rankPattern p ∧ ContainsMaxInducedPattern a p).card := by
  unfold numMaxInducedPatterns
  congr 1
  ext p
  simp

/-- `M` is an achievable max-induced pattern threshold for length `k` if there exists `ε > 0`
such that every sequence `a : Fin n → ℕ` either contains at least `M` distinct max-induced
patterns of length `k` or contains a max-induced homogeneous subsequence of length `≥ n ^ ε`. -/
def IsMaxInducedPatternThreshold (k M : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (a : Fin n → ℕ),
    M ≤ numMaxInducedPatterns a k ∨
    ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
      IsMaxInduced a idx ∧ IsHomogeneous (a ∘ idx) ∧ (n : ℝ) ^ ε ≤ (m : ℝ)

/-- Unfolding lemma for `IsMaxInducedPatternThreshold`. -/
lemma isMaxInducedPatternThreshold_iff {k M : ℕ} :
    IsMaxInducedPatternThreshold k M ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (a : Fin n → ℕ),
        M ≤ numMaxInducedPatterns a k ∨
        ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
          IsMaxInduced a idx ∧ IsHomogeneous (a ∘ idx) ∧ (n : ℝ) ^ ε ≤ (m : ℝ) := by rfl

/-- **Corollary `cat`**: The largest integer `f(k)` for which there exists `ε > 0` such that
every sequence of length `n` has either at least `f(k)` distinct max-induced patterns of length
`k` or a max-induced homogeneous subsequence of length `≥ n ^ ε` is the Catalan number
`catalan k`. -/
theorem catalan_is_maxInducedPatternThreshold (k : ℕ) :
    IsMaxInducedPatternThreshold k (catalan k) ∧
    ∀ M : ℕ, IsMaxInducedPatternThreshold k M → M ≤ catalan k := by
  classical
  constructor
  · refine isMaxInducedPatternThreshold_iff.mpr
      ⟨(4 : ℝ) ^ (-((k + k : ℕ) : ℤ)), zpow_pos (by norm_num) _, ?_⟩
    intro n a
    by_cases hmany : catalan k ≤ numMaxInducedPatterns a k
    · exact Or.inl hmany
    · push Not at hmany
      right
      -- Must avoid some left-property permutation of `Fin k`
      have hL_exists : ∃ L : Equiv.Perm (Fin k),
          HasLeftProperty L ∧ ¬ ContainsMaxInducedPattern a L := by
        by_contra hall
        push Not at hall
        have hle : (Finset.univ.filter fun p : Equiv.Perm (Fin k) => HasLeftProperty p).card ≤
            numMaxInducedPatterns a k := by
          rw [numMaxInducedPatterns_def]
          refine Finset.card_le_card_of_injOn (fun p : Equiv.Perm (Fin k) => (p : Fin k → Fin k))
            ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, (rankPattern_perm p).symm, hall p hp.2⟩
          · intro p₁ _ p₂ _ h
            exact Equiv.ext (congrFun h)
        rw [card_leftProperty_perms_eq_catalan] at hle
        omega
      -- Must avoid some right-property permutation of `Fin k`
      have hR_exists : ∃ R : Equiv.Perm (Fin k),
          HasRightProperty R ∧ ¬ ContainsMaxInducedPattern a R := by
        by_contra hall
        push Not at hall
        have hle : (Finset.univ.filter fun p : Equiv.Perm (Fin k) => HasRightProperty p).card ≤
            numMaxInducedPatterns a k := by
          rw [numMaxInducedPatterns_def]
          refine Finset.card_le_card_of_injOn (fun p : Equiv.Perm (Fin k) => (p : Fin k → Fin k))
            ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, (rankPattern_perm p).symm, hall p hp.2⟩
          · intro p₁ _ p₂ _ h
            exact Equiv.ext (congrFun h)
        rw [card_rightProperty_perms_eq_catalan] at hle
        omega
      obtain ⟨L, hL, hnoL⟩ := hL_exists
      obtain ⟨R, hR, hnoR⟩ := hR_exists
      rcases maxInduced_dichotomy L R hL hR n a with h | h | h
      · exact (hnoL h).elim
      · exact (hnoR h).elim
      · exact h
  · intro M hM
    by_contra hgt
    push Not at hgt
    obtain ⟨ε, hε0, hthr⟩ := isMaxInducedPatternThreshold_iff.mp hM
    obtain ⟨m, hm⟩ := exists_avoidingSeq_len_rpow_gt hε0
    let a : Fin (2 ^ (m + 1) - 1) → ℕ := fun i => (avoidingSeq m i).val
    have hpat_le : numMaxInducedPatterns a k ≤ catalan k := by
      rw [numMaxInducedPatterns_def, ← card_rightProperty_perms_eq_catalan k]
      have ha_inj : Function.Injective a := Fin.val_injective.comp (avoidingSeq m).injective
      have ha_R : HasRightProperty a :=
        (IsOrderIsomorphic.hasRightProperty_iff (isOrderIsomorphic_finVal _)).mpr
          (avoidingSeq_hasRightProperty m)
      have hmem_perm : ∀ p ∈ (Finset.univ.filter fun p : Fin k → Fin k =>
          p = rankPattern p ∧ ContainsMaxInducedPattern a p),
          Function.Injective p ∧ HasRightProperty p := by
        intro p hp
        obtain ⟨-, -, hcont⟩ := Finset.mem_filter.mp hp
        obtain ⟨idx, -, hiso⟩ := containsMaxInducedPattern_iff.mp hcont
        exact ⟨(IsOrderIsomorphic.injective_iff hiso).mp (ha_inj.comp idx.injective),
          (IsOrderIsomorphic.hasRightProperty_iff hiso).mp (ha_R.comp_strictMono ha_inj idx)⟩
      refine Finset.card_le_card_of_injOn
        (fun p => if h : Function.Injective p then
          Equiv.ofBijective p ((Finite.injective_iff_bijective).mp h) else Equiv.refl _)
        ?_ ?_
      · intro p hp
        obtain ⟨hinj, hRp⟩ := hmem_perm p hp
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [hinj, ↓reduceDIte]
        exact hRp
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hinj₁, -⟩ := hmem_perm p₁ hp₁
        obtain ⟨hinj₂, -⟩ := hmem_perm p₂ hp₂
        simp only [hinj₁, hinj₂, ↓reduceDIte] at heq
        funext i
        exact congrArg (fun q : Equiv.Perm (Fin k) => q i) heq
    rcases hthr (2 ^ (m + 1) - 1) a with hmany | ⟨l, idx, hmax, hhom, hlen⟩
    · omega
    · have hl_le : l ≤ m + 1 := avoidingSeq_no_long_homogeneous m idx hmax hhom
      have hl_real : (l : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hl_le
      linarith

end Papers.arxiv_2202_14032
