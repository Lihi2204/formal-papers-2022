module

/- Source paper attribution (adapted work):
   Adapted from: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, "Euler numbers and diametral
   paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes", arXiv:2210.13849
   (staged preprint, 2022-10-25), https://arxiv.org/abs/2210.13849.
   Copyright (c) 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_13849.AlternateLucasCubePairs

/-!
# Enumeration of Diametral Paths in Alternate Lucas Cubes (`arXiv:2210.13849`)

Formalizes Theorem 3 of Eğecioğlu, Saygı, and Saygı (*"Euler
numbers and diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"*,
`arXiv:2210.13849`, Section 5) on the canonical `{x : Fin n → Bool // IsAlternateLucasString x}`
and `altLucasCube n` carriers under standard Lean axioms:

* `Papers.arxiv_2210_13849.shortestPathCount_altLucasCube_pair3` and
  `Papers.arxiv_2210_13849.shortestPathCount_altLucasCube_pair4`: shortest-path counts for
  $(u_3, v_2)$ and $(u_3, v_1)$, both equal to `Nat.eulerZigzag (n - 1)`.
* `Papers.arxiv_2210_13849.shortestPathCount_altLucasCube_pair1` and
  `Papers.arxiv_2210_13849.shortestPathCount_altLucasCube_pair2`: shortest-path counts for
  $(u_1, v_1)$ and $(u_2, v_2)$, both equal to `(n - 1).choose 2 * Nat.eulerZigzag (n - 3)`.
* `Papers.arxiv_2210_13849.altLucasCube_four_witness`: concrete `[Nontrivial]` witness on
  `altLucasCube 4` verifying diameter `3`, `4` diametral pairs, and path counts `2`, `2`, `3`, `3`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph

section DiametralPathCount

private def succAboveSubtypeEquiv {n : ℕ} (a : Fin n) :
    Fin (n - 1) ≃ {i : Fin n // i ≠ a} where
  toFun j := ⟨⟨if j.val < a.val then j.val else j.val + 1, by
      have := j.isLt; have := a.isLt; split_ifs <;> omega⟩,
    fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; split_ifs at hv <;> omega⟩
  invFun i := ⟨if i.1.val < a.val then i.1.val else i.1.val - 1, by
    have := i.1.isLt; have hne : i.1.val ≠ a.val := fun h ↦ i.2 (Fin.ext h)
    split_ifs <;> omega⟩
  left_inv j := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv i := Subtype.ext (Fin.ext (by
    dsimp only; have hne : i.1.val ≠ a.val := fun h ↦ i.2 (Fin.ext h); split_ifs <;> omega))

private def diffCoordEquiv {n : ℕ} {u v : Fin n → Bool} (a : Fin n)
    (ha_eq : u a = v a) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i) :
    Fin (n - 1) ≃ {i : Fin n // u i ≠ v i} :=
  (succAboveSubtypeEquiv a).trans (Equiv.subtypeEquivRight fun i ↦
    ⟨ha_ne i, fun hne heq ↦ hne (heq ▸ ha_eq)⟩)

private lemma diffCoord_lt_eq_mk {n : ℕ} {u v : Fin n → Bool} {a : Fin n}
    (ha_eq : u a = v a) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i) {j : ℕ}
    (hj1 : j < n - 1) (hj2 : j < a.val) (hne : (⟨j, by omega⟩ : Fin n) ≠ a) :
    (⟨⟨j, by omega⟩, ha_ne _ hne⟩ : {i : Fin n // u i ≠ v i}) =
      diffCoordEquiv a ha_eq ha_ne ⟨j, hj1⟩ :=
  Subtype.ext (Fin.ext (by dsimp only [diffCoordEquiv, succAboveSubtypeEquiv]; simp [hj2]))

private lemma diffCoord_le_eq_mk {n : ℕ} {u v : Fin n → Bool} {a : Fin n}
    (ha_eq : u a = v a) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i) {j : ℕ}
    (hj1 : j < n - 1) (hj2 : a.val ≤ j) (hne : (⟨j + 1, by omega⟩ : Fin n) ≠ a) :
    (⟨⟨j + 1, by omega⟩, ha_ne _ hne⟩ : {i : Fin n // u i ≠ v i}) =
      diffCoordEquiv a ha_eq ha_ne ⟨j, hj1⟩ :=
  Subtype.ext (Fin.ext (by
    have hnot : ¬ j < a.val := by omega
    dsimp only [diffCoordEquiv, succAboveSubtypeEquiv]; simp [hnot]))

private lemma forall_not_geodesicStepVec_both_true_of_pair {n : ℕ} {u v : Fin n → Bool}
    (σ : {i : Fin n // u i ≠ v i} ≃ Fin (hammingDist u v)) {a p q : Fin n}
    (ha_u : u a = false) (ha_v : v a = false) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i)
    (hupq : ¬ (u p = true ∧ u q = true)) (hvpq : ¬ (v p = true ∧ v q = true)) :
    (∀ t ≤ hammingDist u v,
        ¬ (geodesicStepVec u v σ t p = true ∧ geodesicStepVec u v σ t q = true)) ↔
      ∀ (hp : p ≠ a) (hq : q ≠ a),
        if u p = false then σ ⟨q, ha_ne q hq⟩ < σ ⟨p, ha_ne p hp⟩
        else σ ⟨p, ha_ne p hp⟩ < σ ⟨q, ha_ne q hq⟩ := by
  by_cases hp : p = a
  · subst hp
    have hstep : ∀ t, geodesicStepVec u v σ t p = false := fun t ↦ by
      simp [geodesicStepVec_def, ha_u, ha_v]
    simp [hstep]
  · by_cases hq : q = a
    · subst hq
      have hstep : ∀ t, geodesicStepVec u v σ t q = false := fun t ↦ by
        simp [geodesicStepVec_def, ha_u, ha_v]
      simp [hstep]
    · have hp_ne : u p ≠ v p := ha_ne p hp
      have hq_ne : u q ≠ v q := ha_ne q hq
      simp only [hp, ne_eq, not_false_eq_true, hq, forall_true_left]
      cases hup : u p
      · have huq : u q = true := by
          by_contra hnot
          have hq0 : u q = false := by cases h : u q <;> simp_all
          have hvp1 : v p = true := by cases h : v p <;> simp_all
          have hvq1 : v q = true := by cases h : v q <;> simp_all
          exact hvpq ⟨hvp1, hvq1⟩
        simp only [↓reduceIte]
        exact forall_not_geodesicStepVec_both_true_iff σ hp_ne hq_ne hup huq
      · have huq : u q = false := by
          cases h : u q
          · rfl
          · exact False.elim (hupq ⟨hup, h⟩)
        simp only [Bool.true_eq_false, ↓reduceIte]
        rw [← forall_not_geodesicStepVec_both_true_iff σ hq_ne hp_ne huq hup]
        simp only [and_comm]

private lemma forall_geodesicStepVec_mem_isAltLucas_iff {n : ℕ} (hn : 3 ≤ n)
    {u v : {x : Fin n → Bool // IsAlternateLucasString x}}
    (σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1))
    {a : Fin n} (ha_u : u.1 a = false) (ha_v : v.1 a = false)
    (ha_ne : ∀ i : Fin n, i ≠ a → u.1 i ≠ v.1 i) :
    (∀ t ≤ hammingDist u.1 v.1,
        geodesicStepVec u.1 v.1 σ t ∈ {x : Fin n → Bool | IsAlternateLucasString x}) ↔
      (∀ i : ℕ, (hi : i + 1 < n) →
        (hi1 : (⟨i, by omega⟩ : Fin n) ≠ a) → (hi2 : (⟨i + 1, hi⟩ : Fin n) ≠ a) →
          if u.1 ⟨i, by omega⟩ = false then
            σ ⟨⟨i + 1, hi⟩, ha_ne _ hi2⟩ < σ ⟨⟨i, by omega⟩, ha_ne _ hi1⟩
          else
            σ ⟨⟨i, by omega⟩, ha_ne _ hi1⟩ < σ ⟨⟨i + 1, hi⟩, ha_ne _ hi2⟩) ∧
      (∀ (h3 : (⟨n - 3, by omega⟩ : Fin n) ≠ a) (h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ a),
        if u.1 ⟨n - 3, by omega⟩ = false then
          σ ⟨⟨n - 1, by omega⟩, ha_ne _ h1⟩ < σ ⟨⟨n - 3, by omega⟩, ha_ne _ h3⟩
        else
          σ ⟨⟨n - 3, by omega⟩, ha_ne _ h3⟩ < σ ⟨⟨n - 1, by omega⟩, ha_ne _ h1⟩) := by
  have hswap :
      (∀ t ≤ hammingDist u.1 v.1,
          geodesicStepVec u.1 v.1 σ t ∈ {x : Fin n → Bool | IsAlternateLucasString x}) ↔
        (∀ i : ℕ, (hi : i + 1 < n) → ∀ t ≤ hammingDist u.1 v.1,
          ¬ (geodesicStepVec u.1 v.1 σ t ⟨i, by omega⟩ = true ∧
            geodesicStepVec u.1 v.1 σ t ⟨i + 1, hi⟩ = true)) ∧
        (∀ t ≤ hammingDist u.1 v.1,
          ¬ (geodesicStepVec u.1 v.1 σ t ⟨n - 3, by omega⟩ = true ∧
            geodesicStepVec u.1 v.1 σ t ⟨n - 1, by omega⟩ = true)) := by
    simp only [Set.mem_ofPred_eq, isAlternateLucasString_iff, isFibonacciString_iff_nat]
    exact ⟨fun h ↦ ⟨fun i hi t ht ↦ (h t ht).1 i hi, fun t ht ↦ (h t ht).2 hn⟩,
      fun ⟨hf, ha⟩ t ht ↦ ⟨fun i hi ↦ hf i hi t ht, fun _ ↦ ha t ht⟩⟩
  rw [hswap]
  refine and_congr (forall₂_congr fun i hi ↦
    forall_not_geodesicStepVec_both_true_of_pair σ ha_u ha_v ha_ne
      (isFibonacciString_iff_nat.mp u.2.1 i hi) (isFibonacciString_iff_nat.mp v.2.1 i hi))
    (forall_not_geodesicStepVec_both_true_of_pair σ ha_u ha_v ha_ne (u.2.2 hn) (v.2.2 hn))

private def geodesicPermEquiv {n : ℕ} {u v : Fin n → Bool} (a : Fin n)
    (ha_eq : u a = v a) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i) (hd : hammingDist u v = n - 1) :
    ({i : Fin n // u i ≠ v i} ≃ Fin (hammingDist u v)) ≃ Equiv.Perm (Fin (n - 1)) :=
  Equiv.equivCongr (diffCoordEquiv a ha_eq ha_ne).symm (finCongr hd)

private lemma geodesicPermEquiv_lt_iff {n : ℕ} {u v : Fin n → Bool} {a : Fin n}
    (ha_eq : u a = v a) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i) (hd : hammingDist u v = n - 1)
    (σ : {i : Fin n // u i ≠ v i} ≃ Fin (hammingDist u v)) (j₁ j₂ : Fin (n - 1)) :
    geodesicPermEquiv a ha_eq ha_ne hd σ j₁ < geodesicPermEquiv a ha_eq ha_ne hd σ j₂ ↔
      σ (diffCoordEquiv a ha_eq ha_ne j₁) < σ (diffCoordEquiv a ha_eq ha_ne j₂) := by
  change (finCongr hd (σ (diffCoordEquiv a ha_eq ha_ne j₁))) <
    (finCongr hd (σ (diffCoordEquiv a ha_eq ha_ne j₂))) ↔ _
  rw [Fin.lt_def, Fin.lt_def]; simp only [finCongr_apply, Fin.val_cast]

private def targetPerms (m s : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  if s = 0 then Equiv.Perm.upDownPerms m else Equiv.Perm.downUpPerms m

private lemma card_targetPerms (m s : ℕ) : (targetPerms m s).card = Nat.eulerZigzag m := by
  unfold targetPerms
  split_ifs
  · exact card_upDownPerms_eq_eulerZigzag m
  · exact card_downUpPerms_eq_eulerZigzag m

private lemma mem_targetPerms_iff {m s : ℕ} (π : Equiv.Perm (Fin m)) :
    π ∈ targetPerms m s ↔
      ∀ j : ℕ, (hj : j + 1 < m) →
        if (if s = 0 then Even j else ¬ Even j) then π ⟨j, by omega⟩ < π ⟨j + 1, hj⟩
        else π ⟨j + 1, hj⟩ < π ⟨j, by omega⟩ := by
  unfold targetPerms
  split_ifs with hs
  · rw [Equiv.Perm.mem_upDownPerms_iff, Equiv.Perm.isUpDown_iff]
  · rw [Equiv.Perm.mem_downUpPerms_iff, Equiv.Perm.isDownUp_iff]
    refine forall₂_congr fun j hj ↦ ?_
    by_cases hev : Even j <;> simp [hev]

private lemma card_filter_blockStandardize_two_of_eq {m k l : ℕ} (hm : m = k + l)
    (S : Finset (Equiv.Perm (Fin k))) (T : Finset (Equiv.Perm (Fin l))) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
        σ.blockStandardize 0 k (by omega) ∈ S ∧
          σ.blockStandardize k l (by omega) ∈ T).card =
      m.choose k * S.card * T.card := by
  subst hm; exact Equiv.Perm.card_filter_blockStandardize_two S T

private lemma step_lt_iff_perm_lt {n : ℕ} {u v : Fin n → Bool} {a : Fin n}
    (ha_eq : u a = v a) (ha_ne : ∀ i : Fin n, i ≠ a → u i ≠ v i) (hd : hammingDist u v = n - 1)
    (σ : {i : Fin n // u i ≠ v i} ≃ Fin (hammingDist u v)) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hj₁ : j₁ < n - 1) (hj₂ : j₂ < n - 1)
    (hne₁ : (⟨i₁, hi₁⟩ : Fin n) ≠ a) (hne₂ : (⟨i₂, hi₂⟩ : Fin n) ≠ a)
    (hc₁ : (⟨⟨i₁, hi₁⟩, ha_ne _ hne₁⟩ : {i : Fin n // u i ≠ v i}) =
      diffCoordEquiv a ha_eq ha_ne ⟨j₁, hj₁⟩)
    (hc₂ : (⟨⟨i₂, hi₂⟩, ha_ne _ hne₂⟩ : {i : Fin n // u i ≠ v i}) =
      diffCoordEquiv a ha_eq ha_ne ⟨j₂, hj₂⟩) (s : ℕ) (b : Bool)
    (hb : b = if s = 0 then decide (Even j₁) else !decide (Even j₁)) :
    (if b = false then σ ⟨⟨i₂, hi₂⟩, ha_ne _ hne₂⟩ < σ ⟨⟨i₁, hi₁⟩, ha_ne _ hne₁⟩
      else σ ⟨⟨i₁, hi₁⟩, ha_ne _ hne₁⟩ < σ ⟨⟨i₂, hi₂⟩, ha_ne _ hne₂⟩) ↔
      (if (if s = 0 then Even j₁ else ¬ Even j₁) then
        geodesicPermEquiv a ha_eq ha_ne hd σ ⟨j₁, hj₁⟩ <
          geodesicPermEquiv a ha_eq ha_ne hd σ ⟨j₂, hj₂⟩
      else
        geodesicPermEquiv a ha_eq ha_ne hd σ ⟨j₂, hj₂⟩ <
          geodesicPermEquiv a ha_eq ha_ne hd σ ⟨j₁, hj₁⟩) := by
  rw [geodesicPermEquiv_lt_iff ha_eq ha_ne hd, geodesicPermEquiv_lt_iff ha_eq ha_ne hd,
    ← hc₁, ← hc₂, hb]
  by_cases hs0 : s = 0 <;> by_cases hev : Even j₁ <;> simp [hs0, hev]

private lemma shortestPathCount_altLucasCube_eq_card_perm {n : ℕ}
    {u v : {x : Fin n → Bool // IsAlternateLucasString x}} (a : Fin n)
    (ha_u : u.1 a = false) (ha_v : v.1 a = false)
    (ha_ne : ∀ i : Fin n, i ≠ a → u.1 i ≠ v.1 i)
    (hd : hammingDist u.1 v.1 = n - 1)
    (P : Equiv.Perm (Fin (n - 1)) → Prop)
    (hiff : ∀ σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1),
      (∀ t ≤ hammingDist u.1 v.1,
          geodesicStepVec u.1 v.1 σ t ∈ {x : Fin n → Bool | IsAlternateLucasString x}) ↔
        P (geodesicPermEquiv a (ha_u.trans ha_v.symm) ha_ne hd σ)) :
    shortestPathCount (altLucasCube n) u v = Nat.card {π : Equiv.Perm (Fin (n - 1)) // P π} := by
  rw [altLucasCube_def,
    shortestPathCount_induce_hypercubeGraph_eq_card
      (isDownwardClosedBoolSet_isAlternateLucasString n)]
  exact Nat.card_congr
    (Equiv.subtypeEquiv (geodesicPermEquiv a (ha_u.trans ha_v.symm) ha_ne hd) hiff)

/-- Third diametral pair shortest-path count: for `n = 2 * k + 3 + s ≥ 4` (`s ∈ {0, 1}`),
`shortestPathCount (altLucasCube n) (altLucasU3 k s) (altLucasV2 k s hs)` equals
`Nat.eulerZigzag (n - 1)`. -/
theorem shortestPathCount_altLucasCube_pair3 (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) :
    shortestPathCount (altLucasCube (2 * k + 3 + s)) (altLucasU3 k s) (altLucasV2 k s hs) =
      Nat.eulerZigzag (2 * k + 3 + s - 1) := by
  obtain ⟨_, ha_ne_w⟩ := altLucasWord_complement_away_from k s
    ![true, false, false] ![false, false, true] (j₀ := 1) rfl fun j hj ↦ by
      fin_cases j <;> simp_all
  let a : Fin (2 * k + 3 + s) := ⟨s + 2 * k + (1 : Fin 3).val, by omega⟩
  have ha_u : (altLucasU3 k s).1 a = false := by
    rw [altLucasU3_val, show a = ⟨s + 2 * k + 1, by omega⟩ from rfl, altLucasWord_suffix_one]; rfl
  have ha_v : (altLucasV2 k s hs).1 a = false := by
    rw [altLucasV2_val, show a = ⟨s + 2 * k + 1, by omega⟩ from rfl, altLucasWord_suffix_one]; rfl
  have ha_ne : ∀ i : Fin (2 * k + 3 + s), i ≠ a →
      (altLucasU3 k s).1 i ≠ (altLucasV2 k s hs).1 i := fun i hi ↦ by
    rw [altLucasU3_val, altLucasV2_val]; exact ha_ne_w i hi
  have hd : hammingDist (altLucasU3 k s).1 (altLucasV2 k s hs).1 = 2 * k + 3 + s - 1 := by
    rw [hammingDist_altLucasU3_V2]; omega
  rw [shortestPathCount_altLucasCube_eq_card_perm a ha_u ha_v ha_ne hd
      (fun π ↦ π ∈ targetPerms (2 * k + 3 + s - 1) s)]
  · simp [card_targetPerms]
  · intro σ
    rw [forall_geodesicStepVec_mem_isAltLucas_iff (by omega) σ ha_u ha_v ha_ne,
      mem_targetPerms_iff]
    have h3u : (altLucasU3 k s).1 ⟨2 * k + 3 + s - 3, by omega⟩ = true := by
      rw [altLucasU3_val, show (⟨2 * k + 3 + s - 3, by omega⟩ : Fin (2 * k + 3 + s)) =
          ⟨s + 2 * k, by omega⟩ from Fin.ext (by dsimp only; omega), altLucasWord_suffix_zero]; rfl
    have hcond : (if s = 0 then Even (s + 2 * k) else ¬ Even (s + 2 * k)) := by
      rcases hs with rfl | rfl <;> simp
    have hc1 := diffCoord_lt_eq_mk (ha_u.trans ha_v.symm) ha_ne (j := s + 2 * k)
      (by omega) (by dsimp only [a]; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
    have hc2 := diffCoord_le_eq_mk (ha_u.trans ha_v.symm) ha_ne (j := s + 2 * k + 1)
      (by omega) (by dsimp only [a]; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
    have hfin3 : (⟨s + 2 * k, by omega⟩ : Fin (2 * k + 3 + s)) =
        ⟨2 * k + 3 + s - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hfin1 : (⟨s + 2 * k + 1 + 1, by omega⟩ : Fin (2 * k + 3 + s)) =
        ⟨2 * k + 3 + s - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    constructor
    · rintro ⟨hf, hal⟩ j hj
      by_cases hjlt : j + 1 < s + 2 * k + 1
      · have hne1 : (⟨j, by omega⟩ : Fin (2 * k + 3 + s)) ≠ a :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega
        have hne2 : (⟨j + 1, by omega⟩ : Fin (2 * k + 3 + s)) ≠ a :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega
        exact (step_lt_iff_perm_lt (ha_u.trans ha_v.symm) ha_ne hd σ (by omega) (by omega)
          (by omega) hj hne1 hne2
          (diffCoord_lt_eq_mk _ ha_ne (by omega) (by dsimp only [a]; omega) hne1)
          (diffCoord_lt_eq_mk _ ha_ne hj (by dsimp only [a]; omega) hne2)
          s _ (altLucasU3_eq_decide k s hs (by omega))).mp (hf j (by omega) hne1 hne2)
      · have hj_eq : j = s + 2 * k := by omega
        subst hj_eq
        have hal' := hal (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
        simp only [h3u, Bool.true_eq_false, ↓reduceIte] at hal'
        simp only [hcond, ↓reduceIte]
        rw [geodesicPermEquiv_lt_iff (ha_u.trans ha_v.symm) ha_ne hd, ← hc1, ← hc2]
        simpa only [hfin3, hfin1] using hal'
    · intro hperm
      refine ⟨fun i hi hi1 hi2 ↦ ?_, fun _ _ ↦ ?_⟩
      · have hilt : i + 1 < s + 2 * k + 1 := by
          have h1 : i ≠ s + 2 * k + 1 := fun h ↦ hi1 (Fin.ext (by dsimp only [a]; omega))
          have h2 : i + 1 ≠ s + 2 * k + 1 := fun h ↦ hi2 (Fin.ext (by dsimp only [a]; omega))
          omega
        exact (step_lt_iff_perm_lt (ha_u.trans ha_v.symm) ha_ne hd σ (by omega) hi
          (by omega) (by omega) hi1 hi2
          (diffCoord_lt_eq_mk _ ha_ne (by omega) (by dsimp only [a]; omega) hi1)
          (diffCoord_lt_eq_mk _ ha_ne (by omega) (by dsimp only [a]; omega) hi2)
          s _ (altLucasU3_eq_decide k s hs (by omega))).mpr (hperm i (by omega))
      · have hp := hperm (s + 2 * k) (by omega)
        simp only [hcond, ↓reduceIte] at hp
        rw [geodesicPermEquiv_lt_iff (ha_u.trans ha_v.symm) ha_ne hd, ← hc1, ← hc2] at hp
        simp only [h3u, Bool.true_eq_false, ↓reduceIte]
        simpa only [← hfin3, ← hfin1] using hp

/-- Fourth diametral pair shortest-path count: for `n = 2 * k + 3 + s ≥ 4` (`s ∈ {0, 1}`),
`shortestPathCount (altLucasCube n) (altLucasU3 k s) (altLucasV1 k s hs)` equals
`Nat.eulerZigzag (n - 1)`. -/
theorem shortestPathCount_altLucasCube_pair4 (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) :
    shortestPathCount (altLucasCube (2 * k + 3 + s)) (altLucasU3 k s) (altLucasV1 k s hs) =
      Nat.eulerZigzag (2 * k + 3 + s - 1) := by
  obtain ⟨_, ha_ne_w⟩ := altLucasWord_complement_away_from k s
    ![true, false, false] ![false, true, false] (j₀ := 2) rfl fun j hj ↦ by
      fin_cases j <;> simp_all
  let a : Fin (2 * k + 3 + s) := ⟨s + 2 * k + (2 : Fin 3).val, by omega⟩
  have ha_u : (altLucasU3 k s).1 a = false := by
    rw [altLucasU3_val, show a = ⟨s + 2 * k + 2, by omega⟩ from rfl, altLucasWord_suffix_two]; rfl
  have ha_v : (altLucasV1 k s hs).1 a = false := by
    rw [altLucasV1_val, show a = ⟨s + 2 * k + 2, by omega⟩ from rfl, altLucasWord_suffix_two]; rfl
  have ha_ne : ∀ i : Fin (2 * k + 3 + s), i ≠ a →
      (altLucasU3 k s).1 i ≠ (altLucasV1 k s hs).1 i := fun i hi ↦ by
    rw [altLucasU3_val, altLucasV1_val]; exact ha_ne_w i hi
  have hd : hammingDist (altLucasU3 k s).1 (altLucasV1 k s hs).1 = 2 * k + 3 + s - 1 := by
    rw [hammingDist_altLucasU3_V1]; omega
  rw [shortestPathCount_altLucasCube_eq_card_perm a ha_u ha_v ha_ne hd
      (fun π ↦ π ∈ targetPerms (2 * k + 3 + s - 1) s)]
  · simp [card_targetPerms]
  · intro σ
    rw [forall_geodesicStepVec_mem_isAltLucas_iff (by omega) σ ha_u ha_v ha_ne,
      mem_targetPerms_iff]
    constructor
    · rintro ⟨hf, _⟩ j hj
      have hne1 : (⟨j, by omega⟩ : Fin (2 * k + 3 + s)) ≠ a :=
        fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega
      have hne2 : (⟨j + 1, by omega⟩ : Fin (2 * k + 3 + s)) ≠ a :=
        fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega
      exact (step_lt_iff_perm_lt (ha_u.trans ha_v.symm) ha_ne hd σ (by omega) (by omega)
        (by omega) hj hne1 hne2
        (diffCoord_lt_eq_mk _ ha_ne (by omega) (by dsimp only [a]; omega) hne1)
        (diffCoord_lt_eq_mk _ ha_ne hj (by dsimp only [a]; omega) hne2)
        s _ (altLucasU3_eq_decide k s hs (by omega))).mp (hf j (by omega) hne1 hne2)
    · intro hperm
      refine ⟨fun i hi hi1 hi2 ↦ ?_, fun _ h1' ↦ ?_⟩
      · have hilt : i + 1 < 2 * k + 3 + s - 1 := by
          have h2 : i + 1 ≠ s + 2 * k + 2 := fun h ↦ hi2 (Fin.ext (by dsimp only [a]; omega))
          omega
        exact (step_lt_iff_perm_lt (ha_u.trans ha_v.symm) ha_ne hd σ (by omega) hi
          (by omega) hilt hi1 hi2
          (diffCoord_lt_eq_mk _ ha_ne (by omega) (by dsimp only [a]; omega) hi1)
          (diffCoord_lt_eq_mk _ ha_ne hilt (by dsimp only [a]; omega) hi2)
          s _ (altLucasU3_eq_decide k s hs (by omega))).mpr (hperm i hilt)
      · exact False.elim (h1' (Fin.ext (by dsimp only [a]; omega)))

private lemma shortestPathCount_pair_one_two_aux (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) {w₁ w₂ : Fin 3 → Bool}
    {hu : IsAlternateLucasString (altLucasWord k s false true w₁)}
    {hv : IsAlternateLucasString (altLucasWord k s true false w₂)}
    (hw0_u : w₁ 0 = false) (hw0_v : w₂ 0 = false) (hw1_ne : w₁ 1 ≠ w₂ 1) (hw2_ne : w₁ 2 ≠ w₂ 2)
    (T : Finset (Equiv.Perm (Fin 2))) (hT_card : T.card = 1)
    (hT_iff : ∀ ρ : Equiv.Perm (Fin 2), ρ ∈ T ↔
      if w₁ 1 = false then ρ 1 < ρ 0 else ρ 0 < ρ 1) :
    let u : {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
      ⟨altLucasWord k s false true w₁, hu⟩
    let v : {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
      ⟨altLucasWord k s true false w₂, hv⟩
    shortestPathCount (altLucasCube (2 * k + 3 + s)) u v =
      (2 * k + 3 + s - 1).choose 2 * Nat.eulerZigzag (2 * k + 3 + s - 3) := by
  intro u v
  let n := 2 * k + 3 + s; let m := n - 1; let kBlk := n - 3
  have hm_eq : m = kBlk + 2 := by dsimp [m, kBlk, n]; omega
  obtain ⟨_, ha_ne_w⟩ := altLucasWord_complement_away_from k s w₁ w₂ (j₀ := 0)
    (hw0_u.trans hw0_v.symm) fun j hj ↦ by
      fin_cases j
      · exact False.elim (hj rfl)
      · cases hw11 : w₁ 1 <;> cases hw21 : w₂ 1 <;> simp_all
      · cases hw12 : w₁ 2 <;> cases hw22 : w₂ 2 <;> simp_all
  let a : Fin n := ⟨s + 2 * k + (0 : Fin 3).val, by dsimp [n]; omega⟩
  have ha_u : u.1 a = false := by
    change altLucasWord k s false true w₁ ⟨s + 2 * k + 0, _⟩ = false
    rw [show (⟨s + 2 * k + 0, by dsimp [n]; omega⟩ : Fin n) = ⟨s + 2 * k, by dsimp [n]; omega⟩
      from Fin.ext (by dsimp only; omega), altLucasWord_suffix_zero, hw0_u]
  have ha_v : v.1 a = false := by
    change altLucasWord k s true false w₂ ⟨s + 2 * k + 0, _⟩ = false
    rw [show (⟨s + 2 * k + 0, by dsimp [n]; omega⟩ : Fin n) = ⟨s + 2 * k, by dsimp [n]; omega⟩
      from Fin.ext (by dsimp only; omega), altLucasWord_suffix_zero, hw0_v]
  have ha_ne : ∀ i : Fin n, i ≠ a → u.1 i ≠ v.1 i := fun i hi ↦ ha_ne_w i hi
  have hd : hammingDist u.1 v.1 = m := by
    change hammingDist (altLucasWord k s false true w₁) (altLucasWord k s true false w₂) = m
    rw [hammingDist_altLucasWord]
    have hdw : hammingDist w₁ w₂ = 2 := by
      have hf : (Finset.univ.filter fun j : Fin 3 ↦ w₁ j ≠ w₂ j) = {1, 2} := by
        ext j; fin_cases j <;> simp [hw0_u.trans hw0_v.symm, hw1_ne, hw2_ne]
      rw [hammingDist, hf, Finset.card_pair (by decide)]
    dsimp [m, n]; omega
  rw [shortestPathCount_altLucasCube_eq_card_perm a ha_u ha_v ha_ne hd (fun π ↦
      π.blockStandardize 0 kBlk (by dsimp [m, kBlk, n]; omega) ∈ targetPerms kBlk s ∧
        π.blockStandardize kBlk 2 (by dsimp [m, kBlk, n]; omega) ∈ T)]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_blockStandardize_two_of_eq hm_eq (targetPerms kBlk s) T,
      card_targetPerms, hT_card, mul_one]
    have hch : m.choose kBlk = m.choose 2 := by
      have := Nat.choose_symm (by dsimp [m, n]; omega : 2 ≤ m)
      rwa [show m - 2 = kBlk by dsimp [m, kBlk, n]; omega] at this
    rw [hch]
  · intro σ
    rw [forall_geodesicStepVec_mem_isAltLucas_iff (by dsimp [n]; omega) σ ha_u ha_v ha_ne,
      mem_targetPerms_iff]
    simp only [Equiv.Perm.blockStandardize_lt_iff, Nat.zero_add, hT_iff, Fin.val_zero, Fin.val_one]
    rw [show (⟨kBlk + 0, by dsimp [m, kBlk, n]; omega⟩ : Fin m) =
        ⟨s + 2 * k, by dsimp [m, n]; omega⟩ from Fin.ext (by dsimp only [kBlk, n]; omega),
      show (⟨kBlk + 1, by dsimp [m, kBlk, n]; omega⟩ : Fin m) =
        ⟨s + 2 * k + 1, by dsimp [m, n]; omega⟩ from Fin.ext (by dsimp only [kBlk, n]; omega)]
    have hsuff1 : u.1 ⟨s + 2 * k + 1, by omega⟩ = w₁ 1 :=
      altLucasWord_suffix_one k s false true w₁
    have hc1 := diffCoord_le_eq_mk (ha_u.trans ha_v.symm) ha_ne (j := s + 2 * k)
      (by dsimp [m, n]; omega) (by dsimp only [a]; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
    have hc2 := diffCoord_le_eq_mk (ha_u.trans ha_v.symm) ha_ne (j := s + 2 * k + 1)
      (by dsimp [m, n]; omega) (by dsimp only [a]; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
    constructor
    · rintro ⟨hf, _⟩
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hne1 : (⟨j, by dsimp [n]; omega⟩ : Fin n) ≠ a :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only [a, kBlk, n] at this; omega
        have hne2 : (⟨j + 1, by dsimp [n]; omega⟩ : Fin n) ≠ a :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only [a, kBlk, n] at this; omega
        have hfi := hf j (by dsimp [n]; omega) hne1 hne2
        exact (step_lt_iff_perm_lt (ha_u.trans ha_v.symm) ha_ne hd σ
          (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [m, kBlk, n]; omega)
          (by dsimp [m, kBlk, n]; omega) hne1 hne2
          (diffCoord_lt_eq_mk _ ha_ne (by dsimp [m, kBlk, n]; omega)
            (by dsimp only [a, kBlk, n] at hj ⊢; omega) hne1)
          (diffCoord_lt_eq_mk _ ha_ne (by dsimp [m, kBlk, n]; omega)
            (by dsimp only [a, kBlk, n] at hj ⊢; omega) hne2)
          s _ (altLucasWord_zeroStart_eq_decide k s hs w₁
            (by dsimp [kBlk, n] at hj; omega))).mp hfi
      · have hfi := hf (s + 2 * k + 1) (by dsimp [n]; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega)
        rw [hsuff1] at hfi
        rwa [geodesicPermEquiv_lt_iff (ha_u.trans ha_v.symm) ha_ne hd,
          geodesicPermEquiv_lt_iff (ha_u.trans ha_v.symm) ha_ne hd, ← hc1, ← hc2]
    · rintro ⟨hp, hsuf⟩
      refine ⟨fun i hi hi1 hi2 ↦ ?_, fun h3' _ ↦ ?_⟩
      · have hi_cases : i + 1 < s + 2 * k ∨ i = s + 2 * k + 1 := by
          have h1 : i ≠ s + 2 * k := fun h ↦ hi1 (Fin.ext (by dsimp only [a]; omega))
          have h2 : i + 1 ≠ s + 2 * k := fun h ↦ hi2 (Fin.ext (by dsimp only [a]; omega))
          dsimp [n] at hi; omega
        rcases hi_cases with hilt | rfl
        · exact (step_lt_iff_perm_lt (ha_u.trans ha_v.symm) ha_ne hd σ (by omega) hi
            (by dsimp [m, kBlk, n]; omega) (by dsimp [m, kBlk, n]; omega) hi1 hi2
            (diffCoord_lt_eq_mk _ ha_ne (by dsimp [m, kBlk, n]; omega)
              (by dsimp only [a]; omega) hi1)
            (diffCoord_lt_eq_mk _ ha_ne (by dsimp [m, kBlk, n]; omega)
              (by dsimp only [a]; omega) hi2)
            s _ (altLucasWord_zeroStart_eq_decide k s hs w₁ (by omega))).mpr
            (hp i (by dsimp [kBlk, n]; omega))
        · rw [hsuff1]
          rwa [geodesicPermEquiv_lt_iff (ha_u.trans ha_v.symm) ha_ne hd,
            geodesicPermEquiv_lt_iff (ha_u.trans ha_v.symm) ha_ne hd, ← hc1, ← hc2] at hsuf
      · exact False.elim (h3' (Fin.ext (by dsimp only [a, n]; omega)))

/-- First diametral pair shortest-path count: for `n = 2 * k + 3 + s ≥ 4` (`s ∈ {0, 1}`),
`shortestPathCount (altLucasCube n) (altLucasU1 k s) (altLucasV1 k s hs)` equals
`(n - 1).choose 2 * Nat.eulerZigzag (n - 3)`. -/
theorem shortestPathCount_altLucasCube_pair1 (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) :
    shortestPathCount (altLucasCube (2 * k + 3 + s)) (altLucasU1 k s) (altLucasV1 k s hs) =
      (2 * k + 3 + s - 1).choose 2 * Nat.eulerZigzag (2 * k + 3 + s - 3) :=
  shortestPathCount_pair_one_two_aux k s hs hn rfl rfl (by decide) (by decide)
    (Equiv.Perm.downUpPerms 2)
    (by rw [card_downUpPerms_eq_eulerZigzag, Nat.eulerZigzag_two]) fun ρ ↦ by
      rw [Equiv.Perm.mem_downUpPerms_iff, Equiv.Perm.isDownUp_iff]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
      refine ⟨fun h ↦ h 0 (by omega), fun h j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact h

/-- Second diametral pair shortest-path count: for `n = 2 * k + 3 + s ≥ 4` (`s ∈ {0, 1}`),
`shortestPathCount (altLucasCube n) (altLucasU2 k s) (altLucasV2 k s hs)` equals
`(n - 1).choose 2 * Nat.eulerZigzag (n - 3)`. -/
theorem shortestPathCount_altLucasCube_pair2 (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) :
    shortestPathCount (altLucasCube (2 * k + 3 + s)) (altLucasU2 k s) (altLucasV2 k s hs) =
      (2 * k + 3 + s - 1).choose 2 * Nat.eulerZigzag (2 * k + 3 + s - 3) :=
  shortestPathCount_pair_one_two_aux k s hs hn rfl rfl (by decide) (by decide)
    (Equiv.Perm.upDownPerms 2)
    (by rw [card_upDownPerms_eq_eulerZigzag, Nat.eulerZigzag_two]) fun ρ ↦ by
      rw [Equiv.Perm.mem_upDownPerms_iff, Equiv.Perm.isUpDown_iff]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun h ↦ h 0 (by omega), fun h j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact h

end DiametralPathCount

section Witnesses

/-- Concrete `n = 4` witness on `altLucasCube 4` (`k = 0, s = 1`): the vertex subtype is
nontrivial, `(altLucasCube 4).diam = 3`, `(diametralPairs (altLucasCube 4)).ncard = 4`, and the
shortest-path counts on the four diametral pairs are `2`, `2`, `3`, and `3`. -/
theorem altLucasCube_four_witness :
    let hs : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1 := Or.inr rfl
    Nontrivial {x : Fin 4 → Bool // IsAlternateLucasString x} ∧
      (altLucasCube 4).diam = 3 ∧
      (diametralPairs (altLucasCube 4)).ncard = 4 ∧
      shortestPathCount (altLucasCube 4) (altLucasU3 0 1) (altLucasV2 0 1 hs) = 2 ∧
      shortestPathCount (altLucasCube 4) (altLucasU3 0 1) (altLucasV1 0 1 hs) = 2 ∧
      shortestPathCount (altLucasCube 4) (altLucasU1 0 1) (altLucasV1 0 1 hs) = 3 ∧
      shortestPathCount (altLucasCube 4) (altLucasU2 0 1) (altLucasV2 0 1 hs) = 3 := by
  intro hs
  have hne : altLucasU1 0 1 ≠ altLucasV1 0 1 hs :=
    (altLucasEndpoints_distinct 0 1 hs (by decide)).2.2.2.2.1
  refine ⟨⟨⟨altLucasU1 0 1, altLucasV1 0 1 hs, hne⟩⟩,
    diam_altLucasCube (by decide), ncard_diametralPairs_altLucasCube (by decide),
    ?_, ?_, ?_, ?_⟩
  · simpa [Nat.eulerZigzag_three] using
      shortestPathCount_altLucasCube_pair3 0 1 hs (by decide)
  · simpa [Nat.eulerZigzag_three] using
      shortestPathCount_altLucasCube_pair4 0 1 hs (by decide)
  · simpa [Nat.eulerZigzag_one] using
      shortestPathCount_altLucasCube_pair1 0 1 hs (by decide)
  · simpa [Nat.eulerZigzag_one] using
      shortestPathCount_altLucasCube_pair2 0 1 hs (by decide)

end Witnesses

end Papers.arxiv_2210_13849
