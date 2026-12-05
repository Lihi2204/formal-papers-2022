module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07232.FirstLabels

/-!
# Pair Labels and Crossing/Nesting Statistics for the Second Bijection

This module formalizes Subsection 7.0, Subsection 7.2 (Step 2, Lemmas 7.1--7.5), and Lemma 7.6 of
Subsection 7.4 of Deb and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms:
* **Label carriers (§7.0)**: `SecondRiseLabel`, `SecondFallLabel`, `SecondStepBound`,
  `mkSecondStepLabel`, and `secondStepLabelVal`.
* **Step 2 (§7.2, Lemmas 7.1--7.5)**: `secondLabel1`, `secondLabel2`, `secondLabel`, bridges to
  `firstLabel` and `altLabel`, bipartite-digraph free-vertex rank identities, Lemmas 7.1--7.5, and
  `dpermToSecondLabeled`.
* **Step 4 crossing/nesting translation (§7.4, Lemma 7.6)**: `even_secondLabel_stats` and
  `odd_secondLabel_stats`.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv

public section

/-! ### Section 7.0: Pair-label carriers `SecondRiseLabel` and `SecondFallLabel` -/

/-- Rise pair-label family `𝒜_h` for the second T-fraction: `{0} × {0}` when `h` is even, and
`{0} × {0, ..., ⌈h / 2⌉}` when `h` is odd. -/
@[expose] def SecondRiseLabel (h : ℕ) : Type :=
  if Even h then Fin 1 × Fin 1 else Fin 1 × Fin ((h + 1) / 2 + 1)

/-- Fall pair-label family `ℬ_h` for the second T-fraction: `Fin 0` at `h = 0`,
`{0, ..., k} × {0}` at `h = 2k ≥ 2`, and `{0, ..., k}²` at `h = 2k + 1 ≥ 1`. -/
@[expose] def SecondFallLabel : ℕ → Type
  | 0 => Fin 0
  | h + 1 =>
      if Even (h + 1) then Fin ((h + 1) / 2 + 1) × Fin 1
      else Fin ((h + 1) / 2 + 1) × Fin ((h + 1) / 2 + 1)

/-- Equivalence identifying `SecondRiseLabel h` with a uniform product of `Fin` types. -/
def secondRiseEquiv (h : ℕ) :
    SecondRiseLabel h ≃ Fin 1 × Fin (if Even h then 1 else (h + 1) / 2 + 1) := by
  unfold SecondRiseLabel; split_ifs <;> exact Equiv.refl _

/-- Equivalence identifying `SecondFallLabel (m + 1)` with a uniform product of `Fin` types. -/
def secondFallSuccEquiv (m : ℕ) :
    SecondFallLabel (m + 1) ≃
      Fin ((m + 1) / 2 + 1) × Fin (if Even (m + 1) then 1 else (m + 1) / 2 + 1) := by
  simp only [SecondFallLabel]; split_ifs <;> exact Equiv.refl _

instance instFintypeSecondRiseLabel (h : ℕ) : Fintype (SecondRiseLabel h) :=
  Fintype.ofEquiv _ (secondRiseEquiv h).symm

instance instFintypeSecondFallLabel : ∀ h, Fintype (SecondFallLabel h)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | m + 1 => Fintype.ofEquiv _ (secondFallSuccEquiv m).symm

@[simp] theorem card_secondRiseLabel (h : ℕ) :
    Fintype.card (SecondRiseLabel h) = if Even h then 1 else (h + 1) / 2 + 1 := by
  rw [Fintype.card_congr (secondRiseEquiv h)]; simp

@[simp] theorem card_secondFallLabel_succ (m : ℕ) :
    Fintype.card (SecondFallLabel (m + 1)) =
      if Even (m + 1) then (m + 1) / 2 + 1 else ((m + 1) / 2 + 1) * ((m + 1) / 2 + 1) := by
  rw [Fintype.card_congr (secondFallSuccEquiv m)]; split_ifs <;> simp

/-- Unified step-label bound for `p = (ξ', ξ'') : ℕ × ℕ` at starting height `h : ℤ` and step `b`. -/
@[expose] def SecondStepBound (h : ℤ) (b : Bool) (p : ℕ × ℕ) : Prop :=
  (if b then p.1 = 0 else (p.1 : ℤ) ≤ ceilHalf (h - 1)) ∧
    ((p.2 : ℤ) ≤ if Even h then 0 else if b then ceilHalf h else ceilHalf (h - 1))

theorem secondStepBound_iff (h : ℤ) (b : Bool) (p : ℕ × ℕ) :
    SecondStepBound h b p ↔
      (if b then p.1 = 0 else (p.1 : ℤ) ≤ ceilHalf (h - 1)) ∧
        ((p.2 : ℤ) ≤ if Even h then 0 else if b then ceilHalf h else ceilHalf (h - 1)) := by rfl

private def ShiftedSecondBound (b : Bool) (m : ℕ) (p : ℕ × ℕ) : Prop :=
  if b then p.1 < 1 ∧ p.2 < (if m = 0 then 1 else if Even (m - 1) then 1 else m / 2 + 1)
  else
    p.1 < (m - 1) / 2 + 1 ∧
      p.2 < (if m ≤ 1 then 1 else if Even (m - 1) then 1 else (m - 1) / 2 + 1)

private def mkShiftedSecondStepLabel (p : ℕ × ℕ) : ∀ (b : Bool) (m : ℕ),
    ShiftedSecondBound b m p →
    ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel m (if b then .up else .down)
  | true, 0, _ => PUnit.unit
  | true, k + 1, hp => (secondRiseEquiv k).symm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  | false, 0, _ => PUnit.unit
  | false, 1, _ => PUnit.unit
  | false, k + 2, hp => (secondFallSuccEquiv k).symm (⟨p.1, hp.1⟩, ⟨p.2, by
      simpa [ShiftedSecondBound, show ¬ k + 2 ≤ 1 by omega] using hp.2⟩)

private def shiftedSecondStepLabelVal : ∀ (b : Bool) (m : ℕ),
    ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel m (if b then .up else .down) → ℕ × ℕ
  | true, 0, _ => (0, 0)
  | true, k + 1, x => ((secondRiseEquiv k x).1.val, (secondRiseEquiv k x).2.val)
  | false, 0, _ => (0, 0)
  | false, 1, _ => (0, 0)
  | false, k + 2, x => ((secondFallSuccEquiv k x).1.val, (secondFallSuccEquiv k x).2.val)

private theorem shiftedSecond_roundtrip (p : ℕ × ℕ) : ∀ (b : Bool) (m : ℕ)
    (hp : ShiftedSecondBound b m p) (_hne : b = false → m ≠ 0),
    shiftedSecondStepLabelVal b m (mkShiftedSecondStepLabel p b m hp) = p
  | true, 0, hp, _ => by
      simp only [ShiftedSecondBound, ↓reduceIte] at hp
      ext <;> simp [shiftedSecondStepLabelVal] <;> omega
  | true, k + 1, hp, _ => by
      have := hp.1; ext <;> simp [shiftedSecondStepLabelVal, mkShiftedSecondStepLabel]; omega
  | false, 0, _, hne => absurd rfl (hne rfl)
  | false, 1, hp, _ => by
      simp only [ShiftedSecondBound, Bool.false_eq_true, ↓reduceIte, le_refl] at hp
      ext <;> simp [shiftedSecondStepLabelVal] <;> omega
  | false, k + 2, _, _ => by simp [shiftedSecondStepLabelVal, mkShiftedSecondStepLabel]

private theorem shiftedSecondVal_bound : ∀ (b : Bool) (m : ℕ)
    (x : ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel m (if b then .up else .down)),
    ShiftedSecondBound b m (shiftedSecondStepLabelVal b m x)
  | true, 0, _ => by simp [ShiftedSecondBound, shiftedSecondStepLabelVal]
  | true, k + 1, x => ⟨(secondRiseEquiv k x).1.isLt, (secondRiseEquiv k x).2.isLt⟩
  | false, 0, _ => by simp [ShiftedSecondBound, shiftedSecondStepLabelVal]
  | false, 1, _ => by simp [ShiftedSecondBound, shiftedSecondStepLabelVal]
  | false, k + 2, x => ⟨(secondFallSuccEquiv k x).1.isLt, by
      simp only [show ¬ k + 2 ≤ 1 by omega, ↓reduceIte]
      exact (secondFallSuccEquiv k x).2.isLt⟩

private theorem mkShiftedSecond_val : ∀ (b : Bool) (m : ℕ)
    (x : ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel m (if b then .up else .down))
    (hp : ShiftedSecondBound b m (shiftedSecondStepLabelVal b m x)),
    mkShiftedSecondStepLabel (shiftedSecondStepLabelVal b m x) b m hp = x
  | true, 0, x, _ => by cases x; rfl
  | true, k + 1, x, _ =>
      (secondRiseEquiv k).symm_apply_eq.mpr (Prod.ext (Subsingleton.elim _ _) rfl)
  | false, 0, x, _ => by cases x; rfl
  | false, 1, x, _ => by cases x; rfl
  | false, k + 2, x, _ =>
      (secondFallSuccEquiv k).symm_apply_eq.mpr (Prod.ext rfl rfl)

private theorem shiftedSecondBound_iff {h : ℤ} {b : Bool} (hh : -1 ≤ h)
    (hfall : b = false → 0 ≤ h) (p : ℕ × ℕ) :
    ShiftedSecondBound b (h + 1).toNat p ↔ SecondStepBound h b p := by
  let m : ℕ := (h + 1).toNat
  have hm : (m : ℤ) = h + 1 := Int.toNat_of_nonneg (by omega)
  have heq_h : h = (m : ℤ) - 1 := by omega
  change ShiftedSecondBound b m p ↔ SecondStepBound h b p
  rw [heq_h]
  simp only [ShiftedSecondBound, SecondStepBound, ceilHalf_def, Int.even_iff, Nat.even_iff]
  cases b
  · have : 0 ≤ (m : ℤ) - 1 := heq_h ▸ hfall rfl
    simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · simp only [↓reduceIte]; split_ifs <;> omega

/-- Constructor packaging `p = (ξ', ξ'') : ℕ × ℕ` into `AlmostDyckStepLabel`. -/
def mkSecondStepLabel (h : ℤ) (b : Bool) (p : ℕ × ℕ) (hh : -1 ≤ h)
    (hp : SecondStepBound h b p) :
    AlmostDyckStepLabel SecondRiseLabel SecondFallLabel h b :=
  mkShiftedSecondStepLabel p b (h + 1).toNat ((shiftedSecondBound_iff hh (fun hbf ↦ by
    simp only [SecondStepBound, hbf, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hp
    omega) p).mpr hp)

/-- Numerical pair value `(ξ', ξ'') : ℕ × ℕ` of a step label in `AlmostDyckStepLabel`. -/
def secondStepLabelVal {h : ℤ} {b : Bool}
    (x : AlmostDyckStepLabel SecondRiseLabel SecondFallLabel h b) : ℕ × ℕ :=
  shiftedSecondStepLabelVal b (h + 1).toNat x

@[simp] theorem secondStepLabelVal_mkSecondStepLabel (h : ℤ) (b : Bool) (p : ℕ × ℕ) (hh : -1 ≤ h)
    (hp : SecondStepBound h b p) :
    secondStepLabelVal (mkSecondStepLabel h b p hh hp) = p :=
  shiftedSecond_roundtrip p b (h + 1).toNat _ fun hbf hm ↦ by
    have := Int.toNat_eq_zero.mp hm
    simp only [SecondStepBound, hbf, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hp; omega

theorem secondStepLabelVal_bound {h : ℤ} {b : Bool} (hh : -1 ≤ h) (hfall : b = false → 0 ≤ h)
    (x : AlmostDyckStepLabel SecondRiseLabel SecondFallLabel h b) :
    SecondStepBound h b (secondStepLabelVal x) :=
  (shiftedSecondBound_iff hh hfall _).mp (shiftedSecondVal_bound b (h + 1).toNat x)

@[simp] theorem mkSecondStepLabel_secondStepLabelVal {h : ℤ} {b : Bool} (hh : -1 ≤ h)
    (hfall : b = false → 0 ≤ h) (x : AlmostDyckStepLabel SecondRiseLabel SecondFallLabel h b) :
    mkSecondStepLabel h b (secondStepLabelVal x) hh (secondStepLabelVal_bound hh hfall x) = x :=
  mkShiftedSecond_val b (h + 1).toNat x _

theorem secondRiseEquiv_almostDyckRiseCast {h : ℤ} {b : Bool} {m : ℕ}
    (hh : (h + 1).toNat = m + 1) (hb : b = true)
    (x : AlmostDyckStepLabel SecondRiseLabel SecondFallLabel h b) :
    (secondRiseEquiv m (almostDyckRiseCast hh hb x)).1.val = (secondStepLabelVal x).1 ∧
      (secondRiseEquiv m (almostDyckRiseCast hh hb x)).2.val = (secondStepLabelVal x).2 := by
  subst hb
  have aux : ∀ {k : ℕ} (hk : k = m + 1)
      (y : ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel k .up),
      (secondRiseEquiv m (cast (congrArg₂ (ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel)
        hk (rfl : MotzkinStep.up = .up)) y)).1.val =
        (shiftedSecondStepLabelVal true k y).1 ∧
      (secondRiseEquiv m (cast (congrArg₂ (ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel)
        hk (rfl : MotzkinStep.up = .up)) y)).2.val =
        (shiftedSecondStepLabelVal true k y).2 := by
    rintro k rfl y; exact ⟨rfl, rfl⟩
  exact aux hh x

theorem secondFallSuccEquiv_almostDyckFallCast {h : ℤ} {b : Bool} {m : ℕ}
    (hh : (h + 1).toNat = m + 2) (hb : b = false)
    (x : AlmostDyckStepLabel SecondRiseLabel SecondFallLabel h b) :
    (secondFallSuccEquiv m (almostDyckFallCast hh hb x)).1.val = (secondStepLabelVal x).1 ∧
      (secondFallSuccEquiv m (almostDyckFallCast hh hb x)).2.val = (secondStepLabelVal x).2 := by
  subst hb
  have aux : ∀ {k : ℕ} (hk : k = m + 2)
      (y : ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel k .down),
      (secondFallSuccEquiv m (cast (congrArg₂ (ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel)
        hk (rfl : MotzkinStep.down = .down)) y)).1.val =
        (shiftedSecondStepLabelVal false k y).1 ∧
      (secondFallSuccEquiv m (cast (congrArg₂ (ShiftedDyckStepLabel SecondRiseLabel SecondFallLabel)
        hk (rfl : MotzkinStep.down = .down)) y)).2.val =
        (shiftedSecondStepLabelVal false k y).2 := by
    rintro k rfl y; exact ⟨rfl, rfl⟩
  exact aux hh x

/-! ### Section 7.2 Step 2: Pair labels `ξ_i = (ξ'_i, ξ''_i)` and Lemmas 7.1--7.5 -/

/-- First coordinate `ξ'_i` of the second-bijection pair label. -/
def secondLabel1 {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) : ℕ :=
  if IsOddPos (σ.1.symm i) then
    (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1.symm j < σ.1.symm i ∧ i < j).card
  else 0

/-- Second coordinate `ξ''_i` of the second-bijection pair label. -/
def secondLabel2 {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) : ℕ :=
  if IsEvenPos i then (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1 j < σ.1 i ∧ i < j).card else 0

/-- Pair label `ξ_i = (ξ'_i, ξ''_i)` of `σ : DPerm n` at step `i`. -/
def secondLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) : ℕ × ℕ :=
  (secondLabel1 σ i, secondLabel2 σ i)

theorem secondLabel1_def {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    secondLabel1 σ i = if IsOddPos (σ.1.symm i) then
      (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1.symm j < σ.1.symm i ∧ i < j).card else 0 := by
  rfl
theorem secondLabel2_def {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    secondLabel2 σ i = if IsEvenPos i then
      (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1 j < σ.1 i ∧ i < j).card else 0 := by rfl
theorem secondLabel_def {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    secondLabel σ i = (secondLabel1 σ i, secondLabel2 σ i) := by rfl

theorem secondLabel1_eq_if {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    secondLabel1 σ i = if IsOddPos (σ.1.symm i) then altLabel σ i else 0 := by
  rw [secondLabel1_def, altLabel_def]
  by_cases ho : IsOddPos (σ.1.symm i)
  · simp only [ho, (not_isEvenPos_iff_isOddPos _).mpr ho, ↓reduceIte]
  · simp only [ho, ↓reduceIte]

theorem secondLabel1_eq_firstLabel_symm {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) : secondLabel1 σ i = firstLabel σ (σ.1.symm i) := by
  rw [secondLabel1_eq_if, ← altLabel_eq_firstLabel_symm]; simp only [ho, ↓reduceIte]

theorem secondLabel2_eq_if {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    secondLabel2 σ i = if IsEvenPos i then firstLabel σ i else 0 := by
  rw [secondLabel2_def, firstLabel_def]; split_ifs <;> rfl

/-- Free top-row rank identity: when `σ⁻¹(i)` is odd, `ξ'_i` equals the number of vertices in
`freeTopSet σ.1 i.castSucc` strictly smaller than `σ⁻¹(i)`. -/
theorem secondLabel1_eq_card_freeTop_lt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) :
    secondLabel1 σ i = ((freeTopSet σ.1 i.castSucc).filter (· < σ.1.symm i)).card := by
  have hle : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).1 ho
  rw [secondLabel1_def, freeTopSet_def]; simp only [ho, ↓reduceIte, Finset.filter_filter]
  refine Finset.card_bij (fun j _ ↦ σ.1.symm j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ σ.1.symm.injective h) fun k hk ↦ ⟨σ.1 k, ?_, σ.1.symm_apply_apply k⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_le_castSucc_iff, σ.1.apply_symm_apply] at hj ⊢
    exact ⟨⟨lt_of_lt_of_le hj.1 hle, le_of_lt hj.2⟩, hj.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_le_castSucc_iff, σ.1.symm_apply_apply] at hk ⊢
    exact ⟨hk.2, lt_of_le_of_ne hk.1.2 fun h ↦ ne_of_lt hk.2 (σ.1.eq_symm_apply.mpr h.symm)⟩

/-- Free bottom-row rank identity: when `i` is even, `ξ''_i` equals the number of vertices in
`freeBotSet σ.1 i.castSucc` strictly smaller than `σ(i)`. -/
theorem secondLabel2_eq_card_freeBot_lt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (he : IsEvenPos i) :
    secondLabel2 σ i = ((freeBotSet σ.1 i.castSucc).filter (· < σ.1 i)).card := by
  have hle : σ.1 i ≤ i := ((isDPerm_def σ.1).mp σ.2 i).2 he
  rw [secondLabel2_def, freeBotSet_def]; simp only [he, ↓reduceIte, Finset.filter_filter]
  refine Finset.card_bij (fun j _ ↦ σ.1 j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.1.injective h)
    fun k hk ↦ ⟨σ.1.symm k, ?_, σ.1.apply_symm_apply k⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_le_castSucc_iff, σ.1.symm_apply_apply] at hj ⊢
    exact ⟨⟨lt_of_lt_of_le hj.1 hle, le_of_lt hj.2⟩, hj.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_le_castSucc_iff, σ.1.apply_symm_apply] at hk ⊢
    exact ⟨hk.2, lt_of_le_of_ne hk.1.2 fun h ↦ ne_of_lt hk.2 (by simpa using congrArg σ.1 h.symm)⟩

theorem symm_mem_freeTopSet_of_ne {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) (hne : σ.1 i ≠ i) : σ.1.symm i ∈ freeTopSet σ.1 i.castSucc := by
  have hle : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).1 ho
  have hlt : σ.1.symm i < i := lt_of_le_of_ne hle fun h ↦ hne (by simpa using congrArg σ.1 h.symm)
  simp [freeTopSet_def, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff, hlt]

theorem apply_mem_freeBotSet_of_ne {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (he : IsEvenPos i) (hne : σ.1 i ≠ i) : σ.1 i ∈ freeBotSet σ.1 i.castSucc := by
  have hlt : σ.1 i < i := lt_of_le_of_ne (((isDPerm_def σ.1).mp σ.2 i).2 he) hne
  simp [freeBotSet_def, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff, hlt]

theorem secondLabel1_eq_freeTopCount_of_fixedPt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos i) (hfix : σ.1 i = i) : secondLabel1 σ i = freeTopCount σ.1 i.castSucc := by
  have hso : IsOddPos (σ.1.symm i) := (σ.1.symm_apply_eq.mpr hfix.symm).symm ▸ ho
  rw [secondLabel1_eq_card_freeTop_lt σ hso, σ.1.symm_apply_eq.mpr hfix.symm,
    freeTopCount_def, ← freeTopSet_def]
  refine congrArg Finset.card (Finset.filter_eq_self.mpr fun j hj ↦ ?_)
  rw [freeTopSet_def] at hj
  simpa [Fin.castSucc_lt_castSucc_iff] using (Finset.mem_filter.mp hj).2.1

theorem secondLabel2_eq_freeBotCount_of_fixedPt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (he : IsEvenPos i) (hfix : σ.1 i = i) : secondLabel2 σ i = freeBotCount σ.1 i.castSucc := by
  rw [secondLabel2_eq_card_freeBot_lt σ he, hfix, freeBotCount_def, ← freeBotSet_def]
  refine congrArg Finset.card (Finset.filter_eq_self.mpr fun j hj ↦ ?_)
  rw [freeBotSet_def] at hj
  simpa [Fin.castSucc_lt_castSucc_iff] using (Finset.mem_filter.mp hj).2.1

/-- Nesting identity for `secondLabel1` (Lemma 7.1(a)): `psnestAt` on fixed points and `unestAt'`
otherwise. -/
theorem secondLabel1_eq_nesting {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) :
    secondLabel1 σ i = if σ.1 i = i then psnestAt σ.1 i else unestAt' σ.1 i := by
  rw [secondLabel1_eq_if, altLabel_eq_nesting']
  simp only [ho, (not_isEvenPos_iff_isOddPos _).mpr ho, ↓reduceIte]

/-- Nesting identity for `secondLabel2` (Lemma 7.1(b)): `psnestAt` on fixed points and `lnestAt`
otherwise. -/
theorem secondLabel2_eq_nesting {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    secondLabel2 σ i = if σ.1 i = i then psnestAt σ.1 i else lnestAt σ.1 i := by
  rw [secondLabel2_eq_if, firstLabel_eq_nesting]; simp only [he, ↓reduceIte]

/-- Crossing identity for `secondLabel1` when `σ⁻¹(i)` is odd (Lemma 7.3(a)). -/
theorem secondLabel1_crossing {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (secondLabel1 σ i : ℤ) =
      (ucrossAt' σ.1 i : ℤ) + (if IsOddPos i ∧ σ.1 i ≠ i then 1 else 0) ∧
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (secondLabel1 σ i : ℤ) =
      (ucrossAt' σ.1 i : ℤ) + (if IsCycleDoubleRise σ.1 i then 1 else 0) := by
  rw [secondLabel1_eq_if]; simp only [ho, ↓reduceIte]
  exact altLabel_crossing_fall σ ((dpermStep_eq_false_iff σ i).mpr ho)

/-- Crossing identity for `secondLabel2` when `i` is even (Lemma 7.3(b)). -/
theorem secondLabel2_crossing {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    almostDyckHeight (dpermStep σ) i.succ / 2 - (secondLabel2 σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) + (if IsEvenPos (σ.1.symm i) ∧ σ.1 i ≠ i then 1 else 0) ∧
    almostDyckHeight (dpermStep σ) i.succ / 2 - (secondLabel2 σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) + (if IsCycleDoubleFall σ.1 i then 1 else 0) := by
  obtain ⟨k, hk⟩ := (even_almostDyckHeight_succ_iff (dpermStep σ) i).mpr he
  rw [secondLabel2_eq_if]; simp only [he, ↓reduceIte]
  have h1 : almostDyckHeight (dpermStep σ) i.succ / 2 - (firstLabel σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) + if IsEvenPos (σ.1.symm i) ∧ σ.1 i ≠ i then 1 else 0 := by
    cases hs : dpermStep σ i
    · have hc := firstLabel_crossing_fall_even σ hs he
      have hne := (not_isEvenPos_iff_isOddPos _).mpr ((dpermStep_eq_false_iff σ i).mp hs)
      rw [hk] at hc ⊢; rw [ceilHalf_def] at hc; simp only [hne, false_and, ↓reduceIte]; omega
    · have hc := (firstLabel_crossing_rise_even σ hs he).1
      have hse := (dpermStep_eq_true_iff σ i).mp hs
      rw [hk] at hc ⊢; rw [ceilHalf_def] at hc; simp only [hse, true_and]
      split_ifs at hc ⊢ <;> omega
  have hcdf : IsCycleDoubleFall σ.1 i ↔ IsEvenPos (σ.1.symm i) ∧ σ.1 i ≠ i := by
    rw [(dperm_parities_of_cycle_type σ.2 i).2.2.2]
    exact ⟨fun ⟨hne, hse, _⟩ ↦ ⟨hse, hne⟩, fun ⟨hse, hne⟩ ↦ ⟨hne, hse, he⟩⟩
  exact ⟨h1, by simp only [hcdf, h1]⟩

/-- Upper bound for `secondLabel1` when `σ⁻¹(i)` is odd (Lemma 7.2(a)). -/
theorem secondLabel1_le {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (ho : IsOddPos (σ.1.symm i)) :
    (secondLabel1 σ i : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.succ) ∧
      ceilHalf (almostDyckHeight (dpermStep σ) i.succ) =
        ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc - 1) := by
  rw [secondLabel1_eq_if]; simp only [ho, ↓reduceIte]
  exact altLabel_le_fall σ ((dpermStep_eq_false_iff σ i).mpr ho)

/-- Upper bound for `secondLabel2` when `i` is even (Lemma 7.2(b)). -/
theorem secondLabel2_le {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    (secondLabel2 σ i : ℤ) ≤ almostDyckHeight (dpermStep σ) i.succ / 2 ∧
      almostDyckHeight (dpermStep σ) i.succ / 2 =
        if dpermStep σ i then ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc)
        else (almostDyckHeight (dpermStep σ) i.castSucc - 1) / 2 := by
  have hcr := (secondLabel2_crossing σ he).1
  obtain ⟨k, hk⟩ := (even_almostDyckHeight_succ_iff (dpermStep σ) i).mpr he
  have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
  refine ⟨by split_ifs at hcr <;> omega, ?_⟩
  cases hb : dpermStep σ i <;> rw [hk] at hs ⊢ <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hs ⊢ <;> omega

theorem secondStepBound_secondLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    SecondStepBound (almostDyckHeight (dpermStep σ) i.castSucc) (dpermStep σ i)
      (secondLabel σ i) := by
  rw [SecondStepBound, secondLabel_def]
  have hpar : Even (almostDyckHeight (dpermStep σ) i.castSucc) ↔ IsOddPos i := by
    rw [even_almostDyckHeight_iff, Fin.val_castSucc, isOddPos_iff]
  constructor
  · cases hs : dpermStep σ i
    · obtain ⟨hle, heq⟩ := secondLabel1_le σ ((dpermStep_eq_false_iff σ i).mp hs)
      simpa [hs, ← heq] using hle
    · have hno := (not_isOddPos_iff_isEvenPos _).mpr ((dpermStep_eq_true_iff σ i).mp hs)
      rw [secondLabel1_eq_if]; simp only [hno, ↓reduceIte]
  · rcases isOddPos_or_isEvenPos i with ho | he
    · rw [secondLabel2_eq_if]
      simp only [hpar.mpr ho, (not_isEvenPos_iff_isOddPos i).mpr ho, ↓reduceIte, Nat.cast_zero,
        le_refl]
    · simp only [hpar, (not_isOddPos_iff_isEvenPos i).mpr he, ↓reduceIte]
      obtain ⟨hle, heq⟩ := secondLabel2_le σ he
      cases hs : dpermStep σ i <;> rw [hs] at heq <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at heq ⊢ <;> omega

/-- Typed step label at step `i` of `dpermAlmostDyck σ` induced by `secondLabel σ i`. -/
def dpermSecondStepLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    AlmostDyckStepLabel SecondRiseLabel SecondFallLabel
      (almostDyckHeight (dpermStep σ) i.castSucc) (dpermStep σ i) :=
  mkSecondStepLabel _ _ (secondLabel σ i) ((isAlmostDyck_dpermStep σ).1 i.castSucc)
    (secondStepBound_secondLabel σ i)

@[simp] theorem secondStepLabelVal_dpermSecondStepLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    secondStepLabelVal (dpermSecondStepLabel σ i) = secondLabel σ i :=
  secondStepLabelVal_mkSecondStepLabel _ _ _ _ _

/-- Forward map `σ ↦ (ω, ξ)` from `DPerm n` to `(SecondRiseLabel, SecondFallLabel)`-labeled
almost-Dyck paths. -/
@[expose] def dpermToSecondLabeled {n : ℕ} (σ : DPerm n) :
    LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n :=
  ⟨dpermAlmostDyck σ, dpermSecondStepLabel σ⟩

@[simp] theorem dpermToSecondLabeled_fst_val {n : ℕ} (σ : DPerm n) :
    (dpermToSecondLabeled σ).1.1 = dpermStep σ := by rfl

@[simp] theorem dpermToSecondLabeled_snd {n : ℕ} (σ : DPerm n) :
    (dpermToSecondLabeled σ).2 = dpermSecondStepLabel σ := by rfl

theorem secondLabel_cycle_rise_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (hodd : Odd (almostDyckHeight (dpermStep σ) i.succ)) :
    IsCycleValley σ.1 i := firstLabel_cycle_rise_odd σ hrise hodd

theorem secondLabel_cycle_rise_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (heven : Even (almostDyckHeight (dpermStep σ) i.succ)) :
    ((σ.1 i = i ∧ IsEvenPos i) ↔
      (secondLabel2 σ i : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1)) ∧
    (IsCycleDoubleFall σ.1 i ↔
      (secondLabel2 σ i : ℤ) ≠ ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1)) := by
  have he := (even_almostDyckHeight_succ_iff _ i).mp heven
  have h2 : secondLabel2 σ i = firstLabel σ i := by
    rw [secondLabel2_eq_if]; simp only [he, ↓reduceIte]
  rw [h2]; exact firstLabel_cycle_rise_even σ hrise heven

theorem secondLabel_cycle_fall_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (hodd : Odd (almostDyckHeight (dpermStep σ) i.succ)) :
    ((σ.1 i = i ∧ IsOddPos i) ↔
      (secondLabel1 σ i : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) i.succ)) ∧
    (IsCycleDoubleRise σ.1 i ↔
      (secondLabel1 σ i : ℤ) ≠ ceilHalf (almostDyckHeight (dpermStep σ) i.succ)) := by
  have hso := (dpermStep_eq_false_iff σ i).mp hfall
  have h1 : secondLabel1 σ i = altLabel σ i := by
    rw [secondLabel1_eq_if]; simp only [hso, ↓reduceIte]
  rw [h1]; exact altLabel_cycle_fall_odd σ hfall hodd

theorem secondLabel_cycle_fall_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (heven : Even (almostDyckHeight (dpermStep σ) i.succ)) :
    IsCyclePeak σ.1 i := firstLabel_cycle_fall_even σ hfall heven

theorem isRecord_symm_odd_iff_secondLabel1 {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) : IsRecord σ.1 (σ.1.symm i) ↔ secondLabel1 σ i = 0 := by
  rw [secondLabel1_eq_if]; simp only [ho, ↓reduceIte]; exact isRecord_symm_odd_iff σ ho

theorem isAntirecord_even_iff_secondLabel2 {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (he : IsEvenPos i) : IsAntirecord σ.1 i ↔ secondLabel2 σ i = 0 := by
  rw [secondLabel2_eq_if]; simp only [he, ↓reduceIte]; exact isAntirecord_even_iff σ he

/-! ### Section 7.4 Step 4: Crossing and nesting translation (Lemma 7.6) -/

/-- Crossing and nesting translation at 1-based even positions `i` with `h_i = 2k` (Lemma 7.6(a)).
-/
theorem even_secondLabel_stats {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} {k : ℕ}
    (he : IsEvenPos i) (hh : almostDyckHeight (dpermStep σ) i.succ = 2 * (k : ℤ)) :
    ((IsCyclePeak σ.1 i ∨ IsCycleDoubleFall σ.1 i) → secondLabel2 σ i = lnestAt σ.1 i) ∧
      (IsCyclePeak σ.1 i → secondLabel2 σ i ≤ k ∧ k - secondLabel2 σ i = lcrossAt σ.1 i) ∧
      (IsCycleDoubleFall σ.1 i →
        secondLabel2 σ i + 1 ≤ k ∧ k - 1 - secondLabel2 σ i = lcrossAt σ.1 i) ∧
      (σ.1 i = i → secondLabel2 σ i = k ∧ k = psnestAt σ.1 i) ∧
      (IsCyclePeak σ.1 i → secondLabel1 σ i = unestAt' σ.1 i) ∧
      (IsCyclePeak σ.1 i → secondLabel1 σ i ≤ k ∧ k - secondLabel1 σ i = ucrossAt' σ.1 i) := by
  have hc2 := (secondLabel2_crossing σ he).2; rw [hh] at hc2
  refine ⟨fun h ↦ ?_, fun hp ↦ ?_, fun hdf ↦ ?_, fun hfix ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hne : σ.1 i ≠ i := h.elim (fun hp ↦ ne_of_lt ((isCyclePeak_iff σ.1 i).mp hp).2)
      fun hf ↦ ne_of_lt ((isCycleDoubleFall_iff σ.1 i).mp hf).2
    rw [secondLabel2_eq_nesting σ he]; simp [hne]
  · have hnf : ¬ IsCycleDoubleFall σ.1 i := fun hf ↦
      lt_asymm ((isCyclePeak_iff σ.1 i).mp hp).1 ((isCycleDoubleFall_iff σ.1 i).mp hf).1
    simp only [hnf, ↓reduceIte, add_zero] at hc2; omega
  · simp only [hdf, ↓reduceIte] at hc2; omega
  · have hnf : ¬ IsCycleDoubleFall σ.1 i := fun hf ↦
      ne_of_lt ((isCycleDoubleFall_iff σ.1 i).mp hf).2 hfix
    simp only [hnf, ↓reduceIte, add_zero] at hc2
    have hl0 : lcrossAt σ.1 i = 0 := by
      rw [lcrossAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro l _ ⟨_, h1, h2⟩; exact lt_asymm (hfix ▸ h1) h2
    have hk2 : secondLabel2 σ i = k := by omega
    rw [secondLabel2_eq_nesting σ he] at hk2; simp only [hfix, ↓reduceIte] at hk2
    exact ⟨by rw [secondLabel2_eq_nesting σ he]; simp [hfix, hk2], hk2.symm⟩
  · obtain ⟨hne, hso, _⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
    rw [secondLabel1_eq_nesting σ hso]; simp [hne]
  · obtain ⟨_, hso, _⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
    have hc1 := (secondLabel1_crossing σ hso).2
    have hnr : ¬ IsCycleDoubleRise σ.1 i := fun hr ↦
      lt_asymm ((isCyclePeak_iff σ.1 i).mp hp).2 ((isCycleDoubleRise_iff σ.1 i).mp hr).2
    rw [hh, ceilHalf_def] at hc1; simp only [hnr, ↓reduceIte, add_zero] at hc1; omega

/-- Crossing and nesting translation at 1-based odd positions `i` with `h_{i-1} = 2k`
(Lemma 7.6(b)). -/
theorem odd_secondLabel_stats {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} {k : ℕ}
    (ho : IsOddPos i) (hh : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k : ℤ)) :
    (IsCycleDoubleRise σ.1 i → secondLabel1 σ i = unestAt' σ.1 i) ∧
      (IsCycleDoubleRise σ.1 i →
        secondLabel1 σ i + 1 ≤ k ∧ k - 1 - secondLabel1 σ i = ucrossAt' σ.1 i) ∧
      (IsCycleValley σ.1 i → k = ucrossAt σ.1 i + unestAt σ.1 i) ∧
      (σ.1 i = i → secondLabel1 σ i = k ∧ k = psnestAt σ.1 i) := by
  have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
  refine ⟨fun hdr ↦ ?_, fun hdr ↦ ?_, fun hv ↦ ?_, fun hfix ↦ ?_⟩
  · obtain ⟨hne, hso, _⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.2.1).mp hdr
    rw [secondLabel1_eq_nesting σ hso]; simp [hne]
  · obtain ⟨_, hso, _⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.2.1).mp hdr
    have hf := (dpermStep_eq_false_iff σ i).mpr hso
    rw [hh, hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have hc1 := (secondLabel1_crossing σ hso).2
    rw [hs, ceilHalf_def] at hc1; simp only [hdr, ↓reduceIte] at hc1; omega
  · obtain ⟨hne, hse, _⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.1).mp hv
    have hr := (dpermStep_eq_true_iff σ i).mpr hse
    rw [hh, hr] at hs; simp only [↓reduceIte] at hs
    have hc := firstLabel_crossing_rise_odd σ hr ho
    have hn := firstLabel_eq_nesting σ i
    simp only [hne, (not_isEvenPos_iff_isOddPos i).mpr ho, ↓reduceIte] at hn
    rw [hs, ceilHalf_def, hn] at hc; omega
  · have hso : IsOddPos (σ.1.symm i) := (σ.1.symm_apply_eq.mpr hfix.symm).symm ▸ ho
    have hf := (dpermStep_eq_false_iff σ i).mpr hso
    rw [hh, hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have hc1 := (secondLabel1_crossing σ hso).1
    rw [hs, ceilHalf_def] at hc1
    simp only [hfix, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero] at hc1
    have hu0 : ucrossAt' σ.1 i = 0 := by
      rw [ucrossAt'_def, σ.1.symm_apply_eq.mpr hfix.symm, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro j _ ⟨h1, h2, _⟩; exact lt_asymm h1 h2
    have hk1 : secondLabel1 σ i = k := by omega
    have hn := secondLabel1_eq_nesting σ hso; simp only [hfix, ↓reduceIte] at hn
    exact ⟨hk1, hk1.symm.trans hn⟩

end

end Papers.arxiv_2212_07232
