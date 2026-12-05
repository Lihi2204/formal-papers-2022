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

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Papers.arxiv_2212_07232.Flajolet

/-!
# Almost-Dyck Paths, 0-Schröder Paths, Labeled Path Equivalences, and Catalan Counts

This module formalizes the lattice-path carriers and bijections of Section 6.0 (L6964--7012) and
Remark 2 of Section 6.1 (L7359--7375) of Deb and Sokal (`arXiv:2212.07232v1`):

* `AlmostDyckPath n` (`𝒟^\sharp_{2n}`) and `ZeroSchroderPath n` (`𝒮^0_{2n}`).
* `almostDyckEquivDyckShift` (`AlmostDyckPath n ≃ DyckPath (2 * n) 1 1`),
  `almostDyckEquivDyckSucc` (`AlmostDyckPath n ≃ DyckPath (2 * n + 2) 0 0`), and
  `almostDyckEquivZeroSchroder` (`ψ : 𝒟^\sharp_{2n} ≃ 𝒮^0_{2n}`).
* `AlmostDyckStepLabel`, `LabeledAlmostDyckPath`, `labeledAlmostDyckEquivLabeledSchroder`, and
  `flajolet_labeled_almostDyck_tFraction`: canonical weight-preserving equivalence between labeled
  almost-Dyck paths and `(𝒜, ℬ, 𝒞)`-labeled 0-Schröder paths, plus the resulting master T-fraction.
* `card_dyckPath_two_mul`, `card_almostDyckPath`, and `card_zeroSchroderPath`: proof via
  `PowerSeries.catalanSeries_sq_mul_X_add_one` and Flajolet's S-fraction that
  `|𝒟_{2n}| = C_n` and `|𝒟^\sharp_{2n}| = |𝒮^0_{2n}| = C_{n+1}`.
-/

universe u

namespace Papers.arxiv_2212_07232

open Combinatorics PowerSeries

public section

/-! ### Almost-Dyck paths and 0-Schröder paths (§6.0) -/

/-- Partial height `h_k` (`k : Fin (L + 1)`) of a `{±1}`-step path `step : Fin L → Bool`
(`true` = rise `+1`, `false` = fall `-1`). -/
def almostDyckHeight {L : ℕ} (step : Fin L → Bool) (k : Fin (L + 1)) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k), if step i then 1 else -1

theorem almostDyckHeight_def {L : ℕ} (step : Fin L → Bool) (k : Fin (L + 1)) :
    almostDyckHeight step k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k), if step i then 1 else -1 := by
  rfl

@[simp]
theorem almostDyckHeight_zero {L : ℕ} (step : Fin L → Bool) :
    almostDyckHeight step 0 = 0 := by
  simp [almostDyckHeight_def]

theorem almostDyckHeight_castSucc_succ {L : ℕ} (step : Fin L → Bool) (i : Fin L) :
    almostDyckHeight step i.succ =
      almostDyckHeight step i.castSucc + (if step i then 1 else -1) := by
  rw [almostDyckHeight_def, almostDyckHeight_def]
  have hset : Finset.univ.filter (fun j : Fin L ↦ j.castSucc < i.succ) =
      insert i (Finset.univ.filter (fun j : Fin L ↦ j.castSucc < i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin L ↦ j.castSucc < i.castSucc) := by simp
  rw [hset, Finset.sum_insert hnot, add_comm]

theorem almostDyckHeight_cons_succ {L : ℕ} (b : Bool) (tail : Fin L → Bool) (k : Fin (L + 1)) :
    almostDyckHeight (Fin.cons b tail) k.succ =
      (if b then 1 else -1) + almostDyckHeight tail k := by
  induction k using Fin.induction with
  | zero => simpa using almostDyckHeight_castSucc_succ (Fin.cons b tail) 0
  | succ i ih =>
    have hs1 := almostDyckHeight_castSucc_succ (Fin.cons b tail) i.succ
    have hs2 := almostDyckHeight_castSucc_succ tail i
    rw [Fin.castSucc_succ] at hs1
    rw [hs1, ih, hs2, Fin.cons_succ, add_assoc]

/-- Predicate for an **almost-Dyck path** (§6.0, L6964--6976): all heights are `≥ -1` and the final
height is `0`. -/
@[expose]
def IsAlmostDyck {L : ℕ} (step : Fin L → Bool) : Prop :=
  (∀ k : Fin (L + 1), -1 ≤ almostDyckHeight step k) ∧
    almostDyckHeight step (Fin.last L) = 0

theorem isAlmostDyck_def {L : ℕ} (step : Fin L → Bool) :
    IsAlmostDyck step ↔
      (∀ k : Fin (L + 1), -1 ≤ almostDyckHeight step k) ∧
        almostDyckHeight step (Fin.last L) = 0 := by rfl

instance instDecidableIsAlmostDyck {L : ℕ} (step : Fin L → Bool) :
    Decidable (IsAlmostDyck step) :=
  inferInstanceAs (Decidable ((∀ k : Fin (L + 1), -1 ≤ almostDyckHeight step k) ∧
    almostDyckHeight step (Fin.last L) = 0))

/-- Canonical carrier `𝒟^\sharp_{2n}` of almost-Dyck paths of length `2n` (§6.0, L6964--6976). -/
abbrev AlmostDyckPath (n : ℕ) : Type :=
  {step : Fin (2 * n) → Bool // IsAlmostDyck step}

/-- A **0-Schröder path** (`\scrs^0_{2n}`, §6.0, L6978--6985) is a Schröder path whose long level
steps, if any, occur only at height `0`. -/
@[expose]
def SchroderPath.IsZeroSchroder {L j l : ℕ} : SchroderPath L j l → Prop
  | .nil _ => True
  | .up tail => tail.IsZeroSchroder
  | .down tail => tail.IsZeroSchroder
  | @SchroderPath.longLevel _ j _ tail => j = 0 ∧ tail.IsZeroSchroder

instance instDecidableIsZeroSchroder {L j l : ℕ} :
    ∀ (ω : SchroderPath L j l), Decidable ω.IsZeroSchroder
  | .nil _ => isTrue trivial
  | .up tail => instDecidableIsZeroSchroder tail
  | .down tail => instDecidableIsZeroSchroder tail
  | @SchroderPath.longLevel _ j _ tail =>
      @instDecidableAnd (j = 0) tail.IsZeroSchroder
        (Nat.decEq j 0) (instDecidableIsZeroSchroder tail)

/-- Canonical carrier `𝒮^0_{2n}` of 0-Schröder paths of length `2n` (§6.0, L6978--6985). -/
abbrev ZeroSchroderPath (n : ℕ) : Type :=
  {ω : SchroderPath (2 * n) 0 0 // ω.IsZeroSchroder}

/-! ### Equivalences with shifted Dyck paths, `DyckPath (2n+2) 0 0`, and `ZeroSchroderPath n` -/

private def ShiftedBoolDyck (L m l : ℕ) : Type :=
  {step : Fin L → Bool //
    (∀ k : Fin (L + 1), 0 ≤ (m : ℤ) + almostDyckHeight step k) ∧
      (m : ℤ) + almostDyckHeight step (Fin.last L) = (l : ℤ)}

private theorem almostDyckHeight_dyck {L m l : ℕ} (d : DyckPath L m l) (k : Fin (L + 1)) :
    ((d.1.height k : ℕ) : ℤ) =
      (m : ℤ) + almostDyckHeight (fun i ↦ decide (d.1.step i = .up)) k := by
  induction k using Fin.induction with
  | zero => simp [MotzkinPath.height_zero]
  | succ i ih =>
    rw [almostDyckHeight_castSucc_succ]
    have hnext := MotzkinPath.nextHeight?_height_castSucc d.1 i
    cases hs : d.1.step i with
    | up =>
      rw [hs, MotzkinStep.nextHeight?_up] at hnext
      have hh : d.1.height i.succ = d.1.height i.castSucc + 1 := (Option.some.inj hnext).symm
      simp only [decide_true, ↓reduceIte, hh]
      push_cast; omega
    | level => exact absurd hs ((MotzkinPath.isDyck_iff d.1).mp d.2 i)
    | down =>
      rw [hs] at hnext
      rcases hh0 : d.1.height i.castSucc with _ | h'
      · rw [hh0, MotzkinStep.nextHeight?_down_zero] at hnext; cases hnext
      · rw [hh0, MotzkinStep.nextHeight?_down_succ] at hnext
        have hh : d.1.height i.succ = h' := (Option.some.inj hnext).symm
        simp only [decide_eq_true_eq, reduceCtorEq, ↓reduceIte, hh]
        rw [hh0] at ih
        push_cast at ih ⊢; omega

private def dyckToShiftedBool {L m l : ℕ} (d : DyckPath L m l) : ShiftedBoolDyck L m l :=
  ⟨fun i ↦ decide (d.1.step i = .up),
    fun k ↦ by rw [← almostDyckHeight_dyck d k]; exact Int.natCast_nonneg _,
    by rw [← almostDyckHeight_dyck d (Fin.last L), MotzkinPath.height_last]⟩

private def shiftedBoolToDyck : ∀ {L m l : ℕ}, ShiftedBoolDyck L m l → DyckPath L m l
  | 0, m, l, ⟨_, _, hlast⟩ =>
      have hml : m = l := by simp at hlast; omega
      hml ▸ ⟨.nil m, MotzkinPath.isDyck_nil m⟩
  | L + 1, m, l, ⟨step, hge, hlast⟩ =>
      if hb : step 0 = true then
        let tail : ShiftedBoolDyck L (m + 1) l :=
          ⟨Fin.tail step,
            fun k ↦ by
              have hk := hge k.succ
              rw [← Fin.cons_self_tail step, almostDyckHeight_cons_succ, hb] at hk
              simp only [↓reduceIte] at hk
              push_cast at hk ⊢; linarith,
            by
              have hl := hlast
              rw [← Fin.cons_self_tail step, ← Fin.succ_last,
                almostDyckHeight_cons_succ, hb] at hl
              simp only [↓reduceIte] at hl
              push_cast at hl ⊢; linarith⟩
        let d := shiftedBoolToDyck tail
        ⟨.cons .up (MotzkinStep.nextHeight?_up m) d.1,
          (MotzkinPath.isDyck_cons .up _ d.1).mpr ⟨by decide, d.2⟩⟩
      else
        match m with
        | 0 =>
            absurd (hge (Fin.succ 0)) (by
              have hbf : step 0 = false := Bool.eq_false_iff.mpr hb
              rw [← Fin.cons_self_tail step, almostDyckHeight_cons_succ, hbf]
              simp)
        | m' + 1 =>
            let tail : ShiftedBoolDyck L m' l :=
              ⟨Fin.tail step,
                fun k ↦ by
                  have hk := hge k.succ
                  have hbf : step 0 = false := Bool.eq_false_iff.mpr hb
                  rw [← Fin.cons_self_tail step, almostDyckHeight_cons_succ, hbf] at hk
                  simp only [Bool.false_eq_true, ↓reduceIte] at hk
                  push_cast at hk ⊢; linarith,
                by
                  have hl := hlast
                  have hbf : step 0 = false := Bool.eq_false_iff.mpr hb
                  rw [← Fin.cons_self_tail step, ← Fin.succ_last,
                    almostDyckHeight_cons_succ, hbf] at hl
                  simp only [Bool.false_eq_true, ↓reduceIte] at hl
                  push_cast at hl ⊢; linarith⟩
            let d := shiftedBoolToDyck tail
            ⟨.cons .down (MotzkinStep.nextHeight?_down_succ m') d.1,
              (MotzkinPath.isDyck_cons .down _ d.1).mpr ⟨by decide, d.2⟩⟩

private theorem shiftedBoolToDyck_step {L m l : ℕ} (x : ShiftedBoolDyck L m l) (i : Fin L) :
    (shiftedBoolToDyck x).1.step i = (if x.1 i then .up else .down) := by
  induction L generalizing m with
  | zero => exact i.elim0
  | succ L ih =>
    rcases x with ⟨step, hge, hlast⟩
    by_cases hb : step 0 = true
    · refine Fin.cases ?_ ?_ i
      · simp only [shiftedBoolToDyck, hb, ↓reduceDIte, ↓reduceIte]
        exact MotzkinPath.step_cons_zero _ _ _
      · intro j
        simp only [shiftedBoolToDyck, hb, ↓reduceDIte]
        exact (MotzkinPath.step_cons_succ _ _ _ j).trans (ih _ j)
    · have hbf : step 0 = false := Bool.eq_false_iff.mpr hb
      rcases m with _ | m'
      · exfalso
        have hk1 := hge (Fin.succ 0)
        rw [← Fin.cons_self_tail step, almostDyckHeight_cons_succ, hbf] at hk1
        simp at hk1
      · refine Fin.cases ?_ ?_ i
        · simp only [shiftedBoolToDyck, hbf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          exact MotzkinPath.step_cons_zero _ _ _
        · intro j
          simp only [shiftedBoolToDyck, hbf, Bool.false_eq_true, ↓reduceDIte]
          exact (MotzkinPath.step_cons_succ _ _ _ j).trans (ih _ j)

private theorem dyck_step_if_decide {L m l : ℕ} (d : DyckPath L m l) (i : Fin L) :
    (if decide (d.1.step i = .up) then MotzkinStep.up else .down) = d.1.step i := by
  cases hs : d.1.step i with
  | up => rfl
  | down => rfl
  | level => exact absurd hs ((MotzkinPath.isDyck_iff d.1).mp d.2 i)

private def dyckEquivShiftedBool (L m l : ℕ) : DyckPath L m l ≃ ShiftedBoolDyck L m l where
  toFun := dyckToShiftedBool
  invFun := shiftedBoolToDyck
  left_inv d := Subtype.ext (MotzkinPath.step_injective (funext fun i ↦
    (shiftedBoolToDyck_step (dyckToShiftedBool d) i).trans (dyck_step_if_decide d i)))
  right_inv x := Subtype.ext (funext fun i ↦ by
    change decide ((shiftedBoolToDyck x).1.step i = .up) = x.1 i
    rw [shiftedBoolToDyck_step]
    cases x.1 i <;> rfl)

/-- Canonical bijection between `AlmostDyckPath n` and `DyckPath (2 * n) 1 1` (shifting all heights
by `+ 1`). -/
def almostDyckEquivDyckShift (n : ℕ) : AlmostDyckPath n ≃ DyckPath (2 * n) 1 1 :=
  ({ toFun := fun ω ↦ ⟨ω.1, fun k ↦ by have := ω.2.1 k; omega, by have := ω.2.2; omega⟩
     invFun := fun s ↦ ⟨s.1, ⟨fun k ↦ by have := s.2.1 k; omega, by have := s.2.2; omega⟩⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    AlmostDyckPath n ≃ ShiftedBoolDyck (2 * n) 1 1).trans (dyckEquivShiftedBool (2 * n) 1 1).symm

theorem almostDyckEquivDyckShift_step (n : ℕ) (ω : AlmostDyckPath n) (i : Fin (2 * n)) :
    (almostDyckEquivDyckShift n ω).1.step i = if ω.1 i then .up else .down :=
  shiftedBoolToDyck_step
    ⟨ω.1, fun k ↦ by have := ω.2.1 k; omega, by have := ω.2.2; omega⟩ i

theorem almostDyckEquivDyckShift_height (n : ℕ) (ω : AlmostDyckPath n) (k : Fin (2 * n + 1)) :
    (almostDyckEquivDyckShift n ω).1.height k = (almostDyckHeight ω.1 k + 1).toNat := by
  let d := almostDyckEquivDyckShift n ω
  have hh := almostDyckHeight_dyck d k
  have hfn : (fun i ↦ decide (d.1.step i = .up)) = ω.1 := funext fun i ↦ by
    rw [almostDyckEquivDyckShift_step]
    cases ω.1 i <;> rfl
  rw [hfn, Nat.cast_one, add_comm] at hh
  rw [← hh, Int.toNat_natCast]

private theorem isDyck_snoc_iff {p j k l : ℕ} (μ : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    (μ.snoc s hs).IsDyck ↔ μ.IsDyck ∧ s ≠ .level := by
  induction μ with
  | nil _ =>
    rw [MotzkinPath.snoc_nil, MotzkinPath.isDyck_cons]
    simp [MotzkinPath.isDyck_nil, and_comm]
  | cons s₀ hs₀ tail ih =>
    rw [MotzkinPath.snoc_cons, MotzkinPath.isDyck_cons, MotzkinPath.isDyck_cons, ih, and_assoc]

private def dyckSuccLeftZeroEquiv (L l : ℕ) : DyckPath (L + 1) 0 l ≃ DyckPath L 1 l where
  toFun d :=
    match h : MotzkinPath.equivSuccLeft L 0 l d.1 with
    | Sum.inl tail =>
        have hcons : d.1 = .cons .up rfl tail :=
          ((MotzkinPath.equivSuccLeft L 0 l).eq_symm_apply.mpr h).trans
            (MotzkinPath.equivSuccLeft_symm_inl tail)
        ⟨tail, ((MotzkinPath.isDyck_cons .up rfl tail).mp (hcons ▸ d.2)).2⟩
    | Sum.inr (Sum.inl tail) =>
        have hcons : d.1 = .cons .level rfl tail :=
          ((MotzkinPath.equivSuccLeft L 0 l).eq_symm_apply.mpr h).trans
            (MotzkinPath.equivSuccLeft_symm_inr_inl tail)
        absurd rfl ((MotzkinPath.isDyck_cons .level rfl tail).mp (hcons ▸ d.2)).1
    | Sum.inr (Sum.inr e) => e.elim
  invFun d := ⟨.cons .up rfl d.1, (MotzkinPath.isDyck_cons .up rfl d.1).mpr ⟨by decide, d.2⟩⟩
  left_inv d := by
    rcases d with ⟨μ, hμ⟩
    apply Subtype.ext; dsimp only
    split
    · next tail h =>
      exact (((MotzkinPath.equivSuccLeft L 0 l).eq_symm_apply.mpr h).trans
        (MotzkinPath.equivSuccLeft_symm_inl tail)).symm
    · next tail h =>
      have hcons : μ = .cons .level rfl tail :=
        ((MotzkinPath.equivSuccLeft L 0 l).eq_symm_apply.mpr h).trans
          (MotzkinPath.equivSuccLeft_symm_inr_inl tail)
      exact absurd rfl ((MotzkinPath.isDyck_cons .level rfl tail).mp (hcons ▸ hμ)).1
    · next e _ => exact e.elim
  right_inv d := by
    apply Subtype.ext; dsimp only
    have h1 : MotzkinPath.equivSuccLeft L 0 l (.cons .up rfl d.1) = Sum.inl d.1 := by
      rw [← MotzkinPath.equivSuccLeft_symm_inl]
      exact (MotzkinPath.equivSuccLeft L 0 l).apply_symm_apply _
    split
    · next tail h => exact Sum.inl.inj (h.symm.trans h1)
    · next tail h => cases h.symm.trans h1
    · next e _ => exact e.elim

private def dyckSuccRightZeroEquiv (L j : ℕ) : DyckPath (L + 1) j 0 ≃ DyckPath L j 1 where
  toFun d :=
    match h : MotzkinPath.equivSuccRight L j 0 d.1 with
    | Sum.inl e => e.elim
    | Sum.inr (Sum.inl tail) =>
        have hsnoc : d.1 = tail.snoc .level rfl :=
          ((MotzkinPath.equivSuccRight L j 0).eq_symm_apply.mpr h).trans
            (MotzkinPath.equivSuccRight_symm_inr_inl tail)
        absurd rfl ((isDyck_snoc_iff tail .level rfl).mp (hsnoc ▸ d.2)).2
    | Sum.inr (Sum.inr tail) =>
        have hsnoc : d.1 = tail.snoc .down rfl :=
          ((MotzkinPath.equivSuccRight L j 0).eq_symm_apply.mpr h).trans
            (MotzkinPath.equivSuccRight_symm_inr_inr tail)
        ⟨tail, ((isDyck_snoc_iff tail .down rfl).mp (hsnoc ▸ d.2)).1⟩
  invFun d := ⟨d.1.snoc .down rfl, (isDyck_snoc_iff d.1 .down rfl).mpr ⟨d.2, by decide⟩⟩
  left_inv d := by
    rcases d with ⟨μ, hμ⟩
    apply Subtype.ext; dsimp only
    split
    · next e _ => exact e.elim
    · next tail h =>
      have hsnoc : μ = tail.snoc .level rfl :=
        ((MotzkinPath.equivSuccRight L j 0).eq_symm_apply.mpr h).trans
          (MotzkinPath.equivSuccRight_symm_inr_inl tail)
      exact absurd rfl ((isDyck_snoc_iff tail .level rfl).mp (hsnoc ▸ hμ)).2
    · next tail h =>
      exact (((MotzkinPath.equivSuccRight L j 0).eq_symm_apply.mpr h).trans
        (MotzkinPath.equivSuccRight_symm_inr_inr tail)).symm
  right_inv d := by
    apply Subtype.ext; dsimp only
    have h1 : MotzkinPath.equivSuccRight L j 0 (d.1.snoc .down rfl) =
        Sum.inr (Sum.inr d.1) := by
      rw [← MotzkinPath.equivSuccRight_symm_inr_inr]
      exact (MotzkinPath.equivSuccRight L j 0).apply_symm_apply _
    split
    · next e _ => exact e.elim
    · next tail h => cases h.symm.trans h1
    · next tail h => exact Sum.inr.inj (Sum.inr.inj (h.symm.trans h1))

/-- **Section 6.1 Remark 2** (L7361--7364): canonical bijection between almost-Dyck paths of
semilength `n` and Dyck paths of semilength `n + 1` obtained by prepending a rise and appending a
fall. -/
def almostDyckEquivDyckSucc (n : ℕ) : AlmostDyckPath n ≃ DyckPath (2 * n + 2) 0 0 :=
  (almostDyckEquivDyckShift n).trans
    ((dyckSuccRightZeroEquiv (2 * n) 1).symm.trans (dyckSuccLeftZeroEquiv (2 * n + 1) 0).symm)

private def dyckShiftToZeroSchroder : ∀ {L j : ℕ},
    DyckPath L (j + 1) 1 → {ω : SchroderPath L j 0 // ω.IsZeroSchroder}
  | 0, 0, ⟨.nil _, _⟩ => ⟨.nil 0, trivial⟩
  | 0, _ + 1, ⟨μ, _⟩ => nomatch μ
  | L + 1, j, ⟨@MotzkinPath.cons _ _ k _ s hs tail, hd⟩ =>
      match s, j, k, hs, tail with
      | .up, _, _, rfl, tail =>
          let z := dyckShiftToZeroSchroder
            ⟨tail, ((MotzkinPath.isDyck_cons .up rfl tail).mp hd).2⟩
          ⟨.up z.1, z.2⟩
      | .down, _ + 1, _, rfl, tail =>
          let z := dyckShiftToZeroSchroder
            ⟨tail, ((MotzkinPath.isDyck_cons .down rfl tail).mp hd).2⟩
          ⟨.down z.1, z.2⟩
      | .down, 0, _, rfl, tail =>
          match L, tail with
          | 0, tail => nomatch tail
          | _ + 1, @MotzkinPath.cons _ _ k2 _ s2 hs2 tail2 =>
              have hd1 := ((MotzkinPath.isDyck_cons .down rfl _).mp hd).2
              match s2, k2, hs2, tail2 with
              | .up, _, rfl, tail2 =>
                  have hd2 := ((MotzkinPath.isDyck_cons .up rfl tail2).mp hd1).2
                  let z := dyckShiftToZeroSchroder ⟨tail2, hd2⟩
                  ⟨.longLevel z.1, ⟨rfl, z.2⟩⟩
              | .down, _, hs2, _ => nomatch hs2
              | .level, _, hs2, tail2 =>
                  absurd rfl ((MotzkinPath.isDyck_cons .level hs2 tail2).mp hd1).1
      | .level, _, _, hs, tail =>
          absurd rfl ((MotzkinPath.isDyck_cons .level hs tail).mp hd).1

private def zeroSchroderToDyckShiftGen {L j l : ℕ} :
    ∀ (ω : SchroderPath L j l), ω.IsZeroSchroder → DyckPath L (j + 1) (l + 1)
  | .nil j, _ => ⟨.nil (j + 1), MotzkinPath.isDyck_nil (j + 1)⟩
  | .up tail, hω =>
      let d := zeroSchroderToDyckShiftGen tail hω
      ⟨.cons .up rfl d.1, (MotzkinPath.isDyck_cons .up rfl d.1).mpr ⟨by decide, d.2⟩⟩
  | .down tail, hω =>
      let d := zeroSchroderToDyckShiftGen tail hω
      ⟨.cons .down rfl d.1, (MotzkinPath.isDyck_cons .down rfl d.1).mpr ⟨by decide, d.2⟩⟩
  | @SchroderPath.longLevel _ j _ tail, hω =>
      match j, tail, hω with
      | 0, tail, hω =>
          let d := zeroSchroderToDyckShiftGen tail hω.2
          have h1 : (MotzkinPath.cons .up rfl d.1).IsDyck :=
            (MotzkinPath.isDyck_cons .up rfl d.1).mpr ⟨by decide, d.2⟩
          ⟨.cons .down rfl (.cons .up rfl d.1),
            (MotzkinPath.isDyck_cons .down rfl _).mpr ⟨by decide, h1⟩⟩
      | _ + 1, _, hω => nomatch hω.1

private def zeroSchroderToDyckShift {L j : ℕ}
    (x : {ω : SchroderPath L j 0 // ω.IsZeroSchroder}) : DyckPath L (j + 1) 1 :=
  zeroSchroderToDyckShiftGen x.1 x.2

private def dyckShiftEquivZeroSchroder (L j : ℕ) :
    DyckPath L (j + 1) 1 ≃ {ω : SchroderPath L j 0 // ω.IsZeroSchroder} where
  toFun := dyckShiftToZeroSchroder
  invFun := zeroSchroderToDyckShift
  left_inv := by
    have hrec : ∀ (L : ℕ), ∀ (j : ℕ) (d : DyckPath L (j + 1) 1),
        zeroSchroderToDyckShift (dyckShiftToZeroSchroder d) = d := by
      intro L
      induction L using Nat.strong_induction_on with
      | _ L ih =>
        intro j d
        rcases d with ⟨μ, hμ⟩
        apply Subtype.ext
        rcases L with _ | L
        · rcases j with _ | j
          · cases μ; rfl
          · nomatch μ
        · cases μ with
          | @cons _ _ k _ s hs tail =>
            rcases (MotzkinPath.isDyck_cons s hs tail).mp hμ with ⟨hne, htail⟩
            cases s with
            | up =>
              cases hs
              exact congrArg (MotzkinPath.cons .up rfl)
                (congrArg Subtype.val (ih L (Nat.lt_succ_self L) (j + 1) ⟨tail, htail⟩))
            | level => exact absurd rfl hne
            | down =>
              rcases j with _ | j'
              · cases hs
                rcases L with _ | L'
                · nomatch tail
                · cases tail with
                  | @cons _ _ k2 _ s2 hs2 tail2 =>
                    rcases (MotzkinPath.isDyck_cons s2 hs2 tail2).mp htail with ⟨hne2, htail2⟩
                    cases s2 with
                    | up =>
                      cases hs2
                      exact congrArg (fun t ↦ MotzkinPath.cons .down rfl (.cons .up rfl t))
                        (congrArg Subtype.val (ih L' (by omega) 0 ⟨tail2, htail2⟩))
                    | level => exact absurd rfl hne2
                    | down => simp at hs2
              · cases hs
                exact congrArg (MotzkinPath.cons (j := j' + 2) .down rfl)
                  (congrArg Subtype.val (ih L (Nat.lt_succ_self L) j' ⟨tail, htail⟩))
    exact fun d ↦ hrec L j d
  right_inv x := by
    rcases x with ⟨ω, hω⟩
    apply Subtype.ext
    have hrec : ∀ {L' j' l' : ℕ} (ω : SchroderPath L' j' l') (hω : ω.IsZeroSchroder)
        (hl : l' = 0),
        (dyckShiftToZeroSchroder (hl ▸ zeroSchroderToDyckShiftGen ω hω)).1 = hl ▸ ω := by
      intro L' j' l' ω hω hl
      induction ω with
      | nil _ =>
        subst hl
        rfl
      | up tail ih =>
        subst hl
        exact congrArg SchroderPath.up (ih hω rfl)
      | down tail ih =>
        subst hl
        exact congrArg SchroderPath.down (ih hω rfl)
      | @longLevel _ j'' _ tail ih =>
        subst hl
        rcases j'' with _ | j''
        · exact congrArg SchroderPath.longLevel (ih hω.2 rfl)
        · exact nomatch hω.1
    exact hrec ω hω rfl

/-- **Section 6.0 bijection** (`ψ : 𝒟^\sharp_{2n} ≃ 𝒮^0_{2n}`, L6982--6985): canonical equivalence
between almost-Dyck paths of length `2n` and 0-Schröder paths of length `2n`, replacing each
down-up excursion `(0, -1, 0)` with a long level step at height `0`. -/
def almostDyckEquivZeroSchroder (n : ℕ) : AlmostDyckPath n ≃ ZeroSchroderPath n :=
  (almostDyckEquivDyckShift n).trans (dyckShiftEquivZeroSchroder (2 * n) 0)

/-! ### Labeled almost-Dyck paths and weight-preserving equivalence with labeled Schröder paths -/

/-- Step-label type on shifted Dyck height `m = h + 1`: rises `m + 1 → m + 2` carry `A m`, falls
`m + 2 → m + 1` carry `B (m + 1)`, and `(0, -1, 0)` excursion steps (`m = 1` down and `m = 0` up)
carry `PUnit`. -/
@[expose]
def ShiftedDyckStepLabel (A B : ℕ → Type u) : ℕ → MotzkinStep → Type u
  | 0, _ => PUnit.{u + 1}
  | m + 1, .up => A m
  | 1, .down => PUnit.{u + 1}
  | m + 2, .down => B (m + 1)
  | _, .level => PEmpty.{u + 1}

instance instFintypeShiftedDyckStepLabel (A B : ℕ → Type u)
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] :
    ∀ (m : ℕ) (s : MotzkinStep), Fintype (ShiftedDyckStepLabel A B m s)
  | 0, _ => inferInstanceAs (Fintype PUnit.{u + 1})
  | m + 1, .up => inferInstanceAs (Fintype (A m))
  | 1, .down => inferInstanceAs (Fintype PUnit.{u + 1})
  | m + 2, .down => inferInstanceAs (Fintype (B (m + 1)))
  | _ + 1, .level => inferInstanceAs (Fintype PEmpty.{u + 1})

/-- Step-label type on an almost-Dyck path at starting height `h : ℤ` and step `b : Bool`. -/
@[expose]
def AlmostDyckStepLabel (A B : ℕ → Type u) (h : ℤ) (b : Bool) : Type u :=
  ShiftedDyckStepLabel A B (h + 1).toNat (if b then .up else .down)

instance instFintypeAlmostDyckStepLabel (A B : ℕ → Type u)
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] (h : ℤ) (b : Bool) :
    Fintype (AlmostDyckStepLabel A B h b) :=
  instFintypeShiftedDyckStepLabel A B (h + 1).toNat (if b then .up else .down)

/-- Carrier of `(𝒜, ℬ)`-labeled almost-Dyck paths of length `2n` (§6.0, L6987--7005). -/
abbrev LabeledAlmostDyckPath (A B : ℕ → Type u) (n : ℕ) : Type u :=
  Σ ω : AlmostDyckPath n,
    ∀ i : Fin (2 * n), AlmostDyckStepLabel A B (almostDyckHeight ω.1 i.castSucc) (ω.1 i)

/-- Step weight on `ShiftedDyckStepLabel A B m s`. -/
def shiftedDyckStepWeight {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R) :
    ∀ (m : ℕ) (s : MotzkinStep), ShiftedDyckStepLabel A B m s → R
  | 0, _, _ => wtRiseNeg
  | m + 1, .up, x => wtA m x
  | 1, .down, _ => wtFallZero
  | m + 2, .down, y => wtB (m + 1) y
  | _ + 1, .level, e => e.elim

private theorem shiftedDyckStepWeight_cast {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    {m₁ m₂ : ℕ} {s₁ s₂ : MotzkinStep} (hm : m₁ = m₂) (hs : s₁ = s₂)
    (x : ShiftedDyckStepLabel A B m₁ s₁) :
    shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg m₂ s₂
      (cast (congrArg₂ (ShiftedDyckStepLabel A B) hm hs) x) =
    shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg m₁ s₁ x := by
  subst hm; subst hs; rfl

/-- Step weight on `AlmostDyckStepLabel A B h b`. -/
def almostDyckStepWeight {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    (h : ℤ) (b : Bool) (x : AlmostDyckStepLabel A B h b) : R :=
  shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg (h + 1).toNat (if b then .up else .down) x

/-- Total weight of a labeled almost-Dyck path. -/
def labeledAlmostDyckWeight {R : Type*} [CommMonoid R] {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R) {n : ℕ}
    (p : LabeledAlmostDyckPath A B n) : R :=
  ∏ i : Fin (2 * n),
    almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg
      (almostDyckHeight p.1.1 i.castSucc) (p.1.1 i) (p.2 i)

theorem almostDyckStepWeight_def {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    (h : ℤ) (b : Bool) (x : AlmostDyckStepLabel A B h b) :
    almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg h b x =
      shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg
        (h + 1).toNat (if b then .up else .down) x := by rfl

theorem labeledAlmostDyckWeight_def {R : Type*} [CommMonoid R] {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R) {n : ℕ}
    (p : LabeledAlmostDyckPath A B n) :
    labeledAlmostDyckWeight wtA wtB wtFallZero wtRiseNeg p =
      ∏ i : Fin (2 * n),
        almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg
          (almostDyckHeight p.1.1 i.castSucc) (p.1.1 i) (p.2 i) := by rfl

@[simp] theorem shiftedDyckStepWeight_zero {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    (s : MotzkinStep) (x : ShiftedDyckStepLabel A B 0 s) :
    shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg 0 s x = wtRiseNeg := by
  cases s <;> rfl

@[simp] theorem shiftedDyckStepWeight_succ_up {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    (m : ℕ) (x : A m) :
    shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg (m + 1) .up x = wtA m x := by rfl

@[simp] theorem shiftedDyckStepWeight_one_down {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    (x : PUnit.{u + 1}) :
    shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg 1 .down x = wtFallZero := by rfl

@[simp] theorem shiftedDyckStepWeight_add_two_down {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    (m : ℕ) (y : B (m + 1)) :
    shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg (m + 2) .down y = wtB (m + 1) y := by rfl

/-- Cast a rise step label in `AlmostDyckStepLabel A B h b` to `A m` when
`(h + 1).toNat = m + 1` and `b = true`. -/
@[expose] def almostDyckRiseCast {A B : ℕ → Type u} {h : ℤ} {b : Bool} {m : ℕ}
    (hh : (h + 1).toNat = m + 1) (hb : b = true) (x : AlmostDyckStepLabel A B h b) : A m :=
  have hs : (if b then MotzkinStep.up else MotzkinStep.down) = .up := by rw [hb]; rfl
  cast (congrArg₂ (ShiftedDyckStepLabel A B) hh hs) x

/-- Cast a non-excursion fall step label in `AlmostDyckStepLabel A B h b` to `B (m + 1)` when
`(h + 1).toNat = m + 2` and `b = false`. -/
@[expose] def almostDyckFallCast {A B : ℕ → Type u} {h : ℤ} {b : Bool} {m : ℕ}
    (hh : (h + 1).toNat = m + 2) (hb : b = false) (x : AlmostDyckStepLabel A B h b) :
    B (m + 1) :=
  have hs : (if b then MotzkinStep.up else MotzkinStep.down) = .down := by rw [hb]; rfl
  cast (congrArg₂ (ShiftedDyckStepLabel A B) hh hs) x

theorem almostDyckStepWeight_of_toNat_zero {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    {h : ℤ} {b : Bool} (hh : (h + 1).toNat = 0)
    (x : AlmostDyckStepLabel A B h b) :
    almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg h b x = wtRiseNeg := by
  rw [almostDyckStepWeight_def]
  rw [← shiftedDyckStepWeight_cast wtA wtB wtFallZero wtRiseNeg hh rfl x]
  exact shiftedDyckStepWeight_zero wtA wtB wtFallZero wtRiseNeg _ _

theorem almostDyckStepWeight_of_fall_one {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    {h : ℤ} {b : Bool} (hh : (h + 1).toNat = 1) (hb : b = false)
    (x : AlmostDyckStepLabel A B h b) :
    almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg h b x = wtFallZero := by
  rw [almostDyckStepWeight_def]
  have hs : (if b then MotzkinStep.up else MotzkinStep.down) = .down := by rw [hb]; rfl
  rw [← shiftedDyckStepWeight_cast wtA wtB wtFallZero wtRiseNeg hh hs x]
  exact shiftedDyckStepWeight_one_down wtA wtB wtFallZero wtRiseNeg _

theorem almostDyckStepWeight_of_rise {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    {h : ℤ} {b : Bool} {m : ℕ} (hh : (h + 1).toNat = m + 1) (hb : b = true)
    (x : AlmostDyckStepLabel A B h b) :
    almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg h b x =
      wtA m (almostDyckRiseCast hh hb x) := by
  rw [almostDyckStepWeight_def, almostDyckRiseCast]
  have hs : (if b then MotzkinStep.up else MotzkinStep.down) = .up := by rw [hb]; rfl
  rw [← shiftedDyckStepWeight_cast wtA wtB wtFallZero wtRiseNeg hh hs x]
  rfl

theorem almostDyckStepWeight_of_fall_add_two {R : Type*} {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R)
    {h : ℤ} {b : Bool} {m : ℕ} (hh : (h + 1).toNat = m + 2) (hb : b = false)
    (x : AlmostDyckStepLabel A B h b) :
    almostDyckStepWeight wtA wtB wtFallZero wtRiseNeg h b x =
      wtB (m + 1) (almostDyckFallCast hh hb x) := by
  rw [almostDyckStepWeight_def, almostDyckFallCast]
  have hs : (if b then MotzkinStep.up else MotzkinStep.down) = .down := by rw [hb]; rfl
  rw [← shiftedDyckStepWeight_cast wtA wtB wtFallZero wtRiseNeg hh hs x]
  rfl

/-- Height-0-only long-level label family `𝒞_0 = PUnit`, `𝒞_{h+1} = PEmpty` (,
L6996--6998). -/
@[expose]
def ZeroLevelLabel : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | _ + 1 => PEmpty.{u + 1}

instance instFintypeZeroLevelLabel : ∀ h, Fintype (ZeroLevelLabel.{u} h)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | _ + 1 => inferInstanceAs (Fintype PEmpty.{u + 1})

private def shiftedLabelEquivZeroSchroderLabelGen (A B : ℕ → Type u) {L j l : ℕ} :
    ∀ (ω : SchroderPath L j l) (hω : ω.IsZeroSchroder),
      (∀ i : Fin L,
        ShiftedDyckStepLabel A B
          ((zeroSchroderToDyckShiftGen ω hω).1.height i.castSucc)
          ((zeroSchroderToDyckShiftGen ω hω).1.step i)) ≃
      ω.Labeling A B ZeroLevelLabel
  | .nil _, _ =>
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ i ↦ i.elim0
        left_inv := fun _ ↦ funext fun i ↦ i.elim0
        right_inv := fun u ↦ by cases u; rfl }
  | @SchroderPath.up _ j _ tail, hω =>
      (Fin.consEquiv _).symm.trans
        (Equiv.prodCongr (Equiv.refl (A j)) (shiftedLabelEquivZeroSchroderLabelGen A B tail hω))
  | @SchroderPath.down _ j _ tail, hω =>
      (Fin.consEquiv _).symm.trans
        (Equiv.prodCongr (Equiv.refl (B (j + 1)))
          (shiftedLabelEquivZeroSchroderLabelGen A B tail hω))
  | @SchroderPath.longLevel _ j _ tail, hω =>
      match j, tail, hω with
      | 0, tail, hω =>
          ((Fin.consEquiv _).symm.trans
            (Equiv.prodCongr (Equiv.refl PUnit.{u + 1})
              ((Fin.consEquiv _).symm.trans
                (Equiv.prodCongr (Equiv.refl PUnit.{u + 1})
                  (shiftedLabelEquivZeroSchroderLabelGen A B tail hω.2))))).trans
            { toFun := fun ⟨_, _, rest⟩ ↦ (PUnit.unit, rest)
              invFun := fun ⟨_, rest⟩ ↦ (PUnit.unit, PUnit.unit, rest)
              left_inv := fun ⟨u1, u2, _⟩ ↦ by cases u1; cases u2; rfl
              right_inv := fun ⟨u, _⟩ ↦ by cases u; rfl }
      | _ + 1, _, hω => nomatch hω.1

private def schroderZeroLevelEquiv {A B : ℕ → Type u} {L j : ℕ} :
    (Σ ω : {ω : SchroderPath L j 0 // ω.IsZeroSchroder}, ω.1.Labeling A B ZeroLevelLabel) ≃
    LabeledSchroderPath A B ZeroLevelLabel L j 0 where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y :=
    ⟨⟨y.1, by
      have hz : ∀ {L' j' l' : ℕ} (ω : SchroderPath L' j' l'),
          ω.Labeling A B ZeroLevelLabel → ω.IsZeroSchroder := by
        intro L' j' l' ω ξ
        induction ω with
        | nil _ => exact trivial
        | up _ ih => exact ih ξ.2
        | down _ ih => exact ih ξ.2
        | @longLevel _ j'' _ _ ih =>
          rcases j'' with _ | j''
          · exact ⟨rfl, ih ξ.2⟩
          · exact nomatch ξ.1
      exact hz y.1 y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev LabeledShiftedDyck (A B : ℕ → Type u) (n : ℕ) : Type u :=
  Σ d : DyckPath (2 * n) 1 1,
    ∀ i : Fin (2 * n), ShiftedDyckStepLabel A B (d.1.height i.castSucc) (d.1.step i)

private def labeledAlmostDyckEquivShifted (A B : ℕ → Type u) (n : ℕ) :
    LabeledAlmostDyckPath A B n ≃ LabeledShiftedDyck A B n :=
  Equiv.sigmaCongr (almostDyckEquivDyckShift n) fun ω ↦
    Equiv.piCongrRight fun i ↦
      Equiv.cast (congrArg₂ (ShiftedDyckStepLabel A B)
        (almostDyckEquivDyckShift_height n ω i.castSucc).symm
        (almostDyckEquivDyckShift_step n ω i).symm)

private theorem zeroSchroderToDyckShiftGen_dyckShift (n : ℕ) (d : DyckPath (2 * n) 1 1) :
    zeroSchroderToDyckShiftGen (dyckShiftEquivZeroSchroder (2 * n) 0 d).1
      (dyckShiftEquivZeroSchroder (2 * n) 0 d).2 = d :=
  (dyckShiftEquivZeroSchroder (2 * n) 0).symm_apply_apply d

private def labeledShiftedEquivZeroSchroder (A B : ℕ → Type u) (n : ℕ) :
    LabeledShiftedDyck A B n ≃ LabeledSchroderPath A B ZeroLevelLabel (2 * n) 0 0 :=
  ((Equiv.sigmaCongr (dyckShiftEquivZeroSchroder (2 * n) 0) fun d ↦
    (Equiv.piCongrRight fun i ↦
      Equiv.cast (congrArg₂ (ShiftedDyckStepLabel A B)
        (congrArg (fun x : DyckPath (2 * n) 1 1 ↦ x.1.height i.castSucc)
          (zeroSchroderToDyckShiftGen_dyckShift n d)).symm
        (congrArg (fun x : DyckPath (2 * n) 1 1 ↦ x.1.step i)
          (zeroSchroderToDyckShiftGen_dyckShift n d)).symm)).trans
    (shiftedLabelEquivZeroSchroderLabelGen A B
      (dyckShiftEquivZeroSchroder (2 * n) 0 d).1
      (dyckShiftEquivZeroSchroder (2 * n) 0 d).2)).trans schroderZeroLevelEquiv)

/-- Canonical bijection between `(𝒜, ℬ)`-labeled almost-Dyck paths of length `2n` and
`(𝒜, ℬ, ZeroLevelLabel)`-labeled Schröder paths of length `2n` (§6.0, L6987--7005). -/
def labeledAlmostDyckEquivLabeledSchroder (A B : ℕ → Type u) (n : ℕ) :
    LabeledAlmostDyckPath A B n ≃ LabeledSchroderPath A B ZeroLevelLabel (2 * n) 0 0 :=
  (labeledAlmostDyckEquivShifted A B n).trans (labeledShiftedEquivZeroSchroder A B n)

private theorem shiftedLabelEquivGen_weight {R : Type*} [CommMonoid R] {A B : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R) {L j l : ℕ} :
    ∀ (ω : SchroderPath L j l) (hω : ω.IsZeroSchroder)
      (ξ : ∀ i : Fin L,
        ShiftedDyckStepLabel A B
          ((zeroSchroderToDyckShiftGen ω hω).1.height i.castSucc)
          ((zeroSchroderToDyckShiftGen ω hω).1.step i)),
      (∏ i : Fin L,
        shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg
          ((zeroSchroderToDyckShiftGen ω hω).1.height i.castSucc)
          ((zeroSchroderToDyckShiftGen ω hω).1.step i) (ξ i)) =
      ω.labeledWeight wtA wtB
        (fun h ↦ match h with | 0 => fun _ ↦ wtFallZero * wtRiseNeg | _ + 1 => PEmpty.elim)
        (shiftedLabelEquivZeroSchroderLabelGen A B ω hω ξ)
  | .nil j, hω, ξ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      change 1 = (SchroderPath.nil j).labeledWeight wtA wtB _ PUnit.unit
      rw [SchroderPath.labeledWeight_nil]
  | @SchroderPath.up _ j _ tail, hω, ξ => by
      rw [Fin.prod_univ_succ]
      change wtA j (ξ 0) * _ =
        (SchroderPath.up tail).labeledWeight wtA wtB _
          (ξ 0, shiftedLabelEquivZeroSchroderLabelGen A B tail hω (fun i ↦ ξ i.succ))
      rw [SchroderPath.labeledWeight_up]
      exact congrArg (wtA j (ξ 0) * ·)
        (shiftedLabelEquivGen_weight wtA wtB wtFallZero wtRiseNeg tail hω (fun i ↦ ξ i.succ))
  | @SchroderPath.down _ j _ tail, hω, ξ => by
      rw [Fin.prod_univ_succ]
      change wtB (j + 1) (ξ 0) * _ =
        (SchroderPath.down tail).labeledWeight wtA wtB _
          (ξ 0, shiftedLabelEquivZeroSchroderLabelGen A B tail hω (fun i ↦ ξ i.succ))
      rw [SchroderPath.labeledWeight_down]
      exact congrArg (wtB (j + 1) (ξ 0) * ·)
        (shiftedLabelEquivGen_weight wtA wtB wtFallZero wtRiseNeg tail hω (fun i ↦ ξ i.succ))
  | @SchroderPath.longLevel _ j _ tail, hω, ξ =>
      match j, tail, hω, ξ with
      | 0, tail, hω, ξ => by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
          change (wtFallZero * wtRiseNeg) * _ =
            (SchroderPath.longLevel tail).labeledWeight wtA wtB _
              (PUnit.unit,
                shiftedLabelEquivZeroSchroderLabelGen A B tail hω.2 (fun i ↦ ξ i.succ.succ))
          rw [SchroderPath.labeledWeight_longLevel]
          exact congrArg ((wtFallZero * wtRiseNeg) * ·)
            (shiftedLabelEquivGen_weight wtA wtB wtFallZero wtRiseNeg tail hω.2
              (fun i ↦ ξ i.succ.succ))
      | _ + 1, _, hω, _ => nomatch hω.1

/-- **Master T-fraction for labeled almost-Dyck paths** (§6.0 & Theorem 5.4, L6987--7012):
applying `labeledAlmostDyckEquivLabeledSchroder` and `flajolet_labeled_schroder_tFraction` expresses
the generating series of `(𝒜, ℬ)`-labeled almost-Dyck paths as a T-fraction with `δ₁ = c_{0,0}` and
`δ_k = 0` for `k ≥ 2`. -/
theorem flajolet_labeled_almostDyck_tFraction {R : Type*} [CommRing R]
    (A B : ℕ → Type u) [∀ h, Fintype (A h)] [∀ h, Fintype (B h)]
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtFallZero wtRiseNeg : R) :
    (PowerSeries.mk fun n ↦
      ∑ p : LabeledAlmostDyckPath A B n,
        labeledAlmostDyckWeight wtA wtB wtFallZero wtRiseNeg p) =
      tFraction
        (fun k ↦ (∑ x : A (k - 1), wtA (k - 1) x) * (∑ y : B k, wtB k y))
        (fun k ↦ if k = 1 then wtFallZero * wtRiseNeg else 0) := by
  let wtC : ∀ h, ZeroLevelLabel.{u} h → R :=
    fun h ↦ match h with | 0 => fun _ ↦ wtFallZero * wtRiseNeg | _ + 1 => PEmpty.elim
  have hsch := flajolet_labeled_schroder_tFraction A B ZeroLevelLabel.{u} wtA wtB wtC
  have hδ : ∀ k, (∑ z : ZeroLevelLabel.{u} (k + 1 - 1), wtC (k + 1 - 1) z) =
      (if k + 1 = 1 then wtFallZero * wtRiseNeg else 0) := by
    intro k
    rw [Nat.add_sub_cancel]
    cases k with
    | zero =>
      change (∑ _ : PUnit.{u + 1}, wtFallZero * wtRiseNeg) = wtFallZero * wtRiseNeg
      simp
    | succ k' =>
      change (∑ e : PEmpty.{u + 1}, PEmpty.elim e) = 0
      simp
  have htfrac : tFraction (fun k ↦ (∑ x : A (k - 1), wtA (k - 1) x) * (∑ y : B k, wtB k y))
      (fun k ↦ ∑ z : ZeroLevelLabel.{u} (k - 1), wtC (k - 1) z) =
      tFraction (fun k ↦ (∑ x : A (k - 1), wtA (k - 1) x) * (∑ y : B k, wtB k y))
      (fun k ↦ if k = 1 then wtFallZero * wtRiseNeg else 0) :=
    tFraction_congr (fun _ ↦ rfl) hδ
  rw [htfrac] at hsch
  rw [← hsch]
  ext n
  simp only [coeff_mk]
  have hstep1 :
      (∑ p : LabeledAlmostDyckPath A B n,
        labeledAlmostDyckWeight wtA wtB wtFallZero wtRiseNeg p) =
      ∑ q : LabeledShiftedDyck A B n,
        ∏ i : Fin (2 * n),
          shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg
            (q.1.1.height i.castSucc) (q.1.1.step i) (q.2 i) := by
    rw [← Equiv.sum_comp (labeledAlmostDyckEquivShifted A B n)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact (shiftedDyckStepWeight_cast wtA wtB wtFallZero wtRiseNeg
      (almostDyckEquivDyckShift_height n p.1 i.castSucc).symm
      (almostDyckEquivDyckShift_step n p.1 i).symm (p.2 i)).symm
  have hstep2 :
      (∑ q : LabeledShiftedDyck A B n,
        ∏ i : Fin (2 * n),
          shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg
            (q.1.1.height i.castSucc) (q.1.1.step i) (q.2 i)) =
      ∑ r : LabeledSchroderPath A B ZeroLevelLabel (2 * n) 0 0,
        r.1.labeledWeight wtA wtB wtC r.2 := by
    rw [← Equiv.sum_comp (labeledShiftedEquivZeroSchroder A B n)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let z := dyckShiftEquivZeroSchroder (2 * n) 0 q.1
    have hcast_prod :
        (∏ i : Fin (2 * n),
          shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg
            (q.1.1.height i.castSucc) (q.1.1.step i) (q.2 i)) =
        ∏ i : Fin (2 * n),
          shiftedDyckStepWeight wtA wtB wtFallZero wtRiseNeg
            ((zeroSchroderToDyckShiftGen z.1 z.2).1.height i.castSucc)
            ((zeroSchroderToDyckShiftGen z.1 z.2).1.step i)
            (cast (congrArg₂ (ShiftedDyckStepLabel A B)
              (congrArg (fun x : DyckPath (2 * n) 1 1 ↦ x.1.height i.castSucc)
                (zeroSchroderToDyckShiftGen_dyckShift n q.1)).symm
              (congrArg (fun x : DyckPath (2 * n) 1 1 ↦ x.1.step i)
                (zeroSchroderToDyckShiftGen_dyckShift n q.1)).symm) (q.2 i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (shiftedDyckStepWeight_cast wtA wtB wtFallZero wtRiseNeg
        (congrArg (fun x : DyckPath (2 * n) 1 1 ↦ x.1.height i.castSucc)
          (zeroSchroderToDyckShiftGen_dyckShift n q.1)).symm
        (congrArg (fun x : DyckPath (2 * n) 1 1 ↦ x.1.step i)
          (zeroSchroderToDyckShiftGen_dyckShift n q.1)).symm (q.2 i)).symm
    rw [hcast_prod]
    exact shiftedLabelEquivGen_weight wtA wtB wtFallZero wtRiseNeg z.1 z.2 _
  exact hstep1.trans hstep2

/-! ### Catalan enumerations (`|𝒟_{2n}| = C_n` and `|𝒟^\sharp_{2n}| = |𝒮^0_{2n}| = C_{n+1}`) -/

/-- The number of Dyck paths of length `2n` (`DyckPath (2 * n) 0 0`) is the `n`-th Catalan number
`catalan n`. -/
theorem card_dyckPath_two_mul (n : ℕ) :
    Fintype.card (DyckPath (2 * n) 0 0) = catalan n := by
  have hs := flajolet_dyck_sFraction (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ))
  have hw : ∀ m (d : DyckPath (2 * m) 0 0),
      motzkinWeight3 (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) (fun _ ↦ 0) d.1 = 1 := fun m d ↦ by
    rw [motzkinWeight3_one_left, MotzkinPath.weight_eq_prod]
    refine Finset.prod_eq_one fun t _ ↦ ?_
    cases hst : d.1.step t with
    | up => simp
    | down => simp
    | level => exact absurd hst ((MotzkinPath.isDyck_iff d.1).mp d.2 t)
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  let Cℤ : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries
  have hcat_eq : Cℤ ^ 2 * X + 1 = Cℤ := by
    have hm := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
    simpa [Cℤ, map_pow] using hm
  have hcat_shift : ∀ k : ℕ,
      (1 - C (0 : ℤ) * X - C (1 : ℤ) * X * Cℤ) * Cℤ = 1 := fun _ ↦ by
    simp only [map_zero, zero_mul, sub_zero, map_one, one_mul]
    linear_combination -hcat_eq
  have hcat_sfrac : Cℤ = sFraction (fun _ ↦ (1 : ℤ)) := by
    have h := eq_tFraction_of_shift (α := fun _ ↦ (1 : ℤ)) (δ := fun _ ↦ 0) (F := fun _ ↦ Cℤ)
      hcat_shift
    simpa using h
  have heq : (PowerSeries.mk fun m ↦ (Fintype.card (DyckPath (2 * m) 0 0) : ℤ)) = Cℤ :=
    hs.trans hcat_sfrac.symm
  have hcoeff : ((Fintype.card (DyckPath (2 * n) 0 0) : ℕ) : ℤ) = (catalan n : ℤ) := by
    simpa [coeff_mk, Cℤ, coeff_map, catalanSeries_coeff] using congrArg (coeff n) heq
  exact Int.ofNat_inj.mp hcoeff

/-- **Section 6.1 Remark 2** (L7359--7364): the number of almost-Dyck paths of length `2n` is
`C_{n+1}` (`catalan (n + 1)`). -/
theorem card_almostDyckPath (n : ℕ) :
    Fintype.card (AlmostDyckPath n) = catalan (n + 1) := by
  rw [Fintype.card_congr (almostDyckEquivDyckSucc n), show 2 * n + 2 = 2 * (n + 1) by omega,
    card_dyckPath_two_mul]

/-- **Section 6.1 Remark 2** (L7365--7375): the number of 0-Schröder paths of length `2n` is
`C_{n+1}` (`catalan (n + 1)`). -/
theorem card_zeroSchroderPath (n : ℕ) :
    Fintype.card (ZeroSchroderPath n) = catalan (n + 1) := by
  rw [Fintype.card_congr (almostDyckEquivZeroSchroder n).symm, card_almostDyckPath]

end

end Papers.arxiv_2212_07232
