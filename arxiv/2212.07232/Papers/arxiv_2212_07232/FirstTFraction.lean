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

public import Papers.arxiv_2212_07232.FirstBijection

/-!
# First Family of Continued Fractions for D-Permutations

Formalization of the first family of T-, S-, and J-type continued fractions for D-permutations
from Deb and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms.
-/

namespace Papers.arxiv_2212_07232
open Combinatorics Equiv PowerSeries
public section

/-- 1-indexed sequence alternating `oddTerm k` at `2k + 1` and `evenTerm k` at `2k + 2`. -/
def paritySeq {R : Type*} [Zero R] (oddTerm evenTerm : ℕ → R) : ℕ → R
  | 0 => 0 | m + 1 => if Even m then oddTerm (m / 2) else evenTerm (m / 2)
/-- Odd-index evaluation of `paritySeq`. -/
@[simp] theorem paritySeq_odd {R : Type*} [Zero R] (o e : ℕ → R) (k : ℕ) :
    paritySeq o e (2 * k + 1) = o k := by simp [paritySeq, show 2 * k / 2 = k by omega]
/-- Even-index evaluation of `paritySeq`. -/
@[simp] theorem paritySeq_even {R : Type*} [Zero R] (o e : ℕ → R) (k : ℕ) :
    paritySeq o e (2 * k + 2) = e k := by
  change paritySeq o e ((2 * k + 1) + 1) = _; simp [paritySeq,
    Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, show (2 * k + 1) / 2 = k by omega]
private theorem paritySeq_congr {R : Type*} [Zero R] {o₁ e₁ o₂ e₂ : ℕ → R} (ho : ∀ k, o₁ k = o₂ k)
    (he : ∀ k, e₁ k = e₂ k) (m : ℕ) : paritySeq o₁ e₁ (m + 1) = paritySeq o₂ e₂ (m + 1) := by
  dsimp only [paritySeq]; split_ifs <;> [exact ho _; exact he _]
/-- Partial-denominator sequence `δ_1 = zₑ * zₒ`, `δ_n = 0` (`n ≥ 2`) of the first T-fraction. -/
def firstDelta {R : Type*} [CommRing R] (zₑ zₒ : R) : ℕ → R | 1 => zₑ * zₒ | _ => 0
/-- Evaluation of `firstDelta` at index `1`. -/
@[simp] theorem firstDelta_one {R : Type*} [CommRing R] (zₑ zₒ : R) :
    firstDelta zₑ zₒ 1 = zₑ * zₒ := by simp [firstDelta]
/-- Vanishing of `firstDelta` at indices `k + 2`. -/
@[simp] theorem firstDelta_add_two {R : Type*} [CommRing R] (zₑ zₒ : R) (k : ℕ) :
    firstDelta zₑ zₒ (k + 2) = 0 := by simp [firstDelta]
private theorem tFraction_delta_zero {R : Type*} [CommRing R] {α : ℕ → R} {zₑ zₒ : R}
    (hz : zₑ * zₒ = 0) : tFraction α (firstDelta zₑ zₒ) = sFraction α :=
  sFraction_def α ▸ tFraction_congr (fun _ ↦ rfl) fun | 0 => by simp [hz] | _ + 1 => by simp
private theorem psnestAt_eq_zero_iff_of_fix {N : ℕ} {σ : Perm (Fin N)} {i : Fin N} (hf : σ i = i) :
    (psnestAt σ i = 0 ↔ IsRecordAntirecord σ i) ∧
      (psnestAt σ i ≠ 0 ↔ IsNeitherRecordAntirecord σ i) := by
  have hrec : psnestAt σ i = 0 ↔ IsRecord σ i := by
    rw [psnestAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, isRecord_iff]
    refine ⟨fun h j hji ↦ ?_, fun h j _ ⟨hji, hgt⟩ ↦ lt_asymm (hf ▸ h j hji) hgt⟩; rw [hf]
    by_contra hn; exact h (Finset.mem_univ j) ⟨hji, lt_of_le_of_ne (not_lt.mp hn)
      fun heq ↦ ne_of_lt hji (σ.injective (heq.symm.trans hf.symm))⟩
  have ho := fixedPt_isNeither_or_isRecordAntirecord σ hf
  have h1 := (isRecordAntirecord_iff σ i).mp; have h2 := (isNeitherRecordAntirecord_iff σ i).mp
  exact ⟨hrec.trans ⟨fun h ↦ ho.resolve_left fun h' ↦ (h2 h').1 h, fun h ↦ (h1 h).1⟩,
    (not_congr hrec).trans ⟨fun h ↦ ho.resolve_right fun h' ↦ h (h1 h').1, fun h ↦ (h2 h).1⟩⟩

section MasterTFraction
variable {R : Type*} [CommRing R]
/-- Partial-numerator sequence `α_1, α_2, ...` of the first master T-fraction. -/
def firstMasterAlpha (a b c d : ℕ → ℕ → R) (e f : ℕ → R) : ℕ → R := paritySeq
  (fun k ↦ (∑ ξ ∈ Finset.range (k + 1), a (k - ξ) ξ) * (∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ))
  fun k ↦ (e (k + 1) + ∑ ξ ∈ Finset.range (k + 1), c (k - ξ) ξ) *
    (f (k + 1) + ∑ ξ ∈ Finset.range (k + 1), d (k - ξ) ξ)
/-- Partial-denominator sequence `δ_1, δ_2, ...` of the first master T-fraction. -/
def firstMasterDelta (e f : ℕ → R) : ℕ → R := firstDelta (e 0) (f 0)
/-- Odd-index evaluation of `firstMasterAlpha`. -/
@[simp] theorem firstMasterAlpha_odd (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (k : ℕ) :
    firstMasterAlpha a b c d e f (2 * k + 1) = (∑ ξ ∈ Finset.range (k + 1), a (k - ξ) ξ) *
      (∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ) := paritySeq_odd _ _ k
/-- Even-index evaluation of `firstMasterAlpha`. -/
@[simp] theorem firstMasterAlpha_even (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (k : ℕ) :
    firstMasterAlpha a b c d e f (2 * k + 2) =
      (e (k + 1) + ∑ ξ ∈ Finset.range (k + 1), c (k - ξ) ξ) *
        (f (k + 1) + ∑ ξ ∈ Finset.range (k + 1), d (k - ξ) ξ) := paritySeq_even _ _ k
/-- Evaluation of `firstMasterDelta` at index `1`. -/
@[simp] theorem firstMasterDelta_one (e f : ℕ → R) :
    firstMasterDelta e f 1 = e 0 * f 0 := by simp [firstMasterDelta]
/-- Vanishing of `firstMasterDelta` at indices `k + 2`. -/
@[simp] theorem firstMasterDelta_add_two (e f : ℕ → R) (k : ℕ) :
    firstMasterDelta e f (k + 2) = 0 := by simp [firstMasterDelta]
private def sixWayFactor {N : ℕ} (fV fP fF fR fE fO : Fin N → R) (σ : Perm (Fin N)) (i : Fin N) :
    R := if IsCycleValley σ i then fV i else if IsCyclePeak σ i then fP i else
  if IsCycleDoubleFall σ i then fF i else if IsCycleDoubleRise σ i then fR i else
  if IsEvenPos i then fE i else fO i
omit [CommRing R] in
private theorem sixWay_eval {N : ℕ} (fV fP fF fR fE fO : Fin N → R) (σ : Perm (Fin N)) (i : Fin N) :
    (IsCycleValley σ i → sixWayFactor fV fP fF fR fE fO σ i = fV i) ∧
    (IsCyclePeak σ i → sixWayFactor fV fP fF fR fE fO σ i = fP i) ∧
    (IsCycleDoubleFall σ i → sixWayFactor fV fP fF fR fE fO σ i = fF i) ∧
    (IsCycleDoubleRise σ i → sixWayFactor fV fP fF fR fE fO σ i = fR i) ∧
    (σ i = i → sixWayFactor fV fP fF fR fE fO σ i = if IsEvenPos i then fE i else fO i) := by
  simp only [sixWayFactor, isCycleValley_iff, isCyclePeak_iff, isCycleDoubleFall_iff,
    isCycleDoubleRise_iff, Fin.lt_def, Fin.ext_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    (split_ifs <;> first | rfl | (exfalso; omega))
private theorem prod_sixWayFactor {N : ℕ} (σ : Perm (Fin N)) (fV fP fF fR fE fO : Fin N → R) :
    (∏ i : Fin N, sixWayFactor fV fP fF fR fE fO σ i) = (∏ i ∈ cvalSet σ, fV i) *
      (∏ i ∈ cpeakSet σ, fP i) * (∏ i ∈ cdfallSet σ, fF i) * (∏ i ∈ cdriseSet σ, fR i) *
      (∏ i ∈ evenFixSet σ, fE i) * (∏ i ∈ oddFixSet σ, fO i) := by
  have hp (S : Finset (Fin N)) (f : Fin N → R) :
      (∏ i ∈ S, f i) = ∏ i : Fin N, if i ∈ S then f i else 1 := by simp [Finset.prod_ite_mem]
  rw [hp (cvalSet σ), hp (cpeakSet σ), hp (cdfallSet σ), hp (cdriseSet σ), hp (evenFixSet σ),
    hp (oddFixSet σ)]; simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [sixWayFactor, mem_cvalSet, mem_cpeakSet,
    mem_cdfallSet, mem_cdriseSet, mem_evenFixSet, mem_oddFixSet, ← not_isEvenPos_iff_isOddPos,
    isCycleValley_iff, isCyclePeak_iff, isCycleDoubleFall_iff, isCycleDoubleRise_iff]
  rcases lt_trichotomy (σ i) i with hc | hc | hc
  · rcases lt_or_gt_of_ne (fun h ↦ ne_of_lt hc (σ.symm_apply_eq.mp h).symm) with ha | ha <;>
      simp [ha, hc, not_lt_of_gt ha, not_lt_of_gt hc, ne_of_lt hc]
  · by_cases hep : IsEvenPos i <;> simp only [hc, σ.symm_apply_eq.mpr hc.symm, lt_irrefl, hep,
      true_and, and_self, ↓reduceIte, mul_one, one_mul] <;> simp
  · rcases lt_or_gt_of_ne (fun h ↦ ne_of_gt hc (σ.symm_apply_eq.mp h).symm) with ha | ha <;>
      simp [ha, hc, not_lt_of_gt ha, not_lt_of_gt hc, ne_of_gt hc]
private def firstMasterWtA (a c : ℕ → ℕ → R) (e : ℕ → R) (h : ℕ) (ξ : FirstRiseLabel h) : R :=
  if Even h then a (h / 2 - ξ.val) ξ.val else if ξ.val < (h + 1) / 2 then c (h / 2 - ξ.val) ξ.val
  else e ((h + 1) / 2)
omit [CommRing R] in
private theorem firstMasterWtA_even (a c : ℕ → ℕ → R) (e : ℕ → R) {h r : ℕ} (hr : h = r + r)
    {ξ : FirstRiseLabel h} {v : ℕ} (hv : ξ.val = v) :
    firstMasterWtA a c e h ξ = a (r - v) v := by
  have he : Even h := ⟨r, hr⟩
  have h1 : h / 2 = r := by omega
  rw [firstMasterWtA]; simp only [he, ↓reduceIte]; rw [hv, h1]
omit [CommRing R] in
private theorem firstMasterWtA_odd (a c : ℕ → ℕ → R) (e : ℕ → R) {h r : ℕ} (hr : h = 2 * r + 1)
    {ξ : FirstRiseLabel h} {v : ℕ} (hv : ξ.val = v) :
    firstMasterWtA a c e h ξ = if v < r + 1 then c (r - v) v else e (r + 1) := by
  have ho : ¬ Even h := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
  have h1 : h / 2 = r := by omega
  have h2 : (h + 1) / 2 = r + 1 := by omega
  rw [firstMasterWtA]; simp only [ho, ↓reduceIte]; rw [hv, h1, h2]
private def firstMasterWtB (b d : ℕ → ℕ → R) (f : ℕ → R) : ∀ h : ℕ, FirstFallLabel h → R
  | 0, x => x.elim0
  | m + 1, ξ => if Even (m + 1) then (if ξ.val < (m + 1) / 2 then d (m / 2 - ξ.val) ξ.val else
      f ((m + 1) / 2)) else b (m / 2 - ξ.val) ξ.val
omit [CommRing R] in
private theorem firstMasterWtB_even (b d : ℕ → ℕ → R) (f : ℕ → R) {m r : ℕ} (hr : m + 1 = r + r)
    {ξ : FirstFallLabel (m + 1)} {v : ℕ} (hv : ξ.val = v) :
    firstMasterWtB b d f (m + 1) ξ = if v < r then d (r - 1 - v) v else f r := by
  have he : Even (m + 1) := ⟨r, hr⟩
  have h1 : (m + 1) / 2 = r := by omega
  have h2 : m / 2 = r - 1 := by omega
  rw [firstMasterWtB]; simp only [he, ↓reduceIte]; rw [hv, h1, h2]
omit [CommRing R] in
private theorem firstMasterWtB_odd (b d : ℕ → ℕ → R) (f : ℕ → R) {m r : ℕ}
    (hr : m + 1 = 2 * r + 1) {ξ : FirstFallLabel (m + 1)} {v : ℕ} (hv : ξ.val = v) :
    firstMasterWtB b d f (m + 1) ξ = b (r - v) v := by
  have ho : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
  have h1 : m / 2 = r := by omega
  rw [firstMasterWtB]; simp only [ho, ↓reduceIte]; rw [hv, h1]
private theorem flajolet_firstMaster_tFraction_aux (a b c d : ℕ → ℕ → R) (e f : ℕ → R) :
    (PowerSeries.mk fun n ↦ ∑ p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n,
      labeledAlmostDyckWeight (firstMasterWtA a c e) (firstMasterWtB b d f) (f 0) (e 0) p) =
      tFraction (firstMasterAlpha a b c d e f) (firstMasterDelta e f) := by
  have hs {m k : ℕ} (hm : m = k) (g : ℕ → R) (z : R) :
      (∑ ξ : Fin (m + 1), if ξ.val < k then g ξ.val else z) = z + ∑ ξ ∈ Finset.range k, g ξ := by
    subst hm; rw [Fin.sum_univ_castSucc, add_comm]; simp [Fin.sum_univ_eq_sum_range]
  have hr {m k : ℕ} (hm : m = k) (g : ℕ → R) : (∑ ξ : Fin (m + 1), g ξ.val) =
      ∑ ξ ∈ Finset.range (k + 1), g ξ := hm ▸ Fin.sum_univ_eq_sum_range g _
  rw [flajolet_labeled_almostDyck_tFraction]
  refine tFraction_congr (fun m ↦ ?_) fun | 0 => by simp [mul_comm] | _ + 1 => by simp
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + 1 - 1 = 2 * k by omega, show k + k + 1 = 2 * k + 1 by omega,
      firstMasterAlpha_odd]; simp only [firstMasterWtA, firstMasterWtB,
      show Even (2 * k) from ⟨k, by ring⟩, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩,
      show 2 * k / 2 = k by omega, ↓reduceIte]
    exact congrArg₂ (· * ·) (hr (by omega) fun x ↦ a (k - x) x)
      (hr (by omega) fun x ↦ b (k - x) x)
  · rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
      firstMasterAlpha_even]; simp only [firstMasterWtA, firstMasterWtB, Nat.not_even_iff_odd.mpr
      ⟨k, rfl⟩, show Even (2 * k + 2) from ⟨k + 1, by ring⟩, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 2) / 2 = k + 1 by omega, ↓reduceIte]
    exact congrArg₂ (· * ·) (hs (by omega) (fun x ↦ c (k - x) x) (e (k + 1)))
      (hs (by omega) (fun x ↦ d (k - x) x) (f (k + 1)))
private theorem firstRiseCast_val {h : ℤ} {b : Bool} {m : ℕ}
    (hh : (h + 1).toNat = m + 1) (hb : b = true)
    (x : AlmostDyckStepLabel FirstRiseLabel FirstFallLabel h b) :
    (almostDyckRiseCast hh hb x : FirstRiseLabel m).val = firstStepLabelVal x := by
  subst hb
  have aux : ∀ {k : ℕ} (hk : k = m + 1)
      (y : ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel k .up),
      (cast (congrArg₂ (ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel)
        hk (rfl : MotzkinStep.up = .up)) y : FirstRiseLabel m).val =
        shiftedFirstStepLabelVal true k y := by
    rintro k rfl y; rfl
  exact aux hh x
private theorem firstFallCast_val {h : ℤ} {b : Bool} {m : ℕ}
    (hh : (h + 1).toNat = m + 2) (hb : b = false)
    (x : AlmostDyckStepLabel FirstRiseLabel FirstFallLabel h b) :
    (almostDyckFallCast hh hb x : FirstFallLabel (m + 1)).val = firstStepLabelVal x := by
  subst hb
  have aux : ∀ {k : ℕ} (hk : k = m + 2)
      (y : ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel k .down),
      (cast (congrArg₂ (ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel)
        hk (rfl : MotzkinStep.down = .down)) y : FirstFallLabel (m + 1)).val =
        shiftedFirstStepLabelVal false k y := by
    rintro k rfl y; rfl
  exact aux hh x
private abbrev dpH {n : ℕ} (σ : DPerm n) := almostDyckHeight (dpermStep σ)
private theorem firstMaster_tFraction_bridge (P : ℕ → R) (a b c d : ℕ → ℕ → R) (e f : ℕ → R)
    (equiv : ∀ n, DPerm n ≃ LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n)
    (cV nV cP nP cF nF cR nR ξ : ∀ {n : ℕ}, DPerm n → Fin (2 * n) → ℕ)
    (lbl : ∀ {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)),
      AlmostDyckStepLabel FirstRiseLabel FirstFallLabel (dpH σ i.castSucc) (dpermStep σ i))
    (hP : ∀ n, P n = ∑ σ : DPerm n, (∏ i ∈ cvalSet σ.1, a (cV σ i) (nV σ i)) *
      (∏ i ∈ cpeakSet σ.1, b (cP σ i) (nP σ i)) * (∏ i ∈ cdfallSet σ.1, c (cF σ i) (nF σ i)) *
      (∏ i ∈ cdriseSet σ.1, d (cR σ i) (nR σ i)) * (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
      (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i)))
    (hwt : ∀ {n : ℕ} (σ : DPerm n), labeledAlmostDyckWeight (firstMasterWtA a c e)
      (firstMasterWtB b d f) (f 0) (e 0) (equiv n σ) = ∏ i : Fin (2 * n), almostDyckStepWeight
        (firstMasterWtA a c e) (firstMasterWtB b d f) (f 0) (e 0) _ _ (lbl σ i))
    (hval : ∀ {n : ℕ} (σ : DPerm n) i, firstStepLabelVal (lbl σ i) = ξ σ i)
    (hfix : ∀ {n : ℕ} (σ : DPerm n) i, σ.1 i = i → ξ σ i = psnestAt σ.1 i)
    (hv : ∀ {n : ℕ} (σ : DPerm n) i, IsCycleValley σ.1 i → dpermStep σ i = true →
      ceilHalf (dpH σ i.succ - 1) - (ξ σ i : ℤ) = (cV σ i : ℤ) ∧ ξ σ i = nV σ i)
    (hp : ∀ {n : ℕ} (σ : DPerm n) i, IsCyclePeak σ.1 i → dpermStep σ i = false →
      ceilHalf (dpH σ i.succ) - (ξ σ i : ℤ) = (cP σ i : ℤ) ∧ ξ σ i = nP σ i)
    (hf_iff : ∀ {n : ℕ} (σ : DPerm n) i, dpermStep σ i = true → Even (dpH σ i.succ) →
      ((σ.1 i = i ∧ IsEvenPos i) ↔ (ξ σ i : ℤ) = ceilHalf (dpH σ i.succ - 1)) ∧
      (IsCycleDoubleFall σ.1 i ↔ (ξ σ i : ℤ) ≠ ceilHalf (dpH σ i.succ - 1)) ∧
      (IsCycleDoubleFall σ.1 i → ceilHalf (dpH σ i.succ - 1) - (ξ σ i : ℤ) = (cF σ i : ℤ) + 1 ∧
        ξ σ i = nF σ i))
    (hr_iff : ∀ {n : ℕ} (σ : DPerm n) i, dpermStep σ i = false → Odd (dpH σ i.succ) →
      ((σ.1 i = i ∧ IsOddPos i) ↔ (ξ σ i : ℤ) = ceilHalf (dpH σ i.succ)) ∧
      (IsCycleDoubleRise σ.1 i ↔ (ξ σ i : ℤ) ≠ ceilHalf (dpH σ i.succ)) ∧
      (IsCycleDoubleRise σ.1 i → ceilHalf (dpH σ i.succ) - (ξ σ i : ℤ) = (cR σ i : ℤ) + 1 ∧
        ξ σ i = nR σ i)) :
    (PowerSeries.mk P) = tFraction (firstMasterAlpha a b c d e f) (firstMasterDelta e f) := by
  rw [← flajolet_firstMaster_tFraction_aux a b c d e f]; ext n
  simp only [coeff_mk, hP, ← Equiv.sum_comp (equiv n)]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hwt σ, ← prod_sixWayFactor]; refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm; dsimp [dpH]
  have hge := (isAlmostDyck_dpermStep σ).1 i.castSucc
  have hge1 := (isAlmostDyck_dpermStep σ).1 i.succ
  have hstep := almostDyckHeight_castSucc_succ (dpermStep σ) i
  set H := almostDyckHeight (dpermStep σ); set s := lbl σ i; have hsval := hval σ i
  have hev6 := sixWay_eval (fun j ↦ a (cV σ j) (nV σ j)) (fun j ↦ b (cP σ j) (nP σ j))
    (fun j ↦ c (cF σ j) (nF σ j)) (fun j ↦ d (cR σ j) (nR σ j))
    (fun j ↦ e (psnestAt σ.1 j)) (fun j ↦ f (psnestAt σ.1 j)) σ.1 i
  by_cases hbf : dpermStep σ i = false
  · have hb : dpermStep σ i = false := hbf
    rw [hb] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    rcases hm : (H i.castSucc + 1).toNat with _ | _ | m'; · omega
    · obtain ⟨ho, hr⟩ := (dpermHeight_eq_neg_one_iff σ i).mp (by dsimp only [H] at *; omega)
      have hf := apply_eq_of_isRecordAntirecord σ.1 hr
      rw [almostDyckStepWeight_of_fall_one _ _ _ _ hm hb s, hev6.2.2.2.2 hf]
      simp only [(not_isEvenPos_iff_isOddPos i).mpr ho, ↓reduceIte,
        (psnestAt_eq_zero_iff_of_fix hf).1.mpr hr]
    · have hh1 : H i.succ = (m' : ℕ) := (by omega)
      rw [almostDyckStepWeight_of_fall_add_two _ _ _ _ hm hb s]
      have hy_val : (almostDyckFallCast hm hb s).val = ξ σ i :=
        (firstFallCast_val hm hb s).trans hsval
      rcases Nat.even_or_odd (m' + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hodd : Odd (H i.succ) := ⟨r - 1, by rw [hh1]; omega⟩
        obtain ⟨hfi, hci, hce⟩ := hr_iff σ i hb hodd
        have hlt_y := (almostDyckFallCast hm hb s).isLt
        have hc : ceilHalf (H i.succ) = (r : ℤ) := by rw [hh1, ceilHalf_def]; omega
        rw [firstMasterWtB_even b d f hr hy_val]
        by_cases hlt : ξ σ i < r
        · have hcd := hci.mpr (by rw [hc]; omega); obtain ⟨hcr, hun⟩ := hce hcd; rw [hc] at hcr
          simp only [hlt, ↓reduceIte, hev6.2.2.2.1 hcd]
          rw [show r - 1 - ξ σ i = cR σ i by omega, hun]
        · have heq : ξ σ i = r := by rw [← hy_val] at hlt ⊢; omega
          have hf := (hfi.mpr (by rw [hc, heq])).1
          simp only [hlt, ↓reduceIte, hev6.2.2.2.2 hf,
            (not_isEvenPos_iff_isOddPos i).mpr ((odd_almostDyckHeight_succ_iff _ i).mp hodd)]
          rw [← heq, hfix σ i hf]
      · have hpk := firstLabel_cycle_fall_even σ hb ⟨r, by dsimp only [H] at hh1; rw [hh1]; omega⟩
        obtain ⟨hcr, hln⟩ := hp σ i hpk hb
        rw [show ceilHalf (H i.succ) = (r : ℤ) by rw [hh1, ceilHalf_def]; omega] at hcr
        rw [firstMasterWtB_odd b d f hr hy_val, hev6.2.1 hpk, show r - ξ σ i = cP σ i by omega,
          hln]
  · have hb : dpermStep σ i = true := by cases h : dpermStep σ i <;> simp_all
    rw [hb] at hstep
    simp only [↓reduceIte] at hstep; rcases hm : (H i.castSucc + 1).toNat with _ | h
    · have hh0 : H i.castSucc = -1 := (by omega)
      have he := (not_isOddPos_iff_isEvenPos i).mp (mt (isOddPos_iff i).mp <| by
        simpa [Fin.val_castSucc] using mt (even_almostDyckHeight_iff (dpermStep σ)
          i.castSucc).mpr (by dsimp only [H] at hh0; rw [hh0]; decide))
      have hr := ((isRecord_even_iff σ he).2.1).mp (((isRecord_even_iff σ he).2.2.1).mpr hh0)
      have hf := apply_eq_of_isRecordAntirecord σ.1 hr
      rw [almostDyckStepWeight_of_toNat_zero _ _ _ _ hm s, hev6.2.2.2.2 hf]
      simp only [he, ↓reduceIte, (psnestAt_eq_zero_iff_of_fix hf).1.mpr hr]
    · have hh1 : H i.succ = (h + 1 : ℕ) := (by omega)
      rw [almostDyckStepWeight_of_rise _ _ _ _ hm hb s]
      have hx_val : (almostDyckRiseCast hm hb s).val = ξ σ i :=
        (firstRiseCast_val hm hb s).trans hsval
      rcases Nat.even_or_odd h with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hvl := firstLabel_cycle_rise_odd σ hb ⟨r, by dsimp only [H] at hh1; rw [hh1]; omega⟩
        obtain ⟨hcr, hun⟩ := hv σ i hvl hb
        rw [show ceilHalf (H i.succ - 1) = (r : ℤ) by rw [hh1, ceilHalf_def]; omega] at hcr
        rw [firstMasterWtA_even a c e hr hx_val, hev6.1 hvl, show r - ξ σ i = cV σ i by omega, hun]
      · have hev : Even (H i.succ) := ⟨r + 1, by rw [hh1]; omega⟩
        obtain ⟨hfi, hci, hce⟩ := hf_iff σ i hb hev
        have hlt_x := (almostDyckRiseCast hm hb s).isLt
        have hc : ceilHalf (H i.succ - 1) = (r + 1 : ℤ) := by rw [hh1, ceilHalf_def]; omega
        rw [firstMasterWtA_odd a c e hr hx_val]
        by_cases hlt : ξ σ i < r + 1
        · have hcd := hci.mpr (by rw [hc]; omega); obtain ⟨hcr, hln⟩ := hce hcd; rw [hc] at hcr
          simp only [hlt, ↓reduceIte, hev6.2.2.1 hcd]
          rw [show r - ξ σ i = cF σ i by omega, hln]
        · have heq : ξ σ i = r + 1 := by rw [← hx_val] at hlt ⊢; omega
          have hf := (hfi.mpr (by rw [hc, heq]; push_cast; rfl)).1
          simp only [hlt, ↓reduceIte, hev6.2.2.2.2 hf, (even_almostDyckHeight_succ_iff _ i).mp hev]
          rw [← heq, hfix σ i hf]
/-- Master T-fraction representation of the generating series of `firstMasterPoly`. -/
theorem firstMasterPoly_tFraction (a b c d : ℕ → ℕ → R) (e f : ℕ → R) :
    (PowerSeries.mk fun n ↦ firstMasterPoly a b c d e f n) =
      tFraction (firstMasterAlpha a b c d e f) (firstMasterDelta e f) :=
  firstMaster_tFraction_bridge _ a b c d e f dpermEquivFirstLabeledAlmostDyck
    (fun σ ↦ ucrossAt σ.1) (fun σ ↦ unestAt σ.1) (fun σ ↦ lcrossAt σ.1) (fun σ ↦ lnestAt σ.1)
    (fun σ ↦ lcrossAt σ.1) (fun σ ↦ lnestAt σ.1) (fun σ ↦ ucrossAt σ.1) (fun σ ↦ unestAt σ.1)
    (fun σ ↦ firstLabel σ) (fun σ ↦ dpermFirstStepLabel σ) (firstMasterPoly_def a b c d e f)
    (fun σ ↦ by rw [dpermEquivFirstLabeledAlmostDyck_apply, labeledAlmostDyckWeight_def]; rfl)
    (fun σ i ↦ firstStepLabelVal_dpermFirstStepLabel σ i)
    (fun σ i hf ↦ by simpa only [hf, ↓reduceIte] using firstLabel_eq_nesting σ i)
    (fun σ i hv hr ↦ let h := ((isCycleValley_iff _ i).mp hv).2
      ⟨firstLabel_crossing_rise_odd σ hr (isOddPos_of_lt_apply σ.2 h), by
        simpa only [ne_of_gt h, (not_isEvenPos_iff_isOddPos i).mpr (isOddPos_of_lt_apply σ.2 h),
          ↓reduceIte] using firstLabel_eq_nesting σ i⟩)
    (fun σ i hp hf ↦ let h := ((isCyclePeak_iff _ i).mp hp).2
      ⟨firstLabel_crossing_fall_even σ hf (isEvenPos_of_apply_lt σ.2 h), by
        simpa only [ne_of_lt h, isEvenPos_of_apply_lt σ.2 h, ↓reduceIte] using
          firstLabel_eq_nesting σ i⟩)
    (fun σ i hr hev ↦ let ⟨h1, h2⟩ := firstLabel_cycle_rise_even σ hr hev; ⟨h1, h2, fun hc ↦ ⟨by
      simpa only [hc, ↓reduceIte] using (firstLabel_crossing_rise_even σ hr <|
        (even_almostDyckHeight_succ_iff _ i).mp hev).2, by
      have h := ((isCycleDoubleFall_iff _ i).mp hc).2
      simpa only [ne_of_lt h, isEvenPos_of_apply_lt σ.2 h, ↓reduceIte] using
        firstLabel_eq_nesting σ i⟩⟩)
    fun σ i hf hod ↦ let ⟨h1, h2⟩ := firstLabel_cycle_fall_odd σ hf hod; ⟨h1, h2, fun hc ↦ ⟨by
      simpa only [hc, ↓reduceIte] using (firstLabel_crossing_fall_odd σ hf <|
        (odd_almostDyckHeight_succ_iff _ i).mp hod).2, by
      have h := ((isCycleDoubleRise_iff _ i).mp hc).2; simpa only [ne_of_gt h,
        (not_isEvenPos_iff_isOddPos i).mpr (isOddPos_of_lt_apply σ.2 h), ↓reduceIte] using
        firstLabel_eq_nesting σ i⟩⟩
/-- Variant master T-fraction representation of `firstMasterPolyVariant`. -/
theorem firstMasterPolyVariant_tFraction (a b c d : ℕ → ℕ → R) (e f : ℕ → R) :
    (PowerSeries.mk fun n ↦ firstMasterPolyVariant a b c d e f n) =
      tFraction (firstMasterAlpha a b c d e f) (firstMasterDelta e f) :=
  firstMaster_tFraction_bridge _ a b c d e f dpermEquivAltLabeledAlmostDyck
    (fun σ ↦ lcrossAt' σ.1) (fun σ ↦ lnestAt' σ.1) (fun σ ↦ ucrossAt' σ.1)
    (fun σ ↦ unestAt' σ.1) (fun σ ↦ lcrossAt' σ.1) (fun σ ↦ lnestAt' σ.1)
    (fun σ ↦ ucrossAt' σ.1) (fun σ ↦ unestAt' σ.1) (fun σ ↦ altLabel σ)
    (fun σ ↦ dpermAltStepLabel σ) (firstMasterPolyVariant_def a b c d e f)
    (fun σ ↦ by rw [dpermEquivAltLabeledAlmostDyck_apply, labeledAlmostDyckWeight_def]; rfl)
    (fun σ i ↦ firstStepLabelVal_dpermAltStepLabel σ i)
    (fun σ i hf ↦ by simpa only [hf, ↓reduceIte] using altLabel_eq_nesting' σ i)
    (fun σ i hv hr ↦ ⟨by simpa only [(show ¬ IsCycleDoubleFall σ.1 i from fun hc ↦ lt_asymm
        ((isCycleValley_iff _ i).mp hv).2 ((isCycleDoubleFall_iff _ i).mp hc).2),
        ↓reduceIte, add_zero] using (altLabel_crossing_rise σ hr).2, by
      simpa only [ne_of_gt ((isCycleValley_iff _ i).mp hv).2, (dpermStep_eq_true_iff σ i).mp hr,
        ↓reduceIte] using altLabel_eq_nesting' σ i⟩)
    (fun σ i hp hf ↦ ⟨by simpa only [(show ¬ IsCycleDoubleRise σ.1 i from fun hc ↦ lt_asymm
        ((isCyclePeak_iff _ i).mp hp).2 ((isCycleDoubleRise_iff _ i).mp hc).2),
        ↓reduceIte, add_zero] using (altLabel_crossing_fall σ hf).2, by
      simpa only [ne_of_lt ((isCyclePeak_iff _ i).mp hp).2, (not_isEvenPos_iff_isOddPos _).mpr
        ((dpermStep_eq_false_iff σ i).mp hf), ↓reduceIte] using altLabel_eq_nesting' σ i⟩)
    (fun σ i hr hev ↦ let ⟨h1, h2⟩ := altLabel_cycle_rise_even σ hr hev; ⟨h1, h2, fun hc ↦ ⟨by
      simpa only [hc, ↓reduceIte] using (altLabel_crossing_rise σ hr).2, by
      simpa only [ne_of_lt ((isCycleDoubleFall_iff _ i).mp hc).2, (dpermStep_eq_true_iff σ i).mp
        hr, ↓reduceIte] using altLabel_eq_nesting' σ i⟩⟩)
    fun σ i hf hod ↦ let ⟨h1, h2⟩ := altLabel_cycle_fall_odd σ hf hod; ⟨h1, h2, fun hc ↦ ⟨by
      simpa only [hc, ↓reduceIte] using (altLabel_crossing_fall σ hf).2, by
      simpa only [ne_of_gt ((isCycleDoubleRise_iff _ i).mp hc).2, (not_isEvenPos_iff_isOddPos _).mpr
        ((dpermStep_eq_false_iff σ i).mp hf), ↓reduceIte] using altLabel_eq_nesting' σ i⟩⟩
/-- Equality `Q_n = Q'_n` between the first master polynomial and its variant form. -/
theorem firstMasterPoly_eq_variant (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (n : ℕ) :
    firstMasterPoly a b c d e f n = firstMasterPolyVariant a b c d e f n := by
  simpa only [coeff_mk] using congrArg (coeff n) ((firstMasterPoly_tFraction a b c d e f).trans
    (firstMasterPolyVariant_tFraction a b c d e f).symm)
end MasterTFraction

section PqTFraction
variable {R : Type*} [CommRing R]
/-- Partial-numerator sequence `α_1, α_2, ...` of the `(p, q)`-generalized first T-fraction. -/
def firstPqAlpha (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) :
    ℕ → R := paritySeq
  (fun k ↦ (pm₁ ^ k * x₁ + qm₁ * pqInt pm₁ qm₁ k * u₁) *
    (pp₁ ^ k * y₁ + qp₁ * pqInt pp₁ qp₁ k * v₁))
  fun k ↦ (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂ + sₑ ^ (k + 1) * wₑ) *
    (pp₂ ^ k * y₂ + qp₂ * pqInt pp₂ qp₂ k * v₂ + sₒ ^ (k + 1) * wₒ)
/-- Partial-denominator sequence `δ_1, δ_2, ...` of the `(p, q)`-generalized first T-fraction. -/
abbrev firstPqDelta (zₑ zₒ : R) : ℕ → R := firstDelta zₑ zₒ
/-- Odd-index evaluation of `firstPqAlpha`. -/
@[simp] theorem firstPqAlpha_odd
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (k : ℕ) :
    firstPqAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ (2 * k + 1) =
      (pm₁ ^ k * x₁ + qm₁ * pqInt pm₁ qm₁ k * u₁) *
        (pp₁ ^ k * y₁ + qp₁ * pqInt pp₁ qp₁ k * v₁) := paritySeq_odd _ _ k
/-- Even-index evaluation of `firstPqAlpha`. -/
@[simp] theorem firstPqAlpha_even
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (k : ℕ) :
    firstPqAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ (2 * k + 2) =
      (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂ + sₑ ^ (k + 1) * wₑ) *
        (pp₂ ^ k * y₂ + qp₂ * pqInt pp₂ qp₂ k * v₂ + sₒ ^ (k + 1) * wₒ) := paritySeq_even _ _ k
private def pqWt (p q x u : R) (c m : ℕ) : R := p ^ c * q ^ m * if m = 0 then x else u
private def pqFixWt (z s w : R) (k : ℕ) : R := if k = 0 then z else s ^ k * w
private theorem sum_pqWt (p q x u : R) (k : ℕ) :
    (∑ ξ ∈ Finset.range (k + 1), pqWt p q x u (k - ξ) ξ) = p ^ k * x + q * pqInt p q k * u := by
  rw [Finset.sum_range_succ', add_comm, pqInt_comm, pqInt_def, Finset.mul_sum, Finset.sum_mul]
  simp only [pqWt, Nat.sub_zero, pow_zero, mul_one, ↓reduceIte, Nat.succ_ne_zero]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show k - (j + 1) = k - 1 - j by omega, pow_succ]; ring
private theorem prod_pqWt {N : ℕ} (S : Finset (Fin N)) {C Q₀ Q₁ : Fin N → Prop} [DecidablePred Q₀]
    [DecidablePred Q₁] (cr ne : Fin N → ℕ) (p q x u : R) (hS : ∀ i, i ∈ S ↔ C i)
    (h0 : ∀ i, (C i ∧ ne i = 0) ↔ Q₀ i) (h1 : ∀ i, (C i ∧ ne i ≠ 0) ↔ Q₁ i) :
    (∏ i ∈ S, pqWt p q x u (cr i) (ne i)) = p ^ (∑ i ∈ S, cr i) * q ^ (∑ i ∈ S, ne i) *
      x ^ (Finset.univ.filter Q₀).card * u ^ (Finset.univ.filter Q₁).card := by
  simp only [pqWt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]; congr 2
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ ne i = 0),
    Finset.prod_eq_pow_card (b := x) (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]),
    Finset.prod_eq_pow_card (b := u) (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])]
  congr 2 <;> exact congrArg Finset.card (Finset.ext fun i ↦ by simp [hS i, h0 i, h1 i])
private theorem prod_fixSet_pqFixWt {N : ℕ} (σ : Perm (Fin N)) (S : Finset (Fin N))
    (Par : Fin N → Prop) [DecidablePred Par] (z s w : R) (hS : ∀ i, i ∈ S ↔ σ i = i ∧ Par i) :
    (∏ i ∈ S, pqFixWt z s w (psnestAt σ i)) = s ^ (∑ i ∈ S, psnestAt σ i) *
      z ^ (Finset.univ.filter fun i ↦ IsRecordAntirecord σ i ∧ Par i).card *
      w ^ (Finset.univ.filter fun i ↦
        IsNeitherRecordAntirecord σ i ∧ IsFixedPtAt σ i ∧ Par i).card := by
  simp_rw [show ∀ k, pqFixWt z s w k = pqWt 1 s z w 0 k from
    fun | 0 => by simp [pqFixWt, pqWt] | _ + 1 => by simp [pqFixWt, pqWt]]
  simpa only [one_pow, one_mul] using prod_pqWt S (fun _ ↦ 0) (psnestAt σ) 1 s z w hS
    (fun _ ↦ ⟨fun ⟨⟨hf, hp⟩, h0⟩ ↦ ⟨(psnestAt_eq_zero_iff_of_fix hf).1.mp h0, hp⟩, fun ⟨hr, hp⟩ ↦
      have hf := apply_eq_of_isRecordAntirecord σ hr
      ⟨⟨hf, hp⟩, (psnestAt_eq_zero_iff_of_fix hf).1.mpr hr⟩⟩)
    fun _ ↦ by simp only [isFixedPtAt_iff]; exact
      ⟨fun ⟨⟨hf, hp⟩, h0⟩ ↦ ⟨(psnestAt_eq_zero_iff_of_fix hf).2.mp h0, hf, hp⟩,
       fun ⟨hn, hf, hp⟩ ↦ ⟨⟨hf, hp⟩, (psnestAt_eq_zero_iff_of_fix hf).2.mpr hn⟩⟩
omit [CommRing R] in
private theorem unestAt_zero_iff_of_lt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (h : i < σ.1 i) :
    (unestAt σ.1 i = 0 ↔ IsExclRecord σ.1 i) ∧
      (unestAt σ.1 i ≠ 0 ↔ IsNeitherRecordAntirecord σ.1 i) := by
  have ho := isOddPos_of_lt_apply σ.2 h; have hn := firstLabel_eq_nesting σ i
  have : ¬ IsAntirecord σ.1 i := fun ha ↦ not_lt_of_ge (apply_le_of_isAntirecord σ.1 ha) h
  simp only [ne_of_gt h, (not_isEvenPos_iff_isOddPos i).mpr ho, ↓reduceIte] at hn
  have hr : unestAt σ.1 i = 0 ↔ IsRecord σ.1 i := hn ▸ (isRecord_odd_iff σ ho).symm
  exact ⟨hr.trans (by rw [isExclRecord_iff]; tauto),
    (not_congr hr).trans (by rw [isNeitherRecordAntirecord_iff]; tauto)⟩
omit [CommRing R] in
private theorem lnestAt_zero_iff_of_lt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (h : σ.1 i < i) :
    (lnestAt σ.1 i = 0 ↔ IsExclAntirecord σ.1 i) ∧
      (lnestAt σ.1 i ≠ 0 ↔ IsNeitherRecordAntirecord σ.1 i) := by
  have he := isEvenPos_of_apply_lt σ.2 h; have hn := firstLabel_eq_nesting σ i
  have : ¬ IsRecord σ.1 i := fun hr ↦ not_lt_of_ge (le_apply_of_isRecord σ.1 hr) h
  simp only [ne_of_lt h, he, ↓reduceIte] at hn
  have ha : lnestAt σ.1 i = 0 ↔ IsAntirecord σ.1 i := hn ▸ (isAntirecord_even_iff σ he).symm
  exact ⟨ha.trans (by rw [isExclAntirecord_iff]; tauto),
    (not_congr ha).trans (by rw [isNeitherRecordAntirecord_iff]; tauto)⟩
private theorem tFraction_pqWt_eq
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) :
    tFraction (firstMasterAlpha (pqWt pp₁ qp₁ y₁ v₁) (pqWt pm₁ qm₁ x₁ u₁) (pqWt pm₂ qm₂ x₂ u₂)
      (pqWt pp₂ qp₂ y₂ v₂) (pqFixWt zₑ sₑ wₑ) (pqFixWt zₒ sₒ wₒ))
      (firstMasterDelta (pqFixWt zₑ sₑ wₑ) (pqFixWt zₒ sₒ wₒ)) =
    tFraction (firstPqAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ)
      (firstPqDelta zₑ zₒ) :=
  tFraction_congr (paritySeq_congr (fun _ ↦ by rw [sum_pqWt, sum_pqWt, mul_comm])
    fun _ ↦ by rw [sum_pqWt, sum_pqWt]; simp only [pqFixWt, Nat.succ_ne_zero, ↓reduceIte]; ring)
    fun | 0 => rfl | _ + 1 => rfl
private theorem prod_pqWt_six {n : ℕ} (σ : Perm (Fin (2 * n))) (cV nV cP nP cF nF cR nR :
    Fin (2 * n) → ℕ) {QV₀ QV₁ QP₀ QP₁ QF₀ QF₁ QR₀ QR₁ : Fin (2 * n) → Prop}
    [DecidablePred QV₀] [DecidablePred QV₁] [DecidablePred QP₀] [DecidablePred QP₁]
    [DecidablePred QF₀] [DecidablePred QF₁] [DecidablePred QR₀] [DecidablePred QR₁]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R)
    (hV : ∀ i, ((IsCycleValley σ i ∧ nV i = 0) ↔ QV₀ i) ∧ ((IsCycleValley σ i ∧ nV i ≠ 0) ↔ QV₁ i))
    (hP : ∀ i, ((IsCyclePeak σ i ∧ nP i = 0) ↔ QP₀ i) ∧ ((IsCyclePeak σ i ∧ nP i ≠ 0) ↔ QP₁ i))
    (hF : ∀ i, ((IsCycleDoubleFall σ i ∧ nF i = 0) ↔ QF₀ i) ∧
      ((IsCycleDoubleFall σ i ∧ nF i ≠ 0) ↔ QF₁ i))
    (hR : ∀ i, ((IsCycleDoubleRise σ i ∧ nR i = 0) ↔ QR₀ i) ∧
      ((IsCycleDoubleRise σ i ∧ nR i ≠ 0) ↔ QR₁ i)) :
    (∏ i ∈ cvalSet σ, pqWt pp₁ qp₁ y₁ v₁ (cV i) (nV i)) *
      (∏ i ∈ cpeakSet σ, pqWt pm₁ qm₁ x₁ u₁ (cP i) (nP i)) *
      (∏ i ∈ cdfallSet σ, pqWt pm₂ qm₂ x₂ u₂ (cF i) (nF i)) *
      (∏ i ∈ cdriseSet σ, pqWt pp₂ qp₂ y₂ v₂ (cR i) (nR i)) *
      (∏ i ∈ evenFixSet σ, pqFixWt zₑ sₑ wₑ (psnestAt σ i)) *
      (∏ i ∈ oddFixSet σ, pqFixWt zₒ sₒ wₒ (psnestAt σ i)) =
    x₁ ^ (Finset.univ.filter QP₀).card * x₂ ^ (Finset.univ.filter QF₀).card *
    y₁ ^ (Finset.univ.filter QV₀).card * y₂ ^ (Finset.univ.filter QR₀).card *
    u₁ ^ (Finset.univ.filter QP₁).card * u₂ ^ (Finset.univ.filter QF₁).card *
    v₁ ^ (Finset.univ.filter QV₁).card * v₂ ^ (Finset.univ.filter QR₁).card *
    wₑ ^ evennrfix σ * wₒ ^ oddnrfix σ * zₑ ^ evenrar σ * zₒ ^ oddrar σ *
    pm₁ ^ (∑ i ∈ cpeakSet σ, cP i) * pm₂ ^ (∑ i ∈ cdfallSet σ, cF i) *
    pp₁ ^ (∑ i ∈ cvalSet σ, cV i) * pp₂ ^ (∑ i ∈ cdriseSet σ, cR i) *
    qm₁ ^ (∑ i ∈ cpeakSet σ, nP i) * qm₂ ^ (∑ i ∈ cdfallSet σ, nF i) *
    qp₁ ^ (∑ i ∈ cvalSet σ, nV i) * qp₂ ^ (∑ i ∈ cdriseSet σ, nR i) *
    sₑ ^ epsnest σ * sₒ ^ opsnest σ := by
  rw [prod_pqWt _ _ _ pp₁ qp₁ y₁ v₁ (mem_cvalSet σ) (fun i ↦ (hV i).1) (fun i ↦ (hV i).2),
    prod_pqWt _ _ _ pm₁ qm₁ x₁ u₁ (mem_cpeakSet σ) (fun i ↦ (hP i).1) (fun i ↦ (hP i).2),
    prod_pqWt _ _ _ pm₂ qm₂ x₂ u₂ (mem_cdfallSet σ) (fun i ↦ (hF i).1) (fun i ↦ (hF i).2),
    prod_pqWt _ _ _ pp₂ qp₂ y₂ v₂ (mem_cdriseSet σ) (fun i ↦ (hR i).1) (fun i ↦ (hR i).2),
    prod_fixSet_pqFixWt σ _ IsEvenPos zₑ sₑ wₑ (mem_evenFixSet σ),
    prod_fixSet_pqFixWt σ _ IsOddPos zₒ sₒ wₒ (mem_oddFixSet σ), ← epsnest_def, ← evenrar_def,
    ← evennrfix_def, ← opsnest_def, ← oddrar_def, ← oddnrfix_def]; ring
/-- Specialization of `firstMasterPoly` to the 22-variable `(p, q)`-polynomial `firstPqPoly`. -/
theorem firstPqPoly_eq_firstMasterPoly
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (n : ℕ) :
    firstPqPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n =
      firstMasterPoly (fun c m ↦ pp₁ ^ c * qp₁ ^ m * if m = 0 then y₁ else v₁)
        (fun c m ↦ pm₁ ^ c * qm₁ ^ m * if m = 0 then x₁ else u₁)
        (fun c m ↦ pm₂ ^ c * qm₂ ^ m * if m = 0 then x₂ else u₂)
        (fun c m ↦ pp₂ ^ c * qp₂ ^ m * if m = 0 then y₂ else v₂)
        (fun k ↦ if k = 0 then zₑ else sₑ ^ k * wₑ)
        (fun k ↦ if k = 0 then zₒ else sₒ ^ k * wₒ) n := by
  change _ = firstMasterPoly (pqWt pp₁ qp₁ y₁ v₁) (pqWt pm₁ qm₁ x₁ u₁) (pqWt pm₂ qm₂ x₂ u₂)
    (pqWt pp₂ qp₂ y₂ v₂) (pqFixWt zₑ sₑ wₑ) (pqFixWt zₒ sₒ wₒ) n
  rw [firstPqPoly_def, firstMasterPoly_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have sw2 {C P₀ P₁ Q₀ Q₁ : Fin (2 * n) → Prop} (h : ∀ i, C i → (P₀ i ↔ Q₀ i) ∧ (P₁ i ↔ Q₁ i)) i :
      ((C i ∧ P₀ i) ↔ (Q₀ i ∧ C i)) ∧ ((C i ∧ P₁ i) ↔ (Q₁ i ∧ C i)) := by have := h i; tauto
  rw [prod_pqWt_six σ.1 _ _ _ _ _ _ _ _ x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂
      qm₁ qm₂ qp₁ qp₂ sₑ sₒ
      (sw2 fun i hc ↦ unestAt_zero_iff_of_lt σ ((isCycleValley_iff _ i).mp hc).2)
      (sw2 fun i hc ↦ lnestAt_zero_iff_of_lt σ ((isCyclePeak_iff _ i).mp hc).2)
      (sw2 fun i hc ↦ lnestAt_zero_iff_of_lt σ ((isCycleDoubleFall_iff _ i).mp hc).2)
      (sw2 fun i hc ↦ unestAt_zero_iff_of_lt σ ((isCycleDoubleRise_iff _ i).mp hc).2),
    ← ucrosscval_def, ← unestcval_def, ← ereccval_def, ← nrcval_def, ← lcrosscpeak_def,
    ← lnestcpeak_def, ← eareccpeak_def, ← nrcpeak_def, ← lcrosscdfall_def, ← lnestcdfall_def,
    ← eareccdfall_def, ← nrcdfall_def, ← ucrosscdrise_def, ← unestcdrise_def, ← ereccdrise_def,
    ← nrcdrise_def]
/-- T-fraction representation of the generating series of `firstPqPoly`. -/
theorem firstPqPoly_tFraction
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) :
    (PowerSeries.mk fun n ↦
      firstPqPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n) =
      tFraction (firstPqAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ)
        (firstPqDelta zₑ zₒ) := by
  simp only [firstPqPoly_eq_firstMasterPoly]; exact (firstMasterPoly_tFraction _ _ _ _ _ _).trans
    (tFraction_pqWt_eq x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ)
private theorem firstPqPolyVariant_eq_firstMasterPolyVariant
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (n : ℕ) :
    firstPqPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ
        n =
      firstMasterPolyVariant (pqWt pp₁ qp₁ y₁ v₁) (pqWt pm₁ qm₁ x₁ u₁) (pqWt pm₂ qm₂ x₂ u₂)
        (pqWt pp₂ qp₂ y₂ v₂) (pqFixWt zₑ sₑ wₑ) (pqFixWt zₒ sₒ wₒ) n := by
  rw [firstPqPolyVariant_def, firstMasterPolyVariant_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have mk2 {P Q R : Fin (2 * n) → Prop} (e : ∀ i, P i → (Q i ↔ R i)) i :
      ((P i ∧ Q i) ↔ P i ∧ R i) ∧ ((P i ∧ ¬ Q i) ↔ P i ∧ ¬ R i) := by have := e i; tauto
  have hln {P : Fin (2 * n) → Prop} (h : ∀ i, P i → i < σ.1.symm i) := mk2 fun i hc ↦ by
    have hlt := h i hc; have he := isEvenPos_symm_of_lt_symm σ.2 hlt
    have hn := altLabel_eq_nesting' σ i
    simp only [show σ.1 i ≠ i from fun hf ↦ ne_of_gt hlt (σ.1.symm_apply_eq.mpr hf.symm),
      he, ↓reduceIte] at hn; exact hn ▸ (isAntirecord_symm_even_iff σ he).symm
  have hun {P : Fin (2 * n) → Prop} (h : ∀ i, P i → σ.1.symm i < i) := mk2 fun i hc ↦ by
    have hlt := h i hc; have ho := isOddPos_symm_of_symm_lt σ.2 hlt
    have hn := altLabel_eq_nesting' σ i
    simp only [show σ.1 i ≠ i from fun hf ↦ ne_of_lt hlt (σ.1.symm_apply_eq.mpr hf.symm),
      (not_isEvenPos_iff_isOddPos _).mpr ho, ↓reduceIte] at hn
    exact hn ▸ (isRecord_symm_odd_iff σ ho).symm
  rw [prod_pqWt_six σ.1 _ _ _ _ _ _ _ _ x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂
      qm₁ qm₂ qp₁ qp₂ sₑ sₒ
      (hln fun i hc ↦ ((isCycleValley_iff _ i).mp hc).1)
      (hun fun i hc ↦ ((isCyclePeak_iff _ i).mp hc).1)
      (hln fun i hc ↦ ((isCycleDoubleFall_iff _ i).mp hc).1)
      (hun fun i hc ↦ ((isCycleDoubleRise_iff _ i).mp hc).1),
    ← lcrosscval'_def, ← lnestcval'_def, ← eareccval'_def, ← nrcval'_def, ← ucrosscpeak'_def,
    ← unestcpeak'_def, ← ereccpeak'_def, ← nrcpeak'_def, ← lcrosscdfall'_def, ← lnestcdfall'_def,
    ← eareccdfall'_def, ← nrcdfall'_def, ← ucrosscdrise'_def, ← unestcdrise'_def,
    ← ereccdrise'_def, ← nrcdrise'_def]
/-- Variant `(p, q)`-generalized T-fraction representation of `firstPqPolyVariant`. -/
theorem firstPqPolyVariant_tFraction
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) :
    (PowerSeries.mk fun n ↦ firstPqPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂
        pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n) =
      tFraction (firstPqAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ)
        (firstPqDelta zₑ zₒ) := by
  simp only [firstPqPolyVariant_eq_firstMasterPolyVariant, firstMasterPolyVariant_tFraction,
    tFraction_pqWt_eq]
/-- Equality `P_n = P'_n` between the 22-variable `(p, q)`-polynomial and its variant form. -/
theorem firstPqPoly_eq_variant
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (n : ℕ) :
    firstPqPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n =
      firstPqPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂
        sₑ sₒ n := by
  rw [firstPqPoly_eq_firstMasterPoly, firstPqPolyVariant_eq_firstMasterPolyVariant]
  exact firstMasterPoly_eq_variant _ _ _ _ _ _ n
/-- Randrianarivony and Zeng's S-fraction for `randrianarivonyZengPoly x y xbar ybar`. -/
theorem randrianarivonyZengPoly_sFraction (x y xbar ybar : R) :
    (PowerSeries.mk fun n ↦ randrianarivonyZengPoly x y xbar ybar n) =
      sFraction (paritySeq (fun k ↦ (x + (k : R)) * (y + (k : R)))
        fun k ↦ (ybar + (k : R) + xbar) * (1 + (k : R))) := by
  simp only [randrianarivonyZengPoly_eq_firstPqPolyVariant, firstPqPolyVariant_tFraction,
    sFraction_def]
  exact tFraction_congr (paritySeq_congr (fun _ ↦ by simp) fun _ ↦ by simp)
    fun m ↦ by rcases m with _ | m <;> simp
/-- Record-renouncing specialization (`x₁ = u₁, x₂ = u₂, y₁ = v₁, y₂ = v₂`) of `firstPqPoly`. -/
theorem firstPqPoly_renounce_records_tFraction
    (x₁ x₂ y₁ y₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) :
    (PowerSeries.mk fun n ↦
      firstPqPoly x₁ x₂ y₁ y₂ x₁ x₂ y₁ y₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n) =
      tFraction (paritySeq (fun k ↦ pqInt pm₁ qm₁ (k + 1) * pqInt pp₁ qp₁ (k + 1) * (x₁ * y₁))
        fun k ↦ (pqInt pm₂ qm₂ (k + 1) * x₂ + sₑ ^ (k + 1) * wₑ) *
          (pqInt pp₂ qp₂ (k + 1) * y₂ + sₒ ^ (k + 1) * wₒ)) (firstPqDelta zₑ zₒ) := by
  rw [firstPqPoly_tFraction]; exact tFraction_congr (paritySeq_congr
    (fun k ↦ by rw [← pow_add_mul_pqInt pm₁ qm₁ k, ← pow_add_mul_pqInt pp₁ qp₁ k]; ring)
    fun k ↦ by rw [← pow_add_mul_pqInt pm₂ qm₂ k, ← pow_add_mul_pqInt pp₂ qp₂ k]; ring) fun _ ↦ rfl
omit [CommRing R] in
private theorem inv_indicator_split (a b sa sb : ℕ) : (if a < b ∧ sb < sa then 1 else 0) =
    (if a < b ∧ b < sb ∧ sb < sa then 1 else 0) + (if a < b ∧ sb < sa ∧ sa < a then 1 else 0) +
    (if sb = b ∧ a < b ∧ b < sa then 1 else 0) + (if sa = a ∧ a < b ∧ sb < a then 1 else 0) +
    (if a < b ∧ b < sa ∧ sb < b then 1 else 0) + (if a < sa ∧ b = sa ∧ sb < b then 1 else 0) +
    (if a < sa ∧ sa < b ∧ sb < sa then 1 else 0) := by
  by_cases h : a < b ∧ sb < sa
  · rcases lt_trichotomy sb b with _ | rfl | _ <;> (split_ifs <;> omega)
  · simp only [h, ↓reduceIte]; symm; simp only [add_eq_zero, ite_eq_right_iff, one_ne_zero]; omega
omit [CommRing R] in
private theorem card_lt_lt_apply_of_apply_lt {N : ℕ} (τ : Perm (Fin N)) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ p.2 < τ p.1 ∧ τ p.2 < p.2).card =
      (cdfallSet τ).card + lcross τ + lnest τ := by
  have hc (y : Fin N) : (Finset.univ.filter fun x : Fin N ↦ x < y ∧ y < τ x ∧ τ y < y).card =
      (if IsCycleDoubleFall τ y then 1 else 0) + lcrossAt τ y + lnestAt τ y := by
    by_cases hy : τ y < y
    · have hb1 : freeBotCount τ y.castSucc = (Finset.univ.filter fun x ↦ τ x < y ∧ y ≤ x).card :=
        freeBotCount_def τ y.castSucc ▸ Finset.card_bij (fun z _ ↦ τ.symm z) (fun _ _ ↦ by
          simp_all) (fun _ _ _ _ h ↦ τ.symm.injective h) fun x _ ↦ ⟨τ x, by simp_all, by simp⟩
      have hbot : freeBotCount τ y.castSucc = 1 + (lcrossAt τ y + lnestAt τ y) := by
        rw [hb1, lcrossAt_def, lnestAt_def, show (1 : ℕ) = ∑ x : Fin N, if x = y then 1 else 0 by
          simp]; simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rcases lt_trichotomy x y with h | rfl | h
        · simp [ne_of_lt h, not_lt_of_gt h, not_le_of_gt h]
        · simp [hy]
        · have hne := ne_of_gt h; by_cases h1 : τ x < y
          · rcases lt_trichotomy (τ x) (τ y) with h2 | h2 | h2
            · simp [h, le_of_lt h, hne, h1, h2, not_lt_of_gt h2, hy]
            · exact absurd (τ.injective h2) hne
            · simp [h, le_of_lt h, hne, h1, h2, lt_asymm h2]
          · simp [h, hne, h1, show ¬ τ x < τ y from fun h3 ↦ h1 (lt_trans h3 hy)]
      have hcdf : IsCycleDoubleFall τ y ↔ ¬ τ.symm y < y := by
        rw [isCycleDoubleFall_iff]; simp only [hy, and_true, not_lt]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun h ↦
          ne_of_lt hy (τ.symm_apply_eq.mp h.symm).symm⟩
      have htop : freeTopCount τ y.castSucc =
          (Finset.univ.filter fun x : Fin N ↦ x < y ∧ y < τ x).card +
            if τ.symm y < y then 1 else 0 := by
        rw [freeTopCount_def]
        have hpart : (Finset.univ.filter fun j : Fin N ↦ j.castSucc < y.castSucc ∧
            y.castSucc ≤ (τ j).castSucc) = (Finset.univ.filter fun x : Fin N ↦ x < y ∧ y < τ x) ∪
            (Finset.univ.filter fun x : Fin N ↦ x < y ∧ τ x = y) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Fin.castSucc_lt_castSucc_iff, le_iff_lt_or_eq, Fin.castSucc_inj]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h1, h.symm⟩),
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2.symm⟩⟩
        rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          ne_of_gt h1.2 h2.2)]
        congr 1
        by_cases hs : τ.symm y < y
        · have hs' : (Finset.univ.filter fun x : Fin N ↦ x < y ∧ τ x = y) = {τ.symm y} :=
            Finset.ext fun x ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨_, hx⟩ ↦ τ.eq_symm_apply.mpr hx, fun hx ↦ ⟨hx ▸ hs, by simp [hx]⟩⟩
          rw [hs', Finset.card_singleton]; simp [hs]
        · have hs' : (Finset.univ.filter fun x : Fin N ↦ x < y ∧ τ x = y) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, hτ⟩ ↦ hs ((τ.eq_symm_apply.mpr hτ) ▸ hx)
          rw [hs', Finset.card_empty]; simp [hs]
      have heq := ((htop.symm.trans (freeTopCount_eq_freeBotCount τ y.castSucc)).trans hbot)
      have hfilt : (Finset.univ.filter fun x : Fin N ↦ x < y ∧ y < τ x ∧ τ y < y) =
          Finset.univ.filter fun x : Fin N ↦ x < y ∧ y < τ x :=
        Finset.ext fun _ ↦ by simp [hy]
      rw [hfilt]
      simp only [hcdf] at heq ⊢; split_ifs at heq ⊢ <;> omega
    · have h0 : (Finset.univ.filter fun x ↦ y < x ∧ τ y < τ x ∧ τ x < y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, h1, h2⟩ ↦ hy (lt_trans h1 h2)
      have h1 : (Finset.univ.filter fun x ↦ y < x ∧ τ x < τ y ∧ τ y < y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, _, h2⟩ ↦ hy h2
      rw [lcrossAt_def, lnestAt_def, h0, h1]; simp [hy, isCycleDoubleFall_iff]
  rw [Finset.card_filter, Fintype.sum_prod_type_right]; simp_rw [← Finset.card_filter, hc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, lcross_def, lnest_def, show cdfallSet τ =
    Finset.univ.filter (IsCycleDoubleFall τ) from Finset.ext fun i ↦ by simp [mem_cdfallSet],
    Finset.card_filter]
/-- Sokal--Zeng identity expressing the inversion count of any permutation in terms of cycle
valleys, cycle double rises, cycle double falls, crossings, nestings, and pseudo-nestings. -/
theorem invCount_eq_sum_cross_nest {N : ℕ} (σ : Perm (Fin N)) :
    invCount σ = (cvalSet σ).card + (cdriseSet σ).card + (cdfallSet σ).card +
      ucross σ + lcross σ + 2 * (unest σ + lnest σ + psnest σ) := by
  have hcval_eq : (cpeakSet σ).card = (cvalSet σ).card := by
    have hbij : (∑ j : Fin N, if j < σ j then 1 else 0) = ∑ i, if σ.symm i < i then 1 else 0 := by
      rw [← Equiv.sum_comp σ fun i ↦ if σ.symm i < i then 1 else 0]; simp
    have hs : (∑ i : Fin N, ((if i < σ i then 1 else 0) + (if IsCyclePeak σ i then 1 else 0))) =
        ∑ i : Fin N, ((if σ.symm i < i then 1 else 0) + (if IsCycleValley σ i then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [isCyclePeak_iff, isCycleValley_iff, Fin.lt_def]
        have : i.val = (σ i).val ↔ (σ.symm i).val = i.val := by
          rw [← Fin.ext_iff, ← Fin.ext_iff, σ.symm_apply_eq]
        split_ifs <;> omega
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hs hbij
    rw [← cpeakSet_def, ← cvalSet_def] at hs; omega
  have hright : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < σ p.1 ∧ σ p.1 < p.2 ∧
      σ p.2 < σ p.1).card = (cdriseSet σ).card + ucross σ + unest σ := by
    have hb := Finset.card_bij (fun p _ ↦ (σ p.2, σ p.1))
      (s := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < σ p.1 ∧ σ p.1 < p.2 ∧ σ p.2 < σ p.1)
      (t := Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 < q.2 ∧ q.2 < σ.symm q.1 ∧
        σ.symm q.2 < q.2) (fun ⟨_, _⟩ _ ↦ by simp_all) (fun _ _ _ _ h ↦ Prod.ext
        (σ.injective (congrArg Prod.snd h)) (σ.injective (congrArg Prod.fst h)))
      fun ⟨u, v⟩ _ ↦ ⟨(σ.symm v, σ.symm u), by simp_all, by simp⟩
    have hlcross_eq : lcross σ.symm = ucross σ := by
      have h1 : (Finset.univ.filter fun p : Fin N × Fin N ↦
          p.1 < p.2 ∧ σ.symm p.1 < σ.symm p.2 ∧ σ.symm p.2 < p.1).card = lcross σ.symm := by
        rw [Finset.card_filter, Fintype.sum_prod_type, lcross_def]
        simp_rw [lcrossAt_def, Finset.card_filter]
      have h2 : (Finset.univ.filter fun q : Fin N × Fin N ↦
          q.2 < q.1 ∧ q.1 < σ q.2 ∧ σ q.2 < σ q.1).card = ucross σ := by
        rw [Finset.card_filter, Fintype.sum_prod_type, ucross_def]
        simp_rw [ucrossAt_def, Finset.card_filter]
      rw [← h1, ← h2]
      refine Finset.card_bij (fun p _ ↦ (σ.symm p.2, σ.symm p.1)) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (σ.symm.injective (congrArg Prod.snd h))
          (σ.symm.injective (congrArg Prod.fst h))) fun q hq ↦ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, by simpa using hp.2.2, by simpa using hp.1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(σ q.2, σ q.1), ⟨by simpa using hq.2.2, by simpa using hq.1,
          by simpa using hq.2.1⟩, by simp⟩
    have hlnest_eq : lnest σ.symm = unest σ := by
      have h1 : (Finset.univ.filter fun p : Fin N × Fin N ↦
          p.1 < p.2 ∧ σ.symm p.2 < σ.symm p.1 ∧ σ.symm p.1 < p.1).card = lnest σ.symm := by
        rw [Finset.card_filter, Fintype.sum_prod_type, lnest_def]
        simp_rw [lnestAt_def, Finset.card_filter]
      have h2 : (Finset.univ.filter fun q : Fin N × Fin N ↦
          q.2 < q.1 ∧ q.1 < σ q.1 ∧ σ q.1 < σ q.2).card = unest σ := by
        rw [Finset.card_filter, Fintype.sum_prod_type, unest_def]
        simp_rw [unestAt_def, Finset.card_filter]
      rw [← h1, ← h2]
      refine Finset.card_bij (fun p _ ↦ (σ.symm p.1, σ.symm p.2)) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (σ.symm.injective (congrArg Prod.fst h))
          (σ.symm.injective (congrArg Prod.snd h))) fun q hq ↦ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, by simpa using hp.2.2, by simpa using hp.1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(σ q.1, σ q.2), ⟨by simpa using hq.2.2, by simpa using hq.1,
          by simpa using hq.2.1⟩, by simp⟩
    rw [hb, card_lt_lt_apply_of_apply_lt σ.symm, show (cdfallSet σ.symm).card = (cdriseSet σ).card
        from congrArg Finset.card (Finset.ext fun i ↦ by
          simp [mem_cdfallSet, mem_cdriseSet, isCycleDoubleFall_iff, isCycleDoubleRise_iff,
            and_comm]),
      hlcross_eq, hlnest_eq]
  have hs6 : (Finset.univ.filter fun p : Fin N × Fin N ↦
      p.1 < σ p.1 ∧ p.2 = σ p.1 ∧ σ p.2 < p.2).card = (cvalSet σ).card := by
    rw [← hcval_eq]; exact Finset.card_bij (fun p _ ↦ p.2) (fun ⟨_, y⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (mem_cpeakSet σ y).mpr ((isCyclePeak_iff σ y).mpr
        ⟨by rw [hp.2.1, σ.symm_apply_apply]; exact hp.2.1 ▸ hp.1, hp.2.2⟩))
      (fun _ h₁ _ h₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (σ.injective (h₁.2.1.symm.trans (h.trans h₂.2.1))) h)
      fun y hy ↦ ⟨(σ.symm y, y), by
        have hp := (isCyclePeak_iff σ y).mp ((mem_cpeakSet σ y).mp hy); simp [hp.1, hp.2], rfl⟩
  have hps_r : (Finset.univ.filter fun p : Fin N × Fin N ↦
      σ p.2 = p.2 ∧ p.1 < p.2 ∧ p.2 < σ p.1).card = psnest σ := by
    rw [psnest_def, fixSet_def]
    rw [Finset.sum_filter, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases hy : σ y = y
    · simp only [hy, isFixedPtAt_iff, psnestAt_def, Finset.card_filter, true_and, ↓reduceIte]
    · simp only [hy, isFixedPtAt_iff, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hps_l : (Finset.univ.filter fun p : Fin N × Fin N ↦
      σ p.1 = p.1 ∧ p.1 < p.2 ∧ σ p.2 < p.1).card = psnest σ := by
    rw [psnest_def, fixSet_def]
    rw [Finset.sum_filter, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : σ x = x
    · simp only [hx, isFixedPtAt_iff, psnestAt_eq_card_gt_of_fixedPt, Finset.card_filter,
        true_and, ↓reduceIte]
    · simp only [hx, isFixedPtAt_iff, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hunest : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ p.2 < σ p.2 ∧
      σ p.2 < σ p.1).card = unest σ := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right, unest_def]
    simp_rw [← Finset.card_filter, unestAt_def]
  have hlnest : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 ∧
      σ p.1 < p.1).card = lnest σ := by
    rw [Finset.card_filter, Fintype.sum_prod_type, lnest_def]
    simp_rw [← Finset.card_filter, lnestAt_def]
  rw [invCount_def, Finset.card_filter]
  conv_lhs => arg 2; ext p; simp only [Fin.lt_def]; rw [inv_indicator_split]
  simp only [← Fin.lt_def, ← Fin.ext_iff, Finset.sum_add_distrib, ← Finset.card_filter,
    hunest, hlnest, hps_r, hps_l, card_lt_lt_apply_of_apply_lt σ, hs6, hright]; omega
private theorem pqInt_q_sq (q : R) (k : ℕ) :
    pqInt q (q ^ 2) (k + 1) = q ^ k * QAnalogue.qInt q (k + 1) := by
  rw [pqInt_def, QAnalogue.qInt_def, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_range.mp hj
  rw [show k + 1 - 1 - j = k - j by omega, show k + 1 - 1 - (k - j) = j by omega, ← pow_mul,
    ← pow_add, ← pow_add, show k - j + 2 * j = k + j by omega]
private theorem firstPqPoly_inv_eq (wₑ wₒ zₑ zₒ q : R) (n : ℕ) :
    firstPqPoly 1 q q q 1 q q q wₑ wₒ zₑ zₒ q q q q (q ^ 2) (q ^ 2) (q ^ 2) (q ^ 2)
        (q ^ 2) (q ^ 2) n =
      ∑ σ : DPerm n, wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 *
        zₒ ^ oddrar σ.1 * q ^ invCount σ.1 := by
  rw [firstPqPoly_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsp {C R₀ R₁ : Fin (2 * n) → Prop} [DecidablePred C] [DecidablePred R₀] [DecidablePred R₁]
      (P : Fin (2 * n) → Prop) [DecidablePred P] (h : ∀ i, C i → (P i ↔ R₀ i) ∧ (¬ P i ↔ R₁ i)) :
      (Finset.univ.filter C).card = (Finset.univ.filter fun i ↦ R₀ i ∧ C i).card +
        (Finset.univ.filter fun i ↦ R₁ i ∧ C i).card := by
    rw [← Finset.card_filter_add_card_filter_not P (s := Finset.univ.filter C)]; congr 1 <;>
      exact congrArg Finset.card (Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := h i; tauto)
  have hps : psnest σ.1 = epsnest σ.1 + opsnest σ.1 := by
    rw [psnest_def, epsnest_def, opsnest_def, ← Finset.sum_filter_add_sum_filter_not _ IsEvenPos]
    congr 1 <;> refine congrArg (Finset.sum · _) (Finset.ext fun i ↦ ?_) <;>
      simp [mem_fixSet, mem_evenFixSet, mem_oddFixSet]
  have hcval : (cvalSet σ.1).card = ereccval σ.1 + nrcval σ.1 := by
    rw [cvalSet_def, ereccval_def, nrcval_def]
    exact hsp _ fun i hc ↦ unestAt_zero_iff_of_lt σ ((isCycleValley_iff _ i).mp hc).2
  have hcdrise : (cdriseSet σ.1).card = ereccdrise σ.1 + nrcdrise σ.1 := by
    rw [cdriseSet_def, ereccdrise_def, nrcdrise_def]
    exact hsp _ fun i hc ↦ unestAt_zero_iff_of_lt σ ((isCycleDoubleRise_iff _ i).mp hc).2
  have hcdfall : (cdfallSet σ.1).card = eareccdfall σ.1 + nrcdfall σ.1 := by
    rw [cdfallSet_def, eareccdfall_def, nrcdfall_def]
    exact hsp _ fun i hc ↦ lnestAt_zero_iff_of_lt σ ((isCycleDoubleFall_iff _ i).mp hc).2
  rw [invCount_eq_sum_cross_nest σ.1, hcval, hcdrise, hcdfall,
    ucross_eq_add, lcross_eq_add, unest_eq_add, lnest_eq_add, hps]
  simp only [one_pow, one_mul, ← pow_mul, mul_add, pow_add]; ring
/-- T-fraction for D-permutations weighted by fixed points, record-antirecords, and inversions. -/
theorem dperm_inv_fix_tFraction (wₑ wₒ zₑ zₒ q : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPerm n,
      wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
        q ^ invCount σ.1) =
      tFraction (paritySeq (fun k ↦ q ^ (2 * k + 1) * QAnalogue.qInt q (k + 1) ^ 2)
        fun k ↦ q ^ (2 * k + 2) * (QAnalogue.qInt q (k + 1) + q ^ (k + 1) * wₑ) *
          (QAnalogue.qInt q (k + 1) + q ^ (k + 1) * wₒ)) (firstPqDelta zₑ zₒ) := by
  simp only [← firstPqPoly_inv_eq]; rw [firstPqPoly_renounce_records_tFraction]
  refine tFraction_congr (paritySeq_congr (fun k ↦ ?_) fun k ↦ ?_) fun _ ↦ rfl
  · rw [pqInt_q_sq, show 2 * k + 1 = k + k + 1 by omega, pow_succ, pow_add]; ring
  · rw [pqInt_q_sq, show 2 * k + 2 = (k + 1) + (k + 1) by omega, ← pow_mul,
      show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add, pow_succ q k]; ring
private theorem sum_subtype_of_vanish {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : α → R) (h0 : ∀ x, ¬ P x → g x = 0) : ∑ x : α, g x = ∑ x : {x : α // P x}, g x.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))
    (fun x _ hx ↦ h0 x fun hp ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩)),
    Finset.sum_subtype (Finset.univ.filter P)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) g]
omit [CommRing R] in
private theorem dperm_vanish_iff {n : ℕ} (σ : DPerm n) :
    (IsPurePerm σ.1 ↔ evenrar σ.1 = 0) ∧
    (IsESemiderangement σ.1 ↔ evennrfix σ.1 = 0 ∧ evenrar σ.1 = 0) ∧
    (IsOSemiderangement σ.1 ↔ oddnrfix σ.1 = 0 ∧ oddrar σ.1 = 0) ∧
    fixCount σ.1 = evenfix σ.1 + oddfix σ.1 := by
  have hev : IsESemiderangement σ.1 ↔ evenfix σ.1 = 0 := by
    simp only [evenfix_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      isESemiderangement_def, mem_evenFixSet]
    exact ⟨fun h i ⟨a, b⟩ ↦ h i b a, fun h i a b ↦ h i ⟨b, a⟩⟩
  have hod : IsOSemiderangement σ.1 ↔ oddfix σ.1 = 0 := by
    simp only [oddfix_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      isOSemiderangement_def, mem_oddFixSet]
    exact ⟨fun h i ⟨a, b⟩ ↦ h i b a, fun h i a b ↦ h i ⟨b, a⟩⟩
  have hrar : IsPurePerm σ.1 ↔ evenrar σ.1 = 0 := by
    rw [isPurePerm_def]
    refine ⟨fun hp ↦ evenrar_def σ.1 ▸ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun i _ ⟨hr, _⟩ ↦ hp i hr), fun h0 i hri ↦ ?_⟩
    rcases isOddPos_or_isEvenPos i with ho | he
    · have : 0 < oddrar σ.1 :=
        oddrar_def σ.1 ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, ho⟩⟩
      have := dperm_evenrar_eq_oddrar σ; omega
    · have : 0 < evenrar σ.1 := evenrar_def σ.1 ▸
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, he⟩⟩
      omega
  refine ⟨hrar, hev.trans (by rw [evenfix_eq_add]; omega),
    hod.trans (by rw [oddfix_eq_add]; omega), ?_⟩
  rw [fixCount_def, evenfix_def, oddfix_def, ← Finset.card_filter_add_card_filter_not IsEvenPos]
  congr 1 <;> exact congrArg Finset.card (Finset.ext fun i ↦ by
    simp [mem_evenFixSet, mem_oddFixSet, isOddPos_iff, isEvenPos_iff, and_comm])
/-- Randrianarivony's S-fraction for D-o-semiderangements weighted by fixed points and
inversions. -/
theorem dpermO_inv_fix_sFraction (wₑ q : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermO n, wₑ ^ fixCount σ.1.1 * q ^ invCount σ.1.1) =
      sFraction (paritySeq (fun k ↦ q ^ (2 * k + 1) * QAnalogue.qInt q (k + 1) ^ 2)
        fun k ↦ q ^ (2 * k + 2) * QAnalogue.qInt q (k + 1) *
          (QAnalogue.qInt q (k + 1) + q ^ (k + 1) * wₑ)) := by
  have heq (n : ℕ) : (∑ σ : DPermO n, wₑ ^ fixCount σ.1.1 * q ^ invCount σ.1.1) =
      ∑ σ : DPerm n, wₑ ^ evennrfix σ.1 * (0 : R) ^ oddnrfix σ.1 * 1 ^ evenrar σ.1 *
        (0 : R) ^ oddrar σ.1 * q ^ invCount σ.1 := by
    symm; rw [sum_subtype_of_vanish (fun σ : DPerm n ↦ IsOSemiderangement σ.1) _ fun σ hno ↦ by
      rcases not_and_or.mp (mt (dperm_vanish_iff σ).2.2.1.mpr hno) with h | h <;> simp [zero_pow h]]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    obtain ⟨_, _, hod, _⟩ := dperm_vanish_iff σ.1; obtain ⟨ho1, ho2⟩ := hod.mp σ.2
    have := evenfix_eq_add σ.1.1; have := oddfix_eq_add σ.1.1; have := dperm_evenrar_eq_oddrar σ.1
    rw [ho1, ho2, show fixCount σ.1.1 = evennrfix σ.1.1 by omega]; simp
  simp only [heq, dperm_inv_fix_tFraction]; rw [tFraction_delta_zero (mul_zero _)]
  exact sFraction_congr (paritySeq_congr (fun _ ↦ rfl) fun _ ↦ by ring)
/-- Partial-numerator sequence `α_1, α_2, ...` of the S-fraction for `firstStarPqPoly`. -/
def firstStarPqAlpha (x u wₑ pm qm : R) : ℕ → R :=
  paritySeq (fun k ↦ ((k + 1 : ℕ) : R) * (pm ^ k * x + qm * pqInt pm qm k * u + wₑ))
    fun k ↦ ((k + 2 : ℕ) : R) * (pm ^ k * x + qm * pqInt pm qm k * u)
/-- S-fraction representation of the generating series of `firstStarPqPoly`. -/
theorem firstStarPqPoly_sFraction (x u wₑ pm qm : R) :
    (PowerSeries.mk fun n ↦ firstStarPqPoly x u wₑ pm qm n) =
      sFraction (firstStarPqAlpha x u wₑ pm qm) := by
  simp only [firstStarPqPoly_eq_firstPqPoly]; rw [firstPqPoly_tFraction, sFraction_def]
  refine tFraction_eq_of_even_contraction (δ' := 0) (fun k ↦ by
    rw [show 2 * (k + 1) = k * 2 + 2 by ring]; rfl) (fun _ ↦ rfl) (by
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, firstPqAlpha_odd, firstStarPqAlpha, paritySeq_odd]
    simp [pqInt_zero]) (fun k ↦ by
    dsimp only [firstPqDelta]; rw [firstPqAlpha_even, show 2 * k + 3 = 2 * (k + 1) + 1 by omega,
      firstPqAlpha_odd, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, firstDelta_add_two,
      show (2 * k + 1) + 2 = 2 * (k + 1) + 1 by omega, firstStarPqAlpha, paritySeq_even,
      paritySeq_odd]; simp only [one_pow, one_mul, mul_one, pqInt_one_one, Pi.zero_apply, add_zero]
    push_cast; ring) fun k ↦ by
    rw [firstPqAlpha_odd, firstPqAlpha_even, firstStarPqAlpha, paritySeq_odd, paritySeq_even]
    simp only [one_pow, one_mul, mul_one, pqInt_one_one]; push_cast; ring
end PqTFraction

section BasicTFraction
variable {R : Type*} [CommRing R]
/-- Partial-numerator sequence `α_1, α_2, ...` of the 12-variable first T-fraction. -/
def firstAlpha (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ : R) : ℕ → R :=
  paritySeq (fun k ↦ (x₁ + (k : R) * u₁) * (y₁ + (k : R) * v₁))
    fun k ↦ (x₂ + (k : R) * u₂ + wₑ) * (y₂ + (k : R) * v₂ + wₒ)
/-- Odd-index evaluation of `firstAlpha`. -/
@[simp] theorem firstAlpha_odd (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ : R) (k : ℕ) :
    firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ (2 * k + 1) =
      (x₁ + (k : R) * u₁) * (y₁ + (k : R) * v₁) := paritySeq_odd _ _ k
/-- Even-index evaluation of `firstAlpha`. -/
@[simp] theorem firstAlpha_even (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ : R) (k : ℕ) :
    firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ (2 * k + 2) =
      (x₂ + (k : R) * u₂ + wₑ) * (y₂ + (k : R) * v₂ + wₒ) := paritySeq_even _ _ k
/-- T-fraction representation of the generating series of `firstPoly`. -/
theorem firstPoly_tFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n) =
      tFraction (firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (firstDelta zₑ zₒ) := by
  simp only [firstPoly_eq_firstPqPoly, firstPqPoly_tFraction]
  exact tFraction_congr (paritySeq_congr (fun _ ↦ by simp) fun _ ↦ by simp) fun _ ↦ rfl
/-- Variant T-fraction representation of the generating series of `firstPolyVariant`. -/
theorem firstPolyVariant_tFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦ firstPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n) =
      tFraction (firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (firstDelta zₑ zₒ) := by
  simp only [firstPolyVariant_eq_firstPqPolyVariant, firstPqPolyVariant_tFraction]
  exact tFraction_congr (paritySeq_congr (fun _ ↦ by simp) fun _ ↦ by simp) fun _ ↦ rfl
/-- Equality `P_n = P'_n` between the 12-variable polynomial and its variant form. -/
theorem firstPoly_eq_variant (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      firstPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n := by
  rw [firstPoly_eq_firstPqPoly, firstPolyVariant_eq_firstPqPolyVariant, firstPqPoly_eq_variant]
/-- Reversal conjugation `dpermRev n` swaps the 12 record-and-cycle statistics in pairs. -/
theorem dpermRev_stats {n : ℕ} (σ : DPerm n) :
    eareccpeak (dpermRev n σ).1 = ereccval σ.1 ∧ ereccval (dpermRev n σ).1 = eareccpeak σ.1 ∧
    eareccdfall (dpermRev n σ).1 = ereccdrise σ.1 ∧ ereccdrise (dpermRev n σ).1 = eareccdfall σ.1 ∧
    nrcpeak (dpermRev n σ).1 = nrcval σ.1 ∧ nrcval (dpermRev n σ).1 = nrcpeak σ.1 ∧
    nrcdfall (dpermRev n σ).1 = nrcdrise σ.1 ∧ nrcdrise (dpermRev n σ).1 = nrcdfall σ.1 ∧
    evennrfix (dpermRev n σ).1 = oddnrfix σ.1 ∧ oddnrfix (dpermRev n σ).1 = evennrfix σ.1 ∧
    evenrar (dpermRev n σ).1 = oddrar σ.1 ∧ oddrar (dpermRev n σ).1 = evenrar σ.1 := by
  have hsymm (ρ : DPerm n) (i : Fin (2 * n)) : (dpermRev n ρ).1.symm i = (ρ.1.symm i.rev).rev :=
    (dpermRev n ρ).1.symm_apply_eq.mpr (by simp)
  have hrlt (a b : Fin (2 * n)) : a.rev < b ↔ b.rev < a := by
    nth_rw 1 [← Fin.rev_rev b]; exact Fin.rev_lt_rev
  have hltr (a b : Fin (2 * n)) : a < b.rev ↔ b < a.rev := by
    nth_rw 1 [← Fin.rev_rev a]; exact Fin.rev_lt_rev
  have hrec (ρ : DPerm n) (i : Fin (2 * n)) :
      IsRecord (dpermRev n ρ).1 i ↔ IsAntirecord ρ.1 i.rev := by
    simp only [isRecord_iff, isAntirecord_iff, dpermRev_apply_val, Fin.rev_lt_rev]
    exact ⟨fun h k hk ↦ by simpa using h k.rev ((hrlt k i).mpr hk), fun h j hj ↦ h j.rev
      (Fin.rev_lt_rev.mpr hj)⟩
  have harec (ρ : DPerm n) (i : Fin (2 * n)) :
      IsAntirecord (dpermRev n ρ).1 i ↔ IsRecord ρ.1 i.rev := by
    have h := (hrec (dpermRev n ρ) i.rev).symm
    rwa [show dpermRev n (dpermRev n ρ) = ρ from Subtype.ext (by ext x; simp), Fin.rev_rev] at h
  have hcf {P Q : Fin (2 * n) → Prop} [DecidablePred P] [DecidablePred Q]
      (h : ∀ i, P i ↔ Q i.rev) : (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
    Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ by simp_all)
      (fun _ _ _ _ heq ↦ Fin.rev_injective heq) fun j hj ↦ ⟨j.rev, by simp_all, Fin.rev_rev j⟩
  simp only [eareccpeak_def, ereccval_def, eareccdfall_def, ereccdrise_def, nrcpeak_def,
    nrcval_def, nrcdfall_def, nrcdrise_def, evennrfix_def, oddnrfix_def, evenrar_def, oddrar_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hcf fun _ ↦ by
    simp only [isExclAntirecord_iff, isExclRecord_iff, isNeitherRecordAntirecord_iff,
      isRecordAntirecord_iff, isCyclePeak_iff, isCycleValley_iff, isCycleDoubleFall_iff,
      isCycleDoubleRise_iff, isFixedPtAt_iff, hrec, harec, hsymm, dpermRev_apply_val, hrlt,
      hltr, Fin.rev_eq_iff, isOddPos_rev, isEvenPos_rev, and_comm, and_left_comm, and_assoc]
/-- Symmetry of `firstPoly` under simultaneous reversal of odd- and even-indexed variables. -/
theorem firstPoly_symm (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      firstPoly y₁ y₂ x₁ x₂ v₁ v₂ u₁ u₂ wₒ wₑ zₒ zₑ n := by
  rw [firstPoly_def, firstPoly_def, ← Equiv.sum_comp (dpermRev n)]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [dpermRev_stats σ]; ring
/-- Generating series of `|DPerm n|` as a T-fraction. -/
theorem card_dperm_tFraction :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : R)) =
      tFraction (paritySeq (fun k ↦ ((k + 1 : ℕ) : R) ^ 2) fun k ↦ ((k + 2 : ℕ) : R) ^ 2)
        (firstDelta 1 1) := by
  simp only [show ∀ n : ℕ, (Fintype.card (DPerm n) : R) = firstPoly 1 1 1 1 1 1 1 1 1 1 1 1 n
    from fun _ ↦ by simp [firstPoly_def], firstPoly_tFraction]
  exact tFraction_congr
    (paritySeq_congr (fun _ ↦ by push_cast; ring) fun _ ↦ by push_cast; ring) fun _ ↦ rfl
private abbrev firstCoreTerm {n : ℕ} (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (σ : DPerm n) : R :=
  x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
  u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1
private theorem firstPoly_subtype_eq {n : ℕ} (P : DPerm n → Prop) [DecidablePred P]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (g : DPerm n → R)
    (h0 : ∀ σ, ¬ P σ →
      wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 = 0)
    (h1 : ∀ σ, P σ →
      wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 = g σ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      ∑ σ : {σ : DPerm n // P σ}, firstCoreTerm x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ σ.1 * g σ.1 := by
  rw [firstPoly_def]; simp only [mul_assoc] at h0 h1 ⊢
  rw [sum_subtype_of_vanish P _ fun σ hnp ↦ by simp only [h0 σ hnp, mul_zero]]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [h1 σ.1 σ.2]
/-- Setting `zₑ = 0` in `firstPoly` restricts the sum to pure D-permutations `DPermPure n`. -/
theorem firstPoly_ze_zero_eq_dpermPure (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₒ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ 0 zₒ n = ∑ σ : DPermPure n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 *
      wₑ ^ evennrfix σ.1.1 * wₒ ^ oddnrfix σ.1.1 := by
  simpa only [firstCoreTerm, mul_assoc] using
    firstPoly_subtype_eq (fun σ : DPerm n ↦ IsPurePerm σ.1) x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ
    0 zₒ (fun σ ↦ wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1) (fun σ hnp ↦ by simp [zero_pow (mt
    (dperm_vanish_iff σ).1.mpr hnp)]) fun σ hp ↦ (by
      rw [← dperm_evenrar_eq_oddrar σ, (dperm_vanish_iff σ).1.mp hp]; simp)
/-- Setting `zₒ = 0` in `firstPoly` restricts the sum to pure D-permutations `DPermPure n`. -/
theorem firstPoly_zo_zero_eq_dpermPure (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ 0 n =
      firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ 0 0 n := by
  rw [firstPoly_def, firstPoly_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← dperm_evenrar_eq_oddrar σ]; rcases eq_or_ne (evenrar σ.1) 0 with h | h <;> simp [h]
/-- S-fraction for pure D-permutations weighted by the 10 record-and-cycle statistics. -/
theorem dpermPure_firstPoly_sFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermPure n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 *
      wₑ ^ evennrfix σ.1.1 * wₒ ^ oddnrfix σ.1.1) =
      sFraction (firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) := by
  simp only [← firstPoly_ze_zero_eq_dpermPure (R := R) (zₒ := 0), firstPoly_tFraction]
  exact tFraction_delta_zero (zero_mul _)
/-- Generating series of `|DPermPure n|` as an S-fraction. -/
theorem card_dpermPure_sFraction :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPermPure n) : R)) =
      sFraction (paritySeq (fun k ↦ ((k + 1 : ℕ) : R) ^ 2) fun k ↦ ((k + 2 : ℕ) : R) ^ 2) := by
  simpa only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (dpermPure_firstPoly_sFraction (1 : R) 1 1 1 1 1 1 1 1 1).trans (sFraction_congr
      (paritySeq_congr (fun _ ↦ by push_cast; ring) fun _ ↦ by push_cast; ring))
/-- Setting `zₑ = wₑ = 0` in `firstPoly` restricts the sum to `DPermE n`. -/
theorem firstPoly_ze_we_zero_eq_dpermE (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₒ zₒ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ 0 wₒ 0 zₒ n = ∑ σ : DPermE n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 *
      wₒ ^ oddnrfix σ.1.1 := by
  simpa only [firstCoreTerm, mul_assoc] using
    firstPoly_subtype_eq (fun σ : DPerm n ↦ IsESemiderangement σ.1) x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂
    0 wₒ 0 zₒ (fun σ ↦ wₒ ^ oddnrfix σ.1) (fun σ h ↦ by rcases not_and_or.mp (mt
    (dperm_vanish_iff σ).2.1.mpr h) with h | h <;> simp [zero_pow h]) fun σ h ↦ by
    have ⟨h1, h2⟩ := (dperm_vanish_iff σ).2.1.mp h; simp [← dperm_evenrar_eq_oddrar σ, h1, h2]
/-- Setting `zₒ = wₒ = 0` in `firstPoly` restricts the sum to `DPermO n`. -/
theorem firstPoly_zo_wo_zero_eq_dpermO (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ zₑ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ 0 zₑ 0 n = ∑ σ : DPermO n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 *
      wₑ ^ evennrfix σ.1.1 := by
  simpa only [firstCoreTerm, mul_assoc] using
    firstPoly_subtype_eq (fun σ : DPerm n ↦ IsOSemiderangement σ.1) x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂
    wₑ 0 zₑ 0 (fun σ ↦ wₑ ^ evennrfix σ.1) (fun σ h ↦ by rcases not_and_or.mp (mt
    (dperm_vanish_iff σ).2.2.1.mpr h) with h | h <;> simp [zero_pow h]) fun σ h ↦ by
    have ⟨h1, h2⟩ := (dperm_vanish_iff σ).2.2.1.mp h; simp [dperm_evenrar_eq_oddrar σ, h1, h2]
/-- S-fraction for D-e-semiderangements weighted by the 9 record-and-cycle statistics. -/
theorem dpermE_firstPoly_sFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₒ : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermE n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 *
      wₒ ^ oddnrfix σ.1.1) =
      sFraction (firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ 0 wₒ) := by
  simp only [← firstPoly_ze_we_zero_eq_dpermE (R := R) (zₒ := 0), firstPoly_tFraction]
  exact tFraction_delta_zero (zero_mul _)
/-- S-fraction for D-o-semiderangements weighted by the 9 record-and-cycle statistics. -/
theorem dpermO_firstPoly_sFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermO n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 *
      wₑ ^ evennrfix σ.1.1) =
      sFraction (firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ 0) := by
  simp only [← firstPoly_zo_wo_zero_eq_dpermO (R := R) (zₑ := 0), firstPoly_tFraction]
  exact tFraction_delta_zero (mul_zero _)
/-- Generating series of `|DPermE n|` as an S-fraction. -/
theorem card_dpermE_sFraction :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPermE n) : R)) = sFraction (paritySeq
      (fun k ↦ ((k + 1 : ℕ) : R) ^ 2) fun k ↦ ((k + 1 : ℕ) : R) * ((k + 2 : ℕ) : R)) := by
  simpa only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (dpermE_firstPoly_sFraction (1 : R) 1 1 1 1 1 1 1 1).trans (sFraction_congr
      (paritySeq_congr (fun _ ↦ by push_cast; ring) fun _ ↦ by push_cast; ring))
/-- Generating series of `|DPermO n|` as an S-fraction. -/
theorem card_dpermO_sFraction :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPermO n) : R)) = sFraction (paritySeq
      (fun k ↦ ((k + 1 : ℕ) : R) ^ 2) fun k ↦ ((k + 1 : ℕ) : R) * ((k + 2 : ℕ) : R)) := by
  simp only [Fintype.card_congr (dpermERevEquivO _).symm]; exact card_dpermE_sFraction
/-- Setting `zₑ = zₒ = wₑ = wₒ = 0` in `firstPoly` restricts the sum to `DPermEO n`. -/
theorem firstPoly_derangement_eq_dpermEO (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ 0 0 0 0 n = ∑ σ : DPermEO n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 := by
  simpa only [firstCoreTerm, mul_one] using
    firstPoly_subtype_eq (fun σ : DPerm n ↦ IsDerangementPerm σ.1) x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂
    0 0 0 0 (fun _ ↦ 1) (fun σ h ↦ by
      simp only [isDerangementPerm_iff_e_and_o, dperm_vanish_iff] at h
      rcases not_and_or.mp h with h | h <;> rcases not_and_or.mp h with h | h <;> simp [zero_pow h])
    fun σ h ↦ by
      have ⟨he, ho⟩ := (isDerangementPerm_iff_e_and_o σ.1).mp h
      have ⟨h1, h2⟩ := (dperm_vanish_iff σ).2.1.mp he
      have ⟨h3, h4⟩ := (dperm_vanish_iff σ).2.2.1.mp ho; simp [h1, h2, h3, h4]
/-- S-fraction for D-derangements weighted by the 8 cycle/record statistics. -/
theorem dpermEO_firstPoly_sFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermEO n,
      x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
      u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1) =
      sFraction (firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ 0 0) := by
  simp only [← firstPoly_derangement_eq_dpermEO, firstPoly_tFraction]
  exact tFraction_delta_zero (zero_mul _)
/-- Generating series of `|DPermEO n|` as an S-fraction. -/
theorem card_dpermEO_sFraction :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPermEO n) : R)) =
      sFraction (paritySeq (fun k ↦ ((k + 1 : ℕ) : R) ^ 2) fun k ↦ ((k + 1 : ℕ) : R) ^ 2) := by
  simpa only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (dpermEO_firstPoly_sFraction (1 : R) 1 1 1 1 1 1 1).trans (sFraction_congr
      (paritySeq_congr (fun _ ↦ by push_cast; ring) fun _ ↦ by push_cast; ring))
/-- Record-renouncing specialization (`x₁ = u₁, x₂ = u₂, y₁ = v₁, y₂ = v₂`) of `firstPoly`. -/
theorem firstPoly_renounce_records_tFraction (x₁ x₂ y₁ y₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ x₁ x₂ y₁ y₂ wₑ wₒ zₑ zₒ n) =
      tFraction (paritySeq (fun k ↦ ((k + 1 : ℕ) : R) ^ 2 * (x₁ * y₁))
        fun k ↦ (((k + 1 : ℕ) : R) * x₂ + wₑ) * (((k + 1 : ℕ) : R) * y₂ + wₒ))
        (firstDelta zₑ zₒ) := by
  rw [firstPoly_tFraction]; exact tFraction_congr
    (paritySeq_congr (fun _ ↦ by push_cast; ring) fun _ ↦ by push_cast; ring) fun _ ↦ rfl
/-- Partial-numerator sequence of the S-fraction for augmented `firstPoly`. -/
def firstAugmentedAlpha (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) : ℕ → R
  | 0 => 0 | 1 => zₑ * zₒ | m + 2 => firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ (m + 1)
/-- S-fraction for the augmented ordinary generating series of `firstPoly`. -/
theorem firstPoly_augmented_sFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) :
    1 + C (zₑ * zₒ) * X *
        (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n) =
      sFraction (firstAugmentedAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ) := by
  rw [firstPoly_tFraction, sFraction_def]
  exact tFraction_augment (α := firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (δ := firstDelta zₑ zₒ)
    (α' := firstAugmentedAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ) (δ' := 0) rfl (fun _ ↦ rfl)
    rfl rfl fun _ ↦ rfl
/-- Partial-numerator sequence of the restricted pure D-permutation T-fraction. -/
def firstRestrictedAlpha (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ : R) : ℕ → R :=
  paritySeq (fun k ↦ (x₂ + (k : R) * u₂ + wₑ) * (y₂ + (k : R) * v₂ + wₒ))
    fun k ↦ (x₁ + ((k + 1 : ℕ) : R) * u₁) * (y₁ + ((k + 1 : ℕ) : R) * v₁)
/-- T-fraction for the shifted pure D-permutation generating series (`zₑ = 0` or `zₒ = 0`). -/
theorem firstPoly_restricted_tFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ 0 zₒ (n + 1)) = C (x₁ * y₁) *
      tFraction (firstRestrictedAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (firstDelta x₁ y₁) ∧
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ 0 (n + 1)) = C (x₁ * y₁) *
      tFraction (firstRestrictedAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (firstDelta x₁ y₁) := by
  have ha1 : firstAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ 1 = x₁ * y₁ := by
    simpa using firstAlpha_odd x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ 0
  have h1 (z : R) := tFraction_restrict_seq
    (firstPoly_tFraction x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ 0 z) (by simp) rfl
    (α := firstRestrictedAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (δ := firstDelta x₁ y₁) (fun m ↦ by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k + 1 = 2 * k + 1 by omega, show k + k + 2 = 2 * k + 2 by omega,
          firstRestrictedAlpha, paritySeq_odd, firstAlpha_even]
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by
          omega, firstRestrictedAlpha, paritySeq_even, firstAlpha_odd]) ha1.symm fun _ ↦ rfl
  exact ⟨by simpa only [ha1] using h1 zₒ,
    by simpa only [firstPoly_zo_zero_eq_dpermPure, ha1] using h1 0⟩
/-- Partial-numerator sequence of the alternative first T-fraction. -/
def firstAltAlpha (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ : R) : ℕ → R :=
  paritySeq (fun k ↦ (x₂ + (k : R) * u₂ + wₑ) * (y₁ + (k : R) * v₁))
    fun k ↦ (x₁ + (k : R) * u₁) * (y₂ + (k : R) * v₂ + wₒ)
/-- Partial-denominator sequence of the alternative first T-fraction. -/
def firstAltDelta (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) : ℕ → R
  | 0 => 0 | 1 => (x₁ - x₂ - wₑ) * y₁ + zₑ * zₒ
  | m + 2 => if Even m then 0 else let k := m / 2
      (x₁ - x₂ - wₑ) * (y₁ - y₂ + ((k + 1 : ℕ) : R) * v₁ - (k : R) * v₂ - wₒ) +
        (u₁ - u₂) * (((k + 1 : ℕ) : R) * y₁ - (k : R) * y₂ +
          ((k + 1 : ℕ) ^ 2 : R) * v₁ - (k : R) ^ 2 * v₂ - (k : R) * wₒ)
/-- Alternative T-fraction representation of the generating series of `firstPoly`. -/
theorem firstPoly_alt_tFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n) =
      tFraction (firstAltAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ)
        (firstAltDelta x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ) := by
  rw [firstPoly_tFraction]; refine tFraction_eq_of_even_contraction
    (fun k ↦ by rw [show 2 * (k + 1) = k * 2 + 2 by ring]; rfl)
    (fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega]
                simp [firstAltDelta, show Even (2 * k) from ⟨k, by ring⟩])
    (by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, firstAlpha_odd, firstAltAlpha, paritySeq_odd]
        change _ + zₑ * zₒ = _ + ((x₁ - x₂ - wₑ) * y₁ + zₑ * zₒ); simp; ring)
    (fun k ↦ by
      rw [firstAlpha_even, show 2 * k + 3 = 2 * (k + 1) + 1 by omega, firstAlpha_odd,
        firstAltAlpha, paritySeq_even, paritySeq_odd]
      change _ + firstDelta zₑ zₒ ((2 * k + 1) + 2) =
        _ + firstAltDelta x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ ((2 * k + 1) + 2)
      simp only [firstDelta_add_two, firstAltDelta, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩,
        show (2 * k + 1) / 2 = k by omega, ↓reduceIte]; push_cast; ring)
    fun k ↦ by
      rw [firstAlpha_odd, firstAlpha_even, firstAltAlpha, paritySeq_odd, paritySeq_even]; ring
/-- Odd/even-reversed alternative T-fraction for `firstPoly`. -/
theorem firstPoly_alt_rev_tFraction (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n) =
      tFraction (firstAltAlpha y₁ y₂ x₁ x₂ v₁ v₂ u₁ u₂ wₒ wₑ)
        (firstAltDelta y₁ y₂ x₁ x₂ v₁ v₂ u₁ u₂ wₒ wₑ zₒ zₑ) := by
  simp only [firstPoly_symm x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ, firstPoly_alt_tFraction]
/-- Partial-numerator sequence of the odd-weight-specialized alternative T-fraction. -/
def firstAltSpecAlpha (x₁ x₂ u₁ u₂ wₑ : R) : ℕ → R :=
  paritySeq (fun k ↦ ((k + 1 : ℕ) : R) * (x₂ + (k : R) * u₂ + wₑ))
    fun k ↦ ((k + 2 : ℕ) : R) * (x₁ + (k : R) * u₁)
/-- Partial-denominator sequence of the odd-weight-specialized alternative T-fraction. -/
def firstAltSpecDelta (x₁ x₂ u₁ u₂ wₑ zₑ : R) : ℕ → R
  | 0 => 0 | 1 => x₁ - x₂ + zₑ - wₑ
  | m + 2 => if Even m then 0 else ((m / 2 + 2 : ℕ) : R) * (u₁ - u₂)
/-- Specialized alternative T-fraction for `firstPoly` at `y₁ = y₂ = v₁ = v₂ = wₒ = zₒ = 1`. -/
theorem firstPoly_alt_spec_tFraction (x₁ x₂ u₁ u₂ wₑ zₑ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ x₂ 1 1 u₁ u₂ 1 1 wₑ 1 zₑ 1 n) =
      tFraction (firstAltSpecAlpha x₁ x₂ u₁ u₂ wₑ) (firstAltSpecDelta x₁ x₂ u₁ u₂ wₑ zₑ) := by
  rw [firstPoly_alt_tFraction]; refine tFraction_congr
    (paritySeq_congr (fun _ ↦ by push_cast; ring) fun _ ↦ by push_cast; ring) fun
    | 0 => by change (x₁ - x₂ - wₑ) * 1 + zₑ * 1 = x₁ - x₂ + zₑ - wₑ; ring
    | m + 1 => by rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
                  · simp [firstAltDelta, firstAltSpecDelta, show Even (k + k) from ⟨k, rfl⟩]
                  · simp only [firstAltDelta, firstAltSpecDelta, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩,
                      show (2 * k + 1) / 2 = k by omega, ↓reduceIte]; push_cast; ring
/-- Partial-numerator sequence of the 3-variable S-fraction for `firstStarPoly`. -/
def firstStarAlpha (x u wₑ : R) : ℕ → R :=
  paritySeq (fun k ↦ ((k + 1 : ℕ) : R) * (x + (k : R) * u + wₑ))
    fun k ↦ ((k + 2 : ℕ) : R) * (x + (k : R) * u)
/-- S-fraction representation of the generating series of `firstStarPoly`. -/
theorem firstStarPoly_sFraction (x u wₑ : R) :
    (PowerSeries.mk fun n ↦ firstStarPoly x u wₑ n) = sFraction (firstStarAlpha x u wₑ) := by
  simp only [firstStarPoly_eq_firstStarPqPoly, firstStarPqPoly_sFraction]
  exact sFraction_congr (paritySeq_congr (fun _ ↦ by simp) fun _ ↦ by simp)
/-- `wₑ`-cancellation S-fraction at `x₂ = x₁ + zₑ - wₑ` and `u₂ = u₁`. -/
theorem firstPoly_we_cancel_sFraction (x₁ u₁ wₑ zₑ : R) :
    (PowerSeries.mk fun n ↦ firstPoly x₁ (x₁ + zₑ - wₑ) 1 1 u₁ u₁ 1 1 wₑ 1 zₑ 1 n) =
      sFraction (firstStarAlpha x₁ u₁ zₑ) := by
  rw [firstPoly_alt_spec_tFraction, sFraction_def]
  refine tFraction_congr (paritySeq_congr (fun _ ↦ by ring) fun _ ↦ rfl) fun m ↦ ?_
  rcases m with _ | m <;> [change x₁ - (x₁ + zₑ - wₑ) + zₑ - wₑ = 0; simp [firstAltSpecDelta]]; ring
/-- At `λ = 1`, `xylamPoly x y 1 n` equals `firstPoly x x y y 1 1 1 1 1 1 x x n`. -/
theorem xylamPoly_one_eq_firstPoly (x y : R) (n : ℕ) :
    xylamPoly x y 1 n = firstPoly x x y y 1 1 1 1 1 1 x x n := by
  rw [xylamPoly_eq_secondConjPoly, secondConjPoly_def, firstPoly_def]; simp
/-- Partial-numerator sequence `β_n` of the `λ = 1` J-fraction for `xylamPoly x y 1`. -/
def xylamOneBeta (x y : R) (n : ℕ) : R :=
  (x + ((n - 1 : ℕ) : R)) * (x + (n : R)) * (y + ((n - 1 : ℕ) : R)) * (y + (n : R))
/-- Partial-denominator sequence `γ_n` of the `λ = 1` J-fraction for `xylamPoly x y 1`. -/
def xylamOneGamma (x y : R) : ℕ → R
  | 0 => x * (x + y) | n + 1 => 2 * (x + ((n + 1 : ℕ) : R)) * (y + ((n + 1 : ℕ) : R))
/-- J-fraction representation of the generating series of `xylamPoly x y 1`. -/
theorem xylamPoly_lam_one_jFraction (x y : R) :
    (PowerSeries.mk fun n ↦ xylamPoly x y 1 n) =
      jFraction (xylamOneBeta x y) (xylamOneGamma x y) := by
  simp only [xylamPoly_one_eq_firstPoly]; rw [firstPoly_tFraction]
  refine tFraction_even_contraction (fun k ↦ by rw [show 2 * (k + 1) = k * 2 + 2 by ring]; rfl)
    (by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, firstAlpha_odd]; simp [xylamOneGamma]; ring)
    (fun n ↦ by
      rw [firstAlpha_even, show 2 * n + 3 = 2 * (n + 1) + 1 by omega, firstAlpha_odd,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, firstDelta_add_two]
      simp only [xylamOneGamma]; push_cast; ring)
    fun n ↦ by
      rw [firstAlpha_odd, firstAlpha_even]; simp only [xylamOneBeta, Nat.add_sub_cancel]
      push_cast; ring
end BasicTFraction

end
end Papers.arxiv_2212_07232
