module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.LocalStieltjes
public import Papers.arxiv_2206_07006.Model

/-!
# Stochastic Ring Network: Slotted-Ring Model (`n ≤ c` and `n > c`)

Formalization of Section 6.1 (`\label{subsec: slotted-ring model}`) of
*Stability of a Stochastic Ring Network* (`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager,
Michel Mandjes, Sem Borst). Sections 6.2, 6.3, and Appendix A are formalized in the sibling module
`Papers.«arxiv-2206.07006».RelatedModels`.

## Main declarations

* `SlottedRingNetwork`: slotted-ring parameter bundle `(n, c, lam, dest)`.
* `slottedSurvTail`, `slottedStationExitProb`,
  `slottedVisitProb`: destination-routing exit and visit probabilities.
* `slottedRingToRingNetworkLe`, `b_slottedRingToRingNetworkLe`,
  `slottedRingToRingNetworkLe_stability_iff`: `n ≤ c` embedding into `RingNetwork c`.
* `slottedLcm`, `slottedM`, `slottedK`,
  `slotCellSet`, `stationCellSet`,
  `stationCellEquiv`, `slottedArrivalRate`,
  `slottedExitProb`, `slottedAuxRingNetwork`,
  `slottedB`, `slottedB_ring_equation`,
  `slottedRho`, `slotted_rho_lt_inv_m_iff`:
  `n > c` `lcm(n, c)` embedding and stability threshold equivalence.
* `SlottedFluidConstraint`, `slottedIdleTime`,
  `slottedResidualWork`, `slottedResidualWork_evolution`,
  `slottedCircularityBound`,
  `slotted_ring_constrained_fluid_stability`,
  `exists_nondegenerate_slottedRing_fluid_witness`:
  constrained fluid model equations, residual-work evolution, finite-time draining, and
  non-degenerate witness.

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec6.tex` (`\label{subsec: slotted-ring model}`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology Fin.NatCast

namespace Papers.arxiv_2206_07006

/-! ### Section 6.1: Slotted-ring model (`n ≤ c` and `n > c`) -/

section SlottedRing

/-- Parameter bundle for a continuous-time slotted-ring network (`[vArem1990]`) with `n > 0`
stations, `c > 0` slots, exogenous arrival rates `lam`, and destination probabilities `dest`. -/
@[ext]
structure SlottedRingNetwork (n c : ℕ) where
  /-- Number of stations is positive. -/
  n_pos : 0 < n
  /-- Number of slots is positive. -/
  c_pos : 0 < c
  /-- Exogenous packet arrival rates `λ_i ≥ 0` at each station `i : Fin n`. -/
  lam : Fin n → ℝ
  /-- Nonnegativity of arrival rates. -/
  lam_nonneg : ∀ i, 0 ≤ lam i
  /-- Destination routing distribution `dest j l`: probability a packet entering at station `j`
  is destined for station `l`. -/
  dest : Fin n → Fin n → ℝ
  /-- Nonnegativity of destination probabilities. -/
  dest_nonneg : ∀ j l, 0 ≤ dest j l
  /-- Destination probabilities sum to `1` for every origin station `j`. -/
  sum_dest_eq_one : ∀ j, ∑ l : Fin n, dest j l = 1

/-- Tail sum `∑_{m=d}^{n-1} dest j (j + 1 + m)` of destination probabilities remaining after
traversing `d` downstream stations from `j`. -/
def slottedSurvTail {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c) (j : Fin n) (d : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico d n, sr.dest j (j + 1 + (m : Fin n))

private lemma slottedSurvTail_zero {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c) (j : Fin n) :
    slottedSurvTail sr j 0 = 1 := by
  dsimp only [slottedSurvTail]
  rw [Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ sr.dest j (j + 1 + (m : Fin n)))]
  simpa [Fin.cast_val_eq_self] using (Fintype.sum_equiv (Equiv.addLeft (j + 1))
    (fun m : Fin n ↦ sr.dest j (j + 1 + m)) (fun l ↦ sr.dest j l) fun _ ↦ rfl).trans
    (sr.sum_dest_eq_one j)

private lemma slottedSurvTail_eq_add {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c) (j : Fin n)
    {d : ℕ} (hd : d < n) :
    slottedSurvTail sr j d = sr.dest j (j + 1 + (d : Fin n)) + slottedSurvTail sr j (d + 1) := by
  dsimp only [slottedSurvTail]; rw [Finset.sum_eq_sum_Ico_succ_bot hd]

/-- Conditional station-level exit probability `q_{ij}` reproducing the destination routing
`dest`. -/
noncomputable def slottedStationExitProb {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c)
    (i j : Fin n) : ℝ :=
  let S := slottedSurvTail sr j (i - (j + 1) : Fin n).val
  if S = 0 then 1 else sr.dest j i / S

private lemma slottedStationExitProb_nonneg {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c)
    (i j : Fin n) : 0 ≤ slottedStationExitProb sr i j := by
  classical
  dsimp only [slottedStationExitProb]; split_ifs
  exacts [zero_le_one,
    div_nonneg (sr.dest_nonneg j i) (Finset.sum_nonneg fun _ _ ↦ sr.dest_nonneg j _)]

private lemma slottedStationExitProb_le_one {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c)
    (i j : Fin n) : slottedStationExitProb sr i j ≤ 1 := by
  classical
  dsimp only [slottedStationExitProb]; split_ifs with hS
  · exact le_rfl
  · have hpos : 0 < slottedSurvTail sr j (i - (j + 1) : Fin n).val :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sr.dest_nonneg j _) (Ne.symm hS)
    rw [div_le_one hpos, slottedSurvTail_eq_add sr j (Fin.isLt _), Fin.cast_val_eq_self,
      add_sub_cancel]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sr.dest_nonneg j _)

private lemma prod_one_sub_slottedStationExitProb_range {n c : ℕ} [NeZero n]
    (sr : SlottedRingNetwork n c) (j : Fin n) : ∀ d ≤ n,
    ∏ m ∈ Finset.range d, (1 - slottedStationExitProb sr (j + 1 + (m : Fin n)) j) =
      slottedSurvTail sr j d := by
  intro d hd; induction d with
  | zero => simp [slottedSurvTail_zero]
  | succ d ih =>
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hd)]
    have hidx : ((j + 1 + (d : Fin n)) - (j + 1) : Fin n).val = d := by
      have hsub : j + 1 + (d : Fin n) - (j + 1) = (d : Fin n) := by abel
      rw [hsub, Fin.val_natCast, Nat.mod_eq_of_lt hd]
    have hstep := slottedSurvTail_eq_add sr j hd
    dsimp only [slottedStationExitProb]; rw [hidx]; split_ifs with hS
    · have h0 : slottedSurvTail sr j (d + 1) = 0 := by
        linarith [sr.dest_nonneg j (j + 1 + (d : Fin n)),
          show 0 ≤ slottedSurvTail sr j (d + 1) from Finset.sum_nonneg fun _ _ ↦ sr.dest_nonneg j _]
      simp [hS, h0]
    · have : slottedSurvTail sr j d - sr.dest j (j + 1 + (d : Fin n)) =
          slottedSurvTail sr j (d + 1) := by linarith
      field_simp [hS]; linarith

private lemma prod_one_sub_slottedStationExitProb_eq_zero {n c : ℕ} [NeZero n]
    (sr : SlottedRingNetwork n c) (j : Fin n) :
    ∏ l : Fin n, (1 - slottedStationExitProb sr l j) = 0 := by
  have h1 := prod_one_sub_slottedStationExitProb_range sr j n le_rfl
  simp only [slottedSurvTail, Finset.Ico_self, Finset.sum_empty] at h1
  rw [← h1, ← Fin.prod_univ_eq_prod_range
    (fun m : ℕ ↦ 1 - slottedStationExitProb sr (j + 1 + (m : Fin n)) j) n]
  simp_rw [Fin.cast_val_eq_self]
  exact (Fintype.prod_equiv (Equiv.addLeft (j + 1))
    (fun m : Fin n ↦ 1 - slottedStationExitProb sr (j + 1 + m) j)
    (fun l ↦ 1 - slottedStationExitProb sr l j) fun _ ↦ rfl).symm

/-- Probability (and expected visit count) that a packet entering at station `j` traverses
station `i` before leaving. -/
def slottedVisitProb {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c) (i j : Fin n) : ℝ :=
  slottedSurvTail sr j (i - (j + 1) : Fin n).val

private lemma ring_recurrence_unique {L : ℕ} [NeZero L] (q : Fin L → Fin L → ℝ) (j : Fin L)
    (hq : ∏ l : Fin L, (1 - q l j) < 1) (c₀ : ℝ) (x y : Fin L → ℝ)
    (hx : ∀ k, x (k + 1) = (if k = j then c₀ else 0) + (1 - q k j) * x k)
    (hy : ∀ k, y (k + 1) = (if k = j then c₀ else 0) + (1 - q k j) * y k) (i : Fin L) :
    x i = y i := by
  let d (k : Fin L) : ℝ := x k - y k
  have hd_step (k : Fin L) : d (k + 1) = (1 - q k j) * d k := by dsimp [d]; rw [hx k, hy k]; ring
  have hd_iter (m : ℕ) :
      d (i + (m : Fin L)) = (∏ r ∈ Finset.range m, (1 - q (i + (r : Fin L)) j)) * d i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hd_step, ih, Finset.prod_range_succ]; ring
  have hL := hd_iter L; have hL0 : (L : Fin L) = 0 := by simp
  have hprod : (∏ r ∈ Finset.range L, (1 - q (i + (r : Fin L)) j)) = ∏ l : Fin L, (1 - q l j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun r : ℕ ↦ 1 - q (i + (r : Fin L)) j) L]
    simp_rw [Fin.cast_val_eq_self]
    exact Fintype.prod_equiv (Equiv.addLeft i)
      (fun r : Fin L ↦ 1 - q (i + r) j) (fun l ↦ 1 - q l j) fun _ ↦ rfl
  rw [hL0, add_zero, hprod] at hL
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (1 - ∏ l : Fin L, (1 - q l j)) * d i = 0)).resolve_left (sub_pos.mpr hq).ne')

private lemma prod_fin_castLE {n c : ℕ} (hnc : n ≤ c) (f : Fin c → ℝ)
    (hf1 : ∀ l : Fin c, ¬ l.val < n → f l = 1) :
    ∏ l : Fin c, f l = ∏ a : Fin n, f (Fin.castLE hnc a) := by
  let S : Finset (Fin c) := Finset.univ.image (Fin.castLE hnc)
  have hrest : ∏ l ∈ Finset.univ \ S, f l = 1 := Finset.prod_eq_one fun l hl ↦
    hf1 l fun hlt ↦ (Finset.mem_sdiff.mp hl).2
      (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [← Finset.prod_sdiff (Finset.subset_univ S), hrest, one_mul]
  exact Finset.prod_image fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma sum_fin_castLE {n c : ℕ} (hnc : n ≤ c) (f : Fin c → ℝ)
    (hf0 : ∀ l : Fin c, ¬ l.val < n → f l = 0) :
    ∑ l : Fin c, f l = ∑ a : Fin n, f (Fin.castLE hnc a) := by
  let S : Finset (Fin c) := Finset.univ.image (Fin.castLE hnc)
  have hrest : ∑ l ∈ Finset.univ \ S, f l = 0 := Finset.sum_eq_zero fun l hl ↦
    hf0 l fun hlt ↦ (Finset.mem_sdiff.mp hl).2
      (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hrest, zero_add]
  exact Finset.sum_image fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma fin_add_one_add_val {L : ℕ} [NeZero L] (a : Fin L) (m : ℕ) :
    (a + 1 + (m : Fin L)).val = (a.val + 1 + m) % L := by
  have h1 : (a + 1 : Fin L).val = (a.val + 1) % L := by
    rw [Fin.val_add, show (1 : Fin L) = ((1 : ℕ) : Fin L) from rfl, Fin.val_natCast,
      Nat.add_mod_mod]
  rw [Fin.val_add, h1, Fin.val_natCast, Nat.mod_add_mod, Nat.add_mod_mod]

/-- Mapping a slotted-ring network with `n ≤ c` stations/slots to a `RingNetwork c` (`L = c`,
`p_i = λ_i` for `i < n` and `0` for `i ≥ n`). -/
noncomputable def slottedRingToRingNetworkLe {n c : ℕ} [NeZero n] (sr : SlottedRingNetwork n c)
    (hnc : n ≤ c) (hlam : ∀ i : Fin n, sr.lam i < 1) : RingNetwork c where
  p i := if hi : i.val < n then sr.lam ⟨i.val, hi⟩ else 0
  q i j := if hj : j.val < n then
    if hi : i.val < n then slottedStationExitProb sr ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 1
  p_nonneg i := by split_ifs; exacts [sr.lam_nonneg _, le_rfl]
  p_lt_one i := by split_ifs; exacts [hlam _, zero_lt_one]
  q_nonneg i j := by
    split_ifs; exacts [slottedStationExitProb_nonneg sr _ _, le_rfl, zero_le_one]
  q_le_one i j := by
    split_ifs; exacts [slottedStationExitProb_le_one sr _ _, zero_le_one, le_rfl]
  prod_one_sub_q_lt_one j := by
    by_cases hj : j.val < n
    · have hsub : ∏ l : Fin c, (1 - if hj' : j.val < n then
          if hi : l.val < n then slottedStationExitProb sr ⟨l.val, hi⟩ ⟨j.val, hj'⟩ else 0
          else 1) = ∏ a : Fin n, (1 - slottedStationExitProb sr a ⟨j.val, hj⟩) := by
        rw [prod_fin_castLE hnc _ (fun l hnot ↦ by simp [hj, hnot])]
        exact Finset.prod_congr rfl fun a _ ↦ by simp [hj, a.isLt]
      rw [hsub, prod_one_sub_slottedStationExitProb_eq_zero]; exact zero_lt_one
    · have hp0 : (∏ l : Fin c, (1 - if hj' : j.val < n then
          if hi : l.val < n then slottedStationExitProb sr ⟨l.val, hi⟩ ⟨j.val, hj'⟩ else 0
          else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, sr.c_pos⟩ : Fin c)) (by simp [hj])
      rw [hp0]; exact zero_lt_one

/-- For `n ≤ c`, the expected cell visit counts `b_{ij}` of `slottedRingToRingNetworkLe` at
station cells match `slottedVisitProb sr i j`. -/
theorem b_slottedRingToRingNetworkLe {n c : ℕ} [NeZero n] [NeZero c] (sr : SlottedRingNetwork n c)
    (hnc : n ≤ c) (hlam : ∀ i : Fin n, sr.lam i < 1) (i j : Fin n) :
    b (slottedRingToRingNetworkLe sr hnc hlam) (Fin.castLE hnc i) (Fin.castLE hnc j) =
      slottedVisitProb sr i j := by
  let net := slottedRingToRingNetworkLe sr hnc hlam
  let i' := Fin.castLE hnc i; let j' := Fin.castLE hnc j
  have hi_lt : i.val < n := i.isLt; have hj_lt : j.val < n := j.isLt
  have hprod0 : ∏ l : Fin c, (1 - net.q l j') = 0 := by
    rw [prod_fin_castLE hnc _ (fun l hnot ↦ by
      simp [net, slottedRingToRingNetworkLe, j', j.isLt, hnot])]
    simpa [net, slottedRingToRingNetworkLe, j', j.isLt] using
      prod_one_sub_slottedStationExitProb_eq_zero sr j
  have hsurv_prod (k : ℕ) :
      sojournSurv net j' k = ∏ m ∈ Finset.range k, (1 - net.q (j' + 1 + (m : Fin c)) j') := by
    induction k with
    | zero => simp [sojournSurv_zero]
    | succ k ih => rw [sojournSurv_succ, ih, Finset.prod_range_succ]
  rw [b_def, hprod0, sub_zero, div_one, hsurv_prod]
  have hval_add (a : Fin n) (m : ℕ) (hm : a.val + 1 + m < n) :
      (Fin.castLE hnc a + 1 + (m : Fin c)).val = a.val + 1 + m ∧
      (a + 1 + (m : Fin n)).val = a.val + 1 + m :=
    ⟨by rw [fin_add_one_add_val, Fin.val_castLE, Nat.mod_eq_of_lt (by omega)],
     by rw [fin_add_one_add_val, Nat.mod_eq_of_lt hm]⟩
  have hdn_dist (a b : Fin n) : (a - (b + 1) : Fin n).val =
      if b.val + 1 ≤ a.val then a.val - (b.val + 1) else a.val + n - (b.val + 1) := by
    by_cases hba : b.val + 1 ≤ a.val
    · simp only [hba, ↓reduceIte]; rw [Fin.val_sub, show (b + 1 : Fin n).val = b.val + 1 by
        rw [show (1 : Fin n) = ((1 : ℕ) : Fin n) from rfl, Fin.val_add, Fin.val_natCast,
          Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)],
        show n - (b.val + 1) + a.val = n + (a.val - (b.val + 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hba, ↓reduceIte]; by_cases hb1 : b.val + 1 = n
      · have h0 : b + 1 = 0 := by
          ext; rw [show (1 : Fin n) = ((1 : ℕ) : Fin n) from rfl, Fin.val_add, Fin.val_natCast,
            Nat.add_mod_mod, hb1, Nat.mod_self, Fin.val_zero]
        rw [h0, sub_zero, hb1]; omega
      · rw [Fin.val_sub, show (b + 1 : Fin n).val = b.val + 1 by
          rw [show (1 : Fin n) = ((1 : ℕ) : Fin n) from rfl, Fin.val_add, Fin.val_natCast,
            Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)],
          Nat.mod_eq_of_lt (by omega)]; omega
  have hdc_dist : (i' - (j' + 1) : Fin c).val =
      if j.val + 1 ≤ i.val then i.val - (j.val + 1) else i.val + c - (j.val + 1) := by
    by_cases hji : j.val + 1 ≤ i.val
    · simp only [hji, ↓reduceIte]; rw [Fin.val_sub, show (j' + 1 : Fin c).val = j.val + 1 by
        rw [show (1 : Fin c) = ((1 : ℕ) : Fin c) from rfl, Fin.val_add, Fin.val_natCast,
          Nat.add_mod_mod, Fin.val_castLE, Nat.mod_eq_of_lt (by omega)],
        Fin.val_castLE, show c - (j.val + 1) + i.val = c + (i.val - (j.val + 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hji, ↓reduceIte]; by_cases hj1 : j.val + 1 = c
      · have h0 : j' + 1 = 0 := by
          ext; rw [show (1 : Fin c) = ((1 : ℕ) : Fin c) from rfl, Fin.val_add, Fin.val_natCast,
            Nat.add_mod_mod, Fin.val_castLE, hj1, Nat.mod_self, Fin.val_zero]
        rw [h0, sub_zero, Fin.val_castLE, hj1]; omega
      · rw [Fin.val_sub, show (j' + 1 : Fin c).val = j.val + 1 by
          rw [show (1 : Fin c) = ((1 : ℕ) : Fin c) from rfl, Fin.val_add, Fin.val_natCast,
            Nat.add_mod_mod, Fin.val_castLE, Nat.mod_eq_of_lt (by omega)],
          Fin.val_castLE, Nat.mod_eq_of_lt (by omega)]; omega
  have hterm_eq (m_c m_n : ℕ) (hc : (j' + 1 + (m_c : Fin c)).val < n)
      (heq : (⟨(j' + 1 + (m_c : Fin c)).val, hc⟩ : Fin n) = j + 1 + (m_n : Fin n)) :
      1 - net.q (j' + 1 + (m_c : Fin c)) j' =
        1 - slottedStationExitProb sr (j + 1 + (m_n : Fin n)) j := by
    simp [net, slottedRingToRingNetworkLe, j', j.isLt, hc, heq]
  have hsplit :
      ∏ m ∈ Finset.range (i' - (j' + 1) : Fin c).val, (1 - net.q (j' + 1 + (m : Fin c)) j') =
      ∏ m ∈ Finset.range (i - (j + 1) : Fin n).val,
        (1 - slottedStationExitProb sr (j + 1 + (m : Fin n)) j) := by
    by_cases hji : j.val + 1 ≤ i.val
    · rw [hdc_dist, hdn_dist]; simp only [hji, ↓reduceIte]
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hm_lt := Finset.mem_range.mp hm
      have ⟨hvc, hvn⟩ := hval_add j m (by omega)
      exact hterm_eq m m (by rw [hvc]; omega) (Fin.ext (hvc.trans hvn.symm))
    · rw [hdc_dist, hdn_dist]; simp only [hji, ↓reduceIte]
      let f_c (m : ℕ) := 1 - net.q (j' + 1 + (m : Fin c)) j'
      let A := n - (j.val + 1); let B := c - n; let C := i.val
      rw [show i.val + c - (j.val + 1) = A + B + C by omega,
        show i.val + n - (j.val + 1) = A + C by omega,
        Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
      have hB : ∏ m ∈ Finset.range B, f_c (A + m) = 1 := Finset.prod_eq_one fun m hm ↦ by
        have hm_lt := Finset.mem_range.mp hm
        have hvc : (j' + 1 + ((A + m : ℕ) : Fin c)).val = n + m := by
          rw [fin_add_one_add_val, Fin.val_castLE, show j.val + 1 + (A + m) = n + m by omega,
            Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬ (j' + 1 + ((A + m : ℕ) : Fin c)).val < n := by rw [hvc]; omega
        have hq0 : net.q (j' + 1 + ((A + m : ℕ) : Fin c)) j' = 0 := by
          dsimp only [net, slottedRingToRingNetworkLe]
          simp only [j', Fin.val_castLE, j.isLt, hnot, ↓reduceDIte]
        dsimp only [f_c]; rw [hq0, sub_zero]
      have hA : ∏ m ∈ Finset.range A, f_c m =
          ∏ m ∈ Finset.range A, (1 - slottedStationExitProb sr (j + 1 + (m : Fin n)) j) :=
        Finset.prod_congr rfl fun m hm ↦ by
          have hm_lt := Finset.mem_range.mp hm
          have ⟨hvc, hvn⟩ := hval_add j m (by omega)
          exact hterm_eq m m (by rw [hvc]; omega) (Fin.ext (hvc.trans hvn.symm))
      have hC : ∏ m ∈ Finset.range C, f_c (A + B + m) =
          ∏ m ∈ Finset.range C, (1 - slottedStationExitProb sr (j + 1 + ((A + m : ℕ) : Fin n)) j) :=
        Finset.prod_congr rfl fun m hm ↦ by
          have hm_lt := Finset.mem_range.mp hm
          have hvc : (j' + 1 + ((A + B + m : ℕ) : Fin c)).val = m := by
            rw [fin_add_one_add_val, Fin.val_castLE,
              show j.val + 1 + (A + B + m) = c + m by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hvn : (j + 1 + ((A + m : ℕ) : Fin n)).val = m := by
            rw [fin_add_one_add_val, show j.val + 1 + (A + m) = n + m by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          exact hterm_eq (A + B + m) (A + m) (by rw [hvc]; omega) (Fin.ext (hvc.trans hvn.symm))
      rw [hB, mul_one, hA, hC]
  rw [hsplit]; exact prod_one_sub_slottedStationExitProb_range sr j _ (Fin.isLt _).le

/-- For `n ≤ c`, the `RingNetwork c` stability condition `p_i < π_{i0}` is equivalent to the
slotted-ring stability condition `λ_i < 1 - ∑_j slottedVisitProb sr i j * λ_j` for `i : Fin n`. -/
theorem slottedRingToRingNetworkLe_stability_iff {n c : ℕ} [NeZero n] [NeZero c]
    (sr : SlottedRingNetwork n c) (hnc : n ≤ c) (hlam : ∀ i : Fin n, sr.lam i < 1) :
    (∀ i : Fin c, (slottedRingToRingNetworkLe sr hnc hlam).p i <
        marginalStationaryProb (slottedRingToRingNetworkLe sr hnc hlam) i 0) ↔
      (∀ i : Fin n, sr.lam i < 1 - ∑ j : Fin n, slottedVisitProb sr i j * sr.lam j) := by
  let net := slottedRingToRingNetworkLe sr hnc hlam
  have hsum_eq (i' : Fin c) :
      (∑ j' : Fin c, b net i' j' * net.p j') =
        ∑ j : Fin n, b net i' (Fin.castLE hnc j) * sr.lam j := by
    rw [sum_fin_castLE hnc _ (fun l hnot ↦ by simp [net, slottedRingToRingNetworkLe, hnot])]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [net, slottedRingToRingNetworkLe, j.isLt]
  constructor
  · intro h i; have hi := h (Fin.castLE hnc i); rw [marginalStationaryProb_zero, hsum_eq] at hi
    rw [show net.p (Fin.castLE hnc i) = sr.lam i by
      simp [net, slottedRingToRingNetworkLe, i.isLt]] at hi
    have hbi (j : Fin n) : b net (Fin.castLE hnc i) (Fin.castLE hnc j) = slottedVisitProb sr i j :=
      b_slottedRingToRingNetworkLe sr hnc hlam i j
    simp_rw [hbi] at hi; exact hi
  · intro h i'; rw [marginalStationaryProb_zero, hsum_eq]
    by_cases hi : i'.val < n
    · rw [show net.p i' = sr.lam ⟨i'.val, hi⟩ by simp [net, slottedRingToRingNetworkLe, hi]]
      have hbi (j : Fin n) : b net i' (Fin.castLE hnc j) = slottedVisitProb sr ⟨i'.val, hi⟩ j := by
        simpa using b_slottedRingToRingNetworkLe sr hnc hlam ⟨i'.val, hi⟩ j
      simp_rw [hbi]; exact h ⟨i'.val, hi⟩
    · rw [show net.p i' = 0 by simp [net, slottedRingToRingNetworkLe, hi]]
      have hb_eq (j : Fin n) :
          b net i' (Fin.castLE hnc j) = b net (0 : Fin c) (Fin.castLE hnc j) := by
        let j' := Fin.castLE hnc j
        have hind (m : ℕ) (hm : ∀ s < m, ¬ (i' + (s : Fin c)).val < n) :
            b net (i' + (m : Fin c)) j' = b net i' j' := by
          induction m with
          | zero => simp
          | succ m ih =>
            have hr := hm m (Nat.lt_succ_self m)
            have hne : i' + (m : Fin c) ≠ j' := fun heq ↦ hr (heq ▸ j.isLt)
            have hq : net.q (i' + (m : Fin c)) j' = 0 := by
              simp [net, slottedRingToRingNetworkLe, j', hr, j.isLt]
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc, b_ring_equation, ite_eq_right hne, hq,
              zero_add, sub_zero, one_mul, ih fun s hs ↦ hm s (hs.trans (Nat.lt_succ_self m))]
        have hwrap : i' + ((c - i'.val : ℕ) : Fin c) = (0 : Fin c) := by
          ext; rw [Fin.val_add, Fin.val_natCast, Fin.val_zero, Nat.add_mod_mod,
            Nat.add_sub_of_le i'.isLt.le, Nat.mod_self]
        rw [← hwrap]; refine (hind (c - i'.val) fun s hs ↦ ?_).symm
        have hs_lt : s < c := by omega
        have hval : (i' + (s : Fin c)).val = i'.val + s := by
          rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by omega)]
        rw [hval]; omega
      have hb0 (j : Fin n) : b net (0 : Fin c) (Fin.castLE hnc j) = slottedVisitProb sr 0 j :=
        b_slottedRingToRingNetworkLe sr hnc hlam 0 j
      simp_rw [hb_eq, hb0]
      let S := ∑ j : Fin n, slottedVisitProb sr 0 j * sr.lam j
      have h0' : sr.lam 0 < 1 - S := h 0
      have h0_nn : 0 ≤ sr.lam 0 := sr.lam_nonneg 0
      linarith

/-! #### General `n > c` (LCM construction, constraints, and constrained fluid stability) -/

/-- Ring cell count `L = \mathrm{lcm}(n, c)` for the `n > c` slotted-ring embedding. -/
def slottedLcm (n c : ℕ) : ℕ := Nat.lcm n c

/-- Slot multiplier `m = L / c`. -/
def slottedM (n c : ℕ) : ℕ := slottedLcm n c / c

/-- Station spacing `k = L / n`. -/
def slottedK (n c : ℕ) : ℕ := slottedLcm n c / n

/-- Positivity of `slottedLcm n c` when `0 < n` and `0 < c`. -/
lemma slottedLcm_pos {n c : ℕ} (hn : 0 < n) (hc : 0 < c) : 0 < slottedLcm n c := Nat.lcm_pos hn hc

/-- `slottedLcm n c` is nonzero whenever `n` and `c` are nonzero. -/
instance instNeZeroSlottedLcm {n c : ℕ} [NeZero n] [NeZero c] : NeZero (slottedLcm n c) :=
  ⟨(slottedLcm_pos (NeZero.pos n) (NeZero.pos c)).ne'⟩

/-- Factorization `slottedM n c * c = slottedLcm n c`. -/
lemma slottedM_mul_c (n c : ℕ) : slottedM n c * c = slottedLcm n c :=
  Nat.div_mul_cancel (Nat.dvd_lcm_right n c)

/-- Factorization `slottedK n c * n = slottedLcm n c`. -/
lemma slottedK_mul_n (n c : ℕ) : slottedK n c * n = slottedLcm n c :=
  Nat.div_mul_cancel (Nat.dvd_lcm_left n c)

/-- Positivity of the slot multiplier `slottedM n c`. -/
lemma slottedM_pos {n c : ℕ} (hn : 0 < n) (hc : 0 < c) : 0 < slottedM n c := by
  by_contra h0; have heq : slottedM n c = 0 := by omega
  have hmul := slottedM_mul_c n c; rw [heq, zero_mul] at hmul
  exact (slottedLcm_pos hn hc).ne' hmul.symm

/-- Positivity of the station spacing `slottedK n c`. -/
lemma slottedK_pos {n c : ℕ} (hn : 0 < n) (hc : 0 < c) : 0 < slottedK n c := by
  by_contra h0; have heq : slottedK n c = 0 := by omega
  have hmul := slottedK_mul_n n c; rw [heq, zero_mul] at hmul
  exact (slottedLcm_pos hn hc).ne' hmul.symm

/-- Subset `J` of cells corresponding to initial slot positions `{i : Fin L | m ∣ i.val}`. -/
def slotCellSet (n c : ℕ) : Set (Fin (slottedLcm n c)) := {i | slottedM n c ∣ i.val}

/-- Subset `K` of cells corresponding to station positions `{i : Fin L | k ∣ i.val}`. -/
def stationCellSet (n c : ℕ) : Set (Fin (slottedLcm n c)) := {i | slottedK n c ∣ i.val}

/-- Decidability of membership in `stationCellSet n c`. -/
instance instDecidablePredMemStationCellSet (n c : ℕ) :
    DecidablePred (· ∈ stationCellSet n c) :=
  fun i ↦ inferInstanceAs (Decidable (slottedK n c ∣ i.val))

/-- Canonical bijection between the `n` station cells `K = stationCellSet n c` and `Fin n`. -/
def stationCellEquiv (n c : ℕ) (hn : 0 < n) (hc : 0 < c) : stationCellSet n c ≃ Fin n where
  toFun i := ⟨i.1.val / slottedK n c, Nat.div_lt_of_lt_mul
    (lt_of_lt_of_eq i.1.isLt (by rw [← slottedK_mul_n n c, mul_comm]))⟩
  invFun s := ⟨⟨s.val * slottedK n c,
    (Nat.mul_lt_mul_of_pos_right s.isLt (slottedK_pos hn hc)).trans_eq
      (by rw [mul_comm, slottedK_mul_n n c])⟩, dvd_mul_left _ _⟩
  left_inv i := Subtype.ext (Fin.ext (Nat.div_mul_cancel i.2))
  right_inv s := Fin.ext (Nat.mul_div_cancel s.val (slottedK_pos hn hc))

/-- Forward evaluation of `stationCellEquiv` divides the cell index by `slottedK n c`. -/
@[simp] theorem stationCellEquiv_apply (n c : ℕ) (hn : 0 < n) (hc : 0 < c)
    (i : stationCellSet n c) : (stationCellEquiv n c hn hc i).val = i.1.val / slottedK n c := rfl

/-- Inverse evaluation of `stationCellEquiv` multiplies the station index by `slottedK n c`. -/
@[simp] theorem stationCellEquiv_symm_apply (n c : ℕ) (hn : 0 < n) (hc : 0 < c) (s : Fin n) :
    ((stationCellEquiv n c hn hc).symm s).1.val = s.val * slottedK n c := rfl

private def stationCellFinsetEquiv (n c : ℕ) (hn : 0 < n) (hc : 0 < c) :
    (Finset.univ.filter (· ∈ stationCellSet n c) : Finset (Fin (slottedLcm n c))) ≃ Fin n where
  toFun i := stationCellEquiv n c hn hc ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
  invFun s := ⟨((stationCellEquiv n c hn hc).symm s).1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((stationCellEquiv n c hn hc).symm s).2⟩⟩
  left_inv i := Subtype.ext (Fin.ext (by
    change ((stationCellEquiv n c hn hc).symm _).1.val = i.1.val
    rw [stationCellEquiv_symm_apply, stationCellEquiv_apply]
    exact Nat.div_mul_cancel (Finset.mem_filter.mp i.2).2))
  right_inv s := (stationCellEquiv n c hn hc).right_inv s

/-- Scaled external arrival rate `p_i = λ_{i/k} / m` for `i ∈ K` and `0` for `i ∉ K`. -/
noncomputable def slottedArrivalRate {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i : Fin (slottedLcm n c)) : ℝ :=
  if hi : i ∈ stationCellSet n c then
    sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos ⟨i, hi⟩) / (slottedM n c : ℝ)
  else 0

private lemma slottedArrivalRate_nonneg {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i : Fin (slottedLcm n c)) : 0 ≤ slottedArrivalRate sr i := by
  dsimp only [slottedArrivalRate]; split_ifs
  exacts [div_nonneg (sr.lam_nonneg _) (Nat.cast_nonneg _), le_rfl]

/-- Departure probabilities `q_{ij}` on the `L`-ring (`0` whenever `j ∉ K` or `i ∉ K`, and
matching `slottedStationExitProb` for `i, j ∈ K`). -/
noncomputable def slottedExitProb {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i j : Fin (slottedLcm n c)) : ℝ :=
  have : NeZero n := ⟨sr.n_pos.ne'⟩
  if hj : j ∈ stationCellSet n c then
    if hi : i ∈ stationCellSet n c then
      slottedStationExitProb sr (stationCellEquiv n c sr.n_pos sr.c_pos ⟨i, hi⟩)
        (stationCellEquiv n c sr.n_pos sr.c_pos ⟨j, hj⟩)
    else 0
  else 0

private lemma slottedExitProb_nonneg {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i j : Fin (slottedLcm n c)) : 0 ≤ slottedExitProb sr i j := by
  have : NeZero n := ⟨sr.n_pos.ne'⟩
  dsimp only [slottedExitProb]; split_ifs
  exacts [slottedStationExitProb_nonneg sr _ _, le_rfl, le_rfl]

private lemma slottedExitProb_le_one {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i j : Fin (slottedLcm n c)) : slottedExitProb sr i j ≤ 1 := by
  have : NeZero n := ⟨sr.n_pos.ne'⟩
  dsimp only [slottedExitProb]; split_ifs
  exacts [slottedStationExitProb_le_one sr _ _, zero_le_one, zero_le_one]

private lemma prod_one_sub_slottedExitProb_eq_zero {n c : ℕ} (sr : SlottedRingNetwork n c)
    {j : Fin (slottedLcm n c)} (hj : j ∈ stationCellSet n c) :
    ∏ l : Fin (slottedLcm n c), (1 - slottedExitProb sr l j) = 0 := by
  have : NeZero n := ⟨sr.n_pos.ne'⟩
  let K : Finset (Fin (slottedLcm n c)) := Finset.univ.filter (· ∈ stationCellSet n c)
  have hK_prod : ∏ l ∈ K, (1 - slottedExitProb sr l j) =
      ∏ s : Fin n, (1 - slottedStationExitProb sr s
        (stationCellEquiv n c sr.n_pos sr.c_pos ⟨j, hj⟩)) := by
    rw [← Finset.prod_coe_sort K]
    refine Fintype.prod_equiv (stationCellFinsetEquiv n c sr.n_pos sr.c_pos) _ _ fun x ↦ ?_
    simp [slottedExitProb, hj, (Finset.mem_filter.mp x.2).2, stationCellFinsetEquiv]
  have hrest : ∏ l ∈ Finset.univ \ K, (1 - slottedExitProb sr l j) = 1 :=
    Finset.prod_eq_one fun l hl ↦ by
      have hnot : l ∉ stationCellSet n c := by simpa [K] using (Finset.mem_sdiff.mp hl).2
      simp [slottedExitProb, hj, hnot]
  rw [← Finset.prod_sdiff (Finset.subset_univ K), hrest, one_mul, hK_prod]
  exact prod_one_sub_slottedStationExitProb_eq_zero sr
    (stationCellEquiv n c sr.n_pos sr.c_pos ⟨j, hj⟩)

/-- Auxiliary `RingNetwork` on `slottedLcm n c` cells sharing column `j` of `slottedExitProb` for
`j ∈ stationCellSet n c` and setting `q_{ij} = 1` for `j ∉ stationCellSet n c`. -/
noncomputable def slottedAuxRingNetwork {n c : ℕ} (sr : SlottedRingNetwork n c) :
    RingNetwork (slottedLcm n c) where
  p := fun _ ↦ 0
  q := fun i j ↦ if j ∈ stationCellSet n c then slottedExitProb sr i j else 1
  p_nonneg _ := le_rfl
  p_lt_one _ := zero_lt_one
  q_nonneg i j := by split_ifs; exacts [slottedExitProb_nonneg sr i j, zero_le_one]
  q_le_one i j := by split_ifs; exacts [slottedExitProb_le_one sr i j, le_rfl]
  prod_one_sub_q_lt_one j := by
    by_cases hj : j ∈ stationCellSet n c
    · simp only [hj, ↓reduceIte]; rw [prod_one_sub_slottedExitProb_eq_zero sr hj]; exact zero_lt_one
    · have hp0 : ∏ l : Fin (slottedLcm n c),
          (1 - if j ∈ stationCellSet n c then slottedExitProb sr l j else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, slottedLcm_pos sr.n_pos sr.c_pos⟩) (by simp [hj])
      rw [hp0]; exact zero_lt_one

/-- Expected cell visit count `b_{ij}` for a customer class `j ∈ K` on the `L = \mathrm{lcm}(n, c)`
ring (zero for `j ∉ K`). -/
noncomputable def slottedB {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i j : Fin (slottedLcm n c)) : ℝ :=
  if j ∈ stationCellSet n c then
    have : NeZero (slottedLcm n c) := ⟨(slottedLcm_pos sr.n_pos sr.c_pos).ne'⟩
    b (slottedAuxRingNetwork sr) i j
  else 0

private lemma slottedB_nonneg {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i j : Fin (slottedLcm n c)) : 0 ≤ slottedB sr i j := by
  have : NeZero (slottedLcm n c) := ⟨(slottedLcm_pos sr.n_pos sr.c_pos).ne'⟩
  dsimp only [slottedB]; split_ifs; exacts [b_nonneg _ i j, le_rfl]

/-- Ring recurrence for `slottedB` at station classes `j ∈ K`, derived directly from
`b_ring_equation`. -/
theorem slottedB_ring_equation {n c : ℕ} [NeZero n] [NeZero c] (sr : SlottedRingNetwork n c)
    (k : Fin (slottedLcm n c)) {j : Fin (slottedLcm n c)} (hj : j ∈ stationCellSet n c) :
    slottedB sr (k + 1) j =
      (if k = j then 1 else 0) + (1 - slottedExitProb sr k j) * slottedB sr k j := by
  simpa [slottedB, slottedAuxRingNetwork, hj] using b_ring_equation (slottedAuxRingNetwork sr) k j

/-- Effective station traffic load `ρ^K_i = p_i + ∑_{j ∈ K} b_{ij} p_j` on the
`L = \mathrm{lcm}(n, c)` ring. -/
noncomputable def slottedRho {n c : ℕ} (sr : SlottedRingNetwork n c)
    (i : Fin (slottedLcm n c)) : ℝ :=
  slottedArrivalRate sr i +
    ∑ j ∈ Finset.univ.filter (· ∈ stationCellSet n c), slottedB sr i j * slottedArrivalRate sr j

/-- Equivalence between `∀ i : Fin L, ρ^K_i < m⁻¹` and the slotted-ring stability condition
`λ_{i/k} < 1 - ∑_{j ∈ K} b_{ij} λ_{j/k}` for all `i ∈ K`, proved using `b_ring_equation`. -/
theorem slotted_rho_lt_inv_m_iff {n c : ℕ} (sr : SlottedRingNetwork n c) :
    (∀ i : Fin (slottedLcm n c), slottedRho sr i < (slottedM n c : ℝ)⁻¹) ↔
      ∀ i : stationCellSet n c,
        sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos i) <
          1 - ∑ j : stationCellSet n c,
            slottedB sr i.1 j.1 * sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos j) := by
  have : NeZero n := ⟨sr.n_pos.ne'⟩; have : NeZero c := ⟨sr.c_pos.ne'⟩
  let L := slottedLcm n c
  have hm_pos : (0 : ℝ) < slottedM n c := Nat.cast_pos.mpr (slottedM_pos sr.n_pos sr.c_pos)
  let K : Finset (Fin L) := Finset.univ.filter (· ∈ stationCellSet n c)
  have hsum_subtype (i : Fin L) :
      (∑ j ∈ K, slottedB sr i j * slottedArrivalRate sr j) =
        (∑ j : stationCellSet n c,
          slottedB sr i j.1 * sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos j)) /
          (slottedM n c : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_coe_sort K]
    refine Fintype.sum_equiv ((stationCellFinsetEquiv n c sr.n_pos sr.c_pos).trans
        (stationCellEquiv n c sr.n_pos sr.c_pos).symm) _ _ fun x ↦ ?_
    have hx : x.1 ∈ stationCellSet n c := (Finset.mem_filter.mp x.2).2
    simp [slottedArrivalRate, hx, stationCellFinsetEquiv, mul_div_assoc]
  have hstation_iff (i : stationCellSet n c) :
      slottedRho sr i.1 < (slottedM n c : ℝ)⁻¹ ↔
        sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos i) <
          1 - ∑ j : stationCellSet n c,
            slottedB sr i.1 j.1 * sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos j) := by
    dsimp only [slottedRho]; rw [hsum_subtype i.1]
    have hi_arr : slottedArrivalRate sr i.1 =
        sr.lam (stationCellEquiv n c sr.n_pos sr.c_pos i) / (slottedM n c : ℝ) := by
      simp [slottedArrivalRate, i.2]
    rw [hi_arr, ← add_div, div_lt_iff₀ hm_pos, inv_mul_cancel₀ hm_pos.ne']
    constructor <;> intro h <;> linarith
  refine ⟨fun h i ↦ (hstation_iff i).mp (h i.1), fun h i ↦ ?_⟩
  by_cases hi : i ∈ stationCellSet n c
  · exact (hstation_iff ⟨i, hi⟩).mpr (h ⟨i, hi⟩)
  · have hex : ∃ d : ℕ, i + (d : Fin L) ∈ stationCellSet n c :=
      ⟨(0 - i).val, by rw [Fin.cast_val_eq_self, add_sub_cancel]; exact dvd_zero _⟩
    let d := Nat.find hex
    have hb_eq (j : Fin L) (hj : j ∈ stationCellSet n c) :
        slottedB sr i j = slottedB sr (i + (d : Fin L)) j := by
      have hind (r : ℕ) (hr : r ≤ d) : slottedB sr (i + (r : Fin L)) j = slottedB sr i j := by
        induction r with
        | zero => simp
        | succ r ih =>
          have hr' : i + (r : Fin L) ∉ stationCellSet n c := Nat.find_min hex (Nat.lt_of_succ_le hr)
          have hne : i + (r : Fin L) ≠ j := fun heq ↦ hr' (heq ▸ hj)
          have hq : slottedExitProb sr (i + (r : Fin L)) j = 0 := by simp [slottedExitProb, hj, hr']
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, slottedB_ring_equation sr _ hj,
            ite_eq_right hne, hq, zero_add, sub_zero, one_mul, ih (Nat.le_of_succ_le hr)]
      exact (hind d le_rfl).symm
    have hrho_le : slottedRho sr i ≤ slottedRho sr (i + (d : Fin L)) := by
      dsimp only [slottedRho]; simp only [slottedArrivalRate, hi, ↓reduceDIte, zero_add]
      calc ∑ j ∈ K, slottedB sr i j * slottedArrivalRate sr j
          = ∑ j ∈ K, slottedB sr (i + (d : Fin L)) j * slottedArrivalRate sr j :=
            Finset.sum_congr rfl fun j hjK ↦ by rw [hb_eq j (Finset.mem_filter.mp hjK).2]
        _ ≤ _ := le_add_of_nonneg_left (slottedArrivalRate_nonneg sr _)
    exact hrho_le.trans_lt ((hstation_iff ⟨i + (d : Fin L), Nat.find_spec hex⟩).mpr
      (h ⟨i + (d : Fin L), Nat.find_spec hex⟩))

-- `Stability1_9_sec6.tex:93-134`: constrained fluid equations for the `n > c` slotted-ring model.
/-- Constrained fluid model equations (with `Q̄_{j0} ≡ 0` for `j ∉ K` and
`∑_{j ∉ K} T̄_{i, j.succ}(t) = (1 - m⁻¹) t`) for the slotted-ring model on `L = \mathrm{lcm}(n, c)`
stations. -/
structure SlottedFluidConstraint {n c : ℕ} (sr : SlottedRingNetwork n c)
    (Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ) : Prop where
  /-- Fluid flow balance at external queues `(i, 0)`. -/
  queue_eq_zero : ∀ t ≥ 0, ∀ i, Qbar t i 0 = Qbar 0 i 0 + slottedArrivalRate sr i * t - Tbar t i 0
  /-- Fluid flow balance at ring cell classes `(k + 1, j.succ)`. -/
  queue_eq_succ : ∀ t ≥ 0, ∀ k j : Fin (slottedLcm n c),
    have : NeZero (slottedLcm n c) := ⟨(slottedLcm_pos sr.n_pos sr.c_pos).ne'⟩
    Qbar t (k + 1) j.succ = Qbar 0 (k + 1) j.succ +
      (if k = j then Tbar t k 0 else 0) +
      (1 - slottedExitProb sr k j) * Tbar t k j.succ - Tbar t (k + 1) j.succ
  /-- Nonnegativity of fluid queues. -/
  Qbar_nonneg : ∀ t ≥ 0, ∀ i col, 0 ≤ Qbar t i col
  /-- Lipschitz-1 continuity of fluid queues on `[0, ∞)`. -/
  Qbar_lipschitz : ∀ s ≥ 0, ∀ t ≥ 0, ∀ i col, |Qbar t i col - Qbar s i col| ≤ |t - s|
  /-- Cumulative service `Tbar` is nondecreasing on `[0, ∞)`. -/
  Tbar_mono : ∀ s ≥ 0, ∀ t ≥ 0, s ≤ t → ∀ i col, Tbar s i col ≤ Tbar t i col
  /-- Lipschitz-1 continuity of `Tbar` on `[0, ∞)`. -/
  Tbar_lipschitz : ∀ s ≥ 0, ∀ t ≥ 0, ∀ i col, |Tbar t i col - Tbar s i col| ≤ |t - s|
  /-- Zero initial cumulative service `Tbar(0) = 0`. -/
  Tbar_zero : ∀ i col, Tbar 0 i col = 0
  /-- Cumulative idle time `Ī_i(t) = t - ∑ col, T̄(t, i, col)` is nondecreasing. -/
  Ibar_mono : ∀ s ≥ 0, ∀ t ≥ 0, s ≤ t → ∀ i,
    s - ∑ col : Fin (slottedLcm n c + 1), Tbar s i col ≤
      t - ∑ col : Fin (slottedLcm n c + 1), Tbar t i col
  /-- Work conservation `∫_{(0, t]} Q̄_{i0} dĪ_i = 0` for all `t ≥ 0`. -/
  work_conserving : ∀ t ≥ 0, ∀ i,
    ∀ (hmono : Monotone (fun u : ℝ ↦ max 0 u - ∑ col, Tbar (max 0 u) i col))
      (hcont : Continuous (fun u : ℝ ↦ max 0 u - ∑ col, Tbar (max 0 u) i col)),
    ∫ y in Ioc 0 t, Qbar y i 0 ∂(stieltjesOfMonotoneContinuous
      (fun u : ℝ ↦ max 0 u - ∑ col, Tbar (max 0 u) i col) hmono hcont).measure = 0
  /-- Ring cell classes `(i, j.succ)` are identically zero. -/
  Qbar_succ_eq_zero : ∀ t ≥ 0, ∀ i j : Fin (slottedLcm n c), Qbar t i j.succ = 0
  /-- First slotted-ring constraint: `Q̄_{j0} ≡ 0` for `j ∉ K`. -/
  Qbar_nonStation_eq_zero : ∀ t ≥ 0, ∀ j ∉ stationCellSet n c, Qbar t j 0 = 0
  /-- Second slotted-ring constraint: `∑_{j ∉ K} T̄_{i, j.succ}(t) = (1 - m⁻¹) t`. -/
  sum_Tbar_nonStation_eq : ∀ t ≥ 0, ∀ i : Fin (slottedLcm n c),
    ∑ j ∈ Finset.univ.filter (· ∉ stationCellSet n c), Tbar t i j.succ =
      (1 - (slottedM n c : ℝ)⁻¹) * t

/-- Cumulative fluid idle time `Ī_i(t) = t - ∑ col, T̄(t, i, col)`. -/
def slottedIdleTime {L : ℕ} (Tbar : ℝ → Fin L → Fin (L + 1) → ℝ) (t : ℝ) (i : Fin L) : ℝ :=
  t - ∑ col : Fin (L + 1), Tbar t i col

/-- Modified residual work `R̄^K_i(t) = Q̄_{i0}(t) + ∑_{j ∈ K} b_{ij} Q̄_{j0}(t)` for the
constrained slotted-ring fluid model. -/
noncomputable def slottedResidualWork {n c : ℕ} (sr : SlottedRingNetwork n c)
    (Qbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ)
    (t : ℝ) (i : Fin (slottedLcm n c)) : ℝ :=
  Qbar t i 0 + ∑ j ∈ Finset.univ.filter (· ∈ stationCellSet n c), slottedB sr i j * Qbar t j 0

private lemma Tbar_succ_eq_slottedB_mul_Tbar_zero {n c : ℕ} {sr : SlottedRingNetwork n c}
    {Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ}
    (hc : SlottedFluidConstraint sr Qbar Tbar) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin (slottedLcm n c)) {j : Fin (slottedLcm n c)} (hj : j ∈ stationCellSet n c) :
    Tbar t i j.succ = slottedB sr i j * Tbar t j 0 := by
  have : NeZero n := ⟨sr.n_pos.ne'⟩; have : NeZero c := ⟨sr.c_pos.ne'⟩
  have hrecT (k : Fin (slottedLcm n c)) : Tbar t (k + 1) j.succ =
      (if k = j then Tbar t j 0 else 0) + (1 - slottedExitProb sr k j) * Tbar t k j.succ := by
    have hq := hc.queue_eq_succ t ht k j; dsimp only at hq
    rw [hc.Qbar_succ_eq_zero t ht (k + 1) j, hc.Qbar_succ_eq_zero 0 le_rfl (k + 1) j] at hq
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte] at hq ⊢; linarith
    · simp only [hkj, ↓reduceIte] at hq ⊢; linarith
  have hrecB (k : Fin (slottedLcm n c)) : slottedB sr (k + 1) j * Tbar t j 0 =
      (if k = j then Tbar t j 0 else 0) +
        (1 - slottedExitProb sr k j) * (slottedB sr k j * Tbar t j 0) := by
    rw [slottedB_ring_equation sr k hj]; split_ifs <;> ring
  exact ring_recurrence_unique (slottedExitProb sr) j
    (by rw [prod_one_sub_slottedExitProb_eq_zero sr hj]; exact zero_lt_one)
    (Tbar t j 0) (fun r ↦ Tbar t r j.succ) (fun r ↦ slottedB sr r j * Tbar t j 0) hrecT hrecB i

/-- **Modified residual-work evolution**: for any constrained fluid solution `(Q̄, T̄)`,
`R̄^K_i(t) = R̄^K_i(0) - (m⁻¹ - ρ^K_i) t + Ī_i(t)`. -/
theorem slottedResidualWork_evolution {n c : ℕ} {sr : SlottedRingNetwork n c}
    {Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ}
    (hc : SlottedFluidConstraint sr Qbar Tbar) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin (slottedLcm n c)) :
    slottedResidualWork sr Qbar t i =
      slottedResidualWork sr Qbar 0 i -
        ((slottedM n c : ℝ)⁻¹ - slottedRho sr i) * t + slottedIdleTime Tbar t i := by
  let K : Finset (Fin (slottedLcm n c)) := Finset.univ.filter (· ∈ stationCellSet n c)
  have hq0 (r : Fin (slottedLcm n c)) :
      Qbar t r 0 = Qbar 0 r 0 + slottedArrivalRate sr r * t - Tbar t r 0 := hc.queue_eq_zero t ht r
  have hsumT : (∑ col : Fin (slottedLcm n c + 1), Tbar t i col) =
      Tbar t i 0 + (∑ j ∈ K, slottedB sr i j * Tbar t j 0) + (1 - (slottedM n c : ℝ)⁻¹) * t := by
    rw [Fin.sum_univ_succ, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ stationCellSet n c) (fun j ↦ Tbar t i j.succ)]
    have hK : ∑ j ∈ K, Tbar t i j.succ = ∑ j ∈ K, slottedB sr i j * Tbar t j 0 :=
      Finset.sum_congr rfl fun j hj ↦
        Tbar_succ_eq_slottedB_mul_Tbar_zero hc ht i (Finset.mem_filter.mp hj).2
    change Tbar t i 0 + ((∑ j ∈ K, Tbar t i j.succ) +
        ∑ j ∈ Finset.univ.filter (· ∉ stationCellSet n c), Tbar t i j.succ) = _
    rw [hK, hc.sum_Tbar_nonStation_eq t ht i]; ring
  dsimp only [slottedResidualWork, slottedRho, slottedIdleTime]
  simp_rw [hq0, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul]
  rw [hsumT]; ring

/-- **Circularity inequality for modified residual work**: whenever `Q̄_{i0}(t) = 0`,
`R̄^K_i(t) ≤ R̄^K_{i-1}(t)`. -/
theorem slottedCircularityBound {n c : ℕ} [NeZero n] [NeZero c] {sr : SlottedRingNetwork n c}
    {Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ}
    (hc : SlottedFluidConstraint sr Qbar Tbar) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin (slottedLcm n c)) (hqi : Qbar t i 0 = 0) :
    slottedResidualWork sr Qbar t i ≤ slottedResidualWork sr Qbar t (i - 1) := by
  let k := i - 1; have hik : i = k + 1 := (sub_add_cancel i 1).symm
  let K : Finset (Fin (slottedLcm n c)) := Finset.univ.filter (· ∈ stationCellSet n c)
  have hdiff : slottedResidualWork sr Qbar t k - slottedResidualWork sr Qbar t (k + 1) =
      (Qbar t k 0 - ∑ j ∈ K, if k = j then Qbar t j 0 else 0) +
        ∑ j ∈ K, slottedExitProb sr k j * slottedB sr k j * Qbar t j 0 := by
    have hsum : (∑ j ∈ K, slottedB sr (k + 1) j * Qbar t j 0) =
        (∑ j ∈ K, if k = j then Qbar t j 0 else 0) +
          ∑ j ∈ K, (1 - slottedExitProb sr k j) * slottedB sr k j * Qbar t j 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [slottedB_ring_equation sr k (Finset.mem_filter.mp hj).2]; split_ifs <;> ring
    have hqk0 : Qbar t (k + 1) 0 = 0 := by rw [← hik]; exact hqi
    dsimp only [slottedResidualWork]
    change Qbar t k 0 + (∑ j ∈ K, slottedB sr k j * Qbar t j 0) -
        (Qbar t (k + 1) 0 + ∑ j ∈ K, slottedB sr (k + 1) j * Qbar t j 0) = _
    rw [hqk0, zero_add, hsum]
    have hsub : (∑ j ∈ K, slottedB sr k j * Qbar t j 0) -
        ∑ j ∈ K, (1 - slottedExitProb sr k j) * slottedB sr k j * Qbar t j 0 =
        ∑ j ∈ K, slottedExitProb sr k j * slottedB sr k j * Qbar t j 0 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hsub]
  have hfirst : 0 ≤ Qbar t k 0 - ∑ j ∈ K, if k = j then Qbar t j 0 else 0 := by
    by_cases hk : k ∈ stationCellSet n c
    · have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hsum_k : (∑ j ∈ K, if k = j then Qbar t j 0 else 0) = Qbar t k 0 := by simp [hkK]
      rw [hsum_k, sub_self]
    · have hsum_k : (∑ j ∈ K, if k = j then Qbar t j 0 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hne : k ≠ j := fun heq ↦ hk (heq ▸ (Finset.mem_filter.mp hj).2)
          simp [hne]
      rw [hsum_k, sub_zero]; exact hc.Qbar_nonneg t ht k 0
  have hsecond : 0 ≤ ∑ j ∈ K, slottedExitProb sr k j * slottedB sr k j * Qbar t j 0 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (slottedExitProb_nonneg sr k j)
      (slottedB_nonneg sr k j)) (hc.Qbar_nonneg t ht j 0)
  have hk_eq : k + 1 - 1 = k := by abel
  rw [hik, hk_eq]; linarith

private lemma slotted_exists_zero_before {n c : ℕ} {sr : SlottedRingNetwork n c}
    {Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ}
    (hc : SlottedFluidConstraint sr Qbar Tbar) {t_hi : ℝ} (ht_pos : 0 < t_hi)
    (i : Fin (slottedLcm n c)) (hpos : 0 < Qbar t_hi i 0) :
    ∃ t_lo : ℝ, 0 ≤ t_lo ∧ t_lo < t_hi ∧ (t_lo = 0 ∨ Qbar t_lo i 0 = 0) ∧
      ∀ y ∈ Ioo t_lo t_hi, 0 < Qbar y i 0 := by
  let S : Set ℝ := {s ∈ Icc 0 t_hi | s = 0 ∨ Qbar s i 0 = 0}
  have hcont : ContinuousOn (fun s ↦ Qbar s i 0) (Icc 0 t_hi) :=
    Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε, hε, fun y hy hxy ↦
      (hc.Qbar_lipschitz x hx.1 y hy.1 i 0).trans_lt (by simpa [Real.dist_eq] using hxy)⟩
  have hS_eq : S = {0} ∪ (Icc 0 t_hi ∩ (fun s ↦ Qbar s i 0) ⁻¹' {0}) := by
    ext s; simp only [S, mem_ofPred_eq, mem_union, mem_singleton_iff, mem_inter_iff, mem_Icc,
      mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.imp_right fun h ↦ ⟨h1, h⟩,
      fun h ↦ h.elim (fun h0 ↦ ⟨h0.symm ▸ ⟨le_rfl, ht_pos.le⟩, Or.inl h0⟩)
        fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
  have hS_closed : IsClosed S := hS_eq ▸ isClosed_singleton.union
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht_pos.le⟩, Or.inl rfl⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨t_hi, fun _ hs ↦ hs.1.2⟩
  have hm := hS_closed.csSup_mem hS_ne hS_bdd
  refine ⟨sSup S, hm.1.1, lt_of_le_of_ne hm.1.2 fun heq ↦ ?_, hm.2, fun y hy ↦ ?_⟩
  · rcases hm.2 with h0 | hq
    · exact ht_pos.ne' (heq.symm.trans h0)
    · rw [heq] at hq; exact hpos.ne' hq
  · have hy_not : y ∉ S := fun h ↦ hy.1.not_ge (le_csSup hS_bdd h)
    have hy_icc : y ∈ Icc 0 t_hi := ⟨hm.1.1.trans hy.1.le, hy.2.le⟩
    exact lt_of_le_of_ne (hc.Qbar_nonneg y hy_icc.1 i 0)
      (Ne.symm fun hq ↦ hy_not ⟨hy_icc, Or.inr hq⟩)

private lemma slottedResidualWork_sub_le_of_pos {n c : ℕ} {sr : SlottedRingNetwork n c}
    {Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ}
    (hc : SlottedFluidConstraint sr Qbar Tbar) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i : Fin (slottedLcm n c)) (hpos : ∀ y ∈ Ioo s t, 0 < Qbar y i 0) :
    slottedResidualWork sr Qbar s i - slottedResidualWork sr Qbar t i =
      ((slottedM n c : ℝ)⁻¹ - slottedRho sr i) * (t - s) := by
  have ht : 0 ≤ t := hs.trans hst
  let Iext : ℝ → ℝ := fun u ↦ slottedIdleTime Tbar (max 0 u) i
  have hmono : Monotone Iext := fun a b hab ↦
    hc.Ibar_mono (max 0 a) (le_max_left 0 a) (max 0 b) (le_max_left 0 b) (max_le_max le_rfl hab) i
  have hcont : Continuous Iext := by
    have hT (col : Fin (slottedLcm n c + 1)) : Continuous (fun u : ℝ ↦ Tbar (max 0 u) i col) := by
      rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε, hε, fun y hy ↦ ?_⟩
      have hlip := hc.Tbar_lipschitz (max 0 x) (le_max_left 0 x) (max 0 y) (le_max_left 0 y) i col
      rw [Real.dist_eq] at hy ⊢
      have hmax : |max 0 y - max 0 x| ≤ |y - x| := by
        rcases le_total 0 y with hy0 | hy0 <;> rcases le_total 0 x with hx0 | hx0 <;>
          simp only [max_eq_left, max_eq_right, hy0, hx0, sub_self, abs_zero, abs_nonneg] <;>
          rw [abs_le] <;> constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]
      exact hlip.trans_lt (hmax.trans_lt hy)
    have hsum :
        Continuous (fun u : ℝ ↦ ∑ col : Fin (slottedLcm n c + 1), Tbar (max 0 u) i col) := by
      let S_fin : Finset (Fin (slottedLcm n c + 1)) := Finset.univ
      change Continuous (fun u : ℝ ↦ ∑ col ∈ S_fin, Tbar (max 0 u) i col)
      induction S_fin using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have heq : (fun u : ℝ ↦ ∑ col ∈ insert a s, Tbar (max 0 u) i col) =
            (fun u ↦ Tbar (max 0 u) i a + ∑ col ∈ s, Tbar (max 0 u) i col) := by
          ext u; exact Finset.sum_insert ha
        rw [heq]; exact (hT a).add ih
    exact (continuous_const.max continuous_id).sub hsum
  let μ := (stieltjesOfMonotoneContinuous Iext hmono hcont).measure
  have hQcont : ContinuousOn (fun y ↦ Qbar y i 0) (Icc 0 t) :=
    Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε, hε, fun y hy hxy ↦
      (hc.Qbar_lipschitz x hx.1 y hy.1 i 0).trans_lt (by simpa [Real.dist_eq] using hxy)⟩
  have hInt0 : IntegrableOn (fun y ↦ Qbar y i 0) (Ioc 0 t) μ :=
    (hQcont.integrableOn_Icc (μ := μ)).mono_set Ioc_subset_Icc_self
  have hle0 : ∫ y in Ioc s t, Qbar y i 0 ∂μ ≤ 0 := by
    rw [← hc.work_conserving t ht i hmono hcont]
    exact setIntegral_mono_set hInt0
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ hc.Qbar_nonneg y hy.1.le i 0)
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc hs le_rfl hx)
  have heq0 : ∫ y in Ioc s t, Qbar y i 0 ∂μ = 0 :=
    le_antisymm hle0 (setIntegral_stieltjesOfMonotoneContinuous_Ioc_nonneg hmono hcont
      fun y hy ↦ (hpos y hy).le)
  have hIs_It := (setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_zero_iff hmono hcont hst
    (hInt0.mono_set (Ioc_subset_Ioc hs le_rfl)) hpos).mp heq0
  have hs_eq : Iext s = slottedIdleTime Tbar s i := by simp [Iext, max_eq_right hs]
  have ht_eq : Iext t = slottedIdleTime Tbar t i := by simp [Iext, max_eq_right ht]
  rw [hs_eq, ht_eq] at hIs_It
  rw [slottedResidualWork_evolution hc hs i, slottedResidualWork_evolution hc ht i, hIs_It]; ring

private lemma slotted_drain_induction {n c : ℕ} {sr : SlottedRingNetwork n c}
    {Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ}
    (hc : SlottedFluidConstraint sr Qbar Tbar)
    {rhoBar eps tau : ℝ} (hrho : ∀ i, slottedRho sr i ≤ rhoBar)
    (hrho_lt : rhoBar < (slottedM n c : ℝ)⁻¹) (htau_pos : 0 < tau)
    (hstep_tau : ∀ t i, 0 ≤ t → eps ≤ slottedResidualWork sr Qbar t i → ∃ j, tau ≤ Qbar t j 0)
    (t₀ : ℝ) :
    ∀ N : ℕ, ∀ t' : ℝ, ∀ i' : Fin (slottedLcm n c),
      0 ≤ t' → t' ≤ t₀ → t' ≤ (N : ℝ) * tau → (t' = 0 ∨ Qbar t' i' 0 = 0) →
      eps + ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t₀ - t') ≤ slottedResidualWork sr Qbar t' i' →
      ∃ i₀ : Fin (slottedLcm n c),
        eps + ((slottedM n c : ℝ)⁻¹ - rhoBar) * t₀ ≤ slottedResidualWork sr Qbar 0 i₀ := by
  have : NeZero n := ⟨sr.n_pos.ne'⟩; have : NeZero c := ⟨sr.c_pos.ne'⟩
  let L := slottedLcm n c; intro N
  induction N with
  | zero =>
    intro t' i' ht' _ ht'0 _ hR
    have heq0 : t' = 0 := by simp only [Nat.cast_zero, zero_mul] at ht'0; linarith
    subst heq0; exact ⟨i', by simpa using hR⟩
  | succ N ih =>
    intro t' i' ht' ht'0 ht'N hq0 hR
    by_cases hleN : t' ≤ (N : ℝ) * tau
    · exact ih t' i' ht' ht'0 hleN hq0 hR
    · have ht'_pos : 0 < t' := lt_of_le_of_lt (by positivity) (not_le.mp hleN)
      obtain ⟨j, hj_tau⟩ := hstep_tau t' i' ht' (by
        have : 0 ≤ ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t₀ - t') :=
          mul_nonneg (sub_nonneg.mpr hrho_lt.le) (sub_nonneg.mpr ht'0)
        linarith)
      have hj_pos (s : ℝ) (hs_lo : (N : ℝ) * tau < s) (hs_hi : s ≤ t') : 0 < Qbar s j 0 := by
        have hlip := hc.Qbar_lipschitz t' ht' s ((by positivity : (0 : ℝ) ≤ (N : ℝ) * tau).trans
          hs_lo.le) j 0
        have hsub : t' - s < tau := by
          have : t' ≤ (N : ℝ) * tau + tau := by simpa [Nat.cast_succ, add_mul, one_mul] using ht'N
          linarith
        have habs : |Qbar s j 0 - Qbar t' j 0| < tau := hlip.trans_lt (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_hi)]; exact hsub)
        linarith [(abs_lt.mp habs).1]
      have inner : ∀ d : ℕ, ∀ t_cur : ℝ, ∀ i_cur : Fin L,
          (N : ℝ) * tau < t_cur → t_cur ≤ t' → (i_cur - j : Fin L).val = d →
          Qbar t_cur i_cur 0 = 0 →
          eps + ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t₀ - t_cur) ≤
            slottedResidualWork sr Qbar t_cur i_cur →
          ∃ i₀ : Fin L,
            eps + ((slottedM n c : ℝ)⁻¹ - rhoBar) * t₀ ≤ slottedResidualWork sr Qbar 0 i₀ := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih_d =>
          intro t_cur i_cur htc_lo htc_hi hd_eq hqi_cur hR_cur
          have htc_pos : 0 < t_cur := lt_of_le_of_lt (by positivity) htc_lo
          have hj_tc : 0 < Qbar t_cur j 0 := hj_pos t_cur htc_lo htc_hi
          have hex_pos : ∃ m : ℕ, 0 < Qbar t_cur (i_cur - (m : Fin L)) 0 :=
            ⟨(i_cur - j).val, by simpa [Fin.cast_val_eq_self] using hj_tc⟩
          let m := Nat.find hex_pos
          have hm_pos : 0 < m := by
            by_contra h0; have hm0 : m = 0 := by omega
            have hspec := Nat.find_spec hex_pos
            change 0 < Qbar t_cur (i_cur - (m : Fin L)) 0 at hspec
            rw [hm0, Nat.cast_zero, sub_zero, hqi_cur] at hspec; exact lt_irrefl 0 hspec
          have hm_le : m ≤ d := hd_eq ▸ Nat.find_min' hex_pos (m := (i_cur - j).val)
            (by simpa [Fin.cast_val_eq_self] using hj_tc)
          let i_next : Fin L := i_cur - (m : Fin L)
          have hR_next : slottedResidualWork sr Qbar t_cur i_cur ≤
              slottedResidualWork sr Qbar t_cur i_next := by
            have hind (r : ℕ) (hr : r ≤ m) :
                slottedResidualWork sr Qbar t_cur i_cur ≤
                  slottedResidualWork sr Qbar t_cur (i_cur - (r : Fin L)) := by
              induction r with
              | zero => simp
              | succ r ih_r =>
                have hq0_r : Qbar t_cur (i_cur - (r : Fin L)) 0 = 0 := le_antisymm
                  (not_lt.mp (Nat.find_min hex_pos (Nat.lt_of_succ_le hr)))
                  (hc.Qbar_nonneg t_cur htc_pos.le _ 0)
                have hsub1 : (i_cur - (r : Fin L)) - 1 = i_cur - ((r + 1 : ℕ) : Fin L) := by
                  rw [Nat.cast_add, Nat.cast_one]; abel
                exact (ih_r (Nat.le_of_succ_le hr)).trans
                  (hsub1 ▸ slottedCircularityBound hc htc_pos.le (i_cur - (r : Fin L)) hq0_r)
            exact hind m le_rfl
          obtain ⟨t_next, htn0, htn_lt, htn_mem, hpos_Ioo⟩ :=
            slotted_exists_zero_before hc htc_pos i_next (Nat.find_spec hex_pos)
          have hdecay := slottedResidualWork_sub_le_of_pos hc htn0 htn_lt.le i_next hpos_Ioo
          have hR_next' : eps + ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t₀ - t_next) ≤
              slottedResidualWork sr Qbar t_next i_next := by
            have h1 : ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t_cur - t_next) ≤
                ((slottedM n c : ℝ)⁻¹ - slottedRho sr i_next) * (t_cur - t_next) :=
              mul_le_mul_of_nonneg_right (sub_le_sub_left (hrho i_next) _)
                (sub_nonneg.mpr htn_lt.le)
            linarith [hR_cur, hR_next, hdecay]
          by_cases htn_leN : t_next ≤ (N : ℝ) * tau
          · exact ih t_next i_next htn0 (htn_lt.le.trans (htc_hi.trans ht'0))
              htn_leN htn_mem hR_next'
          · have htn_pos : 0 < t_next := lt_of_le_of_lt (by positivity) (not_le.mp htn_leN)
            have hd_next : (i_next - j : Fin L).val < d := by
              have hltL : d < L := hd_eq ▸ Fin.isLt _
              have hval : (i_next - j : Fin L).val = d - m := by
                have hsub : i_next - j = (i_cur - j) - (m : Fin L) := by dsimp [i_next]; abel
                rw [hsub, Fin.val_sub, hd_eq, Fin.val_natCast,
                  Nat.mod_eq_of_lt (hm_le.trans_lt hltL),
                  show L - m + d = L + (d - m) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hval]; omega
            exact ih_d (i_next - j).val hd_next t_next i_next (not_le.mp htn_leN)
              (htn_lt.le.trans htc_hi) rfl (htn_mem.resolve_left htn_pos.ne') hR_next'
      exact inner (i' - j).val t' i' (not_le.mp hleN) le_rfl rfl (hq0.resolve_left ht'_pos.ne') hR

/-- **Fluid stability under constrained slotted-ring dynamics (`n > c`)**: if
`∀ i : Fin L, ρ^K_i < m⁻¹`, there exists `δ > 0` such that any solution `(Q̄, T̄)` of
`SlottedFluidConstraint sr Q̄ T̄` with initial total fluid mass `≤ 1` drains completely by
time `δ`. -/
theorem slotted_ring_constrained_fluid_stability {n c : ℕ} (sr : SlottedRingNetwork n c)
    (hrho : ∀ i : Fin (slottedLcm n c), slottedRho sr i < (slottedM n c : ℝ)⁻¹) :
    ∃ δ > 0, ∀ (Qbar Tbar : ℝ → Fin (slottedLcm n c) → Fin (slottedLcm n c + 1) → ℝ),
      SlottedFluidConstraint sr Qbar Tbar →
      (∑ i : Fin (slottedLcm n c), ∑ col : Fin (slottedLcm n c + 1), Qbar 0 i col ≤ 1) →
      ∀ t ≥ δ, ∀ i col, Qbar t i col = 0 := by
  let L := slottedLcm n c; have hL_pos : 0 < L := slottedLcm_pos sr.n_pos sr.c_pos
  have : NeZero L := ⟨hL_pos.ne'⟩
  let rhoBar : ℝ := Finset.univ.sup' ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ (slottedRho sr)
  have hrho_le (i : Fin L) : slottedRho sr i ≤ rhoBar :=
    Finset.le_sup' (slottedRho sr) (Finset.mem_univ i)
  have hrho_lt : rhoBar < (slottedM n c : ℝ)⁻¹ := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ (slottedRho sr)
    change rhoBar = slottedRho sr i₀ at hi₀; rw [hi₀]; exact hrho i₀
  let K : Finset (Fin L) := Finset.univ.filter (· ∈ stationCellSet n c)
  let B : ℝ := Finset.univ.sup' ⟨(⟨0, hL_pos⟩, ⟨0, hL_pos⟩), Finset.mem_univ _⟩
    (fun p : Fin L × Fin L ↦ slottedB sr p.1 p.2)
  have hB_nonneg : 0 ≤ B := (slottedB_nonneg sr ⟨0, hL_pos⟩ ⟨0, hL_pos⟩).trans
    (Finset.le_sup' (fun p : Fin L × Fin L ↦ slottedB sr p.1 p.2)
      (Finset.mem_univ (⟨0, hL_pos⟩, ⟨0, hL_pos⟩)))
  have hB_le (i j : Fin L) : slottedB sr i j ≤ B :=
    Finset.le_sup' (fun p : Fin L × Fin L ↦ slottedB sr p.1 p.2) (Finset.mem_univ (i, j))
  let δ : ℝ := (1 + B) / ((slottedM n c : ℝ)⁻¹ - rhoBar)
  have hδ_pos : 0 < δ := div_pos (by linarith) (sub_pos.mpr hrho_lt)
  refine ⟨δ, hδ_pos, fun Qbar Tbar hc hinit t₀ ht₀ i₀ col ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := hδ_pos.trans_le ht₀
  by_cases hcol : col = 0
  · subst hcol; by_contra hne
    have heps : 0 < Qbar t₀ i₀ 0 :=
      lt_of_le_of_ne (hc.Qbar_nonneg t₀ ht₀_pos.le i₀ 0) (Ne.symm hne)
    let eps := Qbar t₀ i₀ 0
    have hR0_bound (i : Fin L) : slottedResidualWork sr Qbar 0 i ≤ 1 + B := by
      dsimp only [slottedResidualWork]
      have hq0_le : Qbar 0 i 0 ≤ 1 := (Finset.single_le_sum (fun c _ ↦ hc.Qbar_nonneg 0 le_rfl i c)
        (Finset.mem_univ 0)).trans ((Finset.single_le_sum (fun r _ ↦
        Finset.sum_nonneg fun c _ ↦ hc.Qbar_nonneg 0 le_rfl r c) (Finset.mem_univ i)).trans hinit)
      have hsum_le : (∑ j ∈ K, slottedB sr i j * Qbar 0 j 0) ≤ B := calc
        ∑ j ∈ K, slottedB sr i j * Qbar 0 j 0 ≤ ∑ j ∈ K, B * Qbar 0 j 0 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hB_le i j) (hc.Qbar_nonneg 0 le_rfl j 0)
        _ = B * ∑ j ∈ K, Qbar 0 j 0 := (Finset.mul_sum _ _ _).symm
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun j _ _ ↦ hc.Qbar_nonneg 0 le_rfl j 0).trans
            ((Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
              (fun c _ ↦ hc.Qbar_nonneg 0 le_rfl j c) (Finset.mem_univ 0)).trans hinit)) hB_nonneg
        _ = B := mul_one B
      linarith
    let tau : ℝ := eps / (1 + (L : ℝ) * B); have htau_pos : 0 < tau := div_pos heps (by positivity)
    have hstep_tau (t : ℝ) (i : Fin L) (ht : 0 ≤ t) (hR : eps ≤ slottedResidualWork sr Qbar t i) :
        ∃ j : Fin L, tau ≤ Qbar t j 0 := by
      by_contra hnone; push Not at hnone
      have hR_lt : slottedResidualWork sr Qbar t i < eps := by
        dsimp only [slottedResidualWork]
        have h2 : ∑ j ∈ K, slottedB sr i j * Qbar t j 0 ≤ (L : ℝ) * B * tau := by
          calc ∑ j ∈ K, slottedB sr i j * Qbar t j 0 ≤ ∑ _j ∈ K, B * tau :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul (hB_le i j) (hnone j).le
                  (hc.Qbar_nonneg t ht j 0) hB_nonneg
            _ = (K.card : ℝ) * (B * tau) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (L : ℝ) * (B * tau) := by
                gcongr; simpa [Fintype.card_fin] using Finset.card_le_univ K
            _ = (L : ℝ) * B * tau := by ring
        have heps_eq : tau + (L : ℝ) * B * tau = eps := by dsimp [tau]; field_simp
        linarith [hnone i]
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (t₀ / tau)
    have ht₀N : t₀ ≤ (N : ℝ) * tau := ((div_lt_iff₀ htau_pos).mp hN).le
    obtain ⟨t₁, ht₁0, ht₁_lt, ht₁_mem, hpos_Ioo⟩ :=
      slotted_exists_zero_before hc ht₀_pos i₀ heps
    have hdecay := slottedResidualWork_sub_le_of_pos hc ht₁0 ht₁_lt.le i₀ hpos_Ioo
    have hR₁ : eps + ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t₀ - t₁) ≤
        slottedResidualWork sr Qbar t₁ i₀ := by
      have h1 : ((slottedM n c : ℝ)⁻¹ - rhoBar) * (t₀ - t₁) ≤
          ((slottedM n c : ℝ)⁻¹ - slottedRho sr i₀) * (t₀ - t₁) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left (hrho_le i₀) _) (sub_nonneg.mpr ht₁_lt.le)
      have hR_t₀ : eps ≤ slottedResidualWork sr Qbar t₀ i₀ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (slottedB_nonneg sr i₀ j) (hc.Qbar_nonneg t₀ ht₀_pos.le j 0))
      linarith
    obtain ⟨i_fin, hi_fin⟩ := slotted_drain_induction hc hrho_le hrho_lt htau_pos
      hstep_tau t₀ N t₁ i₀ ht₁0 ht₁_lt.le (ht₁_lt.le.trans ht₀N) ht₁_mem hR₁
    have hmul_ge : 1 + B ≤ ((slottedM n c : ℝ)⁻¹ - rhoBar) * t₀ := by
      calc 1 + B = ((slottedM n c : ℝ)⁻¹ - rhoBar) * δ := by
            dsimp [δ]; field_simp [(sub_pos.mpr hrho_lt).ne']
        _ ≤ ((slottedM n c : ℝ)⁻¹ - rhoBar) * t₀ :=
            mul_le_mul_of_nonneg_left ht₀ (sub_nonneg.mpr hrho_lt.le)
    linarith [hi_fin.trans (hR0_bound i_fin)]
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hcol
    exact hj ▸ hc.Qbar_succ_eq_zero t₀ ht₀_pos.le i₀ j

/-- Non-degenerate unit-mass witness (`n = 3, c = 2`, `L = 6, m = 3, k = 2`) showing
`SlottedRingNetwork` and `SlottedFluidConstraint` are jointly inhabited on a genuinely draining
trajectory with unit initial fluid mass. -/
theorem exists_nondegenerate_slottedRing_fluid_witness :
    ∃ sr : SlottedRingNetwork 3 2,
      (∀ i : Fin (slottedLcm 3 2), slottedRho sr i < (slottedM 3 2 : ℝ)⁻¹) ∧
      ∃ Qbar Tbar, SlottedFluidConstraint sr Qbar Tbar ∧
        (∑ i : Fin (slottedLcm 3 2), ∑ col : Fin (slottedLcm 3 2 + 1), Qbar 0 i col = 1) ∧
        (∃ t_drain > 0,
          (∀ t, 0 ≤ t → t < t_drain → 0 < Qbar t 0 0) ∧
          ∀ t ≥ t_drain, ∀ i col, Qbar t i col = 0) := by
  let sr : SlottedRingNetwork 3 2 :=
    { n_pos := by decide, c_pos := by decide, lam := fun _ ↦ 1 / 10,
      lam_nonneg := fun _ ↦ by norm_num, dest := fun j l ↦ if l = j + 1 then 1 else 0,
      dest_nonneg := fun j l ↦ by split_ifs <;> norm_num, sum_dest_eq_one := fun j ↦ by simp }
  have hL6 : slottedLcm 3 2 = 6 := rfl
  have hm3 : slottedM 3 2 = 3 := rfl
  let K : Finset (Fin (slottedLcm 3 2)) := Finset.univ.filter (· ∈ stationCellSet 3 2)
  let Kc : Finset (Fin (slottedLcm 3 2)) := Finset.univ.filter (· ∉ stationCellSet 3 2)
  have hK_card : K.card = 3 := by
    simpa [Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_congr (stationCellFinsetEquiv 3 2 sr.n_pos sr.c_pos)
  have hKc_card : Kc.card = 3 := by
    have hKc : Kc = Finset.univ \ K := by ext x; simp [K, Kc]
    have huniv : (Finset.univ : Finset (Fin (slottedLcm 3 2))).card = 6 := by
      rw [Finset.card_univ, Fintype.card_fin, hL6]
    rw [hKc, Finset.card_sdiff_of_subset (Finset.subset_univ K), huniv, hK_card]
  have hq_succ (s : Fin 3) : slottedStationExitProb sr (s + 1) s = 1 := by
    have hsub : ((s + 1) - (s + 1) : Fin 3).val = 0 := by simp
    have hS0 : slottedSurvTail sr s 0 = 1 := slottedSurvTail_zero sr s
    dsimp only [slottedStationExitProb]; rw [hsub, hS0]; simp [sr]
  let js (s : Fin 3) : Fin (slottedLcm 3 2) :=
    ((stationCellEquiv 3 2 sr.n_pos sr.c_pos).symm s).1
  let ysNat (s : Fin 3) (i : Fin (slottedLcm 3 2)) : ℕ :=
    if i = js s + 1 ∨ i = js s + 2 then 1 else 0
  let ys (s : Fin 3) (i : Fin (slottedLcm 3 2)) : ℝ := (ysNat s i : ℝ)
  have hb_eq_ys (s : Fin 3) (i : Fin (slottedLcm 3 2)) : slottedB sr i (js s) = ys s i := by
    have hjs_mem : js s ∈ stationCellSet 3 2 :=
      ((stationCellEquiv 3 2 sr.n_pos sr.c_pos).symm s).2
    have hq_j1 : slottedExitProb sr (js s + 1) (js s) = 0 := by
      have hnot : js s + 1 ∉ stationCellSet 3 2 :=
        (by decide : ∀ s' : Fin 3, js s' + 1 ∉ stationCellSet 3 2) s
      simp [slottedExitProb, hjs_mem, hnot]
    have hq_j2 : slottedExitProb sr (js s + 2) (js s) = 1 := by
      have hj2_mem : js s + 2 ∈ stationCellSet 3 2 :=
        (by decide : ∀ s' : Fin 3, js s' + 2 ∈ stationCellSet 3 2) s
      have heq1 : stationCellEquiv 3 2 sr.n_pos sr.c_pos ⟨js s + 2, hj2_mem⟩ = s + 1 := by
        ext; rw [stationCellEquiv_apply]
        exact (by decide : ∀ s' : Fin 3, (js s' + 2).val / slottedK 3 2 = (s' + 1).val) s
      have heq0 : stationCellEquiv 3 2 sr.n_pos sr.c_pos ⟨js s, hjs_mem⟩ = s :=
        (stationCellEquiv 3 2 sr.n_pos sr.c_pos).right_inv s
      simp [slottedExitProb, hjs_mem, hj2_mem, heq1, heq0, hq_succ s]
    refine ring_recurrence_unique (slottedAuxRingNetwork sr).q (js s)
      ((slottedAuxRingNetwork sr).prod_one_sub_q_lt_one (js s)) 1
      (fun l ↦ slottedB sr l (js s)) (ys s) (fun k ↦ ?_) (fun k ↦ ?_) i
    · simpa [slottedAuxRingNetwork, hjs_mem] using slottedB_ring_equation sr k hjs_mem
    · simp only [slottedAuxRingNetwork, hjs_mem, ↓reduceIte]
      by_cases hk0 : k = js s
      · subst hk0
        have h0 : ys s (js s) = 0 := by
          dsimp only [ys]
          exact_mod_cast (by decide : ∀ s' : Fin 3, ysNat s' (js s') = 0) s
        have h1 : ys s (js s + 1) = 1 := by simp [ys, ysNat]
        simp [h0, h1]
      · by_cases hk1 : k = js s + 1
        · subst hk1
          have h1 : ys s (js s + 1) = 1 := by simp [ys, ysNat]
          have h2 : ys s (js s + 1 + 1) = 1 := by
            have hadd : js s + 1 + 1 = js s + 2 := add_assoc (js s) 1 1
            simp [ys, ysNat, hadd]
          simp [hk0, h1, h2, hq_j1]
        · by_cases hk2 : k = js s + 2
          · subst hk2
            have h2 : ys s (js s + 2) = 1 := by simp [ys, ysNat]
            have h3 : ys s (js s + 2 + 1) = 0 := by
              dsimp only [ys]
              exact_mod_cast (by decide : ∀ s' : Fin 3, ysNat s' (js s' + 2 + 1) = 0) s
            simp [hk0, h2, h3, hq_j2]
          · have hcur : ys s k = 0 := by simp [ys, ysNat, hk1, hk2]
            have hnext : ys s (k + 1) = 0 := by
              have hn1 : k + 1 ≠ js s + 1 := fun h ↦ hk0 (add_right_cancel h)
              have hn2 : k + 1 ≠ js s + 2 := fun h ↦ hk1 (add_right_cancel
                (h.trans (add_assoc (js s) 1 1).symm))
              simp [ys, ysNat, hn1, hn2]
            simp [hk0, hcur, hnext]
  have hb0_zero : slottedB sr 0 0 = 0 := by
    have h := hb_eq_ys 0 0
    have hjs0 : js 0 = 0 := by decide
    have hy00 : ys 0 0 = 0 := by dsimp only [ys]; exact_mod_cast (by decide : ysNat 0 0 = 0)
    simpa [hjs0, hy00] using h
  have hb0_le_one (i : Fin (slottedLcm 3 2)) : slottedB sr i 0 ≤ 1 := by
    have h := hb_eq_ys 0 i
    have hjs0 : js 0 = 0 := by decide
    rw [← hjs0, h]; dsimp only [ys, ysNat]; split_ifs <;> norm_num
  have hsum_b_K (i : Fin (slottedLcm 3 2)) : ∑ j ∈ K, slottedB sr i j = 1 := by
    rw [← Finset.sum_coe_sort K]
    have heq := Fintype.sum_equiv
      ((stationCellFinsetEquiv 3 2 sr.n_pos sr.c_pos).trans (Equiv.refl (Fin 3)))
      (fun x : K ↦ slottedB sr i x.1) (fun s : Fin 3 ↦ ys s i) fun x ↦ by
        let s : Fin 3 := stationCellFinsetEquiv 3 2 sr.n_pos sr.c_pos x
        have hx : x.1 = js s := by
          dsimp [s, js, stationCellFinsetEquiv]
          exact congrArg Subtype.val
            ((stationCellEquiv 3 2 sr.n_pos sr.c_pos).left_inv
              ⟨x.1, (Finset.mem_filter.mp x.2).2⟩).symm
        simpa [s, hx] using hb_eq_ys s i
    rw [heq]; dsimp only [ys]
    have hnat : ∑ s : Fin 3, ysNat s i = 1 :=
      (by decide : ∀ i' : Fin (slottedLcm 3 2), ∑ s : Fin 3, ysNat s i' = 1) i
    exact_mod_cast hnat
  have hrho : ∀ i : Fin (slottedLcm 3 2), slottedRho sr i < (slottedM 3 2 : ℝ)⁻¹ := by
    intro i; dsimp only [slottedRho]
    have hK_rate : ∑ j ∈ K, slottedB sr i j * slottedArrivalRate sr j = 1 / 30 := by
      have hterm : ∀ j ∈ K,
          slottedB sr i j * slottedArrivalRate sr j = slottedB sr i j * (1 / 30) :=
        fun j hj ↦ by simp [slottedArrivalRate, (Finset.mem_filter.mp hj).2, sr, hm3]; norm_num
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_b_K i, one_mul]
    have harr_le : slottedArrivalRate sr i ≤ 1 / 30 := by
      dsimp only [slottedArrivalRate]; split_ifs <;> [simp [sr, hm3]; norm_num]; norm_num
    rw [hK_rate, hm3]; linarith
  let r : ℝ := 4 / 15
  let t_drain : ℝ := 15 / 4
  let extra (t : ℝ) : ℝ := min (r * max 0 t) 1
  let Qbar (t : ℝ) (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) : ℝ :=
    if i = 0 ∧ col = 0 then 1 - extra t else 0
  let coeff (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) : ℝ :=
    Fin.cases (slottedArrivalRate sr i) (fun j ↦
      if j ∈ stationCellSet 3 2 then slottedB sr i j * slottedArrivalRate sr j
      else (1 - (slottedM 3 2 : ℝ)⁻¹) / 3) col
  let extraCoeff (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) : ℝ :=
    Fin.cases (if i = 0 then 1 else 0) (fun j ↦ if j = 0 then slottedB sr i 0 else 0) col
  let Tbar (t : ℝ) (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) : ℝ :=
    coeff i col * max 0 t + extraCoeff i col * extra t
  have hextra_zero : extra 0 = 0 := by simp [extra, r]
  have hextra_le_one (t : ℝ) : extra t ≤ 1 := min_le_right _ _
  have hextra_mono {s t : ℝ} (hst : s ≤ t) : extra s ≤ extra t :=
    min_le_min_right 1 (mul_le_mul_of_nonneg_left (max_le_max_left 0 hst) (by norm_num [r]))
  have hextra_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      |extra t - extra s| ≤ r * |t - s| := by
    dsimp only [extra]; rw [max_eq_right hs, max_eq_right ht]
    have hmin (a b : ℝ) : |min a 1 - min b 1| ≤ |a - b| := by
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
        rw [min_def, min_def] <;> split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    exact (hmin _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num [r])])
  have hcoeff_nonneg (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) :
      0 ≤ coeff i col := by
    induction col using Fin.cases with
    | zero => exact slottedArrivalRate_nonneg sr i
    | succ j =>
      dsimp only [coeff]; rw [Fin.cases_succ]; split_ifs
      · exact mul_nonneg (slottedB_nonneg sr i j) (slottedArrivalRate_nonneg sr j)
      · rw [hm3]; norm_num
  have hextraCoeff_nonneg (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) :
      0 ≤ extraCoeff i col := by
    induction col using Fin.cases with
    | zero => dsimp only [extraCoeff]; rw [Fin.cases_zero]; split_ifs <;> norm_num
    | succ j =>
      dsimp only [extraCoeff]; rw [Fin.cases_succ]; split_ifs
      · exact slottedB_nonneg sr i 0
      · exact le_rfl
  have hsum_coeff (i : Fin (slottedLcm 3 2)) :
      ∑ col : Fin (slottedLcm 3 2 + 1), coeff i col = slottedArrivalRate sr i + 7 / 10 := by
    rw [Fin.sum_univ_succ, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ stationCellSet 3 2) (fun j ↦ coeff i j.succ)]
    have hK_eq : ∑ j ∈ K, coeff i j.succ = 1 / 30 := by
      have hterm : ∀ j ∈ K, coeff i j.succ = slottedB sr i j * (1 / 30) := fun j hj ↦ by
        simp [coeff, slottedArrivalRate, (Finset.mem_filter.mp hj).2, sr, hm3]; norm_num
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_b_K i, one_mul]
    have hKc_eq : ∑ j ∈ Kc, coeff i j.succ = 2 / 3 := by
      have hterm : ∀ j ∈ Kc, coeff i j.succ = 2 / 9 := fun j hj ↦ by
        simp [coeff, (Finset.mem_filter.mp hj).2, hm3]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hKc_card]; norm_num
    change coeff i 0 + (∑ j ∈ K, coeff i j.succ + ∑ j ∈ Kc, coeff i j.succ) = _
    rw [show coeff i 0 = slottedArrivalRate sr i from rfl, hK_eq, hKc_eq]; ring
  have hsum_coeff_le (i : Fin (slottedLcm 3 2)) :
      ∑ col : Fin (slottedLcm 3 2 + 1), coeff i col ≤ 11 / 15 := by
    have harr_le : slottedArrivalRate sr i ≤ 1 / 30 := by
      dsimp only [slottedArrivalRate]; split_ifs <;> [simp [sr, hm3]; norm_num]; norm_num
    rw [hsum_coeff i]; linarith
  have hsum_extraCoeff_eq (i : Fin (slottedLcm 3 2)) :
      ∑ col : Fin (slottedLcm 3 2 + 1), extraCoeff i col =
        (if i = 0 then 1 else 0) + slottedB sr i 0 := by
    rw [Fin.sum_univ_succ]
    simp [extraCoeff]
  have hsum_extraCoeff_le (i : Fin (slottedLcm 3 2)) :
      ∑ col : Fin (slottedLcm 3 2 + 1), extraCoeff i col ≤ 1 := by
    rw [hsum_extraCoeff_eq]; by_cases hi : i = 0
    · subst hi; rw [hb0_zero]; norm_num
    · simp [hi, hb0_le_one i]
  have hslope_le_one (i : Fin (slottedLcm 3 2)) (col : Fin (slottedLcm 3 2 + 1)) :
      coeff i col + extraCoeff i col * r ≤ 1 := by
    have hle : coeff i col + extraCoeff i col * r ≤
        ∑ c : Fin (slottedLcm 3 2 + 1), (coeff i c + extraCoeff i c * r) :=
      Finset.single_le_sum (fun c _ ↦ add_nonneg (hcoeff_nonneg i c)
        (mul_nonneg (hextraCoeff_nonneg i c) (by norm_num [r]))) (Finset.mem_univ col)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hle
    dsimp only [r] at hle ⊢
    have h2 : (∑ c, extraCoeff i c) * (4 / 15) ≤ 4 / 15 := by
      linarith [hsum_extraCoeff_le i]
    linarith [hsum_coeff_le i]
  have h0_mem : (0 : Fin (slottedLcm 3 2)) ∈ stationCellSet 3 2 := ⟨0, by simp⟩
  have hQ_drain : ∀ t ≥ t_drain, ∀ i col, Qbar t i col = 0 := by
    intro t ht i col; dsimp only [Qbar]; split_ifs with h0
    · have ht0 : 0 ≤ t := le_trans (by norm_num [t_drain]) ht
      have hrt : 1 ≤ r * max 0 t := by rw [max_eq_right ht0]; dsimp [r, t_drain] at ht ⊢; linarith
      simp [extra, min_eq_right hrt]
    · rfl
  refine ⟨sr, hrho, Qbar, Tbar, ?_, ?_, ⟨t_drain, by norm_num [t_drain], ?_, hQ_drain⟩⟩
  · refine ⟨fun t ht i ↦ ?_, fun t ht k j ↦ ?_, fun t _ i col ↦ ?_,
      fun s hs t ht i col ↦ ?_, fun s hs t ht hst i col ↦ ?_, fun s hs t ht i col ↦ ?_,
      fun i col ↦ by simp [Tbar, hextra_zero], fun s hs t ht hst i ↦ ?_,
      fun t _ i hmono hcont ↦ ?_, fun _ _ _ _ ↦ by simp [Qbar],
      fun t _ j hj ↦ ?_, fun t ht i ↦ ?_⟩
    · dsimp only [Qbar, Tbar, coeff, extraCoeff]
      rw [Fin.cases_zero, Fin.cases_zero, max_eq_right ht, hextra_zero]
      by_cases hi : i = 0 <;> simp [hi]; ring
    · dsimp only [Qbar, Tbar, coeff, extraCoeff]
      simp only [Fin.succ_ne_zero, and_false, ↓reduceIte, Fin.cases_succ, Fin.cases_zero,
        max_eq_right ht]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [h0_mem, ↓reduceIte]
        rw [slottedB_ring_equation sr k h0_mem]
        by_cases hk0 : k = 0 <;> simp only [hk0, ↓reduceIte] <;> ring
      · by_cases hj : j ∈ stationCellSet 3 2
        · rw [slottedB_ring_equation sr k hj]
          by_cases hkj : k = j
          · subst hkj; simp only [hj, hj0, ↓reduceIte]; ring
          · simp only [hj, hj0, hkj, ↓reduceIte]; ring
        · by_cases hkj : k = j
          · subst hkj
            have hqj : slottedExitProb sr k k = 0 := by simp [slottedExitProb, hj]
            have hka : slottedArrivalRate sr k = 0 := by simp [slottedArrivalRate, hj]
            simp [hj, hj0, hqj, hka]
          · have hqj : slottedExitProb sr k j = 0 := by simp [slottedExitProb, hj]
            simp [hj, hj0, hkj, hqj]
    · dsimp only [Qbar]; split_ifs; exacts [sub_nonneg.mpr (hextra_le_one t), le_rfl]
    · dsimp only [Qbar]; split_ifs
      · rw [show 1 - extra t - (1 - extra s) = -(extra t - extra s) by ring, abs_neg]
        exact (hextra_sub_le hs ht).trans
          (mul_le_of_le_one_left (abs_nonneg _) (by norm_num [r]))
      · simp
    · dsimp only [Tbar]; rw [max_eq_right hs, max_eq_right ht]
      exact add_le_add (mul_le_mul_of_nonneg_left hst (hcoeff_nonneg i col))
        (mul_le_mul_of_nonneg_left (hextra_mono hst) (hextraCoeff_nonneg i col))
    · dsimp only [Tbar]; rw [max_eq_right hs, max_eq_right ht]
      calc |coeff i col * t + extraCoeff i col * extra t -
              (coeff i col * s + extraCoeff i col * extra s)|
          = |coeff i col * (t - s) + extraCoeff i col * (extra t - extra s)| := by ring_nf
        _ ≤ |coeff i col * (t - s)| + |extraCoeff i col * (extra t - extra s)| := abs_add_le _ _
        _ = coeff i col * |t - s| + extraCoeff i col * |extra t - extra s| := by
            rw [abs_mul, abs_of_nonneg (hcoeff_nonneg i col),
              abs_mul, abs_of_nonneg (hextraCoeff_nonneg i col)]
        _ ≤ coeff i col * |t - s| + extraCoeff i col * (r * |t - s|) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hextra_sub_le hs ht)
              (hextraCoeff_nonneg i col))
        _ = (coeff i col + extraCoeff i col * r) * |t - s| := by ring
        _ ≤ |t - s| := mul_le_of_le_one_left (abs_nonneg _) (hslope_le_one i col)
    · dsimp only [Tbar]; rw [max_eq_right hs, max_eq_right ht]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hex_diff : extra t - extra s ≤ r * (t - s) :=
        (le_abs_self _).trans ((hextra_sub_le hs ht).trans_eq
          (by rw [abs_of_nonneg (sub_nonneg.mpr hst)]))
      have hex_nonneg : 0 ≤ extra t - extra s := sub_nonneg.mpr (hextra_mono hst)
      have hmul1 : (∑ col, coeff i col) * (t - s) ≤ (11 / 15) * (t - s) :=
        mul_le_mul_of_nonneg_right (hsum_coeff_le i) (sub_nonneg.mpr hst)
      have hmul2 : (∑ col, extraCoeff i col) * (extra t - extra s) ≤ 1 * (r * (t - s)) :=
        mul_le_mul (hsum_extraCoeff_le i) hex_diff hex_nonneg zero_le_one
      dsimp only [r] at hmul2; linarith
    · by_cases hi : i = 0
      · subst hi
        have hg_le (u : ℝ) (hu : u ≤ t_drain) :
            max 0 u - ∑ col, Tbar (max 0 u) 0 col = 0 := by
          let w := max 0 u
          have hw0 : 0 ≤ w := le_max_left 0 u
          have hwu : w ≤ t_drain := max_le (by norm_num [t_drain]) hu
          have hex_w : extra w = r * w := by
            dsimp only [extra]; rw [max_eq_right hw0, min_eq_left]
            dsimp only [r, t_drain] at hwu ⊢; linarith
          have hsum_T : ∑ col, Tbar w 0 col = w := by
            dsimp only [Tbar]; rw [max_eq_right hw0]
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            have harr0 : slottedArrivalRate sr 0 = 1 / 30 := by
              simp [slottedArrivalRate, h0_mem, sr, hm3]; norm_num
            rw [hsum_coeff 0, harr0, hsum_extraCoeff_eq 0, ite_eq_left rfl, hb0_zero, hex_w]
            dsimp only [r]; ring
          change w - ∑ col, Tbar w 0 col = 0
          rw [hsum_T, sub_self]
        have hμ_drain :
            (stieltjesOfMonotoneContinuous _ hmono hcont).measure (Ioc 0 t_drain) = 0 := by
          rw [StieltjesFunction.measure_Ioc, stieltjesOfMonotoneContinuous_apply,
            stieltjesOfMonotoneContinuous_apply, hg_le t_drain le_rfl,
            hg_le 0 (by norm_num [t_drain]), sub_self, ENNReal.ofReal_zero]
        have hae : (fun y ↦ Qbar y 0 0) =ᵐ[(stieltjesOfMonotoneContinuous _ hmono
            hcont).measure.restrict (Ioc 0 t)] (fun _ ↦ (0 : ℝ)) := by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, eventually_iff, mem_ae_iff]
          refine measure_mono_null (fun y hy ↦ ?_) hμ_drain
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hy
          exact ⟨hy.1.1, le_of_not_gt fun hgt ↦ hy.2 (hQ_drain y hgt.le 0 0)⟩
        rw [integral_congr_ae hae, setIntegral_const, smul_zero]
      · simp [Qbar, hi]
    · have hj0 : j ≠ 0 := fun h ↦ hj (h ▸ h0_mem)
      simp [Qbar, hj0]
    · have hterm : ∀ j ∈ Kc, Tbar t i j.succ = (1 - (slottedM 3 2 : ℝ)⁻¹) / 3 * t := fun j hj ↦ by
        have hnot : j ∉ stationCellSet 3 2 := (Finset.mem_filter.mp hj).2
        have hj0 : j ≠ 0 := fun h ↦ hnot (h ▸ h0_mem)
        simp [Tbar, coeff, extraCoeff, hnot, hj0, max_eq_right ht]
      change ∑ j ∈ Kc, Tbar t i j.succ = (1 - (slottedM 3 2 : ℝ)⁻¹) * t
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hKc_card]; ring
  · rw [Finset.sum_eq_single 0 (fun i _ hi ↦ Finset.sum_eq_zero fun col _ ↦ by simp [Qbar, hi])
        (fun h ↦ absurd (Finset.mem_univ 0) h),
      Finset.sum_eq_single 0 (fun col _ hc ↦ by simp [Qbar, hc])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp [Qbar, hextra_zero]
  · intro t ht0 hlt
    dsimp only [Qbar]; rw [ite_eq_left ⟨rfl, rfl⟩, sub_pos]
    dsimp only [extra]; rw [max_eq_right ht0]
    exact (min_le_left _ _).trans_lt (by dsimp only [r, t_drain] at hlt ⊢; linarith)

end SlottedRing

end Papers.arxiv_2206_07006
