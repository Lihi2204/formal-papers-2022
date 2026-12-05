module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Ahmed Roman, Ilya
   Nemenman, "Low probability states, data statistics, and entropy estimation", arXiv:2207.00962
   (v1), https://arxiv.org/abs/2207.00962, DOI: https://doi.org/10.1103/PhysRevE.108.014101.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Occupancy Statistics, Coincidences, and Summation by Parts

This module defines the empirical frequency distribution, the Maximum Likelihood (ML) Shannon
entropy estimator $S_0$, the occupancy-threshold vector $K_m$, total coincidences $\Delta$, and
the coincidence dispersion statistics $Q_j$ and $Q_{\max}$ from Hernández, Roman, and Nemenman
(`arXiv:2207.00962v1`). It proves the summation-by-parts identity over occupancy thresholds and
the sharp combinatorial inequalities constraining the coincidence phase diagram.

## Main declarations

- `Papers.«arxiv-2207.00962».empiricalPMF`: empirical frequency distribution $\hat{q}_x = n_x / N$.
- `Papers.«arxiv-2207.00962».mleEntropy`: Maximum Likelihood Shannon entropy estimator $S_0$.
- `Papers.«arxiv-2207.00962».occupancyThreshold`: number $K_m$ of states with at least $m$ counts.
- `Papers.«arxiv-2207.00962».maxOccupancy`: maximum single-state count $m_f$.
- `Papers.«arxiv-2207.00962».totalCoincidences`: total coincidences $\Delta = N - K_1$.
- `Papers.«arxiv-2207.00962».dispersionStat`: coincidence dispersion moment $Q_j$.
- `Papers.«arxiv-2207.00962».maxDispersionStat`: sharp upper bound $Q_{\max} = (\Delta - K_2) / 2$.
- `Papers.«arxiv-2207.00962».sum_apply_eq_sum_occupancyThreshold_sub`: summation-by-parts identity
  $\sum_x f(n_x) = \sum_{m=1}^{m_f} (K_m - K_{m+1}) f(m)$.
- `Papers.«arxiv-2207.00962».dispersionStat_one_le_maxDispersionStat`: sharp inequality
  $Q_1 \le (\Delta - K_2) / 2$.

## Source correspondence

- `PRE.tex`, Section 2 (Eqs. (1), (2)): Shannon entropy and ML estimator.
- `PRE.tex`, Section 3 (Eq. (19)): occupancy thresholds $K_m$, dispersion $Q_1$, and
  summation-by-parts identity.
- `PRE.tex`, Section 4: bounds $0 \le \Delta/N \le 1$,
  $0 \le K_2/K_1 \le 1$, $K_2 \le \Delta$, and $0 \le Q_1 \le Q_{\max} = (\Delta - K_2)/2$.
-/

@[expose] public section

namespace Papers.arxiv_2207_00962

open scoped BigOperators ENNReal

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Empirical probability mass function $\hat{q}_x = n_x / N$ on a finite alphabet $\iota$,
constructed from nonnegative integer sample counts $n : \iota \to \mathbb{N}$ with positive total
sample count $N = \sum_x n_x > 0$. -/
noncomputable def empiricalPMF (n : ι → ℕ) (hN : 0 < ∑ x, n x) : PMF ι :=
  PMF.ofFintype (fun x => ((n x : ℝ≥0∞) / (∑ y, n y : ℝ≥0∞))) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
      (ENNReal.natCast_ne_top _))

@[simp]
lemma empiricalPMF_apply (n : ι → ℕ) (hN : 0 < ∑ x, n x) (x : ι) :
    empiricalPMF n hN x = (n x : ℝ≥0∞) / (∑ y, n y : ℝ≥0∞) := by
  simp [empiricalPMF]

/-- Maximum Likelihood (plug-in) Shannon entropy estimator $S_0 = -\sum_x \hat{q}_x \log \hat{q}_x$
in nats, evaluated on the empirical frequency distribution `empiricalPMF n hN`. -/
noncomputable def mleEntropy (n : ι → ℕ) (hN : 0 < ∑ x, n x) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (empiricalPMF n hN)

/-- Definition of `mleEntropy`. -/
lemma mleEntropy_def (n : ι → ℕ) (hN : 0 < ∑ x, n x) :
    mleEntropy n hN = InformationTheory.pmfShannonEntropyReal (empiricalPMF n hN) :=
  rfl

/-- Number $K_m$ of states $x \in \iota$ occurring at least $m$ times in the sample $n$. -/
def occupancyThreshold (n : ι → ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun x => m ≤ n x).card

/-- Definition of `occupancyThreshold`. -/
lemma occupancyThreshold_def (n : ι → ℕ) (m : ℕ) :
    occupancyThreshold n m = (Finset.univ.filter fun x => m ≤ n x).card :=
  rfl

/-- Maximum single-state occupancy $m_f = \max_{x \in \iota} n_x$ (with $0$ on empty types). -/
def maxOccupancy (n : ι → ℕ) : ℕ :=
  Finset.univ.sup n

/-- Definition of `maxOccupancy`. -/
lemma maxOccupancy_def (n : ι → ℕ) :
    maxOccupancy n = Finset.univ.sup n :=
  rfl

/-- Total number of coincidences $\Delta = N - K_1$, i.e., total sample count minus the number of
distinct occupied states. -/
def totalCoincidences (n : ι → ℕ) : ℕ :=
  (∑ x, n x) - occupancyThreshold n 1

/-- Definition of `totalCoincidences`. -/
lemma totalCoincidences_def (n : ι → ℕ) :
    totalCoincidences n = (∑ x, n x) - occupancyThreshold n 1 :=
  rfl

/-- Coincidence dispersion moment $Q_j = \sum_{m=3}^{m_f} K_m / (m - 1)^j$ for $j \in \mathbb{N}$
(primarily $j = 1$ and $j = 2$). -/
noncomputable def dispersionStat (n : ι → ℕ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
    (occupancyThreshold n m : ℝ) / ((m : ℝ) - 1) ^ j

/-- Definition of `dispersionStat`. -/
lemma dispersionStat_def (n : ι → ℕ) (j : ℕ) :
    dispersionStat n j =
      ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
        (occupancyThreshold n m : ℝ) / ((m : ℝ) - 1) ^ j :=
  rfl

/-- Sharp upper bound $Q_{\max} = (\Delta - K_2) / 2$ on the coincidence dispersion $Q_1$. -/
noncomputable def maxDispersionStat (n : ι → ℕ) : ℝ :=
  ((totalCoincidences n : ℝ) - (occupancyThreshold n 2 : ℝ)) / 2

/-- Definition of `maxDispersionStat`. -/
lemma maxDispersionStat_def (n : ι → ℕ) :
    maxDispersionStat n = ((totalCoincidences n : ℝ) - (occupancyThreshold n 2 : ℝ)) / 2 :=
  rfl

end Definitions

section BasicProperties

variable {ι : Type*} [Fintype ι]

/-- Nonnegativity of `mleEntropy`. -/
theorem mleEntropy_nonneg (n : ι → ℕ) (hN : 0 < ∑ x, n x) :
    0 ≤ mleEntropy n hN :=
  InformationTheory.pmfShannonEntropyReal_nonneg _

/-- Exact algebraic relation $N (S_0 - \log N) = \sum_x \mathrm{negMulLog}(n_x) =
-\sum_x n_x \log n_x$. -/
theorem mleEntropy_sub_log_mul (n : ι → ℕ) (hN : 0 < ∑ x, n x) :
    (∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) =
      ∑ x, Real.negMulLog (n x : ℝ) := by
  set N : ℕ := ∑ x, n x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hS0 : mleEntropy n hN = ∑ x, Real.negMulLog ((n x : ℝ) / (N : ℝ)) := by
    rw [mleEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [empiricalPMF_apply, ← Nat.cast_sum]
    have hNtop : ((N : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [← Nat.cast_sum]
  change (N : ℝ) * (mleEntropy n hN - Real.log (N : ℝ)) = ∑ x, Real.negMulLog (n x : ℝ)
  rw [hS0, mul_sub, Finset.mul_sum]
  have hsum :
      ∑ x : ι, (N : ℝ) * Real.negMulLog ((n x : ℝ) / (N : ℝ)) =
        (∑ x : ι, Real.negMulLog (n x : ℝ)) +
          (∑ x : ι, (n x : ℝ)) * Real.log (N : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hnx : n x = 0
    · simp [hnx]
    · have hnxpos : (0 : ℝ) < (n x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnx)
      simp only [Real.negMulLog_def]
      rw [Real.log_div (ne_of_gt hnxpos) hNne]
      field_simp [hNne]
      ring
  rw [hsum, ← Nat.cast_sum]
  ring

/-- `occupancyThreshold n` is antitone in the threshold $m$. -/
theorem occupancyThreshold_antitone (n : ι → ℕ) :
    Antitone (occupancyThreshold n) := by
  intro m₁ m₂ hm
  simp only [occupancyThreshold_def]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact le_trans hm hx

/-- Every state count is bounded by `maxOccupancy n`. -/
lemma le_maxOccupancy (n : ι → ℕ) (x : ι) :
    n x ≤ maxOccupancy n :=
  Finset.le_sup (Finset.mem_univ x)

/-- For $m > m_f$, `occupancyThreshold n m = 0`. -/
theorem occupancyThreshold_eq_zero_of_gt (n : ι → ℕ) {m : ℕ} (hm : maxOccupancy n < m) :
    occupancyThreshold n m = 0 := by
  rw [occupancyThreshold_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hle
  exact not_le_of_gt (lt_of_le_of_lt (le_maxOccupancy n x) hm) hle

/-- `occupancyThreshold n 0` equals `Fintype.card ι`. -/
@[simp]
theorem occupancyThreshold_zero (n : ι → ℕ) :
    occupancyThreshold n 0 = Fintype.card ι := by
  simp [occupancyThreshold_def]

/-- `occupancyThreshold n 1` is at most `Fintype.card ι`. -/
theorem occupancyThreshold_one_le_card (n : ι → ℕ) :
    occupancyThreshold n 1 ≤ Fintype.card ι := by
  simpa using occupancyThreshold_antitone n (Nat.zero_le 1)

/-- The difference $K_m - K_{m+1}$ counts states with exact occupancy $m$. -/
theorem occupancyThreshold_sub_succ_eq_card_filter (n : ι → ℕ) (m : ℕ) :
    occupancyThreshold n m - occupancyThreshold n (m + 1) =
      (Finset.univ.filter fun x => n x = m).card := by
  classical
  have hsub :
      (Finset.univ.filter fun x : ι => m + 1 ≤ n x) ⊆
        (Finset.univ.filter fun x : ι => m ≤ n x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Nat.le_of_succ_le hx
  rw [occupancyThreshold_def, occupancyThreshold_def, ← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  omega

end BasicProperties

section SummationByParts

variable {ι : Type*} [Fintype ι]

/-- Summation by parts over occupancy thresholds (Eq. (19)): for any function
$f : \mathbb{N} \to M$ into an additive commutative group with $f(0) = 0$,
$\sum_{x \in \iota} f(n_x) = \sum_{m=1}^{m_f} (K_m - K_{m+1}) \cdot f(m)$. -/
theorem sum_apply_eq_sum_occupancyThreshold_sub {M : Type*} [AddCommGroup M]
    (n : ι → ℕ) (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ x : ι, f (n x) =
      ∑ m ∈ Finset.Icc 1 (maxOccupancy n),
        ((occupancyThreshold n m : ℤ) - (occupancyThreshold n (m + 1) : ℤ)) • f m := by
  let mf := maxOccupancy n
  have hmaps : ∀ x ∈ (Finset.univ : Finset ι), n x ∈ Finset.Icc 0 mf := fun x _ =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_maxOccupancy n x⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hIcc : Finset.Icc 0 mf = insert 0 (Finset.Icc 1 mf) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 mf := by simp
  rw [hIcc, Finset.sum_insert hnot0]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : ι => n x = 0), f (n x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, hf0]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hconst :
      ∑ x ∈ Finset.univ.filter (fun x : ι => n x = m), f (n x) =
        ∑ _ ∈ Finset.univ.filter (fun x : ι => n x = m), f m :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  have hle : occupancyThreshold n (m + 1) ≤ occupancyThreshold n m :=
    occupancyThreshold_antitone n (Nat.le_succ m)
  rw [hconst, Finset.sum_const, ← occupancyThreshold_sub_succ_eq_card_filter, ← natCast_zsmul,
    Nat.cast_sub hle]

/-- Abel telescoping form of summation by parts over occupancy thresholds: for
$f : \mathbb{N} \to M$ with $f(0) = 0$,
$\sum_{x \in \iota} f(n_x) = \sum_{m=1}^{m_f} K_m \cdot (f(m) - f(m - 1))$. -/
theorem sum_apply_eq_sum_occupancyThreshold_diff {M : Type*} [AddCommGroup M]
    (n : ι → ℕ) (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ x : ι, f (n x) =
      ∑ m ∈ Finset.Icc 1 (maxOccupancy n),
        (occupancyThreshold n m : ℤ) • (f m - f (m - 1)) := by
  rw [sum_apply_eq_sum_occupancyThreshold_sub n f hf0]
  let mf := maxOccupancy n
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib]
  have hshift :
      ∑ m ∈ Finset.Icc 1 mf, (occupancyThreshold n (m + 1) : ℤ) • f m =
        ∑ m ∈ Finset.Icc 1 mf, (occupancyThreshold n m : ℤ) • f (m - 1) := by
    rcases Nat.eq_zero_or_pos mf with hmf0 | hmfpos
    · simp [mf, hmf0]
    · have hIcc1 : Finset.Icc 1 mf = insert mf (Finset.Icc 1 (mf - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hIcc2 : Finset.Icc 1 mf = insert 1 (Finset.Icc 2 mf) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : mf ∉ Finset.Icc 1 (mf - 1) := by simp; omega
      have hnot2 : (1 : ℕ) ∉ Finset.Icc 2 mf := by simp
      have h1 :
          ∑ m ∈ insert mf (Finset.Icc 1 (mf - 1)), (occupancyThreshold n (m + 1) : ℤ) • f m =
            ∑ m ∈ Finset.Icc 1 (mf - 1), (occupancyThreshold n (m + 1) : ℤ) • f m := by
        rw [Finset.sum_insert hnot1, occupancyThreshold_eq_zero_of_gt n (Nat.lt_succ_self mf),
          Nat.cast_zero, zero_smul, zero_add]
      have h2 :
          ∑ m ∈ Finset.Icc 1 (mf - 1), (occupancyThreshold n (m + 1) : ℤ) • f m =
            ∑ m ∈ Finset.Icc 2 mf, (occupancyThreshold n m : ℤ) • f (m - 1) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        · intro k₁ _ k₂ _ h
          exact Nat.succ.inj h
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine ⟨k - 1, ?_, by omega⟩
          simp only [Finset.mem_Icc]
          omega
        · intro k _
          simp
      have h3 :
          ∑ m ∈ insert 1 (Finset.Icc 2 mf), (occupancyThreshold n m : ℤ) • f (m - 1) =
            ∑ m ∈ Finset.Icc 2 mf, (occupancyThreshold n m : ℤ) • f (m - 1) := by
        rw [Finset.sum_insert hnot2, Nat.sub_self, hf0, smul_zero, zero_add]
      calc
        ∑ m ∈ Finset.Icc 1 mf, (occupancyThreshold n (m + 1) : ℤ) • f m
            = ∑ m ∈ insert mf (Finset.Icc 1 (mf - 1)),
                (occupancyThreshold n (m + 1) : ℤ) • f m := by rw [hIcc1]
        _ = ∑ m ∈ Finset.Icc 2 mf, (occupancyThreshold n m : ℤ) • f (m - 1) := h1.trans h2
        _ = ∑ m ∈ insert 1 (Finset.Icc 2 mf),
                (occupancyThreshold n m : ℤ) • f (m - 1) := h3.symm
        _ = ∑ m ∈ Finset.Icc 1 mf, (occupancyThreshold n m : ℤ) • f (m - 1) := by rw [← hIcc2]
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_sub]

/-- Real-valued version of summation by parts over occupancy thresholds (Eq. (19)):
for $f : \mathbb{N} \to \mathbb{R}$ with $f(0) = 0$,
$\sum_{x \in \iota} f(n_x) = \sum_{m=1}^{m_f} (K_m - K_{m+1}) f(m) =
\sum_{m=1}^{m_f} K_m (f(m) - f(m - 1))$. -/
theorem sum_real_eq_sum_occupancyThreshold (n : ι → ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ x : ι, f (n x) =
      ∑ m ∈ Finset.Icc 1 (maxOccupancy n),
        (occupancyThreshold n m : ℝ) * (f m - f (m - 1)) := by
  rw [sum_apply_eq_sum_occupancyThreshold_diff n f hf0]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zsmul_eq_mul, Int.cast_natCast]

/-- Total sample size equals the sum of occupancy thresholds: $N = \sum_{m=1}^{m_f} K_m$. -/
theorem sum_counts_eq_sum_occupancyThreshold (n : ι → ℕ) :
    ∑ x : ι, n x = ∑ m ∈ Finset.Icc 1 (maxOccupancy n), occupancyThreshold n m := by
  have h := sum_apply_eq_sum_occupancyThreshold_diff n (fun m : ℕ => (m : ℤ)) rfl
  have h1 :
      ∑ m ∈ Finset.Icc 1 (maxOccupancy n),
        (occupancyThreshold n m : ℤ) • ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) =
      ∑ m ∈ Finset.Icc 1 (maxOccupancy n), (occupancyThreshold n m : ℤ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub hm.1
    rw [hm1, sub_sub_cancel, smul_eq_mul, mul_one]
  rw [h1] at h
  exact Int.ofNat.inj (by simpa using h)

/-- Total coincidences equal the sum of thresholds from $m = 2$:
$\Delta = N - K_1 = \sum_{m=2}^{m_f} K_m$. -/
theorem totalCoincidences_eq_sum_occupancyThreshold (n : ι → ℕ) :
    totalCoincidences n = ∑ m ∈ Finset.Icc 2 (maxOccupancy n), occupancyThreshold n m := by
  rw [totalCoincidences_def, sum_counts_eq_sum_occupancyThreshold]
  let mf := maxOccupancy n
  rcases Nat.eq_zero_or_pos mf with hmf0 | hmfpos
  · have hk1 : occupancyThreshold n 1 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
    simp [mf, hmf0, hk1]
  · have hIcc : Finset.Icc 1 mf = insert 1 (Finset.Icc 2 mf) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 mf := by simp
    rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel_left]

end SummationByParts

section PhaseDiagramBounds

variable {ι : Type*} [Fintype ι]

/-- Coincidence dispersion $Q_j$ is nonnegative for every $j$. -/
theorem dispersionStat_nonneg (n : ι → ℕ) (j : ℕ) :
    0 ≤ dispersionStat n j := by
  rw [dispersionStat_def]
  refine Finset.sum_nonneg fun m hm => ?_
  simp only [Finset.mem_Icc] at hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
    linarith
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hm1) j)

/-- $K_1 \le N$: the number of occupied states cannot exceed the total sample count. -/
theorem occupancyThreshold_one_le_sum_counts (n : ι → ℕ) :
    occupancyThreshold n 1 ≤ ∑ x, n x := by
  rw [sum_counts_eq_sum_occupancyThreshold]
  rcases Nat.eq_zero_or_pos (maxOccupancy n) with hmf0 | hmfpos
  · rw [occupancyThreshold_eq_zero_of_gt n (by omega)]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, hmfpos⟩)

/-- $\Delta \le N$: total coincidences are bounded above by sample size. -/
theorem totalCoincidences_le_sum_counts (n : ι → ℕ) :
    totalCoincidences n ≤ ∑ x, n x :=
  Nat.sub_le _ _

/-- $K_2 \le K_1$: states with at least 2 counts are a subset of occupied states. -/
theorem occupancyThreshold_two_le_one (n : ι → ℕ) :
    occupancyThreshold n 2 ≤ occupancyThreshold n 1 :=
  occupancyThreshold_antitone n (by omega)

/-- $K_2 \le \Delta$: every doubly-occupied state contributes at least one coincidence. -/
theorem occupancyThreshold_two_le_totalCoincidences (n : ι → ℕ) :
    occupancyThreshold n 2 ≤ totalCoincidences n := by
  rw [totalCoincidences_eq_sum_occupancyThreshold]
  rcases lt_or_ge (maxOccupancy n) 2 with hlt | hge
  · rw [occupancyThreshold_eq_zero_of_gt n hlt]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, hge⟩)

/-- Normalized phase-diagram coordinates satisfy $0 \le \Delta / N \le 1$ and
$0 \le K_2 / K_1 \le 1$ whenever $N > 0$ and $K_1 > 0$. -/
theorem normalized_coincidence_coords_mem_unit (n : ι → ℕ) (hN : 0 < ∑ x, n x)
    (hK1 : 0 < occupancyThreshold n 1) :
    (totalCoincidences n : ℝ) / (∑ x, n x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (occupancyThreshold n 2 : ℝ) / (occupancyThreshold n 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < ((∑ x, n x : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  rw [Nat.cast_sum] at hNpos
  have hK1pos : (0 : ℝ) < (occupancyThreshold n 1 : ℝ) := Nat.cast_pos.mpr hK1
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos), ?_⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hK1pos), ?_⟩⟩
  · rw [div_le_one hNpos, ← Nat.cast_sum]
    exact Nat.cast_le.mpr (totalCoincidences_le_sum_counts n)
  · rw [div_le_one hK1pos]
    exact Nat.cast_le.mpr (occupancyThreshold_two_le_one n)

/-- Decomposition of excess coincidences: $\Delta - K_2 = \sum_{m=3}^{m_f} K_m$. -/
theorem totalCoincidences_sub_two_eq_sum (n : ι → ℕ) :
    (totalCoincidences n : ℝ) - (occupancyThreshold n 2 : ℝ) =
      ∑ m ∈ Finset.Icc 3 (maxOccupancy n), (occupancyThreshold n m : ℝ) := by
  have hsub : totalCoincidences n - occupancyThreshold n 2 =
      ∑ m ∈ Finset.Icc 3 (maxOccupancy n), occupancyThreshold n m := by
    rw [totalCoincidences_eq_sum_occupancyThreshold]
    let mf := maxOccupancy n
    rcases lt_or_ge mf 2 with hlt | hge
    · have hk2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n hlt
      have hIcc2 : Finset.Icc 2 mf = ∅ := Finset.Icc_eq_empty (by omega)
      have hIcc3 : Finset.Icc 3 mf = ∅ := Finset.Icc_eq_empty (by omega)
      simp [mf, hk2, hIcc2, hIcc3]
    · have hIcc : Finset.Icc 2 mf = insert 2 (Finset.Icc 3 mf) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (2 : ℕ) ∉ Finset.Icc 3 mf := by simp
      rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel_left]
  have hcast :
      ((totalCoincidences n - occupancyThreshold n 2 : ℕ) : ℝ) =
        (totalCoincidences n : ℝ) - (occupancyThreshold n 2 : ℝ) :=
    Nat.cast_sub (occupancyThreshold_two_le_totalCoincidences n)
  rw [← hcast, hsub, Nat.cast_sum]

/-- Sharp upper bound on coincidence dispersion (Section 4):
$Q_1 \le Q_{\max} = (\Delta - K_2) / 2$. -/
theorem dispersionStat_one_le_maxDispersionStat (n : ι → ℕ) :
    dispersionStat n 1 ≤ maxDispersionStat n := by
  rw [dispersionStat_def, maxDispersionStat_def, totalCoincidences_sub_two_eq_sum, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  simp only [Finset.mem_Icc] at hm
  have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
    linarith
  rw [pow_one, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hm1) (Nat.cast_nonneg _)

/-- Equality characterization for $Q_1 = Q_{\max}$: $Q_1 = (\Delta - K_2) / 2$ holds if and
only if no state occurs four or more times ($K_4 = 0$). -/
theorem dispersionStat_one_eq_maxDispersionStat_iff (n : ι → ℕ) :
    dispersionStat n 1 = maxDispersionStat n ↔ occupancyThreshold n 4 = 0 := by
  rw [dispersionStat_def, maxDispersionStat_def, totalCoincidences_sub_two_eq_sum, div_eq_mul_inv,
    Finset.sum_mul]
  have hle : ∀ m ∈ Finset.Icc 3 (maxOccupancy n),
      (occupancyThreshold n m : ℝ) / ((m : ℝ) - 1) ^ 1 ≤
        (occupancyThreshold n m : ℝ) * 2⁻¹ := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
      linarith
    rw [pow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hm1) (Nat.cast_nonneg _)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro hall
    by_cases hmf : maxOccupancy n < 4
    · exact occupancyThreshold_eq_zero_of_gt n hmf
    · push Not at hmf
      have h4mem : 4 ∈ Finset.Icc 3 (maxOccupancy n) := Finset.mem_Icc.mpr ⟨by omega, hmf⟩
      have heq := hall 4 h4mem
      have hzero : (occupancyThreshold n 4 : ℝ) = 0 := by
        norm_num at heq
        linarith
      exact Nat.cast_eq_zero.mp hzero
  · intro hk4 m hm
    simp only [Finset.mem_Icc] at hm
    rcases eq_or_lt_of_le hm.1 with rfl | hgt
    · norm_num
      ring
    · have hm4 : 4 ≤ m := hgt
      have hkm : occupancyThreshold n m = 0 :=
        Nat.eq_zero_of_le_zero (hk4 ▸ occupancyThreshold_antitone n hm4)
      simp [hkm]

end PhaseDiagramBounds

end Papers.arxiv_2207_00962
