module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Shang and Vasilis Friderikos,
"The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets",
arXiv:2201.08308 (v1), https://arxiv.org/abs/2201.08308.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Zipf.Finite

import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# IAB mmWave Heterogeneous Network Topology, Caching, and Wireless Channel

This module formalizes the network topology, Zipf content popularity distribution, Euclidean
coverage-based single-base-station user association, out-of-band millimeter-wave spectrum
partitioning, Nakagami-$m$ / normalized Gamma small-scale fading, large-scale path loss, access
SINR, backhaul SNR, aggregated request traffic loads, achievable Shannon link rates, and
physical simulation parameters from Wen Shang and Vasilis Friderikos,
*The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets*,
arXiv:2201.08308v1.

## Main declarations

- **Base-station index set and SBS storage capacity**:
  - `Papers.arxiv_2201_08308.sbsFinset`: finite set of the $B$ small cell base stations
    ($j \ne 0$ in `Fin (B + 1)`, with $0$ denoting the center macro base station), together with
    `mem_sbsFinset_iff`, `notMem_sbsFinset_zero`, `card_sbsFinset`, `sbsFinset_zero`, and
    `sbsFinset_nonempty_iff`.
  - `Papers.arxiv_2201_08308.sbsBitCapacity` and `sum_mul_le_sbsBitCapacity_iff`: per-SBS bit
    storage capacity $N \cdot Q$ and reduction of bit-budget constraints to file-count bounds.
- **Zipf file popularity distribution**:
  - `Papers.arxiv_2201_08308.zipfProb` and `Papers.arxiv_2201_08308.ueRequestProb`: finite
    Zipf popularity law $p_m = (m + 1)^{-r} / \sum_{k=1}^K k^{-r}$ over `Fin K`, bridged to
    `TauCeti.Probability.finiteZipfMeasure` (`zipfProb_eq_finiteZipfMeasure_real`) and
    `ProbabilityTheory.IsProbDist` (`sum_zipfProb`, `isProbDist_zipfProb`), with uniform
    specialization (`zipfProb_zero_skewness`) and rank monotonicity (`antitone_zipfProb`,
    `strictAnti_zipfProb`).
- **Single-BS user association and 2D Euclidean nearest-SBS / MBS coverage rule**:
  - `Papers.arxiv_2201_08308.IsSingleAssociation`: binary single-base-station association
    matrix predicate and uniqueness properties (`IsSingleAssociation.mul_self`,
    `IsSingleAssociation.eq_zero_of_ne`, `IsSingleAssociation.existsUnique_eq_one`).
  - `Papers.arxiv_2201_08308.inSbsCoverage`, `Papers.arxiv_2201_08308.associatedBS`, and
    `Papers.arxiv_2201_08308.geomAssoc`: concrete 2D Euclidean coverage filter, deterministic
    nearest-SBS / MBS-fallback selector, and binary association indicator satisfying
    `isSingleAssociation_geomAssoc`, `geomAssoc_zero_eq_one_iff`,
    `dist_associatedBS_le_radius_of_ne_zero`, and `dist_associatedBS_le_of_ne_zero`.
- **Out-of-band IAB spectrum split, Nakagami/Gamma fading, SINR/SNR, and achievable link rates**:
  - `Papers.arxiv_2201_08308.accessBandwidth`,
    `Papers.arxiv_2201_08308.backhaulTotalBandwidth`, and
    `Papers.arxiv_2201_08308.sbsBackhaulBandwidth` (`accessBandwidth_add_backhaulTotalBandwidth`,
    `sum_sbsBackhaulBandwidth`).
  - `Papers.arxiv_2201_08308.hasLaw_sq_gammaMeasure_of_nakagami`,
    `Papers.arxiv_2201_08308.ae_pos_sq_of_hasLaw_nakagami`, and
    `Papers.arxiv_2201_08308.integral_sq_of_hasLaw_nakagami`: normalized Nakagami-$m$ fading
    squared envelope $|h|^2 \sim \mathrm{Gamma}(m, m)$ with unit mean and a.s. positivity.
  - `Papers.arxiv_2201_08308.refLossPrinted`, `Papers.arxiv_2201_08308.friisRefLoss`,
    `Papers.arxiv_2201_08308.pathLossExp`, `Papers.arxiv_2201_08308.euclideanPathLoss`,
    `Papers.arxiv_2201_08308.linkInterference`, `Papers.arxiv_2201_08308.accessSINR`, and
    `Papers.arxiv_2201_08308.backhaulSNR`.
  - `Papers.arxiv_2201_08308.accessTrafficLoad`,
    `Papers.arxiv_2201_08308.backhaulTrafficLoad`,
    `Papers.arxiv_2201_08308.accessRate`, and `Papers.arxiv_2201_08308.backhaulRate`.
- **Unit conversions and physical simulation parameters**:
  - `Papers.arxiv_2201_08308.dbmToWatt`, `Papers.arxiv_2201_08308.dbiToLinear`, physical
    constants `table1MbsRadius` through `table1NlosExp` (`proseFileBits`), positivity lemmas, and
    `table1_power_ordering`.

## Source correspondence

Source file: `EDPareto.tex` (arXiv:2201.08308v1):

- Section II (`\label{introduction}`), Subsections II-A & II-B (lines 64–80):
  `Papers.arxiv_2201_08308.sbsFinset`, `Papers.arxiv_2201_08308.sbsBitCapacity`,
  `Papers.arxiv_2201_08308.zipfProb`, `Papers.arxiv_2201_08308.ueRequestProb`,
  `Papers.arxiv_2201_08308.IsSingleAssociation`, `Papers.arxiv_2201_08308.inSbsCoverage`,
  `Papers.arxiv_2201_08308.associatedBS`, `Papers.arxiv_2201_08308.geomAssoc`.
- Subsection II-C (lines 82–90) & Subsection II-D (lines 92–126), including Eq. (1), Eq. (2),
  Eq. (3) (`\label{con:3}`), and Eq. (4):
  `Papers.arxiv_2201_08308.accessBandwidth`,
  `Papers.arxiv_2201_08308.backhaulTotalBandwidth`,
  `Papers.arxiv_2201_08308.sbsBackhaulBandwidth`,
  `Papers.arxiv_2201_08308.hasLaw_sq_gammaMeasure_of_nakagami`,
  `Papers.arxiv_2201_08308.ae_pos_sq_of_hasLaw_nakagami`,
  `Papers.arxiv_2201_08308.integral_sq_of_hasLaw_nakagami`,
  `Papers.arxiv_2201_08308.refLossPrinted`, `Papers.arxiv_2201_08308.friisRefLoss`,
  `Papers.arxiv_2201_08308.pathLossExp`, `Papers.arxiv_2201_08308.euclideanPathLoss`,
  `Papers.arxiv_2201_08308.linkInterference`, `Papers.arxiv_2201_08308.accessSINR`,
  `Papers.arxiv_2201_08308.backhaulSNR`, `Papers.arxiv_2201_08308.accessTrafficLoad`,
  `Papers.arxiv_2201_08308.backhaulTrafficLoad`, `Papers.arxiv_2201_08308.accessRate`,
  `Papers.arxiv_2201_08308.backhaulRate`.
- Section IV (`\label{results}`), Table I (`\label{tab:parameter}`, lines 232–274):
  `Papers.arxiv_2201_08308.dbmToWatt`, `Papers.arxiv_2201_08308.dbiToLinear`,
  `Papers.arxiv_2201_08308.table1MbsRadius`, `Papers.arxiv_2201_08308.table1SbsRadius`,
  `Papers.arxiv_2201_08308.table1FileBits`, `Papers.arxiv_2201_08308.proseFileBits`,
  `Papers.arxiv_2201_08308.table1NumFiles`, `Papers.arxiv_2201_08308.table1CarrierFreqHz`,
  `Papers.arxiv_2201_08308.table1BandwidthHz`,
  `Papers.arxiv_2201_08308.table1CachePowerPerBit`,
  `Papers.arxiv_2201_08308.table1MbsPowerWatt`,
  `Papers.arxiv_2201_08308.table1SbsPowerWatt`,
  `Papers.arxiv_2201_08308.table1AntennaGain`,
  `Papers.arxiv_2201_08308.table1NoisePsdWattPerHz`,
  `Papers.arxiv_2201_08308.table1LosExp`, `Papers.arxiv_2201_08308.table1NlosExp`,
  `Papers.arxiv_2201_08308.table1_power_ordering`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2201_08308

/-! ### 1. SBS Index Set and Caching Storage Capacity -/

section SbsIndexAndStorage

/-- Finite set of the $B$ small cell base stations inside `Fin (B + 1)`, obtained by removing the
center macro base station `0`. -/
def sbsFinset (B : ℕ) : Finset (Fin (B + 1)) :=
  Finset.univ.erase 0

/-- Unfolding formula for `sbsFinset`. -/
theorem sbsFinset_def (B : ℕ) : sbsFinset B = Finset.univ.erase 0 :=
  rfl

/-- A base station index in `Fin (B + 1)` belongs to `sbsFinset B` if and only if it is nonzero. -/
@[simp, grind =]
theorem mem_sbsFinset_iff {B : ℕ} {j : Fin (B + 1)} :
    j ∈ sbsFinset B ↔ j ≠ 0 := by
  simp [sbsFinset]

/-- The macro base station `0` does not belong to `sbsFinset B`. -/
theorem notMem_sbsFinset_zero (B : ℕ) : (0 : Fin (B + 1)) ∉ sbsFinset B := by
  simp

/-- There are exactly $B$ small cell base stations in `sbsFinset B`. -/
@[simp]
theorem card_sbsFinset (B : ℕ) : (sbsFinset B).card = B := by
  simp [sbsFinset]

/-- When $B = 0$, the set of small cell base stations is empty. -/
@[simp]
theorem sbsFinset_zero : sbsFinset 0 = ∅ := by
  ext j
  fin_cases j
  simp

/-- The set `sbsFinset B` is nonempty if and only if $0 < B$. -/
theorem sbsFinset_nonempty_iff {B : ℕ} : (sbsFinset B).Nonempty ↔ 0 < B := by
  rw [← Finset.card_pos, card_sbsFinset]

/-- Total bit storage capacity $N \cdot Q$ of an SBS capable of caching up to $N$ files of size
$Q$ bits each. -/
def sbsBitCapacity (N : ℕ) (Q : ℝ) : ℝ :=
  (N : ℝ) * Q

/-- Unfolding formula for `sbsBitCapacity`. -/
theorem sbsBitCapacity_def (N : ℕ) : sbsBitCapacity N = fun Q ↦ (N : ℝ) * Q :=
  rfl

/-- Evaluation formula for `sbsBitCapacity`. -/
@[simp, grind =]
theorem sbsBitCapacity_apply (N : ℕ) (Q : ℝ) : sbsBitCapacity N Q = (N : ℝ) * Q :=
  rfl

/-- For strictly positive file size $Q > 0$, a weighted bit sum $\sum_m x_m Q$ is at most the SBS
bit capacity $N \cdot Q$ if and only if the file-count sum $\sum_m x_m$ is at most $N$. -/
theorem sum_mul_le_sbsBitCapacity_iff {K N : ℕ} {Q : ℝ} (hQ : 0 < Q) (x : Fin K → ℝ) :
    (∑ m, x m * Q ≤ sbsBitCapacity N Q) ↔ ∑ m, x m ≤ (N : ℝ) := by
  rw [← Finset.sum_mul, sbsBitCapacity_apply, mul_le_mul_iff_left₀ hQ]

end SbsIndexAndStorage

/-! ### 2. Zipf Popularity Distribution -/

section ZipfPopularity

/-- Finite Zipf file popularity probability $p_m = (m + 1)^{-r} / \sum_{k=1}^K k^{-r}$ for 0-based
file index `m : Fin K` (1-based popularity rank $m + 1$) and skewness $r \in \mathbb{R}$. -/
noncomputable def zipfProb (K : ℕ) (r : ℝ) (m : Fin K) : ℝ :=
  ((m.val + 1 : ℕ) : ℝ) ^ (-r) / TauCeti.Probability.finiteZipfNormalizer K r

/-- Unfolding formula for `zipfProb`. -/
theorem zipfProb_def (K : ℕ) (r : ℝ) :
    zipfProb K r = fun m : Fin K ↦
      ((m.val + 1 : ℕ) : ℝ) ^ (-r) / TauCeti.Probability.finiteZipfNormalizer K r :=
  rfl

/-- Pointwise evaluation formula for `zipfProb`. -/
@[grind =]
theorem zipfProb_apply (K : ℕ) (r : ℝ) (m : Fin K) :
    zipfProb K r m =
      ((m.val + 1 : ℕ) : ℝ) ^ (-r) / TauCeti.Probability.finiteZipfNormalizer K r :=
  rfl

/-- The Zipf probability of `m : Fin K` agrees with the real singleton mass of
`TauCeti.Probability.finiteZipfMeasure K r` at the 1-based rank `m.val + 1`. -/
theorem zipfProb_eq_finiteZipfMeasure_real (K : ℕ) (r : ℝ) (m : Fin K) :
    zipfProb K r m = (TauCeti.Probability.finiteZipfMeasure K r).real {m.val + 1} := by
  have hm : m.val + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [TauCeti.Probability.finiteZipfMeasure_real_singleton, ite_eq_left hm, zipfProb_apply]

/-- Every file in `Fin K` has strictly positive Zipf request probability at every real skewness
exponent $r$. -/
theorem zipfProb_pos {K : ℕ} (r : ℝ) (m : Fin K) : 0 < zipfProb K r m := by
  rw [zipfProb_apply]
  have hK : 0 < K := Nat.zero_lt_of_lt m.isLt
  have hm : 0 < ((m.val + 1 : ℕ) : ℝ) := by positivity
  exact div_pos (Real.rpow_pos_of_pos hm (-r))
    (TauCeti.Probability.finiteZipfNormalizer_pos hK r)

/-- Every file in `Fin K` has nonnegative Zipf request probability. -/
theorem zipfProb_nonneg {K : ℕ} (r : ℝ) (m : Fin K) : 0 ≤ zipfProb K r m :=
  (zipfProb_pos r m).le

/-- On a nonempty catalog `Fin K` (`[NeZero K]`), the Zipf file probabilities sum to $1$. -/
@[simp]
theorem sum_zipfProb {K : ℕ} [NeZero K] (r : ℝ) : ∑ m : Fin K, zipfProb K r m = 1 := by
  simp_rw [zipfProb_apply, ← Finset.sum_div]
  have hsum : (∑ m : Fin K, ((m.val + 1 : ℕ) : ℝ) ^ (-r)) =
      TauCeti.Probability.finiteZipfNormalizer K r := by
    rw [TauCeti.Probability.finiteZipfNormalizer_def]
    refine Finset.sum_bij (fun (m : Fin K) _ ↦ m.val + 1) ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ h
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _
      rfl
  rw [hsum, div_self (TauCeti.Probability.finiteZipfNormalizer_pos (NeZero.pos K) r).ne']

/-- On a nonempty catalog `Fin K`, `zipfProb K r` forms a valid finite probability distribution. -/
theorem isProbDist_zipfProb {K : ℕ} [NeZero K] (r : ℝ) :
    ProbabilityTheory.IsProbDist (zipfProb K r) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨zipfProb_nonneg r, sum_zipfProb r⟩

/-- At zero skewness $r = 0$, the Zipf distribution reduces to the uniform probability $1 / K$. -/
theorem zipfProb_zero_skewness {K : ℕ} (m : Fin K) : zipfProb K 0 m = 1 / (K : ℝ) := by
  rw [zipfProb_apply, neg_zero, Real.rpow_zero,
    TauCeti.Probability.finiteZipfNormalizer_zero_right]

/-- For strictly positive skewness $r > 0$, `zipfProb K r` is strictly decreasing with respect to
file rank index. -/
theorem strictAnti_zipfProb {K : ℕ} {r : ℝ} (hr : 0 < r) : StrictAnti (zipfProb K r) := by
  intro m₁ m₂ hm
  rw [zipfProb_apply, zipfProb_apply]
  have hK : 0 < K := Nat.zero_lt_of_lt m₁.isLt
  have h1 : 0 < ((m₁.val + 1 : ℕ) : ℝ) := by positivity
  have h12 : ((m₁.val + 1 : ℕ) : ℝ) < ((m₂.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right hm 1
  exact div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_neg h1 h12 (neg_lt_zero.mpr hr))
    (TauCeti.Probability.finiteZipfNormalizer_pos hK r)

/-- For nonnegative skewness $r \ge 0$, `zipfProb K r` is nonincreasing with respect to file rank
index. -/
theorem antitone_zipfProb {K : ℕ} {r : ℝ} (hr : 0 ≤ r) : Antitone (zipfProb K r) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · intro m₁ m₂ _
    rw [zipfProb_zero_skewness, zipfProb_zero_skewness]
  · exact (strictAnti_zipfProb hrpos).antitone

/-- Homogeneous per-user file request probability $p_{mi} = p_m$ for file `m : Fin K` and user
`i : Fin U`. -/
noncomputable def ueRequestProb (K U : ℕ) (r : ℝ) (m : Fin K) (_ : Fin U) : ℝ :=
  zipfProb K r m

/-- Unfolding formula for `ueRequestProb`. -/
theorem ueRequestProb_def (K U : ℕ) (r : ℝ) (m : Fin K) :
    ueRequestProb K U r m = fun _ ↦ zipfProb K r m :=
  rfl

/-- Evaluation formula for `ueRequestProb`, expressing user homogeneity $p_{mi} = p_m$. -/
@[simp, grind =]
theorem ueRequestProb_apply (K U : ℕ) (r : ℝ) (m : Fin K) (i : Fin U) :
    ueRequestProb K U r m i = zipfProb K r m :=
  rfl

end ZipfPopularity

/-! ### 3. Single-BS Association and 2D Euclidean Nearest-SBS / MBS Coverage Rule -/

section AssociationAndGeometry

/-- Predicate stating that an association matrix
$a : \mathrm{Fin}\,U \to \mathrm{Fin}\,(B + 1) \to \mathbb{R}$ has binary $\{0, 1\}$ entries and
associates every user with exactly one base station. -/
def IsSingleAssociation {B U : ℕ} (a : Fin U → Fin (B + 1) → ℝ) : Prop :=
  (∀ i j, a i j = 0 ∨ a i j = 1) ∧ ∀ i, ∑ j : Fin (B + 1), a i j = 1

/-- Unfolding formula for `IsSingleAssociation`. -/
theorem isSingleAssociation_def {B U : ℕ} (a : Fin U → Fin (B + 1) → ℝ) :
    IsSingleAssociation a =
      ((∀ i j, a i j = 0 ∨ a i j = 1) ∧ ∀ i, ∑ j : Fin (B + 1), a i j = 1) :=
  rfl

/-- Characterization of `IsSingleAssociation`. -/
@[simp, grind =]
theorem isSingleAssociation_iff {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ} :
    IsSingleAssociation a ↔
      (∀ i j, a i j = 0 ∨ a i j = 1) ∧ ∀ i, ∑ j : Fin (B + 1), a i j = 1 :=
  Iff.rfl

/-- Every entry of a single-BS association matrix is nonnegative. -/
theorem IsSingleAssociation.nonneg {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (i : Fin U) (j : Fin (B + 1)) : 0 ≤ a i j := by
  rcases ha.1 i j with h | h <;> simp [h]

/-- Every entry of a single-BS association matrix is at most $1$. -/
theorem IsSingleAssociation.le_one {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (i : Fin U) (j : Fin (B + 1)) : a i j ≤ 1 := by
  rcases ha.1 i j with h | h <;> simp [h]

/-- Binary entries of a single-BS association matrix are idempotent:
$a_{ij} \cdot a_{ij} = a_{ij}$. -/
theorem IsSingleAssociation.mul_self {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (i : Fin U) (j : Fin (B + 1)) : a i j * a i j = a i j := by
  rcases ha.1 i j with h | h <;> simp [h]

/-- If user $i$ is associated with base station $j$ ($a_{ij} = 1$), then $a_{ij'} = 0$ for every
other base station $j' \ne j$. -/
theorem IsSingleAssociation.eq_zero_of_ne {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) {i : Fin U} {j j' : Fin (B + 1)}
    (hij : a i j = 1) (hne : j' ≠ j) : a i j' = 0 := by
  have hsum := ha.2 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hij] at hsum
  have herase : ∑ k ∈ Finset.univ.erase j, a i k = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ha.nonneg i k).mp herase j'
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)

/-- Every user $i$ is associated with a unique base station $j$ satisfying $a_{ij} = 1$. -/
theorem IsSingleAssociation.existsUnique_eq_one {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (i : Fin U) : ∃! j : Fin (B + 1), a i j = 1 := by
  have hex : ∃ j : Fin (B + 1), a i j = 1 := by
    by_contra! hne1
    have h0 : ∀ j : Fin (B + 1), a i j = 0 := fun j ↦
      (ha.1 i j).resolve_right (hne1 j)
    have hsum := ha.2 i
    simp [h0] at hsum
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  have hzero := ha.eq_zero_of_ne hj hne
  linarith

/-- Finite set of small cell base stations ($j \ne 0$) within Euclidean coverage radius $R_S$ of
user $i$ in $\mathbb{R}^2$. -/
noncomputable def inSbsCoverage {B U : ℕ} (R_S : ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) : Finset (Fin (B + 1)) := by
  classical
  exact (sbsFinset B).filter (fun j ↦ dist (uePos i) (bsPos j) ≤ R_S)

/-- Base station $j$ belongs to `inSbsCoverage R_S bsPos uePos i` if and only if $j$ is an SBS
($j \ne 0$) and $\mathrm{dist}(\mathrm{uePos}\,i, \mathrm{bsPos}\,j) \le R_S$. -/
@[simp, grind =]
theorem mem_inSbsCoverage_iff {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} {j : Fin (B + 1)} :
    j ∈ inSbsCoverage R_S bsPos uePos i ↔ j ≠ 0 ∧ dist (uePos i) (bsPos j) ≤ R_S := by
  classical
  simp [inSbsCoverage]

/-- Deterministic nearest-SBS / MBS-fallback selector on $\mathbb{R}^2$: if at least one SBS lies
within coverage radius $R_S$ of user $i$, picks the minimum-index SBS attaining the minimum
Euclidean distance to user $i$ among covered SBSs; otherwise returns the center MBS `0`. -/
noncomputable def associatedBS {B U : ℕ} (R_S : ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) : Fin (B + 1) := by
  classical
  exact if h : (inSbsCoverage R_S bsPos uePos i).Nonempty then
    let dMin := (inSbsCoverage R_S bsPos uePos i).inf' h (fun j ↦ dist (uePos i) (bsPos j))
    ((inSbsCoverage R_S bsPos uePos i).filter (fun j ↦ dist (uePos i) (bsPos j) ≤ dMin)).min'
      (by
        obtain ⟨j, hj, hjeq⟩ :=
          (inSbsCoverage R_S bsPos uePos i).exists_mem_eq_inf' h
            (fun j ↦ dist (uePos i) (bsPos j))
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm.le⟩⟩)
  else
    0

private theorem associatedBS_mem_and_le_inf {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U}
    (h : (inSbsCoverage R_S bsPos uePos i).Nonempty) :
    associatedBS R_S bsPos uePos i ∈ inSbsCoverage R_S bsPos uePos i ∧
      dist (uePos i) (bsPos (associatedBS R_S bsPos uePos i)) ≤
        (inSbsCoverage R_S bsPos uePos i).inf' h (fun j ↦ dist (uePos i) (bsPos j)) := by
  classical
  have hmem :
      associatedBS R_S bsPos uePos i ∈
        (inSbsCoverage R_S bsPos uePos i).filter
          (fun j ↦ dist (uePos i) (bsPos j) ≤
            (inSbsCoverage R_S bsPos uePos i).inf' h (fun k ↦ dist (uePos i) (bsPos k))) := by
    rw [associatedBS, dite_eq_left h]
    exact Finset.min'_mem _ _
  exact Finset.mem_filter.mp hmem

/-- Geometric binary association indicator $a_{ij} \in \{0, 1\}$ induced by `associatedBS` on
$\mathbb{R}^2$. -/
noncomputable def geomAssoc {B U : ℕ} (R_S : ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) (j : Fin (B + 1)) : ℝ :=
  if j = associatedBS R_S bsPos uePos i then 1 else 0

/-- Unfolding formula for `geomAssoc`. -/
theorem geomAssoc_def {B U : ℕ} (R_S : ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) :
    geomAssoc R_S bsPos uePos =
      fun i j ↦ if j = associatedBS R_S bsPos uePos i then 1 else 0 :=
  rfl

/-- Pointwise evaluation formula for `geomAssoc`. -/
@[simp, grind =]
theorem geomAssoc_apply {B U : ℕ} (R_S : ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) (j : Fin (B + 1)) :
    geomAssoc R_S bsPos uePos i j = if j = associatedBS R_S bsPos uePos i then 1 else 0 :=
  rfl

/-- The geometric association matrix `geomAssoc R_S bsPos uePos` satisfies `IsSingleAssociation`. -/
theorem isSingleAssociation_geomAssoc {B U : ℕ} (R_S : ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) :
    IsSingleAssociation (geomAssoc R_S bsPos uePos) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [geomAssoc_apply]
    split_ifs <;> simp
  · simp [geomAssoc_apply]

/-- User $i$ is assigned to the center MBS `0` under `associatedBS` if and only if user $i$ lies
strictly outside the coverage radius $R_S$ of every SBS $j \ne 0$. -/
theorem associatedBS_eq_zero_iff {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} :
    associatedBS R_S bsPos uePos i = 0 ↔
      ∀ j ≠ 0, R_S < dist (uePos i) (bsPos j) := by
  classical
  constructor
  · intro h0 j hj
    by_contra! hle
    have hmem : j ∈ inSbsCoverage R_S bsPos uePos i := mem_inSbsCoverage_iff.mpr ⟨hj, hle⟩
    have hcov := (associatedBS_mem_and_le_inf ⟨j, hmem⟩).1
    exact (mem_inSbsCoverage_iff.mp hcov).1 h0
  · intro hout
    have hnot : ¬ (inSbsCoverage R_S bsPos uePos i).Nonempty := by
      rintro ⟨j, hj⟩
      obtain ⟨hjne, hjle⟩ := mem_inSbsCoverage_iff.mp hj
      exact (hout j hjne).not_ge hjle
    rw [associatedBS, dite_eq_right hnot]

/-- Under `geomAssoc`, user $i$ connects to the center MBS (`geomAssoc R_S bsPos uePos i 0 = 1`)
if and only if every SBS $j \ne 0$ is at distance strictly greater than $R_S$. -/
theorem geomAssoc_zero_eq_one_iff {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} :
    geomAssoc R_S bsPos uePos i 0 = 1 ↔
      ∀ j ≠ 0, R_S < dist (uePos i) (bsPos j) := by
  rw [← associatedBS_eq_zero_iff, geomAssoc_apply]
  split_ifs with h0
  · simp [h0.symm]
  · simp [Ne.symm h0]

/-- Whenever `associatedBS` selects an SBS ($j \ne 0$), that SBS lies within coverage radius $R_S$
of user $i$. -/
theorem dist_associatedBS_le_radius_of_ne_zero {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U}
    (h : associatedBS R_S bsPos uePos i ≠ 0) :
    dist (uePos i) (bsPos (associatedBS R_S bsPos uePos i)) ≤ R_S := by
  have hne : (inSbsCoverage R_S bsPos uePos i).Nonempty := by
    by_contra hnot
    apply h
    classical
    rw [associatedBS, dite_eq_right hnot]
  exact (mem_inSbsCoverage_iff.mp (associatedBS_mem_and_le_inf hne).1).2

/-- Whenever `associatedBS` selects an SBS ($\ne 0$), it minimizes the Euclidean distance to user
$i$ among all SBSs $j' \ne 0$. -/
theorem dist_associatedBS_le_of_ne_zero {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U}
    (h : associatedBS R_S bsPos uePos i ≠ 0) {j' : Fin (B + 1)} (hj' : j' ≠ 0) :
    dist (uePos i) (bsPos (associatedBS R_S bsPos uePos i)) ≤
      dist (uePos i) (bsPos j') := by
  classical
  have hne : (inSbsCoverage R_S bsPos uePos i).Nonempty := by
    by_contra hnot
    apply h
    rw [associatedBS, dite_eq_right hnot]
  by_cases hj'cov : dist (uePos i) (bsPos j') ≤ R_S
  · have hj'mem : j' ∈ inSbsCoverage R_S bsPos uePos i :=
      mem_inSbsCoverage_iff.mpr ⟨hj', hj'cov⟩
    exact (associatedBS_mem_and_le_inf hne).2.trans
      (Finset.inf'_le (fun k ↦ dist (uePos i) (bsPos k)) hj'mem)
  · exact (dist_associatedBS_le_radius_of_ne_zero h).trans (lt_of_not_ge hj'cov).le

/-- If `geomAssoc R_S bsPos uePos i j = 1` for an SBS $j \ne 0$, then user $i$ lies within radius
$R_S$ of SBS $j$. -/
theorem dist_le_radius_of_geomAssoc_eq_one {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} {j : Fin (B + 1)}
    (ha : geomAssoc R_S bsPos uePos i j = 1) (hj : j ≠ 0) :
    dist (uePos i) (bsPos j) ≤ R_S := by
  rw [geomAssoc_apply] at ha
  split_ifs at ha with hjeq
  · subst hjeq
    exact dist_associatedBS_le_radius_of_ne_zero hj
  · norm_num at ha

/-- If `geomAssoc R_S bsPos uePos i j = 1` for an SBS $j \ne 0$, then SBS $j$ is at least as close
to user $i$ as every SBS $j' \ne 0$. -/
theorem dist_le_of_geomAssoc_eq_one {B U : ℕ} {R_S : ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} {j j' : Fin (B + 1)}
    (ha : geomAssoc R_S bsPos uePos i j = 1) (hj : j ≠ 0) (hj' : j' ≠ 0) :
    dist (uePos i) (bsPos j) ≤ dist (uePos i) (bsPos j') := by
  rw [geomAssoc_apply] at ha
  split_ifs at ha with hjeq
  · subst hjeq
    exact dist_associatedBS_le_of_ne_zero hj hj'
  · norm_num at ha

end AssociationAndGeometry

/-! ### 4. Spectrum Split, Nakagami/Gamma Fading, SINR/SNR, Traffic Loads, and Link Rates -/

section SpectrumAndFading

/-- Access bandwidth $\eta W$ shared across all base stations via frequency reuse. -/
def accessBandwidth (η W : ℝ) : ℝ :=
  η * W

/-- Unfolding formula for `accessBandwidth`. -/
theorem accessBandwidth_def (η : ℝ) : accessBandwidth η = fun W ↦ η * W :=
  rfl

/-- Evaluation formula for `accessBandwidth`. -/
@[grind =]
theorem accessBandwidth_apply (η W : ℝ) : accessBandwidth η W = η * W :=
  rfl

/-- Total backhaul bandwidth $(1 - \eta) W$ reserved for wireless MBS-to-SBS backhaul links. -/
def backhaulTotalBandwidth (η W : ℝ) : ℝ :=
  (1 - η) * W

/-- Unfolding formula for `backhaulTotalBandwidth`. -/
theorem backhaulTotalBandwidth_def (η : ℝ) : backhaulTotalBandwidth η = fun W ↦ (1 - η) * W :=
  rfl

/-- Evaluation formula for `backhaulTotalBandwidth`. -/
@[grind =]
theorem backhaulTotalBandwidth_apply (η W : ℝ) : backhaulTotalBandwidth η W = (1 - η) * W :=
  rfl

/-- Orthogonal per-SBS wireless backhaul bandwidth $(1 - \eta) W / B$. -/
noncomputable def sbsBackhaulBandwidth (B : ℕ) (η W : ℝ) : ℝ :=
  (1 - η) * W / (B : ℝ)

/-- Unfolding formula for `sbsBackhaulBandwidth`. -/
theorem sbsBackhaulBandwidth_def (B : ℕ) (η : ℝ) :
    sbsBackhaulBandwidth B η = fun W ↦ (1 - η) * W / (B : ℝ) :=
  rfl

/-- Evaluation formula for `sbsBackhaulBandwidth`. -/
@[simp, grind =]
theorem sbsBackhaulBandwidth_apply (B : ℕ) (η W : ℝ) :
    sbsBackhaulBandwidth B η W = (1 - η) * W / (B : ℝ) :=
  rfl

/-- The access bandwidth and total backhaul bandwidth partition the full system bandwidth $W$. -/
@[simp]
theorem accessBandwidth_add_backhaulTotalBandwidth (η W : ℝ) :
    accessBandwidth η W + backhaulTotalBandwidth η W = W := by
  rw [accessBandwidth_apply, backhaulTotalBandwidth_apply]
  ring

/-- Summing the orthogonal per-SBS backhaul bandwidths over the $B > 0$ small cells recovers
`backhaulTotalBandwidth η W`. -/
theorem sum_sbsBackhaulBandwidth {B : ℕ} (hB : 0 < B) (η W : ℝ) :
    ∑ _j ∈ sbsFinset B, sbsBackhaulBandwidth B η W = backhaulTotalBandwidth η W := by
  rw [Finset.sum_const, card_sbsFinset, sbsBackhaulBandwidth_apply, backhaulTotalBandwidth_apply,
    nsmul_eq_mul]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp [hBne]

/-- If the fading envelope $|h(\omega)|$ follows a normalized Nakagami-$m$ law
`nakagamiMeasure m 1` with $m > 0$, then the squared fading power gain $|h(\omega)|^2$ follows the
normalized Gamma law `gammaMeasure m m`. -/
theorem hasLaw_sq_gammaMeasure_of_nakagami {α : Type*} [MeasurableSpace α] {P : Measure α}
    {m : ℝ} (hm : 0 < m) {h : α → ℝ}
    (hh : HasLaw (fun ω ↦ |h ω|) (TauCeti.Probability.nakagamiMeasure m 1) P) :
    HasLaw (fun ω ↦ |h ω| ^ 2) (gammaMeasure m m) P := by
  simpa only [div_one] using
    TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm zero_lt_one hh

/-- Under a normalized Nakagami-$m$ fading law (`0 < m`), the squared fading power gain
$|h(\omega)|^2$ is almost surely strictly positive. -/
theorem ae_pos_sq_of_hasLaw_nakagami {α : Type*} [MeasurableSpace α] {P : Measure α}
    {m : ℝ} (hm : 0 < m) {h : α → ℝ}
    (hh : HasLaw (fun ω ↦ |h ω|) (TauCeti.Probability.nakagamiMeasure m 1) P) :
    ∀ᵐ ω ∂P, 0 < |h ω| ^ 2 := by
  have hγ := hasLaw_sq_gammaMeasure_of_nakagami hm hh
  have hae : ∀ᵐ x ∂P.map (fun ω ↦ |h ω| ^ 2), 0 < x := by
    rw [hγ.map_eq]
    exact TauCeti.Probability.ae_pos_gammaMeasure m m
  exact ae_of_ae_map hγ.aemeasurable hae

/-- Under a normalized Nakagami-$m$ fading law (`0 < m`), the squared fading power gain
$|h(\omega)|^2$ has unit mean: $\int |h(\omega)|^2\,\mathrm{d}P = 1$. -/
theorem integral_sq_of_hasLaw_nakagami {α : Type*} [MeasurableSpace α] {P : Measure α}
    {m : ℝ} (hm : 0 < m) {h : α → ℝ}
    (hh : HasLaw (fun ω ↦ |h ω|) (TauCeti.Probability.nakagamiMeasure m 1) P) :
    ∫ ω, |h ω| ^ 2 ∂P = 1 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ |h ω|) ω ∂P = 1
  rw [hh.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_nakagamiMeasure hm zero_lt_one]

end SpectrumAndFading

section PathLossAndSINR

/-- Literal 1-meter reference propagation factor $\beta = c / (4\pi f_c)^2$ as printed in the
source text for speed of light $c$ and carrier frequency $f_c$. -/
noncomputable def refLossPrinted (c fc : ℝ) : ℝ :=
  c / (4 * Real.pi * fc) ^ 2

/-- Unfolding formula for `refLossPrinted`. -/
theorem refLossPrinted_def (c : ℝ) :
    refLossPrinted c = fun fc ↦ c / (4 * Real.pi * fc) ^ 2 :=
  rfl

/-- Evaluation formula for `refLossPrinted`. -/
@[simp, grind =]
theorem refLossPrinted_apply (c fc : ℝ) :
    refLossPrinted c fc = c / (4 * Real.pi * fc) ^ 2 :=
  rfl

/-- Strict positivity of `refLossPrinted c fc` for $c > 0$ and $f_c > 0$. -/
theorem refLossPrinted_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < refLossPrinted c fc := by
  rw [refLossPrinted_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Standard Friis 1-meter free-space reference propagation factor $(c / (4\pi f_c))^2$. -/
noncomputable def friisRefLoss (c fc : ℝ) : ℝ :=
  (c / (4 * Real.pi * fc)) ^ 2

/-- Unfolding formula for `friisRefLoss`. -/
theorem friisRefLoss_def (c : ℝ) :
    friisRefLoss c = fun fc ↦ (c / (4 * Real.pi * fc)) ^ 2 :=
  rfl

/-- Evaluation formula for `friisRefLoss`. -/
@[simp, grind =]
theorem friisRefLoss_apply (c fc : ℝ) :
    friisRefLoss c fc = (c / (4 * Real.pi * fc)) ^ 2 :=
  rfl

/-- Strict positivity of `friisRefLoss c fc` for $c > 0$ and $f_c > 0$. -/
theorem friisRefLoss_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < friisRefLoss c fc := by
  rw [friisRefLoss_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Line-of-sight / non-line-of-sight path-loss exponent selector returning $\delta^l$ when
`isLOS = true` and $\delta^n$ when `isLOS = false`. -/
def pathLossExp (isLOS : Bool) (δL δN : ℝ) : ℝ :=
  if isLOS then δL else δN

/-- Unfolding formula for `pathLossExp`. -/
theorem pathLossExp_def (isLOS : Bool) (δL δN : ℝ) :
    pathLossExp isLOS δL δN = if isLOS then δL else δN :=
  rfl

/-- On a line-of-sight link (`isLOS = true`), `pathLossExp` evaluates to $\delta^l$. -/
@[simp, grind =]
theorem pathLossExp_true (δL δN : ℝ) : pathLossExp true δL δN = δL :=
  rfl

/-- On a non-line-of-sight link (`isLOS = false`), `pathLossExp` evaluates to $\delta^n$. -/
@[simp, grind =]
theorem pathLossExp_false (δL δN : ℝ) : pathLossExp false δL δN = δN :=
  rfl

/-- Euclidean distance-dependent path-loss factor $\|u - v\|^{-\delta}$ on $\mathbb{R}^2$. -/
noncomputable def euclideanPathLoss (u v : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : ℝ :=
  dist u v ^ (-δ)

/-- Unfolding formula for `euclideanPathLoss`. -/
theorem euclideanPathLoss_def (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPathLoss u v = fun δ ↦ dist u v ^ (-δ) :=
  rfl

/-- Evaluation formula for `euclideanPathLoss`. -/
@[simp, grind =]
theorem euclideanPathLoss_apply (u v : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    euclideanPathLoss u v δ = dist u v ^ (-δ) :=
  rfl

/-- For distinct endpoints $u \ne v$ in $\mathbb{R}^2$, `euclideanPathLoss u v δ` is strictly
positive for every real exponent $\delta$. -/
theorem euclideanPathLoss_pos {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) (δ : ℝ) :
    0 < euclideanPathLoss u v δ := by
  rw [euclideanPathLoss_apply]
  exact Real.rpow_pos_of_pos (dist_pos.mpr huv) (-δ)

/-- For a positive path-loss exponent $\delta > 0$, `euclideanPathLoss` is strictly decreasing in
positive Euclidean distance. -/
theorem euclideanPathLoss_lt_of_dist_lt {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : 0 < δ) (hd₁ : 0 < dist u₁ v₁) (hd : dist u₁ v₁ < dist u₂ v₂) :
    euclideanPathLoss u₂ v₂ δ < euclideanPathLoss u₁ v₁ δ := by
  rw [euclideanPathLoss_apply, euclideanPathLoss_apply]
  exact Real.rpow_lt_rpow_of_neg hd₁ hd (neg_lt_zero.mpr hδ)

/-- Downlink interference $I_{ij'} = P_{j'} G^a |h_{ij'}|^2 \beta \|d_{ij'}\|^{-\delta_{ij'}}$
received by user $i$ from interfering base station $j'$. -/
noncomputable def linkInterference {B U : ℕ} (P_t : Fin (B + 1) → ℝ) (G_a β : ℝ)
    (fadingSq : Fin U → Fin (B + 1) → ℝ) (δ : Fin U → Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) (j' : Fin (B + 1)) : ℝ :=
  P_t j' * G_a * fadingSq i j' * β * dist (uePos i) (bsPos j') ^ (-δ i j')

/-- Unfolding formula for `linkInterference`. -/
theorem linkInterference_def {B U : ℕ} (P_t : Fin (B + 1) → ℝ) (G_a β : ℝ)
    (fadingSq : Fin U → Fin (B + 1) → ℝ) (δ : Fin U → Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) :
    linkInterference P_t G_a β fadingSq δ bsPos uePos =
      fun i j' ↦ P_t j' * G_a * fadingSq i j' * β * dist (uePos i) (bsPos j') ^ (-δ i j') :=
  rfl

/-- Pointwise evaluation formula for `linkInterference`. -/
@[simp, grind =]
theorem linkInterference_apply {B U : ℕ} (P_t : Fin (B + 1) → ℝ) (G_a β : ℝ)
    (fadingSq : Fin U → Fin (B + 1) → ℝ) (δ : Fin U → Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) (j' : Fin (B + 1)) :
    linkInterference P_t G_a β fadingSq δ bsPos uePos i j' =
      P_t j' * G_a * fadingSq i j' * β * dist (uePos i) (bsPos j') ^ (-δ i j') :=
  rfl

/-- Nonnegativity of `linkInterference` under nonnegative transmit power, antenna gain, fading
power gain, and reference loss factor. -/
theorem linkInterference_nonneg {B U : ℕ} {P_t : Fin (B + 1) → ℝ} {G_a β : ℝ}
    {fadingSq δ : Fin U → Fin (B + 1) → ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} {j' : Fin (B + 1)}
    (hP : 0 ≤ P_t j') (hGa : 0 ≤ G_a) (hf : 0 ≤ fadingSq i j') (hβ : 0 ≤ β) :
    0 ≤ linkInterference P_t G_a β fadingSq δ bsPos uePos i j' := by
  rw [linkInterference_apply]
  have hd : 0 ≤ dist (uePos i) (bsPos j') ^ (-δ i j') := Real.rpow_nonneg dist_nonneg _
  positivity

/-- Access-link Signal-to-Interference-plus-Noise Ratio $\mathrm{SINR}_{ij}$ between base station
$j$ and user $i$ under full-reuse co-channel interference from all other base stations
$j' \ne j$. -/
noncomputable def accessSINR {B U : ℕ} (P_t : Fin (B + 1) → ℝ) (G_a β N_0 W : ℝ)
    (fadingSq : Fin U → Fin (B + 1) → ℝ) (δ : Fin U → Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) (j : Fin (B + 1)) : ℝ :=
  (P_t j * fadingSq i j * G_a * β * dist (uePos i) (bsPos j) ^ (-δ i j)) /
    (N_0 * W + ∑ j' ∈ Finset.univ.erase j,
      linkInterference P_t G_a β fadingSq δ bsPos uePos i j')

/-- Unfolding formula for `accessSINR`. -/
theorem accessSINR_def {B U : ℕ} (P_t : Fin (B + 1) → ℝ) (G_a β N_0 W : ℝ)
    (fadingSq : Fin U → Fin (B + 1) → ℝ) (δ : Fin U → Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) :
    accessSINR P_t G_a β N_0 W fadingSq δ bsPos uePos =
      fun i j ↦
        (P_t j * fadingSq i j * G_a * β * dist (uePos i) (bsPos j) ^ (-δ i j)) /
          (N_0 * W + ∑ j' ∈ Finset.univ.erase j,
            linkInterference P_t G_a β fadingSq δ bsPos uePos i j') :=
  rfl

/-- Pointwise evaluation formula for `accessSINR`. -/
@[simp, grind =]
theorem accessSINR_apply {B U : ℕ} (P_t : Fin (B + 1) → ℝ) (G_a β N_0 W : ℝ)
    (fadingSq : Fin U → Fin (B + 1) → ℝ) (δ : Fin U → Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2))
    (uePos : Fin U → EuclideanSpace ℝ (Fin 2)) (i : Fin U) (j : Fin (B + 1)) :
    accessSINR P_t G_a β N_0 W fadingSq δ bsPos uePos i j =
      (P_t j * fadingSq i j * G_a * β * dist (uePos i) (bsPos j) ^ (-δ i j)) /
        (N_0 * W + ∑ j' ∈ Finset.univ.erase j,
          linkInterference P_t G_a β fadingSq δ bsPos uePos i j') :=
  rfl

/-- Strict positivity of `accessSINR` when the serving link has positive transmit power, positive
fading power gain, distinct user and base-station positions, positive antenna gain, reference loss,
noise spectral density, and bandwidth, and nonnegative interferer powers and fadings. -/
theorem accessSINR_pos {B U : ℕ} {P_t : Fin (B + 1) → ℝ} {G_a β N_0 W : ℝ}
    {fadingSq δ : Fin U → Fin (B + 1) → ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} {j : Fin (B + 1)}
    (hPj : 0 < P_t j) (hP : ∀ j', 0 ≤ P_t j') (hfj : 0 < fadingSq i j)
    (hf : ∀ j', 0 ≤ fadingSq i j') (hGa : 0 < G_a) (hβ : 0 < β)
    (hN0 : 0 < N_0) (hW : 0 < W) (hd : uePos i ≠ bsPos j) :
    0 < accessSINR P_t G_a β N_0 W fadingSq δ bsPos uePos i j := by
  rw [accessSINR_apply]
  have hdpos : 0 < dist (uePos i) (bsPos j) ^ (-δ i j) :=
    Real.rpow_pos_of_pos (dist_pos.mpr hd) (-δ i j)
  have hsum : 0 ≤ ∑ j' ∈ Finset.univ.erase j,
      linkInterference P_t G_a β fadingSq δ bsPos uePos i j' :=
    Finset.sum_nonneg fun j' _ ↦ linkInterference_nonneg (hP j') hGa.le (hf j') hβ.le
  exact div_pos (by positivity) (by positivity)

/-- Nonnegativity of `accessSINR` under nonnegative channel, power, and noise parameters. -/
theorem accessSINR_nonneg {B U : ℕ} {P_t : Fin (B + 1) → ℝ} {G_a β N_0 W : ℝ}
    {fadingSq δ : Fin U → Fin (B + 1) → ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)}
    {uePos : Fin U → EuclideanSpace ℝ (Fin 2)} {i : Fin U} {j : Fin (B + 1)}
    (hP : ∀ j', 0 ≤ P_t j') (hf : ∀ j', 0 ≤ fadingSq i j')
    (hGa : 0 ≤ G_a) (hβ : 0 ≤ β) (hN0 : 0 ≤ N_0) (hW : 0 ≤ W) :
    0 ≤ accessSINR P_t G_a β N_0 W fadingSq δ bsPos uePos i j := by
  rw [accessSINR_apply]
  have hPj : 0 ≤ P_t j := hP j
  have hfj : 0 ≤ fadingSq i j := hf j
  have hd : 0 ≤ dist (uePos i) (bsPos j) ^ (-δ i j) := Real.rpow_nonneg dist_nonneg _
  have hsum : 0 ≤ ∑ j' ∈ Finset.univ.erase j,
      linkInterference P_t G_a β fadingSq δ bsPos uePos i j' :=
    Finset.sum_nonneg fun j' _ ↦ linkInterference_nonneg (hP j') hGa (hf j') hβ
  exact div_nonneg (by positivity) (by positivity)

/-- Orthogonal wireless backhaul Signal-to-Noise Ratio $\mathrm{SNR}_{j0}$ between the center MBS
`0` and base station $j$. -/
noncomputable def backhaulSNR {B : ℕ} (P_0 G_a β N_0 W : ℝ)
    (fadingSqBh : Fin (B + 1) → ℝ) (δBh : Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)) (j : Fin (B + 1)) : ℝ :=
  (P_0 * fadingSqBh j * G_a * β * dist (bsPos j) (bsPos 0) ^ (-δBh j)) / (N_0 * W)

/-- Unfolding formula for `backhaulSNR`. -/
theorem backhaulSNR_def {B : ℕ} (P_0 G_a β N_0 W : ℝ)
    (fadingSqBh : Fin (B + 1) → ℝ) (δBh : Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)) :
    backhaulSNR P_0 G_a β N_0 W fadingSqBh δBh bsPos =
      fun j ↦ (P_0 * fadingSqBh j * G_a * β * dist (bsPos j) (bsPos 0) ^ (-δBh j)) / (N_0 * W) :=
  rfl

/-- Pointwise evaluation formula for `backhaulSNR`. -/
@[simp, grind =]
theorem backhaulSNR_apply {B : ℕ} (P_0 G_a β N_0 W : ℝ)
    (fadingSqBh : Fin (B + 1) → ℝ) (δBh : Fin (B + 1) → ℝ)
    (bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)) (j : Fin (B + 1)) :
    backhaulSNR P_0 G_a β N_0 W fadingSqBh δBh bsPos j =
      (P_0 * fadingSqBh j * G_a * β * dist (bsPos j) (bsPos 0) ^ (-δBh j)) / (N_0 * W) :=
  rfl

/-- Strict positivity of `backhaulSNR` when the MBS and SBS positions are distinct and MBS power,
backhaul fading power gain, antenna gain, reference loss, noise PSD, and bandwidth are positive. -/
theorem backhaulSNR_pos {B : ℕ} {P_0 G_a β N_0 W : ℝ}
    {fadingSqBh δBh : Fin (B + 1) → ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)} {j : Fin (B + 1)}
    (hP0 : 0 < P_0) (hf : 0 < fadingSqBh j) (hGa : 0 < G_a) (hβ : 0 < β)
    (hN0 : 0 < N_0) (hW : 0 < W) (hd : bsPos j ≠ bsPos 0) :
    0 < backhaulSNR P_0 G_a β N_0 W fadingSqBh δBh bsPos j := by
  rw [backhaulSNR_apply]
  have hdpos : 0 < dist (bsPos j) (bsPos 0) ^ (-δBh j) :=
    Real.rpow_pos_of_pos (dist_pos.mpr hd) (-δBh j)
  positivity

/-- Nonnegativity of `backhaulSNR` under nonnegative channel, power, and noise parameters. -/
theorem backhaulSNR_nonneg {B : ℕ} {P_0 G_a β N_0 W : ℝ}
    {fadingSqBh δBh : Fin (B + 1) → ℝ}
    {bsPos : Fin (B + 1) → EuclideanSpace ℝ (Fin 2)} {j : Fin (B + 1)}
    (hP0 : 0 ≤ P_0) (hf : 0 ≤ fadingSqBh j) (hGa : 0 ≤ G_a) (hβ : 0 ≤ β)
    (hN0 : 0 ≤ N_0) (hW : 0 ≤ W) :
    0 ≤ backhaulSNR P_0 G_a β N_0 W fadingSqBh δBh bsPos j := by
  rw [backhaulSNR_apply]
  have hd : 0 ≤ dist (bsPos j) (bsPos 0) ^ (-δBh j) := Real.rpow_nonneg dist_nonneg _
  positivity

end PathLossAndSINR

section TrafficLoadsAndRates

/-- Aggregated access-link request traffic load
$\sum_{i \in \mathcal{U}} a_{ij} \sum_{m \in \mathcal{K}} p_m$ at base station $j$. -/
def accessTrafficLoad {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (j : Fin (B + 1)) : ℝ :=
  ∑ i : Fin U, a i j * ∑ m : Fin K, p m

/-- Unfolding formula for `accessTrafficLoad`. -/
theorem accessTrafficLoad_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ) :
    accessTrafficLoad a p = fun j ↦ ∑ i : Fin U, a i j * ∑ m : Fin K, p m :=
  rfl

/-- Evaluation formula for `accessTrafficLoad`. -/
@[simp, grind =]
theorem accessTrafficLoad_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (j : Fin (B + 1)) :
    accessTrafficLoad a p j = ∑ i : Fin U, a i j * ∑ m : Fin K, p m :=
  rfl

/-- When the file popularity distribution sums to $1$, `accessTrafficLoad a p j` simplifies to the
number of users $\sum_{i \in \mathcal{U}} a_{ij}$ associated with base station $j$. -/
theorem accessTrafficLoad_eq_sum_assoc {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ)
    {p : Fin K → ℝ} (hp : ∑ m : Fin K, p m = 1) (j : Fin (B + 1)) :
    accessTrafficLoad a p j = ∑ i : Fin U, a i j := by
  simp [accessTrafficLoad_apply, hp]

/-- Nonnegativity of `accessTrafficLoad` when association weights and popularity weights are
nonnegative. -/
theorem accessTrafficLoad_nonneg {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {j : Fin (B + 1)} (ha : ∀ i, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m) :
    0 ≤ accessTrafficLoad a p j := by
  rw [accessTrafficLoad_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ha i) (Finset.sum_nonneg fun m _ ↦ hp m)

/-- Strict positivity of `accessTrafficLoad` when at least one user has strictly positive
association weight at base station $j$ and total file request mass is positive. -/
theorem accessTrafficLoad_pos_of_pos {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {j : Fin (B + 1)} (ha : ∀ i, 0 ≤ a i j) (hi : ∃ i, 0 < a i j)
    (hp : 0 < ∑ m : Fin K, p m) :
    0 < accessTrafficLoad a p j := by
  rw [accessTrafficLoad_apply]
  obtain ⟨i₀, hi₀⟩ := hi
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (ha i) hp.le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ hp⟩

/-- Aggregated cache-miss wireless backhaul traffic load
$\sum_{m \in \mathcal{K}} (1 - x_{jm}) \sum_{i \in \mathcal{U}} p_m a_{ij}$ at base station $j$. -/
def backhaulTrafficLoad {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) (j : Fin (B + 1)) : ℝ :=
  ∑ m : Fin K, (1 - x j m) * ∑ i : Fin U, p m * a i j

/-- Unfolding formula for `backhaulTrafficLoad`. -/
theorem backhaulTrafficLoad_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    backhaulTrafficLoad a p x =
      fun j ↦ ∑ m : Fin K, (1 - x j m) * ∑ i : Fin U, p m * a i j :=
  rfl

/-- Evaluation formula for `backhaulTrafficLoad`. -/
@[simp, grind =]
theorem backhaulTrafficLoad_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) (j : Fin (B + 1)) :
    backhaulTrafficLoad a p x j = ∑ m : Fin K, (1 - x j m) * ∑ i : Fin U, p m * a i j :=
  rfl

/-- Fubini reindexing of `backhaulTrafficLoad` swapping the outer file sum and inner user sum. -/
theorem backhaulTrafficLoad_eq_sum_ue {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) (j : Fin (B + 1)) :
    backhaulTrafficLoad a p x j = ∑ i : Fin U, ∑ m : Fin K, a i j * p m * (1 - x j m) := by
  rw [backhaulTrafficLoad_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Nonnegativity of `backhaulTrafficLoad` when associations and popularities are nonnegative and
caching decisions satisfy $x_{jm} \le 1$. -/
theorem backhaulTrafficLoad_nonneg {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {x : Fin (B + 1) → Fin K → ℝ} {j : Fin (B + 1)}
    (ha : ∀ i, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m) (hx : ∀ m, x j m ≤ 1) :
    0 ≤ backhaulTrafficLoad a p x j := by
  rw [backhaulTrafficLoad_apply]
  exact Finset.sum_nonneg fun m _ ↦
    mul_nonneg (sub_nonneg.mpr (hx m))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp m) (ha i))

/-- When every file in the catalog is cached at SBS $j$ ($x_{jm} = 1$), the backhaul traffic load
at SBS $j$ vanishes. -/
theorem backhaulTrafficLoad_eq_zero_of_all_cached {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ)
    (p : Fin K → ℝ) {x : Fin (B + 1) → Fin K → ℝ} {j : Fin (B + 1)}
    (hx : ∀ m, x j m = 1) :
    backhaulTrafficLoad a p x j = 0 := by
  simp [backhaulTrafficLoad_apply, hx]

/-- When no files are cached at SBS $j$ ($x_{jm} = 0$) and file popularities sum to $1$, the
backhaul traffic load equals the total user association load $\sum_i a_{ij}$. -/
theorem backhaulTrafficLoad_zero_cache {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ)
    {p : Fin K → ℝ} {x : Fin (B + 1) → Fin K → ℝ} {j : Fin (B + 1)}
    (hx : ∀ m, x j m = 0) (hp : ∑ m : Fin K, p m = 1) :
    backhaulTrafficLoad a p x j = ∑ i : Fin U, a i j := by
  rw [backhaulTrafficLoad_eq_sum_ue]
  simp [hx, ← Finset.mul_sum, hp]

/-- Achievable access-link data rate
$r_{ij}^a = \frac{\eta W}{\sum_{i'} a_{i'j} \sum_m p_m} \log_2(1 + \mathrm{SINR}_{ij})$ between
base station $j$ and user $i$. -/
noncomputable def accessRate {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W η : ℝ) (i : Fin U) (j : Fin (B + 1)) : ℝ :=
  (η * W / accessTrafficLoad a p j) * Real.logb 2 (1 + sinr i j)

/-- Unfolding formula for `accessRate`. -/
theorem accessRate_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W η : ℝ) :
    accessRate a p sinr W η =
      fun i j ↦ (η * W / accessTrafficLoad a p j) * Real.logb 2 (1 + sinr i j) :=
  rfl

/-- Evaluation formula for `accessRate`. -/
@[simp, grind =]
theorem accessRate_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W η : ℝ) (i : Fin U) (j : Fin (B + 1)) :
    accessRate a p sinr W η i j =
      (η * W / accessTrafficLoad a p j) * Real.logb 2 (1 + sinr i j) :=
  rfl

/-- Nonnegativity of `accessRate` under nonnegative bandwidth share, system bandwidth, traffic
load, and SINR. -/
theorem accessRate_nonneg {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {W η : ℝ} {i : Fin U} {j : Fin (B + 1)}
    (hη : 0 ≤ η) (hW : 0 ≤ W) (hL : 0 ≤ accessTrafficLoad a p j) (hsinr : 0 ≤ sinr i j) :
    0 ≤ accessRate a p sinr W η i j := by
  rw [accessRate_apply]
  have hlog : 0 ≤ Real.logb 2 (1 + sinr i j) :=
    Real.logb_nonneg one_lt_two (by linarith)
  positivity

/-- Strict positivity of `accessRate` when $\eta > 0$, $W > 0$, the access traffic load is
positive, and $\mathrm{SINR}_{ij} > 0$. -/
theorem accessRate_pos {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {W η : ℝ} {i : Fin U} {j : Fin (B + 1)}
    (hη : 0 < η) (hW : 0 < W) (hL : 0 < accessTrafficLoad a p j) (hsinr : 0 < sinr i j) :
    0 < accessRate a p sinr W η i j := by
  rw [accessRate_apply]
  have hlog : 0 < Real.logb 2 (1 + sinr i j) :=
    Real.logb_pos one_lt_two (by linarith)
  positivity

/-- Achievable wireless backhaul data rate
$r_{j0}^b = \frac{(1 - \eta) W}{B \cdot \mathrm{backhaulTrafficLoad}} \log_2(1 + \mathrm{SNR}_{j0})$
between the MBS and SBS $j$. -/
noncomputable def backhaulRate {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W η : ℝ) (x : Fin (B + 1) → Fin K → ℝ)
    (j : Fin (B + 1)) : ℝ :=
  ((1 - η) * W / ((B : ℝ) * backhaulTrafficLoad a p x j)) * Real.logb 2 (1 + snr j)

/-- Unfolding formula for `backhaulRate`. -/
theorem backhaulRate_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    backhaulRate a p snr W η x =
      fun j ↦ ((1 - η) * W / ((B : ℝ) * backhaulTrafficLoad a p x j)) * Real.logb 2 (1 + snr j) :=
  rfl

/-- Evaluation formula for `backhaulRate`. -/
@[simp, grind =]
theorem backhaulRate_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) (j : Fin (B + 1)) :
    backhaulRate a p snr W η x j =
      ((1 - η) * W / ((B : ℝ) * backhaulTrafficLoad a p x j)) * Real.logb 2 (1 + snr j) :=
  rfl

/-- Nonnegativity of `backhaulRate` when $\eta \le 1$, $W \ge 0$, backhaul traffic load is
nonnegative, and $\mathrm{SNR}_{j0} \ge 0$. -/
theorem backhaulRate_nonneg {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {snr : Fin (B + 1) → ℝ} {W η : ℝ} {x : Fin (B + 1) → Fin K → ℝ} {j : Fin (B + 1)}
    (hη : η ≤ 1) (hW : 0 ≤ W) (hL : 0 ≤ backhaulTrafficLoad a p x j) (hsnr : 0 ≤ snr j) :
    0 ≤ backhaulRate a p snr W η x j := by
  rw [backhaulRate_apply]
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη
  have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
    Real.logb_nonneg one_lt_two (by linarith)
  positivity

/-- Strict positivity of `backhaulRate` when $B > 0$, $\eta < 1$, $W > 0$, backhaul traffic load
is positive, and $\mathrm{SNR}_{j0} > 0$. -/
theorem backhaulRate_pos {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {snr : Fin (B + 1) → ℝ} {W η : ℝ} {x : Fin (B + 1) → Fin K → ℝ} {j : Fin (B + 1)}
    (hB : 0 < B) (hη : η < 1) (hW : 0 < W) (hL : 0 < backhaulTrafficLoad a p x j)
    (hsnr : 0 < snr j) :
    0 < backhaulRate a p snr W η x j := by
  rw [backhaulRate_apply]
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hlog : 0 < Real.logb 2 (1 + snr j) :=
    Real.logb_pos one_lt_two (by linarith)
  positivity

end TrafficLoadsAndRates

/-! ### 5. Unit Conversions and Physical Simulation Parameters -/

section SimulationParameters

/-- Conversion from decibel-milliwatts ($\mathrm{dBm}$) to watts ($\mathrm{W}$):
$10^{(\mathrm{dBm} - 30) / 10}$. -/
noncomputable def dbmToWatt (dBm : ℝ) : ℝ :=
  (10 : ℝ) ^ ((dBm - 30) / 10)

/-- Unfolding formula for `dbmToWatt`. -/
theorem dbmToWatt_def : dbmToWatt = fun dBm ↦ (10 : ℝ) ^ ((dBm - 30) / 10) :=
  rfl

/-- Evaluation formula for `dbmToWatt`. -/
@[simp, grind =]
theorem dbmToWatt_apply (dBm : ℝ) : dbmToWatt dBm = (10 : ℝ) ^ ((dBm - 30) / 10) :=
  rfl

/-- Every $\mathrm{dBm}$ power level converts to a strictly positive wattage. -/
theorem dbmToWatt_pos (dBm : ℝ) : 0 < dbmToWatt dBm := by
  rw [dbmToWatt_apply]
  positivity

/-- The conversion `dbmToWatt` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_dbmToWatt : StrictMono dbmToWatt := by
  intro x y hxy
  rw [dbmToWatt_apply, dbmToWatt_apply]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Conversion from isotropic decibels ($\mathrm{dBi}$) to linear antenna gain:
$10^{\mathrm{dBi} / 10}$. -/
noncomputable def dbiToLinear (dBi : ℝ) : ℝ :=
  (10 : ℝ) ^ (dBi / 10)

/-- Unfolding formula for `dbiToLinear`. -/
theorem dbiToLinear_def : dbiToLinear = fun dBi ↦ (10 : ℝ) ^ (dBi / 10) :=
  rfl

/-- Evaluation formula for `dbiToLinear`. -/
@[simp, grind =]
theorem dbiToLinear_apply (dBi : ℝ) : dbiToLinear dBi = (10 : ℝ) ^ (dBi / 10) :=
  rfl

/-- Every $\mathrm{dBi}$ gain converts to a strictly positive linear factor. -/
theorem dbiToLinear_pos (dBi : ℝ) : 0 < dbiToLinear dBi := by
  rw [dbiToLinear_apply]
  positivity

/-- The conversion `dbiToLinear` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_dbiToLinear : StrictMono dbiToLinear := by
  intro x y hxy
  rw [dbiToLinear_apply, dbiToLinear_apply]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Macro base station coverage radius $R_M = 400\,\mathrm{m}$ in Table I. -/
def table1MbsRadius : ℝ := 400

/-- Small base station coverage radius $R_S = 40\,\mathrm{m}$ in Table I. -/
def table1SbsRadius : ℝ := 40

/-- Per-file bit size $Q = 10^6$ bits listed in Table I. -/
def table1FileBits : ℝ := (10 : ℝ) ^ (6 : ℕ)

/-- Per-file bit size $Q = 10^7$ bits stated in the simulation prose. -/
def proseFileBits : ℝ := (10 : ℝ) ^ (7 : ℕ)

/-- Popular content catalog size $K = 200$ files in Table I. -/
def table1NumFiles : ℕ := 200

/-- Millimeter-wave carrier frequency $f_c = 28\,\mathrm{GHz} = 28 \times 10^9\,\mathrm{Hz}$. -/
def table1CarrierFreqHz : ℝ := 28 * (10 : ℝ) ^ (9 : ℕ)

/-- Total IAB system bandwidth $W = 200\,\mathrm{MHz} = 200 \times 10^6\,\mathrm{Hz}$. -/
def table1BandwidthHz : ℝ := 200 * (10 : ℝ) ^ (6 : ℕ)

/-- Caching power consumption efficiency $w^{ca} = 6.25 \times 10^{-12}\,\mathrm{W/bit}$. -/
noncomputable def table1CachePowerPerBit : ℝ := 6.25 * (10 : ℝ) ^ (-12 : ℝ)

/-- Macro base station transmit power $P_M^t = 46\,\mathrm{dBm}$ in watts. -/
noncomputable def table1MbsPowerWatt : ℝ := dbmToWatt 46

/-- Small base station transmit power $P_S^t$ in watts for a given $\mathrm{dBm}$ level
(e.g. $20$, $23$, or $26\,\mathrm{dBm}$ in Table I). -/
noncomputable def table1SbsPowerWatt (dBm : ℝ) : ℝ := dbmToWatt dBm

/-- Directional antenna array gain $G^a = 18\,\mathrm{dBi}$ as a linear factor. -/
noncomputable def table1AntennaGain : ℝ := dbiToLinear 18

/-- Thermal noise power spectral density $N_0 = -173\,\mathrm{dBm/Hz}$ in $\mathrm{W/Hz}$. -/
noncomputable def table1NoisePsdWattPerHz : ℝ := dbmToWatt (-173)

/-- Line-of-sight path-loss exponent $\delta^l = 2$ in Table I. -/
def table1LosExp : ℝ := 2

/-- Non-line-of-sight path-loss exponent $\delta^n = 3.3 = 33 / 10$ in Table I. -/
noncomputable def table1NlosExp : ℝ := 33 / 10

/-- Strict positivity of `table1MbsRadius`. -/
theorem table1MbsRadius_pos : 0 < table1MbsRadius := by norm_num [table1MbsRadius]

/-- Strict positivity of `table1SbsRadius`. -/
theorem table1SbsRadius_pos : 0 < table1SbsRadius := by norm_num [table1SbsRadius]

/-- The SBS coverage radius is strictly smaller than the MBS coverage radius in Table I. -/
theorem table1SbsRadius_lt_table1MbsRadius : table1SbsRadius < table1MbsRadius := by
  norm_num [table1SbsRadius, table1MbsRadius]

/-- Strict positivity of `table1FileBits`. -/
theorem table1FileBits_pos : 0 < table1FileBits := by
  unfold table1FileBits
  positivity

/-- Strict positivity of `proseFileBits`. -/
theorem proseFileBits_pos : 0 < proseFileBits := by
  unfold proseFileBits
  positivity

/-- Strict positivity of `table1NumFiles`. -/
theorem table1NumFiles_pos : 0 < table1NumFiles := by decide

/-- Strict positivity of `table1CarrierFreqHz`. -/
theorem table1CarrierFreqHz_pos : 0 < table1CarrierFreqHz := by
  unfold table1CarrierFreqHz
  positivity

/-- Strict positivity of `table1BandwidthHz`. -/
theorem table1BandwidthHz_pos : 0 < table1BandwidthHz := by
  unfold table1BandwidthHz
  positivity

/-- Strict positivity of `table1CachePowerPerBit`. -/
theorem table1CachePowerPerBit_pos : 0 < table1CachePowerPerBit := by
  unfold table1CachePowerPerBit
  positivity

/-- Strict positivity of `table1MbsPowerWatt`. -/
theorem table1MbsPowerWatt_pos : 0 < table1MbsPowerWatt :=
  dbmToWatt_pos 46

/-- Strict positivity of `table1SbsPowerWatt` at every $\mathrm{dBm}$ level. -/
theorem table1SbsPowerWatt_pos (dBm : ℝ) : 0 < table1SbsPowerWatt dBm :=
  dbmToWatt_pos dBm

/-- Strict positivity of `table1AntennaGain`. -/
theorem table1AntennaGain_pos : 0 < table1AntennaGain :=
  dbiToLinear_pos 18

/-- Strict positivity of `table1NoisePsdWattPerHz`. -/
theorem table1NoisePsdWattPerHz_pos : 0 < table1NoisePsdWattPerHz :=
  dbmToWatt_pos (-173)

/-- Strict positivity of `table1LosExp`. -/
theorem table1LosExp_pos : 0 < table1LosExp := by norm_num [table1LosExp]

/-- Strict positivity of `table1NlosExp`. -/
theorem table1NlosExp_pos : 0 < table1NlosExp := by norm_num [table1NlosExp]

/-- The NLOS path-loss exponent strictly exceeds the LOS path-loss exponent in Table I. -/
theorem table1LosExp_lt_table1NlosExp : table1LosExp < table1NlosExp := by
  norm_num [table1LosExp, table1NlosExp]

/-- Strict ordering of the Table I SBS transmit power levels ($20, 23, 26\,\mathrm{dBm}$) and the
MBS transmit power ($46\,\mathrm{dBm}$) in watts. -/
theorem table1_power_ordering :
    dbmToWatt 20 < dbmToWatt 23 ∧
      dbmToWatt 23 < dbmToWatt 26 ∧
      dbmToWatt 26 < table1MbsPowerWatt :=
  ⟨strictMono_dbmToWatt (by norm_num),
   strictMono_dbmToWatt (by norm_num),
   strictMono_dbmToWatt (by norm_num)⟩

end SimulationParameters

end Papers.arxiv_2201_08308
