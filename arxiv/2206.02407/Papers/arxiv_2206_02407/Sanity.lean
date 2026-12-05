module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhisheng Yin, Nan Cheng, Tom H. Luan,
   Yilong Hui, Wei Wang, "Green Interference Based Symbiotic Security in Integrated
   Satellite-terrestrial Communications", arXiv:2206.02407 (v1),
   https://arxiv.org/abs/2206.02407. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02407.BenchmarkAN
public import Papers.arxiv_2206_02407.RankTightness
public import Papers.arxiv_2206_02407.Reformulation
public import Papers.arxiv_2206_02407.SystemModel

/-!
# Intended-Domain Joint Non-Vacuity for Symbiotic Satellite-Terrestrial Security

This module constructs explicit, non-degenerate integrated satellite-terrestrial systems
together with explicit beamforming and power-allocation witnesses under standard Lean axioms,
verifying that all hypotheses and constraints across $\mathcal{P}1$–$\mathcal{P}5$ are jointly
satisfiable on their intended physical domain:

- All twelve channel vectors (`hSU`, `hTU`, `hE`, `gSU`, `gTU`, `gE` across beams `0` and `1`)
  and all four beamforming vectors of `symbioticExampleSystem : SatTerrSystem 2 2` have strictly
  nonzero coordinate entries and rank-one Hermitian positive semidefinite outer-product
  covariance matrices.
- In every beam, the direct, cross-system interference, and eavesdropper quadratic channel gains
  are strictly positive and pairwise distinct.
- Both terrestrial secrecy rate thresholds `qTU 0` and `qTU 1` and both transmit power budgets
  `pSat` and `pBS` are strictly positive.
- The cooperative beamformers jointly satisfy `FeasibleP1`, `FeasibleP2`, and `FeasibleP3` at a
  strictly positive objective value with rank-one covariance matrices.
- On a non-degenerate `2`-beam, `3`-antenna system `symbioticExampleSystemAN : SatTerrSystem 2 3`,
  interior power-splitting factors $\ell_k = 1/2 \in (0, 1)$ and nontrivial null-space
  artificial-noise vectors satisfy `IsNullSpaceAN`, strictly positive eavesdropper AN leakage,
  `FeasibleP4`, and `FeasibleP5` with strictly positive satellite and terrestrial secrecy rates.

## Source correspondence

- `zsyin_Sub1.tex` (`arXiv:2206.02407v1`), Section III-B
  (eqs. (7)–(16d)), Section IV-B (eqs. (36a)–(37c)), and Section V (eqs. (39)–(55k)):
  intended-domain non-vacuity of $\mathcal{P}1$–$\mathcal{P}5$.
-/

@[expose] public section

namespace Papers.arxiv_2206_02407

open scoped BigOperators Matrix ComplexOrder

/-! ### Explicit Non-Degenerate 2-Beam, 2-Antenna System Parameters -/

/-- Explicit 2-beam, 2-antenna integrated satellite-terrestrial system with strictly nonzero
channel coordinates, distinct direct/cross/wiretap gains, unit terrestrial secrecy thresholds
`qTU = fun _ ↦ 1`, satellite power budget `pSat = 8`, and per-BS power budget `pBS = 4`. -/
def symbioticExampleSystem : SatTerrSystem 2 2 where
  hSU := ![![6, 5], ![6, -4]]
  hTU := ![![3, -1], ![4, 1]]
  hE := ![![4, -3], ![5, 3]]
  gSU := ![![4, -1], ![5, 1]]
  gTU := ![![7, 6], ![7, -5]]
  gE := ![![5, -3], ![6, 3]]
  qTU := fun _ ↦ 1
  pSat := 8
  pBS := 4

/-- Explicit satellite beamforming vectors `w₀ = ![1, 1]` and `w₁ = ![1, -1]` for the 2-beam
symbiotic security witness. -/
def symbioticExampleW : Fin 2 → (Fin 2 → ℂ) :=
  ![![1, 1], ![1, -1]]

lemma symbioticExampleW_def :
    symbioticExampleW = ![![1, 1], ![1, -1]] := rfl

/-- Explicit terrestrial base-station beamforming vectors `f₀ = ![1, 1]` and `f₁ = ![1, -1]` for
the 2-beam symbiotic security witness. -/
def symbioticExampleF : Fin 2 → (Fin 2 → ℂ) :=
  ![![1, 1], ![1, -1]]

lemma symbioticExampleF_def :
    symbioticExampleF = ![![1, 1], ![1, -1]] := rfl

/-! ### Channel, Threshold, Budget, and Rank-One Non-Degeneracy -/

/-- Both terrestrial secrecy rate thresholds in `symbioticExampleSystem` are strictly positive. -/
theorem symbioticExample_qTU_pos :
    0 < symbioticExampleSystem.qTU 0 ∧ 0 < symbioticExampleSystem.qTU 1 := by
  simp [symbioticExampleSystem]

/-- Every beam has a strictly positive terrestrial secrecy rate threshold. -/
theorem symbioticExample_qTU_pos_forall (k : Fin 2) :
    0 < symbioticExampleSystem.qTU k := by
  fin_cases k <;> simp [symbioticExampleSystem]

/-- Both satellite and base-station transmit power budgets in `symbioticExampleSystem` are
strictly positive. -/
theorem symbioticExample_powerBudgets_pos :
    0 < symbioticExampleSystem.pSat ∧ 0 < symbioticExampleSystem.pBS := by
  simp [symbioticExampleSystem]

/-- Every coordinate entry of every satellite and terrestrial channel vector in
`symbioticExampleSystem` is nonzero. -/
theorem symbioticExample_channel_entries_ne_zero (k i : Fin 2) :
    symbioticExampleSystem.hSU k i ≠ 0 ∧
      symbioticExampleSystem.hTU k i ≠ 0 ∧
      symbioticExampleSystem.hE k i ≠ 0 ∧
      symbioticExampleSystem.gSU k i ≠ 0 ∧
      symbioticExampleSystem.gTU k i ≠ 0 ∧
      symbioticExampleSystem.gE k i ≠ 0 := by
  fin_cases k <;> fin_cases i <;> norm_num [symbioticExampleSystem]

/-- Every coordinate entry of the satellite and base-station beamforming vectors
`symbioticExampleW` and `symbioticExampleF` is nonzero. -/
theorem symbioticExample_beamformer_entries_ne_zero (k i : Fin 2) :
    symbioticExampleW k i ≠ 0 ∧ symbioticExampleF k i ≠ 0 := by
  fin_cases k <;> fin_cases i <;> norm_num [symbioticExampleW, symbioticExampleF]

/-- Every beamforming vector in `symbioticExampleW` and `symbioticExampleF` is nonzero. -/
theorem symbioticExample_beamformers_ne_zero (k : Fin 2) :
    symbioticExampleW k ≠ 0 ∧ symbioticExampleF k ≠ 0 := by
  have hent := symbioticExample_beamformer_entries_ne_zero k 0
  refine ⟨fun hw ↦ hent.1 (by simp [hw]), fun hf ↦ hent.2 (by simp [hf])⟩

/-- All rank-one outer-product beamforming covariance matrices `channelMat (symbioticExampleW k)`
and `channelMat (symbioticExampleF k)` have matrix rank equal to `1`. -/
theorem symbioticExample_beamformer_rank_one :
    ∀ k : Fin 2,
      (channelMat (symbioticExampleW k)).rank = 1 ∧
        (channelMat (symbioticExampleF k)).rank = 1 := by
  intro k
  obtain ⟨hw, hf⟩ := symbioticExample_beamformers_ne_zero k
  exact ⟨channelMat_rank_eq_one hw, channelMat_rank_eq_one hf⟩

/-- All six families of channel covariance matrices in `symbioticExampleSystem` have rank `1` in
every beam. -/
theorem symbioticExample_channelMat_rank_one (k : Fin 2) :
    (symbioticExampleSystem.matHSU k).rank = 1 ∧
      (symbioticExampleSystem.matHTU k).rank = 1 ∧
      (symbioticExampleSystem.matHE k).rank = 1 ∧
      (symbioticExampleSystem.matGSU k).rank = 1 ∧
      (symbioticExampleSystem.matGTU k).rank = 1 ∧
      (symbioticExampleSystem.matGE k).rank = 1 := by
  have hent := symbioticExample_channel_entries_ne_zero k 0
  refine ⟨channelMat_rank_eq_one fun h ↦ hent.1 (by simp [h]),
    channelMat_rank_eq_one fun h ↦ hent.2.1 (by simp [h]),
    channelMat_rank_eq_one fun h ↦ hent.2.2.1 (by simp [h]),
    channelMat_rank_eq_one fun h ↦ hent.2.2.2.1 (by simp [h]),
    channelMat_rank_eq_one fun h ↦ hent.2.2.2.2.1 (by simp [h]),
    channelMat_rank_eq_one fun h ↦ hent.2.2.2.2.2 (by simp [h])⟩

/-- In every beam, the satellite's eavesdropper, cross-system terrestrial, and direct satellite
quadratic channel gains are strictly positive and strictly ordered (hence pairwise distinct). -/
theorem symbioticExample_sat_gains_strict_order (k : Fin 2) :
    0 < Complex.normSq (star (symbioticExampleSystem.hE k) ⬝ᵥ symbioticExampleW k) ∧
      Complex.normSq (star (symbioticExampleSystem.hE k) ⬝ᵥ symbioticExampleW k) <
        Complex.normSq (star (symbioticExampleSystem.hTU k) ⬝ᵥ symbioticExampleW k) ∧
      Complex.normSq (star (symbioticExampleSystem.hTU k) ⬝ᵥ symbioticExampleW k) <
        Complex.normSq (star (symbioticExampleSystem.hSU k) ⬝ᵥ symbioticExampleW k) := by
  fin_cases k <;>
    norm_num [symbioticExampleSystem, symbioticExampleW, dotProduct, Fin.sum_univ_two,
      Complex.normSq]

/-- In every beam, the base station's eavesdropper, cross-system satellite, and direct
terrestrial quadratic channel gains are strictly positive and strictly ordered (hence pairwise
distinct). -/
theorem symbioticExample_bs_gains_strict_order (k : Fin 2) :
    0 < Complex.normSq (star (symbioticExampleSystem.gE k) ⬝ᵥ symbioticExampleF k) ∧
      Complex.normSq (star (symbioticExampleSystem.gE k) ⬝ᵥ symbioticExampleF k) <
        Complex.normSq (star (symbioticExampleSystem.gSU k) ⬝ᵥ symbioticExampleF k) ∧
      Complex.normSq (star (symbioticExampleSystem.gSU k) ⬝ᵥ symbioticExampleF k) <
        Complex.normSq (star (symbioticExampleSystem.gTU k) ⬝ᵥ symbioticExampleF k) := by
  fin_cases k <;>
    norm_num [symbioticExampleSystem, symbioticExampleF, dotProduct, Fin.sum_univ_two,
      Complex.normSq]

/-- Inter-beam quadratic gains between distinct beams `k ≠ j` are strictly positive and strictly
smaller than the corresponding direct in-beam gains. -/
theorem symbioticExample_crossBeam_gains_strict_lt {k j : Fin 2} (hkj : k ≠ j) :
    0 < Complex.normSq (star (symbioticExampleSystem.hSU k) ⬝ᵥ symbioticExampleW j) ∧
      Complex.normSq (star (symbioticExampleSystem.hSU k) ⬝ᵥ symbioticExampleW j) <
        Complex.normSq (star (symbioticExampleSystem.hSU k) ⬝ᵥ symbioticExampleW k) ∧
      0 < Complex.normSq (star (symbioticExampleSystem.gTU k) ⬝ᵥ symbioticExampleF j) ∧
      Complex.normSq (star (symbioticExampleSystem.gTU k) ⬝ᵥ symbioticExampleF j) <
        Complex.normSq (star (symbioticExampleSystem.gTU k) ⬝ᵥ symbioticExampleF k) := by
  fin_cases k <;> fin_cases j
  · exact absurd rfl hkj
  · norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
      Fin.sum_univ_two, Complex.normSq]
  · norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
      Fin.sum_univ_two, Complex.normSq]
  · exact absurd rfl hkj

/-! ### Exact Transmit Powers and Rational SINR Evaluations -/

/-- Exact total satellite transmit power `∑ k, vecNorm (symbioticExampleW k) ^ 2 = 4`. -/
theorem symbioticExample_sat_power_eq :
    (∑ k : Fin 2, vecNorm (symbioticExampleW k) ^ 2) = 4 := by
  simp only [vecNorm_sq, Fin.sum_univ_two]
  norm_num [symbioticExampleW, Complex.normSq]

/-- Exact per-BS transmit power `vecNorm (symbioticExampleF k) ^ 2 = 2` in each beam. -/
theorem symbioticExample_bs_power_eq (k : Fin 2) :
    vecNorm (symbioticExampleF k) ^ 2 = 2 := by
  rw [vecNorm_sq]
  fin_cases k <;> norm_num [symbioticExampleF, Fin.sum_univ_two, Complex.normSq]

private lemma fin2_sum_erase_zero (g : Fin 2 → ℝ) :
    (∑ i ∈ Finset.univ.erase (0 : Fin 2), g i) = g 1 := by
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton]

private lemma fin2_sum_erase_one (g : Fin 2 → ℝ) :
    (∑ i ∈ Finset.univ.erase (1 : Fin 2), g i) = g 0 := by
  have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [herase, Finset.sum_singleton]

/-- Exact received SINRs of satellite users in beams `0` and `1`:
`sinrSU_vec 0 = 11 / 10` and `sinrSU_vec 1 = 50 / 69`. -/
theorem symbioticExample_sinrSU_eq :
    symbioticExampleSystem.sinrSU_vec symbioticExampleW symbioticExampleF 0 = 11 / 10 ∧
      symbioticExampleSystem.sinrSU_vec symbioticExampleW symbioticExampleF 1 = 50 / 69 := by
  constructor
  · rw [SatTerrSystem.sinrSU_vec_def, fin2_sum_erase_zero]
    norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
      Fin.sum_univ_two, Complex.normSq]
  · rw [SatTerrSystem.sinrSU_vec_def, fin2_sum_erase_one]
    norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
      Fin.sum_univ_two, Complex.normSq]

/-- Exact wiretap SINRs at the eavesdropper when wiretapping satellite users in beams `0` and `1`:
`sinrSE_vec 0 = 1 / 9` and `sinrSE_vec 1 = 4 / 11`. -/
theorem symbioticExample_sinrSE_eq :
    symbioticExampleSystem.sinrSE_vec symbioticExampleW symbioticExampleF 0 = 1 / 9 ∧
      symbioticExampleSystem.sinrSE_vec symbioticExampleW symbioticExampleF 1 = 4 / 11 := by
  constructor
  · rw [SatTerrSystem.sinrSE_vec_def, fin2_sum_erase_zero]
    norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
      Fin.sum_univ_two, Complex.normSq]
  · rw [SatTerrSystem.sinrSE_vec_def, fin2_sum_erase_one]
    norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
      Fin.sum_univ_two, Complex.normSq]

/-- Exact received SINRs of terrestrial users in beams `0` and `1`:
`sinrTU_vec 0 = 169 / 14` and `sinrTU_vec 1 = 72 / 7`. -/
theorem symbioticExample_sinrTU_eq :
    symbioticExampleSystem.sinrTU_vec symbioticExampleW symbioticExampleF 0 = 169 / 14 ∧
      symbioticExampleSystem.sinrTU_vec symbioticExampleW symbioticExampleF 1 = 72 / 7 := by
  constructor <;>
    · rw [SatTerrSystem.sinrTU_vec_def]
      norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
        Fin.sum_univ_two, Complex.normSq]

/-- Exact wiretap SINRs at the eavesdropper when wiretapping terrestrial users in beams `0`
and `1`: `sinrTE_vec 0 = 2 / 3` and `sinrTE_vec 1 = 3 / 2`. -/
theorem symbioticExample_sinrTE_eq :
    symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF 0 = 2 / 3 ∧
      symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF 1 = 3 / 2 := by
  constructor <;>
    · rw [SatTerrSystem.sinrTE_vec_def]
      norm_num [symbioticExampleSystem, symbioticExampleW, symbioticExampleF, dotProduct,
        Fin.sum_univ_two, Complex.normSq]

/-- In every beam, the satellite user's received SINR strictly exceeds the eavesdropper's wiretap
SINR. -/
theorem symbioticExample_sinrSE_lt_sinrSU (k : Fin 2) :
    symbioticExampleSystem.sinrSE_vec symbioticExampleW symbioticExampleF k <
      symbioticExampleSystem.sinrSU_vec symbioticExampleW symbioticExampleF k := by
  obtain ⟨hsu0, hsu1⟩ := symbioticExample_sinrSU_eq
  obtain ⟨hse0, hse1⟩ := symbioticExample_sinrSE_eq
  match k with
  | 0 => rw [hsu0, hse0]; norm_num
  | 1 => rw [hsu1, hse1]; norm_num

/-- In every beam, the terrestrial user's received SINR strictly exceeds the eavesdropper's
wiretap SINR, with signal-plus-one ratio strictly exceeding `4`. -/
theorem symbioticExample_four_mul_one_add_sinrTE_lt_one_add_sinrTU (k : Fin 2) :
    4 * (1 + symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF k) <
      1 + symbioticExampleSystem.sinrTU_vec symbioticExampleW symbioticExampleF k := by
  obtain ⟨htu0, htu1⟩ := symbioticExample_sinrTU_eq
  obtain ⟨hte0, hte1⟩ := symbioticExample_sinrTE_eq
  match k with
  | 0 => rw [htu0, hte0]; norm_num
  | 1 => rw [htu1, hte1]; norm_num

/-! ### Positive Secrecy Rates, Primal Feasibility, and Trace Equivalence -/

/-- Every beam achieves a strictly positive satellite secrecy rate `secrecyRateSU_posPart > 0`. -/
theorem symbioticExample_secrecyRateSU_pos :
    ∀ k : Fin 2,
      0 < symbioticExampleSystem.secrecyRateSU_posPart symbioticExampleW symbioticExampleF k := by
  intro k
  rw [SatTerrSystem.secrecyRateSU_posPart_def]
  refine lt_max_of_lt_right ?_
  rw [sub_pos]
  have hse_nonneg :=
    symbioticExampleSystem.sinrSE_vec_nonneg symbioticExampleW symbioticExampleF k
  have hlt := symbioticExample_sinrSE_lt_sinrSU k
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

/-- Every beam achieves a terrestrial secrecy rate strictly greater than `2`, hence exceeding the
threshold `qTU k = 1`. -/
theorem symbioticExample_two_lt_secrecyRateTU (k : Fin 2) :
    2 < symbioticExampleSystem.secrecyRateTU_posPart symbioticExampleW symbioticExampleF k := by
  rw [SatTerrSystem.secrecyRateTU_posPart_def]
  refine lt_max_of_lt_right ?_
  have hte_pos :
      0 < 1 + symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF k := by
    linarith [symbioticExampleSystem.sinrTE_vec_nonneg symbioticExampleW symbioticExampleF k]
  have hratio := symbioticExample_four_mul_one_add_sinrTE_lt_one_add_sinrTU k
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  have hmul :
      Real.logb 2
          (4 * (1 + symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF k)) =
        2 + Real.logb 2
          (1 + symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF k) := by
    rw [Real.logb_mul (by norm_num) hte_pos.ne', hlog4]
  have hlt :
      Real.logb 2
          (4 * (1 + symbioticExampleSystem.sinrTE_vec symbioticExampleW symbioticExampleF k)) <
        Real.logb 2
          (1 + symbioticExampleSystem.sinrTU_vec symbioticExampleW symbioticExampleF k) :=
    Real.logb_lt_logb one_lt_two (by positivity) hratio
  linarith

/-- Every beam achieves a strictly positive terrestrial secrecy rate
`secrecyRateTU_posPart > 0`. -/
theorem symbioticExample_secrecyRateTU_pos :
    ∀ k : Fin 2,
      0 < symbioticExampleSystem.secrecyRateTU_posPart symbioticExampleW symbioticExampleF k := by
  intro k
  linarith [symbioticExample_two_lt_secrecyRateTU k]

/-- The explicit beamforming pair `(symbioticExampleW, symbioticExampleF)` is feasible for the
cooperative beamforming problem `FeasibleP1` on `symbioticExampleSystem`. -/
theorem symbioticExample_feasibleP1 :
    symbioticExampleSystem.FeasibleP1 symbioticExampleW symbioticExampleF := by
  rw [SatTerrSystem.feasibleP1_def]
  refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · have h2 := symbioticExample_two_lt_secrecyRateTU k
    have hq : symbioticExampleSystem.qTU k = 1 := rfl
    linarith
  · rw [symbioticExample_sat_power_eq]
    norm_num [symbioticExampleSystem]
  · rw [symbioticExample_bs_power_eq k]
    norm_num [symbioticExampleSystem]

/-- The sum satellite secrecy rate objective `objP1` is strictly positive at
`(symbioticExampleW, symbioticExampleF)`. -/
theorem symbioticExample_objP1_pos :
    0 < symbioticExampleSystem.objP1 symbioticExampleW symbioticExampleF := by
  rw [SatTerrSystem.objP1_def, Fin.sum_univ_two]
  linarith [symbioticExample_secrecyRateSU_pos 0, symbioticExample_secrecyRateSU_pos 1]

/-- On `(symbioticExampleW, symbioticExampleF)`, the untruncated trace-form sum satellite secrecy
rate agrees with `objP1` and is strictly positive. -/
theorem symbioticExample_sumSecrecyRateSU_trace_eq_objP1 :
    symbioticExampleSystem.sumSecrecyRateSU_trace
        (fun i ↦ channelMat (symbioticExampleW i))
        (fun j ↦ channelMat (symbioticExampleF j)) =
      symbioticExampleSystem.objP1 symbioticExampleW symbioticExampleF := by
  rw [SatTerrSystem.sumSecrecyRateSU_trace_def, SatTerrSystem.objP1_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact symbioticExampleSystem.secrecyRateSU_trace_eq_posPart_of_le
    (symbioticExample_sinrSE_lt_sinrSU k).le

/-- Capstone intended-domain joint non-vacuity theorem: there exist a non-degenerate `2`-beam,
`2`-antenna satellite-terrestrial system and beamforming vectors jointly satisfying positive
secrecy thresholds and power budgets, `FeasibleP1`, strictly positive SU and TU secrecy rates in
every beam, strictly positive sum objective `objP1`, and rank-one outer-product covariance
matrices. -/
theorem symbioticExample_joint_nonvacuity :
    ∃ (sys : SatTerrSystem 2 2) (w f : Fin 2 → (Fin 2 → ℂ)),
      (∀ k i : Fin 2, sys.hSU k i ≠ 0 ∧ sys.hTU k i ≠ 0 ∧ sys.hE k i ≠ 0 ∧
        sys.gSU k i ≠ 0 ∧ sys.gTU k i ≠ 0 ∧ sys.gE k i ≠ 0) ∧
      (∀ k : Fin 2, 0 < sys.qTU k) ∧
      0 < sys.pSat ∧ 0 < sys.pBS ∧
      sys.FeasibleP1 w f ∧
      (∀ k : Fin 2, 0 < sys.secrecyRateSU_posPart w f k) ∧
      (∀ k : Fin 2, 0 < sys.secrecyRateTU_posPart w f k) ∧
      0 < sys.objP1 w f ∧
      (∀ k : Fin 2, (channelMat (w k)).rank = 1 ∧ (channelMat (f k)).rank = 1) :=
  ⟨symbioticExampleSystem, symbioticExampleW, symbioticExampleF,
    symbioticExample_channel_entries_ne_zero,
    symbioticExample_qTU_pos_forall,
    symbioticExample_powerBudgets_pos.1,
    symbioticExample_powerBudgets_pos.2,
    symbioticExample_feasibleP1,
    symbioticExample_secrecyRateSU_pos,
    symbioticExample_secrecyRateTU_pos,
    symbioticExample_objP1_pos,
    symbioticExample_beamformer_rank_one⟩

/-! ### Joint Non-Vacuity of Convex Subproblems P2 and P3 -/

/-- The rank-one covariance matrices induced by `(symbioticExampleW, symbioticExampleF)` are
jointly feasible for `FeasibleP2` and `FeasibleP3` at a strictly positive objective value. -/
theorem symbioticExample_feasibleP2_and_feasibleP3 :
    ∃ (sys : SatTerrSystem 2 2) (tp : TaylorPoint 2) (phiCirc : ℝ)
      (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (vars : ExpVars 2),
      sys.FeasibleP2 tp W F vars ∧
      sys.FeasibleP3 tp phiCirc W F vars ∧
      0 < phiCirc ∧
      0 < objP2 vars ∧
      (∀ k : Fin 2, (W k).rank = 1 ∧ (F k).rank = 1) := by
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ channelMat (symbioticExampleW i)
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ channelMat (symbioticExampleF k)
  let tp := symbioticExampleSystem.exactTaylorPoint W F
  let vars := symbioticExampleSystem.exactExpVars W F
  have hWpsd : ∀ i, (W i).PosSemidef := fun i ↦ channelMat_posSemidef (symbioticExampleW i)
  have hFpsd : ∀ k, (F k).PosSemidef := fun k ↦ channelMat_posSemidef (symbioticExampleF k)
  have hpSat : ∑ k, (W k).trace.re ≤ symbioticExampleSystem.pSat := by
    simpa only [W, traceRe_channelMat_self] using symbioticExample_feasibleP1.2.1
  have hpBS : ∀ k, (F k).trace.re ≤ symbioticExampleSystem.pBS := fun k ↦ by
    simpa only [F, traceRe_channelMat_self] using symbioticExample_feasibleP1.2.2 k
  have hqTU : ∀ k, symbioticExampleSystem.qTU k ≤
      symbioticExampleSystem.secrecyRateTU_trace W F k := fun k ↦ by
    rw [symbioticExampleSystem.secrecyRateTU_trace_eq_posPart_of_le]
    · exact symbioticExample_feasibleP1.1 k
    · have h4 := symbioticExample_four_mul_one_add_sinrTE_lt_one_add_sinrTU k
      have hte := symbioticExampleSystem.sinrTE_vec_nonneg symbioticExampleW symbioticExampleF k
      linarith
  have hP2 : symbioticExampleSystem.FeasibleP2 tp W F vars :=
    symbioticExampleSystem.exactExpVars_feasibleP2 hWpsd hFpsd hpSat hpBS hqTU
  have hobj_pos : 0 < objP2 vars := by
    rw [show vars = symbioticExampleSystem.exactExpVars W F from rfl,
      symbioticExampleSystem.objP2_exactExpVars_eq hWpsd hFpsd,
      symbioticExample_sumSecrecyRateSU_trace_eq_objP1]
    exact mul_pos (Real.log_pos one_lt_two) symbioticExample_objP1_pos
  have hP3 : symbioticExampleSystem.FeasibleP3 tp (objP2 vars) W F vars := by
    rw [symbioticExampleSystem.feasibleP3_def]
    exact ⟨hP2, le_rfl⟩
  exact ⟨symbioticExampleSystem, tp, objP2 vars, W, F, vars,
    hP2, hP3, hobj_pos, hobj_pos, symbioticExample_beamformer_rank_one⟩

/-! ### Joint Non-Vacuity of Section V MRT-AN Benchmark Problems P4 and P5 -/

/-- Non-degenerate 2-beam, 3-antenna system for the benchmark MRT + null-space AN scheme. -/
def symbioticExampleSystemAN : SatTerrSystem 2 3 where
  hSU := ![![6, 5], ![6, -4]]
  hTU := ![![3, -1], ![4, 1]]
  hE := ![![4, -3], ![5, 3]]
  gSU := ![![4, -1, 0], ![5, 1, 0]]
  gTU := ![![7, 6, 0], ![7, -5, 0]]
  gE := ![![5, -3, 4], ![6, 3, 4]]
  qTU := fun _ ↦ 1
  pSat := 8
  pBS := 4

/-- Interior base-station power-splitting factors $\ell_k = 1/2 \in (0, 1)$ for the benchmark
witness. -/
noncomputable def symbioticExampleEll : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Nonzero null-space artificial-noise vectors orthogonal to $\mathbf{g}_{tu,k}$ and
$\mathbf{g}_{su,k}$ in each cell. -/
def symbioticExampleANVec : Fin 2 → (Fin 3 → ℂ) := fun _ ↦ ![0, 0, 1]

private lemma normSq_mrtBeamformer_dot {N M : ℕ} (sys : SatTerrSystem N M)
    (g : Fin M → ℂ) {k : Fin N} (hg : sys.gTU k ≠ 0) :
    Complex.normSq (star g ⬝ᵥ sys.mrtBeamformer k) =
      Complex.normSq (star g ⬝ᵥ sys.gTU k) / vecNorm (sys.gTU k) ^ 2 := by
  rw [SatTerrSystem.mrtBeamformer_def, dotProduct_smul, smul_eq_mul, map_mul, map_div₀, map_one,
    Complex.normSq_ofReal]
  have hnorm_ne : vecNorm (sys.gTU k) ≠ 0 :=
    (vecNorm_eq_zero_iff (sys.gTU k)).not.mpr hg
  have hsq : vecNorm (sys.gTU k) * vecNorm (sys.gTU k) = vecNorm (sys.gTU k) ^ 2 := by ring
  rw [hsq, div_mul_eq_mul_div, one_mul]

private lemma sum_fin3_real (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma sum_fin3_complex (f : Fin 3 → ℂ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- Joint intended-domain non-vacuity for the Section V MRT-AN benchmark problems $\mathcal{P}4$
and $\mathcal{P}5$: with interior power-splitting $\ell_k = 1/2 \in (0, 1)$ and nonzero
null-space artificial noise `symbioticExampleANVec k ≠ 0`, both `IsNullSpaceAN`, strictly
positive eavesdropper AN leakage, `FeasibleP4`, and `FeasibleP5` hold simultaneously with
strictly positive SU and TU secrecy rates. -/
theorem symbioticExampleAN_joint_nonvacuity :
    ∃ (sys : SatTerrSystem 2 3) (w : Fin 2 → (Fin 2 → ℂ)) (ell : Fin 2 → ℝ)
      (anVec : Fin 2 → (Fin 3 → ℂ)) (tp : TaylorPointAN 2) (vars : ExpVarsAN 2),
      (∀ k : Fin 2, 0 < ell k ∧ ell k < 1) ∧
      (∀ k : Fin 2, anVec k ≠ 0 ∧ sys.IsNullSpaceAN k (anVec k)) ∧
      (∀ k : Fin 2, 0 < sys.anLeakageEve ell (fun j ↦ anCovMat (anVec j)) k) ∧
      sys.FeasibleP4 w ell anVec ∧
      (∀ k : Fin 2, 0 < sys.secrecyRateSU_an_vec w ell anVec k) ∧
      (∀ k : Fin 2, 0 < sys.secrecyRateTU_an_vec w ell anVec k) ∧
      0 < sys.objP4 w ell anVec ∧
      sys.FeasibleP5 tp (fun j ↦ anCovMat (anVec j)) (fun i ↦ channelMat (w i)) ell vars ∧
      0 < objP5 vars := by
  let sys := symbioticExampleSystemAN
  let w := symbioticExampleW
  let ell := symbioticExampleEll
  let anVec := symbioticExampleANVec
  let anCov := fun j ↦ anCovMat (anVec j)
  let W := fun i ↦ channelMat (w i)
  let tp := sys.exactTaylorPointAN W ell anCov
  let vars := sys.exactExpVarsAN W ell anCov
  have hgTU_ne : ∀ k : Fin 2, sys.gTU k ≠ 0 := by
    intro k h
    have h0 := congrFun h 0
    fin_cases k <;> norm_num [sys, symbioticExampleSystemAN] at h0
  have hgTU_sq :
      vecNorm (sys.gTU 0) ^ 2 = 85 ∧ vecNorm (sys.gTU 1) ^ 2 = 74 := by
    constructor <;>
      · rw [vecNorm_sq, sum_fin3_real]
        norm_num [sys, symbioticExampleSystemAN, Complex.normSq]
  have hnull : ∀ k : Fin 2, anVec k ≠ 0 ∧ sys.IsNullSpaceAN k (anVec k) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h2 := congrFun h 2
      norm_num [anVec, symbioticExampleANVec] at h2
    · fin_cases k <;>
        · rw [dotProduct, sum_fin3_complex]
          norm_num [sys, symbioticExampleSystemAN, anVec, symbioticExampleANVec]
    · fin_cases k <;>
        · rw [dotProduct, sum_fin3_complex]
          norm_num [sys, symbioticExampleSystemAN, anVec, symbioticExampleANVec]
  have hleak : ∀ k : Fin 2, 0 < sys.anLeakageEve ell anCov k := by
    intro k
    rw [SatTerrSystem.anLeakageEve_def]
    simp only [anCov, anCovMat_def, SatTerrSystem.matGE_def, traceRe_channelMat, dotProduct,
      sum_fin3_complex]
    fin_cases k <;>
      norm_num [sys, symbioticExampleSystemAN, ell, symbioticExampleEll,
        anVec, symbioticExampleANVec, Complex.normSq]
  have hsinrSU :
      sys.sinrSU_an_vec w ell 0 = 10285 / 9553 ∧
        sys.sinrSU_an_vec w ell 1 = 7400 / 10828 := by
    constructor
    · rw [SatTerrSystem.sinrSU_an_vec_def, fin2_sum_erase_zero,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 0), hgTU_sq.1]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
    · rw [SatTerrSystem.sinrSU_an_vec_def, fin2_sum_erase_one,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 1), hgTU_sq.2]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
  have hsinrSE :
      sys.sinrSE_an_vec w ell anVec 0 = 85 / 3723 ∧
        sys.sinrSE_an_vec w ell anVec 1 = 296 / 3974 := by
    constructor
    · rw [SatTerrSystem.sinrSE_an_vec_def, fin2_sum_erase_zero,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 0), hgTU_sq.1]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        anVec, symbioticExampleANVec, star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
    · rw [SatTerrSystem.sinrSE_an_vec_def, fin2_sum_erase_one,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 1), hgTU_sq.2]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        anVec, symbioticExampleANVec, star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
  have hsinrTU :
      sys.sinrTU_an_vec w ell 0 = 170 / 14 ∧
        sys.sinrTU_an_vec w ell 1 = 148 / 14 := by
    constructor
    · rw [SatTerrSystem.sinrTU_an_vec_def,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 0), hgTU_sq.1]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
    · rw [SatTerrSystem.sinrTU_an_vec_def,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 1), hgTU_sq.2]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
  have hsinrTE :
      sys.sinrTE_an_vec w ell anVec 0 = 578 / 3230 ∧
        sys.sinrTE_an_vec w ell anVec 1 = 1458 / 2812 := by
    constructor
    · rw [SatTerrSystem.sinrTE_an_vec_def,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 0), hgTU_sq.1]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        anVec, symbioticExampleANVec, star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
    · rw [SatTerrSystem.sinrTE_an_vec_def,
        normSq_mrtBeamformer_dot sys _ (hgTU_ne 1), hgTU_sq.2]
      simp only [dotProduct, Fin.sum_univ_two, sum_fin3_complex, Pi.star_apply]
      norm_num [sys, symbioticExampleSystemAN, w, symbioticExampleW, ell, symbioticExampleEll,
        anVec, symbioticExampleANVec, star_neg, star_ofNat, star_zero, star_one, Complex.normSq]
  have hsu_pos : ∀ k : Fin 2, 0 < sys.secrecyRateSU_an_vec w ell anVec k := by
    intro k
    rw [SatTerrSystem.secrecyRateSU_an_vec_def, sub_pos]
    match k with
    | 0 =>
      rw [hsinrSU.1, hsinrSE.1]
      exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    | 1 =>
      rw [hsinrSU.2, hsinrSE.2]
      exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  have htu_gt_two : ∀ k : Fin 2, 2 < sys.secrecyRateTU_an_vec w ell anVec k := by
    intro k
    rw [SatTerrSystem.secrecyRateTU_an_vec_def]
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
    match k with
    | 0 =>
      rw [hsinrTU.1, hsinrTE.1]
      have hmul :
          Real.logb 2 (4 * (1 + (578 / 3230 : ℝ))) =
            2 + Real.logb 2 (1 + (578 / 3230 : ℝ)) := by
        rw [Real.logb_mul (by norm_num) (by norm_num), hlog4]
      have hlt :
          Real.logb 2 (4 * (1 + (578 / 3230 : ℝ))) <
            Real.logb 2 (1 + (170 / 14 : ℝ)) :=
        Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
      linarith
    | 1 =>
      rw [hsinrTU.2, hsinrTE.2]
      have hmul :
          Real.logb 2 (4 * (1 + (1458 / 2812 : ℝ))) =
            2 + Real.logb 2 (1 + (1458 / 2812 : ℝ)) := by
        rw [Real.logb_mul (by norm_num) (by norm_num), hlog4]
      have hlt :
          Real.logb 2 (4 * (1 + (1458 / 2812 : ℝ))) <
            Real.logb 2 (1 + (148 / 14 : ℝ)) :=
        Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
      linarith
  have hP4 : sys.FeasibleP4 w ell anVec := by
    rw [SatTerrSystem.feasibleP4_def]
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · have h2 := htu_gt_two k
      have hq : sys.qTU k = 1 := rfl
      linarith
    · rw [symbioticExample_sat_power_eq]
      norm_num [sys, symbioticExampleSystemAN]
    · norm_num [ell, symbioticExampleEll]
  have hobj4_pos : 0 < sys.objP4 w ell anVec := by
    rw [SatTerrSystem.objP4_def, Fin.sum_univ_two]
    linarith [hsu_pos 0, hsu_pos 1]
  have hP5 : sys.FeasibleP5 tp anCov W ell vars := by
    rw [SatTerrSystem.feasibleP5_def]
    have hWpsd : ∀ i, (W i).PosSemidef := fun i ↦ channelMat_posSemidef (w i)
    have hsuDen_pos : ∀ k, 0 < sys.suDenTraceAN W ell k := fun k ↦
      lt_of_lt_of_le zero_lt_one
        (sys.suDenTraceAN_ge_one hWpsd (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN]))
    have hsuNum_pos : ∀ k, 0 < sys.suNumTraceAN W ell k := fun k ↦
      lt_of_lt_of_le (hsuDen_pos k) (sys.suNumTraceAN_ge_suDenTraceAN hWpsd k)
    have hseDen_pos : ∀ k, 0 < sys.seDenTraceAN W ell anCov k := fun k ↦
      lt_of_lt_of_le zero_lt_one
        (sys.seDenTraceAN_ge_one hWpsd (by norm_num [ell, symbioticExampleEll])
          (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN])
          (anCovMat_posSemidef (anVec k)))
    have hseNum_pos : ∀ k, 0 < sys.seNumTraceAN W ell anCov k := fun k ↦
      lt_of_lt_of_le (hseDen_pos k) (sys.seNumTraceAN_ge_seDenTraceAN hWpsd k)
    have htuDen_pos : 0 < sys.tuDenTraceAN W :=
      lt_of_lt_of_le zero_lt_one (sys.tuDenTraceAN_ge_one hWpsd)
    have htuNum_pos : ∀ k, 0 < sys.tuNumTraceAN W ell k := fun k ↦
      lt_of_lt_of_le htuDen_pos
        (sys.tuNumTraceAN_ge_tuDenTraceAN (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN]))
    have hteDen_pos : ∀ k, 0 < sys.teDenTraceAN W ell anCov k := fun k ↦
      lt_of_lt_of_le zero_lt_one
        (sys.teDenTraceAN_ge_one hWpsd (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN])
          (anCovMat_posSemidef (anVec k)))
    have hteNum_pos : ∀ k, 0 < sys.teNumTraceAN W ell anCov k := fun k ↦
      lt_of_lt_of_le (hteDen_pos k)
        (sys.teNumTraceAN_ge_teDenTraceAN (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN]))
    refine ⟨hWpsd, ?_, fun k ↦ by norm_num [ell, symbioticExampleEll],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [W, traceRe_channelMat_self] using hP4.2.1
    · intro k
      have htu_tr : sys.qTU k ≤ sys.secrecyRateTU_an_trace W ell anCov k := by
        rw [← sys.secrecyRateTU_an_vec_eq_trace w anVec
          (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN])]
        exact hP4.1 k
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      have hlogbe : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
        rw [Real.logb, Real.log_exp, one_div]
      rw [hlogbe, div_inv_eq_mul]
      simp only [vars, SatTerrSystem.exactExpVarsAN_def]
      rw [← sys.teNumTraceAN_eq_seNumTraceAN W ell anCov k]
      have hk := mul_le_mul_of_nonneg_left htu_tr hlog2_pos.le
      have hrate :
          Real.log 2 * sys.secrecyRateTU_an_trace W ell anCov k =
            Real.log (sys.tuNumTraceAN W ell k) - Real.log (sys.tuDenTraceAN W) -
              (Real.log (sys.teNumTraceAN W ell anCov k) -
                Real.log (sys.teDenTraceAN W ell anCov k)) := by
        rw [SatTerrSystem.secrecyRateTU_an_trace_def, Real.logb, Real.logb,
          Real.log_div (htuNum_pos k).ne' htuDen_pos.ne',
          Real.log_div (hteNum_pos k).ne' (hteDen_pos k).ne']
        field_simp [hlog2_ne]
      linarith
    · intro k
      simp only [vars, SatTerrSystem.exactExpVarsAN_def, Real.exp_log (hsuNum_pos k), le_refl]
    · intro k
      simp only [vars, tp, SatTerrSystem.exactExpVarsAN_def, SatTerrSystem.exactTaylorPointAN_def,
        sub_self, zero_add, mul_one, Real.exp_log (hsuDen_pos k), le_refl]
    · intro k
      simp only [vars, tp, SatTerrSystem.exactExpVarsAN_def, SatTerrSystem.exactTaylorPointAN_def,
        sub_self, zero_add, mul_one, Real.exp_log (hseNum_pos k), le_refl]
    · intro k
      simp only [vars, SatTerrSystem.exactExpVarsAN_def, Real.exp_log (hseDen_pos k), le_refl]
    · intro k
      simp only [vars, SatTerrSystem.exactExpVarsAN_def, Real.exp_log (htuNum_pos k), le_refl]
    · intro k
      simp only [vars, tp, SatTerrSystem.exactExpVarsAN_def, SatTerrSystem.exactTaylorPointAN_def,
        sub_self, zero_add, mul_one, Real.exp_log htuDen_pos, le_refl]
    · intro k
      simp only [vars, SatTerrSystem.exactExpVarsAN_def, Real.exp_log (hteDen_pos k), le_refl]
  have hobj5_pos : 0 < objP5 vars := by
    have hWpsd : ∀ i, (W i).PosSemidef := fun i ↦ channelMat_posSemidef (w i)
    have hsuDen_pos : ∀ k, 0 < sys.suDenTraceAN W ell k := fun k ↦
      lt_of_lt_of_le zero_lt_one
        (sys.suDenTraceAN_ge_one hWpsd (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN]))
    have hsuNum_pos : ∀ k, 0 < sys.suNumTraceAN W ell k := fun k ↦
      lt_of_lt_of_le (hsuDen_pos k) (sys.suNumTraceAN_ge_suDenTraceAN hWpsd k)
    have hseDen_pos : ∀ k, 0 < sys.seDenTraceAN W ell anCov k := fun k ↦
      lt_of_lt_of_le zero_lt_one
        (sys.seDenTraceAN_ge_one hWpsd (by norm_num [ell, symbioticExampleEll])
          (by norm_num [ell, symbioticExampleEll])
          (by norm_num [sys, symbioticExampleSystemAN])
          (anCovMat_posSemidef (anVec k)))
    have hseNum_pos : ∀ k, 0 < sys.seNumTraceAN W ell anCov k := fun k ↦
      lt_of_lt_of_le (hseDen_pos k) (sys.seNumTraceAN_ge_seDenTraceAN hWpsd k)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    have heq :
        objP5 vars = Real.log 2 * sys.objP4 w ell anVec := by
      rw [objP5_def, SatTerrSystem.objP4_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sys.secrecyRateSU_an_vec_eq_trace w anVec
        (by norm_num [ell, symbioticExampleEll])
        (by norm_num [ell, symbioticExampleEll])
        (by norm_num [sys, symbioticExampleSystemAN])]
      dsimp only [vars, W, anCov]
      rw [SatTerrSystem.exactExpVarsAN_def, SatTerrSystem.secrecyRateSU_an_trace_def,
        Real.logb, Real.logb,
        Real.log_div (hsuNum_pos k).ne' (hsuDen_pos k).ne',
        Real.log_div (hseNum_pos k).ne' (hseDen_pos k).ne']
      field_simp [hlog2_ne]
      ring
    rw [heq]
    exact mul_pos hlog2_pos hobj4_pos
  exact ⟨sys, w, ell, anVec, tp, vars,
    fun k ↦ by norm_num [ell, symbioticExampleEll],
    hnull, hleak, hP4, hsu_pos, fun k ↦ by linarith [htu_gt_two k], hobj4_pos, hP5, hobj5_pos⟩

end Papers.arxiv_2206_02407
