module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14264.ApertureFourier
public import Papers.arxiv_2203_14264.PatternDesign

/-!
# Section IV: Multi-Mode CAP-MIMO Benchmark and Section IV-A Simulation Model

This module formalizes the continuous multi-user ($K = 2$), multi-mode ($N_F = 2$) CAP-MIMO
benchmark witness on the genuine 2D planar Lebesgue aperture `(planarAperture2D 1 1,
planarApertureMeasure 1 1)`, the exact simulation configuration and physical free-space dyadic
Green-tensor channel properties from Section IV-A of Zijian Zhang and Linglong Dai,
"Pattern-Division Multiplexing for Continuous-Aperture MIMO" (`arXiv:2203.14264v1`), and a
mode-index notation note, all proved under standard Lean axioms.

## Main declarations

- `numFourierModes_100`, `exists_multiUser_multiMode_capMimo_witness`: Exact $N_F = 2$ mode count
  for $\mathbf{N} = (1, 0, 0)$ and a non-degenerate $K = 2$-user, $N_F = 2$-mode CAP-MIMO witness
  on the continuous 2D planar aperture `(planarAperture2D 1 1, planarApertureMeasure 1 1)`
  achieving exact power feasibility, total power $2$, strictly positive sum-rate, and equality
  with the interference-free sum-rate upper bound.
- `simApertureLen`, `simApertureArea`, `simModeOrders`, `simImpedance`, `simFreq`, `simMaxPower`,
  `simNoiseVar`, `simNumSamples`, `simReceiverPositions`: Exact Section IV-A 8-receiver CAP-MIMO
  simulation parameters.
- `simApertureMeasure_real_eq`, `simNumFourierModes_eq_36`, `simModes_isOrthonormalModeSet`,
  `simReceiverPositions_z_eq_30`, `simReceiverPositions_z_ne_zero`,
  `simReceiverPositions_xy_abs`, `simReceiverPositions_injective`,
  `memLp_two_simFreeSpaceGreen`, `integrableOn_simFreeSpaceGreen`,
  `simChannelGainVec_freeSpaceGreen_eq_tsum`, `simPatternPower_eq_tsum`,
  `simIsPowerFeasible_reconstructOptPattern_iff`: Exact physical aperture area, $N_F = 36$ mode
  orthonormality, off-plane receiver separation, $L^2$ and `IntegrableOn` regularity of the
  free-space dyadic Green tensor, Corollary 1 and Corollary 2 continuous-discrete Fourier
  exactness, and $3N_F = 108$-dimensional pattern power feasibility equivalence.
- `errata_modeBox_symm_card_neq_36`, `errata_modeBox_symm_finset_card_eq`: Mode-index notation
  comparison between symmetric unhalved boxes $\{-N_i, \dots, N_i\}$ and the reserved box
  `modeBox3D` of cardinality $(N_x + 1)(N_y + 1)(N_z + 1) = 36$.

## Source correspondence

- Section IV, multi-mode orthogonal Fourier multiplexing benchmark:
  `numFourierModes_100`, `exists_multiUser_multiMode_capMimo_witness`.
- Section IV-A (`CAP-MIMO-conference.tex`, lines 406–414, Eq. (29)): `simApertureLen`,
  `simApertureArea`, `simModeOrders`, `simImpedance`, `simFreq`, `simMaxPower`, `simNoiseVar`,
  `simNumSamples`, `simReceiverPositions`, `simApertureMeasure_real_eq`,
  `simNumFourierModes_eq_36`, `simModes_isOrthonormalModeSet`, `memLp_two_simFreeSpaceGreen`,
  `integrableOn_simFreeSpaceGreen`, `simChannelGainVec_freeSpaceGreen_eq_tsum`.

## Formalization Notes

- **Section III-B.3 / Section IV-A mode-index notation (`CAP-MIMO-conference.tex`, line 379 vs.
  lines 293, 392, 412)**: Line 379 writes $\mathbf{n} \in \{-N_x, \dots, N_x\} \times
  \{-N_y, \dots, N_y\} \times \{-N_z, \dots, N_z\}$ instead of
  $\{\lfloor -N_i / 2 \rfloor, \dots, \lfloor N_i / 2 \rfloor\}$ from line 293, whereas lines 392
  and 412 state $N_F = (N_x + 1)(N_y + 1)(N_z + 1) = 36$ (and not $(2N_x+1)(2N_y+1)(2N_z+1) =
  121$); recorded in `errata_modeBox_symm_card_neq_36` and `errata_modeBox_symm_finset_card_eq`.
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix Set Filter
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Papers.arxiv_2203_14264

/-! ### Continuous Multi-User, Multi-Mode CAP-MIMO Benchmark Witness -/

/-- Exact total Fourier mode count $N_F = (1 + 1)(0 + 1)(0 + 1) = 2$ for $\mathbf{N} = (1, 0, 0)$.
-/
theorem numFourierModes_100 : numFourierModes ![1, 0, 0] = 2 := by
  rw [numFourierModes_apply]
  rfl

private theorem mem_modeBox3D_100_iff (n : Fin 3 → ℤ) :
    n ∈ modeBox3D ![1, 0, 0] ↔ n = ![-1, 0, 0] ∨ n = 0 := by
  rw [mem_modeBox3D_iff]
  have h1_lo : ⌊-((1 : ℕ) : ℚ) / 2⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  have h1_hi : ⌊((1 : ℕ) : ℚ) / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have h0_lo : ⌊-((0 : ℕ) : ℚ) / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have h0_hi : ⌊((0 : ℕ) : ℚ) / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    change n 0 ∈ modeRange1D 1 at h0
    change n 1 ∈ modeRange1D 0 at h1
    change n 2 ∈ modeRange1D 0 at h2
    rw [mem_modeRange1D_iff, h1_lo, h1_hi] at h0
    rw [mem_modeRange1D_iff, h0_lo, h0_hi] at h1 h2
    have hn0 : n 0 = -1 ∨ n 0 = 0 := by omega
    rcases hn0 with hn0 | hn0
    · left
      ext i
      fin_cases i
      · exact hn0
      · change n 1 = 0; omega
      · change n 2 = 0; omega
    · right
      ext i
      fin_cases i
      · exact hn0
      · change n 1 = 0; omega
      · change n 2 = 0; omega
  · rintro (rfl | rfl) i
    · fin_cases i
      · change (-1 : ℤ) ∈ modeRange1D 1
        rw [mem_modeRange1D_iff, h1_lo, h1_hi]; omega
      · change (0 : ℤ) ∈ modeRange1D 0
        rw [mem_modeRange1D_iff, h0_lo, h0_hi]; omega
      · change (0 : ℤ) ∈ modeRange1D 0
        rw [mem_modeRange1D_iff, h0_lo, h0_hi]; omega
    · fin_cases i
      · change (0 : ℤ) ∈ modeRange1D 1
        rw [mem_modeRange1D_iff, h1_lo, h1_hi]; omega
      · change (0 : ℤ) ∈ modeRange1D 0
        rw [mem_modeRange1D_iff, h0_lo, h0_hi]; omega
      · change (0 : ℤ) ∈ modeRange1D 0
        rw [mem_modeRange1D_iff, h0_lo, h0_hi]; omega

private theorem unpackFourierVec_single_zero {N : Fin 3 → ℕ} {m : Fin 3 → ℤ}
    (hm : m ∈ modeBox3D N) (n : Fin 3 → ℤ) :
    unpackFourierVec N (EuclideanSpace.single (⟨m, hm⟩, (0 : Fin 3)) (1 : ℂ)) n =
      if n = m then EuclideanSpace.single (0 : Fin 3) (1 : ℂ) else 0 := by
  split_ifs with hnm
  · subst hnm
    rw [unpackFourierVec_of_mem N _ hm]
    ext i
    simp [EuclideanSpace.single]
  · by_cases hn : n ∈ modeBox3D N
    · rw [unpackFourierVec_of_mem N _ hn]
      ext i
      simp [EuclideanSpace.single, hnm]
    · rw [unpackFourierVec_of_notMem N _ hn]

private theorem reconstructOptPattern_single_zero {A_T : ℝ} {L : Fin 3 → ℝ} {N : Fin 3 → ℕ}
    {m : Fin 3 → ℤ} (hm : m ∈ modeBox3D N) (s : EuclideanSpace ℝ (Fin 3)) :
    truncatedPattern A_T L N
        (unpackFourierVec N (EuclideanSpace.single (⟨m, hm⟩, (0 : Fin 3)) (1 : ℂ))) s =
      fourierBasis3D A_T L m s • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) := by
  rw [truncatedPattern_def]
  have hsum :
      (∑ n ∈ modeBox3D N,
        fourierBasis3D A_T L n s •
          unpackFourierVec N (EuclideanSpace.single (⟨m, hm⟩, (0 : Fin 3)) (1 : ℂ)) n) =
        ∑ n ∈ modeBox3D N,
          if n = m then fourierBasis3D A_T L n s • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
          else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [unpackFourierVec_single_zero hm n]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' (modeBox3D N) m
    (fun n ↦ fourierBasis3D A_T L n s • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

/-- **Continuous $K = 2$-User, $N_F = 2$-Mode CAP-MIMO Benchmark Witness**:
On the genuine continuous 2D planar aperture `planarAperture2D 1 1` equipped with 2D Lebesgue
surface measure `planarApertureMeasure 1 1`, the $N_F = 2$ modes in `modeBox3D ![1, 0, 0]` are
orthonormal, and there exist multi-user channels $\mathbf{G}_0, \mathbf{G}_1$ and vectorized
Fourier patterns $\mathbf{W} \in (\mathbb{C}^{3N_F})^2$ whose reconstructed continuous patterns
$\bm{\theta}$ are power-feasible with exact total transmit power $2$, achieve strictly positive
sum-rate, and attain the interference-free sum-rate upper bound. -/
theorem exists_multiUser_multiMode_capMimo_witness :
    let S_T := planarAperture2D 1 1
    let μ := planarApertureMeasure 1 1
    let L : Fin 3 → ℝ := ![1, 1, 1]
    let N : Fin 3 → ℕ := ![1, 0, 0]
    numFourierModes N = 2 ∧
      IsOrthonormalModeSet μ S_T 1 L (modeBox3D N : Set (Fin 3 → ℤ)) ∧
      ∃ (G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
        (W : Fin 2 → FourierVec N),
        let θ := reconstructOptPattern 1 L N W
        IsPowerFeasible μ S_T 2 θ ∧
          totalTransmitPower μ S_T θ = 2 ∧
          0 < sumRate μ S_T G θ 1 ∧
          sumRate μ S_T G θ 1 = interferenceFreeSumRate μ S_T G θ 1 := by
  dsimp only
  let S_T := planarAperture2D 1 1
  let μ := planarApertureMeasure 1 1
  let L : Fin 3 → ℝ := ![1, 1, 1]
  let N : Fin 3 → ℕ := ![1, 0, 0]
  have hOrtho : IsOrthonormalModeSet μ S_T 1 L (modeBox3D N : Set (Fin 3 → ℤ)) :=
    isOrthonormalModeSet_planarApertureMeasure_modeBox3D zero_lt_one zero_lt_one (by norm_num) 1 0
  refine ⟨numFourierModes_100, hOrtho, ?_⟩
  let n₀ : Fin 3 → ℤ := 0
  let n₁ : Fin 3 → ℤ := ![-1, 0, 0]
  have hn₀ : n₀ ∈ modeBox3D N := (mem_modeBox3D_100_iff n₀).mpr (Or.inr rfl)
  have hn₁ : n₁ ∈ modeBox3D N := (mem_modeBox3D_100_iff n₁).mpr (Or.inl rfl)
  have hn_ne : n₀ ≠ n₁ := by
    intro h
    have h0 := congrFun h 0
    change (0 : ℤ) = -1 at h0
    omega
  let modes : Fin 2 → Fin 3 → ℤ := ![n₀, n₁]
  have hmodes_mem : ∀ k : Fin 2, modes k ∈ modeBox3D N := fun k ↦ by
    fin_cases k
    · exact hn₀
    · exact hn₁
  have hmodes_inj : Function.Injective modes := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hn_ne
    · exact absurd hab.symm hn_ne
    · rfl
  let W : Fin 2 → FourierVec N :=
    fun k ↦ EuclideanSpace.single (⟨modes k, hmodes_mem k⟩, (0 : Fin 3)) (1 : ℂ)
  let G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun k s ↦ star (fourierBasis3D 1 L (modes k) s) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  refine ⟨G, W, ?_⟩
  let θ := reconstructOptPattern 1 L N W
  have hIntBasis : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D 1 L m s) * fourierBasis3D 1 L n s) S_T μ :=
    fun m _ n _ ↦ integrableOn_star_fourierBasis3D_mul μ S_T zero_lt_one L m n
  have hqcqp_pow : qcqpTotalPower N W = 2 := by
    rw [qcqpTotalPower_def, Fin.sum_univ_two]
    have h0 : ‖W 0‖ = 1 := by simp [W, PiLp.norm_single]
    have h1 : ‖W 1‖ = 1 := by simp [W, PiLp.norm_single]
    rw [h0, h1]
    norm_num
  have hpow : totalTransmitPower μ S_T θ = 2 := by
    rw [totalTransmitPower_reconstructOptPattern_eq_qcqpTotalPower μ S_T 1 L N W hOrtho hIntBasis,
      hqcqp_pow]
  have hfeas : IsPowerFeasible μ S_T 2 θ :=
    (isPowerFeasible_reconstructOptPattern_iff μ S_T 1 L N 2 W
      (measure_ne_top _ _) hOrtho hIntBasis).mpr (by rw [hqcqp_pow])
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hθ_eq (k : Fin 2) (s : EuclideanSpace ℝ (Fin 3)) :
      θ k s = fourierBasis3D 1 L (modes k) s • e₀ := by
    dsimp only [θ]
    rw [reconstructOptPattern_def]
    exact reconstructOptPattern_single_zero (hmodes_mem k) s
  have hgain (k j : Fin 2) : channelGainVec μ S_T (G k) (θ j) = if k = j then e₀ else 0 := by
    rw [channelGainVec_def]
    have hfun :
        (fun s ↦ matVecMul (G k s) (θ j s)) =
          fun s ↦
            (star (fourierBasis3D 1 L (modes k) s) * fourierBasis3D 1 L (modes j) s) • e₀ := by
      ext s i
      rw [hθ_eq j s]
      change (matVecMul (star (fourierBasis3D 1 L (modes k) s) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
        (fourierBasis3D 1 L (modes j) s • e₀)) i = _
      rw [matVecMul_smul_left, matVecMul_smul, matVecMul_one, smul_smul]
    rw [hfun, integral_smul_const, (isOrthonormalModeSet_def _ _ _ _ _).mp hOrtho
      (modes k) (hmodes_mem k) (modes j) (hmodes_mem j)]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : modes k ≠ modes j := fun h ↦ hkj (hmodes_inj h)
      simp [hkj, hne]
  have hif_eq : sumRate μ S_T G θ 1 = interferenceFreeSumRate μ S_T G θ 1 := by
    rw [sumRate_def, interferenceFreeSumRate_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine userRate_eq_interferenceFreeUserRate_of_ortho μ S_T G θ one_ne_zero k fun j hj ↦ ?_
    have hkj : k ≠ j := fun h ↦ (Finset.mem_erase.mp hj).1 h.symm
    rw [hgain k j, ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
  have hsum_val : interferenceFreeSumRate μ S_T G θ 1 = 2 := by
    rw [interferenceFreeSumRate_def, Fin.sum_univ_two]
    have hk (k : Fin 2) : interferenceFreeUserRate μ S_T G θ 1 k = 1 := by
      rw [interferenceFreeUserRate_def, alphaVec_def, hgain k k,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, he₀_norm]
      norm_num
    rw [hk 0, hk 1]
    norm_num
  have hpos : 0 < sumRate μ S_T G θ 1 := by
    rw [hif_eq, hsum_val]
    norm_num
  exact ⟨hfeas, hpow, hpos, hif_eq⟩

/-! ### Section IV-A Simulation Parameters and Physical Channel Exactness -/

/-- Square planar aperture side length $L_x = L_y = 0.5\;\mathrm{m}$. -/
@[nolint defsWithUnderscore]
def simApertureLen : ℝ := 0.5

theorem simApertureLen_def : simApertureLen = 0.5 := by rfl

theorem simApertureLen_pos : 0 < simApertureLen := by
  rw [simApertureLen_def]
  norm_num

/-- Physical transmit aperture surface area $A_{\mathrm{T}} = L_x L_y = 0.25\;\mathrm{m}^2$. -/
@[nolint defsWithUnderscore]
def simApertureArea : ℝ := 0.25

theorem simApertureArea_def : simApertureArea = 0.25 := by rfl

theorem simApertureArea_pos : 0 < simApertureArea := by
  rw [simApertureArea_def]
  norm_num

/-- Reserved 3D Fourier expansion truncation orders $(N_x, N_y, N_z) = (5, 5, 0)$. -/
@[nolint defsWithUnderscore]
def simModeOrders : Fin 3 → ℕ := ![5, 5, 0]

theorem simModeOrders_def : simModeOrders = ![5, 5, 0] := by rfl

/-- Free-space intrinsic wave impedance $Z_0 = 376.73\;\Omega$. -/
@[nolint defsWithUnderscore]
def simImpedance : ℝ := 376.73

theorem simImpedance_def : simImpedance = 376.73 := by rfl

theorem simImpedance_pos : 0 < simImpedance := by
  rw [simImpedance_def]
  norm_num

/-- Carrier frequency $f = 2.4\;\mathrm{GHz}$. -/
@[nolint defsWithUnderscore]
def simFreq : ℝ := 2.4e9

theorem simFreq_def : simFreq = 2.4e9 := by rfl

theorem simFreq_pos : 0 < simFreq := by
  rw [simFreq_def]
  norm_num

/-- Maximum total transmit power budget $P_{\mathrm{T}} = 10^{-4}\;\mathrm{A}^2$. -/
@[nolint defsWithUnderscore]
def simMaxPower : ℝ := 1e-4

theorem simMaxPower_def : simMaxPower = 1e-4 := by rfl

theorem simMaxPower_pos : 0 < simMaxPower := by
  rw [simMaxPower_def]
  norm_num

/-- Receiver noise variance $\sigma^2 = 5.6 \times 10^{-3}\;\mathrm{V}^2/\mathrm{m}^2$. -/
@[nolint defsWithUnderscore]
def simNoiseVar : ℝ := 5.6e-3

theorem simNoiseVar_def : simNoiseVar = 5.6e-3 := by rfl

theorem simNoiseVar_pos : 0 < simNoiseVar := by
  rw [simNoiseVar_def]
  norm_num

/-- Numerical quadrature sampling count $I_s = 1024$ for aperture integrals. -/
@[nolint defsWithUnderscore]
def simNumSamples : ℕ := 1024

theorem simNumSamples_def : simNumSamples = 1024 := by rfl

/-- Eight off-plane receiver positions at $(\pm 1, \pm 1, 30)\;\mathrm{m}$ and
$(\pm 5, \pm 5, 30)\;\mathrm{m}$. -/
@[nolint defsWithUnderscore]
def simReceiverPositions (k : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![
    ![1, 1, 30], ![1, -1, 30], ![-1, 1, 30], ![-1, -1, 30],
    ![5, 5, 30], ![5, -5, 30], ![-5, 5, 30], ![-5, -5, 30]
  ] k)

theorem simReceiverPositions_def (k : Fin 8) :
    simReceiverPositions k = WithLp.toLp 2 (![
      ![1, 1, 30], ![1, -1, 30], ![-1, 1, 30], ![-1, -1, 30],
      ![5, 5, 30], ![5, -5, 30], ![-5, 5, 30], ![-5, -5, 30]
    ] k) := by rfl

/-- All eight off-plane receivers have height $r_{k,z} = 30\;\mathrm{m}$. -/
theorem simReceiverPositions_z_eq_30 (k : Fin 8) : simReceiverPositions k 2 = 30 := by
  rw [simReceiverPositions_def]
  fin_cases k <;> rfl

/-- All eight off-plane receivers satisfy $r_{k,z} \neq 0$, remaining strictly separated from the
$xy$-plane transmit aperture. -/
theorem simReceiverPositions_z_ne_zero (k : Fin 8) : simReceiverPositions k 2 ≠ 0 := by
  rw [simReceiverPositions_z_eq_30 k]
  norm_num

/-- Horizontal coordinates of the eight receivers lie at $(\pm 1, \pm 1)$ or $(\pm 5, \pm 5)$. -/
theorem simReceiverPositions_xy_abs (k : Fin 8) :
    (|simReceiverPositions k 0| = 1 ∧ |simReceiverPositions k 1| = 1) ∨
      (|simReceiverPositions k 0| = 5 ∧ |simReceiverPositions k 1| = 5) := by
  rw [simReceiverPositions_def]
  fin_cases k <;> norm_num

/-- All eight simulation receiver positions are pairwise distinct. -/
theorem simReceiverPositions_injective : Function.Injective simReceiverPositions := by
  intro j k hjk
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hjk
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hjk
  rw [simReceiverPositions_def, simReceiverPositions_def] at h0 h1
  fin_cases j <;> fin_cases k <;> first | rfl | (dsimp at h0 h1; linarith)

/-- The genuine 2D Lebesgue measure of the simulation aperture equals $A_{\mathrm{T}} = 0.25$. -/
theorem simApertureMeasure_real_eq :
    (planarApertureMeasure simApertureLen simApertureLen).real
      (planarAperture2D simApertureLen simApertureLen) = simApertureArea := by
  rw [simApertureLen_def, simApertureArea_def,
    planarApertureMeasure_real_planarAperture2D (by norm_num) (by norm_num)]
  norm_num

/-- Total number of reserved Fourier expansion modes $N_F = (5+1)(5+1)(0+1) = 36$. -/
theorem simNumFourierModes_eq_36 : numFourierModes simModeOrders = 36 := by
  rw [simModeOrders_def]
  exact numFourierModes_sim_eq_36

/-- Dimension $3N_F = 108$ of the vectorized complex Fourier coefficient space `FourierVec`. -/
theorem simFourierVec_card_eq_108 : Fintype.card (FourierVecIdx simModeOrders) = 108 := by
  rw [card_fourierVecIdx, simNumFourierModes_eq_36]

/-- The $N_F = 36$ reserved modes `modeBox3D simModeOrders` form an orthonormal mode set on the
genuine 2D Lebesgue planar aperture `(planarAperture2D simApertureLen simApertureLen,
planarApertureMeasure simApertureLen simApertureLen)` for every thickness parameter $L_z \in
\mathbb{R}$. -/
theorem simModes_isOrthonormalModeSet (L_z : ℝ) :
    IsOrthonormalModeSet
      (planarApertureMeasure simApertureLen simApertureLen)
      (planarAperture2D simApertureLen simApertureLen)
      simApertureArea ![simApertureLen, simApertureLen, L_z]
      (modeBox3D simModeOrders : Set (Fin 3 → ℤ)) := by
  rw [simApertureLen_def, simApertureArea_def, simModeOrders_def]
  exact isOrthonormalModeSet_planarApertureMeasure_modeBox3D
    (by norm_num) (by norm_num) (by norm_num) 5 5

/-- For every wavenumber $\kappa \in \mathbb{R}$ and every receiver $k \in \{0, \dots, 7\}$, the
physical free-space dyadic Green tensor $\mathbf{G}(\mathbf{r}_k, \cdot)$ lies in $L^2$ on the
simulation planar aperture. -/
theorem memLp_two_simFreeSpaceGreen (κ : ℝ) (k : Fin 8) :
    MemLp (fun s ↦ freeSpaceGreen κ simImpedance (simReceiverPositions k) s) 2
      ((planarApertureMeasure simApertureLen simApertureLen).restrict
        (planarAperture2D simApertureLen simApertureLen)) :=
  memLp_two_freeSpaceGreen_planarAperture2D κ simImpedance simApertureLen simApertureLen
    (simReceiverPositions_z_ne_zero k)

/-- For every wavenumber $\kappa \in \mathbb{R}$ and every receiver $k \in \{0, \dots, 7\}$, the
physical free-space dyadic Green tensor $\mathbf{G}(\mathbf{r}_k, \cdot)$ is integrable on the
simulation planar aperture. -/
theorem integrableOn_simFreeSpaceGreen (κ : ℝ) (k : Fin 8) :
    IntegrableOn (fun s ↦ freeSpaceGreen κ simImpedance (simReceiverPositions k) s)
      (planarAperture2D simApertureLen simApertureLen)
      (planarApertureMeasure simApertureLen simApertureLen) :=
  integrableOn_freeSpaceGreen_planarAperture2D κ simImpedance simApertureLen simApertureLen
    (simReceiverPositions_z_ne_zero k)

/-- **Continuous-discrete electromagnetic wave transformation for all 8 off-plane receivers**:
For any wavenumber $\kappa \in \mathbb{R}$, thickness parameter $L_z \in \mathbb{R}$, receiver
$k \in \{0, \dots, 7\}$, and $L^2$ transmit pattern $\bm{\theta}_j$, the physical channel gain
integral over `planarAperture2D simApertureLen simApertureLen` equals its 2D spatial Fourier
series expansion. -/
theorem simChannelGainVec_freeSpaceGreen_eq_tsum (κ L_z : ℝ) (k : Fin 8)
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_j 2
      ((planarApertureMeasure simApertureLen simApertureLen).restrict
        (planarAperture2D simApertureLen simApertureLen))) :
    channelGainVec
        (planarApertureMeasure simApertureLen simApertureLen)
        (planarAperture2D simApertureLen simApertureLen)
        (fun s ↦ freeSpaceGreen κ simImpedance (simReceiverPositions k) s) θ_j =
      ∑' n : {n : Fin 3 → ℤ // n 2 = 0},
        matVecMul
          (greenFourierCoeff
            (planarApertureMeasure simApertureLen simApertureLen)
            (planarAperture2D simApertureLen simApertureLen)
            simApertureArea ![simApertureLen, simApertureLen, L_z]
            (fun s ↦ freeSpaceGreen κ simImpedance (simReceiverPositions k) s) n.1)
          (fourierProj3D
            (planarApertureMeasure simApertureLen simApertureLen)
            (planarAperture2D simApertureLen simApertureLen)
            simApertureArea ![simApertureLen, simApertureLen, L_z] θ_j n.1) := by
  refine channelGainVec_freeSpaceGreen_eq_tsum_planarAperture2D κ simImpedance
    simApertureLen_pos simApertureLen_pos ?_ (simReceiverPositions_z_ne_zero k) hθ
  rw [simApertureArea_def, simApertureLen_def]
  norm_num

/-- **Continuous-discrete power Parseval identity on the simulation planar aperture**: For every
$L^2$ pattern $\bm{\theta}_k$ on the simulation planar aperture, its continuous transmit power
equals the sum of squared norms of its 2D Fourier projection coefficients. -/
theorem simPatternPower_eq_tsum (L_z : ℝ)
    {θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_k 2
      ((planarApertureMeasure simApertureLen simApertureLen).restrict
        (planarAperture2D simApertureLen simApertureLen))) :
    patternPower
        (planarApertureMeasure simApertureLen simApertureLen)
        (planarAperture2D simApertureLen simApertureLen) θ_k =
      ∑' n : {n : Fin 3 → ℤ // n 2 = 0},
        ‖fourierProj3D
          (planarApertureMeasure simApertureLen simApertureLen)
          (planarAperture2D simApertureLen simApertureLen)
          simApertureArea ![simApertureLen, simApertureLen, L_z] θ_k n.1‖ ^ 2 := by
  refine patternPower_eq_tsum_fourierProj3D_planarAperture2D
    simApertureLen_pos simApertureLen_pos ?_ hθ
  rw [simApertureArea_def, simApertureLen_def]
  norm_num

/-- **Power-feasibility equivalence on the $N_F = 36$ simulation subspace**: A reconstructed
pattern profile `reconstructOptPattern` on the simulation planar aperture satisfies
`IsPowerFeasible` with budget `simMaxPower` if and only if its $108$-dimensional vectorized
Fourier coefficients satisfy $\sum_{k=1}^8 \|\mathbf{W}_k\|^2 \le P_{\mathrm{T}}$. -/
theorem simIsPowerFeasible_reconstructOptPattern_iff (L_z : ℝ)
    (W : Fin 8 → FourierVec simModeOrders) :
    IsPowerFeasible
        (planarApertureMeasure simApertureLen simApertureLen)
        (planarAperture2D simApertureLen simApertureLen)
        simMaxPower
        (reconstructOptPattern simApertureArea ![simApertureLen, simApertureLen, L_z]
          simModeOrders W) ↔
      qcqpTotalPower simModeOrders W ≤ simMaxPower := by
  refine isPowerFeasible_reconstructOptPattern_iff
    (planarApertureMeasure simApertureLen simApertureLen)
    (planarAperture2D simApertureLen simApertureLen)
    simApertureArea ![simApertureLen, simApertureLen, L_z] simModeOrders simMaxPower W
    (measure_ne_top _ _) (simModes_isOrthonormalModeSet L_z) ?_
  intro m _ n _
  exact integrableOn_star_fourierBasis3D_mul
    (planarApertureMeasure simApertureLen simApertureLen)
    (planarAperture2D simApertureLen simApertureLen) simApertureArea_pos
    ![simApertureLen, simApertureLen, L_z] m n

/-! ### Mode-Index Notation Comparison (`modeBox3D` vs. Unhalved Symmetric Box) -/

/-- Exact cardinality $(2N_x + 1)(2N_y + 1)(2N_z + 1)$ of the unhalved symmetric integer box
$\{-N_x, \dots, N_x\} \times \{-N_y, \dots, N_y\} \times \{-N_z, \dots, N_z\}$, evaluating to
$121$ at $(N_x, N_y, N_z) = (5, 5, 0)$ in contrast with `numFourierModes simModeOrders = 36`. -/
theorem errata_modeBox_symm_finset_card_eq (N : Fin 3 → ℕ) :
    (Fintype.piFinset fun i : Fin 3 ↦ Finset.Icc (-(N i : ℤ)) (N i)).card =
      (2 * N 0 + 1) * (2 * N 1 + 1) * (2 * N 2 + 1) := by
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  have hcard (n : ℕ) : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hcard, hcard, hcard]

/-- Numerical comparison between the unhalved symmetric index count
$(2 \cdot 5 + 1)(2 \cdot 5 + 1)(2 \cdot 0 + 1) = 121$ and the simulation mode count
`numFourierModes simModeOrders = 36`. -/
theorem errata_modeBox_symm_card_neq_36 :
    (2 * 5 + 1) * (2 * 5 + 1) * (2 * 0 + 1) = 121 ∧
      121 ≠ numFourierModes simModeOrders := by
  rw [simNumFourierModes_eq_36]
  norm_num

end Papers.arxiv_2203_14264
