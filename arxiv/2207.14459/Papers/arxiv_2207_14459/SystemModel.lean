module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and
Xuan-Nam Tran, "Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus
ML receivers", arXiv:2207.14459 (v1, 2022), https://arxiv.org/abs/2207.14459.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# MCIK-OFDM-SC System Model and Post-Combining Detectors

This module formalizes the system model, post-combining maximum-likelihood (ML) and greedy
detector (GD) formulations under imperfect channel state information (CSI), and computational
complexities for multicarrier index keying orthogonal frequency division multiplexing with
selection combining (MCIK-OFDM-SC) from Section II and Remark 3 in Section IV-A of
`arXiv:2207.14459v1`, using standard Lean axioms.

## Main declarations

- Subcarrier clustering and bit allocation: `totalSubcarriers`, `indexBits`, `modBits`,
  `symbolBits`, `totalBits`, `activePatternCount`, `IsActiveIndexSet`, `activeIndexSets`.
- Constellation and transmit/receive signal model: `mpskSymbol`, `mpskConstellation`,
  `IsMcikTransmitVector`, `mcikTransmitVector`, `channelDiagMatrix`, `receivedAntennaSignal`,
  `powerAllocRatio`, `subCarrierSnr`, `activeSnr`.
- Imperfect CSI and selection combining (SC): `channelEstimate`, `IsScSelectedBranch`,
  `scSelectedBranch`, `normSq_scSelectedBranch_eq_orderStatistic` (via `TauCeti.orderStatistic`),
  `scChannel`, `scChannelEstimate`, `scNoise`, `scOutputSignal`.
- Post-combining ML and GD receivers and complexities: `mlMetric`, `IsMlDetectorEstimate`,
  `exists_isMlDetectorEstimate`, `scSubcarrierEnergy`, `IsGdActiveIndexEstimate`,
  `exists_isGdActiveIndexEstimate`, `gdSymbolMetric`, `IsGdSymbolEstimate`,
  `exists_isGdSymbolEstimate`, `mlMetric_mcikTransmitVector_eq`, `mlScComplexity`,
  `gdScComplexity`, `gdScComplexity_lt_mlScComplexity`.

## Source correspondence

- Section II-A (`MCIK_SC.tex`, lines 224–275): `totalSubcarriers` through `activeSnr`.
- Section II-B (`MCIK_SC.tex`, lines 279–348): `channelEstimate`,
  `scSelectedBranch`, `scOutputSignal`, ML criterion (line 317), and
  two-stage GD criterion.
- Section IV-A, Remark 3 (`MCIK_SC.tex`, lines 614–617): `mlScComplexity`, `gdScComplexity`,
  `gdScComplexity_lt_mlScComplexity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14459

/-! ### Section II-A: MCIK-OFDM-SC System Parameters and Signal Model -/

/-- Total number of subcarriers $N_c = N G$ across $G$ clusters of $N$ subcarriers each. -/
def totalSubcarriers (N G : ℕ) : ℕ := N * G

theorem totalSubcarriers_def (N G : ℕ) : totalSubcarriers N G = N * G := by rfl

@[simp, grind =]
theorem totalSubcarriers_zero_left (G : ℕ) : totalSubcarriers 0 G = 0 := by simp [totalSubcarriers]

@[simp, grind =]
theorem totalSubcarriers_zero_right (N : ℕ) : totalSubcarriers N 0 = 0 := by
  simp [totalSubcarriers]

/-- Number of index bits $p_1 = \lfloor \log_2 \binom{N}{K} \rfloor$ per cluster. -/
def indexBits (N K : ℕ) : ℕ := Nat.log 2 (Nat.choose N K)

theorem indexBits_def (N K : ℕ) : indexBits N K = Nat.log 2 (Nat.choose N K) := by rfl

@[simp, grind =]
theorem indexBits_self (N : ℕ) : indexBits N N = 0 := by simp [indexBits]

@[simp, grind =]
theorem indexBits_zero_right (N : ℕ) : indexBits N 0 = 0 := by simp [indexBits]

/-- When $1 \le K < N$, at least two active patterns exist so $p_1 > 0$. -/
theorem indexBits_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) : 0 < indexBits N K := by
  rw [indexBits_def]
  apply Nat.log_pos (by decide)
  have h2 : K + 1 ≤ Nat.choose (K + 1) K := by rw [Nat.choose_succ_self_right]
  have h3 : Nat.choose (K + 1) K ≤ Nat.choose N K := Nat.choose_le_choose K hKN
  omega

theorem indexBits_two_one : indexBits 2 1 = 1 := by decide
theorem indexBits_four_one : indexBits 4 1 = 2 := by decide
theorem indexBits_four_two : indexBits 4 2 = 2 := by decide
theorem indexBits_four_three : indexBits 4 3 = 2 := by decide

/-- Number of bits $m = \lfloor \log_2 M \rfloor$ per $M$-ary constellation symbol. -/
def modBits (M : ℕ) : ℕ := Nat.log 2 M

theorem modBits_def (M : ℕ) : modBits M = Nat.log 2 M := by rfl

/-- For modulation size $M \ge 2$, the number of bits per symbol $m$ is strictly positive. -/
theorem modBits_pos {M : ℕ} (hM : 2 ≤ M) : 0 < modBits M := Nat.log_pos (by decide) hM

theorem modBits_two : modBits 2 = 1 := by decide
theorem modBits_four : modBits 4 = 2 := by decide
theorem modBits_eight : modBits 8 = 3 := by decide

/-- Number of symbol bits $p_2 = K \log_2 M$ carried by $K$ active $M$-ary symbols per cluster. -/
def symbolBits (K M : ℕ) : ℕ := K * modBits M

theorem symbolBits_def (K M : ℕ) : symbolBits K M = K * modBits M := by rfl

/-- When $K \ge 1$ and $M \ge 2$, the number of symbol bits $p_2$ is strictly positive. -/
theorem symbolBits_pos {K M : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) : 0 < symbolBits K M :=
  Nat.mul_pos hK (modBits_pos hM)

/-- Total number of transmitted bits $p = p_1 + p_2$ per MCIK-OFDM cluster. -/
def totalBits (N K M : ℕ) : ℕ := indexBits N K + symbolBits K M

theorem totalBits_def (N K M : ℕ) : totalBits N K M = indexBits N K + symbolBits K M := by rfl

/-- When $K \ge 1$ and $M \ge 2$, the total bits per cluster $p$ is strictly positive. -/
theorem totalBits_pos {N K M : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) : 0 < totalBits N K M :=
  Nat.add_pos_right (indexBits N K) (symbolBits_pos hK hM)

@[simp, grind =]
theorem totalBits_self (N M : ℕ) : totalBits N N M = symbolBits N M := by simp [totalBits]

/-- Number of active subcarrier index patterns $C = 2^{p_1}$ addressed by the $p_1$ index bits. -/
def activePatternCount (N K : ℕ) : ℕ := 2 ^ indexBits N K

theorem activePatternCount_def (N K : ℕ) : activePatternCount N K = 2 ^ indexBits N K := by rfl

/-- The number of addressed active index patterns $C = 2^{p_1}$ is always positive. -/
theorem activePatternCount_pos (N K : ℕ) : 0 < activePatternCount N K :=
  Nat.two_pow_pos (indexBits N K)

/-- When $K \le N$, the pattern count $C = 2^{p_1}$ is at most $\binom{N}{K}$. -/
theorem activePatternCount_le_choose {N K : ℕ} (hKN : K ≤ N) :
    activePatternCount N K ≤ Nat.choose N K := by
  rw [activePatternCount_def, indexBits_def]
  exact Nat.pow_log_le_self 2 (Nat.choose_pos hKN).ne'

/-- Predicate characterizing an active subcarrier index pattern $\theta$ of cardinality $K$. -/
def IsActiveIndexSet {N : ℕ} (K : ℕ) (theta : Finset (Fin N)) : Prop := theta.card = K

theorem isActiveIndexSet_def {N : ℕ} (K : ℕ) (theta : Finset (Fin N)) :
    IsActiveIndexSet K theta = (theta.card = K) := by rfl

@[simp, grind =]
theorem isActiveIndexSet_iff {N : ℕ} (K : ℕ) (theta : Finset (Fin N)) :
    IsActiveIndexSet K theta ↔ theta.card = K := by rfl

/-- Finite collection of all $K$-element active subcarrier index sets inside `Fin N`. -/
def activeIndexSets (N K : ℕ) : Finset (Finset (Fin N)) := Finset.powersetCard K Finset.univ

theorem activeIndexSets_def (N K : ℕ) :
    activeIndexSets N K = Finset.powersetCard K Finset.univ := by rfl

@[simp, grind =]
theorem mem_activeIndexSets_iff {N K : ℕ} {theta : Finset (Fin N)} :
    theta ∈ activeIndexSets N K ↔ theta.card = K := by simp [activeIndexSets]

@[simp, grind =]
theorem card_activeIndexSets (N K : ℕ) : (activeIndexSets N K).card = Nat.choose N K := by
  simp [activeIndexSets]

/-- The $k$-th symbol $\sqrt{E_s} \exp(2\pi i k / M)$ of an $M$-ary PSK constellation. -/
noncomputable def mpskSymbol (M : ℕ) (Es : ℝ) (k : Fin M) : ℂ :=
  (Real.sqrt Es : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ))

/-- The $M$-ary PSK signal constellation $\mathcal{S} \subset \mathbb{C}$ of symbol energy $E_s$. -/
noncomputable def mpskConstellation (M : ℕ) (Es : ℝ) : Set ℂ := Set.range (mpskSymbol M Es)

theorem mpskSymbol_def (M : ℕ) (Es : ℝ) (k : Fin M) :
    mpskSymbol M Es k =
      (Real.sqrt Es : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ)) := by
  rfl

theorem mpskConstellation_def (M : ℕ) (Es : ℝ) :
    mpskConstellation M Es = Set.range (mpskSymbol M Es) := by rfl

@[simp, grind =]
theorem mem_mpskConstellation_iff {M : ℕ} {Es : ℝ} {z : ℂ} :
    z ∈ mpskConstellation M Es ↔ ∃ k : Fin M, mpskSymbol M Es k = z := by rfl

/-- Each $M$-ary PSK symbol belongs to `mpskConstellation M Es`. -/
theorem mpskSymbol_mem_mpskConstellation {M : ℕ} (Es : ℝ) (k : Fin M) :
    mpskSymbol M Es k ∈ mpskConstellation M Es := Set.mem_range_self k

/-- Every $M$-ary PSK symbol with $E_s \ge 0$ has squared magnitude equal to $E_s$. -/
theorem normSq_mpskSymbol {M : ℕ} {Es : ℝ} (hEs : 0 ≤ Es) (k : Fin M) :
    Complex.normSq (mpskSymbol M Es k) = Es := by
  rw [mpskSymbol_def, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hEs,
    Complex.normSq_eq_norm_sq]
  have hphase : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hphase, Complex.norm_exp_ofReal_mul_I]
  ring

/-- Every $M$-ary PSK symbol with $E_s \ge 0$ has complex norm $\sqrt{E_s}$. -/
theorem norm_mpskSymbol {M : ℕ} {Es : ℝ} (hEs : 0 ≤ Es) (k : Fin M) :
    ‖mpskSymbol M Es k‖ = Real.sqrt Es := by
  rw [Complex.norm_def, normSq_mpskSymbol hEs]

/-- Predicate characterizing a valid MCIK-OFDM cluster transmit vector $x \in \mathbb{C}^N$
with active index pattern $\theta$ of cardinality $K$ and active symbols drawn from $S$. -/
def IsMcikTransmitVector {N : ℕ} (K : ℕ) (S : Set ℂ) (theta : Finset (Fin N))
    (x : Fin N → ℂ) : Prop :=
  theta.card = K ∧ (∀ a : Fin N, a ∉ theta → x a = 0) ∧ (∀ a : Fin N, a ∈ theta → x a ∈ S)

/-- Cluster transmit vector supported on $\theta$, taking value $s(a)$ for $a \in \theta$ and
$0$ for $a \notin \theta$. -/
def mcikTransmitVector {N : ℕ} (theta : Finset (Fin N)) (s : Fin N → ℂ) (a : Fin N) : ℂ :=
  if a ∈ theta then s a else 0

theorem isMcikTransmitVector_def {N : ℕ} (K : ℕ) (S : Set ℂ) (theta : Finset (Fin N))
    (x : Fin N → ℂ) :
    IsMcikTransmitVector K S theta x =
      (theta.card = K ∧ (∀ a : Fin N, a ∉ theta → x a = 0) ∧
        (∀ a : Fin N, a ∈ theta → x a ∈ S)) := by rfl

@[simp, grind =]
theorem isMcikTransmitVector_iff {N : ℕ} (K : ℕ) (S : Set ℂ) (theta : Finset (Fin N))
    (x : Fin N → ℂ) :
    IsMcikTransmitVector K S theta x ↔
      (theta.card = K ∧ (∀ a : Fin N, a ∉ theta → x a = 0) ∧
        (∀ a : Fin N, a ∈ theta → x a ∈ S)) := by rfl

theorem mcikTransmitVector_def {N : ℕ} (theta : Finset (Fin N)) (s : Fin N → ℂ) (a : Fin N) :
    mcikTransmitVector theta s a = if a ∈ theta then s a else 0 := by rfl

@[simp, grind =]
theorem mcikTransmitVector_of_mem {N : ℕ} {theta : Finset (Fin N)} (s : Fin N → ℂ)
    {a : Fin N} (ha : a ∈ theta) : mcikTransmitVector theta s a = s a := by
  simp [mcikTransmitVector, ha]

@[simp, grind =]
theorem mcikTransmitVector_of_notMem {N : ℕ} {theta : Finset (Fin N)} (s : Fin N → ℂ)
    {a : Fin N} (ha : a ∉ theta) : mcikTransmitVector theta s a = 0 := by
  simp [mcikTransmitVector, ha]

/-- `mcikTransmitVector theta s` satisfies `IsMcikTransmitVector K S theta` whenever
$|\theta| = K$ and $s(a) \in S$ for all $a \in \theta$. -/
theorem isMcikTransmitVector_mcikTransmitVector {N K : ℕ} {S : Set ℂ}
    {theta : Finset (Fin N)} {s : Fin N → ℂ} (hcard : theta.card = K)
    (hs : ∀ a ∈ theta, s a ∈ S) :
    IsMcikTransmitVector K S theta (mcikTransmitVector theta s) := by
  refine ⟨hcard, fun a ha ↦ mcikTransmitVector_of_notMem s ha, fun a ha ↦ ?_⟩
  rw [mcikTransmitVector_of_mem s ha]
  exact hs a ha

/-- The total cluster transmit energy $\sum_a |x(a)|^2$ of an MCIK-OFDM cluster vector with
$K$ active $M$-ary PSK symbols of energy $E_s \ge 0$ equals $K E_s$. -/
theorem sum_normSq_mcikTransmitVector_mpsk {N K M : ℕ} {Es : ℝ}
    {theta : Finset (Fin N)} {s : Fin N → ℂ} (hcard : theta.card = K) (hEs : 0 ≤ Es)
    (hs : ∀ a ∈ theta, s a ∈ mpskConstellation M Es) :
    ∑ a : Fin N, Complex.normSq (mcikTransmitVector theta s a) = (K : ℝ) * Es := by
  have hpoint : ∀ a : Fin N,
      Complex.normSq (mcikTransmitVector theta s a) = if a ∈ theta then Es else 0 := by
    intro a
    by_cases ha : a ∈ theta
    · simp only [mcikTransmitVector_of_mem s ha, ha, ↓reduceIte]
      rcases hs a ha with ⟨k, hk⟩
      rw [← hk]
      exact normSq_mpskSymbol hEs k
    · simp [ha]
  simp_rw [hpoint]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Diagonal frequency-domain channel matrix $\mathbf{H}_l = \mathrm{diag}(h_l)$ at branch $l$. -/
def channelDiagMatrix {N : ℕ} (h_l : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal h_l

/-- Frequency-domain received signal vector $\mathbf{y}_l = \mathbf{H}_l \mathbf{x} + \mathbf{n}_l$
at the $l$-th receive antenna branch. -/
def receivedAntennaSignal {N : ℕ} (h_l x n_l : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.mulVec (channelDiagMatrix h_l) x + n_l

theorem channelDiagMatrix_def {N : ℕ} (h_l : Fin N → ℂ) :
    channelDiagMatrix h_l = Matrix.diagonal h_l := by rfl

theorem receivedAntennaSignal_def {N : ℕ} (h_l x n_l : Fin N → ℂ) :
    receivedAntennaSignal h_l x n_l = Matrix.mulVec (channelDiagMatrix h_l) x + n_l := by rfl

@[simp, grind =]
theorem receivedAntennaSignal_apply {N : ℕ} (h_l x n_l : Fin N → ℂ) (a : Fin N) :
    receivedAntennaSignal h_l x n_l a = h_l a * x a + n_l a := by
  simp [receivedAntennaSignal, channelDiagMatrix, Matrix.mulVec_diagonal]

/-- Power allocation ratio $\varphi = N / K$. -/
noncomputable def powerAllocRatio (N K : ℕ) : ℝ := (N : ℝ) / (K : ℝ)

/-- Average SNR per subcarrier $\gamma_0 = E_s / N_0$. -/
noncomputable def subCarrierSnr (Es N0 : ℝ) : ℝ := Es / N0

/-- Average SNR per active subcarrier $\bar{\gamma} = \varphi \gamma_0$. -/
noncomputable def activeSnr (N K : ℕ) (gamma0 : ℝ) : ℝ := powerAllocRatio N K * gamma0

theorem powerAllocRatio_def (N K : ℕ) : powerAllocRatio N K = (N : ℝ) / (K : ℝ) := by rfl

theorem subCarrierSnr_def (Es N0 : ℝ) : subCarrierSnr Es N0 = Es / N0 := by rfl

theorem activeSnr_def (N K : ℕ) (gamma0 : ℝ) :
    activeSnr N K gamma0 = powerAllocRatio N K * gamma0 := by rfl

/-- The active subcarrier SNR satisfies $\bar{\gamma} = \varphi E_s / N_0$. -/
theorem activeSnr_eq_mul_div (N K : ℕ) (Es N0 : ℝ) :
    activeSnr N K (subCarrierSnr Es N0) = powerAllocRatio N K * Es / N0 := by
  rw [activeSnr_def, subCarrierSnr_def, mul_div_assoc']

/-- For $N > 0$ and $K > 0$, the power allocation ratio $\varphi = N / K$ is positive. -/
theorem powerAllocRatio_pos {N K : ℕ} (hN : 0 < N) (hK : 0 < K) : 0 < powerAllocRatio N K := by
  rw [powerAllocRatio_def]; positivity

/-- For $N > 0$, $K > 0$, and $\gamma_0 > 0$, the active subcarrier SNR $\bar{\gamma}$ is
positive. -/
theorem activeSnr_pos {N K : ℕ} {gamma0 : ℝ} (hN : 0 < N) (hK : 0 < K) (hg : 0 < gamma0) :
    0 < activeSnr N K gamma0 :=
  mul_pos (powerAllocRatio_pos hN hK) hg

/-! ### Section II-B: Post-Combining Detection under CSI Uncertainty and Complexities -/

/-- Imperfect CSI channel estimate $\hat{h}_l(\alpha) = h_l(\alpha) - e_l(\alpha)$. -/
def channelEstimate {L N : ℕ} (h e : Fin L → Fin N → ℂ) (l : Fin L) (a : Fin N) : ℂ :=
  h l a - e l a

theorem channelEstimate_def {L N : ℕ} (h e : Fin L → Fin N → ℂ) (l : Fin L) (a : Fin N) :
    channelEstimate h e l a = h l a - e l a := by rfl

@[simp, grind =]
theorem channelEstimate_apply {L N : ℕ} (h e : Fin L → Fin N → ℂ) (l : Fin L) (a : Fin N) :
    channelEstimate h e l a = h l a - e l a := by rfl

/-- Decomposition $h_l(\alpha) = \hat{h}_l(\alpha) + e_l(\alpha)$. -/
theorem trueChannel_eq_add_error {L N : ℕ} (h e : Fin L → Fin N → ℂ) (l : Fin L) (a : Fin N) :
    h l a = channelEstimate h e l a + e l a := by simp

/-- Predicate stating that branch $l^*$ maximizes $|\hat{h}_l(\alpha)|^2$ over all $L$ branches. -/
def IsScSelectedBranch {L N : ℕ} (hHat : Fin L → Fin N → ℂ) (a : Fin N) (lStar : Fin L) : Prop :=
  ∀ l : Fin L, Complex.normSq (hHat l a) ≤ Complex.normSq (hHat lStar a)

/-- Selection combining (SC) selected branch index
$l^*(\alpha) \in \arg\max_l |\hat{h}_l(\alpha)|^2$ for subcarrier $\alpha$. -/
noncomputable def scSelectedBranch {L N : ℕ} [NeZero L] (hHat : Fin L → Fin N → ℂ)
    (a : Fin N) : Fin L :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun l : Fin L ↦ Complex.normSq (hHat l a))
      Finset.univ_nonempty)

theorem isScSelectedBranch_def {L N : ℕ} (hHat : Fin L → Fin N → ℂ) (a : Fin N) (lStar : Fin L) :
    IsScSelectedBranch hHat a lStar =
      (∀ l : Fin L, Complex.normSq (hHat l a) ≤ Complex.normSq (hHat lStar a)) := by rfl

@[simp, grind =]
theorem isScSelectedBranch_iff {L N : ℕ} (hHat : Fin L → Fin N → ℂ) (a : Fin N) (lStar : Fin L) :
    IsScSelectedBranch hHat a lStar ↔
      ∀ l : Fin L, Complex.normSq (hHat l a) ≤ Complex.normSq (hHat lStar a) := by rfl

/-- The branch selected by `scSelectedBranch` satisfies `IsScSelectedBranch`. -/
theorem isScSelectedBranch_scSelectedBranch {L N : ℕ} [NeZero L]
    (hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    IsScSelectedBranch hHat a (scSelectedBranch hHat a) := fun l ↦
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun l : Fin L ↦ Complex.normSq (hHat l a))
      Finset.univ_nonempty)).2 l (Finset.mem_univ l)

/-- The estimated channel gain power at `scSelectedBranch` equals the supremum over all
receive branches $l \in \{0, \dots, L - 1\}$. -/
theorem normSq_scSelectedBranch_eq_sup' {L N : ℕ} [NeZero L]
    (hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    Complex.normSq (hHat (scSelectedBranch hHat a) a) =
      Finset.univ.sup' Finset.univ_nonempty (fun l : Fin L ↦ Complex.normSq (hHat l a)) := by
  apply le_antisymm
  · exact Finset.le_sup' (fun l : Fin L ↦ Complex.normSq (hHat l a))
      (Finset.mem_univ (scSelectedBranch hHat a))
  · rw [Finset.sup'_le_iff]
    exact fun l _ ↦ isScSelectedBranch_scSelectedBranch hHat a l

/-- True channel coefficient $h(\alpha) = h_{l^*}(\alpha)$ on the SC-selected branch. -/
noncomputable def scChannel {L N : ℕ} [NeZero L] (h hHat : Fin L → Fin N → ℂ) (a : Fin N) : ℂ :=
  h (scSelectedBranch hHat a) a

/-- Estimated channel coefficient $\hat{h}(\alpha) = \hat{h}_{l^*}(\alpha)$ on the SC branch. -/
noncomputable def scChannelEstimate {L N : ℕ} [NeZero L] (hHat : Fin L → Fin N → ℂ)
    (a : Fin N) : ℂ :=
  hHat (scSelectedBranch hHat a) a

/-- Noise component $n(\alpha) = n_{l^*}(\alpha)$ on the SC-selected branch. -/
noncomputable def scNoise {L N : ℕ} [NeZero L] (n hHat : Fin L → Fin N → ℂ) (a : Fin N) : ℂ :=
  n (scSelectedBranch hHat a) a

/-- Post-combining SC output signal vector $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$. -/
noncomputable def scOutputSignal {L N : ℕ} [NeZero L] (h n hHat : Fin L → Fin N → ℂ)
    (x : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.mulVec (channelDiagMatrix (scChannel h hHat)) x + scNoise n hHat

theorem scChannel_def {L N : ℕ} [NeZero L] (h hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    scChannel h hHat a = h (scSelectedBranch hHat a) a := by rfl

@[simp, grind =]
theorem scChannel_apply {L N : ℕ} [NeZero L] (h hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    scChannel h hHat a = h (scSelectedBranch hHat a) a := by rfl

theorem scChannelEstimate_def {L N : ℕ} [NeZero L] (hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    scChannelEstimate hHat a = hHat (scSelectedBranch hHat a) a := by rfl

@[simp, grind =]
theorem scChannelEstimate_apply {L N : ℕ} [NeZero L] (hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    scChannelEstimate hHat a = hHat (scSelectedBranch hHat a) a := by rfl

theorem scNoise_def {L N : ℕ} [NeZero L] (n hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    scNoise n hHat a = n (scSelectedBranch hHat a) a := by rfl

@[simp, grind =]
theorem scNoise_apply {L N : ℕ} [NeZero L] (n hHat : Fin L → Fin N → ℂ) (a : Fin N) :
    scNoise n hHat a = n (scSelectedBranch hHat a) a := by rfl

theorem scOutputSignal_def {L N : ℕ} [NeZero L] (h n hHat : Fin L → Fin N → ℂ) (x : Fin N → ℂ) :
    scOutputSignal h n hHat x =
      Matrix.mulVec (channelDiagMatrix (scChannel h hHat)) x + scNoise n hHat := by rfl

@[simp, grind =]
theorem scOutputSignal_apply {L N : ℕ} [NeZero L] (h n hHat : Fin L → Fin N → ℂ)
    (x : Fin N → ℂ) (a : Fin N) :
    scOutputSignal h n hHat x a = scChannel h hHat a * x a + scNoise n hHat a := by
  simp [scOutputSignal, channelDiagMatrix, Matrix.mulVec_diagonal]

/-- The post-combining channel estimate satisfies $|\hat{h}_l(\alpha)|^2 \le |\hat{h}(\alpha)|^2$
for every receive branch $l$. -/
theorem normSq_scChannelEstimate_ge {L N : ℕ} [NeZero L] (hHat : Fin L → Fin N → ℂ)
    (l : Fin L) (a : Fin N) :
    Complex.normSq (hHat l a) ≤ Complex.normSq (scChannelEstimate hHat a) :=
  isScSelectedBranch_scSelectedBranch hHat a l

/-- The SC-selected estimated channel gain power $|\hat{h}(\alpha)|^2$ equals the maximum order
statistic of the $L + 1$ receive-branch estimated channel gain powers. -/
theorem normSq_scSelectedBranch_eq_orderStatistic {L N : ℕ} (hHat : Fin (L + 1) → Fin N → ℂ)
    (a : Fin N) :
    Complex.normSq (scChannelEstimate hHat a) =
      TauCeti.orderStatistic (Fin.last L) (fun l : Fin (L + 1) ↦ Complex.normSq (hHat l a)) := by
  rw [scChannelEstimate_apply, normSq_scSelectedBranch_eq_sup', TauCeti.orderStatistic_last]

/-- Post-combining ML squared Euclidean distance objective
$\|\mathbf{y} - \hat{\mathbf{H}}\mathbf{x}\|^2 =
\sum_\alpha |y(\alpha) - \hat{h}(\alpha)x(\alpha)|^2$. -/
def mlMetric {N : ℕ} (y hHatSc x : Fin N → ℂ) : ℝ :=
  ∑ a : Fin N, Complex.normSq (y a - hHatSc a * x a)

/-- Predicate stating that $\hat{\mathbf{x}}$ minimizes `mlMetric` over a transmit codebook. -/
def IsMlDetectorEstimate {N : ℕ} (codebook : Set (Fin N → ℂ))
    (y hHatSc xHat : Fin N → ℂ) : Prop :=
  xHat ∈ codebook ∧ ∀ x ∈ codebook, mlMetric y hHatSc xHat ≤ mlMetric y hHatSc x

theorem mlMetric_def {N : ℕ} (y hHatSc x : Fin N → ℂ) :
    mlMetric y hHatSc x = ∑ a : Fin N, Complex.normSq (y a - hHatSc a * x a) := by rfl

theorem isMlDetectorEstimate_def {N : ℕ} (codebook : Set (Fin N → ℂ))
    (y hHatSc xHat : Fin N → ℂ) :
    IsMlDetectorEstimate codebook y hHatSc xHat =
      (xHat ∈ codebook ∧ ∀ x ∈ codebook, mlMetric y hHatSc xHat ≤ mlMetric y hHatSc x) := by rfl

@[simp, grind =]
theorem isMlDetectorEstimate_iff {N : ℕ} (codebook : Set (Fin N → ℂ))
    (y hHatSc xHat : Fin N → ℂ) :
    IsMlDetectorEstimate codebook y hHatSc xHat ↔
      (xHat ∈ codebook ∧ ∀ x ∈ codebook, mlMetric y hHatSc xHat ≤ mlMetric y hHatSc x) := by rfl

/-- The post-combining ML distance metric is always non-negative. -/
theorem mlMetric_nonneg {N : ℕ} (y hHatSc x : Fin N → ℂ) : 0 ≤ mlMetric y hHatSc x :=
  Finset.sum_nonneg (fun a _ ↦ Complex.normSq_nonneg (y a - hHatSc a * x a))

/-- Matrix-vector reformulation of `mlMetric` as
$\sum_\alpha |(\mathbf{y} - \hat{\mathbf{H}}\mathbf{x})(\alpha)|^2$. -/
theorem mlMetric_eq_sum_sub_mulVec {N : ℕ} (y hHatSc x : Fin N → ℂ) :
    mlMetric y hHatSc x =
      ∑ a : Fin N, Complex.normSq ((y - Matrix.mulVec (channelDiagMatrix hHatSc) x) a) := by
  simp [mlMetric, channelDiagMatrix, Matrix.mulVec_diagonal]

/-- Every nonempty finite transmit codebook admits an ML detector estimate. -/
theorem exists_isMlDetectorEstimate {N : ℕ} {C : Finset (Fin N → ℂ)} (hC : C.Nonempty)
    (y hHatSc : Fin N → ℂ) :
    ∃ xHat : Fin N → ℂ, IsMlDetectorEstimate (C : Set (Fin N → ℂ)) y hHatSc xHat := by
  rcases Finset.exists_min_image C (mlMetric y hHatSc) hC with ⟨xHat, hxHat, hmin⟩
  exact ⟨xHat, hxHat, fun x hx ↦ hmin x hx⟩

/-- Post-combining SC output energy $|y(\alpha)|^2$ on subcarrier $\alpha$ (GD stage 1). -/
def scSubcarrierEnergy {N : ℕ} (y : Fin N → ℂ) (a : Fin N) : ℝ := Complex.normSq (y a)

/-- Predicate characterizing the first-stage GD active index estimate $\hat{\theta}$ of
cardinality $K$ consisting of $K$ subcarriers with largest SC output energies $|y(\alpha)|^2$. -/
def IsGdActiveIndexEstimate {N : ℕ} (K : ℕ) (y : Fin N → ℂ) (thetaHat : Finset (Fin N)) : Prop :=
  thetaHat.card = K ∧
    ∀ a ∈ thetaHat, ∀ b ∉ thetaHat, scSubcarrierEnergy y b ≤ scSubcarrierEnergy y a

/-- Per-subcarrier symbol decision metric $|y(\alpha) - \hat{h}(\alpha) s|^2$ (GD stage 2). -/
def gdSymbolMetric (y_a hHat_a s : ℂ) : ℝ := Complex.normSq (y_a - hHat_a * s)

/-- Predicate stating that $\hat{s} \in S$ minimizes `gdSymbolMetric` over $S$. -/
def IsGdSymbolEstimate (S : Set ℂ) (y_a hHat_a sHat : ℂ) : Prop :=
  sHat ∈ S ∧ ∀ s ∈ S, gdSymbolMetric y_a hHat_a sHat ≤ gdSymbolMetric y_a hHat_a s

theorem scSubcarrierEnergy_def {N : ℕ} (y : Fin N → ℂ) (a : Fin N) :
    scSubcarrierEnergy y a = Complex.normSq (y a) := by rfl

theorem isGdActiveIndexEstimate_def {N : ℕ} (K : ℕ) (y : Fin N → ℂ) (thetaHat : Finset (Fin N)) :
    IsGdActiveIndexEstimate K y thetaHat =
      (thetaHat.card = K ∧
        ∀ a ∈ thetaHat, ∀ b ∉ thetaHat, scSubcarrierEnergy y b ≤ scSubcarrierEnergy y a) := by
  rfl

@[simp, grind =]
theorem isGdActiveIndexEstimate_iff {N : ℕ} (K : ℕ) (y : Fin N → ℂ) (thetaHat : Finset (Fin N)) :
    IsGdActiveIndexEstimate K y thetaHat ↔
      (thetaHat.card = K ∧
        ∀ a ∈ thetaHat, ∀ b ∉ thetaHat, scSubcarrierEnergy y b ≤ scSubcarrierEnergy y a) := by
  rfl

theorem gdSymbolMetric_def (y_a hHat_a s : ℂ) :
    gdSymbolMetric y_a hHat_a s = Complex.normSq (y_a - hHat_a * s) := by rfl

theorem isGdSymbolEstimate_def (S : Set ℂ) (y_a hHat_a sHat : ℂ) :
    IsGdSymbolEstimate S y_a hHat_a sHat =
      (sHat ∈ S ∧ ∀ s ∈ S, gdSymbolMetric y_a hHat_a sHat ≤ gdSymbolMetric y_a hHat_a s) := by
  rfl

@[simp, grind =]
theorem isGdSymbolEstimate_iff (S : Set ℂ) (y_a hHat_a sHat : ℂ) :
    IsGdSymbolEstimate S y_a hHat_a sHat ↔
      (sHat ∈ S ∧ ∀ s ∈ S, gdSymbolMetric y_a hHat_a sHat ≤ gdSymbolMetric y_a hHat_a s) := by
  rfl

/-- The per-subcarrier GD symbol decision metric is non-negative. -/
theorem gdSymbolMetric_nonneg (y_a hHat_a s : ℂ) : 0 ≤ gdSymbolMetric y_a hHat_a s :=
  Complex.normSq_nonneg (y_a - hHat_a * s)

/-- Whenever $K \le N$, the first stage of the greedy detector (GD) admits an active subcarrier
index estimate $\hat{\theta}$ of cardinality $K$ selecting $K$ largest-energy subcarriers. -/
theorem exists_isGdActiveIndexEstimate {N K : ℕ} (hKN : K ≤ N) (y : Fin N → ℂ) :
    ∃ thetaHat : Finset (Fin N), IsGdActiveIndexEstimate K y thetaHat := by
  induction K with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hKN) with ⟨theta, hcard, hmax⟩
    have hne : (Finset.univ \ theta).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ theta := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : N ≤ k := by simpa [hcard] using Finset.card_le_card hsub
      omega
    rcases Finset.exists_max_image (Finset.univ \ theta) (scSubcarrierEnergy y) hne with
      ⟨m, hm, hm_max⟩
    have hm_not : m ∉ theta := (Finset.mem_sdiff.mp hm).2
    refine ⟨insert m theta, by rw [Finset.card_insert_of_notMem hm_not, hcard],
      fun a ha b hb ↦ ?_⟩
    have hb_not : b ∉ theta := fun h ↦ hb (Finset.mem_insert_of_mem h)
    have hb_sdiff : b ∈ Finset.univ \ theta := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not⟩
    rcases Finset.mem_insert.mp ha with rfl | ha_theta
    · exact hm_max b hb_sdiff
    · exact hmax a ha_theta b hb_not

/-- Every nonempty finite symbol constellation admits a minimizing GD symbol estimate. -/
theorem exists_isGdSymbolEstimate {S : Finset ℂ} (hS : S.Nonempty) (y_a hHat_a : ℂ) :
    ∃ sHat : ℂ, IsGdSymbolEstimate (S : Set ℂ) y_a hHat_a sHat := by
  rcases Finset.exists_min_image S (gdSymbolMetric y_a hHat_a) hS with ⟨sHat, hsHat, hmin⟩
  exact ⟨sHat, hsHat, fun s hs ↦ hmin s hs⟩

/-- Decomposition of the cluster ML metric on an MCIK transmit vector into active subcarrier GD
symbol metrics over $\theta$ plus inactive subcarrier energies over $\theta^c$. -/
theorem mlMetric_mcikTransmitVector_eq {N : ℕ} (y hHatSc : Fin N → ℂ)
    (theta : Finset (Fin N)) (s : Fin N → ℂ) :
    mlMetric y hHatSc (mcikTransmitVector theta s) =
      (∑ a ∈ theta, gdSymbolMetric (y a) (hHatSc a) (s a)) +
        (∑ a ∈ Finset.univ \ theta, scSubcarrierEnergy y a) := by
  rw [mlMetric_def, ← Finset.sum_sdiff (Finset.subset_univ theta), add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun a ha ↦ by rw [mcikTransmitVector_of_mem s ha, gdSymbolMetric_def]
  · exact Finset.sum_congr rfl fun a ha ↦ by
      have hnot : a ∉ theta := (Finset.mem_sdiff.mp ha).2
      rw [mcikTransmitVector_of_notMem s hnot, mul_zero, sub_zero, scSubcarrierEnergy_def]

/-- Computational complexity $\mathcal{C}_{\mathrm{ML-SC}} = N + 2 C M^K$ per cluster. -/
def mlScComplexity (N K M : ℕ) : ℕ := N + 2 * activePatternCount N K * M ^ K

/-- Computational complexity $\mathcal{C}_{\mathrm{GD-SC}} = 2 N + 2 K M$ per cluster. -/
def gdScComplexity (N K M : ℕ) : ℕ := 2 * N + 2 * K * M

theorem mlScComplexity_def (N K M : ℕ) :
    mlScComplexity N K M = N + 2 * activePatternCount N K * M ^ K := by rfl

theorem gdScComplexity_def (N K M : ℕ) : gdScComplexity N K M = 2 * N + 2 * K * M := by rfl

private lemma mul_le_pow_of_le_two {K M : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) : K * M ≤ M ^ K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hpow : M ≤ M ^ k := le_self_pow₀ (by omega) (by omega)
    calc (k + 1) * M = k * M + M := by ring
      _ ≤ M ^ k + M ^ k := Nat.add_le_add ih hpow
      _ = 2 * M ^ k := by ring
      _ ≤ M * M ^ k := Nat.mul_le_mul_right (M ^ k) hM
      _ = M ^ (k + 1) := by ring

private lemma choose_ge_self_of_lt {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    N ≤ Nat.choose N K := by
  rcases Nat.exists_eq_add_of_le' hK with ⟨k, rfl⟩
  induction N, hKN using Nat.le_induction with
  | base => rw [Nat.choose_succ_self_right]
  | succ n hn ih =>
    rw [Nat.choose_succ_succ' n k]
    have hpos : 1 ≤ Nat.choose n k := Nat.choose_pos (by omega)
    omega

/-- In every non-degenerate MCIK-OFDM regime ($1 \le K < N$ and $M \ge 2$), the post-combining
GD detector has strictly lower computational complexity than the post-combining ML detector:
$\mathcal{C}_{\mathrm{GD-SC}} < \mathcal{C}_{\mathrm{ML-SC}}$. -/
theorem gdScComplexity_lt_mlScComplexity {N K M : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    gdScComplexity N K M < mlScComplexity N K M := by
  rw [gdScComplexity_def, mlScComplexity_def]
  have hc : 2 ≤ activePatternCount N K := by
    rw [activePatternCount_def]
    exact Nat.le_self_pow (indexBits_pos hK hKN).ne' 2
  have hchoose : N ≤ Nat.choose N K := choose_ge_self_of_lt hK hKN
  have hlt : Nat.choose N K < 2 * activePatternCount N K := by
    rw [activePatternCount_def, indexBits_def, ← Nat.pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hN2c : N + 1 ≤ 2 * activePatternCount N K := by omega
  have hd : 2 ≤ K * M := by nlinarith
  have hpow : K * M ≤ M ^ K := mul_le_pow_of_le_two hK hM
  have hprod : 2 * activePatternCount N K * (K * M) ≤ 2 * activePatternCount N K * M ^ K :=
    Nat.mul_le_mul_left _ hpow
  nlinarith

theorem gdScComplexity_lt_mlScComplexity_4_1_4 :
    gdScComplexity 4 1 4 < mlScComplexity 4 1 4 := by decide
theorem gdScComplexity_lt_mlScComplexity_4_2_4 :
    gdScComplexity 4 2 4 < mlScComplexity 4 2 4 := by decide
theorem gdScComplexity_lt_mlScComplexity_4_3_4 :
    gdScComplexity 4 3 4 < mlScComplexity 4 3 4 := by decide
theorem gdScComplexity_lt_mlScComplexity_4_2_8 :
    gdScComplexity 4 2 8 < mlScComplexity 4 2 8 := by decide

end Papers.arxiv_2207_14459

end
