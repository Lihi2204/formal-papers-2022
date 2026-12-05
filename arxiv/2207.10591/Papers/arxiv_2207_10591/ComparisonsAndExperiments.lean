module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10591.AnalogFeedback
public import Papers.arxiv_2207_10591.CompressedSensing
public import Papers.arxiv_2207_10591.ECSQFeedback
public import Papers.arxiv_2207_10591.Theorem1Scaling

/-!
# QSE Region Comparisons, Section 5 Channel Models & Metrics, and Non-Vacuity Witnesses

This module formalizes the comparative QSE phase-diagram analysis of Figure 1
(`\label{fig:quality_scaling_exponent}`, regions `\mathcal{R}_1`, `\mathcal{R}_2`,
`\mathcal{R}_3`), the synthetic multipath wideband channel model and evaluation metrics of
Section 5,
and explicit intended-domain non-vacuity witnesses at the paper's physical MIMO-OFDM dimensions
(`M = 32`, `N = 32`, `T = 25`, `K = 6`, `κ = 1 / 10`, `r ∈ {5, 30}`,
`(β_tr, β_fb) ∈ {(60, 60), (60, 15), (20, 60)}`):

* **QSE phase-diagram partition**: `InQSERegion1`,
  `InQSERegion2`, `InQSERegion3`, `qseRegions_exhaustive`, pairwise disjointness, exact values of
  `rdQSE`, `ecsqQSE`, `afQSE`, and `mmseQSE` on each region, and strict superiority
  `afQSE < ecsqQSE = rdQSE` on `InQSERegion2` (`\label{fig:decay_exponent_rd}` vs
  `\label{fig:decay_exponent_af}`).
* **Section 5 synthetic multipath covariance & evaluation metrics**: `multipathAtom`,
  `syntheticMultipathCovariance`, `syntheticMultipathCovariance_posSemidef`, `normalizedMSE`,
  `zfUserSINR`, `zfUserRate`, and `zfAchievableSumRate`.
* **Joint intended-domain non-vacuity witnesses**: explicit orthonormal `Uh` (`Uhᴴ * Uh = 1`) and
  strictly positive spectrum `lam` instantiating all main theorems (`thm_rate_asymp`,
  `thm_af_distortion_modified`, `prop_ecsq_alpha`, `cs_zero_qse_of_bounded_sparse_estimators`)
  at the Section 5 parameters (`M = 32`, `N = 32`, `r = 30`, `(β_tr, β_fb) = (60, 15)` and
  `(60, 60)`, and `r = 5`, `(β_tr, β_fb) = (60, 15)`).

## Source correspondence

Formalizes Figure 1 and Section 5
(`\label{sec:numerical_results}`, equations `\label{eq:normalized_MSE}` and `\label{eq:ach_rate}`)
in `main-one-col.tex` (`arXiv:2207.10591v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. QSE phase-diagram partition (`\mathcal{R}_1`, `\mathcal{R}_2`, `\mathcal{R}_3`) -/

/-- Region `\mathcal{R}_1`: sufficient training and sufficient feedback (`r ≤ β_tr ∧ r ≤ β_fb`). -/
@[expose]
def InQSERegion1 (r β_tr β_fb : ℕ) : Prop :=
  r ≤ β_tr ∧ r ≤ β_fb

/-- Region `\mathcal{R}_2`: sufficient training, feedback-limited (`r ≤ β_tr ∧ β_fb < r`). -/
@[expose]
def InQSERegion2 (r β_tr β_fb : ℕ) : Prop :=
  r ≤ β_tr ∧ β_fb < r

/-- Region `\mathcal{R}_3`: training-limited (`β_tr < r`). -/
@[expose]
def InQSERegion3 (r β_tr : ℕ) : Prop :=
  β_tr < r

/-- The three regions `\mathcal{R}_1`, `\mathcal{R}_2`, `\mathcal{R}_3` exhaust all triples
`(r, β_tr, β_fb) : ℕ × ℕ × ℕ`. -/
theorem qseRegions_exhaustive (r β_tr β_fb : ℕ) :
    InQSERegion1 r β_tr β_fb ∨ InQSERegion2 r β_tr β_fb ∨ InQSERegion3 r β_tr := by
  by_cases htr : r ≤ β_tr
  · by_cases hfb : r ≤ β_fb
    · exact Or.inl ⟨htr, hfb⟩
    · exact Or.inr (Or.inl ⟨htr, Nat.lt_of_not_le hfb⟩)
  · exact Or.inr (Or.inr (Nat.lt_of_not_le htr))

/-- `\mathcal{R}_1` and `\mathcal{R}_2` are disjoint. -/
theorem not_inQSERegion1_and_inQSERegion2 {r β_tr β_fb : ℕ} :
    ¬ (InQSERegion1 r β_tr β_fb ∧ InQSERegion2 r β_tr β_fb) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  exact not_lt_of_ge h1 h2

/-- `\mathcal{R}_1` and `\mathcal{R}_3` are disjoint. -/
theorem not_inQSERegion1_and_inQSERegion3 {r β_tr β_fb : ℕ} :
    ¬ (InQSERegion1 r β_tr β_fb ∧ InQSERegion3 r β_tr) := by
  rintro ⟨⟨h1, _⟩, h3⟩
  exact not_lt_of_ge h1 h3

/-- `\mathcal{R}_2` and `\mathcal{R}_3` are disjoint. -/
theorem not_inQSERegion2_and_inQSERegion3 {r β_tr β_fb : ℕ} :
    ¬ (InQSERegion2 r β_tr β_fb ∧ InQSERegion3 r β_tr) := by
  rintro ⟨⟨h2, _⟩, h3⟩
  exact not_lt_of_ge h2 h3

/-- On `\mathcal{R}_1` (`0 < r`), optimal RD, one-shot ECSQ, analog feedback, and unquantized MMSE
all achieve the full QSE `1`. -/
theorem qse_on_region1 {r β_tr β_fb : ℕ} (hr : 0 < r) (h : InQSERegion1 r β_tr β_fb) :
    rdQSE r β_tr β_fb = 1 ∧ ecsqQSE r β_tr β_fb = 1 ∧
      afQSE r β_tr β_fb = 1 ∧ mmseQSE r β_tr = 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv : (1 : ℝ) ≤ (β_fb : ℝ) / (r : ℝ) :=
    (one_le_div hr_pos).mpr (Nat.cast_le.mpr h.2)
  have hrd : rdQSE r β_tr β_fb = 1 := by
    simp [rdQSE_def, h.1, min_eq_left hdiv]
  refine ⟨hrd, ?_, ?_, ?_⟩
  · rw [ecsqQSE_eq_rdQSE, hrd]
  · simp [afQSE_def, h.1, h.2]
  · simp [mmseQSE_def, h.1]

/-- On `\mathcal{R}_2` (`0 < r`), optimal RD and one-shot ECSQ achieve QSE `β_fb / r`, whereas
analog feedback collapses to QSE `0` while unquantized MMSE maintains QSE `1`. -/
theorem qse_on_region2 {r β_tr β_fb : ℕ} (hr : 0 < r) (h : InQSERegion2 r β_tr β_fb) :
    rdQSE r β_tr β_fb = (β_fb : ℝ) / (r : ℝ) ∧
      ecsqQSE r β_tr β_fb = (β_fb : ℝ) / (r : ℝ) ∧
      afQSE r β_tr β_fb = 0 ∧ mmseQSE r β_tr = 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv : (β_fb : ℝ) / (r : ℝ) ≤ 1 :=
    (div_le_one hr_pos).mpr (Nat.cast_le.mpr h.2.le)
  have hrd : rdQSE r β_tr β_fb = (β_fb : ℝ) / (r : ℝ) := by
    simp [rdQSE_def, h.1, min_eq_right hdiv]
  have hnot : ¬ r ≤ β_fb := not_le.mpr h.2
  refine ⟨hrd, ?_, ?_, ?_⟩
  · rw [ecsqQSE_eq_rdQSE, hrd]
  · simp [afQSE_def, hnot]
  · simp [mmseQSE_def, h.1]

/-- On `\mathcal{R}_3`, all schemes (RD, ECSQ, analog feedback, and unquantized MMSE) have QSE
`0`. -/
theorem qse_on_region3 {r β_tr β_fb : ℕ} (h : InQSERegion3 r β_tr) :
    rdQSE r β_tr β_fb = 0 ∧ ecsqQSE r β_tr β_fb = 0 ∧
      afQSE r β_tr β_fb = 0 ∧ mmseQSE r β_tr = 0 := by
  have hnot : ¬ r ≤ β_tr := not_le.mpr h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rdQSE_def, hnot]
  · simp [ecsqQSE_eq_rdQSE, rdQSE_def, hnot]
  · simp [afQSE_def, hnot]
  · simp [mmseQSE_def, hnot]

/-- **Strict superiority of one-shot ECSQ (and RD) over Analog Feedback in `\mathcal{R}_2`**:
whenever `r ≤ β_tr` and `0 < β_fb < r`, `0 = afQSE < ecsqQSE = rdQSE = β_fb / r`. -/
theorem afQSE_lt_ecsqQSE_on_region2 {r β_tr β_fb : ℕ} (hfb : 0 < β_fb)
    (h : InQSERegion2 r β_tr β_fb) :
    afQSE r β_tr β_fb < ecsqQSE r β_tr β_fb ∧ ecsqQSE r β_tr β_fb = rdQSE r β_tr β_fb := by
  have hr : 0 < r := lt_trans hfb h.2
  obtain ⟨hrd, hecsq, haf, _⟩ := qse_on_region2 hr h
  refine ⟨?_, ecsqQSE_eq_rdQSE r β_tr β_fb⟩
  rw [haf, hecsq]
  exact div_pos (Nat.cast_pos.mpr hfb) (Nat.cast_pos.mpr hr)

/-- On the diagonal `β_tr = β_fb` (Section 5 sum-rate experiment Figs. 4a–4b), RD, ECSQ, and analog
feedback all achieve the identical QSE (`1` when `r ≤ β_tr`, `0` when `β_tr < r`). -/
theorem qse_eq_on_diagonal {r β : ℕ} (hr : 0 < r) :
    rdQSE r β β = afQSE r β β ∧ ecsqQSE r β β = afQSE r β β := by
  by_cases hle : r ≤ β
  · obtain ⟨hrd, hecsq, haf, _⟩ := qse_on_region1 hr ⟨hle, hle⟩
    exact ⟨hrd.trans haf.symm, hecsq.trans haf.symm⟩
  · obtain ⟨hrd, hecsq, haf, _⟩ := qse_on_region3 (r := r) (β_tr := β) (β_fb := β)
      (Nat.lt_of_not_le hle)
    exact ⟨hrd.trans haf.symm, hecsq.trans haf.symm⟩

/-! ### 2. Section 5 synthetic multipath channel model and evaluation metrics -/

/-- Wideband Kronecker steering atom `(b(f_s * τ) ⊗ a(-(sin θ) / 2))` for a half-wavelength ULA
at physical AoD `θ` (`exp(i π m sin θ) = ulaSteeringVec M (-Real.sin θ / 2) m`) and subcarrier
spacing `f_s`, delay `τ` (`exp(-i 2 π n f_s τ) = delaySteeringVec N (f_s * τ) n`), indexed by
`ChannelIndex M N = Fin N × Fin M`. -/
@[expose]
def multipathAtom (M N : ℕ) (f_s θ τ : ℝ) : ChannelIndex M N → ℂ :=
  fun nm ↦ delaySteeringVec N (f_s * τ) nm.1 * ulaSteeringVec M (-Real.sin θ / 2) nm.2

/-- Synthetic multipath wideband channel covariance matrix (Section 5, item 1):
`Σ^h = ∑_{ℓ : Fin L} g_ℓ (b(τ_ℓ) ⊗ a(θ_ℓ)) (b(τ_ℓ) ⊗ a(θ_ℓ))ᴴ` with path powers `g_ℓ ≥ 0`
(unit powers `g_ℓ = 1` in Section 5, correcting the paper's typographical `a(τ_ℓ)` to `a(θ_ℓ)`). -/
@[expose]
def syntheticMultipathCovariance (M N L : ℕ) (f_s : ℝ) (g θ τ : Fin L → ℝ) :
    Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ :=
  ∑ ℓ : Fin L,
    (g ℓ : ℂ) • Matrix.vecMulVec (multipathAtom M N f_s (θ ℓ) (τ ℓ))
      (star (multipathAtom M N f_s (θ ℓ) (τ ℓ)))

/-- Every synthetic multipath covariance with nonnegative path powers is positive semidefinite. -/
theorem syntheticMultipathCovariance_posSemidef {M N L : ℕ} (f_s : ℝ) {g : Fin L → ℝ}
    (hg : ∀ ℓ, 0 ≤ g ℓ) (θ τ : Fin L → ℝ) :
    (syntheticMultipathCovariance M N L f_s g θ τ).PosSemidef := by
  classical
  have hterm : ∀ ℓ : Fin L,
      ((g ℓ : ℂ) • Matrix.vecMulVec (multipathAtom M N f_s (θ ℓ) (τ ℓ))
        (star (multipathAtom M N f_s (θ ℓ) (τ ℓ)))).PosSemidef := fun ℓ ↦ by
    let v : ChannelIndex M N → ℂ := multipathAtom M N f_s (θ ℓ) (τ ℓ)
    let rowMat : Matrix (Fin 1) (ChannelIndex M N) ℂ := Matrix.of fun _ j ↦ star (v j)
    have hrank1 : (Matrix.vecMulVec v (star v)).PosSemidef := by
      have heq : Matrix.vecMulVec v (star v) = rowMatᴴ * rowMat := by
        ext i j
        simp [rowMat, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self rowMat
    have hsmul : (g ℓ : ℂ) • Matrix.vecMulVec v (star v) =
        g ℓ • Matrix.vecMulVec v (star v) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact hrank1.smul (hg ℓ)
  unfold syntheticMultipathCovariance
  exact Finset.sum_induction _
    (fun A : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun ℓ _ ↦ hterm ℓ

/-- Normalized wideband channel estimation MSE:
`MSE_avg = (1 / (M * N)) * D`, where `D = E[‖h - h_hat‖²]`. -/
@[expose]
def normalizedMSE (M N : ℕ) (D : ℝ) : ℝ :=
  D / ((M * N : ℕ) : ℝ)

/-- Normalized MSE is nonnegative whenever total distortion `D ≥ 0`. -/
theorem normalizedMSE_nonneg (M N : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ normalizedMSE M N D :=
  div_nonneg hD (Nat.cast_nonneg _)

/-- Multi-user downlink ZF precoding SINR for user `k : Fin K` at subcarrier `n : Fin N`
(Section 5.2, equation preceding `\label{eq:ach_rate}`):
`SINR_{k,n} = |g_{k,k}[n]|² / (1 + ∑_{k' ≠ k} |g_{k,k'}[n]|²)` with
`g_{k,k'}[n] = √(P_{k'}) (h_k[n]ᴴ v_{k'}[n])`. -/
@[expose]
def zfUserSINR {M K : ℕ} (P : Fin K → ℝ) (h v : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  let g : Fin K → ℂ := fun k' ↦ (Real.sqrt (P k') : ℂ) * (star (h k) ⬝ᵥ v k')
  ‖g k‖ ^ 2 / (1 + ∑ k' ∈ Finset.univ.erase k, ‖g k'‖ ^ 2)

/-- Instantaneous achievable rate (in bits/s/Hz) for user `k` at a single subcarrier. -/
@[expose]
def zfUserRate {M K : ℕ} (P : Fin K → ℝ) (h v : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + zfUserSINR P h v k)

/-- Downlink average multi-user sum-rate over a coherence block of `T` OFDM symbols and `N`
subcarriers, with pilot subcarrier set `NpSet ⊆ Fin N` using `T_p` training
symbols (`T - T_p` data symbols on pilot subcarriers, `T` data symbols on non-pilot subcarriers),
total resource dimension `β = T * N`. -/
@[expose]
def zfAchievableSumRate {N K : ℕ} (T T_p : ℕ) (NpSet : Finset (Fin N))
    (ergRate : Fin K → Fin N → ℝ) : ℝ :=
  let β : ℝ := ((T * N : ℕ) : ℝ)
  ((T : ℝ) / β) * (∑ n ∈ NpSetᶜ, ∑ k : Fin K, ergRate k n) +
    (((T - T_p : ℕ) : ℝ) / β) * (∑ n ∈ NpSet, ∑ k : Fin K, ergRate k n)

/-- `zfUserSINR` is always nonnegative. -/
theorem zfUserSINR_nonneg {M K : ℕ} (P : Fin K → ℝ) (h v : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ zfUserSINR P h v k := by
  dsimp only [zfUserSINR]
  have hden : 0 < 1 + ∑ k' ∈ Finset.univ.erase k,
      ‖(Real.sqrt (P k') : ℂ) * (star (h k) ⬝ᵥ v k')‖ ^ 2 := by
    have hs : 0 ≤ ∑ k' ∈ Finset.univ.erase k,
        ‖(Real.sqrt (P k') : ℂ) * (star (h k) ⬝ᵥ v k')‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact div_nonneg (sq_nonneg _) hden.le

/-- `zfUserRate` is always nonnegative. -/
theorem zfUserRate_nonneg {M K : ℕ} (P : Fin K → ℝ) (h v : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ zfUserRate P h v k :=
  Real.logb_nonneg one_lt_two (by linarith [zfUserSINR_nonneg P h v k])

/-- `zfAchievableSumRate` is nonnegative whenever all per-user ergodic rates are nonnegative. -/
theorem zfAchievableSumRate_nonneg {N K : ℕ} (T T_p : ℕ) (NpSet : Finset (Fin N))
    {ergRate : Fin K → Fin N → ℝ} (hR : ∀ k n, 0 ≤ ergRate k n) :
    0 ≤ zfAchievableSumRate T T_p NpSet ergRate := by
  dsimp only [zfAchievableSumRate]
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hR _ _)
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hR _ _)

/-! ### 3. Joint intended-domain non-vacuity witnesses at Section 5 MIMO-OFDM parameters -/

/-- Canonical matrix `Uh : Matrix (ChannelIndex M N) (Fin r) ℂ` embedding the first `r` standard
basis vectors of `Fin (M * N)` via `(channelIndexEquivFin M N)`, orthonormal whenever
`r ≤ M * N`. -/
@[expose]
def canonicalSubspaceBasis (M N r : ℕ) :
    Matrix (ChannelIndex M N) (Fin r) ℂ :=
  fun nm j ↦ if (channelIndexEquivFin M N nm : ℕ) = (j : ℕ) then 1 else 0

/-- `canonicalSubspaceBasis M N r` has orthonormal columns (`Uhᴴ * Uh = 1`) whenever `r ≤ M * N`. -/
theorem canonicalSubspaceBasis_orthonormal {M N r : ℕ} (hr : r ≤ M * N) :
    (canonicalSubspaceBasis M N r)ᴴ * canonicalSubspaceBasis M N r = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, canonicalSubspaceBasis,
    Matrix.one_apply]
  have hsum : (∑ nm : ChannelIndex M N,
      star (if (channelIndexEquivFin M N nm : ℕ) = (i : ℕ) then (1 : ℂ) else 0) *
        (if (channelIndexEquivFin M N nm : ℕ) = (j : ℕ) then (1 : ℂ) else 0)) =
      ∑ k : Fin (M * N),
        star (if (k : ℕ) = (i : ℕ) then (1 : ℂ) else 0) *
          (if (k : ℕ) = (j : ℕ) then (1 : ℂ) else 0) :=
    Fintype.sum_equiv (channelIndexEquivFin M N) _ _ fun _ ↦ rfl
  rw [hsum]
  let fi : Fin (M * N) := ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  rw [Finset.sum_eq_single fi]
  · simp only [fi, ↓reduceIte, star_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  · intro k _ hkne
    have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hkne (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ fi) hmem

/-- **Section 5 Experiment 1 Witness (`M = 32, N = 32, r = 30, κ = 1/10`)**:
instantiates `thm_rate_asymp`, `thm_af_distortion_modified`, and `prop_ecsq_alpha` simultaneously
on the genuine `M = 32, N = 32, r = 30` wideband MIMO-OFDM channel at both Section 5 operating
points:
1. `(β_tr, β_fb) = (60, 60) ∈ \mathcal{R}_1`: RD, ECSQ, and AF all achieve QSE `1`.
2. `(β_tr, β_fb) = (60, 15) ∈ \mathcal{R}_2`: RD and ECSQ achieve QSE `1/2`, while AF yields `0`. -/
theorem section5_witness_r30 :
    let M : ℕ := 32
    let N : ℕ := 32
    let r : ℕ := 30
    let κ : ℝ := 1 / 10
    let Uh := canonicalSubspaceBasis M N r
    let lam : Fin r → ℝ := fun _ ↦ 1
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    let hSigma_psd := posSemidef_spectral_cov (fun _ ↦ zero_lt_one) (rfl : SigmaH = _)
    (InQSERegion1 r 60 60 ∧ rdQSE r 60 60 = 1 ∧ ecsqQSE r 60 60 = 1 ∧ afQSE r 60 60 = 1) ∧
    (InQSERegion2 r 60 15 ∧ rdQSE r 60 15 = 1 / 2 ∧ ecsqQSE r 60 15 = 1 / 2 ∧
      afQSE r 60 15 = 0) ∧
    (∀ᵐ X₀ ∂isotropicPilotMeasure M N 60 1,
      HasQualityScalingExponent (fun snrDL ↦
        ecsqDistortion r hSigma_psd ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id)
          (uplinkBitBudget M κ 15 snrDL)) (1 / 2)) ∧
    (∀ (X₀ : Matrix (ChannelIndex M N) (Fin 60) ℂ) (Psi : ℝ → Matrix (Fin 60) (Fin 15) ℂ),
      HasQualityScalingExponent (fun snrDL ↦
        afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id) (Psi snrDL))
        0) := by
  have hUh : (canonicalSubspaceBasis 32 32 30)ᴴ * canonicalSubspaceBasis 32 32 30 = 1 :=
    canonicalSubspaceBasis_orthonormal (by decide)
  have hlam : ∀ _ : Fin 30, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hR1 : InQSERegion1 30 60 60 := ⟨by decide, by decide⟩
  have hR2 : InQSERegion2 30 60 15 := ⟨by decide, by decide⟩
  obtain ⟨hrd1, hecsq1, haf1, _⟩ := qse_on_region1 (by decide) hR1
  obtain ⟨hrd2, hecsq2, haf2, _⟩ := qse_on_region2 (by decide) hR2
  have hhalf : ((15 : ℕ) : ℝ) / ((30 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hrd2' : rdQSE 30 60 15 = 1 / 2 := hrd2.trans hhalf
  refine ⟨⟨hR1, hrd1, hecsq1, haf1⟩, ⟨hR2, hrd2', hecsq2.trans hhalf, haf2⟩, ?_, ?_⟩
  · have hprop := prop_ecsq_alpha (M := 32) (N := 32) (r := 30) (β_tr := 60) (β_fb := 15)
      (by decide) (by decide) (κ := 1 / 10) (by norm_num) 0 hUh hlam
    filter_upwards [hprop] with X₀ ⟨_, hqse, _⟩
    rwa [hrd2'] at hqse
  · obtain ⟨_, hconv⟩ := thm_af_distortion_modified (M := 32) (N := 32) (r := 30) (β_tr := 60)
      (β_fb := 15) (by decide) (by decide) (by decide) (κ := 1 / 10) (by norm_num) 0 hUh hlam
    intro X₀ Psi
    exact (hconv (by decide) X₀ Psi).2

/-- **Section 5 Experiment 2 Witness (`M = 32, N = 32, r = 5, κ = 1/10`)**:
at the sparser channel rank `r = 5`, both `(60, 60)` and `(60, 15)` lie in `\mathcal{R}_1`, so RD,
ECSQ, and AF all achieve QSE `1`, while on-grid DFT compressed sensing still has QSE `0` for an
off-grid path channel (`exists_offGrid_ula_witness`). -/
theorem section5_witness_r5 :
    let M : ℕ := 32
    let N : ℕ := 32
    let r : ℕ := 5
    let κ : ℝ := 1 / 10
    let Uh := canonicalSubspaceBasis M N r
    let lam : Fin r → ℝ := fun _ ↦ 1
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    (InQSERegion1 r 60 60 ∧ InQSERegion1 r 60 15) ∧
    (rdQSE r 60 15 = 1 ∧ ecsqQSE r 60 15 = 1 ∧ afQSE r 60 15 = 1) ∧
    (∀ᵐ X₀ ∂isotropicPilotMeasure M N 60 1,
      HasQualityScalingExponent (fun snrDL ↦
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure 0 SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ 15 snrDL * Real.log 2)) 1) ∧
    (∀ᵐ X₀ ∂isotropicPilotMeasure M N 60 1,
      HasQualityScalingExponent (fun snrDL ↦
        InformationTheory.remoteOpDistortionRate
          (channelPilotJointMeasure 0 SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ 15 snrDL)) 1) ∧
    (∃ h : ChannelIndex M N → ℂ, 0 < csApproxResidualSq (dftDictionary M N 64 64) 1 h) := by
  have hUh : (canonicalSubspaceBasis 32 32 5)ᴴ * canonicalSubspaceBasis 32 32 5 = 1 :=
    canonicalSubspaceBasis_orthonormal (by decide)
  have hlam : ∀ _ : Fin 5, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hR1a : InQSERegion1 5 60 60 := ⟨by decide, by decide⟩
  have hR1b : InQSERegion1 5 60 15 := ⟨by decide, by decide⟩
  obtain ⟨hrd, hecsq, haf, _⟩ := qse_on_region1 (by decide) hR1b
  obtain ⟨hthm_rd, hthm_op, _⟩ := thm_rate_asymp (M := 32) (N := 32) (r := 5) (β_tr := 60)
    (β_fb := 15) (by decide) (by decide) (κ := 1 / 10) (by norm_num) 0 hUh hlam
  refine ⟨⟨hR1a, hR1b⟩, ⟨hrd, hecsq, haf⟩, ?_, ?_, exists_offGrid_ula_witness⟩
  · filter_upwards [hthm_rd] with X₀ ⟨_, hqse⟩
    rwa [hrd] at hqse
  · filter_upwards [hthm_op] with X₀ ⟨_, hqse⟩
    rwa [hrd] at hqse

/-! ### 4. Compiling counterexamples for `README.md#formalization-notes` source discrepancies -/

/-- **Counterexample for Section 2 Uplink Capacity (`L296` vs. `L885`)**: whenever `0 < M`,
`0 < κ`, `0 < snrDL`, and `(M : ℝ) * κ * snrDL < 1`, the unshifted formula `log₂(M κ snrDL)` at
`L296` is strictly negative, whereas `uplinkCapacity M κ snrDL = log₂(1 + M κ snrDL) > 0`. -/
theorem uplinkCapacity_naive_neg_of_lt {M : ℕ} (hM : 0 < M) {κ snrDL : ℝ} (hκ : 0 < κ)
    (hsnr : 0 < snrDL) (hlt : (M : ℝ) * κ * snrDL < 1) :
    Real.logb 2 ((M : ℝ) * κ * snrDL) < 0 ∧ 0 < uplinkCapacity M κ snrDL := by
  have hprod_pos : 0 < (M : ℝ) * κ * snrDL := by positivity
  refine ⟨?_, uplinkCapacity_pos hM hκ hsnr⟩
  rw [Real.logb_lt_iff_lt_rpow one_lt_two hprod_pos, Real.rpow_zero]
  exact hlt

/-- Concrete witness for `uplinkCapacity_naive_neg_of_lt` at Section 5's `M = 32, κ = 1/10` and
positive downlink SNR `snrDL = 1/10`: `log₂(M κ snrDL) < 0 < uplinkCapacity M κ snrDL`. -/
theorem uplinkCapacity_naive_counterexample :
    Real.logb 2 ((32 : ℝ) * (1 / 10 : ℝ) * (1 / 10 : ℝ)) < 0 ∧
      0 < uplinkCapacity 32 (1 / 10) (1 / 10) :=
  uplinkCapacity_naive_neg_of_lt (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- **Counterexample for Appendix C Rank Claim (`L965`)**: for any rank-`r` covariance
`SigmaH = Uh * diagonal lam * Uhᴴ` and any `X₀ : Matrix (Fin n) (Fin β_tr) ℂ`,
`(X₀ᴴ * SigmaH * X₀).rank ≤ r`; hence whenever `r < β_tr`, `X₀ᴴ * SigmaH * X₀` has rank strictly
less than `β_tr` and is never positive definite. -/
theorem rank_conjTranspose_mul_cov_mul_le {n r β_tr : ℕ} (lam : Fin r → ℝ)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) :
    (X₀ᴴ * SigmaH * X₀).rank ≤ r ∧
      (r < β_tr → (X₀ᴴ * SigmaH * X₀).rank < β_tr ∧ ¬ (X₀ᴴ * SigmaH * X₀).PosDef) := by
  have hfac : X₀ᴴ * SigmaH * X₀ =
      (X₀ᴴ * Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ))) * (Uhᴴ * X₀) := by
    rw [hSigma]
    simp only [Matrix.mul_assoc]
  have hrank : (X₀ᴴ * SigmaH * X₀).rank ≤ r := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  refine ⟨hrank, fun hlt ↦ ⟨lt_of_le_of_lt hrank hlt, fun hpos ↦ ?_⟩⟩
  have hunit : IsUnit (X₀ᴴ * SigmaH * X₀) := hpos.isUnit
  have hfull : (X₀ᴴ * SigmaH * X₀).rank = β_tr := by
    rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
  omega

/-- Concrete Section 5 witness (`M = 32, N = 32, r = 30, β_tr = 60`) for Appendix C `L965`:
`(X₀ᴴ * SigmaH * X₀).rank < 60` and `¬ (X₀ᴴ * SigmaH * X₀).PosDef`, whereas
`afPilotAutocorr μ SigmaH X₀` is `PosDef` (full rank `60`), and when `μ ≠ 0` omitting `μ μᴴ`
strictly lowers the `L965` quadratic form `c_i`. -/
theorem af_appC_rank_and_autocorr_counterexample :
    let M : ℕ := 32
    let N : ℕ := 32
    let r : ℕ := 30
    let β_tr : ℕ := 60
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ :=
      (canonicalSubspaceBasis M N r).submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℂ)) * Uh'ᴴ
    let μ : Fin (M * N) → ℂ := fun i ↦ if i.1 = 0 then 1 else 0
    let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
    let φ : Fin β_tr → ℂ := fun j ↦ if j.1 = 0 then 1 else 0
    (X₀ᴴ * SigmaH * X₀).rank < β_tr ∧
      ¬ (X₀ᴴ * SigmaH * X₀).PosDef ∧
      (afPilotAutocorr μ SigmaH X₀).PosDef ∧
      (star φ ⬝ᵥ (X₀ᴴ * SigmaH * X₀) *ᵥ φ).re <
        (star φ ⬝ᵥ (X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀) *ᵥ φ).re := by
  intro M N r β_tr e Uh' SigmaH μ X₀ φ
  have hSigma_psd : SigmaH.PosSemidef :=
    posSemidef_spectral_cov (fun _ ↦ zero_lt_one) (rfl : SigmaH = _)
  obtain ⟨_, hlt⟩ := rank_conjTranspose_mul_cov_mul_le (fun _ ↦ (1 : ℝ)) Uh' SigmaH rfl X₀
  obtain ⟨hrank, hnotpos⟩ := hlt (by decide)
  have hauto_pos : (afPilotAutocorr μ SigmaH X₀).PosDef := by
    rw [afPilotAutocorr_def, add_comm]
    let colMat : Matrix (Fin (M * N)) (Fin 1) ℂ := Matrix.of fun i _ ↦ μ i
    have h1 : (X₀ᴴ * SigmaH * X₀).PosSemidef := by
      have heq : X₀ᴴ * SigmaH * X₀ = (Uh'ᴴ * X₀)ᴴ * (Uh'ᴴ * X₀) := by
        have hdiag : Matrix.diagonal (fun _ : Fin r ↦ (1 : ℂ)) = 1 := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        dsimp only [SigmaH]
        rw [hdiag, Matrix.mul_one]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have h2 : (X₀ᴴ * Matrix.vecMulVec μ (star μ) * X₀).PosSemidef := by
      have hvec : Matrix.vecMulVec μ (star μ) = colMat * colMatᴴ := by
        ext i j; simp [colMat, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have heq : X₀ᴴ * Matrix.vecMulVec μ (star μ) * X₀ =
          (colMatᴴ * X₀)ᴴ * (colMatᴴ * X₀) := by
        rw [hvec]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hsum_psd : (X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀).PosSemidef := by
      have hsplit :
          X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀ =
            X₀ᴴ * SigmaH * X₀ + X₀ᴴ * Matrix.vecMulVec μ (star μ) * X₀ := by
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [hsplit]
      exact h1.add h2
    exact (Matrix.PosDef.one (n := Fin β_tr) (R := ℂ)).add_posSemidef hsum_psd
  have hquad_lt :
      (star φ ⬝ᵥ (X₀ᴴ * SigmaH * X₀) *ᵥ φ).re <
        (star φ ⬝ᵥ (X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀) *ᵥ φ).re := by
    have hsplit :
        X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀ =
          X₀ᴴ * SigmaH * X₀ + X₀ᴴ * Matrix.vecMulVec μ (star μ) * X₀ := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hdiff :
        0 < (star φ ⬝ᵥ (X₀ᴴ * Matrix.vecMulVec μ (star μ) * X₀) *ᵥ φ).re := by
      have hXφ : X₀ *ᵥ φ = μ := by
        ext i
        simp only [X₀, φ, μ, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · simp
        · intro b _ hb
          have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
          simp [hb0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hv : Matrix.vecMulVec μ (star μ) *ᵥ μ = μ := by
        ext i
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · dsimp only [μ]; simp
        · intro b _ hb
          have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
          have hμb : μ b = 0 := by
            dsimp only [μ]
            by_cases h0 : b.1 = 0
            · exact absurd h0 hb0
            · simp [h0]
          rw [hμb]; simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hd : (star μ ⬝ᵥ μ) = 1 := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · dsimp only [μ]; simp
        · intro b _ hb
          have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
          dsimp only [μ]
          split_ifs with h0
          · exact absurd h0 hb0
          · simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have heq_quad :
          star φ ⬝ᵥ (X₀ᴴ * Matrix.vecMulVec μ (star μ) * X₀) *ᵥ φ =
            star (X₀ *ᵥ φ) ⬝ᵥ Matrix.vecMulVec μ (star μ) *ᵥ (X₀ *ᵥ φ) := by
        simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      rw [heq_quad, hXφ, hv, hd, Complex.one_re]
      exact zero_lt_one
    linarith
  exact ⟨hrank, hnotpos, hauto_pos, hquad_lt⟩

/-- **Counterexample for Appendix B Spurious `- μ μᴴ` Term (`L871`)**: whenever
`(μᴴ Σ^u μ).re < ‖μ‖^4`, the subtracted matrix `mmseCovariance SigmaH Xtr - μ μᴴ` written at
`L871` fails positive semidefiniteness and hence cannot be a covariance matrix. -/
theorem not_posSemidef_mmseCovariance_sub_mean_outer {n p : ℕ} (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin p) ℂ)
    (hlt : (star μ ⬝ᵥ (mmseCovariance SigmaH Xtr) *ᵥ μ).re < (∑ i : Fin n, ‖μ i‖ ^ 2) ^ 2) :
    ¬ (mmseCovariance SigmaH Xtr - Matrix.vecMulVec μ (star μ)).PosSemidef := by
  intro hpsd
  have hnn : 0 ≤ (star μ ⬝ᵥ (mmseCovariance SigmaH Xtr - Matrix.vecMulVec μ (star μ)) *ᵥ μ).re :=
    (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg μ)).1
  have houter : (star μ ⬝ᵥ Matrix.vecMulVec μ (star μ) *ᵥ μ).re =
      (∑ i : Fin n, ‖μ i‖ ^ 2) ^ 2 := by
    have hmul : Matrix.vecMulVec μ (star μ) *ᵥ μ = (∑ j : Fin n, star (μ j) * μ j) • μ := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, mul_assoc]
      rw [← Finset.mul_sum, mul_comm]
    have hdot : star μ ⬝ᵥ Matrix.vecMulVec μ (star μ) *ᵥ μ =
        (∑ j : Fin n, star (μ j) * μ j) * (∑ i : Fin n, star (μ i) * μ i) := by
      rw [hmul, dotProduct_smul, smul_eq_mul, mul_comm]
      rfl
    have hsum : (∑ i : Fin n, star (μ i) * μ i) = ((∑ i : Fin n, ‖μ i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hdot, hsum, ← Complex.ofReal_mul, ← sq, Complex.ofReal_re]
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, houter] at hnn
  linarith

/-- Concrete Section 5 witness (`M = 32, N = 32, r = 30, β_tr = 60`) for Appendix B `L871`:
with nonzero pilot matrix `X₀` and `μ ≠ 0`, `mmseCovariance SigmaH X₀ - μ μᴴ` fails `PosSemidef`
while `mmseCovariance` is `PosSemidef` (the true covariance of `mmseEstimate` via
`law_mmseEstimate`). -/
theorem mmseCovariance_sub_mean_outer_counterexample :
    let M : ℕ := 32
    let N : ℕ := 32
    let r : ℕ := 30
    let β_tr : ℕ := 60
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ :=
      (canonicalSubspaceBasis M N r).submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℂ)) * Uh'ᴴ
    let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
    let μ : Fin (M * N) → ℂ := fun i ↦ if i.1 = 0 then 2 else 0
    (mmseCovariance SigmaH X₀).PosSemidef ∧
      ¬ (mmseCovariance SigmaH X₀ - Matrix.vecMulVec μ (star μ)).PosSemidef := by
  intro M N r β_tr e Uh' SigmaH X₀ μ
  have hSigma_psd : SigmaH.PosSemidef :=
    posSemidef_spectral_cov (fun _ ↦ zero_lt_one) (rfl : SigmaH = _)
  refine ⟨mmseCovariance_posSemidef hSigma_psd X₀,
    not_posSemidef_mmseCovariance_sub_mean_outer μ SigmaH X₀ ?_⟩
  have hle_Sigma :
      (star μ ⬝ᵥ mmseCovariance SigmaH X₀ *ᵥ μ).re ≤
        (star μ ⬝ᵥ SigmaH *ᵥ μ).re := by
    have hdiff := (mmseCovariance_le hSigma_psd X₀).dotProduct_mulVec_nonneg μ
    have hnn := (Complex.nonneg_iff.mp hdiff).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
    linarith
  have hquad_Sigma : (star μ ⬝ᵥ SigmaH *ᵥ μ).re ≤ 4 := by
    have hsig : star μ ⬝ᵥ SigmaH *ᵥ μ =
        star (Uh'ᴴ *ᵥ μ) ⬝ᵥ (Uh'ᴴ *ᵥ μ) := by
      have hdiag :
          Matrix.diagonal (fun _ : Fin r ↦ (1 : ℂ)) = (1 : Matrix (Fin r) (Fin r) ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      have hSigmaEq : SigmaH = Uh' * Uh'ᴴ := by
        dsimp only [SigmaH]
        rw [hdiag, Matrix.mul_one]
      rw [hSigmaEq]
      simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    have hre : (star (Uh'ᴴ *ᵥ μ) ⬝ᵥ (Uh'ᴴ *ᵥ μ)).re =
        ∑ i : Fin r, ‖(Uh'ᴴ *ᵥ μ) i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnorm : ∑ i : Fin r, ‖(Uh'ᴴ *ᵥ μ) i‖ ^ 2 = 4 := by
      have hvec : Uh'ᴴ *ᵥ μ = fun i : Fin r ↦ if i.1 = 0 then (2 : ℂ) else 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · have hUh0 : Uh' ⟨0, by decide⟩ i = if i.1 = 0 then (1 : ℂ) else 0 := by
            dsimp only [Uh', canonicalSubspaceBasis, Matrix.submatrix_apply, id_eq]
            rw [e.apply_symm_apply]
            simp [eq_comm]
          rw [hUh0]
          by_cases hi : i.1 = 0 <;> simp [hi, μ]
        · intro b _ hb
          have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
          dsimp only [μ]
          split_ifs with h0
          · exact absurd h0 hb0
          · simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hvec, Finset.sum_eq_single ⟨0, by decide⟩]
      · norm_num
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [hb0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsig, hre, hnorm]
  have hsum : ∑ i : Fin (M * N), ‖μ i‖ ^ 2 = 4 := by
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · dsimp only [μ]; norm_num
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      dsimp only [μ]
      split_ifs with h0
      · exact absurd h0 hb0
      · norm_num
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum]
  linarith

end Papers.arxiv_2207_10591
