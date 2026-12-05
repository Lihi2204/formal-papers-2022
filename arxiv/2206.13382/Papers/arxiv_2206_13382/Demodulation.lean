module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "Multicarrier
   Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions",
   arXiv:2206.13382 (v1), https://arxiv.org/abs/2206.13382. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13382.Defs
public import Papers.arxiv_2206_13382.PulseOrthogonality
public import Papers.arxiv_2206_13382.Modulation
public import Papers.arxiv_2206_13382.ChannelMatrix
public import Papers.arxiv_2206_13382.DemodulationKernel

/-!
# ODDM Demodulation and Delay-Doppler Domain Input-Output Relation

Sample-wise delay-Doppler (DD) domain channel input-output relations (eq. (7), )
and vectorized matrix bridge `y = H x + z` (eq. (8)) from Section III-A of Hai Lin and Jinhong
Yuan, *Multicarrier Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine
Resolutions* (`arXiv:2206.13382v1`).

## Main definitions

- `NoCrossDelayOverlap`: guard-separation condition used when Doppler shifts wrap modulo `N`.
- `NoTailSuffixLeak`: sharp cyclic-suffix boundary condition governing non-wrapping Doppler shifts.
- `ddChannelGridPaths`: canonical path list enumerating a `(2K + 1) × L` channel grid `G`.

## Main theorems

- `ddReceivedSignal_eq_sum_cpOddmWaveform`: bridge between the physical doubly-selective channel
  output on `cpOddmWaveform` (first line of eq. (6)) and `ddReceivedSignal`.
- `noTailSuffixLeak_of_le`, `noTailSuffixLeak_of_headGuard`,
  `noTailSuffixLeak_of_noCrossDelayOverlap`: sufficient conditions ensuring `NoTailSuffixLeak`.
- `ddDemod_eq_sum_general`: general sample-wise DD input-output relation with `dopplerWrapFactor`.
- `ddDemod_eq_sum_of_no_doppler_wrap`, `ddDemod_eq_sum_of_no_doppler_wrap_interior`: exact eq. (7)
  input-output relations when `(n : ℤ) - p.k ∈ {0, ..., N - 1}` (the `_interior` version removes
  every restriction on `X` for `m ≤ M - 2Q`).
- `ddDemod_eq_channelMatrix_mulVec_add`, `ddDemod_eq_channelMatrix_mulVec_add_interior`,
  `ddDemod_noiseless_eq_channelMatrix_mulVec`,
  `ddDemod_noiseless_eq_channelMatrix_mulVec_interior`: noisy (`y = H x + z`) and noiseless
  vectorized matrix bridges to `ddEquivalentChannelMatrix` (eqs. (7)–(8)).

## Source correspondence

From `icc2022_CR.tex` (`arXiv:2206.13382v1`):
- Section III-A, eq. (6) (`icc2022_CR.tex:585-589`): `ddReceivedSignal_eq_sum_cpOddmWaveform`.
- Section III-A, eq. (7) (`icc2022_CR.tex:592-599`): `ddDemod_eq_sum_general`,
  `ddDemod_eq_sum_of_no_doppler_wrap`, `ddDemod_eq_sum_of_no_doppler_wrap_interior`.
- Section III-A, eqs. (7)–(8) (`icc2022_CR.tex:600-616`): `ddChannelGridPaths`,
  `ddDemod_eq_channelMatrix_mulVec_add`, `ddDemod_eq_channelMatrix_mulVec_add_interior`,
  `ddDemod_noiseless_eq_channelMatrix_mulVec`,
  `ddDemod_noiseless_eq_channelMatrix_mulVec_interior`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2206_13382

/-! ### 1. Delay-Domain Overlap and Tail-Suffix Conditions -/

/-- Cross-delay non-overlap condition at received symbol `m` and path delay `l`: every transmit
symbol `m'` other than the congruent source `[m - l]_M` either lies at least `2Q` delay bins
away from `m` modulo `M` or carries zero transmit symbol `X m' n' = 0`. -/
def NoCrossDelayOverlap (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (l : ℕ) : Prop :=
  ∀ m' : Fin P.M,
    (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) →
    (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) →
    (2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ)| ∧
      2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) - (P.M : ℤ)| ∧
      2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) + (P.M : ℤ)|) ∨
    (∀ n' : Fin P.N, X m' n' = 0)

theorem noCrossDelayOverlap_def (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (l : ℕ) :
    NoCrossDelayOverlap P X m l ↔
      ∀ m' : Fin P.M,
        (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) →
        (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) →
        (2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ)| ∧
          2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) - (P.M : ℤ)| ∧
          2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) + (P.M : ℤ)|) ∨
        (∀ n' : Fin P.N, X m' n' = 0) := by
  unfold NoCrossDelayOverlap; rfl

/-- Sharp cyclic-suffix guard condition at received symbol `m` and path delay `l`: whenever a
transmit symbol `m'` falls in the missing cyclic-suffix tail overlap regime
`(m' : ℤ) + l - m < -(M - 2Q)`, its Doppler column vanishes (`X m' n' = 0`). -/
def NoTailSuffixLeak (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (l : ℕ) : Prop :=
  ∀ m' : Fin P.M,
    (m' : ℤ) + (l : ℤ) - (m : ℤ) < -((P.M : ℤ) - 2 * (P.Q : ℤ)) →
    ∀ n' : Fin P.N, X m' n' = 0

theorem noTailSuffixLeak_def (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (l : ℕ) :
    NoTailSuffixLeak P X m l ↔
      ∀ m' : Fin P.M,
        (m' : ℤ) + (l : ℤ) - (m : ℤ) < -((P.M : ℤ) - 2 * (P.Q : ℤ)) →
        ∀ n' : Fin P.N, X m' n' = 0 := by
  unfold NoTailSuffixLeak; rfl

/-- In the interior range `m ≤ M - 2Q`, `NoTailSuffixLeak` holds automatically for every transmit
symbol matrix `X` and path delay `l`. -/
theorem noTailSuffixLeak_of_le (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    {m : Fin P.M} (hm : (m : ℕ) ≤ P.M - 2 * P.Q) (l : ℕ) :
    NoTailSuffixLeak P X m l := by
  intro m' hlt _
  exfalso
  have hQM : 2 * P.Q ≤ P.M := Nat.le_of_lt P.hQM
  omega

/-- A head guard of zero-padded symbols at indices `m'` with `m' + l < 2Q - 1` ensures
`NoTailSuffixLeak P X m l` for every received index `m : Fin P.M`. -/
theorem noTailSuffixLeak_of_headGuard (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (l : ℕ)
    (hguard : ∀ m' : Fin P.M, (m' : ℕ) + l < 2 * P.Q - 1 → ∀ n' : Fin P.N, X m' n' = 0) :
    NoTailSuffixLeak P X m l := by
  intro m' hlt n'
  have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
  have hQ : 0 < P.Q := P.hQ
  exact hguard m' (by omega) n'

/-- `NoCrossDelayOverlap` implies `NoTailSuffixLeak`. -/
theorem noTailSuffixLeak_of_noCrossDelayOverlap (P : DDSystemParams)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (l : ℕ)
    (hno_ov : NoCrossDelayOverlap P X m l) :
    NoTailSuffixLeak P X m l := by
  intro m' hlt n'
  have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
  have hQM : 2 * (P.Q : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hQM
  have hne0 : (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) := by omega
  have hneM : (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) := by omega
  rcases hno_ov m' hne0 hneM with ⟨_, _, hsepP⟩ | hx0
  · exfalso
    rw [le_abs] at hsepP
    omega
  · exact hx0 n'

/-! ### 2. Linearity Reduction and General DD Input-Output Relation (eq. (7)) -/

private def pathSig (P : DDSystemParams) (a : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (paths : List DDChannelPath) (t : ℝ) : ℂ :=
  (paths.map fun p ↦
    ∑ m' : Fin P.M, ∑ n' : Fin P.N,
      p.h * X m' n' *
        (cpPulseTrain P a (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (p.k : ℝ)) *
            (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))))).sum

private def pathMatchedIntegrand (P : DDSystemParams) (a : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (n : Fin P.N) (p : DDChannelPath) (m' : Fin P.M) (n' : Fin P.N)
    (t : ℝ) : ℂ :=
  p.h * X m' n' *
    (cpPulseTrain P a (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      ((((n' : ℝ) + (p.k : ℝ)) *
        (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
        ((P.N : ℝ) * P.T))) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((p.k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
    (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

private lemma integrable_path_matched_term {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N) (p : DDChannelPath)
    (m' : Fin P.M) (n' : Fin P.N) :
    Integrable (pathMatchedIntegrand P a X m n p m' n') volume := by
  refine ((integrable_ddPathKernel a m m' n n' p.l p.k).const_mul (p.h * X m' n')).congr
    (.of_forall fun t ↦ ?_)
  dsimp only [pathMatchedIntegrand]
  rw [ddPathKernelIntegrand_apply]
  ring

private lemma integrable_paths_matched_sum {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N) (paths : List DDChannelPath) :
    Integrable (fun t : ℝ ↦ pathSig P a X paths t *
      (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) volume := by
  induction paths with
  | nil => simp [pathSig]
  | cons p ps ih =>
    have hcons :
        (fun t : ℝ ↦ pathSig P a X (p :: ps) t *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) =
        fun t : ℝ ↦
          (∑ m' : Fin P.M, ∑ n' : Fin P.N, pathMatchedIntegrand P a X m n p m' n' t) +
          pathSig P a X ps t *
            (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
      ext t
      simp only [pathSig, pathMatchedIntegrand, List.map_cons, List.sum_cons,
        add_mul, Finset.sum_mul]
    rw [hcons]
    refine (integrable_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun n' _ ↦
        integrable_path_matched_term a X m n p m' n').add ih

/-- Exact bridge connecting `ddReceivedSignal` (the expanded second line of eq. (6),
`icc2022_CR.tex:587-588`) to the physical doubly-selective channel output on `cpOddmWaveform`
(the first line of eq. (6), `icc2022_CR.tex:586`). -/
theorem ddReceivedSignal_eq_sum_cpOddmWaveform (P : DDSystemParams) (ucp : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath) (z : ℝ → ℂ) (t : ℝ) :
    ddReceivedSignal P ucp X paths z t =
      (paths.map fun p ↦
        p.h * cpOddmWaveform P ucp X (t - (p.l : ℝ) * P.delayRes) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * (t - (p.l : ℝ) * P.delayRes)) /
              ((P.N : ℝ) * P.T)))).sum + z t := by
  rw [ddReceivedSignal_def]
  dsimp only
  congr 2
  refine List.map_congr_left fun p _ ↦ ?_
  rw [cpOddmWaveform_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  have harg : t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes =
      t - (p.l : ℝ) * P.delayRes - (m' : ℝ) * P.delayRes := by
    push_cast; ring
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (p.k : ℝ)) *
            (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) =
      Complex.exp (2 * Real.pi * Complex.I *
          (((n' : ℝ) * (t - (p.l : ℝ) * P.delayRes - (m' : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.k : ℝ) * (t - (p.l : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [DDSystemParams.delayRes_def]
    have hM : (P.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hM.ne'
    have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
    have hT : (P.T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.T_ne_zero
    push_cast
    field_simp [hM, hN, hT]
    ring
  rw [harg, mul_assoc (p.h * X m' n' * (ucp _ : ℂ)), hexp]
  push_cast
  ring

/-- Exact kernel-integral expansion of the ODDM matched-filter output `Y(m, n)` before
applying delay/Doppler orthogonality reductions. -/
theorem ddMatchedFilter_ddReceivedSignal_eq_sum (P : DDSystemParams)
    (a : SqrtNyquistPulse P) (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath)
    {z : ℝ → ℂ} (hz : MemLp z 2 volume) (m : Fin P.M) (n : Fin P.N) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X paths z) m n =
      (paths.map fun p ↦ ∑ m' : Fin P.M, ∑ n' : Fin P.N,
        p.h * X m' n' * ddPathKernelIntegral P a m m' n n' p.l p.k).sum +
        ddMatchedFilter P (pulseTrain P a) z m n := by
  have hsplit : ddReceivedSignal P (cpPulseTrain P a) X paths z =
      fun t ↦ pathSig P a X paths t + z t := by
    ext t; exact ddReceivedSignal_apply P (cpPulseTrain P a) X paths z t
  rw [hsplit, ddMatchedFilter_add P (pulseTrain P a) (pathSig P a X paths) z m n
    (integrable_paths_matched_sum a X m n paths)
    (integrable_memLp_two_mul_pulseTrain_exp a hz m n)]
  clear hsplit
  congr 1
  induction paths with
  | nil => simp [pathSig]
  | cons p ps ih =>
    have hcons : pathSig P a X (p :: ps) =
        fun t ↦ pathSig P a X [p] t + pathSig P a X ps t := by
      ext t; simp [pathSig]
    rw [hcons, ddMatchedFilter_add P (pulseTrain P a) (pathSig P a X [p]) (pathSig P a X ps) m n
      (integrable_paths_matched_sum a X m n [p])
      (integrable_paths_matched_sum a X m n ps),
      List.map_cons, List.sum_cons, ih]
    congr 1
    rw [ddMatchedFilter_def]
    have h1 : (fun t : ℝ ↦ pathSig P a X [p] t *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) =
        fun t : ℝ ↦ ∑ m' : Fin P.M, ∑ n' : Fin P.N, pathMatchedIntegrand P a X m n p m' n' t := by
      ext t
      simp only [pathSig, pathMatchedIntegrand, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Finset.sum_mul]
    rw [h1, integral_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun n' _ ↦
        integrable_path_matched_term a X m n p m' n']
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [integral_finsetSum _ fun n' _ ↦
      integrable_path_matched_term a X m n p m' n']
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [ddPathKernelIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [pathMatchedIntegrand]; ring

private lemma not_dvd_of_ne_natMod {P : DDSystemParams} {n n' : Fin P.N} {k : ℤ} {n₀ : Fin P.N}
    (hn₀ : (n₀ : ℕ) = Int.natMod ((n : ℤ) - k) P.N) (hne : n' ≠ n₀) :
    ¬ (P.N : ℤ) ∣ ((n : ℤ) - ((n' : ℤ) + k)) := by
  rintro ⟨q, hq⟩
  have hmod_nonneg : 0 ≤ ((n : ℤ) - k) % (P.N : ℤ) :=
    Int.emod_nonneg ((n : ℤ) - k) (by exact_mod_cast P.hN.ne')
  have hn₀_val : ((n₀ : ℕ) : ℤ) = ((n : ℤ) - k) % (P.N : ℤ) := by
    rw [hn₀, Int.natMod]; exact Int.toNat_of_nonneg hmod_nonneg
  have h1 : ((n : ℤ) - k) % (P.N : ℤ) = (n' : ℤ) % (P.N : ℤ) := by
    have : (n : ℤ) - k = (n' : ℤ) + (P.N : ℤ) * q := by linarith
    rw [this, Int.add_mul_emod_self_left]
  have hn'0 : 0 ≤ (n' : ℤ) := Int.natCast_nonneg _
  have hn'N : (n' : ℤ) < (P.N : ℤ) := Int.ofNat_lt.mpr n'.isLt
  rw [Int.emod_eq_of_lt hn'0 hn'N, ← hn₀_val] at h1
  exact hne (Fin.ext (Int.ofNat.inj h1.symm))

private lemma single_path_demod_eq_general (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N) (p : DDChannelPath)
    {L : ℕ} (hL : L + 2 * P.Q ≤ P.M + 1) (hl : p.l < L)
    (hno_ov : NoCrossDelayOverlap P X m p.l) :
    (∑ m' : Fin P.M, ∑ n' : Fin P.N, p.h * X m' n' *
        ddPathKernelIntegral P a m m' n n' p.l p.k) =
      p.h * dopplerWrapFactor P a (-(((n : ℤ) - p.k) / (P.N : ℤ))) *
        ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  let n₀ : Fin P.N := ⟨Int.natMod ((n : ℤ) - p.k) P.N, Int.natMod_lt P.hN.ne'⟩
  let r : ℤ := -(((n : ℤ) - p.k) / (P.N : ℤ))
  have hN_pos : (0 : ℤ) < (P.N : ℤ) := Int.ofNat_lt.mpr P.hN
  have hmod_nonneg : 0 ≤ ((n : ℤ) - p.k) % (P.N : ℤ) :=
    Int.emod_nonneg ((n : ℤ) - p.k) (by omega)
  have hn₀_val : ((n₀ : ℕ) : ℤ) = ((n : ℤ) - p.k) % (P.N : ℤ) := by
    dsimp only [n₀, Int.natMod]; exact Int.toNat_of_nonneg hmod_nonneg
  have hnk : (n : ℤ) - p.k = (n₀ : ℤ) - r * (P.N : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv ((n : ℤ) - p.k) (P.N : ℤ)
    dsimp only [r]; linarith [hn₀_val]
  have hQM : 2 * (P.Q : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hQM
  have hinner_n : ∀ m' : Fin P.M,
      -(((P.M : ℤ) - 2 * (P.Q : ℤ))) ≤ (m' : ℤ) + (p.l : ℤ) - (m : ℤ) →
      (∑ n' : Fin P.N, p.h * X m' n' * ddPathKernelIntegral P a m m' n n' p.l p.k) =
        p.h * X m' n₀ * ddPathKernelIntegral P a m m' n n₀ p.l p.k := by
    intro m' htail
    rw [Finset.sum_eq_single n₀]
    · intro n' _ hne
      have hndvd := not_dvd_of_ne_natMod (n₀ := n₀) rfl hne
      rw [ddPathKernelIntegral_eq_zero_of_not_dvd_of_tail_ge a m m' n n' p.k hL hl htail hndvd,
        mul_zero]
    · intro hn₀; exact False.elim (hn₀ (Finset.mem_univ n₀))
  have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
  have hl_hi : (p.l : ℤ) ≤ (P.M : ℤ) - 2 * (P.Q : ℤ) := by omega
  by_cases hlm : (p.l : ℕ) ≤ (m : ℕ)
  · let m₀ : Fin P.M := ⟨(m : ℕ) - (p.l : ℕ), by omega⟩
    have hm₀_ml : (m₀ : ℤ) + (p.l : ℤ) = (m : ℤ) := by dsimp only [m₀]; omega
    rw [Finset.sum_eq_single m₀]
    · rw [hinner_n m₀ (by omega), ddPathKernelIntegral_of_le_eq P a n n₀ hm₀_ml hnk]
      have hm₀_idx : (⟨Int.natMod ((m : ℤ) - (p.l : ℤ)) P.M, Int.natMod_lt P.hM.ne'⟩ : Fin P.M) =
          m₀ := by
        apply Fin.ext; dsimp only [m₀, Int.natMod]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have hnonneg : 0 ≤ (m : ℤ) - (p.l : ℤ) := by omega
      simp only [ddCyclicShiftSymbol_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg)),
        hm₀_idx, n₀, r]
      ring
    · intro m' _ hne
      have hne0 : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) := by
        intro heq; apply hne; apply Fin.ext; dsimp only [m₀]; omega
      have hneM : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) := by
        have hm'M : (m' : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m'.isLt; omega
      refine Finset.sum_eq_zero fun n' _ ↦ ?_
      rcases hno_ov m' hne0 hneM with ⟨hs0, hsM, hsP⟩ | hx0
      · rw [ddPathKernelIntegral_eq_zero_of_separated P a n n' p.k hL hl hs0 hsM hsP, mul_zero]
      · rw [hx0 n', mul_zero, zero_mul]
    · intro hm₀; exact False.elim (hm₀ (Finset.mem_univ m₀))
  · let m₀ : Fin P.M := ⟨(m : ℕ) + P.M - (p.l : ℕ), by omega⟩
    have hm₀_ml : (m₀ : ℤ) + (p.l : ℤ) = (m : ℤ) + (P.M : ℤ) := by dsimp only [m₀]; omega
    rw [Finset.sum_eq_single m₀]
    · rw [hinner_n m₀ (by omega), ddPathKernelIntegral_of_lt_eq P a n n₀ hm₀_ml hnk]
      have hm₀_idx : (⟨Int.natMod ((m : ℤ) - (p.l : ℤ)) P.M, Int.natMod_lt P.hM.ne'⟩ : Fin P.M) =
          m₀ := by
        apply Fin.ext; dsimp only [m₀, Int.natMod]
        have hmod : ((m : ℤ) - (p.l : ℤ)) % (P.M : ℤ) = (m : ℤ) + (P.M : ℤ) - (p.l : ℤ) := by
          have : (m : ℤ) - (p.l : ℤ) = ((m : ℤ) + (P.M : ℤ) - (p.l : ℤ)) + (-1) * (P.M : ℤ) := by
            ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod]; omega
      have hneg : ¬ (0 ≤ (m : ℤ) - (p.l : ℤ)) := by omega
      simp only [ddCyclicShiftSymbol_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h)),
        hm₀_idx, n₀, r]
      ring
    · intro m' _ hne
      have hne0 : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) := by omega
      have hneM : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) := by
        intro heq; apply hne; apply Fin.ext; dsimp only [m₀]; omega
      refine Finset.sum_eq_zero fun n' _ ↦ ?_
      rcases hno_ov m' hne0 hneM with ⟨hs0, hsM, hsP⟩ | hx0
      · rw [ddPathKernelIntegral_eq_zero_of_separated P a n n' p.k hL hl hs0 hsM hsP, mul_zero]
      · rw [hx0 n', mul_zero, zero_mul]
    · intro hm₀; exact False.elim (hm₀ (Finset.mem_univ m₀))

/-- General sample-wise DD domain channel input-output relation (eq. (7), ,
`icc2022_CR.tex:593-599`), including the Doppler wrap-around factor `dopplerWrapFactor` when
`(n : ℤ) - p.k` falls outside `{0, ..., N - 1}`. -/
theorem ddDemod_eq_sum_general (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath) {z : ℝ → ℂ}
    (hz : MemLp z 2 volume) (m : Fin P.M) (n : Fin P.N)
    {L : ℕ} (hL : L + 2 * P.Q ≤ P.M + 1)
    (hpaths : ∀ p ∈ paths, p.l < L)
    (hno_ov : ∀ p ∈ paths, NoCrossDelayOverlap P X m p.l) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X paths z) m n =
      (paths.map fun p ↦
        p.h * dopplerWrapFactor P a (-(((n : ℤ) - p.k) / (P.N : ℤ))) *
          ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))).sum +
        ddMatchedFilter P (pulseTrain P a) z m n := by
  rw [ddMatchedFilter_ddReceivedSignal_eq_sum P a X paths hz m n]
  congr 2
  exact List.map_congr_left fun p hp ↦
    single_path_demod_eq_general P a X m n p hL (hpaths p hp) (hno_ov p hp)

/-! ### 3. Sharp Non-Wrapping DD Input-Output Relation (eq. (7)) -/

private lemma single_path_demod_eq_no_doppler_wrap (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N) (p : DDChannelPath)
    {L : ℕ} (hL : L + 2 * P.Q ≤ P.M + 1) (hl : p.l < L)
    (htail : NoTailSuffixLeak P X m p.l)
    (hdop : 0 ≤ (n : ℤ) - p.k ∧ (n : ℤ) - p.k < (P.N : ℤ)) :
    (∑ m' : Fin P.M, ∑ n' : Fin P.N, p.h * X m' n' *
        ddPathKernelIntegral P a m m' n n' p.l p.k) =
      p.h * ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  let n₀ : Fin P.N := ⟨Int.natMod ((n : ℤ) - p.k) P.N, Int.natMod_lt P.hN.ne'⟩
  have hn₀_eq : (n₀ : ℤ) = (n : ℤ) - p.k := by
    dsimp only [n₀, Int.natMod]
    have hmod : ((n : ℤ) - p.k) % (P.N : ℤ) = (n : ℤ) - p.k :=
      Int.emod_eq_of_lt hdop.1 hdop.2
    rw [hmod]
    omega
  have hn₀_add : (n₀ : ℤ) + p.k = (n : ℤ) := by linarith
  have hnk0 : (n : ℤ) - p.k = (n₀ : ℤ) - 0 * (P.N : ℤ) := by linarith
  have hQM : 2 * (P.Q : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hQM
  have hinner_n : ∀ m' : Fin P.M,
      -(((P.M : ℤ) - 2 * (P.Q : ℤ))) ≤ (m' : ℤ) + (p.l : ℤ) - (m : ℤ) →
      (∑ n' : Fin P.N, p.h * X m' n' * ddPathKernelIntegral P a m m' n n' p.l p.k) =
        p.h * X m' n₀ * ddPathKernelIntegral P a m m' n n₀ p.l p.k := by
    intro m' htail_m'
    rw [Finset.sum_eq_single n₀]
    · intro n' _ hne
      have hndvd := not_dvd_of_ne_natMod (n₀ := n₀) rfl hne
      rw [ddPathKernelIntegral_eq_zero_of_not_dvd_of_tail_ge a m m' n n' p.k hL hl
        htail_m' hndvd, mul_zero]
    · intro hn₀; exact False.elim (hn₀ (Finset.mem_univ n₀))
  have hcross_zero : ∀ m' : Fin P.M,
      (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) →
      (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) →
      (∑ n' : Fin P.N, p.h * X m' n' * ddPathKernelIntegral P a m m' n n' p.l p.k) = 0 := by
    intro m' hne0 hneM
    by_cases hlt : (m' : ℤ) + (p.l : ℤ) - (m : ℤ) < -((P.M : ℤ) - 2 * (P.Q : ℤ))
    · refine Finset.sum_eq_zero fun n' _ ↦ ?_
      rw [htail m' hlt n', mul_zero, zero_mul]
    · push Not at hlt
      rw [hinner_n m' hlt,
        ddPathKernelIntegral_eq_zero_of_doppler_match_ne P a n n₀ p.k hL hl hn₀_add hne0 hneM,
        mul_zero]
  have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
  have hl_hi : (p.l : ℤ) ≤ (P.M : ℤ) - 2 * (P.Q : ℤ) := by omega
  by_cases hlm : (p.l : ℕ) ≤ (m : ℕ)
  · let m₀ : Fin P.M := ⟨(m : ℕ) - (p.l : ℕ), by omega⟩
    have hm₀_ml : (m₀ : ℤ) + (p.l : ℤ) = (m : ℤ) := by dsimp only [m₀]; omega
    rw [Finset.sum_eq_single m₀]
    · rw [hinner_n m₀ (by omega), ddPathKernelIntegral_of_le_eq P a n n₀ hm₀_ml hnk0,
        dopplerWrapFactor_zero]
      have hm₀_idx : (⟨Int.natMod ((m : ℤ) - (p.l : ℤ)) P.M, Int.natMod_lt P.hM.ne'⟩ : Fin P.M) =
          m₀ := by
        apply Fin.ext; dsimp only [m₀, Int.natMod]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have hnonneg : 0 ≤ (m : ℤ) - (p.l : ℤ) := by omega
      simp only [ddCyclicShiftSymbol_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg)),
        hm₀_idx, n₀]
      ring
    · intro m' _ hne
      have hne0 : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) := by
        intro heq; apply hne; apply Fin.ext; dsimp only [m₀]; omega
      have hneM : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) := by
        have hm'M : (m' : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m'.isLt; omega
      exact hcross_zero m' hne0 hneM
    · intro hm₀; exact False.elim (hm₀ (Finset.mem_univ m₀))
  · let m₀ : Fin P.M := ⟨(m : ℕ) + P.M - (p.l : ℕ), by omega⟩
    have hm₀_ml : (m₀ : ℤ) + (p.l : ℤ) = (m : ℤ) + (P.M : ℤ) := by dsimp only [m₀]; omega
    rw [Finset.sum_eq_single m₀]
    · rw [hinner_n m₀ (by omega), ddPathKernelIntegral_of_lt_eq P a n n₀ hm₀_ml hnk0,
        dopplerWrapFactor_zero]
      have hm₀_idx : (⟨Int.natMod ((m : ℤ) - (p.l : ℤ)) P.M, Int.natMod_lt P.hM.ne'⟩ : Fin P.M) =
          m₀ := by
        apply Fin.ext; dsimp only [m₀, Int.natMod]
        have hmod : ((m : ℤ) - (p.l : ℤ)) % (P.M : ℤ) = (m : ℤ) + (P.M : ℤ) - (p.l : ℤ) := by
          have : (m : ℤ) - (p.l : ℤ) = ((m : ℤ) + (P.M : ℤ) - (p.l : ℤ)) + (-1) * (P.M : ℤ) := by
            ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod]; omega
      have hneg : ¬ (0 ≤ (m : ℤ) - (p.l : ℤ)) := by omega
      simp only [ddCyclicShiftSymbol_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h)),
        hm₀_idx, n₀]
      ring
    · intro m' _ hne
      have hne0 : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) := by omega
      have hneM : (m' : ℤ) + (p.l : ℤ) ≠ (m : ℤ) + (P.M : ℤ) := by
        intro heq; apply hne; apply Fin.ext; dsimp only [m₀]; omega
      exact hcross_zero m' hne0 hneM
    · intro hm₀; exact False.elim (hm₀ (Finset.mem_univ m₀))

/-- Sample-wise DD domain channel input-output relation (eq. (7), ,
`icc2022_CR.tex:593-599`) when `(n : ℤ) - p.k ∈ {0, ..., N - 1}` (no Doppler wrap-around) under
the sharp tail-suffix guard `NoTailSuffixLeak P X m p.l`. -/
theorem ddDemod_eq_sum_of_no_doppler_wrap (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath) {z : ℝ → ℂ}
    (hz : MemLp z 2 volume) (m : Fin P.M) (n : Fin P.N)
    {L : ℕ} (hL : L + 2 * P.Q ≤ P.M + 1)
    (hpaths : ∀ p ∈ paths, p.l < L)
    (htail : ∀ p ∈ paths, NoTailSuffixLeak P X m p.l)
    (hdop : ∀ p ∈ paths, 0 ≤ (n : ℤ) - p.k ∧ (n : ℤ) - p.k < (P.N : ℤ)) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X paths z) m n =
      (paths.map fun p ↦
        p.h * ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))).sum +
        ddMatchedFilter P (pulseTrain P a) z m n := by
  rw [ddMatchedFilter_ddReceivedSignal_eq_sum P a X paths hz m n]
  congr 2
  exact List.map_congr_left fun p hp ↦
    single_path_demod_eq_no_doppler_wrap P a X m n p hL (hpaths p hp) (htail p hp) (hdop p hp)

/-- Unrestricted interior sample-wise DD domain channel input-output relation (eq. (7),
, `icc2022_CR.tex:593-599`): when `m ≤ M - 2Q` and `(n : ℤ) - p.k ∈ {0, ...,
N - 1}`, the identity holds for every transmit symbol matrix `X` with zero guard assumptions. -/
theorem ddDemod_eq_sum_of_no_doppler_wrap_interior (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath) {z : ℝ → ℂ}
    (hz : MemLp z 2 volume) (m : Fin P.M) (n : Fin P.N)
    (hm : (m : ℕ) ≤ P.M - 2 * P.Q)
    {L : ℕ} (hL : L + 2 * P.Q ≤ P.M + 1)
    (hpaths : ∀ p ∈ paths, p.l < L)
    (hdop : ∀ p ∈ paths, 0 ≤ (n : ℤ) - p.k ∧ (n : ℤ) - p.k < (P.N : ℤ)) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X paths z) m n =
      (paths.map fun p ↦
        p.h * ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))).sum +
        ddMatchedFilter P (pulseTrain P a) z m n :=
  ddDemod_eq_sum_of_no_doppler_wrap P a X paths hz m n hL hpaths
    (fun p _ ↦ noTailSuffixLeak_of_le P X hm p.l) hdop

/-! ### 4. Matrix Bridge to `ddEquivalentChannelMatrix` (eqs. (7)–(8)) -/

/-- Canonical list of `(2K + 1) * L` delay-Doppler channel paths enumerating all entries
`G k l` of a `(2K + 1) × L` DD channel grid `G` (`icc2022_CR.tex:601-602`). -/
def ddChannelGridPaths {L K : ℕ} (G : DDChannelGrid L K) : List DDChannelPath :=
  (List.finRange L).flatMap fun l ↦
    (List.finRange (2 * K + 1)).map fun k ↦
      { h := G k l, l := (l : ℕ), k := dopplerOffset K k }

theorem ddChannelGridPaths_def {L K : ℕ} (G : DDChannelGrid L K) :
    ddChannelGridPaths G =
      (List.finRange L).flatMap fun l ↦
        (List.finRange (2 * K + 1)).map fun k ↦
          { h := G k l, l := (l : ℕ), k := dopplerOffset K k } := by
  unfold ddChannelGridPaths; rfl

private lemma sum_map_finRange {n : ℕ} (f : Fin n → ℂ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.ofFn_id, List.map_ofFn, Function.comp_id, List.sum_ofFn]

private lemma sum_map_flatMap {α β : Type*} (l₁ : List α) (l₂ : α → List β) (f : β → ℂ) :
    ((l₁.flatMap l₂).map f).sum = (l₁.map fun x ↦ ((l₂ x).map f).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Matrix-vector equivalence for noisy ODDM matched-filter demodulation (Section III-A,
eqs. (7)–(8), `icc2022_CR.tex:593-616`): `Y(m, n) = (H *ᵥ vec(X))(m, n) + z(m, n)` under
`NoTailSuffixLeak` and non-wrapping Doppler shifts `K ≤ n < N - K`. -/
theorem ddDemod_eq_channelMatrix_mulVec_add (P : DDSystemParams)
    (a : SqrtNyquistPulse P) {L K : ℕ} (hLM : L ≤ P.M)
    (hL : L + 2 * P.Q ≤ P.M + 1) (G : DDChannelGrid L K)
    (X : Fin P.M → Fin P.N → ℂ) {z : ℝ → ℂ} (hz : MemLp z 2 volume)
    (m : Fin P.M) (n : Fin P.N)
    (htail : ∀ l : Fin L, NoTailSuffixLeak P X m (l : ℕ))
    (hn_lo : K < (n : ℕ) + 1) (hn_hi : (n : ℕ) + K < P.N) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X (ddChannelGridPaths G) z) m n =
      Matrix.mulVec (ddEquivalentChannelMatrix P hLM G) (Function.uncurry X) (m, n) +
        ddMatchedFilter P (pulseTrain P a) z m n := by
  have hpaths : ∀ p ∈ ddChannelGridPaths G, p.l < L := by
    intro p hp
    simp only [ddChannelGridPaths_def, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hp
    rcases hp with ⟨l, k, _, rfl⟩
    exact l.isLt
  have htail' : ∀ p ∈ ddChannelGridPaths G, NoTailSuffixLeak P X m p.l := by
    intro p hp
    simp only [ddChannelGridPaths_def, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hp
    rcases hp with ⟨l, k, _, rfl⟩
    exact htail l
  have hdop : ∀ p ∈ ddChannelGridPaths G, 0 ≤ (n : ℤ) - p.k ∧ (n : ℤ) - p.k < (P.N : ℤ) := by
    intro p hp
    simp only [ddChannelGridPaths_def, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hp
    rcases hp with ⟨l, k, _, rfl⟩
    have hk := dopplerOffset_mem_Icc K k
    dsimp only
    omega
  rw [ddDemod_eq_sum_of_no_doppler_wrap P a X (ddChannelGridPaths G) hz m n
      hL hpaths htail' hdop,
    ddChannelGridPaths_def, sum_map_flatMap, ddEquivalentChannelMatrix_mulVec]
  congr 1
  have hinner : ∀ l : Fin L,
      (((List.finRange (2 * K + 1)).map fun k ↦
          { h := G k l, l := (l : ℕ), k := dopplerOffset K k : DDChannelPath }).map fun p ↦
        p.h * ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))).sum =
      ∑ k : Fin (2 * K + 1),
        G k l * ddCyclicShiftSymbol P X ((m : ℤ) - (l : ℤ)) ((n : ℤ) - dopplerOffset K k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
    intro l
    rw [List.map_map, sum_map_finRange]
    rfl
  simp_rw [hinner, sum_map_finRange]

/-- Unrestricted interior matrix-vector equivalence for noisy ODDM matched-filter demodulation
(Section III-A, eqs. (7)–(8), `icc2022_CR.tex:593-616`): `Y(m, n) = (H *ᵥ vec(X))(m, n) +
z(m, n)` for all `X` when `m ≤ M - 2Q` and `K ≤ n < N - K`. -/
theorem ddDemod_eq_channelMatrix_mulVec_add_interior (P : DDSystemParams)
    (a : SqrtNyquistPulse P) {L K : ℕ} (hLM : L ≤ P.M)
    (hL : L + 2 * P.Q ≤ P.M + 1) (G : DDChannelGrid L K)
    (X : Fin P.M → Fin P.N → ℂ) {z : ℝ → ℂ} (hz : MemLp z 2 volume)
    (m : Fin P.M) (n : Fin P.N)
    (hm : (m : ℕ) ≤ P.M - 2 * P.Q)
    (hn_lo : K < (n : ℕ) + 1) (hn_hi : (n : ℕ) + K < P.N) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X (ddChannelGridPaths G) z) m n =
      Matrix.mulVec (ddEquivalentChannelMatrix P hLM G) (Function.uncurry X) (m, n) +
        ddMatchedFilter P (pulseTrain P a) z m n :=
  ddDemod_eq_channelMatrix_mulVec_add P a hLM hL G X hz m n
    (fun l ↦ noTailSuffixLeak_of_le P X hm (l : ℕ)) hn_lo hn_hi

/-- Matrix-vector equivalence between noiseless ODDM matched-filter demodulation `Y(m, n)`
and the `MN × MN` equivalent DD domain channel matrix product `(H *ᵥ vec(X))(m, n)` under
`NoTailSuffixLeak` (Section III-A, eqs. (7)–(8), `icc2022_CR.tex:593-616`). -/
theorem ddDemod_noiseless_eq_channelMatrix_mulVec (P : DDSystemParams)
    (a : SqrtNyquistPulse P) {L K : ℕ} (hLM : L ≤ P.M)
    (hL : L + 2 * P.Q ≤ P.M + 1) (G : DDChannelGrid L K)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N)
    (htail : ∀ l : Fin L, NoTailSuffixLeak P X m (l : ℕ))
    (hn_lo : K < (n : ℕ) + 1) (hn_hi : (n : ℕ) + K < P.N) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X (ddChannelGridPaths G) 0) m n =
      Matrix.mulVec (ddEquivalentChannelMatrix P hLM G) (Function.uncurry X) (m, n) := by
  simpa [ddMatchedFilter_zero] using
    ddDemod_eq_channelMatrix_mulVec_add P a hLM hL G X MemLp.zero m n htail hn_lo hn_hi

/-- Unrestricted interior matrix-vector equivalence between noiseless ODDM matched-filter
demodulation `Y(m, n)` and `(H *ᵥ vec(X))(m, n)` for `m ≤ M - 2Q` and `K ≤ n < N - K`
(Section III-A, eqs. (7)–(8), `icc2022_CR.tex:593-616`). -/
theorem ddDemod_noiseless_eq_channelMatrix_mulVec_interior (P : DDSystemParams)
    (a : SqrtNyquistPulse P) {L K : ℕ} (hLM : L ≤ P.M)
    (hL : L + 2 * P.Q ≤ P.M + 1) (G : DDChannelGrid L K)
    (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N)
    (hm : (m : ℕ) ≤ P.M - 2 * P.Q)
    (hn_lo : K < (n : ℕ) + 1) (hn_hi : (n : ℕ) + K < P.N) :
    ddMatchedFilter P (pulseTrain P a)
      (ddReceivedSignal P (cpPulseTrain P a) X (ddChannelGridPaths G) 0) m n =
      Matrix.mulVec (ddEquivalentChannelMatrix P hLM G) (Function.uncurry X) (m, n) :=
  ddDemod_noiseless_eq_channelMatrix_mulVec P a hLM hL G X m n
    (fun l ↦ noTailSuffixLeak_of_le P X hm (l : ℕ)) hn_lo hn_hi

end Papers.arxiv_2206_13382
end
end
