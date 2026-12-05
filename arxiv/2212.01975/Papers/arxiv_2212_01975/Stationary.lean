module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import PaperLib.Probability.MarkovProcess.ReversibleSemigroup

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Positivity

/-!
# Stationary Distribution and Embedded Chain for `arxiv-2212.01975`

Formalization of Sections 2.1–2.2 of Pechersky, Presman, and Yambartsev (`arXiv:2212.01975`):
detailed balance, uniqueness, and concentration (`\label{22.03.23-1}`, `\label{4.0}`) of
`stationaryProb`, embedded chain (`\label{s3.1}`), and `N = 4` witnesses. Errata: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01975

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Harmonic sums, `stationaryProb`, detailed balance, and semigroup stationarity -/

private lemma harmonic_cast_eq_sum :
    ∀ n : ℕ, (harmonic n : ℝ) = ∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℝ))
  | 0 => by simp [harmonic_zero]
  | n + 1 => by
    rw [harmonic_succ, Rat.cast_add, harmonic_cast_eq_sum n, Finset.sum_range_succ]; simp [one_div]

/-- Positivity of `(harmonic N : ℝ)` whenever `1 ≤ N`. -/
theorem harmonic_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (harmonic N : ℝ) := by
  rw [harmonic_cast_eq_sum]
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hN, by norm_num⟩

/-- Strict positivity of `stationaryProb N m` when `1 ≤ N`. -/
theorem stationaryProb_pos {N : ℕ} (hN : 1 ≤ N) (m : Fin N) : 0 < stationaryProb N m := by
  rw [stationaryProb_apply]
  exact div_pos (div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos m.1))) (harmonic_pos hN)

/-- Nonnegativity of `stationaryProb N m`. -/
theorem stationaryProb_nonneg (N : ℕ) (m : Fin N) : 0 ≤ stationaryProb N m :=
  (stationaryProb_pos (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) m.isLt)) m).le

/-- Subset probability `∑_{m=1}^M \pi^N(m) = H_M / H_N` for `M ≤ N`. -/
theorem stationarySubsetProb_eq_harmonic_div {N M : ℕ} (hMN : M ≤ N) :
    (∑ m : Fin N, if m.1 + 1 ≤ M then stationaryProb N m else 0) =
      (harmonic M : ℝ) / (harmonic N : ℝ) := by
  have ht (m : Fin N) : (if m.1 + 1 ≤ M then stationaryProb N m else 0) =
      (if m.1 + 1 ≤ M then 1 / ((m.1 + 1 : ℕ) : ℝ) else 0) / (harmonic N : ℝ) := by
    split_ifs <;> simp [stationaryProb_apply]
  simp_rw [ht, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k ↦
      if k + 1 ≤ M then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) N, ← Finset.sum_filter,
    show (Finset.range N).filter (fun k ↦ k + 1 ≤ M) = Finset.range M by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, harmonic_cast_eq_sum M]

/-- The weights `stationaryProb N` sum to `1` whenever `1 ≤ N`. -/
theorem sum_stationaryProb_eq_one {N : ℕ} (hN : 1 ≤ N) : ∑ m : Fin N, stationaryProb N m = 1 := by
  have h := stationarySubsetProb_eq_harmonic_div (N := N) (M := N) le_rfl
  rw [Finset.sum_congr rfl fun m _ ↦ ite_eq_left_iff.mpr fun hm ↦ absurd m.isLt hm] at h
  exact h.trans (div_self (harmonic_pos hN).ne')

/-- `stationaryProb N` is a probability distribution whenever `1 ≤ N`. -/
theorem isProbDist_stationaryProb {N : ℕ} (hN : 1 ≤ N) : IsProbDist (stationaryProb N) :=
  (isProbDist_iff).mpr ⟨stationaryProb_nonneg N, sum_stationaryProb_eq_one hN⟩

/-- Real singleton mass of `stationaryMeasure N`. -/
@[simp]
theorem stationaryMeasure_real_singleton (N : ℕ) (m : Fin N) :
    (stationaryMeasure N).real {m} = stationaryProb N m := by
  rw [measureReal_def, stationaryMeasure_singleton,
    ENNReal.toReal_ofReal (stationaryProb_nonneg N m)]

/-- `stationaryMeasure N` is a probability measure whenever `1 ≤ N`. -/
theorem isProbabilityMeasure_stationaryMeasure {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (stationaryMeasure N) := by
  refine ⟨?_⟩
  let eval : Measure (Fin N) →+ ℝ≥0∞ := ⟨⟨fun μ ↦ μ Set.univ, by simp⟩, fun _ _ ↦ by simp⟩
  change eval (stationaryMeasure N) = 1
  rw [stationaryMeasure_def, map_sum]
  simpa [eval, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ] using
    (isProbDist_stationaryProb hN).sum_ofReal

/-- Detailed balance for `birthDeathQ N lam` with respect to `stationaryProb N`. -/
theorem detailedBalance_birthDeathQ (N : ℕ) (lam : ℝ) :
    IsReversibleMeasure (birthDeathQ N lam) (stationaryProb N) := by
  intro x y; by_cases hxy : x = y
  · subst hxy; rfl
  · rw [birthDeathQ_apply_ne lam hxy, birthDeathQ_apply_ne lam (Ne.symm hxy),
      birthDeathRate_apply, birthDeathRate_apply, stationaryProb_apply, stationaryProb_apply]
    by_cases hadj : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
        ite_eq_left_iff.mpr fun h ↦ absurd (or_comm.mp hadj) h]
      field_simp [(Nat.cast_pos.mpr (Nat.succ_pos x.1)).ne',
        (Nat.cast_pos.mpr (Nat.succ_pos y.1)).ne']
    · simp [hadj, mt or_comm.mpr hadj]

/-- Stationarity of `stationaryProb N` under `NormedSpace.exp (t • birthDeathQ N lam)`. -/
theorem isStationaryMeasure_birthDeathExp {N : ℕ} (_hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ℝ) : IsStationaryMeasure (NormedSpace.exp (t • birthDeathQ N lam)) (stationaryProb N) :=
  (isMarkovGenerator_birthDeathQ hlam).isStationaryMeasure_of_isReversibleMeasure
    (detailedBalance_birthDeathQ N lam) t

/-- Time-`t` marginal invariance for any Markov jump process started at `stationaryMeasure N`. -/
theorem probReal_eval_stationary_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {lam : ℝ} {X : ℝ≥0 → Ω → Fin N}
    (hX : IsMarkovJumpProcess P X (stationaryMeasure N) (birthDeathQ N lam))
    (t : ℝ≥0) (j : Fin N) : P.real {ω | X t ω = j} = stationaryProb N j := by
  rw [hX.probReal_eval_eq_vecMul t j,
    show (fun i₀ ↦ (stationaryMeasure N).real {i₀}) = stationaryProb N from
      funext (stationaryMeasure_real_singleton N),
    (isStationaryMeasure_iff _ _).mp
      (hX.isMarkovGenerator.isStationaryMeasure_of_isReversibleMeasure
        (detailedBalance_birthDeathQ N lam) (t : ℝ))]

/-! ### 2. Irreducibility, spectral gap, and uniqueness of `stationaryProb` -/

/-- Uniqueness of `stationaryProb N` among unit-sum solutions of detailed balance (`\reff{3.2}`). -/
theorem eq_stationaryProb_of_detailedBalance {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    {pi : Fin N → ℝ} (hrev : IsReversibleMeasure (birthDeathQ N lam) pi)
    (hsum : ∑ m : Fin N, pi m = 1) : pi = stationaryProb N := by
  have hmul (k : ℕ) (hk : k < N) : pi ⟨k, hk⟩ * ((k + 1 : ℕ) : ℝ) = pi ⟨0, hN⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hrev ⟨k, by omega⟩ ⟨k + 1, hk⟩
      rw [birthDeathQ_apply_ne lam (Fin.ne_of_val_ne (by simp)),
        birthDeathQ_apply_ne lam (Fin.ne_of_val_ne (by simp)), birthDeathRate_apply,
        birthDeathRate_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inl rfl) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr rfl) hn)] at h
      dsimp only at h
      exact (mul_left_cancel₀ hlam.ne' (by linear_combination h)).symm.trans (ih (by omega))
  have hform (m : Fin N) : pi m = pi ⟨0, hN⟩ * (1 / ((m.1 + 1 : ℕ) : ℝ)) := by
    rw [← mul_div_cancel_right₀ (pi m) (Nat.cast_pos.mpr (Nat.succ_pos m.1)).ne',
      show pi m * ((m.1 + 1 : ℕ) : ℝ) = pi ⟨0, hN⟩ from hmul m.1 m.isLt, mul_one_div]
  have hs : pi ⟨0, hN⟩ * (harmonic N : ℝ) = 1 := by
    rw [harmonic_cast_eq_sum,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) N, Finset.mul_sum,
      ← Finset.sum_congr rfl fun m _ ↦ hform m, hsum]
  ext m; rw [hform m, eq_one_div_of_mul_eq_one_left hs, stationaryProb_apply]; ring

/-- Irreducibility of any uniformized chain of `birthDeathQ N lam` dominating departure rates. -/
theorem isIrreducible_uniformizedChain_birthDeathQ {N : ℕ} (hN : 1 ≤ N) {lam c : ℝ}
    (hlam : 0 < lam) (hc : ∀ i : Fin N, Matrix.departureRate (birthDeathQ N lam) i < c) :
    ((birthDeathQ N lam).uniformizedChain c).IsIrreducible := by
  let Q := birthDeathQ N lam
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_birthDeathQ hlam.le
  have hc0 : 0 < c := lt_of_le_of_lt (Matrix.departureRate_nonneg hQ.isMetzler ⟨0, hN⟩) (hc ⟨0, hN⟩)
  have hP := Matrix.isStochasticMatrix_uniformizedChain hQ hc0 fun i ↦ (hc i).le
  rw [Matrix.isIrreducible_iff_forall_hasAccess hP.nonneg]
  have hdiag (i : Fin N) : 0 < Q.uniformizedChain c i i := by
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate i, mul_neg, ← div_eq_inv_mul]
    linarith [(div_lt_one hc0).mpr (hc i)]
  have hstep (a b : Fin N) (hab : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) :
      Matrix.HasAccess (Q.uniformizedChain c) a b := by
    refine Matrix.hasAccess_of_pos ?_; have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
    dsimp only [Q]; rw [Matrix.uniformizedChain_of_ne _ c hne, birthDeathQ_apply_ne lam hne,
      birthDeathRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hab h]; positivity
  have hwalk (d : ℕ) : ∀ (i j : Fin N), i.1 + d = j.1 ∨ j.1 + d = i.1 →
      Matrix.HasAccess (Q.uniformizedChain c) i j := by
    induction d with
    | zero =>
      intro i j hij; obtain rfl : i = j := Fin.ext (by omega)
      exact Matrix.hasAccess_of_pos (hdiag i)
    | succ d ih =>
      intro i j hij; by_cases hlt : i.1 < j.1
      · exact (hstep i ⟨i.1 + 1, by omega⟩ (Or.inl rfl)).trans hP.nonneg
          (ih ⟨i.1 + 1, by omega⟩ j (Or.inl (by dsimp; omega)))
      · exact (hstep i ⟨i.1 - 1, by omega⟩ (Or.inr (by dsimp; omega))).trans hP.nonneg
          (ih ⟨i.1 - 1, by omega⟩ j (Or.inr (by dsimp; omega)))
  intro i j; exact if hle : i.1 ≤ j.1 then hwalk (j.1 - i.1) i j (Or.inl (by omega))
  else hwalk (i.1 - j.1) i j (Or.inr (by omega))

/-- Strict positivity of `(birthDeathQ N lam).markovSpectralGap` when `2 ≤ N` and `0 < lam`. -/
theorem markovSpectralGap_birthDeathQ_pos {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    0 < (birthDeathQ N lam).markovSpectralGap := by
  let _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN; let Q := birthDeathQ N lam
  let c : ℝ := 2 * lam * N + 1
  have hc : ∀ i : Fin N, Q.departureRate i < c := fun i ↦
    (departureRate_birthDeathQ_le hlam.le i).trans_lt (by dsimp [c]; linarith)
  exact Matrix.markovSpectralGap_pos (isMarkovGenerator_birthDeathQ hlam.le)
    (by dsimp [c]; positivity) ((Matrix.maxDepartureRate_le_iff Q c).mpr fun i ↦ (hc i).le)
    (isIrreducible_uniformizedChain_birthDeathQ (by omega) hlam hc)

/-- Uniqueness of `stationaryProb N` among unit-sum stationary measures for `exp (t • Q)`. -/
theorem eq_stationaryProb_of_isStationaryMeasure {N : ℕ} (hN : 1 ≤ N) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) {pi : Fin N → ℝ}
    (hstat : IsStationaryMeasure (NormedSpace.exp (t • birthDeathQ N lam)) pi)
    (hsum : ∑ m : Fin N, pi m = 1) : pi = stationaryProb N := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · ext m; fin_cases m; simpa [stationaryProb_apply, harmonic_succ, harmonic_zero] using hsum
  · let Q := birthDeathQ N lam
    have hexp (n : ℕ) : (NormedSpace.exp (t • Q)) ^ n = NormedSpace.exp (((n : ℝ) * t) • Q) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Matrix.exp_add_smul]
    have hlim (i j : Fin N) : Tendsto (fun n : ℕ ↦ NormedSpace.exp (((n : ℝ) * t) • Q) i j)
        atTop (𝓝 (stationaryProb N j)) := by
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-Q.markovSpectralGap * ((n : ℝ) * t)) *
          √(stationaryProb N j / stationaryProb N i)) atTop (𝓝 0) := by
        simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
            (mul_pos (markovSpectralGap_birthDeathQ_pos hN2 hlam) ht)))).mul_const
          (√(stationaryProb N j / stationaryProb N i))
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp_lim)
      simpa [Real.norm_eq_abs] using Matrix.abs_exp_smul_sub_stationary_le
        (isMarkovGenerator_birthDeathQ hlam.le) (detailedBalance_birthDeathQ N lam)
        (isProbDist_stationaryProb hN) (stationaryProb_pos hN)
        (mul_nonneg (Nat.cast_nonneg n) ht.le) i j
    ext j
    have hrhs : Tendsto (fun n : ℕ ↦ ∑ i : Fin N, pi i *
        NormedSpace.exp (((n : ℝ) * t) • Q) i j) atTop (𝓝 (stationaryProb N j)) := by
      simpa [← Finset.sum_mul, hsum] using tendsto_finsetSum Finset.univ
        fun i (_ : i ∈ Finset.univ) ↦ (tendsto_const_nhds (x := pi i)).mul (hlim i j)
    exact tendsto_const_nhds_iff.mp (hrhs.congr fun n ↦ by
      have h := (isStationaryMeasure_iff _ _).mp (hstat.pow n)
      rw [hexp] at h; simpa [Matrix.vecMul, dotProduct] using congr_fun h j)

/-- Uniqueness of `stationaryProb N` among unit-sum left-null vectors of `birthDeathQ N lam`. -/
theorem eq_stationaryProb_of_vecMul_eq_zero {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    {pi : Fin N → ℝ} (hstat : pi ᵥ* birthDeathQ N lam = 0)
    (hsum : ∑ m : Fin N, pi m = 1) : pi = stationaryProb N :=
  eq_stationaryProb_of_isStationaryMeasure hN hlam zero_lt_one
    (Matrix.isStationaryMeasure_exp_smul hstat 1) hsum

/-! ### 3. Asymptotic concentration of `stationaryProb` on `{1, ..., h(N)}` -/

/-- Concentration of `stationaryProb N` on `{1, ..., h(N)}` when `log (h N) / log N → 1`. -/
theorem tendsto_stationarySubsetProb_eq_one {h : ℕ → ℕ}
    (h_mem : ∀ᶠ N in atTop, 1 ≤ h N ∧ h N ≤ N)
    (h_log : Tendsto (fun N : ℕ ↦ Real.log (h N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ ∑ m : Fin N, if m.1 + 1 ≤ h N then stationaryProb N m else 0)
      atTop (𝓝 1) := by
  have hlogN := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto h atTop atTop := tendsto_atTop.mpr fun M ↦ by
    filter_upwards [h_mem, h_log.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      tendsto_atTop.mp hlogN (max 2 (2 * Real.log (max (M : ℝ) 1)))] with N hN h1 h2
    have hmul := (lt_div_iff₀ (lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans h2))).mp h1
    have hlogM : Real.log (max (M : ℝ) 1) ≤ Real.log (h N : ℝ) := by
      linarith [le_max_right 2 (2 * Real.log (max (M : ℝ) 1))]
    exact Nat.cast_le.mp ((le_max_left (M : ℝ) 1).trans ((Real.log_le_log_iff (by positivity)
      (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN.1))).mp hlogM))
  have hquot := (h_log.add ((Real.tendsto_harmonic_sub_log.comp hh).div_atTop hlogN)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_harmonic_sub_log.div_atTop hlogN))
    (by norm_num)
  rw [show ((1 : ℝ) + 0) / (1 + 0) = 1 by norm_num] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2, h_mem] with N hN2 hmemN
  have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)).ne'
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [stationarySubsetProb_eq_harmonic_div hmemN.2]
  field_simp [hlog_ne, (harmonic_pos hmemN.1).ne', (harmonic_pos (by omega : 1 ≤ N)).ne']; ring

/-- If `limsup (N / h N) > 1`, then `h N < N` holds frequently as `N → ∞`. -/
theorem frequently_lt_of_one_lt_limsup (h : ℕ → ℕ)
    (h_lim : 1 < Filter.limsup (fun N : ℕ ↦ (N : ℝ) / (h N : ℝ)) atTop) :
    ∃ᶠ N in atTop, h N < N := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ ↦ (N : ℝ) / (h N : ℝ)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun N ↦ by positivity)
  refine (Filter.frequently_lt_of_lt_limsup hcob h_lim).mono fun N hN ↦ ?_
  by_contra! hle
  rcases Nat.eq_zero_or_pos (h N) with hz | hpos
  · simp [hz] at hN; linarith
  · linarith [(div_le_one (Nat.cast_pos.mpr hpos)).mpr (by exact_mod_cast hle : (N : ℝ) ≤ h N)]

/-- Bundled Theorem 2.1 (`\label{22.03.23-1}`, `\label{4.0}`): `birthDeathQ N lam` satisfies
detailed balance with respect to `stationaryProb N`, `stationaryProb N` sums to `1` and is
stationary for `exp (t • birthDeathQ N lam)`, and `stationaryProb N` concentrates on
`{1, ..., h(N)}` whenever `log (h N) / log N → 1` (while `limsup (N / h N) > 1` ensures
`h N < N` frequently). -/
theorem stationary_detailedBalance_and_concentration {lam : ℝ} (hlam : 0 ≤ lam)
    {h : ℕ → ℕ} (h_mem : ∀ᶠ N in atTop, 1 ≤ h N ∧ h N ≤ N)
    (h_log : Tendsto (fun N : ℕ ↦ Real.log (h N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1))
    (h_lim : 1 < Filter.limsup (fun N : ℕ ↦ (N : ℝ) / (h N : ℝ)) atTop) :
    (∀ N : ℕ, IsReversibleMeasure (birthDeathQ N lam) (stationaryProb N)) ∧
    (∀ N : ℕ, 1 ≤ N → IsProbDist (stationaryProb N) ∧
      ∀ t : ℝ, IsStationaryMeasure (NormedSpace.exp (t • birthDeathQ N lam))
        (stationaryProb N)) ∧
    (∃ᶠ N in atTop, h N < N) ∧
    Tendsto (fun N : ℕ ↦ ∑ m : Fin N, if m.1 + 1 ≤ h N then stationaryProb N m else 0)
      atTop (𝓝 1) :=
  ⟨fun N ↦ detailedBalance_birthDeathQ N lam,
   fun _ hN ↦ ⟨isProbDist_stationaryProb hN, fun t ↦ isStationaryMeasure_birthDeathExp hN hlam t⟩,
   frequently_lt_of_one_lt_limsup h h_lim,
   tendsto_stationarySubsetProb_eq_one h_mem h_log⟩

/-- Non-vacuous example `h N = N / 2`: logarithmic ratio tends to `1`. -/
theorem tendsto_log_half_div_log :
    Tendsto (fun N : ℕ ↦ Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun N : ℕ ↦ ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      tendsto_const_nhds ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      first
      | (rw [le_div_iff₀ hNpos]; field_simp [hNpos.ne']
         linarith [show (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 by
           exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)])
      | (rw [div_le_iff₀ hNpos]
         linarith [show 2 * ((N / 2 : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.mul_div_le N 2])
  have hsum : Tendsto (fun N : ℕ ↦ 1 + Real.log (((N / 2 : ℕ) : ℝ) / (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((Real.continuousAt_log (by norm_num)).tendsto.comp hdiv).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Real.log_div (Nat.cast_pos.mpr (by omega : 0 < N / 2)).ne'
    (Nat.cast_pos.mpr (by omega : 0 < N)).ne', sub_div,
    div_self (Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)).ne']; ring

/-- Non-vacuous example `h N = N / 2`: `1 < limsup (N / (N / 2))`. -/
theorem one_lt_limsup_div_half :
    1 < Filter.limsup (fun N : ℕ ↦ (N : ℝ) / ((N / 2 : ℕ) : ℝ)) atTop := by
  have h2 : (2 : ℝ) ≤ Filter.limsup (fun N : ℕ ↦ (N : ℝ) / ((N / 2 : ℕ) : ℝ)) atTop := by
    refine Filter.le_limsup_of_frequently_le (eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩).frequently
      ⟨3, eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    · change (2 : ℝ) ≤ (N : ℝ) / ((N / 2 : ℕ) : ℝ)
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N / 2))]; exact_mod_cast Nat.mul_div_le N 2
    · change (N : ℝ) / ((N / 2 : ℕ) : ℝ) ≤ 3
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N / 2))]
      exact_mod_cast (by omega : N ≤ 3 * (N / 2))
  linarith

/-- Non-vacuous concentration theorem for `h N = N / 2`. -/
theorem tendsto_stationarySubsetProb_half :
    Tendsto (fun N : ℕ ↦ ∑ m : Fin N, if m.1 + 1 ≤ N / 2 then stationaryProb N m else 0)
      atTop (𝓝 1) :=
  tendsto_stationarySubsetProb_eq_one
    (eventually_atTop.mpr ⟨2, fun N hN ↦ ⟨by omega, Nat.div_le_self N 2⟩⟩) tendsto_log_half_div_log

/-! ### 4. Embedded discrete-time Markov chain (`\label{s3.1}`) -/

/-- Strict positivity of the departure rate `R_m` when `2 ≤ N` and `0 < lam`. -/
theorem departureRate_birthDeathQ_pos {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin N) : 0 < Matrix.departureRate (birthDeathQ N lam) i := by
  rw [departureRate_birthDeathQ]; have hp : 0 < lam * ((i.1 + 1 : ℕ) : ℝ) := by positivity
  by_cases hi : i.1 + 1 < N
  · simp only [hi, ↓reduceIte]; positivity
  · simp only [hi, show 0 < i.1 by omega, ↓reduceIte]; positivity

/-- Explicit normalization `birthDeathRate / R_m = embeddedProbMatrix` (`2 ≤ N`, `0 < lam`). -/
theorem birthDeathRate_div_departureRate_eq_embeddedProbMatrix {N : ℕ} (hN : 2 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (i j : Fin N) :
    birthDeathRate N lam i j / Matrix.departureRate (birthDeathQ N lam) i =
      embeddedProbMatrix N i j := by
  rw [birthDeathRate_apply, departureRate_birthDeathQ, embeddedProbMatrix_apply]
  have hi_ne : ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos i.1)).ne'
  by_cases hadj : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    by_cases hi0 : i.1 = 0
    · have hj1 : j.1 = 1 := by omega
      simp only [hi0, hj1, Nat.zero_add, Nat.cast_one, mul_one, lt_self_iff_false, ↓reduceIte,
        add_zero]; simp [show 1 < N by omega, hlam.ne']
    · by_cases hiN : i.1 + 1 = N
      · have h0 : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hj2 : j.1 + 2 = N := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_left_iff.mpr fun h ↦ absurd h0 h, zero_add,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi0,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hiN, hj2⟩ h,
          div_self (mul_pos hlam (Nat.cast_pos.mpr (Nat.succ_pos i.1))).ne']
      · have hlt : i.1 + 1 < N := by omega
        have h0 : 0 < i.1 := Nat.pos_of_ne_zero hi0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi0, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hiN,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, hlt, hadj⟩ h]
        field_simp [hlam.ne', hi_ne]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, zero_div]
    symm; split_ifs <;> first | rfl | omega

/-- Generator normalization `Q_{i,j} / R_i = \wh P_{i,j}` for `i ≠ j` (`2 ≤ N`, `0 < lam`). -/
theorem birthDeathQ_div_departureRate_eq_embeddedProbMatrix {N : ℕ} (hN : 2 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) {i j : Fin N} (hij : i ≠ j) :
    birthDeathQ N lam i j / Matrix.departureRate (birthDeathQ N lam) i =
      embeddedProbMatrix N i j := by
  rw [birthDeathQ_apply_ne lam hij]
  exact birthDeathRate_div_departureRate_eq_embeddedProbMatrix hN hlam i j

/-- `embeddedProbMatrix N` is row-stochastic whenever `1 ≤ N`. -/
theorem isStochasticMatrix_embeddedProbMatrix {N : ℕ} (hN : 1 ≤ N) :
    IsStochasticMatrix (embeddedProbMatrix N) := by
  refine (isStochasticMatrix_iff _).mpr
    ⟨fun i j ↦ by rw [embeddedProbMatrix_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · fin_cases i; simp [embeddedProbMatrix_apply]
  · simp_rw [← birthDeathRate_div_departureRate_eq_embeddedProbMatrix hN2 zero_lt_one i,
      ← Finset.sum_div]
    have hsum : (∑ j : Fin N, birthDeathRate N 1 i j) =
        Matrix.departureRate (birthDeathQ N 1) i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        show birthDeathRate N 1 i i = 0 by rw [birthDeathRate_apply]; simp, zero_add,
        Matrix.departureRate_def]
      exact Finset.sum_congr rfl fun j hj ↦
        (birthDeathQ_apply_ne 1 (Finset.ne_of_mem_erase hj).symm).symm
    rw [hsum, div_self (departureRate_birthDeathQ_pos hN2 zero_lt_one i).ne']

/-- `embeddedStationaryProb N` is a probability distribution whenever `1 ≤ N`. -/
theorem isProbDist_embeddedStationaryProb {N : ℕ} (hN : 1 ≤ N) :
    IsProbDist (embeddedStationaryProb N) := by
  refine (isProbDist_iff).mpr ⟨fun m ↦ ?_, ?_⟩
  · rw [embeddedStationaryProb_apply]; by_cases hN1 : N ≤ 1
    · simp only [hN1, ↓reduceIte]; exact zero_le_one
    · have hpos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast lt_of_not_ge hN1)
      simp only [hN1, ↓reduceIte]; split_ifs <;> positivity
  · rcases Nat.eq_or_lt_of_le hN with rfl | hN2
    · simp [embeddedStationaryProb_apply]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN2
      have hN1 : ¬(k + 1 + 1 ≤ 1) := by omega
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hmid (i : Fin k) : embeddedStationaryProb (k + 1 + 1) i.castSucc.succ =
          1 / ((k + 1 : ℕ) : ℝ) := by
        rw [embeddedStationaryProb_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN1,
          ite_eq_right_iff.mpr fun h ↦ by simp only [Fin.val_succ, Fin.val_castSucc] at h; omega,
          hcast]
      rw [show 2 + k = k + 1 + 1 by omega, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp_rw [hmid, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hb (m : Fin (k + 1 + 1)) (hm : m.1 = 0 ∨ m.1 + 1 = k + 1 + 1) :
          embeddedStationaryProb (k + 1 + 1) m = 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
        rw [embeddedStationaryProb_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN1,
          ite_eq_left_iff.mpr fun h ↦ absurd hm h, hcast]
      rw [hb 0 (Or.inl rfl), hb (Fin.last k).succ (Or.inr (by simp))]
      field_simp [(Nat.cast_pos.mpr (Nat.succ_pos k)).ne']; push_cast; ring

/-- Detailed balance for `embeddedProbMatrix N` with respect to `embeddedStationaryProb N`. -/
theorem detailedBalance_embeddedProbMatrix (N : ℕ) :
    IsReversibleMeasure (embeddedProbMatrix N) (embeddedStationaryProb N) := by
  intro i j; by_cases hij : i = j
  · subst hij; rfl
  · by_cases hN1 : N ≤ 1
    · exfalso; exact hij (Fin.ext (by omega))
    · have hN2 : 2 ≤ N := by omega
      have hscale (m : Fin N) :
          embeddedStationaryProb N m / Matrix.departureRate (birthDeathQ N 1) m =
            (harmonic N : ℝ) / (2 * ((N : ℝ) - 1)) * stationaryProb N m := by
        have hN1p : (N : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN2 : (1 : ℝ) < N)).ne'
        have hm_ne : ((m.1 + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos m.1)).ne'
        have hH_ne : (harmonic N : ℝ) ≠ 0 := (harmonic_pos (by omega)).ne'
        rw [embeddedStationaryProb_apply, departureRate_birthDeathQ, stationaryProb_apply]
        by_cases hm0 : m.1 = 0
        · simp [hN1, hm0, show 0 + 1 < N by omega]; field_simp [hN1p, hH_ne]
        · by_cases hmN : m.1 + 1 = N
          · simp [hN1, hmN, Nat.pos_of_ne_zero hm0]; field_simp [hN1p, hH_ne, hm_ne]
          · simp [hN1, hm0, hmN, show m.1 + 1 < N by omega, Nat.pos_of_ne_zero hm0]
            field_simp [hN1p, hH_ne, hm_ne]; ring
      have hLR (a b : Fin N) (hab : a ≠ b) :
          embeddedStationaryProb N a * embeddedProbMatrix N a b =
            (harmonic N : ℝ) / (2 * ((N : ℝ) - 1)) *
              (stationaryProb N a * birthDeathQ N 1 a b) := by
        rw [← birthDeathRate_div_departureRate_eq_embeddedProbMatrix hN2 zero_lt_one a b,
          ← mul_div_assoc, mul_comm (embeddedStationaryProb N a), mul_div_assoc, hscale a,
          birthDeathQ_apply_ne 1 hab]; ring
      rw [hLR i j hij, hLR j i (Ne.symm hij), detailedBalance_birthDeathQ N 1 i j]

/-- Stationarity of `embeddedStationaryProb N` for `embeddedProbMatrix N` when `1 ≤ N`. -/
theorem isStationaryMeasure_embeddedProbMatrix {N : ℕ} (hN : 1 ≤ N) :
    IsStationaryMeasure (embeddedProbMatrix N) (embeddedStationaryProb N) :=
  (detailedBalance_embeddedProbMatrix N).isStationaryMeasure
    (isStochasticMatrix_embeddedProbMatrix hN)

/-! ### 5. Concrete non-vacuous finite witnesses (`N = 4`) -/

/-- Exact coordinate values of `stationaryProb 4` (`H_4 = 25/12`) and `embeddedStationaryProb 4`. -/
theorem stationaryProb_fin_four :
    (stationaryProb 4 0 = 12 / 25 ∧ stationaryProb 4 1 = 6 / 25 ∧
      stationaryProb 4 2 = 4 / 25 ∧ stationaryProb 4 3 = 3 / 25) ∧
    (embeddedStationaryProb 4 0 = 1 / 6 ∧ embeddedStationaryProb 4 1 = 1 / 3 ∧
      embeddedStationaryProb 4 2 = 1 / 3 ∧ embeddedStationaryProb 4 3 = 1 / 6) := by
  have h4 : (harmonic 4 : ℝ) = 25 / 12 := by simp [harmonic_succ, harmonic_zero]; norm_num
  simp only [stationaryProb_apply, embeddedStationaryProb_apply, h4]; norm_num

/-- Non-vacuous `Fin 4` witnesses contrasting `stationaryProb 4` and `embeddedStationaryProb 4`. -/
theorem stationaryProb_fin_four_witnesses :
    IsProbDist (stationaryProb 4) ∧ IsProbabilityMeasure (stationaryMeasure 4) ∧
      IsReversibleMeasure (birthDeathQ 4 1) (stationaryProb 4) ∧
      IsStochasticMatrix (embeddedProbMatrix 4) ∧ IsProbDist (embeddedStationaryProb 4) ∧
      IsStationaryMeasure (embeddedProbMatrix 4) (embeddedStationaryProb 4) ∧
      (∑ m : Fin 4, if m.1 + 1 ≤ 4 / 2 then stationaryProb 4 m else 0) = 18 / 25 ∧
      stationaryProb 4 ≠ embeddedStationaryProb 4 := by
  refine ⟨isProbDist_stationaryProb (by decide), isProbabilityMeasure_stationaryMeasure (by decide),
    detailedBalance_birthDeathQ 4 1, isStochasticMatrix_embeddedProbMatrix (by decide),
    isProbDist_embeddedStationaryProb (by decide),
    isStationaryMeasure_embeddedProbMatrix (by decide), ?_, fun heq ↦ ?_⟩
  · have ⟨⟨h0, h1, _, _⟩, _⟩ := stationaryProb_fin_four
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num [h0, h1]
  · have h0 := congr_fun heq 0
    rw [stationaryProb_fin_four.1.1, stationaryProb_fin_four.2.1] at h0; norm_num at h0

/-- Uniform `(1/4, 1/4, 1/4, 1/4)` is not stationary for continuous- or discrete-time chain. -/
theorem uniform_not_stationary_fin_four :
    ¬ IsStationaryMeasure (NormedSpace.exp ((1 : ℝ) • birthDeathQ 4 1))
        (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) ∧
      ¬ IsStationaryMeasure (embeddedProbMatrix 4) (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) := by
  refine ⟨fun hstat ↦ ?_, fun hstat ↦ ?_⟩
  · have h0 := congr_fun (eq_stationaryProb_of_isStationaryMeasure (N := 4) (by decide)
      zero_lt_one zero_lt_one hstat (by norm_num [Fin.sum_univ_four])) 0
    rw [stationaryProb_fin_four.1.1] at h0; norm_num at h0
  · have h0 := congr_fun ((isStationaryMeasure_iff _ _).mp hstat) 0
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_four, embeddedProbMatrix_apply] at h0

end Papers.arxiv_2212_01975

end
