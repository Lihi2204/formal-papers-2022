module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2201_12873.CoupledEthnosDrift

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Six-Variable Coupled Interacting Ethnoses SDE: Global Well-Posedness and Itô System (Section 5)

Global strong existence, pathwise uniqueness, adaptedness, strict positivity, and the six-variable
multiplicative-noise Itô SDE `(e31)` for Section 5 (`Gumilev9.tex`, equation (12) ,
lines 314–351) of Piunovskiy and Vasiev, *"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`), built
on the parameter definitions, time-dependent log-space drift, lagged noise path, and dissipative
prism truncation in `Papers.arxiv_2201_12873.CoupledEthnosDrift`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2201_12873.coupledEthnosLogSolution`: global pathwise continuous solution to the
  six-dimensional time-dependent log-space SDE.
* `Papers.arxiv_2201_12873.existsUnique_solvesPathwise_coupledEthnosLogSDE`,
  `Papers.arxiv_2201_12873.existsUnique_coupledEthnosLogSDE`: global strong existence, pathwise
  uniqueness, and `(ℱ_t)`-adaptedness on `[0, ∞)` for the log-space coupled ethnoses SDE.
* `Papers.arxiv_2201_12873.coupledEthnosExp`,
  `Papers.arxiv_2201_12873.coupledEthnosExp_pos_and_adapted`,
  `Papers.arxiv_2201_12873.coupledEthnosExp_solvesVecItoSDE`,
  `Papers.arxiv_2201_12873.coupledEthnosExp_unique_solvesVecItoSDE`,
  `Papers.arxiv_2201_12873.exists_indist_unique_coupledEthnosItoSDE`,
  `Papers.arxiv_2201_12873.coupledEthnosExp_isMultiLocalItoProcess`,
  `Papers.arxiv_2201_12873.coupledEthnosExp_unique_isMultiLocalItoProcess`: strict positivity,
  continuity, `(ℱ_t)`-adaptedness, general-space Itô SDE `(e31)` strong existence and direct
  uniqueness up to indistinguishability, and specialization to `MultiWienerSpace (Fin 6)`.

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`), Section 5, Equation (12)
  (, lines 320–338).

## Formalization notes

See `Papers/arxiv_2201_12873/README.md` (`## Formalization Notes`): on line 332 of `Gumilev9.tex`
in `(e31)`, `+\sigma_3 W_6` is a misprint for `+\sigma_3 Z_2 dW_6`, and lines 323–332 place
`\sigma_i^2/2` inside the `\gamma_i` factor whereas Itô's formula gives
`X_i (\gamma_i B_i + \sigma_i^2/2)`. `coupledEthnosExp_solvesVecItoSDE` and
`coupledEthnosExp_isMultiLocalItoProcess` formalize the exact Itô drift and multiplicative
diffusion `σ₃ * Z₂ * 𝕀{t ≥ T₁}` matching lines 316, 326, 330, 331, and 338.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Metric TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### 4. Global strong existence, uniqueness, positivity, and multiplicative Itô SDE `(e31)` -/

section GlobalWellPosednessAndIto

private def CoupledInPrism (a b c : ℝ) (v : Fin 6 → ℝ) : Prop :=
  ethnosOne v ∈ logPrism a b c ∧ ethnosTwo v ∈ logPrism a b c

private def prismBound6 (a b c : ℕ → ℝ) (n : ℕ) : Fin 6 → ℝ := ![a n, b n, c n, a n, b n, c n]

private lemma coupledInPrism_iff_forall {a b c : ℕ → ℝ} {n : ℕ} {v : Fin 6 → ℝ} :
    CoupledInPrism (a n) (b n) (c n) v ↔ ∀ i : Fin 6, v i ≤ Real.log (prismBound6 a b c n i) :=
  ⟨fun ⟨h1, h2⟩ i ↦ by
     fin_cases i
     · exact h1.1
     · exact h1.2.1
     · exact h1.2.2
     · exact h2.1
     · exact h2.2.1
     · exact h2.2.2,
   fun hall ↦ ⟨⟨hall 0, hall 1, hall 2⟩, ⟨hall 3, hall 4, hall 5⟩⟩⟩

private lemma log_prismBound6_step {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ}
    {a b c : ℕ → ℝ} (hseq : IsPrismSequence p u₀ k a b c) (m : ℕ) (i : Fin 6) :
    Real.log (prismBound6 a b c m i) + k ≤ Real.log (prismBound6 a b c (m + 1) i) := by
  obtain ⟨ha, hb, hc⟩ := hseq.2.2.2.1 m
  fin_cases i <;> simp [prismBound6, ha, hb, hc]

private lemma coupledInPrism_mono {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ}
    {a b c : ℕ → ℝ} (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 ≤ k)
    {m n : ℕ} (hmn : m ≤ n) {v : Fin 6 → ℝ}
    (hv : CoupledInPrism (a m) (b m) (c m) v) : CoupledInPrism (a n) (b n) (c n) v := by
  obtain ⟨ham, hbm, hcm⟩ := hseq.one_lt hk m
  obtain ⟨ha, hb, hc⟩ := hseq.mono hk
  have hsub := logPrism_mono (by linarith) (by linarith) (by linarith) (ha hmn) (hb hmn) (hc hmn)
  exact ⟨hsub hv.1, hsub hv.2⟩

private lemma coupledLogDrift_nonpos_coord {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} {k : ℝ} (hk : 0 ≤ k) {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence q.base u₀ k a b c) (m : ℕ) (t : ℝ) {v : Fin 6 → ℝ}
    (hv : CoupledInPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) v) (i : Fin 6)
    (hi : Real.log (prismBound6 a b c m i) ≤ v i) : coupledLogDrift q t v i ≤ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := coupledLogDrift_nonpos_on_slab hq hk hseq m t
  fin_cases i
  · exact (h0 hv.1 hi).le
  · exact (h1 hv.1 hi).le
  · exact (h2 hv.1 hi).le
  · exact h3 hv.2 hi
  · exact h4 hv.2 hi
  · exact h5 hv.2 hi

private lemma exists_slab_crossing {f : ℝ≥0 → ℝ} {s₀ t₀ : ℝ≥0} {L U : ℝ}
    (hst₀ : s₀ ≤ t₀) (hcont : ContinuousOn f (Icc s₀ t₀))
    (hLU : L < U) (hs₀ : f s₀ ≤ L) (ht₀ : U ≤ f t₀) :
    ∃ s t : ℝ≥0, s₀ ≤ s ∧ s < t ∧ t ≤ t₀ ∧ f s = L ∧ f t = U ∧
      ∀ r ∈ Icc s t, L ≤ f r ∧ f r ≤ U := by
  let S : Set ℝ≥0 := {r ∈ Icc s₀ t₀ | f r ≤ L}
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ h ↦ h.1)
  let s : ℝ≥0 := sSup S
  have hs_mem : s ∈ S := hS_comp.sSup_mem ⟨s₀, ⟨le_rfl, hst₀⟩, hs₀⟩
  have hs_lt_t₀ : s < t₀ := lt_of_le_of_ne hs_mem.1.2 fun hst ↦ by
    rw [hst] at hs_mem; linarith [hs_mem.2]
  have hgt_after : ∀ r ∈ Ioc s t₀, L < f r := fun r hr ↦ by
    by_contra hr_le
    exact not_le_of_gt hr.1 (le_csSup hS_comp.bddAbove
      ⟨⟨hs_mem.1.1.trans hr.1.le, hr.2⟩, not_lt.mp hr_le⟩)
  have hfs : f s = L := by
    apply le_antisymm hs_mem.2
    have hneBot : (𝓝[Ioc s t₀] s).NeBot := nhdsWithin_Ioc_eq_nhdsGT hs_lt_t₀ ▸ nhdsGT_neBot s
    have hlim : Tendsto f (𝓝[Ioc s t₀] s) (𝓝 (f s)) := (hcont s hs_mem.1).mono_left
      (nhdsWithin_mono s (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs_mem.1.1)))
    exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hgt_after r hr).le)
  let Tset : Set ℝ≥0 := {r ∈ Icc s t₀ | U ≤ f r}
  have hT_comp : IsCompact Tset := isCompact_Icc.of_isClosed_subset
    ((hcont.mono (Icc_subset_Icc_left hs_mem.1.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) (fun _ h ↦ h.1)
  let t : ℝ≥0 := sInf Tset
  have ht_mem : t ∈ Tset := hT_comp.sInf_mem ⟨t₀, ⟨hs_lt_t₀.le, le_rfl⟩, ht₀⟩
  have hs_lt_t : s < t := lt_of_le_of_ne ht_mem.1.1 fun hst ↦ by
    rw [← hst] at ht_mem
    exact not_lt_of_ge (hfs ▸ ht_mem.2) hLU
  have hlt_before : ∀ r ∈ Ico s t, f r < U := fun r hr ↦ by
    by_contra hr_ge
    exact not_le_of_gt hr.2 (csInf_le hT_comp.bddBelow
      ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, not_lt.mp hr_ge⟩)
  have hft : f t = U := by
    apply le_antisymm _ ht_mem.2
    have hneBot : (𝓝[Ico s t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico hs_lt_t.ne]; exact right_mem_Icc.mpr hs_lt_t.le)
    have hlim : Tendsto f (𝓝[Ico s t] t) (𝓝 (f t)) :=
      (hcont t ⟨hs_mem.1.1.trans ht_mem.1.1, ht_mem.1.2⟩).mono_left
        (nhdsWithin_mono t (Ico_subset_Icc_self.trans (Icc_subset_Icc hs_mem.1.1 ht_mem.1.2)))
    exact le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hlt_before r hr).le)
  refine ⟨s, t, hs_mem.1.1, hs_lt_t, ht_mem.1.2, hfs, hft, fun r hr ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | hsr
    · exact hfs.symm.le
    · exact (hgt_after r ⟨hsr, hr.2.trans ht_mem.1.2⟩).le
  · rcases eq_or_lt_of_le hr.2 with rfl | hrt
    · exact hft.le
    · exact (hlt_before r ⟨hr.1, hrt⟩).le

private lemma exists_multi_slab_crossing {f : ℝ≥0 → ℝ} {τ : ℝ≥0} (hcont : ContinuousOn f (Icc 0 τ))
    {L : ℕ → ℝ} (hstep : ∀ m : ℕ, L m + 1 ≤ L (m + 1)) (n : ℕ)
    (hf0 : f 0 ≤ L 0) (hfτ : L n ≤ f τ) :
    ∃ (s t : ℕ → ℝ≥0),
      (∀ m < n, s m < t m ∧ t m ≤ τ ∧
        (∀ r ∈ Icc (s m) (t m), L m ≤ f r ∧ f r ≤ L (m + 1)) ∧ 1 ≤ f (t m) - f (s m)) ∧
      (∀ m, m + 1 < n → t m ≤ s (m + 1)) := by
  induction n with
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
      fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hLn : L n + 1 ≤ L (n + 1) := hstep n
    obtain ⟨s', t', hmain', hadj'⟩ := ih (by linarith)
    have ht_prev_le : (if n = 0 then (0 : ℝ≥0) else t' (n - 1)) ≤ τ := by
      split_ifs with hn0
      · exact bot_le
      · exact (hmain' (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)).2.1
    have hf_prev : f (if n = 0 then (0 : ℝ≥0) else t' (n - 1)) ≤ L n := by
      split_ifs with hn0
      · subst hn0; exact hf0
      · have hm := hmain' (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)
        have hle := (hm.2.2.1 (t' (n - 1)) ⟨hm.1.le, le_rfl⟩).2
        have heq : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
        rw [heq] at hle; exact hle
    obtain ⟨sn, tn, hsn_ge, hsn_lt_tn, htn_le_τ, _, _, hbox⟩ :=
      exists_slab_crossing ht_prev_le (hcont.mono (Icc_subset_Icc_left bot_le))
        (by linarith : L n < L (n + 1)) hf_prev hfτ
    refine ⟨fun m ↦ if m = n then sn else s' m, fun m ↦ if m = n then tn else t' m,
      fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; exact ⟨hsn_lt_tn, htn_le_τ, hbox, by linarith⟩
      · simpa [hmn] using hmain' m (lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmn)
    · by_cases hmn : m + 1 = n
      · have hm_ne : m ≠ n := by omega
        have hn_ne : n ≠ 0 := by omega
        have hm_eq : m = n - 1 := by omega
        simp only [hm_ne, hmn, ↓reduceIte]; simpa [hn_ne, hm_eq] using hsn_ge
      · have hm_ne : m ≠ n := by omega
        simpa [hm_ne, hmn] using hadj' m (lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmn)

private lemma sum_sub_le_of_chain {s t : ℕ → ℝ≥0} {τ : ℝ≥0} (n : ℕ)
    (hmain : ∀ m < n, s m < t m ∧ t m ≤ τ) (hadj : ∀ m, m + 1 < n → t m ≤ s (m + 1)) :
    ∑ m ∈ Finset.range n, ((t m : ℝ) - (s m : ℝ)) ≤ (τ : ℝ) := by
  revert τ
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro τ hmain
    rw [Finset.sum_range_succ]
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have hs0 : (0 : ℝ) ≤ (s 0 : ℝ) := (s 0).coe_nonneg
      have ht0 : (t 0 : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr (hmain 0 zero_lt_one).2
      linarith
    | succ k =>
      have hk_lt : k + 1 < k + 1 + 1 := Nat.lt_succ_self _
      have ht_le_s : (t k : ℝ) ≤ (s (k + 1) : ℝ) := NNReal.coe_le_coe.mpr (hadj k hk_lt)
      have ht_mono : ∀ r, r ≤ k → ∀ m ≤ r, t m ≤ t r := by
        intro r
        induction r with
        | zero => intro _ m hmk; rw [Nat.le_zero.mp hmk]
        | succ j ihj =>
          intro hjk m hmj
          rcases eq_or_lt_of_le hmj with rfl | hmj'
          · exact le_rfl
          · exact (ihj (by omega) m (Nat.lt_succ_iff.mp hmj')).trans
              ((hadj j (by omega)).trans (hmain (j + 1) (by omega)).1.le)
      have hih := ih (fun m hm ↦ hadj m (hm.trans hk_lt)) (τ := t k)
        (fun m hm ↦ ⟨(hmain m (hm.trans hk_lt)).1, ht_mono k le_rfl m (Nat.lt_succ_iff.mp hm)⟩)
      have ht_last : (t (k + 1) : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr (hmain (k + 1) hk_lt).2
      linarith

private def prismCoordLevel (L : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), min 1 (max 0 ((y - L k) / (L (k + 1) - L k)))

private lemma continuous_prismCoordLevel (L : ℕ → ℝ) (N : ℕ) : Continuous (prismCoordLevel L N) :=
  continuous_finsetSum (Finset.range (N + 1)) fun _ _ ↦
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

private lemma prismCoordLevel_mono {L : ℕ → ℝ} (hstep : ∀ k, L k + 1 ≤ L (k + 1)) (N : ℕ) :
    Monotone (prismCoordLevel L N) := fun _ _ hxy ↦
  Finset.sum_le_sum fun k _ ↦ min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (by linarith [hstep k])))

private lemma sum_ite_lt_range {N m : ℕ} (hm : m ≤ N + 1) :
    ∑ k ∈ Finset.range (N + 1), (if k < m then (1 : ℝ) else 0) = (m : ℝ) := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (N + 1)).filter (· < m) = Finset.range m := by ext k; simp; omega
  simp [hfilt]

private lemma prismCoordLevel_eval {L : ℕ → ℝ} (hstep : ∀ k, L k + 1 ≤ L (k + 1))
    {N m : ℕ} (hm : m ≤ N + 1) : prismCoordLevel L N (L m) = (m : ℝ) := by
  have hL_mono : Monotone L := monotone_nat_of_le_succ fun k ↦ by linarith [hstep k]
  have hsum : prismCoordLevel L N (L m) =
      ∑ k ∈ Finset.range (N + 1), if k < m then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : 0 < L (k + 1) - L k := by linarith [hstep k]
    split_ifs with hkm
    · have hge1 : 1 ≤ (L m - L k) / (L (k + 1) - L k) :=
        (one_le_div hd).mpr (by linarith [hL_mono (Nat.succ_le_of_lt hkm)])
      simp [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
    · have hle0 : (L m - L k) / (L (k + 1) - L k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hL_mono (not_lt.mp hkm)]) hd.le
      simp [max_eq_left hle0]
  rw [hsum, sum_ite_lt_range hm]

private lemma prismCoordLevel_le_iff {L : ℕ → ℝ} (hstep : ∀ k, L k + 1 ≤ L (k + 1))
    {N m : ℕ} (hm : m ≤ N) (y : ℝ) : prismCoordLevel L N y ≤ (m : ℝ) ↔ y ≤ L m := by
  refine ⟨fun hle ↦ ?_, fun hy ↦
    (prismCoordLevel_mono hstep N hy).trans_eq (prismCoordLevel_eval hstep (by omega))⟩
  by_contra hgt
  push Not at hgt
  have hL_mono : Monotone L := monotone_nat_of_le_succ fun k ↦ by linarith [hstep k]
  have hlt_sum : (∑ k ∈ Finset.range (N + 1), if k < m then (1 : ℝ) else 0) <
      prismCoordLevel L N y := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    · split_ifs with hkm
      · have hge1 : 1 ≤ (y - L k) / (L (k + 1) - L k) :=
          (one_le_div (by linarith [hstep k])).mpr
            (by linarith [hL_mono (Nat.succ_le_of_lt hkm)])
        simp [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
      · exact le_min zero_le_one (le_max_left _ _)
    · have hpos_q : 0 < (y - L m) / (L (m + 1) - L m) :=
        div_pos (by linarith) (by linarith [hstep m])
      simp [lt_max_of_lt_right hpos_q]
  linarith [sum_ite_lt_range (N := N) (by omega : m ≤ N + 1)]

private lemma prismCoordLevel_eq_succ_imp {L : ℕ → ℝ} (hstep : ∀ k, L k + 1 ≤ L (k + 1))
    {N m : ℕ} (hm : m < N) {y : ℝ} (heq : prismCoordLevel L N y = (m + 1 : ℝ)) :
    y = L (m + 1) := by
  have hm1 : m + 1 ≤ N := Nat.succ_le_of_lt hm
  apply le_antisymm ((prismCoordLevel_le_iff hstep hm1 y).mp (by push_cast; linarith))
  by_contra hlt
  push Not at hlt
  have hL_mono : Monotone L := monotone_nat_of_le_succ fun k ↦ by linarith [hstep k]
  have hlt_sum : prismCoordLevel L N y <
      ∑ k ∈ Finset.range (N + 1), if k < m + 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    · split_ifs with hkm
      · exact min_le_left _ _
      · have hle0 : (y - L k) / (L (k + 1) - L k) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (by linarith [hL_mono (not_lt.mp hkm)]) (by linarith [hstep k])
        simp [max_eq_left hle0]
    · have hlt1 : (y - L m) / (L (m + 1) - L m) < 1 :=
        (div_lt_one (by linarith [hstep m])).mpr (by linarith)
      simp [min_lt_iff, hlt1]
  have hsum := sum_ite_lt_range (N := N) (by omega : m + 1 ≤ N + 1)
  push_cast at hsum; linarith

private lemma exists_truncatedApprox_inPrism {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence q.base u₀ 1 a b c) {w : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w)
    (T : ℝ≥0) :
    ∃ n : ℕ, ∀ r ∈ Icc 0 T, CoupledInPrism (a n) (b n) (c n)
      (vecPathwiseAdditiveSDESolution (truncatedCoupledLogDrift q (a n) (b n) (c n))
        (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) r) := by
  let η := coupledNoisePath q w
  have hη_cont : Continuous η := continuous_coupledNoisePath q hw
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hη_cont.continuousOn) (1 / 2 : ℝ) (by norm_num)
  let N : ℕ := Nat.floor ((T : ℝ) / δ) + 1
  have hN_gt : (T : ℝ) < (N : ℝ) * δ := by
    dsimp [N]; push_cast; exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
  refine ⟨N, ?_⟩
  let V := vecPathwiseAdditiveSDESolution (truncatedCoupledLogDrift q (a N) (b N) (c N))
    (pairEthnos (logVec u₀) (logVec u₀)) η
  obtain ⟨haN, hbN, hcN⟩ := hseq.one_lt zero_le_one N
  obtain ⟨K, B, hunif⟩ := isUniformVectorDrift_truncatedCoupledLogDrift q haN hbN hcN
  have hV_sol := solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution hunif
    (pairEthnos (logVec u₀) (logVec u₀)) hη_cont
  by_contra hnot
  push Not at hnot
  obtain ⟨τ, hτ_mem, hτ_out⟩ := hnot
  let L : Fin 6 → ℕ → ℝ := fun j k ↦ Real.log (prismBound6 a b c k j)
  have hL_step (j : Fin 6) (k : ℕ) : L j k + 1 ≤ L j (k + 1) := log_prismBound6_step hseq k j
  let ψ : Fin 6 → ℝ → ℝ := fun j y ↦ prismCoordLevel (L j) N y
  let Ψ : ℝ≥0 → ℝ := fun r ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 6 ↦ ψ j (V r j)
  have hΨ_cont : Continuous Ψ := by
    dsimp only [Ψ]
    exact Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦
      (continuous_prismCoordLevel (L j) N).comp ((continuous_apply j).comp hV_sol.continuous)
  have hΨ_le_iff {m : ℕ} (hm : m ≤ N) (r : ℝ≥0) :
      Ψ r ≤ (m : ℝ) ↔ CoupledInPrism (a m) (b m) (c m) (V r) := by
    dsimp only [Ψ, ψ]
    rw [Finset.sup'_le_iff, coupledInPrism_iff_forall]
    exact ⟨fun hall j ↦ (prismCoordLevel_le_iff (hL_step j) hm (V r j)).mp
        (hall j (Finset.mem_univ j)),
      fun hall j _ ↦ (prismCoordLevel_le_iff (hL_step j) hm (V r j)).mpr (hall j)⟩
  have hΨ0 : Ψ 0 ≤ ((0 : ℕ) : ℝ) := by
    rw [hΨ_le_iff (Nat.zero_le N) 0, coupledInPrism_iff_forall]
    dsimp only [V]; rw [hV_sol.apply_zero]
    intro j
    fin_cases j <;> simp [prismBound6, logVec_apply, (Real.log_lt_log (hu₀ 0) hseq.2.1.1).le,
      (Real.log_lt_log (hu₀ 1) hseq.2.1.2.1).le, (Real.log_lt_log (hu₀ 2) hseq.2.1.2.2).le]
  have hΨτ : (N : ℝ) ≤ Ψ τ := le_of_not_ge fun hle ↦ hτ_out ((hΨ_le_iff le_rfl τ).mp hle)
  obtain ⟨s, t, hchain, hadj⟩ := exists_multi_slab_crossing hΨ_cont.continuousOn
    (L := fun m : ℕ ↦ (m : ℝ)) (fun m ↦ by push_cast; linarith) N hΨ0 hΨτ
  have hstep_len : ∀ m < N, δ ≤ (t m : ℝ) - (s m : ℝ) := by
    intro m hm
    obtain ⟨hsm_lt_tm, htm_le_τ, hslab, hdiff⟩ := hchain m hm
    have h1_s := (hslab (s m) ⟨le_rfl, hsm_lt_tm.le⟩).1
    have h2_t := (hslab (t m) ⟨hsm_lt_tm.le, le_rfl⟩).2
    have hΨ_sm : Ψ (s m) = (m : ℝ) := by
      push_cast at h2_t; linarith
    have hΨ_tm : Ψ (t m) = ((m + 1 : ℕ) : ℝ) := by
      push_cast at h2_t ⊢; linarith
    obtain ⟨i_m, -, hi_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 6 ↦ ψ j (V (t m) j))
    have htm_coord : V (t m) i_m = L i_m (m + 1) := by
      refine prismCoordLevel_eq_succ_imp (hL_step i_m) hm ?_
      change ψ i_m (V (t m) i_m) = (m : ℝ) + 1
      rw [← hi_eq]; change Ψ (t m) = (m : ℝ) + 1; rw [hΨ_tm]; push_cast; rfl
    have hsm_coord : V (s m) i_m ≤ L i_m m :=
      (prismCoordLevel_le_iff (hL_step i_m) (by omega : m ≤ N) _).mp
        ((Finset.le_sup' (fun j : Fin 6 ↦ ψ j (V (s m) j)) (Finset.mem_univ i_m)).trans_eq hΨ_sm)
    obtain ⟨s', t', hsm_le_s', hs'_lt_t', ht'_le_tm, hVs', hVt', hbox'⟩ :=
      exists_slab_crossing hsm_lt_tm.le
        (((continuous_apply i_m).comp hV_sol.continuous).continuousOn.mono
          (Icc_subset_Icc bot_le htm_le_τ))
        (by linarith [hL_step i_m m]) hsm_coord htm_coord.symm.le
    have hint_nonpos : (∫ r in (s' : ℝ)..(t' : ℝ),
        truncatedCoupledLogDrift q (a N) (b N) (c N) r (V r.toNNReal) i_m) ≤ 0 := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hs'_lt_t'.le)]
      refine setIntegral_nonpos measurableSet_Ioc fun r hr ↦ ?_
      have hr_nn : r.toNNReal ∈ Icc s' t' :=
        ⟨(Real.le_toNNReal_iff_coe_le (le_trans (NNReal.coe_nonneg s') hr.1.le)).mpr hr.1.le,
         Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
      have hin_m1 := (hΨ_le_iff (by omega : m + 1 ≤ N) r.toNNReal).mp
        (hslab r.toNNReal ⟨hsm_le_s'.trans hr_nn.1, hr_nn.2.trans ht'_le_tm⟩).2
      have hin_N := coupledInPrism_mono hseq zero_le_one (by omega : m + 1 ≤ N) hin_m1
      rw [truncatedCoupledLogDrift_eq_of_mem_logPrism q haN hbN hcN r hin_N.1 hin_N.2]
      exact coupledLogDrift_nonpos_coord hq zero_le_one hseq m r hin_m1 i_m
        (hbox' r.toNNReal hr_nn).1
    have hdiff_eq : V t' i_m - V s' i_m =
        (∫ r in (s' : ℝ)..(t' : ℝ),
          truncatedCoupledLogDrift q (a N) (b N) (c N) r (V r.toNNReal) i_m) +
          (η t' i_m - η s' i_m) := by
      have ht_eq := hV_sol.eq_at t' i_m
      have hs_eq := hV_sol.eq_at s' i_m
      have hint_split := intervalIntegral.integral_add_adjacent_intervals
        (hunif.intervalIntegrable_comp hV_sol.continuous i_m 0 (s' : ℝ))
        (hunif.intervalIntegrable_comp hV_sol.continuous i_m (s' : ℝ) (t' : ℝ))
      linarith
    have h1_le_η : 1 ≤ dist (η t') (η s') := by
      have hVs'_coe : V s' i_m = L i_m m := hVs'
      have hVt'_coe : V t' i_m = L i_m (m + 1) := hVt'
      have h1_le_diff : 1 ≤ V t' i_m - V s' i_m := by
        rw [hVt'_coe, hVs'_coe]; linarith [hL_step i_m m]
      have hcoord_dist : η t' i_m - η s' i_m ≤ dist (η t') (η s') :=
        calc η t' i_m - η s' i_m ≤ |η t' i_m - η s' i_m| := le_abs_self _
          _ = dist (η t' i_m) (η s' i_m) := (Real.dist_eq _ _).symm
          _ ≤ dist (η t') (η s') := dist_le_pi_dist _ _ i_m
      linarith
    have hs'_mem_T : s' ∈ Icc 0 T :=
      ⟨bot_le, hs'_lt_t'.le.trans (ht'_le_tm.trans (htm_le_τ.trans hτ_mem.2))⟩
    have ht'_mem_T : t' ∈ Icc 0 T := ⟨bot_le, ht'_le_tm.trans (htm_le_τ.trans hτ_mem.2)⟩
    have hdist_ge : δ ≤ dist t' s' := by
      by_contra hlt_δ; linarith [hδ t' ht'_mem_T s' hs'_mem_T (not_le.mp hlt_δ)]
    have hdist_eq : dist t' s' = (t' : ℝ) - (s' : ℝ) := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs'_lt_t'.le))]
    have hs'_le_tm : (t' : ℝ) - (s' : ℝ) ≤ (t m : ℝ) - (s m : ℝ) :=
      sub_le_sub (NNReal.coe_le_coe.mpr ht'_le_tm) (NNReal.coe_le_coe.mpr hsm_le_s')
    linarith
  have hsum_ge : (N : ℝ) * δ ≤ ∑ m ∈ Finset.range N, ((t m : ℝ) - (s m : ℝ)) := by
    calc (N : ℝ) * δ = ∑ _m ∈ Finset.range N, δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, ((t m : ℝ) - (s m : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦ hstep_len m (Finset.mem_range.mp hm)
  have hsum_le : ∑ m ∈ Finset.range N, ((t m : ℝ) - (s m : ℝ)) ≤ (τ : ℝ) :=
    sum_sub_le_of_chain N (fun m hm ↦ ⟨(hchain m hm).1, (hchain m hm).2.1⟩) hadj
  have hτ_le_T : (τ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hτ_mem.2
  linarith

private lemma exists_level_of_bdd {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ 1 a b c) (R : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin 6 → ℝ, ‖v‖ ≤ R → CoupledInPrism (a n) (b n) (c n) v := by
  have htend (r : ℝ) : Tendsto (fun n : ℕ ↦ r + (n : ℝ) * 1) atTop atTop :=
    tendsto_atTop_add_const_left atTop r
      (Tendsto.atTop_mul_const zero_lt_one tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((htend (Real.log (a 0))).eventually_ge_atTop R)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((htend (Real.log (b 0))).eventually_ge_atTop R)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((htend (Real.log (c 0))).eventually_ge_atTop R)
  refine ⟨max N₀ (max N₁ N₂), fun n hn v hv ↦ ?_⟩
  rw [coupledInPrism_iff_forall]
  intro i
  have hi : v i ≤ R := ((le_abs_self _).trans (norm_le_pi_norm v i)).trans hv
  have hlog := hseq.log_linear_lower n
  fin_cases i <;> dsimp [prismBound6] at *
  · linarith [hlog.1, hN₀ n ((le_max_left _ _).trans hn)]
  · linarith [hlog.2.1, hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)]
  · linarith [hlog.2.2, hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)]
  · linarith [hlog.1, hN₀ n ((le_max_left _ _).trans hn)]
  · linarith [hlog.2.1, hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)]
  · linarith [hlog.2.2, hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)]

private lemma integral_truncated_eq_coupled_on_Icc {q : CoupledEthnosParams}
    {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) {V : ℝ≥0 → Fin 6 → ℝ} {T : ℝ≥0}
    (hV_in : ∀ r ∈ Icc (0 : ℝ≥0) T, CoupledInPrism a b c (V r)) {t : ℝ≥0} (ht : t ≤ T)
    (i : Fin 6) :
    (∫ s in (0 : ℝ)..(t : ℝ), truncatedCoupledLogDrift q a b c s (V s.toNNReal) i) =
      ∫ s in (0 : ℝ)..(t : ℝ), coupledLogDrift q s (V s.toNNReal) i := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hin := hV_in s.toNNReal ⟨by positivity, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht⟩
  exact congrFun (truncatedCoupledLogDrift_eq_of_mem_logPrism q ha hb hc s hin.1 hin.2) i

private lemma eqOn_Icc_of_integral_eq {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} {w V₁ V₂ : ℝ≥0 → Fin 6 → ℝ}
    (hc₁ : Continuous V₁) (hc₂ : Continuous V₂) {T : ℝ≥0}
    (heq₁ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ i : Fin 6,
      V₁ t i = pairEthnos (logVec u₀) (logVec u₀) i +
        (∫ s in (0 : ℝ)..(t : ℝ), coupledLogDrift q s (V₁ s.toNNReal) i) +
        (coupledNoisePath q w t i - coupledNoisePath q w 0 i))
    (heq₂ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ i : Fin 6,
      V₂ t i = pairEthnos (logVec u₀) (logVec u₀) i +
        (∫ s in (0 : ℝ)..(t : ℝ), coupledLogDrift q s (V₂ s.toNNReal) i) +
        (coupledNoisePath q w t i - coupledNoisePath q w 0 i)) :
    ∀ t ∈ Icc (0 : ℝ≥0) T, V₁ t = V₂ t := by
  obtain ⟨a, b, c, hseq⟩ := exists_isPrismSequence hq.1 u₀ zero_lt_one
  obtain ⟨R₁, hR₁⟩ :=
    (isCompact_Icc.image_of_continuousOn hc₁.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ :=
    (isCompact_Icc.image_of_continuousOn hc₂.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_level_of_bdd hseq (max R₁ R₂)
  obtain ⟨haN, hbN, hcN⟩ := hseq.one_lt zero_le_one N
  obtain ⟨K, B, hdrift⟩ := isUniformVectorDrift_truncatedCoupledLogDrift q haN hbN hcN
  have hm1 : ∀ s ∈ Icc (0 : ℝ≥0) T, CoupledInPrism (a N) (b N) (c N) (V₁ s) := fun s hs ↦ by
    have h := hR₁ (mem_image_of_mem V₁ hs)
    rw [mem_closedBall, dist_zero_right] at h
    exact hN N le_rfl _ (h.trans (le_max_left _ _))
  have hm2 : ∀ s ∈ Icc (0 : ℝ≥0) T, CoupledInPrism (a N) (b N) (c N) (V₂ s) := fun s hs ↦ by
    have h := hR₂ (mem_image_of_mem V₂ hs)
    rw [mem_closedBall, dist_zero_right] at h
    exact hN N le_rfl _ (h.trans (le_max_right _ _))
  let x₀ := pairEthnos (logVec u₀) (logVec u₀)
  let bN := truncatedCoupledLogDrift q (a N) (b N) (c N)
  let w₁ : ℝ≥0 → Fin 6 → ℝ :=
    fun s i ↦ V₁ s i - x₀ i - ∫ r in (0 : ℝ)..(s : ℝ), bN r (V₁ r.toNNReal) i
  let w₂ : ℝ≥0 → Fin 6 → ℝ :=
    fun s i ↦ V₂ s i - x₀ i - ∫ r in (0 : ℝ)..(s : ℝ), bN r (V₂ r.toNNReal) i
  have hV1_0 (i : Fin 6) : V₁ 0 i = x₀ i := by
    have h := heq₁ 0 ⟨le_rfl, bot_le⟩ i
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, sub_self] at h
    exact h
  have hV2_0 (i : Fin 6) : V₂ 0 i = x₀ i := by
    have h := heq₂ 0 ⟨le_rfl, bot_le⟩ i
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, sub_self] at h
    exact h
  have hSol₁ : SolvesPathwiseVecAdditiveSDE bN x₀ w₁ V₁ :=
    ⟨hc₁, fun s i ↦ ⟨hdrift.intervalIntegrable_comp hc₁ i 0 (s : ℝ), by
      simp only [w₁, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, hV1_0 i]; ring⟩⟩
  have hSol₂ : SolvesPathwiseVecAdditiveSDE bN x₀ w₂ V₂ :=
    ⟨hc₂, fun s i ↦ ⟨hdrift.intervalIntegrable_comp hc₂ i 0 (s : ℝ), by
      simp only [w₂, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, hV2_0 i]; ring⟩⟩
  have hw_eq : ∀ s ≤ T, ∑ i : Fin 6, |(w₁ s i - w₁ 0 i) - (w₂ s i - w₂ 0 i)| ≤ 0 := by
    intro s hs
    have hw₁ (r : ℝ≥0) (hr : r ≤ T) (i : Fin 6) :
        w₁ r i = coupledNoisePath q w r i - coupledNoisePath q w 0 i := by
      have h1 := heq₁ r ⟨r.2, hr⟩ i
      rw [← integral_truncated_eq_coupled_on_Icc haN hbN hcN hm1 hr i] at h1
      dsimp [w₁, x₀, bN]; rw [h1]; ring
    have hw₂ (r : ℝ≥0) (hr : r ≤ T) (i : Fin 6) :
        w₂ r i = coupledNoisePath q w r i - coupledNoisePath q w 0 i := by
      have h2 := heq₂ r ⟨r.2, hr⟩ i
      rw [← integral_truncated_eq_coupled_on_Icc haN hbN hcN hm2 hr i] at h2
      dsimp [w₂, x₀, bN]; rw [h2]; ring
    refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [hw₁ s hs i, hw₁ 0 bot_le i, hw₂ s hs i, hw₂ 0 bot_le i, sub_self, abs_zero]
  intro t ht
  have hbound : ∑ j : Fin 6, |V₁ t j - V₂ t j| ≤ 0 := by
    simpa using
      sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE_of_bound hdrift hSol₁ hSol₂ hw_eq ht.2
  ext i
  have hle := (Finset.single_le_sum (f := fun j : Fin 6 ↦ |V₁ t j - V₂ t j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Global pathwise existence and uniqueness on `[0, ∞)` for the coupled logarithmic SDE**
(`Gumilev9.tex`, Section 5, equation (12), line 338). -/
theorem existsUnique_solvesPathwise_coupledEthnosLogSDE {q : CoupledEthnosParams}
    (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {w : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w) :
    ∃! V : ℝ≥0 → Fin 6 → ℝ, SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
      (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V := by
  obtain ⟨a, b, c, hseq⟩ := exists_isPrismSequence hq.1 u₀ zero_lt_one
  have hη_cont : Continuous (coupledNoisePath q w) :=
    continuous_coupledNoisePath q hw
  have hex_k : ∀ k : ℕ, ∃ W : ℝ≥0 → Fin 6 → ℝ, Continuous W ∧
      ∀ t ∈ Icc (0 : ℝ≥0) ((k : ℝ≥0) + 1), ∀ i : Fin 6,
        W t i = pairEthnos (logVec u₀) (logVec u₀) i +
          (∫ s in (0 : ℝ)..(t : ℝ), coupledLogDrift q s (W s.toNNReal) i) +
          (coupledNoisePath q w t i - coupledNoisePath q w 0 i) := by
    intro k
    obtain ⟨n, hn⟩ := exists_truncatedApprox_inPrism hq hu₀ hseq hw ((k : ℝ≥0) + 1)
    obtain ⟨han, hbn, hcn⟩ := hseq.one_lt zero_le_one n
    obtain ⟨_, _, hunif⟩ := isUniformVectorDrift_truncatedCoupledLogDrift q han hbn hcn
    let W := vecPathwiseAdditiveSDESolution (truncatedCoupledLogDrift q (a n) (b n) (c n))
      (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w)
    have hW_sol := solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution hunif
      (pairEthnos (logVec u₀) (logVec u₀)) hη_cont
    refine ⟨W, hW_sol.continuous, fun t ht i ↦ ?_⟩
    have heq := hW_sol.eq_at t i
    rw [integral_truncated_eq_coupled_on_Icc han hbn hcn hn ht.2 i] at heq
    exact heq
  choose Wₖ hWₖ_cont hWₖ_eq using hex_k
  have hcompat : ∀ (n m : ℕ) {t : ℝ≥0}, t ≤ (n : ℝ≥0) + 1 → t ≤ (m : ℝ≥0) + 1 →
      Wₖ n t = Wₖ m t := fun n m t htn htm ↦
    eqOn_Icc_of_integral_eq hq (hWₖ_cont n) (hWₖ_cont m)
      (fun s hs ↦ hWₖ_eq n s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      (fun s hs ↦ hWₖ_eq m s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) t ⟨t.2, le_min htn htm⟩
  let V : ℝ≥0 → Fin 6 → ℝ := fun t ↦ Wₖ (Nat.floor (t : ℝ)) t
  have hV_eq_of_lt : ∀ (n : ℕ) {t : ℝ≥0}, t < (n : ℝ≥0) + 1 → V t = Wₖ n t := fun n t htn ↦
    hcompat _ n (by exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le) htn.le
  have hV_cont : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro t
    let n := Nat.floor (t : ℝ)
    have hlt : t < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    exact (hWₖ_cont n).continuousAt.congr_of_eventuallyEq
      ((eventually_lt_nhds hlt).mono fun _ hs ↦ hV_eq_of_lt n hs)
  have hV_int : ∀ (t : ℝ≥0) (i : Fin 6),
      IntervalIntegrable (fun s : ℝ ↦ coupledLogDrift q s (V s.toNNReal) i) volume 0 (t : ℝ) := by
    intro t i
    obtain ⟨R, hR⟩ :=
      (isCompact_Icc.image_of_continuousOn hV_cont.continuousOn).isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_level_of_bdd hseq R
    obtain ⟨haN, hbN, hcN⟩ := hseq.one_lt zero_le_one N
    obtain ⟨_, _, hunifN⟩ := isUniformVectorDrift_truncatedCoupledLogDrift q haN hbN hcN
    refine (hunifN.intervalIntegrable_comp hV_cont i 0 (t : ℝ)).congr fun s hs ↦ ?_
    rw [uIoc_of_le t.coe_nonneg] at hs
    have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
      ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hnorm : ‖V s.toNNReal‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR (mem_image_of_mem V hs_mem)
    have hin := hN N le_rfl (V s.toNNReal) hnorm
    exact congrFun (truncatedCoupledLogDrift_eq_of_mem_logPrism q haN hbN hcN s hin.1 hin.2) i
  have hV_sol : SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
      (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V := by
    refine ⟨hV_cont, fun t i ↦ ⟨hV_int t i, ?_⟩⟩
    let n := Nat.floor (t : ℝ)
    have hlt : t < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    rw [congrFun (hV_eq_of_lt n hlt) i, hWₖ_eq n t ⟨t.2, hlt.le⟩ i]
    congr 2
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hV_eq_of_lt n ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans_lt hlt)]
  refine ⟨V, hV_sol, fun V' hV' ↦ ?_⟩
  ext t i
  exact congrFun (eqOn_Icc_of_integral_eq hq hV'.continuous hV_cont
    (fun s _ ↦ hV'.eq_at s) (fun s _ ↦ hV_sol.eq_at s) t ⟨t.2, le_rfl⟩) i

/-- Canonical pathwise solution operator on `[0, ∞)` for the six-variable coupled logarithmic
additive-noise SDE (`Gumilev9.tex`, Section 5, equation (12), line 338). -/
@[expose] def coupledEthnosLogSolution (q : CoupledEthnosParams) (u₀ : Fin 3 → ℝ)
    (w : ℝ≥0 → Fin 6 → ℝ) : ℝ≥0 → Fin 6 → ℝ :=
  Classical.epsilon fun V ↦ SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
    (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V

/-- Definitional unfolding of `coupledEthnosLogSolution`. -/
theorem coupledEthnosLogSolution_def (q : CoupledEthnosParams) (u₀ : Fin 3 → ℝ)
    (w : ℝ≥0 → Fin 6 → ℝ) :
    coupledEthnosLogSolution q u₀ w = Classical.epsilon fun V ↦
      SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
        (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V := rfl

/-- Coordinatewise evaluation of `coupledEthnosLogSolution`. -/
theorem coupledEthnosLogSolution_apply (q : CoupledEthnosParams) (u₀ : Fin 3 → ℝ)
    (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) (i : Fin 6) :
    coupledEthnosLogSolution q u₀ w t i = (Classical.epsilon fun V ↦
      SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
        (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V) t i := rfl

/-- `coupledEthnosLogSolution q u₀ w` solves the six-variable coupled logarithmic additive-noise
SDE on `[0, ∞)` whenever `q.IsStandard`, `0 < u₀ i`, and `w` is continuous. -/
theorem solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution {q : CoupledEthnosParams}
    (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {w : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w) :
    SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
      (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w)
      (coupledEthnosLogSolution q u₀ w) :=
  Classical.epsilon_spec (existsUnique_solvesPathwise_coupledEthnosLogSDE hq hu₀ hw).exists

/-- Sample-path continuity of `coupledEthnosLogSolution q u₀ w`. -/
theorem continuous_coupledEthnosLogSolution {q : CoupledEthnosParams}
    (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {w : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w) :
    Continuous (coupledEthnosLogSolution q u₀ w) :=
  (solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ hw).continuous

/-- Initial condition `coupledEthnosLogSolution q u₀ w 0 = pairEthnos (logVec u₀) (logVec u₀)`. -/
theorem coupledEthnosLogSolution_apply_zero {q : CoupledEthnosParams}
    (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {w : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w) :
    coupledEthnosLogSolution q u₀ w 0 = pairEthnos (logVec u₀) (logVec u₀) :=
  (solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ hw).apply_zero

/-- Any pathwise solution of the six-variable coupled logarithmic additive-noise SDE coincides with
`coupledEthnosLogSolution q u₀ w`. -/
theorem eq_coupledEthnosLogSolution_of_solvesPathwise {q : CoupledEthnosParams}
    (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {w V : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w)
    (hV : SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
      (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V) :
    V = coupledEthnosLogSolution q u₀ w :=
  (existsUnique_solvesPathwise_coupledEthnosLogSDE hq hu₀ hw).unique hV
    (solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ hw)

private lemma measurable_uncurry_truncatedCoupledLogDrift (q : CoupledEthnosParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (j : Fin 6) :
    Measurable (Function.uncurry fun (s : ℝ) (v : Fin 6 → ℝ) ↦
      truncatedCoupledLogDrift q a b c s v j) := by
  obtain ⟨_, hK₁⟩ := lipschitzWith_truncatedLogThreeVarField q.base ha hb hc
  obtain ⟨_, hK₂⟩ := lipschitzWith_expVec_radialPrismProj ha hb hc
  have hcont_f : Continuous (truncatedLogThreeVarField q.base a b c) := hK₁.continuous
  have hcont_e : Continuous (fun u : Fin 3 → ℝ ↦ Real.exp (radialPrismProj a b c u 0)) :=
    (continuous_apply 0).comp hK₂.continuous
  have he1 : Continuous ethnosOne :=
    continuous_pi fun k ↦ by fin_cases k <;> exact continuous_apply _
  have he2 : Continuous ethnosTwo :=
    continuous_pi fun k ↦ by fin_cases k <;> exact continuous_apply _
  have hm1 : MeasurableSet {p : ℝ × (Fin 6 → ℝ) | q.T₁ ≤ p.1} :=
    measurableSet_Ici.preimage measurable_fst
  have hm12 : MeasurableSet {p : ℝ × (Fin 6 → ℝ) | q.T₁ + q.T₂ ≤ p.1} :=
    measurableSet_Ici.preimage measurable_fst
  change Measurable fun p : ℝ × (Fin 6 → ℝ) ↦ truncatedCoupledLogDrift q a b c p.1 p.2 j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, truncatedCoupledLogDrift_zero]
    refine (((continuous_apply 0).comp (hcont_f.comp he1)).measurable.comp measurable_snd).sub ?_
    refine Measurable.ite hm12 (measurable_const.mul ?_) measurable_const
    exact (hcont_e.comp he2).measurable.comp measurable_snd
  · simp only [Fin.mk_one, Fin.isValue, truncatedCoupledLogDrift_one]
    exact ((continuous_apply 1).comp (hcont_f.comp he1)).measurable.comp measurable_snd
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_two]
    exact ((continuous_apply 2).comp (hcont_f.comp he1)).measurable.comp measurable_snd
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_three]
    refine Measurable.ite hm1
      ((((continuous_apply 0).comp (hcont_f.comp he2)).measurable.comp measurable_snd).sub ?_)
      measurable_const
    refine Measurable.ite hm12 (measurable_const.mul ?_) measurable_const
    exact (hcont_e.comp he1).measurable.comp measurable_snd
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_four]
    refine Measurable.ite hm1 ?_ measurable_const
    exact ((continuous_apply 1).comp (hcont_f.comp he2)).measurable.comp measurable_snd
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_five]
    refine Measurable.ite hm1 ?_ measurable_const
    exact ((continuous_apply 2).comp (hcont_f.comp he2)).measurable.comp measurable_snd

/-- `(ℱ_t)`-adaptedness of `coupledEthnosLogSolution` obtained as the pointwise limit of
adapted truncated Picard solutions along an exhausting prism sequence. -/
theorem adapted_coupledEthnosLogSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {W : ℝ≥0 → Ω → Fin 6 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (t : ℝ≥0) (i : Fin 6) :
    Measurable[ℱ t] (fun ω ↦ coupledEthnosLogSolution q u₀ (fun s ↦ W s ω) t i) := by
  let : MeasurableSpace Ω := ℱ t
  obtain ⟨a, b, c, hseq⟩ := exists_isPrismSequence hq.1 u₀ zero_lt_one
  let η : Ω → ℝ≥0 → Fin 6 → ℝ := fun ω ↦ coupledNoisePath q (fun s ↦ W s ω)
  have hη_cont : ∀ ω, Continuous (η ω) := fun ω ↦
    continuous_coupledNoisePath q (hW_cont ω)
  have hη_adap : ∀ (s : ℝ≥0) (j : Fin 6), Measurable[ℱ s] (fun ω ↦ η ω s j) :=
    adapted_coupledNoisePath q hW_adap
  let V_trunc : ℕ → Ω → ℝ := fun n ω ↦
    vecPathwiseAdditiveSDESolution (truncatedCoupledLogDrift q (a n) (b n) (c n))
      (pairEthnos (logVec u₀) (logVec u₀)) (η ω) t i
  have hV_trunc_meas : ∀ n : ℕ, Measurable (V_trunc n) := fun n ↦ by
    obtain ⟨han, hbn, hcn⟩ := hseq.one_lt zero_le_one n
    obtain ⟨_, _, hunif⟩ := isUniformVectorDrift_truncatedCoupledLogDrift q han hbn hcn
    exact adapted_vecPathwiseAdditiveSDESolution hunif
      (fun s x hx_cont hx_adap j ↦ measurable_intervalIntegral_of_adapted_continuous
        (measurable_uncurry_truncatedCoupledLogDrift q han hbn hcn j) hx_cont s hx_adap)
      (pairEthnos (logVec u₀) (logVec u₀)) hη_cont hη_adap t i
  refine measurable_of_tendsto_metrizable hV_trunc_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  let Vω := coupledEthnosLogSolution q u₀ (fun s ↦ W s ω)
  have hVω_sol := solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ (hW_cont ω)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
    hVω_sol.continuous.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_level_of_bdd hseq R
  refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
  obtain ⟨han, hbn, hcn⟩ := hseq.one_lt zero_le_one n
  obtain ⟨_, _, hdrift⟩ := isUniformVectorDrift_truncatedCoupledLogDrift q han hbn hcn
  let Vₙω := vecPathwiseAdditiveSDESolution (truncatedCoupledLogDrift q (a n) (b n) (c n))
    (pairEthnos (logVec u₀) (logVec u₀)) (η ω)
  have hVₙω_sol := solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution hdrift
    (pairEthnos (logVec u₀) (logVec u₀)) (hη_cont ω)
  have hVₙ_in : ∀ r ∈ Icc (0 : ℝ≥0) t, CoupledInPrism (a n) (b n) (c n) (Vₙω r) := by
    by_contra hnot
    push Not at hnot
    let Bad : Set ℝ≥0 := {r ∈ Icc (0 : ℝ≥0) t | ¬ CoupledInPrism (a n) (b n) (c n) (Vₙω r)}
    have hBad_ne : Bad.Nonempty := by obtain ⟨r, hr, hro⟩ := hnot; exact ⟨r, hr, hro⟩
    let τ : ℝ≥0 := sInf Bad
    have hτ_ge : 0 ≤ τ := bot_le
    have hτ_le : τ ≤ t := by
      obtain ⟨r, hr, _⟩ := hBad_ne; exact (csInf_le (OrderBot.bddBelow Bad) ⟨hr, ‹_›⟩).trans hr.2
    have hbefore : ∀ r ∈ Icc (0 : ℝ≥0) τ, CoupledInPrism (a n) (b n) (c n) (Vₙω r) := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · rcases eq_or_lt_of_le hτ_ge with h0 | hpos
        · have h0_eq : τ = 0 := h0.symm
          rw [h0_eq]; dsimp only [Vₙω]; rw [hVₙω_sol.apply_zero, coupledInPrism_iff_forall]
          intro j
          have h0_in : CoupledInPrism (a 0) (b 0) (c 0) (pairEthnos (logVec u₀) (logVec u₀)) := by
            rw [coupledInPrism_iff_forall]
            intro k
            fin_cases k <;> simp [prismBound6, logVec_apply,
              (Real.log_lt_log (hu₀ 0) hseq.2.1.1).le,
              (Real.log_lt_log (hu₀ 1) hseq.2.1.2.1).le, (Real.log_lt_log (hu₀ 2) hseq.2.1.2.2).le]
          exact (coupledInPrism_iff_forall.mp
            (coupledInPrism_mono hseq zero_le_one (Nat.zero_le n) h0_in)) j
        · rw [coupledInPrism_iff_forall]
          intro j
          have hneBot : (𝓝[Ioo 0 τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo hpos.ne]; exact right_mem_Icc.mpr hpos.le)
          have hlim : Tendsto (fun s ↦ Vₙω s j) (𝓝[Ioo 0 τ] τ) (𝓝 (Vₙω τ j)) :=
            ((continuous_apply j).comp hVₙω_sol.continuous).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          refine le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
          have hs_not : s ∉ Bad :=
            fun hsB ↦ not_le_of_gt hs.2 (csInf_le (OrderBot.bddBelow Bad) hsB)
          have hs_in : CoupledInPrism (a n) (b n) (c n) (Vₙω s) := by
            by_contra hso; exact hs_not ⟨⟨bot_le, hs.2.le.trans hτ_le⟩, hso⟩
          exact (coupledInPrism_iff_forall.mp hs_in) j
      · by_contra hro
        exact not_le_of_gt hlt (csInf_le (OrderBot.bddBelow Bad) ⟨⟨hr.1, hr.2.trans hτ_le⟩, hro⟩)
    have hVₙ_eq_V_τ := eqOn_Icc_of_integral_eq hq hVₙω_sol.continuous hVω_sol.continuous
      (fun s hs j ↦ by
        have heq := hVₙω_sol.eq_at s j
        rw [integral_truncated_eq_coupled_on_Icc han hbn hcn hbefore hs.2 j] at heq
        exact heq)
      (fun s _ ↦ hVω_sol.eq_at s) τ ⟨hτ_ge, le_rfl⟩
    have hR_τ : ‖Vω τ‖ ≤ R := by
      have h := hR (mem_image_of_mem Vω ⟨hτ_ge, hτ_le⟩); rwa [mem_closedBall, dist_zero_right] at h
    have hin_N : CoupledInPrism (a N) (b N) (c N) (Vₙω τ) := by
      dsimp only [Vₙω]; rw [hVₙ_eq_V_τ]; exact hN N le_rfl _ hR_τ
    have hstrict : ∀ j : Fin 6, Vₙω τ j < Real.log (prismBound6 a b c n j) := by
      intro j
      have h1 := (coupledInPrism_iff_forall.mp hin_N) j
      have h2 := log_prismBound6_step hseq N j
      have h3 : Real.log (prismBound6 a b c (N + 1) j) ≤ Real.log (prismBound6 a b c n j) :=
        (coupledInPrism_iff_forall.mp (coupledInPrism_mono hseq zero_le_one hn
          (coupledInPrism_iff_forall.mpr fun _ ↦ le_rfl))) j
      linarith
    have hev : ∀ᶠ s in 𝓝 τ, ∀ j : Fin 6, Vₙω s j < Real.log (prismBound6 a b c n j) :=
      eventually_all.mpr fun j ↦
        (((continuous_apply j).comp hVₙω_sol.continuous).continuousAt.tendsto.eventually
          (gt_mem_nhds (hstrict j)))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
    have hle_plus : ∀ r ∈ Bad, τ + ⟨δ / 2, by positivity⟩ ≤ r := by
      intro r hr
      by_contra hlt_r
      push Not at hlt_r
      have hτ_le_r : τ ≤ r := csInf_le (OrderBot.bddBelow Bad) hr
      have hdist : dist r τ < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτ_le_r))]
        have hlt_coe : (r : ℝ) < (τ : ℝ) + δ / 2 := by exact_mod_cast hlt_r
        linarith
      exact hr.2 (coupledInPrism_iff_forall.mpr fun j ↦ (hδ_ball hdist j).le)
    have hlt_sInf : τ + ⟨δ / 2, by positivity⟩ ≤ τ := le_csInf hBad_ne hle_plus
    have _hpos_coe : (0 : ℝ) < δ / 2 := half_pos hδ_pos
    have hlt_coe : (τ : ℝ) + δ / 2 ≤ (τ : ℝ) := by exact_mod_cast hlt_sInf
    linarith
  have heq_t := eqOn_Icc_of_integral_eq hq hVₙω_sol.continuous hVω_sol.continuous
    (fun s hs j ↦ by
      have heq := hVₙω_sol.eq_at s j
      rw [integral_truncated_eq_coupled_on_Icc han hbn hcn hVₙ_in hs.2 j] at heq
      exact heq)
    (fun s _ ↦ hVω_sol.eq_at s) t ⟨t.2, le_rfl⟩
  exact congrFun heq_t i

/-- **Global strong existence, pathwise uniqueness, and `(ℱ_t)`-adaptedness on `[0, ∞)`** for the
six-variable coupled logarithmic SDE (`Gumilev9.tex`, Section 5, equation (12), line 338). -/
theorem existsUnique_coupledEthnosLogSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {W : ℝ≥0 → Ω → Fin 6 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ W t ω i)) :
    ∃! V : ℝ≥0 → Ω → Fin 6 → ℝ,
      (∀ ω, Continuous (fun t ↦ V t ω)) ∧
      (∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ V t ω i)) ∧
      (∀ ω, SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
        (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q (fun s ↦ W s ω))
        (fun t ↦ V t ω)) := by
  let V : ℝ≥0 → Ω → Fin 6 → ℝ := fun t ω ↦ coupledEthnosLogSolution q u₀ (fun s ↦ W s ω) t
  refine ⟨V, ⟨fun ω ↦ continuous_coupledEthnosLogSolution hq hu₀ (hW_cont ω),
    fun t i ↦ adapted_coupledEthnosLogSolution hq hu₀ hW_cont hW_adap t i,
    fun ω ↦ solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ (hW_cont ω)⟩, ?_⟩
  rintro V' ⟨_, _, hV'⟩
  ext t ω i
  exact congrFun (congrFun (eq_coupledEthnosLogSolution_of_solvesPathwise hq hu₀
    (hW_cont ω) (hV' ω)) t) i

/-- Exponential six-variable population process `X(t, ω) = expVec6 (V(t, ω))` (`Gumilev9.tex`,
Section 5, equation (12)). -/
@[expose] def coupledEthnosExp {Ω : Type*} (q : CoupledEthnosParams) (u₀ : Fin 3 → ℝ)
    (W : ℝ≥0 → Ω → Fin 6 → ℝ) (t : ℝ≥0) (ω : Ω) : Fin 6 → ℝ :=
  expVec6 (coupledEthnosLogSolution q u₀ (fun s ↦ W s ω) t)

/-- Definitional unfolding of `coupledEthnosExp`. -/
theorem coupledEthnosExp_def {Ω : Type*} (q : CoupledEthnosParams) (u₀ : Fin 3 → ℝ)
    (W : ℝ≥0 → Ω → Fin 6 → ℝ) :
    coupledEthnosExp q u₀ W =
      fun t ω ↦ expVec6 (coupledEthnosLogSolution q u₀ (fun s ↦ W s ω) t) := rfl

/-- Coordinatewise evaluation of `coupledEthnosExp`. -/
@[grind =]
theorem coupledEthnosExp_apply {Ω : Type*} (q : CoupledEthnosParams) (u₀ : Fin 3 → ℝ)
    (W : ℝ≥0 → Ω → Fin 6 → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin 6) :
    coupledEthnosExp q u₀ W t ω i =
      Real.exp (coupledEthnosLogSolution q u₀ (fun s ↦ W s ω) t i) := rfl

/-- **Strict positivity, path continuity, `(ℱ_t)`-adaptedness, initial state, freezing on `[0, T₁]`,
and log-uniqueness for the six-variable coupled ethnoses process** (`Gumilev9.tex`, lines
327, 333–338). -/
theorem coupledEthnosExp_pos_and_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {W : ℝ≥0 → Ω → Fin 6 → ℝ} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ W t ω i)) :
    let X := coupledEthnosExp q u₀ W
    (∀ (t : ℝ≥0) (ω : Ω) (i : Fin 6), 0 < X t ω i) ∧
    (∀ ω, Continuous (fun t ↦ X t ω)) ∧
    (∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ X t ω i)) ∧
    (∀ ω, X 0 ω = pairEthnos u₀ u₀) ∧
    (∀ (t : ℝ≥0) (ω : Ω), t ∈ Icc 0 q.T₁.toNNReal → ethnosTwo (X t ω) = u₀) ∧
    (∀ (t : ℝ≥0) (ω : Ω),
      logVec6 (X t ω) = coupledEthnosLogSolution q u₀ (fun s ↦ W s ω) t) ∧
    (∀ Y : ℝ≥0 → Ω → Fin 6 → ℝ, (∀ t ω i, 0 < Y t ω i) →
      (∀ ω, SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
        (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q (fun s ↦ W s ω))
        (fun t ↦ logVec6 (Y t ω))) → Y = X) := by
  dsimp only
  refine ⟨fun t ω i ↦ Real.exp_pos _, fun ω ↦ continuous_pi fun i ↦
    Real.continuous_exp.comp ((continuous_apply i).comp
      (continuous_coupledEthnosLogSolution hq hu₀ (hW_cont ω))),
    fun t i ↦ Real.measurable_exp.comp
      (adapted_coupledEthnosLogSolution hq hu₀ hW_cont hW_adap t i),
    fun ω ↦ ?_, fun t ω ht ↦ ?_, fun t ω ↦ ?_, fun Y hY_pos hY_sol ↦ ?_⟩
  · ext i
    rw [coupledEthnosExp_apply, coupledEthnosLogSolution_apply_zero hq hu₀ (hW_cont ω)]
    fin_cases i <;> simp [logVec_apply, Real.exp_log (hu₀ _)]
  · obtain ⟨h3, h4, h5⟩ := coupledEthnos_second_frozen_on_Icc q hq.2.2.2.2.2.2.1 u₀
      (solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ (hW_cont ω)) ht
    ext j
    fin_cases j <;>
      simp [coupledEthnosExp_apply, ethnosTwo_zero, ethnosTwo_one, ethnosTwo_two,
        logVec_apply, h3, h4, h5, Real.exp_log (hu₀ _)]
  · ext i; rw [logVec6_apply, coupledEthnosExp_apply, Real.log_exp]
  · ext t ω i
    have hlog_eq := eq_coupledEthnosLogSolution_of_solvesPathwise hq hu₀ (hW_cont ω) (hY_sol ω)
    have hcoord := congrFun (congrFun hlog_eq t) i
    simp only [logVec6_apply] at hcoord
    rw [coupledEthnosExp_apply, ← hcoord, Real.exp_log (hY_pos t ω i)]

/-- Itô drift coefficient `coupledEthnosItoDrift q t x i` of equation `(e31)` (`Gumilev9.tex`,
lines 323–332). -/
@[expose] def coupledEthnosItoDrift (q : CoupledEthnosParams) (t : ℝ) (x : Fin 6 → ℝ)
    (i : Fin 6) : ℝ :=
  pairEthnos
    ![x 0 * (threeVarRate q.base 0 * threeVarBracket q.base (ethnosOne x) 0 -
        (if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₁ * x 3 else 0) + q.σ₁ ^ 2 / 2),
      x 1 * (threeVarRate q.base 1 * threeVarBracket q.base (ethnosOne x) 1 + q.σ₂ ^ 2 / 2),
      x 2 * (threeVarRate q.base 2 * threeVarBracket q.base (ethnosOne x) 2 + q.σ₃ ^ 2 / 2)]
    (if q.T₁ ≤ t then
      ![x 3 * (threeVarRate q.base 0 * threeVarBracket q.base (ethnosTwo x) 0 -
          (if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₂ * x 0 else 0) + q.σ₁ ^ 2 / 2),
        x 4 * (threeVarRate q.base 1 * threeVarBracket q.base (ethnosTwo x) 1 + q.σ₂ ^ 2 / 2),
        x 5 * (threeVarRate q.base 2 * threeVarBracket q.base (ethnosTwo x) 2 + q.σ₃ ^ 2 / 2)]
     else 0) i

/-- Definitional unfolding of `coupledEthnosItoDrift`. -/
theorem coupledEthnosItoDrift_def (q : CoupledEthnosParams) (t : ℝ) (x : Fin 6 → ℝ) (i : Fin 6) :
    coupledEthnosItoDrift q t x i = pairEthnos
      ![x 0 * (threeVarRate q.base 0 * threeVarBracket q.base (ethnosOne x) 0 -
          (if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₁ * x 3 else 0) + q.σ₁ ^ 2 / 2),
        x 1 * (threeVarRate q.base 1 * threeVarBracket q.base (ethnosOne x) 1 + q.σ₂ ^ 2 / 2),
        x 2 * (threeVarRate q.base 2 * threeVarBracket q.base (ethnosOne x) 2 + q.σ₃ ^ 2 / 2)]
      (if q.T₁ ≤ t then
        ![x 3 * (threeVarRate q.base 0 * threeVarBracket q.base (ethnosTwo x) 0 -
            (if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₂ * x 0 else 0) + q.σ₁ ^ 2 / 2),
          x 4 * (threeVarRate q.base 1 * threeVarBracket q.base (ethnosTwo x) 1 + q.σ₂ ^ 2 / 2),
          x 5 * (threeVarRate q.base 2 * threeVarBracket q.base (ethnosTwo x) 2 + q.σ₃ ^ 2 / 2)]
       else 0) i := rfl

private lemma exp_mul_coupledLogDrift_eq_itoDrift (q : CoupledEthnosParams) (t : ℝ)
    (v : Fin 6 → ℝ) (i : Fin 6) :
    Real.exp (v i) * (coupledLogDrift q t v i +
      (if 3 ≤ (i : ℕ) → q.T₁ ≤ t then
        ![q.σ₁, q.σ₂, q.σ₃, q.σ₁, q.σ₂, q.σ₃] i else 0) ^ 2 / 2) =
    coupledEthnosItoDrift q t (expVec6 v) i := by
  have he1 : expVec (ethnosOne v) = ethnosOne (expVec6 v) := by
    ext j; fin_cases j <;> simp [ethnosOne_zero, ethnosOne_one, ethnosOne_two,
      expVec_apply, expVec6_apply]
  have he2 : expVec (ethnosTwo v) = ethnosTwo (expVec6 v) := by
    ext j; fin_cases j <;> simp [ethnosTwo_zero, ethnosTwo_one, ethnosTwo_two,
      expVec_apply, expVec6_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, show ¬ (3 ≤ 0) by decide,
      IsEmpty.forall_iff, ↓reduceIte, coupledLogDrift_zero, coupledEthnosItoDrift_def,
      pairEthnos_zero, expVec6_apply, logThreeVarField_apply, he1, Matrix.cons_val_zero]
  · simp only [Fin.mk_one, Fin.isValue, show ¬ (3 ≤ 1) by decide,
      IsEmpty.forall_iff, ↓reduceIte, coupledLogDrift_one, coupledEthnosItoDrift_def,
      pairEthnos_one, expVec6_apply, logThreeVarField_apply, he1, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, show ¬ (3 ≤ 2) by decide,
      IsEmpty.forall_iff, ↓reduceIte, coupledLogDrift_two, coupledEthnosItoDrift_def,
      pairEthnos_two, expVec6_apply, logThreeVarField_apply, he1, Matrix.cons_val]
  · simp only [Fin.reduceFinMk, Fin.isValue, le_refl,
      forall_const, coupledLogDrift_three, coupledEthnosItoDrift_def, pairEthnos_three,
      expVec6_apply, logThreeVarField_apply, he2]
    by_cases hT₁ : q.T₁ ≤ t <;> simp [hT₁]
  · simp only [Fin.reduceFinMk, Fin.isValue,
      show 3 ≤ 4 by decide, forall_const, coupledLogDrift_four, coupledEthnosItoDrift_def,
      pairEthnos_four, expVec6_apply, logThreeVarField_apply, he2]
    by_cases hT₁ : q.T₁ ≤ t <;> simp [hT₁]
  · simp only [Fin.reduceFinMk, Fin.isValue,
      show 3 ≤ 5 by decide, forall_const, coupledLogDrift_five, coupledEthnosItoDrift_def,
      pairEthnos_five, expVec6_apply, logThreeVarField_apply, he2]
    by_cases hT₁ : q.T₁ ≤ t <;> simp [hT₁]

/-- Itô diffusion coefficient `coupledEthnosItoDiff q t x i j` of equation `(e31)` (`Gumilev9.tex`,
lines 323–332). -/
@[expose] def coupledEthnosItoDiff (q : CoupledEthnosParams) (t : ℝ) (x : Fin 6 → ℝ)
    (i j : Fin 6) : ℝ := by
  classical
  exact if j = i ∧ (3 ≤ (i : ℕ) → q.T₁ ≤ t) then
    (![q.σ₁, q.σ₂, q.σ₃, q.σ₁, q.σ₂, q.σ₃] i) * x i
  else 0

/-- Definitional unfolding of `coupledEthnosItoDiff`. -/
theorem coupledEthnosItoDiff_def (q : CoupledEthnosParams) (t : ℝ) (x : Fin 6 → ℝ)
    (i j : Fin 6) :
    coupledEthnosItoDiff q t x i j = by
      classical
      exact if j = i ∧ (3 ≤ (i : ℕ) → q.T₁ ≤ t) then
        (![q.σ₁, q.σ₂, q.σ₃, q.σ₁, q.σ₂, q.σ₃] i) * x i
      else 0 := rfl

private def coupledSigmaFn (q : CoupledEthnosParams) (t : ℝ) (i : Fin 6) : ℝ :=
  if 3 ≤ (i : ℕ) → q.T₁ ≤ t then ![q.σ₁, q.σ₂, q.σ₃, q.σ₁, q.σ₂, q.σ₃] i else 0

private lemma measurable_coupledSigmaFn (q : CoupledEthnosParams) (i : Fin 6) :
    Measurable (fun t : ℝ ↦ coupledSigmaFn q t i) := by
  by_cases hi : 3 ≤ (i : ℕ)
  · simp only [coupledSigmaFn, hi, forall_const]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · simp only [coupledSigmaFn, hi, IsEmpty.forall_iff, ↓reduceIte]
    exact measurable_const

private lemma coupledSigmaFn_bound (q : CoupledEthnosParams) (T : ℝ≥0) :
    ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin 6, |coupledSigmaFn q (s : ℝ) i| ≤ C := by
  refine ⟨max |q.σ₁| (max |q.σ₂| |q.σ₃|), fun s _ i ↦ ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    coupledSigmaFn] <;> split_ifs <;>
    simp [le_max_of_le_left, le_max_of_le_right]

private lemma isStronglyPredictable_coupledSigmaFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (q : CoupledEthnosParams) (i : Fin 6) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ coupledSigmaFn q (s : ℝ) i) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hfst : Measurable[ℱ.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) :=
    measurable_of_Ioi fun t ↦ by
      rw [show (Prod.fst ⁻¹' Ioi t : Set (ℝ≥0 × Ω)) = Ioi t ×ˢ Set.univ by ext; simp]
      exact measurableSet_predictable_Ioi_prod (i := t) MeasurableSet.univ
  exact ((measurable_coupledSigmaFn q i).comp
    (NNReal.continuous_coe.measurable.comp hfst)).stronglyMeasurable

private lemma locallyBrownianIntegrable_coupledSigmaFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (q : CoupledEthnosParams) (i : Fin 6) :
    LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ coupledSigmaFn q (s : ℝ) i) := by
  refine locallyBrownianIntegrable_iff_nat.mpr
    ⟨isStronglyPredictable_coupledSigmaFn ℱ q i, fun n ↦ .of_forall fun ω ↦ ?_⟩
  obtain ⟨C, hC⟩ := coupledSigmaFn_bound q (n : ℝ≥0)
  rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hfin : Fact (nnvolume (Ioc 0 (n : ℝ≥0)) < ⊤) := ⟨by simp⟩
  refine (memLp_const (max C 0)).mono
    (((isStronglyPredictable_coupledSigmaFn ℱ q i).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
  exact (hC s hs.2 i).trans (le_max_left C 0)

private lemma coupledEthnosItoDiff_eq_ite (q : CoupledEthnosParams) (t : ℝ) (x : Fin 6 → ℝ)
    (i j : Fin 6) :
    coupledEthnosItoDiff q t x i j =
      by classical exact if j = i then coupledSigmaFn q t i * x i else 0 := by
  classical
  simp only [coupledEthnosItoDiff, coupledSigmaFn]
  split_ifs <;> simp_all

private lemma coupledNoise_eq_multiLocalItoIntegral_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 6 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω)) (hW0 : ∀ i ω, W i 0 ω = 0)
    {q : CoupledEthnosParams} (hq : q.IsStandard) (i : Fin 6) :
    multiLocalItoIntegral hW
      (fun j (s : ℝ≥0) _ ↦ by classical exact if j = i then coupledSigmaFn q (s : ℝ) i else 0)
      ≡ᵐ[P] fun t ω ↦ coupledNoisePath q (fun s k ↦ W k s ω) t i := by
  classical
  have hcW_ae : ∀ j : Fin 6, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (hcW j)
  have hzero (j : Fin 6) (hji : j ≠ i) :
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun (s : ℝ≥0) (_ : Ω) ↦ if j = i then coupledSigmaFn q (s : ℝ) i else 0) ≡ᵐ[P] 0 := by
    have heq :
        (fun (s : ℝ≥0) (_ : Ω) ↦ if j = i then coupledSigmaFn q (s : ℝ) i else 0) = 0 := by
      ext s _; simp [hji]
    rw [heq]
    exact (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hcW_ae j)
  have hi : (hW.coord_isFilteredPreBrownianReal i).localItoIntegral
      (fun (s : ℝ≥0) (_ : Ω) ↦ coupledSigmaFn q (s : ℝ) i) ≡ᵐ[P]
      fun t ω ↦ coupledNoisePath q (fun s k ↦ W k s ω) t i := by
    let c : ℝ := ![q.σ₁, q.σ₂, q.σ₃, q.σ₁, q.σ₂, q.σ₃] i
    let hBi := hW.coord_isFilteredPreBrownianReal i
    by_cases hi_ge : 3 ≤ (i : ℕ)
    · let T₁' : ℝ≥0 := q.T₁.toNNReal
      let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (T₁' : WithTop ℝ≥0)
      have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ T₁'
      let b₁ : ℝ≥0 → Ω → ℝ := 1
      let b₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b₁ s ω else 0
      have hb₁ : LocallyBrownianIntegrable ℱ P b₁ :=
        (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
      have hb₂ : LocallyBrownianIntegrable ℱ P b₂ := hb₁.ite_le hτ
      let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ c * (b₁ - b₂) s ω
      have hH : LocallyBrownianIntegrable ℱ P H := (hb₁.sub hb₂).const_mul c
      have hcongr := hBi.localItoIntegral_congr_indist (hcW_ae i) hH
        (isStronglyPredictable_coupledSigmaFn ℱ q i) (fun T ↦ .of_forall fun ω ↦ by
          have hne : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), s ≠ T₁' := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            have hne_all : ∀ᵐ s : ℝ≥0 ∂nnvolume, s ≠ T₁' := by
              rw [ae_iff]
              have hset : {s : ℝ≥0 | ¬ s ≠ T₁'} = {T₁'} := by ext s; simp
              rw [hset, nnvolume_def,
                Measure.comap_apply NNReal.toReal NNReal.coe_injective
                  (fun s hs ↦
                    NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs)
                  volume (measurableSet_singleton T₁'),
                Set.image_singleton, Real.volume_singleton]
            exact hne_all.mono fun _ hs _ ↦ hs
          refine hne.mono fun s hs ↦ ?_
          dsimp only [H, b₁, b₂, τ, Pi.sub_apply, Pi.one_apply, coupledSigmaFn]
          simp only [hi_ge, forall_const]
          by_cases hle : s ≤ T₁'
          · have hnot : ¬ (q.T₁ ≤ (s : ℝ)) := by
              rw [← Real.toNNReal_le_iff_le_coe]; exact not_le.mpr (lt_of_le_of_ne hle hs)
            have hle_wt : (s : WithTop ℝ≥0) ≤ (T₁' : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hle
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_wt h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            ring
          · have hle' : q.T₁ ≤ (s : ℝ) := Real.toNNReal_le_iff_le_coe.mp (le_of_not_ge hle)
            have hnot_wt : ¬ ((s : WithTop ℝ≥0) ≤ (T₁' : WithTop ℝ≥0)) := fun h ↦
              hle (WithTop.coe_le_coe.mp h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_wt,
              ite_eq_left_iff.mpr fun h ↦ absurd hle' h]
            ring)
      have hmul := hBi.localItoIntegral_const_mul_indist (hcW_ae i) c (hb₁.sub hb₂)
      have hsub := hBi.localItoIntegral_sub_indist (hcW_ae i) hb₁ hb₂
      have hite := hBi.localItoIntegral_ite_le_indist (hcW_ae i) hb₁ hτ
      have hone := hBi.localItoIntegral_one_indist (hcW_ae i)
      filter_upwards [hcongr, hmul, hsub, hite, hone] with ω hco hmu hsu hit ho t
      have h1 : hBi.localItoIntegral b₁ t ω = W i t ω := ho t
      have h2 : hBi.localItoIntegral b₂ t ω = stoppedProcess (W i) τ t ω := by
        rw [hit t]
        rcases le_total t T₁' with hle | hge
        · have hwt : (t : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.mpr hle
          rw [stoppedProcess_eq_of_le hwt, stoppedProcess_eq_of_le hwt]; exact ho t
        · have hwt : τ ω ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hge
          rw [stoppedProcess_eq_of_ge hwt, stoppedProcess_eq_of_ge hwt]
          exact ho (τ ω).untopA
      have hsub_app : (hBi.localItoIntegral b₁ - hBi.localItoIntegral b₂) t ω =
          hBi.localItoIntegral b₁ t ω - hBi.localItoIntegral b₂ t ω := rfl
      have hnoise : coupledNoisePath q (fun s k ↦ W k s ω) t i =
          c * (W i t ω - stoppedProcess (W i) τ t ω) := by
        have hrhs : c * (W i t ω - stoppedProcess (W i) τ t ω) =
            if q.T₁ ≤ (t : ℝ) then c * (W i t ω - W i T₁' ω) else 0 := by
          by_cases hle : q.T₁ ≤ (t : ℝ)
          · have hwt : τ ω ≤ (t : WithTop ℝ≥0) :=
              WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hle)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, stoppedProcess_eq_of_ge hwt]; rfl
          · have hwt : (t : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.mpr (by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.2.2.2.2.2.2.1]
              exact le_of_not_ge hle)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, stoppedProcess_eq_of_le hwt,
              sub_self, mul_zero]
        rw [hrhs]
        fin_cases i <;> simp at hi_ge <;> rfl
      rw [← hco t, hmu t, hsu t, hsub_app, h1, h2, hnoise]
    · have heq : (fun (s : ℝ≥0) (_ : Ω) ↦ coupledSigmaFn q (s : ℝ) i) = fun _ _ ↦ c := by
        ext s _; simp [coupledSigmaFn, hi_ge, c]
      rw [heq]
      filter_upwards [hBi.localItoIntegral_const_indist (hcW_ae i)
        (by let _ : MeasurableSpace Ω := ℱ 0; exact stronglyMeasurable_const :
          StronglyMeasurable[ℱ 0] fun _ : Ω ↦ c)] with ω hω t
      have hnoise : coupledNoisePath q (fun s k ↦ W k s ω) t i = c * W i t ω := by
        fin_cases i <;> simp at hi_ge <;> rfl
      rw [hω t, hW0 i ω, sub_zero, hnoise]
  have hcoord (j : Fin 6) :
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun (s : ℝ≥0) (_ : Ω) ↦ if j = i then coupledSigmaFn q (s : ℝ) i else 0) ≡ᵐ[P]
        fun t ω ↦ if j = i then coupledNoisePath q (fun s k ↦ W k s ω) t i else 0 := by
    by_cases hji : j = i
    · subst hji; simpa using hi
    · filter_upwards [hzero j hji] with ω hω t
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      exact hω t
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  rw [multiLocalItoIntegral_apply, Finset.sum_congr rfl fun j _ ↦ hω j t]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma integrableOn_Ioc_nnvolume_of_intervalIntegrable {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : IntervalIntegrable (fun s : ℝ ↦ f s.toNNReal) volume 0 (T : ℝ)) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc 0 (T : ℝ) = Ioc 0 T := by ext s; simp
  have hmap : (nnvolume.restrict (Ioc 0 T)).map NNReal.toReal =
    volume.restrict (Ioc 0 (T : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc, map_coe_nnvolume,
      Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)]
  have h1 : Integrable (fun s : ℝ ↦ f s.toNNReal) (volume.restrict (Ioc 0 (T : ℝ))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hf
  rw [← hmap] at h1
  simpa [Function.comp_def, IntegrableOn] using
    (integrable_map_measure h1.aestronglyMeasurable he.measurable.aemeasurable).mp h1

private lemma measurable_uncurry_coupledEthnosItoDrift (q : CoupledEthnosParams) :
    Measurable (Function.uncurry (coupledEthnosItoDrift q)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hcont_b : Continuous (threeVarBracket q.base) := (threeVarBracket_contDiff q.base).continuous
  have he1 : Continuous ethnosOne :=
    continuous_pi fun k ↦ by fin_cases k <;> exact continuous_apply _
  have he2 : Continuous ethnosTwo :=
    continuous_pi fun k ↦ by fin_cases k <;> exact continuous_apply _
  have hm1 : MeasurableSet {p : ℝ × (Fin 6 → ℝ) | q.T₁ ≤ p.1} :=
    measurableSet_Ici.preimage measurable_fst
  have hm12 : MeasurableSet {p : ℝ × (Fin 6 → ℝ) | q.T₁ + q.T₂ ≤ p.1} :=
    measurableSet_Ici.preimage measurable_fst
  have hx (k : Fin 6) : Measurable (fun p : ℝ × (Fin 6 → ℝ) ↦ p.2 k) :=
    ((continuous_apply k).comp continuous_snd).measurable
  have hb1 (k : Fin 3) :
      Measurable (fun p : ℝ × (Fin 6 → ℝ) ↦ threeVarBracket q.base (ethnosOne p.2) k) :=
    ((continuous_apply k).comp (hcont_b.comp he1)).measurable.comp measurable_snd
  have hb2 (k : Fin 3) :
      Measurable (fun p : ℝ × (Fin 6 → ℝ) ↦ threeVarBracket q.base (ethnosTwo p.2) k) :=
    ((continuous_apply k).comp (hcont_b.comp he2)).measurable.comp measurable_snd
  change Measurable fun p : ℝ × (Fin 6 → ℝ) ↦ coupledEthnosItoDrift q p.1 p.2 i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    coupledEthnosItoDrift, pairEthnos_zero, pairEthnos_one, pairEthnos_two,
    pairEthnos_three, pairEthnos_four, pairEthnos_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (hx 0).mul (((measurable_const.mul (hb1 0)).sub
      (Measurable.ite hm12 (measurable_const.mul (hx 3)) measurable_const)).add measurable_const)
  · exact (hx 1).mul ((measurable_const.mul (hb1 1)).add measurable_const)
  · exact (hx 2).mul ((measurable_const.mul (hb1 2)).add measurable_const)
  · rw [show (fun p : ℝ × (Fin 6 → ℝ) ↦ (if q.T₁ ≤ p.1 then ![p.2 3 * (threeVarRate q.base 0 *
        threeVarBracket q.base (ethnosTwo p.2) 0 - (if q.T₁ + q.T₂ ≤ p.1 then
        q.base.γ₁ * q.c₂ * p.2 0 else 0) + q.σ₁ ^ 2 / 2), p.2 4 * (threeVarRate q.base 1 *
        threeVarBracket q.base (ethnosTwo p.2) 1 + q.σ₂ ^ 2 / 2), p.2 5 * (threeVarRate q.base 2 *
        threeVarBracket q.base (ethnosTwo p.2) 2 + q.σ₃ ^ 2 / 2)] else 0) 0) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ if q.T₁ ≤ p.1 then p.2 3 * (threeVarRate q.base 0 *
          threeVarBracket q.base (ethnosTwo p.2) 0 - (if q.T₁ + q.T₂ ≤ p.1 then
          q.base.γ₁ * q.c₂ * p.2 0 else 0) + q.σ₁ ^ 2 / 2) else 0 by
      ext p; split_ifs <;> rfl]
    exact Measurable.ite hm1 ((hx 3).mul (((measurable_const.mul (hb2 0)).sub
      (Measurable.ite hm12 (measurable_const.mul (hx 0)) measurable_const)).add measurable_const))
      measurable_const
  · rw [show (fun p : ℝ × (Fin 6 → ℝ) ↦ (if q.T₁ ≤ p.1 then ![p.2 3 * (threeVarRate q.base 0 *
        threeVarBracket q.base (ethnosTwo p.2) 0 - (if q.T₁ + q.T₂ ≤ p.1 then
        q.base.γ₁ * q.c₂ * p.2 0 else 0) + q.σ₁ ^ 2 / 2), p.2 4 * (threeVarRate q.base 1 *
        threeVarBracket q.base (ethnosTwo p.2) 1 + q.σ₂ ^ 2 / 2), p.2 5 * (threeVarRate q.base 2 *
        threeVarBracket q.base (ethnosTwo p.2) 2 + q.σ₃ ^ 2 / 2)] else 0) 1) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ if q.T₁ ≤ p.1 then p.2 4 * (threeVarRate q.base 1 *
          threeVarBracket q.base (ethnosTwo p.2) 1 + q.σ₂ ^ 2 / 2) else 0 by
      ext p; split_ifs <;> rfl]
    exact Measurable.ite hm1 ((hx 4).mul ((measurable_const.mul (hb2 1)).add measurable_const))
      measurable_const
  · rw [show (fun p : ℝ × (Fin 6 → ℝ) ↦ (if q.T₁ ≤ p.1 then ![p.2 3 * (threeVarRate q.base 0 *
        threeVarBracket q.base (ethnosTwo p.2) 0 - (if q.T₁ + q.T₂ ≤ p.1 then
        q.base.γ₁ * q.c₂ * p.2 0 else 0) + q.σ₁ ^ 2 / 2), p.2 4 * (threeVarRate q.base 1 *
        threeVarBracket q.base (ethnosTwo p.2) 1 + q.σ₂ ^ 2 / 2), p.2 5 * (threeVarRate q.base 2 *
        threeVarBracket q.base (ethnosTwo p.2) 2 + q.σ₃ ^ 2 / 2)] else 0) 2) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ if q.T₁ ≤ p.1 then p.2 5 * (threeVarRate q.base 2 *
          threeVarBracket q.base (ethnosTwo p.2) 2 + q.σ₃ ^ 2 / 2) else 0 by
      ext p; split_ifs <;> rfl]
    exact Measurable.ite hm1 ((hx 5).mul ((measurable_const.mul (hb2 2)).add measurable_const))
      measurable_const

/-- **Six-variable multiplicative Itô SDE `(12)` (, `Gumilev9.tex`, lines 320–338)
on an arbitrary filtered probability space**: under `q.IsStandard`, `0 < u₀ i`, and six
independent continuous filtered Brownian motions `W` starting at `0`,
`coupledEthnosExp q u₀ (fun t ω j ↦ W j t ω)` solves `SolvesVecItoSDE` for `(e31)`. -/
theorem coupledEthnosExp_solvesVecItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 6 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω)) (hW0 : ∀ i ω, W i 0 ω = 0)
    {q : CoupledEthnosParams} (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    SolvesVecItoSDE hW (pairEthnos u₀ u₀) (coupledEthnosItoDrift q) (coupledEthnosItoDiff q)
      (coupledEthnosExp q u₀ (fun t ω j ↦ W j t ω)) := by
  have hu₀' : ∀ i : Fin 6, 0 < pairEthnos u₀ u₀ i := fun i ↦ by fin_cases i <;> simp [hu₀ _]
  have hW_cont' : ∀ ω, Continuous (fun t j ↦ W j t ω) := fun ω ↦ continuous_pi fun j ↦ hcW j ω
  have hW_adap' : ∀ (t : ℝ≥0) (j : Fin 6), Measurable[ℱ t] (fun ω ↦ W j t ω) :=
    fun t j ↦ (hW.coord_isFilteredPreBrownianReal j).adapted t
  let V : ℝ≥0 → Ω → Fin 6 → ℝ := fun t ω ↦ coupledEthnosLogSolution q u₀ (fun s j ↦ W j s ω) t
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) :=
    fun ω ↦ continuous_coupledEthnosLogSolution hq hu₀ (hW_cont' ω)
  have hV_pred : ∀ i : Fin 6, IsStronglyPredictable ℱ (fun t ω ↦ V t ω i) := fun i ↦
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_coupledEthnosLogSolution hq hu₀ hW_cont' hW_adap' t i).stronglyMeasurable)
      (fun ω ↦ (continuous_apply i).comp (hV_cont ω))
  have hb_int : ∀ i : Fin 6, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun (s : ℝ≥0) ↦ coupledLogDrift q (s : ℝ) (V s ω) i) (Ioc 0 T) nnvolume :=
    fun i ↦ .of_forall fun ω T ↦ by
      have hi := (solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀
        (hW_cont' ω)).intervalIntegrable T i
      refine integrableOn_Ioc_nnvolume_of_intervalIntegrable (hi.congr fun s hs ↦ ?_)
      rw [uIoc_of_le T.coe_nonneg] at hs
      rw [Real.coe_toNNReal s hs.1.le]
  have hV_eq : ∀ i : Fin 6, (fun t ω ↦ V t ω i) ≡ᵐ[P] fun t ω ↦
      Real.log (pairEthnos u₀ u₀ i) +
        (∫ (s : ℝ≥0) in Ioc 0 t, coupledLogDrift q (s : ℝ) (V s ω) i ∂nnvolume) +
        multiLocalItoIntegral hW
          (fun j (s : ℝ≥0) _ ↦ by classical exact if j = i then coupledSigmaFn q (s : ℝ) i else 0)
          t ω := fun i ↦ by
    filter_upwards [coupledNoise_eq_multiLocalItoIntegral_indist hW hcW hW0 hq i] with ω hω t
    have heq := (solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀
      (hW_cont' ω)).eq_at t i
    have h0 : coupledNoisePath q (fun s j ↦ W j s ω) 0 i = 0 := by
      rw [coupledNoisePath_apply_zero q hq.2.2.2.2.2.2.1 (by ext j; exact hW0 j ω)]; rfl
    have hinit : Real.log (pairEthnos u₀ u₀ i) = pairEthnos (logVec u₀) (logVec u₀) i := by
      fin_cases i <;> rfl
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), coupledLogDrift q s (V s.toNNReal ω) i) =
        ∫ (s : ℝ≥0) in Ioc 0 t, coupledLogDrift q (s : ℝ) (V s ω) i ∂nnvolume := by
      rw [integral_Ioc_nnvolume_eq_intervalIntegral
        (fun s : ℝ≥0 ↦ coupledLogDrift q (s : ℝ) (V s ω) i) t,
        intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le t.coe_nonneg]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [Real.coe_toNNReal s hs.1.le]
    dsimp only [V] at heq ⊢
    rw [heq, hinit, h0, sub_zero, hint, hω t]
  exact solvesVecItoSDE_exp_of_additive hW (fun i ↦ .of_forall (hcW i)) hu₀' hV_pred
    (.of_forall hV_cont) hb_int (measurable_coupledSigmaFn q) (coupledSigmaFn_bound q)
    (fun s v i ↦ (exp_mul_coupledLogDrift_eq_itoDrift q s v i).symm)
    (coupledEthnosItoDiff_eq_ite q) hV_eq

/-- **Pathwise uniqueness up to indistinguishability for equation `(12)` (,
`Gumilev9.tex`, lines 320–338)** on an arbitrary filtered probability space, without any
a priori positivity or logarithmic-solution hypothesis on `Y`. -/
theorem coupledEthnosExp_unique_solvesVecItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 6 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω)) (hW0 : ∀ i ω, W i 0 ω = 0)
    {q : CoupledEthnosParams} (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {Y : ℝ≥0 → Ω → Fin 6 → ℝ}
    (hY : SolvesVecItoSDE hW (pairEthnos u₀ u₀) (coupledEthnosItoDrift q)
      (coupledEthnosItoDiff q) Y) :
    Y ≡ᵐ[P] coupledEthnosExp q u₀ (fun t ω j ↦ W j t ω) := by
  have hu₀' : ∀ i : Fin 6, 0 < pairEthnos u₀ u₀ i := fun i ↦ by fin_cases i <;> simp [hu₀ _]
  have hW_cont' : ∀ ω, Continuous (fun t j ↦ W j t ω) := fun ω ↦ continuous_pi fun j ↦ hcW j ω
  have hinit_apply : ∀ i : Fin 6,
      Real.log (pairEthnos u₀ u₀ i) = pairEthnos (logVec u₀) (logVec u₀) i :=
    fun i ↦ by fin_cases i <;> rfl
  have hinit : (fun i : Fin 6 ↦ Real.log (pairEthnos u₀ u₀ i)) =
      pairEthnos (logVec u₀) (logVec u₀) := funext hinit_apply
  exact eq_indist_exp_of_solvesVecItoSDE hW (fun i ↦ .of_forall (hcW i)) hu₀'
    (measurable_coupledSigmaFn q) (coupledSigmaFn_bound q)
    (.of_forall fun ω ↦ continuous_coupledNoisePath q (hW_cont' ω))
    (.of_forall fun ω ↦ coupledNoisePath_apply_zero q hq.2.2.2.2.2.2.1
      (by ext j; exact hW0 j ω))
    (fun i ↦ coupledNoise_eq_multiLocalItoIntegral_indist hW hcW hW0 hq i)
    (fun t x hx i ↦ by
      have h := (exp_mul_coupledLogDrift_eq_itoDrift q t (fun j ↦ Real.log (x j)) i).symm
      have hexp : expVec6 (fun j ↦ Real.log (x j)) = x := by
        ext j; simp [expVec6_apply, Real.exp_log (hx j)]
      rwa [hexp, Real.exp_log (hx i)] at h)
    (coupledEthnosItoDiff_eq_ite q)
    (.of_forall fun ω ↦ by
      simpa only [hinit] using
        solvesPathwiseVecAdditiveSDE_coupledEthnosLogSolution hq hu₀ (hW_cont' ω))
    (fun ω T V₁ V₂ _ _ hV₁_cont hV₂_cont hV₁ hV₂ ↦
      eqOn_Icc_of_integral_eq hq (u₀ := u₀) (w := fun s j ↦ W j s ω) hV₁_cont hV₂_cont
        (by simpa only [hinit_apply] using hV₁) (by simpa only [hinit_apply] using hV₂))
    hY

/-- **Global strong existence, positivity, adaptedness, freezing on `[0, T₁]`, and uniqueness
up to indistinguishability for equation `(12)` (, `Gumilev9.tex`, lines 320–338)**
on an arbitrary filtered probability space `(Ω, ℱ, P)`. -/
theorem exists_indist_unique_coupledEthnosItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 6 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω)) (hW0 : ∀ i ω, W i 0 ω = 0)
    {q : CoupledEthnosParams} (hq : q.IsStandard) {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ X : ℝ≥0 → Ω → Fin 6 → ℝ,
      SolvesVecItoSDE hW (pairEthnos u₀ u₀) (coupledEthnosItoDrift q) (coupledEthnosItoDiff q) X ∧
      (∀ (t : ℝ≥0) (ω : Ω) (i : Fin 6), 0 < X t ω i) ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ X t ω i)) ∧
      (∀ ω, X 0 ω = pairEthnos u₀ u₀) ∧
      (∀ (t : ℝ≥0) (ω : Ω), t ∈ Icc 0 q.T₁.toNNReal → ethnosTwo (X t ω) = u₀) ∧
      (∀ Y : ℝ≥0 → Ω → Fin 6 → ℝ,
        SolvesVecItoSDE hW (pairEthnos u₀ u₀)
          (coupledEthnosItoDrift q) (coupledEthnosItoDiff q) Y →
        Y ≡ᵐ[P] X) := by
  have hW_cont' : ∀ ω, Continuous (fun t j ↦ W j t ω) := fun ω ↦ continuous_pi fun j ↦ hcW j ω
  have hW_adap' : ∀ (t : ℝ≥0) (j : Fin 6), Measurable[ℱ t] (fun ω ↦ W j t ω) :=
    fun t j ↦ (hW.coord_isFilteredPreBrownianReal j).adapted t
  have hpos := coupledEthnosExp_pos_and_adapted hq hu₀ hW_cont' hW_adap'
  exact ⟨coupledEthnosExp q u₀ (fun t ω j ↦ W j t ω),
    coupledEthnosExp_solvesVecItoSDE hW hcW hW0 hq hu₀,
    hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1,
    fun _ hY ↦ coupledEthnosExp_unique_solvesVecItoSDE hW hcW hW0 hq hu₀ hY⟩

/-- **Six-variable multiplicative Itô SDE `(12)` (, `Gumilev9.tex`, lines 320–338)
on `MultiWienerSpace (Fin 6)`**: each coordinate `i : Fin 6` of `X := coupledEthnosExp q u₀ W`
is an `IsMultiLocalItoProcess` starting at `pairEthnos u₀ u₀ i` with Itô drift
`coupledEthnosItoDrift q t (X t ω) i` and diffusion `coupledEthnosItoDiff q t (X t ω) i j`. -/
theorem coupledEthnosExp_isMultiLocalItoProcess {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (i : Fin 6) :
    let W : ℝ≥0 → MultiWienerSpace (Fin 6) → Fin 6 → ℝ :=
      fun t ω j ↦ multiWienerCoord j t ω
    let X := coupledEthnosExp q u₀ W
    IsMultiLocalItoProcess (fun t ω ↦ X t ω i)
      (fun _ ↦ pairEthnos u₀ u₀ i)
      (fun t ω ↦ coupledEthnosItoDrift q (t : ℝ) (X t ω) i)
      (fun j t ω ↦ coupledEthnosItoDiff q (t : ℝ) (X t ω) i j) :=
  ((solvesVecItoSDE_multiWiener_iff (measurable_uncurry_coupledEthnosItoDrift q)).mp
    (coupledEthnosExp_solvesVecItoSDE (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 6))
      (fun j ω ↦ continuous_multiWienerCoord j ω) (fun j ω ↦ multiWienerCoord_zero j ω)
      hq hu₀)) i

/-- **Pathwise uniqueness up to indistinguishability on `MultiWienerSpace (Fin 6)` for equation
`(12)` (, `Gumilev9.tex`, lines 320–338)**: any six-dimensional process `Y` solving
the Itô system `(e31)` (without any a priori positivity assumption) is
`multiWienerMeasure (Fin 6)`-indistinguishable from `coupledEthnosExp`. -/
theorem coupledEthnosExp_unique_isMultiLocalItoProcess {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {Y : ℝ≥0 → MultiWienerSpace (Fin 6) → Fin 6 → ℝ}
    (hY : ∀ i : Fin 6, IsMultiLocalItoProcess (fun t ω ↦ Y t ω i)
      (fun _ ↦ pairEthnos u₀ u₀ i)
      (fun t ω ↦ coupledEthnosItoDrift q (t : ℝ) (Y t ω) i)
      (fun j t ω ↦ coupledEthnosItoDiff q (t : ℝ) (Y t ω) i j)) :
    Y ≡ᵐ[multiWienerMeasure (Fin 6)]
      coupledEthnosExp q u₀ (fun t ω j ↦ multiWienerCoord j t ω) :=
  coupledEthnosExp_unique_solvesVecItoSDE
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 6))
    (fun j ω ↦ continuous_multiWienerCoord j ω) (fun j ω ↦ multiWienerCoord_zero j ω) hq hu₀
    ((solvesVecItoSDE_multiWiener_iff (measurable_uncurry_coupledEthnosItoDrift q)).mpr hY)

end GlobalWellPosednessAndIto

end Papers.arxiv_2201_12873

end
end
