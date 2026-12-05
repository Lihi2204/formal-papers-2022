module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Krishna Gopal Benerjee,
   Adrish Banerjee, "On DNA Codes Over the Non-Chain Ring
   $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$", arXiv:2211.13925 (v1),
   https://arxiv.org/abs/2211.13925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2211_13925.ReedMullerDNA

/-!
# Section V & Remark 3: Code Rates, Asymptotic Vanishing, and Positive-Rate DNA Families

This module formalizes Remark 3 (Section IV, line 489) and Section V (,
lines 529–534) of Shibsankar Das, Krishna Gopal Benerjee, and Adrish Banerjee, *"On DNA Codes Over
the Non-Chain Ring $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$"*
(`arXiv:2211.13925v1`).

## Main declarations

* `Papers.arxiv_2211_13925.unit_rmDNACode_rate`,
  `Papers.arxiv_2211_13925.twoGen_rmDNACode_rate`,
  `Papers.arxiv_2211_13925.dnaCodeRate_unit_rmDNACode`,
  `Papers.arxiv_2211_13925.dnaCodeRate_twoGen_rmDNACode`: exact code-rate formulas
  $(m + 1) / 2^m$ and $\frac{m + 1}{3 \cdot 2^m}\log_4 8$ from Section V matched to
  `InformationTheory.Coding.dnaCodeRate (rmDNACode z m)`.
* `Papers.arxiv_2211_13925.tendsto_unit_rmDNACode_rate_zero`,
  `Papers.arxiv_2211_13925.tendsto_twoGen_rmDNACode_rate_zero`,
  `Papers.arxiv_2211_13925.tendsto_dnaCodeRate_unit_rmDNACode_zero`,
  `Papers.arxiv_2211_13925.tendsto_dnaCodeRate_twoGen_rmDNACode_zero`: asymptotic vanishing of the
  Reed-Muller type DNA code rates as $m \to \infty$ (Remark 3).
* `Papers.arxiv_2211_13925.ringCodeRate`, `Papers.arxiv_2211_13925.dnaCodeRate_vecPsi`,
  `Papers.arxiv_2211_13925.not_tendsto_zero_dnaCodeRate_vecPsi_of`: exact preservation of
  64-ary linear code rate over $R$ into quaternary DNA code rate under $\psi$.
* `Papers.arxiv_2211_13925.evenParityTwoGenMatrix`,
  `Papers.arxiv_2211_13925.evenParityTwoGenDNACode`,
  `Papers.arxiv_2211_13925.evenParityTwoGenDNACode_main`,
  `Papers.arxiv_2211_13925.tendsto_evenParityTwoGenDNACode_rate`,
  `Papers.arxiv_2211_13925.exists_nonvanishing_all_constraints_dnaCode_family`: explicit infinite
  family of even-parity codes over $\langle z \rangle$ ($z \in \{2, 2u, 2u^2\}$) yielding DNA
  codes of length $6(k + 1)$ that satisfy all four constraints (Homopolymer $2$-run-length,
  $\frac{2}{3}$-GC-content, reversible, and reversible-complement) with $d_H = 2$ and
  non-vanishing asymptotic rate $\frac{2k+1}{4(k+1)} \to \frac{1}{2} > 0$ (Remark 3).
-/

public section

namespace Papers.arxiv_2211_13925

open Finset Filter Matrix Submodule Topology InformationTheory.Coding

private theorem logb_four_two : Real.logb 4 2 = 1 / 2 := by
  have h1 : Real.logb 4 ((2 : ℝ) ^ (2 : ℕ)) = 1 := by
    rw [show ((2 : ℝ) ^ (2 : ℕ)) = 4 by norm_num, Real.logb_self_eq_one (by norm_num)]
  rw [Real.logb_pow] at h1
  norm_num at h1
  linarith

private theorem logb_four_eight : Real.logb 4 8 = 3 / 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_four_two]
  norm_num

/-! ### 1. Section V Code-Rate Formulas and Remark 3 Asymptotic Vanishing -/

/-- The code-rate $(m + 1) / 2^m$ of $\psi(\mathcal{R}(1, m))$ for $z \in \mathcal{U}$
(Section V, line 530). -/
noncomputable def unit_rmDNACode_rate (m : ℕ) : ℝ :=
  (m + 1 : ℝ) / (2 : ℝ) ^ m

/-- The code-rate $\frac{m + 1}{3 \cdot 2^m} \log_4 8 = \frac{m + 1}{2^{m+1}}$ of
$\psi(\mathcal{R}(1, m))$ for $z \in \{2, 2u, 2u^2\}$ (Section V, line 532). -/
noncomputable def twoGen_rmDNACode_rate (m : ℕ) : ℝ :=
  ((m + 1 : ℝ) / (3 * (2 : ℝ) ^ m)) * (3 / 2 : ℝ)

/-- Exact code-rate formula for $\psi(\mathcal{R}(1, m))$ with $z \in \mathcal{U}$
(Section V, line 530): `dnaCodeRate (rmDNACode z m) = (m + 1) / 2^m`. -/
theorem dnaCodeRate_unit_rmDNACode {z : RingR} (hz : z ∈ RingR.unitFinset) (m : ℕ) :
    dnaCodeRate (rmDNACode z m) = unit_rmDNACode_rate m := by
  rw [dnaCodeRate_eq_of_card_eq ((card_rmDNACode z m).trans (card_unit_rmCode hz m))]
  have h64 : ((64 ^ (m + 1) : ℕ) : ℝ) = (4 : ℝ) ^ (3 * (m + 1)) := by
    push_cast
    rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul, mul_comm]
  rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  push_cast
  rw [unit_rmDNACode_rate]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Exact code-rate formula for $\psi(\mathcal{R}(1, m))$ with $z \in \{2, 2u, 2u^2\}$
(Section V, line 532): `dnaCodeRate (rmDNACode z m) = ((m + 1) / (3 * 2^m)) * logb 4 8`. -/
theorem dnaCodeRate_twoGen_rmDNACode {z : RingR} (hz : z ∈ twoGenSet) (m : ℕ) :
    dnaCodeRate (rmDNACode z m) = ((m + 1 : ℝ) / (3 * (2 : ℝ) ^ m)) * Real.logb 4 8 ∧
    dnaCodeRate (rmDNACode z m) = twoGen_rmDNACode_rate m := by
  rw [dnaCodeRate_eq_of_card_eq ((card_rmDNACode z m).trans (card_twoGen_rmCode hz m))]
  have h8 : ((8 ^ (m + 1) : ℕ) : ℝ) = (8 : ℝ) ^ (m + 1) := by push_cast; rfl
  rw [h8, Real.logb_pow]
  push_cast
  have hfirst :
      ((m : ℝ) + 1) * Real.logb 4 8 / (3 * (2 : ℝ) ^ m) =
        ((m + 1 : ℝ) / (3 * (2 : ℝ) ^ m)) * Real.logb 4 8 := by
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst, logb_four_eight, twoGen_rmDNACode_rate]

/-- **Remark 3 (Unit case)** (Section IV, line 489; Section V, line 530): the code-rate
$(m + 1) / 2^m$ of the Reed-Muller type DNA code $\psi(\mathcal{R}(1, m))$ for $z \in \mathcal{U}$
tends to $0$ as $m \to \infty$. -/
theorem tendsto_unit_rmDNACode_rate_zero :
    Tendsto unit_rmDNACode_rate atTop (nhds 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m) atTop (nhds 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h2 : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m + ((2 : ℝ)⁻¹) ^ m)
      atTop (nhds (0 + 0)) := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun m ↦ ?_
  dsimp [unit_rmDNACode_rate]
  rw [inv_pow, add_div, one_div]

/-- **Remark 3 (Zero-divisor case)** (Section IV, line 489; Section V, line 532): the code-rate
$\frac{m + 1}{3 \cdot 2^m} \log_4 8$ of the Reed-Muller type DNA code $\psi(\mathcal{R}(1, m))$ for
$z \in \{2, 2u, 2u^2\}$ tends to $0$ as $m \to \infty$. -/
theorem tendsto_twoGen_rmDNACode_rate_zero :
    Tendsto twoGen_rmDNACode_rate atTop (nhds 0) := by
  have h := tendsto_unit_rmDNACode_rate_zero.mul_const (1 / 2 : ℝ)
  rw [zero_mul] at h
  refine h.congr fun m ↦ ?_
  dsimp [unit_rmDNACode_rate, twoGen_rmDNACode_rate]
  ring

/-- Direct vanishing limit of `dnaCodeRate (rmDNACode z m)` as $m \to \infty$ for
$z \in \mathcal{U}$ (Remark 3, line 489). -/
theorem tendsto_dnaCodeRate_unit_rmDNACode_zero {z : RingR} (hz : z ∈ RingR.unitFinset) :
    Tendsto (fun m : ℕ ↦ dnaCodeRate (rmDNACode z m)) atTop (nhds 0) :=
  tendsto_unit_rmDNACode_rate_zero.congr fun m ↦ (dnaCodeRate_unit_rmDNACode hz m).symm

/-- Direct vanishing limit of `dnaCodeRate (rmDNACode z m)` as $m \to \infty$ for
$z \in \{2, 2u, 2u^2\}$ (Remark 3, line 489). -/
theorem tendsto_dnaCodeRate_twoGen_rmDNACode_zero {z : RingR} (hz : z ∈ twoGenSet) :
    Tendsto (fun m : ℕ ↦ dnaCodeRate (rmDNACode z m)) atTop (nhds 0) :=
  tendsto_twoGen_rmDNACode_rate_zero.congr fun m ↦ (dnaCodeRate_twoGen_rmDNACode hz m).2.symm

/-! ### 2. Remark 3: Code-Rate Preservation Under $\psi$ -/

/-- The 64-ary code rate $\frac{1}{n} \log_{64} |C|$ of a code $C \subseteq R^n$ over the
64-element ring $R$ (taking value `0` when $n = 0$ or $C = \emptyset$). -/
noncomputable def ringCodeRate {n : ℕ} (C : Set (Fin n → RingR)) : ℝ :=
  Real.logb 64 (Nat.card C : ℝ) / (n : ℝ)

theorem ringCodeRate_def {n : ℕ} (C : Set (Fin n → RingR)) :
    ringCodeRate C = Real.logb 64 (Nat.card C : ℝ) / (n : ℝ) := by
  rfl

private theorem logb_sixtyFour_eq (x : ℝ) :
    Real.logb 64 x = Real.logb 4 x / 3 := by
  rw [Real.logb, Real.logb, show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
  have h4 : Real.log 4 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp

/-- **Remark 3 (Rate transfer principle)** (Section IV, lines 489–491): for any code
$C \subseteq R^n$, the quaternary DNA code rate of $\psi(C)$ equals the 64-ary code rate of $C$:
$\mathrm{dnaCodeRate}(\psi(C)) = \mathrm{ringCodeRate}(C)$. -/
theorem dnaCodeRate_vecPsi {n : ℕ} (C : Set (Fin n → RingR)) :
    dnaCodeRate (vecPsi '' C) = ringCodeRate C := by
  have hinj : Function.Injective (@vecPsi n) := fun x y h ↦
    (vecPsiEquiv n).injective (by simpa [vecPsiEquiv_apply] using h)
  have hcard : Nat.card (vecPsi '' C) = Nat.card C :=
    (Nat.card_congr (Equiv.Set.image vecPsi C hinj).symm).trans rfl
  rw [dnaCodeRate_eq_of_card_eq hcard, ringCodeRate_def, logb_sixtyFour_eq]
  push_cast
  ring

/-- Consequently, a sequence of DNA codes $\psi(C_k)$ has limit rate $L$ (in particular, does not
vanish as $k \to \infty$) if and only if the underlying $R$-codes $C_k$ have limit rate $L$
(Remark 3, lines 489–491). -/
theorem tendsto_dnaCodeRate_vecPsi_iff {n : ℕ → ℕ} {C : ∀ k, Set (Fin (n k) → RingR)} {L : ℝ} :
    Tendsto (fun k ↦ dnaCodeRate (vecPsi '' C k)) atTop (nhds L) ↔
      Tendsto (fun k ↦ ringCodeRate (C k)) atTop (nhds L) := by
  simp only [dnaCodeRate_vecPsi]

/-- If the $R$-code rate of a family $C_k \subseteq R^{n_k}$ does not tend to $0$, then the
quaternary DNA code rate of $\psi(C_k)$ does not tend to $0$ (Remark 3, lines 489–491). -/
theorem not_tendsto_zero_dnaCodeRate_vecPsi_of {n : ℕ → ℕ} {C : ∀ k, Set (Fin (n k) → RingR)}
    (h : ¬ Tendsto (fun k ↦ ringCodeRate (C k)) atTop (nhds 0)) :
    ¬ Tendsto (fun k ↦ dnaCodeRate (vecPsi '' C k)) atTop (nhds 0) := by
  simpa [tendsto_dnaCodeRate_vecPsi_iff] using h

/-! ### 3. Remark 3: Explicit Positive-Rate All-Constraints DNA Code Family -/

/-- Generator matrix of size $(2k + 1) \times (2k + 2)$ for an even-parity single-parity-check
linear code over $\langle z \rangle$ ($z \in \{2, 2u, 2u^2\}$), constructed so that every
codeword satisfies $\sum_j c_j = 0$, giving a positive-rate DNA code family satisfying all four
constraints (Remark 3, lines 490–491). -/
def evenParityTwoGenMatrix (z : RingR) (k : ℕ) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 2)) RingR :=
  fun i j ↦ if j.1 = i.1 ∨ j.1 = 2 * k + 1 then z else 0

/-- The length-$3(2k + 2)$ DNA code $\psi(\langle G_{\mathrm{even}}(z, k) \rangle)$ over
$\langle z \rangle$ ($z \in \{2, 2u, 2u^2\}$). -/
def evenParityTwoGenDNACode (z : RingR) (k : ℕ) : Set (DNAWord (3 * (2 * k + 2))) :=
  vecPsi '' (rowCode (evenParityTwoGenMatrix z k) : Set (Fin (2 * k + 2) → RingR))

private theorem two_mul_eq_zero_of_mem_idealTwoFinset {x : RingR} (hx : x ∈ idealTwoFinset) :
    x + x = 0 := by
  rcases x with ⟨a, b, c⟩
  revert a b c hx
  decide

private theorem two_mul_eq_zero_of_mem_span_twoGen {z : RingR} (hz : z ∈ twoGenSet)
    {x : RingR} (hx : x ∈ Ideal.span ({z} : Set RingR)) :
    x + x = 0 :=
  two_mul_eq_zero_of_mem_idealTwoFinset ((mem_span_iff_mem_idealTwoFinset hz x).1 hx)

private theorem evenParityTwoGenMatrix_entry_mem_span (z : RingR) (k : ℕ)
    (i : Fin (2 * k + 1)) (j : Fin (2 * k + 2)) :
    evenParityTwoGenMatrix z k i j ∈ Ideal.span ({z} : Set RingR) := by
  dsimp [evenParityTwoGenMatrix]
  split_ifs
  · exact Ideal.subset_span (Set.mem_singleton z)
  · exact Ideal.zero_mem _

private theorem sum_smul_evenParityTwoGenMatrix_lt (z : RingR) (k : ℕ)
    (a : Fin (2 * k + 1) → RingR) {j : Fin (2 * k + 2)} (hj : j.1 < 2 * k + 1) :
    (∑ i : Fin (2 * k + 1), a i • evenParityTwoGenMatrix z k i) j =
      a ⟨j.1, hj⟩ * z := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evenParityTwoGenMatrix]
  rw [Finset.sum_eq_single ⟨j.1, hj⟩]
  · simp
  · intro i _ hi
    have hij : j.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
    have hjlast : j.1 ≠ 2 * k + 1 := by omega
    simp [hij, hjlast]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

private theorem sum_smul_evenParityTwoGenMatrix_last (z : RingR) (k : ℕ)
    (a : Fin (2 * k + 1) → RingR) :
    (∑ i : Fin (2 * k + 1), a i • evenParityTwoGenMatrix z k i) ⟨2 * k + 1, by omega⟩ =
      ∑ i : Fin (2 * k + 1), a i * z := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evenParityTwoGenMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem twoAllVec_mem_rowCode_evenParityTwoGen {z : RingR} (hz : z ∈ twoGenSet) (k : ℕ) :
    twoAllVec (2 * k + 2) ∈ rowCode (evenParityTwoGenMatrix z k) := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (twoAll_mem_span_of_mem_twoGenSet hz)
  rw [mem_rowCode_iff]
  refine ⟨fun _ ↦ r, ?_⟩
  funext j
  rw [twoAllVec_apply]
  by_cases hj : j.1 < 2 * k + 1
  · rw [sum_smul_evenParityTwoGenMatrix_lt z k _ hj, hr]
  · have hj2 := j.2
    have hjeq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hjeq, sum_smul_evenParityTwoGenMatrix_last]
    simp only [hr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    clear hj2 hjeq hj j z hz r hr
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : ((2 * (k + 1) + 1 : ℕ) : RingR) = ((2 * k + 1 : ℕ) : RingR) + 2 := by
        push_cast
        ring
      rw [hsucc, add_mul, ih]
      have h2 : (2 : RingR) * RingR.twoAll = 0 := by decide
      rw [h2, add_zero]

private theorem dnaRevPullback_mem_rowCode_evenParityTwoGen {z : RingR} (hz : z ∈ twoGenSet)
    (k : ℕ) (i : Fin (2 * k + 1)) :
    (vecPsiEquiv (2 * k + 2)).symm
      (dnaRev (vecPsi (evenParityTwoGenMatrix z k i))) ∈
      rowCode (evenParityTwoGenMatrix z k) := by
  obtain ⟨c, hc⟩ := RingR.exists_mul_eq_rev z
  rw [vecPsiEquiv_symm_dnaRev_eq_dnaRevPullback]
  have hi2 := i.2
  by_cases hi0 : i.1 = 0
  · have hpull : dnaRevPullback (evenParityTwoGenMatrix z k i) =
        c • evenParityTwoGenMatrix z k 0 := by
      funext j
      have hj2 := j.2
      have hrev_val : j.rev.1 = 2 * k + 1 - j.1 := by
        dsimp [Fin.rev]
        omega
      by_cases hj : j.1 = 0 ∨ j.1 = 2 * k + 1
      · have hLHS : 2 * k + 1 - j.1 = 0 ∨ 2 * k + 1 - j.1 = 2 * k + 1 := by omega
        have hRHS : j.1 = (0 : Fin (2 * k + 1)).1 ∨ j.1 = 2 * k + 1 := by simpa using hj
        simp only [dnaRevPullback_def, Pi.smul_apply, smul_eq_mul, evenParityTwoGenMatrix,
          hrev_val, hi0, hLHS, hRHS, ↓reduceIte, hc]
      · have hLHS : ¬(2 * k + 1 - j.1 = 0 ∨ 2 * k + 1 - j.1 = 2 * k + 1) := by omega
        have hRHS : ¬(j.1 = (0 : Fin (2 * k + 1)).1 ∨ j.1 = 2 * k + 1) := by simpa using hj
        simp only [dnaRevPullback_def, Pi.smul_apply, smul_eq_mul, evenParityTwoGenMatrix,
          hrev_val, hi0, hLHS, hRHS, ↓reduceIte, RingR.rev_zero, mul_zero]
    rw [hpull]
    exact (rowCode _).smul_mem c (row_mem_rowCode _ _)
  · let i' : Fin (2 * k + 1) := ⟨2 * k + 1 - i.1, by omega⟩
    have hi'_val : i'.1 = 2 * k + 1 - i.1 := rfl
    have hpull : dnaRevPullback (evenParityTwoGenMatrix z k i) =
        c • evenParityTwoGenMatrix z k 0 + c • evenParityTwoGenMatrix z k i' := by
      funext j
      have hj2 := j.2
      have hrev_val : j.rev.1 = 2 * k + 1 - j.1 := by
        dsimp [Fin.rev]
        omega
      by_cases hj0 : j.1 = 0
      · have hLHS : 2 * k + 1 - j.1 = i.1 ∨ 2 * k + 1 - j.1 = 2 * k + 1 := by right; omega
        have hR0 : j.1 = (0 : Fin (2 * k + 1)).1 ∨ j.1 = 2 * k + 1 := by left; simpa using hj0
        have hRi' : ¬(j.1 = i'.1 ∨ j.1 = 2 * k + 1) := by rw [hi'_val]; omega
        simp only [dnaRevPullback_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          evenParityTwoGenMatrix, hrev_val, hLHS, hR0, hRi', ↓reduceIte, hc, mul_zero, add_zero]
      · by_cases hjlast : j.1 = 2 * k + 1
        · have hLHS : ¬(2 * k + 1 - j.1 = i.1 ∨ 2 * k + 1 - j.1 = 2 * k + 1) := by omega
          have hR0 : j.1 = (0 : Fin (2 * k + 1)).1 ∨ j.1 = 2 * k + 1 := by right; exact hjlast
          have hRi' : j.1 = i'.1 ∨ j.1 = 2 * k + 1 := by right; exact hjlast
          simp only [dnaRevPullback_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            evenParityTwoGenMatrix, hrev_val, hLHS, hR0, hRi', ↓reduceIte, RingR.rev_zero, hc]
          exact (two_mul_eq_zero_of_mem_span_twoGen hz (RingR.rev_mem_span_singleton z)).symm
        · by_cases hj_i' : j.1 = 2 * k + 1 - i.1
          · have hLHS : 2 * k + 1 - j.1 = i.1 ∨ 2 * k + 1 - j.1 = 2 * k + 1 := by left; omega
            have hR0 : ¬(j.1 = (0 : Fin (2 * k + 1)).1 ∨ j.1 = 2 * k + 1) := by
              simp [hj0, hjlast]
            have hRi' : j.1 = i'.1 ∨ j.1 = 2 * k + 1 := by left; rw [hi'_val]; exact hj_i'
            simp only [dnaRevPullback_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              evenParityTwoGenMatrix, hrev_val, hLHS, hR0, hRi', ↓reduceIte, hc, mul_zero,
              zero_add]
          · have hLHS : ¬(2 * k + 1 - j.1 = i.1 ∨ 2 * k + 1 - j.1 = 2 * k + 1) := by omega
            have hR0 : ¬(j.1 = (0 : Fin (2 * k + 1)).1 ∨ j.1 = 2 * k + 1) := by
              simp [hj0, hjlast]
            have hRi' : ¬(j.1 = i'.1 ∨ j.1 = 2 * k + 1) := by rw [hi'_val]; omega
            simp only [dnaRevPullback_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              evenParityTwoGenMatrix, hrev_val, hLHS, hR0, hRi', ↓reduceIte, RingR.rev_zero,
              mul_zero, add_zero]
    rw [hpull]
    exact (rowCode _).add_mem ((rowCode _).smul_mem c (row_mem_rowCode _ _))
      ((rowCode _).smul_mem c (row_mem_rowCode _ _))

private noncomputable def evenParityTwoGenEval (z : RingR) (k : ℕ)
    (x : Fin (2 * k + 1) → Ideal.span ({z} : Set RingR)) :
    rowCode (evenParityTwoGenMatrix z k) := by
  let y : Fin (2 * k + 2) → RingR :=
    fun j ↦ if hj : j.1 < 2 * k + 1 then (x ⟨j.1, hj⟩ : RingR) else ∑ i, (x i : RingR)
  have hy_mem : y ∈ rowCode (evenParityTwoGenMatrix z k) := by
    rw [mem_rowCode_iff]
    have hchoice : ∀ i : Fin (2 * k + 1), ∃ a : RingR, a * z = (x i : RingR) := fun i ↦
      Ideal.mem_span_singleton'.1 (x i).2
    choose a ha using hchoice
    refine ⟨a, ?_⟩
    funext j
    by_cases hj : j.1 < 2 * k + 1
    · rw [sum_smul_evenParityTwoGenMatrix_lt z k a hj, ha]
      simp only [y, hj, ↓reduceDIte]
    · have hj2 := j.2
      have hjeq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq, sum_smul_evenParityTwoGenMatrix_last]
      dsimp [y]
      rw [dite_eq_right (fun hlt ↦ False.elim (by omega))]
      exact Finset.sum_congr rfl fun i _ ↦ ha i
  exact ⟨y, hy_mem⟩

private noncomputable def evenParityTwoGenEquiv (z : RingR) (k : ℕ) :
    (Fin (2 * k + 1) → Ideal.span ({z} : Set RingR)) ≃
      rowCode (evenParityTwoGenMatrix z k) where
  toFun := evenParityTwoGenEval z k
  invFun y := fun i ↦
    ⟨(y : Fin (2 * k + 2) → RingR) ⟨i.1, by omega⟩,
      mem_ideal_of_mem_rowCode (evenParityTwoGenMatrix_entry_mem_span z k) y.2 _⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    dsimp [evenParityTwoGenEval]
    simp only [i.2, ↓reduceIte]
  right_inv y := by
    apply Subtype.ext
    funext j
    have hy := y.2
    rw [mem_rowCode_iff] at hy
    rcases hy with ⟨a, ha⟩
    by_cases hj : j.1 < 2 * k + 1
    · dsimp [evenParityTwoGenEval]
      simp only [hj, ↓reduceIte]
    · have hj2 := j.2
      have hjeq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]
      dsimp [evenParityTwoGenEval]
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [← ha, sum_smul_evenParityTwoGenMatrix_last]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : i.1 < 2 * k + 1 := i.2
      rw [sum_smul_evenParityTwoGenMatrix_lt z k a hi_lt]

private theorem card_rowCode_evenParityTwoGen {z : RingR} (hz : z ∈ twoGenSet) (k : ℕ) :
    Nat.card (rowCode (evenParityTwoGenMatrix z k)) = 8 ^ (2 * k + 1) := by
  rw [← Nat.card_congr (evenParityTwoGenEquiv z k), Nat.card_pi]
  simp [card_span_of_mem_twoGenSet hz]

private theorem sum_eq_zero_of_mem_rowCode_evenParityTwoGen {z : RingR} (hz : z ∈ twoGenSet)
    (k : ℕ) {c : Fin (2 * k + 2) → RingR}
    (hc : c ∈ rowCode (evenParityTwoGenMatrix z k)) :
    ∑ j : Fin (2 * k + 2), c j = 0 := by
  rw [mem_rowCode_iff] at hc
  rcases hc with ⟨a, rfl⟩
  rw [Fin.sum_univ_castSucc]
  have hcast :
      (∑ i : Fin (2 * k + 1), (∑ r : Fin (2 * k + 1),
        a r • evenParityTwoGenMatrix z k r) i.castSucc) =
        ∑ r : Fin (2 * k + 1), a r * z := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_smul_evenParityTwoGenMatrix_lt z k a i.2
  have hlast :
      (∑ r : Fin (2 * k + 1),
        a r • evenParityTwoGenMatrix z k r) (Fin.last (2 * k + 1)) =
        ∑ r : Fin (2 * k + 1), a r * z :=
    sum_smul_evenParityTwoGenMatrix_last z k a
  rw [hcast, hlast]
  refine two_mul_eq_zero_of_mem_span_twoGen hz ?_
  exact Submodule.sum_mem _ fun r _ ↦ Ideal.mem_span_singleton'.2 ⟨a r, rfl⟩

private theorem minGauDist_rowCode_evenParityTwoGen {z : RingR} (hz : z ∈ twoGenSet) (k : ℕ) :
    minGauDist (rowCode (evenParityTwoGenMatrix z k) : Set (Fin (2 * k + 2) → RingR)) = 2 := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
    ((mem_span_iff_mem_idealTwoFinset hz ⟨0, 2, 0⟩).2 (by decide))
  let c : Fin (2 * k + 2) → RingR := r • evenParityTwoGenMatrix z k 0
  have hc_mem : c ∈ rowCode (evenParityTwoGenMatrix z k) :=
    (rowCode _).smul_mem r (row_mem_rowCode _ _)
  have hc_eval : ∀ j : Fin (2 * k + 2),
      c j = if j.1 = 0 ∨ j.1 = 2 * k + 1 then (⟨0, 2, 0⟩ : RingR) else 0 := by
    intro j
    simp [c, evenParityTwoGenMatrix, mul_ite, hr]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 := congrFun hc0 ⟨0, by omega⟩
    rw [hc_eval] at h0
    have h2u : (⟨0, 2, 0⟩ : RingR) ≠ 0 := by decide
    exact h2u (by simpa using h0)
  have hc_dist : vecGauDist 0 c = 2 := by
    rw [vecGauDist_def]
    simp only [Pi.zero_apply]
    have hsum :
        ∑ j : Fin (2 * k + 2), gauDist 0 (c j) =
          gauDist 0 (c ⟨0, by omega⟩) + gauDist 0 (c ⟨2 * k + 1, by omega⟩) := by
      have hsub :
          Finset.univ.filter (fun j : Fin (2 * k + 2) ↦ j.1 = 0 ∨ j.1 = 2 * k + 1) =
            {⟨0, by omega⟩, ⟨2 * k + 1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * k + 2)))
        (fun j ↦ j.1 = 0 ∨ j.1 = 2 * k + 1)]
      have hzero :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 2) ↦ ¬ (j.1 = 0 ∨ j.1 = 2 * k + 1)),
            gauDist 0 (c j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot := (Finset.mem_filter.1 hj).2
        rw [hc_eval j, ite_eq_right hnot, gauDist_self]
      rw [hzero, add_zero, hsub, Finset.sum_pair]
      intro hpair
      have hval := congrArg Fin.val hpair
      dsimp at hval
      omega
    rw [hsum, hc_eval ⟨0, by omega⟩, hc_eval ⟨2 * k + 1, by omega⟩]
    simp only [true_or, or_true, ↓reduceIte]
    have hd : gauDist 0 (⟨0, 2, 0⟩ : RingR) = 1 := by decide
    rw [hd]
  rw [minGauDist_def]
  apply le_antisymm
  · exact Nat.sInf_le ⟨0, (rowCode _).zero_mem, c, hc_mem, hc_ne.symm, hc_dist⟩
  · refine le_csInf ⟨2, 0, (rowCode _).zero_mem, c, hc_mem, hc_ne.symm, hc_dist⟩ ?_
    rintro d ⟨x, hx, y, hy, hxy, rfl⟩
    let w : Fin (2 * k + 2) → RingR := -x + y
    have hw_mem : w ∈ rowCode (evenParityTwoGenMatrix z k) :=
      (rowCode _).add_mem ((rowCode _).neg_mem hx) hy
    have hw_ne : w ≠ 0 := by
      dsimp [w]
      rw [← sub_eq_neg_add]
      exact sub_ne_zero.2 hxy.symm
    have hnorm_pos : 0 < hammingNorm w := hammingNorm_pos_iff.2 hw_ne
    have hnorm_ne1 : hammingNorm w ≠ 1 := by
      intro h1
      rw [hammingNorm, Finset.card_eq_one] at h1
      rcases h1 with ⟨j₀, hj₀⟩
      have hsum : ∑ j : Fin (2 * k + 2), w j = w j₀ := by
        refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        by_contra hwj
        have hmem : j ∈ Finset.univ.filter fun j : Fin (2 * k + 2) ↦ w j ≠ 0 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hwj⟩
        rw [hj₀, Finset.mem_singleton] at hmem
        exact hj hmem
      have hj₀_ne : w j₀ ≠ 0 := by
        have hmem : j₀ ∈ ({j₀} : Finset (Fin (2 * k + 2))) := Finset.mem_singleton_self _
        rw [← hj₀] at hmem
        exact (Finset.mem_filter.1 hmem).2
      rw [sum_eq_zero_of_mem_rowCode_evenParityTwoGen hz k hw_mem] at hsum
      exact hj₀_ne hsum.symm
    have htwo : 2 ≤ hammingNorm w := by omega
    rw [← hammingDist_eq_hammingNorm] at htwo
    exact htwo.trans (hammingDist_le_vecGauDist x y)

/-- **Remark 3 (Main constructive positive-rate theorem)** (Section IV, lines 490–491):
for every $z \in \{2, 2u, 2u^2\}$ and every $k \in \mathbb{N}$, `evenParityTwoGenDNACode z k` is a
DNA code of length $3(2k + 2) = 6(k + 1)$, size $8^{2k+1}$, and minimum Hamming distance $2$
that satisfies all four combinatorial constraints (Homopolymer $2$-run-length,
$\frac{2}{3}$-GC-content, reversible, and reversible-complement), with code rate
$(2k + 1) / (2(2k + 2)) \ge 1 / 4$. -/
theorem evenParityTwoGenDNACode_main {z : RingR} (hz : z ∈ twoGenSet) (k : ℕ) :
    Fintype.card (Fin (3 * (2 * k + 2))) = 6 * k + 6 ∧
    Nat.card (evenParityTwoGenDNACode z k) = 8 ^ (2 * k + 1) ∧
    Set.hammingMinDist (evenParityTwoGenDNACode z k) = 2 ∧
    SatisfiesHomopolymerConstraint (evenParityTwoGenDNACode z k) 2 ∧
    SatisfiesGCContentConstraint (evenParityTwoGenDNACode z k) (2 * (2 * k + 2)) ∧
    SatisfiesReversibleConstraint (evenParityTwoGenDNACode z k) ∧
    SatisfiesRevComplConstraint (evenParityTwoGenDNACode z k) ∧
    dnaCodeRate (evenParityTwoGenDNACode z k) = (2 * k + 1 : ℝ) / (2 * (2 * k + 2)) ∧
    1 / 4 ≤ dnaCodeRate (evenParityTwoGenDNACode z k) := by
  have hG := evenParityTwoGenMatrix_entry_mem_span z k
  have htwo := twoAllVec_mem_rowCode_evenParityTwoGen hz k
  have hrows := dnaRevPullback_mem_rowCode_evenParityTwoGen hz k
  obtain ⟨hcard_eq, hdist_eq, _, _⟩ :=
    linearCode_to_dnaCode (evenParityTwoGenMatrix z k) htwo hrows
  obtain ⟨⟨hrev, hrc⟩, hgc, hhomo⟩ :=
    dnaCode_over_ideal_two_properties hz (evenParityTwoGenMatrix z k) hG htwo hrows
  have hcard : Nat.card (evenParityTwoGenDNACode z k) = 8 ^ (2 * k + 1) :=
    hcard_eq.trans (card_rowCode_evenParityTwoGen hz k)
  have hdist : Set.hammingMinDist (evenParityTwoGenDNACode z k) = 2 :=
    hdist_eq.trans (minGauDist_rowCode_evenParityTwoGen hz k)
  have hrate :
      dnaCodeRate (evenParityTwoGenDNACode z k) = (2 * k + 1 : ℝ) / (2 * (2 * k + 2)) := by
    rw [dnaCodeRate_eq_of_card_eq hcard]
    have h8 : ((8 ^ (2 * k + 1) : ℕ) : ℝ) = (8 : ℝ) ^ (2 * k + 1) := by push_cast; rfl
    rw [h8, Real.logb_pow, logb_four_eight]
    push_cast
    have hden : (2 : ℝ) * k + 2 ≠ 0 := by positivity
    field_simp
  have hge : (1 : ℝ) / 4 ≤ dnaCodeRate (evenParityTwoGenDNACode z k) := by
    rw [hrate, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine ⟨by rw [Fintype.card_fin]; omega, hcard, hdist, hhomo, hgc, hrev, hrc, hrate, hge⟩

/-- As $k \to \infty$, the code rate of `evenParityTwoGenDNACode z k` converges to
$1 / 2 > 0$ (Remark 3, lines 490–491). -/
theorem tendsto_evenParityTwoGenDNACode_rate {z : RingR} (hz : z ∈ twoGenSet) :
    Tendsto (fun k : ℕ ↦ dnaCodeRate (evenParityTwoGenDNACode z k)) atTop (nhds (1 / 2)) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlin :
      Tendsto (fun k : ℕ ↦ (2 + 1 / (k : ℝ)) / (4 + 4 * (1 / (k : ℝ))))
        atTop (nhds ((2 + 0) / (4 + 4 * 0))) :=
    (tendsto_const_nhds.add h1).div
      (tendsto_const_nhds.add ((tendsto_const_nhds (x := (4 : ℝ))).mul h1)) (by norm_num)
  have hlim : (2 + 0 : ℝ) / (4 + 4 * 0) = 1 / 2 := by norm_num
  rw [hlim] at hlin
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [(evenParityTwoGenDNACode_main hz k).2.2.2.2.2.2.2.1]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp
  ring

/-- The code rate of `evenParityTwoGenDNACode z k` does not vanish as $k \to \infty$
(Remark 3, lines 490–491). -/
theorem not_tendsto_zero_evenParityTwoGenDNACode_rate {z : RingR} (hz : z ∈ twoGenSet) :
    ¬ Tendsto (fun k : ℕ ↦ dnaCodeRate (evenParityTwoGenDNACode z k)) atTop (nhds 0) := by
  intro h0
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_evenParityTwoGenDNACode_rate hz) h0
  norm_num at heq

/-- **Remark 3 (Existential summary)**: there exists a family of DNA codes of growing lengths
$n_k \to \infty$ satisfying all four constraints simultaneously whose code rates do not vanish as
$n_k \to \infty$ (converging to $1 / 2 > 0$). -/
theorem exists_nonvanishing_all_constraints_dnaCode_family :
    ∃ (n : ℕ → ℕ) (C : ∀ k, Set (DNAWord (n k))),
      Tendsto n atTop atTop ∧
      (∀ k,
        Set.hammingMinDist (C k) = 2 ∧
        SatisfiesHomopolymerConstraint (C k) 2 ∧
        SatisfiesGCContentConstraint (C k) (2 * (n k / 3)) ∧
        SatisfiesReversibleConstraint (C k) ∧
        SatisfiesRevComplConstraint (C k) ∧
        1 / 4 ≤ dnaCodeRate (C k)) ∧
      Tendsto (fun k ↦ dnaCodeRate (C k)) atTop (nhds (1 / 2)) ∧
      ¬ Tendsto (fun k ↦ dnaCodeRate (C k)) atTop (nhds 0) := by
  have hz : (⟨2, 0, 0⟩ : RingR) ∈ twoGenSet := by decide
  refine ⟨fun k ↦ 3 * (2 * k + 2), fun k ↦ evenParityTwoGenDNACode ⟨2, 0, 0⟩ k, ?_, ?_,
    tendsto_evenParityTwoGenDNACode_rate hz, not_tendsto_zero_evenParityTwoGenDNACode_rate hz⟩
  · refine tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  · intro k
    obtain ⟨_, _, hdist, hhomo, hgc, hrev, hrc, _, hge⟩ := evenParityTwoGenDNACode_main hz k
    have hdiv : 3 * (2 * k + 2) / 3 = 2 * k + 2 := by omega
    rw [hdiv]
    exact ⟨hdist, hhomo, hgc, hrev, hrc, hge⟩

end Papers.arxiv_2211_13925
