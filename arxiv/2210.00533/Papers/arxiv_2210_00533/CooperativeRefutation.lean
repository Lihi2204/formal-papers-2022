module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00533.Defs
import PaperLib.InformationTheory.ChannelCapacity.Converse
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Counterexample Refuting Theorems 1, 5, and 6 (Cooperative Cascade Coding)

This module constructs an explicit binary-erasure counterexample (`erasurePU`, `erasureCost`,
`R₁ = R₂ = 1 / 2`) that refutes Theorems 1, 5, and 6 of Rony Bou Rouphael and Maël Le Treust,
"Strategic Communication via Cascade Multiple-Description Network" (`arXiv:2210.00533v1`):

1. **Single-letter lower bound (`≥ 5 / 9`)**: For `U = Fin 2`, `V = Fin 3`, uniform binary
   source `erasurePU`, shared erasure cost `erasureCost`, and rates `R₁ = R₂ = 1 / 2`, all three
   single-letter programs `Γ_e^c(1/2, 1/2)`, `Γ_e^s(1/2, 1/2)`, and `Γ_e^d(1/2, 1/2)` are bounded
   below by `5 / 9`.
2. **Blocklength upper bound (`≤ (n - n / 2) / n`)**: For every `n ≥ 1`, forwarding the first
   `n / 2` source bits verbatim and outputting erasure symbol `2` on the remaining `n - n / 2`
   coordinates achieves `Γ_e^n(1/2, 1/2) ≤ (n - n / 2) / n` (so `Γ_e^2(1/2, 1/2) ≤ 1 / 2` and
   `Γ_e^n(1/2, 1/2) ≤ 11 / 20 < 5 / 9` for all `n ≥ 10`).
3. **Public refutations**: Formal disproofs under standard Lean axioms (`propext`,
   `Classical.choice`, `Quot.sound`) of both the `sInf` and `Filter.Tendsto` claims in
   Theorem 1 (`cmdn`, `main.tex:539-548`), Theorem 5 (`main.tex:901-905`), and Theorem 6
   (`main.tex:928-932`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

/-! ## Binary-Erasure Counterexample -/

/-- Uniform binary source distribution `P_U = Unif(Fin 2)`. -/
@[expose] noncomputable def erasurePU : PMF (Fin 2) :=
  PMF.uniformFintype (Fin 2)

/-- Shared erasure cost function `c(u, v)` on `Fin 2 × Fin 3`:
`c(0, 0) = 0`, `c(0, 1) = 10`, `c(0, 2) = 1`, `c(1, 0) = 10`, `c(1, 1) = 0`, `c(1, 2) = 1`. -/
@[expose] def erasureCost (u : Fin 2) (v : Fin 3) : ℝ :=
  if v = 2 then 1 else if u = v.val then 0 else 10

/-- Real-valued probability mass `1 / 2` of the uniform binary source `erasurePU`. -/
@[simp]
lemma erasurePU_toReal (u : Fin 2) : (erasurePU u).toReal = 1 / 2 := by
  simp [erasurePU, PMF.uniformFintype_apply]

/-- Nonzeroness of the uniform binary source `erasurePU` at every input. -/
lemma erasurePU_ne_zero (u : Fin 2) : erasurePU u ≠ 0 := by
  simp [erasurePU, PMF.uniformFintype_apply]

private lemma sum_pmf_toReal {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  have hne : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ⊤ := fun x _ ↦ PMF.apply_ne_top p x
  have hsum : ∑ x : X, p x = 1 := by
    have ht : ∑' x : X, p x = 1 := PMF.tsum_coe p
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

private lemma fin2_pmf_zero_toReal (p : PMF (Fin 2)) : (p 0).toReal = 1 - (p 1).toReal := by
  have h := sum_pmf_toReal p
  rw [Fin.sum_univ_two] at h
  linarith

private lemma fin2_pmf_one_le_one (p : PMF (Fin 2)) : (p 1).toReal ≤ 1 := by
  linarith [fin2_pmf_zero_toReal p, show (0 : ℝ) ≤ (p 0).toReal from ENNReal.toReal_nonneg]

private lemma channelMutualInfo_pure_const {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (y₀ : Y) :
    channelMutualInfo p (fun _ : X ↦ PMF.pure y₀) = 0 := by
  classical
  rw [channelMutualInfo_def]
  have hout : channelOutputPMF p (fun _ : X ↦ PMF.pure y₀) = PMF.pure y₀ := by
    ext y
    rw [channelOutputPMF_apply_fintype]
    by_cases hy : y = y₀
    · subst hy
      simp only [PMF.pure_apply_self, mul_one]
      have hsum := p.tsum_coe
      rwa [tsum_fintype] at hsum
    · simp [PMF.pure_apply, hy]
  rw [hout, pmfShannonEntropyReal_pure,
    Finset.sum_eq_zero (fun _ _ ↦ by simp), sub_zero, zero_div]

/-! ## Part 1: Single-Letter Lower Bound (`≥ 5 / 9`) -/

private lemma channelMutualInfo_erasurePU_eq (Q_W2 : DiscreteChannel (Fin 2) (Fin 2)) :
    let a := (Q_W2 0 1).toReal
    let b := (Q_W2 1 1).toReal
    channelMutualInfo erasurePU Q_W2 =
      (Real.binEntropy ((a + b) / 2) - (Real.binEntropy a + Real.binEntropy b) / 2) /
        Real.log 2 := by
  dsimp only
  rw [channelMutualInfo_def, Fin.sum_univ_two]
  simp only [erasurePU_toReal]
  have ha0 := fin2_pmf_zero_toReal (Q_W2 0)
  have hb0 := fin2_pmf_zero_toReal (Q_W2 1)
  have hW0 : pmfShannonEntropyReal (Q_W2 0) = Real.binEntropy (Q_W2 0 1).toReal := by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, ha0,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  have hW1 : pmfShannonEntropyReal (Q_W2 1) = Real.binEntropy (Q_W2 1 1).toReal := by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, hb0,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  have hout1 : (channelOutputPMF erasurePU Q_W2 1).toReal =
      ((Q_W2 0 1).toReal + (Q_W2 1 1).toReal) / 2 := by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
    simp only [erasurePU_toReal]
    ring
  have hout0 : (channelOutputPMF erasurePU Q_W2 0).toReal =
      1 - ((Q_W2 0 1).toReal + (Q_W2 1 1).toReal) / 2 := by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
    simp only [erasurePU_toReal, ha0, hb0]
    ring
  have hout : pmfShannonEntropyReal (channelOutputPMF erasurePU Q_W2) =
      Real.binEntropy (((Q_W2 0 1).toReal + (Q_W2 1 1).toReal) / 2) := by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, hout0, hout1,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  rw [hout, hW0, hW1]
  ring_nf

private lemma binEntropy_ten_inv_add_lt :
    Real.binEntropy (1 / 10 : ℝ) + Real.log 2 / 2 < Real.binEntropy (4 / 9 : ℝ) := by
  have h10_eq : Real.binEntropy (1 / 10 : ℝ) =
      Real.log 2 + Real.log 5 - (9 / 5) * Real.log 3 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (1 / 10 : ℝ) = 9 / 10 by norm_num]
    dsimp only [Real.negMulLog]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_one, zero_sub,
      show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by positivity) (by positivity),
      show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have h49_eq : Real.binEntropy (4 / 9 : ℝ) =
      2 * Real.log 3 - (8 / 9) * Real.log 2 - (5 / 9) * Real.log 5 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (4 / 9 : ℝ) = 5 / 9 by norm_num]
    dsimp only [Real.negMulLog]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow,
      show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hpow : (2 : ℝ) ^ 215 * (5 : ℝ) ^ 140 < (3 : ℝ) ^ 171 * (3 : ℝ) ^ 171 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 215 * (5 : ℝ) ^ 140) <
      Real.log ((3 : ℝ) ^ 171 * (3 : ℝ) ^ 171) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [h10_eq, h49_eq]
  linarith

private lemma tail_entropy_contradiction {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : 9 * (1 - b) < 1 - a ∨ 9 * (1 - a) < 1 - b)
    (h1 : 9 * b < a ∨ 9 * a < b) :
    Real.log 2 / 2 < Real.binEntropy ((a + b) / 2) -
      (Real.binEntropy a + Real.binEntropy b) / 2 := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb0 hb1 ha0 ha1 h0.symm h1.symm (le_of_not_ge hab)
    rw [add_comm a b, add_comm (Real.binEntropy a) (Real.binEntropy b)]
    exact h
  have h1_lt : 9 * a < b := h1.elim (fun h ↦ by linarith) id
  have h0_lt : 9 * (1 - b) < 1 - a := h0.elim id (fun h ↦ by linarith)
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
    (by simp [ha0, ha1] : a ∈ Set.Icc (0 : ℝ) 1)
    (by simp [show 0 ≤ 1 - b by linarith, show 1 - b ≤ 1 by linarith] :
      1 - b ∈ Set.Icc (0 : ℝ) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.binEntropy_one_sub] at hconc
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (1 - b) = (a + (1 - b)) / 2 by ring] at hconc
  have hbin_avg : Real.binEntropy ((a + (1 - b)) / 2) < Real.binEntropy (1 / 10 : ℝ) :=
    Real.binEntropy_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      (by linarith)
  have hbin_mid : Real.binEntropy (4 / 9 : ℝ) ≤ Real.binEntropy ((a + b) / 2) := by
    by_cases hm : (a + b) / 2 ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by simpa using hm⟩ (by linarith)
    · rw [← Real.binEntropy_one_sub ((a + b) / 2)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by simp; linarith⟩ (by linarith)
  linarith [binEntropy_ten_inv_add_lt]

private lemma channelMutualInfo_tail_gt_half (Q_W2 : DiscreteChannel (Fin 2) (Fin 2))
    (h0 : 9 * (1 - (Q_W2 1 1).toReal) < 1 - (Q_W2 0 1).toReal ∨
      9 * (1 - (Q_W2 0 1).toReal) < 1 - (Q_W2 1 1).toReal)
    (h1 : 9 * (Q_W2 1 1).toReal < (Q_W2 0 1).toReal ∨
      9 * (Q_W2 0 1).toReal < (Q_W2 1 1).toReal) :
    1 / 2 < channelMutualInfo erasurePU Q_W2 := by
  have hmi := channelMutualInfo_erasurePU_eq Q_W2
  dsimp only at hmi
  rw [hmi, lt_div_iff₀ (Real.log_pos one_lt_two)]
  have hlt := tail_entropy_contradiction ENNReal.toReal_nonneg (fin2_pmf_one_le_one (Q_W2 0))
    ENNReal.toReal_nonneg (fin2_pmf_one_le_one (Q_W2 1)) h0 h1
  linarith

private lemma twoStepExpectedCost_erasure_ge (Q_W2 : DiscreteChannel (Fin 2) (Fin 2))
    (Q_V : DiscreteChannel (Fin 2) (Fin 3)) :
    let a := (Q_W2 0 1).toReal
    let b := (Q_W2 1 1).toReal
    min (5 * (1 - b)) (min (5 * (1 - a)) (((1 - a) + (1 - b)) / 2)) +
      min (5 * b) (min (5 * a) ((a + b) / 2)) ≤
      twoStepExpectedCost erasurePU erasureCost Q_W2 Q_V := by
  dsimp only
  rw [twoStepExpectedCost_def, Finset.sum_comm, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [erasurePU_toReal]
  have ha0 := fin2_pmf_zero_toReal (Q_W2 0)
  have hb0 := fin2_pmf_zero_toReal (Q_W2 1)
  have hterm : ∀ w₂ : Fin 2,
      min (5 * (Q_W2 1 w₂).toReal)
        (min (5 * (Q_W2 0 w₂).toReal) (((Q_W2 0 w₂).toReal + (Q_W2 1 w₂).toReal) / 2)) ≤
      ∑ v : Fin 3, (1 / 2 : ℝ) * (Q_W2 0 w₂).toReal * (Q_V w₂ v).toReal * erasureCost 0 v +
      ∑ v : Fin 3, (1 / 2 : ℝ) * (Q_W2 1 w₂).toReal * (Q_V w₂ v).toReal * erasureCost 1 v := by
    intro w₂
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [erasureCost, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, zero_ne_one,
      Fin.val_one, one_ne_zero]
    have hsumV : (Q_V w₂ 0).toReal + (Q_V w₂ 1).toReal + (Q_V w₂ 2).toReal = 1 := by
      have h := sum_pmf_toReal (Q_V w₂)
      rwa [Fin.sum_univ_three] at h
    have hv0 : 0 ≤ (Q_V w₂ 0).toReal := ENNReal.toReal_nonneg
    have hv1 : 0 ≤ (Q_V w₂ 1).toReal := ENNReal.toReal_nonneg
    have hv2 : 0 ≤ (Q_V w₂ 2).toReal := ENNReal.toReal_nonneg
    set m := min (5 * (Q_W2 1 w₂).toReal)
      (min (5 * (Q_W2 0 w₂).toReal) (((Q_W2 0 w₂).toReal + (Q_W2 1 w₂).toReal) / 2))
    have hm1 : m ≤ 5 * (Q_W2 1 w₂).toReal := min_le_left _ _
    have hm2 : m ≤ 5 * (Q_W2 0 w₂).toReal := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ ((Q_W2 0 w₂).toReal + (Q_W2 1 w₂).toReal) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hcomb : m * ((Q_V w₂ 0).toReal + (Q_V w₂ 1).toReal + (Q_V w₂ 2).toReal) ≤
        (5 * (Q_W2 1 w₂).toReal) * (Q_V w₂ 0).toReal +
        (5 * (Q_W2 0 w₂).toReal) * (Q_V w₂ 1).toReal +
        (((Q_W2 0 w₂).toReal + (Q_W2 1 w₂).toReal) / 2) * (Q_V w₂ 2).toReal := by nlinarith
    rw [hsumV, mul_one] at hcomb
    linarith
  rw [← ha0, ← hb0]
  exact add_le_add (hterm 0) (hterm 1)

private lemma min3_eq_min2 {x y : ℝ} (hx : 0 ≤ x) (h : 9 * x < y) :
    min (5 * y) (min (5 * x) ((x + y) / 2)) = 5 * x := by
  have hinner : min (5 * x) ((x + y) / 2) = 5 * x := min_eq_left (by linarith)
  rw [hinner, min_eq_right (by linarith)]

private lemma min3_eq_min2_symm {x y : ℝ} (hy : 0 ≤ y) (h : 9 * y < x) :
    min (5 * y) (min (5 * x) ((x + y) / 2)) = 5 * y :=
  min_eq_left (le_min (by linarith) (by linarith))

private lemma le_min3_add {c x y z w : ℝ} (hx : c ≤ x + w) (hy : c ≤ y + w) (hz : c ≤ z + w) :
    c ≤ min x (min y z) + w := by
  have h : c - w ≤ min x (min y z) := le_min (by linarith) (le_min (by linarith) (by linarith))
  linarith

private lemma five_ninths_le_min_sum {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hnot : ¬ ((9 * (1 - b) < 1 - a ∨ 9 * (1 - a) < 1 - b) ∧ (9 * b < a ∨ 9 * a < b))) :
    5 / 9 ≤ min (5 * (1 - b)) (min (5 * (1 - a)) (((1 - a) + (1 - b)) / 2)) +
      min (5 * b) (min (5 * a) ((a + b) / 2)) := by
  have hmin_ge : ∀ x y : ℝ, x ≤ 9 * y → y ≤ 9 * x →
      5 / 9 * (x + y) / 2 ≤ min (5 * y) (min (5 * x) ((x + y) / 2)) := fun x y hxy hyx ↦
    le_min (by linarith) (le_min (by linarith) (by linarith))
  by_cases hgood0 : 1 - a ≤ 9 * (1 - b) ∧ 1 - b ≤ 9 * (1 - a)
  · have hbound0 := hmin_ge (1 - a) (1 - b) hgood0.1 hgood0.2
    by_cases hgood1 : a ≤ 9 * b ∧ b ≤ 9 * a
    · linarith [hmin_ge a b hgood1.1 hgood1.2]
    · have htail1 : 9 * b < a ∨ 9 * a < b := by
        push Not at hgood1
        exact if hlt : 9 * b < a then Or.inl hlt else Or.inr (hgood1 (not_lt.mp hlt))
      rcases htail1 with hba | hab
      · rw [min3_eq_min2_symm hb0 hba]
        exact le_min3_add (by linarith) (by linarith [hgood0.2]) (by linarith [hgood0.2])
      · rw [min3_eq_min2 ha0 hab]
        exact le_min3_add (by linarith [hgood0.1]) (by linarith) (by linarith [hgood0.1])
  · have htail0 : 9 * (1 - b) < 1 - a ∨ 9 * (1 - a) < 1 - b := by
      push Not at hgood0
      exact if hlt : 9 * (1 - b) < 1 - a then Or.inl hlt else Or.inr (hgood0 (not_lt.mp hlt))
    have hgood1 : a ≤ 9 * b ∧ b ≤ 9 * a := by
      by_contra hbad1
      push Not at hbad1
      exact hnot ⟨htail0, if hlt : 9 * b < a then Or.inl hlt else Or.inr (hbad1 (not_lt.mp hlt))⟩
    rcases htail0 with hba | hab
    · rw [min3_eq_min2_symm (by linarith) hba, add_comm]
      exact le_min3_add (by linarith) (by linarith [hgood1.2]) (by linarith [hgood1.2])
    · rw [min3_eq_min2 (by linarith) hab, add_comm]
      exact le_min3_add (by linarith [hgood1.1]) (by linarith) (by linarith [hgood1.1])

private lemma twoStepExpectedCost_ge_five_ninths (Q_W2 : DiscreteChannel (Fin 2) (Fin 2))
    (hmi : channelMutualInfo erasurePU Q_W2 ≤ 1 / 2)
    (Q_V : DiscreteChannel (Fin 2) (Fin 3)) :
    5 / 9 ≤ twoStepExpectedCost erasurePU erasureCost Q_W2 Q_V := by
  have hnot : ¬ ((9 * (1 - (Q_W2 1 1).toReal) < 1 - (Q_W2 0 1).toReal ∨
      9 * (1 - (Q_W2 0 1).toReal) < 1 - (Q_W2 1 1).toReal) ∧
      (9 * (Q_W2 1 1).toReal < (Q_W2 0 1).toReal ∨
      9 * (Q_W2 0 1).toReal < (Q_W2 1 1).toReal)) := by
    rintro ⟨h0, h1⟩
    linarith [channelMutualInfo_tail_gt_half Q_W2 h0 h1]
  exact (five_ninths_le_min_sum ENNReal.toReal_nonneg (fin2_pmf_one_le_one (Q_W2 0))
    ENNReal.toReal_nonneg (fin2_pmf_one_le_one (Q_W2 1)) hnot).trans
    (twoStepExpectedCost_erasure_ge Q_W2 Q_V)

private lemma exists_cooperativeDecoderBR {W₂ : Type*} [Fintype W₂]
    (Q_W2 : DiscreteChannel (Fin 2) W₂) :
    (cooperativeDecoderBR erasurePU erasureCost Q_W2).Nonempty := by
  classical
  let score : W₂ → Fin 3 → ℝ := fun w₂ v ↦
    ∑ u : Fin 2, (erasurePU u).toReal * (Q_W2 u w₂).toReal * erasureCost u v
  have hdecomp : ∀ Q_V : DiscreteChannel W₂ (Fin 3),
      twoStepExpectedCost erasurePU erasureCost Q_W2 Q_V =
        ∑ w₂ : W₂, ∑ v : Fin 3, (Q_V w₂ v).toReal * score w₂ v := by
    intro Q_V
    rw [twoStepExpectedCost_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [score, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hmin : ∀ w₂ : W₂, ∃ vstar : Fin 3, ∀ v : Fin 3, score w₂ vstar ≤ score w₂ v := fun w₂ ↦ by
    obtain ⟨vstar, _, hv⟩ := Finset.exists_min_image Finset.univ (score w₂) Finset.univ_nonempty
    exact ⟨vstar, fun v ↦ hv v (Finset.mem_univ v)⟩
  choose vstar hvstar using hmin
  refine ⟨fun w₂ ↦ PMF.pure (vstar w₂), ?_⟩
  rw [mem_cooperativeDecoderBR_iff]
  intro Q_V'
  rw [hdecomp, hdecomp]
  refine Finset.sum_le_sum fun w₂ _ ↦ ?_
  rw [Finset.sum_eq_single (vstar w₂)]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    calc
      score w₂ (vstar w₂) = (∑ v : Fin 3, (Q_V' w₂ v).toReal) * score w₂ (vstar w₂) := by
        rw [sum_pmf_toReal (Q_V' w₂), one_mul]
      _ = ∑ v : Fin 3, (Q_V' w₂ v).toReal * score w₂ (vstar w₂) := Finset.sum_mul ..
      _ ≤ ∑ v : Fin 3, (Q_V' w₂ v).toReal * score w₂ v :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hvstar w₂ v) ENNReal.toReal_nonneg
  · intro v _ hv
    rw [PMF.pure_apply_of_ne _ _ hv, ENNReal.toReal_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twoStepExpectedCost_erasure_le_ten {W₂ : Type*} [Fintype W₂]
    (Q_W2 : DiscreteChannel (Fin 2) W₂) (Q_V' : DiscreteChannel W₂ (Fin 3)) :
    twoStepExpectedCost erasurePU erasureCost Q_W2 Q_V' ≤ 10 := by
  rw [twoStepExpectedCost_def]
  calc
    ∑ u : Fin 2, ∑ w₂ : W₂, ∑ v : Fin 3,
        (erasurePU u).toReal * (Q_W2 u w₂).toReal * (Q_V' w₂ v).toReal * erasureCost u v
      ≤ ∑ u : Fin 2, ∑ w₂ : W₂, ∑ v : Fin 3,
          (erasurePU u).toReal * (Q_W2 u w₂).toReal * (Q_V' w₂ v).toReal * 10 := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w₂ _ ↦
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg)
        fin_cases u <;> fin_cases v <;> simp [erasureCost]
    _ = 10 := by
        have h1 : ∀ u w₂,
            (∑ v : Fin 3, (erasurePU u).toReal * (Q_W2 u w₂).toReal *
              (Q_V' w₂ v).toReal * 10) =
            (erasurePU u).toReal * (Q_W2 u w₂).toReal * 10 := fun u w₂ ↦ by
          have hm : ∀ v : Fin 3,
              (erasurePU u).toReal * (Q_W2 u w₂).toReal * (Q_V' w₂ v).toReal * 10 =
              ((erasurePU u).toReal * (Q_W2 u w₂).toReal * 10) * (Q_V' w₂ v).toReal :=
            fun v ↦ by ring
          simp_rw [hm, ← Finset.mul_sum, sum_pmf_toReal, mul_one]
        have h2 : ∀ u, (∑ w₂ : W₂, (erasurePU u).toReal * (Q_W2 u w₂).toReal * 10) =
            (erasurePU u).toReal * 10 := fun u ↦ by
          have hm : ∀ w₂ : W₂,
              (erasurePU u).toReal * (Q_W2 u w₂).toReal * 10 =
              ((erasurePU u).toReal * 10) * (Q_W2 u w₂).toReal := fun w₂ ↦ by ring
          simp_rw [hm, ← Finset.mul_sum, sum_pmf_toReal, mul_one]
        simp_rw [h1, h2, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Single-letter lower bound for cooperative cascade coding (`Theorem 1`):
`5 / 9 ≤ Γ_e^c(1/2, 1/2)`. -/
theorem five_ninths_le_cooperativeSingleLetterCost :
    5 / 9 ≤ cooperativeSingleLetterCost erasurePU erasureCost erasureCost (1 / 2) (1 / 2) := by
  rw [cooperativeSingleLetterCost_def]
  have hne : ((fun Q_W2 : DiscreteChannel (Fin 2) (Fin 2) ↦
      sSup ((fun Q_V : DiscreteChannel (Fin 2) (Fin 3) ↦
        twoStepExpectedCost erasurePU erasureCost Q_W2 Q_V) ''
          cooperativeDecoderBR erasurePU erasureCost Q_W2)) ''
        cooperativeTargetSet erasurePU (1 / 2) (1 / 2)).Nonempty :=
    ⟨_, ⟨fun _ ↦ PMF.pure 0, by
      rw [mem_cooperativeTargetSet_iff, channelMutualInfo_pure_const]; norm_num, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨Q_W2, hQ_W2, rfl⟩
  rw [mem_cooperativeTargetSet_iff, min_self] at hQ_W2
  obtain ⟨Q_V, hQ_V⟩ := exists_cooperativeDecoderBR Q_W2
  have hbdd : BddAbove ((fun Q_V' : DiscreteChannel (Fin 2) (Fin 3) ↦
      twoStepExpectedCost erasurePU erasureCost Q_W2 Q_V') ''
        cooperativeDecoderBR erasurePU erasureCost Q_W2) :=
    ⟨10, by rintro _ ⟨Q_V', _, rfl⟩; exact twoStepExpectedCost_erasure_le_ten Q_W2 Q_V'⟩
  exact (twoStepExpectedCost_ge_five_ninths Q_W2 hQ_W2 Q_V).trans
    (le_csSup hbdd ⟨Q_V, hQ_V, rfl⟩)

/-! ## Part 2: Data Processing & Local Cooperation Lower Bounds (Theorems 5 and 6) -/

private noncomputable def composeChannel {U W₁ W₂ : Type*}
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂) :
    DiscreteChannel U W₂ :=
  fun u ↦ (Q_W1 u).bind Q_W2

private lemma composeChannel_apply {U W₁ W₂ : Type*} [Fintype W₁]
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂) (u : U) (w₂ : W₂) :
    composeChannel Q_W1 Q_W2 u w₂ = ∑ w₁ : W₁, Q_W1 u w₁ * Q_W2 w₁ w₂ := by
  rw [composeChannel, PMF.bind_apply, tsum_fintype]

private lemma threeStepExpectedCost_eq_twoStep {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) :
    threeStepExpectedCost P_U c Q_W1 Q_W2 Q_V =
      twoStepExpectedCost P_U c (composeChannel Q_W1 Q_W2) Q_V := by
  rw [threeStepExpectedCost_def, twoStepExpectedCost_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcomp : (composeChannel Q_W1 Q_W2 u w₂).toReal =
      ∑ w₁ : W₁, (Q_W1 u w₁).toReal * (Q_W2 w₁ w₂).toReal := by
    rw [composeChannel_apply, ENNReal.toReal_sum (fun w₁ _ ↦
      ENNReal.mul_ne_top ((Q_W1 u).apply_ne_top w₁) ((Q_W2 w₁).apply_ne_top w₂))]
    exact Finset.sum_congr rfl fun w₁ _ ↦ ENNReal.toReal_mul
  rw [hcomp]
  have hmul : ∀ x : W₁,
      (P_U u).toReal * (Q_W1 u x).toReal * (Q_W2 x w₂).toReal * (Q_V w₂ v).toReal * c u v =
      ((Q_W1 u x).toReal * (Q_W2 x w₂).toReal) *
        ((P_U u).toReal * (Q_V w₂ v).toReal * c u v) := fun x ↦ by ring
  simp_rw [hmul, ← Finset.sum_mul]
  ring

private lemma map_pi_eval {Y Z : Type*} [Fintype Y] [Finite Z]
    (K : DiscreteChannel Y Z) (y₀ : Y) :
    (PMF.pi K).map (fun f : Y → Z ↦ f y₀) = K y₀ := by
  classical
  cases nonempty_fintype Z
  ext z₀
  rw [PMF.map_apply, tsum_fintype]
  let e : (Z × ({y : Y // y ≠ y₀} → Z)) ≃ (Y → Z) :=
    { toFun := fun p y ↦ if h : y = y₀ then p.1 else p.2 ⟨y, h⟩
      invFun := fun f ↦ (f y₀, fun y ↦ f y.1)
      left_inv := fun ⟨z, g⟩ ↦ by
        apply Prod.ext
        · simp
        · funext ⟨y, hy⟩; simp [hy]
      right_inv := fun f ↦ by ext y; by_cases h : y = y₀ <;> simp [h] }
  rw [← Fintype.sum_equiv e (fun p ↦ if z₀ = e p y₀ then PMF.pi K (e p) else 0)
    (fun f ↦ if z₀ = f y₀ then PMF.pi K f else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_eq_single z₀]
  · have hterm : ∀ g : {y : Y // y ≠ y₀} → Z,
        (if z₀ = e (z₀, g) y₀ then PMF.pi K (e (z₀, g)) else 0) =
          K y₀ z₀ * PMF.pi (fun y : {y : Y // y ≠ y₀} ↦ K y.1) g := fun g ↦ by
      have he0 : e (z₀, g) y₀ = z₀ := by simp [e]
      rw [he0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PMF.pi_apply, PMF.pi_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y₀), he0]
      congr 1
      refine Finset.prod_bij (fun (y : Y) (hy : y ∈ Finset.univ.erase y₀) ↦
          (⟨y, (Finset.mem_erase.mp hy).1⟩ : {y : Y // y ≠ y₀}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun ⟨y, hy⟩ _ ↦ ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, rfl⟩)
        (fun y hy ↦ by have hne := (Finset.mem_erase.mp hy).1; simp [e, hne])
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum1 := (PMF.pi (fun y : {y : Y // y ≠ y₀} ↦ K y.1)).tsum_coe
    rw [tsum_fintype] at hsum1
    rw [hsum1, mul_one]
  · intro z _ hz
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hez : e (z, g) y₀ = z := by simp [e]
    rw [hez]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hz.symm
  · intro hz; exact absurd (Finset.mem_univ _) hz

private noncomputable def prodBindPMF {A B : Type*} (p : PMF A) (q : PMF B) : PMF (A × B) :=
  p.bind fun a ↦ q.map fun b ↦ (a, b)

private lemma prodBindPMF_apply {A B : Type*} (p : PMF A) (q : PMF B) (a : A) (b : B) :
    prodBindPMF p q (a, b) = p a * q b := by
  classical
  rw [prodBindPMF, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      split_ifs with h
      · exact absurd (Prod.mk.inj h).2.symm hb'
      · rfl
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro b'
    split_ifs with h
    · exact absurd (Prod.mk.inj h).1.symm ha'
    · rfl

private lemma pmfShannonEntropyReal_prodBind {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF A) (q : PMF B) :
    pmfShannonEntropyReal (prodBindPMF p q) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hrow : ∀ a : A, (∑ b : B, Real.negMulLog (prodBindPMF p q (a, b)).toReal) =
      Real.negMulLog (p a).toReal + (p a).toReal * pmfShannonEntropyReal q := fun a ↦ by
    have hterm : ∀ b : B, Real.negMulLog (prodBindPMF p q (a, b)).toReal =
        (q b).toReal * Real.negMulLog (p a).toReal + (p a).toReal * Real.negMulLog (q b).toReal :=
      fun b ↦ by rw [prodBindPMF_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal q, one_mul,
      ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal p, one_mul,
    ← pmfShannonEntropyReal_def]

private lemma channelMutualInfo_compose_le {U W₁ W₂ : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂]
    (P_U : PMF U) (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂) :
    channelMutualInfo P_U (composeChannel Q_W1 Q_W2) ≤ channelMutualInfo P_U Q_W1 := by
  classical
  let P_aux : PMF (W₁ → W₂) := PMF.pi Q_W2
  let W_aug : DiscreteChannel U (W₁ × (W₁ → W₂)) := fun u ↦ prodBindPMF (Q_W1 u) P_aux
  have haug_mi : channelMutualInfo P_U W_aug = channelMutualInfo P_U Q_W1 := by
    rw [channelMutualInfo_def, channelMutualInfo_def]
    have hout : channelOutputPMF P_U W_aug = prodBindPMF (channelOutputPMF P_U Q_W1) P_aux := by
      ext ⟨w₁, f⟩
      rw [channelOutputPMF_apply_fintype, prodBindPMF_apply, channelOutputPMF_apply_fintype,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [prodBindPMF_apply, mul_assoc]
    have hcond : (∑ u : U, (P_U u).toReal * pmfShannonEntropyReal (W_aug u)) =
        (∑ u : U, (P_U u).toReal * pmfShannonEntropyReal (Q_W1 u)) +
          pmfShannonEntropyReal P_aux := by
      have hterm : ∀ u : U, (P_U u).toReal * pmfShannonEntropyReal (W_aug u) =
          (P_U u).toReal * pmfShannonEntropyReal (Q_W1 u) +
            (P_U u).toReal * pmfShannonEntropyReal P_aux := fun u ↦ by
        dsimp only [W_aug]
        rw [pmfShannonEntropyReal_prodBind, mul_add]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal P_U, one_mul]
    rw [hout, pmfShannonEntropyReal_prodBind, hcond]
    ring_nf
  have hmap : (fun u ↦ (W_aug u).map (fun wf : W₁ × (W₁ → W₂) ↦ wf.2 wf.1)) =
      composeChannel Q_W1 Q_W2 := by
    funext u
    dsimp only [W_aug, prodBindPMF, composeChannel]
    rw [PMF.map_bind]
    congr 1
    funext w₁
    rw [PMF.map_comp]
    exact map_pi_eval Q_W2 w₁
  rw [← hmap, ← haug_mi]
  exact channelMutualInfo_map_le P_U W_aug (fun wf : W₁ × (W₁ → W₂) ↦ wf.2 wf.1)

private lemma unconstrainedDecoderBR_compose_iff {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₃ : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) :
    Q_V ∈ unconstrainedDecoderBR P_U c₃ Q_W1 Q_W2 ↔
      Q_V ∈ cooperativeDecoderBR P_U c₃ (composeChannel Q_W1 Q_W2) := by
  simp only [mem_unconstrainedDecoderBR_iff, mem_cooperativeDecoderBR_iff,
    threeStepExpectedCost_eq_twoStep]

private noncomputable def chanOfPair (p : ℝ × ℝ) : DiscreteChannel (Fin 2) (Fin 2) :=
  fun w₁ ↦
    if w₁ = 0 then
      finTwoPMF (max 0 (min 1 p.1)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
    else
      finTwoPMF (max 0 (min 1 p.2)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

private lemma chanOfPair_toReal_of_mem {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (chanOfPair p 0 1).toReal = p.1 ∧ (chanOfPair p 0 0).toReal = 1 - p.1 ∧
    (chanOfPair p 1 1).toReal = p.2 ∧ (chanOfPair p 1 0).toReal = 1 - p.2 := by
  rcases hp with ⟨hp1, hp2⟩
  have h1 : max 0 (min 1 p.1) = p.1 := by rw [min_eq_right hp1.2, max_eq_right hp1.1]
  have h2 : max 0 (min 1 p.2) = p.2 := by rw [min_eq_right hp2.2, max_eq_right hp2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [chanOfPair, h1, ENNReal.toReal_ofReal hp1.1]
  · simp [chanOfPair, h1, ENNReal.toReal_ofReal (show 0 ≤ 1 - p.1 by linarith [hp1.2])]
  · simp [chanOfPair, h2, ENNReal.toReal_ofReal hp2.1]
  · simp [chanOfPair, h2, ENNReal.toReal_ofReal (show 0 ≤ 1 - p.2 by linarith [hp2.2])]

private lemma chanOfPair_self (Q_W2 : DiscreteChannel (Fin 2) (Fin 2)) :
    chanOfPair ((Q_W2 0 1).toReal, (Q_W2 1 1).toReal) = Q_W2 ∧
    ((Q_W2 0 1).toReal, (Q_W2 1 1).toReal) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hmem : ((Q_W2 0 1).toReal, (Q_W2 1 1).toReal) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨ENNReal.toReal_nonneg, fin2_pmf_one_le_one (Q_W2 0)⟩,
      ⟨ENNReal.toReal_nonneg, fin2_pmf_one_le_one (Q_W2 1)⟩⟩
  obtain ⟨h01, h00, h11, h10⟩ := chanOfPair_toReal_of_mem hmem
  have heq : chanOfPair ((Q_W2 0 1).toReal, (Q_W2 1 1).toReal) = Q_W2 := by
    funext w₁
    ext w₂
    fin_cases w₁ <;> fin_cases w₂ <;>
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    · change (chanOfPair _ 0 0).toReal = (Q_W2 0 0).toReal
      rw [h00, fin2_pmf_zero_toReal]
    · exact h01
    · change (chanOfPair _ 1 0).toReal = (Q_W2 1 0).toReal
      rw [h10, fin2_pmf_zero_toReal]
    · exact h11
  exact ⟨heq, hmem⟩

private lemma relayRestrictedBR_nonempty_erasure (Q_W1 : DiscreteChannel (Fin 2) (Fin 2)) :
    (relayRestrictedBR (W₂ := Fin 2) erasurePU erasureCost erasureCost (1 / 2) Q_W1).Nonempty := by
  classical
  let P_W1 := channelOutputPMF erasurePU Q_W1
  let p0 : ℝ := (P_W1 0).toReal
  let p1 : ℝ := (P_W1 1).toReal
  let miFormula : ℝ × ℝ → ℝ := fun p ↦
    ((Real.negMulLog (p0 * (1 - p.1) + p1 * (1 - p.2)) +
      Real.negMulLog (p0 * p.1 + p1 * p.2)) -
      (p0 * (Real.negMulLog (1 - p.1) + Real.negMulLog p.1) +
        p1 * (Real.negMulLog (1 - p.2) + Real.negMulLog p.2))) / Real.log 2
  have hmi_cont : Continuous miFormula := by unfold miFormula; fun_prop
  have hmi_eq : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      miFormula p = channelMutualInfo P_W1 (chanOfPair p) := by
    intro p hp
    obtain ⟨h01, h00, h11, h10⟩ := chanOfPair_toReal_of_mem hp
    rw [channelMutualInfo_def, Fin.sum_univ_two]
    have hW0 : pmfShannonEntropyReal (chanOfPair p 0) =
        Real.negMulLog (1 - p.1) + Real.negMulLog p.1 := by
      rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, h00, h01]
    have hW1 : pmfShannonEntropyReal (chanOfPair p 1) =
        Real.negMulLog (1 - p.2) + Real.negMulLog p.2 := by
      rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, h10, h11]
    have hout0 : (channelOutputPMF P_W1 (chanOfPair p) 0).toReal =
        p0 * (1 - p.1) + p1 * (1 - p.2) := by
      rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two, h00, h10]
    have hout1 : (channelOutputPMF P_W1 (chanOfPair p) 1).toReal =
        p0 * p.1 + p1 * p.2 := by
      rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two, h01, h11]
    have hout : pmfShannonEntropyReal (channelOutputPMF P_W1 (chanOfPair p)) =
        Real.negMulLog (p0 * (1 - p.1) + p1 * (1 - p.2)) +
          Real.negMulLog (p0 * p.1 + p1 * p.2) := by
      rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, hout0, hout1]
    rw [hout, hW0, hW1]
  let scoreFormula : Fin 2 → Fin 3 → ℝ × ℝ → ℝ := fun w₂ v p ↦
    let q0 := if w₂ = 0 then 1 - p.1 else p.1
    let q1 := if w₂ = 0 then 1 - p.2 else p.2
    (1 / 2 : ℝ) * ((Q_W1 0 0).toReal * q0 + (Q_W1 0 1).toReal * q1) * erasureCost 0 v +
    (1 / 2 : ℝ) * ((Q_W1 1 0).toReal * q0 + (Q_W1 1 1).toReal * q1) * erasureCost 1 v
  let costFormula : ℝ × ℝ → ℝ := fun p ↦
    min (scoreFormula 0 0 p) (min (scoreFormula 0 1 p) (scoreFormula 0 2 p)) +
    min (scoreFormula 1 0 p) (min (scoreFormula 1 1 p) (scoreFormula 1 2 p))
  have hcost_cont : Continuous costFormula := by
    dsimp only [costFormula, scoreFormula]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    fun_prop
  have hscore_eq : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ∀ w₂ v,
      scoreFormula w₂ v p =
        ∑ u : Fin 2, (erasurePU u).toReal *
          (composeChannel Q_W1 (chanOfPair p) u w₂).toReal * erasureCost u v := by
    intro p hp w₂ v
    obtain ⟨h01, h00, h11, h10⟩ := chanOfPair_toReal_of_mem hp
    rw [Fin.sum_univ_two]
    simp only [erasurePU_toReal]
    have hcomp : ∀ u : Fin 2, (composeChannel Q_W1 (chanOfPair p) u w₂).toReal =
        (Q_W1 u 0).toReal * (if w₂ = 0 then 1 - p.1 else p.1) +
        (Q_W1 u 1).toReal * (if w₂ = 0 then 1 - p.2 else p.2) := fun u ↦ by
      rw [composeChannel_apply, ENNReal.toReal_sum (fun w₁ _ ↦
        ENNReal.mul_ne_top ((Q_W1 u).apply_ne_top w₁) ((chanOfPair p w₁).apply_ne_top w₂)),
        Fin.sum_univ_two, ENNReal.toReal_mul, ENNReal.toReal_mul]
      fin_cases w₂ <;> simp [h00, h01, h10, h11]
    rw [hcomp 0, hcomp 1]
  have hcost_eq : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ∀ Q_V ∈ cooperativeDecoderBR erasurePU erasureCost (composeChannel Q_W1 (chanOfPair p)),
      twoStepExpectedCost erasurePU erasureCost (composeChannel Q_W1 (chanOfPair p)) Q_V =
        costFormula p := by
    intro p hp Q_V hQ_V
    have hdecomp : ∀ Q_V' : DiscreteChannel (Fin 2) (Fin 3),
        twoStepExpectedCost erasurePU erasureCost (composeChannel Q_W1 (chanOfPair p)) Q_V' =
          ∑ w₂ : Fin 2, ∑ v : Fin 3, (Q_V' w₂ v).toReal * scoreFormula w₂ v p := by
      intro Q_V'
      rw [twoStepExpectedCost_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hscore_eq p hp w₂ v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hle_cost : costFormula p ≤
        twoStepExpectedCost erasurePU erasureCost (composeChannel Q_W1 (chanOfPair p)) Q_V := by
      rw [hdecomp, Fin.sum_univ_two]
      have hw : ∀ w₂ : Fin 2,
          min (scoreFormula w₂ 0 p) (min (scoreFormula w₂ 1 p) (scoreFormula w₂ 2 p)) ≤
            ∑ v : Fin 3, (Q_V w₂ v).toReal * scoreFormula w₂ v p := fun w₂ ↦ by
        rw [Fin.sum_univ_three]
        have hsumV : (Q_V w₂ 0).toReal + (Q_V w₂ 1).toReal + (Q_V w₂ 2).toReal = 1 := by
          have h := sum_pmf_toReal (Q_V w₂); rwa [Fin.sum_univ_three] at h
        have hv0 : 0 ≤ (Q_V w₂ 0).toReal := ENNReal.toReal_nonneg
        have hv1 : 0 ≤ (Q_V w₂ 1).toReal := ENNReal.toReal_nonneg
        have hv2 : 0 ≤ (Q_V w₂ 2).toReal := ENNReal.toReal_nonneg
        set m := min (scoreFormula w₂ 0 p) (min (scoreFormula w₂ 1 p) (scoreFormula w₂ 2 p))
        have hm0 : m ≤ scoreFormula w₂ 0 p := min_le_left _ _
        have hm1 : m ≤ scoreFormula w₂ 1 p := (min_le_right _ _).trans (min_le_left _ _)
        have hm2 : m ≤ scoreFormula w₂ 2 p := (min_le_right _ _).trans (min_le_right _ _)
        have hcomb : m * ((Q_V w₂ 0).toReal + (Q_V w₂ 1).toReal + (Q_V w₂ 2).toReal) ≤
            (Q_V w₂ 0).toReal * scoreFormula w₂ 0 p +
            (Q_V w₂ 1).toReal * scoreFormula w₂ 1 p +
            (Q_V w₂ 2).toReal * scoreFormula w₂ 2 p := by nlinarith
        rwa [hsumV, mul_one] at hcomb
      exact add_le_add (hw 0) (hw 1)
    have hge_cost : twoStepExpectedCost erasurePU erasureCost
        (composeChannel Q_W1 (chanOfPair p)) Q_V ≤ costFormula p := by
      have hmin : ∀ w₂ : Fin 2, ∃ vstar : Fin 3,
          scoreFormula w₂ vstar p =
            min (scoreFormula w₂ 0 p) (min (scoreFormula w₂ 1 p) (scoreFormula w₂ 2 p)) := by
        intro w₂
        rcases le_total (scoreFormula w₂ 1 p) (scoreFormula w₂ 2 p) with h12 | h21
        · rw [min_eq_left h12]
          rcases le_total (scoreFormula w₂ 0 p) (scoreFormula w₂ 1 p) with h01 | h10
          · exact ⟨0, (min_eq_left h01).symm⟩
          · exact ⟨1, (min_eq_right h10).symm⟩
        · rw [min_eq_right h21]
          rcases le_total (scoreFormula w₂ 0 p) (scoreFormula w₂ 2 p) with h02 | h20
          · exact ⟨0, (min_eq_left h02).symm⟩
          · exact ⟨2, (min_eq_right h20).symm⟩
      choose vstar hvstar using hmin
      let Q_V' : DiscreteChannel (Fin 2) (Fin 3) := fun w₂ ↦ PMF.pure (vstar w₂)
      have hbr := (mem_cooperativeDecoderBR_iff ..).mp hQ_V Q_V'
      have hqv' : twoStepExpectedCost erasurePU erasureCost
          (composeChannel Q_W1 (chanOfPair p)) Q_V' = costFormula p := by
        rw [hdecomp, Fin.sum_univ_two]
        have hw : ∀ w₂ : Fin 2,
            (∑ v : Fin 3, (Q_V' w₂ v).toReal * scoreFormula w₂ v p) =
              min (scoreFormula w₂ 0 p) (min (scoreFormula w₂ 1 p) (scoreFormula w₂ 2 p)) := by
          intro w₂
          rw [Finset.sum_eq_single (vstar w₂)]
          · simp [Q_V', hvstar w₂]
          · intro v _ hv; simp [Q_V', PMF.pure_apply_of_ne _ _ hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hw 0, hw 1]
      linarith
    exact le_antisymm hge_cost hle_cost
  let S : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ { p | miFormula p ≤ 1 / 2 }
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hmi_cont continuous_const)
  have h00_mem : (0, 0) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have h00_mi : miFormula (0, 0) ≤ 1 / 2 := by
    rw [hmi_eq (0, 0) h00_mem]
    have hchan : chanOfPair (0, 0) = fun _ : Fin 2 ↦ PMF.pure 0 := by
      funext w₁; ext w₂; fin_cases w₁ <;> fin_cases w₂ <;> simp [chanOfPair]
    rw [hchan, channelMutualInfo_pure_const]; norm_num
  obtain ⟨pstar, hpstar_S, hpstar_min⟩ :=
    hS_compact.exists_isMinOn ⟨(0, 0), h00_mem, h00_mi⟩ hcost_cont.continuousOn
  obtain ⟨Q_Vstar, hQ_Vstar⟩ := exists_cooperativeDecoderBR (composeChannel Q_W1 (chanOfPair pstar))
  have hQ_Vstar' : Q_Vstar ∈ unconstrainedDecoderBR erasurePU erasureCost Q_W1 (chanOfPair pstar) :=
    (unconstrainedDecoderBR_compose_iff erasurePU erasureCost Q_W1 (chanOfPair pstar) Q_Vstar).mpr
      hQ_Vstar
  have hpstar_mi : channelMutualInfo P_W1 (chanOfPair pstar) ≤ 1 / 2 := by
    rw [← hmi_eq pstar hpstar_S.1]; exact hpstar_S.2
  refine ⟨(chanOfPair pstar, Q_Vstar),
    (mem_relayRestrictedBR_iff ..).mpr ⟨hpstar_mi, hQ_Vstar', fun q hq1 hq2 ↦ ?_⟩⟩
  rw [threeStepExpectedCost_eq_twoStep, threeStepExpectedCost_eq_twoStep]
  obtain ⟨hq_eq, hq_mem⟩ := chanOfPair_self q.1
  have hq_mi : miFormula ((q.1 0 1).toReal, (q.1 1 1).toReal) ≤ 1 / 2 := by
    rw [hmi_eq _ hq_mem, hq_eq]; exact hq1
  have hq2' : q.2 ∈ cooperativeDecoderBR erasurePU erasureCost
      (composeChannel Q_W1 (chanOfPair ((q.1 0 1).toReal, (q.1 1 1).toReal))) := by
    rw [hq_eq]
    exact (unconstrainedDecoderBR_compose_iff erasurePU erasureCost Q_W1 q.1 q.2).mp hq2
  have hcost_star := hcost_eq pstar hpstar_S.1 Q_Vstar hQ_Vstar
  have hcost_q := hcost_eq ((q.1 0 1).toReal, (q.1 1 1).toReal) hq_mem q.2 hq2'
  rw [hq_eq] at hcost_q
  dsimp only
  rw [hcost_star, hcost_q]
  exact hpstar_min ⟨hq_mem, hq_mi⟩

private lemma five_ninths_le_threeStepExpectedCost_of_mem
    {Q_W1 : DiscreteChannel (Fin 2) (Fin 2)}
    (hQ1 : Q_W1 ∈ encoderRestrictedTargetSet erasurePU (1 / 2))
    (Q_W2 : DiscreteChannel (Fin 2) (Fin 2)) (Q_V : DiscreteChannel (Fin 2) (Fin 3)) :
    5 / 9 ≤ threeStepExpectedCost erasurePU erasureCost Q_W1 Q_W2 Q_V := by
  rw [mem_encoderRestrictedTargetSet_iff] at hQ1
  rw [threeStepExpectedCost_eq_twoStep]
  exact twoStepExpectedCost_ge_five_ninths (composeChannel Q_W1 Q_W2)
    ((channelMutualInfo_compose_le erasurePU Q_W1 Q_W2).trans hQ1) Q_V

/-- Single-letter lower bound for encoder-relay cooperation (`Theorem 5`):
`5 / 9 ≤ Γ_e^s(1/2, 1/2)`. -/
theorem five_ninths_le_encoderCoopSingleLetterCost :
    5 / 9 ≤ encoderCoopSingleLetterCost erasurePU erasureCost erasureCost erasureCost
      (1 / 2) (1 / 2) := by
  rw [encoderCoopSingleLetterCost_def]
  have hne : ((fun Q_W1 : DiscreteChannel (Fin 2) (Fin 2) ↦
      sSup ((fun p : DiscreteChannel (Fin 2) (Fin 2) × DiscreteChannel (Fin 2) (Fin 3) ↦
        threeStepExpectedCost erasurePU erasureCost Q_W1 p.1 p.2) ''
          relayRestrictedBR erasurePU erasureCost erasureCost (1 / 2) Q_W1)) ''
        encoderRestrictedTargetSet erasurePU (1 / 2)).Nonempty :=
    ⟨_, ⟨fun _ ↦ PMF.pure 0, by
      rw [mem_encoderRestrictedTargetSet_iff, channelMutualInfo_pure_const]; norm_num, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨Q_W1, hQ_W1, rfl⟩
  obtain ⟨p, hp⟩ := relayRestrictedBR_nonempty_erasure Q_W1
  have hbdd : BddAbove ((fun p' : DiscreteChannel (Fin 2) (Fin 2) ×
      DiscreteChannel (Fin 2) (Fin 3) ↦
      threeStepExpectedCost erasurePU erasureCost Q_W1 p'.1 p'.2) ''
        relayRestrictedBR erasurePU erasureCost erasureCost (1 / 2) Q_W1) := by
    refine ⟨10, ?_⟩
    rintro _ ⟨p', _, rfl⟩
    dsimp only
    rw [threeStepExpectedCost_eq_twoStep]
    exact twoStepExpectedCost_erasure_le_ten (composeChannel Q_W1 p'.1) p'.2
  exact (five_ninths_le_threeStepExpectedCost_of_mem hQ_W1 p.1 p.2).trans
    (le_csSup hbdd ⟨p, hp, rfl⟩)

/-- Single-letter lower bound for relay-decoder cooperation (`Theorem 6`):
`5 / 9 ≤ Γ_e^d(1/2, 1/2)`. -/
theorem five_ninths_le_decoderCoopSingleLetterCost :
    5 / 9 ≤ decoderCoopSingleLetterCost erasurePU erasureCost erasureCost erasureCost
      (1 / 2) (1 / 2) := by
  rw [decoderCoopSingleLetterCost_def, ← encoderCoopSingleLetterCost_def]
  exact five_ninths_le_encoderCoopSingleLetterCost

/-! ## Part 3: Blocklength Upper Bound (`Γ_e^n(1/2, 1/2) ≤ (n - n / 2) / n`) -/

private noncomputable def prefixMsgEquiv (n : ℕ) :
    (Fin (n / 2) → Fin 2) ≃ Fin (msgCard n (1 / 2)) := by
  refine Fintype.equivFinOfCardEq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  change 2 ^ (n / 2) = 2 ^ Nat.floor ((n : ℝ) * (1 / 2))
  congr 1
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : n < 2 * (n / 2 + 1) := by omega
  have h1' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2' : (n : ℝ) < (2 : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h2' ⊢
  constructor <;> linarith

private noncomputable def erasureEncoder (n : ℕ) : EncoderStrategy (Fin 2) n (1 / 2) :=
  fun u ↦ PMF.pure (prefixMsgEquiv n (fun j : Fin (n / 2) ↦ u ⟨j.val, by omega⟩))

private noncomputable def erasureRelay (n : ℕ) : RelayStrategy n (1 / 2) (1 / 2) :=
  fun m₁ ↦ PMF.pure m₁

private noncomputable def erasureDecodeWord (n : ℕ)
    (m₂ : Fin (msgCard n (1 / 2))) (t : Fin n) : Fin 3 :=
  if ht : t.val < n / 2 then
    if (prefixMsgEquiv n).symm m₂ ⟨t.val, ht⟩ = 0 then 0 else 1
  else
    2

private noncomputable def erasureDecoder (n : ℕ) : DecoderStrategy (Fin 3) n (1 / 2) :=
  fun m₂ ↦ PMF.pure (erasureDecodeWord n m₂)

private lemma sum_pi_erasurePU (n : ℕ) :
    (∑ u : Fin n → Fin 2, ∏ t : Fin n, (erasurePU (u t)).toReal) = 1 := by
  have hpi := (PMF.pi (fun _ : Fin n ↦ erasurePU)).tsum_coe
  rw [tsum_fintype] at hpi
  have hreal := congrArg ENNReal.toReal hpi
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun u _ ↦ (PMF.pi _).apply_ne_top u)] at hreal
  have hprod : ∀ u : Fin n → Fin 2,
      (PMF.pi (fun _ : Fin n ↦ erasurePU) u).toReal = ∏ t : Fin n, (erasurePU (u t)).toReal :=
    fun u ↦ by rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [← hprod]
  exact hreal

private lemma card_tail_coords (n : ℕ) :
    (Finset.univ.filter (fun t : Fin n ↦ ¬ t.val < n / 2)).card = n - n / 2 := by
  have hsum : (∑ t : Fin n, if t.val < n / 2 then 1 else 0) +
      (∑ t : Fin n, if ¬ t.val < n / 2 then 1 else 0) = n := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ t : Fin n, (if t.val < n / 2 then 1 else 0) +
        (if ¬ t.val < n / 2 then 1 else 0) = 1 := fun t ↦ by split_ifs <;> rfl
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hhead : (∑ t : Fin n, if t.val < n / 2 then 1 else 0) = n / 2 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have himg : (Finset.univ.filter (fun t : Fin n ↦ t.val < n / 2)) =
        Finset.univ.image (Fin.castLEEmb (Nat.div_le_self n 2)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.castLEEmb_apply]
      exact ⟨fun ht ↦ ⟨⟨t.val, ht⟩, by ext; rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLEEmb _).injective,
      Finset.card_univ, Fintype.card_fin]
  have htail : (∑ t : Fin n, if ¬ t.val < n / 2 then 1 else 0) =
      (Finset.univ.filter (fun t : Fin n ↦ ¬ t.val < n / 2)).card := by
    rw [← Finset.sum_filter]; simp
  omega

private lemma sum_tail_coords (n : ℕ) :
    (∑ t : Fin n, if t.val < n / 2 then (0 : ℝ) else 1) = ((n - n / 2 : ℕ) : ℝ) := by
  have h1 : ∀ t : Fin n,
      (if t.val < n / 2 then (0 : ℝ) else 1) = if ¬ t.val < n / 2 then (1 : ℝ) else 0 :=
    fun t ↦ by split_ifs <;> rfl
  simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_tail_coords n]

private lemma erasureWitness_longRunCost (n : ℕ) :
    longRunCost n erasurePU erasureCost (erasureEncoder n) (erasureRelay n) (erasureDecoder n) =
      ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) := by
  rw [longRunCost_def]
  have hu : ∀ u : Fin n → Fin 2,
      (∑ v : Fin n → Fin 3,
        (jointSourceActionPMF erasurePU (erasureEncoder n) (erasureRelay n)
          (erasureDecoder n) (u, v)).toReal *
          ((1 / (n : ℝ)) * ∑ t : Fin n, erasureCost (u t) (v t))) =
      (∏ t : Fin n, (erasurePU (u t)).toReal) *
        ((1 / (n : ℝ)) * ((n - n / 2 : ℕ) : ℝ)) := by
    intro u
    let m₀ : Fin (msgCard n (1 / 2)) :=
      prefixMsgEquiv n (fun j : Fin (n / 2) ↦ u ⟨j.val, by omega⟩)
    let v₀ : Fin n → Fin 3 := erasureDecodeWord n m₀
    rw [Finset.sum_eq_single v₀]
    · have hpmf : jointSourceActionPMF erasurePU (erasureEncoder n) (erasureRelay n)
          (erasureDecoder n) (u, v₀) = ∏ t : Fin n, erasurePU (u t) := by
        rw [jointSourceActionPMF_apply, Finset.sum_eq_single m₀]
        · rw [Finset.sum_eq_single m₀]
          · rw [show erasureEncoder n u m₀ = 1 from PMF.pure_apply_self m₀,
              show erasureRelay n m₀ m₀ = 1 from PMF.pure_apply_self m₀,
              show erasureDecoder n m₀ v₀ = 1 from PMF.pure_apply_self v₀,
              mul_one, mul_one, mul_one]
          · intro m₂ _ hm₂
            rw [show erasureRelay n m₀ m₂ = 0 from PMF.pure_apply_of_ne _ _ hm₂, mul_zero, zero_mul]
          · intro hm₂; exact absurd (Finset.mem_univ _) hm₂
        · intro m₁ _ hm₁
          refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
          rw [show erasureEncoder n u m₁ = 0 from PMF.pure_apply_of_ne _ _ hm₁,
            mul_zero, zero_mul, zero_mul]
        · intro hm₁; exact absurd (Finset.mem_univ _) hm₁
      have hcost : (∑ t : Fin n, erasureCost (u t) (v₀ t)) = ((n - n / 2 : ℕ) : ℝ) := by
        have ht : ∀ t : Fin n, erasureCost (u t) (v₀ t) =
            if t.val < n / 2 then (0 : ℝ) else 1 := fun t ↦ by
          dsimp only [v₀, erasureDecodeWord]
          by_cases hlt : t.val < n / 2
          · simp only [hlt, ↓reduceDIte]
            have heq : (prefixMsgEquiv n).symm m₀ ⟨t.val, hlt⟩ = u t := by
              dsimp only [m₀]; rw [Equiv.symm_apply_apply]
            rw [heq]
            generalize hx : u t = x
            fin_cases x <;> simp [erasureCost]
          · simp only [hlt, ↓reduceDIte]
            simp [erasureCost]
        simp_rw [ht]
        exact sum_tail_coords n
      rw [hpmf, ENNReal.toReal_prod, hcost]
    · intro v _ hv
      have hpmf0 : jointSourceActionPMF erasurePU (erasureEncoder n) (erasureRelay n)
          (erasureDecoder n) (u, v) = 0 := by
        rw [jointSourceActionPMF_apply]
        refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
        by_cases hm₁ : m₁ = m₀
        · subst hm₁
          by_cases hm₂ : m₂ = m₀
          · subst hm₂
            rw [show erasureDecoder n m₀ v = 0 from PMF.pure_apply_of_ne _ _ hv, mul_zero]
          · rw [show erasureRelay n m₀ m₂ = 0 from PMF.pure_apply_of_ne _ _ hm₂, mul_zero, zero_mul]
        · rw [show erasureEncoder n u m₁ = 0 from PMF.pure_apply_of_ne _ _ hm₁,
            mul_zero, zero_mul, zero_mul]
      simp [hpmf0]
    · intro hv; exact absurd (Finset.mem_univ _) hv
  simp_rw [hu, ← Finset.sum_mul, sum_pi_erasurePU n, one_mul]
  ring

private def flipBitAt {n : ℕ} (t : Fin n) (u : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun s ↦ if s = t then 1 - u t else u s

private lemma flipBitAt_involutive {n : ℕ} (t : Fin n) :
    Function.Involutive (flipBitAt t) := by
  intro u
  funext s
  dsimp only [flipBitAt]
  by_cases hs : s = t
  · subst hs
    simp only [↓reduceIte]
    generalize hx : u s = x
    fin_cases x <;> rfl
  · simp [hs]

private lemma erasureEncoder_flipBitAt {n : ℕ} {t : Fin n} (ht : ¬ t.val < n / 2)
    (u : Fin n → Fin 2) :
    erasureEncoder n (flipBitAt t u) = erasureEncoder n u := by
  dsimp only [erasureEncoder]
  congr 2
  funext j
  dsimp only [flipBitAt]
  have hne : (⟨j.val, by omega⟩ : Fin n) ≠ t := fun h ↦
    ht (by have := congrArg Fin.val h; dsimp at this; omega)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

private lemma prod_erasurePU_flipBitAt {n : ℕ} (t : Fin n) (u : Fin n → Fin 2) :
    (∏ s : Fin n, erasurePU (flipBitAt t u s)) = ∏ s : Fin n, erasurePU (u s) :=
  Finset.prod_congr rfl fun s _ ↦ by simp [erasurePU, PMF.uniformFintype_apply]

private lemma erasureEncoder_cost_ge (n : ℕ)
    (μ : RelayStrategy n (1 / 2) (1 / 2)) (τ : DecoderStrategy (Fin 3) n (1 / 2)) :
    ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) ≤
      longRunCost n erasurePU erasureCost (erasureEncoder n) μ τ := by
  rw [longRunCost_def]
  have hsum_pmf : ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
      (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal = 1 := by
    rw [← Fintype.sum_prod_type
      (fun x : (Fin n → Fin 2) × (Fin n → Fin 3) ↦
        (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ x).toReal)]
    exact sum_pmf_toReal _
  have hswap : (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
      (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
        ((1 / (n : ℝ)) * ∑ t : Fin n, erasureCost (u t) (v t))) =
      (1 / (n : ℝ)) * ∑ t : Fin n, ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
        (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
          erasureCost (u t) (v t) := by
    have h1 : ∀ u : Fin n → Fin 2,
        (∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
            ((1 / (n : ℝ)) * ∑ t : Fin n, erasureCost (u t) (v t))) =
        (1 / (n : ℝ)) * ∑ t : Fin n, ∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
            erasureCost (u t) (v t) := fun u ↦ by
      calc
        (∑ v : Fin n → Fin 3,
            (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
              ((1 / (n : ℝ)) * ∑ t : Fin n, erasureCost (u t) (v t)))
          = ∑ v : Fin n → Fin 3, ∑ t : Fin n,
              (1 / (n : ℝ)) *
                ((jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                  erasureCost (u t) (v t)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ t : Fin n, ∑ v : Fin n → Fin 3,
              (1 / (n : ℝ)) *
                ((jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                  erasureCost (u t) (v t)) := Finset.sum_comm
        _ = (1 / (n : ℝ)) * ∑ t : Fin n, ∑ v : Fin n → Fin 3,
              (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                erasureCost (u t) (v t) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum ..).symm
    calc
      (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
            ((1 / (n : ℝ)) * ∑ t : Fin n, erasureCost (u t) (v t)))
        = ∑ u : Fin n → Fin 2, (1 / (n : ℝ)) * ∑ t : Fin n, ∑ v : Fin n → Fin 3,
            (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
              erasureCost (u t) (v t) := Finset.sum_congr rfl fun u _ ↦ h1 u
      _ = (1 / (n : ℝ)) * ∑ u : Fin n → Fin 2, ∑ t : Fin n, ∑ v : Fin n → Fin 3,
            (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
              erasureCost (u t) (v t) := (Finset.mul_sum ..).symm
      _ = (1 / (n : ℝ)) * ∑ t : Fin n, ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
            (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
              erasureCost (u t) (v t) := by rw [Finset.sum_comm]
  rw [hswap]
  have hcoord : ∀ t : Fin n, (if t.val < n / 2 then (0 : ℝ) else 1) ≤
      ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
        (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
          erasureCost (u t) (v t) := by
    intro t
    split_ifs with hlt
    · refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg ENNReal.toReal_nonneg ?_
      generalize hx : u t = x
      generalize hy : v t = y
      fin_cases x <;> fin_cases y <;> simp [erasureCost]
    · let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
        (flipBitAt_involutive t).toPerm (flipBitAt t)
      have hinv : ∀ u v,
          jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (flipBitAt t u, v) =
            jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v) := fun u v ↦ by
        rw [jointSourceActionPMF_apply, jointSourceActionPMF_apply,
          prod_erasurePU_flipBitAt t u, erasureEncoder_flipBitAt hlt u]
      have hreidx : (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
            erasureCost (u t) (v t)) =
          ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
            (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
              erasureCost (1 - u t) (v t) := by
        rw [← Fintype.sum_equiv e (fun u ↦ ∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (e u, v)).toReal *
            erasureCost (e u t) (v t)) _ (fun _ ↦ rfl)]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        change (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (flipBitAt t u, v)).toReal *
          erasureCost (flipBitAt t u t) (v t) = _
        rw [hinv u v]
        simp [flipBitAt]
      have hdouble : 2 * (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
            erasureCost (u t) (v t)) =
          ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
            (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
              (erasureCost (u t) (v t) + erasureCost (1 - u t) (v t)) := by
        calc
          2 * (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
              (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                erasureCost (u t) (v t))
            = (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
                (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                  erasureCost (u t) (v t)) +
              (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
                (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                  erasureCost (1 - u t) (v t)) := by
              conv_lhs => rw [two_mul]
              rw [hreidx]
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ ↦ by ring
      have hge2 : 2 ≤ ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
          (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
            (erasureCost (u t) (v t) + erasureCost (1 - u t) (v t)) := by
        calc
          (2 : ℝ) = (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
              (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal) * 2 := by
            rw [hsum_pmf, one_mul]
          _ = ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
              (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal * 2 := by
            simp_rw [Finset.sum_mul]
          _ ≤ ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
              (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
                (erasureCost (u t) (v t) + erasureCost (1 - u t) (v t)) := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            generalize hx : u t = x
            generalize hy : v t = y
            fin_cases x <;> fin_cases y <;> simp [erasureCost] <;> norm_num
      linarith
  have hsum_t : ((n - n / 2 : ℕ) : ℝ) ≤
      ∑ t : Fin n, ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 3,
        (jointSourceActionPMF erasurePU (erasureEncoder n) μ τ (u, v)).toReal *
          erasureCost (u t) (v t) :=
    (sum_tail_coords n).symm.trans_le (Finset.sum_le_sum fun t _ ↦ hcoord t)
  have hmul := mul_le_mul_of_nonneg_left hsum_t (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  linarith [show ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) = (1 / (n : ℝ)) * ((n - n / 2 : ℕ) : ℝ) by ring]

private lemma longRunCost_erasure_nonneg (n : ℕ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy (Fin 2) n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy (Fin 3) n R₂) :
    0 ≤ longRunCost n erasurePU erasureCost σ μ τ := by
  rw [longRunCost_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ ?_))
  generalize hx : u t = x
  generalize hy : v t = y
  fin_cases x <;> fin_cases y <;> simp [erasureCost]

/-- Blocklength upper bound `Γ_e^n(1/2, 1/2) ≤ (n - n / 2) / n` for all `n`. -/
theorem encoderBlockCost_erasure_le (n : ℕ) :
    encoderBlockCost n erasurePU erasureCost erasureCost erasureCost (1 / 2) (1 / 2) ≤
      ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) := by
  have hbdd : BddBelow (Set.range fun σ : EncoderStrategy (Fin 2) n (1 / 2) ↦
      sSup ((fun p : RelayStrategy n (1 / 2) (1 / 2) × DecoderStrategy (Fin 3) n (1 / 2) ↦
        longRunCost n erasurePU erasureCost σ p.1 p.2) ''
          relayBestResponse n erasurePU erasureCost erasureCost σ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨σ, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro _ ⟨⟨μ, τ⟩, _, rfl⟩
    exact longRunCost_erasure_nonneg n σ μ τ
  rw [encoderBlockCost_def]
  refine (csInf_le hbdd ⟨erasureEncoder n, rfl⟩).trans ?_
  have hdec_br : erasureDecoder n ∈
      decoderBestResponse n erasurePU erasureCost (erasureEncoder n) (erasureRelay n) := by
    rw [mem_decoderBestResponse_iff]
    intro τ'
    rw [erasureWitness_longRunCost n]
    exact erasureEncoder_cost_ge n (erasureRelay n) τ'
  have hw_br : (erasureRelay n, erasureDecoder n) ∈
      relayBestResponse n erasurePU erasureCost erasureCost (erasureEncoder n) := by
    rw [mem_relayBestResponse_iff]
    refine ⟨hdec_br, ?_⟩
    rintro ⟨μ, τ⟩ _
    rw [erasureWitness_longRunCost n]
    exact erasureEncoder_cost_ge n μ τ
  have hne_br : ((fun p : RelayStrategy n (1 / 2) (1 / 2) × DecoderStrategy (Fin 3) n (1 / 2) ↦
      longRunCost n erasurePU erasureCost (erasureEncoder n) p.1 p.2) ''
        relayBestResponse n erasurePU erasureCost erasureCost (erasureEncoder n)).Nonempty :=
    ⟨_, ⟨(erasureRelay n, erasureDecoder n), hw_br, rfl⟩⟩
  refine csSup_le hne_br ?_
  rintro _ ⟨⟨μ, τ⟩, hbr, rfl⟩
  rw [mem_relayBestResponse_iff] at hbr
  have hle_w := hbr.2 (erasureRelay n, erasureDecoder n) hdec_br
  rwa [erasureWitness_longRunCost n] at hle_w

/-- At blocklength `n = 2`, `Γ_e^2(1/2, 1/2) ≤ 1 / 2`. -/
theorem encoderBlockCost_erasure_two_le :
    encoderBlockCost 2 erasurePU erasureCost erasureCost erasureCost (1 / 2) (1 / 2) ≤ 1 / 2 := by
  have h := encoderBlockCost_erasure_le 2
  norm_num at h
  exact h

/-! ## Part 4: Public Refutations of Theorems 1, 5, and 6 -/

private lemma bddBelow_erasure_blockCost_range :
    BddBelow (Set.range fun n : ℕ ↦
      encoderBlockCost (n + 1) erasurePU erasureCost erasureCost erasureCost (1 / 2) (1 / 2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [encoderBlockCost_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨σ, rfl⟩
  refine Real.sSup_nonneg ?_
  rintro _ ⟨⟨μ, τ⟩, _, rfl⟩
  exact longRunCost_erasure_nonneg (n + 1) σ μ τ

private lemma eventually_erasure_blockCost_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      encoderBlockCost (n + 1) erasurePU erasureCost erasureCost erasureCost (1 / 2) (1 / 2) ≤
        11 / 20 := by
  rw [Filter.eventually_atTop]
  refine ⟨9, fun n hn ↦ ?_⟩
  have h1 := encoderBlockCost_erasure_le (n + 1)
  have hreal : (20 : ℝ) * (((n + 1 - (n + 1) / 2 : ℕ) : ℝ)) ≤
      (11 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 20 * (n + 1 - (n + 1) / 2) ≤ 11 * (n + 1) by omega)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (((n + 1 - (n + 1) / 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ 11 / 20 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  exact h1.trans hdiv

/-- Public refutation of Theorem 1 (`cmdn`, `main.tex:539-548`), `sInf` form:
the multi-letter infimum `inf_{n ≥ 1} Γ_e^n(R₁, R₂)` is NOT equal to `Γ_e^c(R₁, R₂)` in general
under `c₁ = c₂ = c₃`. -/
theorem not_theorem1_cooperative_inf :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
          c₁ = c₂ → c₂ = c₃ →
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂) =
            cooperativeSingleLetterCost P_U c₁ c₃ R₁ R₂) := by
  intro h
  have hinst := h (Fin 2) (Fin 3) erasurePU erasurePU_ne_zero
    erasureCost erasureCost erasureCost (1 / 2) (1 / 2) (by norm_num) (by norm_num) rfl rfl
  have hinf_le :=
    (csInf_le bddBelow_erasure_blockCost_range ⟨1, rfl⟩).trans encoderBlockCost_erasure_two_le
  linarith [five_ninths_le_cooperativeSingleLetterCost]

/-- Public refutation of Theorem 1 (`cmdn`, `main.tex:539-548`), `Filter.Tendsto` form:
`Γ_e^n(R₁, R₂)` does NOT converge to `Γ_e^c(R₁, R₂)` as `n → ∞` in general under `c₁ = c₂ = c₃`. -/
theorem not_theorem1_cooperative_tendsto :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
          c₁ = c₂ → c₂ = c₃ →
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂)
            Filter.atTop (nhds (cooperativeSingleLetterCost P_U c₁ c₃ R₁ R₂))) := by
  intro h
  have hinst := h (Fin 2) (Fin 3) erasurePU erasurePU_ne_zero
    erasureCost erasureCost erasureCost (1 / 2) (1 / 2) (by norm_num) (by norm_num) rfl rfl
  have hlim_le := le_of_tendsto hinst eventually_erasure_blockCost_le
  linarith [five_ninths_le_cooperativeSingleLetterCost]

/-- Public refutation of Theorem 5 (`main.tex:901-905`), `sInf` form:
under encoder-relay cooperation `c₁ = c₂`, `inf_{n ≥ 1} Γ_e^n(R₁, R₂)` is NOT equal to
`Γ_e^s(R₁, R₂)` in general. -/
theorem not_theorem5_encoderCoop_inf :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
          c₁ = c₂ →
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂) =
            encoderCoopSingleLetterCost P_U c₁ c₂ c₃ R₁ R₂) := by
  intro h
  have hinst := h (Fin 2) (Fin 3) erasurePU erasurePU_ne_zero
    erasureCost erasureCost erasureCost (1 / 2) (1 / 2) (by norm_num) (by norm_num) rfl
  have hinf_le :=
    (csInf_le bddBelow_erasure_blockCost_range ⟨1, rfl⟩).trans encoderBlockCost_erasure_two_le
  linarith [five_ninths_le_encoderCoopSingleLetterCost]

/-- Public refutation of Theorem 5 (`main.tex:901-905`), `Filter.Tendsto` form:
under encoder-relay cooperation `c₁ = c₂`, `Γ_e^n(R₁, R₂)` does NOT converge to `Γ_e^s(R₁, R₂)`
as `n → ∞` in general. -/
theorem not_theorem5_encoderCoop_tendsto :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
          c₁ = c₂ →
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂)
            Filter.atTop (nhds (encoderCoopSingleLetterCost P_U c₁ c₂ c₃ R₁ R₂))) := by
  intro h
  have hinst := h (Fin 2) (Fin 3) erasurePU erasurePU_ne_zero
    erasureCost erasureCost erasureCost (1 / 2) (1 / 2) (by norm_num) (by norm_num) rfl
  have hlim_le := le_of_tendsto hinst eventually_erasure_blockCost_le
  linarith [five_ninths_le_encoderCoopSingleLetterCost]

/-- Public refutation of Theorem 6 (`main.tex:928-932`), `sInf` form:
under relay-decoder cooperation `c₂ = c₃`, `inf_{n ≥ 1} Γ_e^n(R₁, R₂)` is NOT equal to
`Γ_e^d(R₁, R₂)` in general. -/
theorem not_theorem6_decoderCoop_inf :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
          c₂ = c₃ →
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂) =
            decoderCoopSingleLetterCost P_U c₁ c₂ c₃ R₁ R₂) := by
  intro h
  have hinst := h (Fin 2) (Fin 3) erasurePU erasurePU_ne_zero
    erasureCost erasureCost erasureCost (1 / 2) (1 / 2) (by norm_num) (by norm_num) rfl
  have hinf_le :=
    (csInf_le bddBelow_erasure_blockCost_range ⟨1, rfl⟩).trans encoderBlockCost_erasure_two_le
  linarith [five_ninths_le_decoderCoopSingleLetterCost]

/-- Public refutation of Theorem 6 (`main.tex:928-932`), `Filter.Tendsto` form:
under relay-decoder cooperation `c₂ = c₃`, `Γ_e^n(R₁, R₂)` does NOT converge to `Γ_e^d(R₁, R₂)`
as `n → ∞` in general. -/
theorem not_theorem6_decoderCoop_tendsto :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
          c₂ = c₃ →
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂)
            Filter.atTop (nhds (decoderCoopSingleLetterCost P_U c₁ c₂ c₃ R₁ R₂))) := by
  intro h
  have hinst := h (Fin 2) (Fin 3) erasurePU erasurePU_ne_zero
    erasureCost erasureCost erasureCost (1 / 2) (1 / 2) (by norm_num) (by norm_num) rfl
  have hlim_le := le_of_tendsto hinst eventually_erasure_blockCost_le
  linarith [five_ninths_le_decoderCoopSingleLetterCost]

end Papers.arxiv_2210_00533

end
