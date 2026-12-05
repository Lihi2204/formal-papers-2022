module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.GurmdReduction
public import Papers.arxiv_2207_07158.HypergraphAnalysis
public import Papers.arxiv_2207_07158.Models

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cslib.Probability.PMF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Analytic Communication Lower Bound and Headline Theorem 1.4

This module formalizes Section 4 (`files/04-lb-proof.tex`) and completes the headline random-order
streaming lower bound Theorem 1.4 (`\label{thm:main-lb}`, `main.tex:148–150`) of Saxena, Singer,
Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **Fourier-analytic reduction** (`files/04-lb-proof.tex:12–42`): conditional Bob mask distribution
  `bobCondPMF` (`𝒵_{A, M, D}`), set indicator `setIndicatorC` (`1_A`), and Lemma 4.1
  (`\label{lemma:fourier-reduce}`, `fourier_analytic_reduction`).
- **One-way communication lower bound for `GURMD`**: Theorem 3.3 (`\label{thm:gurmd-comm-lb}`,
  `not_canSolveGURMD_sqrt`), proved for all `q ≥ 1`, `k ∈ ℕ`, and finite-support
  `D_Y ∈ Δ(ℱ × Δ_unif(ℤ_q^k))`.
- **Headline random-order streaming lower bound for `Max-CSP(ℱ)`**: Theorem 1.4, both in the
  promise-decision approximation-resistance form
  `main_random_order_csp_lower_bound` (Definition 1.4) and the multiplicative `(ρ_min(ℱ) + ε)`-value
  approximation form `main_random_order_csp_value_lower_bound` (requiring `ρ_min(ℱ) < 1`; cf.
  `trivial_allTrue_zero_space_counterexample`).
- **Intended-domain joint non-vacuity witnesses**: `maxCut_approxResistant_nonvacuity` (`Max-CUT`
  on `ℤ_2^2`, `ρ_min = 1 / 2`) and `max3Coloring_approxResistant_nonvacuity` (`Max-3Coloring` on
  `ℤ_3^2`, `ρ_min = 2 / 3`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open PaperLib
open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

/-! ### Section 4.1: Fourier-Analytic Reduction -/

section FourierReduction

/-- Conditional Bob mask distribution `𝒵_{A, M, D} ∈ Δ((ℤ_q^k)^m)` in the YES case, sampling
`x* ~ Unif(A)` and `b ~ D_1 × ⋯ × D_m` independently and outputting `z = M x* - b`
(`files/04-lb-proof.tex:14`). -/
def bobCondPMF {q k n m : ℕ} (A : Finset (Fin n → ZMod q)) (hA : A.Nonempty)
    (M : KHypergraph k n m) (Dvec : Fin m → OneWiseUnifPMF q k) :
    PMF (Fin m → Fin k → ZMod q) :=
  (Cslib.Probability.PMF.uniformOfFinset A hA).bind fun xStar ↦
    (pmfPi fun i : Fin m ↦ (Dvec i).1).map fun b i ↦ hypergraphMul M xStar i - b i

/-- Complex-valued indicator function `1_A : ℤ_q^n → ℂ` of a subset `A ⊆ ℤ_q^n`
(`files/04-lb-proof.tex:22`). -/
def setIndicatorC {q n : ℕ} (A : Finset (Fin n → ZMod q)) (x : Fin n → ZMod q) : ℂ := by
  classical
  exact if x ∈ A then 1 else 0

@[simp]
lemma supportCard_setIndicatorC {q n : ℕ} [NeZero q] (A : Finset (Fin n → ZMod q)) :
    QaryFourier.supportCard (setIndicatorC A) = A.card := by
  classical
  rw [QaryFourier.supportCard_eq_card_filter]
  congr 1; ext x; simp [setIndicatorC]

lemma norm_setIndicatorC_le_one {q n : ℕ} (A : Finset (Fin n → ZMod q)) (x : Fin n → ZMod q) :
    ‖setIndicatorC A x‖ ≤ 1 := by
  classical
  unfold setIndicatorC; split_ifs <;> simp

lemma sum_fourierWeight_setIndicatorC {q n : ℕ} [NeZero q] (A : Finset (Fin n → ZMod q)) :
    ∑ ℓ ∈ Finset.range (n + 1), QaryFourier.fourierWeight (setIndicatorC A) ℓ =
      (A.card : ℝ) / (q : ℝ) ^ n := by
  classical
  have hpars := QaryFourier.parseval (setIndicatorC A)
  have hl2 : QaryFourier.l2NormSq (setIndicatorC A) = (A.card : ℝ) := by
    rw [QaryFourier.l2NormSq_eq_sum]
    have hterm : ∀ x : Fin n → ZMod q,
        ‖setIndicatorC A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := fun x ↦ by
      simp only [setIndicatorC]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [hl2] at hpars
  exact (eq_div_iff hqn_ne).mpr (by linarith)

/-- One-dimensional additive character `ω^a = char q 1 (fun _ ↦ a) (fun _ ↦ 1)` on `ZMod q`. -/
private def addChar1 {q : ℕ} (a : ZMod q) : ℂ :=
  QaryFourier.char q 1 (fun _ ↦ a) (fun _ ↦ 1)

private lemma addChar1_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    addChar1 (a + b) = addChar1 a * addChar1 b := by
  simpa [addChar1, Pi.add_def] using
    QaryFourier.char_add_left q 1 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1)

private lemma addChar1_sum {ι : Type*} {q : ℕ} [NeZero q] (s : Finset ι) (g : ι → ZMod q) :
    addChar1 (∑ i ∈ s, g i) = ∏ i ∈ s, addChar1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [addChar1, Finset.sum_empty, Finset.prod_empty]
    exact QaryFourier.char_zero_left q 1 (fun _ ↦ 1)
  | @insert i s hi ih => rw [Finset.sum_insert hi, addChar1_add, ih, Finset.prod_insert hi]

private lemma norm_addChar1 {q : ℕ} (a : ZMod q) : ‖addChar1 a‖ = 1 :=
  QaryFourier.norm_char q 1 _ _

private lemma char_eq_addChar1_dot {q n : ℕ} (s x : Fin n → ZMod q) :
    QaryFourier.char q n s x = addChar1 (∑ i : Fin n, s i * x i) := by
  rw [QaryFourier.char_eq_exp, addChar1, QaryFourier.char_eq_exp]
  simp

/-- Character expectation over a one-wise uniform distribution `D ∈ Δ_unif(ℤ_q^k)` vanishes on
every frequency vector `u ∈ ℤ_q^k` of Hamming weight `1` (`files/04-lb-proof.tex:34`). -/
private lemma oneWiseUniform_char_expect_eq_zero {q k : ℕ} [NeZero q]
    (D : OneWiseUnifPMF q k) {u : Fin k → ZMod q}
    (hu : (Finset.univ.filter fun r : Fin k ↦ u r ≠ 0).card = 1) :
    (∑ b : Fin k → ZMod q, ((D.1 b).toReal : ℂ) *
      QaryFourier.char q k (-u) b) = 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hu
  have hur₀ : (-u r₀) ≠ 0 := neg_ne_zero.mpr <| by
    have : r₀ ∈ Finset.univ.filter (fun r : Fin k ↦ u r ≠ 0) := by simp [hr₀]
    exact (Finset.mem_filter.mp this).2
  have hchar_b : ∀ b : Fin k → ZMod q,
      QaryFourier.char q k (-u) b = QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ b r₀) :=
    fun b ↦ by
      rw [char_eq_addChar1_dot, char_eq_addChar1_dot, Fin.sum_univ_one]
      congr 1
      refine Finset.sum_eq_single r₀ (fun r _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hr0 : u r = 0 := by_contra fun hnz ↦ hne <| Finset.mem_singleton.mp
        (hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnz⟩)
      simp [hr0]
  simp_rw [hchar_b]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k → ZMod q))) (t := Finset.univ)
    (g := fun b : Fin k → ZMod q ↦ b r₀)
    (f := fun b ↦ ((D.1 b).toReal : ℂ) * QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ b r₀))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  have hmarg : ∀ a : ZMod q,
      (∑ b ∈ Finset.univ.filter (fun b : Fin k → ZMod q ↦ b r₀ = a), ((D.1 b).toReal : ℂ)) =
        (q : ℂ)⁻¹ := fun a ↦ by
    have hD := D.2 r₀ a
    rw [PMF.map_apply, tsum_fintype] at hD
    have hreal := congrArg ENNReal.toReal hD
    rw [ENNReal.toReal_sum fun b _ ↦ by
        by_cases h : a = b r₀
        · rw [ite_eq_left h]; exact D.1.apply_ne_top b
        · rw [ite_eq_right h]; exact ENNReal.zero_ne_top,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at hreal
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero] at hreal
    have hsf : (∑ b ∈ Finset.univ.filter (fun b : Fin k → ZMod q ↦ b r₀ = a), (D.1 b).toReal) =
        (q : ℝ)⁻¹ := by
      rw [← hreal, Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : b r₀ = a
      · subst h; simp
      · simp [h, Ne.symm h]
    have h1 := congrArg (Complex.ofReal : ℝ → ℂ) hsf; push_cast at h1; exact h1
  have hper_a : ∀ a : ZMod q,
      (∑ b ∈ Finset.univ.filter (fun b : Fin k → ZMod q ↦ b r₀ = a),
        ((D.1 b).toReal : ℂ) * QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ b r₀)) =
      (q : ℂ)⁻¹ * QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ a) := fun a ↦ by
    have hc : ∀ b ∈ Finset.univ.filter (fun b : Fin k → ZMod q ↦ b r₀ = a),
        ((D.1 b).toReal : ℂ) * QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ b r₀) =
        ((D.1 b).toReal : ℂ) * QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ a) :=
      fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, hmarg a]
  simp_rw [hper_a, ← Finset.mul_sum]
  have horth : (∑ a : ZMod q, QaryFourier.char q 1 (fun _ ↦ -u r₀) (fun _ ↦ a)) = 0 := by
    have hsum := QaryFourier.sum_char_eq_ite q 1 (fun _ ↦ -u r₀)
    have hne0 : (fun _ : Fin 1 ↦ -u r₀) ≠ 0 := fun h ↦ hur₀ (congrFun h 0)
    rw [ite_eq_right hne0] at hsum
    rw [← hsum]
    let e1 : ZMod q ≃ (Fin 1 → ZMod q) :=
      { toFun := fun a _ ↦ a
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    exact Fintype.sum_equiv e1 _ _ fun _ ↦ rfl
  rw [horth, mul_zero]

/-- **Lemma 4.1 (Fourier-analytic reduction)** (`\label{lemma:fourier-reduce}`,
`files/04-lb-proof.tex:21–42`): for every `[NeZero q]`, `k ≤ n`, `α > 0` (`m = ⌊α * n⌋₊`),
nonempty subset `A ⊆ ℤ_q^n`, and tuple `Dvec : Fin m → Δ_unif(ℤ_q^k)`,
`𝔼_{M ~ 𝒢_{k, α}(n)}[1_{cycle-free(M)} · ‖𝒵_{A, M, D} - Unif‖_tv²] ≤
(q^(2n) / |A|²) ∑_{ℓ=1}^{k m} h_{k, α}(ℓ, n) W^ℓ[1_A]`. -/
theorem fourier_analytic_reduction {q k n : ℕ} [NeZero q] (hkn : k ≤ n) (α : ℝ)
    (A : Finset (Fin n → ZMod q)) (hA : A.Nonempty)
    (Dvec : Fin ⌊α * (n : ℝ)⌋₊ → OneWiseUnifPMF q k) :
    let m := ⌊α * (n : ℝ)⌋₊
    (∑ M : KHypergraph k n m, ((randomHypergraphPMF k n m hkn) M).toReal *
      Set.indicator {M | IsCycleFree M}
        (fun M ↦ dist (bobCondPMF A hA M Dvec)
          (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q)) ^ 2) M) ≤
    ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
      ∑ ℓ ∈ Finset.Icc 1 (k * m),
        combParam q k n α ℓ hkn * QaryFourier.fourierWeight (setIndicatorC A) ℓ := by
  classical
  intro m
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  let eIdx : Fin m × Fin k ≃ Fin (m * k) := finProdFinEquiv
  let flatten (z : Fin m → Fin k → ZMod q) : Fin (m * k) → ZMod q :=
    fun idx ↦ z (eIdx.symm idx).1 (eIdx.symm idx).2
  let unflatten (w : Fin (m * k) → ZMod q) : Fin m → Fin k → ZMod q :=
    fun i r ↦ w (eIdx (i, r))
  let hflat_bij : (Fin m → Fin k → ZMod q) ≃ (Fin (m * k) → ZMod q) :=
    { toFun := flatten
      invFun := unflatten
      left_inv := fun z ↦ funext fun i ↦ funext fun r ↦ by simp [flatten, unflatten]
      right_inv := fun w ↦ funext fun idx ↦ by simp [flatten, unflatten] }
  have hflat_app : ∀ z, hflat_bij z = flatten z := fun _ ↦ rfl
  have hflat_inv : ∀ w, hflat_bij.symm w = unflatten w := fun _ ↦ rfl
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  -- Pointwise bound for every cycle-free hypergraph `M`:
  have hper_M : ∀ M : KHypergraph k n m, IsCycleFree M →
      dist (bobCondPMF A hA M Dvec) (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod
        q)) ^ 2 ≤
        ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod q ↦
              (vecSupport v).card ∈ Finset.Icc 1 (k * m)),
            ((svalidSolutions M v).card : ℝ) *
              ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2 := fun M hcf ↦ by
    let Z := bobCondPMF A hA M Dvec
    let Zf : PMF (Fin (m * k) → ZMod q) := Z.map flatten
    have hdist_eq : dist Z (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q)) =
        dist Zf (Cslib.Probability.PMF.uniformOfFintype (Fin (m * k) → ZMod q)) := by
      rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
      congr 1
      refine Fintype.sum_equiv hflat_bij _ _ fun z ↦ ?_
      have hZf : Zf (hflat_bij z) = Z z := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single z]
        · rw [hflat_app, ite_eq_left rfl]
        · intro z' _ hz'
          exact ite_eq_right (by rw [← hflat_app z']; exact hflat_bij.injective.ne hz'.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU : (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q)) z =
          (Cslib.Probability.PMF.uniformOfFintype (Fin (m * k) → ZMod q)) (hflat_bij z) := by
        simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_congr hflat_bij]
      rw [hZf, hU]
    -- Compute `fourierCoeff (fun w ↦ (Zf w).toReal) s'` for `s' : Fin (m * k) → ZMod q`!
    let fZ (w : Fin (m * k) → ZMod q) : ℂ := ((Zf w).toReal : ℂ)
    have hcoeff : ∀ s' : Fin (m * k) → ZMod q,
        let s := unflatten s'
        QaryFourier.fourierCoeff fZ s' =
          (((q : ℂ) ^ n / ((q : ℂ) ^ (m * k) * (A.card : ℂ))) *
            QaryFourier.fourierCoeff (setIndicatorC A) (hypergraphTransposeMul M s)) *
          ∏ i : Fin m, ∑ bi : Fin k → ZMod q, (((Dvec i).1 bi).toReal : ℂ) *
            QaryFourier.char q k (-s i) bi := fun s' ↦ by
      intro s
      have hZf_val : ∀ z : Fin m → Fin k → ZMod q,
          (Zf (flatten z)).toReal = (A.card : ℝ)⁻¹ *
            ∑ x ∈ A, ∑ b : Fin m → Fin k → ZMod q,
              (∏ i : Fin m, ((Dvec i).1 (b i)).toReal) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then 1 else 0 := fun z ↦ by
        have h1 : Zf (flatten z) = Z z := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single z]
          · exact ite_eq_left rfl
          · intro z' _ hz'
            exact ite_eq_right (by
              rw [← hflat_app z, ← hflat_app z']; exact hflat_bij.injective.ne hz'.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]; simp only [Z, bobCondPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype,
          Cslib.Probability.PMF.uniformOfFinset_apply, pmfPi_apply]
        have hbt : ∀ (x : Fin n → ZMod q) (b : Fin m → Fin k → ZMod q),
            (if z = fun i ↦ hypergraphMul M x i - b i
             then ∏ i : Fin m, (Dvec i).1 (b i) else 0) ≠ ⊤ := fun x b ↦ by
          by_cases hb : z = fun i ↦ hypergraphMul M x i - b i
          · rw [ite_eq_left hb]; exact ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _
          · rw [ite_eq_right hb]; exact ENNReal.zero_ne_top
        rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top
          (by by_cases hx : x ∈ A <;> simp [hx, hA.card_pos.ne'])
          (ENNReal.sum_ne_top.mpr fun b _ ↦ hbt x b)]
        simp_rw [ENNReal.toReal_mul, apply_ite ENNReal.toReal, ENNReal.toReal_zero, ite_mul,
          zero_mul, ← Finset.sum_filter (p := (· ∈ A)), Finset.filter_mem_eq_inter,
          Finset.univ_inter, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ENNReal.toReal_sum fun b _ ↦ hbt x b]
        refine Finset.sum_congr rfl fun b _ ↦ by
          by_cases hb : z = fun i ↦ hypergraphMul M x i - b i <;>
            simp [hb, ENNReal.toReal_prod]
      have hdot_eq : ∀ z : Fin m → Fin k → ZMod q,
          QaryFourier.char q (m * k) s' (flatten z) =
            addChar1 (∑ i : Fin m, ∑ r : Fin k, s i r * z i r) := fun z ↦ by
        rw [char_eq_addChar1_dot]
        congr 1
        rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        simp [s, unflatten, flatten]
      rw [QaryFourier.fourierCoeff_eq_sum]
      have hsum_w : (∑ w : Fin (m * k) → ZMod q, fZ w * QaryFourier.char q (m * k) s' w) =
          ((A.card : ℂ)⁻¹ * ∑ x ∈ A,
            addChar1 (∑ u : Fin n, hypergraphTransposeMul M s u * x u)) *
          ∏ i : Fin m, ∑ bi : Fin k → ZMod q, (((Dvec i).1 bi).toReal : ℂ) *
            QaryFourier.char q k (-s i) bi := by
        rw [← Fintype.sum_equiv hflat_bij _ _ (fun _ ↦ rfl)]
        simp_rw [hflat_app, fZ, hZf_val, hdot_eq]
        push_cast
        simp_rw [apply_ite (Complex.ofReal : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hpull_c : ∀ (x : Fin n → ZMod q) (z : Fin m → Fin k → ZMod q),
            (∑ b : Fin m → Fin k → ZMod q, ((A.card : ℂ)⁻¹ *
              ((∏ i, (((Dvec i).1 (b i)).toReal : ℂ)) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then 1 else 0)) *
              addChar1 (∑ i, ∑ r, s i r * z i r)) =
            (A.card : ℂ)⁻¹ * ∑ b : Fin m → Fin k → ZMod q,
              (∏ i, (((Dvec i).1 (b i)).toReal : ℂ)) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then
                  addChar1 (∑ i, ∑ r, s i r * z i r) else 0 :=
          fun x z ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hb : z = fun i ↦ hypergraphMul M x i - b i <;> simp [hb]; ring
        have hpull_z : ∀ x ∈ A,
            (∑ z : Fin m → Fin k → ZMod q, ∑ b : Fin m → Fin k → ZMod q,
              ((A.card : ℂ)⁻¹ * ((∏ i, (((Dvec i).1 (b i)).toReal : ℂ)) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then 1 else 0)) *
              addChar1 (∑ i, ∑ r, s i r * z i r)) =
            (A.card : ℂ)⁻¹ * ∑ z : Fin m → Fin k → ZMod q, ∑ b : Fin m → Fin k → ZMod q,
              (∏ i, (((Dvec i).1 (b i)).toReal : ℂ)) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then
                  addChar1 (∑ i, ∑ r, s i r * z i r) else 0 := fun x _ ↦ by
          refine (Finset.sum_congr rfl fun z _ ↦ hpull_c x z).trans ?_; rw [← Finset.mul_sum]
        refine (Finset.sum_congr rfl hpull_z).trans ?_; rw [← Finset.mul_sum]
        have hx_sum : ∀ x ∈ A,
            (∑ z : Fin m → Fin k → ZMod q, ∑ b : Fin m → Fin k → ZMod q,
              (∏ i, (((Dvec i).1 (b i)).toReal : ℂ)) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then
                  addChar1 (∑ i, ∑ r, s i r * z i r) else 0) =
            addChar1 (∑ u, hypergraphTransposeMul M s u * x u) *
              ∏ i : Fin m, ∑ bi : Fin k → ZMod q, (((Dvec i).1 bi).toReal : ℂ) *
                QaryFourier.char q k (-s i) bi := fun x _ ↦ by
          rw [Finset.sum_comm]
          have hb_one : ∀ b : Fin m → Fin k → ZMod q,
              (∑ z, (∏ i, (((Dvec i).1 (b i)).toReal : ℂ)) *
                if z = (fun i ↦ hypergraphMul M x i - b i) then
                  addChar1 (∑ i, ∑ r, s i r * z i r) else 0) =
              addChar1 (∑ u, hypergraphTransposeMul M s u * x u) *
                ∏ i : Fin m, (((Dvec i).1 (b i)).toReal : ℂ) *
                  QaryFourier.char q k (-s i) (b i) := fun b ↦ by
            rw [Finset.sum_eq_single (fun i ↦ hypergraphMul M x i - b i)]
            · simp only [↓reduceIte]
              have hsplit : (∑ i : Fin m, ∑ r : Fin k, s i r * (hypergraphMul M x i r - b i r)) =
                  (∑ u, hypergraphTransposeMul M s u * x u) +
                    ∑ i, ∑ r, (-s i r) * b i r := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
                rw [hypergraphMul_adjoint]; ring
              have hch_neg : ∀ i : Fin m,
                  addChar1 (∑ r : Fin k, (-s i r) * b i r) =
                    QaryFourier.char q k (-s i) (b i) := fun i ↦ (char_eq_addChar1_dot _ _).symm
              simp_rw [Pi.sub_apply]
              rw [hsplit, addChar1_add,
                addChar1_sum Finset.univ (fun i : Fin m ↦ ∑ r : Fin k, -s i r * b i r),
                Finset.prod_congr rfl fun i _ ↦ hch_neg i]
              rw [mul_comm (addChar1 _), ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
            · intro z _ hz; simp [hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hb_one]; rw [← Finset.mul_sum]; congr 1
          exact (Fintype.prod_sum fun i bi ↦
            (((Dvec i).1 bi).toReal : ℂ) * QaryFourier.char q k (-s i) bi).symm
        rw [Finset.sum_congr rfl hx_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hind_coeff : (∑ x ∈ A,
          addChar1 (∑ u, hypergraphTransposeMul M s u * x u)) =
          (q : ℂ) ^ n * QaryFourier.fourierCoeff (setIndicatorC A)
            (hypergraphTransposeMul M s) := by
        rw [QaryFourier.fourierCoeff_eq_sum, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))), one_mul]
        simp_rw [setIndicatorC, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun x _ ↦ (char_eq_addChar1_dot _ _).symm
      rw [hsum_w, hind_coeff]
      have hqmk : (q : ℂ) ^ (m * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
      have hAc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
      field_simp [hqmk, hAc]
    -- Bound `‖fourierCoeff fZ s'‖ ^ 2`: `0` outside `svalidFinset`, else `≤ ... * ‖1̂_A(Mᵀ s)‖²`!
    have hcoeff_sq_le : ∀ s' : Fin (m * k) → ZMod q,
        let s := unflatten s'
        ‖QaryFourier.fourierCoeff fZ s'‖ ^ 2 ≤
          if s ∈ svalidFinset q k m then
            ((q : ℝ) ^ (2 * n) / ((q : ℝ) ^ (2 * (m * k)) * (A.card : ℝ) ^ 2)) *
              ‖QaryFourier.fourierCoeff (setIndicatorC A) (hypergraphTransposeMul M s)‖ ^ 2
          else 0 := fun s' ↦ by
      intro s
      rw [hcoeff s']
      split_ifs with hs
      · have hprod_le1 : ‖∏ i : Fin m, ∑ bi : Fin k → ZMod q, (((Dvec i).1 bi).toReal : ℂ) *
            QaryFourier.char q k (-s i) bi‖ ≤ 1 := by
          rw [norm_prod]
          have hper_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              ‖∑ bi : Fin k → ZMod q, (((Dvec i).1 bi).toReal : ℂ) *
                QaryFourier.char q k (-s i) bi‖ ≤ 1 := fun i _ ↦ by
            calc ‖∑ bi, (((Dvec i).1 bi).toReal : ℂ) * QaryFourier.char q k (-s i) bi‖
                ≤ ∑ bi, ‖(((Dvec i).1 bi).toReal : ℂ) *
                    QaryFourier.char q k (-s i) bi‖ := norm_sum_le _ _
              _ = ∑ bi, ((Dvec i).1 bi).toReal := Finset.sum_congr rfl fun bi _ ↦ by
                  rw [norm_mul, QaryFourier.norm_char, mul_one, Complex.norm_real,
                    Real.norm_of_nonneg ENNReal.toReal_nonneg]
              _ = 1 := by
                  have h := congrArg ENNReal.toReal (Dvec i).1.tsum_coe
                  rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
                    ENNReal.toReal_one] at h
          calc ∏ i : Fin m, ‖∑ bi : Fin k → ZMod q, (((Dvec i).1 bi).toReal : ℂ) *
                  QaryFourier.char q k (-s i) bi‖
              ≤ ∏ _i : Fin m, (1 : ℝ) := by gcongr with i hi; exact hper_i i hi
            _ = 1 := Finset.prod_const_one
        rw [norm_mul, mul_pow]
        refine (mul_le_of_le_one_right (sq_nonneg _)
          (by nlinarith [norm_nonneg (∏ i : Fin m, ∑ bi : Fin k → ZMod q,
            (((Dvec i).1 bi).toReal : ℂ) * QaryFourier.char q k (-s i) bi)])).trans_eq ?_
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_pow,
          ← pow_mul]
        ring
      · have hnot : ¬ ∀ i : Fin m, (Finset.univ.filter fun r : Fin k ↦ s i r ≠ 0).card ≠ 1 :=
          mt (mem_svalidFinset_iff s).mpr hs
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        have hz : (∏ i : Fin m, ∑ bi, (((Dvec i).1 bi).toReal : ℂ) *
            QaryFourier.char q k (-s i) bi) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀)
            (oneWiseUniform_char_expect_eq_zero (Dvec i₀) hi₀)
        rw [hz, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    -- Apply Lemma 1.10 (`tv_sq_le_fourier_weights`) on `Zf` and group by `v = Mᵀ s`!
    have hsum_weights : (q : ℝ) ^ (2 * (m * k)) *
        (∑ ℓ ∈ Finset.Icc 1 (m * k), QaryFourier.fourierWeight fZ ℓ) ≤
        ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
          ∑ s ∈ (svalidFinset q k m).erase 0,
            ‖QaryFourier.fourierCoeff (setIndicatorC A) (hypergraphTransposeMul M s)‖ ^ 2 := by
      have hw_sum : ∑ ℓ ∈ Finset.Icc 1 (m * k), QaryFourier.fourierWeight fZ ℓ =
          ∑ s' ∈ (Finset.univ : Finset (Fin (m * k) → ZMod q)).erase 0,
            ‖QaryFourier.fourierCoeff fZ s'‖ ^ 2 := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin (m * k) → ZMod q)).erase 0)
          (t := Finset.Icc 1 (m * k)) (g := QaryFourier.hammingWeight)
          (f := fun s' ↦ ‖QaryFourier.fourierCoeff fZ s'‖ ^ 2) fun s' hs' ↦ by
            have hne0 : s' ≠ 0 := Finset.ne_of_mem_erase hs'
            exact Finset.mem_Icc.mpr
              ⟨QaryFourier.hammingWeight_pos_iff.mpr hne0, QaryFourier.hammingWeight_le s'⟩
        rw [← hfib]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        rw [QaryFourier.fourierWeight_eq_sum]
        congr 1; ext s'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true, true_and]
        exact ⟨fun h ↦ ⟨fun h0 ↦ by subst h0; simp at h; omega, h⟩,
          fun ⟨_, h⟩ ↦ h⟩
      rw [hw_sum]
      calc (q : ℝ) ^ (2 * (m * k)) *
              ∑ s' ∈ Finset.univ.erase 0, ‖QaryFourier.fourierCoeff fZ s'‖ ^ 2
          ≤ (q : ℝ) ^ (2 * (m * k)) * ∑ s' ∈ Finset.univ.erase 0,
              (if unflatten s' ∈ svalidFinset q k m then
                ((q : ℝ) ^ (2 * n) / ((q : ℝ) ^ (2 * (m * k)) * (A.card : ℝ) ^ 2)) *
                  ‖QaryFourier.fourierCoeff (setIndicatorC A)
                    (hypergraphTransposeMul M (unflatten s'))‖ ^ 2
               else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ hcoeff_sq_le s') (by positivity)
        _ = (q : ℝ) ^ (2 * (m * k)) *
              (((q : ℝ) ^ (2 * n) / ((q : ℝ) ^ (2 * (m * k)) * (A.card : ℝ) ^ 2)) *
                ∑ s ∈ (svalidFinset q k m).erase 0,
                  ‖QaryFourier.fourierCoeff (setIndicatorC A) (hypergraphTransposeMul M s)‖ ^ 2)
                    := by
            congr 1; rw [Finset.mul_sum, ← Finset.sum_filter]
            have huf : ∀ s, unflatten (flatten s) = s := hflat_bij.left_inv
            refine Finset.sum_bij (fun s' _ ↦ unflatten s') (fun s' hs' ↦ ?_)
              (fun a _ b _ h ↦ hflat_bij.symm.injective (by rwa [hflat_inv, hflat_inv]))
              (fun s hs ↦ ⟨flatten s, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                ⟨fun h0 ↦ (Finset.mem_erase.mp hs).1
                  (by have := congrArg unflatten h0; rwa [huf] at this),
                 Finset.mem_univ _⟩, by rw [huf]; exact (Finset.mem_erase.mp hs).2⟩, huf s⟩)
              (fun _ _ ↦ rfl)
            obtain ⟨he, hv⟩ := Finset.mem_filter.mp hs'
            exact Finset.mem_erase.mpr
              ⟨fun h0 ↦ (Finset.mem_erase.mp he).1
                (by have := congrArg flatten h0; rwa [show flatten (unflatten s') = s' from
                  hflat_bij.right_inv s'] at this), hv⟩
        _ = ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * _ := by
            have hqmk : (q : ℝ) ^ (2 * (m * k)) ≠ 0 := by positivity
            field_simp [hqmk, hA_pos.ne']
    -- Fiberwise group `(svalidFinset q k m).erase 0` by `v = hypergraphTransposeMul M s`:
    -- since `M` is cycle-free, every `s ≠ 0` in `svalidFinset` has `1 ≤ ‖Mᵀ s‖₀ ≤ k * m`!
    have hgroup_v : (∑ s ∈ (svalidFinset q k m).erase 0,
          ‖QaryFourier.fourierCoeff (setIndicatorC A) (hypergraphTransposeMul M s)‖ ^ 2) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod q ↦
            (vecSupport v).card ∈ Finset.Icc 1 (k * m)),
          ((svalidSolutions M v).card : ℝ) *
            ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2 := by
      have hmaps : ∀ s ∈ (svalidFinset q k m).erase 0,
          hypergraphTransposeMul M s ∈ Finset.univ.filter (fun v : Fin n → ZMod q ↦
            (vecSupport v).card ∈ Finset.Icc 1 (k * m)) := fun s hs ↦ by
        obtain ⟨hne0, hsval⟩ := Finset.mem_erase.mp hs
        let v := hypergraphTransposeMul M s
        have hv_ne0 : v ≠ 0 := fun h0 ↦
          hne0 (eq_zero_of_cycleFree_of_svalid_transpose_zero hcf hsval h0)
        obtain ⟨u₀, hu₀⟩ : ∃ u, v u ≠ 0 := by_contra fun h ↦ hv_ne0 (funext fun u ↦
          by_contra fun hu ↦ h ⟨u, hu⟩)
        have hsub : vecSupport v ⊆ Finset.univ.biUnion (fun i : Fin m ↦ edgeSet (M i)) :=
          fun u hu ↦ by
            have hvu : v u ≠ 0 := (mem_vecSupport_iff v u).mp hu
            dsimp only [v] at hvu
            rw [hypergraphTransposeMul_apply] at hvu
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvu
            obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
            by_cases hMr : M i r = u
            · exact Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, (mem_edgeSet_iff _ _).mpr ⟨r, hMr⟩⟩
            · simp [hMr] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_Icc.mpr
          ⟨Finset.card_pos.mpr ⟨u₀, (mem_vecSupport_iff v u₀).mpr hu₀⟩,
           (Finset.card_le_card hsub).trans
             (Finset.card_biUnion_le.trans_eq (by simp [mul_comm]))⟩⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_ne0 : v ≠ 0 := fun h0 ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).2).1
        simp [h0] at this
      have hfib_eq :
          ((svalidFinset q k m).erase 0).filter (fun s ↦ hypergraphTransposeMul M s = v) =
          svalidSolutions M v := by
        ext s; simp only [mem_svalidSolutions_iff, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨fun h0 ↦ hv_ne0 (by subst h0; simp [← h2]), h1⟩,
            h2⟩⟩
      have hconst : ∀ s ∈ svalidSolutions M v,
          ‖QaryFourier.fourierCoeff (setIndicatorC A) (hypergraphTransposeMul M s)‖ ^ 2 =
          ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2 :=
        fun s hs ↦ by rw [((mem_svalidSolutions_iff M v s).mp hs).2]
      rw [hfib_eq, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hdist_eq]
    exact (tv_sq_le_fourier_weights Zf).trans (hsum_weights.trans_eq (by rw [hgroup_v]))
  -- Take expectation over `M ~ randomHypergraphPMF k n m hkn`!
  let D := randomHypergraphPMF k n m hkn
  let Vset := Finset.univ.filter fun v : Fin n → ZMod q ↦ (vecSupport v).card ∈ Finset.Icc 1 (k * m)
  calc ∑ M : KHypergraph k n m, (D M).toReal *
          (if IsCycleFree M then dist (bobCondPMF A hA M Dvec) _ ^ 2 else 0)
      ≤ ∑ M : KHypergraph k n m, (D M).toReal *
          (((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
            ∑ v ∈ Vset, (if IsCycleFree M then ((svalidSolutions M v).card : ℝ) else 0) *
              ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2) :=
        Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left
          (by split_ifs with hcf
              · exact hper_M M hcf
              · simp) ENNReal.toReal_nonneg
    _ = ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
          ∑ v ∈ Vset, combExpect (m := m) hkn v *
            ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2 := by
        have hpull_M : ∀ M : KHypergraph k n m,
            (D M).toReal *
              (((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
                ∑ v ∈ Vset, (if IsCycleFree M then ((svalidSolutions M v).card : ℝ) else 0) *
                  ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2) =
            ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
              ∑ v ∈ Vset, (D M).toReal *
                ((if IsCycleFree M then ((svalidSolutions M v).card : ℝ) else 0) *
                  ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2) := fun M ↦ by
          rw [← mul_assoc, mul_comm (D M).toReal, mul_assoc, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun M _ ↦ hpull_M M).trans ?_; rw [← Finset.mul_sum]
        refine congrArg (((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [combExpect_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> ring
    _ ≤ ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
          ∑ ℓ ∈ Finset.Icc 1 (k * m),
            combParam q k n α ℓ hkn * QaryFourier.fourierWeight (setIndicatorC A) ℓ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Vset) (t := Finset.Icc 1 (k * m))
          (g := fun v ↦ (vecSupport v).card)
          (f := fun v ↦ combExpect (m := m) hkn v *
            ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2)
          (fun v hv ↦ (Finset.mem_filter.mp hv).2)
        rw [← hfib]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hfilt_eq : Vset.filter (fun v ↦ (vecSupport v).card = ℓ) =
            Finset.univ.filter (fun v : Fin n → ZMod q ↦ QaryFourier.hammingWeight v = ℓ) := by
          ext v
          simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, card_vecSupport_eq,
            QaryFourier.hammingWeight_eq_card]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hℓ, h⟩⟩
        calc ∑ v ∈ Vset.filter (fun v ↦ (vecSupport v).card = ℓ),
                combExpect (m := m) hkn v * ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2
            ≤ ∑ v ∈ Vset.filter (fun v ↦ (vecSupport v).card = ℓ),
                combParam q k n α ℓ hkn * ‖QaryFourier.fourierCoeff (setIndicatorC A) v‖ ^ 2 :=
              Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right
                (by simpa [(Finset.mem_filter.mp hv).2] using combExpect_le_combParam α hkn v)
                (sq_nonneg _)
          _ = combParam q k n α ℓ hkn * QaryFourier.fourierWeight (setIndicatorC A) ℓ := by
              rw [hfilt_eq, ← Finset.mul_sum, QaryFourier.fourierWeight_eq_sum]

end FourierReduction

/-! ### Section 4.2: Proof of Theorem 3.3 -/

section CommunicationLowerBound

/-- Degenerate regime `q = 1` or `k ≤ 1`: every one-wise uniform distribution `D ∈ Δ_unif(ℤ_q^k)`
is literally the uniform distribution on `ℤ_q^k`, so `𝒴^comm = 𝒩^comm`. -/
private lemma oneWiseUniform_eq_uniform_of_small {q k : ℕ} [NeZero q] (h : q = 1 ∨ k ≤ 1)
    (D : OneWiseUnifPMF q k) : D.1 = Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q) := by
  classical
  ext a
  rcases h with rfl | hk1
  · have hsub : Subsingleton (Fin k → ZMod 1) := inferInstance
    have h1 : ∀ P : PMF (Fin k → ZMod 1), P a = 1 := fun P ↦ by
      have ht := P.tsum_coe; rwa [tsum_fintype, Finset.sum_eq_single a
        (fun b _ hb ↦ absurd (Subsingleton.elim b a) hb)
        (fun h ↦ absurd (Finset.mem_univ a) h)] at ht
    rw [h1, h1]
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have h1 : ∀ P : PMF (Fin 0 → ZMod q), P a = 1 := fun P ↦ by
        have ht := P.tsum_coe; rwa [tsum_fintype, Finset.sum_eq_single a
          (fun b _ hb ↦ absurd (Subsingleton.elim b a) hb)
          (fun h ↦ absurd (Finset.mem_univ a) h)] at ht
      rw [h1, h1]
    · have hm := D.2 0 (a 0)
      rw [PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single a
          (fun b _ hb ↦ by
            by_cases h0 : a 0 = b 0
            · exact absurd (funext fun r ↦ by fin_cases r; exact h0.symm) hb
            · simp [h0])
          (fun h ↦ absurd (Finset.mem_univ a) h)] at hm
      simp only [↓reduceIte] at hm; simp only [Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_fin,
        ZMod.card, pow_one]
      exact hm

private lemma hypergraphMul_eq_applyVars {q k n m : ℕ} (M : KHypergraph k n m)
    (x : Fin n → ZMod q) (i : Fin m) :
    hypergraphMul M x i = applyVars (M i) x := by
  classical
  funext r
  let s : Fin m → Fin k → ZMod q := fun i' r' ↦ if i' = i ∧ r' = r then 1 else 0
  have h := hypergraphMul_adjoint M s x
  have hlhs : (∑ i' : Fin m, ∑ r' : Fin k, s i' r' * hypergraphMul M x i' r') =
      hypergraphMul M x i r := by
    rw [Finset.sum_eq_single i (fun i' _ hi ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [s, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r (fun r' _ hr ↦ by simp [s, hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [s]
  have hrhs : (∑ u : Fin n, hypergraphTransposeMul M s u * x u) = applyVars (M i) x r := by
    rw [Finset.sum_eq_single (M i r)]
    · rw [hypergraphTransposeMul_apply,
        Finset.sum_eq_single i (fun i' _ hi ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [s, hi])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single r (fun r' _ hr ↦ by simp [s, hr])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [s]
    · intro u _ hu
      rw [hypergraphTransposeMul_apply]
      have h0 : (∑ i' : Fin m, ∑ r' : Fin k, if M i' r' = u then s i' r' else 0) = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun r' _ ↦ by
          by_cases h1 : i' = i ∧ r' = r
          · rcases h1 with ⟨rfl, rfl⟩; simp [hu.symm]
          · simp [s, h1]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hlhs, h, hrhs]

/-- Message-partition advantage bound (`\label{eqn:rmd-cond-adv}`, `files/04-lb-proof.tex:63–67`):
every deterministic one-way protocol `P` distinguishes `(𝒴^comm, 𝒩^comm)` with advantage at most
`∑_{w : A_w.Nonempty} (|A_w| / q^n) * 𝔼_{M, D}[‖𝒵_{A_w, M, D} - Unif‖_tv]`, where
`A_w = {x* ∈ ℤ_q^n | P.msg x* = w}`. -/
private lemma det_proto_advantage_le_msg_avg {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hkn : k ≤ n) (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (hDY_fin : DY.support.Finite) (α : ℝ)
    (P : DetOneWayProto (Fin n → ZMod q) (BobInput q k n ⌊α * (n : ℝ)⌋₊ ℱ)) :
    let m := ⌊α * (n : ℝ)⌋₊
    let fiber (w : Fin P.len → Bool) : Finset (Fin n → ZMod q) :=
      Finset.univ.filter fun x ↦ P.msg x = w
    P.advantage (gurmdCommYesPMF hkn DY α) (gurmdCommNoPMF hkn DY α) ≤
      ∑ w : Fin P.len → Bool,
        if hw : (fiber w).Nonempty then
          ((fiber w).card : ℝ) / (q : ℝ) ^ n *
            (∑' Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k,
              (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal *
                ∑ M : KHypergraph k n m, ((randomHypergraphPMF k n m hkn) M).toReal *
                  dist (bobCondPMF (fiber w) hw M (fun i ↦ (Dvec i).2))
                    (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q)))
        else 0 := by
  classical
  intro m fiber
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  -- Restrict `Dvec` to the finite support `S_D : Finset (Fin m → ↥ℱ × OneWiseUnifPMF q k)`!
  let S₀ : Finset (↥ℱ × OneWiseUnifPMF q k) := hDY_fin.toFinset
  let SD : Finset (Fin m → ↥ℱ × OneWiseUnifPMF q k) := Fintype.piFinset fun _ ↦ S₀
  have hSD_mem : ∀ Dvec, pmfPi (fun _ : Fin m ↦ DY) Dvec ≠ 0 → Dvec ∈ SD := fun Dvec hne ↦ by
    rw [Fintype.mem_piFinset]
    intro i; rw [Set.Finite.mem_toFinset]
    exact ((mem_support_pmfPi _ _).mp hne) i
  let PD := pmfPi fun _ : Fin m ↦ DY
  let PM := randomHypergraphPMF k n m hkn
  let PZ0 := Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) n
  -- Express `P.acceptProb (gurmdJointHybridPMF hkn DY m t)` for `t = m` (YES) and `t = 0` (NO)
  -- by swapping the order of sampling `(x*, M, Dvec, b)`!
  have hacc_formula : ∀ (isYes : Bool),
      P.acceptProb (if isYes then gurmdCommYesPMF hkn DY α else gurmdCommNoPMF hkn DY α) =
        ∑ w : Fin P.len → Bool,
          if hw : (fiber w).Nonempty then
            ((fiber w).card : ℝ) / (q : ℝ) ^ n *
              ∑ Dvec ∈ SD, (PD Dvec).toReal *
                ∑ M : KHypergraph k n m, (PM M).toReal *
                  ∑ z : Fin m → Fin k → ZMod q,
                    ((if isYes then bobCondPMF (fiber w) hw M (fun i ↦ (Dvec i).2) else PZ0)
                      z).toReal * (if P.out (M, z, Dvec) w then 1 else 0)
          else 0 := fun isYes ↦ by
    let G : PMF ((Fin n → ZMod q) × BobInput q k n m ℱ) :=
      if isYes then gurmdCommYesPMF hkn DY α else gurmdCommNoPMF hkn DY α
    -- Alternative coupled generator of `G`: sample `Dvec ~ PD`, `M ~ PM`, `x* ~ Unif`, `z ~ ...`!
    let G' : PMF ((Fin n → ZMod q) × BobInput q k n m ℱ) :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).bind fun xStar ↦
        PD.bind fun Dvec ↦
          PM.bind fun M ↦
            ((pmfPi fun i : Fin m ↦
                if isYes then (Dvec i).2.1 else Cslib.Probability.PMF.uniformOfFintype (Fin k →
                  ZMod q)).map
              fun b ↦ (xStar, (M, (fun i ↦ hypergraphMul M xStar i - b i), Dvec)))
    have hG_eq : G = G' := by
      have hflag : ∀ (t : ℕ), (∀ i : Fin m, decide (i.val < t) = isYes) →
          gurmdJointHybridPMF hkn DY m t = G' := fun t ht ↦ by
        rw [gurmdJointHybridPMF_eq_bind]; dsimp only [G']
        simp_rw [ht]
        refine congrArg (PMF.bind _) (funext fun xStar ↦ ?_)
        -- Compare pointwise probabilities of `(x', (M, z, Dvec))`!
        ext ⟨x', ⟨M, z, Dvec⟩⟩
        rw [PMF.map_apply, PMF.bind_apply]
        by_cases hx : x' = xStar
        · subst hx
          let v : Fin m → KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k) :=
            fun i ↦ (M i, z i, Dvec i)
          rw [tsum_eq_single v]
          · rw [packBobInput_eq_triple, ite_eq_left rfl, pmfPi_apply]
            simp_rw [gurmdStepPMF_eq_bind, PMF.bind_apply]
            rw [tsum_eq_single Dvec]
            · rw [tsum_eq_single M]
              · rw [PMF.map_apply, tsum_eq_single (fun i ↦ hypergraphMul M x' i - z i)]
                · have hsub : (fun i ↦ hypergraphMul M x' i - (hypergraphMul M x' i - z i)) = z :=
                    funext fun i ↦ sub_sub_cancel _ _
                  simp only [hsub, ↓reduceIte, PD, PM, randomHypergraphPMF_apply, pmfPi_apply,
                    Cslib.Probability.PMF.uniformOfFintype_apply]
                  have hpow_prod : (Fintype.card (KHyperedge k n) : ℝ≥0∞)⁻¹ ^ m =
                      ∏ _i : Fin m, (Fintype.card (KHyperedge k n) : ℝ≥0∞)⁻¹ := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                  rw [hpow_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun i _ ↦ ?_
                  rw [tsum_eq_single (M i)]
                  · rw [tsum_eq_single (Dvec i)]
                    · rw [PMF.map_apply, tsum_eq_single (hypergraphMul M x' i - z i)]
                      · have hs : applyVars (M i) x' - (hypergraphMul M x' i - z i) = z i := by
                          rw [hypergraphMul_eq_applyVars]; exact sub_sub_cancel _ _
                        simp only [v, hs, ↓reduceIte]; ring
                      · intro bi hbi
                        have hne : (M i, z i, Dvec i) ≠ (M i, applyVars (M i) x' - bi, Dvec i) :=
                          fun h ↦ hbi <| by
                            have hz := (Prod.mk.inj (Prod.mk.inj h).2).1
                            rw [hz, hypergraphMul_eq_applyVars]
                            exact (sub_sub_cancel _ _).symm
                        simp [v, hne]
                    · intro p hp
                      have hz0 : ((if isYes =
                        true then p.2.1 else Cslib.Probability.PMF.uniformOfFintype _).map
                          fun bi ↦ (M i, applyVars (M i) x' - bi, p)) (v i) = 0 := by
                        rw [PMF.map_apply]; convert tsum_zero with bi
                        simp [v, hp.symm]
                      rw [hz0, mul_zero]
                  · intro Mi hMi
                    let dP (p : ↥ℱ × OneWiseUnifPMF q k) : PMF (Fin k → ZMod q) :=
                      if isYes = true then p.2.1
                      else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)
                    have hz0 : (∑' p, DY p *
                        ((dP p).map fun bi ↦ (Mi, applyVars Mi x' - bi, p)) (v i)) = 0 := by
                      have hp0 : ∀ p, DY p *
                          ((dP p).map fun bi ↦ (Mi, applyVars Mi x' - bi, p)) (v i) = 0 :=
                        fun p ↦ by
                          rw [PMF.map_apply]
                          simp only [v, Prod.mk.injEq, hMi.symm, false_and, ↓reduceIte,
                            tsum_zero, mul_zero]
                      simp_rw [hp0]; exact tsum_zero
                    rw [hz0, mul_zero]
                · intro b hb
                  have hne : z ≠ (fun i ↦ hypergraphMul M x' i - b i) := fun h ↦ hb <|
                    funext fun i ↦ by rw [congrFun h i]; exact (sub_sub_cancel _ _).symm
                  simp [hne]
              · intro M' hM'
                rw [PMF.map_apply]
                simp only [Prod.mk.injEq, hM'.symm, false_and, and_false, ↓reduceIte,
                  tsum_zero, mul_zero]
            · intro D' hD'
              have hM0 : ∀ M' : KHypergraph k n m, PM M' *
                  (((pmfPi fun i : Fin m ↦
                      if isYes = true then (D' i).2.1
                      else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map
                    fun b ↦ (x', M', (fun i ↦ hypergraphMul M' x' i - b i), D'))
                    (x', M, z, Dvec)) = 0 := fun M' ↦ by
                rw [PMF.map_apply]
                simp only [Prod.mk.injEq, hD'.symm, and_false, ↓reduceIte, tsum_zero, mul_zero]
              simp_rw [hM0]
              rw [tsum_zero, mul_zero]
          · intro v' hv'
            have hne : (M, z, Dvec) ≠ packBobInput v' := fun h ↦ hv' <| by
              rw [packBobInput_eq_triple] at h
              exact funext fun i ↦
                Prod.ext (congrFun (Prod.mk.inj h).1 i).symm <| Prod.ext
                  (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 i).symm
                  (congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 i).symm
            simp [hne]
        · simp only [Prod.mk.injEq, hx, false_and, ↓reduceIte, tsum_zero]
          symm
          have hD0 : ∀ D' : Fin m → ↥ℱ × OneWiseUnifPMF q k, PD D' *
              ((PM.bind fun M' ↦ ((pmfPi fun i : Fin m ↦
                  if isYes = true then (D' i).2.1
                  else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map
                fun b ↦ (xStar, M', (fun i ↦ hypergraphMul M' xStar i - b i), D')))
                (x', M, z, Dvec)) = 0 := fun D' ↦ by
            rw [PMF.bind_apply]
            have hM0 : ∀ M' : KHypergraph k n m, PM M' *
                (((pmfPi fun i : Fin m ↦
                    if isYes = true then (D' i).2.1
                    else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map
                  fun b ↦ (xStar, M', (fun i ↦ hypergraphMul M' xStar i - b i), D'))
                  (x', M, z, Dvec)) = 0 := fun M' ↦ by
              rw [PMF.map_apply]
              simp only [Prod.mk.injEq, hx, false_and, ↓reduceIte, tsum_zero, mul_zero]
            simp_rw [hM0, tsum_zero, mul_zero]
          simp_rw [hD0]
          exact tsum_zero
      cases isYes
      · change gurmdCommNoPMF hkn DY α = G'
        rw [gurmdCommNoPMF_eq_hybrid]; exact hflag 0 fun _ ↦ by simp
      · change gurmdCommYesPMF hkn DY α = G'
        rw [gurmdCommYesPMF_eq_hybrid]; exact hflag m fun i ↦ by simp [i.isLt]
    change ((G.map P.eval) true).toReal = _
    rw [hG_eq, PMF.map_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    -- Partition `xStar : Fin n → ZMod q` by `w = P.msg xStar`!
    have hfib_x := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n → ZMod q))) (t := Finset.univ) (g := P.msg)
      (f := fun xStar ↦ ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)) xStar *
        ((PD.bind fun Dvec ↦ PM.bind fun M ↦ ((pmfPi fun i : Fin m ↦
          if isYes = true then (Dvec i).2.1
          else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map fun b ↦
          (xStar, M, (fun i ↦ hypergraphMul M xStar i - b i), Dvec))).map P.eval) true).toReal)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib_x]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change (∑ xStar ∈ fiber w, _) = _
    by_cases hw : (fiber w).Nonempty
    · rw [dite_eq_left hw]
      have hx_term : ∀ xStar ∈ fiber w,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)) xStar *
            ((PD.bind fun Dvec ↦ PM.bind fun M ↦ ((pmfPi fun i ↦
              if isYes =
                true then (Dvec i).2.1 else Cslib.Probability.PMF.uniformOfFintype _).map fun b ↦
                (xStar, M, (fun i ↦ hypergraphMul M xStar i -
                  b i), Dvec))).map P.eval) true).toReal =
          ((q : ℝ) ^ n)⁻¹ * ∑ Dvec ∈ SD, (PD Dvec).toReal *
            ∑ M : KHypergraph k n m, (PM M).toReal *
              ∑ z : Fin m → Fin k → ZMod q,
                (((pmfPi fun i ↦ if isYes = true then (Dvec i).2.1 else
                    Cslib.Probability.PMF.uniformOfFintype _).map fun b i ↦ hypergraphMul M xStar
                      i - b i) z).toReal *
                  (if P.out (M, z, Dvec) w then 1 else 0) := fun xStar hx ↦ by
        have hmsg : P.msg xStar = w := (Finset.mem_filter.mp hx).2
        rw [ENNReal.toReal_mul]
        congr 1
        · simp [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
        · rw [PMF.map_bind, PMF.bind_apply,
            tsum_eq_sum (s := SD) fun Dvec hD ↦ by
              have : PD Dvec = 0 := not_not.mp (mt (hSD_mem Dvec) hD); simp [this],
            ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)]
          refine Finset.sum_congr rfl fun Dvec _ ↦ ?_
          rw [ENNReal.toReal_mul, PMF.map_bind, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)]
          congr 1; refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [ENNReal.toReal_mul]; congr 1
          let Zx := (pmfPi fun i ↦ if isYes = true then (Dvec i).2.1 else
            Cslib.Probability.PMF.uniformOfFintype _).map fun b i ↦ hypergraphMul M xStar i - b i
          have hmap_eq : (((pmfPi fun i ↦ if isYes = true then (Dvec i).2.1 else
              Cslib.Probability.PMF.uniformOfFintype _).map fun b ↦
                (xStar, M, (fun i ↦ hypergraphMul M xStar i - b i), Dvec)).map P.eval) =
              Zx.map (fun z ↦ P.out (M, z, Dvec) w) := by
            simp only [Zx, PMF.map_comp]
            congr 1; funext b; simp [Function.comp_apply, hmsg]
          rw [hmap_eq, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun _ _ ↦ by
              split_ifs
              · exact PMF.apply_ne_top _ _
              · exact ENNReal.zero_ne_top]
          refine Finset.sum_congr rfl fun z _ ↦ by
            cases P.out (M, z, Dvec) w
            · simp only [reduceCtorEq, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_zero,
                mul_zero]
            · simp only [↓reduceIte, mul_one]; rfl
      rw [Finset.sum_congr rfl hx_term, ← Finset.mul_sum]
      have hcard_pos : (0 : ℝ) < (fiber w).card := Nat.cast_pos.mpr hw.card_pos
      have hpull_x : (∑ xStar ∈ fiber w, ∑ Dvec ∈ SD, (PD Dvec).toReal *
            ∑ M, (PM M).toReal * ∑ z,
              (((pmfPi fun i ↦ if isYes = true then (Dvec i).2.1 else
                  Cslib.Probability.PMF.uniformOfFintype _).map fun b i ↦ hypergraphMul M xStar i
                    - b i) z).toReal *
                (if P.out (M, z, Dvec) w then 1 else 0)) =
          ((fiber w).card : ℝ) * ∑ Dvec ∈ SD, (PD Dvec).toReal *
            ∑ M, (PM M).toReal * ∑ z,
              ((if isYes = true then bobCondPMF (fiber w) hw M (fun i ↦ (Dvec i).2) else PZ0)
                z).toReal * (if P.out (M, z, Dvec) w then 1 else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Dvec _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((fiber w).card : ℝ), mul_assoc]
        congr 1; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((fiber w).card : ℝ), mul_assoc]
        congr 1; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_mul, ← mul_assoc]; congr 1
        cases isYes
        · -- `NO` case: `(Unif)^m` shifted by `M x* - ·` is literally `PZ0`!
          have hunif_z : ∀ xStar : Fin n → ZMod q,
              (((pmfPi fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map
                fun b i ↦ hypergraphMul M xStar i - b i) z).toReal = (PZ0 z).toReal :=
                  fun xStar ↦ by
            congr 1
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i ↦ hypergraphMul M xStar i -
              z i)]
            · have hs : (fun i ↦ hypergraphMul M xStar i - (hypergraphMul M xStar i - z i)) = z :=
                funext fun i ↦ sub_sub_cancel _ _
              simp [PZ0, pmfPi_apply, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card,
                ENNReal.inv_pow, ← pow_mul, mul_comm k m]
            · intro b _ hb
              have hne : z ≠ (fun i ↦ hypergraphMul M xStar i - b i) := fun h ↦ hb <|
                funext fun i ↦ by rw [congrFun h i]; exact (sub_sub_cancel _ _).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [Bool.false_eq_true, ↓reduceIte, hunif_z, Finset.sum_const, nsmul_eq_mul]
        · -- `YES` case: average over `xStar ∈ fiber w` equals `bobCondPMF`!
          simp only [↓reduceIte, bobCondPMF, PMF.bind_apply, tsum_fintype,
            Cslib.Probability.PMF.uniformOfFinset_apply]
          rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top
            (by split_ifs <;> simp [hw.card_pos.ne']) (PMF.apply_ne_top _ _)]
          simp_rw [ENNReal.toReal_mul, apply_ite ENNReal.toReal, ENNReal.toReal_zero, ite_mul,
            zero_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.mul_sum, mul_inv_cancel_left₀ hcard_pos.ne']
      rw [hpull_x, ← mul_assoc, inv_mul_eq_div]
    · rw [dite_eq_right hw, Finset.not_nonempty_iff_eq_empty.mp hw, Finset.sum_empty]
  -- Subtract `YES` and `NO` formulas and apply `expect_sub_le_dist` to each `(w, Dvec, M)`!
  rw [DetOneWayProto.advantage_eq_abs]
  have hY := hacc_formula true; simp only [↓reduceIte] at hY
  have hN := hacc_formula false; simp only [Bool.false_eq_true, ↓reduceIte] at hN
  rw [hY, hN, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  by_cases hw : (fiber w).Nonempty
  · simp only [hw, ↓reduceDIte, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ ((fiber w).card : ℝ) / (q : ℝ) ^ n by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [tsum_eq_sum (s := SD) fun Dvec hD ↦ by
      have h0 : PD Dvec = 0 := not_not.mp (mt (hSD_mem Dvec) hD)
      rw [h0, ENNReal.toReal_zero, zero_mul],
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Dvec _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (expect_sub_le_dist _ _ _ fun _ ↦ by split_ifs <;> norm_num) ENNReal.toReal_nonneg
  · simp [hw]

private lemma geom_sum_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (K : ℕ) :
    ∑ j ∈ Finset.range K, r ^ j ≤ 2 := by
  have hgs := mul_neg_geom_sum r K
  have h1 : (1 - r) * ∑ j ∈ Finset.range K, r ^ j = 1 - r ^ K := by linarith
  have hnn : 0 ≤ ∑ j ∈ Finset.range K, r ^ j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
  nlinarith [pow_nonneg hr0 K]

private lemma gurmd_fourier_split_le {q k n s' : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (hkn : k ≤ n) (hs'_pos : 1 ≤ s') {α c_h ζ τ' δ' r_target : ℝ} (hα_pos : 0 < α)
    (hc_h : 0 < c_h) (hζ : 0 < ζ) (hr_pos : 0 < r_target)
    (hr_eq : 2 * ζ * τ' * Real.sqrt c_h = r_target)
    (hr_half : r_target ≤ 1 / 2) (hr_δ : r_target ≤ δ' ^ 2 / 16)
    (hs'_le : (s' : ℝ) ≤ 2 * τ' * Real.sqrt (n : ℝ))
    (hα_tail : c_h * (k : ℝ) * α ≤ 1 / (4 * (q : ℝ)))
    (h16_le : (1 / 16 : ℝ) ^ s' ≤ δ' ^ 2 / 8)
    (hh_all : ∀ ℓ, combParam q k n α ℓ hkn ≤ (c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2))
    (hlem_low : ∀ (c ℓ : ℕ) (f : (Fin n → ZMod q) → ℂ), 1 ≤ c → 1 ≤ ℓ → ℓ ≤ 4 * c →
      (∀ x, ‖f x‖ ≤ 1) → (q : ℝ) ^ n ≤ (q : ℝ) ^ c * (QaryFourier.supportCard f : ℝ) →
      (q : ℝ) ^ (2 * n) / (QaryFourier.supportCard f : ℝ) ^ 2 *
        QaryFourier.fourierWeight f ℓ ≤ (ζ * (c : ℝ) / (ℓ : ℝ)) ^ ℓ)
    (A : Finset (Fin n → ZMod q)) (hA : A.Nonempty)
    (hAlarge : (q : ℝ) ^ n ≤ (q : ℝ) ^ s' * (A.card : ℝ)) :
    ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
      (∑ ℓ ∈ Finset.Icc 1 (k * ⌊α * (n : ℝ)⌋₊),
        combParam q k n α ℓ hkn * QaryFourier.fourierWeight (setIndicatorC A) ℓ) ≤
      (δ' / 2) ^ 2 := by
  let m : ℕ := ⌊α * (n : ℝ)⌋₊
  let fA := setIndicatorC A
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hq_pos : (0 : ℝ) < q := by positivity
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hkn)
  have hlow_sum : ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
      (∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (· ≤ 4 * s'),
        combParam q k n α ℓ hkn * QaryFourier.fourierWeight fA ℓ) ≤ δ' ^ 2 / 8 := by
    rw [Finset.mul_sum]
    have hterm_le : ∀ ℓ ∈ (Finset.Icc 1 (k * m)).filter (· ≤ 4 * s'),
        ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
          (combParam q k n α ℓ hkn * QaryFourier.fourierWeight fA ℓ) ≤ r_target ^ ℓ :=
      fun ℓ hℓ ↦ by
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        have hℓ4 : ℓ ≤ 4 * s' := (Finset.mem_filter.mp hℓ).2
        have hlow := hlem_low s' ℓ fA hs'_pos hℓ1 hℓ4 (norm_setIndicatorC_le_one A)
          (by dsimp only [fA]; rwa [supportCard_setIndicatorC])
        dsimp only [fA] at hlow; rw [supportCard_setIndicatorC] at hlow
        have hℓr_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
        calc ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
                (combParam q k n α ℓ hkn * QaryFourier.fourierWeight fA ℓ)
            = combParam q k n α ℓ hkn *
                (((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * QaryFourier.fourierWeight fA ℓ) :=
              by ring
          _ ≤ (c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) * ((ζ * (s' : ℝ)) / (ℓ : ℝ)) ^ ℓ :=
              mul_le_mul (hh_all ℓ) hlow
                (mul_nonneg (by positivity) (QaryFourier.fourierWeight_nonneg fA ℓ)) (by positivity)
          _ ≤ (c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) *
                ((2 * ζ * τ' * Real.sqrt (n : ℝ)) / (ℓ : ℝ)) ^ ℓ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by nlinarith) hℓr_pos.le) ℓ) (by positivity)
          _ = (r_target / Real.sqrt (ℓ : ℝ)) ^ ℓ := by
              have h1a : (c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) =
                  ((c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) ^ ℓ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
              rw [h1a, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul hc_h.le,
                ← mul_pow]; congr 1; rw [← hr_eq]
              have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr_pos).ne'
              have hsqℓ : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓr_pos).ne'
              apply mul_right_cancel₀ hsqℓ; rw [div_mul_cancel₀ _ hsqℓ]
              field_simp [hsqn, hsqℓ, hℓr_pos.ne']
              rw [sq (Real.sqrt (ℓ : ℝ)), Real.mul_self_sqrt hℓr_pos.le]; ring
          _ ≤ r_target ^ ℓ := pow_le_pow_left₀ (by positivity) (div_le_self hr_pos.le
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hℓ1))) ℓ
    have hsub_range : (Finset.Icc 1 (k * m)).filter (· ≤ 4 * s') ⊆
        (Finset.range (4 * s')).map ⟨fun j ↦ j + 1, Nat.succ_injective⟩ := fun ℓ hℓ ↦ by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
      have h2 := (Finset.mem_filter.mp hℓ).2
      exact Finset.mem_map.mpr ⟨ℓ - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    calc ∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (· ≤ 4 * s'), _
        ≤ ∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (· ≤ 4 * s'), r_target ^ ℓ :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ j ∈ Finset.range (4 * s'), r_target ^ (j + 1) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_range
            fun _ _ _ ↦ pow_nonneg hr_pos.le _).trans_eq (by rw [Finset.sum_map]; rfl)
      _ = r_target * ∑ j ∈ Finset.range (4 * s'), r_target ^ j := by
          simp_rw [pow_succ']; rw [← Finset.mul_sum]
      _ ≤ 2 * r_target := by
          have hle2 := geom_sum_le_two hr_pos.le hr_half (4 * s')
          linarith [mul_le_mul_of_nonneg_left hle2 hr_pos.le]
      _ ≤ δ' ^ 2 / 8 := by linarith
  have hhigh_sum : ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
      (∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
        combParam q k n α ℓ hkn * QaryFourier.fourierWeight fA ℓ) ≤ δ' ^ 2 / 8 := by
    have hh_high : ∀ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
        (q : ℝ) ^ (2 * s') * combParam q k n α ℓ hkn ≤ (1 / 16 : ℝ) ^ s' := fun ℓ hℓ ↦ by
      have hℓ_km : ℓ ≤ k * m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2
      have hℓ_gt : 4 * s' ≤ ℓ := (not_le.mp (Finset.mem_filter.mp hℓ).2).le
      have hbase : c_h * (ℓ : ℝ) / (n : ℝ) ≤ 1 / (4 * (q : ℝ)) := by
        have hℓ_αn : (ℓ : ℝ) ≤ (k : ℝ) * (α * (n : ℝ)) :=
          (show (ℓ : ℝ) ≤ (k : ℝ) * (m : ℝ) by exact_mod_cast hℓ_km).trans
            (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg k))
        calc c_h * (ℓ : ℝ) / (n : ℝ)
            ≤ c_h * ((k : ℝ) * (α * (n : ℝ))) / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_αn hc_h.le)
                (Nat.cast_nonneg n)
          _ = c_h * (k : ℝ) * α := by field_simp [hnr_pos.ne']
          _ ≤ 1 / (4 * (q : ℝ)) := hα_tail
      have hℓ2_ge : 2 * (s' : ℝ) ≤ (ℓ : ℝ) / 2 := by
        have : 4 * (s' : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_gt
        linarith
      have hq_pow : (q : ℝ) ^ (2 * s') ≤ (q : ℝ) ^ ((ℓ : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q))
          (by push_cast; exact hℓ2_ge)
      calc (q : ℝ) ^ (2 * s') * combParam q k n α ℓ hkn
          ≤ (q : ℝ) ^ ((ℓ : ℝ) / 2) * (1 / (4 * (q : ℝ))) ^ ((ℓ : ℝ) / 2) :=
            mul_le_mul hq_pow ((hh_all ℓ).trans
              (Real.rpow_le_rpow (by positivity) hbase (by positivity)))
              (combParam_nonneg _ _ _ _ _ _) (by positivity)
        _ = (1 / 4 : ℝ) ^ ((ℓ : ℝ) / 2) := by
            rw [← Real.mul_rpow hq_pos.le (by positivity)]; congr 1; field_simp [hq_pos.ne']
        _ ≤ (1 / 4 : ℝ) ^ (2 * (s' : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hℓ2_ge
        _ = (1 / 16 : ℝ) ^ s' := by
            rw [Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 by norm_num,
              Real.rpow_natCast]
    have hpars_high : ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
        (∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
          QaryFourier.fourierWeight fA ℓ) ≤ (q : ℝ) ^ (2 * s') := by
      have hsum_le : (∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
          QaryFourier.fourierWeight fA ℓ) ≤ (A.card : ℝ) / (q : ℝ) ^ n := by
        rw [← sum_fourierWeight_setIndicatorC A,
          ← Finset.sum_filter_add_sum_filter_not _ (· ≤ n),
          Finset.sum_eq_zero (fun ℓ hℓ ↦
            QaryFourier.fourierWeight_eq_zero_of_lt fA (not_le.mp (Finset.mem_filter.mp hℓ).2)),
          add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun ℓ hℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hℓ).2))
          (fun ℓ _ _ ↦ QaryFourier.fourierWeight_nonneg fA ℓ)
      have hratio : (q : ℝ) ^ n / (A.card : ℝ) ≤ (q : ℝ) ^ (2 * s') :=
        ((div_le_iff₀ hA_pos).mpr hAlarge).trans
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega))
      calc ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * _
          ≤ ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * ((A.card : ℝ) / (q : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (q : ℝ) ^ n / (A.card : ℝ) := by
            rw [mul_comm 2 n, pow_mul, sq ((q : ℝ) ^ n), sq (A.card : ℝ)]
            field_simp [hA_pos.ne', (show (q : ℝ) ^ n ≠ 0 by positivity)]
        _ ≤ (q : ℝ) ^ (2 * s') := hratio
    have hq2s_pos : (0 : ℝ) < (q : ℝ) ^ (2 * s') := by positivity
    calc ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
            ∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
              combParam q k n α ℓ hkn * QaryFourier.fourierWeight fA ℓ
        ≤ ((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
            ∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
              (((1 / 16 : ℝ) ^ s' / (q : ℝ) ^ (2 * s')) * QaryFourier.fourierWeight fA ℓ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ ↦
            mul_le_mul_of_nonneg_right ((le_div_iff₀' hq2s_pos).mpr (hh_high ℓ hℓ))
              (QaryFourier.fourierWeight_nonneg fA ℓ)) (by positivity)
      _ = ((1 / 16 : ℝ) ^ s' / (q : ℝ) ^ (2 * s')) *
            (((q : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
              ∑ ℓ ∈ (Finset.Icc 1 (k * m)).filter (fun ℓ ↦ ¬ ℓ ≤ 4 * s'),
                QaryFourier.fourierWeight fA ℓ) := by rw [← Finset.mul_sum]; ring
      _ ≤ ((1 / 16 : ℝ) ^ s' / (q : ℝ) ^ (2 * s')) * (q : ℝ) ^ (2 * s') :=
          mul_le_mul_of_nonneg_left hpars_high (by positivity)
      _ = (1 / 16 : ℝ) ^ s' := div_mul_cancel₀ _ hq2s_pos.ne'
      _ ≤ δ' ^ 2 / 8 := h16_le
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (k * m)) (· ≤ 4 * s'), mul_add]
  linarith [hlow_sum, hhigh_sum]

private lemma pmf_dist_le_one {Ω : Type*} [Fintype Ω] (P₁ P₂ : PMF Ω) : dist P₁ P₂ ≤ 1 := by
  rw [Cslib.Probability.PMF.dist_eq, div_le_one zero_lt_two]
  have h1 : ∀ Q : PMF Ω, ∑ x, (Q x).toReal = 1 := fun Q ↦ by
    have h := congrArg ENNReal.toReal Q.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ Q.apply_ne_top _, ENNReal.toReal_one] at h
  calc ∑ x, |(P₁ x).toReal - (P₂ x).toReal|
      ≤ ∑ x, ((P₁ x).toReal + (P₂ x).toReal) := Finset.sum_le_sum fun x _ ↦
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = 2 := by rw [Finset.sum_add_distrib, h1, h1]; norm_num

/-- **Theorem 3.3 (`GURMD` one-way communication lower bound)** (`\label{thm:gurmd-comm-lb}`,
`files/03-gurmd.tex:51–54`; proved in `files/04-lb-proof.tex:60–100`): for every `q ≥ 1`, `k : ℕ`,
family `ℱ ⊆ {ℤ_q^k → Bool}`, and finite-support distribution `D_Y ∈ Δ(ℱ × Δ_unif(ℤ_q^k))`,
`(ℱ, D_Y)` cannot be solved with non-trivial advantage using `o(√n)` one-way communication. -/
theorem not_canSolveGURMD_sqrt {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k))
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) :
    ¬ CanSolveGURMDNontrivially ℱ DY (fun n ↦ Real.sqrt (n : ℝ)) := by
  classical
  rintro ⟨hDY_fin, δ, hδ, hsolve⟩
  -- Degenerate regime `q = 1` or `k ≤ 1`: `𝒴^comm = 𝒩^comm`, advantage is `0 < δ * (1 / 2)`!
  by_cases hsmall : q = 1 ∨ k ≤ 1
  · obtain ⟨n, hkn, _, proto, _, hsol⟩ :=
      hsolve (1 / 2) ⟨by norm_num, by norm_num⟩ 1 zero_lt_one k
    have hYN : gurmdCommYesPMF hkn DY (1 / 2) = gurmdCommNoPMF hkn DY (1 / 2) := by
      rw [gurmdCommYesPMF_eq_hybrid, gurmdCommNoPMF_eq_hybrid, gurmdJointHybridPMF_eq_bind,
        gurmdJointHybridPMF_eq_bind]
      refine congrArg (PMF.bind _) (funext fun xStar ↦
        congrArg (fun Q : PMF _ ↦ Q.map (fun v ↦ (xStar, packBobInput v))) ?_)
      congr 1; funext i
      rw [gurmdStepPMF_eq_bind, gurmdStepPMF_eq_bind]
      refine congrArg (PMF.bind _) (funext fun Mi ↦ congrArg (PMF.bind DY) (funext fun p ↦ ?_))
      simp [oneWiseUniform_eq_uniform_of_small hsmall p.2]
    rw [RandOneWayProto.solves_iff] at hsol
    rw [hYN, sub_self, abs_zero] at hsol; linarith
  -- Main regime `2 ≤ q` and `2 ≤ k` (`files/04-lb-proof.tex:60–100`)!
  push Not at hsmall
  have hq2 : 2 ≤ q := by have := NeZero.pos q; omega
  have hk2 : 2 ≤ k := by omega
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Obtain constants from Lemma 4.3, Lemma 4.2, and Lemma 1.9.
  obtain ⟨c_cf, hc_cf, α_cf, hα_cf, hlem_cf⟩ := not_cycleFree_prob_le k hk2
  obtain ⟨c_h, hc_h, α_h, hα_h, hlem_h⟩ := combParam_le q k hq2 hk2
  obtain ⟨ζ, hζ, hlem_low⟩ := exists_low_fourier_bound q hq2
  -- Choose `α ∈ (0, 1)` simultaneously below `α_cf`, `α_h`, `δ / (2 * c_cf)`, and
  -- `1 / (4 * q * k * c_h)`!
  let α_cap : ℝ := min (min α_cf α_h)
    (min (δ / (2 * c_cf)) (1 / (4 * (q : ℝ) * (k : ℝ) * c_h)))
  have hα_cap_pos : 0 < α_cap :=
    lt_min (lt_min hα_cf.1 hα_h) (lt_min (by positivity) (by positivity))
  let α : ℝ := α_cap / 2
  have hα_pos : 0 < α := half_pos hα_cap_pos
  have hα_lt_cap : α < α_cap := half_lt_self hα_cap_pos
  have hα_lt_cf : α < α_cf := hα_lt_cap.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα_lt_h : α < α_h := hα_lt_cap.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt_cf.trans hα_cf.2⟩
  let δ' : ℝ := α * δ / 2
  have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
  have hcf_add : c_cf * α ^ 2 + δ' ≤ δ * α := by
    have h1 : α ≤ δ / (2 * c_cf) :=
      hα_lt_cap.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : c_cf * α ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * c_cf)).mp h1; linarith
    have h3 : c_cf * α ^ 2 ≤ α * δ / 2 := by
      calc c_cf * α ^ 2 = (c_cf * α) * α := by ring
        _ ≤ (δ / 2) * α := mul_le_mul_of_nonneg_right h2 hα_pos.le
        _ = α * δ / 2 := by ring
    dsimp [δ']; linarith
  have hα_tail : c_h * (k : ℝ) * α ≤ 1 / (4 * (q : ℝ)) := by
    have h1 : α ≤ 1 / (4 * (q : ℝ) * (k : ℝ) * c_h) :=
      hα_lt_cap.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c_h * (k : ℝ) by positivity)
    refine hmul.trans_eq ?_
    field_simp [hc_h.ne', hq_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
  -- Choose `τ' > 0` so `r_geo := 2 * ζ * τ' * √c_h ≤ min (1 / 2) (δ'^2 / 16)`.
  let r_target : ℝ := min (1 / 2) (δ' ^ 2 / 16)
  have hr_pos : 0 < r_target := lt_min (by norm_num) (by positivity)
  let τ' : ℝ := r_target / (2 * ζ * Real.sqrt c_h)
  have hτ'_pos : 0 < τ' :=
    div_pos hr_pos (mul_pos (mul_pos zero_lt_two hζ) (Real.sqrt_pos.mpr hc_h))
  have hr_eq : 2 * ζ * τ' * Real.sqrt c_h = r_target := by
    dsimp [τ']; field_simp [hζ.ne', (Real.sqrt_pos.mpr hc_h).ne']
  -- Set `τ := (τ' / 2) * (log q / log 2) > 0` so `L ≤ τ √n ⇒ 2^L ≤ q^((τ'/2) √n)`.
  let τ : ℝ := (τ' / 2) * (Real.log (q : ℝ) / Real.log 2)
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  -- Threshold `N₀` ensuring `n ≥ k`, `τ' √n ≥ 1`, `q^(-(τ'/2) √n) < δ'/2`, `16^(-s') ≤ δ'^2 / 8`!
  let reqSqrt : ℝ := max (max 1 (1 / τ'))
    (max ((2 / (τ' * Real.log (q : ℝ))) * (Real.log (2 / δ') + 1))
      ((1 / (τ' * Real.log 16)) * Real.log (8 / δ' ^ 2)))
  let N₀ : ℕ := max k (⌈reqSqrt ^ 2⌉₊ + 1)
  obtain ⟨n, hkn, hN₀, proto, hproto_len, hproto_sol⟩ := hsolve α hα_Ioo τ hτ_pos N₀
  have hsqrt_ge : reqSqrt ≤ Real.sqrt (n : ℝ) := by
    have hreq_nn : 0 ≤ reqSqrt :=
      le_trans zero_le_one (le_trans (le_max_left 1 _) (le_max_left _ _))
    rw [← Real.sqrt_sq hreq_nn]; refine Real.sqrt_le_sqrt ?_
    have h1 : ⌈reqSqrt ^ 2⌉₊ ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN₀)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hτ'sq_ge1 : 1 ≤ τ' * Real.sqrt (n : ℝ) := by
    have hinv : 1 / τ' ≤ Real.sqrt (n : ℝ) :=
      (le_trans (le_max_right 1 _) (le_max_left _ _)).trans hsqrt_ge
    have := (div_le_iff₀ hτ'_pos).mp hinv
    linarith [mul_comm (Real.sqrt (n : ℝ)) τ']
  let m : ℕ := ⌊α * (n : ℝ)⌋₊
  set s' : ℕ := ⌈τ' * Real.sqrt (n : ℝ)⌉₊
  have hs'_pos : 1 ≤ s' := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hτ'sq_ge1)
  have hs'_ge : τ' * Real.sqrt (n : ℝ) ≤ (s' : ℝ) := Nat.le_ceil _
  have hs'_le : (s' : ℝ) ≤ 2 * τ' * Real.sqrt (n : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ τ' * Real.sqrt (n : ℝ) by positivity)
    linarith
  -- Apply Yao's principle (`exists_det_of_solves`) to pick a deterministic protocol `P`!
  obtain ⟨P, _, hP_len, hP_adv⟩ := proto.exists_det_of_solves hproto_sol
  have hL_le : (P.len : ℝ) ≤ τ * Real.sqrt (n : ℝ) :=
    (show (P.len : ℝ) ≤ proto.len by exact_mod_cast hP_len).trans hproto_len
  let fiber (w : Fin P.len → Bool) : Finset (Fin n → ZMod q) :=
    Finset.univ.filter fun x ↦ P.msg x = w
  let δA (A : Finset (Fin n → ZMod q)) (hA : A.Nonempty) : ℝ :=
    ∑' Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k,
      (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal *
        ∑ M : KHypergraph k n m, ((randomHypergraphPMF k n m hkn) M).toReal *
          dist (bobCondPMF A hA M (fun i ↦ (Dvec i).2))
            (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q))
  have hPD_sum : ∑' Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k,
      (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun _ ↦ PMF.apply_ne_top _ _, PMF.tsum_coe, ENNReal.toReal_one]
  have hPD_summ : Summable fun Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k ↦
      (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hPM_sum : ∑ M : KHypergraph k n m, ((randomHypergraphPMF k n m hkn) M).toReal = 1 := by
    have h := congrArg ENNReal.toReal (randomHypergraphPMF k n m hkn).tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
  -- Trivial bound `δA A hA ≤ 1` for every nonempty `A` (`dist ≤ 1`).
  have hδA_le1 : ∀ A hA, δA A hA ≤ 1 := fun A hA ↦ by
    have hle : ∀ Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k,
        (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal *
          (∑ M, ((randomHypergraphPMF k n m hkn) M).toReal *
            dist (bobCondPMF A hA M (fun i ↦ (Dvec i).2))
              (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q))) ≤
        (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal * 1 := fun Dvec ↦
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left
          (pmf_dist_le_one (bobCondPMF A hA M (fun i ↦ (Dvec i).2))
            (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q)))
          ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, hPM_sum, mul_one]))
        ENNReal.toReal_nonneg
    calc δA A hA ≤ ∑' Dvec, (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal * 1 :=
          (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg dist_nonneg))
            hle (hPD_summ.mul_right 1)).tsum_le_tsum hle (hPD_summ.mul_right 1)
      _ = 1 := by rw [tsum_mul_right, hPD_sum, mul_one]
  -- Key large-fiber bound: if `q^n ≤ q^s' * |A|`, then `δA A hA ≤ c_cf * α ^ 2 + δ' / 2`!
  have h16_le : (1 / 16 : ℝ) ^ s' ≤ δ' ^ 2 / 8 := by
    have hbr3 : (1 / (τ' * Real.log 16)) * Real.log (8 / δ' ^ 2) ≤ Real.sqrt (n : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsqrt_ge
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hmul : Real.log (8 / δ' ^ 2) ≤ (s' : ℝ) * Real.log 16 := by
      have h1 : Real.log (8 / δ' ^ 2) ≤ Real.sqrt (n : ℝ) * (τ' * Real.log 16) := by
        rw [← div_le_iff₀ (mul_pos hτ'_pos hlog16), ← one_div_mul_eq_div]; exact hbr3
      have h2 : τ' * Real.sqrt (n : ℝ) * Real.log 16 ≤ (s' : ℝ) * Real.log 16 :=
        mul_le_mul_of_nonneg_right hs'_ge hlog16.le
      linarith [show Real.sqrt (n : ℝ) * (τ' * Real.log 16) =
        τ' * Real.sqrt (n : ℝ) * Real.log 16 by ring]
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    have hinv := inv_anti₀ (by positivity) hexp
    rwa [inv_div, ← inv_pow, ← one_div] at hinv
  have hδA_large : ∀ (A : Finset (Fin n → ZMod q)) (hA : A.Nonempty),
      (q : ℝ) ^ n ≤ (q : ℝ) ^ s' * (A.card : ℝ) → δA A hA ≤ c_cf * α ^ 2 + δ' / 2 :=
    fun A hA hAlarge ↦ by
      have hfourier_bound := gurmd_fourier_split_le hq2 hk2 hkn hs'_pos hα_pos hc_h hζ
        hr_pos hr_eq (min_le_left _ _) (min_le_right _ _) hs'_le hα_tail h16_le
        (hlem_h n hkn α ⟨hα_pos, hα_lt_h⟩) (hlem_low n) A hA hAlarge
      have hper_D : ∀ Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k,
          (∑ M : KHypergraph k n m, ((randomHypergraphPMF k n m hkn) M).toReal *
            dist (bobCondPMF A hA M (fun i ↦ (Dvec i).2))
              (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q))) ≤
          c_cf * α ^ 2 + δ' / 2 := fun Dvec ↦ by
        let PM := randomHypergraphPMF k n m hkn
        let dM (M : KHypergraph k n m) : ℝ :=
          dist (bobCondPMF A hA M (fun i ↦ (Dvec i).2))
            (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q))
        have hsplit : ∑ M, (PM M).toReal * dM M ≤
            (∑ M ∈ Finset.univ.filter (fun M ↦ ¬ IsCycleFree M), (PM M).toReal) +
            (∑ M, (PM M).toReal * if IsCycleFree M then dM M else 0) := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun M _ ↦ ?_
          by_cases hcf : IsCycleFree M
          · simp [hcf]
          · simp only [hcf, not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pmf_dist_le_one _ _)
        have hcs : (∑ M, (PM M).toReal * if IsCycleFree M then dM M else 0) ≤
            Real.sqrt (∑ M, (PM M).toReal * if IsCycleFree M then dM M ^ 2 else 0) := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun M _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (by split_ifs <;> positivity))]
          refine Real.sqrt_le_sqrt ?_
          let u (M : KHypergraph k n m) : ℝ := Real.sqrt (PM M).toReal
          let v (M : KHypergraph k n m) : ℝ :=
            Real.sqrt (PM M).toReal * if IsCycleFree M then dM M else 0
          have hrw : ∀ M, (PM M).toReal * (if IsCycleFree M then dM M else 0) = u M * v M :=
            fun M ↦ by dsimp [u, v]; rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
          simp_rw [hrw]
          calc (∑ M, u M * v M) ^ 2
              ≤ (∑ M, u M ^ 2) * (∑ M, v M ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ u v
            _ = ∑ M, (PM M).toReal * if IsCycleFree M then dM M ^ 2 else 0 := by
                have hu : ∑ M, u M ^ 2 = 1 := by
                  simp_rw [u, Real.sq_sqrt ENNReal.toReal_nonneg]; exact hPM_sum
                rw [hu, one_mul]; refine Finset.sum_congr rfl fun M _ ↦ ?_
                dsimp [v]; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
                split_ifs <;> simp
        have hsqrt_le : Real.sqrt (∑ M, (PM M).toReal * if IsCycleFree M then dM M ^ 2 else 0) ≤
            δ' / 2 := Real.sqrt_sq (half_pos hδ'_pos).le ▸ Real.sqrt_le_sqrt (by
          have hfa := fourier_analytic_reduction hkn α A hA (fun i ↦ (Dvec i).2)
          dsimp only at hfa; simp_rw [Set.indicator_apply, Set.mem_ofPred_eq] at hfa
          exact hfa.trans hfourier_bound)
        have hcf_prob := pmf_toOuterMeasure_eq_sum_filter PM (fun M ↦ ¬ IsCycleFree M) ▸
          hlem_cf n hkn α ⟨hα_pos, hα_lt_cf⟩
        linarith [hsplit, hcf_prob, hcs, hsqrt_le]
      -- Average `hper_D` over `Dvec ~ pmfPi (fun _ : Fin m ↦ DY)`.
      have hle : ∀ Dvec : Fin m → ↥ℱ × OneWiseUnifPMF q k,
          (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal *
            (∑ M, ((randomHypergraphPMF k n m hkn) M).toReal *
              dist (bobCondPMF A hA M (fun i ↦ (Dvec i).2))
                (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin k → ZMod q))) ≤
          (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal * (c_cf * α ^ 2 + δ' / 2) :=
        fun Dvec ↦ mul_le_mul_of_nonneg_left (hper_D Dvec) ENNReal.toReal_nonneg
      calc δA A hA
          ≤ ∑' Dvec, (pmfPi (fun _ : Fin m ↦ DY) Dvec).toReal * (c_cf * α ^ 2 + δ' / 2) :=
            (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg dist_nonneg))
              hle (hPD_summ.mul_right _)).tsum_le_tsum hle (hPD_summ.mul_right _)
        _ = c_cf * α ^ 2 + δ' / 2 := by rw [tsum_mul_right, hPD_sum, one_mul]
  -- Combine small fibers (`|A_w| < q^(n - s')`, total mass `< δ'/2`) and large fibers!
  have hsmall_mass : (∑ w ∈ Finset.univ.filter
        (fun w : Fin P.len → Bool ↦ (q : ℝ) ^ s' * ((fiber w).card : ℝ) < (q : ℝ) ^ n),
      ((fiber w).card : ℝ) / (q : ℝ) ^ n) < δ' / 2 := by
    have hper_w : ∀ w ∈ Finset.univ.filter
        (fun w : Fin P.len → Bool ↦ (q : ℝ) ^ s' * ((fiber w).card : ℝ) < (q : ℝ) ^ n),
        ((fiber w).card : ℝ) / (q : ℝ) ^ n ≤ ((q : ℝ) ^ s')⁻¹ := fun w hw ↦ by
      have hlt := (Finset.mem_filter.mp hw).2
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity)]
      exact hlt.le
    have h2L : ((2 : ℝ) ^ P.len) * ((q : ℝ) ^ s')⁻¹ < δ' / 2 := by
      have hbr2 : (2 / (τ' * Real.log (q : ℝ))) * (Real.log (2 / δ') + 1) ≤ Real.sqrt (n : ℝ) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsqrt_ge
      have hexp_2L : (2 : ℝ) ^ P.len ≤ Real.exp ((τ' / 2) * Real.sqrt (n : ℝ) * Real.log (q : ℝ)) :=
        by
          rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ P.len by positivity), Real.log_pow]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right hL_le hlog2_pos.le
          refine this.trans_eq ?_
          dsimp [τ]; field_simp [hlog2_pos.ne']
      have hexp_qs : ((q : ℝ) ^ s')⁻¹ ≤ Real.exp (-(τ' * Real.sqrt (n : ℝ) * Real.log (q : ℝ))) :=
        by
          rw [← Real.exp_log (show (0 : ℝ) < ((q : ℝ) ^ s')⁻¹ by positivity), Real.log_inv,
            Real.log_pow]
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs'_ge hlogq_pos.le))
      have hrate : Real.log (2 / δ') < (τ' / 2) * Real.sqrt (n : ℝ) * Real.log (q : ℝ) := by
        have h1 : 2 * (Real.log (2 / δ') + 1) ≤
            Real.sqrt (n : ℝ) * (τ' * Real.log (q : ℝ)) := by
          rwa [← div_le_iff₀ (mul_pos hτ'_pos hlogq_pos), ← div_mul_eq_mul_div]
        linarith [show Real.sqrt (n : ℝ) * (τ' * Real.log (q : ℝ)) =
          τ' * Real.sqrt (n : ℝ) * Real.log (q : ℝ) by ring]
      calc (2 : ℝ) ^ P.len * ((q : ℝ) ^ s')⁻¹
          ≤ Real.exp ((τ' / 2) * Real.sqrt (n : ℝ) * Real.log (q : ℝ)) *
              Real.exp (-(τ' * Real.sqrt (n : ℝ) * Real.log (q : ℝ))) :=
            mul_le_mul hexp_2L hexp_qs (by positivity) (by positivity)
        _ = Real.exp (-((τ' / 2) * Real.sqrt (n : ℝ) * Real.log (q : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ < Real.exp (-Real.log (2 / δ')) := Real.exp_lt_exp.mpr (neg_lt_neg hrate)
        _ = δ' / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc ∑ w ∈ Finset.univ.filter _, ((fiber w).card : ℝ) / (q : ℝ) ^ n
        ≤ ∑ _w : Fin P.len → Bool, ((q : ℝ) ^ s')⁻¹ :=
          (Finset.sum_le_sum hper_w).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
      _ = (2 : ℝ) ^ P.len * ((q : ℝ) ^ s')⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ < δ' / 2 := h2L
  have hlarge_mass : (∑ w ∈ Finset.univ.filter
        (fun w : Fin P.len → Bool ↦ ¬ ((q : ℝ) ^ s' * ((fiber w).card : ℝ) < (q : ℝ) ^ n)),
      ((fiber w).card : ℝ) / (q : ℝ) ^ n) ≤ 1 := by
    calc ∑ w ∈ Finset.univ.filter _, ((fiber w).card : ℝ) / (q : ℝ) ^ n
        ≤ (∑ w : Fin P.len → Bool, ((fiber w).card : ℝ)) / (q : ℝ) ^ n := by
          rw [Finset.sum_div]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = 1 := by
          rw [div_eq_one_iff_eq (by positivity), ← Nat.cast_sum]
          have hcard : (∑ w : Fin P.len → Bool, (fiber w).card) = q ^ n := by
            have hf := (Finset.card_eq_sum_card_fiberwise
              (s := (Finset.univ : Finset (Fin n → ZMod q))) (t := Finset.univ)
              (f := P.msg) (fun _ _ ↦ Finset.mem_univ _)).symm
            rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hf
          exact_mod_cast hcard
  have hadv_lt : P.advantage (gurmdCommYesPMF hkn DY α) (gurmdCommNoPMF hkn DY α) < δ * α := by
    refine (det_proto_advantage_le_msg_avg hkn DY hDY_fin α P).trans_lt ?_
    let term (w : Fin P.len → Bool) : ℝ :=
      if hw : (fiber w).Nonempty then ((fiber w).card : ℝ) / (q : ℝ) ^ n * δA (fiber w) hw else 0
    change (∑ w : Fin P.len → Bool, term w) < δ * α
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : Fin P.len → Bool ↦ (q : ℝ) ^ s' * ((fiber w).card : ℝ) < (q : ℝ) ^ n)]
    have hqn_nn : (0 : ℝ) ≤ (q : ℝ) ^ n := pow_nonneg hq_pos.le n
    have hhs_nn : 0 ≤ c_cf * α ^ 2 + δ' / 2 :=
      add_nonneg (mul_nonneg hc_cf.le (sq_nonneg α)) (half_pos hδ'_pos).le
    have hs : ∑ w ∈ Finset.univ.filter
        (fun w ↦ (q : ℝ) ^ s' * ((fiber w).card : ℝ) < (q : ℝ) ^ n), term w < δ' / 2 := by
      refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_lt hsmall_mass
      dsimp only [term]
      by_cases hw : (fiber w).Nonempty
      · rw [dite_eq_left hw]
        exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) hqn_nn) (hδA_le1 _ hw)
      · rw [dite_eq_right hw]; exact div_nonneg (Nat.cast_nonneg _) hqn_nn
    have hl : ∑ w ∈ Finset.univ.filter
        (fun w ↦ ¬ ((q : ℝ) ^ s' * ((fiber w).card : ℝ) < (q : ℝ) ^ n)), term w ≤
        c_cf * α ^ 2 + δ' / 2 := by
      calc ∑ w ∈ Finset.univ.filter _, term w
          ≤ ∑ w ∈ Finset.univ.filter _,
              (((fiber w).card : ℝ) / (q : ℝ) ^ n) * (c_cf * α ^ 2 + δ' / 2) :=
            Finset.sum_le_sum fun w hw ↦ by
              have hge : (q : ℝ) ^ n ≤ (q : ℝ) ^ s' * ((fiber w).card : ℝ) :=
                not_lt.mp (Finset.mem_filter.mp hw).2
              dsimp only [term]
              by_cases hne : (fiber w).Nonempty
              · rw [dite_eq_left hne]
                exact mul_le_mul_of_nonneg_left (hδA_large (fiber w) hne hge)
                  (div_nonneg (Nat.cast_nonneg _) hqn_nn)
              · rw [dite_eq_right hne]
                exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hqn_nn) hhs_nn
        _ = (∑ w ∈ Finset.univ.filter _, ((fiber w).card : ℝ) / (q : ℝ) ^ n) *
              (c_cf * α ^ 2 + δ' / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (c_cf * α ^ 2 + δ' / 2) := mul_le_mul_of_nonneg_right hlarge_mass hhs_nn
        _ = c_cf * α ^ 2 + δ' / 2 := one_mul _
    linarith [hs, hl, hcf_add]
  exact absurd hP_adv (not_le_of_gt hadv_lt)

end CommunicationLowerBound

end Papers.arxiv_2207_07158
