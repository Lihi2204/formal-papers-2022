module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.Finite
public import PaperLib.InformationTheory.FDivergence.Kernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

/-!
# Core Definitions for GRASP Goodness-of-Fit Testing (`arXiv:2209.02064v1`)

This module defines the fundamental mathematical objects of Javanmard and Mehrabi,
*GRASP: A Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`):

* Density-based $f$-divergence (`fDivDensity`, Definition 2.1) and its Bernoulli specialization
  (`bernFDiv`, Equation (1)), cross-entropy loss (`crossEntropyLoss`, Lemma 1), real
  subdifferential (`realSubdiff`, Definition 2.2), and Fenchel conjugate dual
  (`realFenchelConj`, Definition 2.3).
* The GRASP sampling kernel `graspCondLaw` and conditional density `graspCondDensity`
  (`W | X`, Equations (2) and (9)).
* Rank, bin labeling, and bin-count constructions (`graspRank`, `graspLabelOfRank`, `simpleLabel`,
  `labelCounts`) for Algorithms 1, 2, and 3, together with the Bernstein block polynomials
  `bernsteinPoly` and `bernsteinBlock`.
* The $f$-divergence ball `fDivBall`, the finite-sample and asymptotic test statistics `uFinite`
  and `uAsym` (Equation (3)), the decision rules `phiAsym` and `phiFinite` (Equations (4)–(5)),
  the $p$-values `pValFinite`, `pValAsym`, and `pValCRT` (Equation (8)), and the one-sided
  confidence interval lower bounds `tauFinite` and `tauAsym` (Proposition 4).
* The regularity assumptions `DistFreeCdfAssumption` (Assumption 1) and `ModelXCdfAssumption`
  (Assumption 2), as well as the Frank–Wolfe objectives `objFinite`, `objAsym` and dual objective
  `linearMinDualObj` (Section 5, Algorithms 4 and 5).
-/

namespace Papers.arxiv_2209_02064

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

public section

/-! ### Section 2: $f$-Divergence, Subdifferential, and Conjugate Dual -/

/-- Density-based $f$-divergence between densities `p, q : 𝒳 → ℝ` with respect to a reference
measure `μ` (Definition 2.1 of `arXiv:2209.02064v1`):
`D_f(p ‖ q) = ∫ x, q x * f (p x / q x) ∂μ`. -/
noncomputable def fDivDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ : Measure 𝒳) (p q : 𝒳 → ℝ) : ℝ :=
  ∫ x, q x * f (p x / q x) ∂μ

/-- Definitional expansion of `fDivDensity`. -/
theorem fDivDensity_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ : Measure 𝒳) (p q : 𝒳 → ℝ) :
    fDivDensity f μ p q = ∫ x, q x * f (p x / q x) ∂μ := by rfl

/-- Bernoulli $f$-divergence between `Bern(a)` and `Bern(b)` (Equation (1) of
`arXiv:2209.02064v1`):
`D_f(Bern(a) ‖ Bern(b)) = b * f (a / b) + (1 - b) * f ((1 - a) / (1 - b))`. -/
noncomputable def bernFDiv (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  b * f (a / b) + (1 - b) * f ((1 - a) / (1 - b))

/-- Definitional expansion of `bernFDiv`. -/
theorem bernFDiv_def (f : ℝ → ℝ) (a b : ℝ) :
    bernFDiv f a b = b * f (a / b) + (1 - b) * f ((1 - a) / (1 - b)) := by rfl

/-- When `a = b ∈ (0, 1)`, `bernFDiv f a a = f 1`. -/
@[simp]
theorem bernFDiv_self_of_mem_Ioo (f : ℝ → ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    bernFDiv f a a = f 1 := by
  have h1 : a ≠ 0 := ne_of_gt ha0
  have h2 : 1 - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt ha1)
  rw [bernFDiv_def, div_self h1, div_self h2]
  ring

/-- Total variation divergence generator `f(t) = |t - 1| / 2` (Lemma 1(1)). -/
noncomputable def tvGenerator (t : ℝ) : ℝ := |t - 1| / 2

/-- Evaluation of `tvGenerator`. -/
@[simp]
theorem tvGenerator_apply (t : ℝ) : tvGenerator t = |t - 1| / 2 := by rfl

/-- Kullback–Leibler divergence generator `f(t) = t * log t` (Lemma 1(2)). -/
noncomputable def klGenerator (t : ℝ) : ℝ := t * Real.log t

/-- Evaluation of `klGenerator`. -/
@[simp]
theorem klGenerator_apply (t : ℝ) : klGenerator t = t * Real.log t := by rfl

/-- Hellinger divergence generator `f(t) = (√t - 1)^2` (Lemma 1(3)). -/
noncomputable def hellingerGenerator (t : ℝ) : ℝ := (Real.sqrt t - 1) ^ 2

/-- Evaluation of `hellingerGenerator`. -/
@[simp]
theorem hellingerGenerator_apply (t : ℝ) : hellingerGenerator t = (Real.sqrt t - 1) ^ 2 := by rfl

/-- Expected Bernoulli $f$-divergence `E[D_f(Bern(η(X)) ‖ Bern(η̂(X)))]` for a covariate
measure `P_X` (Equation (2) null hypothesis functional). -/
noncomputable def expectedBernFDiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (P_X : Measure 𝒳) (η ηHat : 𝒳 → ℝ) : ℝ :=
  ∫ x, bernFDiv f (η x) (ηHat x) ∂P_X

/-- Definitional expansion of `expectedBernFDiv`. -/
theorem expectedBernFDiv_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (P_X : Measure 𝒳) (η ηHat : 𝒳 → ℝ) :
    expectedBernFDiv f P_X η ηHat = ∫ x, bernFDiv f (η x) (ηHat x) ∂P_X := by rfl

/-- Cross-entropy loss `CE(η̂) = -E[η(X) log η̂(X) + (1 - η(X)) log (1 - η̂(X))]`
(Lemma 1(2) of `arXiv:2209.02064v1`). -/
noncomputable def crossEntropyLoss {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η ηHat : 𝒳 → ℝ) : ℝ :=
  -∫ x, (η x * Real.log (ηHat x) + (1 - η x) * Real.log (1 - ηHat x)) ∂P_X

/-- Definitional expansion of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η ηHat : 𝒳 → ℝ) :
    crossEntropyLoss P_X η ηHat =
      -∫ x, (η x * Real.log (ηHat x) + (1 - η x) * Real.log (1 - ηHat x)) ∂P_X := by rfl

/-- Canonical real bilinear pairing `B(s, t) = s * t` used to specialize `TauCeti.subdifferential`
and `TauCeti.fenchelConjugate` to `ℝ`. -/
def realMulPairing : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ

/-- Evaluation of `realMulPairing`. -/
@[simp]
theorem realMulPairing_apply (s t : ℝ) : realMulPairing s t = s * t := by rfl

/-- Real subdifferential `∂f(t)` (Definition 2.2 of `arXiv:2209.02064v1`), expressed via the
canonical `TauCeti.subdifferential`. -/
def realSubdiff (f : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  TauCeti.subdifferential realMulPairing (fun s => (f s : EReal)) t

/-- Membership characterization of `realSubdiff` matching Definition 2.2 verbatim:
`u ∈ ∂f(t) ↔ ∀ s : ℝ, f s - f t ≥ u * (s - t)`. -/
@[simp]
theorem mem_realSubdiff_iff {f : ℝ → ℝ} {t u : ℝ} :
    u ∈ realSubdiff f t ↔ ∀ s : ℝ, u * (s - t) ≤ f s - f t := by
  unfold realSubdiff
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h s
    have hs := h s
    simp only [realMulPairing_apply] at hs
    linarith
  · intro h s
    have hs := h s
    simp only [realMulPairing_apply]
    linarith

/-- Fenchel conjugate dual `f*(t) = sup_{s ∈ ℝ} (s * t - f(s))` (Definition 2.3 of
`arXiv:2209.02064v1`), using the canonical `TauCeti.fenchelConjugate` in `EReal`. -/
noncomputable def realFenchelConj (f : ℝ → ℝ) (t : ℝ) : EReal :=
  TauCeti.fenchelConjugate realMulPairing (fun s => (f s : EReal)) t

/-- Definitional expansion of `realFenchelConj`. -/
theorem realFenchelConj_def (f : ℝ → ℝ) (t : ℝ) :
    realFenchelConj f t = ⨆ s : ℝ, ((s * t : ℝ) : EReal) - (f s : EReal) := by
  unfold realFenchelConj
  rw [TauCeti.fenchelConjugate_apply]
  rfl

/-- Real-valued Fenchel conjugate `f*_ℝ(t) = (realFenchelConj f t).toReal`. -/
noncomputable def realFenchelConjReal (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (realFenchelConj f t).toReal

/-- Definitional expansion of `realFenchelConjReal`. -/
theorem realFenchelConjReal_def (f : ℝ → ℝ) (t : ℝ) :
    realFenchelConjReal f t = (realFenchelConj f t).toReal := by rfl

/-! ### Section 3 & 4: GRASP Sampling Kernel and Conditional Density -/

/-- The conditional density `p_{W|X}(w | x)` of the GRASP randomized variable `W` given `X = x`
(Equation (13) / (19) of `arXiv:2209.02064v1`):
`p_{W|X}(w | x) = (η/η̂) * 1_{[0, η̂)}(w) + ((1 - η)/(1 - η̂)) * 1_{[η̂, 1]}(w)`.
Using half-open `[0, η̂)` and closed `[η̂, 1]` avoids double-counting at the null singleton `{η̂}`
while agreeing a.e. with the paper's closed-interval formula. -/
noncomputable def graspCondDensity (η ηHat : ℝ) (w : ℝ) : ℝ :=
  if w ∈ Ico 0 ηHat then η / ηHat
  else if w ∈ Icc ηHat 1 then (1 - η) / (1 - ηHat)
  else 0

/-- Definitional expansion of `graspCondDensity`. -/
theorem graspCondDensity_def (η ηHat w : ℝ) :
    graspCondDensity η ηHat w =
      if w ∈ Ico 0 ηHat then η / ηHat
      else if w ∈ Icc ηHat 1 then (1 - η) / (1 - ηHat)
      else 0 := by rfl

/-- `graspCondDensity` is non-negative for `η ∈ [0, 1]` and `ηHat ∈ (0, 1)`. -/
theorem graspCondDensity_nonneg {η ηHat : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) (w : ℝ) :
    0 ≤ graspCondDensity η ηHat w := by
  rw [graspCondDensity_def]
  split_ifs
  · exact div_nonneg hη0 hHat0.le
  · exact div_nonneg (sub_nonneg.mpr hη1) (sub_pos.mpr hHat1).le
  · exact le_rfl

/-- `graspCondDensity` is measurable in `w`. -/
theorem measurable_graspCondDensity (η ηHat : ℝ) :
    Measurable (graspCondDensity η ηHat) := by
  unfold graspCondDensity
  exact Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Icc measurable_const measurable_const)

/-- Conditional law `ℒ_{W|X=x}` of the GRASP randomized variable `W` given `X = x` (Equation (2)):
with probability `η(x)`, `W ~ Unif[0, η̂(x)]`; with probability `1 - η(x)`, `W ~ Unif[η̂(x), 1]`. -/
noncomputable def graspCondLaw (η ηHat : ℝ) : Measure ℝ :=
  ENNReal.ofReal η • TauCeti.Probability.uniformMeasure 0 ηHat +
    ENNReal.ofReal (1 - η) • TauCeti.Probability.uniformMeasure ηHat 1

/-- Definitional expansion of `graspCondLaw`. -/
theorem graspCondLaw_def (η ηHat : ℝ) :
    graspCondLaw η ηHat =
      ENNReal.ofReal η • TauCeti.Probability.uniformMeasure 0 ηHat +
        ENNReal.ofReal (1 - η) • TauCeti.Probability.uniformMeasure ηHat 1 := by rfl

/-- For `η ∈ [0, 1]` and `ηHat ∈ (0, 1)`, `graspCondLaw η ηHat` is a probability measure. -/
theorem isProbabilityMeasure_graspCondLaw {η ηHat : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) :
    IsProbabilityMeasure (graspCondLaw η ηHat) := by
  have h1 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hHat0
  have h2 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hHat1
  constructor
  rw [graspCondLaw_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    h1.measure_univ, h2.measure_univ, mul_one, ← ENNReal.ofReal_add hη0 (sub_nonneg.mpr hη1)]
  simp

/-! ### Algorithms 1, 2, 3: Ranks, Labels, Counts, and Bernstein Blocks -/

/-- Rank `R` of a score `t` among `{t, t_1, ..., t_M}` (Algorithms 1 and 3):
`R = 1 + ∑_{i : Fin M} 1_{t ≥ t_i}`, taking values in `{1, ..., M + 1}`. -/
noncomputable def graspRank {M : ℕ} (t : ℝ) (tCounterfeit : Fin M → ℝ) : ℕ :=
  1 + (Finset.univ.filter fun i : Fin M => tCounterfeit i ≤ t).card

/-- Definitional expansion of `graspRank`. -/
theorem graspRank_def {M : ℕ} (t : ℝ) (tCounterfeit : Fin M → ℝ) :
    graspRank t tCounterfeit =
      1 + (Finset.univ.filter fun i : Fin M => tCounterfeit i ≤ t).card := by rfl

/-- `graspRank` lies in `[1, M + 1]`. -/
theorem graspRank_mem_Icc {M : ℕ} (t : ℝ) (tCounterfeit : Fin M → ℝ) :
    1 ≤ graspRank t tCounterfeit ∧ graspRank t tCounterfeit ≤ M + 1 := by
  rw [graspRank_def]
  constructor
  · omega
  · have h := Finset.card_filter_le (Finset.univ : Finset (Fin M)) (fun i => tCounterfeit i ≤ t)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega

/-- Bin label in `Fin L` assigned from rank `R ∈ {1, ..., K * L}` (Algorithms 1 and 3):
label `ℓ : Fin L` (representing `ℓ + 1 ∈ {1, ..., L}`) is assigned when
`ℓ * K + 1 ≤ R ≤ (ℓ + 1) * K`, i.e., `ℓ = (R - 1) / K`. -/
def graspLabelOfRank (K : ℕ) {L : ℕ} (hL : 0 < L) (R : ℕ) : Fin L :=
  ⟨min ((R - 1) / K) (L - 1), by omega⟩

/-- Definitional expansion of `graspLabelOfRank`. -/
theorem graspLabelOfRank_val (K : ℕ) {L : ℕ} (hL : 0 < L) (R : ℕ) :
    (graspLabelOfRank K hL R).val = min ((R - 1) / K) (L - 1) := by rfl

/-- Characterization of `graspLabelOfRank` when `1 ≤ R ≤ K * L`:
`graspLabelOfRank K hL R = ℓ ↔ ℓ.val * K + 1 ≤ R ∧ R ≤ (ℓ.val + 1) * K`. -/
theorem graspLabelOfRank_eq_iff {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {R : ℕ}
    (hR1 : 1 ≤ R) (hR2 : R ≤ K * L) (ℓ : Fin L) :
    graspLabelOfRank K hL R = ℓ ↔ ℓ.val * K + 1 ≤ R ∧ R ≤ (ℓ.val + 1) * K := by
  have hdiv_lt : (R - 1) / K < L := by
    rw [Nat.div_lt_iff_lt_mul hK]
    have : K * L = L * K := mul_comm K L
    omega
  rw [Fin.ext_iff, graspLabelOfRank_val, min_eq_left (by omega)]
  constructor
  · intro h
    have h1 := Nat.div_mul_le_self (R - 1) K
    have h2 := Nat.lt_mul_div_succ (R - 1) hK
    rw [h] at h1 h2
    have hmul : (ℓ.val + 1) * K = K * (ℓ.val + 1) := mul_comm _ _
    omega
  · rintro ⟨h1, h2⟩
    have hge : ℓ.val ≤ (R - 1) / K := by
      rw [Nat.le_div_iff_mul_le hK]
      omega
    have hlt : (R - 1) / K < ℓ.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul hK]
      omega
    omega

/-- Bin label in `Fin L` assigned by Algorithm 2 (simple score `T(x, w) = w`):
`ℓ = min ⌊L * w⌋₊ (L - 1)`, assigning `ℓ` when `ℓ / L ≤ w < (ℓ + 1) / L`
(and `L - 1` at `w = 1`). -/
noncomputable def simpleLabel {L : ℕ} (hL : 0 < L) (w : ℝ) : Fin L :=
  ⟨min ⌊(L : ℝ) * w⌋₊ (L - 1), by omega⟩

/-- Definitional expansion of `simpleLabel`. -/
theorem simpleLabel_val {L : ℕ} (hL : 0 < L) (w : ℝ) :
    (simpleLabel hL w).val = min ⌊(L : ℝ) * w⌋₊ (L - 1) := by rfl

/-- Bin counts `V : Fin L → ℕ` from `n` sample labels `labels : Fin n → Fin L`
(Algorithms 1, 2, 3): `V_ℓ = |{j ∈ Fin n : labels j = ℓ}|`. -/
def labelCounts {n L : ℕ} (labels : Fin n → Fin L) (ℓ : Fin L) : ℕ :=
  (Finset.univ.filter fun j : Fin n => labels j = ℓ).card

/-- Definitional expansion of `labelCounts`. -/
theorem labelCounts_def {n L : ℕ} (labels : Fin n → Fin L) (ℓ : Fin L) :
    labelCounts labels ℓ = (Finset.univ.filter fun j : Fin n => labels j = ℓ).card := by rfl

/-- Total count across all `L` bins equals `n`. -/
theorem sum_labelCounts {n L : ℕ} (labels : Fin n → Fin L) :
    ∑ ℓ : Fin L, labelCounts labels ℓ = n := by
  simp only [labelCounts_def]
  rw [← Finset.card_biUnion]
  · have hEq : Finset.univ.biUnion (fun ℓ : Fin L =>
        Finset.univ.filter fun j : Fin n => labels j = ℓ) = Finset.univ := by
      ext j
      simp
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (hj₁.symm.trans hj₂)

/-- The `j`-th Bernstein basis polynomial of degree `M` (Appendix A.4 / A.8):
`b_j(M, u) = C(M, j) * u^j * (1 - u)^{M - j}` (with `0` for `j > M`). -/
def bernsteinPoly (M j : ℕ) (u : ℝ) : ℝ :=
  (Nat.choose M j : ℝ) * u ^ j * (1 - u) ^ (M - j)

/-- Definitional expansion of `bernsteinPoly`. -/
theorem bernsteinPoly_def (M j : ℕ) (u : ℝ) :
    bernsteinPoly M j u = (Nat.choose M j : ℝ) * u ^ j * (1 - u) ^ (M - j) := by rfl

/-- Bernstein block polynomial `β_ℓ(u) = ∑_{j = K * ℓ}^{K * (ℓ + 1) - 1} b_j(M, u)`
for 0-indexed `ℓ : Fin L` (Appendix A.4, Equation (15)). -/
def bernsteinBlock (K L : ℕ) (ℓ : Fin L) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)), bernsteinPoly (K * L - 1) j u

/-- Definitional expansion of `bernsteinBlock`. -/
theorem bernsteinBlock_def (K L : ℕ) (ℓ : Fin L) (u : ℝ) :
    bernsteinBlock K L ℓ u =
      ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
        bernsteinPoly (K * L - 1) j u := by rfl

/-! ### Section 3.2 & 3.4: Test Statistics, Decision Rules, P-values, and Confidence Intervals -/

/-- Feasible set `𝒰_τ` (Section 3.2 Equation (3) and Section 5):
probability vectors `p : Fin L → ℝ` satisfying `p_ℓ ≥ 0`, `∑_ℓ p_ℓ = 1`, and
`(1 / L) * ∑_ℓ f(L * p_ℓ) ≤ τ`. -/
def fDivBall (f : ℝ → ℝ) (L : ℕ) (τ : ℝ) : Set (Fin L → ℝ) :=
  {p | (∀ ℓ, 0 ≤ p ℓ) ∧ (∑ ℓ, p ℓ = 1) ∧ ((L : ℝ)⁻¹ * ∑ ℓ, f ((L : ℝ) * p ℓ) ≤ τ)}

/-- Membership characterization of `fDivBall`. -/
@[simp]
theorem mem_fDivBall_iff {f : ℝ → ℝ} {L : ℕ} {τ : ℝ} {p : Fin L → ℝ} :
    p ∈ fDivBall f L τ ↔
      (∀ ℓ, 0 ≤ p ℓ) ∧ (∑ ℓ, p ℓ = 1) ∧ ((L : ℝ)⁻¹ * ∑ ℓ, f ((L : ℝ) * p ℓ) ≤ τ) := by
  exact Iff.rfl

/-- Objective function for the finite-sample test statistic `U_τ^finite(V)` (Equation (3)):
`g^finite(p) = (1 / n) * ∑_ℓ (V_ℓ - n * p_ℓ)^2 / (p_ℓ + 1 / L)`. -/
noncomputable def objFinite {L : ℕ} (n : ℕ) (V : Fin L → ℕ) (p : Fin L → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + (L : ℝ)⁻¹)

/-- Definitional expansion of `objFinite`. -/
theorem objFinite_def {L : ℕ} (n : ℕ) (V : Fin L → ℕ) (p : Fin L → ℝ) :
    objFinite n V p =
      (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + (L : ℝ)⁻¹) := by rfl

/-- Objective function for the asymptotic test statistic `U_τ^asym(V)` (Equation (3)):
`g^asym(p) = (1 / n) * ∑_ℓ (V_ℓ - n * p_ℓ)^2 / p_ℓ`. -/
noncomputable def objAsym {L : ℕ} (n : ℕ) (V : Fin L → ℕ) (p : Fin L → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / p ℓ

/-- Definitional expansion of `objAsym`. -/
theorem objAsym_def {L : ℕ} (n : ℕ) (V : Fin L → ℕ) (p : Fin L → ℝ) :
    objAsym n V p =
      (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / p ℓ := by rfl

/-- Strictly positive simplex subset of `fDivBall` used for `U_τ^asym` to guard division by
`p_ℓ = 0` (matching the domain of `objAsym` in Equation (3), where `p_ℓ = 0` with `V_ℓ > 0`
gives `+∞`). -/
def fDivBallPos (f : ℝ → ℝ) (L : ℕ) (τ : ℝ) : Set (Fin L → ℝ) :=
  {p ∈ fDivBall f L τ | ∀ ℓ, 0 < p ℓ}

/-- Membership characterization of `fDivBallPos`. -/
@[simp]
theorem mem_fDivBallPos_iff {f : ℝ → ℝ} {L : ℕ} {τ : ℝ} {p : Fin L → ℝ} :
    p ∈ fDivBallPos f L τ ↔ p ∈ fDivBall f L τ ∧ ∀ ℓ, 0 < p ℓ := by
  exact Iff.rfl

/-- Finite-sample GRASP test statistic `U_τ^finite(V)` (Equation (3) of `arXiv:2209.02064v1`):
`inf_{p ∈ 𝒰_τ} objFinite n V p`. -/
noncomputable def uFinite (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) : ℝ :=
  sInf (objFinite n V '' fDivBall f L τ)

/-- Definitional expansion of `uFinite`. -/
theorem uFinite_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    uFinite f n τ V = sInf (objFinite n V '' fDivBall f L τ) := by rfl

/-- Asymptotic GRASP test statistic `U_τ^asym(V)` (Equation (3) of `arXiv:2209.02064v1`):
`inf_{p ∈ 𝒰_τ, p > 0} objAsym n V p`. -/
noncomputable def uAsym (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) : ℝ :=
  sInf (objAsym n V '' fDivBallPos f L τ)

/-- Definitional expansion of `uAsym`. -/
theorem uAsym_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    uAsym f n τ V = sInf (objAsym n V '' fDivBallPos f L τ) := by rfl

/-- The `(1 - α)` quantile of the chi-squared distribution with `L - 1` degrees of freedom,
`χ^2_{L-1}(1 - α)`, using canonical `TauCeti.Probability.chiSquaredMeasure` and
`MeasureTheory.Measure.quantile`. -/
noncomputable def chiSqQuantile (L : ℕ) (α : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).quantile (1 - α)

/-- Definitional expansion of `chiSqQuantile`. -/
theorem chiSqQuantile_def (L : ℕ) (α : ℝ) :
    chiSqQuantile L α =
      (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).quantile (1 - α) := by rfl

/-- Finite-sample threshold `L + √(2L / α)` (Equation (5) of `arXiv:2209.02064v1`). -/
noncomputable def finiteThreshold (L : ℕ) (α : ℝ) : ℝ :=
  (L : ℝ) + Real.sqrt (2 * (L : ℝ) / α)

/-- Definitional expansion of `finiteThreshold`. -/
theorem finiteThreshold_def (L : ℕ) (α : ℝ) :
    finiteThreshold L α = (L : ℝ) + Real.sqrt (2 * (L : ℝ) / α) := by rfl

/-- Asymptotic decision rule `Φ^asym_{n,L,α,τ}(V) ∈ {0, 1}` (Equation (4)):
rejects (`1`) iff `U_τ^asym(V) ≥ χ^2_{L-1}(1 - α)`. -/
noncomputable def phiAsym (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α τ : ℝ) (V : Fin L → ℕ) : ℕ :=
  if chiSqQuantile L α ≤ uAsym f n τ V then 1 else 0

/-- Definitional expansion of `phiAsym`. -/
theorem phiAsym_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α τ : ℝ) (V : Fin L → ℕ) :
    phiAsym f n α τ V = if chiSqQuantile L α ≤ uAsym f n τ V then 1 else 0 := by rfl

/-- `phiAsym = 1` iff `uAsym ≥ chiSqQuantile`. -/
@[simp]
theorem phiAsym_eq_one_iff (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α τ : ℝ) (V : Fin L → ℕ) :
    phiAsym f n α τ V = 1 ↔ chiSqQuantile L α ≤ uAsym f n τ V := by
  rw [phiAsym_def]; split_ifs with h <;> simp [h]

/-- Finite-sample decision rule `Φ^finite_{n,L,α,τ}(V) ∈ {0, 1}` (Equation (5)):
rejects (`1`) iff `U_τ^finite(V) ≥ L + √(2L / α)`. -/
noncomputable def phiFinite (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α τ : ℝ) (V : Fin L → ℕ) : ℕ :=
  if finiteThreshold L α ≤ uFinite f n τ V then 1 else 0

/-- Definitional expansion of `phiFinite`. -/
theorem phiFinite_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α τ : ℝ) (V : Fin L → ℕ) :
    phiFinite f n α τ V = if finiteThreshold L α ≤ uFinite f n τ V then 1 else 0 := by rfl

/-- `phiFinite = 1` iff `uFinite ≥ finiteThreshold`. -/
@[simp]
theorem phiFinite_eq_one_iff (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α τ : ℝ) (V : Fin L → ℕ) :
    phiFinite f n α τ V = 1 ↔ finiteThreshold L α ≤ uFinite f n τ V := by
  rw [phiFinite_def]; split_ifs with h <;> simp [h]

/-- Finite-sample GRASP $p$-value `p^finite_{n,L,τ}(V)` (Section 3.4 of `arXiv:2209.02064v1`). -/
noncomputable def pValFinite (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) : ℝ :=
  if uFinite f n τ V ≤ (L : ℝ) then 1
  else min 1 (2 * (L : ℝ) / (uFinite f n τ V - (L : ℝ)) ^ 2)

/-- Definitional expansion of `pValFinite`. -/
theorem pValFinite_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    pValFinite f n τ V =
      if uFinite f n τ V ≤ (L : ℝ) then 1
      else min 1 (2 * (L : ℝ) / (uFinite f n τ V - (L : ℝ)) ^ 2) := by rfl

/-- Asymptotic GRASP $p$-value `p^asym_{n,L,τ}(V) = 1 - F_{L-1}(U_τ^asym(V))`
(Section 3.4 of `arXiv:2209.02064v1`). -/
noncomputable def pValAsym (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) : ℝ :=
  1 - cdf (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) (uAsym f n τ V)

/-- Definitional expansion of `pValAsym`. -/
theorem pValAsym_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    pValAsym f n τ V =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ))
        (uAsym f n τ V) := by rfl

/-- Dataset-level CRT $p$-value for testing perfect fit `τ = 0` (Equation (8) of
`arXiv:2209.02064v1`):
`p = (1 + ∑_{j : Fin M} 1_{T(x, w) ≥ T(x, w_j)}) / (M + 1)`. -/
noncomputable def pValCRT {M : ℕ} (t0 : ℝ) (tCounterfeits : Fin M → ℝ) : ℝ :=
  ((1 + (Finset.univ.filter fun j : Fin M => tCounterfeits j ≤ t0).card : ℕ) : ℝ) /
    ((M + 1 : ℕ) : ℝ)

/-- Definitional expansion of `pValCRT`. -/
theorem pValCRT_def {M : ℕ} (t0 : ℝ) (tCounterfeits : Fin M → ℝ) :
    pValCRT t0 tCounterfeits =
      ((1 + (Finset.univ.filter fun j : Fin M => tCounterfeits j ≤ t0).card : ℕ) : ℝ) /
        ((M + 1 : ℕ) : ℝ) := by rfl

/-- One-sided finite-sample confidence lower bound `τ^finite_{n,L,α}(V)` (Proposition 4):
`sup {τ ≥ 0 : U_τ^finite(V) ≥ L + √(2L / α)}` (with `0` when the set is empty). -/
noncomputable def tauFinite (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α : ℝ) (V : Fin L → ℕ) : ℝ :=
  sSup {τ : ℝ | 0 ≤ τ ∧ finiteThreshold L α ≤ uFinite f n τ V}

/-- Definitional expansion of `tauFinite`. -/
theorem tauFinite_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α : ℝ) (V : Fin L → ℕ) :
    tauFinite f n α V = sSup {τ : ℝ | 0 ≤ τ ∧ finiteThreshold L α ≤ uFinite f n τ V} := by rfl

/-- One-sided asymptotic confidence lower bound `τ^asym_{n,L,α}(V)` (Proposition 4):
`sup {τ ≥ 0 : U_τ^asym(V) ≥ χ^2_{L-1}(1 - α)}` (with `0` when the set is empty). -/
noncomputable def tauAsym (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α : ℝ) (V : Fin L → ℕ) : ℝ :=
  sSup {τ : ℝ | 0 ≤ τ ∧ chiSqQuantile L α ≤ uAsym f n τ V}

/-- Definitional expansion of `tauAsym`. -/
theorem tauAsym_def (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (α : ℝ) (V : Fin L → ℕ) :
    tauAsym f n α V = sSup {τ : ℝ | 0 ≤ τ ∧ chiSqQuantile L α ≤ uAsym f n τ V} := by rfl

/-! ### Assumptions 1 & 2 (Conditional and Unconditional CDF / Density Regularity) -/

/-- Assumption 1 of `arXiv:2209.02064v1` (Distribution-free setting):
for each covariate `x ∈ 𝒳`, the conditional distributions of `T(x, W)` and `T(x, W̃)` have
Lebesgue densities `f_o(·; x)` and `f_c(·; x)` (with CDFs `F_o`, `F_c`), and the transformed
distribution on `[0, 1]` with CDF `ω(u; x) = F_o(F_c⁻¹(u; x); x)` is absolutely continuous
with respect to Lebesgue measure on `[0, 1]` with density `ψ(u; x) ≥ 0`. -/
structure DistFreeCdfAssumption (𝒳 : Type*) [MeasurableSpace 𝒳] (P_X : Measure 𝒳) where
  /-- Conditional law of `T(X, W)` given `X = x`. -/
  lawO : 𝒳 → Measure ℝ
  /-- Conditional law of `T(X, W̃)` given `X = x`. -/
  lawC : 𝒳 → Measure ℝ
  /-- Conditional density `f_o(t; x)` of `T(X, W) | X = x`. -/
  fO : 𝒳 → ℝ → ℝ
  /-- Conditional density `f_c(t; x)` of `T(X, W̃) | X = x`. -/
  fC : 𝒳 → ℝ → ℝ
  /-- Density `ψ(u; x)` of the transformed measure `ω(u; x) = F_o(F_c⁻¹(u; x); x)` on `[0, 1]`. -/
  psi : 𝒳 → ℝ → ℝ
  /-- `lawO x` is a probability measure for `P_X`-a.e. `x`. -/
  isProb_lawO : ∀ x, IsProbabilityMeasure (lawO x)
  /-- `lawC x` is a probability measure for `P_X`-a.e. `x`. -/
  isProb_lawC : ∀ x, IsProbabilityMeasure (lawC x)
  /-- `lawO x` has Lebesgue density `fO x`. -/
  lawO_eq_withDensity : ∀ x, lawO x = volume.withDensity (fun t => ENNReal.ofReal (fO x t))
  /-- `lawC x` has Lebesgue density `fC x`. -/
  lawC_eq_withDensity : ∀ x, lawC x = volume.withDensity (fun t => ENNReal.ofReal (fC x t))
  /-- Nonnegativity of `fO`. -/
  fO_nonneg : ∀ x t, 0 ≤ fO x t
  /-- Nonnegativity of `fC`. -/
  fC_nonneg : ∀ x t, 0 ≤ fC x t
  /-- Measurability of `fO x`. -/
  measurable_fO : ∀ x, Measurable (fO x)
  /-- Measurability of `fC x`. -/
  measurable_fC : ∀ x, Measurable (fC x)
  /-- Nonnegativity of `ψ`. -/
  psi_nonneg : ∀ x u, 0 ≤ psi x u
  /-- Joint measurability of `ψ`. -/
  measurable_psi : Measurable (Function.uncurry psi)
  /-- The pushforward of `lawO x` by `cdf (lawC x)` has density `ψ(·; x)` on `[0, 1]`:
  `lawO x` pushed forward by `F_c(·; x)` equals `(volume.restrict (Icc 0 1)).withDensity ψ`. -/
  map_cdf_lawO : ∀ x, (lawO x).map (cdf (lawC x)) =
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (psi x u))
  /-- Absolute continuity `lawO x ≪ lawC x` for each `x`. -/
  ac_lawO_lawC : ∀ x, lawO x ≪ lawC x
  /-- Change-of-variables / Radon–Nikodym link: `ψ(F_c(t; x); x) = f_o(t; x) / f_c(t; x)`
  for `lawC x`-a.e. `t`. -/
  psi_comp_cdf_ae : ∀ x, (fun t => psi x (cdf (lawC x) t)) =ᵐ[lawC x]
    (fun t => fO x t / fC x t)

/-- Assumption 2 of `arXiv:2209.02064v1` (Model-X setting):
unconditional version of Assumption 1 for `T(X, W)` and `T(X̃, W̃)`. -/
structure ModelXCdfAssumption where
  /-- Unconditional law of `T(X, W)`. -/
  lawO : Measure ℝ
  /-- Unconditional law of `T(X̃, W̃)`. -/
  lawC : Measure ℝ
  /-- Density `f_o(t)` of `T(X, W)`. -/
  fO : ℝ → ℝ
  /-- Density `f_c(t)` of `T(X̃, W̃)`. -/
  fC : ℝ → ℝ
  /-- Density `ψ(u)` of `ω(u) = F_o(F_c⁻¹(u))` on `[0, 1]`. -/
  psi : ℝ → ℝ
  /-- `lawO` is a probability measure. -/
  isProb_lawO : IsProbabilityMeasure lawO
  /-- `lawC` is a probability measure. -/
  isProb_lawC : IsProbabilityMeasure lawC
  /-- `lawO` has Lebesgue density `fO`. -/
  lawO_eq_withDensity : lawO = volume.withDensity (fun t => ENNReal.ofReal (fO t))
  /-- `lawC` has Lebesgue density `fC`. -/
  lawC_eq_withDensity : lawC = volume.withDensity (fun t => ENNReal.ofReal (fC t))
  /-- Nonnegativity of `fO`. -/
  fO_nonneg : ∀ t, 0 ≤ fO t
  /-- Nonnegativity of `fC`. -/
  fC_nonneg : ∀ t, 0 ≤ fC t
  /-- Measurability of `fO`. -/
  measurable_fO : Measurable fO
  /-- Measurability of `fC`. -/
  measurable_fC : Measurable fC
  /-- Nonnegativity of `ψ`. -/
  psi_nonneg : ∀ u, 0 ≤ psi u
  /-- Measurability of `ψ`. -/
  measurable_psi : Measurable psi
  /-- Pushforward of `lawO` by `cdf lawC` has density `ψ` on `[0, 1]`. -/
  map_cdf_lawO : lawO.map (cdf lawC) =
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (psi u))
  /-- Absolute continuity `lawO ≪ lawC`. -/
  ac_lawO_lawC : lawO ≪ lawC
  /-- Radon–Nikodym link: `ψ(F_c(t)) = f_o(t) / f_c(t)` for `lawC`-a.e. `t`. -/
  psi_comp_cdf_ae : (fun t => psi (cdf lawC t)) =ᵐ[lawC] (fun t => fO t / fC t)

/-- Conditional bin probabilities `p_ℓ` in the distribution-free setting under Assumption 1
(Equation (14) of `arXiv:2209.02064v1`):
`p_ℓ = E_X[∫_0^1 β_ℓ(u) ψ(u; X) du]`. -/
noncomputable def distFreeBinProb {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    (A : DistFreeCdfAssumption 𝒳 P_X) (K L : ℕ) (ℓ : Fin L) : ℝ :=
  ∫ x, (∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi x u) ∂P_X

/-- Definitional expansion of `distFreeBinProb`. -/
theorem distFreeBinProb_def {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    (A : DistFreeCdfAssumption 𝒳 P_X) (K L : ℕ) (ℓ : Fin L) :
    distFreeBinProb A K L ℓ =
      ∫ x, (∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi x u) ∂P_X := by rfl

/-- Unconditional bin probabilities `p_ℓ` in the Model-X setting under Assumption 2
(Equation (26) of `arXiv:2209.02064v1`):
`p_ℓ = ∫_0^1 β_ℓ(u) ψ(u) du`. -/
noncomputable def modelXBinProb (A : ModelXCdfAssumption) (K L : ℕ) (ℓ : Fin L) : ℝ :=
  ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi u

/-- Definitional expansion of `modelXBinProb`. -/
theorem modelXBinProb_def (A : ModelXCdfAssumption) (K L : ℕ) (ℓ : Fin L) :
    modelXBinProb A K L ℓ = ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi u := by rfl

/-- The dual objective `λ * τ + η + (λ / L) * ∑_ℓ f*((-η - x_ℓ) / λ)` from Proposition 10
(Section 5 of `arXiv:2209.02064v1`). -/
noncomputable def linearMinDualObj (f : ℝ → ℝ) {L : ℕ} (x : Fin L → ℝ) (τ lam eta : ℝ) : EReal :=
  ((lam * τ + eta : ℝ) : EReal) +
    ((lam / (L : ℝ) : ℝ) : EReal) * ∑ ℓ : Fin L, realFenchelConj f ((-eta - x ℓ) / lam)

/-- Definitional expansion of `linearMinDualObj`. -/
theorem linearMinDualObj_def (f : ℝ → ℝ) {L : ℕ} (x : Fin L → ℝ) (τ lam eta : ℝ) :
    linearMinDualObj f x τ lam eta =
      ((lam * τ + eta : ℝ) : EReal) +
        ((lam / (L : ℝ) : ℝ) : EReal) * ∑ ℓ : Fin L, realFenchelConj f ((-eta - x ℓ) / lam) := by
  rfl

/-- One Frank–Wolfe conditional gradient step `p_{t+1} = γ * q + (1 - γ) * p` (Equation (11)). -/
def frankWolfeStep {L : ℕ} (γ : ℝ) (p q : Fin L → ℝ) : Fin L → ℝ :=
  fun ℓ => γ * q ℓ + (1 - γ) * p ℓ

/-- Evaluation of `frankWolfeStep`. -/
@[simp]
theorem frankWolfeStep_apply {L : ℕ} (γ : ℝ) (p q : Fin L → ℝ) (ℓ : Fin L) :
    frankWolfeStep γ p q ℓ = γ * q ℓ + (1 - γ) * p ℓ := by rfl

end

end Papers.arxiv_2209_02064
