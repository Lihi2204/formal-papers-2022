module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Simon Lacoste-Julien,
   Nicolas Loizou, "Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants
   and Convergence to Exact Solution", arXiv:2205.04583, https://arxiv.org/abs/2205.04583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04583.Defs

import Mathlib.Analysis.Convex.Jensen

/-!
# Convergence of SGD with Exact and Lower-Bounded Stochastic Polyak Stepsizes

This module formalizes the stepsize definitions, one-step Fejér-type inequalities, and expected
convergence rates under standard Lean axioms for Stochastic Gradient Descent equipped with
`SPS_max` and its lower-bounded variant `SPS_max^l`.

## Main declarations

* `Papers.arxiv_2205_04583.maxSmooth`: maximum component smoothness constant `max_i L_i`.
* `Papers.arxiv_2205_04583.spsMaxLBStepsize`, `Papers.arxiv_2205_04583.spsMaxLBStep`,
  `Papers.arxiv_2205_04583.spsMaxLBIter`: stepsize, single-step update, and iterate sequence
  for `SPS_max^l`.
* `Papers.arxiv_2205_04583.spsMaxStepsize`, `Papers.arxiv_2205_04583.spsMaxStep`,
  `Papers.arxiv_2205_04583.spsMaxIter`: specialization to exact mini-batch infima
  `lStar S = iInf (batchObj f S)`.
* `Papers.arxiv_2205_04583.cesaroIter`: Cesàro average iterate `K⁻¹ • ∑ k < K, x k`.
* `Papers.arxiv_2205_04583.norm_spsMaxLBStep_sub_sq_le`,
  `Papers.arxiv_2205_04583.norm_spsMaxLBStep_sub_sq_le_of_strongConvexOn`: unconditional
  pointwise one-step inequalities in the convex and strongly convex regimes.
* `Papers.arxiv_2205_04583.spsMaxLB_convex_rate`,
  `Papers.arxiv_2205_04583.spsMaxLB_stronglyConvex_rate`: `O(1 / K)` Cesàro suboptimality and
  linear contraction to a neighborhood for `SPS_max^l`.
* `Papers.arxiv_2205_04583.spsMax_convex_rate`,
  `Papers.arxiv_2205_04583.spsMax_stronglyConvex_rate`,
  `Papers.arxiv_2205_04583.spsMaxLB_nonneg_convex_rate`,
  `Papers.arxiv_2205_04583.spsMaxLB_nonneg_stronglyConvex_rate`: specializations to exact
  `SPS_max` and nonnegative losses with `lStar = 0`.

## Source correspondence

* , , Remark 1, `\tag{SPS$_{\max}^\ell$}`,
  , , and Section  in
  `neurips_2022.tex` (`arXiv:2205.04583v5`).

## Formalization Notes

None in these sections.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2205_04583

/-! ### Maximum smoothness, stepsize operators, and Cesàro averages -/

section Definitions

/-- Maximum smoothness constant `max_{i : Fin n} L_i` for a nonempty family (`0 < n`). -/
def maxSmooth {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L

/-- Defining formula for `Papers.arxiv_2205_04583.maxSmooth`. -/
theorem maxSmooth_def {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    maxSmooth hn L = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L := rfl

/-- Componentwise upper bound `L i ≤ maxSmooth hn L`. -/
theorem le_maxSmooth {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) (i : Fin n) :
    L i ≤ maxSmooth hn L :=
  Finset.le_sup' L (Finset.mem_univ i)

/-- Positivity of `maxSmooth hn L` when every component smoothness constant is positive. -/
theorem maxSmooth_pos {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) :
    0 < maxSmooth hn L :=
  (hL ⟨0, hn⟩).trans_le (le_maxSmooth hn L ⟨0, hn⟩)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- Lower-bounded stochastic Polyak stepsize `min ((f_S x - lStar S) / (c * ‖∇f_S x‖^2)) γ_b`,
returning `0` when `∇f_S x = 0`. -/
noncomputable def spsMaxLBStepsize (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) : ℝ :=
  TauCeti.spsStepsize c γ_b (lStar S) (batchObj f S) (batchGrad g S x) x

/-- Defining formula for `Papers.arxiv_2205_04583.spsMaxLBStepsize`. -/
theorem spsMaxLBStepsize_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) :
    spsMaxLBStepsize f g lStar c γ_b S x =
      TauCeti.spsStepsize c γ_b (lStar S) (batchObj f S) (batchGrad g S x) x := rfl

/-- When the mini-batch gradient vanishes, `spsMaxLBStepsize` vanishes. -/
@[simp, grind =]
theorem spsMaxLBStepsize_zero_grad (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) {x : H}
    (hg : batchGrad g S x = 0) :
    spsMaxLBStepsize f g lStar c γ_b S x = 0 := by
  rw [spsMaxLBStepsize_def, hg, TauCeti.spsStepsize_zero_grad]

/-- Single-step update of SGD with `spsMaxLBStepsize`. -/
noncomputable def spsMaxLBStep (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) : H :=
  TauCeti.spsStep c γ_b (lStar S) (batchObj f S) (batchGrad g S x) x

/-- Defining formula for `Papers.arxiv_2205_04583.spsMaxLBStep`. -/
theorem spsMaxLBStep_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) :
    spsMaxLBStep f g lStar c γ_b S x =
      TauCeti.spsStep c γ_b (lStar S) (batchObj f S) (batchGrad g S x) x := rfl

/-- Explicit vector-difference form of `spsMaxLBStep`. -/
theorem spsMaxLBStep_eq_sub (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) :
    spsMaxLBStep f g lStar c γ_b S x =
      x - spsMaxLBStepsize f g lStar c γ_b S x • batchGrad g S x := rfl

/-- When the mini-batch gradient vanishes, `spsMaxLBStep` leaves `x` unchanged. -/
@[simp, grind =]
theorem spsMaxLBStep_zero_grad (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (S : Finset (Fin n)) {x : H}
    (hg : batchGrad g S x = 0) :
    spsMaxLBStep f g lStar c γ_b S x = x := by
  rw [spsMaxLBStep_def, hg, TauCeti.spsStep_zero_grad]

/-- Iterate sequence generated by SGD with `spsMaxLBStepsize` along mini-batch sequence `ω`. -/
noncomputable def spsMaxLBIter (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) : H :=
  Nat.rec x₀ (fun j x ↦ spsMaxLBStep f g lStar c γ_b (ω j) x) k

/-- Defining formula for `Papers.arxiv_2205_04583.spsMaxLBIter`. -/
theorem spsMaxLBIter_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    spsMaxLBIter f g lStar c γ_b x₀ ω k =
      Nat.rec x₀ (fun j x ↦ spsMaxLBStep f g lStar c γ_b (ω j) x) k := rfl

/-- Initial iterate of `spsMaxLBIter`. -/
@[simp, grind =]
theorem spsMaxLBIter_zero (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) :
    spsMaxLBIter f g lStar c γ_b x₀ ω 0 = x₀ := rfl

/-- Recursive step of `spsMaxLBIter`. -/
@[simp, grind =]
theorem spsMaxLBIter_succ (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    spsMaxLBIter f g lStar c γ_b x₀ ω (k + 1) =
      spsMaxLBStep f g lStar c γ_b (ω k) (spsMaxLBIter f g lStar c γ_b x₀ ω k) := rfl

/-- Exact stochastic Polyak stepsize `SPS_max` using `lStar S = iInf (batchObj f S)`. -/
noncomputable def spsMaxStepsize (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) : ℝ :=
  spsMaxLBStepsize f g (fun T ↦ iInf (batchObj f T)) c γ_b S x

/-- Defining formula for `Papers.arxiv_2205_04583.spsMaxStepsize`. -/
theorem spsMaxStepsize_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) :
    spsMaxStepsize f g c γ_b S x =
      spsMaxLBStepsize f g (fun T ↦ iInf (batchObj f T)) c γ_b S x := rfl

/-- Single-step update of SGD with `SPS_max`. -/
noncomputable def spsMaxStep (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) : H :=
  spsMaxLBStep f g (fun T ↦ iInf (batchObj f T)) c γ_b S x

/-- Defining formula for `Papers.arxiv_2205_04583.spsMaxStep`. -/
theorem spsMaxStep_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (S : Finset (Fin n)) (x : H) :
    spsMaxStep f g c γ_b S x =
      spsMaxLBStep f g (fun T ↦ iInf (batchObj f T)) c γ_b S x := rfl

/-- Iterate sequence generated by SGD with `SPS_max`. -/
noncomputable def spsMaxIter (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) : H :=
  spsMaxLBIter f g (fun T ↦ iInf (batchObj f T)) c γ_b x₀ ω k

/-- Defining formula for `Papers.arxiv_2205_04583.spsMaxIter`. -/
theorem spsMaxIter_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    spsMaxIter f g c γ_b x₀ ω k =
      spsMaxLBIter f g (fun T ↦ iInf (batchObj f T)) c γ_b x₀ ω k := rfl

/-- Initial iterate of `spsMaxIter`. -/
@[simp, grind =]
theorem spsMaxIter_zero (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) :
    spsMaxIter f g c γ_b x₀ ω 0 = x₀ := rfl

/-- Recursive step of `spsMaxIter`. -/
@[simp, grind =]
theorem spsMaxIter_succ (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    spsMaxIter f g c γ_b x₀ ω (k + 1) =
      spsMaxStep f g c γ_b (ω k) (spsMaxIter f g c γ_b x₀ ω k) := rfl

/-- Cesàro average iterate `K⁻¹ • ∑ k ∈ Finset.range K, x k`. -/
noncomputable def cesaroIter {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) (K : ℕ) : E :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x k

/-- Defining formula for `Papers.arxiv_2205_04583.cesaroIter`. -/
theorem cesaroIter_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) (K : ℕ) :
    cesaroIter x K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x k := rfl

/-- At horizon `0`, `cesaroIter` vanishes. -/
@[simp, grind =]
theorem cesaroIter_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : ℕ → E) :
    cesaroIter x 0 = 0 := by
  simp [cesaroIter_def]

/-- At horizon `1`, `cesaroIter x 1` equals `x 0`. -/
@[simp, grind =]
theorem cesaroIter_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : ℕ → E) :
    cesaroIter x 1 = x 0 := by
  simp [cesaroIter_def]

/-- The `k`-th iterate `spsMaxLBIter ... ω k` depends only on batches strictly before time `k`. -/
theorem dependsOnlyBefore_spsMaxLBIter (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ spsMaxLBIter f g lStar c γ_b x₀ ω k) := by
  let F : ℕ → (ℕ → Finset (Fin n)) → H :=
    Nat.rec (motive := fun _ ↦ (ℕ → Finset (Fin n)) → H) (fun _ ↦ x₀)
      (fun j prev ω ↦ spsMaxLBStep f g lStar c γ_b (ω j) (prev ω))
  have heq : (fun ω ↦ spsMaxLBIter f g lStar c γ_b x₀ ω k) = F k := by
    ext ω
    induction k with
    | zero => rfl
    | succ j ih => exact congrArg (spsMaxLBStep f g lStar c γ_b (ω j)) ih
  rw [heq]
  exact dependsOnlyBefore_iterate x₀ (fun (_ : ℕ) x S ↦ spsMaxLBStep f g lStar c γ_b S x) k

/-- The `k`-th iterate `spsMaxIter ... ω k` depends only on batches strictly before time `k`. -/
theorem dependsOnlyBefore_spsMaxIter (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (c γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ spsMaxIter f g c γ_b x₀ ω k) :=
  dependsOnlyBefore_spsMaxLBIter f g (fun T ↦ iInf (batchObj f T)) c γ_b x₀ k

end Definitions

/-! ### One-step and multi-step convergence for `SPS_max^l` -/

section LowerBoundConvergence

private lemma dependsOnlyBefore_finset_sum {Ω₀ E : Type*} [AddCommMonoid E]
    {ι : Type*} (s : Finset ι) (K : ℕ) (X : ι → (ℕ → Ω₀) → E)
    (hX : ∀ i ∈ s, dependsOnlyBefore K (X i)) :
    dependsOnlyBefore K (fun ω ↦ ∑ i ∈ s, X i ω) := by
  intro ω₁ ω₂ hω
  exact Finset.sum_congr rfl fun i hi ↦ hX i hi ω₁ ω₂ hω

private lemma dependsOnlyBefore_cesaroIter {Ω₀ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → (ℕ → Ω₀) → E) (K : ℕ) (hX : ∀ k < K, dependsOnlyBefore k (X k)) :
    dependsOnlyBefore K (fun ω ↦ cesaroIter (fun k ↦ X k ω) K) := by
  have hsum : dependsOnlyBefore K (fun ω ↦ ∑ k ∈ Finset.range K, X k ω) :=
    dependsOnlyBefore_finset_sum (Finset.range K) K X
      fun k hk ↦ (hX k (Finset.mem_range.1 hk)).mono (Finset.mem_range.1 hk).le
  exact hsum.comp ((K : ℝ)⁻¹ • ·)

/-- Unconditional pointwise one-step inequality for `spsMaxLBStep` in the convex regime. -/
theorem norm_spsMaxLBStep_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (_hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {S : Finset (Fin n)} (hS : S ∈ batchFinset n B)
    (hlStar : ∀ y, lStar S ≤ batchObj f S y) (x xStar : H) :
    ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        (2 - 1 / c) * min (1 / (2 * c * maxSmooth hn L)) γ_b *
          (batchObj f S x - batchObj f S xStar) +
        2 * γ_b * (batchObj f S xStar - lStar S) := by
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  set fS := batchObj f S
  set gS := batchGrad g S
  have hS_ne : S.Nonempty := nonempty_of_mem_batchFinset hB1 hS
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc_pos : 0 < c := by linarith
  have h2c : 0 ≤ 2 - 1 / c := by
    rw [sub_nonneg, div_le_iff₀ hc_pos]
    linarith
  have hα_nonneg : 0 ≤ α := le_min (by positivity) hγb.le
  have hfS_conv : ConvexOn ℝ univ fS :=
    convexOn_univ_batchObj f S fun i _ ↦ hf i
  have hfS_smooth : TauCeti.HasLipschitzGrad (maxSmooth hn L) fS gS :=
    hasLipschitzGrad_batchObj f g hS_ne fun i _ ↦ (hsmooth i).mono (le_maxSmooth hn L i)
  have hconv : fS x + ⟪gS x, xStar - x⟫_ℝ ≤ fS xStar :=
    hfS_conv.add_inner_le_of_hasFDerivAt (hfS_smooth.hasFDerivAt x) xStar
  have hinner : fS x - fS xStar ≤ ⟪gS x, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv
    linarith
  rcases eq_or_ne (gS x) 0 with hgx | hgx
  · have hstep : spsMaxLBStep f g lStar c γ_b S x = x :=
      spsMaxLBStep_zero_grad f g lStar c γ_b S hgx
    rw [hstep]
    rw [hgx, inner_zero_left] at hinner
    have h1 : (2 - 1 / c) * α * (fS x - fS xStar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2c hα_nonneg) (by linarith)
    have h2 : 0 ≤ 2 * γ_b * (fS xStar - lStar S) :=
      mul_nonneg (mul_nonneg zero_le_two hγb.le) (by linarith [hlStar x])
    linarith
  · set γ := spsMaxLBStepsize f g lStar c γ_b S x
    have hγ_nonneg : 0 ≤ γ :=
      TauCeti.spsStepsize_nonneg (gS x) hc_pos.le hγb.le (hlStar x)
    have hγ_le_γb : γ ≤ γ_b :=
      TauCeti.spsStepsize_le_cap c (lStar S) fS (gS x) x hγb.le
    have hself : ‖gS x‖ ^ 2 ≤ 2 * maxSmooth hn L * (fS x - lStar S) :=
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLmax
        (hfS_smooth.apply_le_add_inner_add_div_norm_sq x) hlStar
    have hα_le_γ : α ≤ γ :=
      TauCeti.min_le_spsStepsize_of_ne_zero γ_b hLmax hc_pos hself hgx
    have hexp : ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * γ * ⟪gS x, x - xStar⟫_ℝ + γ ^ 2 * ‖gS x‖ ^ 2 :=
      TauCeti.norm_sub_smul_sub_sq x xStar (gS x) γ
    have h2γ : 2 * γ * (fS x - fS xStar) ≤ 2 * γ * ⟪gS x, x - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hγ_nonneg)
    have hγ_sq : γ ^ 2 * ‖gS x‖ ^ 2 ≤ (γ / c) * (fS x - lStar S) := by
      rw [sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (TauCeti.spsStepsize_mul_norm_sq_le γ_b (gS x) hc_pos (hlStar x)) hγ_nonneg).trans_eq
        (by ring)
    have h_alg1 : -2 * γ * (fS x - fS xStar) + (γ / c) * (fS x - lStar S) =
        -γ * (2 - 1 / c) * (fS x - lStar S) + 2 * γ * (fS xStar - lStar S) := by
      ring
    have h_mono1 : α * (2 - 1 / c) * (fS x - lStar S) ≤
        γ * (2 - 1 / c) * (fS x - lStar S) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hα_le_γ h2c) (sub_nonneg.2 (hlStar x))
    have h_mono2 : 2 * γ * (fS xStar - lStar S) ≤ 2 * γ_b * (fS xStar - lStar S) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγ_le_γb zero_le_two) (sub_nonneg.2 (hlStar xStar))
    have h_alg2 : -α * (2 - 1 / c) * (fS x - lStar S) =
        -(2 - 1 / c) * α * (fS x - fS xStar) - (2 - 1 / c) * α * (fS xStar - lStar S) := by
      ring
    have h_drop : 0 ≤ (2 - 1 / c) * α * (fS xStar - lStar S) :=
      mul_nonneg (mul_nonneg h2c hα_nonneg) (sub_nonneg.2 (hlStar xStar))
    linarith

/-- Unconditional pointwise one-step inequality for `spsMaxLBStep` in the strongly convex
regime. -/
theorem norm_spsMaxLBStep_sub_sq_le_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (_hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b μ : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (_hμ : 0 < μ)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (_hstrong : StrongConvexOn univ μ (fullObj f))
    {S : Finset (Fin n)} (hS : S ∈ batchFinset n B)
    (hlStar : ∀ y, lStar S ≤ batchObj f S y) (x xStar : H) :
    ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 +
        2 * min (1 / (2 * c * maxSmooth hn L)) γ_b *
          (-⟪x - xStar, batchGrad g S x⟫_ℝ + batchObj f S x - batchObj f S xStar) +
        2 * γ_b * (batchObj f S xStar - lStar S) := by
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  set fS := batchObj f S
  set gS := batchGrad g S
  have hS_ne : S.Nonempty := nonempty_of_mem_batchFinset hB1 hS
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc_pos : 0 < c := by linarith
  have hα_nonneg : 0 ≤ α := le_min (by positivity) hγb.le
  have hα_le_γb : α ≤ γ_b := min_le_right _ _
  have hfS_conv : ConvexOn ℝ univ fS :=
    convexOn_univ_batchObj f S fun i _ ↦ hf i
  have hfS_smooth : TauCeti.HasLipschitzGrad (maxSmooth hn L) fS gS :=
    hasLipschitzGrad_batchObj f g hS_ne fun i _ ↦ (hsmooth i).mono (le_maxSmooth hn L i)
  have hconv : fS x + ⟪gS x, xStar - x⟫_ℝ ≤ fS xStar :=
    hfS_conv.add_inner_le_of_hasFDerivAt (hfS_smooth.hasFDerivAt x) xStar
  have htan : -⟪x - xStar, gS x⟫_ℝ + fS x - fS xStar ≤ 0 := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, real_inner_comm] at hconv
    linarith
  rcases eq_or_ne (gS x) 0 with hgx | hgx
  · have hstep : spsMaxLBStep f g lStar c γ_b S x = x :=
      spsMaxLBStep_zero_grad f g lStar c γ_b S hgx
    rw [hstep]
    have hfx_le : fS x ≤ fS xStar := by
      simpa [hgx] using htan
    have hgap1 : α * (fS xStar - fS x) ≤ γ_b * (fS xStar - fS x) :=
      mul_le_mul_of_nonneg_right hα_le_γb (sub_nonneg.2 hfx_le)
    have hgap2 : γ_b * (fS xStar - fS x) ≤ γ_b * (fS xStar - lStar S) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hlStar x) (fS xStar)) hγb.le
    have htail : 0 ≤ 2 * α * (-⟪x - xStar, gS x⟫_ℝ + fS x - fS xStar) +
        2 * γ_b * (fS xStar - lStar S) := by
      rw [hgx, inner_zero_right, neg_zero, zero_add]
      linarith
    linarith
  · set γ := spsMaxLBStepsize f g lStar c γ_b S x
    have hγ_nonneg : 0 ≤ γ :=
      TauCeti.spsStepsize_nonneg (gS x) hc_pos.le hγb.le (hlStar x)
    have hγ_le_γb : γ ≤ γ_b :=
      TauCeti.spsStepsize_le_cap c (lStar S) fS (gS x) x hγb.le
    have hself : ‖gS x‖ ^ 2 ≤ 2 * maxSmooth hn L * (fS x - lStar S) :=
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLmax
        (hfS_smooth.apply_le_add_inner_add_div_norm_sq x) hlStar
    have hα_le_γ : α ≤ γ :=
      TauCeti.min_le_spsStepsize_of_ne_zero γ_b hLmax hc_pos hself hgx
    have hexp : ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * γ * ⟪gS x, x - xStar⟫_ℝ + γ ^ 2 * ‖gS x‖ ^ 2 :=
      TauCeti.norm_sub_smul_sub_sq x xStar (gS x) γ
    have hγ_sq : γ ^ 2 * ‖gS x‖ ^ 2 ≤ 2 * γ * (fS x - lStar S) := by
      have h1 : γ ^ 2 * ‖gS x‖ ^ 2 ≤ γ * ((fS x - lStar S) / c) := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (TauCeti.spsStepsize_mul_norm_sq_le γ_b (gS x) hc_pos (hlStar x)) hγ_nonneg
      have hinv : 1 / c ≤ 2 := by
        rw [div_le_iff₀ hc_pos]
        linarith
      have h2 : γ * ((fS x - lStar S) / c) ≤ 2 * γ * (fS x - lStar S) := by
        rw [show γ * ((fS x - lStar S) / c) = (1 / c) * (γ * (fS x - lStar S)) by ring,
          show 2 * γ * (fS x - lStar S) = 2 * (γ * (fS x - lStar S)) by ring]
        exact mul_le_mul_of_nonneg_right hinv (mul_nonneg hγ_nonneg (sub_nonneg.2 (hlStar x)))
      exact h1.trans h2
    have h_alg : -2 * γ * ⟪gS x, x - xStar⟫_ℝ + 2 * γ * (fS x - lStar S) =
        2 * γ * (-⟪x - xStar, gS x⟫_ℝ + fS x - fS xStar) + 2 * γ * (fS xStar - lStar S) := by
      rw [real_inner_comm]
      ring
    have h_mono1 : 2 * γ * (-⟪x - xStar, gS x⟫_ℝ + fS x - fS xStar) ≤
        2 * α * (-⟪x - xStar, gS x⟫_ℝ + fS x - fS xStar) := by
      have hdiff : (2 * (γ - α)) * (-⟪x - xStar, gS x⟫_ℝ + fS x - fS xStar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (sub_nonneg.2 hα_le_γ)) htan
      linarith
    have h_mono2 : 2 * γ * (fS xStar - lStar S) ≤ 2 * γ_b * (fS xStar - lStar S) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγ_le_γb zero_le_two) (sub_nonneg.2 (hlStar xStar))
    linarith

private lemma expected_norm_spsMaxLBStep_sub_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x xStar : H) :
    (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        (2 - 1 / c) * min (1 / (2 * c * maxSmooth hn L)) γ_b *
          (fullObj f x - fullObj f xStar) +
        2 * γ_b * sigmaHatSq f lStar xStar B := by
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  have hch_pos : (0 : ℝ) < (Nat.choose n B : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hBn)
  have hinv_nonneg : (0 : ℝ) ≤ (Nat.choose n B : ℝ)⁻¹ := inv_nonneg.2 hch_pos.le
  have hsum : (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 ≤
      (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B,
          (‖x - xStar‖ ^ 2 - (2 - 1 / c) * α * (batchObj f S x - batchObj f S xStar) +
            2 * γ_b * (batchObj f S xStar - lStar S)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ ?_) hinv_nonneg
    exact norm_spsMaxLBStep_sub_sq_le hn hB1 hBn lStar hc hγb hL hf hsmooth hS
      (hlStar S hS) x xStar
  refine hsum.trans_eq ?_
  have hcard : ((batchFinset n B).card : ℝ) = (Nat.choose n B : ℝ) := by
    rw [card_batchFinset]
  have hinv_cancel : (Nat.choose n B : ℝ)⁻¹ * ((Nat.choose n B : ℝ) * ‖x - xStar‖ ^ 2) =
      ‖x - xStar‖ ^ 2 := by
    have hne : (Nat.choose n B : ℝ) ≠ 0 := hch_pos.ne'
    field_simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    mul_add, mul_sub, hinv_cancel, ← Finset.mul_sum,
    mul_left_comm (Nat.choose n B : ℝ)⁻¹ ((2 - 1 / c) * α), Finset.sum_sub_distrib,
    mul_sub, batchObj_powersetCard_eq f hB1 hBn x, batchObj_powersetCard_eq f hB1 hBn xStar,
    ← Finset.mul_sum, mul_left_comm (Nat.choose n B : ℝ)⁻¹ (2 * γ_b), ← sigmaHatSq_def]

private lemma integrable_sum_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sub_mul_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (c d : ℝ) :
    ∫ ω, (f ω - c * g ω + d) ∂μ = (∫ ω, f ω ∂μ) - c * (∫ ω, g ω ∂μ) + d := by
  have h1 : ∫ ω, (f ω - c * g ω + d) ∂μ =
      (∫ ω, (f ω - c * g ω) ∂μ) + ∫ _ω, d ∂μ :=
    integral_add (hf.sub (hg.const_mul c)) (integrable_const d)
  have h2 : ∫ ω, (f ω - c * g ω) ∂μ = (∫ ω, f ω ∂μ) - ∫ ω, c * g ω ∂μ :=
    integral_sub hf (hg.const_mul c)
  have h3 : ∫ ω, c * g ω ∂μ = c * ∫ ω, g ω ∂μ :=
    integral_const_mul c g
  have h4 : ∫ _ω : Ω, d ∂μ = d := by simp
  linarith

/-- General convex convergence rate for `SPS_max^l` for any scale parameter `1 / 2 < c`. -/
theorem spsMaxLB_convex_rate_of_half_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b : ℝ} (hc : 1 / 2 < c) (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) :
    ∫ ω, (fullObj f (cesaroIter (fun k ↦ spsMaxLBIter f g lStar c γ_b x₀ ω k) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      ‖x₀ - xStar‖ ^ 2 /
          ((2 - 1 / c) * min (1 / (2 * c * maxSmooth hn L)) γ_b * K) +
        2 * γ_b * sigmaHatSq f lStar xStar B /
          ((2 - 1 / c) * min (1 / (2 * c * maxSmooth hn L)) γ_b) := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  set C := (2 - 1 / c) * α
  set μ_meas := iidBatchMeasure n B
  let X : ℕ → (ℕ → Finset (Fin n)) → H :=
    fun k ω ↦ spsMaxLBIter f g lStar c γ_b x₀ ω k
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc_pos : 0 < c := by linarith
  have h2c_pos : 0 < 2 - 1 / c := by
    rw [sub_pos, div_lt_iff₀ hc_pos]
    linarith
  have hα_pos : 0 < α := lt_min (by positivity) hγb
  have hC_pos : 0 < C := mul_pos h2c_pos hα_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hX_dep : ∀ k, dependsOnlyBefore k (X k) :=
    fun k ↦ dependsOnlyBefore_spsMaxLBIter f g lStar c γ_b x₀ k
  have he_int : ∀ k, Integrable (fun ω ↦ ‖X k ω - xStar‖ ^ 2) μ_meas :=
    fun k ↦ integrable_of_dependsOnlyBefore hBn ((hX_dep k).comp (fun x ↦ ‖x - xStar‖ ^ 2))
  have hΔ_int : ∀ k, Integrable (fun ω ↦ fullObj f (X k ω) - fullObj f xStar) μ_meas :=
    fun k ↦ integrable_of_dependsOnlyBefore hBn
      ((hX_dep k).comp (fun x ↦ fullObj f x - fullObj f xStar))
  have hces_int : Integrable
      (fun ω ↦ fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar) μ_meas :=
    integrable_of_dependsOnlyBefore (k := K) hBn
      ((dependsOnlyBefore_cesaroIter X K fun k _ ↦ hX_dep k).comp
        (fun x ↦ fullObj f x - fullObj f xStar))
  have hstep_exp : ∀ k : ℕ,
      C * (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) ≤
        (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂μ_meas) -
          (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂μ_meas) +
          2 * γ_b * sigmaHatSq f lStar xStar B := by
    intro k
    have hstep_eq : ∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂μ_meas =
        ∫ ω, ((Nat.choose n B : ℝ)⁻¹ *
          ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S (X k ω) - xStar‖ ^ 2)
          ∂μ_meas := by
      simpa [X, spsMaxLBIter_succ] using
        integral_iidBatchMeasure_step hBn (hX_dep k)
          (fun x S ↦ ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2)
    have hrhs_int : Integrable
        (fun ω ↦ ‖X k ω - xStar‖ ^ 2 - C * (fullObj f (X k ω) - fullObj f xStar) +
          2 * γ_b * sigmaHatSq f lStar xStar B) μ_meas :=
      ((he_int k).sub ((hΔ_int k).const_mul C)).add
        (integrable_const (2 * γ_b * sigmaHatSq f lStar xStar B))
    have hlhs_int : Integrable
        (fun ω ↦ (Nat.choose n B : ℝ)⁻¹ *
          ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S (X k ω) - xStar‖ ^ 2)
        μ_meas :=
      integrable_of_dependsOnlyBefore hBn ((hX_dep k).comp
        (fun x ↦ (Nat.choose n B : ℝ)⁻¹ *
          ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2))
    have hint_le : ∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂μ_meas ≤
        (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂μ_meas) -
          C * (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) +
          2 * γ_b * sigmaHatSq f lStar xStar B := by
      rw [hstep_eq]
      have hmono := integral_mono hlhs_int hrhs_int fun ω ↦
        expected_norm_spsMaxLBStep_sub_sq_le hn hB1 hBn lStar hc.le hγb hL hf hsmooth
          hlStar (X k ω) xStar
      exact hmono.trans_eq (integral_sub_mul_add_const (he_int k) (hΔ_int k) C
        (2 * γ_b * sigmaHatSq f lStar xStar B))
    linarith
  have hsum_le : C * ∑ k ∈ Finset.range K,
        (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) ≤
      ‖x₀ - xStar‖ ^ 2 + (K : ℝ) * (2 * γ_b * sigmaHatSq f lStar xStar B) := by
    rw [Finset.mul_sum]
    have hsum1 : ∑ k ∈ Finset.range K,
          C * (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) ≤
        ∑ k ∈ Finset.range K,
          ((∫ ω, ‖X k ω - xStar‖ ^ 2 ∂μ_meas) -
            (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂μ_meas) +
            2 * γ_b * sigmaHatSq f lStar xStar B) :=
      Finset.sum_le_sum fun k _ ↦ hstep_exp k
    have htel : ∑ k ∈ Finset.range K,
          ((∫ ω, ‖X k ω - xStar‖ ^ 2 ∂μ_meas) -
            (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂μ_meas)) =
        (∫ ω, ‖X 0 ω - xStar‖ ^ 2 ∂μ_meas) -
          (∫ ω, ‖X K ω - xStar‖ ^ 2 ∂μ_meas) :=
      Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂μ_meas) K
    have he0 : ∫ ω, ‖X 0 ω - xStar‖ ^ 2 ∂μ_meas = ‖x₀ - xStar‖ ^ 2 := by
      simp [X]
    have heK : 0 ≤ ∫ ω, ‖X K ω - xStar‖ ^ 2 ∂μ_meas :=
      integral_nonneg fun ω ↦ sq_nonneg _
    rw [Finset.sum_add_distrib, htel, he0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      at hsum1
    linarith
  have hjensen_pt : ∀ ω,
      fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (fullObj f (X k ω) - fullObj f xStar) := by
    intro ω
    have hw_nonneg : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ (K : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.2 hK_pos.le
    have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
    have hj := (convexOn_univ_fullObj f hf).map_sum_le (p := fun k ↦ X k ω)
      hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
    rw [← Finset.smul_sum, ← cesaroIter_def] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hconst : (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, fullObj f xStar = fullObj f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hconst]
    linarith
  have hjensen_int :
      ∫ ω, (fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar) ∂μ_meas ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) := by
    have hsum_int : Integrable
        (fun ω ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (fullObj f (X k ω) - fullObj f xStar))
        μ_meas :=
      (integrable_sum_aux (Finset.range K)
        (fun k ω ↦ fullObj f (X k ω) - fullObj f xStar) fun k _ ↦ hΔ_int k).const_mul
        (K : ℝ)⁻¹
    have hmono := integral_mono hces_int hsum_int hjensen_pt
    rw [integral_const_mul,
      integral_sum_aux (Finset.range K)
        (fun k ω ↦ fullObj f (X k ω) - fullObj f xStar) fun k _ ↦ hΔ_int k] at hmono
    exact hmono
  have hsum_div : ∑ k ∈ Finset.range K,
        (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) ≤
      (‖x₀ - xStar‖ ^ 2 + (K : ℝ) * (2 * γ_b * sigmaHatSq f lStar xStar B)) / C := by
    rw [le_div_iff₀ hC_pos, mul_comm]
    exact hsum_le
  have hmulK : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) ≤
      ‖x₀ - xStar‖ ^ 2 / (C * K) + 2 * γ_b * sigmaHatSq f lStar xStar B / C := by
    refine (mul_le_mul_of_nonneg_left hsum_div (inv_nonneg.2 hK_pos.le)).trans_eq ?_
    have hC_ne : C ≠ 0 := hC_pos.ne'
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp
  exact hjensen_int.trans hmulK

/-- Convex convergence rate for `SPS_max^l` whenever `1 ≤ c`. -/
theorem spsMaxLB_convex_rate_of_one_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b : ℝ} (hc : 1 ≤ c) (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) :
    ∫ ω, (fullObj f (cesaroIter (fun k ↦ spsMaxLBIter f g lStar c γ_b x₀ ω k) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      ‖x₀ - xStar‖ ^ 2 / (min (1 / (2 * c * maxSmooth hn L)) γ_b * K) +
        2 * γ_b * sigmaHatSq f lStar xStar B / min (1 / (2 * c * maxSmooth hn L)) γ_b := by
  have hc_half : 1 / 2 < c := by linarith
  have hbase := spsMaxLB_convex_rate_of_half_lt hn hB1 hBn hK lStar hc_half hγb hL hf hsmooth
    hlStar x₀ xStar
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hα_pos : 0 < α := lt_min (by positivity) hγb
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have h2c : 1 ≤ 2 - 1 / c := by
    have hinv : 1 / c ≤ 1 := div_le_one_of_le₀ hc (by linarith)
    linarith
  have hden1 : α * K ≤ (2 - 1 / c) * α * K :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hα_pos.le h2c) hK_pos.le
  have hden2 : α ≤ (2 - 1 / c) * α :=
    le_mul_of_one_le_left hα_pos.le h2c
  have hterm1 : ‖x₀ - xStar‖ ^ 2 / ((2 - 1 / c) * α * K) ≤
      ‖x₀ - xStar‖ ^ 2 / (α * K) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hα_pos hK_pos) hden1
  have hsig : 0 ≤ 2 * γ_b * sigmaHatSq f lStar xStar B :=
    mul_nonneg (mul_nonneg zero_le_two hγb.le)
      (sigmaHatSq_nonneg f lStar xStar B fun S hS ↦ hlStar S hS xStar)
  have hterm2 : 2 * γ_b * sigmaHatSq f lStar xStar B / ((2 - 1 / c) * α) ≤
      2 * γ_b * sigmaHatSq f lStar xStar B / α :=
    div_le_div_of_nonneg_left hsig hα_pos hden2
  linarith

/-- Convex convergence rate for `SPS_max^l` at `c = 1`. -/
theorem spsMaxLB_convex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {γ_b : ℝ} (hγb : 0 < γ_b) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) :
    ∫ ω, (fullObj f (cesaroIter (fun k ↦ spsMaxLBIter f g lStar 1 γ_b x₀ ω k) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      ‖x₀ - xStar‖ ^ 2 / (min (1 / (2 * maxSmooth hn L)) γ_b * K) +
        2 * γ_b * sigmaHatSq f lStar xStar B / min (1 / (2 * maxSmooth hn L)) γ_b := by
  simpa using spsMaxLB_convex_rate_of_one_le hn hB1 hBn hK lStar le_rfl hγb hL hf hsmooth
    hlStar x₀ xStar

private lemma expected_norm_spsMaxLBStep_sub_sq_le_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B)
    (hBn : B ≤ n) {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b μ : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (hμ : 0 < μ)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hstrong : StrongConvexOn univ μ (fullObj f))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x xStar : H) :
    (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 ≤
      (1 - μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) * ‖x - xStar‖ ^ 2 +
        2 * γ_b * sigmaHatSq f lStar xStar B := by
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc_pos : 0 < c := by linarith
  have hα_nonneg : 0 ≤ α := le_min (by positivity) hγb.le
  have hch_pos : (0 : ℝ) < (Nat.choose n B : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hBn)
  have hinv_nonneg : (0 : ℝ) ≤ (Nat.choose n B : ℝ)⁻¹ := inv_nonneg.2 hch_pos.le
  have hsum : (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2 ≤
      (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B,
          (‖x - xStar‖ ^ 2 +
            2 * α * (-⟪x - xStar, batchGrad g S x⟫_ℝ + batchObj f S x - batchObj f S xStar) +
            2 * γ_b * (batchObj f S xStar - lStar S)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ ?_) hinv_nonneg
    exact norm_spsMaxLBStep_sub_sq_le_of_strongConvexOn hn hB1 hBn lStar hc hγb hμ hL hf hsmooth
      hstrong hS (hlStar S hS) x xStar
  have hcard : ((batchFinset n B).card : ℝ) = (Nat.choose n B : ℝ) := by
    rw [card_batchFinset]
  have havg : (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B,
          (‖x - xStar‖ ^ 2 +
            2 * α * (-⟪x - xStar, batchGrad g S x⟫_ℝ + batchObj f S x - batchObj f S xStar) +
            2 * γ_b * (batchObj f S xStar - lStar S)) =
      ‖x - xStar‖ ^ 2 +
        2 * α * (-⟪x - xStar, fullGrad g x⟫_ℝ + fullObj f x - fullObj f xStar) +
        2 * γ_b * sigmaHatSq f lStar xStar B := by
    have hinv_cancel : (Nat.choose n B : ℝ)⁻¹ * ((Nat.choose n B : ℝ) * ‖x - xStar‖ ^ 2) =
        ‖x - xStar‖ ^ 2 := by
      have hne : (Nat.choose n B : ℝ) ≠ 0 := hch_pos.ne'
      field_simp
    have hinner_avg : (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B, ⟪x - xStar, batchGrad g S x⟫_ℝ =
        ⟪x - xStar, fullGrad g x⟫_ℝ := by
      simpa only [real_inner_comm] using inner_batchGrad_powersetCard_eq g hB1 hBn x (x - xStar)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      mul_add, mul_add, hinv_cancel, ← Finset.mul_sum,
      mul_left_comm (Nat.choose n B : ℝ)⁻¹ (2 * α), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_sub, mul_add, mul_neg, hinner_avg,
      batchObj_powersetCard_eq f hB1 hBn x, batchObj_powersetCard_eq f hB1 hBn xStar,
      ← Finset.mul_sum, mul_left_comm (Nat.choose n B : ℝ)⁻¹ (2 * γ_b), ← sigmaHatSq_def]
  have hf_fderiv : HasFDerivAt (fullObj f) (innerSL ℝ (fullGrad g x)) x :=
    hasFDerivAt_batchObj f g Finset.univ x fun i _ ↦ (hsmooth i).hasFDerivAt x
  have hsc := hstrong.add_inner_add_half_le_of_hasFDerivAt hf_fderiv xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, real_inner_comm, norm_neg] at hsc
  have htan : -⟪x - xStar, fullGrad g x⟫_ℝ + fullObj f x - fullObj f xStar ≤
      -(μ / 2) * ‖x - xStar‖ ^ 2 := by
    linarith
  have hmul : 2 * α * (-⟪x - xStar, fullGrad g x⟫_ℝ + fullObj f x - fullObj f xStar) ≤
      -(μ * α) * ‖x - xStar‖ ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left htan (mul_nonneg zero_le_two hα_nonneg)
    linarith
  linarith

/-- Strongly convex linear convergence rate to a neighborhood for `SPS_max^l` (`1 / 2 ≤ c`). -/
theorem spsMaxLB_stronglyConvex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c γ_b μ : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (hμ : 0 < μ)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hstrong : StrongConvexOn univ μ (fullObj f))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) (k : ℕ) :
    ∫ ω, ‖spsMaxLBIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2 ∂(iidBatchMeasure n B) ≤
      (1 - μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) ^ k * ‖x₀ - xStar‖ ^ 2 +
        2 * γ_b * sigmaHatSq f lStar xStar B /
          (μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  set α := min (1 / (2 * c * maxSmooth hn L)) γ_b
  set μ_meas := iidBatchMeasure n B
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc_pos : 0 < c := by linarith
  have hα_pos : 0 < α := lt_min (by positivity) hγb
  have hμα_pos : 0 < μ * α := mul_pos hμ hα_pos
  have hsig_nonneg : 0 ≤ sigmaHatSq f lStar xStar B :=
    sigmaHatSq_nonneg f lStar xStar B fun S hS ↦ hlStar S hS xStar
  have hnoise_nonneg : 0 ≤ 2 * γ_b * sigmaHatSq f lStar xStar B / (μ * α) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hγb.le) hsig_nonneg) hμα_pos.le
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hsub' := hsub
    have hx_eq : ∀ ω, spsMaxLBIter f g lStar c γ_b x₀ ω k - xStar = 0 :=
      fun ω ↦ sub_eq_zero.2 (Subsingleton.elim _ _)
    have hx₀_eq : x₀ - xStar = 0 := sub_eq_zero.2 (Subsingleton.elim _ _)
    simp [hx_eq, hx₀_eq, hnoise_nonneg]
  · have hnontriv' := hnontriv
    have hf_smooth : TauCeti.HasLipschitzGrad (maxSmooth hn L) (fullObj f) (fullGrad g) :=
      hasLipschitzGrad_fullObj hn f g fun i ↦ (hsmooth i).mono (le_maxSmooth hn L i)
    have hμ_le_Lmax : μ ≤ maxSmooth hn L :=
      hstrong.le_of_hasLipschitzGrad hf_smooth
    have hμα_le_one : μ * α ≤ 1 := by
      have h1 : μ * α ≤ μ * (1 / (2 * c * maxSmooth hn L)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le
      have hden_pos : 0 < 2 * c * maxSmooth hn L := by positivity
      have h2 : μ ≤ 2 * c * maxSmooth hn L := by
        have h2c : 1 ≤ 2 * c := by linarith
        nlinarith
      have h3 : μ * (1 / (2 * c * maxSmooth hn L)) ≤ 1 := by
        rw [mul_one_div, div_le_one hden_pos]
        exact h2
      exact h1.trans h3
    have hr_nonneg : 0 ≤ 1 - μ * α := sub_nonneg.2 hμα_le_one
    let X : ℕ → (ℕ → Finset (Fin n)) → H :=
      fun j ω ↦ spsMaxLBIter f g lStar c γ_b x₀ ω j
    have hX_dep : ∀ j, dependsOnlyBefore j (X j) :=
      fun j ↦ dependsOnlyBefore_spsMaxLBIter f g lStar c γ_b x₀ j
    have he_int : ∀ j, Integrable (fun ω ↦ ‖X j ω - xStar‖ ^ 2) μ_meas :=
      fun j ↦ integrable_of_dependsOnlyBefore hBn ((hX_dep j).comp (fun x ↦ ‖x - xStar‖ ^ 2))
    have hstep_rec : ∀ j : ℕ,
        ∫ ω, ‖X (j + 1) ω - xStar‖ ^ 2 ∂μ_meas ≤
          (1 - μ * α) * (∫ ω, ‖X j ω - xStar‖ ^ 2 ∂μ_meas) +
            2 * γ_b * sigmaHatSq f lStar xStar B := by
      intro j
      have hstep_eq : ∫ ω, ‖X (j + 1) ω - xStar‖ ^ 2 ∂μ_meas =
          ∫ ω, ((Nat.choose n B : ℝ)⁻¹ *
            ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S (X j ω) - xStar‖ ^ 2)
            ∂μ_meas := by
        simpa [X, spsMaxLBIter_succ] using
          integral_iidBatchMeasure_step hBn (hX_dep j)
            (fun x S ↦ ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2)
      have hlhs_int : Integrable
          (fun ω ↦ (Nat.choose n B : ℝ)⁻¹ *
            ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S (X j ω) - xStar‖ ^ 2)
          μ_meas :=
        integrable_of_dependsOnlyBefore hBn ((hX_dep j).comp
          (fun x ↦ (Nat.choose n B : ℝ)⁻¹ *
            ∑ S ∈ batchFinset n B, ‖spsMaxLBStep f g lStar c γ_b S x - xStar‖ ^ 2))
      have hrhs_int : Integrable
          (fun ω ↦ (1 - μ * α) * ‖X j ω - xStar‖ ^ 2 +
            2 * γ_b * sigmaHatSq f lStar xStar B) μ_meas :=
        ((he_int j).const_mul (1 - μ * α)).add
          (integrable_const (2 * γ_b * sigmaHatSq f lStar xStar B))
      rw [hstep_eq]
      have hmono := integral_mono hlhs_int hrhs_int fun ω ↦
        expected_norm_spsMaxLBStep_sub_sq_le_of_strongConvexOn hn hB1 hBn lStar hc hγb hμ hL
          hf hsmooth hstrong hlStar (X j ω) xStar
      have h1 := integral_add ((he_int j).const_mul (1 - μ * α))
        (integrable_const (2 * γ_b * sigmaHatSq f lStar xStar B))
      have h2 := integral_const_mul (μ := μ_meas) (1 - μ * α) (fun ω ↦ ‖X j ω - xStar‖ ^ 2)
      have h3 : ∫ _ω : ℕ → Finset (Fin n),
          2 * γ_b * sigmaHatSq f lStar xStar B ∂μ_meas =
          2 * γ_b * sigmaHatSq f lStar xStar B := by simp
      linarith
    change ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂μ_meas ≤
      (1 - μ * α) ^ k * ‖x₀ - xStar‖ ^ 2 +
        2 * γ_b * sigmaHatSq f lStar xStar B / (μ * α)
    induction k with
    | zero =>
      have he0 : ∫ ω, ‖X 0 ω - xStar‖ ^ 2 ∂μ_meas = ‖x₀ - xStar‖ ^ 2 := by
        simp [X]
      rw [he0, pow_zero, one_mul]
      linarith
    | succ j ih =>
      have hstep := hstep_rec j
      have hmul : (1 - μ * α) * (∫ ω, ‖X j ω - xStar‖ ^ 2 ∂μ_meas) ≤
          (1 - μ * α) * ((1 - μ * α) ^ j * ‖x₀ - xStar‖ ^ 2 +
            2 * γ_b * sigmaHatSq f lStar xStar B / (μ * α)) :=
        mul_le_mul_of_nonneg_left ih hr_nonneg
      have halg : (1 - μ * α) * ((1 - μ * α) ^ j * ‖x₀ - xStar‖ ^ 2 +
            2 * γ_b * sigmaHatSq f lStar xStar B / (μ * α)) +
            2 * γ_b * sigmaHatSq f lStar xStar B =
          (1 - μ * α) ^ (j + 1) * ‖x₀ - xStar‖ ^ 2 +
            2 * γ_b * sigmaHatSq f lStar xStar B / (μ * α) := by
        have hne : μ * α ≠ 0 := hμα_pos.ne'
        rw [pow_succ']
        field_simp
        ring
      linarith

end LowerBoundConvergence

/-! ### Specializations to `SPS_max` and nonnegative lower-bound `lStar = 0` -/

section Specializations

/-- If every component objective `f i` is bounded below on `H`, then every mini-batch objective
`batchObj f S` is bounded below on `H`. -/
theorem bddBelow_range_batchObj_of_bddBelow {H : Type*} {n : ℕ}
    (f : Fin n → H → ℝ) (S : Finset (Fin n))
    (hf : ∀ i, BddBelow (Set.range (f i))) :
    BddBelow (Set.range (batchObj f S)) := by
  classical
  let m : Fin n → ℝ := fun i ↦ Classical.choose (hf i)
  have hm : ∀ i y, m i ≤ f i y := fun i y ↦
    (Classical.choose_spec (hf i)) (Set.mem_range_self y)
  refine ⟨(#S : ℝ)⁻¹ * ∑ i ∈ S, m i, Set.forall_mem_range.2 fun y ↦ ?_⟩
  rw [batchObj_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm i y)
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- With exact mini-batch infima `lStar S = iInf (batchObj f S)`, `sigmaHatSq` coincides with
`sigmaSq`. -/
@[simp, grind =]
theorem sigmaHatSq_iInf {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (xStar : H) (B : ℕ) :
    sigmaHatSq f (fun T ↦ iInf (batchObj f T)) xStar B = sigmaSq f xStar B := rfl

/-- General convex convergence rate for exact `SPS_max` for any scale parameter `1 / 2 < c`. -/
theorem spsMax_convex_rate_of_half_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {c γ_b : ℝ} (hc : 1 / 2 < c) (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    (x₀ xStar : H) :
    ∫ ω, (fullObj f (cesaroIter (fun k ↦ spsMaxIter f g c γ_b x₀ ω k) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      ‖x₀ - xStar‖ ^ 2 /
          ((2 - 1 / c) * min (1 / (2 * c * maxSmooth hn L)) γ_b * K) +
        2 * γ_b * sigmaSq f xStar B /
          ((2 - 1 / c) * min (1 / (2 * c * maxSmooth hn L)) γ_b) := by
  have hlStar : ∀ S ∈ batchFinset n B, ∀ y, iInf (batchObj f S) ≤ batchObj f S y :=
    fun S _ y ↦ ciInf_le (bddBelow_range_batchObj_of_bddBelow f S hbdd) y
  simpa [spsMaxIter_def] using
    spsMaxLB_convex_rate_of_half_lt hn hB1 hBn hK (fun T ↦ iInf (batchObj f T)) hc hγb hL
      hf hsmooth hlStar x₀ xStar

/-- Convex convergence rate for exact `SPS_max` at `c = 1`. -/
theorem spsMax_convex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {γ_b : ℝ} (hγb : 0 < γ_b) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    (x₀ xStar : H) :
    ∫ ω, (fullObj f (cesaroIter (fun k ↦ spsMaxIter f g 1 γ_b x₀ ω k) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      ‖x₀ - xStar‖ ^ 2 / (min (1 / (2 * maxSmooth hn L)) γ_b * K) +
        2 * γ_b * sigmaSq f xStar B / min (1 / (2 * maxSmooth hn L)) γ_b := by
  have hlStar : ∀ S ∈ batchFinset n B, ∀ y, iInf (batchObj f S) ≤ batchObj f S y :=
    fun S _ y ↦ ciInf_le (bddBelow_range_batchObj_of_bddBelow f S hbdd) y
  simpa [spsMaxIter_def] using
    spsMaxLB_convex_rate hn hB1 hBn hK (fun T ↦ iInf (batchObj f T)) hγb hL hf hsmooth
      hlStar x₀ xStar

/-- Strongly convex linear convergence rate to a neighborhood for exact `SPS_max` (`1 / 2 ≤ c`). -/
theorem spsMax_stronglyConvex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {c γ_b μ : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (hμ : 0 < μ)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hstrong : StrongConvexOn univ μ (fullObj f))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    (x₀ xStar : H) (k : ℕ) :
    ∫ ω, ‖spsMaxIter f g c γ_b x₀ ω k - xStar‖ ^ 2 ∂(iidBatchMeasure n B) ≤
      (1 - μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) ^ k * ‖x₀ - xStar‖ ^ 2 +
        2 * γ_b * sigmaSq f xStar B / (μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) := by
  have hlStar : ∀ S ∈ batchFinset n B, ∀ y, iInf (batchObj f S) ≤ batchObj f S y :=
    fun S _ y ↦ ciInf_le (bddBelow_range_batchObj_of_bddBelow f S hbdd) y
  simpa [spsMaxIter_def] using
    spsMaxLB_stronglyConvex_rate hn hB1 hBn (fun T ↦ iInf (batchObj f T)) hc hγb hμ hL
      hf hsmooth hstrong hlStar x₀ xStar k

private lemma zero_le_batchObj_of_nonneg {H : Type*} {n : ℕ}
    {f : Fin n → H → ℝ} (hnonneg : ∀ i y, 0 ≤ f i y) (S : Finset (Fin n)) (y : H) :
    0 ≤ batchObj f S y := by
  rw [batchObj_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ hnonneg i y)

/-- Convex convergence rate for `SPS_max^l` with nonnegative components and `lStar = 0`. -/
theorem spsMaxLB_nonneg_convex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {γ_b : ℝ} (hγb : 0 < γ_b) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hnonneg : ∀ i y, 0 ≤ f i y)
    (x₀ xStar : H) :
    ∫ ω, (fullObj f (cesaroIter (fun k ↦ spsMaxLBIter f g (fun _ ↦ 0) 1 γ_b x₀ ω k) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      ‖x₀ - xStar‖ ^ 2 / (min (1 / (2 * maxSmooth hn L)) γ_b * K) +
        2 * γ_b * fullObj f xStar / min (1 / (2 * maxSmooth hn L)) γ_b := by
  have hrate := spsMaxLB_convex_rate hn hB1 hBn hK (fun _ ↦ 0) hγb hL hf hsmooth
    (fun S _ y ↦ zero_le_batchObj_of_nonneg hnonneg S y) x₀ xStar
  rwa [sigmaHatSq_zero_lStar f xStar hB1 hBn] at hrate

/-- Strongly convex linear convergence rate for `SPS_max^l` with nonnegative components and
`lStar = 0` (`1 / 2 ≤ c`). -/
theorem spsMaxLB_nonneg_stronglyConvex_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {c γ_b μ : ℝ} (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (hμ : 0 < μ)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hstrong : StrongConvexOn univ μ (fullObj f))
    (hnonneg : ∀ i y, 0 ≤ f i y)
    (x₀ xStar : H) (k : ℕ) :
    ∫ ω, ‖spsMaxLBIter f g (fun _ ↦ 0) c γ_b x₀ ω k - xStar‖ ^ 2 ∂(iidBatchMeasure n B) ≤
      (1 - μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) ^ k * ‖x₀ - xStar‖ ^ 2 +
        2 * γ_b * fullObj f xStar / (μ * min (1 / (2 * c * maxSmooth hn L)) γ_b) := by
  have hrate := spsMaxLB_stronglyConvex_rate hn hB1 hBn (fun _ ↦ 0) hc hγb hμ hL hf hsmooth
    hstrong (fun S _ y ↦ zero_le_batchObj_of_nonneg hnonneg S y) x₀ xStar k
  rwa [sigmaHatSq_zero_lStar f xStar hB1 hBn] at hrate

end Specializations

/-! ### Non-interpolated two-dimensional quadratic witness -/

section Witness

/-- Concrete non-interpolated 2D quadratic finite sum `f_0(x) = ‖x - e_0‖^2 / 2`,
`f_1(x) = ‖x + e_0‖^2 / 2` on `EuclideanSpace ℝ (Fin 2)` with minimizer `x^* = 0`, verifying joint
satisfiability of all hypotheses of `spsMax_stronglyConvex_rate` and
`spsMaxLB_nonneg_stronglyConvex_rate` with `0 < σ_1^2 = f(0) = 1 / 2` and strict contraction
`0 ≤ 1 - μ * α < 1`. -/
theorem exists_noninterpolated_fin2_spsMax_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L : Fin 2 → ℝ) (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < L i) ∧
      (∀ i, ConvexOn ℝ univ (f i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      StrongConvexOn univ 1 (fullObj f) ∧
      (∀ i y, 0 ≤ f i y) ∧
      sigmaSq f xStar 1 = 1 / 2 ∧
      fullObj f xStar = 1 / 2 ∧
      0 ≤ (1 : ℝ) - 1 * min (1 / (2 * 1 * maxSmooth (by decide : 0 < 2) L)) 1 ∧
      (1 : ℝ) - 1 * min (1 / (2 * 1 * maxSmooth (by decide : 0 < 2) L)) 1 < 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := Fin.cases e₀ (fun _ ↦ -e₀)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ ‖x - c₀ i‖ ^ 2 / 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦ x - c₀ i
  have hsc0 : StrongConvexOn univ (1 : ℝ)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun u _ v _ s t _ _ hst ↦ ?_⟩
    have hadd : ‖s • u + t • v‖ ^ 2 =
        s ^ 2 * ‖u‖ ^ 2 + 2 * s * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have hs_eq : s * (‖u‖ ^ 2 / 2) = (s ^ 2 + s * t) * (‖u‖ ^ 2 / 2) := by
      calc s * (‖u‖ ^ 2 / 2) = s * (s + t) * (‖u‖ ^ 2 / 2) := by rw [hst, mul_one]
        _ = (s ^ 2 + s * t) * (‖u‖ ^ 2 / 2) := by ring
    have ht_eq : t * (‖v‖ ^ 2 / 2) = (t ^ 2 + s * t) * (‖v‖ ^ 2 / 2) := by
      calc t * (‖v‖ ^ 2 / 2) = t * (s + t) * (‖v‖ ^ 2 / 2) := by rw [hst, mul_one]
        _ = (t ^ 2 + s * t) * (‖v‖ ^ 2 / 2) := by ring
    dsimp only
    exact le_of_eq (by rw [hadd, hsub]; simp only [smul_eq_mul]; rw [hs_eq, ht_eq]; ring)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i) := by
    intro i
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hrem : (fun h : EuclideanSpace ℝ (Fin 2) ↦
            f i (x + h) - f i x - (innerSL ℝ (g i x)) h) =
          fun h : EuclideanSpace ℝ (Fin 2) ↦ ‖h‖ ^ 2 / 2 := by
        ext h
        dsimp only [f, g]
        rw [show x + h - c₀ i = (x - c₀ i) + h by abel, norm_add_sq_real, innerSL_apply_apply]
        ring
      rw [hrem, Asymptotics.isLittleO_iff]
      intro ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
      rw [dist_zero_right] at hh
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg h]
    · simp [g]
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := by
    intro i
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hxy : (a • x + b • y) - c₀ i = a • (x - c₀ i) + b • (y - c₀ i) := by
      calc (a • x + b • y) - c₀ i
          = (a • x + b • y) - (a + b) • c₀ i := by rw [hab, one_smul]
        _ = a • (x - c₀ i) + b • (y - c₀ i) := by module
    have hconv0 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) :=
      hsc0.convexOn fun r ↦ by positivity
    simpa [f, hxy] using hconv0.2 (mem_univ (x - c₀ i)) (mem_univ (y - c₀ i)) ha hb hab
  have hfull_eq : fullObj f = fun x ↦ ‖x‖ ^ 2 / 2 + 1 / 2 := by
    ext x
    rw [fullObj_def, Fin.sum_univ_two]
    dsimp only [f, c₀]
    rw [Fin.cases_zero, ← Fin.succ_zero_eq_one, Fin.cases_succ]
    have h1 : ‖x - e₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, e₀⟫_ℝ + ‖e₀‖ ^ 2 := norm_sub_sq_real x e₀
    have h2 : ‖x - -e₀‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, e₀⟫_ℝ + ‖e₀‖ ^ 2 := by
      rw [sub_neg_eq_add]
      exact norm_add_sq_real x e₀
    rw [h1, h2, he₀_norm]
    norm_num
    ring
  have hstrong : StrongConvexOn univ 1 (fullObj f) := by
    rw [hfull_eq]
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    have hle := hsc0.2 (mem_univ u) (mem_univ v) hs ht hst
    have hst_half : s * (1 / 2 : ℝ) + t * (1 / 2) = 1 / 2 := by
      rw [← add_mul, hst, one_mul]
    simp only [smul_eq_mul] at hle ⊢
    linarith
  have hLmax : maxSmooth (by decide : 0 < 2) (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
    Finset.sup'_const _ _
  refine ⟨f, g, fun _ ↦ 1, 0, fun _ ↦ zero_lt_one, hconv, hsmooth, hstrong,
    fun i y ↦ div_nonneg (sq_nonneg _) zero_le_two, ?_, ?_, ?_, ?_⟩
  · have hinf0 : ∀ i : Fin 2, iInf (batchObj f {i}) = 0 := by
      intro i
      refine le_antisymm ?_
        (le_ciInf fun y ↦ by simp only [batchObj_singleton]; dsimp only [f]; positivity)
      have hval : batchObj f {i} (c₀ i) = 0 := by simp [f]
      have hbdd0 : BddBelow (Set.range (batchObj f {i})) :=
        ⟨0, Set.forall_mem_range.2 fun y ↦ by
          simp only [batchObj_singleton]; dsimp only [f]; positivity⟩
      exact (ciInf_le hbdd0 (c₀ i)).trans_eq hval
    have hfinset1 : batchFinset 2 1 = {{0}, {1}} := by decide
    rw [sigmaSq_def, hfinset1, Finset.sum_pair (by decide)]
    simp only [hinf0, sub_zero, batchObj_singleton]
    dsimp only [f, c₀]
    rw [Fin.cases_zero, ← Fin.succ_zero_eq_one, Fin.cases_succ, zero_sub, zero_sub,
      norm_neg, norm_neg]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, e₀]
    norm_num
  · rw [hfull_eq]
    simp
  · rw [hLmax]
    norm_num
  · rw [hLmax]
    norm_num

end Witness

end Papers.arxiv_2205_04583

end
