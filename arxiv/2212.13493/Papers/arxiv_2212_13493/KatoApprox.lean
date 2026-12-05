module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Defs
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Zero-Extended Positive Parts and $W_{1,0}^1 \cap L_\infty$ Product Approximation

Support definitions (`posSupport`, `katoExtVal`, `katoExtGrad`, `katoExtSource`) and smooth
truncation / product closure lemmas in $W_{1,0}^1(\omega) \cap L_\infty(\omega)$ used in the
proof of Lemma 3.2 (`arXiv:2212.13493`, Section 3).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

public section

noncomputable section KatoApprox

variable {n : ℕ}
/-- Positive-part support $\{x \in \omega : u(x) > 0\}$ in Lemma 3.2 (`main.tex:1080-1081`). -/
def posSupport (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ (ω : Set (EuclideanSpace ℝ (Fin n))) | 0 < u x}

theorem posSupport_def (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    posSupport ω u = {x ∈ (ω : Set (EuclideanSpace ℝ (Fin n))) | 0 < u x} := by rfl

@[simp, grind =] theorem mem_posSupport_iff {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posSupport ω u ↔ x ∈ (ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x := by rfl

/-- Zero-extended positive part $\tilde{u}$ on $\mathbb{R}^n$ (`main.tex:1102-1120`). -/
def katoExtVal (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @ite _ (x ∈ posSupport ω u) (Classical.propDecidable _) (u x) 0

@[simp, grind =] theorem katoExtVal_of_mem {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posSupport ω u) :
    katoExtVal ω u x = u x := by
  dsimp [katoExtVal]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem katoExtVal_of_notMem {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ posSupport ω u) :
    katoExtVal ω u x = 0 := by
  dsimp [katoExtVal]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hx

/-- Zero-extended gradient $\nabla \tilde{u}$ on $\mathbb{R}^n$. -/
def katoExtGrad (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @ite _ (x ∈ posSupport ω u) (Classical.propDecidable _) (gradU x) 0

@[simp, grind =] theorem katoExtGrad_of_mem {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posSupport ω u) :
    katoExtGrad ω u gradU x = gradU x := by
  dsimp [katoExtGrad]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem katoExtGrad_of_notMem {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ posSupport ω u) :
    katoExtGrad ω u gradU x = 0 := by
  dsimp [katoExtGrad]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hx

/-- Zero-extended source $\tilde{a}$ on $\mathbb{R}^n$ (`main.tex:1082-1100`). -/
def katoExtSource (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @ite _ (x ∈ posSupport ω u) (Classical.propDecidable _) (a x) 0

@[simp, grind =] theorem katoExtSource_of_mem {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u a : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posSupport ω u) :
    katoExtSource ω u a x = a x := by
  dsimp [katoExtSource]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem katoExtSource_of_notMem {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u a : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ posSupport ω u) :
    katoExtSource ω u a x = 0 := by
  dsimp [katoExtSource]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hx

private theorem enorm_innerSL_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖innerSL ℝ x - innerSL ℝ y‖ₑ = ‖x - y‖ₑ := by
  rw [← map_sub, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

/-- Smooth transition step equal to `0` on `(-∞, 1/4]` and `1` on `[3/4, ∞)`. -/
def smoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 1 / 4))

theorem contDiff_smoothStep : ContDiff ℝ (↑(⊤ : ℕ∞)) smoothStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t :=
  Real.smoothTransition.nonneg _

theorem smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothStep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothStep_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_smoothStep_nonneg (t : ℝ) : 0 ≤ deriv smoothStep t := by
  have hmono : Monotone smoothStep :=
    Real.smoothTransition.monotone.comp fun _ _ h ↦ by linarith
  exact hmono.deriv_nonneg

theorem exists_bound_deriv_smoothStep :
    ∃ K : ℝ≥0, ∀ t : ℝ, ‖deriv smoothStep t‖₊ ≤ K := by
  have hcont : Continuous (deriv smoothStep) :=
    (contDiff_one_iff_deriv.mp (contDiff_smoothStep.of_le (by simp))).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C.toNNReal, fun t ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0]
  by_cases ht0 : t < 0
  · have h0 : deriv smoothStep t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact smoothStep_of_le (by linarith [mem_Iio.mp hs])
    rw [h0, norm_zero]; exact hC0
  by_cases ht1 : 1 < t
  · have h0 : deriv smoothStep t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_, deriv_const]
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      exact smoothStep_of_ge (by linarith [mem_Ioi.mp hs])
    rw [h0, norm_zero]; exact hC0
  exact hC t ⟨not_lt.mp ht0, not_lt.mp ht1⟩

private theorem lintegral_enorm_sub_eq_eLpNorm_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f g : Lp E 1 μ) :
    (∫⁻ x, ‖f x - g x‖ₑ ∂μ) = eLpNorm ((f : α → E) - (g : α → E)) 1 μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))]
  rfl

private theorem tendsto_lintegral_enorm_sub_of_tendsto_L1 {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {f : ι → Lp E 1 μ} {g : Lp E 1 μ}
    (h : Tendsto f l (𝓝 g)) :
    Tendsto (fun i ↦ ∫⁻ x, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0) := by
  simp_rw [lintegral_enorm_sub_eq_eLpNorm_sub]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).mp h

theorem contDiffComp_mem_w1p0Submodule
    {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ≥0} (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (hF0 : F 0 = 0) {u : W1p volume ω 1} (hu : u ∈ w1p0Submodule volume ω 1) :
    W1p.contDiffComp (by norm_num) hF hM hF0 u ∈ w1p0Submodule volume ω 1 := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM
  have hcont_d : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hu_mem : u ∈ closure (Set.range (W1p.ofTestFunctionₗ volume ω 1)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact hu
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose φ hφ_eq using hseq_mem
  have hφ_tendsto : Tendsto (fun m ↦ W1p.ofTestFunctionₗ volume ω 1 (φ m)) atTop (𝓝 u) := by
    simpa [hφ_eq] using hseq_tendsto
  have hval_t : Tendsto (fun m ↦ W1p.value (W1p.ofTestFunctionₗ volume ω 1 (φ m))) atTop
      (𝓝 (W1p.value u)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto u).comp hφ_tendsto
  have hgrad_t : Tendsto (fun m ↦ W1p.gradient (W1p.ofTestFunctionₗ volume ω 1 (φ m))) atTop
      (𝓝 (W1p.gradient u)) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.tendsto u).comp hφ_tendsto
  obtain ⟨ns, hns, hns_val_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hval_t)).exists_seq_tendsto_ae
  let compSeq : ℕ → W1p volume ω 1 :=
    fun j ↦ W1p.contDiffComp (by norm_num) hF hM hF0 (W1p.ofTestFunctionₗ volume ω 1 (φ (ns j)))
  have hcomp_mem : ∀ j, compSeq j ∈ w1p0Submodule volume ω 1 := by
    intro j
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num)
      (φ (ns j)).hasCompactSupport.isCompact (φ (ns j)).tsupport_subset ?_
    filter_upwards [W1p.value_contDiffComp_ae (p := (1 : ENNReal)) (by norm_num) hF hM hF0
      (W1p.ofTestFunctionₗ volume ω 1 (φ (ns j))),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ω) (p := (1 : ENNReal))
        (φ (ns j))] with x hx1 hx2 hxt
    rw [hx1, hx2, image_eq_zero_of_notMem_tsupport hxt, hF0]
  have hcomp_tendsto :
      Tendsto compSeq atTop (𝓝 (W1p.contDiffComp (by norm_num) hF hM hF0 u)) := by
    rw [W1p.tendsto_iff_value_gradient]
    refine ⟨?_, ?_⟩
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hconv : Tendsto (fun j ↦ ∫⁻ x in (ω : Set _),
          ‖W1p.value (compSeq j) x -
            W1p.value (W1p.contDiffComp (by norm_num) hF hM hF0 u) x‖ₑ ∂volume)
          atTop (𝓝 0) := by
        have h1 := ENNReal.Tendsto.const_mul (a := M)
          ((tendsto_lintegral_enorm_sub_of_tendsto_L1 hval_t).comp hns.tendsto_atTop)
          (Or.inr ENNReal.coe_ne_top)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1)
          (fun _ ↦ zero_le) fun j ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [W1p.value_contDiffComp_ae (p := (1 : ENNReal)) (by norm_num) hF hM hF0
          (W1p.ofTestFunctionₗ volume ω 1 (φ (ns j))),
          W1p.value_contDiffComp_ae (p := (1 : ENNReal)) (by norm_num) hF hM hF0 u] with x hx1 hx2
        dsimp only [compSeq]
        rw [hx1, hx2, ← W1p.value_ofTestFunctionₗ, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
        exact hlip _ _
      refine hconv.congr fun j ↦ ?_
      exact lintegral_enorm_sub_eq_eLpNorm_sub _ _
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hconv : Tendsto (fun j ↦ ∫⁻ x in (ω : Set _),
          ‖W1p.gradient (compSeq j) x -
            W1p.gradient (W1p.contDiffComp (by norm_num) hF hM hF0 u) x‖ₑ ∂volume)
          atTop (𝓝 0) := by
        have hsmul := tendsto_lintegral_enorm_smul_sub
          (fun j ↦ hcont_d.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (W1p.value (W1p.ofTestFunctionₗ volume ω 1 (φ (ns j))))))
          (Lp.aestronglyMeasurable (W1p.gradient u))
          (fun _ ↦ .of_forall fun _ ↦ hM _)
          (hns_val_ae.mono fun x hx ↦ (hcont_d.tendsto _).comp hx)
          (memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient u))).2.ne
          ((tendsto_lintegral_enorm_sub_of_tendsto_L1 hgrad_t).comp hns.tendsto_atTop)
        refine hsmul.congr fun j ↦ lintegral_congr_ae ?_
        filter_upwards [W1p.gradient_contDiffComp_ae (p := (1 : ENNReal)) (by norm_num) hF hM hF0
          (W1p.ofTestFunctionₗ volume ω 1 (φ (ns j))),
          W1p.gradient_contDiffComp_ae (p := (1 : ENNReal)) (by norm_num) hF hM hF0 u]
          with x hx1 hx2
        dsimp only [compSeq]
        rw [hx1, hx2]
      refine hconv.congr fun j ↦ ?_
      exact lintegral_enorm_sub_eq_eLpNorm_sub _ _
  exact (w1p0Submodule volume ω 1).isClosed.mem_of_tendsto hcomp_tendsto (.of_forall hcomp_mem)

private theorem norm_smul_grad_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₁ a₂ b dk B K0 : ℝ} {g₁ g₂ g₃ : E}
    (hB : 0 ≤ B) (hb : ‖b‖ ≤ B) (hdk : ‖dk‖ ≤ K0) :
    ‖(a₁ • g₁ + b • (dk • g₂)) - (a₂ • g₁ + b • g₃)‖ ≤
      ‖(a₁ - a₂) • g₁‖ + (B * K0 * ‖g₂ - g₃‖ + ‖b • ((dk - 1) • g₃)‖) := by
  have hsplit : (a₁ • g₁ + b • (dk • g₂)) - (a₂ • g₁ + b • g₃) =
      (a₁ - a₂) • g₁ + (b • (dk • (g₂ - g₃)) + b • ((dk - 1) • g₃)) := by
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul, norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hb hdk (norm_nonneg _) hB) (norm_nonneg _)

private theorem norm_smul_sub_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b dk B K0 : ℝ} {g : E} (hB : 0 ≤ B) (hb : ‖b‖ ≤ B) (hdk : ‖dk‖ ≤ K0) :
    ‖‖b • ((dk - 1) • g)‖‖ ≤ B * (K0 + 1) * ‖g‖ := by
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_smul, mul_assoc]
  refine mul_le_mul hb (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
  exact (norm_sub_le _ _).trans (add_le_add hdk (by norm_num))

private theorem tendsto_integral_norm_gradient_contDiffSMul_sub
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {ω : Opens E}
    {k : ℝ → ℝ} (hk_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) k)
    {K0 : ℝ} (hk_deriv_bdd : ∀ t : ℝ, ‖deriv k t‖ ≤ K0)
    {A : ℝ} (hk_val_bdd : ∀ t : ℝ, |k t| ≤ K0 * (A + 2))
    (hk_id : ∀ s : ℝ, |s| ≤ A + 1 → k s = s)
    {v : W1p0 μ ω 1}
    (hvA : ∀ᵐ x ∂μ.restrict ω, ‖W1p.value (v : W1p μ ω 1) x‖ ≤ A)
    {w : W1p μ ω 1} {B : ℝ} (hB : 0 ≤ B)
    (hwB : ∀ᵐ x ∂μ.restrict ω, ‖W1p.value w x‖ ≤ B)
    (φ : ℕ → TestFunction ω ℝ (⊤ : ℕ∞))
    (hgrad_t : Tendsto (fun j ↦ W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j))) atTop
      (𝓝 (W1p.gradient (v : W1p μ ω 1))))
    (hval_ae : ∀ᵐ x ∂μ.restrict ω,
      Tendsto (fun j ↦ (φ j : E → ℝ) x) atTop (𝓝 (W1p.value (v : W1p μ ω 1) x)))
    (Φ : ℕ → E → ℝ)
    (hΦ_def : ∀ j x, Φ j x = k ((φ j : E → ℝ) x))
    (hΦ_cd : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ j))
    (hmem_grad : MemLp
      (fun x ↦ W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
        W1p.value w x • W1p.gradient (v : W1p μ ω 1) x) 1 (μ.restrict ω)) :
    (∀ j, Integrable (fun x ↦
      ‖(Φ j x • W1p.gradient w x + W1p.value w x • gradient (Φ j) x) -
        (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖) (μ.restrict ω)) ∧
    Tendsto (fun j ↦ ∫ x in (ω : Set E),
      ‖(Φ j x • W1p.gradient w x + W1p.value w x • gradient (Φ j) x) -
        (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ ∂μ)
      atTop (𝓝 0) := by
  have hk_cont : Continuous (deriv k) :=
    (contDiff_one_iff_deriv.mp (hk_cd.of_le (by simp))).2
  have hgradΦ_eq : ∀ j x, gradient (Φ j) x =
      deriv k ((φ j : E → ℝ) x) • gradient (φ j : E → ℝ) x := by
    intro j x
    have hfun : Φ j = k ∘ (φ j : E → ℝ) := funext (hΦ_def j)
    rw [hfun]
    exact (((hk_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasGradientAt
      ((φ j).contDiff.differentiable (by simp)).differentiableAt.hasGradientAt).gradient
  have hint_w_grad : Integrable (W1p.gradient w) (μ.restrict ω) :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient w))
  have hint_v_grad : Integrable (W1p.gradient (v : W1p μ ω 1)) (μ.restrict ω) :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient (v : W1p μ ω 1)))
  have hzero_int : (0 : ℝ) = ∫ _ in (ω : Set E), (0 : ℝ) ∂μ := by simp
  have hL1_grad : Tendsto (fun j ↦ ∫ x in (ω : Set E),
      ‖gradient (φ j : E → ℝ) x - W1p.gradient (v : W1p μ ω 1) x‖ ∂μ) atTop (𝓝 0) := by
    have hsub_lp : Tendsto (fun j ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j)) -
        W1p.gradient (v : W1p μ ω 1)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hgrad_t
    refine hsub_lp.congr fun j ↦ ?_
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hg0 : W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j)) =ᵐ[μ.restrict ω]
        gradient (φ j : E → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := μ) (Omega := ω) (1 : ENNReal) (φ j)
    filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j)))
      (W1p.gradient (v : W1p μ ω 1)), hg0] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hptwise_bound : ∀ j, ∀ᵐ x ∂μ.restrict ω,
      ‖(Φ j x • W1p.gradient w x + W1p.value w x • gradient (Φ j) x) -
        (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ ≤
      ‖(Φ j x - W1p.value (v : W1p μ ω 1) x) • W1p.gradient w x‖ +
      (B * K0 * ‖gradient (φ j : E → ℝ) x - W1p.gradient (v : W1p μ ω 1) x‖ +
      ‖W1p.value w x • ((deriv k ((φ j : E → ℝ) x) - 1) • W1p.gradient (v : W1p μ ω 1) x)‖) := by
    intro j
    filter_upwards [hwB] with x hxw
    rw [hgradΦ_eq j x]
    exact norm_smul_grad_diff_le hB hxw (hk_deriv_bdd _)
  have hi1 : ∀ j, Integrable (fun x ↦ ‖(Φ j x - W1p.value (v : W1p μ ω 1) x) •
      W1p.gradient w x‖) (μ.restrict ω) := fun j ↦
    (hint_w_grad.norm.const_mul (K0 * (A + 2) + A)).mono'
      ((((hΦ_cd j).continuous.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable (W1p.value (v : W1p μ ω 1)))).smul
        (Lp.aestronglyMeasurable (W1p.gradient w))).norm) (by
        filter_upwards [hvA] with x hxv
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans
            (add_le_add (by rw [hΦ_def]; simpa [Real.norm_eq_abs] using hk_val_bdd _) hxv))
          (norm_nonneg _))
  have hi2 : ∀ j, Integrable (fun x ↦ ‖gradient (φ j : E → ℝ) x -
      W1p.gradient (v : W1p μ ω 1) x‖) (μ.restrict ω) := fun j ↦
    ((memLp_one_iff_integrable.mp
      (Lp.memLp (W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j))))).sub
      hint_v_grad).norm.congr (by
        have hg0 : W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j)) =ᵐ[μ.restrict ω]
            gradient (φ j : E → ℝ) := by
          rw [W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae (mu := μ) (Omega := ω) (1 : ENNReal) (φ j)
        filter_upwards [hg0] with x hx2
        rw [Pi.sub_apply, hx2])
  have hmeas_i3 : ∀ j, AEStronglyMeasurable (fun x ↦ ‖W1p.value w x •
      ((deriv k ((φ j : E → ℝ) x) - 1) • W1p.gradient (v : W1p μ ω 1) x)‖) (μ.restrict ω) :=
    fun j ↦
      have hcont_dk : Continuous (fun x : E ↦ deriv k ((φ j : E → ℝ) x) - 1) :=
        (hk_cont.comp (φ j).continuous).sub continuous_const
      ((Lp.aestronglyMeasurable (W1p.value w)).smul
        (hcont_dk.aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable (W1p.gradient (v : W1p μ ω 1))))).norm
  have hdom_i3 : Integrable (fun x ↦ B * (K0 + 1) * ‖W1p.gradient (v : W1p μ ω 1) x‖)
      (μ.restrict ω) :=
    hint_v_grad.norm.const_mul (B * (K0 + 1))
  have hbound_i3 : ∀ j, ∀ᵐ x ∂μ.restrict ω,
      ‖‖W1p.value w x • ((deriv k ((φ j : E → ℝ) x) - 1) • W1p.gradient (v : W1p μ ω 1) x)‖‖ ≤
      B * (K0 + 1) * ‖W1p.gradient (v : W1p μ ω 1) x‖ := by
    intro j
    filter_upwards [hwB] with x hxw
    exact norm_smul_sub_one_le hB hxw (hk_deriv_bdd _)
  have hi3 : ∀ j, Integrable (fun x ↦ ‖W1p.value w x •
      ((deriv k ((φ j : E → ℝ) x) - 1) • W1p.gradient (v : W1p μ ω 1) x)‖) (μ.restrict ω) :=
    fun j ↦ hdom_i3.mono' (hmeas_i3 j) (hbound_i3 j)
  have hmeas_grad_diff : ∀ j, AEStronglyMeasurable (fun x ↦
      ‖(Φ j x • W1p.gradient w x + W1p.value w x • gradient (Φ j) x) -
        (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖) (μ.restrict ω) := fun j ↦
    (((((hΦ_cd j).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (W1p.gradient w))).add
      ((Lp.aestronglyMeasurable (W1p.value w)).smul
        ((ContDiff.continuous_gradient (hΦ_cd j) (by simp)).aestronglyMeasurable))).sub
      hmem_grad.aestronglyMeasurable).norm)
  have hint_diff : ∀ j, Integrable (fun x ↦
      ‖(Φ j x • W1p.gradient w x + W1p.value w x • gradient (Φ j) x) -
        (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖) (μ.restrict ω) := by
    intro j
    refine ((hi1 j).add (((hi2 j).const_mul (B * K0)).add (hi3 j))).mono'
      (hmeas_grad_diff j) ?_
    filter_upwards [hptwise_bound j] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hx
  refine ⟨hint_diff, ?_⟩
  have ht1 : Tendsto (fun j ↦ ∫ x in (ω : Set E),
      ‖(Φ j x - W1p.value (v : W1p μ ω 1) x) • W1p.gradient w x‖ ∂μ) atTop (𝓝 0) := by
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (K0 * (A + 2) + A) * ‖W1p.gradient w x‖)
      (fun j ↦ (((hΦ_cd j).continuous.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable (W1p.value (v : W1p μ ω 1)))).smul
        (Lp.aestronglyMeasurable (W1p.gradient w))).norm)
      (hint_w_grad.norm.const_mul _)
      (fun j ↦ ?_) ?_
    · filter_upwards [hvA] with x hxv
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans
          (add_le_add (by rw [hΦ_def]; simpa [Real.norm_eq_abs] using hk_val_bdd _) hxv))
        (norm_nonneg _)
    · filter_upwards [hval_ae, hvA] with x hxv_t hxv
      have hk_lim : Tendsto (fun j ↦ Φ j x) atTop (𝓝 (W1p.value (v : W1p μ ω 1) x)) := by
        simp_rw [hΦ_def]
        have h1 : Tendsto (fun j ↦ k ((φ j : E → ℝ) x)) atTop
            (𝓝 (k (W1p.value (v : W1p μ ω 1) x))) :=
          (hk_cd.continuous.tendsto (W1p.value (v : W1p μ ω 1) x)).comp hxv_t
        have hle : |W1p.value (v : W1p μ ω 1) x| ≤ A + 1 := by
          rw [← Real.norm_eq_abs]; linarith
        rwa [hk_id _ hle] at h1
      simpa using ((hk_lim.sub_const (W1p.value (v : W1p μ ω 1) x)).smul_const
        (W1p.gradient w x)).norm
  have ht3 : Tendsto (fun j ↦ ∫ x in (ω : Set E),
      ‖W1p.value w x • ((deriv k ((φ j : E → ℝ) x) - 1) • W1p.gradient (v : W1p μ ω 1) x)‖ ∂μ)
      atTop (𝓝 0) := by
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ B * (K0 + 1) * ‖W1p.gradient (v : W1p μ ω 1) x‖)
      hmeas_i3 hdom_i3 hbound_i3 ?_
    filter_upwards [hval_ae, hvA] with x hxv_t hxv
    have hlt_A1 : |W1p.value (v : W1p μ ω 1) x| < A + 1 := by
      rw [← Real.norm_eq_abs]; linarith
    have hev_lt : ∀ᶠ j in atTop, |(φ j : E → ℝ) x| < A + 1 :=
      (continuous_abs.tendsto _ |>.comp hxv_t).eventually (Iio_mem_nhds hlt_A1)
    have hdk_lim : Tendsto (fun j ↦ deriv k ((φ j : E → ℝ) x)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_lt] with j hj
      have hd1 : HasDerivAt k 1 ((φ j : E → ℝ) x) := by
        refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hj] with s hs
        exact hk_id s hs.le
      exact hd1.deriv.symm
    simpa using ((tendsto_const_nhds (x := W1p.value w x)).smul
      ((hdk_lim.sub_const 1).smul_const (W1p.gradient (v : W1p μ ω 1) x))).norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht1.add ((hL1_grad.const_mul (B * K0)).add ht3))
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hint23 : Integrable (fun x ↦ B * K0 * ‖gradient (φ j : E → ℝ) x -
      W1p.gradient (v : W1p μ ω 1) x‖ +
      ‖W1p.value w x • ((deriv k ((φ j : E → ℝ) x) - 1) • W1p.gradient (v : W1p μ ω 1) x)‖)
      (μ.restrict ω) :=
    ((hi2 j).const_mul (B * K0)).add (hi3 j)
  rw [← integral_const_mul, ← integral_add ((hi2 j).const_mul (B * K0)) (hi3 j),
    ← integral_add (hi1 j) hint23]
  exact integral_mono_ae (hint_diff j) ((hi1 j).add hint23) (hptwise_bound j)

private theorem lintegral_ofReal_eq_ofReal_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : Integrable g μ) (hnn : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ENNReal.ofReal (∫ x, g x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hg (.of_forall hnn)).symm

private theorem w1p0_mul_w1p_of_memLp_top_aux
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {ω : Opens E}
    {k : ℝ → ℝ} (hk_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) k) (hk0 : k 0 = 0)
    {K0 : ℝ} (hk_deriv_bdd : ∀ t : ℝ, ‖deriv k t‖ ≤ K0)
    {A : ℝ} (hk_val_bdd : ∀ t : ℝ, |k t| ≤ K0 * (A + 2))
    (hk_id : ∀ s : ℝ, |s| ≤ A + 1 → k s = s)
    {v : W1p0 μ ω 1}
    (hvA : ∀ᵐ x ∂μ.restrict ω, ‖W1p.value (v : W1p μ ω 1) x‖ ≤ A)
    {w : W1p μ ω 1} {B : ℝ} (hB : 0 ≤ B)
    (hwB : ∀ᵐ x ∂μ.restrict ω, ‖W1p.value w x‖ ≤ B)
    (φ : ℕ → TestFunction ω ℝ (⊤ : ℕ∞))
    (hgrad_t : Tendsto (fun j ↦ W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ j))) atTop
      (𝓝 (W1p.gradient (v : W1p μ ω 1))))
    (hval_ae : ∀ᵐ x ∂μ.restrict ω,
      Tendsto (fun j ↦ (φ j : E → ℝ) x) atTop (𝓝 (W1p.value (v : W1p μ ω 1) x))) :
    ∃ vw : W1p0 μ ω 1,
      W1p.value (vw : W1p μ ω 1) =ᵐ[μ.restrict ω]
        (fun x ↦ W1p.value (v : W1p μ ω 1) x * W1p.value w x) ∧
      W1p.gradient (vw : W1p μ ω 1) =ᵐ[μ.restrict ω]
        fun x ↦ W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x := by
  let Φ : ℕ → E → ℝ := fun j x ↦ k ((φ j : E → ℝ) x)
  have hΦ_cd : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ j) := fun j ↦
    hk_cd.comp (φ j).contDiff
  have hΦ_cpt : ∀ j, HasCompactSupport (Φ j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact (φ j).hasCompactSupport.isCompact fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      have h0 : (φ j : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by dsimp [Φ]; rw [h0, hk0])
  have hΦ_ts : ∀ j, tsupport (Φ j) ⊆ (ω : Set E) := fun j ↦
    (tsupport_comp_subset hk0 (φ j : E → ℝ)).trans (φ j).tsupport_subset
  have hΦ_bdd_all : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |Φ j x| ≤ M) ∧ ∀ x, ‖gradient (Φ j) x‖ ≤ M :=
    fun j ↦ ((hΦ_cd j).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hΦ_cpt j)
  choose M_j hM_j0 hM_j1 hM_j2 using hΦ_bdd_all
  let P : ℕ → W1p μ ω 1 := fun j ↦
    W1p.contDiffSMul (Φ j) (hΦ_cd j) (hM_j0 j) (fun x _ ↦ hM_j1 j x) (fun x _ ↦ hM_j2 j x) w
  have hint_w_val : Integrable (W1p.value w) (μ.restrict ω) :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.value w))
  have hint_w_grad : Integrable (W1p.gradient w) (μ.restrict ω) :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient w))
  have hint_v_grad : Integrable (W1p.gradient (v : W1p μ ω 1)) (μ.restrict ω) :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient (v : W1p μ ω 1)))
  have hmem_val : MemLp (fun x ↦ W1p.value (v : W1p μ ω 1) x * W1p.value w x) 1
      (μ.restrict ω) := by
    rw [memLp_one_iff_integrable]
    refine (hint_w_val.norm.const_mul A).mono'
      ((Lp.aestronglyMeasurable (W1p.value (v : W1p μ ω 1))).mul
        (Lp.aestronglyMeasurable (W1p.value w))) ?_
    filter_upwards [hvA] with x hxv
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hxv (norm_nonneg _)
  have hmem_grad : MemLp
      (fun x ↦ W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
        W1p.value w x • W1p.gradient (v : W1p μ ω 1) x) 1 (μ.restrict ω) := by
    rw [memLp_one_iff_integrable]
    refine ((hint_w_grad.norm.const_mul A).add (hint_v_grad.norm.const_mul B)).mono'
      (((Lp.aestronglyMeasurable (W1p.value (v : W1p μ ω 1))).smul
        (Lp.aestronglyMeasurable (W1p.gradient w))).add
        ((Lp.aestronglyMeasurable (W1p.value w)).smul
          (Lp.aestronglyMeasurable (W1p.gradient (v : W1p μ ω 1))))) ?_
    filter_upwards [hvA, hwB] with x hxv hxw
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right hxv (norm_nonneg _)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right hxw (norm_nonneg _)
  have hzero_int : (0 : ℝ) = ∫ _ in (ω : Set E), (0 : ℝ) ∂μ := by simp
  have hP_val_conv : Tendsto (fun j ↦ ∫⁻ x in (ω : Set E),
      ‖W1p.value (P j) x - (W1p.value (v : W1p μ ω 1) x * W1p.value w x)‖ₑ ∂μ)
      atTop (𝓝 0) := by
    have hrew : ∀ j, (∫⁻ x in (ω : Set E),
        ‖W1p.value (P j) x - (W1p.value (v : W1p μ ω 1) x * W1p.value w x)‖ₑ ∂μ) =
        ENNReal.ofReal (∫ x in (ω : Set E),
          ‖Φ j x * W1p.value w x - W1p.value (v : W1p μ ω 1) x * W1p.value w x‖ ∂μ) := by
      intro j
      have hae := W1p.value_contDiffSMul_ae (hΦ_cd j) (hM_j0 j)
        (fun x _ ↦ hM_j1 j x) (fun x _ ↦ hM_j2 j x) w
      have hcongr : (fun x ↦ ‖W1p.value (P j) x -
          W1p.value (v : W1p μ ω 1) x * W1p.value w x‖ₑ) =ᵐ[μ.restrict ω]
          fun x ↦ ENNReal.ofReal ‖Φ j x * W1p.value w x -
            W1p.value (v : W1p μ ω 1) x * W1p.value w x‖ := by
        filter_upwards [hae] with x hx
        rw [hx, smul_eq_mul, ofReal_norm]
      have hint_val_diff : Integrable (fun x ↦ ‖Φ j x * W1p.value w x -
          W1p.value (v : W1p μ ω 1) x * W1p.value w x‖) (μ.restrict ω) := by
        refine (hint_w_val.norm.const_mul (K0 * (A + 2) + A)).mono'
          ((((hΦ_cd j).continuous.aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (W1p.value w))).sub hmem_val.aestronglyMeasurable).norm) ?_
        filter_upwards [hvA] with x hxv
        rw [Real.norm_of_nonneg (norm_nonneg _), ← sub_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (norm_sub_le _ _).trans
          (add_le_add (by simpa [Real.norm_eq_abs] using hk_val_bdd _) hxv)
      exact (lintegral_congr_ae hcongr).trans
        (lintegral_ofReal_eq_ofReal_integral hint_val_diff fun _ ↦ norm_nonneg _)
    simp_rw [hrew]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (K0 * (A + 2) + A) * ‖W1p.value w x‖)
      (fun j ↦ (((hΦ_cd j).continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (W1p.value w))).sub hmem_val.aestronglyMeasurable).norm)
      (hint_w_val.norm.const_mul _)
      (fun j ↦ ?_) ?_
    · filter_upwards [hvA] with x hxv
      rw [Real.norm_of_nonneg (norm_nonneg _), ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (norm_sub_le _ _).trans
        (add_le_add (by simpa [Real.norm_eq_abs] using hk_val_bdd _) hxv)
    · filter_upwards [hval_ae, hvA] with x hxv_t hxv
      have hk_lim : Tendsto (fun j ↦ Φ j x) atTop (𝓝 (W1p.value (v : W1p μ ω 1) x)) := by
        have h1 : Tendsto (fun j ↦ k ((φ j : E → ℝ) x)) atTop
            (𝓝 (k (W1p.value (v : W1p μ ω 1) x))) :=
          (hk_cd.continuous.tendsto (W1p.value (v : W1p μ ω 1) x)).comp hxv_t
        have hle : |W1p.value (v : W1p μ ω 1) x| ≤ A + 1 := by
          rw [← Real.norm_eq_abs]; linarith
        rwa [hk_id _ hle] at h1
      simpa using ((hk_lim.mul_const (W1p.value w x)).sub_const
        (W1p.value (v : W1p μ ω 1) x * W1p.value w x)).norm
  obtain ⟨hint_grad_diff, hgrad_int_t⟩ :=
    tendsto_integral_norm_gradient_contDiffSMul_sub hk_cd hk_deriv_bdd hk_val_bdd hk_id
      hvA hB hwB φ hgrad_t hval_ae Φ (fun _ _ ↦ rfl) hΦ_cd hmem_grad
  have hP_grad_conv : Tendsto (fun j ↦ ∫⁻ x in (ω : Set E),
      ‖W1p.gradient (P j) x - (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
        W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ₑ ∂μ)
      atTop (𝓝 0) := by
    have hrew : ∀ j, (∫⁻ x in (ω : Set E),
        ‖W1p.gradient (P j) x - (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ₑ ∂μ) =
        ENNReal.ofReal (∫ x in (ω : Set E),
          ‖(Φ j x • W1p.gradient w x + W1p.value w x • gradient (Φ j) x) -
            (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
              W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ ∂μ) := by
      intro j
      have hae := W1p.gradient_contDiffSMul_ae (hΦ_cd j) (hM_j0 j)
        (fun x _ ↦ hM_j1 j x) (fun x _ ↦ hM_j2 j x) w
      have hcongr : (fun x ↦ ‖W1p.gradient (P j) x -
          (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
            W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ₑ) =ᵐ[μ.restrict ω]
          fun x ↦ ENNReal.ofReal ‖(Φ j x • W1p.gradient w x +
            W1p.value w x • gradient (Φ j) x) -
            (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
              W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)‖ := by
        filter_upwards [hae] with x hx
        rw [hx, ofReal_norm]
      exact (lintegral_congr_ae hcongr).trans
        (lintegral_ofReal_eq_ofReal_integral (hint_grad_diff j) fun _ ↦ norm_nonneg _)
    simp_rw [hrew]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hgrad_int_t
  have hweak : HasWeakFDerivOn μ ω
      (fun x ↦ W1p.value (v : W1p μ ω 1) x * W1p.value w x)
      (fun x ↦ innerSL ℝ (W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
        W1p.value w x • W1p.gradient (v : W1p μ ω 1) x)) := by
    refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      (U := fun j x ↦ innerSL ℝ (W1p.gradient (P j) x))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hmem_val.locallyIntegrable Fact.out))
      (fun u₀ ↦ locallyIntegrableOn_of_locallyIntegrable_restrict
        (((hmem_grad.const_inner (𝕜 := ℝ) u₀).locallyIntegrable Fact.out).congr
          (.of_forall fun x ↦ by dsimp; rw [real_inner_comm])))
      (fun j ↦ (W1p.hasWeakFDerivOn (P j)).congr_ae (W1p.value_contDiffSMul_ae
        (hΦ_cd j) (hM_j0 j) (fun x _ ↦ hM_j1 j x) (fun x _ ↦ hM_j2 j x) w |>.mono
        fun x hx ↦ by rw [hx, smul_eq_mul]))
      hP_val_conv
      (by simpa only [enorm_innerSL_sub] using hP_grad_conv)
  have hv_lp := hmem_val.coeFn_toLp
  have hg_lp := hmem_grad.coeFn_toLp
  have hweak_lp : HasWeakFDerivOn μ ω
      (hmem_val.toLp _) (fun x ↦ innerSL ℝ (hmem_grad.toLp _ x)) :=
    (hweak.congr_ae hv_lp.symm).congr_ae_deriv (hg_lp.mono fun x hx ↦ by simp only [hx])
  let vw_raw : W1p μ ω 1 := W1p.mk (hmem_val.toLp _) (hmem_grad.toLp _) hweak_lp
  have hvw_val_ae : W1p.value vw_raw =ᵐ[μ.restrict ω]
      fun x ↦ W1p.value (v : W1p μ ω 1) x * W1p.value w x := by
    dsimp [vw_raw]; rw [W1p.value_mk]; exact hv_lp
  have hvw_grad_ae : W1p.gradient vw_raw =ᵐ[μ.restrict ω]
      fun x ↦ W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
        W1p.value w x • W1p.gradient (v : W1p μ ω 1) x := by
    dsimp [vw_raw]; rw [W1p.gradient_mk]; exact hg_lp
  have hP_tendsto_vw : Tendsto P atTop (𝓝 vw_raw) := by
    rw [W1p.tendsto_iff_value_gradient]
    refine ⟨?_, ?_⟩
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hP_val_conv.congr fun j ↦ ?_
      rw [← lintegral_enorm_sub_eq_eLpNorm_sub]
      refine lintegral_congr_ae ?_
      filter_upwards [hvw_val_ae] with x hx
      rw [hx]
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hP_grad_conv.congr fun j ↦ ?_
      rw [← lintegral_enorm_sub_eq_eLpNorm_sub]
      refine lintegral_congr_ae ?_
      filter_upwards [hvw_grad_ae] with x hx
      rw [hx]
  have hvw_mem : vw_raw ∈ w1p0Submodule μ ω 1 :=
    (w1p0Submodule μ ω 1).isClosed.mem_of_tendsto hP_tendsto_vw
      (.of_forall fun j ↦ W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by norm_num)
        (hΦ_cd j) (hM_j0 j) (fun x _ ↦ hM_j1 j x) (fun x _ ↦ hM_j2 j x) (hΦ_cpt j) (hΦ_ts j) w)
  exact ⟨⟨vw_raw, hvw_mem⟩, hvw_val_ae, hvw_grad_ae⟩

theorem w1p0_mul_w1p_of_memLp_top
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {ω : Opens E}
    {v : W1p0 μ ω 1} {A : ℝ} (hA : 0 ≤ A)
    (hvA : ∀ᵐ x ∂μ.restrict ω, ‖W1p.value (v : W1p μ ω 1) x‖ ≤ A)
    {w : W1p μ ω 1} {B : ℝ} (hB : 0 ≤ B)
    (hwB : ∀ᵐ x ∂μ.restrict ω, ‖W1p.value w x‖ ≤ B) :
    ∃ vw : W1p0 μ ω 1,
      W1p.value (vw : W1p μ ω 1) =ᵐ[μ.restrict ω]
        (fun x ↦ W1p.value (v : W1p μ ω 1) x * W1p.value w x) ∧
      W1p.gradient (vw : W1p μ ω 1) =ᵐ[μ.restrict ω]
        fun x ↦ W1p.value (v : W1p μ ω 1) x • W1p.gradient w x +
          W1p.value w x • W1p.gradient (v : W1p μ ω 1) x := by
  obtain ⟨k, hk_cd, hk_id, hk_zero, _⟩ :=
    TauCeti.exists_contDiff_cutoff_id (r := A + 1) (R := A + 2) (by positivity) (by linarith)
  have hk0 : k 0 = 0 := hk_id 0 (by rw [abs_zero]; positivity)
  have hk_cont : Continuous (deriv k) :=
    (contDiff_one_iff_deriv.mp (hk_cd.of_le (by simp))).2
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hk_cont.continuousOn (s := Icc (-(A + 2)) (A + 2)))
  have hK0_nn : 0 ≤ K0 := (norm_nonneg _).trans (hK0 0 ⟨by linarith, by positivity⟩)
  have hk_deriv_bdd : ∀ t : ℝ, ‖deriv k t‖ ≤ K0 := by
    intro t
    by_cases ht : |t| ≤ A + 2
    · exact hK0 t ⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩
    · have h0 : deriv k t = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds (not_le.mp ht)]
          with s hs
        exact hk_zero s hs.le
      rw [h0, norm_zero]; exact hK0_nn
  have hlip_k : LipschitzWith K0.toNNReal k :=
    lipschitzWith_of_nnNorm_deriv_le (hk_cd.differentiable (by simp)) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK0_nn]; exact hk_deriv_bdd t
  have hk_val_bdd : ∀ t : ℝ, |k t| ≤ K0 * (A + 2) := by
    intro t
    by_cases ht : |t| ≤ A + 2
    · have hd := hlip_k.dist_le_mul t 0
      rw [hk0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
        Real.coe_toNNReal _ hK0_nn] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left ht hK0_nn)
    · rw [hk_zero t (not_le.mp ht).le, abs_zero]; positivity
  have hv_mem : (v : W1p μ ω 1) ∈ closure (Set.range (W1p.ofTestFunctionₗ μ ω 1)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact v.2
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hv_mem
  choose φ hφ_eq using hseq_mem
  have hφ_tendsto : Tendsto (fun m ↦ W1p.ofTestFunctionₗ μ ω 1 (φ m)) atTop
      (𝓝 (v : W1p μ ω 1)) := by
    simpa [hφ_eq] using hseq_tendsto
  have hval_t : Tendsto (fun m ↦ W1p.value (W1p.ofTestFunctionₗ μ ω 1 (φ m))) atTop
      (𝓝 (W1p.value (v : W1p μ ω 1))) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto (v : W1p μ ω 1)).comp hφ_tendsto
  have hgrad_t : Tendsto (fun m ↦ W1p.gradient (W1p.ofTestFunctionₗ μ ω 1 (φ m))) atTop
      (𝓝 (W1p.gradient (v : W1p μ ω 1))) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.tendsto (v : W1p μ ω 1)).comp hφ_tendsto
  obtain ⟨ns, hns, hns_val_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hval_t)).exists_seq_tendsto_ae
  have hval_ae : ∀ᵐ x ∂μ.restrict ω,
      Tendsto (fun j ↦ (φ (ns j) : E → ℝ) x) atTop (𝓝 (W1p.value (v : W1p μ ω 1) x)) := by
    have h2 : ∀ᵐ x ∂μ.restrict ω, ∀ j,
        W1p.value (W1p.ofTestFunctionₗ μ ω 1 (φ (ns j))) x = (φ (ns j) : E → ℝ) x :=
      ae_all_iff.mpr fun j ↦ W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := ω)
        (p := (1 : ENNReal)) (φ (ns j))
    filter_upwards [hns_val_ae, h2] with x hx1 hx2
    exact hx1.congr hx2
  exact w1p0_mul_w1p_of_memLp_top_aux hk_cd hk0 hk_deriv_bdd hk_val_bdd hk_id
    hvA hB hwB (fun j ↦ φ (ns j)) (hgrad_t.comp hns.tendsto_atTop) hval_ae


end KatoApprox

end

end Papers.arxiv_2212_13493
