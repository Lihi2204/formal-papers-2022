module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v1,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.Defs

import PaperLib.Analysis.Complex.BlochCarleson.CarlesonSeparation
import Papers.arxiv_2208_03706.BasicProperties
import Papers.arxiv_2208_03706.InterpolatingBlaschke
import Papers.arxiv_2208_03706.PrescribedZerosProp
import Papers.arxiv_2208_03706.SpaceEmbeddings

/-!
# Algebra Closure of $F(p, p-2, s) \cap H^\infty$, ODE Potential Bounds, and Dyadic Witnesses

Pointwise multiplication and exponential composition closure on $F(p, p-2, s) \cap H^\infty$,
$N_{q, s}$ ($s$-Carleson) potential estimates for prescribed-zero second-order complex differential
equations $f'' + A f = 0$, the $s = 1$ prescribed-zero corollary, and the dyadic radial sequence
witness $z_n = 1 - 2^{-(n+1)}$ under standard Lean axioms for Guanlong Bao and Fangqin Ye, *"A
Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v1`).

## Main declarations
- **Algebra & exponential closure of $F(p, p-2, s) \cap H^\infty(\mathbb{D})$**:
  `diskHInftyENorm_congr_ball`, `diskHInftyNorm_congr_ball`, `MemDiskHInfty.congr_ball`,
  `fSpaceEnergy_mul_le`, `fSpaceSeminorm_mul_le`, `MemFSpace.mul_of_memDiskHInfty`,
  `fSpaceEnergy_cexp_le`, `fSpaceSeminorm_cexp_le`, `MemFSpace.cexp_of_memDiskHInfty`,
  `fSpaceEnergy_cexp_const_mul_mul_le`, `memFSpace_cexp_const_mul_mul_of_memDiskHInfty`,
  `memFSpace_cexp_const_mul_mul_of_isInterpolatingBlaschkeProduct`,
  `memFSpace_cexp_const_mul_mul_of_isCarlesonNewmanBlaschkeProduct`, `fSpaceSubmodule`.
- **$N_{q, s}$ ODE potential estimates and $s = 1$ prescribed-zero solutions**:
  `memNSpace_of_blaschke_ode_formula`, `isSCarlesonMeasure_nSpaceMeasure_of_blaschke_ode_formula`,
  `memNSpace_potential_of_decomposition`, `memNSpace_ode_potential_of_memFSpace`,
  `exists_secondOrderODESolution_qs_one`, `exists_secondOrderODESolution_s_one_of_two_le`.
- **Dyadic radial $s$-Carleson witness $z_n = 1 - 2^{-(n+1)}$**:
  `dyadicRadialSeq`, `dyadicRadialSeq_mem_ball`, `strictMono_norm_dyadicRadialSeq`,
  `injective_dyadicRadialSeq`, `isUniformlySeparatedSeq_dyadicRadialSeq`,
  `isSeparatedSeq_dyadicRadialSeq`, `sCarlesonSup_seqCarlesonMeasureSq_dyadicRadialSeq_le`,
  `isSCarlesonMeasure_seqCarlesonMeasureSq_dyadicRadialSeq`,
  `isSCarlesonMeasure_seqCarlesonMeasureRadial_dyadicRadialSeq`,
  `exists_secondOrderODESolution_dyadicRadialSeq_qs_one`.

## Source correspondence
`main.tex`, Section 4 (lines 666–668, 683–728, 738–740).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Algebra and Exponential Closure of $F(p, p-2, s) \cap H^\infty(\mathbb{D})$ -/

section AlgebraAndExponentialClosure

private lemma priv_diskArea_ae_mem_ball : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma priv_one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

private lemma priv_measurable_mobiusInvolution (a : ℂ) :
    Measurable (Complex.mobiusInvolution a) := by
  rw [funext (Complex.mobiusInvolution_def a)]; fun_prop

private lemma priv_rpow_add_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have h2 : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
    · linarith [Real.rpow_nonneg hy p]
    · linarith [Real.rpow_nonneg hx p]
  exact (Real.rpow_le_rpow (add_nonneg hx hy) h1 hp.le).trans
    ((Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))).trans_le
      (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two p)))

/-- Congruence of `diskHInftyENorm` under pointwise equality on $\mathbb{D}$. -/
theorem diskHInftyENorm_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    diskHInftyENorm f₁ = diskHInftyENorm f₂ := by
  rw [diskHInftyENorm_def, diskHInftyENorm_def]
  exact iSup_congr fun z ↦ iSup_congr fun hz ↦ by rw [heq hz]

/-- Congruence of `diskHInftyNorm` under pointwise equality on $\mathbb{D}$. -/
theorem diskHInftyNorm_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    diskHInftyNorm f₁ = diskHInftyNorm f₂ := by
  rw [diskHInftyNorm_def, diskHInftyNorm_def, diskHInftyENorm_congr_ball heq]

/-- Congruence of `MemDiskHInfty` under pointwise equality on $\mathbb{D}$. -/
theorem MemDiskHInfty.congr_ball {f₁ f₂ : ℂ → ℂ} (hf : MemDiskHInfty f₁)
    (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) : MemDiskHInfty f₂ :=
  ⟨hf.1.congr (fun _ hz ↦ (heq hz).symm), diskHInftyENorm_congr_ball heq ▸ hf.2⟩

/-- Quantitative energy bound for pointwise products in $F(p, p-2, s) \cap H^\infty(\mathbb{D})$
(`0 < p`). -/
theorem fSpaceEnergy_mul_le {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ}
    (hf : MemDiskHInfty f) (hg : MemDiskHInfty g) :
    fSpaceEnergy p s (fun z ↦ f z * g z) ≤
      ENNReal.ofReal (2 ^ p * diskHInftyNorm g ^ p) * fSpaceEnergy p s f +
        ENNReal.ofReal (2 ^ p * diskHInftyNorm f ^ p) * fSpaceEnergy p s g := by
  let E (h : ℂ → ℂ) (a z : ℂ) : ℝ≥0∞ := ENNReal.ofReal
    (‖deriv h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
  have hm_fun (h : ℂ → ℂ) (a : ℂ) : Measurable (E h a) :=
    ((((measurable_deriv h).norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const (p - 2))).mul
      ((measurable_const.sub
        ((priv_measurable_mobiusInvolution a).norm.pow_const 2)).pow_const s)).ennreal_ofReal
  set Mg : ℝ := diskHInftyNorm g
  set Mf : ℝ := diskHInftyNorm f
  have hMg : 0 ≤ Mg := diskHInftyNorm_nonneg g
  have hMf : 0 ≤ Mf := diskHInftyNorm_nonneg f
  rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  have hle_a : (∫⁻ z, E (fun w ↦ f w * g w) a z ∂Complex.diskArea) ≤
      ENNReal.ofReal (2 ^ p * Mg ^ p) * (∫⁻ z, E f a z ∂Complex.diskArea) +
        ENNReal.ofReal (2 ^ p * Mf ^ p) * (∫⁻ z, E g a z ∂Complex.diskArea) := by
    rw [← lintegral_const_mul _ (hm_fun f a), ← lintegral_const_mul _ (hm_fun g a),
      ← lintegral_add_left ((hm_fun f a).const_mul _)]
    refine lintegral_mono_ae (priv_diskArea_ae_mem_ball.mono fun z hz ↦ ?_)
    have hder : deriv (fun w ↦ f w * g w) z = deriv f z * g z + f z * deriv g z :=
      deriv_fun_mul (hf.1.differentiableAt (isOpen_ball.mem_nhds hz))
        (hg.1.differentiableAt (isOpen_ball.mem_nhds hz))
    have hnorm_le : ‖deriv (fun w ↦ f w * g w) z‖ ≤
        Mg * ‖deriv f z‖ + Mf * ‖deriv g z‖ := by
      rw [hder]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_comm ‖deriv f z‖ ‖g z‖]
      exact add_le_add (mul_le_mul_of_nonneg_right (hg.norm_le hz) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hf.norm_le hz) (norm_nonneg _))
    have hrpow : ‖deriv (fun w ↦ f w * g w) z‖ ^ p ≤
        (2 ^ p * Mg ^ p) * ‖deriv f z‖ ^ p + (2 ^ p * Mf ^ p) * ‖deriv g z‖ ^ p := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le).trans ?_
      refine (priv_rpow_add_le (mul_nonneg hMg (norm_nonneg _))
        (mul_nonneg hMf (norm_nonneg _)) hp).trans_eq ?_
      rw [Real.mul_rpow hMg (norm_nonneg _), Real.mul_rpow hMf (norm_nonneg _)]; ring
    set wt : ℝ := (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
    have hwt : 0 ≤ wt := mul_nonneg (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hz).le _)
      (Real.rpow_nonneg
        (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hz)).le _)
    dsimp only [E]
    rw [mul_assoc (‖deriv (fun w ↦ f w * g w) z‖ ^ p), mul_assoc (‖deriv f z‖ ^ p),
      mul_assoc (‖deriv g z‖ ^ p)]
    change ENNReal.ofReal (‖deriv (fun w ↦ f w * g w) z‖ ^ p * wt) ≤
      ENNReal.ofReal (2 ^ p * Mg ^ p) * ENNReal.ofReal (‖deriv f z‖ ^ p * wt) +
        ENNReal.ofReal (2 ^ p * Mf ^ p) * ENNReal.ofReal (‖deriv g z‖ ^ p * wt)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_right hrpow hwt).trans_eq (by ring)
  exact hle_a.trans (add_le_add
    (mul_le_mul_right (le_biSup (fun b ↦ ∫⁻ z, E f b z ∂Complex.diskArea) ha) _)
    (mul_le_mul_right (le_biSup (fun b ↦ ∫⁻ z, E g b z ∂Complex.diskArea) ha) _))

/-- Quantitative seminorm bound for pointwise products in $F(p, p-2, s) \cap H^\infty(\mathbb{D})$
(`0 < p`). -/
theorem fSpaceSeminorm_mul_le {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ}
    (hf_bdd : MemDiskHInfty f) (hf : MemFSpace p s f)
    (hg_bdd : MemDiskHInfty g) (hg : MemFSpace p s g) :
    fSpaceSeminorm p s (fun z ↦ f z * g z) ≤
      2 ^ (1 + 1 / p) *
        (diskHInftyNorm g * fSpaceSeminorm p s f + diskHInftyNorm f * fSpaceSeminorm p s g) := by
  have hMg : 0 ≤ diskHInftyNorm g := diskHInftyNorm_nonneg g
  have hMf : 0 ≤ diskHInftyNorm f := diskHInftyNorm_nonneg f
  have hfin : ENNReal.ofReal (2 ^ p * diskHInftyNorm g ^ p) * fSpaceEnergy p s f +
      ENNReal.ofReal (2 ^ p * diskHInftyNorm f ^ p) * fSpaceEnergy p s g ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2⟩).ne
  have hreal := ENNReal.toReal_mono hfin (fSpaceEnergy_mul_le hp hf_bdd hg_bdd)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  set u : ℝ := 2 ^ p * diskHInftyNorm g ^ p * (fSpaceEnergy p s f).toReal
  set v : ℝ := 2 ^ p * diskHInftyNorm f ^ p * (fSpaceEnergy p s g).toReal
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  calc fSpaceSeminorm p s (fun z ↦ f z * g z)
      = (fSpaceEnergy p s (fun z ↦ f z * g z)).toReal ^ (1 / p) := fSpaceSeminorm_def p s _
    _ ≤ (u + v) ^ (1 / p) := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)
    _ ≤ 2 ^ (1 / p) * (u ^ (1 / p) + v ^ (1 / p)) := priv_rpow_add_le hu hv (one_div_pos.mpr hp)
    _ = 2 ^ (1 + 1 / p) *
          (diskHInftyNorm g * fSpaceSeminorm p s f +
            diskHInftyNorm f * fSpaceSeminorm p s g) := by
        have hterm (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E) :
            (2 ^ p * M ^ p * E) ^ (1 / p) = 2 * M * E ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) hE, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hM,
            mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one]
        dsimp [u, v]
        rw [hterm _ _ hMg ENNReal.toReal_nonneg, hterm _ _ hMf ENNReal.toReal_nonneg,
          Real.rpow_add zero_lt_two 1 (1 / p), Real.rpow_one, fSpaceSeminorm_def,
          fSpaceSeminorm_def]
        ring

/-- Pointwise multiplication closure of $F(p, p-2, s) \cap H^\infty(\mathbb{D})$ (`0 < p`): if
$f, g \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$, then
$f g \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$. -/
theorem MemFSpace.mul_of_memDiskHInfty {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ}
    (hf_bdd : MemDiskHInfty f) (hf : MemFSpace p s f)
    (hg_bdd : MemDiskHInfty g) (hg : MemFSpace p s g) :
    MemDiskHInfty (fun z ↦ f z * g z) ∧ MemFSpace p s (fun z ↦ f z * g z) :=
  ⟨hf_bdd.mul hg_bdd, ⟨hf.1.mul hg.1, (fSpaceEnergy_mul_le hp hf_bdd hg_bdd).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2⟩)⟩⟩

/-- Quantitative energy bound for $\exp \circ h$ when $h \in H^\infty(\mathbb{D})$ and `0 < p`. -/
theorem fSpaceEnergy_cexp_le {p s : ℝ} (hp : 0 < p) {h : ℂ → ℂ} (hh : MemDiskHInfty h) :
    fSpaceEnergy p s (fun z ↦ Complex.exp (h z)) ≤
      ENNReal.ofReal (Real.exp (p * diskHInftyNorm h)) * fSpaceEnergy p s h := by
  rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  calc ∫⁻ z, ENNReal.ofReal (‖deriv (fun w ↦ Complex.exp (h w)) z‖ ^ p *
          (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
          ∂Complex.diskArea
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (p * diskHInftyNorm h)) *
          ENNReal.ofReal (‖deriv h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := by
        refine lintegral_mono_ae (priv_diskArea_ae_mem_ball.mono fun z hz ↦ ?_)
        have hder : deriv (fun w ↦ Complex.exp (h w)) z = Complex.exp (h z) * deriv h z :=
          ((hh.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv
        have hexp_le : ‖Complex.exp (h z)‖ ≤ Real.exp (diskHInftyNorm h) := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm (h z)).trans (hh.norm_le hz))
        have hrpow : ‖deriv (fun w ↦ Complex.exp (h w)) z‖ ^ p ≤
            Real.exp (p * diskHInftyNorm h) * ‖deriv h z‖ ^ p := by
          rw [hder, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) p)
          calc ‖Complex.exp (h z)‖ ^ p
              ≤ Real.exp (diskHInftyNorm h) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) hexp_le hp.le
            _ = Real.exp (p * diskHInftyNorm h) := by
                rw [← Real.exp_mul, mul_comm]
        set wt : ℝ := (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
        have hwt : 0 ≤ wt := mul_nonneg (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hz).le _)
          (Real.rpow_nonneg
            (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hz)).le _)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc (‖deriv (fun w ↦ Complex.exp (h w)) z‖ ^ p), mul_assoc (‖deriv h z‖ ^ p)]
        exact (mul_le_mul_of_nonneg_right hrpow hwt).trans_eq (by dsimp [wt]; ring)
    _ ≤ ENNReal.ofReal (Real.exp (p * diskHInftyNorm h)) * fSpaceEnergy p s h := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fSpaceEnergy_def]
        exact mul_le_mul_right (le_biSup (fun b ↦ ∫⁻ z, ENNReal.ofReal
          (‖deriv h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
            (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s) ∂Complex.diskArea) ha) _

/-- Quantitative seminorm bound `fSpaceSeminorm p s (exp ∘ h) ≤ exp ‖h‖_∞ * fSpaceSeminorm p s h`
for `0 < p` and $h \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$. -/
theorem fSpaceSeminorm_cexp_le {p s : ℝ} (hp : 0 < p) {h : ℂ → ℂ}
    (hh_bdd : MemDiskHInfty h) (hh : MemFSpace p s h) :
    fSpaceSeminorm p s (fun z ↦ Complex.exp (h z)) ≤
      Real.exp (diskHInftyNorm h) * fSpaceSeminorm p s h := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.2.ne)
    (fSpaceEnergy_cexp_le hp hh_bdd)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  calc fSpaceSeminorm p s (fun z ↦ Complex.exp (h z))
      = (fSpaceEnergy p s (fun z ↦ Complex.exp (h z))).toReal ^ (1 / p) :=
        fSpaceSeminorm_def p s _
    _ ≤ (Real.exp (p * diskHInftyNorm h) * (fSpaceEnergy p s h).toReal) ^ (1 / p) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)
    _ = Real.exp (diskHInftyNorm h) * fSpaceSeminorm p s h := by
        rw [Real.mul_rpow (Real.exp_pos _).le ENNReal.toReal_nonneg, ← Real.exp_mul,
          show p * diskHInftyNorm h * (1 / p) = diskHInftyNorm h by field_simp [hp.ne'],
          fSpaceSeminorm_def]

/-- Exponential composition closure of $F(p, p-2, s) \cap H^\infty(\mathbb{D})$ (`0 < p`): if
$h \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$, then
$\exp \circ h \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$. -/
theorem MemFSpace.cexp_of_memDiskHInfty {p s : ℝ} (hp : 0 < p) {h : ℂ → ℂ}
    (hh_bdd : MemDiskHInfty h) (hh : MemFSpace p s h) :
    MemDiskHInfty (fun z ↦ Complex.exp (h z)) ∧ MemFSpace p s (fun z ↦ Complex.exp (h z)) :=
  ⟨hh_bdd.cexp, ⟨hh.1.cexp, (fSpaceEnergy_cexp_le hp hh_bdd).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2)⟩⟩

/-- Quantitative energy bound for $z \mapsto \exp(c B(z) I(z))$ when $B, I \in H^\infty(\mathbb{D})$
and `0 < p`. -/
theorem fSpaceEnergy_cexp_const_mul_mul_le {p s : ℝ} (hp : 0 < p) (c : ℂ) {B I : ℂ → ℂ}
    (hB : MemDiskHInfty B) (hI : MemDiskHInfty I) :
    fSpaceEnergy p s (fun z ↦ Complex.exp (c * B z * I z)) ≤
      ENNReal.ofReal ((2 * ‖c‖) ^ p *
        diskHInftyNorm (fun z ↦ Complex.exp (c * B z * I z)) ^ p) *
        (ENNReal.ofReal (diskHInftyNorm I ^ p) * fSpaceEnergy p s B +
          ENNReal.ofReal (diskHInftyNorm B ^ p) * fSpaceEnergy p s I) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (c * B z * I z)
  have hg_bdd : MemDiskHInfty g := ((hB.const_mul c).mul hI).cexp
  set Mg : ℝ := diskHInftyNorm g
  set MB : ℝ := diskHInftyNorm B
  set MI : ℝ := diskHInftyNorm I
  have hMg : 0 ≤ Mg := diskHInftyNorm_nonneg g
  have hMB : 0 ≤ MB := diskHInftyNorm_nonneg B
  have hMI : 0 ≤ MI := diskHInftyNorm_nonneg I
  let E (h : ℂ → ℂ) (a z : ℂ) : ℝ≥0∞ := ENNReal.ofReal
    (‖deriv h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
  have hm_fun (h : ℂ → ℂ) (a : ℂ) : Measurable (E h a) :=
    ((((measurable_deriv h).norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const (p - 2))).mul
      ((measurable_const.sub
        ((priv_measurable_mobiusInvolution a).norm.pow_const 2)).pow_const s)).ennreal_ofReal
  rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  have hle_a : (∫⁻ z, E g a z ∂Complex.diskArea) ≤
      ENNReal.ofReal ((2 * ‖c‖) ^ p * Mg ^ p) *
        (ENNReal.ofReal (MI ^ p) * (∫⁻ z, E B a z ∂Complex.diskArea) +
          ENNReal.ofReal (MB ^ p) * (∫⁻ z, E I a z ∂Complex.diskArea)) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul _ (hm_fun B a), ← lintegral_const_mul _ (hm_fun I a),
      ← lintegral_add_left ((hm_fun B a).const_mul _)]
    refine lintegral_mono_ae (priv_diskArea_ae_mem_ball.mono fun z hz ↦ ?_)
    have hdB := (hB.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdI := (hI.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg : deriv g z = g z * (c * (deriv B z * I z + B z * deriv I z)) := by
      have h1 := (((hdB.const_mul c).mul hdI).cexp).deriv
      change deriv g z = _ at h1
      rw [h1]; dsimp [g]; ring
    have hnorm_le : ‖deriv g z‖ ≤
        (‖c‖ * Mg * MI) * ‖deriv B z‖ + (‖c‖ * Mg * MB) * ‖deriv I z‖ := by
      rw [hdg, norm_mul, norm_mul]
      have hsum : ‖deriv B z * I z + B z * deriv I z‖ ≤
          MI * ‖deriv B z‖ + MB * ‖deriv I z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, mul_comm ‖deriv B z‖ ‖I z‖]
        exact add_le_add (mul_le_mul_of_nonneg_right (hI.norm_le hz) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hB.norm_le hz) (norm_nonneg _))
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_right (hg_bdd.norm_le hz) (norm_nonneg c))
        hsum (norm_nonneg _) (mul_nonneg hMg (norm_nonneg c))
      exact (by ring : ‖g z‖ * (‖c‖ * ‖deriv B z * I z + B z * deriv I z‖) =
        (‖g z‖ * ‖c‖) * ‖deriv B z * I z + B z * deriv I z‖).trans_le
        (hprod.trans_eq (by ring))
    have hrpow : ‖deriv g z‖ ^ p ≤
        ((2 * ‖c‖) ^ p * Mg ^ p * MI ^ p) * ‖deriv B z‖ ^ p +
          ((2 * ‖c‖) ^ p * Mg ^ p * MB ^ p) * ‖deriv I z‖ ^ p := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le).trans ?_
      refine (priv_rpow_add_le (by positivity) (by positivity) hp).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) hMI, Real.mul_rpow (by positivity) hMB,
        Real.mul_rpow (norm_nonneg c) hMg, Real.mul_rpow zero_le_two (norm_nonneg c)]
      ring
    set wt : ℝ := (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
    have hwt : 0 ≤ wt := mul_nonneg (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hz).le _)
      (Real.rpow_nonneg
        (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hz)).le _)
    dsimp only [E]
    rw [mul_assoc (‖deriv g z‖ ^ p), mul_assoc (‖deriv B z‖ ^ p), mul_assoc (‖deriv I z‖ ^ p)]
    change ENNReal.ofReal (‖deriv g z‖ ^ p * wt) ≤
      ENNReal.ofReal ((2 * ‖c‖) ^ p * Mg ^ p * MI ^ p) * ENNReal.ofReal (‖deriv B z‖ ^ p * wt) +
        ENNReal.ofReal ((2 * ‖c‖) ^ p * Mg ^ p * MB ^ p) * ENNReal.ofReal (‖deriv I z‖ ^ p * wt)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_right hrpow hwt).trans_eq (by ring)
  exact hle_a.trans (mul_le_mul_right (add_le_add
    (mul_le_mul_right (le_biSup (fun b ↦ ∫⁻ z, E B b z ∂Complex.diskArea) ha) _)
    (mul_le_mul_right (le_biSup (fun b ↦ ∫⁻ z, E I b z ∂Complex.diskArea) ha) _)) _)

/-- For `0 < p` and $c \in \mathbb{C}$, if $B, I \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$, then
$z \mapsto \exp(c B(z) I(z))$ belongs to $H^\infty(\mathbb{D}) \cap F(p, p-2, s)$. -/
theorem memFSpace_cexp_const_mul_mul_of_memDiskHInfty {p s : ℝ} (hp : 0 < p) (c : ℂ)
    {B I : ℂ → ℂ} (hB_bdd : MemDiskHInfty B) (hB : MemFSpace p s B)
    (hI_bdd : MemDiskHInfty I) (hI : MemFSpace p s I) :
    MemDiskHInfty (fun z ↦ Complex.exp (c * B z * I z)) ∧
      MemFSpace p s (fun z ↦ Complex.exp (c * B z * I z)) := by
  obtain ⟨hcB_bdd, hcB_fs⟩ :=
    MemFSpace.mul_of_memDiskHInfty hp (MemDiskHInfty.const c) (memFSpace_const hp s c) hB_bdd hB
  obtain ⟨hprod_bdd, hprod_fs⟩ := MemFSpace.mul_of_memDiskHInfty hp hcB_bdd hcB_fs hI_bdd hI
  exact MemFSpace.cexp_of_memDiskHInfty hp hprod_bdd hprod_fs

/-- Exponential product closure for interpolating Blaschke products in $F(p, p-2, s)$ (`0 < p`): if
$B, I \in F(p, p-2, s)$ are interpolating Blaschke products and $c \in \mathbb{C}$, then
$z \mapsto \exp(c B(z) I(z))$ belongs to $H^\infty(\mathbb{D}) \cap F(p, p-2, s)$. -/
theorem memFSpace_cexp_const_mul_mul_of_isInterpolatingBlaschkeProduct {p s : ℝ} (hp : 0 < p)
    (c : ℂ) {B I : ℂ → ℂ}
    (hB_ibp : IsInterpolatingBlaschkeProduct B) (hB : MemFSpace p s B)
    (hI_ibp : IsInterpolatingBlaschkeProduct I) (hI : MemFSpace p s I) :
    MemDiskHInfty (fun z ↦ Complex.exp (c * B z * I z)) ∧
      MemFSpace p s (fun z ↦ Complex.exp (c * B z * I z)) :=
  memFSpace_cexp_const_mul_mul_of_memDiskHInfty hp c
    (memDiskHInfty_of_isDiskInnerFunction hB_ibp.isDiskInnerFunction).1 hB
    (memDiskHInfty_of_isDiskInnerFunction hI_ibp.isDiskInnerFunction).1 hI

/-- Exponential product closure when $B \in F(p, p-2, s)$ is an interpolating Blaschke product and
$I \in F(p, p-2, s)$ is a Carleson–Newman Blaschke product (`0 < p`). -/
theorem memFSpace_cexp_const_mul_mul_of_isCarlesonNewmanBlaschkeProduct {p s : ℝ} (hp : 0 < p)
    (c : ℂ) {B I : ℂ → ℂ}
    (hB_ibp : IsInterpolatingBlaschkeProduct B) (hB : MemFSpace p s B)
    (hI_cn : IsCarlesonNewmanBlaschkeProduct I) (hI : MemFSpace p s I) :
    MemDiskHInfty (fun z ↦ Complex.exp (c * B z * I z)) ∧
      MemFSpace p s (fun z ↦ Complex.exp (c * B z * I z)) := by
  have hI_bdd : MemDiskHInfty I := by
    rcases isCarlesonNewmanBlaschkeProduct_iff.mp hI_cn with ⟨k, B_i, hBi, hprod⟩
    refine memDiskHInfty_iff_exists_bound.mpr ⟨hI.1, 1, zero_le_one, fun z hz ↦ ?_⟩
    rw [hprod z hz, Complex.norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
      (hBi i).isDiskInnerFunction.norm_le_one hz).trans_eq Finset.prod_const_one
  exact memFSpace_cexp_const_mul_mul_of_memDiskHInfty hp c
    (memDiskHInfty_of_isDiskInnerFunction hB_ibp.isDiskInnerFunction).1 hB hI_bdd hI

/-- The $\mathbb{C}$-submodule of functions in `ℂ → ℂ` belonging to $F(p, p-2, s)$ (`0 < p`). -/
def fSpaceSubmodule {p : ℝ} (hp : 0 < p) (s : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | MemFSpace p s f}
  zero_mem' := memFSpace_const hp s 0
  add_mem' hf hg := hf.add hp hg
  smul_mem' c _ hf := hf.const_mul hp c

/-- Underlying carrier set of `fSpaceSubmodule`. -/
theorem fSpaceSubmodule_def {p : ℝ} (hp : 0 < p) (s : ℝ) :
    (fSpaceSubmodule hp s : Set (ℂ → ℂ)) = {f : ℂ → ℂ | MemFSpace p s f} := rfl

/-- Membership in `fSpaceSubmodule` is equivalent to `MemFSpace`. -/
@[simp, grind =]
theorem mem_fSpaceSubmodule_iff {p : ℝ} {hp : 0 < p} {s : ℝ} {f : ℂ → ℂ} :
    f ∈ fSpaceSubmodule hp s ↔ MemFSpace p s f := Iff.rfl

end AlgebraAndExponentialClosure

/-! ### 2. $N_{q, s}$ ODE Potential Estimates and Prescribed-Zero Solutions at $s = 1$ -/

section ODEPotentialEstimates

private lemma priv_diskArea_singleton (z₀ : ℂ) : Complex.diskArea ({z₀} : Set ℂ) = 0 := by
  rw [Complex.diskArea_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton z₀)]
  have hle : volume ({z₀} ∩ ball (0 : ℂ) 1) ≤ volume ({z₀} : Set ℂ) :=
    measure_mono Set.inter_subset_left
  rw [measure_singleton] at hle
  rw [nonpos_iff_eq_zero.mp hle, mul_zero]

private lemma priv_ae_ne_of_restrict_diskArea (S : Set ℂ) (z₀ : ℂ) :
    ∀ᵐ w ∂(Complex.diskArea.restrict S), w ≠ z₀ := by
  rw [ae_iff, show {w : ℂ | ¬ w ≠ z₀} = {z₀} by ext w; simp]
  refine nonpos_iff_eq_zero.mp ?_
  calc (Complex.diskArea.restrict S) {z₀}
      ≤ Complex.diskArea {z₀} := Measure.restrict_le_self _
    _ = 0 := priv_diskArea_singleton z₀

/-- **$N_{q, s}$ potential bound for second-order ODE coefficients**: let $0 < q$, $0 < s$, and
$\gamma_1 \in (0, 1)$. Suppose $J \in F(q, q-2, s)$ is a Blaschke product on $\mathbb{D}$ whose
zero sequence $(z_n)_{n \in \mathbb{N}}$ satisfies $\inf_m \prod_{n \ne m} \rho(z_m, z_n) \ge
\gamma_1$ and $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure, and let
$h \in H^\infty(\mathbb{D}) \cap F(q, q-2, s)$ and $A \in H(\mathbb{D})$ satisfy
$J''(z_n) + 2 J'(z_n) h'(z_n) = 0$ for all $n$ and
$A = -(J'' + 2 J' h') / J - (h')^2 - h''$ away from the zeros of $J$ on $\mathbb{D}$. Then
$A \in N_{q, s}$. -/
theorem memNSpace_of_blaschke_ode_formula {q s γ₁ : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) {z : ℕ → ℂ}
    (hsep : ∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1))
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    {J h A : ℂ → ℂ}
    (hJ_bl : Complex.IsDiskBlaschkeProductWithZeros J z)
    (hJ_fs : MemFSpace q s J)
    (hh_bdd : MemDiskHInfty h)
    (hh_fs : MemFSpace q s h)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) 1))
    (hvan : ∀ n : ℕ, deriv (deriv J) (z n) + 2 * deriv J (z n) * deriv h (z n) = 0)
    (hA_eq : ∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 →
      A w = -(deriv (deriv J) w + 2 * deriv J w * deriv h w) / J w -
        (deriv h w) ^ 2 - deriv (deriv h) w) :
    MemNSpace q s A := by
  have hz_ball : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1 := hJ_bl.1.1
  have hh_bloch : MemBlochSpace h := hh_bdd.memBlochSpace
  have hh''_ns : MemNSpace q s (deriv (deriv h)) :=
    memNSpace_deriv_deriv_of_memFSpace hq hs hh_fs
  have hh'sq_ns : MemNSpace q s (fun w ↦ (deriv h w) ^ 2) := by
    simpa only [sq] using memNSpace_mul_deriv_of_memFSpace hq hh_fs hh_bloch
  let N_num : ℂ → ℂ := fun w ↦ deriv (deriv J) w + 2 * deriv J w * deriv h w
  have hN_ns : MemNSpace q s N_num := by
    have h1 := memNSpace_deriv_deriv_of_memFSpace hq hs hJ_fs
    have h2 := (memNSpace_mul_deriv_of_memFSpace hq hJ_fs hh_bloch).const_mul hq 2
    simpa only [N_num, mul_assoc] using h1.add hq h2
  have hN_growth : MemDiskGrowthSpace 2 N_num :=
    memDiskGrowthSpace_two_of_memNSpace hq hs hN_ns
  let Q : ℂ → ℂ := fun w ↦ -A w - (deriv h w) ^ 2 - deriv (deriv h) w
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) 1) :=
    (hA_diff.neg.sub hh'sq_ns.1).sub hh''_ns.1
  have hQ_eq : ∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 → Q w = N_num w / J w := fun w hw hJw ↦ by
    dsimp only [Q, N_num]
    rw [hA_eq w hw hJw]; ring
  suffices hQ_energy : nSpaceEnergy q s Q < ⊤ by
    have hQ_ns : MemNSpace q s Q := ⟨hQ_diff, hQ_energy⟩
    have hA_rec : A = fun w ↦ -Q w - (deriv h w) ^ 2 - deriv (deriv h) w :=
      funext fun w ↦ by dsimp [Q]; ring
    rw [hA_rec]
    exact ((hQ_ns.neg hq).sub hq hh'sq_ns).sub hq hh''_ns
  obtain ⟨γ₀, hγ₀_pos, hfar_lb⟩ := exists_norm_blaschke_ge_of_pseudoHyperbolicDist_ge
    hγ₁.1 (show (0 : ℝ) < γ₁ / 4 by linarith [hγ₁.1])
  obtain ⟨C_B, hCB_pos, hnear_lb⟩ := exists_norm_blaschke_ge_mul_pseudoHyperbolicDist hγ₁.1
  obtain ⟨C_G, hCG_pos, hnear_ub⟩ := norm_le_mul_pseudoHyperbolicDist_of_memDiskGrowthSpace
    (α := 2) (γ := γ₁ / 4) zero_le_two (by linarith [hγ₁.1]) (by linarith [hγ₁.2])
  set K₁ : ℝ := C_G * diskGrowthNorm 2 N_num / C_B
  have hMN_nn : 0 ≤ diskGrowthNorm 2 N_num := ENNReal.toReal_nonneg
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  set C₂ : ℝ := 4 * K₁ ^ q * (3 : ℝ) ^ |2 * q - 2| * (27 : ℝ) ^ s
  have hcarl_sup : sCarlesonSup s (seqCarlesonMeasureSq s z) < ⊤ :=
    (isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs _).mp hcarl
  let D : ℕ → Set ℂ := fun n ↦ pseudoHyperbolicDisk (z n) (γ₁ / 4)
  have hm_D : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦ by
    simp_rw [D, pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    exact measurableSet_ball.inter
      (measurableSet_lt (priv_measurable_mobiusInvolution (z n)).norm measurable_const)
  let U : Set ℂ := ⋃ n : ℕ, D n
  let Ω : Set ℂ := ball (0 : ℂ) 1 \ U
  have hm_Ω : MeasurableSet Ω := measurableSet_ball.diff (MeasurableSet.iUnion hm_D)
  let F (G : ℂ → ℂ) (a w : ℂ) : ℝ≥0∞ := ENNReal.ofReal
    (‖G w‖ ^ q * (1 - ‖w‖ ^ 2) ^ (2 * q - 2) * (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s)
  refine lt_of_le_of_lt
    (b := ENNReal.ofReal ((γ₀⁻¹) ^ q) * nSpaceEnergy q s N_num +
      ENNReal.ofReal C₂ * sCarlesonSup s (seqCarlesonMeasureSq s z)) ?_
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN_ns.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcarl_sup⟩)
  rw [nSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  have hwhole : ∫⁻ w, F Q a w ∂Complex.diskArea ≤
      (∫⁻ w in Ω, F Q a w ∂Complex.diskArea) +
        ∑' n : ℕ, ∫⁻ w in D n, F Q a w ∂Complex.diskArea := by
    have hrest : ∫⁻ w, F Q a w ∂Complex.diskArea =
        ∫⁻ w in ball (0 : ℂ) 1, F Q a w ∂Complex.diskArea := by
      rw [Measure.restrict_eq_self_of_ae_mem priv_diskArea_ae_mem_ball]
    have hsub : ball (0 : ℂ) 1 ⊆ Ω ∪ U := fun w hw ↦ by
      by_cases hwU : w ∈ U
      · exact Or.inr hwU
      · exact Or.inl ⟨hw, hwU⟩
    exact hrest.trans_le ((lintegral_mono_set hsub).trans
      ((lintegral_union_le (F Q a) Ω U).trans
        (add_le_add le_rfl (lintegral_iUnion_le D (F Q a)))))
  have hΩ_le : ∫⁻ w in Ω, F Q a w ∂Complex.diskArea ≤
      ENNReal.ofReal ((γ₀⁻¹) ^ q) * nSpaceEnergy q s N_num := by
    have hpt_Ω : ∀ w ∈ Ω, F Q a w ≤ ENNReal.ofReal ((γ₀⁻¹) ^ q) * F N_num a w := fun w hw ↦ by
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hw.1
      have hfar : ∀ n : ℕ, γ₁ / 4 ≤ TauCeti.pseudoHyperbolicExpr w (z n) := fun n ↦ by
        rw [TauCeti.pseudoHyperbolicExpr_comm]
        exact not_lt.mp fun hlt ↦ hw.2 (Set.mem_iUnion.mpr ⟨n, hw_ball, hlt⟩)
      have hJw_ge : γ₀ ≤ ‖J w‖ := hfar_lb hJ_bl hsep w hw_ball hfar
      have hJw_ne : J w ≠ 0 := norm_ne_zero_iff.mp (hγ₀_pos.trans_le hJw_ge).ne'
      have hQw_le : ‖Q w‖ ≤ γ₀⁻¹ * ‖N_num w‖ := by
        rw [hQ_eq w hw_ball hJw_ne, norm_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hγ₀_pos hJw_ge
      have hrpow : ‖Q w‖ ^ q ≤ (γ₀⁻¹) ^ q * ‖N_num w‖ ^ q :=
        (Real.rpow_le_rpow (norm_nonneg _) hQw_le hq.le).trans_eq
          (Real.mul_rpow (inv_nonneg.mpr hγ₀_pos.le) (norm_nonneg _))
      set wt : ℝ := (1 - ‖w‖ ^ 2) ^ (2 * q - 2) * (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s
      have hwt : 0 ≤ wt := mul_nonneg (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hw_ball).le _)
        (Real.rpow_nonneg
          (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hw_ball)).le _)
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc (‖Q w‖ ^ q), mul_assoc (‖N_num w‖ ^ q)]
      exact (mul_le_mul_of_nonneg_right hrpow hwt).trans_eq (by dsimp [wt]; ring)
    calc ∫⁻ w in Ω, F Q a w ∂Complex.diskArea
        ≤ ∫⁻ w in Ω, ENNReal.ofReal ((γ₀⁻¹) ^ q) * F N_num a w ∂Complex.diskArea :=
          setLIntegral_mono' hm_Ω hpt_Ω
      _ ≤ ∫⁻ w, ENNReal.ofReal ((γ₀⁻¹) ^ q) * F N_num a w ∂Complex.diskArea :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((γ₀⁻¹) ^ q) * ∫⁻ w, F N_num a w ∂Complex.diskArea :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((γ₀⁻¹) ^ q) * nSpaceEnergy q s N_num := by
          rw [nSpaceEnergy_def]
          exact mul_le_mul_right
            (le_biSup (fun b ↦ ∫⁻ w, F N_num b w ∂Complex.diskArea) ha) _
  have hDn_le : ∀ n : ℕ, ∫⁻ w in D n, F Q a w ∂Complex.diskArea ≤
      ENNReal.ofReal C₂ *
        ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) := fun n ↦ by
    have hzn_pos : 0 < 1 - ‖z n‖ ^ 2 := priv_one_sub_norm_sq_pos (hz_ball n)
    have hmob_zn_pos : 0 < 1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2 :=
      priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha (hz_ball n))
    have hsub_half : D n ⊆ pseudoHyperbolicDisk (z n) (1 / 2) := fun w hw ↦
      ⟨hw.1, hw.2.trans (by linarith [hγ₁.2])⟩
    set B_n : ℝ := K₁ ^ q * ((1 - ‖z n‖ ^ 2) ^ (2 * q))⁻¹ *
      ((3 : ℝ) ^ |2 * q - 2| * (1 - ‖z n‖ ^ 2) ^ (2 * q - 2)) *
      ((27 : ℝ) ^ s * (1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s)
    have hBn_nn : 0 ≤ B_n := by dsimp [B_n]; positivity
    have hae_le : ∀ᵐ w ∂(Complex.diskArea.restrict (D n)),
        F Q a w ≤ ENNReal.ofReal B_n := by
      filter_upwards [ae_restrict_mem (hm_D n),
        priv_ae_ne_of_restrict_diskArea (D n) (z n)] with w hw hwn
      have hw_half : w ∈ pseudoHyperbolicDisk (z n) (1 / 2) := hsub_half hw
      have hdist_pos : 0 < TauCeti.pseudoHyperbolicExpr w (z n) :=
        lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
            hw.1 (hz_ball n)).not.mpr hwn))
      have hJw_ge : C_B * TauCeti.pseudoHyperbolicExpr w (z n) ≤ ‖J w‖ :=
        hnear_lb hJ_bl hsep n w hw
      have hJw_ne : J w ≠ 0 := norm_ne_zero_iff.mp ((mul_pos hCB_pos hdist_pos).trans_le hJw_ge).ne'
      have hNw_le : ‖N_num w‖ ≤
          C_G * diskGrowthNorm 2 N_num * TauCeti.pseudoHyperbolicExpr w (z n) /
            (1 - ‖z n‖ ^ 2) ^ 2 := by
        simpa only [Real.rpow_ofNat] using hnear_ub hN_growth (hz_ball n) (hvan n) w hw
      have hQw_le : ‖Q w‖ ≤ K₁ / (1 - ‖z n‖ ^ 2) ^ 2 := by
        rw [hQ_eq w hw.1 hJw_ne, norm_div]
        calc ‖N_num w‖ / ‖J w‖
            ≤ (C_G * diskGrowthNorm 2 N_num * TauCeti.pseudoHyperbolicExpr w (z n) /
                  (1 - ‖z n‖ ^ 2) ^ 2) / (C_B * TauCeti.pseudoHyperbolicExpr w (z n)) :=
              div_le_div₀ (by positivity) hNw_le
                (mul_pos hCB_pos hdist_pos) hJw_ge
          _ = K₁ / (1 - ‖z n‖ ^ 2) ^ 2 := by
              dsimp [K₁]; field_simp [hCB_pos.ne', hdist_pos.ne', hzn_pos.ne']
      have hQ_rpow : ‖Q w‖ ^ q ≤ K₁ ^ q * ((1 - ‖z n‖ ^ 2) ^ (2 * q))⁻¹ := by
        refine (Real.rpow_le_rpow (norm_nonneg _) hQw_le hq.le).trans_eq ?_
        rw [Real.div_rpow hK₁_nn (sq_nonneg _), ← Real.rpow_natCast (1 - ‖z n‖ ^ 2) 2,
          Nat.cast_ofNat, ← Real.rpow_mul hzn_pos.le, div_eq_mul_inv]
      obtain ⟨hlo, hhi, _, _⟩ := pseudoHyperbolicDisk_radial_bounds (hz_ball n) (by norm_num)
        hw_half
      rw [show (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) = 1 / 3 by norm_num] at hlo
      rw [show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num] at hhi
      have hrad := rpow_ratio_three_bound (priv_one_sub_norm_sq_pos hw.1) hzn_pos
        (by linarith) (by linarith) (2 * q - 2)
      obtain ⟨_, _, _, hker_hi⟩ := pseudoHyperbolicDisk_kernel_bounds ha (hz_ball n) (by norm_num)
        hw_half
      rw [show ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ 3 = (27 : ℝ) by norm_num] at hker_hi
      have hmob_w_pos := priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hw.1)
      have hker := (Real.rpow_le_rpow hmob_w_pos.le hker_hi hs.le).trans_eq
        (Real.mul_rpow (by norm_num) hmob_zn_pos.le)
      dsimp only [F]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [B_n]
      exact mul_le_mul (mul_le_mul hQ_rpow hrad
        (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hw.1).le _) (by positivity))
        hker (Real.rpow_nonneg hmob_w_pos.le s) (by positivity)
    have harea : Complex.diskArea (D n) ≤ ENNReal.ofReal (4 * (1 - ‖z n‖ ^ 2) ^ 2) := by
      refine (measure_mono hsub_half).trans ?_
      have hb := (diskArea_pseudoHyperbolicDisk_bounds (r := 1 / 2) (hz_ball n)
        (by norm_num) (by norm_num)).2
      rwa [show (1 / 2 : ℝ) ^ 2 * (1 - ‖z n‖ ^ 2) ^ 2 / (1 - 1 / 2) ^ 4 =
        4 * (1 - ‖z n‖ ^ 2) ^ 2 by ring] at hb
    calc ∫⁻ w in D n, F Q a w ∂Complex.diskArea
        ≤ ∫⁻ _ in D n, ENNReal.ofReal B_n ∂Complex.diskArea := lintegral_mono_ae hae_le
      _ = ENNReal.ofReal B_n * Complex.diskArea (D n) := setLIntegral_const (D n) _
      _ ≤ ENNReal.ofReal B_n * ENNReal.ofReal (4 * (1 - ‖z n‖ ^ 2) ^ 2) :=
          mul_le_mul_right harea _
      _ = ENNReal.ofReal C₂ *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) := by
          rw [← ENNReal.ofReal_mul hBn_nn, ← ENNReal.ofReal_mul (by dsimp [C₂]; positivity)]
          congr 1; dsimp [B_n, C₂]
          have hexp : (1 - ‖z n‖ ^ 2) ^ (2 * q - 2) * (1 - ‖z n‖ ^ 2) ^ 2 =
              (1 - ‖z n‖ ^ 2) ^ (2 * q) := by
            rw [← Real.rpow_natCast (1 - ‖z n‖ ^ 2) 2, Nat.cast_ofNat,
              ← Real.rpow_add hzn_pos]; congr 1; ring
          have hpos_2q : (1 - ‖z n‖ ^ 2) ^ (2 * q) ≠ 0 :=
            (Real.rpow_pos_of_pos hzn_pos (2 * q)).ne'
          calc K₁ ^ q * ((1 - ‖z n‖ ^ 2) ^ (2 * q))⁻¹ *
                  (3 ^ |2 * q - 2| * (1 - ‖z n‖ ^ 2) ^ (2 * q - 2)) *
                  (27 ^ s * (1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) *
                  (4 * (1 - ‖z n‖ ^ 2) ^ 2)
              = 4 * K₁ ^ q * 3 ^ |2 * q - 2| * 27 ^ s *
                  ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) *
                  (((1 - ‖z n‖ ^ 2) ^ (2 * q))⁻¹ *
                    ((1 - ‖z n‖ ^ 2) ^ (2 * q - 2) * (1 - ‖z n‖ ^ 2) ^ 2)) := by
                  ring
            _ = 4 * K₁ ^ q * 3 ^ |2 * q - 2| * 27 ^ s *
                  (1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s := by
                rw [hexp, inv_mul_cancel₀ hpos_2q, mul_one]
  have hsum_le : (∑' n : ℕ, ∫⁻ w in D n, F Q a w ∂Complex.diskArea) ≤
      ENNReal.ofReal C₂ * sCarlesonSup s (seqCarlesonMeasureSq s z) := by
    calc (∑' n : ℕ, ∫⁻ w in D n, F Q a w ∂Complex.diskArea)
        ≤ ∑' n : ℕ, ENNReal.ofReal C₂ *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) :=
          _root_.tsum_le_tsum hDn_le
      _ = ENNReal.ofReal C₂ *
            ∑' n : ℕ, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C₂ * sCarlesonSup s (seqCarlesonMeasureSq s z) := by
          rw [sCarlesonSup_seqCarlesonMeasureSq s hz_ball]
          exact mul_le_mul_right (le_biSup (fun b ↦ ∑' n : ℕ,
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b (z n)‖ ^ 2) ^ s)) ha) _
  exact hwhole.trans (add_le_add hΩ_le hsum_le)

/-- $s$-Carleson measure form of `memNSpace_of_blaschke_ode_formula`: under the hypotheses of
`memNSpace_of_blaschke_ode_formula`, the weighted area measure `nSpaceMeasure q s A` is an
$s$-Carleson measure on $\mathbb{D}$. -/
theorem isSCarlesonMeasure_nSpaceMeasure_of_blaschke_ode_formula {q s γ₁ : ℝ}
    (hq : 0 < q) (hs : 0 < s) (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) {z : ℕ → ℂ}
    (hsep : ∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1))
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    {J h A : ℂ → ℂ}
    (hJ_bl : Complex.IsDiskBlaschkeProductWithZeros J z)
    (hJ_fs : MemFSpace q s J)
    (hh_bdd : MemDiskHInfty h)
    (hh_fs : MemFSpace q s h)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) 1))
    (hvan : ∀ n : ℕ, deriv (deriv J) (z n) + 2 * deriv J (z n) * deriv h (z n) = 0)
    (hA_eq : ∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 →
      A w = -(deriv (deriv J) w + 2 * deriv J w * deriv h w) / J w -
        (deriv h w) ^ 2 - deriv (deriv h) w) :
    IsSCarlesonMeasure s (nSpaceMeasure q s A) :=
  (memNSpace_iff_isSCarlesonMeasure_nSpaceMeasure hs hA_diff).mp
    (memNSpace_of_blaschke_ode_formula hq hs hγ₁ hsep hcarl hJ_bl hJ_fs hh_bdd hh_fs
      hA_diff hvan hA_eq)

/-- **$N_{q, s}$ potential and $F(p, p-2, s) \cap H^\infty$ solution estimate for the Earl–Blaschke
ODE decomposition**: when $J, J_1$ in the constructive decomposition of $f'' + A f = 0$ belong to
$F(q, q-2, s)$ (and to $F(p, p-2, s)$), the ODE coefficient $A$ belongs to $N_{q, s}$
(`nSpaceMeasure q s A` is $s$-Carleson) and the prescribed-zero solution $f = J e^h$ belongs to
$F(p, p-2, s) \cap H^\infty(\mathbb{D})$. -/
theorem memNSpace_potential_of_decomposition {p q s γ₁ : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) (C_const : ℂ) {z η : ℕ → ℂ}
    (hsep : ∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1))
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    {J J₁ h A f : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJ₁ : IsInterpolatingBlaschkeProductWithZeros J₁ η)
    (hJ_p : MemFSpace p s J) (hJ₁_p : MemFSpace p s J₁)
    (hJ_q : MemFSpace q s J) (hJ₁_q : MemFSpace q s J₁)
    (hh_eq : ∀ w ∈ ball (0 : ℂ) 1, h w = C_const * J₁ w * J w)
    (hf_eq : ∀ w ∈ ball (0 : ℂ) 1, f w = J w * Complex.exp (h w))
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) 1))
    (hvan : ∀ n : ℕ, deriv (deriv J) (z n) + 2 * deriv J (z n) * deriv h (z n) = 0)
    (hA_eq : ∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 →
      A w = -(deriv (deriv J) w + 2 * deriv J w * deriv h w) / J w -
        (deriv h w) ^ 2 - deriv (deriv h) w) :
    MemNSpace q s A ∧ IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧
      MemDiskHInfty f ∧ MemFSpace p s f := by
  have hJ_bdd : MemDiskHInfty J := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ.1).1
  have hJ₁_bdd : MemDiskHInfty J₁ := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ₁.1).1
  let h₀ : ℂ → ℂ := fun w ↦ C_const * J₁ w * J w
  have hh₀_heq : Set.EqOn h₀ h (ball (0 : ℂ) 1) := fun w hw ↦ (hh_eq w hw).symm
  obtain ⟨hcJ₁_bdd, hcJ₁_q⟩ := MemFSpace.mul_of_memDiskHInfty hq
    (MemDiskHInfty.const C_const) (memFSpace_const hq s C_const) hJ₁_bdd hJ₁_q
  obtain ⟨hh₀_bdd, hh₀_q⟩ := MemFSpace.mul_of_memDiskHInfty hq hcJ₁_bdd hcJ₁_q hJ_bdd hJ_q
  have hh_bdd : MemDiskHInfty h := hh₀_bdd.congr_ball hh₀_heq
  have hh_q : MemFSpace q s h := hh₀_q.congr_ball hh₀_heq
  obtain ⟨_, hcJ₁_p⟩ := MemFSpace.mul_of_memDiskHInfty hp
    (MemDiskHInfty.const C_const) (memFSpace_const hp s C_const) hJ₁_bdd hJ₁_p
  obtain ⟨_, hh₀_p⟩ := MemFSpace.mul_of_memDiskHInfty hp hcJ₁_bdd hcJ₁_p hJ_bdd hJ_p
  have hh_p : MemFSpace p s h := hh₀_p.congr_ball hh₀_heq
  obtain ⟨hexp_bdd, hexp_p⟩ := MemFSpace.cexp_of_memDiskHInfty hp hh_bdd hh_p
  obtain ⟨hf₀_bdd, hf₀_p⟩ := MemFSpace.mul_of_memDiskHInfty hp hJ_bdd hJ_p hexp_bdd hexp_p
  have hf_heq : Set.EqOn (fun w ↦ J w * Complex.exp (h w)) f (ball (0 : ℂ) 1) :=
    fun w hw ↦ (hf_eq w hw).symm
  have hA_ns : MemNSpace q s A :=
    memNSpace_of_blaschke_ode_formula hq hs hγ₁ hsep hcarl hJ.1 hJ_q hh_bdd hh_q
      hA_diff hvan hA_eq
  exact ⟨hA_ns, (memNSpace_iff_isSCarlesonMeasure_nSpaceMeasure hs hA_diff).mp hA_ns,
    hf₀_bdd.congr_ball hf_heq, hf₀_p.congr_ball hf_heq⟩

/-- Alias of `memNSpace_potential_of_decomposition` for the ODE potential $A \in N_{q, s}$ alone. -/
theorem memNSpace_ode_potential_of_memFSpace {q s γ₁ : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) (C_const : ℂ) {z η : ℕ → ℂ}
    (hsep : ∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1))
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    {J J₁ h A : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJ₁ : IsInterpolatingBlaschkeProductWithZeros J₁ η)
    (hJ_q : MemFSpace q s J) (hJ₁_q : MemFSpace q s J₁)
    (hh_eq : ∀ w ∈ ball (0 : ℂ) 1, h w = C_const * J₁ w * J w)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) 1))
    (hvan : ∀ n : ℕ, deriv (deriv J) (z n) + 2 * deriv J (z n) * deriv h (z n) = 0)
    (hA_eq : ∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 →
      A w = -(deriv (deriv J) w + 2 * deriv J w * deriv h w) / J w -
        (deriv h w) ^ 2 - deriv (deriv h) w) :
    MemNSpace q s A ∧ IsSCarlesonMeasure s (nSpaceMeasure q s A) := by
  have h := memNSpace_potential_of_decomposition hq hq hs hγ₁ C_const hsep hcarl hJ hJ₁
    hJ_q hJ₁_q hJ_q hJ₁_q hh_eq (f := fun w ↦ J w * Complex.exp (h w)) (fun _ _ ↦ rfl)
    hA_diff hvan hA_eq
  exact ⟨h.1, h.2.1⟩

/-- **Prescribed-zero second-order ODE theorem at $s = 1$**: for every separated sequence
$(z_n)_{n \in \mathbb{N}}$ in $\mathbb{D}$ whose radial discrete measure
$\sum_n (1 - \|z_n\|) \delta_{z_n}$ is a $1$-Carleson measure, there exist $A \in H(\mathbb{D})$
with $\|A(z)\|^2 (1 - \|z\|^2)^3\,dm(z)$ a $1$-Carleson measure (`MemNSpace 2 1 A`) and a bounded
holomorphic solution $f \in F(2, 0, 1) \cap H^\infty(\mathbb{D})$ of $f'' + A f = 0$ whose exact
simple zero sequence on $\mathbb{D}$ is $(z_n)_{n \in \mathbb{N}}$. -/
theorem exists_secondOrderODESolution_qs_one {z : ℕ → ℂ}
    (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure 1 (seqCarlesonMeasureRadial 1 z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧
      MemNSpace 2 1 A ∧
      IsSCarlesonMeasure 1 (nSpaceMeasure 2 1 A) ∧
      MemFSpace 2 1 f ∧
      MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧
      HasZeroSequenceOnDisk f z := by
  have hz_unif : Complex.IsUniformlySeparatedSeq z :=
    isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure.mpr ⟨hsep, hcarl⟩
  have hcarl_sq : IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z) :=
    (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial zero_le_one hsep.1).mpr hcarl
  let J : ℂ → ℂ := Complex.blaschkeSeqMap (1 : Circle) z
  have hJ : IsInterpolatingBlaschkeProductWithZeros J z :=
    ⟨isDiskBlaschkeProductWithZeros_blaschkeSeqMap (1 : Circle) hz_unif.isBlaschkeSeq, hz_unif⟩
  obtain ⟨γ₁, hγ₁, C_const, η, J₁, h, A, f, hprod, _, _, hJ₁, hh_eq, hf_eq,
    hA_diff, _, hvan, hA_eq, hf_bdd, hode, hf_zeros⟩ :=
    exists_secondOrderODE_blaschke_decomposition hJ
  have hJ_fs : MemFSpace 2 1 J :=
    (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ.1).1.memFSpace_two_one
  have hJ₁_fs : MemFSpace 2 1 J₁ :=
    (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ₁.1).1.memFSpace_two_one
  obtain ⟨hA_ns, hA_carl, _, hf_fs⟩ :=
    memNSpace_potential_of_decomposition (by norm_num) (by norm_num) zero_lt_one
      hγ₁ C_const hprod hcarl_sq hJ hJ₁ hJ_fs hJ₁_fs hJ_fs hJ₁_fs hh_eq hf_eq
      hA_diff hvan hA_eq
  exact ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode, hf_zeros⟩

/-- Monotonicity extension of `exists_secondOrderODESolution_qs_one` at $s = 1$ to all exponents
$p \ge 2$ and $q \ge 2$. -/
theorem exists_secondOrderODESolution_s_one_of_two_le {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure 1 (seqCarlesonMeasureRadial 1 z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧
      MemNSpace q 1 A ∧
      IsSCarlesonMeasure 1 (nSpaceMeasure q 1 A) ∧
      MemFSpace p 1 f ∧
      MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧
      HasZeroSequenceOnDisk f z := by
  obtain ⟨A, f, hA_diff, hA_ns2, _, hf_fs2, hf_bdd, hode, hf_zeros⟩ :=
    exists_secondOrderODESolution_qs_one hsep hcarl
  have hA_ns : MemNSpace q 1 A := memNSpace_mono (by norm_num) hq zero_lt_one le_rfl hA_ns2
  have hf_fs : MemFSpace p 1 f := memFSpace_mono (by norm_num) hp zero_lt_one le_rfl hf_fs2
  exact ⟨A, f, hA_diff, hA_ns,
    (memNSpace_iff_isSCarlesonMeasure_nSpaceMeasure zero_lt_one hA_diff).mp hA_ns,
    hf_fs, hf_bdd, hode, hf_zeros⟩

end ODEPotentialEstimates

/-! ### 3. Concrete Dyadic Radial $s$-Carleson Witness $z_n = 1 - 2^{-(n+1)}$ -/

section DyadicRadialWitness

/-- Canonical dyadic radial sequence $z_n = 1 - 2^{-(n + 1)} \in [1/2, 1) \subset \mathbb{D}$. -/
def dyadicRadialSeq (n : ℕ) : ℂ := ((1 - (2 : ℝ) ^ (-(n + 1 : ℝ)) : ℝ) : ℂ)

/-- Unfolding identity for `dyadicRadialSeq`. -/
theorem dyadicRadialSeq_def (n : ℕ) :
    dyadicRadialSeq n = ((1 - (2 : ℝ) ^ (-(n + 1 : ℝ)) : ℝ) : ℂ) := rfl

private lemma priv_dyadic_step_eq (n : ℕ) :
    (2 : ℝ) ^ (-(n + 1 : ℝ)) = (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]

private lemma priv_dyadic_step_bounds (n : ℕ) :
    0 < (2 : ℝ) ^ (-(n + 1 : ℝ)) ∧ (2 : ℝ) ^ (-(n + 1 : ℝ)) ≤ 1 / 2 := by
  rw [priv_dyadic_step_eq]
  refine ⟨by positivity, ?_⟩
  calc (2⁻¹ : ℝ) ^ (n + 1)
      ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    _ = 1 / 2 := by norm_num

/-- Exact norm formula $\|z_n\| = 1 - 2^{-(n + 1)}$ for `dyadicRadialSeq`. -/
@[simp, grind =]
theorem norm_dyadicRadialSeq (n : ℕ) :
    ‖dyadicRadialSeq n‖ = 1 - (2 : ℝ) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨_, hle⟩ := priv_dyadic_step_bounds n
  rw [dyadicRadialSeq_def, Complex.norm_of_nonneg (by linarith)]

/-- Exact boundary defect `1 - ‖dyadicRadialSeq n‖ = 2 ^ (-(n + 1 : ℝ))`. -/
@[grind =]
theorem one_sub_norm_dyadicRadialSeq (n : ℕ) :
    1 - ‖dyadicRadialSeq n‖ = (2 : ℝ) ^ (-(n + 1 : ℝ)) := by
  rw [norm_dyadicRadialSeq]; ring

/-- Every point of `dyadicRadialSeq` lies in the open unit disc $\mathbb{D}$ with
$1 / 2 \le \|z_n\| < 1$. -/
theorem dyadicRadialSeq_mem_ball (n : ℕ) : dyadicRadialSeq n ∈ ball (0 : ℂ) 1 := by
  obtain ⟨hpos, _⟩ := priv_dyadic_step_bounds n
  rw [mem_ball_zero_iff, norm_dyadicRadialSeq]; linarith

private lemma priv_one_sub_norm_succ_div_dyadicRadialSeq (n : ℕ) :
    (1 - ‖dyadicRadialSeq (n + 1)‖) / (1 - ‖dyadicRadialSeq n‖) ≤ 1 / 2 := by
  rw [one_sub_norm_dyadicRadialSeq, one_sub_norm_dyadicRadialSeq,
    priv_dyadic_step_eq, priv_dyadic_step_eq, pow_succ (2⁻¹ : ℝ) (n + 1),
    mul_div_cancel_left₀ _ (by positivity)]
  norm_num

/-- The norms `n ↦ ‖dyadicRadialSeq n‖` are strictly increasing. -/
theorem strictMono_norm_dyadicRadialSeq : StrictMono (fun n : ℕ ↦ ‖dyadicRadialSeq n‖) :=
  Complex.strictMono_norm_of_one_sub_norm_succ_div_le dyadicRadialSeq_mem_ball
    ⟨by norm_num, by norm_num⟩ priv_one_sub_norm_succ_div_dyadicRadialSeq

/-- `dyadicRadialSeq` is injective. -/
theorem injective_dyadicRadialSeq : Function.Injective dyadicRadialSeq :=
  Complex.injective_of_one_sub_norm_succ_div_le dyadicRadialSeq_mem_ball
    ⟨by norm_num, by norm_num⟩ priv_one_sub_norm_succ_div_dyadicRadialSeq

/-- `dyadicRadialSeq` is uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq`). -/
theorem isUniformlySeparatedSeq_dyadicRadialSeq :
    Complex.IsUniformlySeparatedSeq dyadicRadialSeq :=
  Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le dyadicRadialSeq_mem_ball
    ⟨by norm_num, by norm_num⟩ priv_one_sub_norm_succ_div_dyadicRadialSeq

/-- `dyadicRadialSeq` is pseudo-hyperbolically separated (`IsSeparatedSeq`). -/
theorem isSeparatedSeq_dyadicRadialSeq : IsSeparatedSeq dyadicRadialSeq :=
  isSeparatedSeq_of_isUniformlySeparatedSeq isUniformlySeparatedSeq_dyadicRadialSeq

/-- Explicit uniform $s$-Carleson supremum bound for `dyadicRadialSeq` across every $s > 0$. -/
theorem sCarlesonSup_seqCarlesonMeasureSq_dyadicRadialSeq_le {s : ℝ} (hs : 0 < s) :
    sCarlesonSup s (seqCarlesonMeasureSq s dyadicRadialSeq) ≤
      ENNReal.ofReal (2 * 4 ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹) := by
  set q : ℝ := (2 : ℝ) ^ (-s)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two (-s)
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  have hinv_pow_s : ∀ k : ℕ, ((2⁻¹ : ℝ) ^ k) ^ s = q ^ k := fun k ↦ by
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 k,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast q k]
    dsimp [q]; rw [← Real.rpow_mul zero_le_two]; congr 1; ring
  have hgeom_sum : ∑' k : ℕ, ENNReal.ofReal (4 ^ s * q ^ k) =
      ENNReal.ofReal (4 ^ s * (1 - q)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (4 ^ s)),
      tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
  rw [sCarlesonSup_seqCarlesonMeasureSq s dyadicRadialSeq_mem_ball]
  refine iSup₂_le fun a ha ↦ ?_
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set h : ℝ := 1 - ‖a‖
  have hh0 : 0 < h := sub_pos.mpr ha1
  let t : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun _ ↦ by dsimp [t]; positivity
  have hmob_le : ∀ n : ℕ,
      1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq n)‖ ^ 2 ≤
        4 * h * t n / ‖1 - star a * dyadicRadialSeq n‖ ^ 2 ∧
      h ≤ ‖1 - star a * dyadicRadialSeq n‖ ∧
      t n ≤ ‖1 - star a * dyadicRadialSeq n‖ := fun n ↦ by
    have hzb := dyadicRadialSeq_mem_ball n
    have hnorm_z : ‖dyadicRadialSeq n‖ = 1 - t n := by
      rw [norm_dyadicRadialSeq, priv_dyadic_step_eq]
    have hz_nn : 0 ≤ 1 - t n := hnorm_z ▸ norm_nonneg (dyadicRadialSeq n)
    have hrev : 1 - ‖a‖ * (1 - t n) ≤ ‖1 - star a * dyadicRadialSeq n‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (star a * dyadicRadialSeq n)
      rwa [norm_one, norm_mul, norm_star, hnorm_z] at h1
    have hden_h : h ≤ ‖1 - star a * dyadicRadialSeq n‖ := by
      have hmul : ‖a‖ * (1 - t n) ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [ht_pos n]) (norm_nonneg a)
      exact (show h ≤ 1 - ‖a‖ * (1 - t n) by dsimp [h]; linarith).trans hrev
    have hden_t : t n ≤ ‖1 - star a * dyadicRadialSeq n‖ := by
      have hmul : ‖a‖ * (1 - t n) ≤ 1 * (1 - t n) :=
        mul_le_mul_of_nonneg_right ha1.le hz_nn
      exact (show t n ≤ 1 - ‖a‖ * (1 - t n) by linarith).trans hrev
    refine ⟨?_, hden_h, hden_t⟩
    rw [one_sub_norm_mobiusInvolution_sq ha hzb]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h1a : 1 - ‖a‖ ^ 2 ≤ 2 * h := by dsimp [h]; nlinarith [norm_nonneg a]
    have h1z : 1 - ‖dyadicRadialSeq n‖ ^ 2 ≤ 2 * t n := by
      rw [hnorm_z]; nlinarith [sq_nonneg (t n)]
    calc (1 - ‖a‖ ^ 2) * (1 - ‖dyadicRadialSeq n‖ ^ 2)
        ≤ (2 * h) * (2 * t n) := mul_le_mul h1a h1z
          (priv_one_sub_norm_sq_pos hzb).le (by positivity)
      _ = 4 * h * t n := by ring
  have hex_le : ∃ n : ℕ, t n ≤ h := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hh0 (by norm_num : (2⁻¹ : ℝ) < 1)
    exact ⟨n, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans hn.le⟩
  classical
  let n₀ : ℕ := Nat.find hex_le
  have htn₀ : t n₀ ≤ h := Nat.find_spec hex_le
  let u : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq n)‖ ^ 2) ^ s)
  let f_head : ℕ → ℝ≥0∞ := fun n ↦ if n < n₀ then u n else 0
  let f_tail : ℕ → ℝ≥0∞ := fun n ↦ if n₀ ≤ n then u n else 0
  have hsplit_u : ∑' n : ℕ, u n = (∑ n ∈ Finset.range n₀, u n) + ∑' m : ℕ, u (m + n₀) := by
    have hhead_eq : (∑' n : ℕ, f_head n) = ∑ n ∈ Finset.range n₀, u n := by
      rw [tsum_eq_sum (s := Finset.range n₀) fun n hn ↦ by
        simp [f_head, Finset.mem_range.not.mp hn]]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [f_head, Finset.mem_range.mp hn]
    have htail_eq : (∑' n : ℕ, f_tail n) = ∑' m : ℕ, u (m + n₀) := by
      rw [← (add_left_injective n₀).tsum_eq fun n hn ↦ by
        have hge : n₀ ≤ n := by
          by_contra hlt; exact (Function.mem_support.mp hn) (by simp [f_tail, hlt])
        exact ⟨n - n₀, Nat.sub_add_cancel hge⟩]
      exact tsum_congr fun m ↦ by simp [f_tail]
    calc ∑' n : ℕ, u n
        = ∑' n : ℕ, (f_head n + f_tail n) := tsum_congr fun n ↦ by
            by_cases hn : n < n₀
            · simp [f_head, f_tail, hn, not_le_of_gt hn]
            · simp [f_head, f_tail, hn, not_lt.mp hn]
      _ = (∑' n : ℕ, f_head n) + ∑' n : ℕ, f_tail n :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ = (∑ n ∈ Finset.range n₀, u n) + ∑' m : ℕ, u (m + n₀) := by rw [hhead_eq, htail_eq]
  rw [show (∑' n : ℕ,
      ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq n)‖ ^ 2) ^ s)) =
    ∑' n : ℕ, u n from rfl, hsplit_u]
  have htail : (∑' m : ℕ, u (m + n₀)) ≤ ENNReal.ofReal (4 ^ s * (1 - q)⁻¹) := by
    rw [← hgeom_sum]
    refine _root_.tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hmob, hden_h, _⟩ := hmob_le (m + n₀)
    have htm : t (m + n₀) ≤ (2⁻¹ : ℝ) ^ m * h := by
      have heq : t (m + n₀) = (2⁻¹ : ℝ) ^ m * t n₀ := by
        dsimp [t]; rw [Nat.add_assoc m n₀ 1, pow_add]
      rw [heq]; exact mul_le_mul_of_nonneg_left htn₀ (by positivity)
    have hbase : 1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq (m + n₀))‖ ^ 2 ≤
        4 * (2⁻¹ : ℝ) ^ m := by
      calc 1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq (m + n₀))‖ ^ 2
          ≤ (4 * h * t (m + n₀)) / h ^ 2 :=
            hmob.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh0)
              (pow_le_pow_left₀ hh0.le hden_h 2))
        _ = 4 * (t (m + n₀) / h) := by field_simp [hh0.ne']
        _ ≤ 4 * (2⁻¹ : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hh0).mpr htm) (by norm_num)
    exact (Real.rpow_le_rpow
      (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha
        (dyadicRadialSeq_mem_ball _))).le hbase hs.le).trans_eq
      (by rw [Real.mul_rpow (by norm_num) (by positivity), hinv_pow_s])
  have hhead : (∑ n ∈ Finset.range n₀, u n) ≤ ENNReal.ofReal (4 ^ s * (1 - q)⁻¹) := by
    rcases eq_or_ne n₀ 0 with hn0 | hnpos
    · rw [hn0, Finset.range_zero, Finset.sum_empty]; exact bot_le
    · have hn1_lt : n₀ - 1 < n₀ := Nat.sub_lt (Nat.pos_of_ne_zero hnpos) zero_lt_one
      have hgt_h : h < t (n₀ - 1) := not_le.mp (Nat.find_min hex_le hn1_lt)
      rw [← Finset.sum_range_reflect u n₀, ← hgeom_sum]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        (CompleteLattice.summable.sum_le_tsum (Finset.range n₀) fun _ _ ↦ bot_le)
      have hj_lt : j < n₀ := Finset.mem_range.mp hj
      set idx : ℕ := n₀ - 1 - j
      obtain ⟨hmob, _, hden_t⟩ := hmob_le idx
      have ht_rel : t (n₀ - 1) = (2⁻¹ : ℝ) ^ j * t idx := by
        dsimp [t, idx]
        rw [← pow_add, show j + (n₀ - 1 - j + 1) = n₀ - 1 + 1 by omega]
      have hbase : 1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq idx)‖ ^ 2 ≤
          4 * (2⁻¹ : ℝ) ^ j := by
        have hht : h ≤ (2⁻¹ : ℝ) ^ j * t idx := ht_rel ▸ hgt_h.le
        have hti : 0 < t idx := ht_pos idx
        calc 1 - ‖Complex.mobiusInvolution a (dyadicRadialSeq idx)‖ ^ 2
            ≤ (4 * h * t idx) / (t idx) ^ 2 :=
              hmob.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hti)
                (pow_le_pow_left₀ hti.le hden_t 2))
          _ = 4 * (h / t idx) := by field_simp [hti.ne']
          _ ≤ 4 * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left ((div_le_iff₀ hti).mpr hht) (by norm_num)
      refine ENNReal.ofReal_le_ofReal ?_
      exact (Real.rpow_le_rpow
        (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha
          (dyadicRadialSeq_mem_ball _))).le hbase hs.le).trans_eq
        (by rw [Real.mul_rpow (by norm_num) (by positivity), hinv_pow_s])
  calc (∑ n ∈ Finset.range n₀, u n) + ∑' m : ℕ, u (m + n₀)
      ≤ ENNReal.ofReal (4 ^ s * (1 - q)⁻¹) + ENNReal.ofReal (4 ^ s * (1 - q)⁻¹) :=
        add_le_add hhead htail
    _ = ENNReal.ofReal (2 * 4 ^ s * (1 - q)⁻¹) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- For **every** $s > 0$, the discrete measure $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ associated
with `dyadicRadialSeq` is an $s$-Carleson measure on $\mathbb{D}$. -/
theorem isSCarlesonMeasure_seqCarlesonMeasureSq_dyadicRadialSeq {s : ℝ} (hs : 0 < s) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s dyadicRadialSeq) :=
  (isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs _).mpr
    ((sCarlesonSup_seqCarlesonMeasureSq_dyadicRadialSeq_le hs).trans_lt ENNReal.ofReal_lt_top)

/-- For **every** $s > 0$, the radial discrete measure $\sum_n (1 - \|z_n\|)^s \delta_{z_n}$
associated with `dyadicRadialSeq` is an $s$-Carleson measure on $\mathbb{D}$. -/
theorem isSCarlesonMeasure_seqCarlesonMeasureRadial_dyadicRadialSeq {s : ℝ} (hs : 0 < s) :
    IsSCarlesonMeasure s (seqCarlesonMeasureRadial s dyadicRadialSeq) :=
  (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs.le dyadicRadialSeq_mem_ball).mp
    (isSCarlesonMeasure_seqCarlesonMeasureSq_dyadicRadialSeq hs)

/-- Unconditional concrete non-vacuity witness at $s = 1$: the dyadic radial sequence
$z_n = 1 - 2^{-(n+1)}$ admits an analytic potential $A \in N_{2, 1}$ and a bounded solution
$f \in F(2, 0, 1) \cap H^\infty(\mathbb{D})$ of $f'' + A f = 0$ whose exact simple zero sequence on
$\mathbb{D}$ is `dyadicRadialSeq`. -/
theorem exists_secondOrderODESolution_dyadicRadialSeq_qs_one :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧
      MemNSpace 2 1 A ∧
      IsSCarlesonMeasure 1 (nSpaceMeasure 2 1 A) ∧
      MemFSpace 2 1 f ∧
      MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧
      HasZeroSequenceOnDisk f dyadicRadialSeq :=
  exists_secondOrderODESolution_qs_one isSeparatedSeq_dyadicRadialSeq
    (isSCarlesonMeasure_seqCarlesonMeasureRadial_dyadicRadialSeq zero_lt_one)

end DyadicRadialWitness

end Papers.arxiv_2208_03706
