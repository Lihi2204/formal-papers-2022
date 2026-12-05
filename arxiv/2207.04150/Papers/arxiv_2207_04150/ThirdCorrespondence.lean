module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v1),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.GroupTheory.Amenable.SubgroupDensity
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2207_04150.FolnerMean
public import Papers.arxiv_2207_04150.RadonNikodym

import PaperLib.Combinatorics.BohrRank.CompactSumsets
import PaperLib.Dynamics.Ergodic.AbelianKronecker
import PaperLib.Dynamics.Ergodic.SpatialKroneckerFactor
import PaperLib.Topology.Algebra.Group.DenseGroupRotation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Urysohn
import Papers.arxiv_2207_04150.FurstenbergShift
import TauCeti.GroupTheory.Amenable.Average
import TauCeti.GroupTheory.Amenable.Finite
import TauCeti.GroupTheory.Amenable.WeakStar

/-!
# Third Correspondence Principle and Bohr Sets in `B + C + A_i`

Formalization of Sections 9 and 10 and Theorem 1.7 of Griesmer–Le–Lê, *Bohr sets in sumsets II:
countable abelian groups* (`arXiv:2207.04150v1`; `main.tex`).

## Main declarations
* `Papers.arxiv_2207_04150.lem_PWBohrSumsets`: Section 9, Lemma 9.2,
  full self-contained proof via the spatial Kronecker factor, weak-mixing orthogonality, and
  Radon–Nikodym densities on compact metrizable abelian groups.
* `lem_PrecConvolution`: Section 9, Lemma 9.4, translating finite embeddability of `{g | 0 < h
  (τ g)}` in `D`
  into a mean-convolution inequality `h' ∘ τ *_λ q ≤ 1_D *_λ q`.
* `Papers.arxiv_2207_04150.lem_D_A_counterexample`,
  `Papers.arxiv_2207_04150.lem_D_A_repaired`, `Papers.arxiv_2207_04150.lem_D_A_swapped`:
  Section 9, Lemma 9.5: explicit counterexample on `ℤ → ZMod 2` for `A = ℕ_{>0}`
  showing the need for the inversion-conjugated mean `lam.invConj`, together with the sharp
  repaired left-compact identity and the right-compact swapped identity.
* `Papers.arxiv_2207_04150.prop_B_add_C_sub_A`: Section 9, Proposition 9.6 (`\label{prop:B+C-A}`,
  Third Correspondence Principle), proved verbatim as stated by choosing `lam := lam₀.invConj`.
* `thm_B_add_C_add_Ai_compact`: Section 10, Proposition 10.1, quantitative compact
  triple-convolution Bohr theorem.
* `Papers.arxiv_2207_04150.thm_B_add_C_add_Ai_discrete_quant`,
  `thm_B_add_C_add_Ai_discrete`: Theorem 1.7, quantitative Bohr sets in `B + C + A_i` for finite
  covers of any
  countable discrete abelian group, together with a concrete witness on `ℤ`.

## Source correspondence
`main.tex` Theorem 1.7 (`\label{thm:B+C+A_i_discrete}`,
lines 471–473), Section 9 (`\label{sec:B+C+A_i_correspondence}`, lines 2234–2466), and Section 10
(`\label{sec:proof_B+C+A_i}`, lines 2481–2624).

## Formalization notes
Lemma 9.5 (`\label{lem:D-A}`, lines 2386–2419) asserts `(h ∘ τ) *_λ 1_A = (h * ρ_A^λ) ∘ τ` for an
arbitrary invariant mean `λ`, implicitly assuming `ρ_A^λ(-z) = ρ_{-A}^λ(z)` on line 2412. For a
non-symmetric invariant mean `λ`, the exact identity is `(h ∘ τ) *_λ 1_A = (h * ρ_A^{λ̃}) ∘ τ` where
`λ̃ = λ.invConj` (`lem_D_A_repaired`), while the uninverted density appears in the swapped
convolution `1_A *_λ (h ∘ τ) = (h * ρ_A^λ) ∘ τ` (`lem_D_A_swapped`). A concrete counterexample on
`ℤ → ZMod 2` with `A = {n : ℤ | 0 < n}` and `h ≡ 1` is given in `lem_D_A_counterexample`. Because
`λ̃` is again a left-invariant mean on abelian `G`, Proposition 9.6 (`prop_B_add_C_sub_A`) and
Theorem 1.7 (`thm_B_add_C_add_Ai_discrete`) hold exactly as stated.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open TopologicalAddGroup hiding setIndicatorUCB
open scoped BoundedContinuousFunction BigOperators ENNReal InnerProductSpace Pointwise symmDiff

universe u

/-! ### Auxiliary Helpers -/

private lemma setIndicatorUCB_eq_topologicalAddGroup {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (A : Set G) :
    setIndicatorUCB A = TopologicalAddGroup.setIndicatorUCB A :=
  UCB.ext fun _ ↦ by simp

private lemma indicator_one_mem_Icc {α : Type*} (S : Set α) (x : α) :
    S.indicator (1 : α → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by
  classical by_cases hx : x ∈ S <;> simp [Set.indicator, hx]

private lemma mul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

private lemma memLp_real_of_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : MemLp f 2 μ :=
  MemLp.of_bound hf_meas.aestronglyMeasurable 1 <| Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2

private lemma memLp_ofReal_of_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : MemLp (fun x ↦ (f x : ℂ)) 2 μ :=
  MemLp.of_bound (Complex.measurable_ofReal.comp hf_meas).aestronglyMeasurable 1 <|
    Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2

private lemma integral_factorCondExp_mul_real {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    {μ : Measure X} {ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : X → K}
    (hπ : MeasurePreserving π μ ν) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {h : K → ℝ} (hh : Integrable h ν) :
    ∫ z, factorCondExp π μ ν f z * h z ∂ν = ∫ x, f x * h (π x) ∂μ := by
  simpa [← Complex.ofReal_mul, integral_complex_ofReal] using
    congrArg Complex.re (integral_factorCondExp_mul hπ hf_meas hf_mem hh.ofReal)

private lemma haarRealConv_mem_Icc {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f g : K → ℝ} (hf_meas : Measurable f) (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hg_meas : Measurable g) (hg_Icc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (z : K) :
    haarRealConv f g z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨haarRealConv_nonneg (Eventually.of_forall fun x ↦ (hf_Icc x).1)
    (Eventually.of_forall fun x ↦ (hg_Icc x).1) z, ?_⟩
  rw [haarRealConv_def]
  have hint := (memLp_real_of_Icc
    (hf_meas.mul (hg_meas.comp (continuous_const.sub continuous_id).measurable))
    fun y ↦ mul_mem_Icc (hf_Icc y) (hg_Icc (z - y))).integrable one_le_two (μ := addHaarProb K)
  exact (integral_mono hint (integrable_const (1 : ℝ)) fun y ↦
    (mul_mem_Icc (hf_Icc y) (hg_Icc (z - y))).2).trans_eq (by simp)

private lemma mem_add_of_meanConv_indicator_ne_zero {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] {m : Mean (Multiplicative G)}
    {D A : Set G} {g : G}
    (hg : (UCB.meanConv m (TopologicalAddGroup.setIndicatorUCB D)
        (TopologicalAddGroup.setIndicatorUCB A) : Multiplicative G →ᵇ ℝ)
      (Multiplicative.ofAdd g) ≠ 0) : g ∈ D + A := by
  by_contra hnot; apply hg; rw [UCB.meanConv_apply]
  suffices TopologicalAddGroup.setIndicatorUCB D *
      UCB.leftTranslation (Multiplicative.ofAdd g)
        (UCB.invComp (TopologicalAddGroup.setIndicatorUCB A)) = 0 by rw [this, map_zero]
  refine UCB.ext fun x ↦ ?_
  have hinv : ((Multiplicative.ofAdd g)⁻¹ * x)⁻¹.toAdd = g - x.toAdd := by
    change -(-g + x.toAdd) = g - x.toAdd; abel
  simp only [MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply,
    TopologicalAddGroup.setIndicatorUCB_apply, UCB.leftTranslation_apply, UCB.invComp_apply,
    hinv, ZeroMemClass.coe_zero, FunLike.coe_zero, Pi.zero_apply]
  by_cases hxD : x.toAdd ∈ D
  · have hxA : g - x.toAdd ∉ A := fun hA ↦ hnot ⟨x.toAdd, hxD, g - x.toAdd, hA, by abel_nf⟩
    simp [Set.indicator_of_notMem hxA]
  · simp [Set.indicator_of_notMem hxD]

/-! ### Section 1: Lemma 9.2 -/

section PWBohrSumsets

private lemma integral_compl_mul_haarRealConv_eq_zero {G X K : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] [Countable G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂ : G, T (g₁ + g₂) = T g₁ ∘ T g₂)
    (hmp : ∀ g : G, MeasurePreserving (T g) μ μ) (hT_me : ∀ g : G, MeasurableEmbedding (T g))
    {τ : G →ₜ+ K} (hτ : DenseRange τ) {π : X → K} (hπ_mp : MeasurePreserving π μ (addHaarProb K))
    (hπ_equivar : ∀ g : G, ∀ᵐ x ∂μ, π (T g x) = π x + τ g)
    (hrange : LinearMap.range (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ π hπ_mp).toLinearMap
      = abelianKroneckerSubspace T hmp)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) {B : Set G} {OC U : Set X}
    (hOC_meas : MeasurableSet OC) (hU_meas : MeasurableSet U)
    (hBU : ∀ g ∈ B, ∀ x ∈ OC, T g x ∈ U) :
    ∫ x, Uᶜ.indicator (1 : X → ℝ) x *
      haarRealConv (setRnDensity τ ν B)
        (factorCondExp π μ (addHaarProb K) (OC.indicator 1)) (π x) ∂μ = 0 := by
  let indOC : X → ℝ := OC.indicator 1; let indUc : X → ℝ := Uᶜ.indicator 1
  have hindOC_meas : Measurable indOC := measurable_const.indicator hOC_meas
  have hindUc_meas : Measurable indUc := measurable_const.indicator hU_meas.compl
  let fB : K → ℝ := setRnDensity τ ν B
  let fC : K → ℝ := factorCondExp π μ (addHaarProb K) indOC
  let fUc : K → ℝ := factorCondExp π μ (addHaarProb K) indUc
  have hfB_meas := measurable_setRnDensity τ ν B; have hfB_Icc := setRnDensity_mem_Icc τ ν B
  have hfC_meas := measurable_factorCondExp π μ (addHaarProb K) indOC
  have hfC_Icc := factorCondExp_mem_Icc π μ (addHaarProb K) indOC
  have hfUc_meas := measurable_factorCondExp π μ (addHaarProb K) indUc
  have hfUc_Icc := factorCondExp_mem_Icc π μ (addHaarProb K) indUc
  let fC_neg : K → ℝ := fun v ↦ fC (-v)
  let H : C(K, ℝ) := ⟨haarRealConv fUc fC_neg,
    continuous_haarRealConv (memLp_real_of_Icc hfUc_meas hfUc_Icc)
      ((memLp_real_of_Icc hfC_meas hfC_Icc).comp_measurePreserving
        (Measure.measurePreserving_neg _))⟩
  have hH_eq (w : K) : H w = ∫ z, fUc (z + w) * fC z ∂(addHaarProb K) := by
    change haarRealConv fUc fC_neg w = _
    rw [haarRealConv_def, ← integral_addHaarProb_add_right w]
    refine integral_congr_ae <| Eventually.of_forall fun z ↦ ?_
    dsimp only [fC_neg]; rw [show -(w - (z + w)) = z by abel]
  let a₁ : G → ℝ := fun g ↦ ∫ x, fUc (π x) * indOC (T (-g) x) ∂μ
  let a₂ : G → ℝ := fun g ↦ ∫ x, (indUc x - fUc (π x)) * indOC (T (-g) x) ∂μ
  have hT_inv (g : G) (x : X) : T g (T (-g) x) = x := by
    have h := congrFun (hT_add g (-g)) x; rw [add_neg_cancel, hT_zero] at h; exact h.symm
  have hT_inv' (g : G) (x : X) : T (-g) (T g x) = x := by simpa [neg_neg] using hT_inv (-g) x
  have ha_sum (g : G) : B.indicator (1 : G → ℝ) g * (a₁ g + a₂ g) = 0 := by
    have hpt (x : X) : B.indicator (1 : G → ℝ) g * (indUc x * indOC (T (-g) x)) = 0 := by
      classical
      by_cases hg : g ∈ B
      · by_cases hx : x ∈ Uᶜ
        · have hnot : T (-g) x ∉ OC := fun hmem ↦ hx (hT_inv g x ▸ hBU g hg (T (-g) x) hmem)
          simp [indUc, indOC, hg, hx, hnot]
        · simp [indUc, hx]
      · simp [hg]
    have hOCg : Measurable (fun x : X ↦ indOC (T (-g) x)) := hindOC_meas.comp (hmp (-g)).measurable
    have hint1 : Integrable (fun x ↦ fUc (π x) * indOC (T (-g) x)) μ :=
      (memLp_real_of_Icc ((hfUc_meas.comp hπ_mp.measurable).mul hOCg) fun x ↦
        mul_mem_Icc (hfUc_Icc _) (indicator_one_mem_Icc OC _)).integrable one_le_two
    have hint_full : Integrable (fun x ↦ indUc x * indOC (T (-g) x)) μ :=
      (memLp_real_of_Icc (hindUc_meas.mul hOCg) fun x ↦
        mul_mem_Icc (indicator_one_mem_Icc Uᶜ x) (indicator_one_mem_Icc OC _)).integrable one_le_two
    have hint2 : Integrable (fun x ↦ (indUc x - fUc (π x)) * indOC (T (-g) x)) μ := by
      rw [show (fun x ↦ (indUc x - fUc (π x)) * indOC (T (-g) x)) =
          (fun x ↦ indUc x * indOC (T (-g) x)) - (fun x ↦ fUc (π x) * indOC (T (-g) x)) from
        funext fun _ ↦ sub_mul _ _ _]; exact hint_full.sub hint1
    rw [← integral_add hint1 hint2, ← integral_const_mul]
    exact integral_eq_zero_of_ae <| Eventually.of_forall fun x ↦ by
      simpa only [Pi.zero_apply, ← add_mul, add_sub_cancel] using hpt x
  have ha₁_eq (g : G) : a₁ g = H (τ g) := by
    have hcomp : a₁ g = ∫ x, fUc (π (T g x)) * indOC x ∂μ := by
      dsimp only [a₁]; rw [← (hmp g).integral_comp (hT_me g)]
      exact integral_congr_ae <| Eventually.of_forall fun x ↦ by dsimp only; rw [hT_inv' g x]
    have hae : (fun x ↦ fUc (π (T g x)) * indOC x) =ᵐ[μ] fun x ↦ indOC x * fUc (π x + τ g) :=
      (hπ_equivar g).mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]
    have hshift_int : Integrable (fun z ↦ fUc (z + τ g)) (addHaarProb K) :=
      (memLp_real_of_Icc (hfUc_meas.comp (continuous_id.add continuous_const).measurable)
        fun z ↦ hfUc_Icc (z + τ g)).integrable one_le_two
    rw [hcomp, integral_congr_ae hae,
      ← integral_factorCondExp_mul_real hπ_mp hindOC_meas (indicator_one_mem_Icc OC) hshift_int,
      hH_eq]
    exact integral_congr_ae <| Eventually.of_forall fun z ↦ mul_comm _ _
  have ha₂_uclim : HasAddUCLim (fun g : G ↦ |a₂ g|) 0 := by
    have huf_mem := memLp_ofReal_of_Icc (μ := μ) hindUc_meas (indicator_one_mem_Icc Uᶜ)
    have hvf_mem := memLp_ofReal_of_Icc (μ := μ) (hfUc_meas.comp hπ_mp.measurable)
      fun x ↦ hfUc_Icc (π x)
    have hwC_mem := memLp_ofReal_of_Icc (μ := μ) hindOC_meas (indicator_one_mem_Icc OC)
    let uf := huf_mem.toLp _; let vf := hvf_mem.toLp _; let wC := hwC_mem.toLp _
    have hv_orth : uf - vf ∈ (abelianKroneckerSubspace T hmp)ᗮ := by
      rw [← hrange]
      exact sub_factorCondExp_mem_orthogonal hπ_mp hindUc_meas (indicator_one_mem_Icc Uᶜ)
        huf_mem.coeFn_toLp hvf_mem.coeFn_toLp
    let negHom : G →+ G := { toFun := fun g ↦ -g, map_zero' := neg_zero, map_add' := neg_add }
    have _ : negHom.range.FiniteIndex := by
      rw [show negHom.range = ⊤ from by ext g; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨-g, neg_neg g⟩⟩]
      infer_instance
    have hsq := hasAddUCLim_norm_inner_sq_zero_of_mem_orthogonal hT_zero hT_add hmp
      (φ := negHom) hv_orth wC
    have hinner (g : G) : ‖⟪uf - vf, koopmanOp T hmp (negHom g) wC⟫_ℂ‖ = |a₂ g| := by
      have heq : ⟪uf - vf, koopmanOp T hmp (negHom g) wC⟫_ℂ = ((a₂ g : ℝ) : ℂ) := by
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans
          (integral_ofReal (f := fun x ↦ (indUc x - fUc (π x)) * indOC (T (-g) x)))
        filter_upwards [Lp.coeFn_sub uf vf, huf_mem.coeFn_toLp, hvf_mem.coeFn_toLp,
          coeFn_koopmanOp T hmp (negHom g) wC,
          (hmp (negHom g)).quasiMeasurePreserving.ae_eq_comp hwC_mem.coeFn_toLp]
          with x h1 h2 h3 h4 h5
        dsimp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3 h4 h5 ⊢
        have h3' : (vf : X → ℂ) x = (fUc (π x) : ℂ) := h3
        rw [h1, h2, h3', h4, h5, RCLike.inner_apply, ← RCLike.star_def, ← Complex.ofReal_sub,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]; rfl
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact hasAddUCLim_zero_of_sq (fun _ ↦ abs_nonneg _) (hsq.congr fun g ↦ by rw [hinner g])
  let u₁ : UCB (Multiplicative G) := UCB.compAddDenseHom τ H * TopologicalAddGroup.setIndicatorUCB B
  have hu₁_uclim :
      HasUCLim (fun g : G ↦ (u₁ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g)) 0 := by
    rw [hasUCLim_iff_hasAddUCLim]
    refine hasAddUCLim_zero_of_norm_le (fun g ↦ ?_) ha₂_uclim
    have hmul : (u₁ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
        B.indicator (1 : G → ℝ) g * a₁ g := by
      dsimp only [u₁]
      rw [MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply, UCB.compAddDenseHom_apply,
        TopologicalAddGroup.setIndicatorUCB_apply, toAdd_ofAdd, ha₁_eq, mul_comm]
    have hval : (u₁ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
        -(B.indicator (1 : G → ℝ) g * a₂ g) := by linarith [ha_sum g, hmul]
    rw [hval, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (indicator_one_mem_Icc B g).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (indicator_one_mem_Icc B g).2
  have hνu₁ : ν u₁ = 0 := by
    have h0 := isLeftInvariant_apply_eq_of_hasUCLim hν (u₁ : Multiplicative G →ᵇ ℝ) hu₁_uclim
    rwa [show (UCB.discreteAlgEquiv (Multiplicative G)).symm (u₁ : Multiplicative G →ᵇ ℝ) = u₁ from
      UCB.ext fun _ ↦ by rw [UCB.coe_discreteAlgEquiv_symm]] at h0
  have hH_fB : ∫ w, H w * fB w ∂(addHaarProb K) = 0 := by
    rw [integral_mul_setRnDensity hτ hν B H]; exact hνu₁
  have hprod_int : Integrable (Function.uncurry fun w u : K ↦ fUc u * fC (u - w) * fB w)
      ((addHaarProb K).prod (addHaarProb K)) := by
    have hmeas : Measurable (Function.uncurry fun w u : K ↦ fUc u * fC (u - w) * fB w) :=
      ((hfUc_meas.comp measurable_snd).mul
        (hfC_meas.comp (measurable_snd.sub measurable_fst))).mul (hfB_meas.comp measurable_fst)
    exact (memLp_real_of_Icc hmeas fun p ↦
      mul_mem_Icc (mul_mem_Icc (hfUc_Icc _) (hfC_Icc _)) (hfB_Icc _)).integrable one_le_two
  have hconv_int : Integrable (haarRealConv fB fC) (addHaarProb K) :=
    (memLp_haarRealConv (memLp_real_of_Icc hfB_meas hfB_Icc)
      (memLp_real_of_Icc hfC_meas hfC_Icc)).integrable one_le_two
  calc ∫ x, indUc x * haarRealConv fB fC (π x) ∂μ
      = ∫ u, fUc u * haarRealConv fB fC u ∂(addHaarProb K) :=
        (integral_factorCondExp_mul_real hπ_mp hindUc_meas
          (indicator_one_mem_Icc Uᶜ) hconv_int).symm
    _ = ∫ u, ∫ w, fUc u * fC (u - w) * fB w ∂(addHaarProb K) ∂(addHaarProb K) := by
        refine integral_congr_ae <| Eventually.of_forall fun u ↦ ?_
        dsimp only; rw [haarRealConv_def, ← integral_const_mul]
        exact integral_congr_ae <| Eventually.of_forall fun w ↦ by ring
    _ = ∫ w, ∫ u, fUc u * fC (u - w) * fB w ∂(addHaarProb K) ∂(addHaarProb K) :=
        (integral_integral_swap hprod_int).symm
    _ = ∫ w, H w * fB w ∂(addHaarProb K) := by
        refine integral_congr_ae <| Eventually.of_forall fun w ↦ ?_
        dsimp only; rw [hH_eq w, ← integral_mul_const, ← integral_addHaarProb_add_right w]
        exact integral_congr_ae <| Eventually.of_forall fun z ↦ by
          dsimp only; rw [add_sub_cancel_right]
    _ = 0 := hH_fB

/-- **Lemma 9.2** (`\label{lem:PWBohrSumsets}`, `main.tex:2283–2322`): for any countable discrete
abelian group `G` and subsets `B, C ⊆ G`, there exist a compact metrizable Hausdorff Borel abelian
group `K`, a continuous homomorphism `τ : G →ₜ+ K` with dense image, and measurable functions
`hB, hC : K → [0, 1]` such that `∫ hB = d*(B)`, `∫ hC = d*(C)`, and
`{g ∈ G | 0 < (hB * hC) (τ g)} ≺ B + C`. -/
theorem lem_PWBohrSumsets {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [Countable G] (B C : Set G) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : MetrizableSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K)
      (τ : G →ₜ+ K) (hB hC : K → ℝ),
      DenseRange τ ∧
      Measurable hB ∧ (∀ z : K, hB z ∈ Set.Icc (0 : ℝ) 1) ∧
      Measurable hC ∧ (∀ z : K, hC z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ z, hB z ∂(addHaarProb K) = upperBanachDensity B ∧
      ∫ z, hC z ∂(addHaarProb K) = upperBanachDensity C ∧
      IsFinitelyEmbeddable {g : G | 0 < haarRealConv hB hC (τ g)} (B + C) := by
  let X := ↥(orbitClosureSet C)
  obtain ⟨μ, hprob, -, hmp, herg, hzero, -⟩ := exists_ergodic_shift_measure C
  have _ : IsProbabilityMeasure μ := hprob
  have _ : SeparableSpace (Lp ℂ 2 μ) := separableSpace_lp_orbitClosureSet C μ
  let T : G → X → X := fun g ↦ shiftHomeo C g; let Λ := spatialEigenvalueSubgroup T hmp herg
  obtain ⟨π, hπ_mp, hΛ_count, hπ_meas, hπ_equivar, hrange_eq⟩ :=
    exists_spatialKroneckerFactor hmp herg
  have _ : Countable Λ := hΛ_count; let K : Type u := DiscreteDual Λ
  have _ : MetrizableSpace K := TopologicalSpace.metrizableSpace_of_t3_secondCountable K
  let τ : G →ₜ+ K := evalToDual Λ; have hτ : DenseRange τ := denseRange_evalToDual Λ
  let OC : Set X := zeroCylSub C; have hOC_meas : MeasurableSet OC := measurableSet_zeroCylSub C
  let fC : K → ℝ := factorCondExp π μ (addHaarProb K) (OC.indicator 1)
  have hfC_meas := measurable_factorCondExp π μ (addHaarProb K) (OC.indicator 1)
  have hfC_Icc := factorCondExp_mem_Icc π μ (addHaarProb K) (OC.indicator 1)
  have hfC_int : ∫ z, fC z ∂(addHaarProb K) = upperBanachDensity C :=
    (integral_factorCondExp hπ_mp (measurable_const.indicator hOC_meas)
      (indicator_one_mem_Icc OC)).trans <| by
        change ∫ x, OC.indicator (1 : X → ℝ) x ∂μ = upperBanachDensity C
        rw [integral_indicator_one hOC_meas, hzero]
  obtain ⟨ν, hν, hνB⟩ := exists_invariantMean_apply_eq_upperBanachDensity B
  let fB : K → ℝ := setRnDensity τ ν B
  have hfB_meas := measurable_setRnDensity τ ν B; have hfB_Icc := setRnDensity_mem_Icc τ ν B
  have hfB_int : ∫ z, fB z ∂(addHaarProb K) = upperBanachDensity B := by
    rw [integral_setRnDensity hτ hν B, ← setIndicatorUCB_eq_topologicalAddGroup B, hνB]
  let U : Set X := ⋃ b ∈ B, shiftHomeo C b '' OC
  have hU_meas : MeasurableSet U :=
    (isOpen_biUnion fun b _ ↦
      (shiftHomeo C b).isOpenMap _ (isClopen_zeroCylSub C).isOpen).measurableSet
  have hfubini : ∫ x, Uᶜ.indicator (1 : X → ℝ) x * haarRealConv fB fC (π x) ∂μ = 0 :=
    integral_compl_mul_haarRealConv_eq_zero (funext fun x ↦ by simp)
      (fun g₁ g₂ ↦ funext fun x ↦ shiftHomeo_add C g₁ g₂ x) hmp
      (fun g ↦ (shiftHomeo C g).measurableEmbedding) hτ hπ_mp hπ_equivar
      (hrange_eq.trans (by rw [abelianKroneckerSubspace_def]; simp only [koopmanOp_def]; rfl))
      hν hOC_meas hU_meas (fun g hg x hx ↦ Set.mem_iUnion₂.mpr ⟨g, hg, x, hx, rfl⟩)
  have hconv_Icc := haarRealConv_mem_Icc hfB_meas hfB_Icc hfC_meas hfC_Icc
  have hconv_cont := continuous_haarRealConv (memLp_real_of_Icc hfB_meas hfB_Icc)
    (memLp_real_of_Icc hfC_meas hfC_Icc)
  have hae_U : ∀ᵐ x ∂μ, 0 < haarRealConv fB fC (π x) → x ∈ U := by
    have hint_prod := (memLp_real_of_Icc ((measurable_const.indicator hU_meas.compl).mul
      (hconv_cont.measurable.comp hπ_meas)) fun x ↦
        mul_mem_Icc (indicator_one_mem_Icc Uᶜ x) (hconv_Icc (π x))).integrable one_le_two (μ := μ)
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦
      mul_nonneg (indicator_one_mem_Icc Uᶜ x).1 (hconv_Icc (π x)).1) hint_prod).mp hfubini
    filter_upwards [hae_zero] with x hx hpos
    by_contra hxU; have hxUc : x ∈ Uᶜ := hxU
    change Uᶜ.indicator (1 : X → ℝ) x * haarRealConv fB fC (π x) = 0 at hx
    rw [Set.indicator_of_mem hxUc, Pi.one_apply, one_mul] at hx; linarith
  obtain ⟨x₀, hx₀⟩ := (ae_all_iff.mpr fun g : G ↦
    (hπ_equivar g).and ((hmp g).quasiMeasurePreserving.ae hae_U)).exists
  let hB : K → ℝ := fun z ↦ fB (z + π x₀)
  have hconv_shift (g : G) : haarRealConv hB fC (τ g) = haarRealConv fB fC (π x₀ + τ g) := by
    rw [haarRealConv_def, haarRealConv_def,
      ← integral_addHaarProb_add_right (π x₀) (fun u ↦ fB u * fC (π x₀ + τ g - u))]
    refine integral_congr_ae <| Eventually.of_forall fun y ↦ ?_
    dsimp only [hB]; rw [show π x₀ + τ g - (y + π x₀) = τ g - y by abel]
  have hsub : {g : G | 0 < haarRealConv hB fC (τ g)} ⊆ {g : G | T g x₀ ∈ U} := fun g hg ↦ by
    rcases hx₀ g with ⟨hπg, hUg⟩; change 0 < haarRealConv hB fC (τ g) at hg
    rw [hconv_shift g, ← hπg] at hg; exact hUg hg
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, τ, hB, fC, hτ,
    hfB_meas.comp (continuous_id.add continuous_const).measurable, fun z ↦ hfB_Icc (z + π x₀),
    hfC_meas, hfC_Icc, by simpa [hB] using (integral_addHaarProb_add_right (π x₀) fB).trans hfB_int,
    hfC_int,
    (IsFinitelyEmbeddable.of_subset hsub).trans (isFinitelyEmbeddable_shiftHomeo_iUnion_add B C x₀)⟩

end PWBohrSumsets

/-! ### Section 2: Lemma 9.4 -/

section PrecConvolution

/-- **Lemma 9.4** (`\label{lem:PrecConvolution}`, `main.tex:2346–2382`): for a continuous
`h : K → [0, 1]` on a compact metrizable abelian group `K`, a continuous homomorphism `τ : G →ₜ+ K`,
and `D ⊆ G` with `{g ∈ G | 0 < h (τ g)} ≺ D`, there exist a translate `h'(z) = h (z - k₀)` and a
left-invariant mean `lam` on `G` such that `(h' ∘ τ) *_lam q ≤ 1_D *_lam q` for every
`q : G → [0, 1]`. -/
theorem lem_PrecConvolution {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MetrizableSpace K]
    (τ : G →ₜ+ K) (h : C(K, ℝ)) (hh : ∀ z : K, h z ∈ Set.Icc (0 : ℝ) 1) {D : Set G}
    (hAD : IsFinitelyEmbeddable {g : G | 0 < h (τ g)} D) :
    ∃ (k₀ : K) (lam : Mean (Multiplicative G)),
      lam.IsLeftInvariant ∧
      let h' : C(K, ℝ) :=
        ⟨fun z ↦ h (z - k₀), h.continuous.comp (continuous_id.sub continuous_const)⟩
      ∀ (q : G → ℝ) (hq : ∀ g : G, q g ∈ Set.Icc (0 : ℝ) 1) (t : G),
        (UCB.meanConv lam (UCB.compAddDenseHom τ h') (UCB.ofAddUnit q hq) :
            Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd t) ≤
          (UCB.meanConv lam (TopologicalAddGroup.setIndicatorUCB D) (UCB.ofAddUnit q hq) :
            Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd t) := by
  classical
  obtain ⟨F, hF⟩ := exists_isFolnerSeq G; let Ah : Set G := {g : G | 0 < h (τ g)}
  have hex (N : ℕ) : ∃ t : G, ∀ g ∈ F N, g ∈ Ah → t + g ∈ D := by
    obtain ⟨t, ht⟩ := (isFinitelyEmbeddable_iff_subset_finite Ah D).mp hAD
      ((F N : Set G) ∩ Ah) ((F N).finite_toSet.inter_of_left Ah) Set.inter_subset_right
    exact ⟨t, fun g hgF hgA ↦ by simpa [add_comm] using ht ⟨g, ⟨hgF, hgA⟩, t, rfl, rfl⟩⟩
  choose t ht using hex
  obtain ⟨k₀, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun N ↦ Set.mem_univ (τ (t N)))
  let F' : ℕ → Finset G := fun N ↦ translateFinset (t (φ N)) (F (φ N))
  have hF' : IsFolnerSeq F' := (hF.subseq hφ_mono.tendsto_atTop).translate (t ∘ φ)
  let ofG : G ↪ Multiplicative G := ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
  let Fm : ℕ → Finset (Multiplicative G) := fun N ↦ (F' N).map ofG
  have hmem (s : Finset G) (y : Multiplicative G) : y ∈ s.map ofG ↔ y.toAdd ∈ s :=
    ⟨fun hy ↦ let ⟨_, hz, hzy⟩ := Finset.mem_map.mp hy; hzy ▸ hz,
      fun hy ↦ Finset.mem_map.mpr ⟨y.toAdd, hy, rfl⟩⟩
  let ms : ℕ → Mean (Multiplicative G) := fun N ↦ Mean.average (Fm N) (hF'.nonempty N).map
  have happrox (g : Multiplicative G) (f : UCB (Multiplicative G)) :
      Tendsto (fun N ↦ ms N (UCB.leftTranslation g f) - ms N f) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ by simpa only [Real.norm_eq_abs, mul_div_assoc] using
      Mean.abs_average_leftTranslation_sub_le (F := Fm N) (hF'.nonempty N).map g f) ?_
    have hcard (N : ℕ) : (((g⁻¹ • Fm N) ∆ Fm N).card : ℝ) / ((Fm N).card : ℝ) =
        (((translateFinset (-g.toAdd) (F' N)) ∆ F' N).card : ℝ) / ((F' N).card : ℝ) := by
      have hsmul (y : Multiplicative G) : y ∈ g⁻¹ • Fm N ↔ -(-g.toAdd) + y.toAdd ∈ F' N := by
        rw [Finset.mem_smul_finset]
        exact ⟨by rintro ⟨_, hz, rfl⟩; simpa [toAdd_mul, toAdd_inv, Fm, hmem] using hz,
          fun hy ↦ ⟨g * y, by simpa [toAdd_mul, Fm, hmem] using hy, inv_mul_cancel_left g y⟩⟩
      have hmap : (g⁻¹ • Fm N) ∆ Fm N = (translateFinset (-g.toAdd) (F' N) ∆ F' N).map ofG := by
        ext y; simp only [Finset.mem_symmDiff, hmem, mem_translateFinset, hsmul, Fm]
      rw [hmap, Finset.card_map, Finset.card_map]
    simp_rw [hcard]; simpa only [mul_zero] using
      (((isFolnerSeq_iff_card_map_symmDiff F').mp hF').2 (-g.toAdd)).const_mul ‖f‖
  obtain ⟨lam, hcl, hlam_inv⟩ := Mean.exists_mapClusterPt_isLeftInvariant happrox
  let h' : C(K, ℝ) := ⟨fun z ↦ h (z - k₀), h.continuous.comp (continuous_id.sub continuous_const)⟩
  refine ⟨k₀, lam, hlam_inv, fun q hq s ↦ ?_⟩
  let rq := UCB.leftTranslation (Multiplicative.ofAdd s) (UCB.invComp (UCB.ofAddUnit q hq))
  let diff := UCB.compAddDenseHom τ h' * rq - TopologicalAddGroup.setIndicatorUCB D * rq
  suffices hle : lam diff ≤ 0 by
    rw [UCB.meanConv_apply, UCB.meanConv_apply]
    have hsub := map_sub lam (UCB.compAddDenseHom τ h' * rq)
      (TopologicalAddGroup.setIndicatorUCB D * rq)
    change lam (UCB.compAddDenseHom τ h' * rq -
      TopologicalAddGroup.setIndicatorUCB D * rq) ≤ 0 at hle; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hW_open : IsOpen {p : K × K | |h (p.1 - p.2) - h (p.1 - k₀)| < ε} :=
    isOpen_lt (continuous_abs.comp
      ((h.continuous.comp (continuous_fst.sub continuous_snd)).sub
        (h.continuous.comp (continuous_fst.sub continuous_const)))) continuous_const
  obtain ⟨_, V, -, hV_open, hU_sub, hk₀_V, hUV_W⟩ :=
    generalized_tube_lemma (s := Set.univ) (t := {k₀}) isCompact_univ isCompact_singleton hW_open
      (fun ⟨z, w⟩ ⟨_, hw⟩ ↦ by
        have hwk : w = k₀ := hw
        change |h (z - w) - h (z - k₀)| < ε
        rw [hwk, sub_self, abs_zero]; exact hε)
  have hev_unif : ∀ᶠ N in atTop, ∀ z : K, |h (z - τ (t (φ N))) - h' z| < ε :=
    (hφ_lim.eventually (hV_open.mem_nhds (hk₀_V rfl))).mono fun N hNV z ↦
      hUV_W (Set.mk_mem_prod (hU_sub (Set.mem_univ z)) hNV)
  have hev_ms : ∀ᶠ N in atTop, ms N diff ≤ ε := hev_unif.mono fun N hN ↦ by
    dsimp only [ms, Fm, ofG]
    rw [Mean.average_apply_eq_sum_div_card, Finset.sum_map, Finset.card_map,
      div_le_iff₀ (hF'.cast_card_pos N)]
    calc ∑ x ∈ F' N, (diff : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd x)
        ≤ ∑ _x ∈ F' N, ε := Finset.sum_le_sum fun x hx ↦ ?_
      _ = ε * ((F' N).card : ℝ) := by simp [mul_comm]
    have hgF : -t (φ N) + x ∈ F (φ N) := mem_translateFinset.mp hx
    have htau : τ x - τ (t (φ N)) = τ (-t (φ N) + x) := by rw [map_add, map_neg]; abel
    have hp_le : h (τ x - τ (t (φ N))) ≤ D.indicator (1 : G → ℝ) x := by
      rw [htau]
      by_cases hgA : -t (φ N) + x ∈ Ah
      · have hxD : x ∈ D := by
          simpa [add_neg_cancel_left] using ht (φ N) (-t (φ N) + x) hgF hgA
        rw [Set.indicator_of_mem hxD, Pi.one_apply]; exact (hh _).2
      · rw [le_antisymm (not_lt.mp hgA) (hh _).1]; exact (indicator_one_mem_Icc D x).1
    have hdiff_le : h' (τ x) - D.indicator (1 : G → ℝ) x ≤ ε := by
      linarith [(abs_lt.mp (hN (τ x))).1, (abs_lt.mp (hN (τ x))).2, hp_le]
    have hq_val : (rq : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd x) = q (s - x) := by
      simp [rq, sub_eq_neg_add]
    have hdiff_eval : (diff : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd x) =
        (h' (τ x) - D.indicator (1 : G → ℝ) x) * q (s - x) := by
      simp only [diff, Subalgebra.coe_sub, Subalgebra.coe_mul, FunLike.coe_sub, FunLike.coe_mul,
        Pi.sub_apply, Pi.mul_apply, UCB.compAddDenseHom_apply,
        TopologicalAddGroup.setIndicatorUCB_apply, toAdd_ofAdd, hq_val]
      ring
    rw [hdiff_eval]
    exact (mul_le_mul_of_nonneg_right hdiff_le (hq (s - x)).1).trans
      (mul_le_of_le_one_right hε.le (hq (s - x)).2)
  have hcl_val : MapClusterPt (lam diff) atTop (fun N ↦ ms N diff) :=
    MapClusterPt.continuousAt_comp (continuous_eval_const diff).continuousAt hcl
  by_contra hlt
  obtain ⟨N, hgt, hle⟩ := ((mapClusterPt_iff_frequently.mp hcl_val _
    (Ioi_mem_nhds (not_le.mp hlt))).and_eventually hev_ms).exists
  exact not_lt_of_ge hle hgt

end PrecConvolution

/-! ### Section 3: Lemma 9.5, Counterexample & Repairs -/

section LemmaDA

/-- **Formalization note 4 counterexample for Lemma 9.5 (`\label{lem:D-A}`,
`main.tex:2386–2419`)**: on `G = ℤ`, `K = ZMod 2`, `τ(n) = n`, `h ≡ 1`, and
`A = {n : ℤ | 0 < n}`, there exists a left-invariant mean `lam` on `ℤ` such that
`((h ∘ τ) *_lam 1_A)(0) = 0 ≠ 1 = (h * ρ_A^lam)(τ 0)`, refuting the uninverted density identity
when `lam ≠ lam.invConj`. -/
theorem lem_D_A_counterexample :
    let τ : ℤ →ₜ+ ZMod 2 := ⟨Int.castAddHom (ZMod 2), continuous_of_discreteTopology⟩
    let A : Set ℤ := {n : ℤ | 0 < n}
    ∃ lam : Mean (Multiplicative ℤ),
      DenseRange τ ∧ lam.IsLeftInvariant ∧
        (UCB.meanConv lam (UCB.compAddDenseHom τ 1) (TopologicalAddGroup.setIndicatorUCB A) :
            Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd 0) = 0 ∧
        haarRealConv (1 : ZMod 2 → ℝ) (setRnDensity τ lam A) (τ 0) = 1 ∧
        (UCB.meanConv lam (UCB.compAddDenseHom τ 1) (TopologicalAddGroup.setIndicatorUCB A) :
            Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd 0) ≠
          haarRealConv (1 : ZMod 2 → ℝ) (setRnDensity τ lam A) (τ 0) := by
  intro τ A
  have hτ : DenseRange τ := (ZMod.intCast_surjective (n := 2)).denseRange
  have hF_pos : IsFolnerSeq (fun N : ℕ ↦ Finset.Ico (1 : ℤ) ((N : ℤ) + 2)) := by
    refine isFolnerSeq_int_Ico (fun _ ↦ by omega) ?_
    rw [show (fun N : ℕ ↦ ((N : ℤ) + 2) - 1) = fun N : ℕ ↦ (N : ℤ) + 1 from funext fun _ ↦ by ring]
    exact tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_natCast_atTop_atTop
  have hdA : upperBanachDensity A = 1 := by
    refine le_antisymm (upperBanachDensity_le_one A) ?_
    have hdens : folnerDensity (fun N : ℕ ↦ Finset.Ico (1 : ℤ) ((N : ℤ) + 2)) A = fun _ ↦ 1 :=
      funext fun N ↦ by
        rw [folnerDensity_def]
        have hsum : ∑ x ∈ Finset.Ico (1 : ℤ) ((N : ℤ) + 2), A.indicator (1 : ℤ → ℝ) x =
            ((Finset.Ico (1 : ℤ) ((N : ℤ) + 2)).card : ℝ) :=
          (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
            have hxA : x ∈ A := by have := (Finset.mem_Ico.mp hx).1; change 0 < x; omega
            simp [hxA]).trans (by simp)
        rw [hsum, div_self (hF_pos.cast_card_pos N).ne']
    have hup : folnerUpperDensity (fun N : ℕ ↦ Finset.Ico (1 : ℤ) ((N : ℤ) + 2)) A = 1 := by
      rw [folnerUpperDensity_def, hdens]; exact tendsto_const_nhds.limsup_eq
    exact hup ▸ folnerUpperDensity_le_upperBanachDensity hF_pos A
  obtain ⟨lam, hlam, hlamA⟩ := exists_invariantMean_apply_eq_upperBanachDensity A
  rw [setIndicatorUCB_eq_topologicalAddGroup A, hdA] at hlamA
  have hlam_inv_A : lam.invConj (TopologicalAddGroup.setIndicatorUCB A) = 0 := by
    have h0 : 0 ≤ lam.invConj (TopologicalAddGroup.setIndicatorUCB A) :=
      lam.invConj.map_nonneg fun x ↦ by
        change (0 : ℝ) ≤ (TopologicalAddGroup.setIndicatorUCB A : Multiplicative ℤ →ᵇ ℝ) x
        rw [TopologicalAddGroup.setIndicatorUCB_apply]; exact (indicator_one_mem_Icc A _).1
    have hle : lam (TopologicalAddGroup.setIndicatorUCB A +
        UCB.invComp (TopologicalAddGroup.setIndicatorUCB A)) ≤ 1 :=
      lam.apply_le_of_forall_le fun x ↦ by
        change (TopologicalAddGroup.setIndicatorUCB A : Multiplicative ℤ →ᵇ ℝ) x +
            (UCB.invComp (TopologicalAddGroup.setIndicatorUCB A) : Multiplicative ℤ →ᵇ ℝ) x ≤ 1
        rw [TopologicalAddGroup.setIndicatorUCB_apply, UCB.invComp_apply,
          TopologicalAddGroup.setIndicatorUCB_apply, toAdd_inv]
        by_cases hx : x.toAdd ∈ A
        · have hx' : -x.toAdd ∉ A := fun h ↦ by
            have h1 : 0 < x.toAdd := hx; have h2 : 0 < -x.toAdd := h; omega
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', Pi.one_apply, add_zero]
        · rw [Set.indicator_of_notMem hx, zero_add]; exact (indicator_one_mem_Icc A _).2
    rw [map_add, hlamA, ← Mean.invConj_apply] at hle
    linarith
  have hconv_val (ν : Mean (Multiplicative ℤ)) (hν : ν.IsLeftInvariant) :
      haarRealConv (1 : ZMod 2 → ℝ) (setRnDensity τ ν A) (τ 0) =
        ν (TopologicalAddGroup.setIndicatorUCB A) := by
    rw [haarRealConv_def, ← integral_addHaarProb_sub_left (τ 0)]
    simpa [Pi.one_apply] using integral_setRnDensity hτ hν A
  have hL : (UCB.meanConv lam (UCB.compAddDenseHom τ 1) (TopologicalAddGroup.setIndicatorUCB A) :
      Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd 0) = 0 := by
    rw [meanConv_compAddDenseHom_indicator_eq hτ hlam 1 A 0]
    change haarRealConv (1 : ZMod 2 → ℝ) (setRnDensity τ lam.invConj A) (τ 0) = 0
    rw [hconv_val lam.invConj hlam.invConj, hlam_inv_A]
  have hR : haarRealConv (1 : ZMod 2 → ℝ) (setRnDensity τ lam A) (τ 0) = 1 :=
    (hconv_val lam hlam).trans hlamA
  exact ⟨lam, hτ, hlam, hL, hR, by rw [hL, hR]; norm_num⟩

/-- **Repaired Lemma 9.5 (`\label{lem:D-A}`, left-compact operand)**: for dense-range `τ : G →ₜ+ K`,
left-invariant mean `lam`, continuous `h : C(K, ℝ)`, and `A ⊆ G`,
`((h ∘ τ) *_lam 1_A)(g) = (h * ρ_A^{lam.invConj})(τ g)`. -/
theorem lem_D_A_repaired {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {lam : Mean (Multiplicative G)} (hlam : lam.IsLeftInvariant) (h : C(K, ℝ)) (A : Set G)
    (g : G) :
    (UCB.meanConv lam (UCB.compAddDenseHom τ h) (TopologicalAddGroup.setIndicatorUCB A) :
        Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      haarRealConv h (setRnDensity τ lam.invConj A) (τ g) :=
  meanConv_compAddDenseHom_indicator_eq hτ hlam h A g

/-- **Repaired Lemma 9.5 (`\label{lem:D-A}`, right-compact swapped operand)**: for dense-range
`τ : G →ₜ+ K`, left-invariant mean `lam`, continuous `h : C(K, ℝ)`, and `A ⊆ G`,
`(1_A *_lam (h ∘ τ))(g) = (h * ρ_A^lam)(τ g)`. -/
theorem lem_D_A_swapped {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {lam : Mean (Multiplicative G)} (hlam : lam.IsLeftInvariant) (h : C(K, ℝ)) (A : Set G)
    (g : G) :
    (UCB.meanConv lam (TopologicalAddGroup.setIndicatorUCB A) (UCB.compAddDenseHom τ h) :
        Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      haarRealConv h (setRnDensity τ lam A) (τ g) :=
  meanConv_indicator_compAddDenseHom_eq hτ hlam h A g

end LemmaDA

/-! ### Section 4: Proposition 9.6 (`\label{prop:B+C-A}`, Third Correspondence Principle) -/

section ThirdCorrespondencePrinciple

/-- **Proposition 9.6** (`\label{prop:B+C-A}`, Third Correspondence Principle,
`main.tex:2428–2466`): for any countable discrete abelian group `G` and `B, C ⊆ G`, there exist a
compact metrizable Hausdorff Borel abelian group `K`, a continuous homomorphism `τ : G →ₜ+ K` with
dense image, measurable `hB, hC : K → [0, 1]`, and a left-invariant mean `lam` on `G` such that
`∫ hB = d*(B)`, `∫ hC = d*(C)`, and for EVERY `A ⊆ G`,
`{g ∈ G | 0 < (hB * hC * ρ_A^lam) (τ g)} ⊆ B + C + A`. -/
theorem prop_B_add_C_sub_A {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [Countable G] (B C : Set G) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : MetrizableSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K)
      (τ : G →ₜ+ K) (hB hC : K → ℝ) (lam : Mean (Multiplicative G)),
      DenseRange τ ∧
      Measurable hB ∧ (∀ z : K, hB z ∈ Set.Icc (0 : ℝ) 1) ∧
      Measurable hC ∧ (∀ z : K, hC z ∈ Set.Icc (0 : ℝ) 1) ∧
      lam.IsLeftInvariant ∧
      ∫ z, hB z ∂(addHaarProb K) = upperBanachDensity B ∧
      ∫ z, hC z ∂(addHaarProb K) = upperBanachDensity C ∧
      ∀ (A : Set G) (g : G),
        0 < haarRealConv (haarRealConv hB hC) (setRnDensity τ lam A) (τ g) → g ∈ B + C + A := by
  obtain ⟨K, _, _, _, _, _, _, _, _, τ, hB₀, hC, hτ, hhB₀_meas, hhB₀_Icc, hhC_meas, hhC_Icc,
    hhB₀_int, hhC_int, hEmb⟩ := lem_PWBohrSumsets B C
  let h : C(K, ℝ) := ⟨haarRealConv hB₀ hC,
    continuous_haarRealConv (memLp_real_of_Icc hhB₀_meas hhB₀_Icc)
      (memLp_real_of_Icc hhC_meas hhC_Icc)⟩
  obtain ⟨k₀, lam₀, hlam₀, hconv_le⟩ :=
    lem_PrecConvolution τ h (haarRealConv_mem_Icc hhB₀_meas hhB₀_Icc hhC_meas hhC_Icc) hEmb
  let hB : K → ℝ := fun z ↦ hB₀ (z - k₀)
  have hhB_meas : Measurable hB := hhB₀_meas.comp (continuous_id.sub continuous_const).measurable
  have hhB_Icc : ∀ z : K, hB z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ hhB₀_Icc (z - k₀)
  have hhB_int : ∫ z, hB z ∂(addHaarProb K) = upperBanachDensity B :=
    (show ∫ z, hB₀ (z - k₀) ∂(addHaarProb K) = ∫ z, hB₀ z ∂(addHaarProb K) by
      simp [sub_eq_add_neg]).trans hhB₀_int
  let h' : C(K, ℝ) :=
    ⟨fun z ↦ h (z - k₀), h.continuous.comp (continuous_id.sub continuous_const)⟩
  have hh'_eq : (h' : K → ℝ) = haarRealConv hB hC := funext fun z ↦ by
    change haarRealConv hB₀ hC (z - k₀) = haarRealConv hB hC z
    rw [haarRealConv_def, haarRealConv_def,
      ← integral_addHaarProb_add_right (-k₀) (fun u ↦ hB₀ u * hC ((z - k₀) - u))]
    refine integral_congr_ae <| Eventually.of_forall fun y ↦ ?_
    dsimp only [hB]
    rw [show y + -k₀ = y - k₀ by abel, show z - k₀ - (y - k₀) = z - y by abel]
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, τ, hB, hC, lam₀.invConj, hτ, hhB_meas, hhB_Icc,
    hhC_meas, hhC_Icc, hlam₀.invConj, hhB_int, hhC_int, fun A g hpos ↦ ?_⟩
  rw [← hh'_eq, ← lem_D_A_repaired hτ hlam₀ h' A g] at hpos
  have hle := hconv_le (A.indicator 1) (indicator_one_mem_Icc A) g
  rw [← TopologicalAddGroup.setIndicatorUCB_def A] at hle
  exact mem_add_of_meanConv_indicator_ne_zero (ne_of_gt (hpos.trans_le hle))

end ThirdCorrespondencePrinciple

/-! ### Section 5: Proposition 10.1 and Theorem 1.7 -/

section BohrTripleSumsets

/-- **Proposition 10.1** (`\label{thm:B+C+A_i_compact}`, `main.tex:2557–2579`): for any
`δ₁, δ₂ > 0`, `r > 0`, compact abelian group `K`, measurable `f, g : K → [0, 1]` with integrals
`≥ δ₁, δ₂`, and measurable `h : Fin r → K → [0, 1]` summing to `1` a.e., there exists `i : Fin r`
such that `Function.support (f * g * h i)` contains a
Bohr-`(⌊16 * r ^ 2 / (δ₁ * δ₂) ^ 2⌋₊, δ₁ * δ₂ / (2 * r))` set. -/
theorem thm_B_add_C_add_Ai_compact {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {r : ℕ} (hr : 0 < r) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {f g : K → ℝ} (hf_meas : Measurable f) (hf_Icc : ∀ x : K, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_mean : δ₁ ≤ ∫ x, f x ∂(addHaarProb K))
    (hg_meas : Measurable g) (hg_Icc : ∀ x : K, g x ∈ Set.Icc (0 : ℝ) 1)
    (hg_mean : δ₂ ≤ ∫ x, g x ∂(addHaarProb K))
    {h : Fin r → K → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_Icc : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1)
    (hh_sum : ∀ᵐ x ∂(addHaarProb K), (∑ i, h i x) = 1) :
    ∃ i : Fin r, ContainsBohrSetOfRank
      ⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊ (δ₁ * δ₂ / (2 * (r : ℝ)))
      (Function.support (haarRealConv (haarRealConv f g) (h i))) :=
  exists_containsBohrSetOfRank_haarRealConv_threefold_of_sum_eq_one hr hδ₁ hδ₂
    hf_meas.aestronglyMeasurable (Eventually.of_forall hf_Icc) hf_mean
    hg_meas.aestronglyMeasurable (Eventually.of_forall hg_Icc) hg_mean
    (fun i ↦ (hh_meas i).aestronglyMeasurable) (fun i ↦ Eventually.of_forall (hh_Icc i)) hh_sum

/-- **Theorem 1.7 (explicit quantitative form)** (`\label{thm:B+C+A_i_discrete}`,
`main.tex:471–473, 479, 2616–2624`): for any countable discrete abelian group `G`, subsets
`B, C ⊆ G` with `d*(B) ≥ δ₁ > 0` and `d*(C) ≥ δ₂ > 0`, and any finite cover `G = ⋃ i : Fin r, A i`,
some `B + C + A i` contains a Bohr-`(⌊16 * r ^ 2 / (δ₁ * δ₂) ^ 2⌋₊, δ₁ * δ₂ / (2 * r))` set. -/
theorem thm_B_add_C_add_Ai_discrete_quant {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] {r : ℕ} (hr : 0 < r) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) {B C : Set G} (hB : δ₁ ≤ upperBanachDensity B)
    (hC : δ₂ ≤ upperBanachDensity C) {A : Fin r → Set G} (hcov : (⋃ i, A i) = Set.univ) :
    ∃ i : Fin r, ContainsBohrSetOfRank
      ⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊ (δ₁ * δ₂ / (2 * (r : ℝ))) (B + C + A i) := by
  classical
  let A' : Fin r → Set G := fun i ↦ A i \ ⋃ (j : Fin r) (_ : j < i), A j
  have hA'_sub (i : Fin r) : A' i ⊆ A i := Set.sdiff_subset
  have hA'_disj : Pairwise (Disjoint on A') := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hA'_cov : (⋃ i, A' i) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    have hex : ∃ n : ℕ, ∃ h : n < r, x ∈ A ⟨n, h⟩ := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
      exact ⟨i.1, i.2, hi⟩
    let n₀ := Nat.find hex
    obtain ⟨hn₀, hx₀⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨n₀, hn₀⟩, hx₀, ?_⟩
    intro hmem; rcases Set.mem_iUnion₂.mp hmem with ⟨j, hji, hxj⟩
    exact Nat.find_min hex hji ⟨j.2, hxj⟩
  obtain ⟨K, _, _, _, _, _, _, _, _, τ, hB_fn, hC_fn, lam, hτ, hhB_meas, hhB_Icc, hhC_meas,
    hhC_Icc, hlam, hhB_int, hhC_int, hsupp⟩ := prop_B_add_C_sub_A B C
  obtain ⟨i, hi_bohr⟩ := thm_B_add_C_add_Ai_compact hr hδ₁ hδ₂
    hhB_meas hhB_Icc (hhB_int.symm ▸ hB) hhC_meas hhC_Icc (hhC_int.symm ▸ hC)
    (fun j ↦ measurable_setRnDensity τ lam (A' j)) (fun j ↦ setRnDensity_mem_Icc τ lam (A' j))
    (cor_sum_rho_1 hτ hlam hA'_cov hA'_disj)
  refine ⟨i, (hi_bohr.preimage τ.toAddMonoidHom τ.continuous).mono le_rfl (by positivity) le_rfl
    fun g hg ↦ ?_⟩
  have hnonneg : 0 ≤ haarRealConv (haarRealConv hB_fn hC_fn) (setRnDensity τ lam (A' i)) (τ g) :=
    haarRealConv_nonneg
      (Eventually.of_forall fun z ↦ (haarRealConv_mem_Icc hhB_meas hhB_Icc hhC_meas hhC_Icc z).1)
      (Eventually.of_forall fun z ↦ (setRnDensity_mem_Icc τ lam (A' i) z).1) (τ g)
  have hpos : 0 < haarRealConv (haarRealConv hB_fn hC_fn) (setRnDensity τ lam (A' i)) (τ g) :=
    lt_of_le_of_ne hnonneg (Ne.symm hg)
  exact Set.add_subset_add_left (hA'_sub i) (hsupp (A' i) g hpos)

/-- **Theorem 1.7** (`\label{thm:B+C+A_i_discrete}`, `main.tex:471–473, 479, 2616–2624`): given
`δ₁, δ₂ > 0` and `r > 0`, there exist uniform `k : ℕ` and `η > 0` depending only on `δ₁, δ₂, r`
(with `k ≤ ⌊16 * r ^ 2 / (δ₁ * δ₂) ^ 2⌋₊` and `η = δ₁ * δ₂ / (2 * r)`) such that for every
countable discrete abelian group `G`, every `B, C ⊆ G` with `d*(B) ≥ δ₁` and `d*(C) ≥ δ₂`, and
every finite cover `G = ⋃ i : Fin r, A i`, some `B + C + A i` contains a Bohr-`(k, η)` set. -/
theorem thm_B_add_C_add_Ai_discrete {r : ℕ} (hr : 0 < r) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      k ≤ ⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊ ∧ η = δ₁ * δ₂ / (2 * (r : ℝ)) ∧
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
        (B C : Set G), δ₁ ≤ upperBanachDensity B → δ₂ ≤ upperBanachDensity C →
        ∀ A : Fin r → Set G, (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (B + C + A i) :=
  ⟨⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊, δ₁ * δ₂ / (2 * (r : ℝ)), by positivity, le_rfl, rfl,
    fun _ _ _ _ _ _ _ hB hC _ hcov ↦ thm_B_add_C_add_Ai_discrete_quant hr hδ₁ hδ₂ hB hC hcov⟩

/-- Concrete witness instantiating **Theorem 1.7** (`thm_B_add_C_add_Ai_discrete_quant`) on `ℤ`
with `B = C = {n : ℤ | Even n}` (`d* = 1/2`) and the parity partition (`r = 2`). -/
theorem thm_B_add_C_add_Ai_discrete_even_int :
    let E : Set ℤ := {n : ℤ | Even n}
    let A : Fin 2 → Set ℤ := ![E, Eᶜ]
    ∃ i : Fin 2, ContainsBohrSetOfRank
      ⌊16 * (2 : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ 2⌋₊
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (2 * (2 : ℝ))) (E + E + A i) := by
  intro E A
  have hcov : (⋃ i : Fin 2, A i) = Set.univ := Set.eq_univ_iff_forall.mpr fun n ↦
    Set.mem_iUnion.mpr <| by
      by_cases hn : n ∈ E
      · exact ⟨0, hn⟩
      · exact ⟨1, hn⟩
  exact thm_B_add_C_add_Ai_discrete_quant (r := 2) (δ₁ := 1 / 2) (δ₂ := 1 / 2)
    (by decide) (by norm_num) (by norm_num)
    (le_of_eq upperBanachDensity_even_int.symm) (le_of_eq upperBanachDensity_even_int.symm) hcov

end BohrTripleSumsets

end Papers.arxiv_2207_04150
end
