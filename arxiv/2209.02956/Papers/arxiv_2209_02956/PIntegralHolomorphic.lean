module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   D. Ruiz-Casternado, "On composition ideals and dual ideals of bounded holomorphic mappings",
   arXiv:2209.02956, https://arxiv.org/abs/2209.02956. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachIdeal.MujicaLinearization
public import PaperLib.Analysis.BanachIdeal.PIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2209_02956.BoundedHolomorphicIdeal
public import Papers.arxiv_2209_02956.RangeIdeals

/-!
# $p$-Integral Bounded Holomorphic Mappings

Formalizes Section 3.3 of M. G. Cabrera-Padilla, A. Jiménez-Vargas, and D. Ruiz-Casternado,
*On composition ideals and dual ideals of bounded holomorphic mappings* (`arXiv:2209.02956`):

## Main declarations

* `Papers.arxiv_2209_02956.IsPIntegralHolomorphic`,
  `Papers.arxiv_2209_02956.pIntegralHolomorphicNorm`: $p$-integral bounded holomorphic mappings
  and their $p$-integral norm $\iota_p^{\mathcal{H}^\infty}$ (`Definition 3.4`,
  ).
* `Papers.arxiv_2209_02956.isPIntegralHolomorphic_iff_linearization`,
  `Papers.arxiv_2209_02956.pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization`,
  `Papers.arxiv_2209_02956.pIntegralLinearIsometryEquiv`: linearization characterization and
  isometric isomorphism $(\mathcal{I}_p^{\mathcal{H}^\infty}(U, F), \iota_p^{\mathcal{H}^\infty})
  \simeq_{\mathrm{li}} (\mathcal{I}_p(\mathcal{G}^\infty(U), F), \iota_p)$
  (`Proposition 3.5`, ).
* `Papers.arxiv_2209_02956.pIntegralBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.pIntegralNormedBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.pIntegralBanachBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.pIntegralBoundedHolomorphicIdeal_eq_comp`,
  `Papers.arxiv_2209_02956.pIntegralBanachBoundedHolomorphicIdeal_eq_comp`: coincidence
  $(\mathcal{I}_p^{\mathcal{H}^\infty}, \iota_p^{\mathcal{H}^\infty}) =
  (\mathcal{I}_p \circ \mathcal{H}^\infty, \|\cdot\|_{\mathcal{I}_p \circ \mathcal{H}^\infty})$
  and Banach ideal structure (`Corollary 3.6`, ).
* `Papers.arxiv_2209_02956.pIntegralBoundedHolomorphicIdeal_mono`,
  `Papers.arxiv_2209_02956.pIntegralHolomorphicNorm_mono`: monotonicity in $1 \le p \le q \le
  \infty$ (`Corollary 3.7`).
* `Papers.arxiv_2209_02956.pIntegralBoundedHolomorphicIdeal_le_weaklyCompact`,
  `Papers.arxiv_2209_02956.IsPIntegralHolomorphic.isWeaklyCompactSet_range`: every $p$-integral
  bounded holomorphic mapping ($1 \le p < \infty$) has relatively weakly compact range
  (`Corollary 3.8`).

## Source correspondence

* `main.tex` (`arXiv:2209.02956`, Section 3.3):
  *  — `IsPIntegralHolomorphic`, `pIntegralHolomorphicNorm`.
  *  — `isPIntegralHolomorphic_iff_linearization`,
    `pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization`, `pIntegralLinearIsometryEquiv`.
  *  — `pIntegralBoundedHolomorphicIdeal_eq_comp`,
    `pIntegralNormedBoundedHolomorphicIdeal_eq_comp`,
    `pIntegralBanachBoundedHolomorphicIdeal_eq_comp`.
  * Corollary 3.7 — `pIntegralBoundedHolomorphicIdeal_mono`, `pIntegralHolomorphicNorm_mono`.
  * Corollary 3.8 — `pIntegralBoundedHolomorphicIdeal_le_weaklyCompact`,
    `IsPIntegralHolomorphic.isWeaklyCompactSet_range`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric NormedSpace Set TopologicalSpace
open TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2209_02956

/-! ### Section 3.3: `p`-Integral Bounded Holomorphic Mappings -/

/-- A bounded holomorphic mapping `f ∈ H^∞(U, F)` is **`p`-integral holomorphic** (`1 ≤ p ≤ ∞`) if
`κ_F ∘ f` factors as `T ∘ I^μ_{∞,p} ∘ g` for some probability space `(Ω, Σ, μ)`, bounded linear
operator `T : L_p(μ) →L[ℂ] F^{**}`, and `g ∈ H^∞(U, L_∞(μ))` (`Definition 3.4`,
). -/
def IsPIntegralHolomorphic (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
    (g : boundedHolomorphicFunctions (Lp ℂ ∞ μ) U),
    postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f =
      postcomp (T.comp (Lp.inclusionCLM ℂ μ le_top)) g

/-- The **`p`-integral holomorphic norm** `ι_p^{H^∞}(f) = inf { ‖T‖ * ‖g‖_∞ }` over all
`p`-integral holomorphic factorizations of `f` (`Definition 3.4`, `label{def-bsLio}`). -/
def pIntegralHolomorphicNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : ℝ :=
  sInf {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ)
    (T : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
    (g : boundedHolomorphicFunctions (Lp ℂ ∞ μ) U),
    postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f =
      postcomp (T.comp (Lp.inclusionCLM ℂ μ le_top)) g ∧ r = ‖T‖ * ‖g‖}

/-! ### Section 3.3: Linearization of `p`-Integral Mappings (`label{integral}`) -/

private lemma linearization_comp_inclusionInDoubleDual {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    (NormedSpace.inclusionInDoubleDual ℂ F).comp (linearization (U := U) f) =
      linearization (U := U) (postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f) :=
  (linearization_postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f).symm

/-- Proposition 3.5 (, membership): `f ∈ H^∞(U, F)` is `p`-integral holomorphic
iff its Mujica linearization `T_f : G^∞(U) →L[ℂ] F` is a `p`-integral operator. -/
theorem isPIntegralHolomorphic_iff_linearization (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    IsPIntegralHolomorphic p f ↔ (linearization (U := U) f).IsPIntegralOperator p := by
  constructor
  · rintro ⟨Ω, mΩ, μ, hμ, T, g, hfac⟩
    refine ⟨Ω, mΩ, μ, hμ, T, linearization (U := U) g, ?_⟩
    rw [linearization_comp_inclusionInDoubleDual, hfac, linearization_postcomp,
      ContinuousLinearMap.comp_assoc]
  · rintro ⟨Ω, mΩ, μ, hμ, T, S, hfac⟩
    refine ⟨Ω, mΩ, μ, hμ, T, postcomp S (mujicaMap U), ?_⟩
    refine Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun hfac ((mujicaMap U : U →ᵇ geometricPredual U) x)
    simp only [BoundedHolomorphicFunctions.postcomp_apply, ContinuousLinearMap.comp_apply,
      linearization_apply_mujicaMap] at hx ⊢
    exact hx

/-- Proposition 3.5 (, norm equality): `ι_p^{H^∞}(f) = ι_p(T_f)` for every
`f ∈ H^∞(U, F)`. -/
theorem pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    pIntegralHolomorphicNorm p f = (linearization (U := U) f).pIntegralNorm p := by
  by_cases hf : IsPIntegralHolomorphic p f
  · have hTf : (linearization (U := U) f).IsPIntegralOperator p :=
      (isPIntegralHolomorphic_iff_linearization p f).1 hf
    refine le_antisymm ?_ ?_
    · obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, T₀, S₀, h₀⟩ := hTf
      refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, T₀, S₀, h₀, rfl⟩ ?_
      rintro _ ⟨Ω, mΩ, μ, hμ, T, S, hfac, rfl⟩
      have hfac_hol : postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f =
          postcomp (T.comp (Lp.inclusionCLM ℂ μ le_top)) (postcomp S (mujicaMap U)) := by
        refine Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_)
        have hx := DFunLike.congr_fun hfac ((mujicaMap U : U →ᵇ geometricPredual U) x)
        simp only [BoundedHolomorphicFunctions.postcomp_apply, ContinuousLinearMap.comp_apply,
          linearization_apply_mujicaMap] at hx ⊢
        exact hx
      have hbdd : BddBelow {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ)
          (T : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
          (g : boundedHolomorphicFunctions (Lp ℂ ∞ μ) U),
          postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f =
            postcomp (T.comp (Lp.inclusionCLM ℂ μ le_top)) g ∧ r = ‖T‖ * ‖g‖} :=
        ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; positivity⟩
      calc pIntegralHolomorphicNorm p f
          ≤ ‖T‖ * ‖postcomp S (mujicaMap U)‖ :=
            csInf_le hbdd ⟨Ω, mΩ, μ, hμ, T, postcomp S (mujicaMap U), hfac_hol, rfl⟩
        _ ≤ ‖T‖ * ‖S‖ := by
            gcongr
            exact (norm_postcomp_apply_le S (mujicaMap U)).trans
              (mul_le_of_le_one_right (norm_nonneg S) (norm_mujicaMap_le U))
    · obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, T₀, g₀, h₀⟩ := hf
      refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, T₀, g₀, h₀, rfl⟩ ?_
      rintro _ ⟨Ω, mΩ, μ, hμ, T, g, hfac, rfl⟩
      have hfac_lin :
          (NormedSpace.inclusionInDoubleDual ℂ F).comp (linearization (U := U) f) =
            T.comp ((Lp.inclusionCLM ℂ μ le_top).comp (linearization (U := U) g)) := by
        rw [linearization_comp_inclusionInDoubleDual, hfac, linearization_postcomp,
          ContinuousLinearMap.comp_assoc]
      calc (linearization (U := U) f).pIntegralNorm p
          ≤ ‖T‖ * ‖linearization (U := U) g‖ :=
            ContinuousLinearMap.pIntegralNorm_le_of_eq μ T (linearization (U := U) g) hfac_lin
        _ = ‖T‖ * ‖g‖ := by rw [norm_linearization]
  · have hTf : ¬ (linearization (U := U) f).IsPIntegralOperator p :=
      mt (isPIntegralHolomorphic_iff_linearization p f).2 hf
    have hemp₁ : {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ)
        (T : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
        (g : boundedHolomorphicFunctions (Lp ℂ ∞ μ) U),
        postcomp (NormedSpace.inclusionInDoubleDual ℂ F) f =
          postcomp (T.comp (Lp.inclusionCLM ℂ μ le_top)) g ∧ r = ‖T‖ * ‖g‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Ω, mΩ, μ, hμ, T, g, hfac, -⟩
      exact hf ⟨Ω, mΩ, μ, hμ, T, g, hfac⟩
    have hemp₂ : {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ)
        (T : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
        (B : geometricPredual U →L[ℂ] Lp ℂ ∞ μ),
        (NormedSpace.inclusionInDoubleDual ℂ F).comp (linearization (U := U) f) =
          T.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖T‖ * ‖B‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Ω, mΩ, μ, hμ, T, B, hfac, -⟩
      exact hTf ⟨Ω, mΩ, μ, hμ, T, B, hfac⟩
    rw [pIntegralHolomorphicNorm, hemp₁, Real.sInf_empty,
      ContinuousLinearMap.pIntegralNorm_def, hemp₂, Real.sInf_empty]

/-! ### Section 3.3: Banach Ideal Structure and Composition Characterization -/

/-- The bounded-holomorphic ideal `I_p^{H^∞}` of `p`-integral bounded holomorphic mappings
(`Corollary 3.6`, ). -/
def pIntegralBoundedHolomorphicIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] : BoundedHolomorphicIdeal.{u} where
  component E F _ _ _ _ _ _ U :=
    { carrier := {f : boundedHolomorphicFunctions F U | IsPIntegralHolomorphic p f}
      zero_mem' := by
        change IsPIntegralHolomorphic p 0
        rw [isPIntegralHolomorphic_iff_linearization, linearization_zero]
        exact ContinuousLinearMap.isPIntegralOperator_zero p
      add_mem' {f₁ f₂} hf₁ hf₂ := by
        change IsPIntegralHolomorphic p (f₁ + f₂)
        rw [isPIntegralHolomorphic_iff_linearization, linearization_add]
        exact ((isPIntegralHolomorphic_iff_linearization p f₁).1 hf₁).add
          ((isPIntegralHolomorphic_iff_linearization p f₂).1 hf₂)
      smul_mem' c {f} hf := by
        change IsPIntegralHolomorphic p (c • f)
        rw [isPIntegralHolomorphic_iff_linearization, linearization_smul]
        exact ((isPIntegralHolomorphic_iff_linearization p f).1 hf).smul c }
  smulLeft_mem E F _ _ _ _ _ _ U g y := by
    change IsPIntegralHolomorphic p (smulLeft g y)
    rw [isPIntegralHolomorphic_iff_linearization]
    exact (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
      (ContinuousLinearMap.pIntegralIdeal.{u} p) (smulLeft g y)).1
      ((compBoundedHolomorphicIdeal (ContinuousLinearMap.pIntegralIdeal.{u} p)).smulLeft_mem
        E F U g y)
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S f {h} hh hUV hf := by
    change IsPIntegralHolomorphic p (postcomp S (compHolomorphic h hh hUV f))
    rw [isPIntegralHolomorphic_iff_linearization, linearization_postcomp,
      linearization_compHolomorphic]
    exact (((isPIntegralHolomorphic_iff_linearization p f).1 hf).comp_clm
      (predualMap h hh hUV : geometricPredual V →L[ℂ] geometricPredual U)).clm_comp S

@[simp]
theorem mem_pIntegralBoundedHolomorphicIdeal_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    f ∈ (pIntegralBoundedHolomorphicIdeal.{u} p).component E F U ↔ IsPIntegralHolomorphic p f := by
  simp only [pIntegralBoundedHolomorphicIdeal, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]

/-- Corollary 3.6 (, ideal equality): `I_p^{H^∞} = I_p ∘ H^∞`. -/
theorem pIntegralBoundedHolomorphicIdeal_eq_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    pIntegralBoundedHolomorphicIdeal.{u} p =
      compBoundedHolomorphicIdeal (ContinuousLinearMap.pIntegralIdeal.{u} p) := by
  ext E F _ _ _ _ _ _ U f
  rw [mem_pIntegralBoundedHolomorphicIdeal_iff]
  exact (isPIntegralHolomorphic_iff_linearization p f).trans
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
      (ContinuousLinearMap.pIntegralIdeal.{u} p) f).symm

/-- Corollary 3.6 (, norm equality): `ι_p^{H^∞}(f) = ‖f‖_{I_p ∘ H^∞}` for all
`f ∈ I_p^{H^∞}(U, F)`. -/
theorem pIntegralHolomorphicNorm_eq_compNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPIntegralHolomorphic p f) :
    pIntegralHolomorphicNorm p f =
      compBoundedHolomorphicNorm (ContinuousLinearMap.pIntegralNormedIdeal.{u} p) f := by
  have hcomp : compBoundedHolomorphicMem
      (ContinuousLinearMap.pIntegralNormedIdeal.{u} p).toOperatorIdeal f :=
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
      (ContinuousLinearMap.pIntegralNormedIdeal.{u} p).toOperatorIdeal f).2
      ((isPIntegralHolomorphic_iff_linearization p f).1 hf)
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization p f,
    compBoundedHolomorphicNorm_eq_opNorm_linearization _ hcomp]
  rfl

private lemma pIntegralHolomorphicNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f₁ f₂ : boundedHolomorphicFunctions F U}
    (hf₁ : IsPIntegralHolomorphic p f₁) (hf₂ : IsPIntegralHolomorphic p f₂) :
    pIntegralHolomorphicNorm p (f₁ + f₂) ≤
      pIntegralHolomorphicNorm p f₁ + pIntegralHolomorphicNorm p f₂ := by
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization, linearization_add]
  exact ContinuousLinearMap.pIntegralNorm_add_le
    ((isPIntegralHolomorphic_iff_linearization p f₁).1 hf₁)
    ((isPIntegralHolomorphic_iff_linearization p f₂).1 hf₂)

private lemma pIntegralHolomorphicNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (c : ℂ) {f : boundedHolomorphicFunctions F U}
    (hf : IsPIntegralHolomorphic p f) :
    pIntegralHolomorphicNorm p (c • f) = ‖c‖ * pIntegralHolomorphicNorm p f := by
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization, linearization_smul]
  exact ContinuousLinearMap.pIntegralNorm_smul c
    ((isPIntegralHolomorphic_iff_linearization p f).1 hf)

private lemma norm_le_pIntegralHolomorphicNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : IsPIntegralHolomorphic p f) :
    ‖f‖ ≤ pIntegralHolomorphicNorm p f := by
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization, ← norm_linearization f]
  exact ContinuousLinearMap.norm_le_pIntegralNorm
    ((isPIntegralHolomorphic_iff_linearization p f).1 hf)

private lemma pIntegralHolomorphicNorm_smulLeft (p : ℝ≥0∞) [Fact (1 ≤ p)] (E F : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (U : Opens E) (g : boundedHolomorphicFunctions ℂ U) (y : F) :
    pIntegralHolomorphicNorm p (smulLeft g y) = ‖g‖ * ‖y‖ := by
  have hmem := (mem_pIntegralBoundedHolomorphicIdeal_iff p (smulLeft g y)).1
    ((pIntegralBoundedHolomorphicIdeal.{u} p).smulLeft_mem E F U g y)
  rw [pIntegralHolomorphicNorm_eq_compNorm p hmem]
  exact (compNormedBoundedHolomorphicIdeal
    (ContinuousLinearMap.pIntegralNormedIdeal.{u} p)).idealNorm_smulLeft E F U g y

private lemma pIntegralHolomorphicNorm_comp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Opens H} {U : Opens E} (S : F →L[ℂ] G) {f : boundedHolomorphicFunctions F U}
    (hf : IsPIntegralHolomorphic p f) {h : H → E} (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) :
    pIntegralHolomorphicNorm p (postcomp S (compHolomorphic h hh hUV f)) ≤
      ‖S‖ * pIntegralHolomorphicNorm p f := by
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    linearization_postcomp, linearization_compHolomorphic]
  let P : geometricPredual V →L[ℂ] geometricPredual U := predualMap h hh hUV
  calc (S.comp ((linearization (U := U) f).comp P)).pIntegralNorm p
      ≤ ‖S‖ * (linearization (U := U) f).pIntegralNorm p * ‖P‖ :=
        ContinuousLinearMap.pIntegralNorm_comp_le S
          ((isPIntegralHolomorphic_iff_linearization p f).1 hf) P
    _ ≤ ‖S‖ * (linearization (U := U) f).pIntegralNorm p :=
        mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg S) (ContinuousLinearMap.pIntegralNorm_nonneg p _))
          (norm_predualMap_le h hh hUV)

/-- The normed bounded-holomorphic ideal `(I_p^{H^∞}, ι_p^{H^∞})` (`Corollary 3.6`,
). -/
def pIntegralNormedBoundedHolomorphicIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedBoundedHolomorphicIdeal.{u} where
  toBoundedHolomorphicIdeal := pIntegralBoundedHolomorphicIdeal.{u} p
  idealNorm f := pIntegralHolomorphicNorm p f.1
  idealNorm_add_le f₁ f₂ := by
    exact pIntegralHolomorphicNorm_add_le p
      ((mem_pIntegralBoundedHolomorphicIdeal_iff p f₁.1).1 f₁.2)
      ((mem_pIntegralBoundedHolomorphicIdeal_iff p f₂.1).1 f₂.2)
  idealNorm_smul c f := by
    exact pIntegralHolomorphicNorm_smul p c
      ((mem_pIntegralBoundedHolomorphicIdeal_iff p f.1).1 f.2)
  norm_le_idealNorm f := by
    exact norm_le_pIntegralHolomorphicNorm p
      ((mem_pIntegralBoundedHolomorphicIdeal_iff p f.1).1 f.2)
  idealNorm_smulLeft := by exact pIntegralHolomorphicNorm_smulLeft p
  idealNorm_comp_le S f _ hh hUV := by
    exact pIntegralHolomorphicNorm_comp_le p S
      ((mem_pIntegralBoundedHolomorphicIdeal_iff p f.1).1 f.2) hh hUV

/-- Proposition 3.5 (, isometric isomorphism): the linearization map
`f ↦ T_f` is a linear isometry equivalence from `(I_p^{H^∞}(U, F), ι_p^{H^∞})` onto
`(I_p(G^∞(U), F), ι_p)`. -/
def pIntegralLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E) :
    (pIntegralNormedBoundedHolomorphicIdeal.{u} p).Carrier E F U ≃ₗᵢ[ℂ]
      (ContinuousLinearMap.pIntegralNormedIdeal.{u} p).Carrier (geometricPredual U) F where
  toLinearEquiv :=
    { toFun f := ⟨linearization (U := U) f.toBoundedHolomorphic,
        (isPIntegralHolomorphic_iff_linearization p f.toBoundedHolomorphic).1
          ((mem_pIntegralBoundedHolomorphicIdeal_iff p f.toBoundedHolomorphic).1 f.mem_component)⟩
      map_add' f₁ f₂ := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        (linearization_add f₁.toBoundedHolomorphic f₂.toBoundedHolomorphic)
      map_smul' c f := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        (linearization_smul c f.toBoundedHolomorphic)
      invFun T := ⟨postcomp T.toContinuousLinearMap (mujicaMap U),
        (mem_pIntegralBoundedHolomorphicIdeal_iff p
          (postcomp T.toContinuousLinearMap (mujicaMap U))).2
          ((isPIntegralHolomorphic_iff_linearization p
            (postcomp T.toContinuousLinearMap (mujicaMap U))).2 (by
            have heq : linearization (U := U) (postcomp T.toContinuousLinearMap (mujicaMap U)) =
                T.toContinuousLinearMap :=
              (eq_linearization_of_comp_mujicaMap (postcomp T.toContinuousLinearMap (mujicaMap U))
                fun x ↦ by rw [BoundedHolomorphicFunctions.postcomp_apply]).symm
            rw [heq]; exact T.mem_component))⟩
      left_inv f := NormedBoundedHolomorphicIdeal.Carrier.ext
        (postcomp_linearization_mujicaMap f.toBoundedHolomorphic)
      right_inv T := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        ((eq_linearization_of_comp_mujicaMap
          (postcomp T.toContinuousLinearMap (mujicaMap U)) fun x ↦ by
            rw [BoundedHolomorphicFunctions.postcomp_apply]).symm) }
  norm_map' f := by
    dsimp only [LinearEquiv.coe_mk]
    calc (linearization (U := U) f.toBoundedHolomorphic).pIntegralNorm p
        = pIntegralHolomorphicNorm p f.toBoundedHolomorphic :=
          (pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization p f.toBoundedHolomorphic).symm
      _ = ‖f‖ := rfl

/-- The Banach bounded-holomorphic ideal `(I_p^{H^∞}, ι_p^{H^∞})` (`Corollary 3.6`,
). -/
def pIntegralBanachBoundedHolomorphicIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BanachBoundedHolomorphicIdeal.{u} where
  toNormedBoundedHolomorphicIdeal := pIntegralNormedBoundedHolomorphicIdeal.{u} p
  completeSpace E F _ _ _ _ _ _ U := by
    have hcomp : CompleteSpace
        ((ContinuousLinearMap.pIntegralNormedIdeal.{u} p).Carrier (geometricPredual U) F) :=
      (ContinuousLinearMap.pIntegralBanachIdeal.{u} p).completeSpace (geometricPredual U) F
    let e := pIntegralLinearIsometryEquiv (E := E) (F := F) p U
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨T, hT⟩ :=
      cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e.symm T, ?_⟩
    have hlim := (e.symm.continuous.tendsto T).comp hT
    have hinv : (fun n ↦ e.symm (e (u n))) = u := funext fun n ↦ e.symm_apply_apply (u n)
    simpa only [Function.comp_def, hinv] using hlim

/-- Corollary 3.6 (, normed ideal equality):
`(I_p^{H^∞}, ι_p^{H^∞}) = (I_p ∘ H^∞, ‖·‖_{I_p ∘ H^∞})`. -/
theorem pIntegralNormedBoundedHolomorphicIdeal_eq_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    pIntegralNormedBoundedHolomorphicIdeal.{u} p =
      compNormedBoundedHolomorphicIdeal (ContinuousLinearMap.pIntegralNormedIdeal.{u} p) := by
  refine NormedBoundedHolomorphicIdeal.ext (fun E F _ _ _ _ _ _ U f ↦ ?_)
    (fun E F _ _ _ _ _ _ U f h₁ _ ↦ ?_)
  · change IsPIntegralHolomorphic p f ↔
      compBoundedHolomorphicMem (ContinuousLinearMap.pIntegralNormedIdeal.{u} p).toOperatorIdeal f
    exact (isPIntegralHolomorphic_iff_linearization p f).trans
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
        (ContinuousLinearMap.pIntegralNormedIdeal.{u} p).toOperatorIdeal f).symm
  · exact pIntegralHolomorphicNorm_eq_compNorm p
      ((mem_pIntegralBoundedHolomorphicIdeal_iff p f).1 h₁)

/-- Corollary 3.6 (, Banach ideal equality):
`(I_p^{H^∞}, ι_p^{H^∞}) = (I_p ∘ H^∞, ‖·‖_{I_p ∘ H^∞})` as Banach ideals. -/
theorem pIntegralBanachBoundedHolomorphicIdeal_eq_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    pIntegralBanachBoundedHolomorphicIdeal.{u} p =
      compBanachBoundedHolomorphicIdeal (ContinuousLinearMap.pIntegralBanachIdeal.{u} p) :=
  BanachBoundedHolomorphicIdeal.ext (pIntegralNormedBoundedHolomorphicIdeal_eq_comp p)

/-! ### Section 3.3: Monotonicity and Weakly Compact Range (Corollaries 3.7–3.8) -/

/-- Corollary 3.7 (ideal inclusion): for `1 ≤ p ≤ q ≤ ∞`, `I_p^{H^∞} ≤ I_q^{H^∞}`. -/
theorem pIntegralBoundedHolomorphicIdeal_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) :
    pIntegralBoundedHolomorphicIdeal.{u} p ≤ pIntegralBoundedHolomorphicIdeal.{u} q := by
  intro E F _ _ _ _ _ _ U f hf
  rw [mem_pIntegralBoundedHolomorphicIdeal_iff, isPIntegralHolomorphic_iff_linearization] at hf ⊢
  exact hf.mono_exponent hpq

/-- Corollary 3.7 (norm monotonicity): for `1 ≤ p ≤ q ≤ ∞`, `ι_q^{H^∞}(f) ≤ ι_p^{H^∞}(f)`. -/
theorem pIntegralHolomorphicNorm_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPIntegralHolomorphic p f) :
    pIntegralHolomorphicNorm q f ≤ pIntegralHolomorphicNorm p f := by
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization]
  exact ContinuousLinearMap.pIntegralNorm_mono_exponent hpq
    ((isPIntegralHolomorphic_iff_linearization p f).1 hf)

/-- Corollary 3.8 (ideal inclusion): for `1 ≤ p < ∞`, `I_p^{H^∞} ≤ H^∞_W`. -/
theorem pIntegralBoundedHolomorphicIdeal_le_weaklyCompact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pIntegralBoundedHolomorphicIdeal.{u} p ≤ weaklyCompactBoundedHolomorphicIdeal.{u} := by
  intro E F _ _ _ _ _ _ U f hf
  rw [weaklyCompactBoundedHolomorphicIdeal_eq_comp]
  change compBoundedHolomorphicMem ContinuousLinearMap.weaklyCompactIdeal.{u} f
  rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem]
  exact ((isPIntegralHolomorphic_iff_linearization p f).1
    ((mem_pIntegralBoundedHolomorphicIdeal_iff p f).1 hf)).isWeaklyCompact hp

/-- Corollary 3.8 (range compactness): for `1 ≤ p < ∞`, every `p`-integral bounded holomorphic
mapping `f ∈ I_p^{H^∞}(U, F)` has relatively weakly compact range. -/
theorem IsPIntegralHolomorphic.isWeaklyCompactSet_range {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPIntegralHolomorphic p f) :
    IsWeaklyCompactSet (Set.range (f : U →ᵇ F)) :=
  pIntegralBoundedHolomorphicIdeal_le_weaklyCompact hp E F U
    ((mem_pIntegralBoundedHolomorphicIdeal_iff p f).2 hf)

end Papers.arxiv_2209_02956

end
