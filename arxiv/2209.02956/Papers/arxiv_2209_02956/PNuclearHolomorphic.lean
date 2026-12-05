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

public import PaperLib.Analysis.BanachIdeal.PIntegralNuclear
public import PaperLib.Analysis.BanachIdeal.PNuclear
public import Papers.arxiv_2209_02956.BoundedHolomorphicIdeal
public import Papers.arxiv_2209_02956.PIntegralHolomorphic
public import Papers.arxiv_2209_02956.RangeIdeals

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# $p$-Nuclear Bounded Holomorphic Mappings and Counterexamples

Formalizes Section 3.4 of M. G. Cabrera-Padilla, A. Jiménez-Vargas, and D. Ruiz-Casternado,
*On composition ideals and dual ideals of bounded holomorphic mappings* (`arXiv:2209.02956`):

## Main declarations

* `Papers.arxiv_2209_02956.IsPNuclearHolomorphic`,
  `Papers.arxiv_2209_02956.pNuclearHolomorphicNorm`: $p$-nuclear bounded holomorphic mappings
  ($1 \le p < \infty$) and their $p$-nuclear norm $\nu_p^{\mathcal{H}^\infty}$
  (`Definition 3.9`).
* `Papers.arxiv_2209_02956.isPNuclearHolomorphic_iff_linearization`,
  `Papers.arxiv_2209_02956.pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization`,
  `Papers.arxiv_2209_02956.pNuclearLinearIsometryEquiv`: linearization characterization and
  isometric isomorphism $(\mathcal{N}_p^{\mathcal{H}^\infty}(U, F), \nu_p^{\mathcal{H}^\infty})
  \simeq_{\mathrm{li}} (\mathcal{N}_p(\mathcal{G}^\infty(U), F), \nu_p)$
  (`Proposition 3.10`, ).
* `Papers.arxiv_2209_02956.pNuclearBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.pNuclearNormedBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.pNuclearBanachBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.pNuclearBoundedHolomorphicIdeal_eq_comp`,
  `Papers.arxiv_2209_02956.pNuclearBanachBoundedHolomorphicIdeal_eq_comp`: coincidence
  $(\mathcal{N}_p^{\mathcal{H}^\infty}, \nu_p^{\mathcal{H}^\infty}) =
  (\mathcal{N}_p \circ \mathcal{H}^\infty, \|\cdot\|_{\mathcal{N}_p \circ \mathcal{H}^\infty})$
  and Banach ideal structure (`Corollary 3.11`).
* `Papers.arxiv_2209_02956.pNuclearBoundedHolomorphicIdeal_mono`,
  `Papers.arxiv_2209_02956.pNuclearHolomorphicNorm_mono`: monotonicity in $1 \le p \le q <
  \infty$ (`Corollary 3.12`).
* `Papers.arxiv_2209_02956.pNuclearBoundedHolomorphicIdeal_le_compact`,
  `Papers.arxiv_2209_02956.IsPNuclearHolomorphic.isCompact_closure_range`: compact range
  (`Corollary 3.13`).
* `Papers.arxiv_2209_02956.isPNuclearHolomorphic_iff_exists_compact_isPIntegralHolomorphic`:
  factorization $\mathcal{N}_p^{\mathcal{H}^\infty} = \mathcal{K} \circ
  \mathcal{I}_p^{\mathcal{H}^\infty}$ (`Corollary 3.14`, ).
* `Papers.arxiv_2209_02956.pNuclearBoundedHolomorphicIdeal_le_pIntegral`,
  `Papers.arxiv_2209_02956.pIntegralHolomorphicNorm_le_pNuclearHolomorphicNorm`,
  `Papers.arxiv_2209_02956.isPNuclearHolomorphic_iff_isPIntegralHolomorphic_of_finiteDimensional`,
`Papers.arxiv_2209_02956.pNuclearHolomorphicNorm_eq_pIntegralHolomorphicNorm_of_finiteDimensional`
  : comparison and finite-dimensional isometric coincidence between
  $\mathcal{N}_p^{\mathcal{H}^\infty}$ and $\mathcal{I}_p^{\mathcal{H}^\infty}$
  (`Corollary 3.15`).
* `Papers.arxiv_2209_02956.locallyCompactBoundedHolomorphicIdeal_ne_compact`,
  `Papers.arxiv_2209_02956.locallyWeaklyCompactBoundedHolomorphicIdeal_ne_weaklyCompact`:
  separation of $\mathcal{H}^\infty_k \neq \mathcal{K} \circ \mathcal{H}^\infty$ and
  $\mathcal{H}^\infty_w \neq \mathcal{W} \circ \mathcal{H}^\infty$ via $f(z) = (z^n)_{n \ge 1}$
  from $\mathbb{D}$ into $c_0$ (`Example 3.16`).

## Source correspondence

* `main.tex` (`arXiv:2209.02956`, Section 3.4):
  * Definition 3.9 — `IsPNuclearHolomorphic`, `pNuclearHolomorphicNorm`.
  *  (Proposition 3.10) — `isPNuclearHolomorphic_iff_linearization`,
    `pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization`, `pNuclearLinearIsometryEquiv`.
  * Corollary 3.11 — `pNuclearBoundedHolomorphicIdeal_eq_comp`,
    `pNuclearNormedBoundedHolomorphicIdeal_eq_comp`,
    `pNuclearBanachBoundedHolomorphicIdeal_eq_comp`.
  * Corollary 3.12 — `pNuclearBoundedHolomorphicIdeal_mono`, `pNuclearHolomorphicNorm_mono`.
  * Corollary 3.13 — `pNuclearBoundedHolomorphicIdeal_le_compact`,
    `IsPNuclearHolomorphic.isCompact_closure_range`.
  *  (Corollary 3.14) —
    `isPNuclearHolomorphic_iff_exists_compact_isPIntegralHolomorphic`.
  * Corollary 3.15 — `pNuclearBoundedHolomorphicIdeal_le_pIntegral`,
    `pIntegralHolomorphicNorm_le_pNuclearHolomorphicNorm`,
    `isPNuclearHolomorphic_iff_isPIntegralHolomorphic_of_finiteDimensional`,
    `pNuclearHolomorphicNorm_eq_pIntegralHolomorphicNorm_of_finiteDimensional`.
  * Example 3.16 — `locallyCompactBoundedHolomorphicIdeal_ne_compact`,
    `locallyWeaklyCompactBoundedHolomorphicIdeal_ne_weaklyCompact`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Metric NormedSpace Set TopologicalSpace
open TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2209_02956

/-! ### Section 3.4: `p`-Nuclear Bounded Holomorphic Mappings (Definition 3.9) -/

/-- A bounded holomorphic mapping `f ∈ H^∞(U, F)` is **`p`-nuclear holomorphic** (`1 ≤ p < ∞`) if
`f = T ∘ M_λ ∘ g` for some sequence `λ ∈ ℓ_p`, bounded linear operator `T : ℓ_p →L[ℂ] F`, and
`g ∈ H^∞(U, ℓ_∞)` (`Definition 3.9`). -/
def IsPNuclearHolomorphic (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : Prop :=
  ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (g : boundedHolomorphicFunctions (lp (fun _ : ℕ ↦ ℂ) ∞) U),
    f = postcomp (T.comp (lp.diagInftyToLp p lam)) g

/-- The **`p`-nuclear holomorphic norm** `ν_p^{H^∞}(f) = inf { ‖T‖ * ‖M_λ‖ * ‖g‖_∞ }` over all
`p`-nuclear holomorphic factorizations of `f` (`Definition 3.9`). -/
def pNuclearHolomorphicNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : ℝ :=
  sInf {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (g : boundedHolomorphicFunctions (lp (fun _ : ℕ ↦ ℂ) ∞) U),
    f = postcomp (T.comp (lp.diagInftyToLp p lam)) g ∧
      r = ‖T‖ * ‖lp.diagInftyToLp p lam‖ * ‖(g : U →ᵇ lp (fun _ : ℕ ↦ ℂ) ∞)‖}

/-! ### Section 3.4: Linearization of `p`-Nuclear Mappings -/

/-- Proposition 3.10 (, membership): `f ∈ H^∞(U, F)` is `p`-nuclear holomorphic
iff its Mujica linearization `T_f : G^∞(U) →L[ℂ] F` is a `p`-nuclear operator. -/
theorem isPNuclearHolomorphic_iff_linearization (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    IsPNuclearHolomorphic p f ↔ (linearization (U := U) f).IsPNuclearOperator p := by
  constructor
  · rintro ⟨lam, T, g, rfl⟩
    refine ⟨lam, T, linearization (U := U) g, ?_⟩
    rw [linearization_postcomp, ContinuousLinearMap.comp_assoc]
  · rintro ⟨lam, T, S, hfac⟩
    refine ⟨lam, T, postcomp S (mujicaMap U), ?_⟩
    refine Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun hfac ((mujicaMap U : U →ᵇ geometricPredual U) x)
    simp only [BoundedHolomorphicFunctions.postcomp_apply, ContinuousLinearMap.comp_apply,
      linearization_apply_mujicaMap] at hx ⊢
    exact hx

/-- Proposition 3.10 (, norm equality): `ν_p^{H^∞}(f) = ν_p(T_f)` for every
`f ∈ H^∞(U, F)`. -/
theorem pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    pNuclearHolomorphicNorm p f = (linearization (U := U) f).pNuclearNorm p := by
  by_cases hf : IsPNuclearHolomorphic p f
  · have hTf : (linearization (U := U) f).IsPNuclearOperator p :=
      (isPNuclearHolomorphic_iff_linearization p f).1 hf
    refine le_antisymm ?_ ?_
    · obtain ⟨l₀, T₀, S₀, h₀⟩ := hTf
      refine le_csInf ⟨_, l₀, T₀, S₀, h₀, rfl⟩ ?_
      rintro _ ⟨lam, T, S, hfac, rfl⟩
      have hfac_hol :
          f = postcomp (T.comp (lp.diagInftyToLp p lam)) (postcomp S (mujicaMap U)) := by
        refine Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_)
        have hx := DFunLike.congr_fun hfac ((mujicaMap U : U →ᵇ geometricPredual U) x)
        simp only [BoundedHolomorphicFunctions.postcomp_apply, ContinuousLinearMap.comp_apply,
          linearization_apply_mujicaMap] at hx ⊢
        exact hx
      have hbdd : BddBelow {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p)
          (T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
          (g : boundedHolomorphicFunctions (lp (fun _ : ℕ ↦ ℂ) ∞) U),
          f = postcomp (T.comp (lp.diagInftyToLp p lam)) g ∧
            r = ‖T‖ * ‖lp.diagInftyToLp p lam‖ * ‖(g : U →ᵇ lp (fun _ : ℕ ↦ ℂ) ∞)‖} :=
        ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩
      calc pNuclearHolomorphicNorm p f
          ≤ ‖T‖ * ‖lp.diagInftyToLp p lam‖ *
              ‖(postcomp S (mujicaMap U) : U →ᵇ lp (fun _ : ℕ ↦ ℂ) ∞)‖ :=
            csInf_le hbdd ⟨lam, T, postcomp S (mujicaMap U), hfac_hol, rfl⟩
        _ ≤ ‖T‖ * ‖lp.diagInftyToLp p lam‖ * ‖S‖ := by
            gcongr
            rw [Submodule.norm_coe]
            exact (norm_postcomp_apply_le S (mujicaMap U)).trans
              (mul_le_of_le_one_right (norm_nonneg S) (norm_mujicaMap_le U))
    · obtain ⟨l₀, T₀, g₀, h₀⟩ := hf
      refine le_csInf ⟨_, l₀, T₀, g₀, h₀, rfl⟩ ?_
      rintro _ ⟨lam, T, g, hfac, rfl⟩
      have hfac_lin : linearization (U := U) f =
          T.comp ((lp.diagInftyToLp p lam).comp (linearization (U := U) g)) := by
        rw [hfac, linearization_postcomp, ContinuousLinearMap.comp_assoc]
      calc (linearization (U := U) f).pNuclearNorm p
          ≤ ‖T‖ * ‖lam‖ * ‖linearization (U := U) g‖ :=
            ContinuousLinearMap.pNuclearNorm_le_of_eq lam T (linearization (U := U) g) hfac_lin
        _ = ‖T‖ * ‖lp.diagInftyToLp p lam‖ * ‖(g : U →ᵇ lp (fun _ : ℕ ↦ ℂ) ∞)‖ := by
            rw [norm_linearization, lp.norm_diagInftyToLp_eq, Submodule.norm_coe]
  · have hTf : ¬ (linearization (U := U) f).IsPNuclearOperator p :=
      mt (isPNuclearHolomorphic_iff_linearization p f).2 hf
    have hemp₁ : {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
        (g : boundedHolomorphicFunctions (lp (fun _ : ℕ ↦ ℂ) ∞) U),
        f = postcomp (T.comp (lp.diagInftyToLp p lam)) g ∧
          r = ‖T‖ * ‖lp.diagInftyToLp p lam‖ * ‖(g : U →ᵇ lp (fun _ : ℕ ↦ ℂ) ∞)‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨lam, T, g, hfac, -⟩
      exact hf ⟨lam, T, g, hfac⟩
    have hemp₂ : {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
        (B : geometricPredual U →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
        linearization (U := U) f = T.comp ((lp.diagInftyToLp p lam).comp B) ∧
          r = ‖T‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨lam, T, B, hfac, -⟩
      exact hTf ⟨lam, T, B, hfac⟩
    rw [pNuclearHolomorphicNorm, hemp₁, Real.sInf_empty,
      ContinuousLinearMap.pNuclearNorm_def, hemp₂, Real.sInf_empty]

/-! ### Section 3.4: Banach Ideal Structure and Composition Characterization (Corollary 3.11) -/

/-- The bounded-holomorphic ideal `N_p^{H^∞}` of `p`-nuclear bounded holomorphic mappings
(`1 ≤ p < ∞`, `Corollary 3.11`). -/
noncomputable def pNuclearBoundedHolomorphicIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    BoundedHolomorphicIdeal.{u} where
  component E F _ _ _ _ _ _ U :=
    { carrier := {f : boundedHolomorphicFunctions F U | IsPNuclearHolomorphic p f}
      zero_mem' := by
        change IsPNuclearHolomorphic p 0
        rw [isPNuclearHolomorphic_iff_linearization, linearization_zero]
        exact ContinuousLinearMap.isPNuclearOperator_zero p
      add_mem' {f₁ f₂} hf₁ hf₂ := by
        change IsPNuclearHolomorphic p (f₁ + f₂)
        rw [isPNuclearHolomorphic_iff_linearization, linearization_add]
        exact ContinuousLinearMap.IsPNuclearOperator.add hp
          ((isPNuclearHolomorphic_iff_linearization p f₁).1 hf₁)
          ((isPNuclearHolomorphic_iff_linearization p f₂).1 hf₂)
      smul_mem' c {f} hf := by
        change IsPNuclearHolomorphic p (c • f)
        rw [isPNuclearHolomorphic_iff_linearization, linearization_smul]
        exact ((isPNuclearHolomorphic_iff_linearization p f).1 hf).smul c }
  smulLeft_mem E F _ _ _ _ _ _ U g y := by
    change IsPNuclearHolomorphic p (smulLeft g y)
    rw [isPNuclearHolomorphic_iff_linearization]
    exact (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
      (ContinuousLinearMap.pNuclearIdeal.{u} p hp) (smulLeft g y)).1
      ((compBoundedHolomorphicIdeal (ContinuousLinearMap.pNuclearIdeal.{u} p hp)).smulLeft_mem
        E F U g y)
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S f {h} hh hUV hf := by
    change IsPNuclearHolomorphic p (postcomp S (compHolomorphic h hh hUV f))
    rw [isPNuclearHolomorphic_iff_linearization, linearization_postcomp,
      linearization_compHolomorphic]
    exact (((isPNuclearHolomorphic_iff_linearization p f).1 hf).comp_clm
      (predualMap h hh hUV : geometricPredual V →L[ℂ] geometricPredual U)).clm_comp S

@[simp]
theorem mem_pNuclearBoundedHolomorphicIdeal_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    f ∈ (pNuclearBoundedHolomorphicIdeal.{u} p hp).component E F U ↔
      IsPNuclearHolomorphic p f := by
  simp only [pNuclearBoundedHolomorphicIdeal, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]

/-- Corollary 3.11 (ideal equality): `N_p^{H^∞} = N_p ∘ H^∞` for `1 ≤ p < ∞`. -/
theorem pNuclearBoundedHolomorphicIdeal_eq_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearBoundedHolomorphicIdeal.{u} p hp =
      compBoundedHolomorphicIdeal (ContinuousLinearMap.pNuclearIdeal.{u} p hp) := by
  ext E F _ _ _ _ _ _ U f
  rw [mem_pNuclearBoundedHolomorphicIdeal_iff]
  exact (isPNuclearHolomorphic_iff_linearization p f).trans
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
      (ContinuousLinearMap.pNuclearIdeal.{u} p hp) f).symm

/-- Corollary 3.11 (norm equality): `ν_p^{H^∞}(f) = ‖f‖_{N_p ∘ H^∞}` for all
`f ∈ N_p^{H^∞}(U, F)`. -/
theorem pNuclearHolomorphicNorm_eq_compNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPNuclearHolomorphic p f) :
    pNuclearHolomorphicNorm p f =
      compBoundedHolomorphicNorm (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp) f := by
  have hcomp : compBoundedHolomorphicMem
      (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp).toOperatorIdeal f :=
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
      (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp).toOperatorIdeal f).2
      ((isPNuclearHolomorphic_iff_linearization p f).1 hf)
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization p f,
    compBoundedHolomorphicNorm_eq_opNorm_linearization _ hcomp]
  rfl

private lemma pNuclearHolomorphicNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f₁ f₂ : boundedHolomorphicFunctions F U}
    (hf₁ : IsPNuclearHolomorphic p f₁) (hf₂ : IsPNuclearHolomorphic p f₂) :
    pNuclearHolomorphicNorm p (f₁ + f₂) ≤
      pNuclearHolomorphicNorm p f₁ + pNuclearHolomorphicNorm p f₂ := by
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization, linearization_add]
  exact ContinuousLinearMap.pNuclearNorm_add_le hp
    ((isPNuclearHolomorphic_iff_linearization p f₁).1 hf₁)
    ((isPNuclearHolomorphic_iff_linearization p f₂).1 hf₂)

private lemma pNuclearHolomorphicNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (c : ℂ) {f : boundedHolomorphicFunctions F U}
    (hf : IsPNuclearHolomorphic p f) :
    pNuclearHolomorphicNorm p (c • f) = ‖c‖ * pNuclearHolomorphicNorm p f := by
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization, linearization_smul]
  exact ContinuousLinearMap.pNuclearNorm_smul c
    ((isPNuclearHolomorphic_iff_linearization p f).1 hf)

private lemma norm_le_pNuclearHolomorphicNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : IsPNuclearHolomorphic p f) :
    ‖f‖ ≤ pNuclearHolomorphicNorm p f := by
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization, ← norm_linearization f]
  exact ContinuousLinearMap.norm_le_pNuclearNorm
    ((isPNuclearHolomorphic_iff_linearization p f).1 hf)

private lemma pNuclearHolomorphicNorm_smulLeft (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (U : Opens E) (g : boundedHolomorphicFunctions ℂ U) (y : F) :
    pNuclearHolomorphicNorm p (smulLeft g y) = ‖g‖ * ‖y‖ := by
  have hmem := (mem_pNuclearBoundedHolomorphicIdeal_iff p hp (smulLeft g y)).1
    ((pNuclearBoundedHolomorphicIdeal.{u} p hp).smulLeft_mem E F U g y)
  rw [pNuclearHolomorphicNorm_eq_compNorm p hp hmem]
  exact (compNormedBoundedHolomorphicIdeal
    (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp)).idealNorm_smulLeft E F U g y

private lemma pNuclearHolomorphicNorm_comp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Opens H} {U : Opens E} (S : F →L[ℂ] G) {f : boundedHolomorphicFunctions F U}
    (hf : IsPNuclearHolomorphic p f) {h : H → E} (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) :
    pNuclearHolomorphicNorm p (postcomp S (compHolomorphic h hh hUV f)) ≤
      ‖S‖ * pNuclearHolomorphicNorm p f := by
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    linearization_postcomp, linearization_compHolomorphic]
  let P : geometricPredual V →L[ℂ] geometricPredual U := predualMap h hh hUV
  calc (S.comp ((linearization (U := U) f).comp P)).pNuclearNorm p
      ≤ ‖S‖ * (linearization (U := U) f).pNuclearNorm p * ‖P‖ :=
        ContinuousLinearMap.pNuclearNorm_comp_le S
          ((isPNuclearHolomorphic_iff_linearization p f).1 hf) P
    _ ≤ ‖S‖ * (linearization (U := U) f).pNuclearNorm p :=
        mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg S) (ContinuousLinearMap.pNuclearNorm_nonneg p _))
          (norm_predualMap_le h hh hUV)

/-- The normed bounded-holomorphic ideal `(N_p^{H^∞}, ν_p^{H^∞})` (`1 ≤ p < ∞`,
`Corollary 3.11`). -/
noncomputable def pNuclearNormedBoundedHolomorphicIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    NormedBoundedHolomorphicIdeal.{u} where
  toBoundedHolomorphicIdeal := pNuclearBoundedHolomorphicIdeal.{u} p hp
  idealNorm f := pNuclearHolomorphicNorm p f.1
  idealNorm_add_le f₁ f₂ := by
    exact pNuclearHolomorphicNorm_add_le p hp
      ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f₁.1).1 f₁.2)
      ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f₂.1).1 f₂.2)
  idealNorm_smul c f := by
    exact pNuclearHolomorphicNorm_smul p c
      ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f.1).1 f.2)
  norm_le_idealNorm f := by
    exact norm_le_pNuclearHolomorphicNorm p
      ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f.1).1 f.2)
  idealNorm_smulLeft := by exact pNuclearHolomorphicNorm_smulLeft p hp
  idealNorm_comp_le S f _ hh hUV := by
    exact pNuclearHolomorphicNorm_comp_le p S
      ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f.1).1 f.2) hh hUV

/-- Proposition 3.10 (, isometric isomorphism): the linearization map `f ↦ T_f`
is a linear isometry equivalence from `(N_p^{H^∞}(U, F), ν_p^{H^∞})` onto
`(N_p(G^∞(U), F), ν_p)`. -/
noncomputable def pNuclearLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E) :
    (pNuclearNormedBoundedHolomorphicIdeal.{u} p hp).Carrier E F U ≃ₗᵢ[ℂ]
      (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp).Carrier (geometricPredual U) F where
  toLinearEquiv :=
    { toFun f := ⟨linearization (U := U) f.toBoundedHolomorphic,
        (isPNuclearHolomorphic_iff_linearization p f.toBoundedHolomorphic).1
          ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f.toBoundedHolomorphic).1
            f.mem_component)⟩
      map_add' f₁ f₂ := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        (linearization_add f₁.toBoundedHolomorphic f₂.toBoundedHolomorphic)
      map_smul' c f := ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
        (linearization_smul c f.toBoundedHolomorphic)
      invFun T := ⟨postcomp T.toContinuousLinearMap (mujicaMap U),
        (mem_pNuclearBoundedHolomorphicIdeal_iff p hp
          (postcomp T.toContinuousLinearMap (mujicaMap U))).2
          ((isPNuclearHolomorphic_iff_linearization p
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
    calc (linearization (U := U) f.toBoundedHolomorphic).pNuclearNorm p
        = pNuclearHolomorphicNorm p f.toBoundedHolomorphic :=
          (pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization p
            f.toBoundedHolomorphic).symm
      _ = ‖f‖ := rfl

/-- The Banach bounded-holomorphic ideal `(N_p^{H^∞}, ν_p^{H^∞})` (`1 ≤ p < ∞`,
`Corollary 3.11`). -/
noncomputable def pNuclearBanachBoundedHolomorphicIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    BanachBoundedHolomorphicIdeal.{u} where
  toNormedBoundedHolomorphicIdeal := pNuclearNormedBoundedHolomorphicIdeal.{u} p hp
  completeSpace E F _ _ _ _ _ _ U := by
    have hcomp : CompleteSpace
        ((ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp).Carrier (geometricPredual U) F) :=
      (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).completeSpace (geometricPredual U) F
    let e := pNuclearLinearIsometryEquiv (E := E) (F := F) p hp U
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨T, hT⟩ :=
      cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e.symm T, ?_⟩
    have hlim := (e.symm.continuous.tendsto T).comp hT
    have hinv : (fun n ↦ e.symm (e (u n))) = u := funext fun n ↦ e.symm_apply_apply (u n)
    simpa only [Function.comp_def, hinv] using hlim

/-- Corollary 3.11 (normed ideal equality):
`(N_p^{H^∞}, ν_p^{H^∞}) = (N_p ∘ H^∞, ‖·‖_{N_p ∘ H^∞})`. -/
theorem pNuclearNormedBoundedHolomorphicIdeal_eq_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearNormedBoundedHolomorphicIdeal.{u} p hp =
      compNormedBoundedHolomorphicIdeal (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp) := by
  refine NormedBoundedHolomorphicIdeal.ext (fun E F _ _ _ _ _ _ U f ↦ ?_)
    (fun E F _ _ _ _ _ _ U f h₁ _ ↦ ?_)
  · change IsPNuclearHolomorphic p f ↔
      compBoundedHolomorphicMem
        (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp).toOperatorIdeal f
    exact (isPNuclearHolomorphic_iff_linearization p f).trans
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem
        (ContinuousLinearMap.pNuclearNormedIdeal.{u} p hp).toOperatorIdeal f).symm
  · exact pNuclearHolomorphicNorm_eq_compNorm p hp
      ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f).1 h₁)

/-- Corollary 3.11 (Banach ideal equality):
`(N_p^{H^∞}, ν_p^{H^∞}) = (N_p ∘ H^∞, ‖·‖_{N_p ∘ H^∞})` as Banach ideals. -/
theorem pNuclearBanachBoundedHolomorphicIdeal_eq_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearBanachBoundedHolomorphicIdeal.{u} p hp =
      compBanachBoundedHolomorphicIdeal (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp) :=
  BanachBoundedHolomorphicIdeal.ext (pNuclearNormedBoundedHolomorphicIdeal_eq_comp p hp)

/-! ### Section 3.4: Monotonicity, Compact Range, and Factorization (Corollaries 3.12–3.15) -/

/-- Corollary 3.12 (ideal inclusion): for `1 ≤ p ≤ q < ∞`, `N_p^{H^∞} ≤ N_q^{H^∞}`. -/
theorem pNuclearBoundedHolomorphicIdeal_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (hq : q ≠ ∞) :
    pNuclearBoundedHolomorphicIdeal.{u} p hp ≤ pNuclearBoundedHolomorphicIdeal.{u} q hq := by
  intro E F _ _ _ _ _ _ U f hf
  rw [mem_pNuclearBoundedHolomorphicIdeal_iff, isPNuclearHolomorphic_iff_linearization] at hf ⊢
  exact hf.mono_exponent hpq hq

/-- Corollary 3.12 (norm monotonicity): for `1 ≤ p ≤ q < ∞`, `ν_q^{H^∞}(f) ≤ ν_p^{H^∞}(f)`. -/
theorem pNuclearHolomorphicNorm_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPNuclearHolomorphic p f) :
    pNuclearHolomorphicNorm q f ≤ pNuclearHolomorphicNorm p f := by
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization]
  exact ContinuousLinearMap.pNuclearNorm_mono_exponent hpq hq
    ((isPNuclearHolomorphic_iff_linearization p f).1 hf)

/-- Corollary 3.13 (ideal inclusion): for `1 ≤ p < ∞`, `N_p^{H^∞} ≤ H^∞_K`. -/
theorem pNuclearBoundedHolomorphicIdeal_le_compact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearBoundedHolomorphicIdeal.{u} p hp ≤ compactBoundedHolomorphicIdeal.{u} := by
  intro E F _ _ _ _ _ _ U f hf
  rw [compactBoundedHolomorphicIdeal_eq_comp]
  change compBoundedHolomorphicMem ContinuousLinearMap.compactIdeal.{u} f
  rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem]
  exact ((isPNuclearHolomorphic_iff_linearization p f).1
    ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f).1 hf)).isCompactOperator hp

/-- Corollary 3.13 (compact range): for `1 ≤ p < ∞`, every `p`-nuclear bounded holomorphic
mapping `f ∈ N_p^{H^∞}(U, F)` has relatively compact range. -/
theorem IsPNuclearHolomorphic.isCompact_closure_range {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPNuclearHolomorphic p f) :
    IsCompact (closure (Set.range (f : U →ᵇ F))) :=
  pNuclearBoundedHolomorphicIdeal_le_compact hp E F U
    ((mem_pNuclearBoundedHolomorphicIdeal_iff p hp f).2 hf)

/-- Corollary 3.14: for `1 ≤ p < ∞` and `f ∈ H^∞(U, F)`,
`f ∈ N_p^{H^∞}(U, F)` iff `f = T ∘ g` for a complex Banach space `G`, a compact linear operator
`T ∈ K(G, F)`, and a `p`-integral bounded holomorphic mapping `g ∈ I_p^{H^∞}(U, G)`. -/
theorem isPNuclearHolomorphic_iff_exists_compact_isPIntegralHolomorphic
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    IsPNuclearHolomorphic p f ↔
      ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : CompleteSpace G)
        (T : G →L[ℂ] F) (g : boundedHolomorphicFunctions G U),
        IsCompactOperator T ∧ IsPIntegralHolomorphic p g ∧ f = postcomp T g := by
  rw [isPNuclearHolomorphic_iff_linearization,
    ContinuousLinearMap.isPNuclearOperator_iff_exists_compact_isPIntegralOperator hp]
  constructor
  · rintro ⟨G, _, _, _, T, S, hT, hS, hfac⟩
    refine ⟨G, inferInstance, inferInstance, inferInstance,
      T, postcomp S (mujicaMap U), hT,
      (isPIntegralHolomorphic_iff_linearization p (postcomp S (mujicaMap U))).2 (by
        have heq : linearization (U := U) (postcomp S (mujicaMap U)) = S :=
          (eq_linearization_of_comp_mujicaMap (postcomp S (mujicaMap U)) fun x ↦ by
            rw [BoundedHolomorphicFunctions.postcomp_apply]).symm
        rwa [heq]), ?_⟩
    refine Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun hfac ((mujicaMap U : U →ᵇ geometricPredual U) x)
    simp only [BoundedHolomorphicFunctions.postcomp_apply, ContinuousLinearMap.comp_apply,
      linearization_apply_mujicaMap] at hx ⊢
    exact hx
  · rintro ⟨G, _, _, _, T, g, hT, hg, rfl⟩
    refine ⟨G, inferInstance, inferInstance, inferInstance,
      T, linearization (U := U) g, hT,
      (isPIntegralHolomorphic_iff_linearization p g).1 hg, ?_⟩
    exact linearization_postcomp T g

/-- Corollary 3.15(1) (ideal inclusion): for `1 ≤ p < ∞`, `N_p^{H^∞} ≤ I_p^{H^∞}`. -/
theorem pNuclearBoundedHolomorphicIdeal_le_pIntegral (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearBoundedHolomorphicIdeal.{u} p hp ≤ pIntegralBoundedHolomorphicIdeal.{u} p := by
  intro E F _ _ _ _ _ _ U f hf
  rw [mem_pNuclearBoundedHolomorphicIdeal_iff, isPNuclearHolomorphic_iff_linearization] at hf
  rw [mem_pIntegralBoundedHolomorphicIdeal_iff, isPIntegralHolomorphic_iff_linearization]
  exact hf.isPIntegralOperator hp

/-- Corollary 3.15(1) (norm inequality): for `1 ≤ p < ∞`, `ι_p^{H^∞}(f) ≤ ν_p^{H^∞}(f)`. -/
theorem pIntegralHolomorphicNorm_le_pNuclearHolomorphicNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U} (hf : IsPNuclearHolomorphic p f) :
    pIntegralHolomorphicNorm p f ≤ pNuclearHolomorphicNorm p f := by
  rw [pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
    pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization]
  exact ContinuousLinearMap.pIntegralNorm_le_pNuclearNorm hp
    ((isPNuclearHolomorphic_iff_linearization p f).1 hf)

/-- Corollary 3.15(2) (finite-dimensional target coincidence): when `F` is finite-dimensional,
`N_p^{H^∞}(U, F) = I_p^{H^∞}(U, F)` (`1 ≤ p < ∞`). -/
theorem isPNuclearHolomorphic_iff_isPIntegralHolomorphic_of_finiteDimensional
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    IsPNuclearHolomorphic p f ↔ IsPIntegralHolomorphic p f := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [isPNuclearHolomorphic_iff_linearization, isPIntegralHolomorphic_iff_linearization]
  exact ⟨fun h ↦ h.isPIntegralOperator hp, fun h ↦ h.isPNuclearOperator_of_finiteDimensional hp⟩

/-- Corollary 3.15(2) (finite-dimensional target isometric norm equality): when `F` is
finite-dimensional, `ν_p^{H^∞}(f) = ι_p^{H^∞}(f)` (`1 ≤ p < ∞`). -/
theorem pNuclearHolomorphicNorm_eq_pIntegralHolomorphicNorm_of_finiteDimensional
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    pNuclearHolomorphicNorm p f = pIntegralHolomorphicNorm p f := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization,
    pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization]
  by_cases hf : (linearization (U := U) f).IsPIntegralOperator p
  · exact ContinuousLinearMap.pNuclearNorm_eq_pIntegralNorm_of_finiteDimensional hp hf
  · have hnf : ¬ (linearization (U := U) f).IsPNuclearOperator p :=
      fun h ↦ hf (h.isPIntegralOperator hp)
    have hemp₁ : {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
        (B : geometricPredual U →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
        linearization (U := U) f = A.comp ((lp.diagInftyToLp p lam).comp B) ∧
          r = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨l, A, B, h, -⟩; exact hnf ⟨l, A, B, h⟩
    have hemp₂ : {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ)
        (T : MeasureTheory.Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
        (B : geometricPredual U →L[ℂ] MeasureTheory.Lp ℂ ∞ μ),
        (NormedSpace.inclusionInDoubleDual ℂ F).comp (linearization (U := U) f) =
          T.comp ((MeasureTheory.Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖T‖ * ‖B‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Ω, mΩ, μ, hμ, T, B, h, -⟩; exact hf ⟨Ω, mΩ, μ, hμ, T, B, h⟩
    rw [ContinuousLinearMap.pNuclearNorm_def, hemp₁, Real.sInf_empty,
      ContinuousLinearMap.pIntegralNorm_def, hemp₂, Real.sInf_empty]

/-! ### Section 3.4: Separation of `H^∞_k` and `H^∞_w` from Composition Ideals (Example 3.16) -/

private noncomputable def c0Submodule : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) ∞) :=
  (Submodule.span ℂ
    (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) ∞ n (1 : ℂ)))).topologicalClosure

private instance : CompleteSpace c0Submodule :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private lemma c0Submodule_tendsto_zero (y : c0Submodule) :
    Tendsto (fun n : ℕ ↦ y.1 n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu_span, huy⟩ := Metric.mem_closure_iff.1 y.2 (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at huy
  have hfin : ∃ N : ℕ, ∀ n ≥ N, u n = 0 := by
    refine Submodule.span_induction (p := fun w _ ↦ ∃ N : ℕ, ∀ n ≥ N, w n = 0) ?_ ?_ ?_ ?_ hu_span
    · rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, fun n hn ↦ by simp [lp.single_apply, show n ≠ k by omega]⟩
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro w₁ w₂ _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      exact ⟨max N₁ N₂, fun n hn ↦ by simp [hN₁ n (le_of_max_le_left hn),
        hN₂ n (le_of_max_le_right hn)]⟩
    · rintro c w _ ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
  obtain ⟨N, hN⟩ := hfin
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  calc ‖y.1 n‖ = ‖(y.1 - u) n‖ := by simp [hN n hn]
    _ ≤ ‖y.1 - u‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (y.1 - u) n
    _ < ε / 2 := huy
    _ < ε := half_lt_self hε

private noncomputable def geomSeqInfty (z : ℂ) : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun n : ℕ ↦ if ‖z‖ ≤ 1 then z ^ (n + 1) else 0, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs with hz
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
    · simp⟩⟩

private noncomputable def geomTrunc (N : ℕ) (z : ℂ) : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ∑ n ∈ Finset.range N, (z ^ (n + 1)) • lp.single (E := fun _ : ℕ ↦ ℂ) ∞ n (1 : ℂ)

private lemma geomTrunc_mem_c0 (N : ℕ) (z : ℂ) : geomTrunc N z ∈ c0Submodule :=
  Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

private lemma norm_geomSeqInfty_sub_geomTrunc {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    ‖geomSeqInfty z - geomTrunc N z‖ ≤ ‖z‖ ^ (N + 1) := by
  refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, geomSeqInfty, hz, ↓reduceIte, geomTrunc, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hnk; simp [hnk]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.2 hk))
  · have hzero : ∀ n ∈ Finset.range N,
        z ^ (n + 1) * Pi.single (M := fun _ : ℕ ↦ ℂ) n (1 : ℂ) k = 0 := by
      intro n hn
      have hne : k ≠ n := by have := Finset.mem_range.1 hn; omega
      simp [hne]
    rw [Finset.sum_eq_zero hzero, sub_zero, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg z) hz (by omega)

private lemma geomSeqInfty_mem_c0 {z : ℂ} (hz : ‖z‖ < 1) : geomSeqInfty z ∈ c0Submodule := by
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
    (Eventually.of_forall fun N ↦ geomTrunc_mem_c0 N z)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hz
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖geomSeqInfty z - geomTrunc m z‖
      ≤ ‖z‖ ^ (m + 1) := norm_geomSeqInfty_sub_geomTrunc hz.le m
    _ ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
    _ < ε := hN

private lemma pow_succ_sub_sub_mul_norm_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1) - (a - b) * ((n + 1 : ℂ) * b ^ n)‖ ≤
      ‖a - b‖ ^ 2 * ((n * (n + 1) : ℝ) * r ^ (n - 1)) := by
  have hr0 : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    have hid : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) -
        (a - b) * (((n + 1 : ℕ) + 1 : ℂ) * b ^ (n + 1)) =
        a * (a ^ (n + 1) - b ^ (n + 1) - (a - b) * ((n + 1 : ℂ) * b ^ n)) +
          (a - b) ^ 2 * ((n + 1 : ℂ) * b ^ n) := by
      push_cast; ring
    have h1 : ‖a * (a ^ (n + 1) - b ^ (n + 1) - (a - b) * ((n + 1 : ℂ) * b ^ n))‖ ≤
        ‖a - b‖ ^ 2 * ((n * (n + 1) : ℝ) * r ^ n) := by
      rw [norm_mul]
      calc ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1) - (a - b) * ((n + 1 : ℂ) * b ^ n)‖
          ≤ r * (‖a - b‖ ^ 2 * ((n * (n + 1) : ℝ) * r ^ (n - 1))) :=
            mul_le_mul ha ih (norm_nonneg _) hr0
        _ = ‖a - b‖ ^ 2 * ((n * (n + 1) : ℝ) * (r * r ^ (n - 1))) := by ring
        _ = ‖a - b‖ ^ 2 * ((n * (n + 1) : ℝ) * r ^ n) := by
            cases n with
            | zero => simp
            | succ m =>
              have hpow : r * r ^ m = r ^ (m + 1) := (pow_succ' r m).symm
              simp only [Nat.add_sub_cancel, hpow]
    have h2 : ‖(a - b) ^ 2 * ((n + 1 : ℂ) * b ^ n)‖ ≤
        ‖a - b‖ ^ 2 * ((n + 1 : ℝ) * r ^ n) := by
      rw [norm_mul, norm_pow, norm_mul, norm_pow,
        show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
    rw [hid]
    calc ‖a * (a ^ (n + 1) - b ^ (n + 1) - (a - b) * ((n + 1 : ℂ) * b ^ n)) +
            (a - b) ^ 2 * ((n + 1 : ℂ) * b ^ n)‖
        ≤ ‖a * (a ^ (n + 1) - b ^ (n + 1) - (a - b) * ((n + 1 : ℂ) * b ^ n))‖ +
            ‖(a - b) ^ 2 * ((n + 1 : ℂ) * b ^ n)‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ ^ 2 * ((n * (n + 1) : ℝ) * r ^ n) +
            ‖a - b‖ ^ 2 * ((n + 1 : ℝ) * r ^ n) := add_le_add h1 h2
      _ = ‖a - b‖ ^ 2 * (((n : ℝ) + 1) ^ 2 * r ^ n) := by ring
      _ ≤ ‖a - b‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * r ^ n) := by
          push_cast
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          gcongr
          linarith

private lemma summable_nat_mul_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n * (n + 1) : ℝ) * r ^ (n - 1))) := by
  have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * r ^ n) := by
    have hpos : ∀ n : ℕ, 0 ≤ ((n + 1 : ℝ) ^ 2) * r ^ n := fun n ↦ by positivity
    refine summable_of_ratio_norm_eventually_le (r := (r + 1) / 2) (by linarith) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (1 - r))
    refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (hpos n), Real.norm_of_nonneg (hpos (n + 1))]
    have hstep : ((n + 1 + 1 : ℝ) ^ 2) * r ^ (n + 1) =
        (((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 * r) * (((n + 1 : ℝ) ^ 2) * r ^ n) := by
      rw [pow_succ r n]
      have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
      ring
    push_cast at hstep ⊢
    rw [hstep]
    refine mul_le_mul_of_nonneg_right ?_ (hpos n)
    have hratio : (n + 2 : ℝ) / (n + 1 : ℝ) ≤ 1 + 1 / (n + 1 : ℝ) := by
      rw [one_add_div (by positivity)]; exact le_of_eq (by ring)
    have hsmall : 1 / (n + 1 : ℝ) ≤ (1 - r) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (4 : ℝ) < (n : ℝ) * (1 - r) := by
        have := (div_lt_iff₀ (by linarith)).1 hN
        have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
        nlinarith
      linarith
    have hsq : ((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 ≤ (1 + (1 - r) / 4) ^ 2 := by
      gcongr
      linarith
    nlinarith [sq_nonneg (1 - r)]
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (h1.mul_left 2)
  simp only [Nat.add_sub_cancel]
  push_cast
  have hquad : ((n + 1 : ℝ) * (n + 1 + 1)) ≤ 2 * (n + 1 : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc ((n + 1 : ℝ) * (n + 1 + 1)) * r ^ n
      ≤ (2 * (n + 1 : ℝ) ^ 2) * r ^ n := by gcongr
    _ = 2 * ((n + 1 : ℝ) ^ 2 * r ^ n) := by ring

private noncomputable def geomDerivSeq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    lp (fun _ : ℕ ↦ ℂ) ∞ :=
  let B : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) * r ^ n)
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * r ^ n)) := by
    have h := (summable_nat_add_iff 1).2 (summable_nat_mul_succ_mul_pow hr0 hr1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h
    simp only [Nat.add_sub_cancel]
    push_cast
    have hm : (n + 1 : ℝ) ≤ (n + 1 : ℝ) * (n + 1 + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    gcongr
  ⟨fun n : ℕ ↦ ((n + 1 : ℂ) * z ^ n), memℓp_infty ⟨B, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [norm_mul, norm_pow, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (n + 1 : ℝ) * ‖z‖ ^ n ≤ (n + 1 : ℝ) * r ^ n := by gcongr
      _ ≤ B := hsum.le_tsum n (fun k _ ↦ by positivity)⟩⟩

private lemma hasFDerivAt_geomSeqInfty {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ D : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞, HasFDerivAt geomSeqInfty D z := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hzr : ‖z‖ ≤ r := by dsimp only [r]; linarith
  let v := geomDerivSeq r hr0 hr1 hzr
  refine ⟨(ContinuousLinearMap.id ℂ ℂ).smulRight v, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := ∑' n : ℕ, ((n * (n + 1) : ℝ) * r ^ (n - 1))
  have hC : Summable (fun n : ℕ ↦ ((n * (n + 1) : ℝ) * r ^ (n - 1))) :=
    summable_nat_mul_succ_mul_pow hr0 hr1
  have hC0 : 0 ≤ C := tsum_nonneg fun n ↦ by positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fun h : ℂ ↦ z + h) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hmem0 : (fun h : ℂ ↦ z + h) 0 ∈ Metric.ball (0 : ℂ) r := by
    simpa [mem_ball_zero_iff] using (show ‖z‖ < r by dsimp only [r]; linarith)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.nhds_basis_ball.mem_iff.1 (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0))
  let ρ : ℝ := min δ (c / (C + 1))
  have hρ : 0 < ρ := lt_min hδ_pos (div_pos hc (by positivity))
  refine Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hzh_r : ‖z + h‖ ≤ r := by
    have hhδ : h ∈ Metric.ball (0 : ℂ) δ :=
      mem_ball_zero_iff.2 (hh.trans_le (min_le_left _ _))
    exact (mem_ball_zero_iff.1 (hδ_ball hhδ)).le
  have hzh1 : ‖z + h‖ ≤ 1 := hzh_r.trans hr1.le
  have hz1 : ‖z‖ ≤ 1 := hz.le
  have hbound : ‖geomSeqInfty (z + h) - geomSeqInfty z -
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v) h‖ ≤ C * ‖h‖ ^ 2 := by
    refine lp.norm_le_of_forall_le (by positivity) fun n ↦ ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, geomSeqInfty, hzh1, hz1, ↓reduceIte,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v, geomDerivSeq]
    have hsub : (z + h) - z = h := add_sub_cancel_left z h
    calc ‖(z + h) ^ (n + 1) - z ^ (n + 1) - h * ((n + 1 : ℂ) * z ^ n)‖
        ≤ ‖h‖ ^ 2 * ((n * (n + 1) : ℝ) * r ^ (n - 1)) := by
          simpa only [hsub] using pow_succ_sub_sub_mul_norm_le hzh_r hzr n
      _ ≤ ‖h‖ ^ 2 * C := by
          gcongr
          exact hC.le_tsum n (fun k _ ↦ by positivity)
      _ = C * ‖h‖ ^ 2 := mul_comm _ _
  calc ‖geomSeqInfty (z + h) - geomSeqInfty z -
          ((ContinuousLinearMap.id ℂ ℂ).smulRight v) h‖
      ≤ C * ‖h‖ ^ 2 := hbound
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hhc : ‖h‖ ≤ c / (C + 1) := hh.le.trans (min_le_right _ _)
        calc C * ‖h‖ ≤ C * (c / (C + 1)) := by gcongr
          _ ≤ (C + 1) * (c / (C + 1)) := by gcongr; linarith
          _ = c := mul_div_cancel₀ c (by positivity)

private noncomputable def example316Fn (z : ℂ) : c0Submodule := by
  classical
  exact if hz : z ∈ Metric.ball (0 : ℂ) 1 then
    ⟨geomSeqInfty z, geomSeqInfty_mem_c0 (mem_ball_zero_iff.1 hz)⟩
  else 0

private lemma example316Fn_coe {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (example316Fn z : lp (fun _ : ℕ ↦ ℂ) ∞) = geomSeqInfty z := by
  classical
  simp only [example316Fn, hz, ↓reduceDIte]

private lemma differentiableOn_example316Fn :
    DifferentiableOn ℂ example316Fn
      (⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ : Opens ℂ) := by
  intro z hz
  have hzU : z ∈ Metric.ball (0 : ℂ) 1 := hz
  obtain ⟨D, hD⟩ := hasFDerivAt_geomSeqInfty (mem_ball_zero_iff.1 hzU)
  have hsl : Tendsto (fun t : ℂ ↦ t⁻¹ • (geomSeqInfty (z + t) - geomSeqInfty z))
      (𝓝[≠] 0) (𝓝 (D 1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlittle :=
      Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD) (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds hlittle, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := Set.mem_compl_singleton_iff.1 ht0
    have hDt : D t = t • D 1 := by
      simpa [smul_eq_mul] using map_smul D t (1 : ℂ)
    rw [dist_eq_norm]
    calc ‖t⁻¹ • (geomSeqInfty (z + t) - geomSeqInfty z) - D 1‖
        = ‖t⁻¹ • (geomSeqInfty (z + t) - geomSeqInfty z - D t)‖ := by
          rw [hDt, smul_sub t⁻¹ _ (t • D 1), inv_smul_smul₀ ht0']
      _ = ‖t‖⁻¹ * ‖geomSeqInfty (z + t) - geomSeqInfty z - D t‖ := by
          rw [norm_smul, norm_inv]
      _ ≤ ‖t‖⁻¹ * ((ε / 2) * ‖t‖) := by gcongr
      _ = ‖t‖⁻¹ * (‖t‖ * (ε / 2)) := by ring
      _ = ε / 2 := inv_mul_cancel_left₀ (norm_ne_zero_iff.2 ht0') (ε / 2)
      _ < ε := half_lt_self hε
  have hev_mem : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      t⁻¹ • (geomSeqInfty (z + t) - geomSeqInfty z) ∈ c0Submodule := by
    have hcont : ContinuousAt (fun t : ℂ ↦ z + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hmem0 : (fun t : ℂ ↦ z + t) 0 ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using hzU
    have hnhds : {t : ℂ | z + t ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝[≠] 0 :=
      nhdsWithin_le_nhds (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0))
    filter_upwards [hnhds] with t ht
    exact c0Submodule.smul_mem t⁻¹
      (c0Submodule.sub_mem (geomSeqInfty_mem_c0 (mem_ball_zero_iff.1 ht))
        (geomSeqInfty_mem_c0 (mem_ball_zero_iff.1 hzU)))
  have hD1_mem : D 1 ∈ c0Submodule :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsl hev_mem
  let D' : ℂ →L[ℂ] c0Submodule :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight ⟨D 1, hD1_mem⟩
  have hfderiv_amb : HasFDerivAt example316Fn D' z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hlittle := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD) hε
    have hcont : ContinuousAt (fun h : ℂ ↦ z + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hmem0 : (fun h : ℂ ↦ z + h) 0 ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using hzU
    have hnhds : {h : ℂ | z + h ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝 0 :=
      hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0)
    filter_upwards [hlittle, hnhds] with h hh_lit hh_ball
    have hsub_eq : ((example316Fn (z + h) - example316Fn z - D' h : c0Submodule) :
        lp (fun _ : ℕ ↦ ℂ) ∞) =
        geomSeqInfty (z + h) - geomSeqInfty z - D h := by
      have hDh : D h = h • D 1 := by
        simpa [smul_eq_mul] using map_smul D h (1 : ℂ)
      simp only [Submodule.coe_sub, example316Fn_coe hh_ball, example316Fn_coe hzU, D',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
        Submodule.coe_smul, hDh]
    rw [← Submodule.norm_coe, hsub_eq]
    exact hh_lit
  exact hfderiv_amb.differentiableAt.differentiableWithinAt

/-- Example 3.16: the bounded holomorphic mapping `f(z) = (z^{n+1})_{n ≥ 0}` from the open unit
disc `𝔻 ⊆ ℂ` into `c_0` belongs to `H^∞_k(𝔻, c_0)` (and hence `H^∞_w(𝔻, c_0)`), yet fails to
belong to `H^∞_W(𝔻, c_0) = W ∘ H^∞(𝔻, c_0)` or `H^∞_K(𝔻, c_0) = K ∘ H^∞(𝔻, c_0)`.
Consequently, `H^∞_k ≠ K ∘ H^∞` and `H^∞_w ≠ W ∘ H^∞`. -/
private noncomputable def example316Map :
    boundedHolomorphicFunctions c0Submodule ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ :=
  BoundedHolomorphicFunctions.of ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
    example316Fn differentiableOn_example316Fn 1 fun z hz ↦ by
      change ‖(example316Fn z : lp (fun _ : ℕ ↦ ℂ) ∞)‖ ≤ 1
      rw [example316Fn_coe hz]
      refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
      simp only [geomSeqInfty, hz1, ↓reduceIte, norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz1

private lemma example316Map_mem_locallyCompact :
    example316Map ∈ locallyCompactBoundedHolomorphicIdeal.{0}.component ℂ c0Submodule
      ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ := by
  let U : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  refine isLocallyCompactHolomorphic_iff_totallyBounded.2
    ⟨differentiableOn_extend example316Map, fun z₀ hz₀ ↦ ?_⟩
  have hz₀' : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_nonneg : 0 ≤ r := by dsimp only [r]; positivity
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]; dsimp only [r]; linarith
  refine ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball.mem_nhds hz₀_ball,
    Metric.ball_subset_ball hr_lt.le, ?_⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) hr_lt
  let truncSub (w : ℂ) : c0Submodule := ⟨geomTrunc N w, geomTrunc_mem_c0 N w⟩
  have hcont_trunc : Continuous truncSub := by
    rw [continuous_induced_rng]
    dsimp only [truncSub, geomTrunc]
    fun_prop
  have hcomp_img : IsCompact (truncSub '' Metric.closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).image hcont_trunc
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 hcomp_img.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨z, hz_ball, rfl⟩
  have hzU : z ∈ U := Metric.ball_subset_ball hr_lt.le hz_ball
  have hz_closed : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hz_ball
  obtain ⟨y, hyt, hy_ball⟩ := mem_iUnion₂.1 (ht_cov ⟨z, hz_closed, rfl⟩)
  refine mem_iUnion₂.2 ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  have hext : extend example316Map z = (example316Map : U →ᵇ c0Submodule) ⟨z, hzU⟩ :=
    extend_apply example316Map ⟨z, hzU⟩
  have hnorm_trunc : dist (extend example316Map z) (truncSub z) < ε / 2 := by
    rw [dist_eq_norm, hext]
    change ‖(((example316Map : U →ᵇ c0Submodule) ⟨z, hzU⟩ : c0Submodule) :
      lp (fun _ : ℕ ↦ ℂ) ∞) - geomTrunc N z‖ < ε / 2
    have hval : (((example316Map : U →ᵇ c0Submodule) ⟨z, hzU⟩ : c0Submodule) :
        lp (fun _ : ℕ ↦ ℂ) ∞) = geomSeqInfty z := by
      rw [example316Map, BoundedHolomorphicFunctions.of_apply]
      exact example316Fn_coe hzU
    rw [hval]
    have hz_r : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz_ball).le
    calc ‖geomSeqInfty z - geomTrunc N z‖
        ≤ ‖z‖ ^ (N + 1) := norm_geomSeqInfty_sub_geomTrunc (hz_r.trans hr_lt.le) N
      _ ≤ r ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg z) hz_r _
      _ ≤ r ^ N := pow_le_pow_of_le_one hr_nonneg hr_lt.le (by omega)
      _ < ε / 2 := hN
  calc dist (extend example316Map z) y
      ≤ dist (extend example316Map z) (truncSub z) + dist (truncSub z) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_trunc hy_ball
    _ = ε := add_halves ε

private lemma example316Map_notMem_weaklyCompact :
    example316Map ∉ weaklyCompactBoundedHolomorphicIdeal.{0}.component ℂ c0Submodule
      ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ := by
  intro hwc
  let U : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  change IsWeaklyCompactSet (Set.range (example316Map : U →ᵇ c0Submodule)) at hwc
  let r (k : ℕ) : ℂ := ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hr_ball (k : ℕ) : r k ∈ U := by
    rw [Opens.mem_mk, mem_ball_zero_iff]
    dsimp only [r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    constructor <;> linarith
  obtain ⟨y₀, σ, hσ, hlim⟩ := isWeaklyCompactSet_iff_forall_tendsto_subseq.1 hwc
    (fun k ↦ (example316Map : U →ᵇ c0Submodule) ⟨r k, hr_ball k⟩)
    (fun k ↦ ⟨⟨r k, hr_ball k⟩, rfl⟩)
  have hy₀_coord (n : ℕ) : y₀.1 n = 1 := by
    let coordN : StrongDual ℂ c0Submodule :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n).comp (c0Submodule.subtypeL)
    have hlim_n : Tendsto (fun k ↦ coordN ((example316Map : U →ᵇ c0Submodule)
        ⟨r (σ k), hr_ball (σ k)⟩)) atTop (𝓝 (coordN y₀)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℂ c0Submodule).flip coordN).tendsto
        (toWeakSpace ℂ c0Submodule y₀)).comp hlim
    have hlim_pow : Tendsto (fun k ↦ r (σ k) ^ (n + 1)) atTop (𝓝 (1 : ℂ)) := by
      have hr_tendsto : Tendsto r atTop (𝓝 (1 : ℂ)) := by
        have hreal : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
          have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have h2' : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            refine h2.congr fun k ↦ ?_
            push_cast; ring_nf
          simpa using tendsto_const_nhds.sub h2'
        simpa [r, Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hreal
      simpa using ((hr_tendsto.comp hσ.tendsto_atTop).pow (n + 1))
    have hcoord_eq (k : ℕ) :
        coordN ((example316Map : U →ᵇ c0Submodule) ⟨r (σ k), hr_ball (σ k)⟩) =
          r (σ k) ^ (n + 1) := by
      have h1 : ‖r (σ k)‖ ≤ 1 := (mem_ball_zero_iff.1 (hr_ball (σ k))).le
      have hval : (((example316Map : U →ᵇ c0Submodule) ⟨r (σ k), hr_ball (σ k)⟩ : c0Submodule) :
          lp (fun _ : ℕ ↦ ℂ) ∞) = geomSeqInfty (r (σ k)) := by
        rw [example316Map, BoundedHolomorphicFunctions.of_apply]
        exact example316Fn_coe (hr_ball (σ k))
      simp only [coordN, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, hval, geomSeqInfty, h1, ↓reduceIte]
      rfl
    simp_rw [hcoord_eq] at hlim_n
    exact tendsto_nhds_unique hlim_n hlim_pow
  have hzero := c0Submodule_tendsto_zero y₀
  simp_rw [hy₀_coord] at hzero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

private noncomputable def uliftDownComplex : ULift.{u} ℂ →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := ULift.down
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  cont := continuous_uliftDown

private noncomputable def uliftUpC0 : c0Submodule →L[ℂ] ULift.{u} c0Submodule where
  toLinearMap :=
    { toFun := ULift.up
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  cont := continuous_uliftUp

private noncomputable def uliftDownC0 : ULift.{u} c0Submodule →L[ℂ] c0Submodule where
  toLinearMap :=
    { toFun := ULift.down
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  cont := continuous_uliftDown

private lemma mapsTo_uliftDownComplex_ball :
    Set.MapsTo uliftDownComplex.{u}
      (⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩ : Opens (ULift.{u} ℂ))
      (⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ : Opens ℂ) := by
  intro z hz
  simpa [uliftDownComplex] using hz

private noncomputable def example316MapULift :
    boundedHolomorphicFunctions (ULift.{u} c0Submodule)
      ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩ :=
  postcomp uliftUpC0.{u}
    (compHolomorphic uliftDownComplex.{u} uliftDownComplex.{u}.differentiable.differentiableOn
      mapsTo_uliftDownComplex_ball.{u} example316Map)

private lemma example316MapULift_mem_locallyCompact :
    example316MapULift.{u} ∈ locallyCompactBoundedHolomorphicIdeal.{u}.component
      (ULift.{u} ℂ) (ULift.{u} c0Submodule)
      ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩ := by
  let Uu : Opens (ULift.{u} ℂ) := ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩
  refine ⟨differentiableOn_extend example316MapULift.{u}, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨W, hW, hWU, hcomp⟩ :=
    example316Map_mem_locallyCompact.2 z₀.down (mapsTo_uliftDownComplex_ball.{u} hz₀)
  refine ⟨(Uu : Set (ULift.{u} ℂ)) ∩ uliftDownComplex.{u} ⁻¹' W,
    Filter.inter_mem (Uu.isOpen.mem_nhds hz₀) (uliftDownComplex.{u}.continuous.continuousAt hW),
    Set.inter_subset_left, ?_⟩
  have hK : IsCompact (uliftUpC0.{u} '' closure (extend example316Map '' W)) :=
    hcomp.image uliftUpC0.{u}.continuous
  have hsub : extend example316MapULift.{u} ''
      ((Uu : Set (ULift.{u} ℂ)) ∩ uliftDownComplex.{u} ⁻¹' W) ⊆
      uliftUpC0.{u} '' closure (extend example316Map '' W) := by
    rintro _ ⟨z, ⟨hzU, hzW⟩, rfl⟩
    refine ⟨extend example316Map z.down, subset_closure ⟨z.down, hzW, rfl⟩, ?_⟩
    rw [extend_apply example316MapULift.{u} ⟨z, hzU⟩,
      extend_apply example316Map ⟨z.down, hWU hzW⟩]
    simp [example316MapULift, BoundedHolomorphicFunctions.postcomp_apply, compHolomorphic_apply,
      uliftDownComplex]
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

private lemma example316MapULift_notMem_weaklyCompact :
    example316MapULift.{u} ∉ weaklyCompactBoundedHolomorphicIdeal.{u}.component
      (ULift.{u} ℂ) (ULift.{u} c0Submodule)
      ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩ := by
  intro hwc
  apply example316Map_notMem_weaklyCompact
  let Uu : Opens (ULift.{u} ℂ) := ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩
  let U₀ : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  change IsWeaklyCompactSet (Set.range (example316MapULift.{u} : Uu →ᵇ ULift.{u} c0Submodule))
    at hwc
  change IsWeaklyCompactSet (Set.range (example316Map : U₀ →ᵇ c0Submodule))
  rw [isWeaklyCompactSet_iff_forall_tendsto_subseq] at hwc ⊢
  intro seq hseq
  have hlift : ∀ n, ULift.up.{u} (seq n) ∈
      Set.range (example316MapULift.{u} : Uu →ᵇ ULift.{u} c0Submodule) := by
    intro n
    obtain ⟨w, hw⟩ := hseq n
    have hwU : ULift.up.{u} w.1 ∈ Uu := by
      rw [Opens.mem_mk, mem_ball_zero_iff]
      exact mem_ball_zero_iff.1 w.2
    refine ⟨⟨ULift.up.{u} w.1, hwU⟩, ?_⟩
    simp only [example316MapULift, BoundedHolomorphicFunctions.postcomp_apply,
      compHolomorphic_apply, uliftUpC0, uliftDownComplex, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg ULift.up hw
  obtain ⟨y₀, σ, hσ, hlim⟩ := hwc (fun n ↦ ULift.up.{u} (seq n)) hlift
  refine ⟨y₀.down, σ, hσ, ?_⟩
  exact ((WeakSpace.map uliftDownC0.{u}).continuous.tendsto
    (toWeakSpace ℂ (ULift.{u} c0Submodule) y₀)).comp hlim

/-- Example 3.16 (`H^∞_k ≠ H^∞_K`): the bounded-holomorphic ideal of locally compact
holomorphic mappings is strictly larger than the compact range ideal `H^∞_K = K ∘ H^∞`. -/
theorem locallyCompactBoundedHolomorphicIdeal_ne_compact :
    locallyCompactBoundedHolomorphicIdeal.{u} ≠ compactBoundedHolomorphicIdeal.{u} := by
  intro heq
  have hmem : example316MapULift.{u} ∈ compactBoundedHolomorphicIdeal.{u}.component
      (ULift.{u} ℂ) (ULift.{u} c0Submodule)
      ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩ :=
    heq ▸ example316MapULift_mem_locallyCompact.{u}
  exact example316MapULift_notMem_weaklyCompact.{u}
    (rangeBoundedHolomorphicIdeal_inclusions.{u}.2.2.1 (ULift.{u} ℂ) (ULift.{u} c0Submodule) _ hmem)

/-- Example 3.16 (`H^∞_k ≠ K ∘ H^∞`): direct composition-ideal form. -/
theorem locallyCompactBoundedHolomorphicIdeal_ne_comp_compact :
    locallyCompactBoundedHolomorphicIdeal.{u} ≠
      compBoundedHolomorphicIdeal ContinuousLinearMap.compactIdeal.{u} := by
  rw [← compactBoundedHolomorphicIdeal_eq_comp]
  exact locallyCompactBoundedHolomorphicIdeal_ne_compact.{u}

/-- Example 3.16 (`H^∞_w ≠ H^∞_W`): the bounded-holomorphic ideal of locally weakly compact
holomorphic mappings is strictly larger than the weakly compact range ideal `H^∞_W = W ∘ H^∞`. -/
theorem locallyWeaklyCompactBoundedHolomorphicIdeal_ne_weaklyCompact :
    locallyWeaklyCompactBoundedHolomorphicIdeal.{u} ≠
      weaklyCompactBoundedHolomorphicIdeal.{u} := by
  intro heq
  have hmem : example316MapULift.{u} ∈ weaklyCompactBoundedHolomorphicIdeal.{u}.component
      (ULift.{u} ℂ) (ULift.{u} c0Submodule)
      ⟨Metric.ball (0 : ULift.{u} ℂ) 1, Metric.isOpen_ball⟩ :=
    heq ▸ (IsLocallyCompactHolomorphic.isLocallyWeaklyCompactHolomorphic
      example316MapULift_mem_locallyCompact.{u})
  exact example316MapULift_notMem_weaklyCompact.{u} hmem

/-- Example 3.16 (`H^∞_w ≠ W ∘ H^∞`): direct composition-ideal form. -/
theorem locallyWeaklyCompactBoundedHolomorphicIdeal_ne_comp_weaklyCompact :
    locallyWeaklyCompactBoundedHolomorphicIdeal.{u} ≠
      compBoundedHolomorphicIdeal ContinuousLinearMap.weaklyCompactIdeal.{u} := by
  rw [← weaklyCompactBoundedHolomorphicIdeal_eq_comp]
  exact locallyWeaklyCompactBoundedHolomorphicIdeal_ne_weaklyCompact.{u}

/-- Unconditional non-degenerate witness for `p`-nuclear and `p`-integral bounded holomorphic
mappings (`1 ≤ p < ∞`): on the open unit disc `U = ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩`,
the identity map `idDisc` is nonzero with `‖idDisc‖ = 1`, belongs to `N_p^{H^∞}(U, ℂ)` and
`I_p^{H^∞}(U, ℂ)`, and satisfies `ν_p^{H^∞}(idDisc) = 1` and `ι_p^{H^∞}(idDisc) = 1`. -/
theorem pNuclearHolomorphic_nonvacuity_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    let U : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
    let idDisc : boundedHolomorphicFunctions ℂ U :=
      BoundedHolomorphicFunctions.of U id differentiableOn_id 1
        (fun _ hz ↦ (mem_ball_zero_iff.1 hz).le)
    idDisc ≠ 0 ∧
      ‖idDisc‖ = 1 ∧
      IsPNuclearHolomorphic p idDisc ∧
      pNuclearHolomorphicNorm p idDisc = 1 ∧
      IsPIntegralHolomorphic p idDisc ∧
      pIntegralHolomorphicNorm p idDisc = 1 := by
  intro U idDisc
  obtain ⟨hne, hnorm, -, -⟩ := compBoundedHolomorphicIdeal_nonvacuity_witness
  have hlin_eq : linearization (U := U) idDisc =
      (ContinuousLinearMap.id ℂ ℂ).comp (linearization (U := U) idDisc) := by
    ext γ; simp
  have hlin_nuc : (linearization (U := U) idDisc).IsPNuclearOperator p := by
    rw [hlin_eq]
    exact (ContinuousLinearMap.id_complex_isPNuclearOperator p).comp_clm
      (linearization (U := U) idDisc)
  have hnuc : IsPNuclearHolomorphic p idDisc :=
    (isPNuclearHolomorphic_iff_linearization p idDisc).2 hlin_nuc
  have hint : IsPIntegralHolomorphic p idDisc :=
    (isPIntegralHolomorphic_iff_linearization p idDisc).2 (hlin_nuc.isPIntegralOperator hp)
  have hlin_norm : ‖linearization (U := U) idDisc‖ = 1 := by
    rw [norm_linearization, hnorm]
  have hnuc_le : pNuclearHolomorphicNorm p idDisc ≤ 1 := by
    rw [pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization]
    calc (linearization (U := U) idDisc).pNuclearNorm p
        = ((ContinuousLinearMap.id ℂ ℂ).comp (linearization (U := U) idDisc)).pNuclearNorm p := by
          rw [← hlin_eq]
      _ ≤ ‖ContinuousLinearMap.id ℂ ℂ‖ * (ContinuousLinearMap.id ℂ ℂ).pNuclearNorm p *
            ‖linearization (U := U) idDisc‖ :=
          ContinuousLinearMap.pNuclearNorm_comp_le (ContinuousLinearMap.id ℂ ℂ)
            (ContinuousLinearMap.id_complex_isPNuclearOperator p) (linearization (U := U) idDisc)
      _ ≤ 1 * 1 * 1 := by
          rw [ContinuousLinearMap.pNuclearNorm_id_complex p, hlin_norm]
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = 1 := by ring
  have hint_ge : 1 ≤ pIntegralHolomorphicNorm p idDisc := by
    rw [← hnorm, pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization,
      ← norm_linearization idDisc]
    exact ContinuousLinearMap.norm_le_pIntegralNorm (hlin_nuc.isPIntegralOperator hp)
  have hint_le_nuc : pIntegralHolomorphicNorm p idDisc ≤ pNuclearHolomorphicNorm p idDisc :=
    pIntegralHolomorphicNorm_le_pNuclearHolomorphicNorm p hp hnuc
  refine ⟨hne, hnorm, hnuc, by linarith, hint, by linarith⟩

end Papers.arxiv_2209_02956

end
