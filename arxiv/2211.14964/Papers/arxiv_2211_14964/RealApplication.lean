module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2211_14964.Historical
public import Papers.arxiv_2211_14964.Measure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Section 4.1: Application to `X = ℝ` and Identification with Lebesgue Integration

This module formalizes Subsection 4.1 (`Application to X = ℝ`, lines 2276–2378) of Adriaan de
Clercq, *The Daniell Integral: Integration without measure* (`arXiv:2211.14964v1`), under standard
Lean axioms:

* The initial lattice `compactSupportContSet` / `compactSupportContERealSet` of continuous
  compactly supported functions on `ℝ` and the compact-support Riemann integral
  `ccRiemannIntegralReal` / `ccRiemannIntegral` (`ccRiemannIntegral_eq_darbouxIntegral`,
  `ccRiemannIntegral_eq_intervalIntegral`, `ccRiemannIntegral_eq_integral`).
* Order continuity at zero for decreasing sequences in `compactSupportContSet` via Dini's theorem
  (`tendsto_ccRiemannIntegral_zero_of_dec`), proving `isIIntegral_ccRiemannIntegral` and Stone's
  condition `erealIndicator_univ_inf_mem_compactSupportContERealSet`.
* The explicit piecewise-linear tent sequence `openIntervalTent` (`\label{eqn:borel_incr}`)
  increasing to `χ_{(a, b)}` with explicit sub-integral evaluation summing to
  `(b - a) * (1 - 1 / (2 * n))`, Borel `σ`-algebra containment
  `borel_le_ccDaniellMeasurableSpace`, and coincidence with `volume` on Borel sets
  `ccDaniellMeasure_eq_volume_of_borel`.
* Full identification of the resulting Daniell `σ`-algebra, measure, and integral on `ℝ` with the
  Lebesgue measurable sets, Lebesgue measure, and the Lebesgue integral
  (`daniellMeasurableSets_ccRiemannIntegral_eq`, `ccDaniellMeasurableSpace_eq`,
  `ccDaniellMeasure_eq_volume_of_nullMeasurableSet`, `ccDaniellMeasure_eq_completion`,
  `realToERealFn_mem_ccIntegrableClass_iff_integrable_volume`,
  `daniellIntegral_ccRiemannIntegral_eq_integral_volume`).

## Main declarations

* `Papers.«arxiv-2211.14964».compactSupportContSet`,
  `Papers.«arxiv-2211.14964».compactSupportContERealSet`,
  `Papers.«arxiv-2211.14964».isExtendedVectorLattice_compactSupportContERealSet`
* `Papers.«arxiv-2211.14964».ccRiemannIntegralReal`,
  `Papers.«arxiv-2211.14964».ccRiemannIntegral`,
  `Papers.«arxiv-2211.14964».tendsto_ccRiemannIntegral_zero_of_dec`,
  `Papers.«arxiv-2211.14964».isIIntegral_ccRiemannIntegral`,
  `Papers.«arxiv-2211.14964».erealIndicator_univ_inf_mem_compactSupportContERealSet`
* `Papers.«arxiv-2211.14964».openIntervalTent`,
  `Papers.«arxiv-2211.14964».openIntervalTentNat`,
  `Papers.«arxiv-2211.14964».tendstoInc_openIntervalTent`,
  `Papers.«arxiv-2211.14964».ccRiemannIntegral_openIntervalTent`,
  `Papers.«arxiv-2211.14964».borel_le_ccDaniellMeasurableSpace`,
  `Papers.«arxiv-2211.14964».ccDaniellMeasure_eq_volume_of_borel`
* `Papers.«arxiv-2211.14964».daniellMeasurableSets_ccRiemannIntegral_eq`,
  `Papers.«arxiv-2211.14964».ccDaniellMeasurableSpace_eq`,
  `Papers.«arxiv-2211.14964».ccDaniellMeasure_eq_volume_of_nullMeasurableSet`,
  `Papers.«arxiv-2211.14964».ccDaniellMeasure_eq_completion`,
  `Papers.«arxiv-2211.14964».realToERealFn_mem_ccIntegrableClass_iff_integrable_volume`,
  `Papers.«arxiv-2211.14964».daniellIntegral_ccRiemannIntegral_eq_integral_volume`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 2276–2378):
  `\label{eqn:borel_incr}`, `\label{fig:borel_incr}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

/-! ### Compactly supported continuous functions and the Riemann integral on `ℝ` -/

/-- The class `C_c(ℝ)` of continuous real-valued functions on `ℝ` with compact support. -/
def compactSupportContSet : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ HasCompactSupport f}

theorem compactSupportContSet_def :
    compactSupportContSet = {f : ℝ → ℝ | Continuous f ∧ HasCompactSupport f} := by rfl

@[simp, grind =] theorem mem_compactSupportContSet_iff {f : ℝ → ℝ} :
    f ∈ compactSupportContSet ↔ Continuous f ∧ HasCompactSupport f := by rfl

/-- The initial lattice `T₀` in `ℝ → EReal` of continuous compactly supported real functions. -/
def compactSupportContERealSet : Set (ℝ → EReal) :=
  realToERealFn '' compactSupportContSet

theorem compactSupportContERealSet_def :
    compactSupportContERealSet = realToERealFn '' compactSupportContSet := by rfl

@[simp, grind =] theorem mem_compactSupportContERealSet_iff {φ : ℝ → EReal} :
    φ ∈ compactSupportContERealSet ↔ ∃ f ∈ compactSupportContSet, realToERealFn f = φ := by rfl

private theorem hasCompactSupport_lattice {f g k : ℝ → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hk : ∀ x, f x = 0 → g x = 0 → k x = 0) :
    HasCompactSupport k := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.union hg.isCompact)
    fun x hx ↦ ?_
  by_cases hfx : f x = 0 <;> by_cases hgx : g x = 0
  · exact absurd (hk x hfx hgx) hx
  · exact Or.inr (subset_tsupport g hgx)
  all_goals exact Or.inl (subset_tsupport f hfx)

/-- The class `compactSupportContERealSet` is an extended vector lattice on `ℝ`. -/
theorem isExtendedVectorLattice_compactSupportContERealSet :
    IsExtendedVectorLattice compactSupportContERealSet :=
  isExtendedVectorLattice_image_realToERealFn ⟨continuous_zero, HasCompactSupport.zero⟩
    (fun _ _ hf hg ↦ ⟨hf.1.add hg.1, hf.2.add hg.2⟩)
    (fun _ _ hf ↦ ⟨continuous_const.smul hf.1, hf.2.smul_left⟩)
    (fun _ _ hf hg ↦ ⟨hf.1.sup hg.1, hasCompactSupport_lattice hf.2 hg.2
      fun _ hfx hgx ↦ by simp [hfx, hgx]⟩)
    (fun _ _ hf hg ↦ ⟨hf.1.inf hg.1, hasCompactSupport_lattice hf.2 hg.2
      fun _ hfx hgx ↦ by simp [hfx, hgx]⟩)

private theorem exists_Icc_superset_tsupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ a b : ℝ, a ≤ b ∧ tsupport f ⊆ Set.Icc a b := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨sInf (tsupport f), sSup (tsupport f),
      (csInf_le hf.isCompact.bddBelow hx₀).trans (le_csSup hf.isCompact.bddAbove hx₀),
      fun _ hx ↦ ⟨csInf_le hf.isCompact.bddBelow hx, le_csSup hf.isCompact.bddAbove hx⟩⟩
  · exact ⟨0, 0, le_rfl, (not_nonempty_iff_eq_empty.mp hne) ▸ empty_subset _⟩

/-- For `f ∈ compactSupportContSet`, the Darboux integral on `[a, b]` containing `tsupport f` is
independent of `[a, b]` and equals `∫ x, f x ∂volume`. -/
theorem darbouxIntegral_eq_integral_of_tsupport_subset {f : ℝ → ℝ}
    (hf : f ∈ compactSupportContSet) {a b : ℝ} (hab : a ≤ b) (hsub : tsupport f ⊆ Set.Icc a b) :
    darbouxIntegral f a b = ∫ x, f x ∂volume := by
  have hc :=
    (ContinuousOn.darbouxIntegrable hab hf.1.continuousOn).darbouxIntegral_eq_intervalIntegral hab
  rw [hc, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub h))

/-- The compact-support Riemann integral on `ℝ` for `f ∈ compactSupportContSet`. -/
def ccRiemannIntegralReal (f : ℝ → ℝ) (hf : f ∈ compactSupportContSet) : ℝ :=
  let h := exists_Icc_superset_tsupport hf.2
  darbouxIntegral f h.choose h.choose_spec.choose

/-- Agreement of `ccRiemannIntegralReal` with `darbouxIntegral` on any `[a, b] ⊇ tsupport f`. -/
theorem ccRiemannIntegralReal_eq_darbouxIntegral {f : ℝ → ℝ}
    (hf : f ∈ compactSupportContSet) {a b : ℝ} (hab : a ≤ b) (hsub : tsupport f ⊆ Set.Icc a b) :
    ccRiemannIntegralReal f hf = darbouxIntegral f a b := by
  dsimp only [ccRiemannIntegralReal]; generalize_proofs h
  rw [darbouxIntegral_eq_integral_of_tsupport_subset hf h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2, darbouxIntegral_eq_integral_of_tsupport_subset hf hab hsub]

/-- Agreement of `ccRiemannIntegralReal` with interval integral on `[a, b] ⊇ tsupport f`. -/
theorem ccRiemannIntegralReal_eq_intervalIntegral {f : ℝ → ℝ}
    (hf : f ∈ compactSupportContSet) {a b : ℝ} (hab : a ≤ b) (hsub : tsupport f ⊆ Set.Icc a b) :
    ccRiemannIntegralReal f hf = ∫ x in a..b, f x := by
  rw [ccRiemannIntegralReal_eq_darbouxIntegral hf hab hsub,
    (ContinuousOn.darbouxIntegrable hab hf.1.continuousOn).darbouxIntegral_eq_intervalIntegral
      hab]

/-- Agreement of `ccRiemannIntegralReal` with `∫ x, f x ∂volume`. -/
theorem ccRiemannIntegralReal_eq_integral {f : ℝ → ℝ} (hf : f ∈ compactSupportContSet) :
    ccRiemannIntegralReal f hf = ∫ x, f x ∂volume := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_superset_tsupport hf.2
  rw [ccRiemannIntegralReal_eq_darbouxIntegral hf hab hsub,
    darbouxIntegral_eq_integral_of_tsupport_subset hf hab hsub]

/-- The compact-support Riemann integral on `compactSupportContERealSet`. -/
def ccRiemannIntegral (φ : compactSupportContERealSet) : ℝ :=
  let h := mem_compactSupportContERealSet_iff.mp φ.2
  ccRiemannIntegralReal h.choose h.choose_spec.1

theorem ccRiemannIntegral_realToERealFn {f : ℝ → ℝ} (hf : f ∈ compactSupportContSet) :
    ccRiemannIntegral ⟨realToERealFn f, mem_compactSupportContERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ =
      ccRiemannIntegralReal f hf := by
  dsimp only [ccRiemannIntegral]; generalize_proofs h
  have : h.choose = f := realToERealFn_injective h.choose_spec.2
  congr 1

/-- Agreement of `ccRiemannIntegral` on `realToERealFn f` with `darbouxIntegral f a b`. -/
theorem ccRiemannIntegral_eq_darbouxIntegral {f : ℝ → ℝ} (hf : f ∈ compactSupportContSet)
    {a b : ℝ} (hab : a ≤ b) (hsub : tsupport f ⊆ Set.Icc a b) :
    ccRiemannIntegral ⟨realToERealFn f, mem_compactSupportContERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ =
      darbouxIntegral f a b :=
  (ccRiemannIntegral_realToERealFn hf).trans
    (ccRiemannIntegralReal_eq_darbouxIntegral hf hab hsub)

/-- Agreement of `ccRiemannIntegral` on `realToERealFn f` with `∫ x in a..b, f x`. -/
theorem ccRiemannIntegral_eq_intervalIntegral {f : ℝ → ℝ} (hf : f ∈ compactSupportContSet)
    {a b : ℝ} (hab : a ≤ b) (hsub : tsupport f ⊆ Set.Icc a b) :
    ccRiemannIntegral ⟨realToERealFn f, mem_compactSupportContERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ =
      ∫ x in a..b, f x :=
  (ccRiemannIntegral_realToERealFn hf).trans
    (ccRiemannIntegralReal_eq_intervalIntegral hf hab hsub)

/-- Agreement of `ccRiemannIntegral` on `realToERealFn f` with `∫ x, f x ∂volume`. -/
theorem ccRiemannIntegral_eq_integral {f : ℝ → ℝ} (hf : f ∈ compactSupportContSet) :
    ccRiemannIntegral ⟨realToERealFn f, mem_compactSupportContERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ =
      ∫ x, f x ∂volume :=
  (ccRiemannIntegral_realToERealFn hf).trans (ccRiemannIntegralReal_eq_integral hf)

@[simp] theorem ccRiemannIntegral_zero :
    ccRiemannIntegral ⟨0, isExtendedVectorLattice_compactSupportContERealSet.zero_mem⟩ = 0 := by
  have h0 : (0 : ℝ → ℝ) ∈ compactSupportContSet := ⟨continuous_zero, HasCompactSupport.zero⟩
  have hsub : (⟨0, isExtendedVectorLattice_compactSupportContERealSet.zero_mem⟩ :
      compactSupportContERealSet) =
      ⟨realToERealFn 0, mem_compactSupportContERealSet_iff.mpr ⟨0, h0, rfl⟩⟩ :=
    Subtype.ext realToERealFn_zero.symm
  rw [hsub, ccRiemannIntegral_eq_integral h0]; simp

/-! ### Order continuity at zero via Dini's theorem and Stone's condition -/

/-- Proposition (Section 4.1): if `(f_n)` is a decreasing sequence in `compactSupportContSet`
converging pointwise to `0`, then `ccRiemannIntegralReal (f n) _ → 0`. Proved via Dini's
theorem (`dini_tendstoUniformly_of_antitone`) on a compact interval `[a, b] ⊇ tsupport (f 0)`. -/
theorem tendsto_ccRiemannIntegral_zero_of_dec {f : ℕ → ℝ → ℝ}
    (hf_mem : ∀ n, f n ∈ compactSupportContSet) (hf_anti : Antitone f)
    (hf_lim : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ccRiemannIntegralReal (f n) (hf_mem n)) atTop (𝓝 0) := by
  obtain ⟨a, b, hab, hsub0⟩ := exists_Icc_superset_tsupport (hf_mem 0).2
  have hnn : ∀ n x, 0 ≤ f n x := fun n x ↦
    le_of_tendsto (hf_lim x) (eventually_atTop.mpr ⟨n, fun _ hm ↦ hf_anti hm x⟩)
  have hsub : ∀ n, tsupport (f n) ⊆ Set.Icc a b := fun n ↦
    (closure_mono (fun x hx ↦ by
      change f n x ≠ 0 at hx; change f 0 x ≠ 0; intro h0
      exact hx (le_antisymm (h0 ▸ hf_anti (Nat.zero_le n) x) (hnn n x)))).trans hsub0
  let : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hunif : TendstoUniformlyOn f (fun _ ↦ 0) atTop (Set.Icc a b) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact dini_tendstoUniformly_of_antitone (fun n ↦ (hf_mem n).1.comp continuous_subtype_val)
      (fun _ _ hmn x ↦ hf_anti hmn x.1) continuous_zero (fun x ↦ hf_lim x.1)
  have hsup_lim : Tendsto (fun n ↦ sSup (f n '' Set.Icc a b)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsup_nn : 0 ≤ sSup (f n '' Set.Icc a b) := (hnn n a).trans
      (le_csSup (isCompact_Icc.image (hf_mem n).1).bddAbove ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
    have hsup_le : sSup (f n '' Set.Icc a b) ≤ ε / 2 :=
      csSup_le ((Set.nonempty_Icc.mpr hab).image (f n)) <| by
        rintro _ ⟨x, hx, rfl⟩; have hd := hN n hn x hx
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hnn n x)] at hd; exact hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; exact hsup_le.trans_lt (half_lt_self hε)
  refine squeeze_zero (g := fun n ↦ (b - a) * sSup (f n '' Set.Icc a b))
    (fun n ↦ by
      rw [ccRiemannIntegralReal_eq_intervalIntegral (hf_mem n) hab (hsub n)]
      exact intervalIntegral.integral_nonneg hab fun x _ ↦ hnn n x)
    (fun n ↦ by
      rw [ccRiemannIntegralReal_eq_intervalIntegral (hf_mem n) hab (hsub n)]
      have hm := intervalIntegral.integral_mono_on hab ((hf_mem n).1.intervalIntegrable a b)
        (intervalIntegrable_const (μ := volume))
        fun x hx ↦ le_csSup (isCompact_Icc.image (hf_mem n).1).bddAbove ⟨x, hx, rfl⟩
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hm)
    (by simpa using hsup_lim.const_mul (b - a))

/-- The compact-support Riemann integral `ccRiemannIntegral` is an `I`-integral on
`compactSupportContERealSet`. -/
theorem isIIntegral_ccRiemannIntegral :
    IsIIntegral compactSupportContERealSet ccRiemannIntegral where
  map_linComb α β x y h := by
    obtain ⟨f, hf, hfx⟩ := mem_compactSupportContERealSet_iff.mp x.2
    obtain ⟨g, hg, hgy⟩ := mem_compactSupportContERealSet_iff.mp y.2
    have hcomb : α • f + β • g ∈ compactSupportContSet :=
      ⟨(continuous_const.smul hf.1).add (continuous_const.smul hg.1),
        hf.2.smul_left.add hg.2.smul_left⟩
    have heq : fnAdd (fnSMul α x.1) (fnSMul β y.1) = realToERealFn (α • f + β • g) := by
      rw [← hfx, ← hgy, realToERealFn_smul, realToERealFn_smul, realToERealFn_add]
    rw [show (⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ : compactSupportContERealSet) =
          ⟨realToERealFn (α • f + β • g),
            mem_compactSupportContERealSet_iff.mpr ⟨_, hcomb, rfl⟩⟩ from Subtype.ext heq,
      show x = ⟨realToERealFn f, mem_compactSupportContERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ from
        Subtype.ext hfx.symm,
      show y = ⟨realToERealFn g, mem_compactSupportContERealSet_iff.mpr ⟨g, hg, rfl⟩⟩ from
        Subtype.ext hgy.symm,
      ccRiemannIntegral_eq_integral hcomb, ccRiemannIntegral_eq_integral hf,
      ccRiemannIntegral_eq_integral hg]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [MeasureTheory.integral_add ((hf.1.integrable_of_hasCompactSupport hf.2).const_mul α)
        ((hg.1.integrable_of_hasCompactSupport hg.2).const_mul β),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  tendsto_zero_of_dec u hu := by
    choose f hf hfu using fun n ↦ mem_compactSupportContERealSet_iff.mp (u n).2
    have hanti : Antitone f := fun m n hmn x ↦ EReal.coe_le_coe_iff.mp <| by
      rw [← realToERealFn_apply (f n) x, ← realToERealFn_apply (f m) x, hfu n, hfu m]
      exact hu.1 hmn x
    have hlim : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := fun x ↦ by
      rw [← EReal.tendsto_coe, EReal.coe_zero]
      exact (hu.2 x).congr' (Eventually.of_forall fun n ↦ by
        dsimp only; rw [← hfu n, realToERealFn_apply])
    have heq : (fun n ↦ ccRiemannIntegral (u n)) = fun n ↦ ccRiemannIntegralReal (f n) (hf n) :=
      funext fun n ↦ by
        rw [show u n = ⟨realToERealFn (f n),
            mem_compactSupportContERealSet_iff.mpr ⟨f n, hf n, rfl⟩⟩ from
              Subtype.ext (hfu n).symm, ccRiemannIntegral_realToERealFn (hf n)]
    exact heq ▸ tendsto_ccRiemannIntegral_zero_of_dec hf hanti hlim
  nonneg x hx := by
    obtain ⟨f, hf, hfx⟩ := mem_compactSupportContERealSet_iff.mp x.2
    rw [show x = ⟨realToERealFn f, mem_compactSupportContERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ from
        Subtype.ext hfx.symm, ccRiemannIntegral_eq_integral hf]
    exact MeasureTheory.integral_nonneg fun t ↦ EReal.coe_nonneg.mp <| by
      rw [← realToERealFn_apply f t, hfx]; exact hx t

/-- Stone's condition: `χ_ℝ ⊓ φ ∈ compactSupportContERealSet` for
`φ ∈ compactSupportContERealSet`. -/
theorem erealIndicator_univ_inf_mem_compactSupportContERealSet :
    ∀ φ ∈ compactSupportContERealSet, erealIndicator univ ⊓ φ ∈ compactSupportContERealSet := by
  rintro φ hφ; obtain ⟨f, hf, rfl⟩ := mem_compactSupportContERealSet_iff.mp hφ
  refine mem_compactSupportContERealSet_iff.mpr ⟨fun x ↦ min 1 (f x),
    ⟨continuous_const.min hf.1, HasCompactSupport.mono' hf.2 fun x hx ↦
      subset_tsupport f fun h0 ↦ hx (by simp [h0])⟩, by ext x; simp [ereal_coe_min]⟩

/-- The Daniell measurability witness for `χ_ℝ` with respect to `ccRiemannIntegral`. -/
theorem isDaniellMeasurableFn_univ_ccRiemannIntegral :
    IsDaniellMeasurableFn ccRiemannIntegral (erealIndicator (univ : Set ℝ)) :=
  isDaniellMeasurableFn_univ_of_forall_mem isExtendedVectorLattice_compactSupportContERealSet
    isIIntegral_ccRiemannIntegral erealIndicator_univ_inf_mem_compactSupportContERealSet

/-- The Daniell `σ`-algebra on `ℝ` induced by `ccRiemannIntegral`. -/
@[expose, instance_reducible] def ccDaniellMeasurableSpace : MeasurableSpace ℝ :=
  daniellMeasurableSpace isExtendedVectorLattice_compactSupportContERealSet
    isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral

/-- The Daniell measure on `ℝ` induced by `ccRiemannIntegral`. -/
def ccDaniellMeasure : @Measure ℝ ccDaniellMeasurableSpace :=
  daniellMeasure isExtendedVectorLattice_compactSupportContERealSet
    isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral

theorem ccDaniellMeasurableSpace_def :
    ccDaniellMeasurableSpace = daniellMeasurableSpace
      isExtendedVectorLattice_compactSupportContERealSet
      isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral := by rfl

theorem ccDaniellMeasure_def :
    ccDaniellMeasure = daniellMeasure isExtendedVectorLattice_compactSupportContERealSet
      isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral := by rfl

theorem measurableSet_ccDaniellMeasurableSpace_iff {E : Set ℝ} :
    MeasurableSet[ccDaniellMeasurableSpace] E ↔
      E ∈ daniellMeasurableSets ccRiemannIntegral :=
  measurableSet_daniellMeasurableSpace_iff isExtendedVectorLattice_compactSupportContERealSet
    isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral

/-! ### Piecewise linear tent sequence and Borel `σ`-algebra containment -/

/-- Piecewise linear tent function `f_n` from Equation `(4.10)` (`\label{eqn:borel_incr}`)
for real parameter `m : ℝ` (instantiated at `m = n` for `1 ≤ n`, or `m = n + 1` for `n : ℕ`):
`(2 * m / (b - a)) * (x - a)` on `[a, a + δ]`, `1` on `[a + δ, b - δ]`,
`(2 * m / (b - a)) * (b - x)` on `[b - δ, b]`, and `0` elsewhere (`δ = (b - a) / (2 * m)`). -/
def openIntervalTentParam (a b m x : ℝ) : ℝ :=
  let δ := (b - a) / (2 * m)
  if a ≤ x ∧ x ≤ a + δ then (2 * m / (b - a)) * (x - a)
  else if a + δ ≤ x ∧ x ≤ b - δ then 1
  else if b - δ ≤ x ∧ x ≤ b then (2 * m / (b - a)) * (b - x)
  else 0

/-- Indexed tent sequence `f_n` (`n : ℕ`) with `m = n + 1 ≥ 1`, increasing to `χ_{(a, b)}`. -/
def openIntervalTent (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ := openIntervalTentParam a b (n + 1 : ℝ) x

/-- Equation `(4.10)` (`\label{eqn:borel_incr}`) indexed by `n : ℕ` for `1 ≤ n`. -/
def openIntervalTentNat (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ := openIntervalTentParam a b (n : ℝ) x

theorem openIntervalTent_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    openIntervalTent a b n x = openIntervalTentParam a b (n + 1 : ℝ) x := by rfl

theorem openIntervalTentNat_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    openIntervalTentNat a b n x = openIntervalTentParam a b (n : ℝ) x := by rfl

theorem openIntervalTent_eq_openIntervalTentNat (a b : ℝ) (n : ℕ) :
    openIntervalTent a b n = openIntervalTentNat a b (n + 1) := by
  ext x; simp [openIntervalTent_def, openIntervalTentNat_def, Nat.cast_add, Nat.cast_one]

theorem openIntervalTentParam_eq_min_max {a b m : ℝ} (hab : a < b) (hm : 1 ≤ m) (x : ℝ) :
    openIntervalTentParam a b m x =
      max 0 (min 1 (min ((2 * m / (b - a)) * (x - a)) ((2 * m / (b - a)) * (b - x)))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm0 : 0 < m := by linarith
  have hslope : 0 < 2 * m / (b - a) := by positivity
  set δ := (b - a) / (2 * m)
  have h2eq : 2 * δ = (b - a) / m := by dsimp only [δ]; field_simp [hm0.ne']
  have hmid : a + δ ≤ b - δ := by linarith [div_le_self hba.le hm]
  have hsmul : (2 * m / (b - a)) * δ = 1 := by dsimp only [δ]; field_simp [hba.ne', hm0.ne']
  dsimp only [openIntervalTentParam]; split_ifs with h1 h2 h3
  · rw [min_eq_left (mul_le_mul_of_nonneg_left (by linarith [h1.2, hmid]) hslope.le),
      min_eq_right ((mul_le_mul_of_nonneg_left (by linarith [h1.2]) hslope.le).trans_eq hsmul),
      max_eq_right (mul_nonneg hslope.le (sub_nonneg.mpr h1.1))]
  · rw [min_eq_left (le_min
        (hsmul.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith [h2.1]) hslope.le))
        (hsmul.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith [h2.2]) hslope.le))),
      max_eq_right zero_le_one]
  · rw [min_eq_right (mul_le_mul_of_nonneg_left (by linarith [h3.1, hmid]) hslope.le),
      min_eq_right ((mul_le_mul_of_nonneg_left (by linarith [h3.1]) hslope.le).trans_eq hsmul),
      max_eq_right (mul_nonneg hslope.le (sub_nonneg.mpr h3.2))]
  · rcases lt_or_ge x a with hxa | hax
    · exact (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
        (mul_nonpos_of_nonneg_of_nonpos hslope.le (sub_nonpos.mpr hxa.le))))).symm
    · rcases lt_or_ge b x with hbx | hxb
      · exact (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
          (mul_nonpos_of_nonneg_of_nonpos hslope.le (sub_nonpos.mpr hbx.le))))).symm
      · exfalso; rcases le_total x (a + δ) with hx1 | hx1
        · exact h1 ⟨hax, hx1⟩
        · rcases le_total x (b - δ) with hx2 | hx2
          · exact h2 ⟨hx1, hx2⟩
          · exact h3 ⟨hx2, hxb⟩

private theorem continuous_openIntervalTentParam {a b m : ℝ} (hab : a < b) (hm : 1 ≤ m) :
    Continuous (openIntervalTentParam a b m) := by
  rw [show openIntervalTentParam a b m = fun x ↦
      max 0 (min 1 (min ((2 * m / (b - a)) * (x - a)) ((2 * m / (b - a)) * (b - x)))) from
    funext (openIntervalTentParam_eq_min_max hab hm)]
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul (continuous_id.sub continuous_const)).min
      (continuous_const.mul (continuous_const.sub continuous_id))))

private theorem openIntervalTentParam_eq_zero_of_notMem_Ioo {a b m : ℝ} (hab : a < b)
    (hm : 1 ≤ m) {x : ℝ} (hx : x ∉ Set.Ioo a b) : openIntervalTentParam a b m x = 0 := by
  rw [openIntervalTentParam_eq_min_max hab hm]
  have hba : 0 < b - a := sub_pos.mpr hab; have hm0 : 0 < m := by linarith
  have hslope : 0 ≤ 2 * m / (b - a) := by positivity
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hxa | hbx
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos hslope (sub_nonpos.mpr hxa))))
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos hslope (sub_nonpos.mpr hbx))))

private theorem tsupport_openIntervalTentParam_subset {a b m : ℝ} (hab : a < b) (hm : 1 ≤ m) :
    tsupport (openIntervalTentParam a b m) ⊆ Set.Icc a b :=
  closure_minimal (fun _ hx ↦ by_contra fun hnot ↦
    hx (openIntervalTentParam_eq_zero_of_notMem_Ioo hab hm fun h ↦
      hnot (Set.Ioo_subset_Icc_self h))) isClosed_Icc

/-- For `a < b` and `n : ℕ`, `openIntervalTent a b n` belongs to `compactSupportContSet`. -/
theorem openIntervalTent_mem_compactSupportContSet {a b : ℝ} (hab : a < b) (n : ℕ) :
    openIntervalTent a b n ∈ compactSupportContSet := by
  have hm : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact ⟨continuous_openIntervalTentParam hab hm, HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc fun _ hx ↦ tsupport_openIntervalTentParam_subset hab hm (subset_closure hx)⟩

/-- For `a < b`, `realToERealFn (openIntervalTent a b n)` increases pointwise to `χ_{(a, b)}`. -/
theorem tendstoInc_openIntervalTent {a b : ℝ} (hab : a < b) :
    TendstoInc (fun n ↦ realToERealFn (openIntervalTent a b n))
      (erealIndicator (Set.Ioo a b)) := by
  refine ⟨fun m n hmn x ↦ ?_, fun x ↦ ?_⟩
  · change realToERealFn (openIntervalTent a b m) x ≤ realToERealFn (openIntervalTent a b n) x
    rw [realToERealFn_apply, realToERealFn_apply, EReal.coe_le_coe_iff, openIntervalTent_def,
      openIntervalTent_def, openIntervalTentParam_eq_min_max hab (by exact_mod_cast Nat.succ_pos m),
      openIntervalTentParam_eq_min_max hab (by exact_mod_cast Nat.succ_pos n)]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hsl : 2 * (m + 1 : ℝ) / (b - a) ≤ 2 * (n + 1 : ℝ) / (b - a) := by gcongr
    rcases le_total a x with hax | hxa
    · rcases le_total x b with hxb | hbx
      · exact max_le_max le_rfl (min_le_min le_rfl (min_le_min
          (mul_le_mul_of_nonneg_right hsl (sub_nonneg.mpr hax))
          (mul_le_mul_of_nonneg_right hsl (sub_nonneg.mpr hxb))))
      · rw [max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hbx))))]
        exact le_max_left _ _
    · rw [max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hxa))))]
      exact le_max_left _ _
  · rw [erealIndicator_apply]; by_cases hx : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hx, Pi.one_apply, EReal.coe_one]
      have hba : 0 < b - a := sub_pos.mpr hab
      have hxa : 0 < x - a := sub_pos.mpr hx.1; have hbx : 0 < b - x := sub_pos.mpr hx.2
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / (2 * (x - a)))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((b - a) / (2 * (b - x)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
      have hn1 : (b - a) / (2 * (x - a)) < (n + 1 : ℝ) := hN₁.trans
        (by exact_mod_cast (le_max_left N₁ N₂ |>.trans hn |>.trans_lt (Nat.lt_succ_self n)))
      have hn2 : (b - a) / (2 * (b - x)) < (n + 1 : ℝ) := hN₂.trans
        (by exact_mod_cast (le_max_right N₁ N₂ |>.trans hn |>.trans_lt (Nat.lt_succ_self n)))
      have hδ1 : (b - a) / (2 * (n + 1 : ℝ)) ≤ x - a :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hn1])
      have hδ2 : (b - a) / (2 * (n + 1 : ℝ)) ≤ b - x :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hn2])
      have hm : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hval : openIntervalTent a b n x = 1 := by
        rw [openIntervalTent_def, openIntervalTentParam_eq_min_max hab hm]
        have hinv : (2 * (n + 1 : ℝ) / (b - a)) * ((b - a) / (2 * (n + 1 : ℝ))) = 1 := by
          field_simp [hba.ne', (show (0 : ℝ) < n + 1 by positivity).ne']
        rw [min_eq_left (le_min
            (hinv.symm.trans_le (mul_le_mul_of_nonneg_left hδ1 (by positivity)))
            (hinv.symm.trans_le (mul_le_mul_of_nonneg_left hδ2 (by positivity)))),
          max_eq_right zero_le_one]
      change (1 : EReal) = realToERealFn (openIntervalTent a b n) x
      rw [realToERealFn_apply, hval, EReal.coe_one]
    · rw [Set.indicator_of_notMem hx, EReal.coe_zero]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      change (0 : EReal) = realToERealFn (openIntervalTent a b n) x
      rw [realToERealFn_apply, openIntervalTent_def,
        openIntervalTentParam_eq_zero_of_notMem_Ioo hab (by exact_mod_cast Nat.succ_pos n) hx,
        EReal.coe_zero]

/-- Explicit three-piece interval-integral evaluation from Section 4.1 (`\label{eqn:borel_incr}`,
lines 2345–2349): for `a < b` and `1 ≤ m`, the Riemann integral of `openIntervalTentParam a b m`
splits into three sub-integrals equal to `(b - a) / (4 * m)`, `(b - a) - (b - a) / m`, and
`(b - a) / (4 * m)`, summing to `(b - a) * (1 - 1 / (2 * m))`. -/
theorem intervalIntegral_openIntervalTentParam {a b m : ℝ} (hab : a < b) (hm : 1 ≤ m) :
    let δ := (b - a) / (2 * m)
    (∫ x in a..(a + δ), openIntervalTentParam a b m x) = (b - a) / (4 * m) ∧
      (∫ x in (a + δ)..(b - δ), openIntervalTentParam a b m x) = (b - a) - (b - a) / m ∧
      (∫ x in (b - δ)..b, openIntervalTentParam a b m x) = (b - a) / (4 * m) ∧
      (∫ x in a..b, openIntervalTentParam a b m x) = (b - a) * (1 - 1 / (2 * m)) := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hm0 : 0 < m := by linarith
  set δ := (b - a) / (2 * m); have hδ : 0 < δ := by positivity
  have h2eq : 2 * δ = (b - a) / m := by dsimp only [δ]; field_simp [hm0.ne']
  have hmid : a + δ ≤ b - δ := by linarith [div_le_self hba.le hm]
  have hsmul : (2 * m / (b - a)) * δ = 1 := by dsimp only [δ]; field_simp [hba.ne', hm0.ne']
  have hc : Continuous (openIntervalTentParam a b m) := continuous_openIntervalTentParam hab hm
  have hint1 : (∫ x in a..(a + δ), openIntervalTentParam a b m x) = (b - a) / (4 * m) := by
    have heq : EqOn (openIntervalTentParam a b m) (fun x ↦ (2 * m / (b - a)) * (x - a))
        (Set.uIcc a (a + δ)) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
    have hdv : ∀ x ∈ Set.uIcc a (a + δ),
        HasDerivAt (fun t ↦ (2 * m / (b - a)) * ((t - a) ^ 2 / 2))
          ((2 * m / (b - a)) * (x - a)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id' x).sub_const a
      rw [show (fun t ↦ (2 * m / (b - a)) * ((t - a) ^ 2 / 2)) =
          fun t ↦ (2 * m / (b - a)) * ((t - a) * (t - a) / 2) from funext fun t ↦ by simp [sq]]
      convert (((h1.mul h1).div_const 2).const_mul (2 * m / (b - a))) using 1; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a (a + δ))]
    dsimp only [δ]; field_simp [hba.ne', hm0.ne']; ring
  have hint2 :
      (∫ x in (a + δ)..(b - δ), openIntervalTentParam a b m x) = (b - a) - (b - a) / m := by
    have heq : EqOn (openIntervalTentParam a b m) (fun _ ↦ (1 : ℝ))
        (Set.uIcc (a + δ) (b - δ)) := fun x hx ↦ by
      rw [Set.uIcc_of_le hmid] at hx; rw [openIntervalTentParam_eq_min_max hab hm]
      rw [min_eq_left (le_min
          (hsmul.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)))
          (hsmul.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)))),
        max_eq_right zero_le_one]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp only [δ]; field_simp [hba.ne', hm0.ne']; ring
  have hint3 : (∫ x in (b - δ)..b, openIntervalTentParam a b m x) = (b - a) / (4 * m) := by
    have heq : EqOn (openIntervalTentParam a b m) (fun x ↦ (2 * m / (b - a)) * (b - x))
        (Set.uIcc (b - δ) b) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx; rw [openIntervalTentParam_eq_min_max hab hm]
      rw [min_eq_right (mul_le_mul_of_nonneg_left (by linarith [hx.1, hmid]) (by positivity)),
        min_eq_right ((mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)).trans_eq
          hsmul), max_eq_right (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2))]
    have hdv : ∀ x ∈ Set.uIcc (b - δ) b,
        HasDerivAt (fun t ↦ -((2 * m / (b - a)) * ((b - t) ^ 2 / 2)))
          ((2 * m / (b - a)) * (b - x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t ↦ b - t) (-1) x := by simpa using (hasDerivAt_id' x).const_sub b
      rw [show (fun t ↦ -((2 * m / (b - a)) * ((b - t) ^ 2 / 2))) =
          fun t ↦ -((2 * m / (b - a)) * ((b - t) * (b - t) / 2)) from funext fun t ↦ by simp [sq]]
      convert (((h1.mul h1).div_const 2).const_mul (2 * m / (b - a))).neg using 1; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable
        (b - δ) b)]
    dsimp only [δ]; field_simp [hba.ne', hm0.ne']; ring
  refine ⟨hint1, hint2, hint3, ?_⟩
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (a + δ))
    (hc.intervalIntegrable (μ := volume) (a + δ) (b - δ))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (b - δ))
    (hc.intervalIntegrable (μ := volume) (b - δ) b)
  rw [← h123, ← h12, hint1, hint2, hint3]; field_simp [hba.ne', hm0.ne']; ring

/-- Explicit Riemann integral formula for `openIntervalTent a b n` (`a < b`). -/
theorem ccRiemannIntegral_openIntervalTent {a b : ℝ} (hab : a < b) (n : ℕ) :
    ccRiemannIntegralReal (openIntervalTent a b n)
        (openIntervalTent_mem_compactSupportContSet hab n) =
      (b - a) * (1 - 1 / (2 * (n + 1 : ℝ))) := by
  have hm : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [ccRiemannIntegralReal_eq_intervalIntegral (openIntervalTent_mem_compactSupportContSet hab n)
    hab.le (tsupport_openIntervalTentParam_subset hab hm)]
  exact (intervalIntegral_openIntervalTentParam hab hm).2.2.2

/-- Explicit Riemann integral formula for Equation `(4.10)` `openIntervalTentNat a b n`. -/
theorem ccRiemannIntegral_openIntervalTentNat {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    let δ := (b - a) / (2 * (n : ℝ))
    (∫ x in a..(a + δ), openIntervalTentNat a b n x) = (b - a) / (4 * (n : ℝ)) ∧
      (∫ x in (a + δ)..(b - δ), openIntervalTentNat a b n x) = (b - a) - (b - a) / (n : ℝ) ∧
      (∫ x in (b - δ)..b, openIntervalTentNat a b n x) = (b - a) / (4 * (n : ℝ)) ∧
      (∫ x in a..b, openIntervalTentNat a b n x) = (b - a) * (1 - 1 / (2 * (n : ℝ))) :=
  intervalIntegral_openIntervalTentParam hab (by exact_mod_cast hn)

/-- For `a < b`, `χ_{(a, b)}` belongs to `seqIncClass` with `seqIntegral` `(b - a : EReal)`. -/
theorem erealIndicator_Ioo_mem_seqIncClass_and_seqIntegral {a b : ℝ} (hab : a < b) :
    ∃ h : erealIndicator (Set.Ioo a b) ∈ seqIncClass compactSupportContERealSet,
      seqIntegral ccRiemannIntegral ⟨erealIndicator (Set.Ioo a b), h⟩ =
        ((b - a : ℝ) : EReal) := by
  let u : ℕ → compactSupportContERealSet := fun n ↦
    ⟨realToERealFn (openIntervalTent a b n), mem_compactSupportContERealSet_iff.mpr
      ⟨openIntervalTent a b n, openIntervalTent_mem_compactSupportContSet hab n, rfl⟩⟩
  have hu_inc : TendstoInc (fun n ↦ (u n).1) (erealIndicator (Set.Ioo a b)) :=
    tendstoInc_openIntervalTent hab
  have hmem : erealIndicator (Set.Ioo a b) ∈ seqIncClass compactSupportContERealSet :=
    mem_seqIncClass_iff.mpr ⟨u, hu_inc⟩
  refine ⟨hmem, tendsto_nhds_unique (tendsto_seqIntegral
    isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral
    ⟨erealIndicator (Set.Ioo a b), hmem⟩ u hu_inc) (EReal.tendsto_coe.mpr ?_)⟩
  have heq : (fun n : ℕ ↦ ccRiemannIntegral (u n)) =
      fun n : ℕ ↦ (b - a) * (1 - 1 / (2 * ((n : ℝ) + 1))) := funext fun n ↦ by
    dsimp only [u]
    rw [ccRiemannIntegral_realToERealFn (openIntervalTent_mem_compactSupportContSet hab n),
      ccRiemannIntegral_openIntervalTent hab n]
  have ht_inv : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds).const_mul_atTop zero_lt_two)).congr fun n ↦ by rw [one_div]; rfl
  rw [heq]; simpa [mul_one] using (tendsto_const_nhds (x := (1 : ℝ)).sub ht_inv).const_mul (b - a)

/-- Every open interval `(a, b)` is Daniell measurable with respect to `ccRiemannIntegral`, and
its Daniell measure equals `ENNReal.ofReal (b - a) = volume (Set.Ioo a b)`. -/
theorem Ioo_mem_daniellMeasurableSets_and_ccDaniellMeasure (a b : ℝ) :
    Set.Ioo a b ∈ daniellMeasurableSets ccRiemannIntegral ∧
      ccDaniellMeasure (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  rcases lt_or_ge a b with hab | hba
  · obtain ⟨hseq, hI⟩ := erealIndicator_Ioo_mem_seqIncClass_and_seqIntegral hab
    obtain ⟨hint, hD⟩ := mem_integrableClass_of_mem_seqIncClass_of_ne_top
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral
      ⟨erealIndicator (Set.Ioo a b), hseq⟩ (by rw [hI]; exact EReal.coe_ne_top _)
    refine ⟨mem_daniellMeasurableSets_of_integrable
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral hint, ?_⟩
    rw [ccDaniellMeasure_def, daniellMeasure_apply_of_integrable
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral
      isDaniellMeasurableFn_univ_ccRiemannIntegral hint, EReal.coe_injective (hD.trans hI)]
  · rw [Set.Ioo_eq_empty_of_le hba, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hba)]
    exact ⟨(isSigmaAlgebra_daniellMeasurableSets
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral
      isDaniellMeasurableFn_univ_ccRiemannIntegral).empty_mem, measure_empty⟩

/-- The Daniell `σ`-algebra `ccDaniellMeasurableSpace` contains the Borel `σ`-algebra on `ℝ`. -/
theorem borel_le_ccDaniellMeasurableSpace : borel ℝ ≤ ccDaniellMeasurableSpace := by
  rw [borel_real_eq_generateFrom_Ioo]
  exact MeasurableSpace.generateFrom_le fun _ ⟨a, b, _, h⟩ ↦ h ▸
    measurableSet_ccDaniellMeasurableSpace_iff.mpr
      (Ioo_mem_daniellMeasurableSets_and_ccDaniellMeasure a b).1

/-- `ccDaniellMeasure` agrees with Lebesgue measure `volume` on every Borel subset of `ℝ`. -/
theorem ccDaniellMeasure_eq_volume_of_borel {B : Set ℝ} (hB : MeasurableSet[borel ℝ] B) :
    ccDaniellMeasure B = volume B := by
  let C : Set (Set ℝ) := {J : Set ℝ | ∃ a b : ℝ, a < b ∧ J = Set.Ioo a b}
  let m₁ : @Measure ℝ (borel ℝ) := ccDaniellMeasure.trim borel_le_ccDaniellMeasurableSpace
  let m₂ : @Measure ℝ (borel ℝ) := volume
  let Bseq : ℕ → Set ℝ := fun k ↦ Set.Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ)
  have hm_eq : m₁ = m₂ := @Measure.ext_of_generateFrom_of_iUnion ℝ (borel ℝ) m₁ m₂ C Bseq
    borel_real_eq_generateFrom_Ioo
    (fun _ ⟨a₁, b₁, _, h₁⟩ _ ⟨a₂, b₂, _, h₂⟩ hne ↦ by
      subst h₁ h₂; rw [Set.Ioo_inter_Ioo] at hne ⊢
      obtain ⟨_, hx⟩ := hne; exact ⟨max a₁ a₂, min b₁ b₂, hx.1.trans hx.2, rfl⟩)
    (Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      have hlt := abs_lt.mp (hk.trans (lt_add_one (k : ℝ)))
      exact Set.mem_iUnion.mpr ⟨k, hlt.1, hlt.2⟩)
    (fun k ↦ ⟨-(k + 1 : ℝ), k + 1, by linarith [show (0 : ℝ) ≤ k by positivity], rfl⟩)
    (fun k ↦ by
      rw [show m₁ (Bseq k) = ccDaniellMeasure (Bseq k) from
          trim_measurableSet_eq borel_le_ccDaniellMeasurableSpace isOpen_Ioo.measurableSet,
        (Ioo_mem_daniellMeasurableSets_and_ccDaniellMeasure _ _).2]
      exact ENNReal.ofReal_ne_top)
    (fun _ ⟨a, b, _, h⟩ ↦ by
      subst h; rw [show m₁ (Set.Ioo a b) = ccDaniellMeasure (Set.Ioo a b) from
          trim_measurableSet_eq borel_le_ccDaniellMeasurableSpace isOpen_Ioo.measurableSet,
        (Ioo_mem_daniellMeasurableSets_and_ccDaniellMeasure a b).2,
        show m₂ (Set.Ioo a b) = volume (Set.Ioo a b) from rfl, Real.volume_Ioo])
  have hB' : m₁ B = m₂ B :=
    congrFun (congrArg (fun (μ : @Measure ℝ (borel ℝ)) ↦ (μ : Set ℝ → ENNReal)) hm_eq) B
  rwa [show m₁ B = ccDaniellMeasure B from
    trim_measurableSet_eq borel_le_ccDaniellMeasurableSpace hB] at hB'

/-! ### Exact identification with Lebesgue sets, measure, and integral -/

/-- Every Lebesgue measurable set `E` (`NullMeasurableSet E volume`) belongs to
`daniellMeasurableSets ccRiemannIntegral` and satisfies `ccDaniellMeasure E = volume E`. -/
theorem nullMeasurableSet_mem_daniellMeasurableSets_and_eq {E : Set ℝ}
    (hE : NullMeasurableSet E (volume : Measure ℝ)) :
    E ∈ daniellMeasurableSets ccRiemannIntegral ∧ ccDaniellMeasure E = volume E := by
  have hres := lebesgue_completion_minimal ccDaniellMeasurableSpace
    borel_le_ccDaniellMeasurableSpace ccDaniellMeasure
    (isComplete_daniellMeasure isExtendedVectorLattice_compactSupportContERealSet
      isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral)
    (fun _ hB ↦ ccDaniellMeasure_eq_volume_of_borel hB) hE
  exact ⟨(measurableSet_ccDaniellMeasurableSpace_iff).mp hres.1, hres.2⟩

private theorem measurable_of_mem_seqIncClass_cc {φ : ℝ → EReal}
    (hφ : φ ∈ seqIncClass compactSupportContERealSet) : Measurable φ := by
  obtain ⟨u, hu⟩ := mem_seqIncClass_iff.mp hφ
  obtain ⟨_, rfl⟩ := tendstoInc_iff_iSup_eq.mp hu
  rw [show (⨆ n, (u n).1) = fun t ↦ ⨆ n, (u n).1 t from funext fun _ ↦ iSup_apply]
  exact Measurable.iSup fun n ↦ by
    obtain ⟨f, hf, hfn⟩ := mem_compactSupportContERealSet_iff.mp (u n).2
    rw [← hfn, realToERealFn_def]; exact hf.1.measurable.coe_real_ereal

private theorem nonneg_seqIntegral_cc_eq_lintegral {φ : seqIncClass compactSupportContERealSet}
    (hφ0 : 0 ≤ φ.1) :
    (seqIntegral ccRiemannIntegral φ).toENNReal = ∫⁻ t, (φ.1 t).toENNReal ∂volume := by
  obtain ⟨u, hu⟩ := mem_seqIncClass_iff.mp φ.2
  let v : ℕ → compactSupportContERealSet := fun n ↦ ⟨(u n).1 ⊔ 0,
    isExtendedVectorLattice_compactSupportContERealSet.sup_mem (u n).2
      isExtendedVectorLattice_compactSupportContERealSet.zero_mem⟩
  have hv_inc : TendstoInc (fun n ↦ (v n).1) φ.1 := by
    simpa [v, sup_eq_left.mpr hφ0] using hu.sup (tendstoInc_const (0 : ℝ → EReal))
  choose f hf hfv using fun n ↦ mem_compactSupportContERealSet_iff.mp (v n).2
  have hf_nn : ∀ n t, 0 ≤ f n t := fun n t ↦ EReal.coe_nonneg.mp <| by
    rw [← realToERealFn_apply (f n) t, hfv n]; exact le_sup_right
  have hf_mono : Monotone fun n t ↦ ENNReal.ofReal (f n t) := fun m n hmn t ↦
    ENNReal.ofReal_le_ofReal <| EReal.coe_le_coe_iff.mp <| by
      rw [← realToERealFn_apply (f m) t, ← realToERealFn_apply (f n) t, hfv m, hfv n]
      exact hv_inc.1 hmn t
  have hsup_enn : (fun t ↦ ⨆ n, ENNReal.ofReal (f n t)) = fun t ↦ (φ.1 t).toENNReal := funext
    fun t ↦ tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hmn ↦ hf_mono hmn t) <|
      (EReal.continuous_toENNReal.continuousAt.tendsto.comp (hv_inc.2 t)).congr fun n ↦ by
        change ((v n).1 t).toENNReal = ENNReal.ofReal (f n t)
        rw [← hfv n, realToERealFn_apply, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
          EReal.toReal_coe]
  have hlint_eq : (∫⁻ t, (φ.1 t).toENNReal ∂volume) =
      ⨆ n, ENNReal.ofReal (ccRiemannIntegral (v n)) := by
    rw [← hsup_enn, lintegral_iSup (f := fun n t ↦ ENNReal.ofReal (f n t))
      (fun n ↦ ENNReal.measurable_ofReal.comp (hf n).1.measurable) hf_mono]
    refine iSup_congr fun n ↦ ?_
    rw [show v n = ⟨realToERealFn (f n), mem_compactSupportContERealSet_iff.mpr ⟨f n, hf n, rfl⟩⟩
        from Subtype.ext (hfv n).symm, ccRiemannIntegral_eq_integral (hf n),
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((hf n).1.integrable_of_hasCompactSupport (hf n).2) (Eventually.of_forall (hf_nn n))]
  have hseq_tend : Tendsto (fun n ↦ ENNReal.ofReal (ccRiemannIntegral (v n))) atTop
      (𝓝 (seqIntegral ccRiemannIntegral φ).toENNReal) :=
    ((EReal.continuous_toENNReal.continuousAt.tendsto).comp (tendsto_seqIntegral
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral φ v
      hv_inc)).congr fun n ↦ by
        change ((ccRiemannIntegral (v n) : EReal).toENNReal) =
          ENNReal.ofReal (ccRiemannIntegral (v n))
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  exact (tendsto_nhds_unique hseq_tend (tendsto_atTop_iSup fun _ _ hmn ↦
    ENNReal.ofReal_le_ofReal (isIIntegral_ccRiemannIntegral.mono
      isExtendedVectorLattice_compactSupportContERealSet (hv_inc.1 hmn)))).trans hlint_eq.symm

private theorem nullFn_cc_ae_zero {z : ℝ → EReal} (hz0 : 0 ≤ z)
    (hzn : IsNullFn ccRiemannIntegral z) : z =ᵐ[volume] 0 := by
  have hz_int : z ∈ integrableClass ccRiemannIntegral := (isNullFn_iff.mp hzn).1
  have hIz : daniellIntegral ccRiemannIntegral ⟨z, hz_int⟩ = 0 :=
    hzn.daniellIntegral_eq_zero isExtendedVectorLattice_compactSupportContERealSet
      isIIntegral_ccRiemannIntegral
  have hex : ∀ k : ℕ, ∃ φ : seqIncClass compactSupportContERealSet, z ≤ φ.1 ∧
      seqIntegral ccRiemannIntegral φ ≤ ((1 / (k + 1 : ℝ) : ℝ) : EReal) := fun k ↦ by
    have hlt : upperIntegral ccRiemannIntegral z < ((1 / (k + 1 : ℝ) : ℝ) : EReal) := by
      rw [← coe_daniellIntegral_eq_upperIntegral ccRiemannIntegral ⟨z, hz_int⟩, hIz,
        EReal.coe_lt_coe_iff]; positivity
    rw [upperIntegral_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hIφ⟩ := hlt; exact ⟨φ, hφ, hIφ.le⟩
  choose φ hz_le hIφ using hex
  let W : ℝ → EReal := fun t ↦ ⨅ k : ℕ, (φ k).1 t
  have hW_meas : Measurable W :=
    Measurable.iInf fun k ↦ measurable_of_mem_seqIncClass_cc (φ k).2
  have hW_lint : ∫⁻ t, (W t).toENNReal ∂volume = 0 := nonpos_iff_eq_zero.mp <| by
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto hlim (Eventually.of_forall fun k : ℕ ↦ ?_)
    refine (lintegral_mono fun t ↦ EReal.toENNReal_le_toENNReal
      (iInf_le (fun m ↦ (φ m).1 t) k)).trans ?_
    rw [← nonneg_seqIntegral_cc_eq_lintegral (fun t ↦ (hz0 t).trans (hz_le k t))]
    simpa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] using
      EReal.toENNReal_le_toENNReal (hIφ k)
  filter_upwards [(lintegral_eq_zero_iff hW_meas.ereal_toENNReal).mp hW_lint] with t ht
  exact le_antisymm
    ((le_iInf fun k ↦ hz_le k t).trans (EReal.toENNReal_eq_zero_iff.mp ht)) (hz0 t)

/-- Exact characterization of the Daniell `σ`-algebra `daniellMeasurableSets ccRiemannIntegral`
as the Lebesgue `σ`-algebra `{E : Set ℝ | NullMeasurableSet E volume}`. -/
theorem daniellMeasurableSets_ccRiemannIntegral_eq :
    daniellMeasurableSets ccRiemannIntegral =
      {E : Set ℝ | NullMeasurableSet E (volume : Measure ℝ)} := by
  ext E; refine ⟨fun hE ↦ ?_, fun hE ↦ (nullMeasurableSet_mem_daniellMeasurableSets_and_eq hE).1⟩
  have hE_meas : IsDaniellMeasurableSet ccRiemannIntegral E := mem_daniellMeasurableSets_iff.mp hE
  rw [isDaniellMeasurableSet_iff, isDaniellMeasurableFn_iff] at hE_meas
  have h_inter : ∀ k : ℕ, NullMeasurableSet (E ∩ Set.Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ)) volume := by
    intro k; let J : Set ℝ := Set.Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ)
    obtain ⟨hseq, hI⟩ := erealIndicator_Ioo_mem_seqIncClass_and_seqIntegral
      (by linarith [show (0 : ℝ) ≤ k by positivity] : -(k + 1 : ℝ) < k + 1)
    have hEJ_int : erealIndicator (E ∩ J) ∈ integrableClass ccRiemannIntegral := by
      rw [erealIndicator_inter_eq_inf, inf_comm]
      exact hE_meas.2 _ (mem_integrableClass_of_mem_seqIncClass_of_ne_top
        isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral
        ⟨erealIndicator J, hseq⟩ (by rw [hI]; exact EReal.coe_ne_top _)).1
    obtain ⟨y, hy, z, hz0, hzn, hle_y, heq, _⟩ := exists_seqDecClass_sub_null_of_mem
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral hEJ_int
    obtain ⟨φ, hφ_top, hφ_dec⟩ := exists_seqIncClass_ne_top_dec_of_mem_seqDecClass
      isExtendedVectorLattice_compactSupportContERealSet isIIntegral_ccRiemannIntegral hy
    have hy_meas : Measurable y := by
      obtain ⟨_, hinf⟩ := tendstoDec_iff_iInf_eq.mp hφ_dec
      rw [show y = fun t ↦ ⨅ n, (φ n).1 t from funext fun t ↦ by rw [← hinf, iInf_apply]]
      exact Measurable.iInf fun n ↦ measurable_of_mem_seqIncClass_cc (φ n).2
    have hy_ntop : ∀ᵐ t ∂volume, y t ≠ ⊤ := by
      have hφ0_nn : 0 ≤ (φ 0).1 :=
        (erealIndicator_nonneg (E ∩ J)).trans (hle_y.trans (hφ_dec.limit_le 0))
      have hφ0_lt : (seqIntegral ccRiemannIntegral (φ 0)).toENNReal < ⊤ :=
        lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mpr (hφ_top 0))
      have hae0 := ae_lt_top (measurable_of_mem_seqIncClass_cc (φ 0).2).ereal_toENNReal
        ((nonneg_seqIntegral_cc_eq_lintegral hφ0_nn).symm.trans_lt hφ0_lt).ne
      filter_upwards [hae0] with t ht htop
      exact ht.ne (EReal.toENNReal_eq_top_iff.mpr (top_le_iff.mp (htop ▸ hφ_dec.limit_le 0 t)))
    have hae : erealIndicator (E ∩ J) =ᵐ[volume] y := by
      filter_upwards [hy_ntop, nullFn_cc_ae_zero hz0 hzn] with t hyt hz0t
      have hz0' : z t = 0 := hz0t
      rw [heq t hyt, fnSub_apply, hz0', erealSub_def, neg_zero, erealAdd_zero]
    have hpre := (hy_meas.nullMeasurable.congr hae.symm) (measurableSet_singleton (1 : EReal))
    rwa [show erealIndicator (E ∩ J) ⁻¹' {(1 : EReal)} = E ∩ J by
      ext t; by_cases ht : t ∈ E ∩ J <;> simp [ht]] at hpre
  rw [show E = ⋃ k : ℕ, E ∩ Set.Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ) by
    ext t; exact ⟨fun ht ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt |t|
      have hlt := abs_lt.mp (hk.trans (lt_add_one (k : ℝ)))
      exact mem_iUnion.mpr ⟨k, ht, hlt.1, hlt.2⟩,
      fun ht ↦ let ⟨_, htk⟩ := mem_iUnion.mp ht; htk.1⟩]
  exact NullMeasurableSet.iUnion h_inter

/-- Exact equality of measurable spaces between `ccDaniellMeasurableSpace` and the Lebesgue
completion `NullMeasurableSpace.instMeasurableSpace` of `volume` on `ℝ`. -/
theorem ccDaniellMeasurableSpace_eq :
    ccDaniellMeasurableSpace =
      @NullMeasurableSpace.instMeasurableSpace ℝ Real.measurableSpace volume := by
  ext E; rw [measurableSet_ccDaniellMeasurableSpace_iff, daniellMeasurableSets_ccRiemannIntegral_eq]
  rfl

/-- `ccDaniellMeasure` coincides with `(volume : Measure ℝ)` on every Lebesgue measurable set. -/
theorem ccDaniellMeasure_eq_volume_of_nullMeasurableSet {E : Set ℝ}
    (hE : NullMeasurableSet E (volume : Measure ℝ)) : ccDaniellMeasure E = volume E :=
  (nullMeasurableSet_mem_daniellMeasurableSets_and_eq hE).2

/-- `ccDaniellMeasure` equals `(volume : Measure ℝ).completion` setwise on all `E : Set ℝ`. -/
theorem ccDaniellMeasure_eq_completion (E : Set ℝ) :
    ccDaniellMeasure E = (volume : Measure ℝ).completion E := by
  rw [Measure.completion_apply]; refine le_antisymm ?_ ?_
  · obtain ⟨t, hEt, ht_m, htv⟩ := MeasureTheory.exists_measurable_superset (volume : Measure ℝ) E
    exact (measure_mono hEt).trans_eq ((ccDaniellMeasure_eq_volume_of_borel ht_m).trans htv)
  · obtain ⟨t, hEt, ht_m, htd⟩ :=
      @MeasureTheory.exists_measurable_superset ℝ ccDaniellMeasurableSpace ccDaniellMeasure E
    rw [measurableSet_ccDaniellMeasurableSpace_iff, daniellMeasurableSets_ccRiemannIntegral_eq]
      at ht_m
    exact (measure_mono hEt).trans_eq
      ((ccDaniellMeasure_eq_volume_of_nullMeasurableSet ht_m).symm.trans htd)

private theorem ccDaniellMeasure_trim_eq_volume :
    ccDaniellMeasure.trim borel_le_ccDaniellMeasurableSpace = (volume : Measure ℝ) :=
  @Measure.ext ℝ (borel ℝ) _ _ fun _ hB ↦
    (trim_measurableSet_eq borel_le_ccDaniellMeasurableSpace hB).trans
      (ccDaniellMeasure_eq_volume_of_borel hB)

/-- Equivalence between Daniell-integrability wrt `ccRiemannIntegral` and Lebesgue integrability
on `ℝ` for every function `f : ℝ → ℝ`. -/
theorem realToERealFn_mem_ccIntegrableClass_iff_integrable_volume (f : ℝ → ℝ) :
    realToERealFn f ∈ integrableClass ccRiemannIntegral ↔
      Integrable f (volume : Measure ℝ) := by
  rw [realToERealFn_mem_integrableClass_iff_integrable
    isExtendedVectorLattice_compactSupportContERealSet
    isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral]
  have htrim := ccDaniellMeasure_trim_eq_volume
  constructor
  · intro hf; obtain ⟨g, hg_sm, hfg⟩ := hf.aestronglyMeasurable; borelize ℝ
    have hg_meas : @Measurable ℝ ℝ ccDaniellMeasurableSpace _ g :=
      @StronglyMeasurable.measurable ℝ ℝ _ ccDaniellMeasurableSpace _ _ _ _ hg_sm
    have hg_null : NullMeasurable g (volume : Measure ℝ) := fun _ hs ↦ by
      have hpre := hg_meas hs
      rwa [measurableSet_ccDaniellMeasurableSpace_iff,
        daniellMeasurableSets_ccRiemannIntegral_eq] at hpre
    have hfg' : f =ᵐ[volume] g := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hfg ⊢
      exact (ccDaniellMeasure_eq_completion _).symm.trans
        ((Measure.completion_apply _ _).symm.trans hfg)
    have hsm := (hg_null.congr hfg'.symm).aemeasurable.aestronglyMeasurable
    have hg_int : @Integrable ℝ _ _ ℝ ccDaniellMeasurableSpace (hsm.mk f) ccDaniellMeasure :=
      hf.congr <| by
        rw [Filter.EventuallyEq, MeasureTheory.ae_iff]; have heq := hsm.ae_eq_mk
        rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at heq
        exact (ccDaniellMeasure_eq_completion _).trans ((Measure.completion_apply _ _).trans heq)
    have hg0 := MeasureTheory.Integrable.trim borel_le_ccDaniellMeasurableSpace hg_int
      hsm.stronglyMeasurable_mk
    rw [htrim] at hg0; exact hg0.congr hsm.ae_eq_mk.symm
  · intro hf; rw [← htrim] at hf
    exact MeasureTheory.integrable_of_integrable_trim borel_le_ccDaniellMeasurableSpace hf

/-- Exact identification of the Daniell integral constructed from `compactSupportContSet` and the
Riemann integral with the Lebesgue integral on `ℝ`. -/
theorem daniellIntegral_ccRiemannIntegral_eq_integral_volume (f : ℝ → ℝ)
    (hf : realToERealFn f ∈ integrableClass ccRiemannIntegral) :
    daniellIntegral ccRiemannIntegral ⟨realToERealFn f, hf⟩ =
      ∫ x, f x ∂(volume : Measure ℝ) := by
  rw [daniellIntegral_realToERealFn_eq_integral
    isExtendedVectorLattice_compactSupportContERealSet
    isIIntegral_ccRiemannIntegral isDaniellMeasurableFn_univ_ccRiemannIntegral hf]
  have htrim := ccDaniellMeasure_trim_eq_volume
  have hint_vol := (realToERealFn_mem_ccIntegrableClass_iff_integrable_volume f).mp hf
  have hsm_trim : AEStronglyMeasurable f
      (ccDaniellMeasure.trim borel_le_ccDaniellMeasurableSpace) := by
    rw [htrim]; exact hint_vol.aestronglyMeasurable
  have h := @integral_trim_ae ℝ _ _ ℝ (borel ℝ) ccDaniellMeasurableSpace ccDaniellMeasure
    borel_le_ccDaniellMeasurableSpace f hsm_trim
  rwa [htrim] at h

end Papers.arxiv_2211_14964
