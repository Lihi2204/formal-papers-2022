module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12249.PerspectiveFunction

import Mathlib.Analysis.Convex.Slope

/-!
# Łoskot–Rudnicki's Jensen-Type Inequality in Function KB-Spaces

This module formalizes Łoskot–Rudnicki's Jensen-type inequality `φ_η(U f, U g) ≤ Ũ φ_η(f, g)`
for positive continuous linear operators on function KB-spaces under standard Lean axioms for
Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality for
Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`.

## Main declarations

- `Papers.arxiv_2206_12249.perspectivePhi_eq_iSup_rat_affine`
- `Papers.arxiv_2206_12249.loskot_rudnicki_inequality_continuous`,
  `Papers.arxiv_2206_12249.loskot_rudnicki_inequality_endo_continuous`
- `Papers.arxiv_2206_12249.loskot_rudnicki_inequality_ereal`,
  `Papers.arxiv_2206_12249.loskot_rudnicki_inequality`,
  `Papers.arxiv_2206_12249.loskot_rudnicki_inequality_endo`

## Source correspondence

- `GREArXiv.tex`, Section 2 (`\label{reformulation}`, Proposition
  2.1, lines 174–180): `perspectivePhi_eq_iSup_rat_affine`,
  `loskot_rudnicki_inequality_continuous`, `loskot_rudnicki_inequality_ereal`,
  `loskot_rudnicki_inequality`, `loskot_rudnicki_inequality_endo`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Countable Rational Affine Envelope and Continuous Łoskot–Rudnicki Inequality -/

section ContinuousLoskotRudnicki

private lemma le_of_forall_coe_lt {y L : EReal}
    (h : ∀ r : ℝ, (r : EReal) < y → (r : EReal) ≤ L) : y ≤ L := by
  by_contra hlt; push Not at hlt; obtain ⟨z, hLz, hzy⟩ := exists_between hlt
  have hz_bot : z ≠ ⊥ := fun hbot ↦ not_lt_of_ge (bot_le : (⊥ : EReal) ≤ L) (hbot ▸ hLz)
  have hz_top : z ≠ ⊤ := fun htop ↦ not_lt_of_ge (le_top : y ≤ (⊤ : EReal)) (htop ▸ hzy)
  have hz_eq : ((z.toReal : ℝ) : EReal) = z := EReal.coe_toReal hz_top hz_bot
  exact not_le_of_gt hLz (hz_eq ▸ h z.toReal (hz_eq.symm ▸ hzy))

/-- **Countable rational affine envelope of the perspective function**: for any continuous convex
function `η : ℝ → ℝ` on `[0, ∞)` and any `u, v ≥ 0`, `perspectivePhi η u v` equals the countable
supremum of `(q₁ : ℝ) * u + (q₂ : ℝ) * v` over all rational pairs `(q₁, q₂) : ℚ × ℚ` whose
affine function `s ↦ q₁ * s + q₂` minorizes `η` on `[0, ∞)`. -/
theorem perspectivePhi_eq_iSup_rat_affine {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη : ConvexOn ℝ (Set.Ici 0) η) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    perspectivePhi η u v =
      ⨆ (p : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (p.1 : ℝ) * s + (p.2 : ℝ) ≤ η s}),
        ((((p.1.1 : ℚ) : ℝ) * u + ((p.1.2 : ℚ) : ℝ) * v : ℝ) : EReal) := by
  let hηE : IsConvexERealOnIciZero (fun x ↦ (η x : EReal)) := ConvexOn.isConvexERealOnIciZero hη
  refine le_antisymm ?_ (iSup_le fun p ↦ affine_le_perspectivePhiEReal hηE
    (fun s hs ↦ EReal.coe_le_coe_iff.mpr (p.2 s hs)) hu hv)
  refine le_of_forall_coe_lt fun r hr ↦ ?_
  suffices ∃ p : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (p.1 : ℝ) * s + (p.2 : ℝ) ≤ η s},
      r ≤ ((p.1.1 : ℚ) : ℝ) * u + ((p.1.2 : ℚ) : ℝ) * v by
    obtain ⟨p, hp⟩ := this
    exact (EReal.coe_le_coe_iff.mpr hp).trans
      (le_iSup (fun q : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (p.1 : ℝ) * s + (p.2 : ℝ) ≤ η s} ↦
        ((((q.1.1 : ℚ) : ℝ) * u + ((q.1.2 : ℚ) : ℝ) * v : ℝ) : EReal)) p)
  rcases hv.eq_or_lt with rfl | hv_pos
  · rcases hu.eq_or_lt with rfl | hu_pos
    · rw [perspectivePhi_zero_zero, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr
      obtain ⟨a, b, hab⟩ := hηE.exists_affine_le
      obtain ⟨q₁, hq₁⟩ := exists_rat_lt a; obtain ⟨q₂, hq₂⟩ := exists_rat_lt b
      refine ⟨⟨(q₁, q₂), fun s hs ↦ ?_⟩, by rw [mul_zero, mul_zero, add_zero]; exact hr.le⟩
      have hreal : a * s + b ≤ η s := EReal.coe_le_coe_iff.mp (hab s hs)
      nlinarith
    · rw [perspectivePhi_of_zero_of_pos η hu_pos] at hr
      have hr_div : ((r / u : ℝ) : EReal) < recessionSlopeReal η := by
        by_contra hle; push Not at hle
        have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hu_pos.le)
        rw [show (u : EReal) * ((r / u : ℝ) : EReal) = (r : EReal) by
          rw [← EReal.coe_mul, mul_div_cancel₀ r hu_pos.ne']] at hmul
        exact not_lt_of_ge hmul hr
      rw [recessionSlopeReal_eq_iSup hη, lt_iSup_iff] at hr_div
      obtain ⟨⟨x₁, hx₁_pos⟩, hx₁_lt⟩ := hr_div
      rw [EReal.coe_lt_coe_iff] at hx₁_lt
      have hx₁_int : x₁ ∈ interior (effDom (fun x ↦ (η x : EReal))) := mem_interior.mpr
        ⟨Set.Ioi 0, fun x hx ↦ ⟨le_of_lt hx, EReal.coe_ne_top (η x)⟩, isOpen_Ioi, hx₁_pos⟩
      obtain ⟨m, c, hmc_eq, hmc_le⟩ := exists_supporting_line_of_mem_interior_effDom hηE hx₁_int
      have hmc_eq' : m * x₁ + c = η x₁ := by simpa using hmc_eq
      have hc_le : c ≤ η 0 := by have h0 := EReal.coe_le_coe_iff.mp (hmc_le 0 le_rfl); linarith
      have hm_gt : r / u < m := hx₁_lt.trans_le <| (div_le_iff₀ hx₁_pos).mpr (by linarith)
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn hm_gt; obtain ⟨q₂, hq₂_lt⟩ := exists_rat_lt c
      refine ⟨⟨(q₁, q₂), fun s hs ↦ ?_⟩, ?_⟩
      · have hreal : m * s + c ≤ η s := EReal.coe_le_coe_iff.mp (hmc_le s hs)
        nlinarith
      · rw [mul_zero, add_zero]; exact (div_lt_iff₀ hu_pos).mp hq₁_gt |>.le
  · rw [perspectivePhi_of_pos η u hv_pos, EReal.coe_lt_coe_iff] at hr
    let s₀ : ℝ := u / v; have hs₀ : 0 ≤ s₀ := div_nonneg hu hv_pos.le
    let ε : ℝ := η s₀ - r / v
    have hε : 0 < ε := by dsimp only [ε, s₀]; rw [sub_pos, div_lt_iff₀ hv_pos]; linarith
    let fAux : ℝ → ℝ := fun δ ↦ η (s₀ + δ) - ((η (s₀ + 1) - η (s₀ + δ)) / (1 - δ)) * δ
    have hfAux_cont : ContinuousAt fAux 0 := by
      have h1 : ContinuousAt (fun δ : ℝ ↦ η (s₀ + δ)) 0 :=
        hη_cont.continuousAt.comp (continuousAt_const.add continuousAt_id)
      exact h1.sub (((continuousAt_const.sub h1).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)).mul continuousAt_id)
    have hfAux_zero : fAux 0 = η s₀ := by simp [fAux]
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp <|
      inter_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        (hfAux_cont.eventually (lt_mem_nhds (show η s₀ - ε / 2 < fAux 0 by
          rw [hfAux_zero]; linarith)))
    let δ : ℝ := min (r₀ / 2) (1 / 4)
    have hδ_pos' : 0 < δ := lt_min (half_pos hr₀_pos) (by norm_num)
    obtain ⟨hδ_lt, hδ_gt⟩ := hr₀_sub <| show δ ∈ Metric.ball (0 : ℝ) r₀ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos']
      exact (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
    have hδ_lt_half : δ < 1 / 2 := hδ_lt
    have hfAux_gt : η s₀ - ε / 2 < fAux δ := hδ_gt
    let s₁ : ℝ := s₀ + δ; have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; linarith
    have hs₁_int : s₁ ∈ interior (effDom (fun x ↦ (η x : EReal))) := mem_interior.mpr
      ⟨Set.Ioi 0, fun x hx ↦ ⟨le_of_lt hx, EReal.coe_ne_top (η x)⟩, isOpen_Ioi, hs₁_pos⟩
    obtain ⟨m, c, hmc_eq, hmc_le⟩ := exists_supporting_line_of_mem_interior_effDom hηE hs₁_int
    have hmc_eq' : m * s₁ + c = η s₁ := by simpa using hmc_eq
    have hmc_one : m * (s₀ + 1) + c ≤ η (s₀ + 1) :=
      EReal.coe_le_coe_iff.mp (hmc_le (s₀ + 1) (by linarith))
    have hm_ub : m ≤ (η (s₀ + 1) - η (s₀ + δ)) / (1 - δ) := by
      rw [le_div_iff₀ (by linarith)]; dsimp only [s₁] at hmc_eq'; linarith
    have hmc_s₀ : η s₀ - ε / 2 < m * s₀ + c := by
      have hmul := mul_le_mul_of_nonneg_right hm_ub hδ_pos'.le
      dsimp only [fAux, s₁] at hfAux_gt hmc_eq'; linarith
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ :=
      exists_rat_btwn (sub_lt_self m (by positivity : 0 < ε / (4 * (s₀ + 1))))
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self c (by positivity : 0 < ε / 4))
    refine ⟨⟨(q₁, q₂), fun s hs ↦ ?_⟩, ?_⟩
    · have hreal : m * s + c ≤ η s := EReal.coe_le_coe_iff.mp (hmc_le s hs)
      nlinarith
    · have h1 : (m - (q₁ : ℝ)) * s₀ ≤ (ε / (4 * (s₀ + 1))) * (s₀ + 1) := by nlinarith
      have h2 : (ε / (4 * (s₀ + 1))) * (s₀ + 1) = ε / 4 := by
        field_simp [(by linarith : s₀ + 1 ≠ 0)]
      have hs₀_gt : r / v < (q₁ : ℝ) * s₀ + (q₂ : ℝ) := by dsimp only [ε] at hmc_s₀ h1 h2; linarith
      have hmul_v := mul_lt_mul_of_pos_left hs₀_gt hv_pos
      rw [mul_div_cancel₀ r hv_pos.ne', show v * ((q₁ : ℝ) * s₀ + (q₂ : ℝ)) =
        (q₁ : ℝ) * u + (q₂ : ℝ) * v by dsimp only [s₀]; field_simp [hv_pos.ne']] at hmul_v
      exact hmul_v.le

private lemma coeFn_toERealAEEqFun_linComb {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] (a b : ℝ) (f g : E) :
    (toERealAEEqFun μ (a • f + b • g) : X → EReal) =ᵐ[μ]
      fun ω ↦ ((a * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω +
        b * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω : ℝ) : EReal) := by
  filter_upwards [coeFn_toERealAEEqFun μ (a • f + b • g),
    AEEqFun.coeFn_add (a • KoetheFunctionSpace.toAEEqFun (μ := μ) f)
      (b • KoetheFunctionSpace.toAEEqFun (μ := μ) g),
    AEEqFun.coeFn_smul a (KoetheFunctionSpace.toAEEqFun (μ := μ) f),
    AEEqFun.coeFn_smul b (KoetheFunctionSpace.toAEEqFun (μ := μ) g)] with
    ω h_eq haddω hsm1ω hsm2ω
  rw [h_eq, map_add, map_smul, map_smul, haddω, Pi.add_apply, hsm1ω, hsm2ω,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma affine_toERealAEEqFun_le_aePerspectivePhiEReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {a b : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → ((a * s + b : ℝ) : EReal) ≤ η s)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    toERealAEEqFun μ (a • f + b • g) ≤
      aePerspectivePhiEReal μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g) := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_toERealAEEqFun_linComb μ a b f g,
    coeFn_aePerspectivePhiEReal_of_nonneg μ η hη
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf)
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hg),
    ae_nonneg_toAEEqFun μ hf, ae_nonneg_toAEEqFun μ hg] with ω hlin hphi hfω hgω
  rw [hlin, hphi]; exact affine_le_perspectivePhiEReal hη hab hfω hgω

/-- **Łoskot–Rudnicki's inequality for continuous convex functions between Köthe spaces**
(Proposition 2.1, continuous case): for any positive continuous linear operator
`U : E →L[ℝ] F` between Köthe function spaces (`[SigmaFinite μ₂]`), any `0 ≤ f, g` in `E`, and any
continuous convex `η : ℝ → ℝ` on `[0, ∞)`, `φ_η(U f, U g) ≤ Ũ φ_η(f, g)` in `X₂ →ₘ[μ₂] EReal`. -/
theorem loskot_rudnicki_inequality_continuous
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ₁ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη : ConvexOn ℝ (Set.Ici 0) η)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    aePerspectivePhi μ₂ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g)) ≤
      extPosOp μ₁ μ₂ U
        (aePerspectivePhi μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) := by
  let RatAff := {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (p.1 : ℝ) * s + (p.2 : ℝ) ≤ η s}
  let h : RatAff → E := fun p ↦ ((p.1.1 : ℚ) : ℝ) • f + ((p.1.2 : ℚ) : ℝ) • g
  have hsup_le :
      (⨆ p : RatAff, toERealAEEqFun μ₂ (U (h p))) ≤
        extPosOp μ₁ μ₂ U
          (aePerspectivePhi μ₁ η hη
            (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
            (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) :=
    iSup_le fun p ↦ le_extPosOp <|
      affine_toERealAEEqFun_le_aePerspectivePhiEReal μ₁ (ConvexOn.isConvexERealOnIciZero hη)
        (fun s hs ↦ EReal.coe_le_coe_iff.mpr (p.2 s hs)) hf hg
  refine le_trans ?_ hsup_le
  rw [← AEEqFun.coeFn_le]
  have hrep_p : ∀ p : RatAff,
      (toERealAEEqFun μ₂ (U (h p)) : X₂ → EReal) =ᵐ[μ₂]
        fun ω ↦ ((((p.1.1 : ℚ) : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω +
          ((p.1.2 : ℚ) : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω : ℝ) : EReal) :=
    fun p ↦ by
      have hUlin : U (h p) = ((p.1.1 : ℚ) : ℝ) • U f + ((p.1.2 : ℚ) : ℝ) • U g := by
        dsimp only [h]; rw [map_add, map_smul, map_smul]
      rw [hUlin]
      exact coeFn_toERealAEEqFun_linComb μ₂ ((p.1.1 : ℚ) : ℝ) ((p.1.2 : ℚ) : ℝ) (U f) (U g)
  filter_upwards [coeFn_aePerspectivePhi_of_nonneg μ₂ η hη
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU f hf))
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU g hg)),
    ae_nonneg_toAEEqFun μ₂ (hU f hf), ae_nonneg_toAEEqFun μ₂ (hU g hg),
    coeFn_iSup_countable (fun p : RatAff ↦ toERealAEEqFun μ₂ (U (h p))),
    ae_all_iff.mpr hrep_p] with ω hphiω hUfω hUgω hsupω hpω
  rw [hphiω, perspectivePhi_eq_iSup_rat_affine hη_cont hη hUfω hUgω, hsupω]
  exact iSup_le fun p ↦ (hpω p).symm.le.trans
    (le_iSup (fun q : RatAff ↦ (toERealAEEqFun μ₂ (U (h q)) : X₂ → EReal) ω) p)

/-- Endomorphism specialization of `loskot_rudnicki_inequality_continuous` for a positive continuous
linear operator `U : E →L[ℝ] E` on a Köthe function space `E` (`[SigmaFinite μ]`). -/
theorem loskot_rudnicki_inequality_endo_continuous
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E]
    {U : E →L[ℝ] E} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη : ConvexOn ℝ (Set.Ici 0) η)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    aePerspectivePhi μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (U g)) ≤
      extPosOp μ μ U
        (aePerspectivePhi μ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) :=
  loskot_rudnicki_inequality_continuous μ μ hU hη_cont hη hf hg

end ContinuousLoskotRudnicki

/-! ### General Extended-Real Łoskot–Rudnicki Inequality in Function KB-Spaces -/

section GeneralLoskotRudnicki

private lemma perspectivePhiEReal_eq_iSup_rat_affine_of_mem_interior {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (huv : u / v ∈ interior (effDom η)) :
    perspectivePhiEReal η u v =
      ⨆ (p : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s}),
        ((((p.1.1 : ℚ) : ℝ) * u + ((p.1.2 : ℚ) : ℝ) * v : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun p ↦ affine_le_perspectivePhiEReal hη
    (fun s hs ↦ p.2 s hs) hu hv.le)
  refine le_of_forall_coe_lt fun r hr ↦ ?_
  let s₀ : ℝ := u / v; have hs₀_mem : s₀ ∈ effDom η := interior_subset huv
  have hηs₀ : η s₀ = (((η s₀).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hs₀_mem.2 (hη.ne_bot hs₀_mem.1)).symm
  rw [perspectivePhiEReal_of_pos η u hv, hηs₀, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hr
  let ε : ℝ := (η s₀).toReal - r / v
  have hε : 0 < ε := by dsimp only [ε]; rw [sub_pos, div_lt_iff₀ hv]; linarith
  obtain ⟨m, c, hmc_eq, hmc_le⟩ := exists_supporting_line_of_mem_interior_effDom hη huv
  have hs₀_nonneg : 0 ≤ s₀ := div_nonneg hu hv.le
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ :=
    exists_rat_btwn (sub_lt_self m (by positivity : 0 < ε / (2 * (s₀ + 1))))
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self c (by positivity : 0 < ε / 2))
  let p : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s} :=
    ⟨(q₁, q₂), fun s hs ↦ (EReal.coe_le_coe_iff.mpr (by nlinarith)).trans (hmc_le s hs)⟩
  refine (EReal.coe_le_coe_iff.mpr ?_).trans (le_iSup (fun q : {p : ℚ × ℚ //
      ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s} ↦
    ((((q.1.1 : ℚ) : ℝ) * u + ((q.1.2 : ℚ) : ℝ) * v : ℝ) : EReal)) p)
  have h1 : (m - (q₁ : ℝ)) * s₀ ≤ (ε / (2 * (s₀ + 1))) * (s₀ + 1) := by nlinarith
  have h2 : (ε / (2 * (s₀ + 1))) * (s₀ + 1) = ε / 2 := by
    field_simp [(by linarith : s₀ + 1 ≠ 0)]
  have hs₀_gt : r / v < (q₁ : ℝ) * s₀ + (q₂ : ℝ) := by dsimp only [ε] at h1 h2; linarith
  have hmul := mul_lt_mul_of_pos_left hs₀_gt hv
  rw [mul_div_cancel₀ r hv.ne', show v * ((q₁ : ℝ) * s₀ + (q₂ : ℝ)) =
    (q₁ : ℝ) * u + (q₂ : ℝ) * v by dsimp only [s₀]; field_simp [hv.ne']] at hmul
  exact hmul.le

private lemma perspectivePhiEReal_zero_right_eq_iSup_rat_affine_of_not_bddAbove {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) {s₀ : ℝ} (hs₀ : s₀ ∈ effDom η)
    (hunb : ¬ BddAbove (effDom η)) {u : ℝ} (hu : 0 < u) :
    perspectivePhiEReal η u 0 =
      ⨆ (p : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s}),
        ((((p.1.1 : ℚ) : ℝ) * u + ((p.1.2 : ℚ) : ℝ) * 0 : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun p ↦ affine_le_perspectivePhiEReal hη
    (fun s hs ↦ p.2 s hs) hu.le le_rfl)
  refine le_of_forall_coe_lt fun r hr ↦ ?_
  rw [perspectivePhiEReal_of_zero_of_pos η hu] at hr
  have hr_div : ((r / u : ℝ) : EReal) < recessionSlope η := by
    by_contra hle; push Not at hle
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hu.le)
    rw [show (u : EReal) * ((r / u : ℝ) : EReal) = (r : EReal) by
      rw [← EReal.coe_mul, mul_div_cancel₀ r hu.ne']] at hmul
    exact not_lt_of_ge hmul hr
  obtain ⟨z, hz_gt, hz_lt⟩ := exists_between hr_div
  have hz_bot : z ≠ ⊥ := fun hbot ↦ not_lt_of_ge (bot_le : (⊥ : EReal) ≤ _) (hbot ▸ hz_gt)
  have hz_top : z ≠ ⊤ := fun htop ↦ not_lt_of_ge (le_top : _ ≤ (⊤ : EReal)) (htop ▸ hz_lt)
  have hz_eq : ((z.toReal : ℝ) : EReal) = z := EReal.coe_toReal hz_top hz_bot
  have hz_real_gt : r / u < z.toReal := EReal.coe_lt_coe_iff.mp (hz_eq ▸ hz_gt)
  have hall_ge : ∀ x ≥ s₀, x ∈ effDom η := fun x hx ↦ by
    have hnot : ¬ ∀ y ∈ effDom η, y ≤ x := fun h ↦ hunb ⟨x, h⟩
    push Not at hnot; obtain ⟨y, hyD, hxy⟩ := hnot
    exact (convex_effDom hη).ordConnected.out hs₀ hyD ⟨hx, hxy.le⟩
  let δ : ℝ := (z.toReal - r / u) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h1 : Tendsto (fun x : ℝ ↦ |(η s₀).toReal| / x) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := |(η s₀).toReal|)).div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ |s₀| / x) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := |s₀|)).div_atTop tendsto_id
  have h3 : Tendsto (fun x : ℝ ↦ |r / u| * (|s₀| / x)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := |r / u|)).mul h2
  obtain ⟨x₁, hx₁_z, hx₁_gt, hx₁_b1, hx₁_b2, hx₁_b3⟩ :=
    (((tendsto_div_recessionSlope hη).eventually (lt_mem_nhds hz_lt)).and
      ((eventually_gt_atTop (s₀ + 1)).and
        ((h1.eventually (Iio_mem_nhds hδ)).and
          ((h2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
            (h3.eventually (Iio_mem_nhds hδ)))))).exists
  have hx₁_pos : 0 < x₁ := by linarith [hs₀.1]
  have hx₁_dom : x₁ ∈ effDom η := hall_ge x₁ (by linarith)
  have hx₁_int : x₁ ∈ interior (effDom η) := mem_interior.mpr
    ⟨Set.Ioo s₀ (x₁ + 1), Set.Ioo_subset_Icc_self.trans
      ((convex_effDom hη).ordConnected.out hs₀ (hall_ge (x₁ + 1) (by linarith))),
      isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  have hηx₁ : η x₁ = (((η x₁).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hx₁_dom.2 (hη.ne_bot hx₁_dom.1)).symm
  have hx₁_div_gt : z.toReal < (η x₁).toReal / x₁ := by
    rwa [hηx₁, ← EReal.coe_div, ← hz_eq, EReal.coe_lt_coe_iff] at hx₁_z
  obtain ⟨m, c, hmc_eq, hmc_le⟩ := exists_supporting_line_of_mem_interior_effDom hη hx₁_int
  have hc_le : c ≤ (η s₀).toReal - m * s₀ := by
    have h0 := hmc_le s₀ hs₀.1
    rw [← EReal.coe_toReal hs₀.2 (hη.ne_bot hs₀.1), EReal.coe_le_coe_iff] at h0; linarith
  have hm_ge : ((η x₁).toReal - (η s₀).toReal) / (x₁ - s₀) ≤ m := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hm_gt : r / u < m := by
    have hsub_pos : 0 < x₁ - s₀ := by linarith
    have hs₀_le : s₀ / x₁ ≤ |s₀| / x₁ := div_le_div_of_nonneg_right (le_abs_self s₀) hx₁_pos.le
    have hs₀_neg_le : -(|s₀| / x₁) ≤ s₀ / x₁ := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le s₀) hx₁_pos.le
    have hηs₀_le : (η s₀).toReal / x₁ ≤ |(η s₀).toReal| / x₁ :=
      div_le_div_of_nonneg_right (le_abs_self _) hx₁_pos.le
    have hru_bound : -(r / u) * (s₀ / x₁) ≤ |r / u| * (|s₀| / x₁) := by
      calc -(r / u) * (s₀ / x₁) ≤ |-(r / u) * (s₀ / x₁)| := le_abs_self _
        _ = |r / u| * |s₀ / x₁| := by rw [abs_mul, abs_neg]
        _ = |r / u| * (|s₀| / x₁) := by rw [abs_div s₀ x₁, abs_of_pos hx₁_pos]
    have hnum : (r / u) * (1 - s₀ / x₁) < (η x₁).toReal / x₁ - (η s₀).toReal / x₁ := by
      dsimp only [δ] at hx₁_b1 hx₁_b3; linarith
    have hmul_x₁ := mul_lt_mul_of_pos_left hnum hx₁_pos
    rw [show x₁ * ((r / u) * (1 - s₀ / x₁)) = (r / u) * (x₁ - s₀) by field_simp [hx₁_pos.ne'],
      show x₁ * ((η x₁).toReal / x₁ - (η s₀).toReal / x₁) = (η x₁).toReal - (η s₀).toReal by
        field_simp [hx₁_pos.ne']] at hmul_x₁
    exact ((lt_div_iff₀ hsub_pos).mpr hmul_x₁).trans_le hm_ge
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn hm_gt; obtain ⟨q₂, hq₂_lt⟩ := exists_rat_lt c
  let p : {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s} :=
    ⟨(q₁, q₂), fun s hs ↦ (EReal.coe_le_coe_iff.mpr (by nlinarith)).trans (hmc_le s hs)⟩
  refine (EReal.coe_le_coe_iff.mpr ?_).trans (le_iSup (fun q : {p : ℚ × ℚ //
      ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s} ↦
    ((((q.1.1 : ℚ) : ℝ) * u + ((q.1.2 : ℚ) : ℝ) * 0 : ℝ) : EReal)) p)
  rw [mul_zero, add_zero]; exact ((div_lt_iff₀ hu).mp hq₁_gt).le

private lemma kb_pos_part_top_bound
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ₁ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {f g d : E} (hf : 0 ≤ f) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hd_top : ∀ᵐ ω ∂μ₁, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) d ω →
      (aePerspectivePhiEReal μ₁ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) : X₁ → EReal) ω = ⊤) :
    ∀ᵐ ω ∂μ₂, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U d) ω →
      (extPosOp μ₁ μ₂ U
        (aePerspectivePhiEReal μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) : X₂ → EReal) ω = ⊤ := by
  obtain ⟨a₀, b₀, hab₀⟩ := hη.exists_affine_le
  let base : E := a₀ • f + b₀ • g; let h : ℕ → E := fun n ↦ base + (n : ℝ) • d
  have hh_le : ∀ n : ℕ, toERealAEEqFun μ₁ (h n) ≤ aePerspectivePhiEReal μ₁ η hη
      (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
      (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) := fun n ↦ by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [coeFn_toERealAEEqFun_linComb μ₁ 1 (n : ℝ) base d,
      coeFn_toERealAEEqFun_linComb μ₁ a₀ b₀ f g, coeFn_toERealAEEqFun μ₁ base,
      coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
      ae_nonneg_toAEEqFun μ₁ hf, ae_nonneg_toAEEqFun μ₁ hg,
      ae_nonneg_toAEEqFun μ₁ hd, hd_top] with ω hlin1 hlin2 hb_eq hphiω hfω hgω hdω hdtopω
    have h1 : (toERealAEEqFun μ₁ (h n) : X₁ → EReal) ω =
        ((KoetheFunctionSpace.toAEEqFun (μ := μ₁) base ω +
          (n : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₁) d ω : ℝ) : EReal) := by
      simpa only [h, one_smul, one_mul] using hlin1
    rw [h1]
    rcases hdω.eq_or_lt with hd0 | hdpos
    · have hb_val : ((KoetheFunctionSpace.toAEEqFun (μ := μ₁) base ω : ℝ) : EReal) =
          ((a₀ * KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω +
            b₀ * KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω : ℝ) : EReal) :=
        hb_eq.symm.trans hlin2
      rw [← hd0, mul_zero, add_zero, hb_val, hphiω]
      exact affine_le_perspectivePhiEReal hη hab₀ hfω hgω
    · rw [hdtopω hdpos]; exact le_top
  have hrep_n : ∀ n : ℕ, (toERealAEEqFun μ₂ (U (h n)) : X₂ → EReal) =ᵐ[μ₂]
      fun ω ↦ ((KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U base) ω +
        (n : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U d) ω : ℝ) : EReal) := fun n ↦ by
    have hUlin : U (h n) = (1 : ℝ) • U base + (n : ℝ) • U d := by
      dsimp only [h]; rw [map_add, map_smul, one_smul]
    rw [hUlin]
    filter_upwards [coeFn_toERealAEEqFun_linComb μ₂ 1 (n : ℝ) (U base) (U d)] with ω hω
    simpa only [one_mul] using hω
  filter_upwards [ae_all_iff.mpr fun n ↦
      AEEqFun.coeFn_le.mpr (le_extPosOp (μ₂ := μ₂) (U := U) (hh_le n)),
    ae_all_iff.mpr hrep_n] with ω hleω hrepω hUd_pos
  refine le_antisymm le_top (le_of_forall_coe_lt fun r _ ↦ ?_)
  let u0 := KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U base) ω
  let v0 := KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U d) ω
  obtain ⟨n, hn⟩ := exists_nat_ge ((r - u0) / v0)
  have hmul := (div_le_iff₀ hUd_pos).mp hn
  exact (EReal.coe_le_coe_iff.mpr (by dsimp only [u0, v0] at hmul; linarith)).trans
    ((hrepω n).symm.le.trans (hleω n))

private lemma recessionSlope_eq_top_of_eventually_top {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) (htop : ∀ᶠ x : ℝ in atTop, η x = ⊤) :
    recessionSlope η = ⊤ := by
  refine tendsto_nhds_unique (tendsto_div_recessionSlope hη) (tendsto_const_nhds.congr' ?_)
  filter_upwards [htop, eventually_gt_atTop (0 : ℝ)] with x hx hx_pos
  rw [hx, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hx_pos) (EReal.coe_ne_top x)]

private lemma kb_boundary_eq_locus_bound
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) {sBd : ℝ} (hsBd : 0 ≤ sBd) :
    ∀ᵐ ω ∂μ₂,
      KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U |f - sBd • g|) ω = 0 →
        perspectivePhiEReal η
            (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω)
            (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω) ≤
          (extPosOp μ₁ μ₂ U
            (aePerspectivePhiEReal μ₁ η hη
              (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
              (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) : X₂ → EReal) ω := by
  let dEq : E := |f - sBd • g|; have hdEq : 0 ≤ dEq := abs_nonneg _
  let A : Set X₁ := {ω : X₁ | KoetheFunctionSpace.toAEEqFun (μ := μ₁) dEq ω = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (AEEqFun.measurable _) measurable_const
  let fIn := KoetheFunctionSpace.indicator (μ := μ₁) hA f
  let gIn := KoetheFunctionSpace.indicator (μ := μ₁) hA g
  let fOut := KoetheFunctionSpace.indicator (μ := μ₁) hA.compl f
  let gOut := KoetheFunctionSpace.indicator (μ := μ₁) hA.compl g
  have hsplit : ∀ x : E, x = KoetheFunctionSpace.indicator (μ := μ₁) hA x +
      KoetheFunctionSpace.indicator (μ := μ₁) hA.compl x := fun x ↦ by
    simpa only [Set.union_compl_self, KoetheFunctionSpace.indicator_univ,
      ContinuousLinearMap.id_apply] using
      KoetheFunctionSpace.indicator_union_of_disjoint (μ := μ₁) hA hA.compl disjoint_compl_right x
  have hf_split : f = fIn + fOut := hsplit f
  have hg_split : g = gIn + gOut := hsplit g
  have hae_d0 : (KoetheFunctionSpace.toAEEqFun (μ := μ₁) dEq : X₁ → ℝ) =ᵐ[μ₁]
      fun ω ↦ |KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω -
        sBd * KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω| := by
    filter_upwards [AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ₁) (f - sBd • g)),
      AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
        (sBd • KoetheFunctionSpace.toAEEqFun (μ := μ₁) g),
      AEEqFun.coeFn_smul sBd (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)] with ω habs hsub hsm
    dsimp only [dEq]
    rw [KoetheFunctionSpace.toAEEqFun_abs, habs, map_sub, map_smul, hsub, Pi.sub_apply, hsm,
      Pi.smul_apply, smul_eq_mul]
  have hfIn_eq : fIn = sBd • gIn := KoetheFunctionSpace.ext_ae (μ := μ₁) <| by
    filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA f,
      KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA g,
      AEEqFun.coeFn_smul sBd (KoetheFunctionSpace.toAEEqFun (μ := μ₁) gIn), hae_d0] with
      ω hfInω hgInω hsmω hd0ω
    rw [map_smul, hsmω, Pi.smul_apply, smul_eq_mul, hfInω, hgInω]
    by_cases hω : ω ∈ A
    · have h0 : KoetheFunctionSpace.toAEEqFun (μ := μ₁) dEq ω = 0 := hω
      rw [hd0ω, abs_eq_zero, sub_eq_zero] at h0; simp [hω, h0]
    · simp [hω]
  obtain ⟨a₀, b₀, hab₀⟩ := hη.exists_affine_le
  have hfOut_zero := ae_apply_indicator_compl_eq_zero_of_isKBSpace μ₁ μ₂
    hU hA hdEq hf (Eventually.of_forall fun _ hω ↦ hω)
  have hgOut_zero := ae_apply_indicator_compl_eq_zero_of_isKBSpace μ₁ μ₂
    hU hA hdEq hg (Eventually.of_forall fun _ hω ↦ hω)
  have hUfg_eq : ∀ᵐ ω ∂μ₂, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U dEq) ω = 0 →
      KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω =
        sBd * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gIn) ω ∧
      KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω =
        KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gIn) ω := by
    filter_upwards [hfOut_zero, hgOut_zero,
      AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U fIn))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U fOut)),
      AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gIn))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gOut)),
      AEEqFun.coeFn_smul sBd (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gIn))] with
      ω hfO0 hgO0 hfadd hgadd hfsm hdEq0
    refine ⟨?_, ?_⟩
    · have h1 : U f = U fIn + U fOut := by conv_lhs => rw [hf_split, map_add]
      rw [h1, map_add, hfadd, Pi.add_apply, hfO0 hdEq0, add_zero, hfIn_eq, map_smul, map_smul,
        hfsm, Pi.smul_apply, smul_eq_mul]
    · have h1 : U g = U gIn + U gOut := by conv_lhs => rw [hg_split, map_add]
      rw [h1, map_add, hgadd, Pi.add_apply, hgO0 hdEq0, add_zero]
  by_cases hsBd_top : η sBd = ⊤
  · have hgIn_top : ∀ᵐ ω ∂μ₁, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) gIn ω →
        (aePerspectivePhiEReal μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) : X₁ → EReal) ω = ⊤ := by
      filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
        KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA g, hae_d0] with
        ω hphiω hgInω hd0ω hgIn_pos
      rw [hgInω] at hgIn_pos
      have hω : ω ∈ A := by by_contra hnot; simp [hnot] at hgIn_pos
      rw [Set.indicator_of_mem hω] at hgIn_pos
      have h0 : KoetheFunctionSpace.toAEEqFun (μ := μ₁) dEq ω = 0 := hω
      rw [hd0ω, abs_eq_zero, sub_eq_zero] at h0
      rw [hphiω, perspectivePhiEReal_of_pos η _ hgIn_pos, h0,
        mul_div_cancel_right₀ sBd hgIn_pos.ne', hsBd_top,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hgIn_pos)]
    have hUgIn_top := kb_pos_part_top_bound μ₁ μ₂ (U := U) hη hf hg
      (koetheIndicator_nonneg (μ₁ := μ₁) hA hg) hgIn_top
    have hUbase_le := AEEqFun.coeFn_le.mpr (le_extPosOp (μ₂ := μ₂) (U := U)
      (affine_toERealAEEqFun_le_aePerspectivePhiEReal μ₁ hη hab₀ hf hg))
    filter_upwards [hUbase_le, coeFn_toERealAEEqFun_linComb μ₂ a₀ b₀ (U f) (U g), hUfg_eq,
      hUgIn_top, ae_nonneg_toAEEqFun μ₂ (hU g hg)] with ω hb_le hblin hfg_eq hgITop hUgω hdEq0
    obtain ⟨hUf_eq, hUg_eq⟩ := hfg_eq hdEq0
    rcases hUgω.eq_or_lt with hUg0 | hUgpos
    · have hUf0 : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω = 0 := by
        rw [hUf_eq, ← hUg_eq, ← hUg0, mul_zero]
      rw [← hUg0, hUf0, perspectivePhiEReal_zero_zero]
      have hb0 : (toERealAEEqFun μ₂ (U (a₀ • f + b₀ • g)) : X₂ → EReal) ω = 0 := by
        have hUb : U (a₀ • f + b₀ • g) = a₀ • U f + b₀ • U g := by rw [map_add, map_smul, map_smul]
        rw [hUb, hblin, hUf0, ← hUg0, mul_zero, mul_zero, add_zero, EReal.coe_zero]
      exact hb0 ▸ hb_le
    · rw [hgITop (hUg_eq ▸ hUgpos)]; exact le_top
  · let cBd : ℝ := (η sBd).toReal
    let tail : E := a₀ • fOut + b₀ • gOut; let hBd : E := cBd • gIn + (1 : ℝ) • tail
    have hhBd_le : toERealAEEqFun μ₁ hBd ≤ aePerspectivePhiEReal μ₁ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [coeFn_toERealAEEqFun_linComb μ₁ cBd 1 gIn tail,
        coeFn_toERealAEEqFun_linComb μ₁ a₀ b₀ fOut gOut, coeFn_toERealAEEqFun μ₁ tail,
        coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
        ae_nonneg_toAEEqFun μ₁ hf, ae_nonneg_toAEEqFun μ₁ hg,
        KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA g,
        KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA.compl f,
        KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA.compl g, hae_d0] with
        ω hlin1 hlin2 htail_eq hphiω hfω hgω hgInω hfOutω hgOutω hd0ω
      have htail_val : KoetheFunctionSpace.toAEEqFun (μ := μ₁) tail ω =
          a₀ * KoetheFunctionSpace.toAEEqFun (μ := μ₁) fOut ω +
            b₀ * KoetheFunctionSpace.toAEEqFun (μ := μ₁) gOut ω :=
        EReal.coe_eq_coe_iff.mp (htail_eq.symm.trans hlin2)
      rw [hlin1, one_mul, htail_val, hphiω, hgInω, hfOutω, hgOutω]
      by_cases hω : ω ∈ A
      · have h0 : KoetheFunctionSpace.toAEEqFun (μ := μ₁) dEq ω = 0 := hω
        rw [hd0ω, abs_eq_zero, sub_eq_zero] at h0
        simp only [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
          mul_zero, add_zero]
        rcases hgω.eq_or_lt with hg0 | hgpos
        · rw [h0, ← hg0, mul_zero, mul_zero, perspectivePhiEReal_zero_zero, EReal.coe_zero]
        · rw [perspectivePhiEReal_of_pos η _ hgpos, h0, mul_div_cancel_right₀ sBd hgpos.ne',
            ← EReal.coe_toReal hsBd_top (hη.ne_bot hsBd), ← EReal.coe_mul, mul_comm cBd]
      · simp only [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω),
          mul_zero, zero_add]
        exact affine_le_perspectivePhiEReal hη hab₀ hfω hgω
    have hUhBd_rep : (toERealAEEqFun μ₂ (U hBd) : X₂ → EReal) =ᵐ[μ₂]
        fun ω ↦ ((cBd * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gIn) ω +
          (a₀ * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U fOut) ω +
            b₀ * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U gOut) ω) : ℝ) : EReal) := by
      have hUlin : U hBd = cBd • U gIn + (1 : ℝ) • U tail := by
        dsimp only [hBd]; rw [map_add, map_smul, map_smul]
      have hUtail : U tail = a₀ • U fOut + b₀ • U gOut := by
        dsimp only [tail]; rw [map_add, map_smul, map_smul]
      rw [hUlin]
      filter_upwards [coeFn_toERealAEEqFun_linComb μ₂ cBd 1 (U gIn) (U tail),
        coeFn_toERealAEEqFun_linComb μ₂ a₀ b₀ (U fOut) (U gOut),
        coeFn_toERealAEEqFun μ₂ (U tail)] with ω h1 h2 h3
      rw [h1, one_mul, EReal.coe_eq_coe_iff.mp (h3.symm.trans (hUtail ▸ h2))]
    filter_upwards [AEEqFun.coeFn_le.mpr (le_extPosOp (μ₂ := μ₂) (U := U) hhBd_le),
      hUhBd_rep, hfOut_zero, hgOut_zero, hUfg_eq, ae_nonneg_toAEEqFun μ₂ (hU g hg)] with
      ω hh_le hh_eq hfO0 hgO0 hfg_eq hUgω hdEq0
    obtain ⟨hUf_eq, hUg_eq⟩ := hfg_eq hdEq0
    have hUh_val : (toERealAEEqFun μ₂ (U hBd) : X₂ → EReal) ω =
        ((cBd * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω : ℝ) : EReal) := by
      rw [hh_eq, hfO0 hdEq0, hgO0 hdEq0, hUg_eq, mul_zero, mul_zero, add_zero, add_zero]
    rcases hUgω.eq_or_lt with hUg0 | hUgpos
    · have hUf0 : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω = 0 := by
        rw [hUf_eq, ← hUg_eq, ← hUg0, mul_zero]
      rw [← hUg0, hUf0, perspectivePhiEReal_zero_zero]
      have hh0 : (toERealAEEqFun μ₂ (U hBd) : X₂ → EReal) ω = 0 := by
        rw [hUh_val, ← hUg0, mul_zero, EReal.coe_zero]
      exact hh0 ▸ hh_le
    · rw [perspectivePhiEReal_of_pos η _ hUgpos, hUf_eq, hUg_eq,
        mul_div_cancel_right₀ sBd (hUg_eq ▸ hUgpos).ne',
        ← EReal.coe_toReal hsBd_top (hη.ne_bot hsBd), ← EReal.coe_mul, mul_comm _ cBd]
      rw [hUh_val, hUg_eq] at hh_le; exact hh_le

private lemma abs_sub_smul_decomp {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] (f g : E) (a : ℝ) :
    |f - a • g| = (f - a • g) + (2 : ℝ) • (a • g - f)⁺ := by
  calc |f - a • g| = (f - a • g)⁺ + (f - a • g)⁻ := riesz_abs_eq_posPart_add_negPart _
    _ = ((f - a • g)⁺ - (f - a • g)⁻) + (2 : ℝ) • (f - a • g)⁻ := by
      rw [two_smul, sub_add_add_cancel]
    _ = (f - a • g) + (2 : ℝ) • (a • g - f)⁺ := by
      rw [← riesz_eq_posPart_sub_negPart, negPart_def, posPart_def, neg_sub]

private lemma ae_linear_comb_rep {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] (c₁ c₂ : ℝ) (u v : E) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (c₁ • u + c₂ • v) : X → ℝ) =ᵐ[μ]
      fun ω ↦ c₁ * KoetheFunctionSpace.toAEEqFun (μ := μ) u ω +
        c₂ * KoetheFunctionSpace.toAEEqFun (μ := μ) v ω := by
  filter_upwards [AEEqFun.coeFn_add (c₁ • KoetheFunctionSpace.toAEEqFun (μ := μ) u)
      (c₂ • KoetheFunctionSpace.toAEEqFun (μ := μ) v),
    AEEqFun.coeFn_smul c₁ (KoetheFunctionSpace.toAEEqFun (μ := μ) u),
    AEEqFun.coeFn_smul c₂ (KoetheFunctionSpace.toAEEqFun (μ := μ) v)] with ω hadd h1 h2
  rw [map_add, map_smul, map_smul, hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]

private lemma ae_posPart_lin_pos_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] (c₁ c₂ : ℝ) (u v : E) :
    ∀ᵐ ω ∂μ, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ) (c₁ • u + c₂ • v)⁺ ω ↔
      0 < c₁ * KoetheFunctionSpace.toAEEqFun (μ := μ) u ω +
        c₂ * KoetheFunctionSpace.toAEEqFun (μ := μ) v ω := by
  filter_upwards [AEEqFun.coeFn_sup (KoetheFunctionSpace.toAEEqFun (μ := μ) (c₁ • u + c₂ • v)) 0,
    (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] ℝ) : X → ℝ) =ᵐ[μ] 0),
    ae_linear_comb_rep μ c₁ c₂ u v] with ω hsup h0 hlin
  rw [posPart_def, KoetheFunctionSpace.toAEEqFun_sup, map_zero, hsup, h0, Pi.zero_apply,
    lt_max_iff, lt_self_iff_false, or_false, hlin]

/-- **General Łoskot–Rudnicki inequality in function KB-spaces**
(Proposition 2.1): for any function KB-space `E` over `(X₁, μ₁)`, any Köthe
function space `F` over `(X₂, μ₂)` (`[SigmaFinite μ₂]`), any positive continuous
linear operator `U : E →L[ℝ] F`, any `0 ≤ f, g` in `E`, and any extended-real convex function
`η : ℝ → EReal` on `[0, ∞)` (`IsConvexERealOnIciZero η`),
`φ_η(U f, U g) ≤ Ũ φ_η(f, g)` in `X₂ →ₘ[μ₂] EReal`. -/
theorem loskot_rudnicki_inequality_ereal
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    aePerspectivePhiEReal μ₂ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g)) ≤
      extPosOp μ₁ μ₂ U
        (aePerspectivePhiEReal μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) := by
  by_cases hne : (effDom η).Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    by_cases hsub : ∃ x₂ ∈ effDom η, x₂ ≠ x₁
    · obtain ⟨x₂, hx₂, hne₁₂⟩ := hsub
      let RatAff := {p : ℚ × ℚ // ∀ s : ℝ, 0 ≤ s → (((p.1 : ℝ) * s + (p.2 : ℝ) : ℝ) : EReal) ≤ η s}
      let h : RatAff → E := fun p ↦ ((p.1.1 : ℚ) : ℝ) • f + ((p.1.2 : ℚ) : ℝ) • g
      let W : X₂ →ₘ[μ₂] EReal := ⨆ p : RatAff, toERealAEEqFun μ₂ (U (h p))
      have hW_le : W ≤ extPosOp μ₁ μ₂ U (aePerspectivePhiEReal μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) := iSup_le fun p ↦ le_extPosOp
        (affine_toERealAEEqFun_le_aePerspectivePhiEReal μ₁ hη (fun s hs ↦ p.2 s hs) hf hg)
      have hrep_p : ∀ p : RatAff, (toERealAEEqFun μ₂ (U (h p)) : X₂ → EReal) =ᵐ[μ₂]
          fun ω ↦ ((((p.1.1 : ℚ) : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω +
            ((p.1.2 : ℚ) : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω : ℝ) : EReal) :=
        fun p ↦ by
          have hUlin : U (h p) = ((p.1.1 : ℚ) : ℝ) • U f + ((p.1.2 : ℚ) : ℝ) • U g := by
            dsimp only [h]; rw [map_add, map_smul, map_smul]
          rw [hUlin]
          exact coeFn_toERealAEEqFun_linComb μ₂ ((p.1.1 : ℚ) : ℝ) ((p.1.2 : ℚ) : ℝ) (U f) (U g)
      let a : ℝ := sInf (effDom η)
      have ha_nonneg : 0 ≤ a := Real.sInf_nonneg fun _ hx ↦ hx.1
      have ha_le_dom : ∀ s ∈ effDom η, a ≤ s := fun s hs ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ hs
      let dLow : E := (a • g - f)⁺
      have hdLow_top : ∀ᵐ ω ∂μ₁, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) dLow ω →
          (aePerspectivePhiEReal μ₁ η hη
            (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
            (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) : X₁ → EReal) ω = ⊤ := by
        filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
            ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
            ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
          ae_nonneg_toAEEqFun μ₁ hf, ae_nonneg_toAEEqFun μ₁ hg,
          ae_posPart_lin_pos_iff μ₁ a (-1) g f] with ω hphiω hfω hgω hiff hdpos
        have hlt : 0 < a * KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω +
            (-1) * KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω :=
          hiff.mp (by simpa only [dLow, neg_smul, one_smul, sub_eq_add_neg] using hdpos)
        have hgpos : 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω := by nlinarith
        have htop : η (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω /
            KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω) = ⊤ := by
          by_contra hnt
          have hle := (le_div_iff₀ hgpos).mp (ha_le_dom _ ⟨div_nonneg hfω hgpos.le, hnt⟩)
          linarith
        rw [hphiω, perspectivePhiEReal_of_pos η _ hgpos, htop,
          EReal.mul_top_of_pos (EReal.coe_pos.mpr hgpos)]
      have hUdLow_top := kb_pos_part_top_bound μ₁ μ₂ (U := U) hη hf hg (posPart_nonneg _) hdLow_top
      have hBd_a := kb_boundary_eq_locus_bound μ₁ μ₂ hU hη hf hg ha_nonneg
      have hdecomp_a : U |f - a • g| = (U f - a • U g) + (2 : ℝ) • U dLow := by
        simpa only [map_add, map_sub, map_smul] using congrArg U (abs_sub_smul_decomp f g a)
      have hW_int : ∀ᵐ ω ∂μ₂, ∀ y₁ y₂ : ℝ, y₁ ∈ effDom η → y₂ ∈ effDom η →
          0 < KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω →
          y₁ < KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω /
            KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω →
          KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω /
            KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω < y₂ →
          perspectivePhiEReal η
              (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω)
              (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω) ≤
            (extPosOp μ₁ μ₂ U
              (aePerspectivePhiEReal μ₁ η hη
                (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
                (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) : X₂ → EReal) ω := by
        filter_upwards [ae_nonneg_toAEEqFun μ₂ (hU f hf), AEEqFun.coeFn_le.mpr hW_le,
          coeFn_iSup_countable (fun p : RatAff ↦ toERealAEEqFun μ₂ (U (h p))),
          ae_all_iff.mpr hrep_p] with ω hUfω hWω hsupω hpω y₁ y₂ hy₁ hy₂ hUgpos h1 h2
        rw [perspectivePhiEReal_eq_iSup_rat_affine_of_mem_interior hη hUfω hUgpos
          (mem_interior.mpr ⟨Set.Ioo y₁ y₂, Set.Ioo_subset_Icc_self.trans
            ((convex_effDom hη).ordConnected.out hy₁ hy₂), isOpen_Ioo, ⟨h1, h2⟩⟩)]
        exact iSup_le fun p ↦ ((hpω p).symm.le.trans (le_iSup (fun q : RatAff ↦
          (toERealAEEqFun μ₂ (U (h q)) : X₂ → EReal) ω) p)).trans (hsupω ▸ hWω)
      have hae_upper : ∀ᵐ ω ∂μ₂,
          a * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω ≤
            KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω →
          KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω ≠
            a * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω →
          perspectivePhiEReal η
              (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω)
              (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω) ≤
            (extPosOp μ₁ μ₂ U
              (aePerspectivePhiEReal μ₁ η hη
                (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
                (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) : X₂ → EReal) ω := by
        by_cases hbdd : BddAbove (effDom η)
        · let b : ℝ := sSup (effDom η)
          have hb_ge_dom : ∀ s ∈ effDom η, s ≤ b := fun s hs ↦ le_csSup hbdd hs
          have hab_lt : a < b := by
            have ha1 := ha_le_dom x₁ hx₁; have ha2 := ha_le_dom x₂ hx₂
            have hb1 := hb_ge_dom x₁ hx₁; have hb2 := hb_ge_dom x₂ hx₂
            rcases lt_or_gt_of_ne hne₁₂ with h21 | h12 <;> linarith
          have hb_nonneg : 0 ≤ b := ha_nonneg.trans hab_lt.le
          have hrec_top : recessionSlope η = ⊤ := recessionSlope_eq_top_of_eventually_top hη <| by
            filter_upwards [eventually_gt_atTop b] with x hx
            by_contra hnt; exact not_lt_of_ge (hb_ge_dom x ⟨(hb_nonneg.trans_lt hx).le, hnt⟩) hx
          let dHigh : E := (f - b • g)⁺
          have hdHigh_top : ∀ᵐ ω ∂μ₁, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) dHigh ω →
              (aePerspectivePhiEReal μ₁ η hη
                (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
                (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) : X₁ → EReal) ω = ⊤ := by
            filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
                ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
                ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
              ae_nonneg_toAEEqFun μ₁ hf, ae_nonneg_toAEEqFun μ₁ hg,
              ae_posPart_lin_pos_iff μ₁ 1 (-b) f g] with ω hphiω hfω hgω hiff hdpos
            have hlt : 0 < 1 * KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω +
                (-b) * KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω :=
              hiff.mp (by simpa only [dHigh, one_smul, neg_smul, sub_eq_add_neg] using hdpos)
            rw [hphiω]
            rcases hgω.eq_or_lt with hg0 | hgpos
            · have hfpos : 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω := by
                rw [← hg0] at hlt; linarith
              rw [← hg0, perspectivePhiEReal_of_zero_of_pos η hfpos, hrec_top,
                EReal.mul_top_of_pos (EReal.coe_pos.mpr hfpos)]
            · have htop : η (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω /
                  KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω) = ⊤ := by
                by_contra hnt
                have hle := (div_le_iff₀ hgpos).mp (hb_ge_dom _ ⟨div_nonneg hfω hgpos.le, hnt⟩)
                linarith
              rw [perspectivePhiEReal_of_pos η _ hgpos, htop,
                EReal.mul_top_of_pos (EReal.coe_pos.mpr hgpos)]
          have hUdHigh_top := kb_pos_part_top_bound μ₁ μ₂ (U := U) hη hf hg (posPart_nonneg _)
            hdHigh_top
          have hBd_b := kb_boundary_eq_locus_bound μ₁ μ₂ hU hη hf hg hb_nonneg
          have hdecomp_b : U |f - b • g| = (b • U g - U f) + (2 : ℝ) • U dHigh := by
            have h2 := congrArg U (abs_sub_smul_decomp (b • g) f 1)
            rw [one_smul, abs_sub_comm] at h2; simpa only [map_add, map_sub, map_smul] using h2
          filter_upwards [ae_nonneg_toAEEqFun μ₂ (hU g hg),
            ae_nonneg_toAEEqFun μ₂ (hU dHigh (posPart_nonneg _)),
            ae_nonneg_toAEEqFun μ₂ (hU |f - b • g| (abs_nonneg _)),
            hW_int, hUdHigh_top, hBd_b,
            ae_linear_comb_rep μ₂ b (-1) (U g) (U f),
            ae_linear_comb_rep μ₂ 1 2 (b • U g - U f) (U dHigh),
            ae_linear_comb_rep μ₂ b (-1) (U g) (U f)] with
            ω hUgω hdHω habs_bω hWω hdHT hBb hsub_rep hadd_rep _ ha_le hne_a
          rcases hdHω.eq_or_lt with hdH0 | hdHpos
          · have hb_rel : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U |f - b • g|) ω =
                b * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω -
                  KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω := by
              rw [hdecomp_b, show (U dHigh : F) = (1 : ℝ) • U dHigh from (one_smul _ _).symm,
                show (b • U g - U f) + (2 : ℝ) • (1 : ℝ) • U dHigh =
                  (1 : ℝ) • (b • U g - U f) + (2 : ℝ) • U dHigh by rw [one_smul, one_smul]]
              rw [hadd_rep, one_mul, ← hdH0, mul_zero, add_zero]
              simpa only [neg_smul, one_smul, sub_eq_add_neg, neg_one_mul] using hsub_rep
            have hb_le : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω ≤
                b * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω := by linarith
            rcases hUgω.eq_or_lt with hUg0 | hUgpos
            · rw [← hUg0, mul_zero] at ha_le hb_le hne_a
              exact absurd (le_antisymm hb_le ha_le) hne_a
            · by_cases heq_b : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω =
                  b * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω
              · exact hBb (by rw [hb_rel, heq_b, sub_self])
              · have hdiv_gt := (lt_div_iff₀ hUgpos).mpr (lt_of_le_of_ne ha_le (Ne.symm hne_a))
                have hdiv_lt := (div_lt_iff₀ hUgpos).mpr (lt_of_le_of_ne hb_le heq_b)
                have hnl : ¬ ∀ y ∈ effDom η, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω /
                    KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω ≤ y :=
                  fun h_all ↦ not_lt_of_ge (le_csInf ⟨x₁, hx₁⟩ h_all) hdiv_gt
                have hnu : ¬ ∀ y ∈ effDom η, y ≤ KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω /
                    KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω :=
                  fun h_all ↦ not_lt_of_ge (csSup_le ⟨x₁, hx₁⟩ h_all) hdiv_lt
                push Not at hnl hnu
                obtain ⟨y₁, hy₁D, hy₁_lt⟩ := hnl; obtain ⟨y₂, hy₂D, hy₂_gt⟩ := hnu
                exact hWω y₁ y₂ hy₁D hy₂D hUgpos hy₁_lt hy₂_gt
          · rw [hdHT hdHpos]; exact le_top
        · filter_upwards [ae_nonneg_toAEEqFun μ₂ (hU f hf), ae_nonneg_toAEEqFun μ₂ (hU g hg),
            hW_int, AEEqFun.coeFn_le.mpr hW_le,
            coeFn_iSup_countable (fun p : RatAff ↦ toERealAEEqFun μ₂ (U (h p))),
            ae_all_iff.mpr hrep_p] with ω hUfω hUgω hWint hWω hsupω hpω ha_le hne_a
          rcases hUgω.eq_or_lt with hUg0 | hUgpos
          · have hUfpos : 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω :=
              lt_of_le_of_ne hUfω fun h0 ↦ hne_a (by rw [h0.symm, hUg0.symm, mul_zero])
            rw [← hUg0, perspectivePhiEReal_zero_right_eq_iSup_rat_affine_of_not_bddAbove
              hη hx₁ hbdd hUfpos]
            refine (iSup_le fun p ↦ ?_).trans (hsupω ▸ hWω)
            have hp_eq : ((((p.1.1 : ℚ) : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω +
                ((p.1.2 : ℚ) : ℝ) * 0 : ℝ) : EReal) =
                (toERealAEEqFun μ₂ (U (h p)) : X₂ → EReal) ω := by rw [hpω p, ← hUg0]
            exact hp_eq ▸ le_iSup (fun q : RatAff ↦ (toERealAEEqFun μ₂ (U (h q)) : X₂ → EReal) ω) p
          · have hdiv_gt := (lt_div_iff₀ hUgpos).mpr (lt_of_le_of_ne ha_le (Ne.symm hne_a))
            have hnl : ¬ ∀ y ∈ effDom η, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω /
                KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω ≤ y :=
              fun h_all ↦ not_lt_of_ge (le_csInf ⟨x₁, hx₁⟩ h_all) hdiv_gt
            have hnu : ¬ ∀ y ∈ effDom η, y ≤ KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω /
                KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω :=
              fun h_all ↦ hbdd ⟨_, h_all⟩
            push Not at hnl hnu
            obtain ⟨y₁, hy₁D, hy₁_lt⟩ := hnl; obtain ⟨y₂, hy₂D, hy₂_gt⟩ := hnu
            exact hWint y₁ y₂ hy₁D hy₂D hUgpos hy₁_lt hy₂_gt
      rw [← AEEqFun.coeFn_le]
      filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₂ η hη
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU f hf))
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU g hg)),
        ae_nonneg_toAEEqFun μ₂ (hU dLow (posPart_nonneg _)),
        ae_nonneg_toAEEqFun μ₂ (hU |f - a • g| (abs_nonneg _)),
        hUdLow_top, hBd_a, hae_upper,
        ae_linear_comb_rep μ₂ 1 (-a) (U f) (U g),
        ae_linear_comb_rep μ₂ 1 2 (U f - a • U g) (U dLow)] with
        ω hphiω hdLω habs_aω hdLT hBa hUp hsub_rep hadd_rep
      rw [hphiω]
      rcases hdLω.eq_or_lt with hdL0 | hdLpos
      · have ha_rel : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U |f - a • g|) ω =
            KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω -
              a * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω := by
          rw [hdecomp_a, show (U f - a • U g) + (2 : ℝ) • U dLow =
            (1 : ℝ) • (U f - a • U g) + (2 : ℝ) • U dLow by rw [one_smul],
            hadd_rep, one_mul, ← hdL0, mul_zero, add_zero]
          simpa only [one_smul, neg_smul, sub_eq_add_neg, one_mul, neg_mul] using hsub_rep
        have ha_le : a * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω ≤
            KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω := by linarith
        by_cases heq_a : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω =
            a * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω
        · exact hBa (by rw [ha_rel, heq_a, sub_self])
        · exact hUp ha_le heq_a
      · rw [hdLT hdLpos]; exact le_top
    · push Not at hsub
      let dEq : E := |f - x₁ • g|
      have hrec_top : recessionSlope η = ⊤ := recessionSlope_eq_top_of_eventually_top hη <| by
        filter_upwards [eventually_gt_atTop x₁] with x hx
        by_contra hnt; exact hx.ne' (hsub x ⟨(hx₁.1.trans_lt hx).le, hnt⟩)
      have hdEq_top : ∀ᵐ ω ∂μ₁, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) dEq ω →
          (aePerspectivePhiEReal μ₁ η hη
            (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
            (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) : X₁ → EReal) ω = ⊤ := by
        filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
            ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
            ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
          ae_nonneg_toAEEqFun μ₁ hf, ae_nonneg_toAEEqFun μ₁ hg,
          AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ₁) (f - x₁ • g)),
          ae_linear_comb_rep μ₁ 1 (-x₁) f g] with ω hphiω hfω hgω habsω hlinω hdpos
        dsimp only [dEq] at hdpos
        have hsub_ne : KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω -
            x₁ * KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω ≠ 0 := by
          rw [KoetheFunctionSpace.toAEEqFun_abs, habsω] at hdpos
          have hlin' : KoetheFunctionSpace.toAEEqFun (μ := μ₁) (f - x₁ • g) ω =
              KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω -
                x₁ * KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω := by
            simpa only [one_smul, neg_smul, sub_eq_add_neg, one_mul, neg_mul] using hlinω
          rwa [hlin', abs_pos] at hdpos
        rw [hphiω]
        rcases hgω.eq_or_lt with hg0 | hgpos
        · have hfpos : 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω :=
            lt_of_le_of_ne hfω (Ne.symm (by rwa [← hg0, mul_zero, sub_zero] at hsub_ne))
          rw [← hg0, perspectivePhiEReal_of_zero_of_pos η hfpos, hrec_top,
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hfpos)]
        · have hne_x₁ : KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω /
              KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω ≠ x₁ :=
            fun heq ↦ hsub_ne (sub_eq_zero.mpr ((div_eq_iff hgpos.ne').mp heq))
          have htop : η (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω /
              KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω) = ⊤ := by
            by_contra hnt; exact hne_x₁ (hsub _ ⟨div_nonneg hfω hgpos.le, hnt⟩)
          rw [perspectivePhiEReal_of_pos η _ hgpos, htop,
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hgpos)]
      have hUdEq_top := kb_pos_part_top_bound μ₁ μ₂ (U := U) hη hf hg (abs_nonneg _) hdEq_top
      have hBd_x₁ := kb_boundary_eq_locus_bound μ₁ μ₂ hU hη hf hg hx₁.1
      rw [← AEEqFun.coeFn_le]
      filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₂ η hη
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU f hf))
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU g hg)),
        ae_nonneg_toAEEqFun μ₂ (hU dEq (abs_nonneg _)), hUdEq_top, hBd_x₁] with
        ω hphiω hdω hdTop hBx₁
      rw [hphiω]
      rcases hdω.eq_or_lt with hd0 | hdpos
      · exact hBx₁ hd0.symm
      · rw [hdTop hdpos]; exact le_top
  · let dSum : E := f + g
    have hrec_top : recessionSlope η = ⊤ := recessionSlope_eq_top_of_eventually_top hη <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      by_contra hnt; exact hne ⟨x, hx.le, hnt⟩
    have hdSum_top : ∀ᵐ ω ∂μ₁, 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) dSum ω →
        (aePerspectivePhiEReal μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) : X₁ → EReal) ω = ⊤ := by
      filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₁ η hη
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hf)
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₁)).mpr hg),
        ae_nonneg_toAEEqFun μ₁ hf, ae_nonneg_toAEEqFun μ₁ hg,
        AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)] with ω hphiω hfω hgω haddω hdpos
      dsimp only [dSum] at hdpos; rw [map_add, haddω, Pi.add_apply] at hdpos; rw [hphiω]
      rcases hgω.eq_or_lt with hg0 | hgpos
      · have hfpos : 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω := by
          rwa [← hg0, add_zero] at hdpos
        rw [← hg0, perspectivePhiEReal_of_zero_of_pos η hfpos, hrec_top,
          EReal.mul_top_of_pos (EReal.coe_pos.mpr hfpos)]
      · have htop : η (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω /
            KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω) = ⊤ := by
          by_contra hnt; exact hne ⟨_, div_nonneg hfω hgpos.le, hnt⟩
        rw [perspectivePhiEReal_of_pos η _ hgpos, htop,
          EReal.mul_top_of_pos (EReal.coe_pos.mpr hgpos)]
    have hUdSum_top := kb_pos_part_top_bound μ₁ μ₂ (U := U) hη hf hg (add_nonneg hf hg) hdSum_top
    obtain ⟨a₀, b₀, hab₀⟩ := hη.exists_affine_le
    have hUbase_le := AEEqFun.coeFn_le.mpr (le_extPosOp (μ₂ := μ₂) (U := U)
      (affine_toERealAEEqFun_le_aePerspectivePhiEReal μ₁ hη hab₀ hf hg))
    rw [← AEEqFun.coeFn_le]
    filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ₂ η hη
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU f hf))
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU g hg)),
      ae_nonneg_toAEEqFun μ₂ (hU f hf), ae_nonneg_toAEEqFun μ₂ (hU g hg),
      ae_nonneg_toAEEqFun μ₂ (hU dSum (add_nonneg hf hg)), hUdSum_top, hUbase_le,
      coeFn_toERealAEEqFun_linComb μ₂ a₀ b₀ (U f) (U g),
      AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g))] with
      ω hphiω hUfω hUgω hdω hdTop hb_le hblin haddω
    rw [hphiω]
    rcases hdω.eq_or_lt with hd0 | hdpos
    · have hsum0 : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω +
          KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω = 0 := by
        dsimp only [dSum] at hd0; rw [map_add, map_add, haddω, Pi.add_apply] at hd0; exact hd0.symm
      have hUf0 : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω = 0 := by linarith
      have hUg0 : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω = 0 := by linarith
      rw [hUf0, hUg0, perspectivePhiEReal_zero_zero]
      have hb0 : (toERealAEEqFun μ₂ (U (a₀ • f + b₀ • g)) : X₂ → EReal) ω = 0 := by
        have hUb : U (a₀ • f + b₀ • g) = a₀ • U f + b₀ • U g := by rw [map_add, map_smul, map_smul]
        rw [hUb, hblin, hUf0, hUg0, mul_zero, mul_zero, add_zero, EReal.coe_zero]
      exact hb0 ▸ hb_le
    · rw [hdTop hdpos]; exact le_top

/-- **Łoskot–Rudnicki's inequality in function KB-spaces** (Proposition 2.1):
for any function KB-space `E` over `(X₁, μ₁)`, any Köthe function space `F` over `(X₂, μ₂)`
(`[SigmaFinite μ₂]`), any positive continuous linear operator `U : E →L[ℝ] F`,
any `0 ≤ f, g` in `E`, and any real convex function `η : ℝ → ℝ` on `[0, ∞)`
(`ConvexOn ℝ (Set.Ici 0) η`), `φ_η(U f, U g) ≤ Ũ φ_η(f, g)` in `X₂ →ₘ[μ₂] EReal`. -/
theorem loskot_rudnicki_inequality
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    aePerspectivePhi μ₂ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g)) ≤
      extPosOp μ₁ μ₂ U
        (aePerspectivePhi μ₁ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)) :=
  loskot_rudnicki_inequality_ereal μ₁ μ₂ hU (ConvexOn.isConvexERealOnIciZero hη) hf hg

/-- Endomorphism specialization of `loskot_rudnicki_inequality` for a positive continuous linear
operator `U : E →L[ℝ] E` on a function KB-space `E` (`[SigmaFinite μ]`). -/
theorem loskot_rudnicki_inequality_endo
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] [IsKBSpace E]
    {U : E →L[ℝ] E} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η)
    {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    aePerspectivePhi μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (U g)) ≤
      extPosOp μ μ U
        (aePerspectivePhi μ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) :=
  loskot_rudnicki_inequality μ μ hU hη hf hg

end GeneralLoskotRudnicki

end Papers.arxiv_2206_12249
end
