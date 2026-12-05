module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05865.Defs
public import Papers.arxiv_2206_05865.Homogeneous
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.Compact

/-!
# Appendix A, Lemma 3.5, Lemma 4.2, and Proposition 4.6 (`arxiv-2206.05865`)

Technical homogeneity, comparison, and subhomogeneity estimates for Randles–Saloff-Coste
(`arXiv:2206.05865`), *On-diagonal asymptotics for heat kernels of a class of inhomogeneous
partial differential operators*, proved under standard Lean axioms over general
finite-dimensional real normed spaces.

## Main declarations

- `groupEstForP`: uniform bound `ρ * P (t^F η) ≤ δ * P η` for a commuting non-expanding group.
- `sumEst`, `easySumEst`: subadditivity-type bounds for positive homogeneous functions.
- `compareEst`: comparison estimate `ρ * P₁ (t^{E₁ - E₂} η) ≤ M + δ * P₂ η`.
- `p2p1_smallTime_est`, `p2p1_largeTime_est`, `p2p1Estimates`: two-sided small-time and
  large-time comparison estimates.
- `isLittleO_iff_forall_nhds`, `isLittleO_shearMap_iff`, `isSubhomogeneous_of_isLittleO`:
  little-o equivalence under the shear map and subhomogeneity criterion.
- `isSubhomogeneous_errInfty`: subhomogeneity of the asymptotic error `P̃ - P̃_∞`.
- `exists_approx_homogeneous_nhd`: approximate homogeneity of `P̃` on adapted neighborhoods.
- `rTildeVeryNice_tfae`: three-way equivalence between little-o decay and subhomogeneity.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`: `lem:GroupEstForP` (Lemma A.1), `lem:SumEst` (Lemma A.2),
  `lem:EasySumEst` (Lemma A.3), `lem:CompareEst` (Lemma A.4), `lem:P2P1Estimates` (Lemma 3.5),
  `lem:RTildeNice` (Lemma 4.2), Lemmas A.5 and A.6, `prop:RTildeVeryNice` (Proposition 4.6).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2206_05865

open Bornology Filter Topology

public section

/-! ### Core homogeneity and comparison estimates -/

section CoreEstimates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform bound on a positive homogeneous function under a commuting non-expanding
one-parameter group: for `δ > 0`, there exists `ρ > 0` such that
`ρ * P (t^F η) ≤ δ * P η` for all `η ∈ V` and `0 < t ≤ 1`. -/
theorem groupEstForP {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {F : V →L[ℝ] V} (hF : IsNonExpanding F)
    {E : V →L[ℝ] V} (hE : E ∈ ExpSet P) (hEF : Commute E F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : V, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ρ * P (oneParamGroup F t η) ≤ δ * P η := by
  obtain ⟨hCont, hPd, _⟩ := isPositiveHomogeneous_iff.mp hP
  obtain ⟨B, hB⟩ := isNonExpanding_iff.mp hF
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  obtain ⟨R, hR⟩ := hP.isCompact_unitalLevelSet.isBounded.subset_closedBall 0
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  obtain ⟨C₀, hC₀⟩ := ((isCompact_closedBall (0 : V) (B₀ * R₀)).image hCont).bddAbove
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ η₀ ∈ unitalLevelSet P, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      P (oneParamGroup F t η₀) ≤ C := by
    intro η₀ hη₀ t ht
    have hnorm_η₀ : ‖η₀‖ ≤ R₀ := le_trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hη₀) (le_max_left _ _)
    have hnorm_F : ‖oneParamGroup F t‖ ≤ B₀ := le_trans (hB t ht) (le_max_left _ _)
    have hmem : oneParamGroup F t η₀ ∈ Metric.closedBall (0 : V) (B₀ * R₀) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hnorm_F hnorm_η₀ (norm_nonneg _) hB₀_nn)
    exact le_trans (hC₀ ⟨oneParamGroup F t η₀, hmem, rfl⟩) (le_max_left _ _)
  refine ⟨δ / C, div_pos hδ hC_pos, fun η t ht => ?_⟩
  by_cases hη : η = 0
  · subst hη
    rw [map_zero, (isPositiveDefinite_iff.mp hPd).2 0 |>.mpr rfl, mul_zero, mul_zero]
  · obtain ⟨hPpos, hη₀, heq⟩ := polar_decomp hPd hE hη
    let η₀ : V := oneParamGroup E (P η)⁻¹ η
    have hcomm_apply : oneParamGroup F t η =
        oneParamGroup E (P η) (oneParamGroup F t η₀) := by
      conv_lhs => rw [heq]
      have hcomm_op := oneParamGroup_commute hEF (P η) t
      have h1 := congr_arg (fun f : V →L[ℝ] V => f η₀) hcomm_op.symm
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h1
    have hP_eq : P (oneParamGroup F t η) = P η * P (oneParamGroup F t η₀) := by
      rw [hcomm_apply, ← (mem_expSet_iff.mp hE) (P η) hPpos]
    have hP_le : P (oneParamGroup F t η) ≤ P η * C := by
      rw [hP_eq]
      exact mul_le_mul_of_nonneg_left (hbound η₀ hη₀ t ht) hPpos.le
    calc (δ / C) * P (oneParamGroup F t η)
        ≤ (δ / C) * (P η * C) := mul_le_mul_of_nonneg_left hP_le (div_pos hδ hC_pos).le
      _ = δ * P η := by field_simp [hC_pos.ne']

/-- Lower sum estimate for a positive homogeneous function: for `ρ₁, ρ₂ > 0`, there exists
`ε > 0` such that `ε * P ξ ≤ ρ₁ * P (ζ + ξ) + ρ₂ * P ζ` for all `ξ, ζ ∈ V`. -/
theorem sumEst {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ξ ζ : V, ε * P ξ ≤ ρ₁ * P (ζ + ξ) + ρ₂ * P ζ := by
  obtain ⟨hCont, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  let R : V × V → ℝ := fun p => ρ₁ * P (p.2 + p.1) + ρ₂ * P p.2
  have hRCont : Continuous R :=
    (continuous_const.mul (hCont.comp (continuous_snd.add continuous_fst))).add
      (continuous_const.mul (hCont.comp continuous_snd))
  have hRPd : IsPositiveDefinite R := by
    rw [isPositiveDefinite_iff]
    refine ⟨fun p => add_nonneg
      (mul_nonneg hρ₁.le ((isPositiveDefinite_iff.mp hPd).1 _))
      (mul_nonneg hρ₂.le ((isPositiveDefinite_iff.mp hPd).1 _)), fun p => ?_⟩
    rw [add_eq_zero_iff_of_nonneg
      (mul_nonneg hρ₁.le ((isPositiveDefinite_iff.mp hPd).1 _))
      (mul_nonneg hρ₂.le ((isPositiveDefinite_iff.mp hPd).1 _)),
      mul_eq_zero, or_iff_right hρ₁.ne', mul_eq_zero, or_iff_right hρ₂.ne',
      (isPositiveDefinite_iff.mp hPd).2 _, (isPositiveDefinite_iff.mp hPd).2 _]
    constructor
    · rintro ⟨hsum, h2⟩
      rw [h2, zero_add] at hsum
      exact Prod.ext hsum h2
    · intro hp
      rw [hp]
      simp
  have hEE : E.prodMap E ∈ ExpSet R := by
    rw [mem_expSet_iff]
    intro t ht p
    dsimp only [R]
    rw [oneParamGroup_prodMap, ← map_add,
      ← (mem_expSet_iff.mp hE) t ht (p.2 + p.1), ← (mem_expSet_iff.mp hE) t ht p.2]
    ring
  have hR : IsPositiveHomogeneous R := isPositiveHomogeneous_iff.mpr
    ⟨hRCont, hRPd, E.prodMap E, hEE, isContracting_prodMap hEc hEc⟩
  obtain ⟨M₀, hM₀⟩ :=
    (hR.isCompact_unitalLevelSet.image (hCont.comp continuous_fst)).bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun ξ ζ => ?_⟩
  let p : V × V := (ξ, ζ)
  by_cases hp : p = 0
  · have hξ : ξ = 0 := congr_arg Prod.fst hp
    have hζ : ζ = 0 := congr_arg Prod.snd hp
    subst hξ; subst hζ
    simp [(isPositiveDefinite_iff.mp hPd).2 0 |>.mpr rfl]
  · obtain ⟨hRpos, hp₀, heq⟩ := polar_decomp hRPd hEE hp
    let p₀ : V × V := oneParamGroup (E.prodMap E) (R p)⁻¹ p
    have heq' : p = (oneParamGroup E (R p) p₀.1, oneParamGroup E (R p) p₀.2) :=
      heq.trans (oneParamGroup_prodMap E E (R p) p₀)
    have hξ_eq : ξ = oneParamGroup E (R p) p₀.1 := congr_arg Prod.fst heq'
    have hPξ : P ξ = R p * P p₀.1 := by
      rw [hξ_eq, ← (mem_expSet_iff.mp hE) (R p) hRpos p₀.1]
    have hPp₀ : P p₀.1 ≤ M := le_trans (hM₀ ⟨p₀, hp₀, rfl⟩) (le_max_left _ _)
    calc M⁻¹ * P ξ = M⁻¹ * (R p * P p₀.1) := by rw [hPξ]
      _ ≤ M⁻¹ * (R p * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPp₀ hRpos.le)
            (inv_pos.mpr hM_pos).le
      _ = R p := by field_simp [hM_pos.ne']

/-- Upper sum estimate for a positive homogeneous function: for `ρ₁, ρ₂ > 0`, there exists
`ε > 0` such that `ε * P (ζ + ξ) ≤ ρ₁ * P ξ + ρ₂ * P ζ` for all `ξ, ζ ∈ V`. -/
theorem easySumEst {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ξ ζ : V, ε * P (ζ + ξ) ≤ ρ₁ * P ξ + ρ₂ * P ζ := by
  obtain ⟨hCont, hPd, E, hE, _⟩ := isPositiveHomogeneous_iff.mp hP
  let R : V × V → ℝ := fun p => ρ₁ * P p.1 + ρ₂ * P p.2
  have hR : IsPositiveHomogeneous R := (hP.const_mul hρ₁).prod_add (hP.const_mul hρ₂)
  have hRPd : IsPositiveDefinite R := (isPositiveHomogeneous_iff.mp hR).2.1
  have hEE : E.prodMap E ∈ ExpSet R :=
    prodMap_mem_expSet ((Set.ext_iff.mp (expSet_const_mul P hρ₁.ne') E).mpr hE)
      ((Set.ext_iff.mp (expSet_const_mul P hρ₂.ne') E).mpr hE)
  obtain ⟨M₀, hM₀⟩ :=
    (hR.isCompact_unitalLevelSet.image
      (hCont.comp (continuous_snd.add continuous_fst))).bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun ξ ζ => ?_⟩
  let p : V × V := (ξ, ζ)
  by_cases hp : p = 0
  · have hξ : ξ = 0 := congr_arg Prod.fst hp
    have hζ : ζ = 0 := congr_arg Prod.snd hp
    subst hξ; subst hζ
    simp [(isPositiveDefinite_iff.mp hPd).2 0 |>.mpr rfl]
  · obtain ⟨hRpos, hp₀, heq⟩ := polar_decomp hRPd hEE hp
    let p₀ : V × V := oneParamGroup (E.prodMap E) (R p)⁻¹ p
    have heq' : p = (oneParamGroup E (R p) p₀.1, oneParamGroup E (R p) p₀.2) :=
      heq.trans (oneParamGroup_prodMap E E (R p) p₀)
    have hsum_eq : ζ + ξ = oneParamGroup E (R p) (p₀.2 + p₀.1) := by
      have hfst : ξ = oneParamGroup E (R p) p₀.1 := congr_arg Prod.fst heq'
      have hsnd : ζ = oneParamGroup E (R p) p₀.2 := congr_arg Prod.snd heq'
      rw [map_add, ← hfst, ← hsnd]
    have hPsum : P (ζ + ξ) = R p * P (p₀.2 + p₀.1) := by
      rw [hsum_eq, ← (mem_expSet_iff.mp hE) (R p) hRpos (p₀.2 + p₀.1)]
    have hPp₀ : P (p₀.2 + p₀.1) ≤ M := le_trans (hM₀ ⟨p₀, hp₀, rfl⟩) (le_max_left _ _)
    calc M⁻¹ * P (ζ + ξ) = M⁻¹ * (R p * P (p₀.2 + p₀.1)) := by rw [hPsum]
      _ ≤ M⁻¹ * (R p * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPp₀ hRpos.le)
            (inv_pos.mpr hM_pos).le
      _ = R p := by field_simp [hM_pos.ne']

/-- Comparison estimate for two positive homogeneous functions with commuting exponents `E₁`, `E₂`
such that `{t^{E₁ - E₂}}` is non-expanding: for `δ > 0`, there exist `ρ, M > 0` such that
`ρ * P₁ (t^{E₁ - E₂} η) ≤ M + δ * P₂ η` for all `η ∈ V` and `0 < t ≤ 1`. -/
theorem compareEst {P₁ P₂ : V → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    {E₁ E₂ : V →L[ℝ] V} (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 < M ∧ ∀ η : V, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ρ * P₁ (oneParamGroup (E₁ - E₂) t η) ≤ M + δ * P₂ η := by
  obtain ⟨hCont₁, _, _⟩ := isPositiveHomogeneous_iff.mp hP₁
  obtain ⟨_, hPd₂, _⟩ := isPositiveHomogeneous_iff.mp hP₂
  let P : V → ℝ := fun ξ => δ * P₂ ξ
  have hP : IsPositiveHomogeneous P := hP₂.const_mul hδ
  have hE₂' : E₂ ∈ ExpSet P := (Set.ext_iff.mp (expSet_const_mul P₂ hδ.ne') E₂).mpr hE₂
  obtain ⟨B, hB⟩ := isNonExpanding_iff.mp hne
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  obtain ⟨R, hR⟩ := hP.isCompact_unitalLevelSet.isBounded.subset_closedBall 0
  let R₀ : ℝ := max R 0
  obtain ⟨C₀, hC₀⟩ := ((isCompact_closedBall (0 : V) (B₀ * R₀)).image hCont₁).bddAbove
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ρ : ℝ := C⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr hC_pos
  obtain ⟨M₀, hM₀⟩ := (hP.isCompact_closure_unitBall.image hCont₁).bddAbove
  let M : ℝ := max (ρ * M₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound_K : ∀ η₀ ∈ unitalLevelSet P, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      P₁ (oneParamGroup (E₁ - E₂) r η₀) ≤ C := by
    intro η₀ hη₀ r hr
    have hnorm_η₀ : ‖η₀‖ ≤ R₀ := le_trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hη₀) (le_max_left _ _)
    have hnorm_op : ‖oneParamGroup (E₁ - E₂) r‖ ≤ B₀ := le_trans (hB r hr) (le_max_left _ _)
    have hmem : oneParamGroup (E₁ - E₂) r η₀ ∈ Metric.closedBall (0 : V) (B₀ * R₀) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hnorm_op hnorm_η₀ (norm_nonneg _) hB₀_nn)
    exact le_trans (hC₀ ⟨oneParamGroup (E₁ - E₂) r η₀, hmem, rfl⟩) (le_max_left _ _)
  have hat1 : ∀ η : V, ρ * P₁ η ≤ M + δ * P₂ η := by
    intro η
    by_cases hlt : P η < 1
    · have hP₁_le : P₁ η ≤ M₀ := hM₀ ⟨η, subset_closure (mem_unitBall_iff.mpr hlt), rfl⟩
      have hP₂_nn : 0 ≤ δ * P₂ η := mul_nonneg hδ.le ((isPositiveDefinite_iff.mp hPd₂).1 η)
      calc ρ * P₁ η ≤ ρ * M₀ := mul_le_mul_of_nonneg_left hP₁_le hρ_pos.le
        _ ≤ M := le_max_left _ _
        _ ≤ M + δ * P₂ η := le_add_of_nonneg_right hP₂_nn
    · push Not at hlt
      have hPpos : 0 < P η := lt_of_lt_of_le zero_lt_one hlt
      let r : ℝ := (P η)⁻¹
      have hr_pos : 0 < r := inv_pos.mpr hPpos
      have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr_pos, inv_le_one_of_one_le₀ hlt⟩
      let η₀ : V := oneParamGroup E₂ r η
      have hη₀ : η₀ ∈ unitalLevelSet P := by
        rw [mem_unitalLevelSet_iff, ← (mem_expSet_iff.mp hE₂') r hr_pos η]
        exact inv_mul_cancel₀ hPpos.ne'
      have hsub_eq : oneParamGroup (E₁ - E₂) r η₀ = oneParamGroup E₁ r η := by
        rw [oneParamGroup_sub_of_commute hcomm r, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, oneParamGroup_apply_neg_cancel E₂ hr_pos η]
      have hrP₁ : r * P₁ η ≤ C := by
        rw [(mem_expSet_iff.mp hE₁) r hr_pos η, ← hsub_eq]
        exact hbound_K η₀ hη₀ r hr_mem
      have hρP₁ : ρ * P₁ η ≤ P η := by
        calc ρ * P₁ η = P η * (ρ * (r * P₁ η)) := by
              dsimp only [r]; field_simp [hPpos.ne']
          _ ≤ P η * (ρ * C) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrP₁ hρ_pos.le) hPpos.le
          _ = P η := by dsimp only [ρ]; field_simp [hC_pos.ne']
      exact le_trans hρP₁ (le_add_of_nonneg_left hM_pos.le)
  refine ⟨ρ, M, hρ_pos, hM_pos, fun η t ht => ?_⟩
  have h1 := hat1 (oneParamGroup (-E₂) t η)
  have h2 := mul_le_mul_of_nonneg_left h1 ht.1.le
  have hlhs : t * (ρ * P₁ (oneParamGroup (-E₂) t η)) =
      ρ * P₁ (oneParamGroup (E₁ - E₂) t η) := by
    rw [oneParamGroup_sub_of_commute hcomm t, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ← (mem_expSet_iff.mp hE₁) t ht.1 _]
    ring
  have hrhs_P₂ : t * P₂ (oneParamGroup (-E₂) t η) = P₂ η := by
    rw [← oneParamGroup_inv, ← (mem_expSet_iff.mp hE₂) t⁻¹ (inv_pos.mpr ht.1) η,
      ← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul]
  have hrhs : t * (M + δ * P₂ (oneParamGroup (-E₂) t η)) ≤ M + δ * P₂ η := by
    calc t * (M + δ * P₂ (oneParamGroup (-E₂) t η))
        = t * M + δ * (t * P₂ (oneParamGroup (-E₂) t η)) := by ring
      _ = t * M + δ * P₂ η := by rw [hrhs_P₂]
      _ ≤ 1 * M + δ * P₂ η := by linarith [mul_le_mul_of_nonneg_right ht.2 hM_pos.le]
      _ = M + δ * P₂ η := by rw [one_mul]
  linarith [hlhs ▸ h2]

/-! ### Two-sided small-time and large-time comparison estimates -/

/-- Small-time two-sided estimate for `P₁ (t^{E₁ - E₂} η + ξ) + P₂ η` uniformly for
`0 < t ≤ 1`. -/
theorem p2p1_smallTime_est {P₁ P₂ : V → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    {E₁ E₂ : V →L[ℝ] V} (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂)) :
    ∃ C C' M M' : ℝ, 0 < C ∧ 0 < C' ∧ 0 < M ∧ 0 < M' ∧
      ∀ (ξ η : V), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        C * (P₁ ξ + P₂ η) - M ≤ P₁ (oneParamGroup (E₁ - E₂) t η + ξ) + P₂ η ∧
        P₁ (oneParamGroup (E₁ - E₂) t η + ξ) + P₂ η ≤ C' * (P₁ ξ + P₂ η) + M' := by
  have hP₁_nn : ∀ v : V, 0 ≤ P₁ v := (isPositiveDefinite_iff.mp
    (isPositiveHomogeneous_iff.mp hP₁).2.1).1
  have hP₂_nn : ∀ v : V, 0 ≤ P₂ v := (isPositiveDefinite_iff.mp
    (isPositiveHomogeneous_iff.mp hP₂).2.1).1
  obtain ⟨ρ, M, hρ_pos, hM_pos, hcomp_lo⟩ :=
    compareEst hP₁ hP₂ hE₁ hE₂ hcomm hne (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ε, hε_pos, hsum_lo⟩ := sumEst hP₁ zero_lt_one hρ_pos
  obtain ⟨ε₁, hε₁_pos, hsum_hi⟩ := easySumEst hP₁ zero_lt_one zero_lt_one
  obtain ⟨ρ₁, M₁, hρ₁_pos, hM₁_pos, hcomp_hi⟩ :=
    compareEst hP₁ hP₂ hE₁ hE₂ hcomm hne zero_lt_one
  let C : ℝ := min ε (1 / 2)
  have hC_pos : 0 < C := lt_min hε_pos (by norm_num)
  let C' : ℝ := max ε₁⁻¹ (ε₁⁻¹ * ρ₁⁻¹ + 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (inv_pos.mpr hε₁_pos) (le_max_left _ _)
  let M' : ℝ := ε₁⁻¹ * ρ₁⁻¹ * M₁
  have hM'_pos : 0 < M' := by positivity
  refine ⟨C, C', M, M', hC_pos, hC'_pos, hM_pos, hM'_pos, fun ξ η t ht => ⟨?_, ?_⟩⟩
  · have h1 := hsum_lo ξ (oneParamGroup (E₁ - E₂) t η)
    have h2 := hcomp_lo η t ht
    have h3 : C * P₁ ξ ≤ ε * P₁ ξ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hP₁_nn ξ)
    have h4 : C * P₂ η ≤ (1 / 2) * P₂ η :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hP₂_nn η)
    linarith
  · have h1 : P₁ (oneParamGroup (E₁ - E₂) t η + ξ) ≤
        ε₁⁻¹ * P₁ ξ + ε₁⁻¹ * P₁ (oneParamGroup (E₁ - E₂) t η) := by
      have h := mul_le_mul_of_nonneg_left (hsum_hi ξ (oneParamGroup (E₁ - E₂) t η))
        (inv_pos.mpr hε₁_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hε₁_pos.ne', one_mul] at h
      linarith
    have h2 : P₁ (oneParamGroup (E₁ - E₂) t η) ≤ ρ₁⁻¹ * M₁ + ρ₁⁻¹ * P₂ η := by
      have h := mul_le_mul_of_nonneg_left (hcomp_hi η t ht) (inv_pos.mpr hρ₁_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hρ₁_pos.ne', one_mul] at h
      linarith
    have h3 : ε₁⁻¹ * P₁ (oneParamGroup (E₁ - E₂) t η) ≤
        ε₁⁻¹ * (ρ₁⁻¹ * M₁ + ρ₁⁻¹ * P₂ η) :=
      mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hε₁_pos).le
    have h4 : ε₁⁻¹ * P₁ ξ ≤ C' * P₁ ξ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hP₁_nn ξ)
    have h5 : (ε₁⁻¹ * ρ₁⁻¹ + 1) * P₂ η ≤ C' * P₂ η :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hP₂_nn η)
    dsimp only [M']
    linarith

/-- Large-time two-sided estimate for `P₁ η + P₂ (t^{E₁ - E₂} η + ξ)` uniformly for
`0 < t ≤ 1`. -/
theorem p2p1_largeTime_est {P₁ P₂ : V → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    {E₁ E₂ : V →L[ℝ] V} (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂)) :
    ∃ C C' M M' : ℝ, 0 < C ∧ 0 < C' ∧ 0 < M ∧ 0 < M' ∧
      ∀ (η ξ : V), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        C * (P₁ η + P₁ ξ) - M ≤ P₁ η + P₂ (oneParamGroup (E₁ - E₂) t η + ξ) ∧
        P₁ η + P₂ (oneParamGroup (E₁ - E₂) t η + ξ) ≤ C' * (P₂ η + P₂ ξ) + M' := by
  have hP₁_nn : ∀ v : V, 0 ≤ P₁ v := (isPositiveDefinite_iff.mp
    (isPositiveHomogeneous_iff.mp hP₁).2.1).1
  have hP₂_nn : ∀ v : V, 0 ≤ P₂ v := (isPositiveDefinite_iff.mp
    (isPositiveHomogeneous_iff.mp hP₂).2.1).1
  have hcomm1 : Commute E₁ (E₁ - E₂) := Commute.sub_right rfl hcomm
  have hcomm2 : Commute E₂ (E₁ - E₂) := Commute.sub_right hcomm.symm rfl
  obtain ⟨ρ₁, M, hρ₁_pos, hM_pos, hcomp1⟩ :=
    compareEst hP₁ hP₂ hE₁ hE₂ hcomm hne zero_lt_one
  obtain ⟨ρ₂, hρ₂_pos, hgrp1⟩ :=
    groupEstForP hP₁ hne hE₁ hcomm1 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ε, hε_pos, hsum_lo⟩ := sumEst hP₁ hρ₁_pos hρ₂_pos
  obtain ⟨ε₂, hε₂_pos, hsum_hi⟩ := easySumEst hP₂ zero_lt_one zero_lt_one
  obtain ⟨ρ₃, hρ₃_pos, hgrp2⟩ := groupEstForP hP₂ hne hE₂ hcomm2 zero_lt_one
  let C : ℝ := min ε (1 / 2)
  have hC_pos : 0 < C := lt_min hε_pos (by norm_num)
  let C' : ℝ := max (ρ₁⁻¹ + ε₂⁻¹ * ρ₃⁻¹) ε₂⁻¹
  have hC'_pos : 0 < C' := lt_of_lt_of_le (inv_pos.mpr hε₂_pos) (le_max_right _ _)
  let M' : ℝ := ρ₁⁻¹ * M
  have hM'_pos : 0 < M' := mul_pos (inv_pos.mpr hρ₁_pos) hM_pos
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨C, C', M, M', hC_pos, hC'_pos, hM_pos, hM'_pos, fun η ξ t ht => ⟨?_, ?_⟩⟩
  · have h1 := hsum_lo ξ (oneParamGroup (E₁ - E₂) t η)
    have h2 : ρ₁ * P₁ (oneParamGroup (E₁ - E₂) t η + ξ) ≤
        M + P₂ (oneParamGroup (E₁ - E₂) t η + ξ) := by
      simpa using hcomp1 (oneParamGroup (E₁ - E₂) t η + ξ) 1 h1_mem
    have h3 := hgrp1 η t ht
    have h4 : C * P₁ η ≤ (1 / 2) * P₁ η :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hP₁_nn η)
    have h5 : C * P₁ ξ ≤ ε * P₁ ξ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hP₁_nn ξ)
    linarith
  · have h1 : P₁ η ≤ ρ₁⁻¹ * M + ρ₁⁻¹ * P₂ η := by
      have h := mul_le_mul_of_nonneg_left (by simpa using hcomp1 η 1 h1_mem)
        (inv_pos.mpr hρ₁_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hρ₁_pos.ne', one_mul] at h
      linarith
    have h2 : P₂ (oneParamGroup (E₁ - E₂) t η + ξ) ≤
        ε₂⁻¹ * P₂ ξ + ε₂⁻¹ * P₂ (oneParamGroup (E₁ - E₂) t η) := by
      have h := mul_le_mul_of_nonneg_left (hsum_hi ξ (oneParamGroup (E₁ - E₂) t η))
        (inv_pos.mpr hε₂_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hε₂_pos.ne', one_mul] at h
      linarith
    have h3 : P₂ (oneParamGroup (E₁ - E₂) t η) ≤ ρ₃⁻¹ * P₂ η := by
      have h := mul_le_mul_of_nonneg_left (by simpa using hgrp2 η t ht)
        (inv_pos.mpr hρ₃_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hρ₃_pos.ne', one_mul] at h
      exact h
    have h4 : ε₂⁻¹ * P₂ (oneParamGroup (E₁ - E₂) t η) ≤ ε₂⁻¹ * (ρ₃⁻¹ * P₂ η) :=
      mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hε₂_pos).le
    have h5 : (ρ₁⁻¹ + ε₂⁻¹ * ρ₃⁻¹) * P₂ η ≤ C' * P₂ η :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hP₂_nn η)
    have h6 : ε₂⁻¹ * P₂ ξ ≤ C' * P₂ ξ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hP₂_nn ξ)
    dsimp only [M']
    linarith

/-- Combined small-time and large-time two-sided comparison estimates. -/
theorem p2p1Estimates {P₁ P₂ : V → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    {E₁ E₂ : V →L[ℝ] V} (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂)) :
    (∃ C C' M M' : ℝ, 0 < C ∧ 0 < C' ∧ 0 < M ∧ 0 < M' ∧
      ∀ (ξ η : V), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        C * (P₁ ξ + P₂ η) - M ≤ P₁ (oneParamGroup (E₁ - E₂) t η + ξ) + P₂ η ∧
        P₁ (oneParamGroup (E₁ - E₂) t η + ξ) + P₂ η ≤ C' * (P₁ ξ + P₂ η) + M') ∧
    (∃ C C' M M' : ℝ, 0 < C ∧ 0 < C' ∧ 0 < M ∧ 0 < M' ∧
      ∀ (η ξ : V), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        C * (P₁ η + P₁ ξ) - M ≤ P₁ η + P₂ (oneParamGroup (E₁ - E₂) t η + ξ) ∧
        P₁ η + P₂ (oneParamGroup (E₁ - E₂) t η + ξ) ≤ C' * (P₂ η + P₂ ξ) + M') :=
  ⟨p2p1_smallTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne,
    p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne⟩

end CoreEstimates

/-! ### Little-o equivalence under the shear map and subhomogeneity -/

section LittleOHelpers

/-- Neighborhood characterization of `R =o[𝓝 0] P` when `P` is everywhere nonnegative. -/
theorem isLittleO_iff_forall_nhds {X : Type*} [TopologicalSpace X] [Zero X]
    {R : X → ℂ} {P : X → ℝ} (hP : ∀ ξ, 0 ≤ P ξ) :
    Asymptotics.IsLittleO (𝓝 (0 : X)) R P ↔
      ∀ ε : ℝ, 0 < ε → ∃ 𝒪 : Set X, IsOpen 𝒪 ∧ (0 : X) ∈ 𝒪 ∧
        ∀ ξ ∈ 𝒪, ‖R ξ‖ ≤ ε * P ξ := by
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨𝒪, hsub, hopen, h0⟩ := mem_nhds_iff.mp (h hε)
    refine ⟨𝒪, hopen, h0, fun ξ hξ => ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (hP ξ)] using hsub hξ
  · intro h ε hε
    obtain ⟨𝒪, hopen, h0, hle⟩ := h ε hε
    exact Filter.mem_of_superset (hopen.mem_nhds h0) fun ξ hξ => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hP ξ)] using hle ξ hξ

/-- Precomposition with the homeomorphic shear map `shearMap Q` (with `Q 0 = 0`) preserves the
little-o relation at `0`. -/
theorem isLittleO_shearMap_iff {V W : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [TopologicalSpace W] [Zero W]
    {Q : W → V} (hQ_cont : Continuous Q) (hQ0 : Q 0 = 0)
    {P : V × W → ℝ} {R : V × W → ℂ} :
    Asymptotics.IsLittleO (𝓝 (0 : V × W)) R P ↔
      Asymptotics.IsLittleO (𝓝 (0 : V × W)) (R ∘ shearMap Q) (P ∘ shearMap Q) := by
  have hT_cont : Continuous (shearMap Q) := by
    have heq : (shearHomeomorph hQ_cont : V × W → V × W) = shearMap Q :=
      funext (shearHomeomorph_apply hQ_cont)
    exact heq ▸ (shearHomeomorph hQ_cont).continuous
  have hTinv_cont : Continuous (shearMapInv Q) := by
    have heq : ((shearHomeomorph hQ_cont).symm : V × W → V × W) = shearMapInv Q :=
      funext (shearHomeomorph_symm_apply hQ_cont)
    exact heq ▸ (shearHomeomorph hQ_cont).symm.continuous
  have hT0 : Tendsto (shearMap Q) (𝓝 (0 : V × W)) (𝓝 (0 : V × W)) := by
    have h0 : shearMap Q (0 : V × W) = 0 := by
      rw [Prod.zero_eq_mk, shearMap_apply, hQ0, sub_zero]
    simpa [h0] using (hT_cont.continuousAt (x := (0 : V × W))).tendsto
  have hTinv0 : Tendsto (shearMapInv Q) (𝓝 (0 : V × W)) (𝓝 (0 : V × W)) := by
    have h0 : shearMapInv Q (0 : V × W) = 0 := by
      rw [Prod.zero_eq_mk, shearMapInv_apply, hQ0, add_zero]
    simpa [h0] using (hTinv_cont.continuousAt (x := (0 : V × W))).tendsto
  constructor
  · intro h
    exact h.comp_tendsto hT0
  · intro h
    have h' := h.comp_tendsto hTinv0
    have hR : (R ∘ shearMap Q) ∘ shearMapInv Q = R := by
      funext p; simp
    have hP : (P ∘ shearMap Q) ∘ shearMapInv Q = P := by
      funext p; simp
    rwa [hR, hP] at h'

end LittleOHelpers

section Subhomogeneity

variable {V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma pTilde_oneParamGroup {P₁ P₂ : V → ℝ} {Q : W → V}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) (hcomm : Commute E₁ E₂)
    {t : ℝ} (ht : 0 < t) (p : V × W) :
    (fun q : V × W => P₁ (q.1 + Q q.2) + P₂ q.1)
        (shearMap Q (oneParamGroup (E₁.prodMap F₂) t p)) =
      t * (P₁ p.1 + P₂ (oneParamGroup (E₁ - E₂) t p.1 - Q p.2)) := by
  rcases p with ⟨η, ζ⟩
  rw [oneParamGroup_prodMap, shearMap_apply]
  dsimp only
  rw [sub_add_cancel, ← (mem_expSet_iff.mp hE₁) t ht η,
    ← (isHomogeneousPair_iff.mp hHom₂) t ht ζ]
  have hE₁_eq : oneParamGroup E₁ t η =
      oneParamGroup E₂ t (oneParamGroup (E₁ - E₂) t η) := by
    have hcomm2 : Commute E₂ (E₁ - E₂) := Commute.sub_right hcomm.symm rfl
    have hadd := oneParamGroup_add_of_commute hcomm2 t
    have hsum : E₂ + (E₁ - E₂) = E₁ := add_sub_cancel E₂ E₁
    rw [hsum] at hadd
    have h := congr_arg (fun f : V →L[ℝ] V => f η) hadd
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
  rw [hE₁_eq, ← map_sub, ← (mem_expSet_iff.mp hE₂) t ht _, mul_add]

private lemma nmh_map_zero {P₂ : V → ℝ} {Q : W → V}
    {E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₂ : IsPositiveHomogeneous P₂) (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₂ : E₂ ∈ ExpSet P₂) (hHom₂ : IsHomogeneousPair Q E₂ F₂) : Q 0 = 0 := by
  have hPQ := (comp_nmh hP₂ hQ hE₂ hHom₂).1
  have hPQ0 : (P₂ ∘ Q) 0 = 0 :=
    (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hPQ).2.1).2 0 |>.mpr rfl
  exact (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₂).2.1).2 (Q 0) |>.mp hPQ0

/-- Little-o decay of `R ∘ shearMap Q` relative to `P ∘ shearMap Q` implies subhomogeneity
with respect to `E₁.prodMap F₂`. -/
theorem isSubhomogeneous_of_isLittleO
    {P₁ P₂ : V → ℝ} {Q : W → V} {R : V × W → ℂ}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    (hR : Asymptotics.IsLittleO (𝓝 (0 : V × W)) (R ∘ shearMap Q)
      ((fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1) ∘ shearMap Q)) :
    IsSubhomogeneous (R ∘ shearMap Q) (E₁.prodMap F₂) := by
  have hP₁_nn : ∀ v : V, 0 ≤ P₁ v := (isPositiveDefinite_iff.mp
    (isPositiveHomogeneous_iff.mp hP₁).2.1).1
  have hP₂_nn : ∀ v : V, 0 ≤ P₂ v := (isPositiveDefinite_iff.mp
    (isPositiveHomogeneous_iff.mp hP₂).2.1).1
  have hP₂Cont : Continuous P₂ := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont : Continuous Q := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hGc : IsContracting (E₁.prodMap F₂) :=
    isContracting_prodMap (hP₁.isContracting_of_mem_expSet hE₁)
      (hQ.isContracting_right hHom₂ (hP₂.isContracting_of_mem_expSet hE₂))
  obtain ⟨_, C', _, M', _, _, _, _, hlarge⟩ :=
    p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
  rw [isSubhomogeneous_iff]
  intro ε hε K hK
  have hContBnd : Continuous (fun p : V × W => C' * (P₂ p.1 + P₂ (-Q p.2)) + M') :=
    (continuous_const.mul
      ((hP₂Cont.comp continuous_fst).add
        (hP₂Cont.comp (continuous_neg.comp (hQCont.comp continuous_snd))))).add continuous_const
  obtain ⟨M₀, hM₀⟩ := (hK.image hContBnd).bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hPtilde_nn : ∀ p : V × W,
      0 ≤ ((fun q : V × W => P₁ (q.1 + Q q.2) + P₂ q.1) ∘ shearMap Q) p := fun p =>
    add_nonneg (hP₁_nn _) (hP₂_nn _)
  obtain ⟨𝒪, h𝒪_open, h𝒪_zero, h𝒪_le⟩ :=
    (isLittleO_iff_forall_nhds hPtilde_nn).mp hR (ε / M) (div_pos hε hM_pos)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp h𝒪_open 0 h𝒪_zero
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall 0
  let R₁ : ℝ := max R_K 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ', hδ'_pos, hδ'⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (isContracting_iff.mp hGc) (δ / R₁) (div_pos hδ_pos hR₁_pos)
  let t₀ : ℝ := min (δ' / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ'_pos) zero_lt_one
  refine ⟨t₀, ht₀_pos, fun t ht ξ hξ => ?_⟩
  have ht_le1 : t ≤ 1 := le_trans ht.2 (min_le_right _ _)
  have ht_lt : t < δ' :=
    lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos))
  have hnorm_G : ‖oneParamGroup (E₁.prodMap F₂) t‖ < δ / R₁ := by
    have h1 := hδ' ht.1 (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht.1])
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  have hnorm_ξ : ‖ξ‖ ≤ R₁ := le_trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_K hξ) (le_max_left _ _)
  have hmem_𝒪 : oneParamGroup (E₁.prodMap F₂) t ξ ∈ 𝒪 := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
    · have hξ0 : ξ = 0 := norm_eq_zero.mp h0.symm
      rw [hξ0, map_zero, norm_zero]
      exact hδ_pos
    · calc ‖oneParamGroup (E₁.prodMap F₂) t ξ‖
          ≤ ‖oneParamGroup (E₁.prodMap F₂) t‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ < (δ / R₁) * ‖ξ‖ := mul_lt_mul_of_pos_right hnorm_G hpos
        _ ≤ (δ / R₁) * R₁ := mul_le_mul_of_nonneg_left hnorm_ξ (div_pos hδ_pos hR₁_pos).le
        _ = δ := div_mul_cancel₀ δ hR₁_pos.ne'
  have hR_le := h𝒪_le _ hmem_𝒪
  have hP_eq := pTilde_oneParamGroup hE₁ hE₂ hHom₂ hcomm ht.1 ξ
  have hP_upper : P₁ ξ.1 + P₂ (oneParamGroup (E₁ - E₂) t ξ.1 - Q ξ.2) ≤ M := by
    have h1 := (hlarge ξ.1 (-Q ξ.2) t ⟨ht.1, ht_le1⟩).2
    rw [← sub_eq_add_neg] at h1
    exact le_trans h1 (le_trans (hM₀ ⟨ξ, hξ, rfl⟩) (le_max_left _ _))
  calc ‖(R ∘ shearMap Q) (oneParamGroup (E₁.prodMap F₂) t ξ)‖
      ≤ (ε / M) * ((fun q : V × W => P₁ (q.1 + Q q.2) + P₂ q.1)
          (shearMap Q (oneParamGroup (E₁.prodMap F₂) t ξ))) := hR_le
    _ = (ε / M) * (t * (P₁ ξ.1 + P₂ (oneParamGroup (E₁ - E₂) t ξ.1 - Q ξ.2))) := by
        rw [hP_eq]
    _ ≤ (ε / M) * (t * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hP_upper ht.1.le) (div_pos hε hM_pos).le
    _ = ε * t := by field_simp [hM_pos.ne']

/-- When `{t^{E₁ - E₂}}` is contracting, the difference `P̃ - P̃_∞` is subhomogeneous with
respect to `E₁.prodMap F₂`. -/
theorem isSubhomogeneous_errInfty
    {P₁ P₂ : V → ℝ} {Q : W → V}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂)) :
    IsSubhomogeneous
      (fun ξ : V × W =>
        (((fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1) (shearMap Q ξ) -
          (P₁ ξ.1 + P₂ (-Q ξ.2)) : ℝ) : ℂ))
      (E₁.prodMap F₂) := by
  have hP₂Cont : Continuous P₂ := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont : Continuous Q := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  rw [isSubhomogeneous_iff]
  intro ε hε K hK
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall 0
  let R₁ : ℝ := max R_K 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨R_Q, hR_Q⟩ :=
    (hK.image (continuous_neg.comp (hQCont.comp continuous_snd))).isBounded.subset_closedBall 0
  let R₂ : ℝ := max R_Q 0
  have hR₂_nn : 0 ≤ R₂ := le_max_right R_Q 0
  have hUC : UniformContinuousOn P₂ (Metric.closedBall (0 : V) (R₂ + 1)) :=
    (isCompact_closedBall (0 : V) (R₂ + 1)).uniformContinuousOn_of_continuous hP₂Cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (isContracting_iff.mp hc) (δ' / R₁)
      (div_pos hδ'_pos hR₁_pos)
  refine ⟨t₁ / 2, half_pos ht₁_pos, fun t ht ξ hξ => ?_⟩
  have hPtilde_eq := pTilde_oneParamGroup hE₁ hE₂ hHom₂ hcomm ht.1 ξ
  have hPinf_eq :
      P₁ (oneParamGroup (E₁.prodMap F₂) t ξ).1 +
          P₂ (-Q (oneParamGroup (E₁.prodMap F₂) t ξ).2) =
        t * (P₁ ξ.1 + P₂ (-Q ξ.2)) := by
    rw [oneParamGroup_prodMap]
    dsimp only
    rw [← (mem_expSet_iff.mp hE₁) t ht.1 ξ.1,
      ← (isHomogeneousPair_iff.mp hHom₂) t ht.1 ξ.2,
      ← map_neg, ← (mem_expSet_iff.mp hE₂) t ht.1 (-Q ξ.2), mul_add]
  have hdiff_eq :
      (fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1)
          (shearMap Q (oneParamGroup (E₁.prodMap F₂) t ξ)) -
        (P₁ (oneParamGroup (E₁.prodMap F₂) t ξ).1 +
          P₂ (-Q (oneParamGroup (E₁.prodMap F₂) t ξ).2)) =
        t * (P₂ (oneParamGroup (E₁ - E₂) t ξ.1 - Q ξ.2) - P₂ (-Q ξ.2)) := by
    rw [hPtilde_eq, hPinf_eq]
    ring
  rw [Complex.norm_real, Real.norm_eq_abs, hdiff_eq, abs_mul, abs_of_pos ht.1]
  have ht_lt : t < t₁ := lt_of_le_of_lt ht.2 (half_lt_self ht₁_pos)
  have hnorm_op : ‖oneParamGroup (E₁ - E₂) t‖ < δ' / R₁ := by
    have h1 := ht₁ ht.1 (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht.1])
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  have hnorm_η : ‖ξ.1‖ ≤ R₁ := le_trans (norm_fst_le ξ)
    (le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_K hξ) (le_max_left _ _))
  have hnorm_shift : ‖oneParamGroup (E₁ - E₂) t ξ.1‖ < δ' := by
    rcases eq_or_lt_of_le (norm_nonneg ξ.1) with h0 | hpos
    · have hη0 : ξ.1 = 0 := norm_eq_zero.mp h0.symm
      rw [hη0, map_zero, norm_zero]
      exact hδ'_pos
    · calc ‖oneParamGroup (E₁ - E₂) t ξ.1‖
          ≤ ‖oneParamGroup (E₁ - E₂) t‖ * ‖ξ.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ < (δ' / R₁) * ‖ξ.1‖ := mul_lt_mul_of_pos_right hnorm_op hpos
        _ ≤ (δ' / R₁) * R₁ := mul_le_mul_of_nonneg_left hnorm_η (div_pos hδ'_pos hR₁_pos).le
        _ = δ' := div_mul_cancel₀ δ' hR₁_pos.ne'
  have hnorm_Q : ‖-Q ξ.2‖ ≤ R₂ := le_trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_Q ⟨ξ, hξ, rfl⟩)
    (le_max_left _ _)
  have hmem1 : -Q ξ.2 ∈ Metric.closedBall (0 : V) (R₂ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hmem2 : oneParamGroup (E₁ - E₂) t ξ.1 - Q ξ.2 ∈ Metric.closedBall (0 : V) (R₂ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right, sub_eq_add_neg]
    calc ‖oneParamGroup (E₁ - E₂) t ξ.1 + (-Q ξ.2)‖
        ≤ ‖oneParamGroup (E₁ - E₂) t ξ.1‖ + ‖-Q ξ.2‖ := norm_add_le _ _
      _ ≤ 1 + R₂ := by linarith [le_trans hnorm_shift.le (min_le_right δ 1)]
      _ = R₂ + 1 := add_comm _ _
  have hdist : dist (oneParamGroup (E₁ - E₂) t ξ.1 - Q ξ.2) (-Q ξ.2) < δ := by
    rw [dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    exact lt_of_lt_of_le hnorm_shift (min_le_left δ 1)
  have hP₂_diff : |P₂ (oneParamGroup (E₁ - E₂) t ξ.1 - Q ξ.2) - P₂ (-Q ξ.2)| < ε := by
    simpa [Real.dist_eq] using hδ _ hmem2 _ hmem1 hdist
  have hmul := mul_le_mul_of_nonneg_left hP₂_diff.le ht.1.le
  linarith

/-- Approximate homogeneity of `P̃ = P ∘ shearMap Q` on adapted open neighborhoods of `0`
when `{t^{E₁ - E₂}}` is contracting. -/
theorem exists_approx_homogeneous_nhd
    {P₁ P₂ : V → ℝ} {Q : W → V}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂)) :
    ∃ K : Set (V × W), IsCompact K ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ t₀ ∈ Set.Ioc (0 : ℝ) τ,
          let 𝒪 : Set (V × W) :=
            {ξ | ξ = 0 ∨ ∃ t ∈ Set.Ioo (0 : ℝ) t₀, ∃ ξ' ∈ K,
              ξ = oneParamGroup (E₁.prodMap F₂) t ξ'}
          IsOpen 𝒪 ∧ (0 : V × W) ∈ 𝒪 ∧
            ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ∀ ξ' ∈ K,
              (1 - ε) * t ≤
                (fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1)
                  (shearMap Q (oneParamGroup (E₁.prodMap F₂) t ξ')) ∧
              (fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1)
                  (shearMap Q (oneParamGroup (E₁.prodMap F₂) t ξ')) ≤
                (1 + ε) * t := by
  let P_inf : V × W → ℝ := fun p => P₁ p.1 + P₂ (-Q p.2)
  have hCompNeg := comp_neg_nmh hP₂ hQ hE₂ hHom₂
  have hP_inf : IsPositiveHomogeneous P_inf := hP₁.prod_add hCompNeg.1
  have hP_inf_Cont : Continuous P_inf := (isPositiveHomogeneous_iff.mp hP_inf).1
  have hP_inf_Pd : IsPositiveDefinite P_inf := (isPositiveHomogeneous_iff.mp hP_inf).2.1
  have hG_exp : E₁.prodMap F₂ ∈ ExpSet P_inf := prodMap_mem_expSet hE₁ hCompNeg.2.1
  have hErr := isSubhomogeneous_errInfty hP₂ hQ hE₁ hE₂ hHom₂ hcomm hc
  refine ⟨unitalLevelSet P_inf, hP_inf.isCompact_unitalLevelSet, ?_⟩
  intro τ hτ ε hε
  obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
    (isSubhomogeneous_iff.mp hErr) ε hε.1 (unitalLevelSet P_inf) hP_inf.isCompact_unitalLevelSet
  let t₀ : ℝ := min t₁ τ
  have ht₀_pos : 0 < t₀ := lt_min ht₁_pos hτ
  refine ⟨t₀, ⟨ht₀_pos, min_le_right _ _⟩, ?_, Or.inl rfl, ?_⟩
  · have hEq :
        {ξ : V × W | ξ = 0 ∨ ∃ t ∈ Set.Ioo (0 : ℝ) t₀, ∃ ξ' ∈ unitalLevelSet P_inf,
          ξ = oneParamGroup (E₁.prodMap F₂) t ξ'} = {ξ : V × W | P_inf ξ < t₀} := by
      ext ξ
      simp only [Set.mem_ofPred_eq]
      by_cases hξ : ξ = 0
      · subst hξ
        have h0 : P_inf 0 = 0 := (isPositiveDefinite_iff.mp hP_inf_Pd).2 0 |>.mpr rfl
        simp [h0, ht₀_pos]
      · simp only [hξ, false_or]
        exact (mem_sublevel_iff_polar hP_inf_Pd hG_exp hξ).symm
    rw [hEq]
    exact isOpen_lt hP_inf_Cont continuous_const
  · intro t ht ξ' hξ'
    have ht_mem : t ∈ Set.Ioc (0 : ℝ) t₁ := ⟨ht.1, le_trans ht.2.le (min_le_left _ _)⟩
    have hPinf_val : P_inf (oneParamGroup (E₁.prodMap F₂) t ξ') = t := by
      rw [← (mem_expSet_iff.mp hG_exp) t ht.1 ξ', mem_unitalLevelSet_iff.mp hξ', mul_one]
    have hle := ht₁ t ht_mem ξ' hξ'
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    change |(fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1)
        (shearMap Q (oneParamGroup (E₁.prodMap F₂) t ξ')) -
      P_inf (oneParamGroup (E₁.prodMap F₂) t ξ')| ≤ ε * t at hle
    rw [hPinf_val, abs_sub_le_iff] at hle
    constructor <;> linarith

/-- Three-way equivalence characterizing little-o decay relative to `P`, little-o decay relative to
`P ∘ shearMap Q`, and subhomogeneity of `R ∘ shearMap Q` with respect to `E₁.prodMap F₂` when
`{t^{E₁ - E₂}}` is contracting. -/
theorem rTildeVeryNice_tfae
    {P₁ P₂ : V → ℝ} {Q : W → V} {R : V × W → ℂ} {𝒪 : Set (V × W)}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂))
    (h𝒪_open : IsOpen 𝒪) (h𝒪_zero : (0 : V × W) ∈ 𝒪) (hR_cont : ContinuousOn R 𝒪) :
    List.TFAE [
      Asymptotics.IsLittleO (𝓝 (0 : V × W)) R (fun p => P₁ (p.1 + Q p.2) + P₂ p.1),
      Asymptotics.IsLittleO (𝓝 (0 : V × W)) (R ∘ shearMap Q)
        ((fun p => P₁ (p.1 + Q p.2) + P₂ p.1) ∘ shearMap Q),
      IsSubhomogeneous (R ∘ shearMap Q) (E₁.prodMap F₂)
    ] := by
  have hQCont : Continuous Q := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hQ0 : Q 0 = 0 := nmh_map_zero hP₂ hQ hE₂ hHom₂
  tfae_have 1 ↔ 2 := isLittleO_shearMap_iff hQCont hQ0
  tfae_have 2 → 3 :=
    isSubhomogeneous_of_isLittleO hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm hc.isNonExpanding
  tfae_have 3 → 2 := fun hSub => by
    let P : V × W → ℝ := fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    have hP₁_nn : ∀ v : V, 0 ≤ P₁ v := (isPositiveDefinite_iff.mp
      (isPositiveHomogeneous_iff.mp hP₁).2.1).1
    have hP₂_nn : ∀ v : V, 0 ≤ P₂ v := (isPositiveDefinite_iff.mp
      (isPositiveHomogeneous_iff.mp hP₂).2.1).1
    have hPtilde_nn : ∀ p : V × W, 0 ≤ (P ∘ shearMap Q) p := fun p =>
      add_nonneg (hP₁_nn _) (hP₂_nn _)
    rw [isLittleO_iff_forall_nhds hPtilde_nn]
    intro ε hε
    obtain ⟨K, hK_comp, hK_approx⟩ :=
      exists_approx_homogeneous_nhd hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm hc
    obtain ⟨τ, hτ_pos, hτ⟩ :=
      (isSubhomogeneous_iff.mp hSub) (ε / 2) (half_pos hε) K hK_comp
    obtain ⟨t₀, ht₀_mem, h𝒪'_open, h𝒪'_zero, happrox⟩ :=
      hK_approx hτ_pos (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    let 𝒪' : Set (V × W) :=
      {ξ | ξ = 0 ∨ ∃ t ∈ Set.Ioo (0 : ℝ) t₀, ∃ ξ' ∈ K,
        ξ = oneParamGroup (E₁.prodMap F₂) t ξ'}
    have hle_nonzero : ∀ ξ ∈ 𝒪', ξ ≠ 0 → ‖(R ∘ shearMap Q) ξ‖ ≤ ε * (P ∘ shearMap Q) ξ := by
      intro ξ hξ hξ_ne
      rcases hξ with rfl | ⟨t, ht, ξ', hξ', rfl⟩
      · exact absurd rfl hξ_ne
      · have ht_τ : t ∈ Set.Ioc (0 : ℝ) τ := ⟨ht.1, le_trans ht.2.le ht₀_mem.2⟩
        have hR_le := hτ t ht_τ ξ' hξ'
        have hP_ge := (happrox t ht ξ' hξ').1
        calc ‖(R ∘ shearMap Q) (oneParamGroup (E₁.prodMap F₂) t ξ')‖
            ≤ (ε / 2) * t := hR_le
          _ = ε * ((1 - 1 / 2) * t) := by ring
          _ ≤ ε * (P ∘ shearMap Q) (oneParamGroup (E₁.prodMap F₂) t ξ') :=
              mul_le_mul_of_nonneg_left hP_ge hε.le
    refine ⟨𝒪', h𝒪'_open, h𝒪'_zero, fun ξ hξ => ?_⟩
    by_cases hξ0 : ξ = 0
    · subst hξ0
      by_cases hsub : Subsingleton (V × W)
      · obtain ⟨s₀, hs₀_pos, hs₀⟩ :=
          (isSubhomogeneous_iff.mp hSub) 1 zero_lt_one {(0 : V × W)} isCompact_singleton
        have h0_le : ‖(R ∘ shearMap Q) 0‖ = 0 := by
          by_contra hne0
          have hpos : 0 < ‖(R ∘ shearMap Q) 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
          let s : ℝ := min s₀ (‖(R ∘ shearMap Q) 0‖ / 2)
          have hs_mem : s ∈ Set.Ioc (0 : ℝ) s₀ :=
            ⟨lt_min hs₀_pos (half_pos hpos), min_le_left _ _⟩
          have hs_le := hs₀ s hs_mem 0 (Set.mem_singleton 0)
          rw [map_zero, one_mul] at hs_le
          have : s ≤ ‖(R ∘ shearMap Q) 0‖ / 2 := min_le_right _ _
          linarith
        rw [h0_le]
        exact mul_nonneg hε.le (hPtilde_nn 0)
      · rw [not_subsingleton_iff_nontrivial] at hsub
        obtain ⟨v, hv⟩ := exists_ne (0 : V × W)
        let x : ℕ → V × W := fun n => ((n + 1 : ℝ)⁻¹) • v
        have hx_ne : ∀ n, x n ≠ 0 := fun n =>
          smul_ne_zero (inv_ne_zero (by positivity)) hv
        have hx_lim : Tendsto x atTop (𝓝 (0 : V × W)) := by
          simpa using
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
        have hT_cont : Continuous (shearMap Q) := by
          have heq : (shearHomeomorph hQCont : V × W → V × W) = shearMap Q :=
            funext (shearHomeomorph_apply hQCont)
          exact heq ▸ (shearHomeomorph hQCont).continuous
        have hT0 : shearMap Q (0 : V × W) = 0 := by
          rw [Prod.zero_eq_mk, shearMap_apply, hQ0, sub_zero]
        have hRT_cont : ContinuousAt (R ∘ shearMap Q) (0 : V × W) := by
          have hR0 : ContinuousAt R (shearMap Q (0 : V × W)) := by
            rw [hT0]
            exact hR_cont.continuousAt (h𝒪_open.mem_nhds h𝒪_zero)
          exact hR0.comp hT_cont.continuousAt
        have hP_cont : Continuous P :=
          ((isPositiveHomogeneous_iff.mp hP₁).1.comp
            (continuous_fst.add (hQCont.comp continuous_snd))).add
            ((isPositiveHomogeneous_iff.mp hP₂).1.comp continuous_fst)
        have hPT_cont : ContinuousAt (P ∘ shearMap Q) (0 : V × W) :=
          (hP_cont.comp hT_cont).continuousAt
        have hev : ∀ᶠ n in atTop,
            ‖(R ∘ shearMap Q) (x n)‖ ≤ ε * (P ∘ shearMap Q) (x n) := by
          filter_upwards [hx_lim (h𝒪'_open.mem_nhds h𝒪'_zero)] with n hn
          exact hle_nonzero (x n) hn (hx_ne n)
        exact le_of_tendsto_of_tendsto (hRT_cont.norm.tendsto.comp hx_lim)
          ((tendsto_const_nhds.mul (hPT_cont.tendsto.comp hx_lim))) hev
    · exact hle_nonzero ξ hξ hξ0
  tfae_finish

end Subhomogeneity

end

end Papers.arxiv_2206_05865
