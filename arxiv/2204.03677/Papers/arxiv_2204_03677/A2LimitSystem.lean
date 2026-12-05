module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.AG2WeylGroup
public import Papers.arxiv_2204_03677.FirstDualDefs
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
public import Papers.arxiv_2204_03677.RatListHelpers
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases

/-!
# Planar $A_2$ Limit System ($m = 0$)

Formalizes, under standard Lean axioms, Proposition 7.1 of Feigin and Vrabec on the $m = 0$
limit of the first dual $AG_2$ difference operator in the planar $A_2$ realization
(`a2PlaneConfig`, `a0Coeff`, `d0Op`, `sum_a0Coeff_eq_24`, `d0Op_eq_neg_twentyfour_add`,
`hasEntireApplication_d0Op`, and `applyEntire_d0Op_mem_a2PlaneQuasiInvariantSubring`).

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 7 (, lines 1246–1280):

* Lines 1249–1271: `a2PlaneConfig`, `a0Coeff`, `d0Op`,
  `ag2FirstCoeff_zero_rescale`, `sum_a0Coeff_eq_24`, `d0Op_eq_neg_twentyfour_add`.
* Proposition 7.1 (lines 1274–1280): `satisfiesOffAxiomatics_a0Coeff`,
  `hasEntireApplication_d0Op`, `applyEntire_d0Op_mem_a2PlaneQuasiInvariantSubring`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 2. Planar $A_2$ Limit System ($m = 0$) and Proposition 7.1 -/

section A2PlaneLimitSystem

/-- Planar $A_2$ configuration $(G_{2,\mathrm{short}}, G_{2,\mathrm{short},+}, 1)$ in
`Fin 2 → ℂ` for `ω ≠ 0`. -/
noncomputable def a2PlaneConfig (ω : ℂ) (hω : ω ≠ 0) : RootConfig 2 where
  roots := g2ShortRoots ω; posRoots := g2ShortPosRoots ω
  mult := by classical exact fun γ ↦ if γ ∈ g2ShortRoots ω then 1 else 0
  nonisotropic α hα := by rw [bilinPair_self_of_mem_g2ShortRoots hα]; exact pow_ne_zero 2 hω
  roots_eq_union := g2ShortRoots_def ω
  disjoint_pos_neg := by
    have hsub : g2ShortPosRoots ω ⊆ ag2PosRoots ω := by
      rw [ag2PosRoots_def, g2PosRoots_def]
      exact Finset.subset_union_right.trans Finset.subset_union_left
    exact (disjoint_ag2PosRoots_neg hω).mono hsub (Finset.image_subset_image hsub)
  collinear_pos α hα β hβ hne := by
    rintro ⟨c, hc⟩
    have hcol := (ag2Config ω hω 1 le_rfl).collinear_pos α
      (mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr (Or.inr hα)))) β
      (mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr (Or.inr hβ)))) hne ⟨c, hc⟩
    have ha2 := bilinPair_self_of_mem_g2ShortRoots
      (by rw [g2ShortRoots_def]; exact Finset.mem_union_left _ hα)
    have hb2 := bilinPair_self_of_mem_g2ShortRoots
      (by rw [g2ShortRoots_def]; exact Finset.mem_union_left _ hβ)
    rcases hcol with h | h <;> exfalso <;>
      [rw [h, bilinPair_smul_left, bilinPair_smul_right, ha2] at hb2;
       rw [h, bilinPair_smul_left, bilinPair_smul_right, hb2] at ha2] <;>
      exact pow_ne_zero 2 hω (by first | linear_combination hb2 / 3 | linear_combination ha2 / 3)
  mult_eq_zero_of_notMem _ hv := by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hv
  one_le_mult_reduced α hα _ := by
    classical exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ absurd hα h).symm

@[simp] theorem a2PlaneConfig_roots (ω : ℂ) (hω : ω ≠ 0) :
    (a2PlaneConfig ω hω).roots = g2ShortRoots ω := by rfl

@[simp] theorem a2PlaneConfig_posRoots (ω : ℂ) (hω : ω ≠ 0) :
    (a2PlaneConfig ω hω).posRoots = g2ShortPosRoots ω := by rfl

theorem a2PlaneConfig_mult_of_mem {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∈ g2ShortRoots ω) : (a2PlaneConfig ω hω).mult γ = 1 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

theorem a2PlaneConfig_mult_of_notMem {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∉ g2ShortRoots ω) : (a2PlaneConfig ω hω).mult γ = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hγ

private lemma a2PlaneConfig_roots_subset_ag2Roots (ω : ℂ) (hω : ω ≠ 0) :
    (a2PlaneConfig ω hω).roots ⊆ ag2Roots ω := fun v hv ↦ by
  rw [a2PlaneConfig_roots, mem_g2ShortRoots] at hv
  rcases hv with ⟨i, rfl | rfl⟩
  · exact mem_ag2Roots.mpr (Or.inl (mem_ag2PosRoots.mpr
      (Or.inl (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))))))
  · exact mem_ag2Roots.mpr (Or.inr ⟨ag2Beta ω i, mem_ag2PosRoots.mpr
      (Or.inl (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩)))), rfl⟩)

private lemma notMem_g2Roots_of_scale {ω : ℂ} (hω : ω ≠ 0) {v : Fin 2 → ℂ} (c : ℂ)
    (hvv : bilinPair v v = c * ω ^ 2) (hc1 : c ≠ 1) (hc3 : c ≠ 3) : v ∉ g2Roots ω := fun hv ↦ by
  rcases mem_g2Roots.mp hv with hL | hS
  · exact hc3 (mul_right_cancel₀ (pow_ne_zero 2 hω)
      (hvv ▸ bilinPair_self_of_mem_g2LongRoots hL))
  · exact hc1 (mul_right_cancel₀ (pow_ne_zero 2 hω)
      (by simpa [hvv] using bilinPair_self_of_mem_g2ShortRoots hS))

/-- The reduced positive root subset of `a2PlaneConfig ω hω` is `g2ShortPosRoots ω`. -/
theorem a2PlaneConfig_reducedPosRoots (ω : ℂ) (hω : ω ≠ 0) :
    (a2PlaneConfig ω hω).reducedPosRoots = g2ShortPosRoots ω := by
  ext α; rw [RootConfig.mem_reducedPosRoots, a2PlaneConfig_posRoots, a2PlaneConfig_roots]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm ↦ notMem_g2Roots_of_scale hω (1 / 4)
    (by obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp h
        rw [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self]; ring)
    (by norm_num) (by norm_num) (mem_g2Roots.mpr (Or.inr hm))⟩⟩

/-- Each short root `ag2Beta ω i` in `a2PlaneConfig ω hω` has quasi-invariance shift `{1}`. -/
theorem a2PlaneConfig_axiomShifts (ω : ℂ) (hω : ω ≠ 0) (i : Fin 3) :
    (a2PlaneConfig ω hω).axiomShifts (ag2Beta ω i) = {1} := by
  have hm1 := a2PlaneConfig_mult_of_mem hω (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)
  have hm2 : (a2PlaneConfig ω hω).mult ((2 : ℂ) • ag2Beta ω i) = 0 :=
    a2PlaneConfig_mult_of_notMem hω fun hm ↦ notMem_g2Roots_of_scale hω 4
      (by rw [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self]; ring)
      (by norm_num) (by norm_num) (mem_g2Roots.mpr (Or.inr hm))
  ext s; rw [RootConfig.mem_axiomShifts, hm1, hm2, Finset.mem_singleton]
  exact ⟨by rintro (⟨_, _⟩ | ⟨t, _, _, _⟩) <;> omega, fun h ↦ Or.inl ⟨by omega, by omega⟩⟩

/-- `a2PlaneConfig ω hω` satisfies `IsWeylInvariantConfig`. -/
theorem isWeylInvariantConfig_a2PlaneConfig {ω : ℂ} (hω : ω ≠ 0) :
    IsWeylInvariantConfig (a2PlaneConfig ω hω) := by
  have hsub := a2PlaneConfig_roots_subset_ag2Roots ω hω
  refine ⟨fun w hw α hα ↦ (weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw).mpr hα,
    fun w hw α hα ↦ ?_⟩
  rw [a2PlaneConfig_roots] at hα
  rw [a2PlaneConfig_mult_of_mem hω ((weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw).mpr hα),
    a2PlaneConfig_mult_of_mem hω hα]

/-- `(a2PlaneConfig ω hω).axiomShifts` satisfies `IsWeylInvariantAxiomatics`. -/
theorem isWeylInvariantAxiomatics_a2PlaneConfig {ω : ℂ} (hω : ω ≠ 0) :
    IsWeylInvariantAxiomatics (a2PlaneConfig ω hω) (a2PlaneConfig ω hω).axiomShifts :=
  isWeylInvariantAxiomatics_axiomShifts (isWeylInvariantConfig_a2PlaneConfig hω)

/-- `g2Roots ω` is $W$-invariant under any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`. -/
theorem isWeylInvariantShifts_g2Roots {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) : IsWeylInvariantShifts cfg (g2Roots ω) :=
  ⟨notMem_g2Roots_of_scale hω 0 (by simp) (by norm_num) (by norm_num),
    fun _ hw _ hτ ↦ (weylGroup_mem_g2Roots_iff_of_subset hω hsub hw).mpr hτ⟩

private lemma a2PlaneConfig_axiomShifts_absRoot {ω : ℂ} (hω : ω ≠ 0)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (a2PlaneConfig ω hω))
    {β : Fin 2 → ℂ} (hβ : β ∈ (a2PlaneConfig ω hω).reducedPosRoots) :
    (a2PlaneConfig ω hω).axiomShifts (absRoot (a2PlaneConfig ω hω) (w β)) =
      (a2PlaneConfig ω hω).axiomShifts β := by
  have hW := isWeylInvariantConfig_a2PlaneConfig hω
  have habs := absRoot_mem_reducedPosRoots hW ((weylGroup_mem_reducedRoots_iff hW hw).mpr
    ((a2PlaneConfig ω hω).mem_reducedRoots.mpr ⟨(a2PlaneConfig ω hω).posRoots_subset_roots
      ((a2PlaneConfig ω hω).reducedPosRoots_subset_posRoots hβ),
      ((a2PlaneConfig ω hω).mem_reducedPosRoots.mp hβ).2⟩))
  rw [a2PlaneConfig_reducedPosRoots] at habs hβ
  obtain ⟨i, hi⟩ := mem_g2ShortPosRoots.mp habs; obtain ⟨j, hj⟩ := mem_g2ShortPosRoots.mp hβ
  rw [← hi, ← hj, a2PlaneConfig_axiomShifts, a2PlaneConfig_axiomShifts]

private noncomputable def sβ (ω : ℂ) (hω : ω ≠ 0) (i : Fin 3) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  orthoReflectEquiv (ag2Beta ω i) (bilinPair_ag2Beta_self_ne_zero hω i)

private lemma sβ_mem {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    sβ ω hω i ∈ weylGroup (a2PlaneConfig ω hω) :=
  orthoReflectEquiv_mem_weylGroup
    (by rw [a2PlaneConfig_roots]; exact mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)

private lemma orthoReflect_ag2Beta_eq {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) {v w : Fin 2 → ℂ}
    (k : ℂ) (hb : bilinPair v (ag2Beta ω i) = k * ω ^ 2) (hv : v - (2 * k) • ag2Beta ω i = w) :
    orthoReflect (ag2Beta ω i) v = w := by
  rw [orthoReflect_apply_eq, bilinPair_comm, hb, bilinPair_ag2Beta_self,
    show 2 * (k * ω ^ 2) / ω ^ 2 = 2 * k by field_simp [pow_ne_zero 2 hω], hv]

private lemma sβ_two_zero {ω : ℂ} (hω : ω ≠ 0) : sβ ω hω 2 (ag2Beta ω 0) = ag2Beta ω 1 :=
  orthoReflect_ag2Beta_eq hω 2 (-1 / 2) (by rw [bilinPair_ag2Beta_zero_two]; ring)
    (by ext k; fin_cases k <;> simp <;> ring)
private lemma sβ_two_one {ω : ℂ} (hω : ω ≠ 0) : sβ ω hω 2 (ag2Beta ω 1) = ag2Beta ω 0 :=
  orthoReflect_ag2Beta_eq hω 2 (1 / 2) (bilinPair_ag2Beta_one_two ω)
    (by ext k; fin_cases k <;> simp; ring)
private lemma sβ_one_zero {ω : ℂ} (hω : ω ≠ 0) : sβ ω hω 1 (ag2Beta ω 0) = -ag2Beta ω 2 :=
  orthoReflect_ag2Beta_eq hω 1 (1 / 2) (bilinPair_ag2Beta_zero_one ω)
    (by ext k; fin_cases k <;> simp; ring)
private lemma sβ_one_two {ω : ℂ} (hω : ω ≠ 0) : sβ ω hω 1 (ag2Beta ω 2) = -ag2Beta ω 0 :=
  orthoReflect_ag2Beta_eq hω 1 (1 / 2) (by rw [bilinPair_comm, bilinPair_ag2Beta_one_two])
    (by ext k; fin_cases k <;> simp; ring)
private lemma sβ_one_alpha_zero {ω : ℂ} (hω : ω ≠ 0) : sβ ω hω 1 (ag2Alpha ω 0) = -ag2Alpha ω 2 :=
  orthoReflect_ag2Beta_eq hω 1 (3 / 2) (bilinPair_ag2Alpha_zero_ag2Beta_one ω)
    (by ext k; fin_cases k <;> simp <;> ring)
private lemma sβ_two_alpha_zero {ω : ℂ} (hω : ω ≠ 0) : sβ ω hω 2 (ag2Alpha ω 0) = -ag2Alpha ω 1 :=
  orthoReflect_ag2Beta_eq hω 2 (3 / 2) (bilinPair_ag2Alpha_zero_ag2Beta_two ω)
    (by ext k; fin_cases k <;> simp <;> ring)

private lemma exists_weylGroup_a2PlaneConfig_ag2Beta_pos {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    ∃ w ∈ weylGroup (a2PlaneConfig ω hω), w (ag2Beta ω 0) = ag2Beta ω i := by
  fin_cases i
  · exact ⟨1, one_mem _, rfl⟩
  · exact ⟨sβ ω hω 2, sβ_mem hω 2, sβ_two_zero hω⟩
  · exact ⟨sβ ω hω 0 * sβ ω hω 2, mul_mem (sβ_mem hω 0) (sβ_mem hω 2), by
      change sβ ω hω 0 (sβ ω hω 2 (ag2Beta ω 0)) = _
      rw [sβ_two_zero hω]; exact orthoReflect_ag2Beta_zero_ag2Beta_one hω⟩

private lemma exists_weylGroup_a2PlaneConfig_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0)
    {v : Fin 2 → ℂ} (hv : v ∈ g2ShortRoots ω) :
    ∃ w ∈ weylGroup (a2PlaneConfig ω hω), w (ag2Beta ω 0) = v := by
  rcases mem_g2ShortRoots.mp hv with ⟨i, rfl | rfl⟩
  · exact exists_weylGroup_a2PlaneConfig_ag2Beta_pos hω i
  · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨sβ ω hω 0, sβ_mem hω 0, orthoReflect_ag2Beta_zero_self hω⟩
    · exact ⟨sβ ω hω 0 * sβ ω hω 1, mul_mem (sβ_mem hω 0) (sβ_mem hω 1), by
        change sβ ω hω 0 (sβ ω hω 1 (ag2Beta ω 0)) = _
        rw [sβ_one_zero hω, map_neg]; simp [sβ, orthoReflect_ag2Beta_zero_ag2Beta_two hω]⟩
    · exact ⟨sβ ω hω 1, sβ_mem hω 1, sβ_one_zero hω⟩

private lemma exists_weylGroup_a2PlaneConfig_ag2Alpha_or_neg {ω : ℂ} (hω : ω ≠ 0)
    {v : Fin 2 → ℂ} (hv : v ∈ g2LongRoots ω) :
    ∃ w ∈ weylGroup (a2PlaneConfig ω hω), w (ag2Alpha ω 0) = v ∨ w (-ag2Alpha ω 0) = v := by
  rcases mem_g2LongRoots.mp hv with ⟨i, rfl | rfl⟩ <;> fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact ⟨1, one_mem _, Or.inl rfl⟩
  · exact ⟨sβ ω hω 2, sβ_mem hω 2, Or.inr (by rw [map_neg, sβ_two_alpha_zero hω, neg_neg])⟩
  · exact ⟨sβ ω hω 1, sβ_mem hω 1, Or.inr (by rw [map_neg, sβ_one_alpha_zero hω, neg_neg])⟩
  · exact ⟨1, one_mem _, Or.inr rfl⟩
  · exact ⟨sβ ω hω 2, sβ_mem hω 2, Or.inl (sβ_two_alpha_zero hω)⟩
  · exact ⟨sβ ω hω 1, sβ_mem hω 1, Or.inl (sβ_one_alpha_zero hω)⟩

/-- The quasi-invariant analytic ring of the planar $A_2$ configuration: entire functions `p`
satisfying `p (z + β_i) = p (z - β_i)` at `⟨β_i, z⟩ = 0` for all `i : Fin 3`. -/
def a2PlaneQuasiInvariantSubring (ω : ℂ) : Subring ((Fin 2 → ℂ) → ℂ) where
  carrier := {p | AnalyticOnNhd ℂ p Set.univ ∧ ∀ i : Fin 3, ∀ z : Fin 2 → ℂ,
    bilinPair (ag2Beta ω i) z = 0 → p (z + ag2Beta ω i) = p (z - ag2Beta ω i)}
  mul_mem' hp hq := ⟨hp.1.mul hq.1, fun i z hz ↦ by simp [hp.2 i z hz, hq.2 i z hz]⟩
  one_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ ↦ rfl⟩
  add_mem' hp hq := ⟨hp.1.add hq.1, fun i z hz ↦ by simp [hp.2 i z hz, hq.2 i z hz]⟩
  zero_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ ↦ rfl⟩
  neg_mem' hp := ⟨hp.1.neg, fun i z hz ↦ by simp [hp.2 i z hz]⟩

@[simp] theorem mem_a2PlaneQuasiInvariantSubring {ω : ℂ} {p : (Fin 2 → ℂ) → ℂ} :
    p ∈ a2PlaneQuasiInvariantSubring ω ↔ AnalyticOnNhd ℂ p Set.univ ∧
      ∀ i : Fin 3, ∀ z : Fin 2 → ℂ,
        bilinPair (ag2Beta ω i) z = 0 → p (z + ag2Beta ω i) = p (z - ag2Beta ω i) := Iff.rfl

/-- `a2PlaneQuasiInvariantSubring ω` coincides with `quasiInvariantAnalyticSubring` of
`a2PlaneConfig ω hω`. -/
theorem a2PlaneQuasiInvariantSubring_eq (ω : ℂ) (hω : ω ≠ 0) :
    a2PlaneQuasiInvariantSubring ω =
      quasiInvariantAnalyticSubring (a2PlaneConfig ω hω).reducedPosRoots
        (a2PlaneConfig ω hω).axiomShifts := by
  ext p; rw [mem_a2PlaneQuasiInvariantSubring, mem_quasiInvariantAnalyticSubring,
    isQuasiInvariant_iff, a2PlaneConfig_reducedPosRoots]
  refine and_congr_right fun _ ↦ ⟨fun h α hα s hs z hz ↦ ?_, fun h i z hz ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hα
    rw [a2PlaneConfig_axiomShifts, Finset.mem_singleton] at hs; subst hs; simpa using h i z hz
  · simpa using h (ag2Beta ω i) (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩) 1
      (by rw [a2PlaneConfig_axiomShifts]; exact Finset.mem_singleton_self 1) z hz

/-- Rational shift coefficient $a_{\tau, 0}(z) \in \mathrm{RatFuncn}\, 2$ of the $m = 0$ planar
$A_2$ limit operator $D_0$ for $\tau \in G_2$ (and `0` outside $G_2$). -/
noncomputable def a0Coeff (ω : ℂ) (τ : Fin 2 → ℂ) : RatFuncn 2 := by
  classical
  exact if τ ∈ g2ShortRoots ω then
    algebraMap ℂ (RatFuncn 2) 3 *
      (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = (1 / 2 : ℂ)),
        ratLinFactor γ ((1 / 2 : ℂ) * bilinPair γ γ) ((1 / 2 : ℂ) * bilinPair γ γ)) *
      (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ (bilinPair γ γ) 0)
  else if τ ∈ g2LongRoots ω then
    ∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = (3 / 2 : ℂ)),
      ratLinFactor γ ((3 / 2 : ℂ) * bilinPair γ γ) (-(1 / 2 : ℂ) * bilinPair γ γ)
  else 0

/-- Planar $A_2$ limit difference operator $D_0 = \sum_{\tau \in G_2} a_{\tau, 0}(z) (T_\tau - 1)$
of equation `(7.1)`. -/
noncomputable def d0Op (ω : ℂ) : RationalShiftOp 2 := diffOp (g2Roots ω) (a0Coeff ω)

theorem d0Op_def (ω : ℂ) : d0Op ω = diffOp (g2Roots ω) (a0Coeff ω) := by rfl

theorem a0Coeff_of_mem_g2ShortRoots {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∈ g2ShortRoots ω) :
    a0Coeff ω τ =
      algebraMap ℂ (RatFuncn 2) 3 *
        (∏ γ ∈ (by
          classical
          exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = (1 / 2 : ℂ))),
          ratLinFactor γ ((1 / 2 : ℂ) * bilinPair γ γ) ((1 / 2 : ℂ) * bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ (bilinPair γ γ) 0) := by
  classical unfold a0Coeff; simp only [hτ, ↓reduceIte]

theorem a0Coeff_of_mem_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ g2LongRoots ω) :
    a0Coeff ω τ =
      ∏ γ ∈ (by
        classical
        exact (g2ShortRoots ω).filter
          (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = (3 / 2 : ℂ))),
        ratLinFactor γ ((3 / 2 : ℂ) * bilinPair γ γ) (-(1 / 2 : ℂ) * bilinPair γ γ) := by
  have hnotS := Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω) hτ
  classical unfold a0Coeff; simp only [hnotS, hτ, ↓reduceIte]

theorem a0Coeff_of_notMem {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∉ g2Roots ω) :
    a0Coeff ω τ = 0 := by
  rw [mem_g2Roots, not_or] at hτ; classical unfold a0Coeff; simp only [hτ.2, hτ.1, ↓reduceIte]

/-- Linear equivalence $z \mapsto \frac{1}{2} z$ on `Fin 2 → ℂ` for the $m = 0$ rescaling from
$\mathcal{D}_1$ to $D_0$. -/
noncomputable def halfScaleEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun z := (2⁻¹ : ℂ) • z; map_add' := smul_add _; map_smul' c x := by dsimp; rw [smul_comm]
  invFun z := (2 : ℂ) • z
  left_inv z := by dsimp; rw [smul_smul]; norm_num
  right_inv z := by dsimp; rw [smul_smul]; norm_num

theorem ratMapLinearEquiv_halfScaleEquiv_ratLinFactor (γ : Fin 2 → ℂ) (num pole : ℂ) :
    ratMapLinearEquiv halfScaleEquiv (ratLinFactor γ num pole) =
      ratLinFactor γ (num / 2) (pole / 2) := by
  have hpoly : polyMapLinearEquiv halfScaleEquiv (affineLinearForm γ pole) =
      MvPolynomial.C 2 * affineLinearForm γ (pole / 2) := MvPolynomial.funext fun z ↦ by
    rw [eval_polyMapLinearEquiv, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      eval_affineLinearForm, eval_affineLinearForm]
    change bilinPair γ ((2 : ℂ) • z) - pole = 2 * (bilinPair γ z - pole / 2)
    rw [bilinPair_smul_right]; ring
  have hC : polyMapLinearEquiv halfScaleEquiv (MvPolynomial.C num) = MvPolynomial.C num := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  rw [ratLinFactor_def, map_sub, map_one, map_div₀, ratMapLinearEquiv_algebraMap,
    ratMapLinearEquiv_algebraMap, hpoly, hC, map_mul, ratLinFactor_def]; congr 1
  have h2 : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.C (2 : ℂ)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simp)
  have hnum : MvPolynomial.C num = (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) *
      MvPolynomial.C (num / 2) := by rw [← map_mul]; congr 1; ring
  rw [hnum, map_mul, mul_div_mul_left _ _ h2]

private lemma filter_g2ShortRoots_coroot_one_beta0 {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair (ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2ShortRoots ω).filter (fun γ ↦ bilinPair (ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Beta ω 0} := by
  have hsq := pow_ne_zero 2 hω
  ext γ; simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_singleton,
    bilinPair_coroot_two_smul]
  refine ⟨fun ⟨⟨j, hj⟩, hc⟩ ↦ ?_, fun h ↦ by
    subst h; rw [bilinPair_ag2Beta_self, div_self hsq]; exact ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩
  rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rcases hj with rfl | rfl
    · rfl
    · exfalso; simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg,
        bilinPair_ag2Beta_self] at hc
      have h' := (div_eq_one_iff_eq hsq).mp hc; exact hsq (by linear_combination -h' / 2)
  · rcases hj with rfl | rfl <;> exfalso <;>
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self,
        bilinPair_ag2Beta_zero_one] at hc <;> have h' := (div_eq_one_iff_eq hsq).mp hc
    · exact hsq (by linear_combination -2 * h')
    · exact hsq (by linear_combination -2 * h' / 3)
  · rcases hj with rfl | rfl <;> exfalso <;>
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self,
        bilinPair_ag2Beta_zero_two] at hc <;> have h' := (div_eq_one_iff_eq hsq).mp hc
    · exact hsq (by linear_combination -2 * h' / 3)
    · exact hsq (by linear_combination -2 * h')

private lemma filter_g2ShortRoots_coroot_one_self {ω : ℂ} (hω : ω ≠ 0) {u : Fin 2 → ℂ}
    (hu : u ∈ g2ShortRoots ω) [DecidablePred (fun γ ↦ bilinPair u (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2ShortRoots ω).filter (fun γ ↦ bilinPair u (coroot ((2 : ℂ) • γ)) = 1) = {u} := by
  obtain ⟨w, hw, rfl⟩ := exists_weylGroup_a2PlaneConfig_ag2Beta_zero hω hu
  have hsub := a2PlaneConfig_roots_subset_ag2Roots ω hω; have hbil := bilinPair_weylGroup hw
  have h0 := filter_g2ShortRoots_coroot_one_beta0 hω
  have hwinv : ∀ v : Fin 2 → ℂ, w (w⁻¹ v) = v := fun v ↦ by simp
  ext γ; rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hγ, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hw1 : w⁻¹ γ ∈ (g2ShortRoots ω).filter
        (fun γ' ↦ bilinPair (ag2Beta ω 0) (coroot ((2 : ℂ) • γ')) = 1) := by
      rw [Finset.mem_filter]
      refine ⟨(weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub (inv_mem hw)).mpr hγ, ?_⟩
      rw [← map_smul, ← (coroot_weylGroup (inv_mem hw) ((2 : ℂ) • γ)).symm,
        ← hbil (ag2Beta ω 0) _, hwinv, hc]
    rw [h0, Finset.mem_singleton] at hw1
    exact (hwinv γ).symm.trans (congrArg (⇑w) hw1)
  · subst h; exact ⟨hu, by rw [bilinPair_coroot_two_smul, bilinPair_self_of_mem_g2ShortRoots hu,
      div_self (pow_ne_zero 2 hω)]⟩

private lemma ratLinFactor_mul_cancel_zero {γ : Fin 2 → ℂ} (hγ0 : γ ≠ 0) (a q : ℂ) :
    ratLinFactor γ a 0 * ratLinFactor γ (-q) q = ratLinFactor γ (a - q) q := by
  have hden0 : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (affineLinearForm γ 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hγ0 0)
  rw [ratLinFactor_eq_div hγ0, ratLinFactor_eq_div hγ0, ratLinFactor_eq_div hγ0,
    zero_add, add_neg_cancel, show q + (a - q) = a by ring, div_mul_div_comm]; field_simp [hden0]

/-- Exact $m = 0$ rescaling identity: pulling back `ag2FirstCoeff ω 0 ((2 : ℂ) • τ)` by
`z ↦ 2 * z` yields `a0Coeff ω τ` for all `τ : Fin 2 → ℂ`. -/
theorem ag2FirstCoeff_zero_rescale {ω : ℂ} (hω : ω ≠ 0) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv halfScaleEquiv (ag2FirstCoeff ω 0 ((2 : ℂ) • τ)) = a0Coeff ω τ := by
  classical
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hsc : ∀ u γ : Fin 2 → ℂ, ∀ c : ℂ,
      bilinPair ((2 : ℂ) • u) (coroot ((2 : ℂ) • γ)) = 2 * c ↔
        bilinPair u (coroot ((2 : ℂ) • γ)) = c := fun u γ c ↦ by
    rw [bilinPair_smul_left]; exact ⟨fun h ↦ by linear_combination h / 2, fun h ↦ by
      linear_combination 2 * h⟩
  have hzero : ∀ (γ : Fin 2 → ℂ) (a : ℂ), ratLinFactor γ 0 a = 1 := fun γ a ↦ by
    rw [ratLinFactor_def, map_zero, map_zero, zero_div, sub_zero]
  have hL1_eq : ∀ u : Fin 2 → ℂ, ∏ γ ∈ (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • u) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ (0 / 2) (0 / 2) = 1 := fun _ ↦ Finset.prod_eq_one fun γ _ ↦ by
    simpa [zero_div] using hzero γ 0
  have hmid : ∀ γ : Fin 2 → ℂ, ratLinFactor γ (0 / 2) (-(2 : ℂ) * bilinPair γ γ / 2) = 1 :=
    fun γ ↦ by simpa [zero_div] using hzero γ _
  by_cases hS : τ ∈ g2ShortRoots ω
  · rw [ag2FirstCoeff_of_mem_g2ShortRoots 0 hS, a0Coeff_of_mem_g2ShortRoots hS]
    simp only [Nat.cast_zero, mul_zero, zero_add, zero_sub, neg_zero, zero_mul, map_mul,
      AlgEquiv.commutes, map_prod, ratMapLinearEquiv_halfScaleEquiv_ratLinFactor]
    have hu1 : ratLinFactor τ (0 / 2) (-bilinPair τ τ / 2) = 1 := by
      simpa [zero_div] using hzero τ (-bilinPair τ τ / 2)
    have hflt : (g2ShortRoots ω).filter
          (fun γ ↦ bilinPair ((2 : ℂ) • τ) (coroot ((2 : ℂ) • γ)) = 1) =
        (g2ShortRoots ω).filter
          (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = (1 / 2 : ℂ)) := by
      ext γ; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      conv_lhs => rw [show (1 : ℂ) = 2 * (1 / 2) by norm_num, hsc]
    rw [hL1_eq τ, hu1, mul_one, mul_one, hflt, filter_g2ShortRoots_coroot_one_self hω hS,
      Finset.prod_singleton]
    congr 1
    · congr 1; refine Finset.prod_congr rfl fun γ hγ ↦ ?_
      have hγ0 := ne_zero_of_bilinPair_self_ne_zero
        (by rw [bilinPair_self_of_mem_g2ShortRoots (Finset.mem_filter.mp hγ).1]; exact hsq)
      rw [hmid γ, mul_one, show (0 : ℂ) / 2 = 0 by ring,
        show (2 : ℂ) * bilinPair γ γ / 2 = bilinPair γ γ by ring,
        show (-1 : ℂ) * bilinPair γ γ / 2 = -((1 / 2 : ℂ) * bilinPair γ γ) by ring,
        show bilinPair γ γ / 2 = (1 / 2 : ℂ) * bilinPair γ γ by ring,
        ratLinFactor_mul_cancel_zero hγ0,
        show bilinPair γ γ - (1 / 2 : ℂ) * bilinPair γ γ = (1 / 2 : ℂ) * bilinPair γ γ by ring]
    · congr 1 <;> ring
  · by_cases hL : τ ∈ g2LongRoots ω
    · rw [ag2FirstCoeff_of_mem_g2LongRoots hω 0 hL, a0Coeff_of_mem_g2LongRoots hω hL]
      simp only [Nat.cast_zero, mul_zero, zero_add, zero_mul, map_mul, map_prod,
        ratMapLinearEquiv_halfScaleEquiv_ratLinFactor]
      have hu1 : ratLinFactor τ (0 / 2) (0 / 2) = 1 := by simpa [zero_div] using hzero τ 0
      have hu2 : ratLinFactor τ (0 / 2) (-bilinPair τ τ / 2) = 1 := by
        simpa [zero_div] using hzero τ (-bilinPair τ τ / 2)
      have hflt : (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • τ) (coroot ((2 : ℂ) • γ)) = 3) =
          (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = (3 / 2 : ℂ)) := by
        ext γ; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
        conv_lhs => rw [show (3 : ℂ) = 2 * (3 / 2) by norm_num, hsc]
      rw [hL1_eq τ, hu1, hu2, mul_one, mul_one, mul_one, hflt]
      refine Finset.prod_congr rfl fun γ hγ ↦ ?_
      have hγ0 := ne_zero_of_bilinPair_self_ne_zero
        (by rw [bilinPair_self_of_mem_g2ShortRoots (Finset.mem_filter.mp hγ).1]; exact hsq)
      rw [hmid γ, mul_one, show (0 : ℂ) / 2 = 0 by ring,
        show (2 : ℂ) * bilinPair γ γ / 2 = bilinPair γ γ by ring,
        show (1 : ℂ) * bilinPair γ γ / 2 = -(-(1 / 2 : ℂ) * bilinPair γ γ) by ring,
        show -bilinPair γ γ / 2 = -(1 / 2 : ℂ) * bilinPair γ γ by ring,
        ratLinFactor_mul_cancel_zero hγ0,
        show bilinPair γ γ - -(1 / 2 : ℂ) * bilinPair γ γ = (3 / 2 : ℂ) * bilinPair γ γ by ring]
    · have hnotG : τ ∉ g2Roots ω := by rw [mem_g2Roots]; exact not_or.mpr ⟨hL, hS⟩
      have hnot2 : (2 : ℂ) • τ ∉ twoG2Shifts ω := fun hm ↦ by
        obtain ⟨u, hu, heq⟩ := mem_twoG2Shifts.mp hm
        exact hnotG (smul_right_injective (Fin 2 → ℂ) (two_ne_zero' ℂ) heq ▸ hu)
      rw [ag2FirstCoeff_of_notMem ω 0 hnot2, map_zero, a0Coeff_of_notMem hnotG]

/-- Equivariance of `a0Coeff ω` under `weylGroup cfg` whenever `cfg.roots ⊆ ag2Roots ω`. -/
theorem ratMapLinearEquiv_a0Coeff_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (a0Coeff ω τ) = a0Coeff ω (w τ) := by
  classical
  have hbil := bilinPair_weylGroup hw
  have hcor : ∀ γ, bilinPair (w τ) (coroot ((2 : ℂ) • w γ)) =
      bilinPair τ (coroot ((2 : ℂ) • γ)) := fun γ ↦ by rw [← map_smul, coroot_weylGroup hw, hbil]
  have hprod : ∀ (c : ℂ) (F : (Fin 2 → ℂ) → RatFuncn 2),
      (∀ γ, ratMapLinearEquiv w (F γ) = F (w γ)) →
      ratMapLinearEquiv w
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c), F γ) =
      ∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair (w τ) (coroot ((2 : ℂ) • γ)) = c),
        F γ := fun c F hF ↦ by
    rw [map_prod]
    refine Finset.prod_nbij' (fun γ ↦ w γ) (fun γ ↦ w⁻¹ γ)
      (fun γ hγ ↦ Finset.mem_filter.mpr
        ⟨(weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw).mpr (Finset.mem_filter.mp hγ).1,
         by rw [hcor, (Finset.mem_filter.mp hγ).2]⟩)
      (fun γ hγ ↦ Finset.mem_filter.mpr
        ⟨(weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub (inv_mem hw)).mpr
          (Finset.mem_filter.mp hγ).1,
         by have h := (Finset.mem_filter.mp hγ).2
            rwa [← (by simp : w (w⁻¹ γ) = γ), hcor] at h⟩)
      (fun γ _ ↦ w.symm_apply_apply γ) (fun γ _ ↦ w.apply_symm_apply γ) (fun γ _ ↦ hF γ)
  by_cases hS : τ ∈ g2ShortRoots ω
  · rw [a0Coeff_of_mem_g2ShortRoots hS,
      a0Coeff_of_mem_g2ShortRoots ((weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw).mpr hS),
      map_mul, map_mul, AlgEquiv.commutes]
    congr 1
    · congr 1; exact hprod (1 / 2) _ fun γ ↦ by simp [ratMapLinearEquiv_ratLinFactor hbil, hbil]
    · exact hprod 1 _ fun γ ↦ by simp [ratMapLinearEquiv_ratLinFactor hbil, hbil]
  · by_cases hL : τ ∈ g2LongRoots ω
    · rw [a0Coeff_of_mem_g2LongRoots hω hL,
        a0Coeff_of_mem_g2LongRoots hω ((weylGroup_mem_g2LongRoots_iff_of_subset hω hsub hw).mpr hL)]
      exact hprod (3 / 2) _ fun γ ↦ by simp [ratMapLinearEquiv_ratLinFactor hbil, hbil]
    · have hnot : τ ∉ g2Roots ω := by rw [mem_g2Roots]; exact not_or.mpr ⟨hL, hS⟩
      rw [a0Coeff_of_notMem hnot, map_zero,
        a0Coeff_of_notMem (mt (weylGroup_mem_g2Roots_iff_of_subset hω hsub hw).mp hnot)]

/-- Condition $(D_3)$ (`SatisfiesSymmetryCond`) for `a0Coeff ω` under `a2PlaneConfig ω hω`. -/
theorem satisfiesSymmetryCond_a0Coeff {ω : ℂ} (hω : ω ≠ 0) :
    SatisfiesSymmetryCond (a2PlaneConfig ω hω) (g2Roots ω) (a0Coeff ω) :=
  fun _ hw τ _ ↦ ratMapLinearEquiv_a0Coeff_of_subset hω
    (a2PlaneConfig_roots_subset_ag2Roots ω hω) hw τ

private lemma ne_zero_of_mem_g2ShortRoots_a2 {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∈ g2ShortRoots ω) : γ ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero
    (by rw [bilinPair_self_of_mem_g2ShortRoots hγ]; exact pow_ne_zero 2 hω)

/-- Every coefficient `a0Coeff ω τ` for `τ ∈ g2Roots ω` (`ω ≠ 0`) has total degree `0`. -/
theorem ratFuncDeg_a0Coeff {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ} (hτ : τ ∈ g2Roots ω) :
    ratFuncDeg (a0Coeff ω τ) = 0 := by
  rcases mem_g2Roots.mp hτ with hL | hS
  · rw [a0Coeff_of_mem_g2LongRoots hω hL]
    exact ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
      ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2ShortRoots_a2 hω (Finset.mem_filter.mp hγ).1) _ _
  · rw [a0Coeff_of_mem_g2ShortRoots hS, ratFuncDeg_mul, ratFuncDeg_mul,
      ratFuncDeg_algebraMap_C_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2ShortRoots_a2 hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2ShortRoots_a2 hω (Finset.mem_filter.mp hγ).1) _ _,
      zero_add, zero_add]

/-- Condition $(D_1)$ (`SatisfiesDegreeZeroCond`) for `a0Coeff ω`. -/
theorem satisfiesDegreeZeroCond_a0Coeff {ω : ℂ} (hω : ω ≠ 0) :
    SatisfiesDegreeZeroCond (g2Roots ω) (a0Coeff ω) := fun _ hτ ↦ ratFuncDeg_a0Coeff hω hτ

private lemma negLinearEquiv_mem_ag2WeylGroup {ω : ℂ} (hω : ω ≠ 0) :
    negLinearEquiv 2 ∈ weylGroup (ag2Config ω hω 1 le_rfl) := by
  let sα := orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0)
  have heq : negLinearEquiv 2 = sα * sβ ω hω 0 := by
    ext z k
    have hs : sα (sβ ω hω 0 z) = -z := by
      change orthoReflect (ag2Alpha ω 0) (orthoReflect (ag2Beta ω 0) z) = -z
      rw [orthoReflect_apply_eq, orthoReflect_apply_eq, bilinPair_sub_right, bilinPair_smul_right,
        bilinPair_ag2Alpha_ag2Beta_same, mul_zero, sub_zero, bilinPair_ag2Alpha_self,
        bilinPair_ag2Beta_self, bilinPair_def, bilinPair_def, Fin.sum_univ_two, Fin.sum_univ_two]
      ext i; fin_cases i <;> simp <;> field_simp [hω, sqrt3C_ne_zero] <;> ring_nf; simp; ring
    rw [negLinearEquiv_apply]; exact congrFun hs.symm k
  rw [heq]; exact mul_mem (orthoReflectEquiv_mem_weylGroup (by simp))
    (orthoReflectEquiv_mem_weylGroup (by simp))

private lemma a0Coeff_neg_of_eq {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ} {κ : ℂ}
    {L : List ((Fin 2 → ℂ) × ℚ × ℚ)}
    (h : a0Coeff ω τ = algebraMap ℂ (RatFuncn 2) κ * ratListProd L) :
    a0Coeff ω (-τ) = algebraMap ℂ (RatFuncn 2) κ *
      ratListProd (L.map fun x ↦ (x.1, -x.2.1, -x.2.2)) := by
  have h1 := congrArg (ratMapLinearEquiv (negLinearEquiv 2)) h
  have hneg :=
    ratMapLinearEquiv_a0Coeff_of_subset hω (by simp) (negLinearEquiv_mem_ag2WeylGroup hω) τ
  rw [negLinearEquiv_apply] at hneg
  rwa [hneg, map_mul, AlgEquiv.commutes, ratMapLinearEquiv_negLinearEquiv_ratListProd] at h1

private lemma a0Coeff_sβ_of_eq {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) {τ : Fin 2 → ℂ} {κ : ℂ}
    {L : List ((Fin 2 → ℂ) × ℚ × ℚ)}
    (h : a0Coeff ω τ = algebraMap ℂ (RatFuncn 2) κ * ratListProd L) :
    a0Coeff ω (sβ ω hω i τ) = algebraMap ℂ (RatFuncn 2) κ *
      ratListProd (L.map fun x ↦ (sβ ω hω i x.1, x.2)) := by
  have h1 := congrArg (ratMapLinearEquiv (sβ ω hω i)) h
  rwa [ratMapLinearEquiv_a0Coeff_of_subset hω (a2PlaneConfig_roots_subset_ag2Roots ω hω)
    (sβ_mem hω i), map_mul, AlgEquiv.commutes, ratMapLinearEquiv_ratListProd
      (bilinPair_orthoReflect (bilinPair_ag2Beta_self_ne_zero hω i))] at h1

private lemma a0Coeff_ag2Beta_zero_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (ag2Beta ω 0) = algebraMap ℂ (RatFuncn 2) 3 *
      ratListProd [(ag2Beta ω 0, 0, 1), (ag2Beta ω 1, 1 / 2, 1), (ag2Beta ω 2, -1 / 2, -1)] := by
  have hb0 : ag2Beta ω 0 ∈ g2ShortRoots ω := mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩
  classical
  have hflt2 : (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair (ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = (1 / 2 : ℂ)) =
      {ag2Beta ω 1, -ag2Beta ω 2} := by
    rw [← filter_g2ShortRoots_two_smul_ag2Beta_zero hω]; ext γ; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rw [bilinPair_smul_left]; exact ⟨fun h ↦ by linear_combination 2 * h, fun h ↦ by
      linear_combination h / 2⟩
  have hne : ag2Beta ω 1 ≠ -ag2Beta ω 2 := fun h ↦ by
    have h1 := congrFun h 1; simp only [ag2Beta_one_one, Pi.neg_apply, ag2Beta_two_one] at h1
    exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination h1)
  rw [a0Coeff_of_mem_g2ShortRoots hb0, filter_g2ShortRoots_coroot_one_self hω hb0, hflt2,
    Finset.prod_singleton, Finset.prod_pair hne]
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_neg_left, bilinPair_neg_right, ratLinFactor_neg_root_n]
  rw [mul_assoc (algebraMap ℂ (RatFuncn 2) 3), mul_comm _ (ratLinFactor (ag2Beta ω 0) _ _)]
  congr 1; · congr 1 <;> norm_num

private lemma a0Coeff_ag2Alpha_zero_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (ag2Alpha ω 0) =
      ratListProd [(ag2Beta ω 1, -1 / 2, 1), (ag2Beta ω 2, -1 / 2, 1)] := by
  have ha0 : ag2Alpha ω 0 ∈ g2LongRoots ω := mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩
  classical
  have hflt : (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair (ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = (3 / 2 : ℂ)) =
      {ag2Beta ω 1, ag2Beta ω 2} := by
    rw [← filter_g2ShortRoots_two_smul_ag2Alpha_zero hω]; ext γ; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rw [bilinPair_smul_left]; exact ⟨fun h ↦ by linear_combination 2 * h, fun h ↦ by
      linear_combination h / 2⟩
  rw [a0Coeff_of_mem_g2LongRoots hω ha0, hflt,
    Finset.prod_pair ((ag2Beta_injective hω).ne (by decide))]
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num

private lemma a0Coeff_neg_ag2Alpha_zero_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (-ag2Alpha ω 0) =
      ratListProd [(ag2Beta ω 1, 1 / 2, -1), (ag2Beta ω 2, 1 / 2, -1)] := by
  have h := a0Coeff_neg_of_eq hω (by rw [map_one, one_mul]; exact a0Coeff_ag2Alpha_zero_eq hω)
  rw [map_one, one_mul] at h; rw [h]; apply congrArg ratListProd; simp; norm_num

private lemma a0Coeff_ag2Beta_one_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (ag2Beta ω 1) = algebraMap ℂ (RatFuncn 2) 3 *
      ratListProd [(ag2Beta ω 1, 0, 1), (ag2Beta ω 0, 1 / 2, 1), (ag2Beta ω 2, 1 / 2, 1)] := by
  have h := a0Coeff_sβ_of_eq hω 2 (a0Coeff_ag2Beta_zero_eq hω)
  rw [sβ_two_zero hω] at h; rw [h]; congr 1
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    sβ_two_zero hω, sβ_two_one hω, show sβ ω hω 2 (ag2Beta ω 2) = -ag2Beta ω 2 from
      orthoReflect_self (bilinPair_ag2Beta_self_ne_zero hω 2), ratLinFactor_neg_rat_n]
  norm_num

private lemma a0Coeff_ag2Alpha_one_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (ag2Alpha ω 1) =
      ratListProd [(ag2Beta ω 0, 1 / 2, -1), (ag2Beta ω 2, -1 / 2, 1)] := by
  have h := a0Coeff_sβ_of_eq hω 2 (by rw [map_one, one_mul]; exact a0Coeff_neg_ag2Alpha_zero_eq hω)
  rw [map_one, one_mul, map_neg, sβ_two_alpha_zero hω, neg_neg] at h; rw [h]
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    sβ_two_one hω, show sβ ω hω 2 (ag2Beta ω 2) = -ag2Beta ω 2 from
      orthoReflect_self (bilinPair_ag2Beta_self_ne_zero hω 2), ratLinFactor_neg_rat_n]
  norm_num

private lemma a0Coeff_neg_ag2Beta_one_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (-ag2Beta ω 1) = algebraMap ℂ (RatFuncn 2) 3 *
      ratListProd [(ag2Beta ω 1, 0, -1), (ag2Beta ω 0, -1 / 2, -1),
        (ag2Beta ω 2, -1 / 2, -1)] := by
  have h := a0Coeff_neg_of_eq hω (a0Coeff_ag2Beta_one_eq hω)
  rw [h]; congr 1; apply congrArg ratListProd; simp; norm_num

private lemma a0Coeff_neg_ag2Alpha_two_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (-ag2Alpha ω 2) =
      ratListProd [(ag2Beta ω 1, 1 / 2, -1), (ag2Beta ω 0, 1 / 2, -1)] := by
  have h := a0Coeff_sβ_of_eq hω 1 (by rw [map_one, one_mul]; exact a0Coeff_ag2Alpha_zero_eq hω)
  rw [map_one, one_mul, sβ_one_alpha_zero hω] at h; rw [h]
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    show sβ ω hω 1 (ag2Beta ω 1) = -ag2Beta ω 1 from
      orthoReflect_self (bilinPair_ag2Beta_self_ne_zero hω 1),
    sβ_one_two hω, ratLinFactor_neg_rat_n]
  norm_num

private lemma a0Coeff_ag2Alpha_two_eq {ω : ℂ} (hω : ω ≠ 0) :
    a0Coeff ω (ag2Alpha ω 2) =
      ratListProd [(ag2Beta ω 1, -1 / 2, 1), (ag2Beta ω 0, -1 / 2, 1)] := by
  have h := a0Coeff_neg_of_eq hω (by rw [map_one, one_mul]; exact a0Coeff_neg_ag2Alpha_two_eq hω)
  rw [neg_neg, map_one, one_mul] at h; rw [h]; apply congrArg ratListProd; simp; norm_num

private lemma betaList_red {ω : ℂ} (hω : ω ≠ 0) (L : List (Fin 3 × ℚ × ℚ)) :
    ∀ x ∈ L.map (fun y ↦ (ag2Beta ω y.1, y.2)),
      x.1 ∈ (a2PlaneConfig ω hω).reducedPosRoots := fun x hx ↦ by
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rw [a2PlaneConfig_reducedPosRoots]; exact mem_g2ShortPosRoots.mpr ⟨y.1, rfl⟩

private lemma betaList_ne {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) (c : ℚ)
    (L : List (Fin 3 × ℚ × ℚ)) (h : ∀ y ∈ L, y.1 = i → y.2.1 ≠ c) :
    ∀ x ∈ L.map (fun y ↦ (ag2Beta ω y.1, y.2)), x.1 = ag2Beta ω i → x.2.1 ≠ c := by
  intro x hx h1; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy (ag2Beta_injective hω h1)

private lemma partnerShift_ne_zero_a2Plane {ω : ℂ} (hω : ω ≠ 0) {α τ : Fin 2 → ℂ} {c : ℂ}
    (hτ : τ ∈ g2Roots ω)
    (hmem : (α, c) ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts τ) :
    partnerShift α τ c ≠ 0 := by
  intro h0
  have hα := (mem_singularitySet.mp hmem).1
  rw [a2PlaneConfig_reducedPosRoots] at hα; obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hα
  have hα_ni := bilinPair_ag2Beta_self_ne_zero hω i
  have hτ_eq : τ = (-(2 * c)) • ag2Beta ω i := by
    have h1 := congrArg (orthoReflect (ag2Beta ω i)) h0
    rw [partnerShift_def, orthoReflect_sub, orthoReflect_orthoReflect hα_ni, orthoReflect_smul,
      orthoReflect_self hα_ni, orthoReflect_def, bilinPair_zero_left, zero_smul, sub_zero,
      sub_eq_zero] at h1
    simpa [neg_smul] using h1
  have hc_eq : c = 1 ∨ c = -1 := by
    obtain ⟨s, hs, hc⟩ := (mem_singularitySet.mp hmem).2.2
    rw [a2PlaneConfig_axiomShifts, Finset.mem_singleton] at hs; subst hs
    rw [hτ_eq, bilinPair_coroot_two_smul, bilinPair_smul_left, mul_div_cancel_right₀ _ hα_ni] at hc
    rcases hc with hc | hc <;> [right; left] <;> linear_combination -hc
  have hτ2 : bilinPair τ τ = 4 * ω ^ 2 := by
    rw [hτ_eq, bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self]
    rcases hc_eq with rfl | rfl <;> ring
  rcases mem_g2Roots.mp hτ with hL | hS
  · exact pow_ne_zero 2 hω
      (by linear_combination hτ2.symm.trans (bilinPair_self_of_mem_g2LongRoots hL))
  · exact pow_ne_zero 2 hω
      (by linear_combination (hτ2.symm.trans (bilinPair_self_of_mem_g2ShortRoots hS)) / 3)

private lemma singularitySet_a2Plane_c_eq {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ g2Roots ω) (i : Fin 3) {k₁ q c : ℂ} (hτ2 : bilinPair τ τ = k₁ * ω ^ 2)
    (hpair : bilinPair τ (ag2Beta ω i) = q * ω ^ 2)
    (hp : (ag2Beta ω i, c) ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts τ) :
    (c = -q + 1 ∧ (k₁ + 4 * c = 1 ∨ k₁ + 4 * c = 3)) ∨
      (c = -q - 1 ∧ (k₁ - 4 * c = 1 ∨ k₁ - 4 * c = 3)) := by
  have hsq := pow_ne_zero 2 hω
  have hlamG :=
    ((mem_singularitySet.mp hp).2.1).resolve_left (partnerShift_ne_zero_a2Plane hω hτ hp)
  have hk₂ : bilinPair (partnerShift (ag2Beta ω i) τ c) (partnerShift (ag2Beta ω i) τ c) =
      1 * ω ^ 2 ∨
    bilinPair (partnerShift (ag2Beta ω i) τ c) (partnerShift (ag2Beta ω i) τ c) = 3 * ω ^ 2 := by
    rcases mem_g2Roots.mp hlamG with hL | hS
    · exact Or.inr (bilinPair_self_of_mem_g2LongRoots hL)
    · exact Or.inl (by rw [bilinPair_self_of_mem_g2ShortRoots hS, one_mul])
  rw [bilinPair_partnerShift_self (bilinPair_ag2Beta_self_ne_zero hω i),
    hτ2, hpair, bilinPair_ag2Beta_self] at hk₂
  have hval : k₁ + 4 * c * q + 4 * c ^ 2 = 1 ∨ k₁ + 4 * c * q + 4 * c ^ 2 = 3 := by
    rcases hk₂ with h | h <;> [left; right] <;>
      exact mul_right_cancel₀ hsq (by linear_combination h)
  obtain ⟨_, _, s, hs, hc⟩ := mem_singularitySet.mp hp
  rw [a2PlaneConfig_axiomShifts, Finset.mem_singleton] at hs; subst hs
  rw [bilinPair_coroot_two_smul, hpair, bilinPair_ag2Beta_self, mul_div_cancel_right₀ _ hsq] at hc
  rcases hc with hc | hc
  · left; have hc' : c = -q + 1 := by linear_combination hc
    refine ⟨hc', ?_⟩; rcases hval with h | h <;> [left; right] <;> · rw [← h, hc']; ring
  · right; have hc' : c = -q - 1 := by linear_combination hc
    refine ⟨hc', ?_⟩; rcases hval with h | h <;> [left; right] <;> · rw [← h, hc']; ring

private lemma mem_singularitySet_a2Plane_mk {ω : ℂ} (hω : ω ≠ 0) {i : Fin 3} {τ : Fin 2 → ℂ}
    {c : ℂ} (hlam : partnerShift (ag2Beta ω i) τ c ∈ g2Roots ω)
    (hc : c + bilinPair τ (ag2Beta ω i) / ω ^ 2 = 1 ∨
      c + bilinPair τ (ag2Beta ω i) / ω ^ 2 = -1) :
    (ag2Beta ω i, c) ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts τ := by
  rw [mem_singularitySet, inSingularitySet_iff, a2PlaneConfig_reducedPosRoots,
    a2PlaneConfig_axiomShifts, bilinPair_coroot_two_smul, bilinPair_ag2Beta_self]
  exact ⟨mem_g2ShortPosRoots.mpr ⟨i, rfl⟩, Or.inr hlam,
    ⟨1, Finset.mem_singleton_self 1, by simpa using hc⟩⟩

private lemma mem_singularitySet_a2Plane_neg_iff {ω : ℂ} (hω : ω ≠ 0) (τ : Fin 2 → ℂ)
    (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
        (a2PlaneConfig ω hω).axiomShifts (-τ) ↔
      (p.1, -p.2) ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
        (a2PlaneConfig ω hω).axiomShifts τ := by
  have hneg_mem : ∀ {v : Fin 2 → ℂ}, -v ∈ g2Roots ω ↔ v ∈ g2Roots ω := fun {v} ↦ by
    simpa [negLinearEquiv_apply] using
      (weylGroup_mem_g2Roots_iff_of_subset hω (by simp) (negLinearEquiv_mem_ag2WeylGroup hω))
  rcases p with ⟨α, c⟩
  simp only [mem_singularitySet, inSingularitySet_iff, partnerShift_def, orthoReflect_neg,
    bilinPair_neg_left]
  have hvec : -orthoReflect α τ - (2 * c) • α = -(orthoReflect α τ - (2 * (-c)) • α) := by
    rw [mul_neg, neg_smul, sub_neg_eq_add]; abel
  rw [hvec, neg_eq_zero, hneg_mem,
    show c + -bilinPair τ (coroot ((2 : ℂ) • α)) = -(-c + bilinPair τ (coroot ((2 : ℂ) • α))) by
      ring, memSignedShifts_neg_iff]

private lemma mem_singularitySet_a2Plane_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0)
    (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts (ag2Beta ω 0) ↔
      p = (ag2Beta ω 0, 0) ∨ p = (ag2Beta ω 1, 1 / 2) ∨ p = (ag2Beta ω 2, -1 / 2) := by
  have hsq := pow_ne_zero 2 hω
  have hb0 : ag2Beta ω 0 ∈ g2Roots ω :=
    mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩))
  constructor
  · intro hp; rcases p with ⟨α, c⟩
    have hα := (mem_singularitySet.mp hp).1
    rw [a2PlaneConfig_reducedPosRoots] at hα; obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hα
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hp ⊢
    · rcases singularitySet_a2Plane_c_eq hω hb0 0 (k₁ := 1) (q := 1) (by simp)
        (by simp) hp with ⟨hc, _⟩ | ⟨hc, h⟩
      · left; exact Prod.ext rfl (by linear_combination hc)
      · rw [hc] at h; norm_num at h
    · rcases singularitySet_a2Plane_c_eq hω hb0 1 (k₁ := 1) (q := 1 / 2) (by simp)
        (bilinPair_ag2Beta_zero_one ω) hp with ⟨hc, _⟩ | ⟨hc, h⟩
      · right; left; exact Prod.ext rfl (by linear_combination hc)
      · rw [hc] at h; norm_num at h
    · rcases singularitySet_a2Plane_c_eq hω hb0 2 (k₁ := 1) (q := -1 / 2) (by simp)
        (by rw [bilinPair_ag2Beta_zero_two]; ring) hp with ⟨hc, h⟩ | ⟨hc, _⟩
      · rw [hc] at h; norm_num at h
      · right; right; exact Prod.ext rfl (by linear_combination hc)
  · rintro (rfl | rfl | rfl)
    · exact mem_singularitySet_a2Plane_mk hω (by
        rw [partnerShift_zero_right, orthoReflect_ag2Beta_zero_self hω]
        exact mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inr rfl⟩)))
        (Or.inl (by simp [div_self hsq]))
    · exact mem_singularitySet_a2Plane_mk hω (by
        have hp : partnerShift (ag2Beta ω 1) (ag2Beta ω 0) (1 / 2) = -ag2Alpha ω 0 := by
          rw [partnerShift_def, orthoReflect_ag2Beta_eq hω 1 (1 / 2) (bilinPair_ag2Beta_zero_one ω)
            rfl]; ext k; fin_cases k <;> simp <;> ring
        rw [hp]; exact mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inr rfl⟩)))
        (Or.inl (by rw [bilinPair_ag2Beta_zero_one]; field_simp [hsq]; norm_num))
    · exact mem_singularitySet_a2Plane_mk hω (by
        have hp : partnerShift (ag2Beta ω 2) (ag2Beta ω 0) (-1 / 2) = ag2Alpha ω 0 := by
          rw [partnerShift_def, orthoReflect_ag2Beta_eq hω 2 (-1 / 2)
            (by rw [bilinPair_ag2Beta_zero_two]; ring) rfl]
          ext k; fin_cases k <;> simp <;> ring
        rw [hp]; exact mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩)))
        (Or.inr (by rw [bilinPair_ag2Beta_zero_two]; field_simp [hsq]; ring))

private lemma mem_singularitySet_a2Plane_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0)
    (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts (ag2Alpha ω 0) ↔
      p = (ag2Beta ω 1, -1 / 2) ∨ p = (ag2Beta ω 2, -1 / 2) := by
  have hsq := pow_ne_zero 2 hω
  have ha0 : ag2Alpha ω 0 ∈ g2Roots ω :=
    mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩))
  constructor
  · intro hp; rcases p with ⟨α, c⟩
    have hα := (mem_singularitySet.mp hp).1
    rw [a2PlaneConfig_reducedPosRoots] at hα; obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hα
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hp ⊢
    · rcases singularitySet_a2Plane_c_eq hω ha0 0 (k₁ := 3) (q := 0)
        (by simp [bilinPair_ag2Alpha_self]) (by simp) hp with ⟨hc, h⟩ | ⟨hc, h⟩ <;>
        · rw [hc] at h; norm_num at h
    · rcases singularitySet_a2Plane_c_eq hω ha0 1 (k₁ := 3) (q := 3 / 2)
        (by simp [bilinPair_ag2Alpha_self]) (bilinPair_ag2Alpha_zero_ag2Beta_one ω) hp with
        ⟨hc, _⟩ | ⟨hc, h⟩
      · left; exact Prod.ext rfl (by linear_combination hc)
      · rw [hc] at h; norm_num at h
    · rcases singularitySet_a2Plane_c_eq hω ha0 2 (k₁ := 3) (q := 3 / 2)
        (by simp [bilinPair_ag2Alpha_self]) (bilinPair_ag2Alpha_zero_ag2Beta_two ω) hp with
        ⟨hc, _⟩ | ⟨hc, h⟩
      · right; exact Prod.ext rfl (by linear_combination hc)
      · rw [hc] at h; norm_num at h
  · rintro (rfl | rfl)
    · exact mem_singularitySet_a2Plane_mk hω (by
        have hp : partnerShift (ag2Beta ω 1) (ag2Alpha ω 0) (-1 / 2) = -ag2Beta ω 0 := by
          rw [partnerShift_def, show orthoReflect (ag2Beta ω 1) (ag2Alpha ω 0) = -ag2Alpha ω 2 from
            sβ_one_alpha_zero hω]; ext k; fin_cases k <;> simp <;> ring
        rw [hp]; exact mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inr rfl⟩)))
        (Or.inl (by rw [bilinPair_ag2Alpha_zero_ag2Beta_one]; field_simp [hsq]; ring))
    · exact mem_singularitySet_a2Plane_mk hω (by
        have hp : partnerShift (ag2Beta ω 2) (ag2Alpha ω 0) (-1 / 2) = ag2Beta ω 0 := by
          rw [partnerShift_def, show orthoReflect (ag2Beta ω 2) (ag2Alpha ω 0) = -ag2Alpha ω 1 from
            sβ_two_alpha_zero hω]; ext k; fin_cases k <;> simp <;> ring
        rw [hp]; exact mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩)))
        (Or.inl (by rw [bilinPair_ag2Alpha_zero_ag2Beta_two]; field_simp [hsq]; ring))

/-- Condition $(D_2)$ (`SatisfiesSingularityCond`) for `a0Coeff ω` under `a2PlaneConfig ω hω`. -/
theorem satisfiesSingularityCond_a0Coeff {ω : ℂ} (hω : ω ≠ 0) :
    SatisfiesSingularityCond (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω) := by
  have mkSing : ∀ {τ : Fin 2 → ℂ} {κ : ℂ} (hκ : κ ≠ 0) (L : List (Fin 3 × ℚ × ℚ)),
      a0Coeff ω τ = algebraMap ℂ (RatFuncn 2) κ *
        ratListProd (L.map fun y ↦ (ag2Beta ω y.1, y.2)) →
      (L.map fun y ↦ (y.1, y.2.1)).Nodup →
      (∀ p, p ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
        (a2PlaneConfig ω hω).axiomShifts τ ↔
          p ∈ (L.map fun y ↦ (ag2Beta ω y.1, y.2)).map fun x ↦ (x.1, (x.2.1 : ℂ))) →
      (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 ≠ y.2.2) →
      SatisfiesSingularityCondAtN (a2PlaneConfig ω hω) (g2Roots ω)
        (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω) τ := fun {τ κ} hκ L ha hnd hset hdisj ↦ by
    have hnd' : ((L.map fun y ↦ (ag2Beta ω y.1, y.2)).map fun x ↦ (x.1, (x.2.1 : ℂ))).Nodup := by
      have hmap : (L.map fun y ↦ (ag2Beta ω y.1, y.2)).map (fun x ↦ (x.1, (x.2.1 : ℂ))) =
          (L.map fun y ↦ (y.1, y.2.1)).map fun p ↦ (ag2Beta ω p.1, (p.2 : ℂ)) := by
        simp [Function.comp_def]
      rw [hmap]; exact hnd.map fun a b h ↦
        Prod.ext (ag2Beta_injective hω (Prod.mk.inj h).1) (Rat.cast_injective (Prod.mk.inj h).2)
    exact satisfiesSingularityCondAtN_of_ratFactorList hκ (L.map fun y ↦ (ag2Beta ω y.1, y.2)) ha
      (betaList_red hω L) hnd' hset fun x hx y hy hxy ↦ by
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx; obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
        exact hdisj x' hx' y' hy' (ag2Beta_injective hω hxy)
  have hβ₀ := mkSing (by norm_num : (3 : ℂ) ≠ 0) [(0, 0, 1), (1, 1 / 2, 1), (2, -1 / 2, -1)]
    (a0Coeff_ag2Beta_zero_eq hω) (by simp)
    (fun p ↦ by rw [mem_singularitySet_a2Plane_ag2Beta_zero hω p]; simp) (by simp; norm_num)
  have hα₀ := mkSing one_ne_zero [(1, -1 / 2, 1), (2, -1 / 2, 1)]
    (by rw [map_one, one_mul]; exact a0Coeff_ag2Alpha_zero_eq hω) (by simp)
    (fun p ↦ by rw [mem_singularitySet_a2Plane_ag2Alpha_zero hω p]; simp) (by simp; norm_num)
  have hnα₀ := mkSing one_ne_zero [(1, 1 / 2, -1), (2, 1 / 2, -1)]
    (by rw [map_one, one_mul]; exact a0Coeff_neg_ag2Alpha_zero_eq hω) (by simp)
    (fun p ↦ by
      rw [mem_singularitySet_a2Plane_neg_iff hω, mem_singularitySet_a2Plane_ag2Alpha_zero hω]
      simp [Prod.ext_iff, neg_eq_iff_eq_neg]; norm_num) (by simp; norm_num)
  have hall : ∀ τ ∈ g2Roots ω, SatisfiesSingularityCondAtN (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω) τ := fun τ hτ ↦ by
    have hW := isWeylInvariantConfig_a2PlaneConfig hω
    have hS := isWeylInvariantShifts_g2Roots hω (a2PlaneConfig_roots_subset_ag2Roots ω hω)
    have hA : ∀ w ∈ weylGroup (a2PlaneConfig ω hω), ∀ β ∈ (a2PlaneConfig ω hω).reducedPosRoots,
        (a2PlaneConfig ω hω).axiomShifts (absRoot (a2PlaneConfig ω hω) (w β)) =
          (a2PlaneConfig ω hω).axiomShifts β := fun _ hw _ hβ ↦
      a2PlaneConfig_axiomShifts_absRoot hω hw hβ
    have hD₃ := satisfiesSymmetryCond_a0Coeff hω
    rcases mem_g2Roots.mp hτ with hL | hS'
    · obtain ⟨w, hw, hwα | hwα⟩ := exists_weylGroup_a2PlaneConfig_ag2Alpha_or_neg hω hL
      · rw [← hwα]; exact satisfiesSingularityCondAtN_weylGroup hW hS hA hD₃ hw
          (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩))) hα₀
      · rw [← hwα]; exact satisfiesSingularityCondAtN_weylGroup hW hS hA hD₃ hw
          (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inr rfl⟩))) hnα₀
    · obtain ⟨w, hw, hwβ⟩ := exists_weylGroup_a2PlaneConfig_ag2Beta_zero hω hS'
      rw [← hwβ]; exact satisfiesSingularityCondAtN_weylGroup hW hS hA hD₃ hw
        (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩))) hβ₀
  exact ⟨fun τ hτ ↦ ((satisfiesSingularityCondAtN_iff _ _ _ _ _).mp (hall τ hτ)).1,
    fun τ hτ ↦ ((satisfiesSingularityCondAtN_iff _ _ _ _ _).mp (hall τ hτ)).2⟩

private lemma hyperplaneResidue_a0Coeff_ag2Beta_one_add_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0) :
    hyperplaneResidue (ag2Beta ω 0) ((1 / 2 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (a0Coeff ω (ag2Beta ω 1) + a0Coeff ω (ag2Alpha ω 1)) = 0 := by
  have hb0 : ag2Beta ω 0 ∈ (a2PlaneConfig ω hω).reducedPosRoots := by
    rw [a2PlaneConfig_reducedPosRoots]; exact mem_g2ShortPosRoots.mpr ⟨0, rfl⟩
  have h1 : a0Coeff ω (ag2Beta ω 1) = algebraMap ℂ (RatFuncn 2) 3 *
      ratListProd ((ag2Beta ω 0, 1 / 2, 1) ::
        ([(1, 0, 1), (2, 1 / 2, 1)].map fun y ↦ (ag2Beta ω y.1, y.2))) := by
    rw [a0Coeff_ag2Beta_one_eq hω]; congr 1
    simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hres := hyperplaneResidue_add_of_ratLists_n hb0 (κ₁ := 3) (κ₂ := 1)
    (g := a0Coeff ω (ag2Alpha ω 1)) (b₁ := 1) (b₂ := -1)
    ([(1, 0, 1), (2, 1 / 2, 1)].map fun y ↦ (ag2Beta ω y.1, y.2))
    ([(2, -1 / 2, 1)].map fun y ↦ (ag2Beta ω y.1, y.2))
    h1 (by rw [map_one, one_mul]; exact a0Coeff_ag2Alpha_one_eq hω)
    (betaList_red hω _) (betaList_red hω _)
    (betaList_ne hω 0 (1 / 2) _ (by simp)) (betaList_ne hω 0 (1 / 2) _ (by simp)) fun z hz ↦ by
      have hdiff : bilinPair (ag2Beta ω 1) z =
          bilinPair (ag2Beta ω 2) z + bilinPair (ag2Beta ω 0) z := by
        rw [← bilinPair_add_left, add_comm, ag2Beta_zero_add_two]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bilinPair_ag2Beta_self] at hz ⊢
      rw [hz, hdiff, hz]; push_cast; ring
  rwa [show ((1 / 2 : ℚ) : ℂ) = 1 / 2 by norm_num] at hres

private lemma a2Plane_sα₀_hyperplaneResidue_zero {ω : ℂ} (hω : ω ≠ 0) :
    hyperplaneResidue (ag2Beta ω 0) ((1 / 2 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (a0Coeff ω (-ag2Beta ω 2) + a0Coeff ω (-ag2Alpha ω 2)) = 0 := by
  let sα₀ := orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0)
  have hD₃ : SatisfiesSymmetryCond (ag2Config ω hω 1 le_rfl) (g2Roots ω) (a0Coeff ω) :=
    fun _ hw' τ' _ ↦ ratMapLinearEquiv_a0Coeff_of_subset hω (by simp) hw' τ'
  have hw' : sα₀ ∈ weylGroup (ag2Config ω hω 1 le_rfl) :=
    orthoReflectEquiv_mem_weylGroup (cfg := ag2Config ω hω 1 le_rfl) (α := ag2Alpha ω 0) (by simp)
  have hfix : sα₀ (ag2Beta ω 0) = ag2Beta ω 0 := orthoReflect_ag2Alpha_zero_ag2Beta_zero ω
  have hres := hyperplaneResidue_add_weylGroup_eq_zero hD₃ hw' (ag2Beta ω 0) (1 / 2)
    (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)))
    (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩)))
    (hyperplaneResidue_a0Coeff_ag2Beta_one_add_ag2Alpha_one hω)
  have hpos : sα₀ (ag2Beta ω 0) ∈ (ag2Config ω hω 1 le_rfl).posRoots := by
    rw [hfix]; exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
      (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))))
  rwa [absRoot_of_mem_posRoots hpos, rootSign_of_mem_posRoots hpos, one_mul, hfix,
    show sα₀ (ag2Beta ω 1) = -ag2Beta ω 2 from orthoReflect_ag2Alpha_zero_ag2Beta_one hω,
    show sα₀ (ag2Alpha ω 1) = -ag2Alpha ω 2 from orthoReflect_ag2Alpha_zero_ag2Alpha_one hω] at hres

private lemma g2Roots_pairing_beta0 {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∈ g2Roots ω) :
    ∃ (k₁ : ℝ) (q : ℚ), bilinPair τ τ = (k₁ : ℂ) * ω ^ 2 ∧ (k₁ = 1 ∨ k₁ = 3) ∧
      bilinPair τ (ag2Beta ω 0) = (q : ℂ) * ω ^ 2 ∧
      (k₁ = 1 → q = 1 / 2 → τ = ag2Beta ω 1 ∨ τ = -ag2Beta ω 2) ∧
      (k₁ = 3 → q = -3 / 2 → τ = ag2Alpha ω 1 ∨ τ = -ag2Alpha ω 2) := by
  rcases mem_g2Roots.mp hτ with hL | hS
  · rcases mem_g2LongRoots.mp hL with ⟨j, rfl | rfl⟩ <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨3, 0, by simp [bilinPair_ag2Alpha_self], Or.inr rfl, by simp,
        by intro hk; norm_num at hk, by intro _ hq; norm_num at hq⟩
    · exact ⟨3, -3 / 2, by simp [bilinPair_ag2Alpha_self], Or.inr rfl,
        by rw [bilinPair_ag2Alpha_one_ag2Beta_zero]; push_cast; ring,
        by intro hk; norm_num at hk, fun _ _ ↦ Or.inl rfl⟩
    · exact ⟨3, 3 / 2, by simp [bilinPair_ag2Alpha_self], Or.inr rfl,
        by rw [bilinPair_ag2Alpha_two_ag2Beta_zero]; push_cast; ring,
        by intro hk; norm_num at hk, by intro _ hq; norm_num at hq⟩
    · exact ⟨3, 0, by simp [bilinPair_ag2Alpha_self], Or.inr rfl, by simp,
        by intro hk; norm_num at hk, by intro _ hq; norm_num at hq⟩
    · exact ⟨3, 3 / 2, by simp [bilinPair_ag2Alpha_self], Or.inr rfl,
        by rw [bilinPair_neg_left, bilinPair_ag2Alpha_one_ag2Beta_zero]; push_cast; ring,
        by intro hk; norm_num at hk, by intro _ hq; norm_num at hq⟩
    · exact ⟨3, -3 / 2, by simp [bilinPair_ag2Alpha_self], Or.inr rfl,
        by rw [bilinPair_neg_left, bilinPair_ag2Alpha_two_ag2Beta_zero]; push_cast; ring,
        by intro hk; norm_num at hk, fun _ _ ↦ Or.inr rfl⟩
  · rcases mem_g2ShortRoots.mp hS with ⟨j, rfl | rfl⟩ <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨1, 1, by simp [bilinPair_ag2Beta_self], Or.inl rfl, by simp [bilinPair_ag2Beta_self],
        by intro _ hq; norm_num at hq, by intro hk; norm_num at hk⟩
    · exact ⟨1, 1 / 2, by simp [bilinPair_ag2Beta_self], Or.inl rfl,
        by rw [bilinPair_comm, bilinPair_ag2Beta_zero_one]; push_cast; ring,
        fun _ _ ↦ Or.inl rfl, by intro hk; norm_num at hk⟩
    · exact ⟨1, -1 / 2, by simp [bilinPair_ag2Beta_self], Or.inl rfl,
        by rw [bilinPair_comm, bilinPair_ag2Beta_zero_two]; push_cast; ring,
        by intro _ hq; norm_num at hq, by intro hk; norm_num at hk⟩
    · exact ⟨1, -1, by simp [bilinPair_ag2Beta_self], Or.inl rfl, by simp [bilinPair_ag2Beta_self],
        by intro _ hq; norm_num at hq, by intro hk; norm_num at hk⟩
    · exact ⟨1, -1 / 2, by simp [bilinPair_ag2Beta_self], Or.inl rfl,
        by rw [bilinPair_neg_left, bilinPair_comm, bilinPair_ag2Beta_zero_one]; push_cast; ring,
        by intro _ hq; norm_num at hq, by intro hk; norm_num at hk⟩
    · exact ⟨1, 1 / 2, by simp [bilinPair_ag2Beta_self], Or.inl rfl,
        by rw [bilinPair_neg_left, bilinPair_comm, bilinPair_ag2Beta_zero_two]; push_cast; ring,
        fun _ _ ↦ Or.inr rfl, by intro hk; norm_num at hk⟩

private lemma a2Plane_residue_pos {ω : ℂ} (hω : ω ≠ 0) {r : ℝ} (hr : 0 < r) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ g2Roots ω)
    (hm : (ag2Beta ω 0, (r : ℂ)) ∈ singularitySet (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts τ)
    (hlam_ne : partnerShift (ag2Beta ω 0) τ (r : ℂ) ≠ 0) :
    hyperplaneResidue (ag2Beta ω 0) ((r : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (a0Coeff ω τ + a0Coeff ω (partnerShift (ag2Beta ω 0) τ (r : ℂ))) = 0 := by
  have hsq := pow_ne_zero 2 hω
  obtain ⟨k₁, q, hτ2, hk1, hpair, hshort, hlong⟩ := g2Roots_pairing_beta0 hτ
  have hlamG := ((mem_singularitySet.mp hm).2.1).resolve_left hlam_ne
  obtain ⟨k₂, hk2, hlam2⟩ : ∃ k₂ : ℝ, (k₂ = 1 ∨ k₂ = 3) ∧
      bilinPair (partnerShift (ag2Beta ω 0) τ r) (partnerShift (ag2Beta ω 0) τ r) =
        (k₂ : ℂ) * ω ^ 2 := by
    rcases mem_g2Roots.mp hlamG with hL | hS
    · exact ⟨3, Or.inr rfl, by rw [bilinPair_self_of_mem_g2LongRoots hL]; norm_num⟩
    · exact ⟨1, Or.inl rfl, by rw [bilinPair_self_of_mem_g2ShortRoots hS]; norm_num⟩
  rw [bilinPair_partnerShift_self (bilinPair_ag2Beta_self_ne_zero hω 0), hτ2, hpair,
    bilinPair_ag2Beta_self] at hlam2
  have hquad : k₁ + 4 * r * (q : ℝ) + 4 * r ^ 2 = k₂ := Complex.ofReal_inj.mp <| by
    push_cast; exact mul_right_cancel₀ hsq (by linear_combination hlam2)
  obtain ⟨_, _, s, hs, hc⟩ := mem_singularitySet.mp hm
  rw [a2PlaneConfig_axiomShifts, Finset.mem_singleton] at hs; subst hs; dsimp only at hc
  rw [bilinPair_coroot_two_smul, hpair, bilinPair_ag2Beta_self, mul_div_cancel_right₀ _ hsq] at hc
  have hcR : r + (q : ℝ) = 1 ∨ r + (q : ℝ) = -1 := by
    rcases hc with hc | hc <;> [left; right] <;>
      exact Complex.ofReal_inj.mp (by push_cast; simpa using hc)
  have hforce : r = 1 / 2 ∧ ((k₁ = 1 ∧ q = 1 / 2) ∨ (k₁ = 3 ∧ q = -3 / 2)) := by
    rcases hcR with h1 | h1
    · have h4 : k₁ + 4 * r = k₂ := by linear_combination hquad - 4 * r * h1
      rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;> try linarith
      exact ⟨by linarith, Or.inl ⟨rfl, Rat.cast_injective (α := ℝ) (by push_cast; linarith)⟩⟩
    · have h4 : k₁ - 4 * r = k₂ := by linear_combination hquad - 4 * r * h1
      rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;> try linarith
      exact ⟨by linarith, Or.inr ⟨rfl, Rat.cast_injective (α := ℝ) (by push_cast; linarith)⟩⟩
  rcases hforce with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases hshort rfl rfl with rfl | rfl
    · rw [show partnerShift (ag2Beta ω 0) (ag2Beta ω 1) ((1 / 2 : ℝ) : ℂ) = ag2Alpha ω 1 by
        rw [partnerShift_def, orthoReflect_ag2Beta_zero_ag2Beta_one hω]
        ext k; fin_cases k <;> simp; ring]
      simpa using hyperplaneResidue_a0Coeff_ag2Beta_one_add_ag2Alpha_one hω
    · rw [show partnerShift (ag2Beta ω 0) (-ag2Beta ω 2) ((1 / 2 : ℝ) : ℂ) = -ag2Alpha ω 2 by
        rw [partnerShift_def, orthoReflect_neg, orthoReflect_ag2Beta_zero_ag2Beta_two hω]
        ext k; fin_cases k <;> simp; ring]
      simpa using a2Plane_sα₀_hyperplaneResidue_zero hω
  · rcases hlong rfl rfl with rfl | rfl
    · rw [show partnerShift (ag2Beta ω 0) (ag2Alpha ω 1) ((1 / 2 : ℝ) : ℂ) = ag2Beta ω 1 by
        rw [partnerShift_def, orthoReflect_ag2Beta_zero_ag2Alpha_one hω]
        ext k; fin_cases k <;> simp; ring, add_comm]
      simpa using hyperplaneResidue_a0Coeff_ag2Beta_one_add_ag2Alpha_one hω
    · rw [show partnerShift (ag2Beta ω 0) (-ag2Alpha ω 2) ((1 / 2 : ℝ) : ℂ) = -ag2Beta ω 2 by
        rw [partnerShift_def, orthoReflect_neg, orthoReflect_ag2Beta_zero_ag2Alpha_two hω]
        ext k; fin_cases k <;> simp; ring, add_comm]
      simpa using a2Plane_sα₀_hyperplaneResidue_zero hω

/-- Residue cancellation `SatisfiesResidueCondAt` for `a0Coeff ω` at all `β ∈ g2ShortPosRoots ω`
and `c : ℂ`. -/
theorem satisfiesResidueCondAt_a0Coeff {ω : ℂ} (hω : ω ≠ 0) {β : Fin 2 → ℂ}
    (hβ : β ∈ (a2PlaneConfig ω hω).reducedPosRoots) (c : ℂ) :
    SatisfiesResidueCondAt (a2PlaneConfig ω hω) (g2Roots ω)
      (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω) β c := by
  have hsq := pow_ne_zero 2 hω
  rw [a2PlaneConfig_reducedPosRoots] at hβ; obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hβ
  obtain ⟨w, hw, hwi⟩ := exists_weylGroup_a2PlaneConfig_ag2Beta_pos hω i
  have habs : absRoot (a2PlaneConfig ω hω) (w (ag2Beta ω 0)) = ag2Beta ω i := by
    rw [hwi, absRoot_of_mem_posRoots (by
      rw [a2PlaneConfig_posRoots]; exact mem_g2ShortPosRoots.mpr ⟨i, rfl⟩)]
  rw [← habs]
  refine satisfiesResidueCondAt_orbit_of_pos_real (isWeylInvariantConfig_a2PlaneConfig hω)
    (isWeylInvariantShifts_g2Roots hω (a2PlaneConfig_roots_subset_ag2Roots ω hω))
    (fun _ hw' _ hβ' ↦ a2PlaneConfig_axiomShifts_absRoot hω hw' hβ')
    (satisfiesSingularityCond_a0Coeff hω) (satisfiesSymmetryCond_a0Coeff hω)
    (by rw [a2PlaneConfig_reducedPosRoots]; exact mem_g2ShortPosRoots.mpr ⟨0, rfl⟩)
    (fun τ hτ ↦ ?_) (fun r hr τ hτ hm hne ↦ a2Plane_residue_pos hω hr hτ hm hne) hw c
  obtain ⟨_, q, _, _, hpair, _, _⟩ := g2Roots_pairing_beta0 hτ
  rw [bilinPair_coroot_two_smul, bilinPair_ag2Beta_self, hpair, mul_div_cancel_right₀ _ hsq]
  exact Complex.ratCast_im q

/-- Constant sum identity $\sum_{\tau \in G_2} a_{\tau, 0}(z) = 24$ for the planar $A_2$ limit
operator $D_0$. -/
theorem sum_a0Coeff_eq_24 {ω : ℂ} (hω : ω ≠ 0) :
    ∑ τ ∈ g2Roots ω, a0Coeff ω τ = algebraMap ℂ (RatFuncn 2) 24 := by
  classical
  let constAt : (Fin 2 → ℂ) → ℂ := fun τ ↦ if τ ∈ g2ShortRoots ω then 3 else 1
  have hsum_const : ∑ τ ∈ g2Roots ω, constAt τ = (24 : ℂ) := by
    rw [g2Roots_def, Finset.sum_union (disjoint_g2LongRoots_g2ShortRoots hω)]
    have hL : ∑ τ ∈ g2LongRoots ω, constAt τ = 6 := by
      rw [Finset.sum_congr rfl fun τ hτ ↦ ite_eq_right_iff.mpr fun hS ↦
        absurd hS (Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω) hτ),
        Finset.sum_const, card_g2LongRoots hω]; norm_num
    have hS : ∑ τ ∈ g2ShortRoots ω, constAt τ = 18 := by
      rw [Finset.sum_congr rfl fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
        Finset.sum_const, card_g2ShortRoots hω]; norm_num
    rw [hL, hS]; norm_num
  have hdeg_tau : ∀ τ ∈ g2Roots ω,
      ratFuncDeg (a0Coeff ω τ - algebraMap ℂ (RatFuncn 2) (constAt τ)) ≤
        ((-1 : ℤ) : WithBot ℤ) := fun τ hτ ↦ by
    rcases mem_g2Roots.mp hτ with hL | hS
    · have hnotS := Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω) hL
      rw [show constAt τ = 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hnotS,
        a0Coeff_of_mem_g2LongRoots hω hL, map_one]
      exact ratFuncDeg_finset_prod_sub_one_le _ _ fun γ hγ ↦ ratFuncDeg_ratLinFactor_sub_one_le
        (ne_zero_of_mem_g2ShortRoots_a2 hω (Finset.mem_filter.mp hγ).1) _ _
    · rw [show constAt τ = 3 from ite_eq_left_iff.mpr fun h ↦ absurd hS h,
        a0Coeff_of_mem_g2ShortRoots hS]
      let p1 := ∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦
          bilinPair τ (coroot ((2 : ℂ) • γ)) = (1 / 2 : ℂ)),
        ratLinFactor γ ((1 / 2 : ℂ) * bilinPair γ γ) ((1 / 2 : ℂ) * bilinPair γ γ)
      let p2 := ∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦
          bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ (bilinPair γ γ) 0
      have h12 : ratFuncDeg (p1 * p2 - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := ratFuncDeg_mul_sub_one_le
        (ratFuncDeg_finset_prod_sub_one_le _ _ fun γ hγ ↦ ratFuncDeg_ratLinFactor_sub_one_le
          (ne_zero_of_mem_g2ShortRoots_a2 hω (Finset.mem_filter.mp hγ).1) _ _)
        (ratFuncDeg_finset_prod_sub_one_le _ _ fun γ hγ ↦ ratFuncDeg_ratLinFactor_sub_one_le
          (ne_zero_of_mem_g2ShortRoots_a2 hω (Finset.mem_filter.mp hγ).1) _ _)
      change ratFuncDeg (algebraMap ℂ (RatFuncn 2) 3 * p1 * p2 - algebraMap ℂ (RatFuncn 2) 3) ≤ _
      rw [show algebraMap ℂ (RatFuncn 2) 3 * p1 * p2 - algebraMap ℂ (RatFuncn 2) 3 =
          algebraMap ℂ (RatFuncn 2) 3 * (p1 * p2 - 1) by ring,
        ratFuncDeg_mul, ratFuncDeg_algebraMap_C_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), zero_add]
      exact h12
  refine sum_coeff_eq_const_of_deg (satisfiesSingularityCond_a0Coeff hω)
    (fun α hα c τ hτ hm hne ↦ satisfiesResidueCondAt_a0Coeff hω hα c τ hτ hm hne)
    (fun α _ τ hτ c hm ↦ partnerShift_ne_zero_a2Plane hω hτ hm) 24 ?_
  rw [show (∑ τ ∈ g2Roots ω, a0Coeff ω τ) - algebraMap ℂ (RatFuncn 2) 24 =
      ∑ τ ∈ g2Roots ω, (a0Coeff ω τ - algebraMap ℂ (RatFuncn 2) (constAt τ)) by
    rw [Finset.sum_sub_distrib, ← map_sum, hsum_const]]
  exact Finset.sum_induction _ (fun f ↦ ratFuncDeg f ≤ ((-1 : ℤ) : WithBot ℤ))
    (fun f g hf hg ↦ (ratFuncDeg_add_le f g).trans (max_le hf hg)) (by simp) hdeg_tau

/-- Second presentation in `(7.1)`: $D_0 = -24 + \sum_{\tau \in G_2} a_{\tau, 0}(z) T_\tau$. -/
theorem d0Op_eq_neg_twentyfour_add {ω : ℂ} (hω : ω ≠ 0) :
    d0Op ω = -(algebraMap ℂ (RationalShiftOp 2) 24) +
      ∑ τ ∈ g2Roots ω, singleShift τ (a0Coeff ω τ) := by
  rw [d0Op_def, diffOp_def, Finset.sum_sub_distrib, singleShift_finset_sum, sum_a0Coeff_eq_24 hω,
    ← RationalShiftOp.algebraMap_eq, sub_eq_neg_add]

private lemma a2Plane_offAxiomatics_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) :
    SatisfiesOffAxiomatics (g2Roots ω) (a2PlaneConfig ω hω).axiomShifts
      (a0Coeff ω) (ag2Beta ω 0) := by
  have hsq := pow_ne_zero 2 hω
  have hb0 : ag2Beta ω 0 ∈ (a2PlaneConfig ω hω).reducedPosRoots := by
    rw [a2PlaneConfig_reducedPosRoots]; exact mem_g2ShortPosRoots.mpr ⟨0, rfl⟩
  have hD₂ := satisfiesSingularityCond_a0Coeff hω
  let sα₀ := orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0)
  have hs_ag2 : sα₀ ∈ weylGroup (ag2Config ω hω 1 le_rfl) :=
    orthoReflectEquiv_mem_weylGroup (cfg := ag2Config ω hω 1 le_rfl) (α := ag2Alpha ω 0) (by simp)
  have hD₃_ag2 : SatisfiesSymmetryCond (ag2Config ω hω 1 le_rfl) (g2Roots ω) (a0Coeff ω) :=
    fun _ hw τ _ ↦ ratMapLinearEquiv_a0Coeff_of_subset hω (by simp) hw τ
  have hfix : sα₀ (ag2Beta ω 0) = ag2Beta ω 0 := orthoReflect_ag2Alpha_zero_ag2Beta_zero ω
  have hb1_refl : sα₀ (ag2Beta ω 1) = -ag2Beta ω 2 := orthoReflect_ag2Alpha_zero_ag2Beta_one hω
  have ha2_refl : sα₀ (ag2Alpha ω 2) = -ag2Alpha ω 1 := orthoReflect_ag2Alpha_zero_ag2Alpha_two hω
  have h2b_pair :
      restrHyperplane (ag2Beta ω 0) ((1 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
        (a0Coeff ω (-ag2Alpha ω 2)) =
      restrHyperplane (ag2Beta ω 0) ((1 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
        (a0Coeff ω (-ag2Beta ω 1)) := by
    have h := restrHyperplane_eq_of_ratLists_n hb0 1 (κ₁ := 3) (κ₂ := 1)
      (g := a0Coeff ω (-ag2Alpha ω 2))
      ([(1, 0, -1), (0, -1 / 2, -1), (2, -1 / 2, -1)].map fun y ↦ (ag2Beta ω y.1, y.2))
      ([(1, 1 / 2, -1), (0, 1 / 2, -1)].map fun y ↦ (ag2Beta ω y.1, y.2))
      (a0Coeff_neg_ag2Beta_one_eq hω)
      (by rw [map_one, one_mul]; exact a0Coeff_neg_ag2Alpha_two_eq hω)
      (betaList_red hω _) (betaList_red hω _)
      (betaList_ne hω 0 1 _ (by simp; norm_num)) (betaList_ne hω 0 1 _ (by simp))
      fun z hz ↦ by
        have hdiff : bilinPair (ag2Beta ω 1) z =
            bilinPair (ag2Beta ω 2) z + bilinPair (ag2Beta ω 0) z := by
          rw [← bilinPair_add_left, add_comm, ag2Beta_zero_add_two]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          bilinPair_ag2Beta_self, Rat.cast_one, one_mul] at hz ⊢
        rw [hz, hdiff, hz]; push_cast; ring
    rw [Rat.cast_one] at h; exact h.symm
  have mkOff : ∀ {τ : Fin 2 → ℂ}, τ ∈ g2Roots ω →
      (restrHyperplane (ag2Beta ω 0) ((1 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
          (a0Coeff ω τ) = 0 ∨
        (partnerShift (ag2Beta ω 0) τ 1 ∈ g2Roots ω ∧
          restrHyperplane (ag2Beta ω 0) ((1 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
            (a0Coeff ω (partnerShift (ag2Beta ω 0) τ 1)) =
          restrHyperplane (ag2Beta ω 0) ((1 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
            (a0Coeff ω τ))) →
      SatisfiesOffAxiomaticsAt (g2Roots ω) (a2PlaneConfig ω hω).axiomShifts
        (a0Coeff ω) (ag2Beta ω 0) τ := fun hτ hres ↦
    (satisfiesOffAxiomaticsAt_iff_of_singularityCond hD₂ hb0 hτ).mpr fun t ht _ _ ↦ by
      rw [a2PlaneConfig_axiomShifts, Finset.mem_singleton] at ht; subst ht; simpa using hres
  have mkOff0 : ∀ {τ : Fin 2 → ℂ} {κ : ℂ} (L : List (Fin 3 × ℚ × ℚ)),
      τ ∈ g2Roots ω →
      a0Coeff ω τ = algebraMap ℂ (RatFuncn 2) κ *
        ratListProd (L.map fun y ↦ (ag2Beta ω y.1, y.2)) →
      (∀ y ∈ L, y.1 = 0 → y.2.1 ≠ 1) → (0, (1 : ℚ)) ∈ L.map (fun x ↦ (x.1, x.2.2)) →
      SatisfiesOffAxiomaticsAt (g2Roots ω) (a2PlaneConfig ω hω).axiomShifts
        (a0Coeff ω) (ag2Beta ω 0) τ := fun L hτ ha hne hmem ↦ by
    have h0 := restrHyperplane_eq_zero_of_ratList_n hb0 1
      (L.map fun y ↦ (ag2Beta ω y.1, y.2)) ha (betaList_red hω L) (betaList_ne hω 0 1 L hne)
      (by obtain ⟨y, hy, hy0⟩ := List.mem_map.mp hmem
          exact List.mem_map.mpr ⟨(ag2Beta ω y.1, y.2), List.mem_map.mpr ⟨y, hy, rfl⟩,
            Prod.ext (congrArg (ag2Beta ω) (Prod.mk.inj hy0).1) (Prod.mk.inj hy0).2⟩)
    rw [Rat.cast_one] at h0; exact mkOff hτ (Or.inl h0)
  have h_nb1 := mkOff (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩))) <| by
    have hp : partnerShift (ag2Beta ω 0) (-ag2Beta ω 1) 1 = -ag2Alpha ω 2 := by
      rw [partnerShift_def, orthoReflect_neg, orthoReflect_ag2Beta_zero_ag2Beta_one hω]
      ext k; fin_cases k <;> simp; ring
    exact Or.inr ⟨hp ▸ mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inr rfl⟩)),
      by simpa [hp] using h2b_pair⟩
  have h_na2 := mkOff (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inr rfl⟩))) <| by
    have hp : partnerShift (ag2Beta ω 0) (-ag2Alpha ω 2) 1 = -ag2Beta ω 1 := by
      rw [partnerShift_def, orthoReflect_neg, orthoReflect_ag2Beta_zero_ag2Alpha_two hω]
      ext k; fin_cases k <;> simp; ring
    exact Or.inr ⟨hp ▸ mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩)),
      by simpa [hp] using h2b_pair.symm⟩
  have h_b0 := mkOff0 [(0, 0, 1), (1, 1 / 2, 1), (2, -1 / 2, -1)]
    (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩)))
    (a0Coeff_ag2Beta_zero_eq hω) (by simp) (by simp)
  have h_b1 := mkOff0 [(1, 0, 1), (0, 1 / 2, 1), (2, 1 / 2, 1)]
    (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)))
    (a0Coeff_ag2Beta_one_eq hω) (by simp) (by simp)
  have h_a2 := mkOff0 [(1, -1 / 2, 1), (0, -1 / 2, 1)]
    (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩)))
    (by rw [map_one, one_mul]; exact a0Coeff_ag2Alpha_two_eq hω) (by simp; norm_num) (by simp)
  have h_of_sα₀ : ∀ {τ : Fin 2 → ℂ}, τ ∈ g2Roots ω →
      (SatisfiesOffAxiomaticsAt (g2Roots ω) (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω)
          (ag2Beta ω 0) (sα₀ τ) ↔
        SatisfiesOffAxiomaticsAt (g2Roots ω) (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω)
          (ag2Beta ω 0) τ) := fun hτ ↦
    satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix (A := (a2PlaneConfig ω hω).axiomShifts)
      (isWeylInvariantShifts_g2Roots hω (by simp)) hD₃_ag2 hs_ag2 hfix hτ
  intro τ hτ
  rcases mem_g2Roots.mp hτ with hL | hS
  · rcases mem_g2LongRoots.mp hL with ⟨j, rfl | rfl⟩ <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · intro t ht hns _; rw [a2PlaneConfig_axiomShifts] at ht hns
      rw [Finset.mem_singleton] at ht; subst ht
      rw [bilinPair_coroot_two_smul, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_ag2Beta_same] at hns
      exact (hns ⟨1, Finset.mem_singleton_self 1, Or.inl (by simp)⟩).elim
    · rw [show ag2Alpha ω 1 = sα₀ (-ag2Alpha ω 2) by rw [map_neg, ha2_refl, neg_neg]]
      exact (h_of_sα₀ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inr rfl⟩)))).mpr h_na2
    · exact h_a2
    · intro t ht hns _; rw [a2PlaneConfig_axiomShifts] at ht hns
      rw [Finset.mem_singleton] at ht; subst ht
      rw [bilinPair_coroot_two_smul, bilinPair_ag2Beta_self, bilinPair_neg_left,
        bilinPair_ag2Alpha_ag2Beta_same] at hns
      exact (hns ⟨1, Finset.mem_singleton_self 1, Or.inl (by simp)⟩).elim
    · rw [show -ag2Alpha ω 1 = sα₀ (ag2Alpha ω 2) by rw [ha2_refl]]
      exact (h_of_sα₀ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩)))).mpr h_a2
    · exact h_na2
  · rcases mem_g2ShortRoots.mp hS with ⟨j, rfl | rfl⟩ <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact h_b0
    · exact h_b1
    · rw [show ag2Beta ω 2 = sα₀ (-ag2Beta ω 1) by rw [map_neg, hb1_refl, neg_neg]]
      exact (h_of_sα₀ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩)))).mpr h_nb1
    · intro t ht _ hne0; rw [a2PlaneConfig_axiomShifts] at ht
      rw [Finset.mem_singleton] at ht; subst ht
      rw [bilinPair_coroot_two_smul, bilinPair_ag2Beta_self] at hne0
      simp only [bilinPair_neg_left, bilinPair_ag2Beta_self] at hne0
      exact (hne0 (by field_simp [hsq]; norm_num)).elim
    · exact h_nb1
    · rw [show -ag2Beta ω 2 = sα₀ (ag2Beta ω 1) by rw [hb1_refl]]
      exact (h_of_sα₀ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)))).mpr h_b1

/-- Off-axiomatics condition (`SatisfiesOffAxiomatics`) for `a0Coeff ω`, using condition 2(b) of
Theorem 3.2 along the pairing `(-β₂, -α₃)` (`(-ag2Beta ω 1, -ag2Alpha ω 2)`). -/
theorem satisfiesOffAxiomatics_a0Coeff {ω : ℂ} (hω : ω ≠ 0) {α : Fin 2 → ℂ}
    (hα : α ∈ (a2PlaneConfig ω hω).reducedPosRoots) :
    SatisfiesOffAxiomatics (g2Roots ω) (a2PlaneConfig ω hω).axiomShifts (a0Coeff ω) α := by
  have hb0 : ag2Beta ω 0 ∈ (a2PlaneConfig ω hω).reducedPosRoots := by
    rw [a2PlaneConfig_reducedPosRoots]; exact mem_g2ShortPosRoots.mpr ⟨0, rfl⟩
  rw [a2PlaneConfig_reducedPosRoots] at hα; obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hα
  obtain ⟨w, hw, hwi⟩ := exists_weylGroup_a2PlaneConfig_ag2Beta_pos hω i
  rw [← hwi]
  refine satisfiesOffAxiomatics_weylGroup
    (isWeylInvariantShifts_g2Roots hω (a2PlaneConfig_roots_subset_ag2Roots ω hω))
    (fun _ hw' _ hβ' ↦ a2PlaneConfig_axiomShifts_absRoot hω hw' hβ')
    (satisfiesSymmetryCond_a0Coeff hω) hb0 (a2Plane_offAxiomatics_ag2Beta_zero hω) hw ?_
  rw [hwi, a2PlaneConfig_reducedPosRoots]; exact mem_g2ShortPosRoots.mpr ⟨i, rfl⟩

/-- Proposition 7.1 (part 1): `d0Op ω` maps every function in `a2PlaneQuasiInvariantSubring ω`
to an entire function (`HasEntireApplication`). -/
theorem hasEntireApplication_d0Op {ω : ℂ} (hω : ω ≠ 0) {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a2PlaneQuasiInvariantSubring ω) : HasEntireApplication (d0Op ω) p := by
  rw [a2PlaneQuasiInvariantSubring_eq ω hω] at hp; rw [d0Op_def]
  exact hasEntireApplication_diffOp_of_residueCond
    (isWeylInvariantShifts_g2Roots hω (a2PlaneConfig_roots_subset_ag2Roots ω hω)).1
    (satisfiesSingularityCond_a0Coeff hω) (satisfiesSymmetryCond_a0Coeff hω)
    (fun β hβ c _ ↦ satisfiesResidueCondAt_a0Coeff hω hβ c) hp

/-- Proposition 7.1 (part 2): `d0Op ω` preserves `a2PlaneQuasiInvariantSubring ω`. -/
theorem applyEntire_d0Op_mem_a2PlaneQuasiInvariantSubring {ω : ℂ} (hω : ω ≠ 0)
    {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a2PlaneQuasiInvariantSubring ω) :
    applyEntire (d0Op ω) p ∈ a2PlaneQuasiInvariantSubring ω := by
  rw [a2PlaneQuasiInvariantSubring_eq ω hω] at hp ⊢; rw [d0Op_def]
  exact (applyEntire_diffOp_mem_quasiInvariantAnalyticSubring
    (isWeylInvariantShifts_g2Roots hω (a2PlaneConfig_roots_subset_ag2Roots ω hω))
    (satisfiesSingularityCond_a0Coeff hω) (satisfiesSymmetryCond_a0Coeff hω)
    (fun β hβ c _ ↦ satisfiesResidueCondAt_a0Coeff hω hβ c)
    (fun α hα ↦ satisfiesOffAxiomatics_a0Coeff hω hα) hp).2

end A2PlaneLimitSystem

end Papers.arxiv_2204_03677
