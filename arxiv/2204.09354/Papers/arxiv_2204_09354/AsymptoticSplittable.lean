module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.FellerBoundary
public import Papers.arxiv_2204_09354.SemigroupConvergence

import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Asymptotically Splittable Feller Processes and Single-Space Kurtz Limits

Formalizes §9.1 (, `\eqref{asp:1}`, `konkusarchiv.tex`, ll. 1345–1368) and
single-space ingredients of §9.3 (, ll. 1482–1484 and Step 3, ll. 1592–1597)
of Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws, and limit theorems on
graphs*, `arXiv:2204.09354v1`, under standard Lean axioms.

* **Acceleration invariances (§9.1 l. 1346)**: `isFellerSemigroupC_rescale`,
  `isFellerResolvent_rescale`, `isExcessive_rescale_iff`, `isFellerBoundaryFamily_rescale_iff`,
  `excessiveExitLaw_rescale_inv`, `isExitLaw_rescale_iff`, `isExitLaw_rescale_inv_iff`.
* **Definition  & `\eqref{asp:1}`**: `IsAsymptoticallySplittable`, `rho_nonneg`,
  `rho_le_one`, `sum_rho_eq_one`, `functional`, `range_proj_eq_span_one`,
  `tendsto_excessiveExitLaw`, `tendsto_excessiveExitLaw_mul`.
* **Single-space Kurtz & Step 3 (§9.3)**: `tendsto_kurtz_single`,
  `tendsto_excessiveExitLaw_unscaled`, `tendsto_excessiveExitLaw_div`.

## Formalization Notes
* Line 1358 prints `\vr^j \in C(S)` before writing `\vr^j 1_S`, `\vr^j \ge 0`,
  `\sum_{j \in \kad} \vr^j = 1`; the intended codomain of `\vr^j` is `ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup ProbabilityTheory Set TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Time-rescaled Feller semigroups, excessive functions, and exit laws -/

section Rescale

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

private lemma nnrealInv_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ : ℝ≥0) := NNReal.coe_pos.mp (inv_pos.mpr hε)
private lemma toNNReal_inv_eq {ε : ℝ} (hε : 0 < ε) :
    ε⁻¹.toNNReal = ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ :=
  Subtype.ext (Real.coe_toNNReal ε⁻¹ (inv_nonneg.mpr hε.le))
private lemma tendsto_mul_const_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ c * lam) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(by simpa only [mul_zero] using
    ((continuous_const_mul c).tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)),
    eventually_of_mem self_mem_nhdsWithin fun _ hlam ↦ mul_pos hc hlam⟩

/-- Time-rescaling preserves the Feller semigroup property on `C(S, ℝ)`. -/
theorem isFellerSemigroupC_rescale {T : ContractionSemigroup C(S, ℝ)}
    (hT : IsFellerSemigroupC T) (c : ℝ≥0) : IsFellerSemigroupC (T.rescale c) :=
  isFellerSemigroupC_iff.mpr fun t ↦ by
    rw [ContractionSemigroup.rescale_apply]; exact hT.isNonnegativeOp (c * t)
/-- The Laplace resolvent of any time-rescaled Feller semigroup is a Feller resolvent. -/
theorem isFellerResolvent_rescale {T : ContractionSemigroup C(S, ℝ)}
    (hT : IsFellerSemigroupC T) (c : ℝ≥0) : IsFellerResolvent (T.rescale c).resolventFun :=
  IsFellerResolvent.of_semigroup (isFellerSemigroupC_rescale hT c)
/-- Acceleration identity `(T.rescale ε⁻¹.toNNReal).resolventFun lam =`
`ε • T.resolventFun (ε * lam)` for `ε, lam > 0`. -/
theorem resolventFun_rescale_toNNReal_inv (T : ContractionSemigroup C(S, ℝ))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    (T.rescale ε⁻¹.toNNReal).resolventFun lam = ε • T.resolventFun (ε * lam) := by
  rw [toNNReal_inv_eq hε]; exact resolventFun_rescale_inv_contractionSemigroup T hε hlam

private lemma smul_resolventFun_rescale_mul {T : ContractionSemigroup C(S, ℝ)}
    {c : ℝ≥0} (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) (f : C(S, ℝ)) :
    ((c : ℝ) * lam) • (T.rescale c).resolventFun ((c : ℝ) * lam) f =
      lam • T.resolventFun lam f := by
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  rw [resolventFun_rescale_contractionSemigroup T hc (mul_pos hc_pos hlam), smul_apply, smul_smul,
    mul_div_cancel_left₀ lam hc_pos.ne', mul_right_comm, mul_inv_cancel₀ hc_pos.ne', one_mul]
private lemma smul_resolventFun_rescale_div {T : ContractionSemigroup C(S, ℝ)}
    {c : ℝ≥0} (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) (f : C(S, ℝ)) :
    lam • (T.rescale c).resolventFun lam f =
      (lam / (c : ℝ)) • T.resolventFun (lam / (c : ℝ)) f := by
  rw [resolventFun_rescale_contractionSemigroup T hc hlam, smul_apply, smul_smul, div_eq_mul_inv]
private lemma exists_pos_iff_rescale {c : ℝ≥0} (hc : 0 < c) {P Q : ℝ → Prop}
    (hPQ : ∀ {lam : ℝ}, 0 < lam → (P ((c : ℝ) * lam) ↔ Q lam)) :
    (∃ lam : ℝ, 0 < lam ∧ P lam) ↔ ∃ lam : ℝ, 0 < lam ∧ Q lam :=
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  ⟨fun ⟨lam, hlam, h⟩ ↦ ⟨lam / (c : ℝ), div_pos hlam hc_pos,
      (hPQ (div_pos hlam hc_pos)).mp (by rwa [mul_div_cancel₀ lam hc_pos.ne'])⟩,
    fun ⟨lam, hlam, h⟩ ↦ ⟨(c : ℝ) * lam, mul_pos hc_pos hlam, (hPQ hlam).mpr h⟩⟩

/-- `nad` is excessive for `T.rescale c` (`c > 0`) iff it is excessive for `T`. -/
theorem isExcessive_rescale_iff {T : ContractionSemigroup C(S, ℝ)} {c : ℝ≥0} (hc : 0 < c)
    {nad : C(S, ℝ)} :
    IsExcessive (T.rescale c).resolventFun nad ↔ IsExcessive T.resolventFun nad := by
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  simp only [isExcessive_iff, and_congr_right_iff]
  refine fun _ _ ↦ ⟨fun h lam hlam ↦ ?_, fun h lam hlam ↦ ?_⟩
  · rw [← smul_resolventFun_rescale_mul hc hlam nad]; exact h _ (mul_pos hc_pos hlam)
  · rw [smul_resolventFun_rescale_div hc hlam nad]; exact h _ (div_pos hlam hc_pos)
/-- Inverse-time-step form of `isExcessive_rescale_iff` for `ε > 0`. -/
theorem isExcessive_rescale_inv_iff {T : ContractionSemigroup C(S, ℝ)} {ε : ℝ} (hε : 0 < ε)
    {nad : C(S, ℝ)} : IsExcessive (T.rescale ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩).resolventFun nad ↔
      IsExcessive T.resolventFun nad := isExcessive_rescale_iff (nnrealInv_pos hε)

/-- Regular Feller boundary families are invariant under positive time rescaling `c > 0`. -/
theorem isFellerBoundaryFamily_rescale_iff {T : ContractionSemigroup C(S, ℝ)} {c : ℝ≥0}
    (hc : 0 < c) {κ : ℕ} {nad : Fin κ → C(S, ℝ)} :
    IsFellerBoundaryFamily (T.rescale c).resolventFun nad ↔
      IsFellerBoundaryFamily T.resolventFun nad := by
  have hfix (f : C(S, ℝ)) := exists_pos_iff_rescale hc (P := fun l ↦
      l • (T.rescale c).resolventFun l f = f) (Q := fun l ↦ l • T.resolventFun l f = f)
    fun h ↦ by rw [smul_resolventFun_rescale_mul hc h f]
  have hne (j : Fin κ) := exists_pos_iff_rescale hc
    (P := fun l ↦ l • (T.rescale c).resolventFun l (nad j) ≠ nad j)
    (Q := fun l ↦ l • T.resolventFun l (nad j) ≠ nad j)
    fun h ↦ by rw [smul_resolventFun_rescale_mul hc h (nad j)]
  simp only [isFellerBoundaryFamily_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun f hf ↦ h1 f ((hfix f).mpr hf),
      fun j ↦ (isExcessive_rescale_iff hc).mp (h2 j), fun j ↦ (hne j).mp (h3 j), h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun f hf ↦ h1 f ((hfix f).mp hf),
      fun j ↦ (isExcessive_rescale_iff hc).mpr (h2 j), fun j ↦ (hne j).mpr (h3 j), h4⟩⟩
/-- Inverse-time-step form of `isFellerBoundaryFamily_rescale_iff` for `ε > 0`. -/
theorem isFellerBoundaryFamily_rescale_inv_iff {T : ContractionSemigroup C(S, ℝ)} {ε : ℝ}
    (hε : 0 < ε) {κ : ℕ} {nad : Fin κ → C(S, ℝ)} :
    IsFellerBoundaryFamily (T.rescale ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩).resolventFun nad ↔
      IsFellerBoundaryFamily T.resolventFun nad :=
  isFellerBoundaryFamily_rescale_iff (nnrealInv_pos hε)

/-- Exit-law transform identity under time rescaling `c > 0`. -/
theorem excessiveExitLaw_rescale (T : ContractionSemigroup C(S, ℝ)) {c : ℝ≥0} (hc : 0 < c)
    (nad : C(S, ℝ)) {lam : ℝ} (hlam : 0 < lam) : excessiveExitLaw (T.rescale c).resolventFun
      nad lam = excessiveExitLaw T.resolventFun nad (lam / (c : ℝ)) := by
  rw [excessiveExitLaw_def, smul_resolventFun_rescale_div hc hlam nad, excessiveExitLaw_def]
/-- Inverse-time-step exit-law transform identity for `ε, lam > 0`. -/
theorem excessiveExitLaw_rescale_inv (T : ContractionSemigroup C(S, ℝ)) {ε lam : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (nad : C(S, ℝ)) :
    excessiveExitLaw (T.rescale ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩).resolventFun nad lam =
      excessiveExitLaw T.resolventFun nad (ε * lam) := by
  rw [excessiveExitLaw_rescale T (nnrealInv_pos hε) nad hlam]
  change excessiveExitLaw T.resolventFun nad (lam / ε⁻¹) = _; rw [div_inv_eq_mul, mul_comm lam ε]
/-- `toNNReal` inverse-time-step exit-law transform identity for `ε, lam > 0`. -/
theorem excessiveExitLaw_rescale_toNNReal_inv (T : ContractionSemigroup C(S, ℝ)) {ε lam : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (nad : C(S, ℝ)) :
    excessiveExitLaw (T.rescale ε⁻¹.toNNReal).resolventFun nad lam =
      excessiveExitLaw T.resolventFun nad (ε * lam) := by
  rw [toNNReal_inv_eq hε]; exact excessiveExitLaw_rescale_inv T hε hlam nad

private lemma isExitLaw_rescale_mp {T : ContractionSemigroup C(S, ℝ)} {c : ℝ≥0} (hc : 0 < c)
    {ℓ : ℝ → C(S, ℝ)} (h : IsExitLaw (T.rescale c).resolventFun ℓ) :
    IsExitLaw T.resolventFun (fun lam : ℝ ↦ ℓ ((c : ℝ) * lam)) := by
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  rw [isExitLaw_iff] at h ⊢
  obtain ⟨hbdd, ⟨lam₀, hlam₀, hne'⟩, hnn, hlim, heq⟩ := h
  refine ⟨fun lam hlam ↦ ?_, ⟨lam₀ / (c : ℝ), div_pos hlam₀ hc_pos,
      (by simpa only [mul_div_cancel₀ lam₀ hc_pos.ne'])⟩,
    fun lam hlam ↦ hnn _ (mul_pos hc_pos hlam),
    fun x ↦ let ⟨L, hL, ht⟩ := hlim x; ⟨L, hL, ht.comp (tendsto_mul_const_nhdsGT_zero hc_pos)⟩,
    fun lam mu hlam hmu ↦ ?_⟩
  · obtain ⟨δ, hδ, M, hM⟩ := hbdd ((c : ℝ) * lam) (mul_pos hc_pos hlam)
    refine ⟨δ / (c : ℝ), div_pos hδ hc_pos, M, fun mu hmu hdist ↦ hM _ (mul_pos hc_pos hmu) ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    exact (mul_lt_mul_of_pos_left hdist hc_pos).trans_eq (mul_div_cancel₀ δ hc_pos.ne')
  · have h1 := heq ((c : ℝ) * lam) ((c : ℝ) * mu) (mul_pos hc_pos hlam) (mul_pos hc_pos hmu)
    rwa [← mul_sub, resolventFun_rescale_contractionSemigroup T hc (mul_pos hc_pos hlam),
      smul_apply, smul_smul, mul_div_cancel_left₀ lam hc_pos.ne', mul_right_comm,
      mul_inv_cancel₀ hc_pos.ne', one_mul] at h1

/-- `ℓ` is an exit law for `T.rescale c` (`c > 0`) iff `lam ↦ ℓ ((c : ℝ) * lam)` is for `T`. -/
theorem isExitLaw_rescale_iff {T : ContractionSemigroup C(S, ℝ)} {c : ℝ≥0} (hc : 0 < c)
    {ℓ : ℝ → C(S, ℝ)} : IsExitLaw (T.rescale c).resolventFun ℓ ↔
      IsExitLaw T.resolventFun (fun lam : ℝ ↦ ℓ ((c : ℝ) * lam)) := by
  refine ⟨isExitLaw_rescale_mp hc, fun h ↦ ?_⟩
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hres : ∀ lam > 0, ((T.rescale c).rescale c⁻¹).resolventFun lam = T.resolventFun lam :=
    fun lam hlam ↦ by
      rw [resolventFun_rescale_contractionSemigroup (T.rescale c) hcinv hlam,
        NNReal.coe_inv, inv_inv, div_inv_eq_mul,
        resolventFun_rescale_contractionSemigroup T hc (mul_pos hlam hc_pos),
        smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, mul_div_cancel_right₀ lam hc_pos.ne']
  exact (isExitLaw_rescale_mp hcinv (h.congr hres fun _ _ ↦ rfl)).congr (fun _ _ ↦ rfl)
    fun lam _ ↦ congrArg ℓ (by rw [NNReal.coe_inv, mul_inv_cancel_left₀ hc_pos.ne'])

/-- Equivalence of exit laws under generator acceleration by `ε⁻¹` (`ε > 0`, §9.1 l. 1346). -/
theorem isExitLaw_rescale_inv_iff {T : ContractionSemigroup C(S, ℝ)} {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℝ → C(S, ℝ)} :
    IsExitLaw (T.rescale ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩).resolventFun (fun lam : ℝ ↦ ℓ (ε * lam)) ↔
      IsExitLaw T.resolventFun ℓ := by
  let c : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  change IsExitLaw (T.rescale c).resolventFun _ ↔ _
  rw [isExitLaw_rescale_iff (NNReal.coe_pos.mp (inv_pos.mpr hε) : 0 < c)]
  have hc : (c : ℝ) = ε⁻¹ := rfl
  constructor <;> intro h <;> exact h.congr (fun _ _ ↦ rfl) fun lam _ ↦
    congrArg ℓ (by rw [hc, mul_inv_cancel_left₀ hε.ne'])

end Rescale

/-! ### 2. Definition 9.1: Asymptotically splittable Feller semigroups -/

section Definition

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {κ : ℕ}

/-- **Definition (, §9.1)**: `T_eps` (`ε ∈ (0, 1]`) with regular Feller boundaries
`nad_eps` is **asymptotically splittable** with conservative Feller limit `S₀`, constant-function
projection `P`, exit rate `γ > 0`, and exit weights `ρ`. -/
@[expose]
def IsAsymptoticallySplittable (T_eps : ℝ → ContractionSemigroup C(S, ℝ))
    (nad_eps : ℝ → Fin κ → C(S, ℝ)) (S₀ : ContractionSemigroup C(S, ℝ))
    (P : C(S, ℝ) →L[ℝ] C(S, ℝ)) (γ : ℝ) (ρ : Fin κ → ℝ) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1,
      IsFellerSemigroupC (T_eps ε) ∧ IsFellerBoundaryFamily (T_eps ε).resolventFun (nad_eps ε)) ∧
    (∀ j, Tendsto (fun ε ↦ nad_eps ε j) (𝓝[>] 0) (𝓝 (ρ j • (1 : C(S, ℝ))))) ∧
    (∀ f, ∀ lam > 0, Tendsto (fun ε ↦ (T_eps ε).resolventFun lam f) (𝓝[>] 0)
      (𝓝 (S₀.resolventFun lam f))) ∧
    (IsFellerSemigroupC S₀ ∧ IsFellerSemigroupC.isConservative S₀ ∧
      (∀ f, Tendsto (fun t ↦ S₀.realOperator t f) atTop (𝓝 (P f))) ∧
      (∀ f, ∃ a : ℝ, P f = a • (1 : C(S, ℝ)))) ∧
    (0 < γ ∧ ∀ f, ∀ lam > 0, Tendsto (fun ε ↦ ε • (T_eps ε).resolventFun (ε * lam) f)
      (𝓝[>] 0) (𝓝 ((lam + γ)⁻¹ • P f)))

/-- Definitional unfolding of `IsAsymptoticallySplittable`. -/
theorem isAsymptoticallySplittable_def (T_eps : ℝ → ContractionSemigroup C(S, ℝ))
    (nad_eps : ℝ → Fin κ → C(S, ℝ)) (S₀ : ContractionSemigroup C(S, ℝ))
    (P : C(S, ℝ) →L[ℝ] C(S, ℝ)) (γ : ℝ) (ρ : Fin κ → ℝ) :
    IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ = ((∀ ε ∈ Ioc (0 : ℝ) 1,
      IsFellerSemigroupC (T_eps ε) ∧ IsFellerBoundaryFamily (T_eps ε).resolventFun (nad_eps ε)) ∧
      (∀ j, Tendsto (fun ε ↦ nad_eps ε j) (𝓝[>] 0) (𝓝 (ρ j • (1 : C(S, ℝ))))) ∧
      (∀ f, ∀ lam > 0, Tendsto (fun ε ↦ (T_eps ε).resolventFun lam f) (𝓝[>] 0)
        (𝓝 (S₀.resolventFun lam f))) ∧
      (IsFellerSemigroupC S₀ ∧ IsFellerSemigroupC.isConservative S₀ ∧
        (∀ f, Tendsto (fun t ↦ S₀.realOperator t f) atTop (𝓝 (P f))) ∧
        (∀ f, ∃ a : ℝ, P f = a • (1 : C(S, ℝ)))) ∧
      (0 < γ ∧ ∀ f, ∀ lam > 0, Tendsto (fun ε ↦ ε • (T_eps ε).resolventFun (ε * lam) f)
        (𝓝[>] 0) (𝓝 ((lam + γ)⁻¹ • P f)))) := rfl

/-- Characterization of `IsAsymptoticallySplittable`. -/
@[simp]
theorem isAsymptoticallySplittable_iff {T_eps : ℝ → ContractionSemigroup C(S, ℝ)}
    {nad_eps : ℝ → Fin κ → C(S, ℝ)} {S₀ : ContractionSemigroup C(S, ℝ)}
    {P : C(S, ℝ) →L[ℝ] C(S, ℝ)} {γ : ℝ} {ρ : Fin κ → ℝ} :
    IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ ↔ (∀ ε ∈ Ioc (0 : ℝ) 1,
      IsFellerSemigroupC (T_eps ε) ∧ IsFellerBoundaryFamily (T_eps ε).resolventFun (nad_eps ε)) ∧
      (∀ j, Tendsto (fun ε ↦ nad_eps ε j) (𝓝[>] 0) (𝓝 (ρ j • (1 : C(S, ℝ))))) ∧
      (∀ f, ∀ lam > 0, Tendsto (fun ε ↦ (T_eps ε).resolventFun lam f) (𝓝[>] 0)
        (𝓝 (S₀.resolventFun lam f))) ∧
      (IsFellerSemigroupC S₀ ∧ IsFellerSemigroupC.isConservative S₀ ∧
        (∀ f, Tendsto (fun t ↦ S₀.realOperator t f) atTop (𝓝 (P f))) ∧
        (∀ f, ∃ a : ℝ, P f = a • (1 : C(S, ℝ)))) ∧
      (0 < γ ∧ ∀ f, ∀ lam > 0, Tendsto (fun ε ↦ ε • (T_eps ε).resolventFun (ε * lam) f)
        (𝓝[>] 0) (𝓝 ((lam + γ)⁻¹ • P f))) := Iff.rfl

namespace IsAsymptoticallySplittable

variable {T_eps : ℝ → ContractionSemigroup C(S, ℝ)} {nad_eps : ℝ → Fin κ → C(S, ℝ)}
  {S₀ : ContractionSemigroup C(S, ℝ)} {P : C(S, ℝ) →L[ℝ] C(S, ℝ)} {γ : ℝ} {ρ : Fin κ → ℝ}

/-- Each `T_eps ε` (`ε ∈ (0, 1]`) is a Feller semigroup. -/
theorem isFellerSemigroupC (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : IsFellerSemigroupC (T_eps ε) := (has.1 ε hε).1
/-- Each `(T_eps ε).resolventFun` (`ε ∈ (0, 1]`) is a Feller resolvent. -/
theorem isFellerResolvent (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : IsFellerResolvent (T_eps ε).resolventFun :=
  IsFellerResolvent.of_semigroup (has.isFellerSemigroupC hε)
/-- Each `nad_eps ε` (`ε ∈ (0, 1]`) is a regular Feller boundary family for `T_eps ε`. -/
theorem isFellerBoundaryFamily (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : IsFellerBoundaryFamily (T_eps ε).resolventFun (nad_eps ε) :=
  (has.1 ε hε).2
/-- On nonempty `S`, the number of exit gates `κ` is strictly positive. -/
theorem pos_of_nonempty [Nonempty S] (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    0 < κ := (has.isFellerBoundaryFamily ⟨one_pos, le_rfl⟩).pos_of_nonempty
/-- Condition (a): `nad_eps ε j → ρ j • 1` as `ε → 0⁺`. -/
theorem tendsto_nad (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) (j : Fin κ) :
    Tendsto (fun ε : ℝ ↦ nad_eps ε j) (𝓝[>] 0) (𝓝 (ρ j • (1 : C(S, ℝ)))) := has.2.1 j
/-- Condition (b): `(T_eps ε).resolventFun lam f → S₀.resolventFun lam f` as `ε → 0⁺`. -/
theorem tendsto_resolventFun (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (f : C(S, ℝ)) {lam : ℝ} (hlam : 0 < lam) : Tendsto (fun ε ↦ (T_eps ε).resolventFun lam f)
      (𝓝[>] 0) (𝓝 (S₀.resolventFun lam f)) := has.2.2.1 f lam hlam
/-- Condition (c): `S₀` is a Feller semigroup. -/
theorem isFellerSemigroupC_limit (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    IsFellerSemigroupC S₀ := has.2.2.2.1.1
/-- Condition (c): `S₀` is conservative. -/
theorem isConservative_limit (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    IsFellerSemigroupC.isConservative S₀ := has.2.2.2.1.2.1
/-- Condition (c): `S₀.realOperator t f → P f` as `t → ∞`. -/
theorem tendsto_realOperator_limit (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (f : C(S, ℝ)) : Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)) :=
  has.2.2.2.1.2.2.1 f
/-- Condition (c): `P f` is constant on `S` for every `f : C(S, ℝ)`. -/
theorem exists_apply_eq_smul_one (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (f : C(S, ℝ)) : ∃ a : ℝ, P f = a • (1 : C(S, ℝ)) := has.2.2.2.1.2.2.2 f
/-- Condition (d): the asymptotic exit rate `γ` is strictly positive. -/
theorem gamma_pos (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) : 0 < γ :=
  has.2.2.2.2.1
/-- Condition (d): `ε • (T_eps ε).resolventFun (ε * lam) f → (lam + γ)⁻¹ • P f` as `ε → 0⁺`. -/
theorem tendsto_accel_resolventFun (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (f : C(S, ℝ)) {lam : ℝ} (hlam : 0 < lam) : Tendsto (fun ε ↦
      ε • (T_eps ε).resolventFun (ε * lam) f) (𝓝[>] 0) (𝓝 ((lam + γ)⁻¹ • P f)) :=
  has.2.2.2.2.2 f lam hlam
/-- Condition (d) in rescaled form:
`((T_eps ε).rescale ε⁻¹.toNNReal).resolventFun lam f → (lam + γ)⁻¹ • P f`. -/
theorem tendsto_resolventFun_rescale_inv
    (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (f : C(S, ℝ)) {lam : ℝ} (hlam : 0 < lam) : Tendsto (fun ε ↦
      ((T_eps ε).rescale ε⁻¹.toNNReal).resolventFun lam f) (𝓝[>] 0) (𝓝 ((lam + γ)⁻¹ • P f)) :=
  (has.tendsto_accel_resolventFun f hlam).congr' (Eventually.mono self_mem_nhdsWithin
    fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [resolventFun_rescale_toNNReal_inv (T_eps ε) hε hlam, smul_apply])

end IsAsymptoticallySplittable

end Definition

/-! ### 3. Derived properties, invariant functional, and equation `\eqref{asp:1}` -/

section DerivedProperties

section Functional

variable {S : Type*} [TopologicalSpace S] [Nonempty S]

/-- The scalar functional extracting `P f (Classical.arbitrary S)` on nonempty `S`. -/
@[expose]
def projFunctional (P : C(S, ℝ) →L[ℝ] C(S, ℝ)) : C(S, ℝ) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (Classical.arbitrary S)).comp P
/-- Definitional unfolding of `projFunctional`. -/
theorem projFunctional_def (P : C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    projFunctional P = (ContinuousMap.evalCLM ℝ (Classical.arbitrary S)).comp P := rfl
/-- Pointwise evaluation formula for `projFunctional`. -/
@[simp]
theorem projFunctional_apply (P : C(S, ℝ) →L[ℝ] C(S, ℝ)) (f : C(S, ℝ)) :
    projFunctional P f = P f (Classical.arbitrary S) := rfl

end Functional

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

private lemma tendsto_clm_apply_of_norm_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ → E →L[ℝ] E} {f : ℝ → E} {f₀ L : E} (hR : ∀ ε ∈ Ioc (0 : ℝ) 1, ‖R ε‖ ≤ 1)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) (hRf₀ : Tendsto (fun ε ↦ R ε f₀) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε ↦ R ε (f ε)) (𝓝[>] 0) (𝓝 L) := by
  have h1 : Tendsto (fun ε ↦ R ε (f ε - f₀)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (g := fun ε ↦ ‖f ε - f₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun ε hε ↦ ((R ε).le_opNorm _).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hR ε hε) (norm_nonneg _))
      (by simpa only [sub_self, norm_zero] using (hf.sub (tendsto_const_nhds (x := f₀))).norm)
  simpa only [zero_add, map_sub, sub_add_cancel] using h1.add hRf₀

namespace IsAsymptoticallySplittable

variable {κ : ℕ} {T_eps : ℝ → ContractionSemigroup C(S, ℝ)} {nad_eps : ℝ → Fin κ → C(S, ℝ)}
  {S₀ : ContractionSemigroup C(S, ℝ)} {P : C(S, ℝ) →L[ℝ] C(S, ℝ)} {γ : ℝ} {ρ : Fin κ → ℝ}

/-- `P` is idempotent: `P.comp P = P`. -/
theorem proj_comp_self (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    P.comp P = P := limitProjection_comp_self has.tendsto_realOperator_limit
/-- `P` preserves the constant function `1`. -/
theorem proj_apply_one (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    P (1 : C(S, ℝ)) = 1 := tendsto_nhds_unique (has.tendsto_realOperator_limit 1)
  (tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ by
    change 1 = S₀.toStronglyContinuousSemigroup.realOperator t 1
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      IsFellerSemigroupC.isConservative_iff.mp has.isConservative_limit t.toNNReal]))
/-- `P` is a nonnegative operator on `C(S, ℝ)`. -/
theorem proj_isNonnegativeOp (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    IsNonnegativeOp P := fun f hf ↦ ContinuousMap.zero_le_iff.mpr fun x ↦
  ge_of_tendsto (((ContinuousMap.evalCLM ℝ x).continuous.tendsto (P f)).comp
    (has.tendsto_realOperator_limit f)) <| Eventually.of_forall fun t ↦
      (has.isFellerSemigroupC_limit.realOperator_isNonnegativeOp t).apply_apply_nonneg hf x
/-- Operator-norm bound `‖P‖ ≤ 1`. -/
theorem norm_proj_le_one (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) : ‖P‖ ≤ 1 :=
  has.proj_isNonnegativeOp.norm_le_one_of_apply_one_le (le_of_eq has.proj_apply_one)
/-- `LinearMap.range P.toLinearMap` equals the one-dimensional subspace of constant functions. -/
theorem range_proj_eq_span_one (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    LinearMap.range P.toLinearMap = Submodule.span ℝ {(1 : C(S, ℝ))} := by
  refine le_antisymm ?_
    (by rw [Submodule.span_singleton_le_iff_mem]; exact ⟨1, has.proj_apply_one⟩)
  rintro _ ⟨f, rfl⟩; obtain ⟨a, ha⟩ := has.exists_apply_eq_smul_one f
  rw [ContinuousLinearMap.coe_coe, ha]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton (1 : C(S, ℝ))))
/-- `P` fixes every element in its range. -/
theorem proj_eq_self_of_mem_range (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    {f : C(S, ℝ)} (hf : f ∈ LinearMap.range P.toLinearMap) : P f = f :=
  limitProjection_eq_self_of_mem_range has.tendsto_realOperator_limit hf

private lemma tendsto_nad_apply (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) (x₀ : S) : Tendsto (fun ε : ℝ ↦ nad_eps ε j x₀) (𝓝[>] 0) (𝓝 (ρ j)) :=
  by simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] using
    ((ContinuousMap.evalCLM ℝ x₀).continuous.tendsto (ρ j • (1 : C(S, ℝ)))).comp
      (has.tendsto_nad j)

/-- On nonempty `S`, each limit exit weight `ρ j` is nonnegative. -/
theorem rho_nonneg [Nonempty S] (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) : 0 ≤ ρ j := ge_of_tendsto (tendsto_nad_apply has j (Classical.arbitrary S))
  (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ hε ↦
    ((has.isFellerBoundaryFamily hε).isExcessive j).nonneg _)
/-- On nonempty `S`, each limit exit weight `ρ j` satisfies `ρ j ≤ 1`. -/
theorem rho_le_one [Nonempty S] (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) : ρ j ≤ 1 := le_of_tendsto (tendsto_nad_apply has j (Classical.arbitrary S))
  (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ hε ↦
    ((has.isFellerBoundaryFamily hε).isExcessive j).le_one _)
/-- On nonempty `S`, the limit exit weights satisfy `∑ j, ρ j = 1`. -/
theorem sum_rho_eq_one [Nonempty S] (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    ∑ j : Fin κ, ρ j = 1 := by
  let x₀ : S := Classical.arbitrary S
  have hsum : ∀ s : Finset (Fin κ),
      Tendsto (fun ε : ℝ ↦ ∑ j ∈ s, nad_eps ε j x₀) (𝓝[>] 0) (𝓝 (∑ j ∈ s, ρ j)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (tendsto_nad_apply has a x₀).add ih
  refine tendsto_nhds_unique (hsum Finset.univ) (tendsto_const_nhds.congr'
    (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
      simpa only [ContinuousMap.sum_apply, ContinuousMap.one_apply] using
        (congrArg (fun g : C(S, ℝ) ↦ g x₀) (has.isFellerBoundaryFamily hε).sum_eq_one).symm))
/-- Factoring formula `P f = projFunctional P f • 1` on nonempty `S`. -/
theorem apply_eq_projFunctional_smul_one [Nonempty S]
    (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) (f : C(S, ℝ)) :
    P f = projFunctional P f • (1 : C(S, ℝ)) := by
  obtain ⟨a, ha⟩ := has.exists_apply_eq_smul_one f; simp [projFunctional_apply, ha]
/-- Positivity of `projFunctional P`. -/
theorem projFunctional_nonneg [Nonempty S]
    (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) {f : C(S, ℝ)} (hf : 0 ≤ f) :
    0 ≤ projFunctional P f := has.proj_isNonnegativeOp.apply_apply_nonneg hf _
/-- Normalization `projFunctional P 1 = 1` from conservativity of `S₀`. -/
theorem projFunctional_one [Nonempty S]
    (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) : projFunctional P 1 = 1 := by
  rw [projFunctional_apply, has.proj_apply_one, ContinuousMap.one_apply]
/-- Contraction bound `‖projFunctional P‖ ≤ 1`. -/
theorem norm_projFunctional_le_one [Nonempty S]
    (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) : ‖projFunctional P‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, projFunctional_apply]
    exact le_trans (by simpa only [Real.norm_eq_abs] using (P f).norm_coe_le_norm _)
      ((P.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) has.norm_proj_le_one))
/-- Existence and uniqueness of the positive normalized functional `F_P : C(S, ℝ) →L[ℝ] ℝ`
representing `P` via `P f = F_P f • 1`. -/
theorem functional [Nonempty S] (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    ∃! F_P : C(S, ℝ) →L[ℝ] ℝ, (∀ f : C(S, ℝ), P f = F_P f • (1 : C(S, ℝ))) ∧
      (∀ f : C(S, ℝ), 0 ≤ f → 0 ≤ F_P f) ∧ F_P 1 = 1 ∧ ‖F_P‖ ≤ 1 :=
  ⟨projFunctional P, ⟨has.apply_eq_projFunctional_smul_one, fun _ ↦ has.projFunctional_nonneg,
    has.projFunctional_one, has.norm_projFunctional_le_one⟩, fun G ⟨hG, _⟩ ↦
      ContinuousLinearMap.ext fun f ↦ by
        simpa only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using
          congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S))
            ((hG f).symm.trans (has.apply_eq_projFunctional_smul_one f))⟩

/-- **Equation `\eqref{asp:1}` (rescaled form)**: for `j : Fin κ` and `lam > 0`, the exit law of
`(T_eps ε).rescale ε⁻¹.toNNReal` attached to `nad_eps ε j` converges to
`(ρ j * γ / (lam + γ)) • 1` as `ε → 0⁺`. -/
theorem tendsto_excessiveExitLaw (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) {lam : ℝ} (hlam : 0 < lam) : Tendsto (fun ε : ℝ ↦
      excessiveExitLaw ((T_eps ε).rescale ε⁻¹.toNNReal).resolventFun (nad_eps ε j) lam)
      (𝓝[>] 0) (𝓝 ((ρ j * γ / (lam + γ)) • (1 : C(S, ℝ)))) := by
  have hlamγ : lam + γ ≠ 0 := (add_pos hlam has.gamma_pos).ne'
  have hRf₀ : Tendsto (fun ε : ℝ ↦ ((ε * lam) • (T_eps ε).resolventFun (ε * lam))
      (ρ j • (1 : C(S, ℝ)))) (𝓝[>] 0) (𝓝 ((ρ j * lam / (lam + γ)) • (1 : C(S, ℝ)))) := by
    have ht := (has.tendsto_accel_resolventFun (ρ j • (1 : C(S, ℝ))) hlam).const_smul lam
    have hlim : lam • (lam + γ)⁻¹ • P (ρ j • (1 : C(S, ℝ))) =
        (ρ j * lam / (lam + γ)) • (1 : C(S, ℝ)) := by
      rw [map_smul, has.proj_apply_one, smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
    rw [hlim] at ht; exact ht.congr fun ε ↦ by rw [smul_apply, smul_smul, mul_comm lam ε]
  have hprod := tendsto_clm_apply_of_norm_le_one
    (fun ε hε ↦ (has.isFellerResolvent hε).norm_smul_le_one (mul_pos hε.1 hlam))
    (has.tendsto_nad j) hRf₀
  have hlim_eq : ρ j • (1 : C(S, ℝ)) - (ρ j * lam / (lam + γ)) • (1 : C(S, ℝ)) =
      (ρ j * γ / (lam + γ)) • (1 : C(S, ℝ)) := by rw [← sub_smul]; congr 1; field_simp; ring
  rw [← hlim_eq]
  refine ((has.tendsto_nad j).sub hprod).congr' (Eventually.mono self_mem_nhdsWithin
    fun ε (hε : 0 < ε) ↦ by
      dsimp only
      rw [excessiveExitLaw_rescale_toNNReal_inv (T_eps ε) hε hlam (nad_eps ε j),
        excessiveExitLaw_def, smul_apply])

/-- **Equation `\eqref{asp:1}` (unrescaled resolvent form at `ε * lam`)**. -/
theorem tendsto_excessiveExitLaw_mul (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ excessiveExitLaw (T_eps ε).resolventFun (nad_eps ε j) (ε * lam))
      (𝓝[>] 0) (𝓝 ((ρ j * γ / (lam + γ)) • (1 : C(S, ℝ)))) :=
  (has.tendsto_excessiveExitLaw j hlam).congr' (Eventually.mono self_mem_nhdsWithin
    fun ε (hε : 0 < ε) ↦ excessiveExitLaw_rescale_toNNReal_inv (T_eps ε) hε hlam (nad_eps ε j))

end IsAsymptoticallySplittable

end DerivedProperties

/-! ### 4. Section 9.3: Single-space Kurtz limit and Step 3 exit-law vanishing -/

section KurtzAndStep3

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

namespace IsAsymptoticallySplittable

variable {κ : ℕ} {T_eps : ℝ → ContractionSemigroup C(S, ℝ)} {nad_eps : ℝ → Fin κ → C(S, ℝ)}
  {S₀ : ContractionSemigroup C(S, ℝ)} {P : C(S, ℝ) →L[ℝ] C(S, ℝ)} {γ : ℝ} {ρ : Fin κ → ℝ}

/-- **Single-space Kurtz singular convergence (Section 9.3, ll. 1482–1484)**:
`((T_eps ε).rescale ε⁻¹.toNNReal).realOperator t f → Real.exp (-γ * t) • P f` pointwise for
`t > 0`, uniformly on compact `K ⊆ (0, ∞)`, and uniformly on compact `K ⊆ [0, ∞)` for
`f ∈ range P`. -/
theorem tendsto_kurtz_single (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ) :
    (∀ t : ℝ, 0 < t → ∀ f : C(S, ℝ), Tendsto (fun ε : ℝ ↦
      ((T_eps ε).rescale ε⁻¹.toNNReal).realOperator t f) (𝓝[>] 0) (𝓝 (Real.exp (-γ * t) • P f))) ∧
    (∀ (f : C(S, ℝ)) {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε t : ℝ) ↦ ((T_eps ε).rescale ε⁻¹.toNNReal).realOperator t f)
        (fun t : ℝ ↦ Real.exp (-γ * t) • P f) (𝓝[>] 0) K) ∧
    (∀ {f : C(S, ℝ)}, f ∈ LinearMap.range P.toLinearMap → ∀ {K : Set ℝ},
      K ⊆ Set.Ici (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε t : ℝ) ↦ ((T_eps ε).rescale ε⁻¹.toNNReal).realOperator t f)
        (fun t : ℝ ↦ Real.exp (-γ * t) • f) (𝓝[>] 0) K) := by
  let E₀ := LinearMap.range P.toLinearMap
  have : CompleteSpace E₀ :=
    (isClosed_range_limitProjection has.tendsto_realOperator_limit).completeSpace_coe
  let B : E₀ →L[ℝ] E₀ := (-γ) • ContinuousLinearMap.id ℝ E₀
  let R_B : E₀ →L[ℝ] E₀ := (1 + γ)⁻¹ • ContinuousLinearMap.id ℝ E₀
  have h1γ : 1 + γ ≠ 0 := (add_pos one_pos has.gamma_pos).ne'
  have hid : ((1 : ℝ) • ContinuousLinearMap.id ℝ E₀ - B) =
      (1 + γ) • ContinuousLinearMap.id ℝ E₀ := by ext x a; simp [B]; ring
  have hright : ((1 : ℝ) • ContinuousLinearMap.id ℝ E₀ - B).comp R_B =
      ContinuousLinearMap.id ℝ E₀ := by
    rw [hid, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  have hleft : R_B.comp ((1 : ℝ) • ContinuousLinearMap.id ℝ E₀ - B) =
      ContinuousLinearMap.id ℝ E₀ := by
    rw [hid, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, smul_smul, mul_inv_cancel₀ h1γ, one_smul]
  have hres₀ : ∀ f : C(S, ℝ), Tendsto (fun ε : ℝ ↦
      ε⁻¹ • ((T_eps ε).rescale ε⁻¹.toNNReal).resolventFun (1 / ε) f) (𝓝[>] 0)
      (𝓝 (S₀.resolventFun 1 f)) := fun f ↦ (has.tendsto_resolventFun f one_pos).congr'
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only
      rw [resolventFun_rescale_toNNReal_inv (T_eps ε) hε (div_pos one_pos hε), smul_apply,
        smul_smul, mul_div_cancel₀ 1 hε.ne', inv_mul_cancel₀ hε.ne', one_smul])
  have hexp_eq : ∀ (t : ℝ) (u : E₀),
      ((NormedSpace.exp (t • B) u : E₀) : C(S, ℝ)) = Real.exp (-γ * t) • (u : C(S, ℝ)) := by
    intro t u
    have hBu : (t • B) u = (-γ * t) • u := by
      rw [smul_apply]; dsimp only [B]
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_comm t (-γ)]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • B) hBu, ← Real.exp_eq_exp_ℝ]; rfl
  obtain ⟨hpt, hIoi, hIci⟩ := kurtz_contraction_ofBounded has.tendsto_realOperator_limit
    one_pos hres₀ B R_B one_pos hright hleft
    fun f ↦ has.tendsto_resolventFun_rescale_inv f one_pos
  exact ⟨fun t ht f ↦ by simpa only [hexp_eq t ⟨P f, f, rfl⟩] using hpt t ht f,
    fun f K hK_pos hK ↦ (hIoi f hK_pos hK).congr_right fun t _ ↦ hexp_eq t ⟨P f, f, rfl⟩,
    fun {f} hf K hK0 hK ↦ (hIci hf hK0 hK).congr_right fun t _ ↦ hexp_eq t ⟨f, hf⟩⟩

/-- **Section 9.3, Step 3 (unscaled form, ll. 1592–1597)**: for fixed `lam > 0` and `j : Fin κ`,
`excessiveExitLaw (T_eps ε).resolventFun (nad_eps ε j) lam → 0` as `ε → 0⁺`. -/
theorem tendsto_excessiveExitLaw_unscaled
    (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) {lam : ℝ} (hlam : 0 < lam) : Tendsto (fun ε : ℝ ↦
      excessiveExitLaw (T_eps ε).resolventFun (nad_eps ε j) lam) (𝓝[>] 0) (𝓝 0) := by
  have hcons : lam • S₀.resolventFun lam (ρ j • (1 : C(S, ℝ))) = ρ j • (1 : C(S, ℝ)) := by
    rw [map_smul, smul_comm,
      (isConservative_iff_isConservative_resolventFun S₀).mp has.isConservative_limit lam hlam]
  have hRf₀ : Tendsto (fun ε : ℝ ↦ (lam • (T_eps ε).resolventFun lam) (ρ j • (1 : C(S, ℝ))))
      (𝓝[>] 0) (𝓝 (ρ j • (1 : C(S, ℝ)))) := by
    have ht := (has.tendsto_resolventFun (ρ j • (1 : C(S, ℝ))) hlam).const_smul lam
    rw [hcons] at ht; exact ht.congr fun ε ↦ (smul_apply _ _ _).symm
  have hprod := tendsto_clm_apply_of_norm_le_one
    (fun ε hε ↦ (has.isFellerResolvent hε).norm_smul_le_one hlam) (has.tendsto_nad j) hRf₀
  simpa only [sub_self, excessiveExitLaw_def, smul_apply] using (has.tendsto_nad j).sub hprod

/-- **Section 9.3, Step 3 (`ℓ_{λ/ε, ε} → 0`, ll. 1592–1597)**: for `lam > 0` and `j : Fin κ`,
`excessiveExitLaw ((T_eps ε).rescale ε⁻¹.toNNReal).resolventFun (nad_eps ε j) (lam / ε) → 0`. -/
theorem tendsto_excessiveExitLaw_div (has : IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ)
    (j : Fin κ) {lam : ℝ} (hlam : 0 < lam) : Tendsto (fun ε : ℝ ↦
      excessiveExitLaw ((T_eps ε).rescale ε⁻¹.toNNReal).resolventFun (nad_eps ε j) (lam / ε))
      (𝓝[>] 0) (𝓝 0) :=
  (has.tendsto_excessiveExitLaw_unscaled j hlam).congr' (Eventually.mono self_mem_nhdsWithin
    fun ε (hε : 0 < ε) ↦ by
      dsimp only
      rw [excessiveExitLaw_rescale_toNNReal_inv (T_eps ε) hε (div_pos hlam hε) (nad_eps ε j),
        mul_div_cancel₀ lam hε.ne'])

end IsAsymptoticallySplittable

end KurtzAndStep3

/-! ### 5. Non-vacuity witness on `C(Bool, ℝ)` -/

section Witness

private def dampedSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ContractionSemigroup X) (a : ℝ≥0) : ContractionSemigroup X where
  toFun t := Real.exp (-(a : ℝ) * (t : ℝ)) • S t
  map_zero' := by
    ext x; rw [smul_apply, NNReal.coe_zero, mul_zero, Real.exp_zero, one_smul,
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      S.toStronglyContinuousSemigroup.map_zero, ContinuousLinearMap.id_apply]
  map_add' s t := by
    ext x; rw [smul_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_apply, map_smul,
      smul_smul, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply S (s + t),
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply S s,
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply S t,
      S.toStronglyContinuousSemigroup.map_add_apply, ← Real.exp_add, NNReal.coe_add]
    congr 2; ring
  continuousAt_zero' x := by
    have hexp : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(a : ℝ) * (t : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    simpa only [ContinuousAt, ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      smul_apply] using Filter.Tendsto.smul (hexp.continuousAt (x := 0)) (S.continuousAt_zero x)
  contracting t := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_mul (a : ℝ) (t : ℝ) ▸ neg_nonpos.mpr
        (mul_nonneg a.coe_nonneg t.coe_nonneg)))).trans (S.contracting t)

private lemma resolventFun_dampedSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : ContractionSemigroup X) (a : ℝ≥0) {lam : ℝ} (hlam : 0 < lam)
    (x : X) : (dampedSemigroup S a).resolventFun lam x = S.resolventFun (lam + (a : ℝ)) x := by
  have hlam_a : 0 < lam + (a : ℝ) := add_pos_of_pos_of_nonneg hlam a.coe_nonneg
  rw [ContractionSemigroup.resolventFun_eq,
    (dampedSemigroup S a).toStronglyContinuousSemigroup.resolventFun_apply
      (dampedSemigroup S a).hasGrowthBound hlam x, ContractionSemigroup.resolventFun_eq,
    S.toStronglyContinuousSemigroup.resolventFun_apply S.hasGrowthBound hlam_a x]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  change Real.exp (-(lam * t)) • (Real.exp (-(a : ℝ) * (t.toNNReal : ℝ)) • S t.toNNReal x) =
    Real.exp (-((lam + (a : ℝ)) * t)) • S t.toNNReal x
  rw [Real.coe_toNNReal t ht.le, smul_smul, ← Real.exp_add]; congr 2; ring

private def boolProj : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((f true + f false) / 2) • (1 : C(Bool, ℝ))
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring } 1 fun f ↦ by
    rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]; intro b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht : |f true| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm true
    have hf : |f false| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm false
    linarith [abs_add_le (f true) (f false)]

/-- **Non-vacuity witness on `Bool`**: the killed two-state Markov flip semigroup with `κ = 2`
exit points (`ρ = ![1 / 3, 2 / 3]`, `γ = 1`) satisfies `IsAsymptoticallySplittable` with a
non-scalar limit semigroup `S₀` and proper rank-one limit projection `boolProj`. -/
theorem exists_isAsymptoticallySplittable_bool_witness :
    ∃ (T_eps : ℝ → ContractionSemigroup C(Bool, ℝ)) (nad_eps : ℝ → Fin 2 → C(Bool, ℝ))
      (S₀ : ContractionSemigroup C(Bool, ℝ)) (P : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ))
      (γ : ℝ) (ρ : Fin 2 → ℝ), IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ ∧
      S₀ ≠ ContractionSemigroup.id C(Bool, ℝ) ∧ ⊥ < LinearMap.range P.toLinearMap ∧
      LinearMap.range P.toLinearMap < ⊤ := by
  obtain ⟨S₀, hS₀_feller, hS₀_gen, hS₀_cons, hS₀_ne⟩ :=
    exists_boolFlip_conservative_fellerSemigroupC
  let B_flip : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun b ↦ f (!b) - f b, continuous_of_discreteTopology⟩
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring } 2 fun f ↦ by
    rw [ContinuousMap.norm_le_iff_abs_le (mul_nonneg (by norm_num) (norm_nonneg f))]; intro b
    have h1 : |f (!b)| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (!b)
    have h2 : |f b| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm b
    change |f (!b) - f b| ≤ 2 * ‖f‖; exact (abs_sub _ _).trans (by linarith)
  have hS₀_eq : S₀.toStronglyContinuousSemigroup = StronglyContinuousSemigroup.ofBounded B_flip :=
    StronglyContinuousSemigroup.eq_of_generator_eq (by
      rw [hS₀_gen, StronglyContinuousSemigroup.ofBounded_generator]
      exact LinearPMap.ext Semigroups.twoStateFlipGenerator_domain fun _ _ _ ↦
        ContinuousMap.ext fun _ ↦ by rw [Semigroups.twoStateFlipGenerator_apply]; rfl)
  have hB_proj (f : C(Bool, ℝ)) : B_flip (boolProj f) = 0 := by ext b; simp [B_flip, boolProj]
  have hB_orth (f : C(Bool, ℝ)) : B_flip (f - boolProj f) = (-2 : ℝ) • (f - boolProj f) := by
    ext b; cases b <;> simp [B_flip, boolProj] <;> ring
  have hS₀_real (t : ℝ) (f : C(Bool, ℝ)) (ht : 0 ≤ t) :
      S₀.realOperator t f = boolProj f + Real.exp (-2 * t) • (f - boolProj f) := by
    rw [hS₀_eq, StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg B_flip ht]
    conv_lhs => rw [(add_sub_cancel (boolProj f) f).symm]
    rw [map_add, ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • B_flip)
        (by rw [smul_apply, hB_proj f, smul_zero, zero_smul]), ← Real.exp_eq_exp_ℝ, Real.exp_zero,
      one_smul, ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • B_flip)
        (by rw [smul_apply, hB_orth f, smul_smul, mul_comm t (-2)]), ← Real.exp_eq_exp_ℝ]
  have hS₀_res {μ : ℝ} (hμ : 0 < μ) (f : C(Bool, ℝ)) :
      S₀.resolventFun μ f = μ⁻¹ • boolProj f + (μ + 2)⁻¹ • (f - boolProj f) := by
    let R₀ := μ⁻¹ • boolProj f + (μ + 2)⁻¹ • (f - boolProj f)
    have hmem2 : R₀ ∈ boolFlipGenerator.domain :=
      Semigroups.twoStateFlipGenerator_domain ▸ Submodule.mem_top
    have hmem : R₀ ∈ S₀.toStronglyContinuousSemigroup.generator.domain := by
      rw [hS₀_gen]; exact hmem2
    have hgen_eq : S₀.toStronglyContinuousSemigroup.generator ⟨R₀, hmem⟩ = B_flip R₀ := by
      have h1 := (LinearPMap.ext_iff.mp hS₀_gen).2 (x := R₀) (hf := hmem) (hg := hmem2)
      rw [h1]; ext b
      change Semigroups.twoStateFlipGenerator ⟨R₀, hmem2⟩ b = B_flip R₀ b
      rw [Semigroups.twoStateFlipGenerator_apply]; rfl
    have heq : μ • R₀ - S₀.toStronglyContinuousSemigroup.generator ⟨R₀, hmem⟩ = f := by
      rw [hgen_eq]; have hμ2 : μ + 2 ≠ 0 := by linarith
      ext b; cases b <;> simp [R₀, B_flip, boolProj] <;> field_simp <;> ring
    have hleft : S₀.resolvent μ hμ
        (μ • R₀ - S₀.toStronglyContinuousSemigroup.generator ⟨R₀, hmem⟩) = R₀ :=
      S₀.resolventLeftInv μ hμ ⟨R₀, by rwa [← S₀.toStronglyContinuousSemigroup.generator_domain]⟩
    rw [heq] at hleft; rw [S₀.resolventFun_of_pos hμ, hleft]
  let T_eps : ℝ → ContractionSemigroup C(Bool, ℝ) := fun ε ↦ dampedSemigroup S₀ ε.toNNReal
  let ρ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let nad_eps : ℝ → Fin 2 → C(Bool, ℝ) := fun _ j ↦ ρ j • (1 : C(Bool, ℝ))
  have hP1 : boolProj (1 : C(Bool, ℝ)) = 1 := by ext b; simp [boolProj]
  have hT_feller (ε : ℝ) : IsFellerSemigroupC (T_eps ε) := isFellerSemigroupC_iff.mpr fun t f hf ↦
    ContinuousMap.zero_le_iff.mpr fun b ↦
      mul_nonneg (Real.exp_pos _).le ((hS₀_feller.isNonnegativeOp t).apply_apply_nonneg hf b)
  have hT_res {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (f : C(Bool, ℝ)) :
      (T_eps ε).resolventFun lam f =
        (lam + ε)⁻¹ • boolProj f + (lam + ε + 2)⁻¹ • (f - boolProj f) := by
    rw [resolventFun_dampedSemigroup S₀ ε.toNNReal hlam f, Real.coe_toNNReal ε hε.le,
      hS₀_res (add_pos hlam hε)]
  have hT_res1 {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
      (T_eps ε).resolventFun lam 1 = (lam + ε)⁻¹ • (1 : C(Bool, ℝ)) := by
    rw [hT_res hε hlam 1, hP1, sub_self, smul_zero, add_zero]
  have hfb : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IsFellerBoundaryFamily (T_eps ε).resolventFun (nad_eps ε) := fun ε hε ↦ by
    have hR := IsFellerResolvent.of_semigroup (hT_feller ε)
    have hnad_pt (j : Fin 2) (b : Bool) : nad_eps ε j b = ρ j := by simp [nad_eps]
    refine ⟨fun f ⟨lam, hlam, hf⟩ ↦ by_contra fun hne ↦ ?_, fun j ↦ ?_, fun j ↦ ⟨1, one_pos, ?_⟩,
      by ext b; rw [Fin.sum_univ_two]; simp [nad_eps, ρ]; norm_num⟩
    · have h1norm : ‖(1 : C(Bool, ℝ))‖ = 1 := le_antisymm ContinuousMap.norm_one_le (by simp)
      have hnorm_op : ‖lam • (T_eps ε).resolventFun lam‖ = lam * (lam + ε)⁻¹ := by
        rw [(hR.isNonnegativeOp_smul hlam).opNorm_eq_norm_apply_one, smul_apply,
          hT_res1 hε.1 hlam, smul_smul, norm_smul, Real.norm_of_nonneg
            (mul_nonneg hlam.le (inv_nonneg.mpr (add_pos hlam hε.1).le)), h1norm, mul_one]
      have hlt : lam * (lam + ε)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (add_pos hlam hε.1)]; linarith [hε.1]
      have hle : ‖f‖ ≤ (lam * (lam + ε)⁻¹) * ‖f‖ := by
        simpa only [smul_apply, hf, hnorm_op] using (lam • (T_eps ε).resolventFun lam).le_opNorm f
      nlinarith [norm_pos_iff.mpr hne]
    · have hρ_nn : 0 ≤ ρ j := by fin_cases j <;> norm_num [ρ]
      have hρ_le : ρ j ≤ 1 := by fin_cases j <;> norm_num [ρ]
      refine isExcessive_iff.mpr
        ⟨ContinuousMap.zero_le_iff.mpr fun b ↦ (hnad_pt j b).symm ▸ hρ_nn,
          ContinuousMap.le_one_iff.mpr fun b ↦ (hnad_pt j b).symm ▸ hρ_le,
          fun lam hlam ↦ ContinuousMap.le_def.mpr fun b ↦ ?_⟩
      rw [map_smul, smul_comm, hT_res1 hε.1 hlam, smul_smul]
      simp only [nad_eps, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      rw [mul_assoc]; exact mul_le_of_le_one_right hρ_nn
        (by rw [← div_eq_mul_inv, div_le_one (add_pos hlam hε.1)]; linarith [hε.1])
    · intro heq; rw [map_smul, smul_comm, hT_res1 hε.1 one_pos, smul_smul] at heq
      have hval := congrArg (fun g : C(Bool, ℝ) ↦ g true) heq
      simp only [nad_eps, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
        mul_one] at hval
      fin_cases j <;> simp only [ρ] at hval <;> norm_num at hval <;> linarith [hε.1]
  have has : IsAsymptoticallySplittable T_eps nad_eps S₀ boolProj 1 ρ := by
    rw [isAsymptoticallySplittable_iff]
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
    refine ⟨fun ε hε ↦ ⟨hT_feller ε, hfb ε hε⟩, fun _ ↦ tendsto_const_nhds, fun f lam hlam ↦ ?_,
      ⟨hS₀_feller, hS₀_cons, fun f ↦ ?_, fun f ↦ ⟨(f true + f false) / 2, rfl⟩⟩,
      ⟨one_pos, fun f lam hlam ↦ ?_⟩⟩
    · rw [hS₀_res hlam f]
      have h1 : Tendsto (fun ε : ℝ ↦ (lam + ε)⁻¹) (𝓝[>] 0) (𝓝 lam⁻¹) := by
        simpa only [add_zero] using (tendsto_const_nhds.add hid).inv₀ (by linarith)
      have h2 : Tendsto (fun ε : ℝ ↦ (lam + ε + 2)⁻¹) (𝓝[>] 0) (𝓝 (lam + 2)⁻¹) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds.add hid).add tendsto_const_nhds).inv₀ (by linarith)
      refine ((h1.smul_const (boolProj f)).add (h2.smul_const (f - boolProj f))).congr'
        (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ (hT_res hε hlam f).symm)
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul, id_eq] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds.add (hexp.smul_const (f - boolProj f))).congr'
          (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht0 ↦ (hS₀_real t f ht0).symm)
    · have h2 : Tendsto (fun ε : ℝ ↦ ε * (ε * lam + ε + 2)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul, zero_add] using
          hid.mul ((((hid.mul_const lam).add hid).add tendsto_const_nhds).inv₀ (by norm_num))
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds.add (h2.smul_const (f - boolProj f))).congr'
          (Eventually.mono (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) fun ε (hε : 0 < ε) ↦ by
            rw [hT_res hε (mul_pos hε hlam) f, smul_add, smul_smul, smul_smul]
            congr 1; congr 1; have hε0 : ε ≠ 0 := hε.ne'; have hl1 : lam + 1 ≠ 0 := by linarith
            field_simp)
  have hbot : ⊥ < LinearMap.range boolProj.toLinearMap := by
    rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]
    exact ⟨1, ⟨1, hP1⟩, fun h0 ↦ by simpa using congrArg (fun g : C(Bool, ℝ) ↦ g true) h0⟩
  have htop : LinearMap.range boolProj.toLinearMap < ⊤ := by
    rw [lt_top_iff_ne_top]; intro heq
    obtain ⟨f, hf⟩ := (heq ▸ Submodule.mem_top : (⟨fun b ↦ if b then 1 else 0,
        continuous_of_discreteTopology⟩ : C(Bool, ℝ)) ∈ LinearMap.range boolProj.toLinearMap)
    have htrue := congrArg (fun g : C(Bool, ℝ) ↦ g true) hf
    have hfalse := congrArg (fun g : C(Bool, ℝ) ↦ g false) hf
    simp [boolProj] at htrue hfalse; linarith
  exact ⟨T_eps, nad_eps, S₀, boolProj, 1, ρ, has, hS₀_ne, hbot, htop⟩

end Witness

end Papers.arxiv_2204_09354

end
