module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junze Zhang, "Complex structures on
   stratified Lie algebras", arXiv:2202.02111v1, https://arxiv.org/abs/2202.02111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02111.StepTwoComplex

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Complex Structures on Step-3 Stratified Lie Algebras

Formalization of Section 3.3 (lines 547–576) of *Complex structures on stratified Lie algebras* by
Junze Zhang (`arXiv:2202.02111v1`, 2022).

## Main declarations

- `Papers.arxiv_2202_02111.comap_mkQ_jInvAscending_le_jInvAscending_succ`,
  `Papers.arxiv_2202_02111.isNilpotentComplex_le_succ_of_quot`: lifting `jInvAscending` across
  a quotient by a `J`-invariant ideal `I ≤ d^1`.
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_three_or_four_of_invt_stratum_three`,
  `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_three_of_lie_map_lcs_one_le`,
  `isNilpotentComplexOfStep_three_iff_lie_map_lcs_one_le_jInvAscending_one`,
  `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_three_iff_lie_map_lcs_one_le_stratum_three`:
  repaired Unlabeled Proposition 3.15 (step `3` or `4`) and exact step-3 criteria under
  `J n_3 = n_3`.
- `Papers.arxiv_2202_02111.step_four_and_jInvDescending_two_eq_of_dim_eight_step_three`:
  Unlabeled Proposition 3.16 — on an 8-dimensional step-3 stratified Lie algebra with
  `2 dim n_3 = dim c_1 = 4`, `J n_3 ≠ n_3`, and `dim z ≤ 3`, `J` is nilpotent of step `4`,
  `n_3` and `J n_3` are disjoint, and `d_2 = n_3 ⊔ J n_3`.

## Source correspondence & errata

- Unlabeled Proposition 3.15 (L549–557): `[J U, J X] - J [J U, X] ∈ n_3` does not force
  `[J c_1, n] ⊆ n_3`; step `4` genuinely occurs when `J n_3 = n_3` (8-dimensional counterexample in
  `StepThreeWitnesses.lean`). Repaired to step `3` or `4`, with step `3` iff `[J c_1, L] ≤ d^1`.
- Unlabeled Proposition 3.16 (L560–575): proved unconditionally under standard Lean axioms
  (bypassing both the external 8-dimensional classification citation and the invalid deduction
  `[J V, X] + J [J V, J X] ∈ n_3 ⊕ J n_3` at L573).
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

/-! ### 1. Quotient Lifting for `jInvAscending` and Quotient Lower Central Series -/

section QuotientLifting

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma comp_self_apply {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    J (J x) = -x := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x

/-- `c_n(L ⧸ I)` equals the image of `c_n(L)` under `I.mkQ`. -/
theorem lowerCentralSeries_quot_toSubmodule (I : LieIdeal ℝ L) (n : ℕ) :
    (lowerCentralSeries ℝ (L ⧸ I) (L ⧸ I) n).toSubmodule =
      (lowerCentralSeries ℝ L L n).toSubmodule.map (I.mkQ : L →ₗ[ℝ] L ⧸ I) := by
  rw [← LieIdeal.lowerCentralSeries_map_eq n I.surjective_mkQ,
    LieIdeal.coe_map_of_surjective I.surjective_mkQ]

/-- On a step-3 nilpotent Lie algebra, `c_2 ≤ center`. -/
theorem lcs_two_le_center_of_step_three (hk : IsNilpotentOfStep ℝ L 3) :
    lowerCentralSeries ℝ L L 2 ≤ LieAlgebra.center ℝ L := by
  have hc3 := ((isNilpotentOfStep_iff ℝ L 3).mp hk).2.1
  intro z hz
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  have hmem : ⁅x, z⁆ ∈ lowerCentralSeries ℝ L L 3 :=
    lowerCentralSeries_succ ℝ L L 2 ▸ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz
  rwa [hc3, LieSubmodule.mem_bot] at hmem

/-- Quotienting a step-3 nilpotent Lie algebra `L` by `c_2` yields a step-2 nilpotent Lie
algebra. -/
theorem isNilpotentOfStep_two_quot_lcs_two (hk : IsNilpotentOfStep ℝ L 3) :
    IsNilpotentOfStep ℝ (L ⧸ lowerCentralSeries ℝ L L 2) 2 := by
  obtain ⟨_, hc3, hc2_ne⟩ := (isNilpotentOfStep_iff ℝ L 3).mp hk
  let I : LieIdeal ℝ L := lowerCentralSeries ℝ L L 2
  refine (isNilpotentOfStep_iff ℝ (L ⧸ I) 2).mpr ⟨by omega, ?_, fun hbot ↦ hc2_ne ?_⟩
  · apply LieSubmodule.toSubmodule_injective
    rw [lowerCentralSeries_quot_toSubmodule I 2, LieSubmodule.bot_toSubmodule, eq_bot_iff,
      Submodule.map_le_iff_le_comap]
    exact fun x hx ↦ (LieIdeal.mkQ_eq_zero (I := I)).mpr hx
  · have hc1_le : lowerCentralSeries ℝ L L 1 ≤ I := fun x hx ↦ by
      have hmem : I.mkQ x ∈ lowerCentralSeries ℝ (L ⧸ I) (L ⧸ I) 1 := by
        change I.mkQ x ∈ (lowerCentralSeries ℝ (L ⧸ I) (L ⧸ I) 1).toSubmodule
        rw [lowerCentralSeries_quot_toSubmodule I 1]; exact Submodule.mem_map_of_mem hx
      rwa [hbot, LieSubmodule.mem_bot, LieIdeal.mkQ_eq_zero] at hmem
    rw [eq_bot_iff, lowerCentralSeries_succ]
    exact (LieSubmodule.mono_lie_right (⊤ : LieIdeal ℝ L) hc1_le).trans
      ((lowerCentralSeries_succ ℝ L L 2).symm.trans hc3).le

/-- Lifting `jInvAscending` from `L ⧸ I`: if `I ≤ d^1` is `J`-invariant, then the preimage of
`d^m(L ⧸ I)` lies in `d^{m + 1}(L)`. -/
theorem comap_mkQ_jInvAscending_le_jInvAscending_succ {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (I : LieIdeal ℝ L) (hI : I.toSubmodule ∈ Module.End.invtSubmodule J)
    (hI_le : I ≤ jInvAscending hJ 1) (m : ℕ) :
    LieIdeal.comap I.mkQ (jInvAscending (isComplexLieStructure_quotientEnd hJ I hI) m) ≤
      jInvAscending hJ (m + 1) := by
  induction m with
  | zero =>
    intro x hx
    rw [LieIdeal.mem_comap, jInvAscending_zero, LieSubmodule.mem_bot, LieIdeal.mkQ_eq_zero] at hx
    exact hI_le hx
  | succ m ih =>
    intro x hx
    rw [LieIdeal.mem_comap, mem_jInvAscending_succ_iff] at hx
    rw [mem_jInvAscending_succ_iff]
    intro y
    obtain ⟨h1, h2⟩ := hx (I.mkQ y)
    exact ⟨ih (by rwa [LieIdeal.mem_comap, LieHom.map_lie]),
      ih (by rwa [LieIdeal.mem_comap, LieHom.map_lie, ← quotientEnd_mkQ J I hI x])⟩

/-- If `I ≤ d^1` is `J`-invariant and `d^m(L ⧸ I) = ⊤`, then `d^{m + 1}(L) = ⊤`. -/
theorem jInvAscending_succ_eq_top_of_quot {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (I : LieIdeal ℝ L) (hI : I.toSubmodule ∈ Module.End.invtSubmodule J)
    (hI_le : I ≤ jInvAscending hJ 1) {m : ℕ}
    (htop : jInvAscending (isComplexLieStructure_quotientEnd hJ I hI) m = ⊤) :
    jInvAscending hJ (m + 1) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ comap_mkQ_jInvAscending_le_jInvAscending_succ hJ I hI hI_le m
    (by rw [LieIdeal.mem_comap, htop]; trivial)

/-- On a nontrivial Lie algebra, `d^n = ⊤` implies `J` is nilpotent of some step `j₀ ≤ n`. -/
theorem exists_isNilpotentComplexOfStep_le_of_jInvAscending_eq_top [Nontrivial L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {n : ℕ} (htop : jInvAscending hJ n = ⊤) :
    ∃ j₀ ≤ n, IsNilpotentComplexOfStep hJ j₀ := by
  classical
  have hex : ∃ m : ℕ, jInvAscending hJ m = ⊤ := ⟨n, htop⟩
  let j₀ := Nat.find hex
  have hj₀_top : jInvAscending hJ j₀ = ⊤ := Nat.find_spec hex
  have hj₀_pos : 1 ≤ j₀ := Nat.pos_of_ne_zero fun h0 ↦
    bot_ne_top (by rwa [h0, jInvAscending_zero] at hj₀_top)
  exact ⟨j₀, Nat.find_min' hex htop, (isNilpotentComplexOfStep_iff hJ j₀).mpr
    ⟨hj₀_pos, hj₀_top, Nat.find_min hex (Nat.sub_lt hj₀_pos Nat.one_pos)⟩⟩

/-- If `I ≤ d^1` is `J`-invariant and `quotientEnd J I hI` has step `m`, then `d^{m + 1}(L) = ⊤`
and `J` is nilpotent of some step `j₀ ≤ m + 1`. -/
theorem isNilpotentComplex_le_succ_of_quot [Nontrivial L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (I : LieIdeal ℝ L) (hI : I.toSubmodule ∈ Module.End.invtSubmodule J)
    (hI_le : I ≤ jInvAscending hJ 1) {m : ℕ}
    (hm : IsNilpotentComplexOfStep (isComplexLieStructure_quotientEnd hJ I hI) m) :
    jInvAscending hJ (m + 1) = ⊤ ∧ ∃ j₀ ≤ m + 1, IsNilpotentComplexOfStep hJ j₀ := by
  have htop := jInvAscending_succ_eq_top_of_quot hJ I hI hI_le
    ((isNilpotentComplexOfStep_iff _ m).mp hm).2.1
  exact ⟨htop, exists_isNilpotentComplexOfStep_le_of_jInvAscending_eq_top hJ htop⟩

end QuotientLifting

/-! ### 2. Step-3 Stratified Lie Algebras with `J`-Invariant Top Stratum (Prop. 3.15) -/

section StepThreeInvtTopStratum

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma lieBracketSpan_lcs_one_top_eq_stratum_three {𝒱 : ℕ → Submodule ℝ L}
    [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3) :
    Submodule.lieBracketSpan (lowerCentralSeries ℝ L L 1).toSubmodule ⊤ = 𝒱 3 := by
  rw [← lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱, show 3 - 1 = 2 from rfl,
    lowerCentralSeries_succ ℝ L L 1, LieSubmodule.lie_comm]
  refine le_antisymm (Submodule.lieBracketSpan_le.mpr fun x hx y _ ↦
    LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top y)) ?_
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, hx, y, -, rfl⟩
  exact Submodule.lie_mem_lieBracketSpan hx trivial

/-- On a step-3 stratified Lie algebra, `(pSeries J 2).toSubmodule = 𝒱 3 ⊔ [J c_1, ⊤]`. -/
theorem pSeries_two_toSubmodule_of_step_three {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱]
    (h𝒱 : IsStepStratification 𝒱 3) (J : Module.End ℝ L) :
    (pSeries J 2).toSubmodule =
      𝒱 3 ⊔ Submodule.lieBracketSpan ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) ⊤ := by
  rw [pSeries_succ_toSubmodule, pSeries_one_eq_lowerCentralSeries_one,
    lieBracketSpan_lcs_one_top_eq_stratum_three h𝒱]

/-- If `L` is step-3 stratified and a complex structure `J` preserves the top stratum `𝒱 3`, then
`J` is nilpotent of step `3` or `4` (both steps occur on concrete algebras). -/
theorem isNilpotentComplexOfStep_three_or_four_of_invt_stratum_three
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (h3 : 𝒱 3 ∈ Module.End.invtSubmodule J) :
    IsNilpotentComplexOfStep hJ 3 ∨ IsNilpotentComplexOfStep hJ 4 := by
  have hk : IsNilpotentOfStep ℝ L 3 := isNilpotentOfStep_of_isStepStratification h𝒱
  have := nontrivial_of_isNilpotentOfStep hk
  let I : LieIdeal ℝ L := lowerCentralSeries ℝ L L 2
  have hI_inv : I.toSubmodule ∈ Module.End.invtSubmodule J :=
    (lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱).symm ▸ h3
  have hI_le : I ≤ jInvAscending hJ 1 :=
    le_jInvAscending_one_of_invt_le_center hJ (lcs_two_le_center_of_step_three hk) hI_inv
  have hstep_q := isNilpotentComplexOfStep_two_or_three_of_step_two
    (isNilpotentOfStep_two_quot_lcs_two hk) (isComplexLieStructure_quotientEnd hJ I hI_inv)
  have hex : ∃ j₀ ≤ 4, IsNilpotentComplexOfStep hJ j₀ := by
    rcases hstep_q with hq2 | hq3
    · obtain ⟨j₀, hj₀_le, hj₀⟩ := (isNilpotentComplex_le_succ_of_quot hJ I hI_inv hI_le hq2).2
      exact ⟨j₀, by omega, hj₀⟩
    · exact (isNilpotentComplex_le_succ_of_quot hJ I hI_inv hI_le hq3).2
  obtain ⟨j₀, hj₀_le, hj₀⟩ := hex
  have h3_le : 3 ≤ j₀ := step_le_complexStep hk hJ hj₀
  rcases (by omega : j₀ = 3 ∨ j₀ = 4) with rfl | rfl
  · exact Or.inl hj₀
  · exact Or.inr hj₀

/-- Exact step-3 criterion under `J (𝒱 3) = 𝒱 3`: `J` is nilpotent of step `3` iff
`[J c_1, L] ≤ d^1`. -/
theorem isNilpotentComplexOfStep_three_iff_lie_map_lcs_one_le_jInvAscending_one
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (h3 : 𝒱 3 ∈ Module.End.invtSubmodule J) :
    IsNilpotentComplexOfStep hJ 3 ↔
      Submodule.lieBracketSpan ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) ⊤ ≤
        (jInvAscending hJ 1).toSubmodule := by
  have hk : IsNilpotentOfStep ℝ L 3 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hc2_eq := lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱
  have hp2_eq := pSeries_two_toSubmodule_of_step_three h𝒱 J
  have hp2_ne : pSeries J 2 ≠ ⊥ := fun hbot ↦ (isStepStratification_iff.mp h𝒱).2.1
    (eq_bot_iff.mpr (by
      rw [← LieSubmodule.bot_toSubmodule (R := ℝ) (L := L) (M := L), ← hbot, hp2_eq]
      exact le_sup_left))
  have hv3_le_d1 := le_jInvAscending_one_of_invt_le_center hJ
    (hc2_eq ▸ lcs_two_le_center_of_step_three hk) h3
  rw [isNilpotentComplexOfStep_iff_pSeries_eq_bot hJ 3, show (3 : ℕ) - 1 = 2 from rfl]
  refine ⟨fun ⟨hp3, _⟩ x hx ↦ ?_, fun hle ↦ ⟨?_, hp2_ne⟩⟩
  · have hxp2 : x ∈ pSeries J 2 := by
      change x ∈ (pSeries J 2).toSubmodule; rw [hp2_eq]; exact Submodule.mem_sup_right hx
    refine (mem_jInvAscending_succ_iff hJ 0 x).mpr fun y ↦ ⟨?_, ?_⟩
    · have hmem : ⁅x, y⁆ ∈ pSeries J 3 :=
        lie_pSeries_le_pSeries_succ J 2 (LieSubmodule.lie_mem_lie hxp2 (LieSubmodule.mem_top y))
      rwa [jInvAscending_zero, ← hp3]
    · have hmem : ⁅J x, y⁆ ∈ (pSeries J 3).toSubmodule :=
        lieBracketSpan_map_pSeries_le_pSeries_succ J 2
          (Submodule.lie_mem_lieBracketSpan (Submodule.mem_map_of_mem hxp2) trivial)
      rw [hp3, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hmem
      simp [jInvAscending_zero, hmem]
  · have hp2_le_d1 : (pSeries J 2).toSubmodule ≤ (jInvAscending hJ 1).toSubmodule :=
      hp2_eq ▸ sup_le hv3_le_d1 hle
    apply LieSubmodule.toSubmodule_injective
    rw [pSeries_succ_toSubmodule, LieSubmodule.bot_toSubmodule, sup_eq_bot_iff]
    refine ⟨eq_bot_iff.mpr (Submodule.lieBracketSpan_le.mpr fun u hu y _ ↦ ?_),
      eq_bot_iff.mpr (Submodule.lieBracketSpan_le.mpr ?_)⟩
    · simpa [jInvAscending_zero] using ((mem_jInvAscending_succ_iff hJ 0 u).mp (hp2_le_d1 hu) y).1
    · rintro _ ⟨u, hu, rfl⟩ y _
      simpa [jInvAscending_zero] using ((mem_jInvAscending_succ_iff hJ 0 u).mp (hp2_le_d1 hu) y).2

/-- On a step-3 stratified Lie algebra, whenever `J` preserves `𝒱 3` and `[J c_1, L] ≤ 𝒱 3`, one
has `p_2 = 𝒱 3`, `p_3 = ⊥`, and `J` is nilpotent of step `3`. -/
theorem isNilpotentComplexOfStep_three_of_lie_map_lcs_one_le
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (h3 : 𝒱 3 ∈ Module.End.invtSubmodule J)
    (hbr : Submodule.lieBracketSpan ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) ⊤ ≤ 𝒱 3) :
    (pSeries J 2).toSubmodule = 𝒱 3 ∧ pSeries J 3 = ⊥ ∧ IsNilpotentComplexOfStep hJ 3 := by
  have hk := isNilpotentOfStep_of_isStepStratification h𝒱
  have hv3_le_d1 := le_jInvAscending_one_of_invt_le_center hJ
    ((lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱) ▸ lcs_two_le_center_of_step_three hk) h3
  have hp2 : (pSeries J 2).toSubmodule = 𝒱 3 := by
    rw [pSeries_two_toSubmodule_of_step_three h𝒱 J, sup_eq_left]; exact hbr
  have hstep3 := (isNilpotentComplexOfStep_three_iff_lie_map_lcs_one_le_jInvAscending_one
    h𝒱 hJ h3).mpr (hbr.trans hv3_le_d1)
  exact ⟨hp2, ((isNilpotentComplexOfStep_iff_pSeries_eq_bot hJ 3).mp hstep3).1, hstep3⟩

/-- When `d^1 = 𝒱 3` (in particular whenever `z = 𝒱 3`), `IsNilpotentComplexOfStep hJ 3` holds iff
`[J c_1, L] ≤ 𝒱 3`. -/
theorem isNilpotentComplexOfStep_three_iff_lie_map_lcs_one_le_stratum_three
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (h3 : 𝒱 3 ∈ Module.End.invtSubmodule J)
    (hd1 : (jInvAscending hJ 1).toSubmodule = 𝒱 3) :
    IsNilpotentComplexOfStep hJ 3 ↔
      Submodule.lieBracketSpan ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) ⊤ ≤ 𝒱 3 := by
  rw [isNilpotentComplexOfStep_three_iff_lie_map_lcs_one_le_jInvAscending_one h𝒱 hJ h3, hd1]

end StepThreeInvtTopStratum

/-! ### 3. Eight-Dimensional Step-3 Stratified Lie Algebras (Proposition 3.16) -/

section DimEightStepThree

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma inf_map_invt {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (W : Submodule ℝ L) : W ⊓ W.map J ∈ Module.End.invtSubmodule J := fun x hx ↦ by
  rcases Submodule.mem_inf.mp hx with ⟨hxW, y, hyW, rfl⟩
  exact ⟨by rw [comp_self_apply hJ2 y]; exact W.neg_mem hyW, Submodule.mem_map_of_mem hxW⟩

private lemma sup_map_invt {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (W : Submodule ℝ L) : W ⊔ W.map J ∈ Module.End.invtSubmodule J := fun x hx ↦ by
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
  rw [Submodule.mem_comap, map_add, comp_self_apply hJ2 b, add_comm]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (W.neg_mem hb))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem ha))

private lemma span_pair_self_map_eq_of_finrank_two [FiniteDimensional ℝ L]
    {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) {V : Submodule ℝ L}
    (hV_inv : V ∈ Module.End.invtSubmodule J) (hV_dim : Module.finrank ℝ V = 2)
    {v : L} (hv_mem : v ∈ V) (hv_ne : v ≠ 0) :
    Submodule.span ℝ {v, J v} = V := by
  have hle : Submodule.span ℝ {v, J v} ≤ V := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hv_mem
    · exact hV_inv hv_mem
  have hlin : LinearIndependent ℝ ![v, J v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • v + g 1 • J v = 0 := by simpa [Fin.sum_univ_two] using hg
    have hJsum : g 0 • J v - g 1 • v = 0 := by
      simpa only [map_add, map_smul, map_zero, comp_self_apply hJ2 v, smul_neg,
        ← sub_eq_add_neg] using congrArg J hsum
    have hsq : (g 0 * g 0 + g 1 * g 1) • v = 0 := by
      have hsub := congrArg₂ (· - ·) (congrArg (g 0 • ·) hsum) (congrArg (g 1 • ·) hJsum)
      simp only [smul_add, smul_sub, smul_zero, smul_smul, sub_self] at hsub
      have hrew : (g 0 * g 0 + g 1 * g 1) • v =
          (g 0 * g 0) • v + (g 0 * g 1) • J v - ((g 1 * g 0) • J v - (g 1 * g 1) • v) := by
        rw [add_smul, mul_comm (g 1) (g 0)]; abel
      rw [hrew, hsub]
    have h0 : g 0 * g 0 + g 1 * g 1 = 0 := (smul_eq_zero.mp hsq).resolve_right hv_ne
    have h00 := mul_self_nonneg (g 0)
    have h11 := mul_self_nonneg (g 1)
    have hg0 : g 0 = 0 := mul_self_eq_zero.mp (by linarith)
    have hg1 : g 1 = 0 := mul_self_eq_zero.mp (by linarith)
    match i with | ⟨0, _⟩ => exact hg0 | ⟨1, _⟩ => exact hg1
  have hdim : Module.finrank ℝ (Submodule.span ℝ {v, J v}) = 2 := by
    have hset : ({v, J v} : Set L) = Set.range ![v, J v] := by ext z; simp [eq_comm, or_comm]
    rw [hset, finrank_span_eq_card hlin, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hV_dim.symm)

private lemma range_ad_map_center_invt_and_le_kSubspace {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) :
    LinearMap.range (LieAlgebra.ad ℝ L (J z)) ∈ Module.End.invtSubmodule J ∧
      LinearMap.range (LieAlgebra.ad ℝ L (J z)) ≤ kSubspace J ∧
      (LinearMap.range (LieAlgebra.ad ℝ L (J z)) = ⊥ ↔ J z ∈ LieAlgebra.center ℝ L) := by
  have hinv : LinearMap.range (LieAlgebra.ad ℝ L (J z)) ∈ Module.End.invtSubmodule J := by
    rintro _ ⟨x, rfl⟩; exact ⟨J x, lie_map_center_apply_map hJ hz x⟩
  have hle_c1 : LinearMap.range (LieAlgebra.ad ℝ L (J z)) ≤
      (lowerCentralSeries ℝ L L 1).toSubmodule := by
    rintro _ ⟨x, rfl⟩
    change ⁅J z, x⁆ ∈ lowerCentralSeries ℝ L L 1
    rw [lowerCentralSeries_one_eq_top_lie_top]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hle_k : LinearMap.range (LieAlgebra.ad ℝ L (J z)) ≤ kSubspace J := by
    rw [kSubspace_def]
    exact le_inf hle_c1 ((map_eq_self_of_invtSubmodule hJ.1 hinv).symm ▸ Submodule.map_mono hle_c1)
  refine ⟨hinv, hle_k, ?_⟩
  rw [eq_bot_iff, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h x ↦ ?_, ?_⟩
  · have h0 : ⁅J z, x⁆ = 0 := h ⟨x, rfl⟩
    rw [← lie_skew, h0, neg_zero]
  · rintro hzJ _ ⟨x, rfl⟩
    rw [Submodule.mem_bot, LieAlgebra.ad_apply, ← lie_skew, hzJ x, neg_zero]

private lemma lie_map_center_map_center_eq_zero {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {z z' : L} (hz : z ∈ LieAlgebra.center ℝ L) (hz' : z' ∈ LieAlgebra.center ℝ L) :
    ⁅J z, J z'⁆ = 0 := by
  have h1 : J ⁅J z, J z'⁆ = ⁅J z, J (J z')⁆ := (lie_map_center_apply_map hJ hz (J z')).symm
  rw [hJ.apply_apply z', lie_neg, (LieModule.mem_maxTrivSubmodule ℝ L L z').mp hz' (J z),
    neg_zero] at h1
  exact hJ.toLinearEquiv.injective (h1.trans (map_zero J).symm)

/-- If a `J`-invariant ideal `I` equals `kSubspace J = c_1 ∩ J c_1`, then `kSubspace` vanishes on
`L ⧸ I`. -/
theorem kSubspace_quot_eq_bot_of_eq_kSubspace {J : Module.End ℝ L}
    (I : LieIdeal ℝ L) (hI : I.toSubmodule ∈ Module.End.invtSubmodule J)
    (hIK : I.toSubmodule = kSubspace J) :
    kSubspace (quotientEnd J I hI) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rw [Submodule.mem_bot]
  rcases (mem_kSubspace_iff _ q).mp hq with ⟨hq1, q', hq'1, hqq'⟩
  change q ∈ (lowerCentralSeries ℝ (L ⧸ I) (L ⧸ I) 1).toSubmodule at hq1
  rw [lowerCentralSeries_quot_toSubmodule I 1] at hq1 hq'1
  rcases hq1 with ⟨u, hu1, rfl⟩
  rcases hq'1 with ⟨v, hv1, rfl⟩
  rw [LieHom.coe_toLinearMap, quotientEnd_mkQ] at hqq'
  have hdiff : u - J v ∈ I.toSubmodule :=
    (LieIdeal.mkQ_eq_zero (I := I)).mp (by rw [map_sub, hqq', sub_self])
  have hu_map : u ∈ (lowerCentralSeries ℝ L L 1).toSubmodule.map J := by
    rw [← sub_add_cancel u (J v)]
    exact Submodule.add_mem _ (((mem_kSubspace_iff J _).mp (hIK ▸ hdiff)).2)
      (Submodule.mem_map_of_mem hv1)
  have hu_I : u ∈ I := by
    change u ∈ I.toSubmodule; rw [hIK]; exact (mem_kSubspace_iff J u).mpr ⟨hu1, hu_map⟩
  exact (LieIdeal.mkQ_eq_zero (I := I)).mpr hu_I

private lemma finrank_kSubspace_eq_two_of_dim_eight_step_three [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    (hdimc1 : Module.finrank ℝ (lowerCentralSeries ℝ L L 1) = 4)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hdisj3 : Disjoint (𝒱 3) ((𝒱 3).map J))
    (hnot_map3_le_z : ¬ (𝒱 3).map J ≤ (LieAlgebra.center ℝ L).toSubmodule) :
    Module.finrank ℝ (kSubspace J) = 2 := by
  have hk : IsNilpotentOfStep ℝ L 3 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hc2_eq : (lowerCentralSeries ℝ L L 2).toSubmodule = 𝒱 3 :=
    lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱
  have hn3_le_z : 𝒱 3 ≤ (LieAlgebra.center ℝ L).toSubmodule :=
    hc2_eq ▸ lcs_two_le_center_of_step_three hk
  have hn3_le_c1 : 𝒱 3 ≤ (lowerCentralSeries ℝ L L 1).toSubmodule :=
    hc2_eq ▸ antitone_lowerCentralSeries ℝ L L (by omega : 1 ≤ 2)
  have hbr_c1 := lieBracketSpan_lcs_one_top_eq_stratum_three h𝒱
  have hdimc1_sub : Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule = 4 := hdimc1
  have hle4 : Module.finrank ℝ (kSubspace J) ≤ 4 :=
    (Submodule.finrank_mono (kSubspace_le_lcs_one J)).trans hdimc1_sub.le
  obtain ⟨m, hm⟩ := even_finrank_of_invtSubmodule hJ.1 (kSubspace J) (kSubspace_invt hJ.1)
  rcases (by omega :
      Module.finrank ℝ (kSubspace J) = 0 ∨
        Module.finrank ℝ (kSubspace J) = 2 ∨
        Module.finrank ℝ (kSubspace J) = 4) with h0 | h2 | h4
  · exfalso
    have hk0 : kSubspace J = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply hnot_map3_le_z
    rintro _ ⟨z, hz, rfl⟩
    have hrad := range_ad_map_center_invt_and_le_kSubspace hJ (hn3_le_z hz)
    exact hrad.2.2.mp (eq_bot_iff.mpr (hrad.2.1.trans hk0.le))
  · exact h2
  · exfalso
    have hc1_inv := (kSubspace_eq_lcs_one_iff_invt hJ.1).mp
      (Submodule.eq_of_le_of_finrank_eq (kSubspace_le_lcs_one J) (h4.trans hdimc1_sub.symm))
    apply hnot_map3_le_z
    rintro _ ⟨z, hz, rfl⟩
    have hrad := range_ad_map_center_invt_and_le_kSubspace hJ (hn3_le_z hz)
    have hle_n3 : LinearMap.range (LieAlgebra.ad ℝ L (J z)) ≤ 𝒱 3 := by
      rintro _ ⟨x, rfl⟩
      rw [LieAlgebra.ad_apply, ← hbr_c1]
      exact Submodule.lie_mem_lieBracketSpan (hc1_inv (hn3_le_c1 hz)) trivial
    have hle_bot : LinearMap.range (LieAlgebra.ad ℝ L (J z)) ≤ ⊥ := by
      rw [← hdisj3.eq_bot]
      exact le_inf hle_n3 ((map_eq_self_of_invtSubmodule hJ.1 hrad.1).symm ▸
        Submodule.map_mono hle_n3)
    exact hrad.2.2.mp (eq_bot_iff.mpr hle_bot)

private lemma kSubspace_inf_stratum_three_ne_bot [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    (hdimL : Module.finrank ℝ L = 8) (hdim3 : Module.finrank ℝ (𝒱 3) = 2)
    (hdimc1 : Module.finrank ℝ (lowerCentralSeries ℝ L L 1) = 4)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hdisj3 : Disjoint (𝒱 3) ((𝒱 3).map J))
    (hdim_sup3 : Module.finrank ℝ ↥(𝒱 3 ⊔ (𝒱 3).map J) = 4)
    (hnot_map3_le_z : ¬ (𝒱 3).map J ≤ (LieAlgebra.center ℝ L).toSubmodule)
    (hdim_k : Module.finrank ℝ (kSubspace J) = 2) :
    kSubspace J ⊓ 𝒱 3 ≠ ⊥ := by
  intro hinf_bot
  set c1 : Submodule ℝ L := (lowerCentralSeries ℝ L L 1).toSubmodule
  set n3 : Submodule ℝ L := 𝒱 3
  set K1 : Submodule ℝ L := kSubspace J
  have hdimc1_sub : Module.finrank ℝ c1 = 4 := hdimc1
  have hk : IsNilpotentOfStep ℝ L 3 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hc2_eq : (lowerCentralSeries ℝ L L 2).toSubmodule = n3 :=
    lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱
  have hn3_le_z : n3 ≤ (LieAlgebra.center ℝ L).toSubmodule :=
    hc2_eq ▸ lcs_two_le_center_of_step_three hk
  have hn3_le_c1 : n3 ≤ c1 := hc2_eq ▸ antitone_lowerCentralSeries ℝ L L (by omega : 1 ≤ 2)
  have hbr_c1 : Submodule.lieBracketSpan c1 ⊤ = n3 :=
    lieBracketSpan_lcs_one_top_eq_stratum_three h𝒱
  have hbr_c1_c1 : ∀ u ∈ c1, ∀ v ∈ c1, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    have hmem : ⁅u, v⁆ ∈ ⁅lowerCentralSeries ℝ L L 1, lowerCentralSeries ℝ L L 1⁆ :=
      LieSubmodule.lie_mem_lie hu hv
    rwa [lie_lowerCentralSeries_one_eq_bot_of_step_le_three h𝒱 le_rfl,
      LieSubmodule.mem_bot] at hmem
  have hz_right : ∀ z ∈ n3, ∀ y : L, ⁅z, y⁆ = 0 := fun z hz y ↦ by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp (hn3_le_z hz) y, neg_zero]
  have hc1_eq : K1 ⊔ n3 = c1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K1 n3
    rw [hinf_bot, finrank_bot, add_zero, hdim_k, hdim3] at hsum
    exact Submodule.eq_of_le_of_finrank_eq (sup_le (kSubspace_le_lcs_one J) hn3_le_c1) (by omega)
  have hbr_K1_top : Submodule.lieBracketSpan K1 ⊤ = n3 := by
    refine le_antisymm ((Submodule.lieBracketSpan_mono (kSubspace_le_lcs_one J) le_rfl).trans
      hbr_c1.le) ?_
    rw [← hbr_c1, ← hc1_eq, Submodule.lieBracketSpan_le]
    intro u hu y _
    rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
    rw [add_lie, hz_right b hb y, add_zero]
    exact Submodule.lie_mem_lieBracketSpan ha trivial
  have hK1_inf_S : K1 ⊓ (n3 ⊔ n3.map J) = ⊥ := by
    set S := n3 ⊔ n3.map J
    have hinv_M : K1 ⊓ S ∈ Module.End.invtSubmodule J := fun x hx ↦
      ⟨kSubspace_invt hJ.1 hx.1, sup_map_invt hJ.1 n3 hx.2⟩
    by_contra hne_M
    have hge2 := two_le_finrank_of_invtSubmodule hJ.1 hinv_M hne_M
    have hle2 := (Submodule.finrank_mono (inf_le_left : K1 ⊓ S ≤ K1)).trans hdim_k.le
    have hK1_le_S : K1 ≤ S :=
      inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega))
    have hK1_br0 : ∀ w ∈ K1, ∀ y : L, ⁅w, y⁆ = 0 := fun w hw y ↦ by
      rcases Submodule.mem_sup.mp (hK1_le_S hw) with ⟨z, hz, _, ⟨z', hz', rfl⟩, rfl⟩
      rw [add_lie, hz_right z hz y, zero_add]
      have hrad := range_ad_map_center_invt_and_le_kSubspace hJ (hn3_le_z hz')
      have hle_n3 : LinearMap.range (LieAlgebra.ad ℝ L (J z')) ≤ n3 := by
        rintro _ ⟨x, rfl⟩
        have hwx : ⁅J z', x⁆ = ⁅z + J z', x⁆ := by rw [add_lie, hz_right z hz x, zero_add]
        rw [LieAlgebra.ad_apply, hwx, ← hbr_c1]
        exact Submodule.lie_mem_lieBracketSpan (kSubspace_le_lcs_one J hw) trivial
      have hbot : LinearMap.range (LieAlgebra.ad ℝ L (J z')) = ⊥ := by
        rw [eq_bot_iff, ← hdisj3.eq_bot]
        exact le_inf hle_n3 ((map_eq_self_of_invtSubmodule hJ.1 hrad.1).symm ▸
          Submodule.map_mono hle_n3)
      exact (eq_bot_iff.mp hbot) ⟨y, rfl⟩
    have hn3_bot : n3 = ⊥ := eq_bot_iff.mpr (hbr_K1_top ▸ Submodule.lieBracketSpan_le.mpr
      fun w hw y _ ↦ (Submodule.mem_bot ℝ).mpr (hK1_br0 w hw y))
    rw [hn3_bot, finrank_bot] at hdim3; omega
  set W6 : Submodule ℝ L := K1 ⊔ (n3 ⊔ n3.map J)
  have hW6_inv : W6 ∈ Module.End.invtSubmodule J := fun x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.mem_comap, map_add]
    exact Submodule.add_mem_sup (kSubspace_invt hJ.1 ha) (sup_map_invt hJ.1 n3 hb)
  have hdim_W6 : Module.finrank ℝ W6 = 6 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K1 (n3 ⊔ n3.map J)
    rwa [hK1_inf_S, finrank_bot, add_zero, hdim_k, hdim_sup3] at hsum
  obtain ⟨U2, hcompl, hU2_inv⟩ := exists_isCompl_invtSubmodule hJ.1 W6 hW6_inv
  have hdim_U2 : Module.finrank ℝ U2 = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U2 W6
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimL,
      hdim_W6] at hsum
    omega
  have hU2_ne : U2 ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim_U2; omega
  obtain ⟨x1, hx1_mem, hx1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU2_ne
  have hU2_span : Submodule.span ℝ {x1, J x1} = U2 :=
    span_pair_self_map_eq_of_finrank_two hJ.1 hU2_inv hdim_U2 hx1_mem hx1_ne
  have hK1_map3 : ∀ u ∈ K1, ∀ z ∈ n3, ⁅u, J z⁆ = 0 := fun u hu z hz ↦ by
    have hmem_K1 : ⁅J z, u⁆ ∈ K1 :=
      (range_ad_map_center_invt_and_le_kSubspace hJ (hn3_le_z hz)).2.1 ⟨u, rfl⟩
    have hmem_n3 : ⁅J z, u⁆ ∈ n3 := by
      rw [← lie_skew, ← hbr_c1]
      exact (Submodule.lieBracketSpan c1 ⊤).neg_mem
        (Submodule.lie_mem_lieBracketSpan (kSubspace_le_lcs_one J hu) trivial)
    have hmem_bot : ⁅J z, u⁆ ∈ K1 ⊓ n3 := ⟨hmem_K1, hmem_n3⟩
    rw [hinf_bot, Submodule.mem_bot] at hmem_bot
    rw [← lie_skew, hmem_bot, neg_zero]
  have hK1_W6 : ∀ u ∈ K1, ∀ w ∈ W6, ⁅u, w⁆ = 0 := fun u hu w hw ↦ by
    rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, s, hs, rfl⟩
    rcases Submodule.mem_sup.mp hs with ⟨z, hz, _, ⟨z', hz', rfl⟩, rfl⟩
    rw [lie_add, lie_add, hbr_c1_c1 u (kSubspace_le_lcs_one J hu) w1 (kSubspace_le_lcs_one J hw1),
      ← lie_skew u z, hz_right z hz u, neg_zero, hK1_map3 u hu z' hz', add_zero, add_zero]
  have hbr_K1_U2 : Submodule.lieBracketSpan K1 U2 = n3 := by
    refine le_antisymm
      ((Submodule.lieBracketSpan_mono le_rfl le_top).trans hbr_K1_top.le) ?_
    rw [← hbr_K1_top, Submodule.lieBracketSpan_le]
    intro u hu y _
    have hy : y ∈ U2 ⊔ W6 := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨x, hx, w, hw, rfl⟩
    rw [lie_add, hK1_W6 u hu w hw, add_zero]
    exact Submodule.lie_mem_lieBracketSpan hu hx
  have hNN_K1_U2 : ∀ u ∈ K1, ∀ x ∈ U2, ⁅J u, J x⁆ = ⁅u, x⁆ ∧ ⁅J u, x⁆ = -⁅u, J x⁆ := by
    intro u hu x hx
    have heq : ⁅J u, J x⁆ - ⁅u, x⁆ = J (⁅J u, x⁆ + ⁅u, J x⁆) :=
      sub_eq_zero.mp (nijenhuis_apply_eq_zero hJ u x)
    have hJu : J u ∈ K1 := kSubspace_invt hJ.1 hu
    have hJx : J x ∈ U2 := hU2_inv hx
    have h1 : ⁅J u, J x⁆ - ⁅u, x⁆ ∈ n3 := hbr_K1_U2 ▸
      (Submodule.lieBracketSpan K1 U2).sub_mem
        (Submodule.lie_mem_lieBracketSpan hJu hJx) (Submodule.lie_mem_lieBracketSpan hu hx)
    have h2 : ⁅J u, J x⁆ - ⁅u, x⁆ ∈ n3.map J := heq ▸ Submodule.mem_map_of_mem
      (hbr_K1_U2 ▸ (Submodule.lieBracketSpan K1 U2).add_mem
        (Submodule.lie_mem_lieBracketSpan hJu hx) (Submodule.lie_mem_lieBracketSpan hu hJx))
    have h0 : ⁅J u, J x⁆ - ⁅u, x⁆ = 0 := by
      have hmem : ⁅J u, J x⁆ - ⁅u, x⁆ ∈ n3 ⊓ n3.map J := ⟨h1, h2⟩
      rwa [hdisj3.eq_bot, Submodule.mem_bot] at hmem
    have hadd0 : ⁅J u, x⁆ + ⁅u, J x⁆ = 0 :=
      hJ.toLinearEquiv.injective ((heq.symm.trans h0).trans (map_zero J).symm)
    exact ⟨sub_eq_zero.mp h0, eq_neg_of_add_eq_zero_left hadd0⟩
  have hinj_K1 : ∀ w ∈ K1, ⁅w, x1⁆ = 0 → w = 0 := by
    have hn3_le_map : n3 ≤ K1.map (LieAlgebra.ad ℝ L x1) := by
      rw [← hbr_K1_U2, Submodule.lieBracketSpan_le]
      intro u hu x hx
      rw [← hU2_span] at hx
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
      have huK : u ∈ K1 := hu
      have hJuK : J u ∈ K1 := kSubspace_invt hJ.1 huK
      have h1 : ⁅u, x1⁆ ∈ K1.map (LieAlgebra.ad ℝ L x1) :=
        ⟨-u, K1.neg_mem huK, by simp [lie_skew]⟩
      have h2 : ⁅u, J x1⁆ ∈ K1.map (LieAlgebra.ad ℝ L x1) :=
        ⟨J u, hJuK, by
          change ⁅x1, J u⁆ = ⁅u, J x1⁆
          rw [← lie_skew, (hNN_K1_U2 u huK x1 hx1_mem).2, neg_neg]⟩
      rw [lie_add, lie_smul, lie_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c h1) (Submodule.smul_mem _ d h2)
    have hdisj_ker : Disjoint K1 (LinearMap.ker (LieAlgebra.ad ℝ L x1)) :=
      Submodule.disjoint_ker_of_finrank_le (LieAlgebra.ad ℝ L x1)
        (by rw [hdim_k, ← hdim3]; exact Submodule.finrank_mono hn3_le_map)
    exact fun w hw hwx ↦ Submodule.disjoint_def.mp hdisj_ker w hw
      (by change ⁅x1, w⁆ = 0; rw [← lie_skew, hwx, neg_zero])
  apply hnot_map3_le_z
  rintro _ ⟨z, hz, rfl⟩
  let a : L := ⁅J z, x1⁆
  have ha_def : ⁅J z, x1⁆ = a := rfl
  have ha_K1 : a ∈ K1 := (range_ad_map_center_invt_and_le_kSubspace hJ (hn3_le_z hz)).2.1 ⟨x1, rfl⟩
  have hbr_xx_Jz : ⁅⁅x1, J x1⁆, J z⁆ = 0 := by
    have hxx : ⁅x1, J x1⁆ ∈ K1 ⊔ n3 := by
      rw [hc1_eq]
      change ⁅x1, J x1⁆ ∈ lowerCentralSeries ℝ L L 1
      rw [lowerCentralSeries_one_eq_top_lie_top]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rcases Submodule.mem_sup.mp hxx with ⟨u, hu, z', hz', heq⟩
    rw [← heq, add_lie, hK1_map3 u hu z hz, hz_right z' hz' (J z), add_zero]
  have h1 : ⁅x1, J z⁆ = -a := by rw [← lie_skew, ha_def]
  have h2 : ⁅J x1, J z⁆ = -J a := by
    rw [← lie_skew, lie_map_center_apply_map hJ (hn3_le_z hz) x1, ha_def]
  have hjac := leibniz_lie x1 (J x1) (J z)
  rw [hbr_xx_Jz, zero_add, h1, h2, lie_neg, lie_neg, ← lie_skew x1 (J a), neg_neg,
    ← lie_skew (J x1) a, neg_neg] at hjac
  have hJa_x1_zero : ⁅J a, x1⁆ = 0 := by
    have h2smul : (2 : ℝ) • ⁅J a, x1⁆ = 0 := by
      have hnn := (hNN_K1_U2 a ha_K1 x1 hx1_mem).2
      calc
        (2 : ℝ) • ⁅J a, x1⁆ = ⁅J a, x1⁆ + ⁅J a, x1⁆ := two_smul ℝ _
        _ = ⁅a, J x1⁆ + (-⁅a, J x1⁆) := by congr 1
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2smul).resolve_left (by norm_num)
  have hJz_x1 : ⁅J z, x1⁆ = 0 := ha_def.trans
    (hJ.toLinearEquiv.injective
      ((hinj_K1 (J a) (kSubspace_invt hJ.1 ha_K1) hJa_x1_zero).trans (map_zero J).symm))
  have hJz_U2 : ∀ x ∈ U2, ⁅J z, x⁆ = 0 := fun x hx ↦ by
    rw [← hU2_span] at hx
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
    have hJz_Jx1 : ⁅J z, J x1⁆ = 0 := by
      rw [lie_map_center_apply_map hJ (hn3_le_z hz) x1, hJz_x1, map_zero]
    rw [lie_add, lie_smul, lie_smul, hJz_x1, hJz_Jx1, smul_zero, smul_zero, add_zero]
  have hJz_W6 : ∀ w ∈ W6, ⁅J z, w⁆ = 0 := fun w hw ↦ by
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, s, hs, rfl⟩
    rcases Submodule.mem_sup.mp hs with ⟨z1, hz1, _, ⟨z2, hz2, rfl⟩, rfl⟩
    rw [lie_add, lie_add, ← lie_skew (J z) u, hK1_map3 u hu z hz, neg_zero,
      (LieModule.mem_maxTrivSubmodule ℝ L L z1).mp (hn3_le_z hz1) (J z),
      lie_map_center_map_center_eq_zero hJ (hn3_le_z hz) (hn3_le_z hz2), add_zero, add_zero]
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro y
  have hy : y ∈ U2 ⊔ W6 := by rw [hcompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hy with ⟨x, hx, w, hw, rfl⟩
  rw [← lie_skew, lie_add, hJz_U2 x hx, hJz_W6 w hw, add_zero, neg_zero]

/-- On an 8-dimensional step-3 stratified real Lie algebra with `2 dim n_3 = dim c_1 = 4`,
`J n_3 ≠ n_3`, and `dim z ≤ 3`, every complex structure `J` is nilpotent of step `4`, `n_3` and
`J n_3` are disjoint, and `d_2 = n_3 ⊔ J n_3`. -/
theorem step_four_and_jInvDescending_two_eq_of_dim_eight_step_three
    [FiniteDimensional ℝ L] {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱]
    (h𝒱 : IsStepStratification 𝒱 3) (hdimL : Module.finrank ℝ L = 8)
    (hdim3 : 2 * Module.finrank ℝ (𝒱 3) = 4)
    (hdimc1 : Module.finrank ℝ (LieModule.lowerCentralSeries ℝ L L 1) = 4)
    {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hnot3 : 𝒱 3 ∉ Module.End.invtSubmodule J)
    (hdimz : Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ 3) :
    IsNilpotentComplexOfStep hJ 4 ∧
      Disjoint (𝒱 3) ((𝒱 3).map J) ∧
      (jInvDescending J hJ.1 2).toSubmodule = 𝒱 3 ⊔ (𝒱 3).map J := by
  have hk : IsNilpotentOfStep ℝ L 3 := isNilpotentOfStep_of_isStepStratification h𝒱
  have := nontrivial_of_isNilpotentOfStep hk
  have hc2_eq : (lowerCentralSeries ℝ L L 2).toSubmodule = 𝒱 3 :=
    lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱
  have hn3_le_z : 𝒱 3 ≤ (LieAlgebra.center ℝ L).toSubmodule :=
    hc2_eq ▸ lcs_two_le_center_of_step_three hk
  have hdim3' : Module.finrank ℝ (𝒱 3) = 2 := by omega
  have hdisj3 : Disjoint (𝒱 3) ((𝒱 3).map J) := by
    rw [disjoint_iff]
    set I3 := 𝒱 3 ⊓ (𝒱 3).map J
    have hI3_inv : I3 ∈ Module.End.invtSubmodule J := inf_map_invt hJ.1 (𝒱 3)
    have hI3_lt : I3 < 𝒱 3 := lt_of_le_of_ne inf_le_left fun heq ↦ hnot3 (heq ▸ hI3_inv)
    have hlt : Module.finrank ℝ I3 < 2 := hdim3' ▸ Submodule.finrank_lt_finrank_of_lt hI3_lt
    obtain ⟨m, hm⟩ := even_finrank_of_invtSubmodule hJ.1 I3 hI3_inv
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hdim_sup3 : Module.finrank ℝ ↥(𝒱 3 ⊔ (𝒱 3).map J) = 4 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (𝒱 3) ((𝒱 3).map J)
    have hmap_dim : Module.finrank ℝ ((𝒱 3).map J) = Module.finrank ℝ (𝒱 3) :=
      (Submodule.equivMapOfInjective J hJ.toLinearEquiv.injective (𝒱 3)).finrank_eq.symm
    rwa [hdisj3.eq_bot, finrank_bot, add_zero, hmap_dim, hdim3'] at hsum
  have hnot_map3_le_z : ¬ (𝒱 3).map J ≤ (LieAlgebra.center ℝ L).toSubmodule := fun hle ↦ by
    have h4 : 4 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule :=
      hdim_sup3 ▸ Submodule.finrank_mono (sup_le hn3_le_z hle)
    change 4 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) at h4; omega
  have hdim_k : Module.finrank ℝ (kSubspace J) = 2 :=
    finrank_kSubspace_eq_two_of_dim_eight_step_three h𝒱 hdimc1 hJ hdisj3 hnot_map3_le_z
  have hK1n3_ne : kSubspace J ⊓ 𝒱 3 ≠ ⊥ :=
    kSubspace_inf_stratum_three_ne_bot h𝒱 hdimL hdim3' hdimc1 hJ hdisj3 hdim_sup3
      hnot_map3_le_z hdim_k
  obtain ⟨z0, ⟨hz0_K1, hz0_n3⟩, hz0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK1n3_ne
  have hJz0_z : J z0 ∈ LieAlgebra.center ℝ L := by
    have hrad := range_ad_map_center_invt_and_le_kSubspace hJ (hn3_le_z hz0_n3)
    have hle_n3 : LinearMap.range (LieAlgebra.ad ℝ L (J z0)) ≤ 𝒱 3 := by
      rintro _ ⟨x, rfl⟩
      rw [LieAlgebra.ad_apply, ← lieBracketSpan_lcs_one_top_eq_stratum_three h𝒱]
      exact Submodule.lie_mem_lieBracketSpan
        (kSubspace_le_lcs_one J (kSubspace_invt hJ.1 hz0_K1)) trivial
    have hbot : LinearMap.range (LieAlgebra.ad ℝ L (J z0)) = ⊥ := by
      rw [eq_bot_iff, ← hdisj3.eq_bot]
      exact le_inf hle_n3 ((map_eq_self_of_invtSubmodule hJ.1 hrad.1).symm ▸
        Submodule.map_mono hle_n3)
    exact hrad.2.2.mp hbot
  have hz0_d1 : z0 ∈ jInvAscending hJ 1 := (mem_jInvAscending_succ_iff hJ 0 z0).mpr fun y ↦
    ⟨by rw [jInvAscending_zero, LieSubmodule.mem_bot, ← lie_skew,
          (LieModule.mem_maxTrivSubmodule ℝ L L z0).mp (hn3_le_z hz0_n3) y, neg_zero],
     by rw [jInvAscending_zero, LieSubmodule.mem_bot, ← lie_skew,
          (LieModule.mem_maxTrivSubmodule ℝ L L (J z0)).mp hJz0_z y, neg_zero]⟩
  have hK1_le_d1 : kSubspace J ≤ (jInvAscending hJ 1).toSubmodule := by
    rw [← span_pair_self_map_eq_of_finrank_two hJ.1 (kSubspace_invt hJ.1) hdim_k hz0_K1 hz0_ne,
      Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hz0_d1
    · exact jInvAscending_invt hJ 1 hz0_d1
  have hdim_d1 : Module.finrank ℝ (jInvAscending hJ 1).toSubmodule = 2 := by
    have h2 := hdim_k ▸ Submodule.finrank_mono hK1_le_d1
    have hd1_le_z : (jInvAscending hJ 1).toSubmodule ≤ (LieAlgebra.center ℝ L).toSubmodule := by
      rw [← ucs_bot_one_eq_center]; exact jInvAscending_le_ucs_bot hJ 1
    have h3 := (Submodule.finrank_mono hd1_le_z).trans hdimz
    obtain ⟨m, hm⟩ := even_finrank_of_invtSubmodule hJ.1 (jInvAscending hJ 1).toSubmodule
      (jInvAscending_invt hJ 1)
    omega
  have hd1_eq_K1 : (jInvAscending hJ 1).toSubmodule = kSubspace J :=
    (Submodule.eq_of_le_of_finrank_eq hK1_le_d1 (hdim_k.trans hdim_d1.symm)).symm
  let I : LieIdeal ℝ L := jInvAscending hJ 1
  have hI_inv : I.toSubmodule ∈ Module.End.invtSubmodule J := jInvAscending_invt hJ 1
  let hJq := isComplexLieStructure_quotientEnd hJ I hI_inv
  have hab_q := isAbelianComplexLieStructure_of_kSubspace_eq_bot hJq
    (kSubspace_quot_eq_bot_of_eq_kSubspace I hI_inv hd1_eq_K1)
  have hd3_q_top : jInvAscending hJq 3 = ⊤ := by
    rw [(invt_ucs_iff_jInvAscending_eq_ucs hJq).mp
      (invt_ucs_of_isAbelianComplexLieStructure hab_q) 3,
      (⊥ : LieIdeal ℝ (L ⧸ I)).ucs_eq_top_iff 3, le_bot_iff]
    apply LieSubmodule.toSubmodule_injective
    rw [lowerCentralSeries_quot_toSubmodule I 3, ((isNilpotentOfStep_iff ℝ L 3).mp hk).2.1,
      LieSubmodule.bot_toSubmodule, Submodule.map_bot, LieSubmodule.bot_toSubmodule]
  have hd4_top := jInvAscending_succ_eq_top_of_quot hJ I hI_inv le_rfl hd3_q_top
  obtain ⟨j₀, hj₀_le, hj₀⟩ := exists_isNilpotentComplexOfStep_le_of_jInvAscending_eq_top hJ hd4_top
  have h3_le : 3 ≤ j₀ := step_le_complexStep hk hJ hj₀
  have hj₀_ne3 : j₀ ≠ 3 := by
    rintro rfl
    have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
      hJ hj₀ 2
    have h4 : 4 ≤ Module.finrank ℝ (jInvAscending hJ 1).toSubmodule :=
      hdim_sup3 ▸ Submodule.finrank_mono
        (hc2_eq ▸ hchain.1.trans (hchain.2.1.trans (by simpa using hchain.2.2)))
    omega
  have hj₀_eq4 : j₀ = 4 := by omega
  subst hj₀_eq4
  have hstep_dim : ∀ j < 4,
      Module.finrank ℝ (jInvAscending hJ j).toSubmodule + 2 ≤
        Module.finrank ℝ (jInvAscending hJ (j + 1)).toSubmodule := fun j hj ↦ by
    have hlt := jInvAscending_strictMono_of_lt hJ hj₀ hj
    have hlt_dim := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (le_of_lt hlt) fun heq ↦
        (ne_of_lt hlt) (LieSubmodule.toSubmodule_injective heq))
    obtain ⟨a, ha⟩ := even_finrank_of_invtSubmodule hJ.1 (jInvAscending hJ j).toSubmodule
      (jInvAscending_invt hJ j)
    obtain ⟨b, hb⟩ := even_finrank_of_invtSubmodule hJ.1 (jInvAscending hJ (j + 1)).toSubmodule
      (jInvAscending_invt hJ (j + 1))
    omega
  have hdim_d0 : Module.finrank ℝ (jInvAscending hJ 0).toSubmodule = 0 := by
    rw [jInvAscending_zero, LieSubmodule.bot_toSubmodule, finrank_bot]
  have hdim_d4 : Module.finrank ℝ (jInvAscending hJ 4).toSubmodule = 8 := by
    rw [hd4_top, LieSubmodule.top_toSubmodule, finrank_top, hdimL]
  have hdim_d2 : Module.finrank ℝ (jInvAscending hJ 2).toSubmodule = 4 := by
    have h01 : Module.finrank ℝ (jInvAscending hJ 0).toSubmodule + 2 ≤
        Module.finrank ℝ (jInvAscending hJ 1).toSubmodule := hstep_dim 0 (by omega)
    have h12 : Module.finrank ℝ (jInvAscending hJ 1).toSubmodule + 2 ≤
        Module.finrank ℝ (jInvAscending hJ 2).toSubmodule := hstep_dim 1 (by omega)
    have h23 : Module.finrank ℝ (jInvAscending hJ 2).toSubmodule + 2 ≤
        Module.finrank ℝ (jInvAscending hJ 3).toSubmodule := hstep_dim 2 (by omega)
    have h34 : Module.finrank ℝ (jInvAscending hJ 3).toSubmodule + 2 ≤
        Module.finrank ℝ (jInvAscending hJ 4).toSubmodule := hstep_dim 3 (by omega)
    omega
  have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
    hJ hj₀ 2
  have hlow : 𝒱 3 ⊔ (𝒱 3).map J ≤ (jInvDescending J hJ.1 2).toSubmodule :=
    hc2_eq ▸ hchain.1.trans hchain.2.1
  have hdim_d2_low := hdim_sup3 ▸ Submodule.finrank_mono hlow
  have hdim_d2_high : Module.finrank ℝ (jInvDescending J hJ.1 2).toSubmodule ≤ 4 :=
    hdim_d2 ▸ Submodule.finrank_mono (by simpa using hchain.2.2)
  exact ⟨hj₀, hdisj3, (Submodule.eq_of_le_of_finrank_eq hlow (by rw [hdim_sup3]; omega)).symm⟩

end DimEightStepThree

end Papers.arxiv_2202_02111
