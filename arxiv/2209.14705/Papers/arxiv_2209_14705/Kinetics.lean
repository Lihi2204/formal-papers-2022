module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14705.HillKinetics

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Michaelis–Menten and Hill Bifurcation Theorems and Main CRN Results

Formalizes Theorems `\ref{S0MM}`, `\ref{SNMM}`, and `\ref{SNH}` of Section 8 (`\label{kinetics}`)
and the main Theorem `\ref{SNmy}` and Corollary `\ref{mindist1}` of Section 4 (`\label{main}`) of
Nicola Vassena, *"Structural conditions for saddle-node bifurcations in chemical reaction
networks"*, `arXiv:2209.14705` (SIAM J. Appl. Dyn. Syst. 22(3), 1639–1672, 2023), under standard
Lean axioms.

## Main declarations
- `michaelisMenten_SN1_SN2_of_isSNPair`: Michaelis–Menten realization of `(SN1)` and `(SN2)`
  from any SN-pair.
- `michaelisMenten_saddleNode_of_dist_one`: full Michaelis–Menten saddle-node bifurcation for a
  distance-1 SN-pair under the equilibrium-rate nondegeneracy condition `\eqref{MMcond}`.
- `hill_saddleNode_of_isSNPair`: full Hill saddle-node bifurcation for any SN-pair.
- `crn_saddleNode_of_isSNPair`: main monotone chemical saddle-node bifurcation theorem.
- `crn_saddleNode_of_isSubnetwork`, `crn_saddleNode_of_isSubnetwork_dist_one`: subnetwork
  inheritance of SN-pairs and monotone chemical saddle-node bifurcations.

## Source correspondence (`VassenSN_revised.tex`, `arXiv:2209.14705`)
- Theorem `\label{S0MM}` (L451–453, L962–968): `michaelisMenten_SN1_SN2_of_isSNPair`.
- Theorem `\label{SNMM}`, `\eqref{MMcond}` (L455–461, L976–1047):
  `michaelisMenten_saddleNode_of_dist_one`.
- Theorem `\label{SNH}` (L467–469, L1049–1096): `hill_saddleNode_of_isSNPair`.
- Theorem `\label{SNmy}` (L325–329, L1101–1103): `crn_saddleNode_of_isSNPair`.
- Corollary `\label{mindist1}` & Remark (L333–346, L1105–1138):
  `crn_saddleNode_of_isSubnetwork`, `crn_saddleNode_of_isSubnetwork_dist_one`.

## Formalization notes
Uses the repaired Hill calibration and strict `\eqref{posb1}` from `HillKinetics.lean`
(corresponding to L476, L481, and L1053 of `VassenSN_revised.tex`).
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Metric Polynomial Set Topology
open scoped ContDiff Matrix

section MichaelisMentenTheorems

variable {M E : Type*}

private lemma isSN2_hillDrift_of_dot_ne_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {a : E → ℝ} {b c : E → M → ℝ}
    {η : E} {mStar : M} {xbar w : M → ℝ}
    (hreact : Γ.IsReactant η mStar) (ha : 0 < a η) (hb : ∀ m, 0 < b η m)
    (hxbar : xbar ∈ posOrthant M) (hw_dot : w ⬝ᵥ Γ.stoichCol η ≠ 0) :
    IsSN2 (hillDrift Γ a b c η mStar) xbar (b η mStar) w :=
  (Γ.isSN2_crnDrift_single_iff
    (hasDerivAt_hillParamRate_self Γ a c η mStar hxbar (hb mStar).le)
    (hillParamRate_deriv_ne_zero Γ c hreact ha
      (fun m ↦ (hb m).le) hxbar (hb mStar).le)
    (fun _ hj ↦ hasDerivAt_hillParamRate_ne Γ a b c η mStar hj xbar (b η mStar))).mpr hw_dot

/-- **Theorem (`\ref{S0MM}`):** if a chemical reaction network $\Gamma$ admits a positive
equilibrium rate vector and an SN-pair `(J₁, J₂)` with `J₁ mStar = η ≠ J₂ mStar`, then there exist
positive concentrations `xbar` and positive Michaelis–Menten parameters `(a, b)` such that the
Michaelis–Menten system parameterized by $\lambda = b^\eta_{m^*}$ has equilibrium `xbar` satisfying
`(SN1)` and `(SN2)`. -/
theorem michaelisMenten_SN1_SN2_of_isSNPair
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) (hrbar_ex : ∃ rbar, Γ.IsPosEquilibriumRate rbar)
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (xbar : M → ℝ) (a : E → ℝ) (b : E → M → ℝ) (κ : ℕ) (v w : M → ℝ),
      xbar ∈ posOrthant M ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 < b j m) ∧
      michaelisMentenDrift Γ a b η mStar xbar (b η mStar) = 0 ∧
      IsSN1 (spatialJacobian (michaelisMentenDrift Γ a b η mStar) xbar (b η mStar)) κ v w ∧
      IsSN2 (michaelisMentenDrift Γ a b η mStar) xbar (b η mStar) w := by
  obtain ⟨rbar₀, hrbar₀⟩ := hrbar_ex
  obtain ⟨r', κ, v, w, hr'_pos, hSN1, hw_dot, _⟩ :=
    exists_pos_root_hyperbolic_SN1_SN2 hSN hrbar₀ hη hne
  let xbar : M → ℝ := fun _ ↦ 1
  have hxbar : xbar ∈ posOrthant M := fun _ ↦ one_pos
  obtain ⟨rbar, hrbar, hposb⟩ :=
    exists_scaled_posEquilibriumRate_posb1 Γ hrbar₀ (fun j m _ ↦ hr'_pos j m) xbar
  have hposb' : ∀ j m, Γ.IsReactant j m →
      xbar m / ((1 : ℝ) * Γ.reactantCoeff j m) < rbar j / r' j m := fun j m hr ↦ by
    simpa [one_mul] using hposb j m hr
  let c : E → M → ℝ := fun _ _ ↦ 1
  let b := hillBParamArray Γ rbar r' c xbar
  let a := fun j ↦ hillAParam (rbar j) (b j) (c j) (Γ.reactantCoeff j) xbar
  have hb_pos : ∀ j m, 0 < b j m := hillBParamArray_pos Γ (fun _ _ ↦ one_pos) hxbar hposb'
  have ha_pos : ∀ j, 0 < a j := fun j ↦ hillAParam_pos (hrbar.1 j) (fun m ↦ (hb_pos j m).le) hxbar
  have hjac := spatialJacobian_hillDrift_calibrated Γ hrbar.1 (fun j m _ ↦ hr'_pos j m)
    (fun _ _ ↦ one_pos) hxbar hposb' η mStar
  exact ⟨xbar, a, b, κ, v, w, hxbar, ha_pos, hb_pos,
    hillDrift_calibrated_eq_zero Γ hrbar (fun _ _ ↦ one_pos) hxbar hposb' η mStar,
    hjac ▸ hSN1,
    isSN2_hillDrift_of_dot_ne_zero (hη ▸ J₁.isReactant mStar) (ha_pos η) (hb_pos η) hxbar hw_dot⟩

private lemma dist_one_eq_of_ne [Fintype M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hd : csDist J₁ J₂ = 1) {mStar : M} (hne : J₁ mStar ≠ J₂ mStar) :
    ∀ m : M, m ≠ mStar → J₁ m = J₂ m := by
  classical
  intro m hm
  by_contra hdiff
  have hsub : ({mStar, m} : Finset M) ⊆ Finset.univ.filter (fun n : M ↦ J₁ n ≠ J₂ n) := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · rw [Finset.mem_singleton.mp hn']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
  have hcard : 2 ≤ csDist J₁ J₂ := by
    rw [csDist_def]
    calc 2 = ({mStar, m} : Finset M).card := (Finset.card_pair hm.symm).symm
      _ ≤ (Finset.univ.filter fun n : M ↦ J₁ n ≠ J₂ n).card := Finset.card_le_card hsub
  omega

private lemma dist_one_epsRescale_zero_offdiag [Fintype M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hd : csDist J₁ J₂ = 1) {mStar : M} (hne : J₁ mStar ≠ J₂ mStar)
    (r' : E → M → ℝ) (j : E) {m n : M} (hmn : m ≠ n) :
    epsRescale J₁ J₂ r' (fun _ _ ↦ 0) 0 j m * epsRescale J₁ J₂ r' (fun _ _ ↦ 0) 0 j n = 0 := by
  have heq_other := dist_one_eq_of_ne hd hne
  by_cases hm : j = J₁ m ∨ j = J₂ m
  · have hn : ¬ (j = J₁ n ∨ j = J₂ n) := by
      rintro (h1 | h2)
      · rcases hm with hm1 | hm2
        · exact hmn (J₁.injective (hm1.symm.trans h1))
        · by_cases hms : m = mStar
          · have hn_ne : n ≠ mStar := fun h ↦ hmn (hms.trans h.symm)
            exact hmn (J₂.injective (hm2.symm.trans (h1.trans (heq_other n hn_ne))))
          · exact hmn (J₁.injective ((heq_other m hms).trans (hm2.symm.trans h1)))
      · rcases hm with hm1 | hm2
        · by_cases hns : n = mStar
          · have hm_ne : m ≠ mStar := fun h ↦ hmn (h.trans hns.symm)
            exact hmn (J₂.injective ((heq_other m hm_ne).symm.trans (hm1.symm.trans h2)))
          · exact hmn (J₁.injective (hm1.symm.trans (h2.trans (heq_other n hns).symm)))
        · exact hmn (J₂.injective (hm2.symm.trans h2))
    simp [epsRescale_apply, hn]
  · simp [epsRescale_apply, hm]

private lemma eps_zero_mmQuadForm_ne_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hd : csDist J₁ J₂ = 1) {mStar : M} {η j₂ : E}
    (hη : J₁ mStar = η) (hj₂ : J₂ mStar = j₂) (hne : η ≠ j₂)
    {rbar : E → ℝ} {r'₀ : E → M → ℝ} (hr'₀ : ∀ j m, 0 < r'₀ j m)
    (hbal : behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ +
      behaviorCoeff J₂ * behaviorMonomial J₂ r'₀ = 0)
    (hα₁ : behaviorCoeff J₁ ≠ 0)
    {xbar w v : M → ℝ}
    (hw_ker : w ᵥ* Γ.symbolicJacobian (epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0) = 0)
    (hw_dot : w ⬝ᵥ Γ.stoichCol η ≠ 0) (hv_m : v mStar ≠ 0)
    (hMM : behaviorCoeff J₂ / rbar η * (1 + 1 / Γ.reactantCoeff η mStar) ≠
      -(behaviorCoeff J₁ / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar))) :
    w ⬝ᵥ Γ.symbolicSecondDerivQuadForm
      (hillSecondDeriv Γ rbar (epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0) (fun _ _ ↦ 1) xbar) v ≠ 0 := by
  let r0 := epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0
  have heq_other := dist_one_eq_of_ne hd (hη ▸ hj₂ ▸ hne)
  have hcol_bal : behaviorCoeff J₁ * r'₀ η mStar + behaviorCoeff J₂ * r'₀ j₂ mStar = 0 := by
    have hprod_eq : (∏ m ∈ Finset.univ.erase mStar, r'₀ (J₁ m) m) =
        ∏ m ∈ Finset.univ.erase mStar, r'₀ (J₂ m) m :=
      Finset.prod_congr rfl fun m hm ↦ by rw [heq_other m (Finset.ne_of_mem_erase hm)]
    have hm1 : behaviorMonomial J₁ r'₀ =
        r'₀ η mStar * ∏ m ∈ Finset.univ.erase mStar, r'₀ (J₁ m) m := by
      rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar), hη]
    have hm2 : behaviorMonomial J₂ r'₀ =
        r'₀ j₂ mStar * ∏ m ∈ Finset.univ.erase mStar, r'₀ (J₁ m) m := by
      rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar),
        hj₂, hprod_eq]
    rw [hm1, hm2] at hbal
    have hfac : (behaviorCoeff J₁ * r'₀ η mStar + behaviorCoeff J₂ * r'₀ j₂ mStar) *
        ∏ m ∈ Finset.univ.erase mStar, r'₀ (J₁ m) m = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right (Finset.prod_pos fun m _ ↦ hr'₀ _ _).ne'
  have hw_other : ∀ m : M, m ≠ mStar → w ⬝ᵥ Γ.stoichCol (J₁ m) = 0 := fun m hm ↦ by
    have hc : (w ᵥ* Γ.symbolicJacobian r0) m = 0 := congrFun hw_ker m
    have hcol : ∀ k : M, Γ.symbolicJacobian r0 k m =
        Γ.stoichMatrix k (J₁ m) * r'₀ (J₁ m) m := fun k ↦ by
      rw [ChemicalNetwork.symbolicJacobian_apply, Finset.sum_eq_single (J₁ m)]
      · rw [Γ.activeDeriv_of_isReactant r0 (J₁.isReactant m)]
        simp [r0, epsRescale_apply]
      · intro j _ hj
        by_cases hrm : Γ.IsReactant j m
        · rw [Γ.activeDeriv_of_isReactant r0 hrm]
          have h2 : j ≠ J₂ m := fun h ↦ hj (h.trans (heq_other m hm).symm)
          simp [r0, epsRescale_apply, hj, h2]
        · rw [Γ.activeDeriv_of_not_isReactant r0 hrm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ (J₁ m)) hnot
    have hdot : (w ⬝ᵥ Γ.stoichCol (J₁ m)) * r'₀ (J₁ m) m = 0 := by
      rw [← hc]
      simp only [Matrix.vecMul, dotProduct, ChemicalNetwork.stoichCol_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]; ring
    exact (mul_eq_zero.mp hdot).resolve_right (hr'₀ _ _).ne'
  have hw_mStar : (w ⬝ᵥ Γ.stoichCol η) * r'₀ η mStar +
      (w ⬝ᵥ Γ.stoichCol j₂) * r'₀ j₂ mStar = 0 := by
    have hc : (w ᵥ* Γ.symbolicJacobian r0) mStar = 0 := congrFun hw_ker mStar
    have hcol : ∀ k : M, Γ.symbolicJacobian r0 k mStar =
        Γ.stoichMatrix k η * r'₀ η mStar + Γ.stoichMatrix k j₂ * r'₀ j₂ mStar := fun k ↦ by
      rw [ChemicalNetwork.symbolicJacobian_apply,
        ← Finset.sum_subset (s₁ := ({η, j₂} : Finset E)) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne, Γ.activeDeriv_of_isReactant r0 (hη ▸ J₁.isReactant mStar),
          Γ.activeDeriv_of_isReactant r0 (hj₂ ▸ J₂.isReactant mStar)]
        simp [r0, epsRescale_apply, hη, hj₂]
      · intro j _ hj
        have hj1 : j ≠ J₁ mStar := fun h ↦ hj (by simp [hη, h])
        have hj2 : j ≠ J₂ mStar := fun h ↦ hj (by simp [hj₂, h])
        by_cases hrm : Γ.IsReactant j mStar
        · rw [Γ.activeDeriv_of_isReactant r0 hrm]; simp [r0, epsRescale_apply, hj1, hj2]
        · rw [Γ.activeDeriv_of_not_isReactant r0 hrm, mul_zero]
    rw [← hc]
    simp only [Matrix.vecMul, dotProduct, ChemicalNetwork.stoichCol_def,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]; ring
  let d2 := hillSecondDeriv Γ rbar r0 (fun _ _ ↦ 1) xbar
  have hdiag_zero : ∀ j m, r0 j m = 0 → d2 j m m = 0 := fun j m h0 ↦ by
    simp [d2, hillSecondDeriv_diag, h0]
  have hq_collapse : w ⬝ᵥ Γ.symbolicSecondDerivQuadForm d2 v =
      ((w ⬝ᵥ Γ.stoichCol η) * d2 η mStar mStar +
        (w ⬝ᵥ Γ.stoichCol j₂) * d2 j₂ mStar mStar) * (v mStar) ^ 2 := by
    rw [Γ.dotProduct_symbolicSecondDerivQuadForm]
    have hinner : ∀ j : E,
        (∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv d2 j n₁ n₂ * v n₁ * v n₂) =
          ∑ n : M, Γ.activeSecondDeriv d2 j n n * (v n) ^ 2 := fun j ↦
      Finset.sum_congr rfl fun n₁ _ ↦ by
        rw [Finset.sum_eq_single n₁]
        · ring
        · intro n₂ _ hn₂
          by_cases hrm : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
          · rw [Γ.activeSecondDeriv_of_isReactant d2 hrm.1 hrm.2]
            have hm0 := dist_one_epsRescale_zero_offdiag hd (hη ▸ hj₂ ▸ hne) r'₀ j hn₂.symm
            rw [show d2 j n₁ n₂ = r0 j n₁ * r0 j n₂ / rbar j from
              hillSecondDeriv_offdiag Γ rbar r0 (fun _ _ ↦ 1) xbar j hn₂.symm,
              show r0 j n₁ * r0 j n₂ = 0 from hm0]
            ring
          · rw [Γ.activeSecondDeriv_of_not d2 hrm]; ring
        · intro hnot; exact absurd (Finset.mem_univ n₁) hnot
    simp_rw [hinner]
    trans ∑ j : E, ∑ n : M, (w ⬝ᵥ Γ.stoichCol j) * (Γ.activeSecondDeriv d2 j n n * (v n) ^ 2)
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    · rw [Finset.sum_comm, Finset.sum_eq_single mStar]
      · rw [← Finset.sum_subset (s₁ := ({η, j₂} : Finset E)) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne,
            Γ.activeSecondDeriv_of_isReactant d2 (hη ▸ J₁.isReactant mStar)
              (hη ▸ J₁.isReactant mStar),
            Γ.activeSecondDeriv_of_isReactant d2 (hj₂ ▸ J₂.isReactant mStar)
              (hj₂ ▸ J₂.isReactant mStar)]
          ring
        · intro j _ hj
          have hj1 : j ≠ J₁ mStar := fun h ↦ hj (by simp [hη, h])
          have hj2 : j ≠ J₂ mStar := fun h ↦ hj (by simp [hj₂, h])
          by_cases hrm : Γ.IsReactant j mStar
          · rw [Γ.activeSecondDeriv_of_isReactant d2 hrm hrm,
              hdiag_zero j mStar (by simp [r0, epsRescale_apply, hj1, hj2])]; ring
          · rw [Γ.activeSecondDeriv_of_not d2 (fun h ↦ hrm h.1)]; ring
      · intro n _ hn
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = J₁ n
        · rw [hj, hw_other n hn, zero_mul]
        · have hj2 : j ≠ J₂ n := fun h ↦ hj (h.trans (heq_other n hn).symm)
          by_cases hrm : Γ.IsReactant j n
          · rw [Γ.activeSecondDeriv_of_isReactant d2 hrm hrm,
              hdiag_zero j n (by simp [r0, epsRescale_apply, hj, hj2])]; ring
          · rw [Γ.activeSecondDeriv_of_not d2 (fun h ↦ hrm h.1)]; ring
      · intro hnot; exact absurd (Finset.mem_univ mStar) hnot
  rw [hq_collapse]
  have hratio : w ⬝ᵥ Γ.stoichCol j₂ =
      ((w ⬝ᵥ Γ.stoichCol η) / behaviorCoeff J₁) * behaviorCoeff J₂ := by
    have hr2 : r'₀ j₂ mStar ≠ 0 := (hr'₀ j₂ mStar).ne'
    have h1 : (w ⬝ᵥ Γ.stoichCol j₂) * behaviorCoeff J₁ * r'₀ j₂ mStar =
        (w ⬝ᵥ Γ.stoichCol η) * behaviorCoeff J₂ * r'₀ j₂ mStar := by
      have hα_sub : behaviorCoeff J₁ * r'₀ η mStar = -(behaviorCoeff J₂ * r'₀ j₂ mStar) := by
        linarith
      have hw_sub : (w ⬝ᵥ Γ.stoichCol j₂) * r'₀ j₂ mStar =
          -((w ⬝ᵥ Γ.stoichCol η) * r'₀ η mStar) := by linarith
      calc (w ⬝ᵥ Γ.stoichCol j₂) * behaviorCoeff J₁ * r'₀ j₂ mStar
        _ = behaviorCoeff J₁ * ((w ⬝ᵥ Γ.stoichCol j₂) * r'₀ j₂ mStar) := by ring
        _ = -(w ⬝ᵥ Γ.stoichCol η) * (behaviorCoeff J₁ * r'₀ η mStar) := by rw [hw_sub]; ring
        _ = (w ⬝ᵥ Γ.stoichCol η) * behaviorCoeff J₂ * r'₀ j₂ mStar := by rw [hα_sub]; ring
    have h2 : (w ⬝ᵥ Γ.stoichCol j₂) * behaviorCoeff J₁ =
        (w ⬝ᵥ Γ.stoichCol η) * behaviorCoeff J₂ := mul_right_cancel₀ hr2 h1
    rw [div_mul_eq_mul_div, eq_div_iff hα₁]
    exact h2
  have hd2_eta : d2 η mStar mStar = -(2 : ℝ) * r'₀ η mStar / xbar mStar +
      (r'₀ η mStar) ^ 2 / rbar η * (1 + 1 / Γ.reactantCoeff η mStar) := by
    simp only [d2, hillSecondDeriv_diag, r0, epsRescale_apply, hη, true_or, ↓reduceIte]; ring
  have hd2_j2 : d2 j₂ mStar mStar = -(2 : ℝ) * r'₀ j₂ mStar / xbar mStar +
      (r'₀ j₂ mStar) ^ 2 / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar) := by
    simp only [d2, hillSecondDeriv_diag, r0, epsRescale_apply, hj₂, or_true, ↓reduceIte]; ring
  have hsum_α : behaviorCoeff J₁ * d2 η mStar mStar + behaviorCoeff J₂ * d2 j₂ mStar mStar =
      -(r'₀ η mStar * r'₀ j₂ mStar) *
        (behaviorCoeff J₂ / rbar η * (1 + 1 / Γ.reactantCoeff η mStar) +
          behaviorCoeff J₁ / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar)) := by
    rw [hd2_eta, hd2_j2]
    have hα_sub1 : behaviorCoeff J₁ * r'₀ η mStar = -(behaviorCoeff J₂ * r'₀ j₂ mStar) := by
      linarith
    have hα_sub2 : behaviorCoeff J₂ * r'₀ j₂ mStar = -(behaviorCoeff J₁ * r'₀ η mStar) := by
      linarith
    have h1 : behaviorCoeff J₁ * ((r'₀ η mStar) ^ 2 / rbar η * (1 + 1 / Γ.reactantCoeff η mStar)) =
        -(r'₀ η mStar * r'₀ j₂ mStar) *
          (behaviorCoeff J₂ / rbar η * (1 + 1 / Γ.reactantCoeff η mStar)) := by
      calc behaviorCoeff J₁ * ((r'₀ η mStar) ^ 2 / rbar η * (1 + 1 / Γ.reactantCoeff η mStar))
        _ = (behaviorCoeff J₁ * r'₀ η mStar) *
              (r'₀ η mStar / rbar η * (1 + 1 / Γ.reactantCoeff η mStar)) := by ring
        _ = (-(behaviorCoeff J₂ * r'₀ j₂ mStar)) *
              (r'₀ η mStar / rbar η * (1 + 1 / Γ.reactantCoeff η mStar)) := by rw [hα_sub1]
        _ = _ := by ring
    have h2 : behaviorCoeff J₂ * ((r'₀ j₂ mStar) ^ 2 / rbar j₂ *
          (1 + 1 / Γ.reactantCoeff j₂ mStar)) =
        -(r'₀ η mStar * r'₀ j₂ mStar) *
          (behaviorCoeff J₁ / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar)) := by
      calc behaviorCoeff J₂ * ((r'₀ j₂ mStar) ^ 2 / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar))
        _ = (behaviorCoeff J₂ * r'₀ j₂ mStar) *
              (r'₀ j₂ mStar / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar)) := by ring
        _ = (-(behaviorCoeff J₁ * r'₀ η mStar)) *
              (r'₀ j₂ mStar / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar)) := by rw [hα_sub2]
        _ = _ := by ring
    have h0 : behaviorCoeff J₁ * (-(2 : ℝ) * r'₀ η mStar / xbar mStar) +
        behaviorCoeff J₂ * (-(2 : ℝ) * r'₀ j₂ mStar / xbar mStar) = 0 := by
      calc behaviorCoeff J₁ * (-(2 : ℝ) * r'₀ η mStar / xbar mStar) +
            behaviorCoeff J₂ * (-(2 : ℝ) * r'₀ j₂ mStar / xbar mStar)
        _ = -(2 : ℝ) * (behaviorCoeff J₁ * r'₀ η mStar + behaviorCoeff J₂ * r'₀ j₂ mStar) /
              xbar mStar := by ring
        _ = 0 := by rw [hcol_bal]; ring
    linarith [h0, h1, h2]
  have hsum_w : (w ⬝ᵥ Γ.stoichCol η) * d2 η mStar mStar +
      (w ⬝ᵥ Γ.stoichCol j₂) * d2 j₂ mStar mStar =
      ((w ⬝ᵥ Γ.stoichCol η) / behaviorCoeff J₁) *
        (behaviorCoeff J₁ * d2 η mStar mStar + behaviorCoeff J₂ * d2 j₂ mStar mStar) := by
    rw [hratio]; field_simp
  rw [hsum_w, hsum_α]
  refine mul_ne_zero (mul_ne_zero (div_ne_zero hw_dot hα₁) (mul_ne_zero
    (neg_ne_zero.mpr (mul_pos (hr'₀ η mStar) (hr'₀ j₂ mStar)).ne') ?_)) (pow_ne_zero 2 hv_m)
  intro h0
  exact hMM (eq_neg_of_add_eq_zero_left h0)

private lemma continuous_symbolicJacobian_adjugate
    [Fintype M] [DecidableEq M] [Fintype E] (Γ : ChemicalNetwork M E) :
    Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate) := by
  refine (continuous_matrix fun m n ↦ ?_).matrix_adjugate
  change Continuous fun r' : E → M → ℝ ↦ ∑ j : E, Γ.stoichMatrix m j * Γ.activeDeriv r' j n
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
  by_cases hr : Γ.IsReactant j n
  · rw [show (fun r' : E → M → ℝ ↦ Γ.activeDeriv r' j n) = fun r' ↦ r' j n from
      funext fun r' ↦ Γ.activeDeriv_of_isReactant r' hr]
    exact (continuous_apply n).comp (continuous_apply j)
  · rw [show (fun r' : E → M → ℝ ↦ Γ.activeDeriv r' j n) = fun _ ↦ 0 from
      funext fun r' ↦ Γ.activeDeriv_of_not_isReactant r' hr]
    exact continuous_const

private lemma continuous_mmQuadForm_adjugate
    [Fintype M] [DecidableEq M] [Fintype E] (Γ : ChemicalNetwork M E)
    (rbar : E → ℝ) (xbar : M → ℝ) (i₀ : M) :
    Continuous (fun r' : E → M → ℝ ↦
      (Γ.symbolicJacobian r').adjugate i₀ ⬝ᵥ
        Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar)
          (fun m ↦ (Γ.symbolicJacobian r').adjugate m i₀)) := by
  have hadj := continuous_symbolicJacobian_adjugate Γ
  have hfun : (fun r' : E → M → ℝ ↦
      (Γ.symbolicJacobian r').adjugate i₀ ⬝ᵥ
        Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar)
          (fun m ↦ (Γ.symbolicJacobian r').adjugate m i₀)) =
      fun r' ↦ ∑ m : M, (Γ.symbolicJacobian r').adjugate i₀ m *
        ∑ j : E, Γ.stoichMatrix m j *
          ∑ n₁ : M, ∑ n₂ : M,
            Γ.activeSecondDeriv (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar) j n₁ n₂ *
              (Γ.symbolicJacobian r').adjugate n₁ i₀ *
              (Γ.symbolicJacobian r').adjugate n₂ i₀ := rfl
  rw [hfun]
  refine continuous_finsetSum _ fun m _ ↦
    ((continuous_apply m).comp ((continuous_apply i₀).comp hadj)).mul <|
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul <|
        continuous_finsetSum _ fun n₁ _ ↦ continuous_finsetSum _ fun n₂ _ ↦ ?_
  have hd2_cont : Continuous (fun r' : E → M → ℝ ↦
      Γ.activeSecondDeriv (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar) j n₁ n₂) := by
    by_cases hrm : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
    · rw [show (fun r' : E → M → ℝ ↦
          Γ.activeSecondDeriv (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar) j n₁ n₂) =
          fun r' ↦ hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar j n₁ n₂ from
          funext fun r' ↦ Γ.activeSecondDeriv_of_isReactant _ hrm.1 hrm.2]
      by_cases heq : n₁ = n₂
      · subst heq
        have h1 : Continuous (fun r' : E → M → ℝ ↦ r' j n₁) :=
          (continuous_apply n₁).comp (continuous_apply j)
        have hEq : (fun r' : E → M → ℝ ↦ hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar j n₁ n₁) =
            fun r' ↦ -((1 : ℝ) + 1) * r' j n₁ / xbar n₁ +
              (r' j n₁) ^ 2 / rbar j * (1 + 1 / Γ.reactantCoeff j n₁) :=
          funext fun r' ↦ hillSecondDeriv_diag Γ rbar r' (fun _ _ ↦ 1) xbar j n₁
        rw [hEq]
        exact ((continuous_const.mul h1).div_const (xbar n₁)).add
          (((h1.pow 2).div_const (rbar j)).mul continuous_const)
      · have h1 : Continuous (fun r' : E → M → ℝ ↦ r' j n₁) :=
          (continuous_apply n₁).comp (continuous_apply j)
        have h2 : Continuous (fun r' : E → M → ℝ ↦ r' j n₂) :=
          (continuous_apply n₂).comp (continuous_apply j)
        have hEq : (fun r' : E → M → ℝ ↦ hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar j n₁ n₂) =
            fun r' ↦ r' j n₁ * r' j n₂ / rbar j :=
          funext fun r' ↦ hillSecondDeriv_offdiag Γ rbar r' (fun _ _ ↦ 1) xbar j heq
        rw [hEq]
        exact (h1.mul h2).div_const (rbar j)
    · rw [show (fun r' : E → M → ℝ ↦
          Γ.activeSecondDeriv (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar) j n₁ n₂) =
          fun _ ↦ 0 from funext fun r' ↦ Γ.activeSecondDeriv_of_not _ hrm]
      exact continuous_const
  exact (hd2_cont.mul ((continuous_apply i₀).comp ((continuous_apply n₁).comp hadj))).mul
    ((continuous_apply i₀).comp ((continuous_apply n₂).comp hadj))

private lemma continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_isSN1_of_det_trace_hyp [Fintype M] [DecidableEq M]
    {G : Matrix M M ℝ} {v w : M → ℝ}
    (hdet : G.det = 0) (htr : G.adjugate.trace ≠ 0)
    (hv_ne : v ≠ 0) (hv_ker : G *ᵥ v = 0)
    (hw_ne : w ≠ 0) (hw_ker : w ᵥ* G = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z G.charpoly = 0 → z ≠ 0 → z.re ≠ 0) :
    ∃ κ : ℕ, IsSN1 G κ v w := by
  have hrm : G.charpoly.rootMultiplicity 0 = 1 :=
    (rootMultiplicity_charpoly_zero_eq_one_iff G).mpr ⟨hdet, htr⟩
  let P : Polynomial ℂ := G.charpoly.map (algebraMap ℝ ℂ)
  let κ : ℕ := P.roots.countP (fun z : ℂ ↦ z.re < 0)
  refine ⟨κ, hrm, hv_ne, hv_ker, hw_ne, hw_ker, hhyp, rfl, ?_⟩
  have hcard : P.roots.card = Fintype.card M := by
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
      (Matrix.charpoly_monic G).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hroot0 : G.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic G).ne_zero, hrm]
    exact one_pos
  have hmem0 : (0 : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0, map_zero]
  let rs' := P.roots.erase 0
  have hcons : 0 ::ₘ rs' = P.roots := Multiset.cons_erase hmem0
  have hcount0 : P.roots.count 0 = 1 := by
    rw [Polynomial.count_roots, show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ), hrm]
  have h0_not_mem : (0 : ℂ) ∉ rs' := fun h ↦ by
    have he := Multiset.count_erase_self (0 : ℂ) P.roots
    have hc : 0 < rs'.count 0 := Multiset.count_pos.mpr h
    rw [hcount0] at he; change rs'.count 0 = 1 - 1 at he; omega
  have hrs'_re : ∀ z ∈ rs', z.re ≠ 0 := fun z hz ↦ by
    have hzne : z ≠ 0 := fun h0 ↦ h0_not_mem (h0 ▸ hz)
    have hmem : z ∈ P.roots := hcons ▸ Multiset.mem_cons_of_mem hz
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hmem
    exact hhyp z hmem hzne
  have hsum_rs' : ∀ ms : Multiset ℂ, (∀ z ∈ ms, z.re ≠ 0) →
      ms.countP (fun z : ℂ ↦ z.re < 0) + ms.countP (fun z : ℂ ↦ 0 < z.re) = ms.card := by
    intro ms
    induction ms using Multiset.induction_on with
    | empty => intro _; simp
    | cons a ms ih =>
      intro hnz
      have ha : a.re ≠ 0 := hnz a (Multiset.mem_cons_self a ms)
      have hms : ∀ z ∈ ms, z.re ≠ 0 := fun z hz ↦ hnz z (Multiset.mem_cons_of_mem hz)
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · rw [Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) ms hneg,
          Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) ms (not_lt.mpr hneg.le),
          Multiset.card_cons, ← ih hms]; omega
      · rw [Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) ms (not_lt.mpr hpos.le),
          Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ 0 < z.re) ms hpos,
          Multiset.card_cons, ← ih hms]; omega
  have hsum_rs'_eq := hsum_rs' rs' hrs'_re
  have hneg_eq : κ = rs'.countP (fun z : ℂ ↦ z.re < 0) := by
    change P.roots.countP (fun z : ℂ ↦ z.re < 0) = _
    rw [← hcons, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) rs' (by norm_num)]
  have hpos_eq : P.roots.countP (fun z : ℂ ↦ 0 < z.re) = rs'.countP (fun z : ℂ ↦ 0 < z.re) := by
    rw [← hcons, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) rs' (by norm_num)]
  have hcard_rs' : rs'.card + 1 = Fintype.card M := by
    have hc := congrArg Multiset.card hcons; rw [Multiset.card_cons, hcard] at hc; exact hc
  change P.roots.countP (fun z : ℂ ↦ 0 < z.re) = Fintype.card M - κ - 1
  omega

private lemma adjugate_row_vecMul_zero [Fintype M] [DecidableEq M]
    {G : Matrix M M ℝ} (hdet : G.det = 0) (i₀ : M) : G.adjugate i₀ ᵥ* G = 0 := by
  have hrow : G.adjugate i₀ = Pi.single i₀ (1 : ℝ) ᵥ* G.adjugate := by
    ext m; simp [Matrix.vecMul]
  rw [hrow, Matrix.vecMul_vecMul, Matrix.adjugate_mul, hdet, zero_smul, Matrix.vecMul_zero]

private lemma adjugate_col_mulVec_zero [Fintype M] [DecidableEq M]
    {G : Matrix M M ℝ} (hdet : G.det = 0) (i₀ : M) :
    G *ᵥ (fun m ↦ G.adjugate m i₀) = 0 := by
  have hcol : (fun m ↦ G.adjugate m i₀) = G.adjugate *ᵥ Pi.single i₀ (1 : ℝ) := by
    ext m; simp [Matrix.mulVec]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_mulVec]

private lemma exists_mm_pos_root_SN1_SN2_SN3_posb1
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) (hd : csDist J₁ J₂ = 1)
    {mStar : M} {η j₂ : E} (hη : J₁ mStar = η) (hj₂ : J₂ mStar = j₂) (hne : η ≠ j₂)
    {rbar : E → ℝ} (hrbar : Γ.IsPosEquilibriumRate rbar)
    (hMM : behaviorCoeff J₂ / rbar η * (1 + 1 / Γ.reactantCoeff η mStar) ≠
      -(behaviorCoeff J₁ / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar)))
    {xbar : M → ℝ} (hxbar : xbar ∈ posOrthant M) :
    ∃ (r' : E → M → ℝ) (κ : ℕ) (v w : M → ℝ),
      (∀ j m, 0 < r' j m) ∧
      (∀ j m, Γ.IsReactant j m → xbar m / Γ.reactantCoeff j m < rbar j / r' j m) ∧
      IsSN1 (Γ.symbolicJacobian r') κ v w ∧
      w ⬝ᵥ Γ.stoichCol η ≠ 0 ∧
      w ⬝ᵥ Γ.symbolicSecondDerivQuadForm
        (hillSecondDeriv Γ rbar r' (fun _ _ ↦ 1) xbar) v ≠ 0 := by
  classical
  obtain ⟨r'₀_raw, hr'₀_raw, hbal_raw, hP0_raw, hA0_raw, _, hw0_raw, hv0_raw⟩ :=
    exists_eps_zero_SN2_SN3 hSN hη (hj₂ ▸ hne)
  let termB : E → M → ℝ := fun k n ↦ |r'₀_raw k n * xbar n / (Γ.reactantCoeff k n * rbar k)|
  let Mbound : ℝ := 1 + ∑ k : E, ∑ n : M, termB k n
  have hMbound_pos : 0 < Mbound := by
    have hnn : 0 ≤ ∑ k : E, ∑ n : M, termB k n :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let μ : ℝ := Mbound⁻¹
  have hμ_pos : 0 < μ := inv_pos.mpr hMbound_pos
  let r'₀ : E → M → ℝ := fun j m ↦ μ * r'₀_raw j m
  have hr'₀ : ∀ j m, 0 < r'₀ j m := fun j m ↦ mul_pos hμ_pos (hr'₀_raw j m)
  have hbal : behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ +
      behaviorCoeff J₂ * behaviorMonomial J₂ r'₀ = 0 := by
    have hm : ∀ J : ChildSelection Γ, behaviorMonomial J r'₀ =
        μ ^ Fintype.card M * behaviorMonomial J r'₀_raw := fun J ↦ by
      simp [behaviorMonomial_def, r'₀, Finset.prod_mul_distrib]
    rw [hm J₁, hm J₂]
    calc behaviorCoeff J₁ * (μ ^ Fintype.card M * behaviorMonomial J₁ r'₀_raw) +
          behaviorCoeff J₂ * (μ ^ Fintype.card M * behaviorMonomial J₂ r'₀_raw)
      _ = μ ^ Fintype.card M * (behaviorCoeff J₁ * behaviorMonomial J₁ r'₀_raw +
            behaviorCoeff J₂ * behaviorMonomial J₂ r'₀_raw) := by ring
      _ = 0 := by rw [hbal_raw, mul_zero]
  let r'_lim := epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0
  let r'_lim_raw := epsRescale J₁ J₂ r'₀_raw (fun _ _ ↦ 0) 0
  have hG0_eq : Γ.symbolicJacobian r'_lim = μ • Γ.symbolicJacobian r'_lim_raw := by
    ext m n
    simp only [ChemicalNetwork.symbolicJacobian_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hrm : Γ.IsReactant j n
    · rw [Γ.activeDeriv_of_isReactant _ hrm, Γ.activeDeriv_of_isReactant _ hrm]
      dsimp only [r'_lim, r'_lim_raw, r'₀]; rw [epsRescale_apply, epsRescale_apply]
      split_ifs <;> ring
    · rw [Γ.activeDeriv_of_not_isReactant _ hrm, Γ.activeDeriv_of_not_isReactant _ hrm]; ring
  let G₀ := Γ.symbolicJacobian r'_lim
  have hP0 : G₀.det = 0 := by
    dsimp only [G₀]; rw [hG0_eq, Matrix.det_smul, hP0_raw, mul_zero]
  have hA0 : G₀.adjugate.trace ≠ 0 := by
    dsimp only [G₀]
    rw [hG0_eq, Matrix.adjugate_smul, Matrix.trace_smul, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hμ_pos.ne') hA0_raw
  have hbound_lim : ∀ j m, Γ.IsReactant j m →
      r'_lim j m < Γ.reactantCoeff j m * rbar j / xbar m := fun j m hrm ↦ by
    have hs : 0 < Γ.reactantCoeff j m := Γ.isReactant_iff_pos.mp hrm
    have hrhs_pos : 0 < Γ.reactantCoeff j m * rbar j / xbar m :=
      div_pos (mul_pos hs (hrbar.1 j)) (hxbar m)
    dsimp only [r'_lim]; rw [epsRescale_apply]; split_ifs
    · have hle1 : termB j m ≤ ∑ n : M, termB j n :=
        Finset.single_le_sum (f := fun n ↦ termB j n) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
      have hle2 : (∑ n : M, termB j n) ≤ ∑ k : E, ∑ n : M, termB k n :=
        Finset.single_le_sum (f := fun k ↦ ∑ n : M, termB k n)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hlt : r'₀_raw j m * xbar m / (Γ.reactantCoeff j m * rbar j) < Mbound :=
        (le_abs_self _).trans_lt (by linarith [hle1.trans hle2])
      have h1 : r'₀_raw j m * xbar m < Mbound * (Γ.reactantCoeff j m * rbar j) := by
        linarith [(div_lt_iff₀ (mul_pos hs (hrbar.1 j))).mp hlt]
      dsimp only [r'₀, μ]
      rw [lt_div_iff₀ (hxbar m), inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hMbound_pos]
      linarith
    · simpa using hrhs_pos
  -- Step 1: perturb from `ε = 0` to small `ε > 0` keeping `r' < s * rbar / xbar` and `Q ≠ 0`.
  let rbar_aux : E → M → ℝ := fun _ _ ↦ 1
  have hr0_aux : epsRescale J₁ J₂ r'₀ rbar_aux 0 = r'_lim := by
    ext j m; simp [r'_lim, epsRescale_apply]
  obtain ⟨r'Fun, _, htend, hev⟩ := exists_tendsto_simple_root_of_eps_zero hSN.1 (hη ▸ hj₂ ▸ hne)
    hr'₀ (fun _ _ ↦ one_pos) hbal (by rw [hr0_aux, ChemicalNetwork.adjTracePoly_def]; exact hA0)
  have htend' : Tendsto r'Fun (𝓝 0) (𝓝 r'_lim) := by rwa [hr0_aux] at htend
  obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset M), G₀.adjugate i₀ i₀ ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero hA0
  have hw₀_ker : G₀.adjugate i₀ ᵥ* G₀ = 0 := adjugate_row_vecMul_zero hP0 i₀
  have hv₀_ker : G₀ *ᵥ (fun m ↦ G₀.adjugate m i₀) = 0 := adjugate_col_mulVec_zero hP0 i₀
  have hw₀_dot : G₀.adjugate i₀ ⬝ᵥ Γ.stoichCol η ≠ 0 := by
    have hsm : μ • (G₀.adjugate i₀ ᵥ* Γ.symbolicJacobian r'_lim_raw) = 0 := by
      rw [← Matrix.vecMul_smul, ← hG0_eq]
      exact hw₀_ker
    exact hw0_raw _ (fun h0 ↦ hi₀ (congrFun h0 i₀))
      ((smul_eq_zero.mp hsm).resolve_left hμ_pos.ne')
  have hv₀_m : G₀.adjugate mStar i₀ ≠ 0 := by
    have hsm : μ • (Γ.symbolicJacobian r'_lim_raw *ᵥ (fun m ↦ G₀.adjugate m i₀)) = 0 := by
      rw [← Matrix.smul_mulVec, ← hG0_eq]
      exact hv₀_ker
    exact hv0_raw (fun m ↦ G₀.adjugate m i₀) (fun h0 ↦ hi₀ (congrFun h0 i₀))
      ((smul_eq_zero.mp hsm).resolve_left hμ_pos.ne')
  have hQ₀_ne : G₀.adjugate i₀ ⬝ᵥ Γ.symbolicSecondDerivQuadForm
      (hillSecondDeriv Γ rbar r'_lim (fun _ _ ↦ 1) xbar) (fun m ↦ G₀.adjugate m i₀) ≠ 0 :=
    eps_zero_mmQuadForm_ne_zero hd hη hj₂ hne hr'₀ hbal hSN.1.2.1
      hw₀_ker hw₀_dot hv₀_m hMM
  let slopeP : (E → M → ℝ) → ℝ := fun r' ↦
    ∑ J ∈ Finset.univ.filter (fun J : ChildSelection Γ ↦ J mStar = η),
      behaviorCoeff J * ∏ m ∈ Finset.univ.erase mStar, r' (J m) m
  let constP : (E → M → ℝ) → ℝ := fun r' ↦
    ∑ J ∈ Finset.univ.filter (fun J : ChildSelection Γ ↦ J mStar ≠ η),
      behaviorCoeff J * behaviorMonomial J r'
  have hcont_slopeP : Continuous slopeP := continuous_finsetSum _ fun J _ ↦
    continuous_const.mul <| continuous_finsetProd _ fun m _ ↦
      (continuous_apply m).comp (continuous_apply (J m))
  have hcont_constP : Continuous constP := continuous_finsetSum _ fun J _ ↦
    continuous_const.mul <| continuous_finsetProd _ fun m _ ↦
      (continuous_apply m).comp (continuous_apply (J m))
  have hP_update : ∀ (r' : E → M → ℝ) (ρ : ℝ),
      Γ.behaviorPoly (updateEntry r' η mStar ρ) = slopeP r' * ρ + constP r' := fun r' ρ ↦ by
    rw [ChemicalNetwork.behaviorPoly_eq_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : ChildSelection Γ ↦ J mStar = η)]
    congr 1
    · simp only [slopeP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [behaviorMonomial_updateEntry_of_eq (Finset.mem_filter.mp hJ).2]; ring
    · exact Finset.sum_congr rfl fun J hJ ↦ by
        rw [behaviorMonomial_updateEntry_of_ne (Finset.mem_filter.mp hJ).2]
  have hslope0 : slopeP r'_lim ≠ 0 := by
    have hmul : r'_lim η mStar * slopeP r'_lim =
        (symbolicModifiedJacobian Γ r'_lim mStar η).det := by
      rw [det_symbolicModifiedJacobian_eq_sum r'_lim (hη ▸ J₁.isReactant mStar),
        Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      split_ifs with hJ
      · rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar),
          hJ]; ring
      · ring
    intro hs0
    rw [hs0, mul_zero, det_symbolicModifiedJacobian_epsRescale_zero hSN.1 hη (hj₂ ▸ hne)] at hmul
    exact mul_ne_zero hSN.1.2.1 (behaviorMonomial_pos J₁ fun j m _ ↦ hr'₀ j m).ne' hmul.symm
  have hadj := continuous_symbolicJacobian_adjugate Γ
  have hdiag_c : Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate i₀ i₀) :=
    (continuous_apply i₀).comp ((continuous_apply i₀).comp hadj)
  have hdot_c : Continuous (fun r' : E → M → ℝ ↦
      (Γ.symbolicJacobian r').adjugate i₀ ⬝ᵥ Γ.stoichCol η) :=
    continuous_finsetSum _ fun m _ ↦
      ((continuous_apply m).comp ((continuous_apply i₀).comp hadj)).mul continuous_const
  have hQ_c := continuous_mmQuadForm_adjugate Γ rbar xbar i₀
  have hbound_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j m, Γ.IsReactant j m →
      r'Fun ε j m < Γ.reactantCoeff j m * rbar j / xbar m := by
    rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro m
    by_cases hrm : Γ.IsReactant j m
    · have h1 := (((continuous_apply m).comp (continuous_apply j)).continuousAt.tendsto.comp
        htend').eventually (Iio_mem_nhds (hbound_lim j m hrm))
      filter_upwards [h1] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall fun _ hr ↦ absurd hr hrm
  have hall_ev1 := hev.and <| hbound_ev.and <|
    ((hcont_slopeP.continuousAt.tendsto.comp htend').eventually_ne hslope0).and <|
    ((hdiag_c.continuousAt.tendsto.comp htend').eventually_ne hi₀).and <|
    ((hdot_c.continuousAt.tendsto.comp htend').eventually_ne hw₀_dot).and <|
    (hQ_c.continuousAt.tendsto.comp htend').eventually_ne hQ₀_ne
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hall_ev1
  obtain ⟨⟨hpos₁, hP₁, hA₁, _⟩, hbound₁, hslope₁, hdiag₁, hdot₁, hQ₁⟩ := hδ₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; linarith : dist (δ₁ / 2) 0 < δ₁)
  let r'₁ := r'Fun (δ₁ / 2)
  have hr'₁_pos : ∀ j m, 0 < r'₁ j m := hpos₁ (half_pos hδ₁_pos)
  -- Step 2: clear off-`mStar` zero diagonal entries of `G₁` by tiny `δ > 0`.
  let G₁ := Γ.symbolicJacobian r'₁
  choose jNeg hjNeg_lt hjNeg_react using
    pos_equilib_exists_negative_stoich_reactant hrbar ⟨J₁, hSN.1.2.1⟩
  let nudge : ℝ → E → M → ℝ := fun δ j m ↦
    if m ≠ mStar ∧ G₁ m m = 0 ∧ j = jNeg m then r'₁ j m + δ else r'₁ j m
  have hnudge0 : nudge 0 = r'₁ := by ext j m; dsimp [nudge]; split_ifs <;> simp
  have hcont_nudge : Continuous nudge := continuous_pi fun j ↦ continuous_pi fun m ↦ by
    dsimp [nudge]; split_ifs <;> [exact continuous_const.add continuous_id; exact continuous_const]
  let ρNew : ℝ → ℝ := fun δ ↦ -constP (nudge δ) / slopeP (nudge δ)
  have hρNew0 : ρNew 0 = r'₁ η mStar := by
    dsimp [ρNew]; rw [hnudge0]
    have h0 := hP_update r'₁ (r'₁ η mStar)
    rw [updateEntry_self_eq, hP₁] at h0
    have hslope₁' : slopeP r'₁ ≠ 0 := hslope₁
    rw [show -constP r'₁ = slopeP r'₁ * r'₁ η mStar by linarith, mul_div_cancel_left₀ _ hslope₁']
  have htend_ρNew : Tendsto ρNew (𝓝 0) (𝓝 (r'₁ η mStar)) := by
    rw [← hρNew0]
    exact ((hcont_constP.comp hcont_nudge).neg.continuousAt.div
      (hcont_slopeP.comp hcont_nudge).continuousAt (by simpa [hnudge0] using hslope₁)).tendsto
  let r'₂Fun : ℝ → E → M → ℝ := fun δ ↦ updateEntry (nudge δ) η mStar (ρNew δ)
  have htend_r'₂ : Tendsto r'₂Fun (𝓝 0) (𝓝 r'₁) := by
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro m
    by_cases hjm : j = η ∧ m = mStar
    · have hfun : (fun δ ↦ r'₂Fun δ j m) = ρNew := by ext δ; simp [r'₂Fun, hjm.1, hjm.2]
      rw [hfun, hjm.1, hjm.2]; exact htend_ρNew
    · have hfun : (fun δ ↦ r'₂Fun δ j m) = fun δ ↦ nudge δ j m := by
        ext δ; exact updateEntry_of_ne (nudge δ) η mStar (ρNew δ) (not_and_or.mp hjm)
      rw [hfun, ← hnudge0]
      exact ((continuous_apply m).comp ((continuous_apply j).comp hcont_nudge)).continuousAt.tendsto
  have htr_c : Continuous (Γ.adjTracePoly : (E → M → ℝ) → ℝ) :=
    continuous_finsetSum _ fun m _ ↦ (continuous_apply m).comp ((continuous_apply m).comp hadj)
  have hbound_ev2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j m, Γ.IsReactant j m →
      r'₂Fun δ j m < Γ.reactantCoeff j m * rbar j / xbar m := by
    rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro m
    by_cases hrm : Γ.IsReactant j m
    · have h1 := (((continuous_apply m).comp (continuous_apply j)).continuousAt.tendsto.comp
        htend_r'₂).eventually (Iio_mem_nhds (hbound₁ j m hrm))
      filter_upwards [h1] with δ hδ _
      exact hδ
    · exact Filter.Eventually.of_forall fun _ hr ↦ absurd hr hrm
  have hall_ev2 := (htend_ρNew.eventually (Ioi_mem_nhds (hr'₁_pos η mStar))).and <|
    hbound_ev2.and <|
    ((hcont_slopeP.comp hcont_nudge).continuousAt.eventually_ne
      (by simpa [hnudge0] using hslope₁)).and <|
    ((htr_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hA₁).and <|
    ((hdiag_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hdiag₁).and <|
    ((hdot_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hdot₁).and <|
    (hQ_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hQ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hall_ev2
  have hδ₂_half : 0 < δ₂ / 2 := half_pos hδ₂_pos
  obtain ⟨hρ_pos, hbound₂, hslope₂, hA₂, hdiag₂, hdot₂, hQ₂⟩ := hδ₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₂_half]; linarith : dist (δ₂ / 2) 0 < δ₂)
  let r'₂ := r'₂Fun (δ₂ / 2)
  have hr'₂_pos : ∀ j m, 0 < r'₂ j m := updateEntry_pos (fun j m ↦ by
    dsimp [nudge]; split_ifs <;> linarith [hr'₁_pos j m]) η mStar hρ_pos
  have hP₂ : Γ.behaviorPoly r'₂ = 0 := by
    have hs : slopeP (nudge (δ₂ / 2)) ≠ 0 := hslope₂
    dsimp [r'₂, r'₂Fun, ρNew]; rw [hP_update, mul_div_cancel₀ _ hs]; ring
  let G₂ := Γ.symbolicJacobian r'₂
  have hG₂_off_diag : ∀ m : M, m ≠ mStar → G₂ m m ≠ 0 := fun m hm ↦ by
    have hcol_eq : ∀ j : E, r'₂ j m = nudge (δ₂ / 2) j m := fun j ↦
      updateEntry_of_ne (nudge (δ₂ / 2)) η mStar (ρNew (δ₂ / 2)) (Or.inr hm)
    by_cases hG10 : G₁ m m = 0
    · have hval : G₂ m m = G₁ m m + Γ.stoichMatrix m (jNeg m) * (δ₂ / 2) := by
        simp only [G₂, G₁, ChemicalNetwork.symbolicJacobian_apply]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (jNeg m)),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ (jNeg m))]
        have her : ∑ j ∈ Finset.univ.erase (jNeg m), Γ.stoichMatrix m j * Γ.activeDeriv r'₂ j m =
            ∑ j ∈ Finset.univ.erase (jNeg m), Γ.stoichMatrix m j * Γ.activeDeriv r'₁ j m := by
          refine Finset.sum_congr rfl fun j hj ↦ congrArg (Γ.stoichMatrix m j * ·) ?_
          by_cases hr : Γ.IsReactant j m
          · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr, hcol_eq]
            simp [nudge, Finset.ne_of_mem_erase hj]
          · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]
        rw [her, Γ.activeDeriv_of_isReactant r'₂ (hjNeg_react m),
          Γ.activeDeriv_of_isReactant r'₁ (hjNeg_react m), hcol_eq]
        simp [nudge, hm, hG10]; ring
      rw [hval, hG10, zero_add]
      exact (mul_neg_of_neg_of_pos (hjNeg_lt m) hδ₂_half).ne
    · have heq : G₂ m m = G₁ m m := by
        simp only [G₂, G₁, ChemicalNetwork.symbolicJacobian_apply]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (Γ.stoichMatrix m j * ·) ?_
        by_cases hr : Γ.IsReactant j m
        · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr, hcol_eq]
          simp [nudge, hG10]
        · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]
      rw [heq]; exact hG10
  have hG₂_card : (Finset.univ.filter fun m : M ↦ G₂ m m = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      (by_contra fun h ↦ hG₂_off_diag a h (Finset.mem_filter.mp ha).2 : a = mStar).trans
        (by_contra fun h ↦ hG₂_off_diag b h (Finset.mem_filter.mp hb).2 : b = mStar).symm
  -- Step 3: diagonal column scaling `t` near `1` preserving strict `posb1` and `Q ≠ 0`.
  let scaleR : (M → ℝ) → E → M → ℝ := fun t j m ↦ r'₂ j m * t m
  have hscale_cont : Continuous scaleR :=
    continuous_pi fun j ↦ continuous_pi fun m ↦ continuous_const.mul (continuous_apply m)
  let QofT : (M → ℝ) → ℝ := fun t ↦
    G₂.adjugate i₀ ⬝ᵥ Γ.symbolicSecondDerivQuadForm
      (hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar)
      (fun m ↦ (t m)⁻¹ * G₂.adjugate m i₀)
  have hQofT_cont : ContinuousAt QofT (fun _ ↦ 1) := by
    have hfun : QofT = fun t ↦ ∑ m : M, G₂.adjugate i₀ m *
        ∑ j : E, Γ.stoichMatrix m j *
          ∑ n₁ : M, ∑ n₂ : M,
            Γ.activeSecondDeriv (hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar) j n₁ n₂ *
              ((t n₁)⁻¹ * G₂.adjugate n₁ i₀) *
              ((t n₂)⁻¹ * G₂.adjugate n₂ i₀) := rfl
    rw [hfun]
    refine continuousAt_finset_sum_real _ _ fun m _ ↦ continuousAt_const.mul <|
      continuousAt_finset_sum_real _ _ fun j _ ↦ continuousAt_const.mul <|
        continuousAt_finset_sum_real _ _ fun n₁ _ ↦
          continuousAt_finset_sum_real _ _ fun n₂ _ ↦ ?_
    have hd2_t : ContinuousAt (fun t : M → ℝ ↦
        Γ.activeSecondDeriv (hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar) j n₁ n₂)
        (fun _ ↦ 1) := by
      by_cases hrm : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
      · rw [show (fun t : M → ℝ ↦
            Γ.activeSecondDeriv (hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar) j n₁ n₂) =
            fun t ↦ hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar j n₁ n₂ from
            funext fun t ↦ Γ.activeSecondDeriv_of_isReactant _ hrm.1 hrm.2]
        by_cases heq : n₁ = n₂
        · subst heq
          have h1 : ContinuousAt (fun t : M → ℝ ↦ scaleR t j n₁) (fun _ ↦ 1) :=
            ((continuous_apply n₁).comp ((continuous_apply j).comp hscale_cont)).continuousAt
          have hEq : (fun t : M → ℝ ↦
              hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar j n₁ n₁) =
              fun t ↦ -((1 : ℝ) + 1) * scaleR t j n₁ / xbar n₁ +
                (scaleR t j n₁) ^ 2 / rbar j * (1 + 1 / Γ.reactantCoeff j n₁) :=
            funext fun t ↦ hillSecondDeriv_diag Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar j n₁
          rw [hEq]
          exact ((continuousAt_const.mul h1).div_const (xbar n₁)).add
            (((h1.pow 2).div_const (rbar j)).mul continuousAt_const)
        · have h1 : ContinuousAt (fun t : M → ℝ ↦ scaleR t j n₁) (fun _ ↦ 1) :=
            ((continuous_apply n₁).comp ((continuous_apply j).comp hscale_cont)).continuousAt
          have h2 : ContinuousAt (fun t : M → ℝ ↦ scaleR t j n₂) (fun _ ↦ 1) :=
            ((continuous_apply n₂).comp ((continuous_apply j).comp hscale_cont)).continuousAt
          have hEq : (fun t : M → ℝ ↦
              hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar j n₁ n₂) =
              fun t ↦ scaleR t j n₁ * scaleR t j n₂ / rbar j :=
            funext fun t ↦ hillSecondDeriv_offdiag Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar j heq
          rw [hEq]
          exact (h1.mul h2).div_const (rbar j)
      · rw [show (fun t : M → ℝ ↦
            Γ.activeSecondDeriv (hillSecondDeriv Γ rbar (scaleR t) (fun _ _ ↦ 1) xbar) j n₁ n₂) =
            fun _ ↦ 0 from funext fun t ↦ Γ.activeSecondDeriv_of_not _ hrm]
        exact continuousAt_const
    have hinv1 : ContinuousAt (fun t : M → ℝ ↦ (t n₁)⁻¹ * G₂.adjugate n₁ i₀) (fun _ ↦ 1) :=
      (((continuous_apply n₁).continuousAt).inv₀ one_ne_zero).mul continuousAt_const
    have hinv2 : ContinuousAt (fun t : M → ℝ ↦ (t n₂)⁻¹ * G₂.adjugate n₂ i₀) (fun _ ↦ 1) :=
      (((continuous_apply n₂).continuousAt).inv₀ one_ne_zero).mul continuousAt_const
    exact (hd2_t.mul hinv1).mul hinv2
  have hQofT_one : QofT (fun _ ↦ 1) ≠ 0 := by
    have hs1 : scaleR (fun _ ↦ 1) = r'₂ := by ext j m; simp [scaleR]
    simpa [QofT, hs1] using hQ₂
  have hbound_t_ev : ∀ᶠ t in 𝓝 (fun _ : M ↦ (1 : ℝ)), ∀ j m, Γ.IsReactant j m →
      scaleR t j m < Γ.reactantCoeff j m * rbar j / xbar m := by
    rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro m
    by_cases hrm : Γ.IsReactant j m
    · have h1 : ContinuousAt (fun t : M → ℝ ↦ scaleR t j m) (fun _ ↦ 1) :=
        ((continuous_apply m).comp ((continuous_apply j).comp hscale_cont)).continuousAt
      have hev_jm := h1.eventually (Iio_mem_nhds (by simpa [scaleR] using hbound₂ j m hrm))
      filter_upwards [hev_jm] with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ hr ↦ absurd hr hrm
  obtain ⟨ε_t, hε_t_pos, hε_t⟩ := Metric.eventually_nhds_iff.mp
    ((hQofT_cont.eventually_ne hQofT_one).and hbound_t_ev)
  obtain ⟨t, ht_pos, ht_near, hdet₃, htr₃, hhyp₃⟩ :=
    exists_diagonal_mul_hyperbolic_of_simple_zero G₂ hP₂ hA₂ hG₂_card hε_t_pos
  have ht_dist : dist t (fun _ ↦ (1 : ℝ)) < ε_t := by
    rw [dist_pi_lt_iff hε_t_pos]
    intro m
    simpa [Real.dist_eq] using ht_near m
  obtain ⟨hQ₃, hbound₃⟩ := hε_t ht_dist
  let r'₃ := scaleR t
  have hG₃_eq : Γ.symbolicJacobian r'₃ = G₂ * Matrix.diagonal t := by
    ext m n
    rw [ChemicalNetwork.symbolicJacobian_apply, Matrix.mul_diagonal,
      show G₂ m n = Γ.symbolicJacobian r'₂ m n from rfl,
      ChemicalNetwork.symbolicJacobian_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hr : Γ.IsReactant j n
    · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr]; dsimp [r'₃, scaleR]
      ring
    · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]; ring
  let w₃ : M → ℝ := G₂.adjugate i₀
  let v₃ : M → ℝ := fun m ↦ (t m)⁻¹ * G₂.adjugate m i₀
  have hw₃_ker : w₃ ᵥ* Γ.symbolicJacobian r'₃ = 0 := by
    rw [hG₃_eq, ← Matrix.vecMul_vecMul, adjugate_row_vecMul_zero hP₂ i₀, Matrix.zero_vecMul]
  have hv₃_ker : Γ.symbolicJacobian r'₃ *ᵥ v₃ = 0 := by
    have hdiag_v : Matrix.diagonal t *ᵥ v₃ = fun m ↦ G₂.adjugate m i₀ := by
      ext m; simp [v₃, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (ht_pos m).ne']
    rw [hG₃_eq, ← Matrix.mulVec_mulVec, hdiag_v, adjugate_col_mulVec_zero hP₂ i₀]
  obtain ⟨κ, hSN1⟩ := exists_isSN1_of_det_trace_hyp
    (by rwa [hG₃_eq]) (by rwa [hG₃_eq])
    (fun h0 ↦ hdiag₂ ((mul_eq_zero.mp (congrFun h0 i₀)).resolve_left
      (inv_ne_zero (ht_pos i₀).ne'))) hv₃_ker
    (fun h0 ↦ hdiag₂ (congrFun h0 i₀)) hw₃_ker
    (fun z hz hzne ↦ hhyp₃ z (by rwa [← hG₃_eq]) hzne)
  have hposb₃ : ∀ j m, Γ.IsReactant j m → xbar m / Γ.reactantCoeff j m < rbar j / r'₃ j m := by
    intro j m hrm
    have hs : 0 < Γ.reactantCoeff j m := Γ.isReactant_iff_pos.mp hrm
    have hr3_pos : 0 < r'₃ j m := mul_pos (hr'₂_pos j m) (ht_pos m)
    have hlt := (lt_div_iff₀ (hxbar m)).mp (hbound₃ j m hrm)
    rw [div_lt_div_iff₀ hs hr3_pos]
    linarith
  exact ⟨r'₃, κ, v₃, w₃, fun j m ↦ mul_pos (hr'₂_pos j m) (ht_pos m), hposb₃, hSN1, hdot₂, hQ₃⟩

/-- **Theorem (`\ref{SNMM}`):** let `(J₁, J₂)` be an SN-pair at distance `1` with unique differing
species `mStar` (`J₁ mStar = η ≠ j₂ = J₂ mStar`), let `rbar` be a positive equilibrium rate vector
satisfying `\eqref{MMcond}`,
$$\frac{\alpha_{\mathbf{J}_2}}{\bar{r}_\eta}\Bigl(1 + \frac{1}{s^\eta_{m^*}}\Bigr) \neq
  -\frac{\alpha_{\mathbf{J}_1}}{\bar{r}_{j_2}}\Bigl(1 + \frac{1}{s^{j_2}_{m^*}}\Bigr).$$
Then there exist positive concentration `xbar` and positive Michaelis–Menten parameters `(a, b)`
such that the Michaelis–Menten ODE system parameterized by $\lambda = b^\eta_{m^*}$ satisfies
`HasSaddleNodeBifurcation` (equilibrium, `(SN1)`–`(SN3)`, fold branch, equilibrium count, and
hyperbolic stable manifold dimensions `κ` and `κ + 1`) on `posOrthant M ×ˢ Ioi 0`. -/
theorem michaelisMenten_saddleNode_of_dist_one
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) (hd : csDist J₁ J₂ = 1)
    {mStar : M} {η j₂ : E} (hη : J₁ mStar = η) (hj₂ : J₂ mStar = j₂) (hne : η ≠ j₂)
    {rbar : E → ℝ} (hrbar : Γ.IsPosEquilibriumRate rbar)
    (hMM : behaviorCoeff J₂ / rbar η * (1 + 1 / Γ.reactantCoeff η mStar) ≠
      -(behaviorCoeff J₁ / rbar j₂ * (1 + 1 / Γ.reactantCoeff j₂ mStar))) :
    ∃ (xbar : M → ℝ) (a : E → ℝ) (b : E → M → ℝ) (κ : ℕ) (v w : M → ℝ),
      xbar ∈ posOrthant M ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 < b j m) ∧
      HasSaddleNodeBifurcation (michaelisMentenDrift Γ a b η mStar)
        (posOrthant M ×ˢ Ioi (0 : ℝ)) xbar (b η mStar) κ v w := by
  let xbar : M → ℝ := fun _ ↦ 1
  have hxbar : xbar ∈ posOrthant M := fun _ ↦ one_pos
  obtain ⟨r', κ, v, w, hr'_pos, hposb, hSN1, hw_dot, hQ_ne⟩ :=
    exists_mm_pos_root_SN1_SN2_SN3_posb1 hSN hd hη hj₂ hne hrbar hMM hxbar
  have hposb' : ∀ j m, Γ.IsReactant j m →
      xbar m / ((1 : ℝ) * Γ.reactantCoeff j m) < rbar j / r' j m := fun j m hr ↦ by
    simpa [one_mul] using hposb j m hr
  let c : E → M → ℝ := fun _ _ ↦ 1
  let b := hillBParamArray Γ rbar r' c xbar
  let a := fun j ↦ hillAParam (rbar j) (b j) (c j) (Γ.reactantCoeff j) xbar
  have hb_pos : ∀ j m, 0 < b j m := hillBParamArray_pos Γ (fun _ _ ↦ one_pos) hxbar hposb'
  have ha_pos : ∀ j, 0 < a j := fun j ↦ hillAParam_pos (hrbar.1 j) (fun m ↦ (hb_pos j m).le) hxbar
  have heq : michaelisMentenDrift Γ a b η mStar xbar (b η mStar) = 0 :=
    hillDrift_calibrated_eq_zero Γ hrbar (fun _ _ ↦ one_pos) hxbar hposb' η mStar
  have hjac : spatialJacobian (michaelisMentenDrift Γ a b η mStar) xbar (b η mStar) =
      Γ.symbolicJacobian r' :=
    spatialJacobian_hillDrift_calibrated Γ hrbar.1 (fun j m _ ↦ hr'_pos j m) (fun _ _ ↦ one_pos)
      hxbar hposb' η mStar
  have hSN2 : IsSN2 (michaelisMentenDrift Γ a b η mStar) xbar (b η mStar) w :=
    isSN2_hillDrift_of_dot_ne_zero (hη ▸ J₁.isReactant mStar) (ha_pos η) (hb_pos η) hxbar hw_dot
  have hSN3 : IsSN3 (michaelisMentenDrift Γ a b η mStar) xbar (b η mStar) v w := by
    rw [isSN3_iff, fderiv_fderiv_hillDrift_calibrated Γ hrbar.1 (fun j m _ ↦ hr'_pos j m)
      (fun _ _ ↦ one_pos) hxbar hposb' η mStar v]
    exact hQ_ne
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (M → ℝ) × ℝ ↦ michaelisMentenDrift Γ a b η mStar p.1 p.2)
      (posOrthant M ×ˢ Ioi (0 : ℝ)) :=
    hillDrift_contDiffOn Γ a c η mStar (fun j m ↦ (hb_pos j m).le)
  exact ⟨xbar, a, b, κ, v, w, hxbar, ha_pos, hb_pos,
    hasSaddleNodeBifurcation_of_SN ((isOpen_posOrthant M).prod isOpen_Ioi)
      ⟨hxbar, hb_pos η mStar⟩ hg_cd heq (hjac ▸ hSN1) hSN2 hSN3⟩

end MichaelisMentenTheorems

section HillAndMainTheorems

variable {M E : Type*}

/-- **Theorem (`\ref{SNH}`):** if a chemical reaction network $\Gamma$ admits a positive equilibrium
rate vector and an SN-pair `(J₁, J₂)` with `J₁ mStar = η ≠ J₂ mStar`, then there exist positive
concentration `xbar` and positive Hill parameters `(a, b, c)` such that the Hill ODE system
parameterized by $\lambda = b^\eta_{m^*}$ satisfies `HasSaddleNodeBifurcation` on
`posOrthant M ×ˢ Ioi 0`. -/
theorem hill_saddleNode_of_isSNPair
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) (hrbar_ex : ∃ rbar, Γ.IsPosEquilibriumRate rbar)
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (xbar : M → ℝ) (a : E → ℝ) (b c : E → M → ℝ) (κ : ℕ) (v w : M → ℝ),
      xbar ∈ posOrthant M ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 < b j m) ∧ (∀ j m, 0 < c j m) ∧
      HasSaddleNodeBifurcation (hillDrift Γ a b c η mStar)
        (posOrthant M ×ˢ Ioi (0 : ℝ)) xbar (b η mStar) κ v w := by
  obtain ⟨rbar₀, hrbar₀⟩ := hrbar_ex
  obtain ⟨r', κ, v, w, hr'_pos, hSN1, hw_dot, hv_m⟩ :=
    exists_pos_root_hyperbolic_SN1_SN2 hSN hrbar₀ hη hne
  let xbar : M → ℝ := fun _ ↦ 1
  have hxbar : xbar ∈ posOrthant M := fun _ ↦ one_pos
  obtain ⟨rbar, hrbar, hposb₁⟩ :=
    exists_scaled_posEquilibriumRate_posb1 Γ hrbar₀ (fun j m _ ↦ hr'_pos j m) xbar
  let c₁ : E → M → ℝ := fun _ _ ↦ 1
  let c₂ : E → M → ℝ := updateEntry c₁ η mStar 2
  have hQ_diff :
      w ⬝ᵥ Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c₂ xbar) v -
      w ⬝ᵥ Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c₁ xbar) v =
      (w ⬝ᵥ Γ.stoichCol η) * (-(r' η mStar / xbar mStar) * (v mStar) ^ 2) := by
    rw [Γ.dotProduct_symbolicSecondDerivQuadForm, Γ.dotProduct_symbolicSecondDerivQuadForm,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single η]
    · rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single mStar]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single mStar]
        · have hr : Γ.IsReactant η mStar := hη ▸ J₁.isReactant mStar
          rw [Γ.activeSecondDeriv_of_isReactant _ hr hr, Γ.activeSecondDeriv_of_isReactant _ hr hr,
            hillSecondDeriv_diag, hillSecondDeriv_diag]
          simp only [c₂, c₁, updateEntry_apply, and_self, ↓reduceIte]
          ring
        · intro n₂ _ hn₂
          by_cases hr : Γ.IsReactant η mStar ∧ Γ.IsReactant η n₂
          · rw [Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2,
              Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2,
              hillSecondDeriv_offdiag _ _ _ _ _ _ hn₂.symm,
              hillSecondDeriv_offdiag _ _ _ _ _ _ hn₂.symm]
            ring
          · rw [Γ.activeSecondDeriv_of_not _ hr, Γ.activeSecondDeriv_of_not _ hr]; ring
        · intro hnot; exact absurd (Finset.mem_univ mStar) hnot
      · intro n₁ _ hn₁
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
        by_cases hr : Γ.IsReactant η n₁ ∧ Γ.IsReactant η n₂
        · rw [Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2,
            Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2]
          have hceq : c₂ η n₁ = c₁ η n₁ := updateEntry_of_ne c₁ η mStar 2 (Or.inr hn₁)
          by_cases h12 : n₁ = n₂
          · subst h12
            rw [hillSecondDeriv_diag, hillSecondDeriv_diag, hceq]; ring
          · rw [hillSecondDeriv_offdiag _ _ _ _ _ _ h12,
              hillSecondDeriv_offdiag _ _ _ _ _ _ h12]; ring
        · rw [Γ.activeSecondDeriv_of_not _ hr, Γ.activeSecondDeriv_of_not _ hr]; ring
      · intro hnot; exact absurd (Finset.mem_univ mStar) hnot
    · intro j _ hj
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n₁ _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
      by_cases hr : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
      · rw [Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2,
          Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2]
        have hceq : c₂ j n₁ = c₁ j n₁ := updateEntry_of_ne c₁ η mStar 2 (Or.inl hj)
        by_cases h12 : n₁ = n₂
        · subst h12
          rw [hillSecondDeriv_diag, hillSecondDeriv_diag, hceq]; ring
        · rw [hillSecondDeriv_offdiag _ _ _ _ _ _ h12,
            hillSecondDeriv_offdiag _ _ _ _ _ _ h12]; ring
      · rw [Γ.activeSecondDeriv_of_not _ hr, Γ.activeSecondDeriv_of_not _ hr]; ring
    · intro hnot; exact absurd (Finset.mem_univ η) hnot
  obtain ⟨c, hc_ge, hQ_ne⟩ : ∃ c : E → M → ℝ, (∀ j m, 1 ≤ c j m) ∧
      w ⬝ᵥ Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c xbar) v ≠ 0 := by
    by_cases h1 : w ⬝ᵥ Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c₁ xbar) v ≠ 0
    · exact ⟨c₁, fun _ _ ↦ le_rfl, h1⟩
    · refine ⟨c₂, fun j m ↦ by dsimp only [c₂, c₁]; rw [updateEntry_apply]; split_ifs <;> norm_num,
        ?_⟩
      have h10 : w ⬝ᵥ Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c₁ xbar) v = 0 :=
        not_not.mp h1
      rw [h10, sub_zero] at hQ_diff
      rw [hQ_diff]
      exact mul_ne_zero hw_dot (mul_ne_zero
        (neg_ne_zero.mpr (div_pos (hr'_pos η mStar) (hxbar mStar)).ne') (pow_ne_zero 2 hv_m))
  have hc_pos : ∀ j m, 0 < c j m := fun j m ↦ zero_lt_one.trans_le (hc_ge j m)
  have hposb : ∀ j m, Γ.IsReactant j m →
      xbar m / (c j m * Γ.reactantCoeff j m) < rbar j / r' j m := fun j m hrm ↦ by
    have hs : 0 < Γ.reactantCoeff j m := Γ.isReactant_iff_pos.mp hrm
    have hle : xbar m / (c j m * Γ.reactantCoeff j m) ≤ xbar m / Γ.reactantCoeff j m := by
      refine div_le_div_of_nonneg_left (hxbar m).le hs ?_
      nlinarith [hc_ge j m]
    exact hle.trans_lt (hposb₁ j m hrm)
  let b := hillBParamArray Γ rbar r' c xbar
  let a := fun j ↦ hillAParam (rbar j) (b j) (c j) (Γ.reactantCoeff j) xbar
  have hb_pos : ∀ j m, 0 < b j m := hillBParamArray_pos Γ hc_pos hxbar hposb
  have ha_pos : ∀ j, 0 < a j := fun j ↦ hillAParam_pos (hrbar.1 j) (fun m ↦ (hb_pos j m).le) hxbar
  have heq : hillDrift Γ a b c η mStar xbar (b η mStar) = 0 :=
    hillDrift_calibrated_eq_zero Γ hrbar hc_pos hxbar hposb η mStar
  have hjac : spatialJacobian (hillDrift Γ a b c η mStar) xbar (b η mStar) =
      Γ.symbolicJacobian r' :=
    spatialJacobian_hillDrift_calibrated Γ hrbar.1 (fun j m _ ↦ hr'_pos j m) hc_pos
      hxbar hposb η mStar
  have hSN2 : IsSN2 (hillDrift Γ a b c η mStar) xbar (b η mStar) w :=
    isSN2_hillDrift_of_dot_ne_zero (hη ▸ J₁.isReactant mStar) (ha_pos η) (hb_pos η) hxbar hw_dot
  have hSN3 : IsSN3 (hillDrift Γ a b c η mStar) xbar (b η mStar) v w := by
    rw [isSN3_iff, fderiv_fderiv_hillDrift_calibrated Γ hrbar.1 (fun j m _ ↦ hr'_pos j m) hc_pos
      hxbar hposb η mStar v]
    exact hQ_ne
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (M → ℝ) × ℝ ↦ hillDrift Γ a b c η mStar p.1 p.2)
      (posOrthant M ×ˢ Ioi (0 : ℝ)) :=
    hillDrift_contDiffOn Γ a c η mStar (fun j m ↦ (hb_pos j m).le)
  exact ⟨xbar, a, b, c, κ, v, w, hxbar, ha_pos, hb_pos, hc_pos,
    hasSaddleNodeBifurcation_of_SN ((isOpen_posOrthant M).prod isOpen_Ioi)
      ⟨hxbar, hb_pos η mStar⟩ hg_cd heq (hjac ▸ hSN1) hSN2 hSN3⟩

/-- **Main Theorem (`\ref{SNmy}`):** if a chemical reaction network $\Gamma$ admits a positive
equilibrium rate vector and an SN-pair `(J₁, J₂)` with `J₁ mStar = η ≠ J₂ mStar`, then there exists
a smooth one-parameter family of monotone chemical reaction rate functions $f(x, \lambda)$ on
`posOrthant M ×ˢ Ioi 0` — with $\lambda$ appearing solely in reaction $\eta$ — such that
$\dot{x} = S f(x, \lambda)$ undergoes a saddle-node bifurcation at a positive equilibrium
$(\bar{x}, \lambda^*)$. -/
theorem crn_saddleNode_of_isSNPair
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) (hrbar_ex : ∃ rbar, Γ.IsPosEquilibriumRate rbar)
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (f : E → (M → ℝ) → ℝ → ℝ) (xbar : M → ℝ) (lamStar : ℝ) (κ : ℕ) (v w : M → ℝ),
      xbar ∈ posOrthant M ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : E, Γ.IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : E, j ≠ η → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation (fun x lam ↦ Γ.crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant M ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := by
  obtain ⟨xbar, a, b, c, κ, v, w, hxbar, ha_pos, hb_pos, hc_pos, hbif⟩ :=
    hill_saddleNode_of_isSNPair hSN hrbar_ex hη hne
  refine ⟨hillParamRate Γ a b c η mStar, xbar, b η mStar, κ, v, w, hxbar, hb_pos η mStar,
    fun lam hlam j ↦ ?_, fun j hj x lam₁ lam₂ ↦ ?_, hbif⟩
  · refine hillRate_isMonotoneChemicalOn Γ (ha_pos j) (fun m ↦ ?_) (hc_pos j)
    rw [updateEntry_apply]; split_ifs
    · exact (mem_Ioi.mp hlam).le
    · exact (hb_pos j m).le
  · simp only [hillParamRate_def]
    congr 1; ext m
    rw [updateEntry_of_ne b η mStar lam₁ (Or.inl hj),
      updateEntry_of_ne b η mStar lam₂ (Or.inl hj)]

/-- **Corollary (`\ref{mindist1}`):** if a subnetwork $\Gamma \subseteq \tilde{\Gamma}$ possesses an
SN-pair `(J₁, J₂)` and `(J₁', J₂')` is a minimal-distance extension to $\tilde{\Gamma}$ matching
outside $\Gamma$, then `(J₁', J₂')` is an SN-pair of $\tilde{\Gamma}$ and whenever $\tilde{\Gamma}$
admits a positive equilibrium rate vector, $\tilde{\Gamma}$ undergoes a monotone chemical
saddle-node bifurcation parameterized by any differing reaction $\eta = \tilde{\mathbf{J}}_1(m^*)$.
-/
theorem crn_saddleNode_of_isSubnetwork
    {M' E' : Type*} [Fintype M] [DecidableEq M] [DecidableEq E]
    [Fintype M'] [DecidableEq M'] [Fintype E'] [DecidableEq E']
    {Γ : ChemicalNetwork M E} {Γ' : ChemicalNetwork M' E'} {ιM : M ↪ M'} {ιE : E ↪ E'}
    (hsub : IsSubnetwork Γ Γ' ιM ιE)
    {J₁ J₂ : ChildSelection Γ} (hSN : IsSNPair J₁ J₂)
    {J₁' J₂' : ChildSelection Γ'}
    (hmin : IsMinimalDistance J₁' J₂')
    (hext₁ : ∀ m : M, J₁' (ιM m) = ιE (J₁ m))
    (hext₂ : ∀ m : M, J₂' (ιM m) = ιE (J₂ m))
    (houtside : ∀ m' : M', m' ∉ Set.range ιM → J₁' m' = J₂' m')
    (hrbar'_ex : ∃ rbar', Γ'.IsPosEquilibriumRate rbar')
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    IsSNPair J₁' J₂' ∧
    ∃ (f : E' → (M' → ℝ) → ℝ → ℝ) (xbar : M' → ℝ) (lamStar : ℝ) (κ : ℕ) (v w : M' → ℝ),
      xbar ∈ posOrthant M' ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : E', Γ'.IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : E', j ≠ ιE η → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation (fun x lam ↦ Γ'.crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant M' ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := by
  have hSN' : IsSNPair J₁' J₂' := hSN.of_isSubnetwork hsub hmin hext₁ hext₂ houtside
  have hη' : J₁' (ιM mStar) = ιE η := by rw [hext₁, hη]
  have hne' : ιE η ≠ J₂' (ιM mStar) := by
    rw [hext₂]; exact fun h ↦ hne (ιE.injective h)
  exact ⟨hSN', crn_saddleNode_of_isSNPair hSN' hrbar'_ex hη' hne'⟩

/-- Distance-1 specialization of **Corollary (`\ref{mindist1}`)** and its remark: when
`csDist J₁ J₂ = 1`, minimality in $\tilde{\Gamma}$ is automatic for any nonzero extension
`(J₁', J₂')` agreeing outside $\Gamma$, yielding both `IsSNPair J₁' J₂'` and a monotone chemical
saddle-node bifurcation in $\tilde{\Gamma}$. -/
theorem crn_saddleNode_of_isSubnetwork_dist_one
    {M' E' : Type*} [Fintype M] [DecidableEq M] [DecidableEq E]
    [Fintype M'] [DecidableEq M'] [Fintype E'] [DecidableEq E']
    {Γ : ChemicalNetwork M E} {Γ' : ChemicalNetwork M' E'} {ιM : M ↪ M'} {ιE : E ↪ E'}
    (hsub : IsSubnetwork Γ Γ' ιM ιE)
    {J₁ J₂ : ChildSelection Γ} (hSN : IsSNPair J₁ J₂) (hd : csDist J₁ J₂ = 1)
    {J₁' J₂' : ChildSelection Γ'} (h1' : IsNonzeroCS J₁') (h2' : IsNonzeroCS J₂')
    (hext₁ : ∀ m : M, J₁' (ιM m) = ιE (J₁ m))
    (hext₂ : ∀ m : M, J₂' (ιM m) = ιE (J₂ m))
    (houtside : ∀ m' : M', m' ∉ Set.range ιM → J₁' m' = J₂' m')
    (hrbar'_ex : ∃ rbar', Γ'.IsPosEquilibriumRate rbar')
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    IsSNPair J₁' J₂' ∧
    ∃ (f : E' → (M' → ℝ) → ℝ → ℝ) (xbar : M' → ℝ) (lamStar : ℝ) (κ : ℕ) (v w : M' → ℝ),
      xbar ∈ posOrthant M' ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : E', Γ'.IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : E', j ≠ ιE η → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation (fun x lam ↦ Γ'.crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant M' ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := by
  have hSN' : IsSNPair J₁' J₂' :=
    hSN.of_isSubnetwork_dist_one hsub hd h1' h2' hext₁ hext₂ houtside
  have hη' : J₁' (ιM mStar) = ιE η := by rw [hext₁, hη]
  have hne' : ιE η ≠ J₂' (ιM mStar) := by
    rw [hext₂]; exact fun h ↦ hne (ιE.injective h)
  exact ⟨hSN', crn_saddleNode_of_isSNPair hSN' hrbar'_ex hη' hne'⟩

end HillAndMainTheorems

end Papers.arxiv_2209_14705
