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

public import Papers.arxiv_2204_03677.SecondDualDefs
public import Papers.arxiv_2204_03677.FirstDualSingularity

/-!
# Second Dual Difference Operator $\mathcal{D}_2$: Singularity Condition $(D_2)$

This module verifies, under standard Lean axioms, condition $(D_2)$
(`satisfiesSingularityCond_ag2SecondCoeff`) and `HasLinearFactorDenominators`
(`hasLinearFactorDenominators_ag2SecondDualOp`) for the second $AG_2$ dual difference operator
`ag2SecondDualOp`, using exact singularity-set characterizations and $m = 1$ pole-zero
cancellations across the three $G_2$ Weyl orbits $4\beta_1$, $2\beta_1$, and $2\alpha_1$.

## Main declarations

* `ag2SecondCoeff_four_smul_ag2Beta_zero_eq_listProd`,
  `ag2SecondCoeff_four_smul_ag2Beta_one_eq_reducedListProd`,
  `ag2SecondCoeff_two_smul_ag2Beta_zero_eq_ratListProd`,
  `ag2SecondCoeff_two_smul_ag2Alpha_zero_eq_listProd`,
  `ag2SecondCoeff_two_smul_ag2Alpha_one_eq_reducedListProd`: positive-root factor-list
  decompositions of $a_\tau^{(2)}$ on the three $W$-orbit representatives (including the
  `m = 1` pole-zero cancellations on $4\beta_1$ and $2\alpha_1$).
* `mem_singularitySet_twoAG2Shifts_four_smul_ag2Beta_zero`,
  `mem_singularitySet_twoAG2Shifts_two_smul_ag2Beta_zero`,
  `mem_singularitySet_twoAG2Shifts_two_smul_ag2Alpha_zero`: exact singularity sets $S_{4\beta_1}$,
  $S_{2\beta_1}$, and $S_{2\alpha_1}$ inside `twoAG2Shifts ω`.
* `satisfiesSingularityCond_ag2SecondCoeff`, `hasLinearFactorDenominators_ag2SecondDualOp`:
  condition $(D_2)$ for `ag2SecondCoeff ω m` and `HasLinearFactorDenominators` for
  `ag2SecondDualOp ω m`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 6 (, line 1140): `satisfiesSingularityCond_ag2SecondCoeff`,
`hasLinearFactorDenominators_ag2SecondDualOp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

section SecondDualSingularity

private lemma ratLinFactor_telescope {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0)
    (num₁ pole₁ num₂ pole₂ : ℂ) (hcancel : pole₂ + num₂ = pole₁) :
    ratLinFactor γ num₁ pole₁ * ratLinFactor γ num₂ pole₂ =
      ratLinFactor γ (pole₁ + num₁ - pole₂) pole₂ := by
  have hL : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ pole₁) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hγ pole₁)
  rw [ratLinFactor_eq_div hγ, ratLinFactor_eq_div hγ, ratLinFactor_eq_div hγ, hcancel,
    div_mul_div_cancel₀ hL, add_sub_cancel]

private lemma ag2Alpha_ne_zero' {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) : ag2Alpha ω i ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Alpha_self_ne_zero hω i)

private lemma ag2Beta_ne_zero' {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) : ag2Beta ω i ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Beta_self_ne_zero hω i)

private lemma ag2Alpha_ne_ag2Beta' {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    ag2Alpha ω i ≠ ag2Beta ω j := by
  intro h
  have hsq := congrArg (fun v ↦ bilinPair v v) h
  rw [bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self] at hsq
  exact pow_ne_zero 2 hω (by linear_combination hsq / 2)

private noncomputable def ag2PosRootVec (ω : ℂ) : Fin 6 → (Fin 2 → ℂ)
  | 0 => ag2Alpha ω 0
  | 1 => ag2Alpha ω 1
  | 2 => ag2Alpha ω 2
  | 3 => ag2Beta ω 0
  | 4 => ag2Beta ω 1
  | 5 => ag2Beta ω 2

private lemma ag2PosRootVec_injective {ω : ℂ} (hω : ω ≠ 0) :
    Function.Injective (ag2PosRootVec ω) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [ag2PosRootVec] at hij
  all_goals first
    | rfl
    | exact absurd hij ((ag2Alpha_injective hω).ne (by decide))
    | exact absurd hij ((ag2Beta_injective hω).ne (by decide))
    | exact absurd hij (ag2Alpha_ne_ag2Beta' hω _ _)
    | exact absurd hij (ag2Alpha_ne_ag2Beta' hω _ _).symm

private lemma ag2PosRootVec_mem_reducedPosRoots {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (k : Fin 6) : ag2PosRootVec ω k ∈ (ag2Config ω hω m hm).reducedPosRoots := by
  rw [ag2Config_reducedPosRoots, mem_g2PosRoots]
  fin_cases k
  · exact Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩)
  · exact Or.inl (mem_g2LongPosRoots.mpr ⟨1, rfl⟩)
  · exact Or.inl (mem_g2LongPosRoots.mpr ⟨2, rfl⟩)
  · exact Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩)
  · exact Or.inr (mem_g2ShortPosRoots.mpr ⟨1, rfl⟩)
  · exact Or.inr (mem_g2ShortPosRoots.mpr ⟨2, rfl⟩)

private lemma not_dvd_affineLinearForm_of_ne {cfg : RootConfig 2}
    {α : Fin 2 → ℂ} (hα : α ∈ cfg.reducedPosRoots) (c : ℂ)
    {β : Fin 2 → ℂ} (hβ : β ∈ cfg.reducedPosRoots) (d : ℂ) (hne : α = β → c ≠ d) :
    ¬ (affineLinearForm α (c * bilinPair α α) ∣
      affineLinearForm β (d * bilinPair β β)) := by
  have hα0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)
  have hβ0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hβ)
  have hpα := prime_affineLinearForm hα0 (c * bilinPair α α)
  intro hd
  refine not_associated_affineLinearForm_of_mem_reducedPosRoots
    (q₁ := (α, c * bilinPair α α)) (q₂ := (β, d * bilinPair β β)) hα hβ ?_
    (hpα.irreducible.associated_of_dvd (prime_affineLinearForm hβ0 _).irreducible hd)
  intro heq; obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [← h1] at h2
  have hni := cfg.nonisotropic α (cfg.posRoots_subset_roots
    (cfg.reducedPosRoots_subset_posRoots hα))
  exact hne h1 (mul_right_cancel₀ hni h2)

private lemma not_dvd_listProd_affineLinearForm {cfg : RootConfig 2}
    {α : Fin 2 → ℂ} (hα : α ∈ cfg.reducedPosRoots) (c : ℂ)
    (U : List ((Fin 2 → ℂ) × ℂ)) (hU : ∀ q ∈ U, q.1 ∈ cfg.reducedPosRoots)
    (hne : ∀ q ∈ U, α = q.1 → c ≠ q.2) :
    ¬ (affineLinearForm α (c * bilinPair α α) ∣
      (U.map fun q ↦ affineLinearForm q.1 (q.2 * bilinPair q.1 q.1)).prod) := by
  have hpα := prime_affineLinearForm
    (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)) (c * bilinPair α α)
  induction U with
  | nil => exact hpα.not_dvd_one
  | cons q tl ih =>
    rw [List.map_cons, List.prod_cons]
    exact hpα.not_dvd_mul
      (not_dvd_affineLinearForm_of_ne hα c (hU q List.mem_cons_self) q.2
        (hne q List.mem_cons_self))
      (ih (fun r hr ↦ hU r (List.mem_cons_of_mem q hr))
        fun r hr ↦ hne r (List.mem_cons_of_mem q hr))

private lemma satisfiesSingularityCondAt_of_ratFactorList {cfg : RootConfig 2}
    {S : Finset (Fin 2 → ℂ)} {A : (Fin 2 → ℂ) → Finset ℕ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    {τ : Fin 2 → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (L : List ((Fin 2 → ℂ) × ℚ × ℚ))
    (ha : a τ = algebraMap ℂ (RatFuncn 2) κ *
      (L.map (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1)
        ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod)
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots)
    (hnodup : (L.map (fun x ↦ (x.1, (x.2.1 : ℂ)))).Nodup)
    (hset : ∀ p : (Fin 2 → ℂ) × ℂ,
      p ∈ singularitySet cfg S A τ ↔ p ∈ L.map (fun x ↦ (x.1, (x.2.1 : ℂ))))
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 ≠ y.2.2) :
    SatisfiesSingularityCondAt cfg S A a τ := by
  classical
  let polesL : List ((Fin 2 → ℂ) × ℂ) := L.map (fun x ↦ (x.1, (x.2.1 : ℂ)))
  have hT_eq : singularitySet cfg S A τ = polesL.toFinset := by
    ext p; rw [hset p, List.mem_toFinset]
  let P_poly : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C κ *
      (L.map (fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1))).prod
  have hprod_den :
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
        (L.map (fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
    rw [hT_eq, List.prod_toFinset _ hnodup, List.map_map]; rfl
  have hclear : a τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P_poly := by
    rw [ha, hprod_den]
    have hlist : ∀ M : List ((Fin 2 → ℂ) × ℚ × ℚ),
        (∀ x ∈ M, x.1 ∈ cfg.reducedPosRoots) →
        (M.map (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1)
          ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod *
          algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
            (M.map (fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (M.map (fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1))).prod := by
      intro M hM
      induction M with
      | nil => simp
      | cons x tl ih =>
        have hx0 : x.1 ≠ 0 := cfg.ne_zero_of_mem_posRoots
          (cfg.reducedPosRoots_subset_posRoots (hM x List.mem_cons_self))
        have hden_ne : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
            (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hx0 _)
        have hadd : (x.2.1 : ℂ) * bilinPair x.1 x.1 +
            ((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1 =
            (x.2.2 : ℂ) * bilinPair x.1 x.1 := by push_cast; ring
        have htl := ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
        simp only [List.map_cons, List.prod_cons, map_mul]
        rw [ratLinFactor_eq_div hx0, hadd]
        set N := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1))
        set D := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1))
        set Ftl := (tl.map (fun x ↦ ratLinFactor x.1
          (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1)
          ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod
        set Dtl := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (tl.map (fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod
        rw [show (N / D * Ftl) * (D * Dtl) = (N * (D / D)) * (Ftl * Dtl) by ring,
          div_self hden_ne, mul_one, htl]
    rw [mul_assoc, hlist L hred]
    simp [P_poly, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq]
  have hndvd : ∀ p ∈ singularitySet cfg S A τ,
      ¬ (affineLinearForm p.1 (p.2 * bilinPair p.1 p.1) ∣ P_poly) := by
    intro p hp hdvd
    obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp ((hset p).mp hp)
    have hx_red := hred x hxL
    have hx0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hx_red)
    have hprime := prime_affineLinearForm hx0 ((x.2.1 : ℂ) * bilinPair x.1 x.1)
    have hnot_C : ¬ (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1) ∣ MvPolynomial.C κ) :=
      fun hc ↦ hprime.not_isUnit (isUnit_of_dvd_unit hc
        (IsUnit.map MvPolynomial.C (Ne.isUnit hκ)))
    have hdvd_list := (hprime.dvd_or_dvd hdvd).resolve_left hnot_C
    have hnd := not_dvd_listProd_affineLinearForm hx_red (x.2.1 : ℂ)
      (L.map fun y ↦ (y.1, (y.2.2 : ℂ)))
      (fun q hq ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact hred y hy)
      (fun q hq h1 hc ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
        exact hdisj x hxL y hy h1 (Rat.cast_injective hc))
    simp only [List.map_map, Function.comp_def] at hnd
    exact hnd hdvd_list
  let T := singularitySet cfg S A τ
  have hT_red : ∀ p ∈ T, p.1 ∈ cfg.reducedPosRoots := fun p hp ↦ (mem_singularitySet.mp hp).1
  let Q_τ := ∏ p ∈ T, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)
  have hQ_ne : Q_τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    affineLinearForm_ne_zero
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots (hT_red p hp))) _
  have ha_eq : a τ = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P_poly /
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q_τ :=
    (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)).mpr hclear
  refine (satisfiesSingularityCondAt_iff cfg S A a τ).mpr ⟨fun α hα c ↦ ?_, ⟨P_poly, hclear⟩⟩
  have hnot_dvd_sub : ∀ (U : Finset ((Fin 2 → ℂ) × ℂ)),
      (∀ p ∈ U, p.1 ∈ cfg.reducedPosRoots) → (α, c) ∉ U →
      ¬ (affineLinearForm α (c * bilinPair α α) ∣
        ∏ p ∈ U, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) := by
    intro U hU hnot
    have hpα := prime_affineLinearForm
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)) (c * bilinPair α α)
    induction U using Finset.induction_on with
    | empty => exact hpα.not_dvd_one
    | insert p U' hpU ih =>
      rw [Finset.mem_insert, not_or] at hnot
      rw [Finset.prod_insert hpU]
      exact hpα.not_dvd_mul
        (not_dvd_affineLinearForm_of_ne hα c (hU p (Finset.mem_insert_self p U')) p.2
          fun h1 hc ↦ hnot.1 (Prod.ext h1 hc))
        (ih (fun q hq ↦ hU q (Finset.mem_insert_of_mem hq)) hnot.2)
  by_cases hmem : (α, c) ∈ T
  · have hsplit : Q_τ = affineLinearForm α (c * bilinPair α α) *
        ∏ p ∈ T.erase (α, c), affineLinearForm p.1 (p.2 * bilinPair p.1 p.1) :=
      (Finset.mul_prod_erase T (fun p ↦ affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) hmem).symm
    have hndvd_erase := hnot_dvd_sub (T.erase (α, c))
      (fun p hp ↦ hT_red p (Finset.mem_of_mem_erase hp)) (Finset.notMem_erase (α, c) T)
    rw [ha_eq, hsplit,
      hasSimplePoleAtHyperplane_div_mul_iff
        (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)) _ hndvd_erase]
    exact ⟨fun _ ↦ hmem, fun _ ↦ hndvd (α, c) hmem⟩
  · have hreg : IsRegularAtHyperplane α (c * bilinPair α α) (a τ) := by
      rw [ha_eq]; exact isRegularAtHyperplane_of_div P_poly (hnot_dvd_sub T hT_red hmem)
    exact ⟨fun hs ↦ (((hasSimplePoleAtHyperplane_iff _ _ _).mp hs).1 hreg).elim,
      fun hm ↦ (hmem hm).elim⟩

private lemma satisfiesSingularityCondAt_of_ratIdxList {ω : ℂ} (hω : ω ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) {τ : Fin 2 → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (M : List (Fin 6 × ℚ × ℚ))
    (ha : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) κ *
      (M.map (fun x ↦ ratLinFactor (ag2PosRootVec ω x.1)
        (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair (ag2PosRootVec ω x.1) (ag2PosRootVec ω x.1))
        ((x.2.1 : ℂ) * bilinPair (ag2PosRootVec ω x.1) (ag2PosRootVec ω x.1)))).prod)
    (hnodup : (M.map (fun x ↦ (x.1, x.2.1))).Nodup)
    (hset : ∀ p : (Fin 2 → ℂ) × ℂ,
      p ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
        (ag2Config ω hω m hm).axiomShifts τ ↔
      p ∈ M.map (fun x ↦ (ag2PosRootVec ω x.1, (x.2.1 : ℂ))))
    (hdisj : ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 → x.2.1 ≠ y.2.2) :
    SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) τ := by
  let L : List ((Fin 2 → ℂ) × ℚ × ℚ) := M.map (fun x ↦ (ag2PosRootVec ω x.1, x.2))
  have haL : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) κ *
      (L.map (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1)
        ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
    rw [ha]; congr 2; dsimp only [L]; rw [List.map_map]; rfl
  have hredL : ∀ x ∈ L, x.1 ∈ (ag2Config ω hω m hm).reducedPosRoots := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ag2PosRootVec_mem_reducedPosRoots hω hm y.1
  have hnodupL : (L.map (fun x ↦ (x.1, (x.2.1 : ℂ)))).Nodup := by
    have hinj := (ag2PosRootVec_injective hω).prodMap (Rat.cast_injective (α := ℂ))
    simpa only [L, List.map_map, Function.comp_def, Prod.map_apply] using hnodup.map hinj
  have hsetL : ∀ p : (Fin 2 → ℂ) × ℂ,
      p ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
        (ag2Config ω hω m hm).axiomShifts τ ↔ p ∈ L.map (fun x ↦ (x.1, (x.2.1 : ℂ))) := fun p ↦ by
    simpa only [L, List.map_map, Function.comp_def] using hset p
  have hdisjL : ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 ≠ y.2.2 := by
    intro x hx y hy hxy
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    exact hdisj x₀ hx₀ y₀ hy₀ (ag2PosRootVec_injective hω hxy)
  exact satisfiesSingularityCondAt_of_ratFactorList hκ L haL hredL hnodupL hsetL hdisjL

private def fin6At (f0 f1 f2 f3 f4 f5 : ℚ → Prop) : Fin 6 → ℚ → Prop
  | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2
  | ⟨3, _⟩ => f3 | ⟨4, _⟩ => f4 | ⟨5, _⟩ => f5

private lemma fin6At_0 (f0 f1 f2 f3 f4 f5 : ℚ → Prop) (x : ℚ) :
    fin6At f0 f1 f2 f3 f4 f5 0 x = f0 x := rfl

private lemma fin6At_1 (f0 f1 f2 f3 f4 f5 : ℚ → Prop) (x : ℚ) :
    fin6At f0 f1 f2 f3 f4 f5 1 x = f1 x := rfl

private lemma fin6At_2 (f0 f1 f2 f3 f4 f5 : ℚ → Prop) (x : ℚ) :
    fin6At f0 f1 f2 f3 f4 f5 2 x = f2 x := rfl

private lemma fin6At_3 (f0 f1 f2 f3 f4 f5 : ℚ → Prop) (x : ℚ) :
    fin6At f0 f1 f2 f3 f4 f5 3 x = f3 x := rfl

private lemma fin6At_4 (f0 f1 f2 f3 f4 f5 : ℚ → Prop) (x : ℚ) :
    fin6At f0 f1 f2 f3 f4 f5 4 x = f4 x := rfl

private lemma fin6At_5 (f0 f1 f2 f3 f4 f5 : ℚ → Prop) (x : ℚ) :
    fin6At f0 f1 f2 f3 f4 f5 5 x = f5 x := rfl

private lemma fin6_disj_of_PQ {M : List (Fin 6 × ℚ × ℚ)} (P Q : Fin 6 → ℚ → Prop)
    (hP : ∀ z ∈ M, P z.1 z.2.1) (hQ : ∀ z ∈ M, Q z.1 z.2.2)
    (h0 : ∀ a b : ℚ, P 0 a → Q 0 b → a ≠ b) (h1 : ∀ a b : ℚ, P 1 a → Q 1 b → a ≠ b)
    (h2 : ∀ a b : ℚ, P 2 a → Q 2 b → a ≠ b) (h3 : ∀ a b : ℚ, P 3 a → Q 3 b → a ≠ b)
    (h4 : ∀ a b : ℚ, P 4 a → Q 4 b → a ≠ b) (h5 : ∀ a b : ℚ, P 5 a → Q 5 b → a ≠ b) :
    ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 → x.2.1 ≠ y.2.2 := by
  intro x hx y hy hxy
  have hPQ : ∀ k : Fin 6, ∀ a b : ℚ, P k a → Q k b → a ≠ b := fun k ↦ by
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  exact hPQ x.1 x.2.1 y.2.2 (hP x hx) (hxy ▸ hQ y hy)

private lemma half_smul_four_smul (u : Fin 2 → ℂ) :
    (1 / 2 : ℂ) • ((4 : ℂ) • u) = (2 : ℂ) • u := by
  rw [smul_smul]; norm_num

private lemma half_smul_two_smul' (u : Fin 2 → ℂ) : (1 / 2 : ℂ) • ((2 : ℂ) • u) = u := by
  rw [smul_smul]; norm_num

private lemma bilinPair_sub_int_smul_self (u v : Fin 2 → ℂ) (z : ℤ) :
    bilinPair (u - (z : ℂ) • v) (u - (z : ℂ) • v) =
      bilinPair u u - 2 * (z : ℂ) * bilinPair u v + (z : ℂ) ^ 2 * bilinPair v v := by
  simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left, bilinPair_smul_right,
    bilinPair_comm v u]
  ring

private lemma orthoReflect_ag2Alpha_two_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 2) (ag2Beta ω 0) = -ag2Beta ω 1 := by
  rw [orthoReflect_apply_eq, bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self,
    show 2 * (3 / 2 * ω ^ 2) / (3 * ω ^ 2) = 1 from by field_simp [pow_ne_zero 2 hω], one_smul]
  ext k; (fin_cases k <;> simp); ring

private lemma orthoReflect_ag2Beta_one_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 1) (ag2Beta ω 0) = -ag2Beta ω 2 := by
  rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self,
    show 2 * (1 / 2 * ω ^ 2) / ω ^ 2 = 1 from by field_simp [pow_ne_zero 2 hω], one_smul]
  ext k; (fin_cases k <;> simp); ring

private lemma orthoReflect_ag2Beta_two_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 2) (ag2Beta ω 0) = ag2Beta ω 1 := by
  rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Beta_zero_two, bilinPair_ag2Beta_self,
    show 2 * (-(1 / 2) * ω ^ 2) / ω ^ 2 = -1 from by field_simp [pow_ne_zero 2 hω]]
  ext k; (fin_cases k <;> simp); ring

private lemma orthoReflect_ag2Alpha_two_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 2) (ag2Alpha ω 0) = ag2Alpha ω 1 := by
  rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self,
    show 2 * (3 / 2 * ω ^ 2) / (3 * ω ^ 2) = 1 from by field_simp [pow_ne_zero 2 hω], one_smul]
  ext k; (fin_cases k <;> simp); ring

private lemma orthoReflect_ag2Beta_one_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 1) (ag2Alpha ω 0) = -ag2Alpha ω 2 := by
  rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one,
    bilinPair_ag2Beta_self,
    show 2 * (3 / 2 * ω ^ 2) / ω ^ 2 = 3 from by field_simp [pow_ne_zero 2 hω]]
  ext k; fin_cases k <;> simp <;> ring

private lemma orthoReflect_ag2Beta_two_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 2) (ag2Alpha ω 0) = -ag2Alpha ω 1 := by
  rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two,
    bilinPair_ag2Beta_self,
    show 2 * (3 / 2 * ω ^ 2) / ω ^ 2 = 3 from by field_simp [pow_ne_zero 2 hω]]
  ext k; fin_cases k <;> simp <;> ring

private lemma int_quad_of_inSingularitySet_ag2 {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ α : Fin 2 → ℂ} {c : ℂ} {b : ℤ} {Q : ℤ → ℤ}
    (hmem : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ α c)
    (hb : bilinPair τ (coroot ((2 : ℂ) • α)) = (b : ℂ))
    (hQ : ∀ z : ℤ,
      bilinPair ((1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α)
        ((1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α) = ((Q z : ℤ) : ℂ) * ω ^ 2) :
    ∃ z : ℤ, c = (z : ℂ) ∧ z + b ≠ 0 ∧ Int.natAbs (z + b) ∈ (ag2Config ω hω m hm).axiomShifts α ∧
      Q z ≤ 4 := by
  obtain ⟨hα_red, hlam, ⟨s, hs, hs_eq⟩⟩ := hmem
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    exact (isWeylInvariantAxiomatics_ag2Config hω m hm).1 α hα_red (hs0 ▸ hs)
  obtain ⟨z, rfl, hzb_ne, hzb_abs⟩ :
      ∃ z : ℤ, c = (z : ℂ) ∧ z + b ≠ 0 ∧ Int.natAbs (z + b) = s := by
    rcases hs_eq with hpos | hneg
    · refine ⟨(s : ℤ) - b, ?_, by omega, by omega⟩
      push_cast; linear_combination hpos - hb
    · refine ⟨-(s : ℤ) - b, ?_, by omega, by omega⟩
      push_cast; linear_combination hneg - hb
  refine ⟨z, rfl, hzb_ne, hzb_abs.symm ▸ hs, ?_⟩
  have hvec : (1 / 2 : ℂ) • partnerShift α τ (z : ℂ) =
      (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α := by
    rw [partnerShift_def, smul_sub, smul_smul]; congr 2; ring
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rcases hlam with h0 | hS
  · have hv0 : (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α = 0 := by
      rw [← hvec, h0, smul_zero]
    have hq0 := hQ z
    rw [hv0, bilinPair_zero_left] at hq0
    have hz0 : Q z = 0 := Int.cast_injective (α := ℂ)
      (by simpa using (mul_eq_zero.mp hq0.symm).resolve_right hsq)
    omega
  · rcases mem_twoAG2Shifts_iff_orbits.mp hS with h4 | h2s | h2l
    · have hu_v : (2 : ℂ) • ((1 / 4 : ℂ) • partnerShift α τ (z : ℂ)) =
          (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α := by
        rw [← hvec, smul_smul]; congr 1; ring
      have hq := hQ z
      rw [← hu_v, bilinPair_smul_left, bilinPair_smul_right,
        bilinPair_self_of_mem_g2ShortRoots h4] at hq
      have hq4 : Q z = 4 := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination -hq))
      omega
    · have hq := hQ z
      rw [← hvec, bilinPair_self_of_mem_g2ShortRoots h2s] at hq
      have hq1 : Q z = 1 := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination -hq))
      omega
    · have hq := hQ z
      rw [← hvec, bilinPair_self_of_mem_g2LongRoots h2l] at hq
      have hq3 : Q z = 3 := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination -hq))
      omega

private lemma mem_singSet_ag2_of_coord {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ α v : Fin 2 → ℂ} {c k_val : ℂ} {s : ℕ} (hα : α ∈ g2PosRoots ω)
    (hk : 2 * bilinPair α τ / bilinPair α α = k_val)
    (hv : v = 0 ∨ v ∈ twoAG2Shifts ω)
    (h0 : τ 0 - k_val * α 0 - (2 * c) * α 0 = v 0)
    (h1 : τ 1 - k_val * α 1 - (2 * c) * α 1 = v 1)
    (hs : s ∈ (ag2Config ω hω m hm).axiomShifts α)
    (hcor : c + bilinPair τ (coroot ((2 : ℂ) • α)) = (s : ℂ) ∨
      c + bilinPair τ (coroot ((2 : ℂ) • α)) = -(s : ℂ)) :
    InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ α c := by
  have hps : partnerShift α τ c = v := by
    rw [partnerShift_def, orthoReflect_apply_eq, hk]
    ext k; fin_cases k
    · exact h0
    · exact h1
  refine ⟨by rwa [ag2Config_reducedPosRoots], ?_, ⟨s, hs, hcor⟩⟩
  rcases hv with rfl | hvS
  · exact Or.inl hps
  · exact Or.inr (hps.symm ▸ hvS)

private lemma ag2Beta_mem_g2PosRoots (ω : ℂ) (i : Fin 3) : ag2Beta ω i ∈ g2PosRoots ω :=
  mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))

private lemma ag2Alpha_mem_g2PosRoots (ω : ℂ) (i : Fin 3) : ag2Alpha ω i ∈ g2PosRoots ω :=
  mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩))

private lemma mem_axiomShifts_ag2Beta {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin 3) (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ 3 * m) :
    s ∈ (ag2Config ω hω m hm).axiomShifts (ag2Beta ω i) := by
  rw [ag2Config_axiomShifts_ag2Beta]
  exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, h2⟩)

private lemma mem_axiomShifts_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin 3) (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ m) :
    s ∈ (ag2Config ω hω m hm).axiomShifts (ag2Alpha ω i) := by
  rw [ag2Config_axiomShifts_ag2Alpha]
  exact Finset.mem_Icc.mpr ⟨h1, h2⟩

private lemma mul_ratLinFactor_tail {n : ℕ} {γ : Fin n → ℂ}
    {num₁ num₂ pole₁ pole₂ : ℂ} {rest₁ rest₂ : RatFuncn n}
    (hnum : num₁ = num₂) (hpole : pole₁ = pole₂) (hrest : rest₁ = rest₂) :
    ratLinFactor γ num₁ pole₁ * rest₁ = ratLinFactor γ num₂ pole₂ * rest₂ := by
  rw [hnum, hpole, hrest]

/-- Positive-root factor-list expansion of `ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 0)` for all
`m : ℕ` (prior to `m = 1` pole-zero cancellations). -/
theorem ag2SecondCoeff_four_smul_ag2Beta_zero_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((4 : ℂ) • ag2Beta ω 0)) *
        ([ (ag2Alpha ω 1, (0 : ℤ), -(m : ℤ)),
           (ag2Alpha ω 1, 1, 1 - (m : ℤ)),
           (ag2Alpha ω 2, 0, (m : ℤ)),
           (ag2Alpha ω 2, -1, (m : ℤ) - 1),
           (ag2Beta ω 1, 0, 3 * (m : ℤ) + 2),
           (ag2Beta ω 1, -1, 3 * (m : ℤ) - 1),
           (ag2Beta ω 2, 0, -(3 * (m : ℤ) + 2)),
           (ag2Beta ω 2, 1, -(3 * (m : ℤ) - 1)),
           (ag2Beta ω 0, 0, 3 * (m : ℤ) + 2),
           (ag2Beta ω 0, -1, 3 * (m : ℤ) - 1),
           (ag2Beta ω 0, -2, 3 * (m : ℤ)),
           (ag2Beta ω 0, -3, 3 * (m : ℤ) - 3) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2SecondCoeff_four_smul_ag2Beta_zero_unrolled hω m]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self, mul_assoc]
  push_cast; congr 1
  iterate 11 refine mul_ratLinFactor_tail (by ring) (by ring) ?_
  exact congrArg₂ (ratLinFactor _) (by ring) (by ring)

/-- Cancelled 9-factor positive-root expansion of `ag2SecondCoeff ω 1 ((4 : ℂ) • ag2Beta ω 0)`. -/
theorem ag2SecondCoeff_four_smul_ag2Beta_one_eq_reducedListProd {ω : ℂ} (hω : ω ≠ 0) :
    ag2SecondCoeff ω 1 ((4 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω 1 ((4 : ℂ) • ag2Beta ω 0)) *
        ([ (ag2Alpha ω 1, (1 : ℤ), (-1 : ℤ)),
           (ag2Alpha ω 2, -1, 1),
           (ag2Beta ω 1, 0, 5),
           (ag2Beta ω 1, -1, 2),
           (ag2Beta ω 2, 0, -5),
           (ag2Beta ω 2, 1, -2),
           (ag2Beta ω 0, -1, 2),
           (ag2Beta ω 0, -2, 3),
           (ag2Beta ω 0, -3, 5) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2SecondCoeff_four_smul_ag2Beta_zero_eq_listProd hω 1]
  congr 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num
  have ha1 : ratLinFactor (ag2Alpha ω 1) (-(3 * ω ^ 2)) 0 *
      ratLinFactor (ag2Alpha ω 1) (-(3 * ω ^ 2)) (3 * ω ^ 2) =
      ratLinFactor (ag2Alpha ω 1) (-(2 * (3 * ω ^ 2))) (3 * ω ^ 2) :=
    (ratLinFactor_telescope (ag2Alpha_ne_zero' hω 1) (-(3 * ω ^ 2)) 0 (-(3 * ω ^ 2))
      (3 * ω ^ 2) (by ring)).trans (congrArg (fun c ↦ ratLinFactor _ c _) (by ring))
  have ha2 : ratLinFactor (ag2Alpha ω 2) (3 * ω ^ 2) 0 *
      ratLinFactor (ag2Alpha ω 2) (3 * ω ^ 2) (-(3 * ω ^ 2)) =
      ratLinFactor (ag2Alpha ω 2) (2 * (3 * ω ^ 2)) (-(3 * ω ^ 2)) :=
    (ratLinFactor_telescope (ag2Alpha_ne_zero' hω 2) (3 * ω ^ 2) 0 (3 * ω ^ 2)
      (-(3 * ω ^ 2)) (by ring)).trans (congrArg (fun c ↦ ratLinFactor _ c _) (by ring))
  have hb0 : ratLinFactor (ag2Beta ω 0) (5 * ω ^ 2) 0 *
      ratLinFactor (ag2Beta ω 0) (3 * ω ^ 2) (-(3 * ω ^ 2)) =
      ratLinFactor (ag2Beta ω 0) (8 * ω ^ 2) (-(3 * ω ^ 2)) :=
    (ratLinFactor_telescope (ag2Beta_ne_zero' hω 0) (5 * ω ^ 2) 0 (3 * ω ^ 2)
      (-(3 * ω ^ 2)) (by ring)).trans (congrArg (fun c ↦ ratLinFactor _ c _) (by ring))
  rw [← mul_assoc (ratLinFactor (ag2Alpha ω 1) (-(3 * ω ^ 2)) 0), ha1]
  congr 1
  rw [← mul_assoc (ratLinFactor (ag2Alpha ω 2) (3 * ω ^ 2) 0), ha2]
  congr 1; congr 1; congr 1; congr 1; congr 1
  rw [mul_left_comm (ratLinFactor (ag2Beta ω 0) (5 * ω ^ 2) 0)]
  congr 1
  rw [mul_left_comm (ratLinFactor (ag2Beta ω 0) (5 * ω ^ 2) 0), hb0]

/-- Positive-root factor-list expansion of `ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0)` using
rational shift offsets `ℚ`. -/
theorem ag2SecondCoeff_two_smul_ag2Beta_zero_eq_ratListProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Beta ω 0)) *
        ([ (ag2Alpha ω 0, (1 : ℚ), (5 / 3 : ℚ)),
           (ag2Alpha ω 0, -1, -(5 / 3)),
           (ag2Alpha ω 1, 0, -(m : ℚ)),
           (ag2Alpha ω 2, 0, (m : ℚ)),
           (ag2Beta ω 1, 0, 3 * (m : ℚ) + 2),
           (ag2Beta ω 1, -2, -(3 * (m : ℚ) + 2)),
           (ag2Beta ω 1, 1, 3 * (m : ℚ)),
           (ag2Beta ω 2, 0, -(3 * (m : ℚ) + 2)),
           (ag2Beta ω 2, 2, 3 * (m : ℚ) + 2),
           (ag2Beta ω 2, -1, -(3 * (m : ℚ))),
           (ag2Beta ω 0, 0, 3 * (m : ℚ) + 2),
           (ag2Beta ω 0, -1, 3 * (m : ℚ) - 1),
           (ag2Beta ω 0, -3, -7),
           (ag2Beta ω 0, 1, 5) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2SecondCoeff_two_smul_ag2Beta_zero_unrolled hω m]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self, mul_assoc]
  push_cast; congr 1
  iterate 13 refine mul_ratLinFactor_tail (by ring) (by ring) ?_
  exact congrArg₂ (ratLinFactor _) (by ring) (by ring)

/-- Positive-root factor-list expansion of `ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 0)` for all
`m : ℕ` (prior to `m = 1` pole-zero cancellation). -/
theorem ag2SecondCoeff_two_smul_ag2Alpha_zero_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Alpha ω 0)) *
        ([ (ag2Beta ω 1, (0 : ℤ), 3 * (m : ℤ) + 2),
           (ag2Beta ω 1, -1, 3 * (m : ℤ)),
           (ag2Beta ω 1, -2, 3 * (m : ℤ) - 2),
           (ag2Beta ω 2, 0, 3 * (m : ℤ) + 2),
           (ag2Beta ω 2, -1, 3 * (m : ℤ)),
           (ag2Beta ω 2, -2, 3 * (m : ℤ) - 2),
           (ag2Beta ω 0, 1, 7),
           (ag2Beta ω 0, -1, -7),
           (ag2Alpha ω 1, 0, (m : ℤ)),
           (ag2Alpha ω 2, 0, (m : ℤ)),
           (ag2Alpha ω 0, 0, (m : ℤ)),
           (ag2Alpha ω 0, -1, (m : ℤ) - 1) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2SecondCoeff_two_smul_ag2Alpha_zero_unrolled hω m]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self, mul_assoc]
  push_cast; congr 1
  iterate 11 refine mul_ratLinFactor_tail (by ring) (by ring) ?_
  exact congrArg₂ (ratLinFactor _) (by ring) (by ring)

/-- Cancelled 11-factor positive-root expansion of `ag2SecondCoeff ω 1 ((2 : ℂ) • ag2Alpha ω 0)`.
-/
theorem ag2SecondCoeff_two_smul_ag2Alpha_one_eq_reducedListProd {ω : ℂ} (hω : ω ≠ 0) :
    ag2SecondCoeff ω 1 ((2 : ℂ) • ag2Alpha ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω 1 ((2 : ℂ) • ag2Alpha ω 0)) *
        ([ (ag2Beta ω 1, (0 : ℤ), (5 : ℤ)),
           (ag2Beta ω 1, -1, 3),
           (ag2Beta ω 1, -2, 1),
           (ag2Beta ω 2, 0, 5),
           (ag2Beta ω 2, -1, 3),
           (ag2Beta ω 2, -2, 1),
           (ag2Beta ω 0, 1, 7),
           (ag2Beta ω 0, -1, -7),
           (ag2Alpha ω 1, 0, 1),
           (ag2Alpha ω 2, 0, 1),
           (ag2Alpha ω 0, -1, 1) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2SecondCoeff_two_smul_ag2Alpha_zero_eq_listProd hω 1]
  congr 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  push_cast
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  set sA0 := bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0)
  have h := ratLinFactor_telescope (ag2Alpha_ne_zero' hω 0)
    (1 * sA0) (0 * sA0) (1 * sA0) (-1 * sA0) (by ring)
  exact h.trans (congrArg₂ (ratLinFactor _) (by ring) rfl)

private lemma mem_singularitySet_ag2_iff {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (τ α : Fin 2 → ℂ) (c : ℂ) {Q : (Fin 2 → ℂ) → ℂ → Prop}
    (hL0 : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ (ag2Alpha ω 0) c → Q (ag2Alpha ω 0) c)
    (hL1 : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ (ag2Alpha ω 1) c → Q (ag2Alpha ω 1) c)
    (hL2 : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ (ag2Alpha ω 2) c → Q (ag2Alpha ω 2) c)
    (hS0 : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ (ag2Beta ω 0) c → Q (ag2Beta ω 0) c)
    (hS1 : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ (ag2Beta ω 1) c → Q (ag2Beta ω 1) c)
    (hS2 : InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ (ag2Beta ω 2) c → Q (ag2Beta ω 2) c)
    (hrev : Q α c → InSingularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ α c) :
    (α, c) ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ ↔ Q α c := by
  classical
  rw [mem_singularitySet]
  dsimp only
  refine ⟨fun hmem ↦ ?_, hrev⟩
  have hα_pos : α ∈ g2PosRoots ω := by
    have h1 := hmem.1; rwa [ag2Config_reducedPosRoots] at h1
  rcases mem_g2PosRoots.mp hα_pos with hL | hS
  · obtain ⟨i, hi⟩ := mem_g2LongPosRoots.mp hL
    fin_cases i
    · exact hi ▸ hL0 (hi.symm ▸ hmem)
    · exact hi ▸ hL1 (hi.symm ▸ hmem)
    · exact hi ▸ hL2 (hi.symm ▸ hmem)
  · obtain ⟨i, hi⟩ := mem_g2ShortPosRoots.mp hS
    fin_cases i
    · exact hi ▸ hS0 (hi.symm ▸ hmem)
    · exact hi ▸ hS1 (hi.symm ▸ hmem)
    · exact hi ▸ hS2 (hi.symm ▸ hmem)

/-- Exact singularity set `singularitySet` of `ag2SecondCoeff ω m` at `τ = 4β₁`. -/
theorem mem_singularitySet_twoAG2Shifts_four_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts ((4 : ℂ) • ag2Beta ω 0) ↔
    (p ∈ ([ (ag2Alpha ω 1, (1 : ℤ)), (ag2Alpha ω 2, -1), (ag2Beta ω 1, 0),
            (ag2Beta ω 1, -1), (ag2Beta ω 2, 0), (ag2Beta ω 2, 1),
            (ag2Beta ω 0, -1), (ag2Beta ω 0, -2), (ag2Beta ω 0, -3) ].map
            (fun x ↦ (x.1, (x.2 : ℂ)))) ∨
      (2 ≤ m ∧ p ∈ ([ (ag2Alpha ω 1, (0 : ℤ)), (ag2Alpha ω 2, 0),
                       (ag2Beta ω 0, 0) ].map (fun x ↦ (x.1, (x.2 : ℂ)))))) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rcases p with ⟨α, c⟩
  refine mem_singularitySet_ag2_iff hω hm ((4 : ℂ) • ag2Beta ω 0) α c
    (Q := fun α c ↦
      (α, c) ∈ ([ (ag2Alpha ω 1, (1 : ℤ)), (ag2Alpha ω 2, -1), (ag2Beta ω 1, 0),
                    (ag2Beta ω 1, -1), (ag2Beta ω 2, 0), (ag2Beta ω 2, 1),
                    (ag2Beta ω 0, -1), (ag2Beta ω 0, -2), (ag2Beta ω 0, -3) ].map
                    (fun x ↦ (x.1, (x.2 : ℂ)))) ∨
      (2 ≤ m ∧ (α, c) ∈ ([ (ag2Alpha ω 1, (0 : ℤ)), (ag2Alpha ω 2, 0),
                             (ag2Beta ω 0, 0) ].map (fun x ↦ (x.1, (x.2 : ℂ))))))
    (fun hmem ↦ ?_) (fun hmem ↦ ?_) (fun hmem ↦ ?_)
    (fun hmem ↦ ?_) (fun hmem ↦ ?_) (fun hmem ↦ ?_) ?_
  · obtain ⟨z, _, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 0)
      (Q := fun z ↦ 4 + 3 * z ^ 2) (by simp [bilinPair_coroot_two_smul])
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_four_smul, orthoReflect_ag2Alpha_zero_ag2Beta_zero]
        simp only [bilinPair_sub_int_smul_self, bilinPair_smul_left, bilinPair_smul_right,
          bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self, bilinPair_ag2Beta_ag2Alpha_same]
        push_cast; ring)
    have hz0 : z = 0 := by nlinarith
    exact absurd (by omega) hne
  · obtain ⟨z, rfl, hne, habs, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := -2)
      (Q := fun z ↦ 4 - 6 * z + 3 * z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
            bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_four_smul, orthoReflect_ag2Alpha_one_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_smul_left, bilinPair_smul_right,
          bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self,
          bilinPair_comm (ag2Beta ω 2) (ag2Alpha ω 1), bilinPair_ag2Alpha_one_ag2Beta_two]
        push_cast; ring)
    have hz : z = 0 ∨ z = 1 ∨ z = 2 := by
      have : -1 < z ∧ z < 3 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl
    · right; rw [ag2Config_axiomShifts_ag2Alpha, Finset.mem_Icc] at habs
      exact ⟨by omega, by simp⟩
    · left; simp
    · exact absurd (by omega) hne
  · obtain ⟨z, rfl, hne, habs, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 2)
      (Q := fun z ↦ 4 + 6 * z + 3 * z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
            bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_four_smul, orthoReflect_ag2Alpha_two_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_smul_left, bilinPair_smul_right,
          bilinPair_neg_left, bilinPair_neg_right, bilinPair_ag2Beta_self,
          bilinPair_ag2Alpha_self, bilinPair_comm (ag2Beta ω 1) (ag2Alpha ω 2),
          bilinPair_ag2Alpha_two_ag2Beta_one]
        push_cast; ring)
    have hz : z = 0 ∨ z = -1 ∨ z = -2 := by
      have : -3 < z ∧ z < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl
    · right; rw [ag2Config_axiomShifts_ag2Alpha, Finset.mem_Icc] at habs
      exact ⟨by omega, by simp⟩
    · left; simp
    · exact absurd (by omega) hne
  · obtain ⟨z, rfl, hne, habs, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 4)
      (Q := fun z ↦ (z + 2) ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_four_smul, orthoReflect_ag2Beta_zero_self hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_smul_left, bilinPair_smul_right,
          bilinPair_neg_left, bilinPair_neg_right, bilinPair_ag2Beta_self]
        push_cast; ring)
    have hz : z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 := by
      have : -4 ≤ z ∧ z ≤ 0 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by omega) hne
    · left; simp
    · left; simp
    · left; simp
    · right
      rw [ag2Config_axiomShifts_ag2Beta, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_singleton] at habs
      exact ⟨by omega, by simp⟩
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 2)
      (Q := fun z ↦ 4 + 2 * z + z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_one,
            bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_four_smul, orthoReflect_ag2Beta_one_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_smul_left, bilinPair_smul_right,
          bilinPair_neg_left, bilinPair_neg_right, bilinPair_ag2Beta_self,
          bilinPair_comm (ag2Beta ω 2) (ag2Beta ω 1), bilinPair_ag2Beta_one_two]
        push_cast; ring)
    have hz : z = 0 ∨ z = -1 ∨ z = -2 := by
      have : -2 ≤ z ∧ z ≤ 0 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := -2)
      (Q := fun z ↦ 4 - 2 * z + z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_two,
            bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_four_smul, orthoReflect_ag2Beta_two_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_smul_left, bilinPair_smul_right,
          bilinPair_ag2Beta_self, bilinPair_ag2Beta_one_two]
        push_cast; ring)
    have hz : z = 0 ∨ z = 1 ∨ z = 2 := by
      have : 0 ≤ z ∧ z ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · have hcor_a1 : bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 1)) = -2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]; field_simp [hsq]; ring
    have hcor_a2 : bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 2)) = 2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]; field_simp [hsq]; ring
    have hcor_b1 : bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 1)) = 2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    have hcor_b2 : bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 2)) = -2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    have hcor_b0 : bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 4 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]; field_simp [hsq]
    have hk_a1 : 2 * bilinPair (ag2Alpha ω 1) ((4 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1) = -4 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    have hk_a2 : 2 * bilinPair (ag2Alpha ω 2) ((4 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 2) (ag2Alpha ω 2) = 4 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    have hk_b1 : 2 * bilinPair (ag2Beta ω 1) ((4 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 1) (ag2Beta ω 1) = 4 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]
    have hk_b2 : 2 * bilinPair (ag2Beta ω 2) ((4 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 2) (ag2Beta ω 2) = -4 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Beta_zero_two, bilinPair_ag2Beta_self]
      field_simp [hsq]
    have hk_b0 : 2 * bilinPair (ag2Beta ω 0) ((4 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = 8 := by
      rw [bilinPair_smul_right, bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    rintro (hleft | ⟨hm2, hright⟩)
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hleft
      rcases hleft with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 1) hk_a1
          (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Alpha hω hm 1 1 le_rfl hm) (Or.inr (by rw [hcor_a1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 2) hk_a2
          (Or.inr (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Alpha hω hm 2 1 le_rfl hm) (Or.inl (by rw [hcor_a2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
          (Or.inr (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Beta hω hm 1 2 (by omega) (by omega))
          (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
          (Or.inr (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 1 1 le_rfl (by omega))
          (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
          (Or.inr (four_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Beta hω hm 2 2 (by omega) (by omega))
          (Or.inr (by rw [hcor_b2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
          (Or.inr (two_smul_ag2Alpha_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 2 1 le_rfl (by omega))
          (Or.inr (by rw [hcor_b2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
          (Or.inr (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Beta hω hm 0 3 (by omega) (by omega))
          (Or.inl (by rw [hcor_b0]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
          (Or.inl rfl) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Beta hω hm 0 2 (by omega) (by omega))
          (Or.inl (by rw [hcor_b0]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
          (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Beta hω hm 0 1 le_rfl (by omega))
          (Or.inl (by rw [hcor_b0]; norm_num))
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hright
      rcases hright with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 1) hk_a1
          (Or.inr (four_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Alpha hω hm 1 2 (by omega) hm2) (Or.inr (by rw [hcor_a1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 2) hk_a2
          (Or.inr (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Alpha hω hm 2 2 (by omega) hm2) (Or.inl (by rw [hcor_a2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
          (Or.inr (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp)
          (mem_axiomShifts_ag2Beta hω hm 0 4 (by omega) (by omega))
          (Or.inl (by rw [hcor_b0]; norm_num))

/-- Exact singularity set `singularitySet` of `ag2SecondCoeff ω m` at `τ = 2β₁`. -/
theorem mem_singularitySet_twoAG2Shifts_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts ((2 : ℂ) • ag2Beta ω 0) ↔
    p ∈ ([ (ag2Alpha ω 0, (1 : ℤ)), (ag2Alpha ω 0, -1), (ag2Alpha ω 1, 0),
           (ag2Alpha ω 2, 0), (ag2Beta ω 1, 0), (ag2Beta ω 1, -2), (ag2Beta ω 1, 1),
           (ag2Beta ω 2, 0), (ag2Beta ω 2, 2), (ag2Beta ω 2, -1), (ag2Beta ω 0, 0),
           (ag2Beta ω 0, -1), (ag2Beta ω 0, -3), (ag2Beta ω 0, 1) ].map
           (fun x ↦ (x.1, (x.2 : ℂ)))) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rcases p with ⟨α, c⟩
  refine mem_singularitySet_ag2_iff hω hm ((2 : ℂ) • ag2Beta ω 0) α c
    (Q := fun α c ↦
      (α, c) ∈ ([ (ag2Alpha ω 0, (1 : ℤ)), (ag2Alpha ω 0, -1), (ag2Alpha ω 1, 0),
                    (ag2Alpha ω 2, 0), (ag2Beta ω 1, 0), (ag2Beta ω 1, -2), (ag2Beta ω 1, 1),
                    (ag2Beta ω 2, 0), (ag2Beta ω 2, 2), (ag2Beta ω 2, -1), (ag2Beta ω 0, 0),
                    (ag2Beta ω 0, -1), (ag2Beta ω 0, -3), (ag2Beta ω 0, 1) ].map
                    (fun x ↦ (x.1, (x.2 : ℂ)))))
    (fun hmem ↦ ?_) (fun hmem ↦ ?_) (fun hmem ↦ ?_)
    (fun hmem ↦ ?_) (fun hmem ↦ ?_) (fun hmem ↦ ?_) ?_
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 0)
      (Q := fun z ↦ 1 + 3 * z ^ 2) (by simp [bilinPair_coroot_two_smul])
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Alpha_zero_ag2Beta_zero]
        simp only [bilinPair_sub_int_smul_self, bilinPair_ag2Beta_self,
          bilinPair_ag2Alpha_self, bilinPair_ag2Beta_ag2Alpha_same]
        push_cast; ring)
    have hz : z = -1 ∨ z = 0 ∨ z = 1 := by
      have : -2 < z ∧ z < 2 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl <;> first | exact absurd (by omega) hne | simp
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := -1)
      (Q := fun z ↦ 1 - 3 * z + 3 * z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
            bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Alpha_one_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_ag2Beta_self,
          bilinPair_ag2Alpha_self, bilinPair_comm (ag2Beta ω 2) (ag2Alpha ω 1),
          bilinPair_ag2Alpha_one_ag2Beta_two]
        push_cast; ring)
    have hz : z = 0 ∨ z = 1 := by
      have : -1 < z ∧ z < 2 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl <;> first | exact absurd (by omega) hne | simp
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 1)
      (Q := fun z ↦ 1 + 3 * z + 3 * z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
            bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Alpha_two_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_neg_left, bilinPair_neg_right,
          neg_neg, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self,
          bilinPair_comm (ag2Beta ω 1) (ag2Alpha ω 2), bilinPair_ag2Alpha_two_ag2Beta_one]
        push_cast; ring)
    have hz : z = 0 ∨ z = -1 := by
      have : -2 < z ∧ z < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl <;> first | exact absurd (by omega) hne | simp
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 2)
      (Q := fun z ↦ (z + 1) ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Beta_zero_self hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_neg_left, bilinPair_neg_right,
          neg_neg, bilinPair_ag2Beta_self]
        push_cast; ring)
    have hz : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by
      have : -3 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by omega) hne | simp
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 1)
      (Q := fun z ↦ 1 + z + z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_one,
            bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Beta_one_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_neg_left, bilinPair_neg_right,
          neg_neg, bilinPair_ag2Beta_self, bilinPair_comm (ag2Beta ω 2) (ag2Beta ω 1),
          bilinPair_ag2Beta_one_two]
        push_cast; ring)
    have hz : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by
      have : -2 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact absurd (by omega) hne | simp
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := -1)
      (Q := fun z ↦ 1 - z + z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_two,
            bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Beta_two_ag2Beta_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_ag2Beta_self,
          bilinPair_ag2Beta_one_two]
        push_cast; ring)
    have hz : z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
      have : -1 ≤ z ∧ z ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact absurd (by omega) hne | simp
  · have hcor_a0 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 0 := by
      simp [bilinPair_coroot_two_smul]
    have hcor_a1 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 1)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_a2 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 2)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_b1 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 1)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_b2 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 2)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_b0 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]; field_simp [hsq]
    have hk_a0 : 2 * bilinPair (ag2Alpha ω 0) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) = 0 := by simp
    have hk_a1 : 2 * bilinPair (ag2Alpha ω 1) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1) = -2 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    have hk_a2 : 2 * bilinPair (ag2Alpha ω 2) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 2) (ag2Alpha ω 2) = 2 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    have hk_b1 : 2 * bilinPair (ag2Beta ω 1) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 1) (ag2Beta ω 1) = 2 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]
    have hk_b2 : 2 * bilinPair (ag2Beta ω 2) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 2) (ag2Beta ω 2) = -2 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Beta_zero_two, bilinPair_ag2Beta_self]
      field_simp [hsq]
    have hk_b0 : 2 * bilinPair (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = 4 := by
      rw [bilinPair_smul_right, bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    intro hmemL
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmemL
    rcases hmemL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 0) hk_a0
        (Or.inr (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
        (mem_axiomShifts_ag2Alpha hω hm 0 1 le_rfl hm) (Or.inl (by rw [hcor_a0]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 0) hk_a0
        (Or.inr (four_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
        (mem_axiomShifts_ag2Alpha hω hm 0 1 le_rfl hm) (Or.inr (by rw [hcor_a0]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 1) hk_a1
        (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Alpha hω hm 1 1 le_rfl hm) (Or.inr (by rw [hcor_a1]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 2) hk_a2
        (Or.inr (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Alpha hω hm 2 1 le_rfl hm) (Or.inl (by rw [hcor_a2]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
        (Or.inr (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Beta hω hm 1 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
        (Or.inr (two_smul_ag2Alpha_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
        (mem_axiomShifts_ag2Beta hω hm 1 1 le_rfl (by omega)) (Or.inr (by rw [hcor_b1]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
        (Or.inr (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp; ring)
        (mem_axiomShifts_ag2Beta hω hm 1 2 (by omega) (by omega))
        (Or.inl (by rw [hcor_b1]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
        (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Beta hω hm 2 1 le_rfl (by omega)) (Or.inr (by rw [hcor_b2]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
        (Or.inr (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
        (mem_axiomShifts_ag2Beta hω hm 2 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b2]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
        (Or.inr (two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp; ring)
        (mem_axiomShifts_ag2Beta hω hm 2 2 (by omega) (by omega))
        (Or.inr (by rw [hcor_b2]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
        (Or.inr (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Beta hω hm 0 2 (by omega) (by omega))
        (Or.inl (by rw [hcor_b0]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
        (Or.inl rfl) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Beta hω hm 0 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b0]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
        (Or.inr (four_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp)
        (mem_axiomShifts_ag2Beta hω hm 0 1 le_rfl (by omega)) (Or.inr (by rw [hcor_b0]; norm_num))
    · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
        (Or.inr (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp) (by simp)
        (mem_axiomShifts_ag2Beta hω hm 0 3 (by omega) (by omega))
        (Or.inl (by rw [hcor_b0]; norm_num))

/-- Exact singularity set `singularitySet` of `ag2SecondCoeff ω m` at `τ = 2α₁`. -/
theorem mem_singularitySet_twoAG2Shifts_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts ((2 : ℂ) • ag2Alpha ω 0) ↔
    (p ∈ ([ (ag2Beta ω 1, (0 : ℤ)), (ag2Beta ω 1, -1), (ag2Beta ω 1, -2),
            (ag2Beta ω 2, 0), (ag2Beta ω 2, -1), (ag2Beta ω 2, -2),
            (ag2Beta ω 0, 1), (ag2Beta ω 0, -1), (ag2Alpha ω 1, 0),
            (ag2Alpha ω 2, 0), (ag2Alpha ω 0, -1) ].map
            (fun x ↦ (x.1, (x.2 : ℂ)))) ∨
      (2 ≤ m ∧ p = (ag2Alpha ω 0, 0))) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rcases p with ⟨α, c⟩
  refine mem_singularitySet_ag2_iff hω hm ((2 : ℂ) • ag2Alpha ω 0) α c
    (Q := fun α c ↦
      (α, c) ∈ ([ (ag2Beta ω 1, (0 : ℤ)), (ag2Beta ω 1, -1), (ag2Beta ω 1, -2),
                    (ag2Beta ω 2, 0), (ag2Beta ω 2, -1), (ag2Beta ω 2, -2),
                    (ag2Beta ω 0, 1), (ag2Beta ω 0, -1), (ag2Alpha ω 1, 0),
                    (ag2Alpha ω 2, 0), (ag2Alpha ω 0, -1) ].map
                    (fun x ↦ (x.1, (x.2 : ℂ)))) ∨
      (2 ≤ m ∧ (α, c) = (ag2Alpha ω 0, 0)))
    (fun hmem ↦ ?_) (fun hmem ↦ ?_) (fun hmem ↦ ?_)
    (fun hmem ↦ ?_) (fun hmem ↦ ?_) (fun hmem ↦ ?_) ?_
  · obtain ⟨z, rfl, hne, habs, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 2)
      (Q := fun z ↦ 3 * (z + 1) ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Alpha_zero_self hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_neg_left, bilinPair_neg_right,
          neg_neg, bilinPair_ag2Alpha_self]
        push_cast; ring)
    have hz : z = -2 ∨ z = -1 ∨ z = 0 := by
      have : -2 ≤ z ∧ z ≤ 0 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl
    · exact absurd (by omega) hne
    · left; simp
    · right
      rw [ag2Config_axiomShifts_ag2Alpha, Finset.mem_Icc] at habs
      exact ⟨by omega, by simp⟩
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 1)
      (Q := fun z ↦ 3 + 3 * z + 3 * z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_one,
            bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Alpha_one_ag2Alpha_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_ag2Alpha_self,
          bilinPair_comm (ag2Alpha ω 2) (ag2Alpha ω 1), bilinPair_ag2Alpha_one_two]
        push_cast; ring)
    have hz : z = -1 ∨ z = 0 := by
      have : -2 < z ∧ z < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 1)
      (Q := fun z ↦ 3 + 3 * z + 3 * z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_two,
            bilinPair_ag2Alpha_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Alpha_two_ag2Alpha_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_ag2Alpha_self,
          bilinPair_ag2Alpha_one_two]
        push_cast; ring)
    have hz : z = -1 ∨ z = 0 := by
      have : -2 < z ∧ z < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 0)
      (Q := fun z ↦ 3 + z ^ 2) (by simp [bilinPair_coroot_two_smul])
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Beta_zero_ag2Alpha_zero]
        simp only [bilinPair_sub_int_smul_self, bilinPair_ag2Alpha_self,
          bilinPair_ag2Beta_self, bilinPair_ag2Alpha_ag2Beta_same]
        push_cast; ring)
    have hz : z = -1 ∨ z = 0 ∨ z = 1 := by
      have : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 3)
      (Q := fun z ↦ 3 + 3 * z + z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
            bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Beta_one_ag2Alpha_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_neg_left, bilinPair_neg_right,
          neg_neg, bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self,
          bilinPair_ag2Alpha_two_ag2Beta_one]
        push_cast; ring)
    have hz : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 := by
      have : -3 ≤ z ∧ z ≤ 0 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet_ag2 hω hm hmem (b := 3)
      (Q := fun z ↦ 3 + 3 * z + z ^ 2)
      (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
            bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Beta_self]
          field_simp [hsq]; push_cast; ring)
      (fun z ↦ by
        rw [orthoReflect_smul, half_smul_two_smul', orthoReflect_ag2Beta_two_ag2Alpha_zero hω]
        simp only [bilinPair_sub_int_smul_self, bilinPair_neg_left, bilinPair_neg_right,
          neg_neg, bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self,
          bilinPair_ag2Alpha_one_ag2Beta_two]
        push_cast; ring)
    have hz : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 := by
      have : -3 ≤ z ∧ z ≤ 0 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact absurd (by omega) hne | (left; simp)
  · have hcor_b1 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω 1)) = 3 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_b2 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω 2)) = 3 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_ag2Beta_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_b0 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 0 := by
      simp [bilinPair_coroot_two_smul]
    have hcor_a1 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 1)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_one,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_a2 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 2)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_two,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_a0 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hk_b1 : 2 * bilinPair (ag2Beta ω 1) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Beta ω 1) (ag2Beta ω 1) = 6 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    have hk_b2 : 2 * bilinPair (ag2Beta ω 2) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Beta ω 2) (ag2Beta ω 2) = 6 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    have hk_b0 : 2 * bilinPair (ag2Beta ω 0) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = 0 := by simp
    have hk_a1 : 2 * bilinPair (ag2Alpha ω 1) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1) = 2 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Alpha_zero_one,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hk_a2 : 2 * bilinPair (ag2Alpha ω 2) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Alpha ω 2) (ag2Alpha ω 2) = 2 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Alpha_zero_two,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hk_a0 : 2 * bilinPair (ag2Alpha ω 0) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) = 4 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_self]; field_simp [hsq]; ring
    rintro (hleft | ⟨hm2, hpair⟩)
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hleft
      rcases hleft with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
          (Or.inr (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 1 3 (by omega) (by omega))
          (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
          (Or.inr (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 1 2 (by omega) (by omega))
          (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 1) hk_b1
          (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 1 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
          (Or.inr (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 2 3 (by omega) (by omega))
          (Or.inl (by rw [hcor_b2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
          (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 0)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 2 2 (by omega) (by omega))
          (Or.inl (by rw [hcor_b2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 2) hk_b2
          (Or.inr (two_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 2 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
          (Or.inr (four_smul_ag2Beta_mem_twoAG2Shifts ω 2)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 0 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b0]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Beta_mem_g2PosRoots ω 0) hk_b0
          (Or.inr (four_smul_ag2Beta_mem_twoAG2Shifts ω 1)) (by simp; ring) (by simp; ring)
          (mem_axiomShifts_ag2Beta hω hm 0 1 le_rfl (by omega)) (Or.inr (by rw [hcor_b0]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 1) hk_a1
          (Or.inr (two_smul_ag2Alpha_mem_twoAG2Shifts ω 2)) (by simp) (by simp; ring)
          (mem_axiomShifts_ag2Alpha hω hm 1 1 le_rfl hm) (Or.inl (by rw [hcor_a1]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 2) hk_a2
          (Or.inr (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)) (by simp) (by simp; ring)
          (mem_axiomShifts_ag2Alpha hω hm 2 1 le_rfl hm) (Or.inl (by rw [hcor_a2]; norm_num))
      · exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 0) hk_a0
          (Or.inl rfl) (by simp) (by simp; ring)
          (mem_axiomShifts_ag2Alpha hω hm 0 1 le_rfl hm) (Or.inl (by rw [hcor_a0]; norm_num))
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact mem_singSet_ag2_of_coord hω hm (ag2Alpha_mem_g2PosRoots ω 0) hk_a0
        (Or.inr (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)) (by simp) (by simp; ring)
        (mem_axiomShifts_ag2Alpha hω hm 0 2 (by omega) hm2) (Or.inl (by rw [hcor_a0]; norm_num))

private lemma satisfiesSingularityCondAt_four_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) ((4 : ℂ) • ag2Beta ω 0) := by
  have hlam : ag2SecondLambda ω m ((4 : ℂ) • ag2Beta ω 0) ≠ 0 :=
    ag2SecondLambda_ne_zero hω hm (four_smul_ag2Beta_mem_twoAG2Shifts ω 0)
  by_cases hm1 : m = 1
  · subst hm1
    let M : List (Fin 6 × ℚ × ℚ) :=
      [ (1, 1, -1), (2, -1, 1), (4, 0, 5), (4, -1, 2), (5, 0, -5), (5, 1, -2),
        (3, -1, 2), (3, -2, 3), (3, -3, 5) ]
    refine satisfiesSingularityCondAt_of_ratIdxList hω hm hlam M
      (by
        rw [ag2SecondCoeff_four_smul_ag2Beta_one_eq_reducedListProd hω]
        congr 1; simp only [M, ag2PosRootVec, List.map_cons, List.map_nil]; norm_num)
      (by decide)
      (fun p ↦ by
        rw [mem_singularitySet_twoAG2Shifts_four_smul_ag2Beta_zero hω 1 hm]
        simp only [M, ag2PosRootVec, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        norm_num)
      (by decide)
  · have hm2 : 2 ≤ m := by omega
    have hm_rat : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    let M : List (Fin 6 × ℚ × ℚ) :=
      [ (1, 0, -(m : ℚ)), (1, 1, 1 - (m : ℚ)), (2, 0, (m : ℚ)), (2, -1, (m : ℚ) - 1),
        (4, 0, 3 * (m : ℚ) + 2), (4, -1, 3 * (m : ℚ) - 1),
        (5, 0, -(3 * (m : ℚ) + 2)), (5, 1, -(3 * (m : ℚ) - 1)),
        (3, 0, 3 * (m : ℚ) + 2), (3, -1, 3 * (m : ℚ) - 1),
        (3, -2, 3 * (m : ℚ)), (3, -3, 3 * (m : ℚ) - 3) ]
    let P := fin6At (fun a ↦ a ≤ 0) (fun a ↦ 0 ≤ a) (fun a ↦ a ≤ 0) (fun a ↦ a ≤ 0)
      (fun a ↦ a ≤ 0) (fun a ↦ 0 ≤ a)
    let Q := fin6At (fun b ↦ 0 < b) (fun b ↦ b < 0) (fun b ↦ 0 < b) (fun b ↦ 0 < b)
      (fun b ↦ 0 < b) (fun b ↦ b < 0)
    refine satisfiesSingularityCondAt_of_ratIdxList hω hm hlam M
      (by
        rw [ag2SecondCoeff_four_smul_ag2Beta_zero_eq_listProd hω m]
        congr 1; simp only [M, ag2PosRootVec, List.map_cons, List.map_nil]; push_cast; rfl)
      (by simp only [M, List.map_cons, List.map_nil]; decide)
      (fun p ↦ by
        rw [mem_singularitySet_twoAG2Shifts_four_smul_ag2Beta_zero hω m hm]
        simp only [M, ag2PosRootVec, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, hm2, true_and]
        norm_num; tauto)
      (fin6_disj_of_PQ P Q
        (fun z hz ↦ by
          simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [P, fin6At_1, fin6At_2, fin6At_3, fin6At_4, fin6At_5] <;>
            norm_num)
        (fun z hz ↦ by
          simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [Q, fin6At_1, fin6At_2, fin6At_3, fin6At_4, fin6At_5] <;>
            linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_0] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_1] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_2] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_3] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_4] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_5] at ha hb; linarith))

private lemma satisfiesSingularityCondAt_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) ((2 : ℂ) • ag2Beta ω 0) := by
  have hlam : ag2SecondLambda ω m ((2 : ℂ) • ag2Beta ω 0) ≠ 0 :=
    ag2SecondLambda_ne_zero hω hm (two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
  let M : List (Fin 6 × ℚ × ℚ) :=
    [ (0, 1, 5 / 3), (0, -1, -(5 / 3)),
      (1, 0, -(m : ℚ)), (2, 0, (m : ℚ)),
      (4, 0, 3 * (m : ℚ) + 2), (4, -2, -(3 * (m : ℚ) + 2)), (4, 1, 3 * (m : ℚ)),
      (5, 0, -(3 * (m : ℚ) + 2)), (5, 2, 3 * (m : ℚ) + 2), (5, -1, -(3 * (m : ℚ))),
      (3, 0, 3 * (m : ℚ) + 2), (3, -1, 3 * (m : ℚ) - 1), (3, -3, -7), (3, 1, 5) ]
  have hm_rat : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  let P := fin6At (fun a ↦ -1 ≤ a ∧ a ≤ 1) (fun a ↦ 0 ≤ a) (fun a ↦ a ≤ 0)
    (fun a ↦ -3 ≤ a ∧ a ≤ 1) (fun a ↦ -2 ≤ a ∧ a ≤ 1) (fun a ↦ -1 ≤ a ∧ a ≤ 2)
  let Q := fin6At (fun b ↦ b ≤ -(5 / 3) ∨ 5 / 3 ≤ b) (fun b ↦ b ≤ -1) (fun b ↦ 1 ≤ b)
    (fun b ↦ b ≤ -7 ∨ 2 ≤ b) (fun b ↦ b ≤ -5 ∨ 3 ≤ b) (fun b ↦ b ≤ -3 ∨ 5 ≤ b)
  refine satisfiesSingularityCondAt_of_ratIdxList hω hm hlam M
    (by rw [ag2SecondCoeff_two_smul_ag2Beta_zero_eq_ratListProd hω m]; congr 1)
    (by simp only [M, List.map_cons, List.map_nil]; decide)
    (fun p ↦ by
      rw [mem_singularitySet_twoAG2Shifts_two_smul_ag2Beta_zero hω m hm]
      simp only [M, ag2PosRootVec, List.map_cons, List.map_nil]
      norm_num)
    (fin6_disj_of_PQ P Q
      (fun z hz ↦ by
        simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;>
          simp only [P, fin6At_0, fin6At_1, fin6At_2, fin6At_3, fin6At_4, fin6At_5] <;> norm_num)
      (fun z hz ↦ by
        simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;>
          simp only [Q, fin6At_0, fin6At_1, fin6At_2, fin6At_3, fin6At_4, fin6At_5] <;>
          first | linarith | (left; linarith) | (right; linarith))
      (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_0] at ha hb; rcases hb with hb | hb <;> linarith)
      (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_1] at ha hb; linarith)
      (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_2] at ha hb; linarith)
      (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_3] at ha hb; rcases hb with hb | hb <;> linarith)
      (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_4] at ha hb; rcases hb with hb | hb <;> linarith)
      (fun a b ha hb ↦ by
        dsimp only [P, Q, fin6At_5] at ha hb; rcases hb with hb | hb <;> linarith))

private lemma satisfiesSingularityCondAt_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) ((2 : ℂ) • ag2Alpha ω 0) := by
  have hlam : ag2SecondLambda ω m ((2 : ℂ) • ag2Alpha ω 0) ≠ 0 :=
    ag2SecondLambda_ne_zero hω hm (two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
  by_cases hm1 : m = 1
  · subst hm1
    let M : List (Fin 6 × ℚ × ℚ) :=
      [ (4, 0, 5), (4, -1, 3), (4, -2, 1), (5, 0, 5), (5, -1, 3), (5, -2, 1),
        (3, 1, 7), (3, -1, -7), (1, 0, 1), (2, 0, 1), (0, -1, 1) ]
    refine satisfiesSingularityCondAt_of_ratIdxList hω hm hlam M
      (by
        rw [ag2SecondCoeff_two_smul_ag2Alpha_one_eq_reducedListProd hω]
        congr 1; simp only [M, ag2PosRootVec, List.map_cons, List.map_nil]; norm_num)
      (by decide)
      (fun p ↦ by
        rw [mem_singularitySet_twoAG2Shifts_two_smul_ag2Alpha_zero hω 1 hm]
        simp only [M, ag2PosRootVec, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        norm_num)
      (by decide)
  · have hm2 : 2 ≤ m := by omega
    have hm_rat : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    let M : List (Fin 6 × ℚ × ℚ) :=
      [ (4, 0, 3 * (m : ℚ) + 2), (4, -1, 3 * (m : ℚ)), (4, -2, 3 * (m : ℚ) - 2),
        (5, 0, 3 * (m : ℚ) + 2), (5, -1, 3 * (m : ℚ)), (5, -2, 3 * (m : ℚ) - 2),
        (3, 1, 7), (3, -1, -7),
        (1, 0, (m : ℚ)), (2, 0, (m : ℚ)), (0, 0, (m : ℚ)), (0, -1, (m : ℚ) - 1) ]
    let P := fin6At (fun a ↦ a ≤ 0) (fun a ↦ a ≤ 0) (fun a ↦ a ≤ 0)
      (fun a ↦ -1 ≤ a ∧ a ≤ 1) (fun a ↦ a ≤ 0) (fun a ↦ a ≤ 0)
    let Q := fin6At (fun b ↦ 1 ≤ b) (fun b ↦ 1 ≤ b) (fun b ↦ 1 ≤ b)
      (fun b ↦ b ≤ -7 ∨ 7 ≤ b) (fun b ↦ 1 ≤ b) (fun b ↦ 1 ≤ b)
    refine satisfiesSingularityCondAt_of_ratIdxList hω hm hlam M
      (by
        rw [ag2SecondCoeff_two_smul_ag2Alpha_zero_eq_listProd hω m]
        congr 1; simp only [M, ag2PosRootVec, List.map_cons, List.map_nil]; push_cast; norm_num)
      (by simp only [M, List.map_cons, List.map_nil]; decide)
      (fun p ↦ by
        rw [mem_singularitySet_twoAG2Shifts_two_smul_ag2Alpha_zero hω m hm]
        simp only [M, ag2PosRootVec, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, hm2, true_and]
        norm_num; tauto)
      (fin6_disj_of_PQ P Q
        (fun z hz ↦ by
          simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [P, fin6At_0, fin6At_1, fin6At_2, fin6At_3, fin6At_4, fin6At_5] <;>
            norm_num)
        (fun z hz ↦ by
          simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [Q, fin6At_0, fin6At_1, fin6At_2, fin6At_3, fin6At_4, fin6At_5] <;>
            first | linarith | (left; linarith) | (right; linarith))
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_0] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_1] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_2] at ha hb; linarith)
        (fun a b ha hb ↦ by
          dsimp only [P, Q, fin6At_3] at ha hb; rcases hb with hb | hb <;> linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_4] at ha hb; linarith)
        (fun a b ha hb ↦ by dsimp only [P, Q, fin6At_5] at ha hb; linarith))

/-- Condition $(D_2)$ (`SatisfiesSingularityCond`) for `ag2SecondCoeff ω m` (`ω ≠ 0`, `1 ≤ m`). -/
theorem satisfiesSingularityCond_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    SatisfiesSingularityCond (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) := by
  have hall : ∀ τ ∈ twoAG2Shifts ω,
      SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
        (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) τ := by
    intro τ hτ
    obtain ⟨w, hw, rfl | rfl | rfl⟩ := exists_weylGroup_rep_of_mem_twoAG2Shifts hω m hm hτ
    · exact satisfiesSingularityCondAt_weylGroup (isWeylInvariantConfig_ag2Config hω m hm)
        (isWeylInvariantShifts_twoAG2Shifts hω m hm)
        (isWeylInvariantAxiomatics_ag2Config hω m hm).2
        (satisfiesSymmetryCond_ag2SecondCoeff hω m hm) hw
        (four_smul_ag2Beta_mem_twoAG2Shifts ω 0)
        (satisfiesSingularityCondAt_four_smul_ag2Beta_zero hω m hm)
    · exact satisfiesSingularityCondAt_weylGroup (isWeylInvariantConfig_ag2Config hω m hm)
        (isWeylInvariantShifts_twoAG2Shifts hω m hm)
        (isWeylInvariantAxiomatics_ag2Config hω m hm).2
        (satisfiesSymmetryCond_ag2SecondCoeff hω m hm) hw
        (two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
        (satisfiesSingularityCondAt_two_smul_ag2Beta_zero hω m hm)
    · exact satisfiesSingularityCondAt_weylGroup (isWeylInvariantConfig_ag2Config hω m hm)
        (isWeylInvariantShifts_twoAG2Shifts hω m hm)
        (isWeylInvariantAxiomatics_ag2Config hω m hm).2
        (satisfiesSymmetryCond_ag2SecondCoeff hω m hm) hw
        (two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
        (satisfiesSingularityCondAt_two_smul_ag2Alpha_zero hω m hm)
  exact ⟨fun τ hτ ↦ ((satisfiesSingularityCondAt_iff _ _ _ _ _).mp (hall τ hτ)).1,
    fun τ hτ ↦ ((satisfiesSingularityCondAt_iff _ _ _ _ _).mp (hall τ hτ)).2⟩

/-- `ag2SecondDualOp ω m` satisfies `HasLinearFactorDenominators` for `ω ≠ 0` and `1 ≤ m`. -/
theorem hasLinearFactorDenominators_ag2SecondDualOp {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasLinearFactorDenominators (ag2SecondDualOp ω m) := by
  rw [ag2SecondDualOp_def]
  exact hasLinearFactorDenominators_diffOp (isWeylInvariantShifts_twoAG2Shifts hω m hm).1
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm)

end SecondDualSingularity

end Papers.arxiv_2204_03677
