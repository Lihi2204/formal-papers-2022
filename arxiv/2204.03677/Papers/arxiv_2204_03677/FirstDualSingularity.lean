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

public import Papers.arxiv_2204_03677.FirstDualDefs
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars

/-!
# First Dual Difference Operator $\mathcal{D}_1$: Singularity Condition $(D_2)$

This module verifies condition $(D_2)$ (`satisfiesSingularityCond_ag2FirstCoeff`) and
`HasLinearFactorDenominators` (`hasLinearFactorDenominators_ag2FirstDualOp`) for the first
$AG_2$ dual difference operator `ag2FirstDualOp`, using explicit singularity-set
characterizations on the two $G_2$ Weyl orbits $2\beta_1$ and $2\alpha_1$.

## Main declarations

* `SatisfiesSingularityCondAt`, `satisfiesSingularityCondAt_weylGroup`,
  `satisfiesSingularityCondAt_of_factorList`: reusable orbit-reduction and factor-list criteria for
  local singularity condition $(D_2)$.
* `mem_singularitySet_two_smul_ag2Beta_zero`, `mem_singularitySet_two_smul_ag2Alpha_zero`:
  exact singularity sets $S_{2\beta_1}$ and $S_{2\alpha_1}$.
* `satisfiesSingularityCond_ag2FirstCoeff`, `hasLinearFactorDenominators_ag2FirstDualOp`:
  condition $(D_2)$ for `ag2FirstCoeff ω m` and `HasLinearFactorDenominators` for
  `ag2FirstDualOp ω m`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 4 (, line 796):
`satisfiesSingularityCond_ag2FirstCoeff`, `hasLinearFactorDenominators_ag2FirstDualOp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

section SingularityCond

private lemma half_smul_two_smul (u : Fin 2 → ℂ) : (1 / 2 : ℂ) • ((2 : ℂ) • u) = u := by
  rw [smul_smul]; norm_num

/-- Local $(D_2)$ singularity-set condition at a fixed shift `τ`. -/
def SatisfiesSingularityCondAt (cfg : RootConfig 2) (S : Finset (Fin 2 → ℂ))
    (A : (Fin 2 → ℂ) → Finset ℕ) (a : (Fin 2 → ℂ) → RatFuncn 2) (τ : Fin 2 → ℂ) : Prop :=
  (∀ α ∈ cfg.reducedPosRoots, ∀ c : ℂ,
    HasSimplePoleAtHyperplane α (c * bilinPair α α) (a τ) ↔
      (α, c) ∈ singularitySet cfg S A τ) ∧
  (∃ P : MvPolynomial (Fin 2) ℂ,
    a τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P)

theorem satisfiesSingularityCondAt_iff (cfg : RootConfig 2) (S : Finset (Fin 2 → ℂ))
    (A : (Fin 2 → ℂ) → Finset ℕ) (a : (Fin 2 → ℂ) → RatFuncn 2) (τ : Fin 2 → ℂ) :
    SatisfiesSingularityCondAt cfg S A a τ ↔
      (∀ α ∈ cfg.reducedPosRoots, ∀ c : ℂ,
        HasSimplePoleAtHyperplane α (c * bilinPair α α) (a τ) ↔
          (α, c) ∈ singularitySet cfg S A τ) ∧
      (∃ P : MvPolynomial (Fin 2) ℂ,
        a τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
          algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P) := by rfl

/-- Hyperplane simplicity is invariant under negating both normal vector and offset. -/
theorem hasSimplePoleAtHyperplane_neg_hyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ)
    (f : RatFuncn n) :
    HasSimplePoleAtHyperplane (-α) (-a) f ↔ HasSimplePoleAtHyperplane α a f := by
  rw [hasSimplePoleAtHyperplane_iff, hasSimplePoleAtHyperplane_iff,
    isRegularAtHyperplane_neg_hyperplane, hasAtMostSimplePole_iff, hasAtMostSimplePole_iff,
    affineLinearForm_neg, map_neg, neg_mul, isRegularAtHyperplane_neg_hyperplane]
  exact and_congr_right' ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Weyl-group equivariance of `SatisfiesSingularityCondAt`. -/
theorem satisfiesSingularityCondAt_weylGroup {cfg : RootConfig 2}
    {S : Finset (Fin 2 → ℂ)} {A : (Fin 2 → ℂ) → Finset ℕ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    (hW : IsWeylInvariantConfig cfg) (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₃ : SatisfiesSymmetryCond cfg S a)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ S)
    (hτCond : SatisfiesSingularityCondAt cfg S A a τ) :
    SatisfiesSingularityCondAt cfg S A a (w τ) := by
  classical
  have hbil := bilinPair_weylGroup hw
  have hkey : ∀ (u : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)), u ∈ weylGroup cfg →
      ∀ β ∈ cfg.reducedPosRoots,
        absRoot cfg (u⁻¹ (absRoot cfg (u β))) = β ∧
        rootSign cfg (u⁻¹ (absRoot cfg (u β))) * rootSign cfg (u β) = 1 := by
    intro u _ β hβ
    have hβ_pos : β ∈ cfg.posRoots := cfg.reducedPosRoots_subset_posRoots hβ
    by_cases hp : u β ∈ cfg.posRoots
    · rw [absRoot_of_mem_posRoots hp, rootSign_of_mem_posRoots hp, mul_one]
      have hinv : u⁻¹ (u β) = β := u.symm_apply_apply β
      rw [hinv, absRoot_of_mem_posRoots hβ_pos, rootSign_of_mem_posRoots hβ_pos]
      exact ⟨rfl, rfl⟩
    · rw [absRoot_of_notMem_posRoots hp, rootSign_of_notMem_posRoots hp, map_neg]
      have hinv : u⁻¹ (u β) = β := u.symm_apply_apply β
      rw [hinv, absRoot_of_notMem_posRoots (cfg.notMem_posRoots_neg hβ_pos), neg_neg,
        rootSign_of_notMem_posRoots (cfg.notMem_posRoots_neg hβ_pos)]
      exact ⟨rfl, by norm_num⟩
  refine ⟨fun β hβ c' ↦ ?_, ?_⟩
  · let α := absRoot cfg (w⁻¹ β)
    let sgn := rootSign cfg (w⁻¹ β)
    let c := sgn * c'
    have hwβ_red : w⁻¹ β ∈ cfg.reducedRoots := by
      rw [weylGroup_mem_reducedRoots_iff hW (inv_mem hw), cfg.mem_reducedRoots]
      exact ⟨cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hβ),
        (cfg.mem_reducedPosRoots.mp hβ).2⟩
    have hα_red : α ∈ cfg.reducedPosRoots := absRoot_mem_reducedPosRoots hW hwβ_red
    obtain ⟨habs_eq, hsgn_eq⟩ := hkey w⁻¹ (inv_mem hw) β hβ
    rw [inv_inv] at habs_eq hsgn_eq
    have hc_eq : rootSign cfg (w α) * c = c' := by
      dsimp only [c, sgn, α]; rw [← mul_assoc, hsgn_eq, one_mul]
    rw [← habs_eq, ← hc_eq,
      ← mem_singularitySet_weylGroup_iff hW hS hA hw hα_red τ c,
      ← hτCond.1 α hα_red c, habs_eq, hc_eq, ← hD₃ w hw τ hτ]
    have hwα_vec : w α = sgn • β := by
      dsimp only [α, sgn]
      have h1 : rootSign cfg (w⁻¹ β) • absRoot cfg (w⁻¹ β) = w⁻¹ β := rootSign_smul_absRoot _ _
      have h2 := congrArg (⇑w) (congrArg (rootSign cfg (w⁻¹ β) • ·) h1)
      have hww : w (w⁻¹ β) = β := w.apply_symm_apply β
      rw [smul_smul, rootSign_mul_self, one_smul, map_smul, hww] at h2
      exact h2
    have hnorm : bilinPair α α = bilinPair β β := by
      dsimp only [α]; rw [bilinPair_absRoot_self, bilinPair_weylGroup (inv_mem hw)]
    have hpole := hasSimplePoleAtHyperplane_ratMapLinearEquiv_iff hbil α (c * bilinPair α α) (a τ)
    by_cases hp : w⁻¹ β ∈ cfg.posRoots
    · have hs1 : sgn = 1 := rootSign_of_mem_posRoots hp
      have hc1 : c = c' := by dsimp only [c]; rw [hs1, one_mul]
      have hlhs : HasSimplePoleAtHyperplane β (c' * bilinPair β β) (ratMapLinearEquiv w (a τ)) ↔
          HasSimplePoleAtHyperplane (w α) (c * bilinPair α α) (ratMapLinearEquiv w (a τ)) := by
        rw [hwα_vec, hs1, one_smul, hc1, hnorm]
      exact hlhs.trans hpole
    · have hs1 : sgn = -1 := rootSign_of_notMem_posRoots hp
      have hc1 : c = -c' := by dsimp only [c]; rw [hs1, neg_one_mul]
      have hlhs : HasSimplePoleAtHyperplane β (c' * bilinPair β β) (ratMapLinearEquiv w (a τ)) ↔
          HasSimplePoleAtHyperplane (w α) (c * bilinPair α α) (ratMapLinearEquiv w (a τ)) := by
        rw [hwα_vec, hs1, neg_one_smul, hc1, neg_mul, hnorm,
          hasSimplePoleAtHyperplane_neg_hyperplane]
      exact hlhs.trans hpole
  · obtain ⟨P₀, hP₀⟩ := hτCond.2
    let φ : (Fin 2 → ℂ) × ℂ → (Fin 2 → ℂ) × ℂ := fun p ↦
      (absRoot cfg (w p.1), rootSign cfg (w p.1) * p.2)
    let ψ : (Fin 2 → ℂ) × ℂ → (Fin 2 → ℂ) × ℂ := fun q ↦
      (absRoot cfg (w⁻¹ q.1), rootSign cfg (w⁻¹ q.1) * q.2)
    have hφ_mem : ∀ p ∈ singularitySet cfg S A τ, φ p ∈ singularitySet cfg S A (w τ) := by
      rintro ⟨α, c⟩ hp
      exact (mem_singularitySet_weylGroup_iff hW hS hA hw (mem_singularitySet.mp hp).1 τ c).mp hp
    have hψ_mem : ∀ q ∈ singularitySet cfg S A (w τ), ψ q ∈ singularitySet cfg S A τ := by
      rintro ⟨β, c'⟩ hq
      have hmem := (mem_singularitySet_weylGroup_iff hW hS hA (inv_mem hw)
        (mem_singularitySet.mp hq).1 (w τ) c').mp hq
      have hinv : w⁻¹ (w τ) = τ := w.symm_apply_apply τ
      rwa [hinv] at hmem
    have hbij_prod :
        (∏ q ∈ singularitySet cfg S A (w τ), affineLinearForm q.1 (q.2 * bilinPair q.1 q.1)) =
        ∏ p ∈ singularitySet cfg S A τ,
          MvPolynomial.C (rootSign cfg (w p.1)) *
            polyMapLinearEquiv w (affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) := by
      refine (Finset.prod_nbij' φ ψ hφ_mem hψ_mem (fun p hp ↦ ?_) (fun q hq ↦ ?_)
        (fun p _ ↦ ?_)).symm
      · rcases p with ⟨α, c⟩
        obtain ⟨h1, h2⟩ := hkey w hw α (mem_singularitySet.mp hp).1
        exact Prod.ext h1 (by change rootSign cfg (w⁻¹ (absRoot cfg (w α))) *
          (rootSign cfg (w α) * c) = c; rw [← mul_assoc, h2, one_mul])
      · rcases q with ⟨β, c'⟩
        obtain ⟨h1, h2⟩ := hkey w⁻¹ (inv_mem hw) β (mem_singularitySet.mp hq).1
        rw [inv_inv] at h1 h2
        exact Prod.ext h1 (by change rootSign cfg (w (absRoot cfg (w⁻¹ β))) *
          (rootSign cfg (w⁻¹ β) * c') = c'; rw [← mul_assoc, h2, one_mul])
      · rw [polyMapLinearEquiv_affineLinearForm hbil]
        dsimp only [φ]
        rw [bilinPair_absRoot_self, hbil p.1 p.1]
        by_cases hp_pos : w p.1 ∈ cfg.posRoots
        · rw [absRoot_of_mem_posRoots hp_pos, rootSign_of_mem_posRoots hp_pos]; simp
        · rw [absRoot_of_notMem_posRoots hp_pos, rootSign_of_notMem_posRoots hp_pos,
            map_neg, map_one, neg_one_mul]
          exact MvPolynomial.funext fun z ↦ by simp; ring
    let SgnProd : MvPolynomial (Fin 2) ℂ :=
      ∏ p ∈ singularitySet cfg S A τ, MvPolynomial.C (rootSign cfg (w p.1))
    refine ⟨SgnProd * polyMapLinearEquiv w P₀, ?_⟩
    have himg := congrArg (ratMapLinearEquiv w) hP₀
    rw [map_mul, hD₃ w hw τ hτ, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap,
      map_prod] at himg
    rw [hbij_prod, Finset.prod_mul_distrib, map_mul, map_mul]
    calc a (w τ) * (algebraMap _ _ SgnProd * algebraMap _ _
            (∏ x ∈ singularitySet cfg S A τ, polyMapLinearEquiv w
              (affineLinearForm x.1 (x.2 * bilinPair x.1 x.1))))
        = algebraMap _ _ SgnProd * (a (w τ) * algebraMap _ _
            (∏ x ∈ singularitySet cfg S A τ, polyMapLinearEquiv w
              (affineLinearForm x.1 (x.2 * bilinPair x.1 x.1)))) := by ring
      _ = algebraMap _ _ SgnProd * algebraMap _ _ (polyMapLinearEquiv w P₀) := by rw [himg]

/-- Factor-list criterion verifying `SatisfiesSingularityCondAt` from reduced positive roots. -/
theorem satisfiesSingularityCondAt_of_factorList {cfg : RootConfig 2}
    {S : Finset (Fin 2 → ℂ)} {A : (Fin 2 → ℂ) → Finset ℕ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    {τ : Fin 2 → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (L : List ((Fin 2 → ℂ) × ℤ × ℤ))
    (ha : a τ = algebraMap ℂ (RatFuncn 2) κ *
      (L.map (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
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
    rw [hT_eq, List.prod_toFinset _ hnodup, List.map_map]
    rfl
  have hclear : a τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P_poly := by
    rw [ha, hprod_den]
    have hlist : ∀ M : List ((Fin 2 → ℂ) × ℤ × ℤ),
        (∀ x ∈ M, x.1 ∈ cfg.reducedPosRoots) →
        (M.map (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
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
            ((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1 =
            (x.2.2 : ℂ) * bilinPair x.1 x.1 := by push_cast; ring
        have htl := ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
        simp only [List.map_cons, List.prod_cons, map_mul]
        rw [ratLinFactor_eq_div hx0, hadd]
        set N := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1))
        set D := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1))
        set Ftl := (tl.map (fun x ↦ ratLinFactor x.1
          (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
          ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod
        set Dtl := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (tl.map (fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod
        calc (N / D * Ftl) * (D * Dtl) = (N / D * D) * (Ftl * Dtl) := by ring
          _ = N * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (tl.map (fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1))).prod := by
            rw [div_mul_cancel₀ _ hden_ne, htl]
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
    have hlist_ndvd : ∀ M : List ((Fin 2 → ℂ) × ℤ × ℤ), (∀ y ∈ M, y ∈ L) →
        ¬ (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1) ∣
          (M.map (fun y ↦ affineLinearForm y.1 ((y.2.2 : ℂ) * bilinPair y.1 y.1))).prod) := by
      intro M hML
      induction M with
      | nil => exact hprime.not_dvd_one
      | cons y tl ih =>
        rw [List.map_cons, List.prod_cons]
        refine hprime.not_dvd_mul (fun hdy ↦ ?_)
          (ih fun z hz ↦ hML z (List.mem_cons_of_mem y hz))
        have hyL := hML y List.mem_cons_self
        have hy_red := hred y hyL
        have hy0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hy_red)
        have hassoc := hprime.irreducible.associated_of_dvd
          (prime_affineLinearForm hy0 _).irreducible hdy
        refine not_associated_affineLinearForm_of_mem_reducedPosRoots
          (q₁ := (x.1, (x.2.1 : ℂ) * bilinPair x.1 x.1))
          (q₂ := (y.1, (y.2.2 : ℂ) * bilinPair y.1 y.1)) hx_red hy_red ?_ hassoc
        intro heq
        have h1 : x.1 = y.1 := (Prod.mk.inj heq).1
        have h2 : (x.2.1 : ℂ) * bilinPair x.1 x.1 = (y.2.2 : ℂ) * bilinPair y.1 y.1 :=
          (Prod.mk.inj heq).2
        rw [← h1] at h2
        have hni := cfg.nonisotropic x.1 (cfg.posRoots_subset_roots
          (cfg.reducedPosRoots_subset_posRoots hx_red))
        have hcast := mul_right_cancel₀ hni h2
        exact hdisj x hxL y hyL h1 (Int.cast_injective hcast)
    exact hlist_ndvd L (fun _ h ↦ h) hdvd_list
  let T := singularitySet cfg S A τ
  have hT_red : ∀ p ∈ T, p.1 ∈ cfg.reducedPosRoots := fun p hp ↦ (mem_singularitySet.mp hp).1
  let Q_τ := ∏ p ∈ T, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)
  have hQ_ne : Q_τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    affineLinearForm_ne_zero
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots (hT_red p hp))) _
  have ha_eq : a τ = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P_poly /
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q_τ :=
    (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)).mpr hclear
  refine ⟨fun α hα c ↦ ?_, ⟨P_poly, hclear⟩⟩
  have hnot_dvd_sub : ∀ (U : Finset ((Fin 2 → ℂ) × ℂ)),
      (∀ p ∈ U, p.1 ∈ cfg.reducedPosRoots) → (α, c) ∉ U →
      ¬ (affineLinearForm α (c * bilinPair α α) ∣
        ∏ p ∈ U, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) := by
    intro U hU hnot
    have hα0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)
    have hpα := prime_affineLinearForm hα0 (c * bilinPair α α)
    induction U using Finset.induction_on with
    | empty => exact hpα.not_dvd_one
    | insert p U' hpU ih =>
      rw [Finset.mem_insert, not_or] at hnot
      rw [Finset.prod_insert hpU]
      refine hpα.not_dvd_mul (fun hd ↦ ?_)
        (ih (fun q hq ↦ hU q (Finset.mem_insert_of_mem hq)) hnot.2)
      have hp_r := hU p (Finset.mem_insert_self p U')
      have hp0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hp_r)
      have hassoc := hpα.irreducible.associated_of_dvd
        (prime_affineLinearForm hp0 _).irreducible hd
      refine not_associated_affineLinearForm_of_mem_reducedPosRoots
        (q₁ := (α, c * bilinPair α α)) (q₂ := (p.1, p.2 * bilinPair p.1 p.1)) hα hp_r ?_ hassoc
      intro heq
      have h1 : α = p.1 := (Prod.mk.inj heq).1
      have h2 : c * bilinPair α α = p.2 * bilinPair p.1 p.1 := (Prod.mk.inj heq).2
      rw [← h1] at h2
      have hni := cfg.nonisotropic α
        (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
      exact hnot.1 (Prod.ext h1 (mul_right_cancel₀ hni h2))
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

private lemma int_quad_of_inSingularitySet {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ α : Fin 2 → ℂ} {c : ℂ} {b : ℤ} {Q : ℤ → ℤ}
    (hmem : InSingularitySet (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ α c)
    (hb : bilinPair τ (coroot ((2 : ℂ) • α)) = (b : ℂ))
    (hQ : ∀ z : ℤ,
      bilinPair ((1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α)
        ((1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α) = ((Q z : ℤ) : ℂ) * ω ^ 2) :
    ∃ z : ℤ, c = (z : ℂ) ∧ z + b ≠ 0 ∧ Int.natAbs (z + b) ∈ (ag2Config ω hω m hm).axiomShifts α ∧
      (Q z = 0 ∨ Q z = 1 ∨ Q z = 3) := by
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
  · left
    have hv0 : (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α = 0 := by
      rw [← hvec, h0, smul_zero]
    have hq0 := hQ z
    rw [hv0, bilinPair_zero_left] at hq0
    exact Int.cast_injective (α := ℂ)
      (by simpa using (mul_eq_zero.mp hq0.symm).resolve_right hsq)
  · obtain ⟨u, hu, hu_eq⟩ := mem_twoG2Shifts.mp hS
    have hu_v : u = (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α := by
      rw [← hvec, ← hu_eq, half_smul_two_smul]
    have hq := hQ z
    rw [← hu_v] at hq
    rcases mem_g2Roots.mp hu with huL | huS
    · right; right
      rw [bilinPair_self_of_mem_g2LongRoots huL] at hq
      exact Int.cast_injective (α := ℂ) (by push_cast; exact mul_right_cancel₀ hsq hq.symm)
    · right; left
      rw [bilinPair_self_of_mem_g2ShortRoots huS] at hq
      exact Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination -hq))

private lemma mem_inSingularitySet_mk {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ α : Fin 2 → ℂ} {c : ℂ} (hα : α ∈ g2PosRoots ω)
    (hlam : partnerShift α τ c = 0 ∨ ∃ u ∈ g2Roots ω, partnerShift α τ c = (2 : ℂ) • u)
    {s : ℕ} (hs : s ∈ (ag2Config ω hω m hm).axiomShifts α)
    (hcor : c + bilinPair τ (coroot ((2 : ℂ) • α)) = (s : ℂ) ∨
      c + bilinPair τ (coroot ((2 : ℂ) • α)) = -(s : ℂ)) :
    InSingularitySet (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ α c := by
  refine ⟨by rwa [ag2Config_reducedPosRoots], ?_, ⟨s, hs, hcor⟩⟩
  rcases hlam with h0 | ⟨u, hu, heq⟩
  · exact Or.inl h0
  · exact Or.inr (mem_twoG2Shifts.mpr ⟨u, hu, heq.symm⟩)

/-- Coordinate criterion identifying `partnerShift α τ c` with `(2 : ℂ) • u`. -/
theorem partnerShift_eq_two_smul_of_coord {α τ u : Fin 2 → ℂ} {c k_val : ℂ}
    (hk : 2 * bilinPair α τ / bilinPair α α = k_val)
    (hcoord : ∀ i : Fin 2, τ i - k_val * α i - (2 * c) * α i = 2 * u i) :
    partnerShift α τ c = (2 : ℂ) • u := by
  rw [partnerShift_def, orthoReflect_apply_eq, hk]
  ext i
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hcoord i

/-- Exact singularity set `singularitySet` of `ag2FirstCoeff ω m` at `τ = 2β₁`. -/
theorem mem_singularitySet_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts ((2 : ℂ) • ag2Beta ω 0) ↔
    p ∈ ([ (ag2Beta ω 1, (0 : ℤ), (3 * (m : ℤ) + 2 : ℤ)),
           (ag2Beta ω 1, -2, -(3 * (m : ℤ) + 2)),
           (ag2Beta ω 1, 1, 3 * (m : ℤ)),
           (ag2Beta ω 2, 0, -(3 * (m : ℤ) + 2)),
           (ag2Beta ω 2, 2, 3 * (m : ℤ) + 2),
           (ag2Beta ω 2, -1, -(3 * (m : ℤ))),
           (ag2Alpha ω 1, 0, -(m : ℤ)),
           (ag2Alpha ω 2, 0, (m : ℤ)),
           (ag2Beta ω 0, 0, 3 * (m : ℤ) + 2),
           (ag2Beta ω 0, -1, 3 * (m : ℤ) - 1) ].map (fun x ↦ (x.1, (x.2.1 : ℂ)))) := by
  classical
  rcases p with ⟨α, c⟩
  rw [mem_singularitySet]
  dsimp only
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  constructor
  · intro hmem
    have hα_pos : α ∈ g2PosRoots ω := by
      have h1 := hmem.1; rwa [ag2Config_reducedPosRoots] at h1
    rcases mem_g2PosRoots.mp hα_pos with hL | hS
    · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · obtain ⟨z, _, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 0)
          (Q := fun z ↦ 1 + 3 * z ^ 2)
          (by simp [bilinPair_coroot_two_smul])
          (fun z ↦ by
            rw [orthoReflect_smul, half_smul_two_smul, orthoReflect_ag2Alpha_zero_ag2Beta_zero]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left,
              bilinPair_smul_right, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self,
              bilinPair_ag2Beta_ag2Alpha_same, bilinPair_ag2Alpha_ag2Beta_same]
            push_cast; ring)
        have hle : 1 + 3 * z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz0 : z = 0 := by nlinarith
        exact absurd (by omega) hne
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := -1)
          (Q := fun z ↦ 1 - 3 * z + 3 * z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
                bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            rw [orthoReflect_smul, half_smul_two_smul, orthoReflect_ag2Alpha_one_ag2Beta_zero hω]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left,
              bilinPair_smul_right, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self,
              bilinPair_ag2Alpha_one_ag2Beta_two, bilinPair_comm (ag2Beta ω 2)]
            push_cast; ring)
        have hle : 1 - 3 * z + 3 * z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = 1 := by
          have hlo : -1 < z := by nlinarith
          have hhi : z < 2 := by nlinarith
          omega
        rcases hz with rfl | rfl
        · simp
        · exact absurd (by omega) hne
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 1)
          (Q := fun z ↦ 1 + 3 * z + 3 * z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
                bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            have href : orthoReflect (ag2Alpha ω 2) (ag2Beta ω 0) = -ag2Beta ω 1 := by
              rw [orthoReflect_apply_eq, bilinPair_ag2Alpha_two_ag2Beta_zero,
                bilinPair_ag2Alpha_self, show 2 * (3 / 2 * ω ^ 2) / (3 * ω ^ 2) = 1 from by
                  field_simp [hsq], one_smul]
              ext k; (fin_cases k <;> simp); ring
            rw [orthoReflect_smul, half_smul_two_smul, href]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_neg_left,
              bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
              bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self, bilinPair_ag2Alpha_two_ag2Beta_one,
              bilinPair_comm (ag2Beta ω 1)]
            push_cast; ring)
        have hle : 1 + 3 * z + 3 * z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = -1 := by
          have hlo : -2 < z := by nlinarith
          have hhi : z < 1 := by nlinarith
          omega
        rcases hz with rfl | rfl
        · simp
        · exact absurd (by omega) hne
    · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 2)
          (Q := fun z ↦ (z + 1) ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            rw [orthoReflect_smul, half_smul_two_smul, orthoReflect_ag2Beta_zero_self hω]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_neg_left,
              bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
              bilinPair_ag2Beta_self]
            push_cast; ring)
        have hle : (z + 1) ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = -1 := by
          have : -2 ≤ z := by nlinarith
          have : z ≤ 0 := by nlinarith
          omega
        rcases hz with rfl | rfl <;> simp
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 1)
          (Q := fun z ↦ 1 + z + z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_one,
                bilinPair_ag2Beta_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            have href : orthoReflect (ag2Beta ω 1) (ag2Beta ω 0) = -ag2Beta ω 2 := by
              rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Beta_zero_one,
                bilinPair_ag2Beta_self, show 2 * (1 / 2 * ω ^ 2) / ω ^ 2 = 1 from by
                  field_simp [hsq], one_smul]
              ext k; (fin_cases k <;> simp); ring
            rw [orthoReflect_smul, half_smul_two_smul, href]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_neg_left,
              bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
              bilinPair_ag2Beta_self, bilinPair_ag2Beta_one_two, bilinPair_comm (ag2Beta ω 2)]
            push_cast; ring)
        have hle : 1 + z + z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = -2 ∨ z = 1 := by
          have : -2 ≤ z := by nlinarith
          have : z ≤ 1 := by nlinarith
          omega
        rcases hz with rfl | rfl | rfl <;> simp
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := -1)
          (Q := fun z ↦ 1 - z + z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_two,
                bilinPair_ag2Beta_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            have href : orthoReflect (ag2Beta ω 2) (ag2Beta ω 0) = ag2Beta ω 1 := by
              rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Beta_zero_two,
                bilinPair_ag2Beta_self, show 2 * (-(1 / 2) * ω ^ 2) / ω ^ 2 = -1 from by
                  field_simp [hsq]]
              ext k; (fin_cases k <;> simp); ring
            rw [orthoReflect_smul, half_smul_two_smul, href]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left,
              bilinPair_smul_right, bilinPair_ag2Beta_self,
              bilinPair_comm (ag2Beta ω 2) (ag2Beta ω 1), bilinPair_ag2Beta_one_two]
            push_cast; ring)
        have hle : 1 - z + z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = 2 ∨ z = -1 := by
          have : -1 ≤ z := by nlinarith
          have : z ≤ 2 := by nlinarith
          omega
        rcases hz with rfl | rfl | rfl <;> simp
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq]
    have hβ_mem : ∀ i : Fin 3, ag2Beta ω i ∈ g2PosRoots ω := fun i ↦
      mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))
    have hα_mem : ∀ i : Fin 3, ag2Alpha ω i ∈ g2PosRoots ω := fun i ↦
      mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩))
    have hsh_β : ∀ (i : Fin 3) (s : ℕ), 1 ≤ s → s ≤ 3 * m →
        s ∈ (ag2Config ω hω m hm).axiomShifts (ag2Beta ω i) := fun i s h1 h2 ↦ by
      rw [ag2Config_axiomShifts_ag2Beta]
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hsh_α : ∀ (i : Fin 3) (s : ℕ), 1 ≤ s → s ≤ m →
        s ∈ (ag2Config ω hω m hm).axiomShifts (ag2Alpha ω i) := fun i s h1 h2 ↦ by
      rw [ag2Config_axiomShifts_ag2Alpha]; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hcor_b1 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 1)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_b2 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 2)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_zero_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_a1 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 1)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_a2 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 2)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_b0 : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
      field_simp [hsq]
    have hk_b1 : 2 * bilinPair (ag2Beta ω 1) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 1) (ag2Beta ω 1) = 2 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Beta_zero_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hk_b2 : 2 * bilinPair (ag2Beta ω 2) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 2) (ag2Beta ω 2) = -2 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Beta_zero_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hk_a1 : 2 * bilinPair (ag2Alpha ω 1) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1) = -2 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_one_ag2Beta_zero,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hk_a2 : 2 * bilinPair (ag2Alpha ω 2) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Alpha ω 2) (ag2Alpha ω 2) = 2 := by
      rw [bilinPair_smul_right, bilinPair_ag2Alpha_two_ag2Beta_zero,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hk_b0 : 2 * bilinPair (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 0) /
        bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = 4 := by
      rw [bilinPair_smul_right, bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 1)
        (Or.inr ⟨-ag2Beta ω 2, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨2, Or.inr rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b1 fun k ↦ by (fin_cases k <;> simp); ring⟩)
        (hsh_β 1 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 1)
        (Or.inr ⟨ag2Alpha ω 2, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b1 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
        (hsh_β 1 1 le_rfl (by omega)) (Or.inr (by rw [hcor_b1]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 1)
        (Or.inr ⟨-ag2Alpha ω 0, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inr rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b1 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
        (hsh_β 1 2 (by omega) (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 2)
        (Or.inr ⟨ag2Beta ω 1, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b2 fun k ↦ by (fin_cases k <;> simp); ring⟩)
        (hsh_β 2 1 le_rfl (by omega)) (Or.inr (by rw [hcor_b2]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 2)
        (Or.inr ⟨-ag2Alpha ω 1, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b2 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
        (hsh_β 2 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b2]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 2)
        (Or.inr ⟨ag2Alpha ω 0, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b2 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
        (hsh_β 2 2 (by omega) (by omega)) (Or.inr (by rw [hcor_b2]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hα_mem 1)
        (Or.inr ⟨ag2Beta ω 2, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨2, Or.inl rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_a1 fun k ↦ by (fin_cases k <;> simp); ring⟩)
        (hsh_α 1 1 le_rfl hm) (Or.inr (by rw [hcor_a1]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hα_mem 2)
        (Or.inr ⟨-ag2Beta ω 1, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_a2 fun k ↦ by (fin_cases k <;> simp); ring⟩)
        (hsh_α 2 1 le_rfl hm) (Or.inl (by rw [hcor_a2]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 0)
        (Or.inr ⟨-ag2Beta ω 0, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inr rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_b0 fun k ↦ by (fin_cases k <;> simp); ring⟩)
        (hsh_β 0 2 (by omega) (by omega)) (Or.inl (by rw [hcor_b0]; norm_num))
    · exact mem_inSingularitySet_mk hω hm (hβ_mem 0)
        (Or.inl (by
          rw [partnerShift_def, orthoReflect_smul, orthoReflect_ag2Beta_zero_self hω]
          ext k; fin_cases k <;> simp))
        (hsh_β 0 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b0]; norm_num))

/-- Exact singularity set `singularitySet` of `ag2FirstCoeff ω m` at `τ = 2α₁`. -/
theorem mem_singularitySet_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (p : (Fin 2 → ℂ) × ℂ) :
    p ∈ singularitySet (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts ((2 : ℂ) • ag2Alpha ω 0) ↔
    (p ∈ ([ (ag2Beta ω 1, (0 : ℤ)),
            (ag2Beta ω 1, -1),
            (ag2Beta ω 1, -2),
            (ag2Beta ω 2, 0),
            (ag2Beta ω 2, -1),
            (ag2Beta ω 2, -2),
            (ag2Alpha ω 1, 0),
            (ag2Alpha ω 2, 0),
            (ag2Alpha ω 0, -1) ].map (fun x ↦ (x.1, (x.2 : ℂ)))) ∨
      (2 ≤ m ∧ p = (ag2Alpha ω 0, 0))) := by
  classical
  rcases p with ⟨α, c⟩
  rw [mem_singularitySet]
  dsimp only
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  constructor
  · intro hmem
    have hα_pos : α ∈ g2PosRoots ω := by
      have h1 := hmem.1; rwa [ag2Config_reducedPosRoots] at h1
    rcases mem_g2PosRoots.mp hα_pos with hL | hS
    · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · obtain ⟨z, rfl, hne, habs, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 2)
          (Q := fun z ↦ 3 * (z + 1) ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            rw [orthoReflect_smul, half_smul_two_smul, orthoReflect_ag2Alpha_zero_self hω]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_neg_left,
              bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
              bilinPair_ag2Alpha_self]
            push_cast; ring)
        have hle : 3 * (z + 1) ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = -1 ∨ z = 0 := by
          have : -2 ≤ z := by nlinarith
          have : z ≤ 0 := by nlinarith
          omega
        rcases hz with rfl | rfl
        · left; simp
        · right
          rw [ag2Config_axiomShifts_ag2Alpha, Finset.mem_Icc] at habs
          exact ⟨by omega, by simp⟩
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 1)
          (Q := fun z ↦ 3 + 3 * z + 3 * z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_one,
                bilinPair_ag2Alpha_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            rw [orthoReflect_smul, half_smul_two_smul, orthoReflect_ag2Alpha_one_ag2Alpha_zero hω]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left,
              bilinPair_smul_right, bilinPair_ag2Alpha_self, bilinPair_ag2Alpha_one_two,
              bilinPair_comm (ag2Alpha ω 2)]
            push_cast; ring)
        have hle : 3 + 3 * z + 3 * z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz0 : z = 0 := by
          have : -1 ≤ z := by nlinarith
          have : z ≤ 0 := by nlinarith
          omega
        subst hz0; left; simp
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 1)
          (Q := fun z ↦ 3 + 3 * z + 3 * z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_two,
                bilinPair_ag2Alpha_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            have href : orthoReflect (ag2Alpha ω 2) (ag2Alpha ω 0) = ag2Alpha ω 1 := by
              rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Alpha_zero_two,
                bilinPair_ag2Alpha_self, show 2 * (3 / 2 * ω ^ 2) / (3 * ω ^ 2) = 1 from by
                  field_simp [hsq], one_smul]
              ext k; (fin_cases k <;> simp); ring
            rw [orthoReflect_smul, half_smul_two_smul, href]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left,
              bilinPair_smul_right, bilinPair_ag2Alpha_self,
              bilinPair_comm (ag2Alpha ω 2) (ag2Alpha ω 1), bilinPair_ag2Alpha_one_two]
            push_cast; ring)
        have hle : 3 + 3 * z + 3 * z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz0 : z = 0 := by
          have : -1 ≤ z := by nlinarith
          have : z ≤ 0 := by nlinarith
          omega
        subst hz0; left; simp
    · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · obtain ⟨z, _, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 0)
          (Q := fun z ↦ 3 + z ^ 2)
          (by simp [bilinPair_coroot_two_smul])
          (fun z ↦ by
            rw [orthoReflect_smul, half_smul_two_smul, orthoReflect_ag2Beta_zero_ag2Alpha_zero]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_smul_left,
              bilinPair_smul_right, bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self,
              bilinPair_ag2Alpha_ag2Beta_same, bilinPair_ag2Beta_ag2Alpha_same]
            push_cast; ring)
        have hle : 3 + z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz0 : z = 0 := by nlinarith
        exact absurd (by omega) hne
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 3)
          (Q := fun z ↦ 3 + 3 * z + z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
                bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Beta_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            have href : orthoReflect (ag2Beta ω 1) (ag2Alpha ω 0) = -ag2Alpha ω 2 := by
              rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one,
                bilinPair_ag2Beta_self, show 2 * (3 / 2 * ω ^ 2) / ω ^ 2 = 3 from by
                  field_simp [hsq]]
              ext k; fin_cases k <;> (simp; ring)
            rw [orthoReflect_smul, half_smul_two_smul, href]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_neg_left,
              bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
              bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self,
              bilinPair_ag2Alpha_two_ag2Beta_one, bilinPair_comm (ag2Beta ω 1)]
            push_cast; ring)
        have hle : 3 + 3 * z + z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = -1 ∨ z = -2 := by
          have : -3 ≤ z := by nlinarith
          have : z ≤ 0 := by nlinarith
          omega
        rcases hz with rfl | rfl | rfl <;> (left; simp)
      · obtain ⟨z, rfl, hne, _, hQ⟩ := int_quad_of_inSingularitySet hω hm hmem (b := 3)
          (Q := fun z ↦ 3 + 3 * z + z ^ 2)
          (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
                bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Beta_self]
              field_simp [hsq]; push_cast; ring)
          (fun z ↦ by
            have href : orthoReflect (ag2Beta ω 2) (ag2Alpha ω 0) = -ag2Alpha ω 1 := by
              rw [orthoReflect_apply_eq, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two,
                bilinPair_ag2Beta_self, show 2 * (3 / 2 * ω ^ 2) / ω ^ 2 = 3 from by
                  field_simp [hsq]]
              ext k; fin_cases k <;> (simp; ring)
            rw [orthoReflect_smul, half_smul_two_smul, href]
            simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_neg_left,
              bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
              bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self,
              bilinPair_ag2Alpha_one_ag2Beta_two, bilinPair_comm (ag2Beta ω 2)]
            push_cast; ring)
        have hle : 3 + 3 * z + z ^ 2 ≤ 3 := by rcases hQ with h | h | h <;> linarith
        have hz : z = 0 ∨ z = -1 ∨ z = -2 := by
          have : -3 ≤ z := by nlinarith
          have : z ≤ 0 := by nlinarith
          omega
        rcases hz with rfl | rfl | rfl <;> (left; simp)
  · have hβ_mem : ∀ i : Fin 3, ag2Beta ω i ∈ g2PosRoots ω := fun i ↦
      mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))
    have hα_mem : ∀ i : Fin 3, ag2Alpha ω i ∈ g2PosRoots ω := fun i ↦
      mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩))
    have hsh_β : ∀ (i : Fin 3) (s : ℕ), 1 ≤ s → s ≤ 3 * m →
        s ∈ (ag2Config ω hω m hm).axiomShifts (ag2Beta ω i) := fun i s h1 h2 ↦ by
      rw [ag2Config_axiomShifts_ag2Beta]
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hsh_α : ∀ (i : Fin 3) (s : ℕ), 1 ≤ s → s ≤ m →
        s ∈ (ag2Config ω hω m hm).axiomShifts (ag2Alpha ω i) := fun i s h1 h2 ↦ by
      rw [ag2Config_axiomShifts_ag2Alpha]; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hcor_b1 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω 1)) = 3 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_b2 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω 2)) = 3 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_ag2Beta_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]
    have hcor_a1 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 1)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_one,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_a2 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 2)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_zero_two,
        bilinPair_ag2Alpha_self]; field_simp [hsq]
    have hcor_a0 : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 2 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    have hk_b1 : 2 * bilinPair (ag2Beta ω 1) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Beta ω 1) (ag2Beta ω 1) = 6 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Beta_self]; field_simp [hsq]; ring
    have hk_b2 : 2 * bilinPair (ag2Beta ω 2) ((2 : ℂ) • ag2Alpha ω 0) /
        bilinPair (ag2Beta ω 2) (ag2Beta ω 2) = 6 := by
      rw [bilinPair_smul_right, bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two,
        bilinPair_ag2Beta_self]; field_simp [hsq]; ring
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
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_inSingularitySet_mk hω hm (hβ_mem 1)
          (Or.inr ⟨-ag2Alpha ω 2, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inr rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_b1 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
          (hsh_β 1 3 (by omega) (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hβ_mem 1)
          (Or.inr ⟨-ag2Beta ω 0, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inr rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_b1 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
          (hsh_β 1 2 (by omega) (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hβ_mem 1)
          (Or.inr ⟨ag2Beta ω 2, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨2, Or.inl rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_b1 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
          (hsh_β 1 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b1]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hβ_mem 2)
          (Or.inr ⟨-ag2Alpha ω 1, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_b2 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
          (hsh_β 2 3 (by omega) (by omega)) (Or.inl (by rw [hcor_b2]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hβ_mem 2)
          (Or.inr ⟨ag2Beta ω 0, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_b2 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
          (hsh_β 2 2 (by omega) (by omega)) (Or.inl (by rw [hcor_b2]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hβ_mem 2)
          (Or.inr ⟨ag2Beta ω 1, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_b2 fun k ↦ by fin_cases k <;> (simp; ring)⟩)
          (hsh_β 2 1 le_rfl (by omega)) (Or.inl (by rw [hcor_b2]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hα_mem 1)
          (Or.inr ⟨ag2Alpha ω 2, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_a1 fun k ↦ by (fin_cases k <;> simp); ring⟩)
          (hsh_α 1 1 le_rfl hm) (Or.inl (by rw [hcor_a1]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hα_mem 2)
          (Or.inr ⟨ag2Alpha ω 1, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩)),
            partnerShift_eq_two_smul_of_coord hk_a2 fun k ↦ by (fin_cases k <;> simp); ring⟩)
          (hsh_α 2 1 le_rfl hm) (Or.inl (by rw [hcor_a2]; norm_num))
      · exact mem_inSingularitySet_mk hω hm (hα_mem 0)
          (Or.inl (by
            rw [partnerShift_def, orthoReflect_smul, orthoReflect_ag2Alpha_zero_self hω]
            ext k; fin_cases k <;> simp))
          (hsh_α 0 1 le_rfl hm) (Or.inl (by rw [hcor_a0]; norm_num))
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact mem_inSingularitySet_mk hω hm (hα_mem 0)
        (Or.inr ⟨-ag2Alpha ω 0, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inr rfl⟩)),
          partnerShift_eq_two_smul_of_coord hk_a0 fun k ↦ by (fin_cases k <;> simp); ring⟩)
        (hsh_α 0 2 (by omega) hm2) (Or.inl (by rw [hcor_a0]; norm_num))

private lemma satisfiesSingularityCondAt_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) ((2 : ℂ) • ag2Beta ω 0) := by
  have hb01 := ag2Beta_ne hω (i := 0) (j := 1) (by decide)
  have hb02 := ag2Beta_ne hω (i := 0) (j := 2) (by decide)
  have hb12 := ag2Beta_ne hω (i := 1) (j := 2) (by decide)
  have ha12 := ag2Alpha_ne hω (i := 1) (j := 2) (by decide)
  refine satisfiesSingularityCondAt_of_factorList (by norm_num : (3 : ℂ) ≠ 0)
    [ (ag2Beta ω 1, (0 : ℤ), (3 * (m : ℤ) + 2 : ℤ)),
      (ag2Beta ω 1, -2, -(3 * (m : ℤ) + 2)),
      (ag2Beta ω 1, 1, 3 * (m : ℤ)),
      (ag2Beta ω 2, 0, -(3 * (m : ℤ) + 2)),
      (ag2Beta ω 2, 2, 3 * (m : ℤ) + 2),
      (ag2Beta ω 2, -1, -(3 * (m : ℤ))),
      (ag2Alpha ω 1, 0, -(m : ℤ)),
      (ag2Alpha ω 2, 0, (m : ℤ)),
      (ag2Beta ω 0, 0, 3 * (m : ℤ) + 2),
      (ag2Beta ω 0, -1, 3 * (m : ℤ) - 1) ]
    (ag2FirstCoeff_two_smul_ag2Beta_zero_eq_listProd hω m)
    (fun x hx ↦ by
      rw [ag2Config_reducedPosRoots]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only
        first
        | exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨_, rfl⟩))
        | exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨_, rfl⟩)))
    (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · push Not; norm_num [hb01.symm, hb02.symm, hb12, hb12.symm, ha12,
          (ag2Alpha_ne_ag2Beta hω _ _).symm, ag2Alpha_ne_ag2Beta hω])
    (mem_singularitySet_two_smul_ag2Beta_zero hω m hm)
    (fun x hx y hy hxy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hxy ⊢
      all_goals
        first
        | omega
        | exact absurd hxy hb02.symm
        | exact absurd hxy (ag2Alpha_ne_ag2Beta hω _ _).symm)

private lemma satisfiesSingularityCondAt_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) ((2 : ℂ) • ag2Alpha ω 0) := by
  have hb12 := ag2Beta_ne hω (i := 1) (j := 2) (by decide)
  have ha01 := ag2Alpha_ne hω (i := 0) (j := 1) (by decide)
  have ha02 := ag2Alpha_ne hω (i := 0) (j := 2) (by decide)
  have ha12 := ag2Alpha_ne hω (i := 1) (j := 2) (by decide)
  by_cases hm1 : m = 1
  · subst hm1
    refine satisfiesSingularityCondAt_of_factorList one_ne_zero
      [ (ag2Beta ω 1, (0 : ℤ), (5 : ℤ)),
        (ag2Beta ω 1, -1, 3),
        (ag2Beta ω 1, -2, 1),
        (ag2Beta ω 2, 0, 5),
        (ag2Beta ω 2, -1, 3),
        (ag2Beta ω 2, -2, 1),
        (ag2Alpha ω 1, 0, 1),
        (ag2Alpha ω 2, 0, 1),
        (ag2Alpha ω 0, -1, 1) ]
      (ag2FirstCoeff_two_smul_ag2Alpha_one_eq_reducedListProd hω)
      (fun x hx ↦ by
        rw [ag2Config_reducedPosRoots]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only
          first
          | exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨_, rfl⟩))
          | exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨_, rfl⟩)))
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · push Not; norm_num [hb12, ha01.symm, ha02.symm, ha12,
            (ag2Alpha_ne_ag2Beta hω _ _).symm, ag2Alpha_ne_ag2Beta hω])
      (fun p ↦ by
        rw [mem_singularitySet_two_smul_ag2Alpha_zero hω 1 le_rfl]
        simp)
      (fun x hx y hy hxy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hxy ⊢
        all_goals omega)
  · have hm2 : 2 ≤ m := by omega
    refine satisfiesSingularityCondAt_of_factorList one_ne_zero
      [ (ag2Beta ω 1, (0 : ℤ), (3 * (m : ℤ) + 2 : ℤ)),
        (ag2Beta ω 1, -1, 3 * (m : ℤ)),
        (ag2Beta ω 1, -2, 3 * (m : ℤ) - 2),
        (ag2Beta ω 2, 0, 3 * (m : ℤ) + 2),
        (ag2Beta ω 2, -1, 3 * (m : ℤ)),
        (ag2Beta ω 2, -2, 3 * (m : ℤ) - 2),
        (ag2Alpha ω 1, 0, (m : ℤ)),
        (ag2Alpha ω 2, 0, (m : ℤ)),
        (ag2Alpha ω 0, 0, (m : ℤ)),
        (ag2Alpha ω 0, -1, (m : ℤ) - 1) ]
      (by rw [ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_listProd hω m, map_one, one_mul])
      (fun x hx ↦ by
        rw [ag2Config_reducedPosRoots]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only
          first
          | exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨_, rfl⟩))
          | exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨_, rfl⟩)))
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · push Not; norm_num [hb12, ha01.symm, ha02.symm, ha12,
            (ag2Alpha_ne_ag2Beta hω _ _).symm, ag2Alpha_ne_ag2Beta hω])
      (fun p ↦ by
        rw [mem_singularitySet_two_smul_ag2Alpha_zero hω m hm]
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          Int.cast_zero, hm2, true_and]; tauto)
      (fun x hx y hy hxy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hxy ⊢
        all_goals omega)

/-- Condition $(D_2)$ (`SatisfiesSingularityCond`) for `ag2FirstCoeff ω m` (`ω ≠ 0`, `1 ≤ m`). -/
theorem satisfiesSingularityCond_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    SatisfiesSingularityCond (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) := by
  have hall : ∀ τ ∈ twoG2Shifts ω,
      SatisfiesSingularityCondAt (ag2Config ω hω m hm) (twoG2Shifts ω)
        (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) τ := by
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
    rcases mem_g2Roots.mp hu with huL | huS
    · obtain ⟨w, hw, rfl⟩ := exists_weylGroup_ag2Alpha_zero hω m hm huL
      rw [← map_smul w]
      exact satisfiesSingularityCondAt_weylGroup (isWeylInvariantConfig_ag2Config hω m hm)
        (isWeylInvariantShifts_twoG2Shifts hω m hm)
        (isWeylInvariantAxiomatics_ag2Config hω m hm).2
        (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hw
        (mem_twoG2Shifts.mpr ⟨ag2Alpha ω 0,
          mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩)), rfl⟩)
        (satisfiesSingularityCondAt_two_smul_ag2Alpha_zero hω m hm)
    · obtain ⟨w, hw, rfl⟩ := exists_weylGroup_ag2Beta_zero hω m hm huS
      rw [← map_smul w]
      exact satisfiesSingularityCondAt_weylGroup (isWeylInvariantConfig_ag2Config hω m hm)
        (isWeylInvariantShifts_twoG2Shifts hω m hm)
        (isWeylInvariantAxiomatics_ag2Config hω m hm).2
        (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hw
        (mem_twoG2Shifts.mpr ⟨ag2Beta ω 0,
          mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩)), rfl⟩)
        (satisfiesSingularityCondAt_two_smul_ag2Beta_zero hω m hm)
  exact ⟨fun τ hτ ↦ (hall τ hτ).1, fun τ hτ ↦ (hall τ hτ).2⟩

/-- `ag2FirstDualOp ω m` satisfies `HasLinearFactorDenominators` for `ω ≠ 0` and `1 ≤ m`. -/
theorem hasLinearFactorDenominators_ag2FirstDualOp {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasLinearFactorDenominators (ag2FirstDualOp ω m) := by
  rw [ag2FirstDualOp_def]
  exact hasLinearFactorDenominators_diffOp (isWeylInvariantShifts_twoG2Shifts hω m hm).1
    (satisfiesSingularityCond_ag2FirstCoeff hω m hm)

end SingularityCond

end Papers.arxiv_2204_03677
