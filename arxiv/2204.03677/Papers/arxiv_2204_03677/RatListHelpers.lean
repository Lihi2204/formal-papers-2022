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
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# General Singularity-Set, Rational Factor-List, Residue, and Sum-Identity Helpers

Provides reusable $n$-dimensional helper theorems for `SatisfiesSingularityCondAtN`,
normalized factor lists `ratListProd`, residue cancellation, hyperplane restriction
identities, and degree-zero sum uniqueness (`sum_coeff_eq_const_of_deg`).

## Main declarations

* `satisfiesResidueCondAt_iff`, `satisfiesOffAxiomaticsAt_iff`,
  `satisfiesOffAxiomatics_iff`, `inSingularitySet_iff`, `SatisfiesSingularityCondAtN`,
  `satisfiesSingularityCondAtN_weylGroup`, `satisfiesSingularityCondAtN_of_ratFactorList`.
* `ratListProd`, `ratListProd_def`, `ratMapLinearEquiv_ratListProd`,
  `hyperplaneResidue_add_of_ratLists_n`, `restrHyperplane_eq_of_ratLists_n`,
  `restrHyperplane_eq_zero_of_ratList_n`, `sum_coeff_eq_const_of_deg`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. General Singularity-Set, Factor-List, Residue, and Sum-Identity Helpers -/

section GeneralHelpers

/-- Definitional characterization of `SatisfiesResidueCondAt` across module boundaries. -/
theorem satisfiesResidueCondAt_iff {n : ℕ} (cfg : RootConfig n) (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n) (α : Fin n → ℂ) (c : ℂ) :
    SatisfiesResidueCondAt cfg S A a α c ↔
      ∀ τ ∈ S, (α, c) ∈ singularitySet cfg S A τ → partnerShift α τ c ≠ 0 →
        hyperplaneResidue α (c * bilinPair α α) (a τ + a (partnerShift α τ c)) = 0 := by rfl

/-- Definitional characterization of `SatisfiesOffAxiomaticsAt` across module boundaries. -/
theorem satisfiesOffAxiomaticsAt_iff {n : ℕ} (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n) (α τ : Fin n → ℂ) :
    SatisfiesOffAxiomaticsAt S A a α τ ↔
      ∀ t ∈ A α, ¬ MemSignedShifts (A α) ((t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • α))) →
        (t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • α)) ≠ 0 →
        (IsRegularAtHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) ∧
          restrHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) = 0) ∨
        (partnerShift α τ (t : ℂ) ∈ S ∧
          IsRegularAtHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) ∧
          IsRegularAtHyperplane α 0
            (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α τ (t : ℂ)))) ∧
          restrHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α τ (t : ℂ)))) =
            restrHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ))) := by rfl

/-- Definitional characterization of `SatisfiesOffAxiomatics` across module boundaries. -/
theorem satisfiesOffAxiomatics_iff {n : ℕ} (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n) (α : Fin n → ℂ) :
    SatisfiesOffAxiomatics S A a α ↔ ∀ τ ∈ S, SatisfiesOffAxiomaticsAt S A a α τ := by rfl

/-- Definitional characterization of `InSingularitySet`. -/
theorem inSingularitySet_iff {n : ℕ} (cfg : RootConfig n) (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (τ α : Fin n → ℂ) (c : ℂ) :
    InSingularitySet cfg S A τ α c ↔ α ∈ cfg.reducedPosRoots ∧
      (partnerShift α τ c = 0 ∨ partnerShift α τ c ∈ S) ∧
      MemSignedShifts (A α) (c + bilinPair τ (coroot ((2 : ℂ) • α))) := by rfl

/-- Local $(D_2)$ singularity-set condition at a fixed shift `τ` in dimension `n`. -/
def SatisfiesSingularityCondAtN {n : ℕ} (cfg : RootConfig n) (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n) (τ : Fin n → ℂ) : Prop :=
  (∀ α ∈ cfg.reducedPosRoots, ∀ c : ℂ,
    HasSimplePoleAtHyperplane α (c * bilinPair α α) (a τ) ↔
      (α, c) ∈ singularitySet cfg S A τ) ∧
  (∃ P : MvPolynomial (Fin n) ℂ,
    a τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P)

theorem satisfiesSingularityCondAtN_iff {n : ℕ} (cfg : RootConfig n) (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n) (τ : Fin n → ℂ) :
    SatisfiesSingularityCondAtN cfg S A a τ ↔
      (∀ α ∈ cfg.reducedPosRoots, ∀ c : ℂ,
        HasSimplePoleAtHyperplane α (c * bilinPair α α) (a τ) ↔
          (α, c) ∈ singularitySet cfg S A τ) ∧
      (∃ P : MvPolynomial (Fin n) ℂ,
        a τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
          (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) := by rfl

private lemma hasSimplePoleAtHyperplane_neg_hyperplane_n {n : ℕ} (α : Fin n → ℂ) (a : ℂ)
    (f : RatFuncn n) :
    HasSimplePoleAtHyperplane (-α) (-a) f ↔ HasSimplePoleAtHyperplane α a f := by
  rw [hasSimplePoleAtHyperplane_iff, hasSimplePoleAtHyperplane_iff,
    isRegularAtHyperplane_neg_hyperplane, hasAtMostSimplePole_iff, hasAtMostSimplePole_iff,
    affineLinearForm_neg, map_neg, neg_mul, isRegularAtHyperplane_neg_hyperplane]
  exact and_congr_right' ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

private lemma not_dvd_prod_affine_list {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (a₀ : ℂ) (L : List ((Fin n → ℂ) × ℂ))
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots) (hne : ∀ x ∈ L, x ≠ (α, a₀)) :
    ¬ (affineLinearForm α a₀ ∣ (L.map fun x ↦ affineLinearForm x.1 x.2).prod) := by
  have hp := prime_affineLinearForm
    (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)) a₀
  induction L with
  | nil => exact hp.not_dvd_one
  | cons q tl ih =>
    rw [List.map_cons, List.prod_cons]
    refine hp.not_dvd_mul (fun hd ↦ ?_)
      (ih (fun p hp' ↦ hred p (List.mem_cons_of_mem q hp'))
        (fun p hp' ↦ hne p (List.mem_cons_of_mem q hp')))
    have hq_red := hred q List.mem_cons_self
    have hq0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hq_red)
    exact not_associated_affineLinearForm_of_mem_reducedPosRoots
      (q₁ := (α, a₀)) (q₂ := q) hα hq_red (hne q List.mem_cons_self).symm
      (hp.irreducible.associated_of_dvd (prime_affineLinearForm hq0 _).irreducible hd)

private lemma not_dvd_prod_affine_finset {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (a₀ : ℂ)
    {ι : Type*} {T : Finset ι} {f : ι → (Fin n → ℂ) × ℂ}
    (hT : ∀ q ∈ T, (f q).1 ∈ cfg.reducedPosRoots) (hnot : ∀ q ∈ T, f q ≠ (α, a₀)) :
    ¬ (affineLinearForm α a₀ ∣ ∏ q ∈ T, affineLinearForm (f q).1 (f q).2) := by
  classical
  simpa [Finset.prod_map_toList, Function.comp_def] using
    not_dvd_prod_affine_list hα a₀ (T.toList.map f)
      (fun p hp ↦ (List.mem_map.mp hp).elim fun q hq ↦ hq.2 ▸ hT q (Finset.mem_toList.mp hq.1))
      (fun p hp heq ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hnot q (Finset.mem_toList.mp hq) heq)

/-- Weyl-group equivariance of `SatisfiesSingularityCondAtN` in dimension `n`. -/
theorem satisfiesSingularityCondAtN_weylGroup {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hW : IsWeylInvariantConfig cfg) (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₃ : SatisfiesSymmetryCond cfg S a) {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : w ∈ weylGroup cfg) {τ : Fin n → ℂ} (hτ : τ ∈ S)
    (hτCond : SatisfiesSingularityCondAtN cfg S A a τ) :
    SatisfiesSingularityCondAtN cfg S A a (w τ) := by
  classical
  have hbil := bilinPair_weylGroup hw
  have hkey : ∀ (u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) {β : Fin n → ℂ},
      β ∈ cfg.reducedPosRoots → absRoot cfg (u⁻¹ (absRoot cfg (u β))) = β ∧
        rootSign cfg (u⁻¹ (absRoot cfg (u β))) * rootSign cfg (u β) = 1 := fun u β hβ ↦ by
    have hβp := cfg.reducedPosRoots_subset_posRoots hβ
    by_cases hp : u β ∈ cfg.posRoots <;>
      simp [absRoot_of_mem_posRoots, rootSign_of_mem_posRoots, absRoot_of_notMem_posRoots,
        rootSign_of_notMem_posRoots, hp, hβp, cfg.notMem_posRoots_neg hβp]
  refine ⟨fun β hβ c' ↦ ?_, ?_⟩
  · let α := absRoot cfg (w⁻¹ β); let sgn := rootSign cfg (w⁻¹ β); let c := sgn * c'
    have hα_red : α ∈ cfg.reducedPosRoots := absRoot_mem_reducedPosRoots hW
      ((weylGroup_mem_reducedRoots_iff hW (inv_mem hw)).mpr
        (cfg.mem_reducedRoots.mpr ⟨cfg.posRoots_subset_roots
          (cfg.reducedPosRoots_subset_posRoots hβ), (cfg.mem_reducedPosRoots.mp hβ).2⟩))
    obtain ⟨habs_eq, hsgn_eq⟩ := hkey w⁻¹ hβ; rw [inv_inv] at habs_eq hsgn_eq
    have hc_eq : rootSign cfg (w α) * c = c' := by
      dsimp only [c, sgn, α]; rw [← mul_assoc, hsgn_eq, one_mul]
    rw [← habs_eq, ← hc_eq, ← mem_singularitySet_weylGroup_iff hW hS hA hw hα_red τ c,
      ← hτCond.1 α hα_red c, habs_eq, hc_eq, ← hD₃ w hw τ hτ]
    have hwα_vec : w α = sgn • β := by
      have h2 := congrArg (⇑w) (congrArg (sgn • ·) (rootSign_smul_absRoot cfg (w⁻¹ β)))
      rwa [smul_smul, rootSign_mul_self, one_smul, map_smul,
        show w (w⁻¹ β) = β from w.apply_symm_apply β] at h2
    have hnorm : bilinPair α α = bilinPair β β := by
      dsimp only [α]; rw [bilinPair_absRoot_self, bilinPair_weylGroup (inv_mem hw)]
    have hpole := hasSimplePoleAtHyperplane_ratMapLinearEquiv_iff hbil α (c * bilinPair α α) (a τ)
    by_cases hp : w⁻¹ β ∈ cfg.posRoots
    · have hs1 : sgn = 1 := rootSign_of_mem_posRoots hp
      exact (show HasSimplePoleAtHyperplane β (c' * bilinPair β β) _ ↔ _ by
        rw [hwα_vec, hs1, one_smul, show c = c' by simp [c, hs1], hnorm]).trans hpole
    · have hs1 : sgn = -1 := rootSign_of_notMem_posRoots hp
      exact (show HasSimplePoleAtHyperplane β (c' * bilinPair β β) _ ↔ _ by
        rw [hwα_vec, hs1, neg_one_smul, show c = -c' by simp [c, hs1], neg_mul, hnorm,
          hasSimplePoleAtHyperplane_neg_hyperplane_n]).trans hpole
  · obtain ⟨P₀, hP₀⟩ := hτCond.2
    have hbij :
        (∏ q ∈ singularitySet cfg S A (w τ), affineLinearForm q.1 (q.2 * bilinPair q.1 q.1)) =
        ∏ p ∈ singularitySet cfg S A τ, MvPolynomial.C (rootSign cfg (w p.1)) *
          polyMapLinearEquiv w (affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) :=
      (Finset.prod_nbij' (fun p ↦ (absRoot cfg (w p.1), rootSign cfg (w p.1) * p.2))
        (fun q ↦ (absRoot cfg (w⁻¹ q.1), rootSign cfg (w⁻¹ q.1) * q.2))
        (fun p hp ↦ (mem_singularitySet_weylGroup_iff hW hS hA hw
          (mem_singularitySet.mp hp).1 τ p.2).mp hp)
        (fun q hq ↦ by simpa using (mem_singularitySet_weylGroup_iff hW hS hA (inv_mem hw)
          (mem_singularitySet.mp hq).1 (w τ) q.2).mp hq)
        (fun p hp ↦ by obtain ⟨h1, h2⟩ := hkey w (mem_singularitySet.mp hp).1
                       exact Prod.ext h1 (by dsimp only; rw [← mul_assoc, h2, one_mul]))
        (fun q hq ↦ by obtain ⟨h1, h2⟩ := hkey w⁻¹ (mem_singularitySet.mp hq).1
                       rw [inv_inv] at h1 h2
                       exact Prod.ext h1 (by dsimp only; rw [← mul_assoc, h2, one_mul]))
        (fun p _ ↦ by
          rw [polyMapLinearEquiv_affineLinearForm hbil]; dsimp only
          rw [bilinPair_absRoot_self, hbil p.1 p.1]
          by_cases hp_pos : w p.1 ∈ cfg.posRoots
          · rw [absRoot_of_mem_posRoots hp_pos, rootSign_of_mem_posRoots hp_pos]; simp
          · rw [absRoot_of_notMem_posRoots hp_pos, rootSign_of_notMem_posRoots hp_pos,
              map_neg, map_one, neg_one_mul]
            exact MvPolynomial.funext fun z ↦ by simp; ring)).symm
    let SgnProd : MvPolynomial (Fin n) ℂ :=
      ∏ p ∈ singularitySet cfg S A τ, MvPolynomial.C (rootSign cfg (w p.1))
    refine ⟨SgnProd * polyMapLinearEquiv w P₀, ?_⟩
    have himg := congrArg (ratMapLinearEquiv w) hP₀
    rw [map_mul, hD₃ w hw τ hτ, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap,
      map_prod] at himg
    rw [hbij, Finset.prod_mul_distrib, map_mul, map_mul]
    linear_combination (norm := ring)
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) SgnProd) * himg

/-- Product of normalized rational linear factors
`(L.map fun (γ, a, b) ↦ ratLinFactor γ ((b - a) * γ^2) (a * γ^2)).prod` in `RatFuncn n`. -/
noncomputable def ratListProd {n : ℕ} (L : List ((Fin n → ℂ) × ℚ × ℚ)) : RatFuncn n :=
  (L.map fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1)
    ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod

theorem ratListProd_def {n : ℕ} (L : List ((Fin n → ℂ) × ℚ × ℚ)) :
    ratListProd L = (L.map fun x ↦ ratLinFactor x.1
      (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1) ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod :=
  by rfl

private lemma ratListProd_mul_const_clear_n {n : ℕ} {cfg : RootConfig n} {κ : ℂ}
    {f : RatFuncn n} (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (hf : f = algebraMap ℂ (RatFuncn n) κ * ratListProd L)
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots) :
    f * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (L.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C κ *
        (L.map fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1)).prod) := by
  have hcl : ∀ M : List ((Fin n → ℂ) × ℚ × ℚ), (∀ x ∈ M, x.1 ∈ cfg.reducedPosRoots) →
      ratListProd M * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (M.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (M.map fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1)).prod := by
    intro M hM; induction M with
    | nil => simp [ratListProd]
    | cons x tl ih =>
      have hx0 := cfg.ne_zero_of_mem_posRoots
        (cfg.reducedPosRoots_subset_posRoots (hM x List.mem_cons_self))
      have hden : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
          (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hx0 _)
      have hadd : (x.2.1 : ℂ) * bilinPair x.1 x.1 +
          ((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair x.1 x.1 =
          (x.2.2 : ℂ) * bilinPair x.1 x.1 := by push_cast; ring
      simp only [ratListProd, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ratLinFactor_eq_div hx0, hadd, mul_mul_mul_comm, div_mul_cancel₀ _ hden,
        ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)]
  rw [hf, mul_assoc, hcl L hred]
  simp [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
    MvPolynomial.algebraMap_eq]

private lemma not_dvd_ratList_affine_n {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (c : ℚ) (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (sel : (Fin n → ℂ) × ℚ × ℚ → ℚ)
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots) (hne : ∀ x ∈ L, x.1 = α → sel x ≠ c) :
    ¬ (affineLinearForm α ((c : ℂ) * bilinPair α α) ∣
      (L.map fun x ↦ affineLinearForm x.1 ((sel x : ℂ) * bilinPair x.1 x.1)).prod) := by
  have hα_ni :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  simpa [List.map_map, Function.comp_def] using
    not_dvd_prod_affine_list hα ((c : ℂ) * bilinPair α α)
      (L.map fun x ↦ (x.1, (sel x : ℂ) * bilinPair x.1 x.1))
      (fun y hy ↦ (List.mem_map.mp hy).elim fun x hx ↦ hx.2 ▸ hred x hx.1)
      fun y hy heq ↦ by
        obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp hy
        have h1 : x.1 = α := (Prod.mk.inj heq).1
        exact hne x hxL h1 (Rat.cast_injective (mul_right_cancel₀ hα_ni
          (by simpa [h1] using (Prod.mk.inj heq).2)))

/-- Factor-list characterization of `SatisfiesSingularityCondAtN` in dimension `n`. -/
theorem satisfiesSingularityCondAtN_of_ratFactorList {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    {τ : Fin n → ℂ} {κ : ℂ} (hκ : κ ≠ 0) (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (ha : a τ = algebraMap ℂ (RatFuncn n) κ * ratListProd L)
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots)
    (hnodup : (L.map (fun x ↦ (x.1, (x.2.1 : ℂ)))).Nodup)
    (hset : ∀ p : (Fin n → ℂ) × ℂ,
      p ∈ singularitySet cfg S A τ ↔ p ∈ L.map (fun x ↦ (x.1, (x.2.1 : ℂ))))
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 ≠ y.2.2) :
    SatisfiesSingularityCondAtN cfg S A a τ := by
  classical
  have hT_eq : singularitySet cfg S A τ = (L.map fun x ↦ (x.1, (x.2.1 : ℂ))).toFinset := by
    ext p; rw [hset p, List.mem_toFinset]
  let P_poly : MvPolynomial (Fin n) ℂ := MvPolynomial.C κ *
    (L.map (fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1))).prod
  have hprod_den :
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
        (L.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod := by
    rw [hT_eq, List.prod_toFinset _ hnodup, List.map_map]; rfl
  have hclear : a τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (∏ p ∈ singularitySet cfg S A τ, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P_poly := by
    rw [hprod_den]; exact ratListProd_mul_const_clear_n L ha hred
  have hndvd : ∀ p ∈ singularitySet cfg S A τ,
      ¬ (affineLinearForm p.1 (p.2 * bilinPair p.1 p.1) ∣ P_poly) := fun p hp hdvd ↦ by
    obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp ((hset p).mp hp)
    have hx_red := hred x hxL
    have hprime := prime_affineLinearForm
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hx_red))
      ((x.2.1 : ℂ) * bilinPair x.1 x.1)
    have hnot_C : ¬ (affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1) ∣ MvPolynomial.C κ) :=
      fun hc ↦ hprime.not_isUnit (isUnit_of_dvd_unit hc (IsUnit.map MvPolynomial.C (Ne.isUnit hκ)))
    exact not_dvd_ratList_affine_n hx_red x.2.1 L (fun y ↦ y.2.2) hred
      (fun y hy h1 ↦ (hdisj x hxL y hy h1.symm).symm) ((hprime.dvd_or_dvd hdvd).resolve_left hnot_C)
  let T := singularitySet cfg S A τ
  have hT_red : ∀ p ∈ T, p.1 ∈ cfg.reducedPosRoots := fun p hp ↦ (mem_singularitySet.mp hp).1
  let Q_τ := ∏ p ∈ T, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)
  have hQ_ne : Q_τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ affineLinearForm_ne_zero
    (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots (hT_red p hp))) _
  have ha_eq : a τ = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P_poly /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q_τ :=
    (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)).mpr hclear
  refine ⟨fun α hα c ↦ ?_, ⟨P_poly, hclear⟩⟩
  have hndvd_U : ∀ (U : Finset ((Fin n → ℂ) × ℂ)), (∀ p ∈ U, p.1 ∈ cfg.reducedPosRoots) →
      (α, c) ∉ U → ¬ (affineLinearForm α (c * bilinPair α α) ∣
        ∏ p ∈ U, affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) := fun U hU hnot ↦
    not_dvd_prod_affine_finset hα (c * bilinPair α α) (T := U)
      (f := fun p ↦ (p.1, p.2 * bilinPair p.1 p.1)) hU fun p hp heq ↦ hnot <| by
        rcases p with ⟨p1, p2⟩; have h1 : p1 = α := (Prod.mk.inj heq).1
        have hni := cfg.nonisotropic α
          (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
        have h2 : p2 = c := mul_right_cancel₀ hni (by simpa [h1] using (Prod.mk.inj heq).2)
        rwa [h1, h2] at hp
  by_cases hmem : (α, c) ∈ T
  · have hsplit : Q_τ = affineLinearForm α (c * bilinPair α α) *
        ∏ p ∈ T.erase (α, c), affineLinearForm p.1 (p.2 * bilinPair p.1 p.1) :=
      (Finset.mul_prod_erase T (fun p ↦ affineLinearForm p.1 (p.2 * bilinPair p.1 p.1)) hmem).symm
    rw [ha_eq, hsplit, hasSimplePoleAtHyperplane_div_mul_iff
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)) _
      (hndvd_U (T.erase (α, c)) (fun p hp ↦ hT_red p (Finset.mem_of_mem_erase hp))
        (Finset.notMem_erase (α, c) T))]
    exact ⟨fun _ ↦ hmem, fun _ ↦ hndvd (α, c) hmem⟩
  · have hreg : IsRegularAtHyperplane α (c * bilinPair α α) (a τ) := by
      rw [ha_eq]; exact isRegularAtHyperplane_of_div P_poly (hndvd_U T hT_red hmem)
    exact ⟨fun hs ↦ (((hasSimplePoleAtHyperplane_iff _ _ _).mp hs).1 hreg).elim,
      fun hm ↦ (hmem hm).elim⟩

/-- Negating the normal vector of `ratLinFactor` flips the signs of numerator and pole. -/
theorem ratLinFactor_neg_root_n {n : ℕ} (γ : Fin n → ℂ) (num pole : ℂ) :
    ratLinFactor (-γ) num pole = ratLinFactor γ (-num) (-pole) := by
  simpa using ratLinFactor_smul (c := -1) (by norm_num) γ (-num) (-pole)

/-- A factor `ratLinFactor α num pole` vanishes on `⟨α, z⟩ = pole + num` when `pole ≠ a₀`. -/
theorem restrHyperplane_ratLinFactor_eq_zero_n {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) {a₀ num pole : ℂ} (hpole : pole ≠ a₀) (hsum : pole + num = a₀) :
    restrHyperplane α a₀ (ratLinFactor α num pole) = 0 := by
  have hα0 := ne_zero_of_bilinPair_self_ne_zero hα
  rw [ratLinFactor_eq_div hα0, restrHyperplane_div_eq_zero_iff hα a₀ (fun hdvd ↦ by
    obtain ⟨c, _, hvec, hscal⟩ := (associated_affineLinearForm_iff hα0 hα0).mp
      ((prime_affineLinearForm hα0 a₀).irreducible.associated_of_dvd
        (prime_affineLinearForm hα0 pole).irreducible hdvd)
    have hc1 : c = 1 := by_contra fun hc1 ↦ hα0 <| (smul_eq_zero.mp (show (1 - c) • α = 0 by
      rw [sub_smul, one_smul, ← hvec, sub_self])).resolve_left (sub_ne_zero.mpr (Ne.symm hc1))
    subst hc1; rw [one_mul] at hscal; exact hpole hscal), hsum]

/-- A factor `ratLinFactor (-α) num pole` vanishes on `⟨α, z⟩ = -pole - num`
when `-pole ≠ a₀`. -/
theorem restrHyperplane_ratLinFactor_neg_eq_zero_n {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) {a₀ num pole : ℂ} (hpole : -pole ≠ a₀) (hsum : -pole - num = a₀) :
    restrHyperplane α a₀ (ratLinFactor (-α) num pole) = 0 := by
  rw [ratLinFactor_neg_root_n]
  exact restrHyperplane_ratLinFactor_eq_zero_n hα hpole (by linear_combination hsum)

/-- Two regular rational fractions agreeing pointwise along `⟨α, z⟩ = a₀` have equal restrictions
to `⟨α, z⟩ = a₀`. -/
theorem restrHyperplane_eq_of_eval_sub_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) (a₀ : ℂ) {f g : RatFuncn n} {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin n) ℂ}
    (hf : f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₁ /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁)
    (hg : g = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₂ /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₂)
    (hQ₁ : ¬ affineLinearForm α a₀ ∣ Q₁) (hQ₂ : ¬ affineLinearForm α a₀ ∣ Q₂)
    (heval : ∀ z : Fin n → ℂ, bilinPair α z = a₀ →
      MvPolynomial.eval z P₁ * MvPolynomial.eval z Q₂ =
        MvPolynomial.eval z P₂ * MvPolynomial.eval z Q₁) :
    restrHyperplane α a₀ f = restrHyperplane α a₀ g := by
  have hα0 := ne_zero_of_bilinPair_self_ne_zero hα
  have hQ₁0 : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hQ₁ (h0 ▸ dvd_zero _)
  have hQ₂0 : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hQ₂ (h0 ▸ dvd_zero _)
  have hsub_eq : f - g = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P₁ * Q₂ - P₂ * Q₁) /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (Q₁ * Q₂) := by
    rw [hf, hg, div_sub_div _ _ hQ₁0 hQ₂0, map_sub, map_mul, map_mul, map_mul]; ring
  apply sub_eq_zero.mp
  rw [← restrHyperplane_sub hα a₀ (hf ▸ isRegularAtHyperplane_of_div P₁ hQ₁)
      (hg ▸ isRegularAtHyperplane_of_div P₂ hQ₂), hsub_eq,
    restrHyperplane_div_eq_zero_iff hα a₀ ((prime_affineLinearForm hα0 a₀).not_dvd_mul hQ₁ hQ₂),
    affineLinearForm_dvd_iff_forall_eval_eq_zero hα0 a₀]
  intro z hz; simp only [map_sub, map_mul, heval z hz, sub_self]

/-- Asymptotic degree bound `ratFuncDeg (ratLinFactor γ num pole - 1) ≤ -1` for `γ ≠ 0`. -/
theorem ratFuncDeg_ratLinFactor_sub_one_le {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0)
    (num pole : ℂ) :
    ratFuncDeg (ratLinFactor γ num pole - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  rw [ratLinFactor_def, sub_sub_cancel_left, ratFuncDeg_neg]
  by_cases hn : num = 0
  · simp [hn]
  · rw [ratFuncDeg_div (by simpa using hn) (affineLinearForm_ne_zero hγ pole),
      MvPolynomial.totalDegree_C, totalDegree_affineLinearForm hγ]; norm_num

/-- Asymptotic degree bound `ratFuncDeg (f * g - 1) ≤ -1` from `f - 1` and `g - 1`. -/
theorem ratFuncDeg_mul_sub_one_le {n : ℕ} {f g : RatFuncn n}
    (hf : ratFuncDeg (f - 1) ≤ ((-1 : ℤ) : WithBot ℤ))
    (hg : ratFuncDeg (g - 1) ≤ ((-1 : ℤ) : WithBot ℤ)) :
    ratFuncDeg (f * g - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  rw [show f * g - 1 = (f - 1) * (g - 1) + (f - 1) + (g - 1) by ring]
  have hm : ratFuncDeg ((f - 1) * (g - 1)) ≤ ((-1 : ℤ) : WithBot ℤ) := by
    rw [ratFuncDeg_mul]; exact (add_le_add hf hg).trans (by decide)
  exact (ratFuncDeg_add_le _ _).trans (max_le ((ratFuncDeg_add_le _ _).trans (max_le hm hf)) hg)

/-- Asymptotic degree bound `ratFuncDeg ((∏ i ∈ s, F i) - 1) ≤ -1` when each `F i - 1` has
degree `≤ -1`. -/
theorem ratFuncDeg_finset_prod_sub_one_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → RatFuncn n) (h : ∀ i ∈ s, ratFuncDeg (F i - 1) ≤ ((-1 : ℤ) : WithBot ℤ)) :
    ratFuncDeg ((∏ i ∈ s, F i) - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ratFuncDeg_mul_sub_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasAtMostSimplePole_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RatFuncn n) {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    (hf : ∀ i ∈ s, HasAtMostSimplePole α a (f i)) :
    HasAtMostSimplePole α a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isRegularAtHyperplane_zero hα a).hasAtMostSimplePole hα
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add hα
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hyperplaneResidue_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RatFuncn n) {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    (hf : ∀ i ∈ s, HasAtMostSimplePole α a (f i)) :
    hyperplaneResidue α a (∑ i ∈ s, f i) = ∑ i ∈ s, hyperplaneResidue α a (f i) := by
  classical
  have hα0 := ne_zero_of_bilinPair_self_ne_zero hα
  induction s using Finset.induction_on with
  | empty => simp [hyperplaneResidue_def]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      hyperplaneResidue_add hα a (hf x (Finset.mem_insert_self x s))
        (hasAtMostSimplePole_finset_sum s f hα0 a fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Sum of shift coefficients equals a constant `κ` from $(D_2)$, residue cancellation,
non-zero partner shifts, and asymptotic degree bound `≤ -1`. -/
theorem sum_coeff_eq_const_of_deg {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a)
    (hRes : ∀ α ∈ cfg.reducedPosRoots, ∀ c : ℂ, ∀ τ ∈ S,
      (α, c) ∈ singularitySet cfg S A τ → partnerShift α τ c ≠ 0 →
      hyperplaneResidue α (c * bilinPair α α) (a τ + a (partnerShift α τ c)) = 0)
    (hno0 : ∀ α ∈ cfg.reducedPosRoots, ∀ τ ∈ S, ∀ c : ℂ,
      (α, c) ∈ singularitySet cfg S A τ → partnerShift α τ c ≠ 0)
    (κ : ℂ)
    (hdeg : ratFuncDeg ((∑ τ ∈ S, a τ) - algebraMap ℂ (RatFuncn n) κ) ≤
      ((-1 : ℤ) : WithBot ℤ)) :
    ∑ τ ∈ S, a τ = algebraMap ℂ (RatFuncn n) κ := by
  classical
  let H := allSingHyperplanes cfg S A
  let Q := ∏ q ∈ H, affineLinearForm q.1 q.2
  have hH_red : ∀ q ∈ H, q.1 ∈ cfg.reducedPosRoots := fun _ hq ↦
    mem_allSingHyperplanes_reducedPosRoots hq
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ affineLinearForm_ne_zero
    (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots (hH_red q hq))) q.2
  choose P_τ hP_τ using fun τ (hτ : τ ∈ S) ↦ clear_a_of_singularityCond hD₂ hτ
  let F := (∑ τ ∈ S, a τ) - algebraMap ℂ (RatFuncn n) κ
  let P' := (∑ τ ∈ S.attach, P_τ τ.1 τ.2) - MvPolynomial.C κ * Q
  have hclear_F : F * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P' := by
    dsimp only [F, P']
    rw [sub_mul, Finset.sum_mul, map_sub, map_sum, map_mul, ← Finset.sum_attach S,
      Finset.sum_congr rfl fun τ _ ↦ hP_τ τ.1 τ.2,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
      MvPolynomial.algebraMap_eq]
  have hF_eq : F = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P' /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q :=
    (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)).mpr hclear_F
  have hdvd_P' : ∀ q ∈ H, affineLinearForm q.1 q.2 ∣ P' := fun q hq ↦ by
    obtain ⟨_, _, ⟨α, c⟩, hr, hreq⟩ := mem_allSingHyperplanes.mp hq
    have hα := (mem_singularitySet.mp hr).1
    have hα_ni :=
      cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
    have hα0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
    have hsum_res0 : hyperplaneResidue α (c * bilinPair α α) (∑ τ ∈ S, a τ) = 0 := by
      rw [hyperplaneResidue_finset_sum S a hα_ni _ fun τ hτ ↦
        hasAtMostSimplePole_of_singularityCond hD₂ hτ hα c]
      let T := S.filter fun τ ↦ (α, c) ∈ singularitySet cfg S A τ
      rw [(Finset.sum_subset (Finset.filter_subset _ S) fun τ hτ hnot ↦
        (isRegularAtHyperplane_iff_hyperplaneResidue_eq_zero hα_ni _
          (hasAtMostSimplePole_of_singularityCond hD₂ hτ hα c)).mp
          ((isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hτ hα c).mpr
            fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hτ, hm⟩))).symm]
      have hinv : ∀ τ ∈ T, partnerShift α τ c ∈ T := fun τ hτ ↦ by
        obtain ⟨hτS, hm⟩ := Finset.mem_filter.mp hτ
        have hlamS := ((mem_singularitySet.mp hm).2.1).resolve_left (hno0 α hα τ hτS c hm)
        exact Finset.mem_filter.mpr ⟨hlamS, (mem_singularitySet_partnerShift_iff hτS hlamS).mpr hm⟩
      have hbij : ∑ τ ∈ T, hyperplaneResidue α (c * bilinPair α α) (a τ) =
          ∑ τ ∈ T, hyperplaneResidue α (c * bilinPair α α) (a (partnerShift α τ c)) :=
        Finset.sum_nbij' (fun τ ↦ partnerShift α τ c) (fun τ ↦ partnerShift α τ c) hinv hinv
          (fun τ _ ↦ partnerShift_partnerShift hα_ni τ c)
          (fun τ _ ↦ partnerShift_partnerShift hα_ni τ c)
          (fun τ _ ↦ by rw [partnerShift_partnerShift hα_ni])
      have h2ne : (2 : RatFuncn n) ≠ 0 := fun h ↦ two_ne_zero' ℂ
        (RingHom.injective (algebraMap ℂ (RatFuncn n)) (by rw [map_ofNat, map_zero]; exact h))
      apply mul_left_cancel₀ h2ne; rw [mul_zero, two_mul]; conv_lhs => rhs; rw [hbij]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun τ hτ ↦ by
        obtain ⟨hτS, hm⟩ := Finset.mem_filter.mp hτ
        have hlamS := ((mem_singularitySet.mp hm).2.1).resolve_left (hno0 α hα τ hτS c hm)
        rw [← hyperplaneResidue_add hα_ni _ (hasAtMostSimplePole_of_singularityCond hD₂ hτS hα c)
          (hasAtMostSimplePole_of_singularityCond hD₂ hlamS hα c)]
        exact hRes α hα c τ hτS hm (hno0 α hα τ hτS c hm)
    have hreg_sum : IsRegularAtHyperplane q.1 q.2 (∑ τ ∈ S, a τ) := by
      rw [← hreq]; exact (isRegularAtHyperplane_iff_hyperplaneResidue_eq_zero hα_ni _
        (hasAtMostSimplePole_finset_sum S a hα0 _ fun τ hτ ↦
          hasAtMostSimplePole_of_singularityCond hD₂ hτ hα c)).mpr hsum_res0
    have hq0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots (hH_red q hq))
    have hreg_F : IsRegularAtHyperplane q.1 q.2 F := by
      dsimp only [F]; rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
        MvPolynomial.algebraMap_eq]
      exact hreg_sum.sub hq0 (isRegularAtHyperplane_algebraMap hq0 q.2 _)
    have hQ_split : Q = affineLinearForm q.1 q.2 * ∏ r ∈ H.erase q, affineLinearForm r.1 r.2 :=
      (Finset.mul_prod_erase H (fun r ↦ affineLinearForm r.1 r.2) hq).symm
    rw [hF_eq, hQ_split] at hreg_F
    exact (isRegularAtHyperplane_div_mul_iff hq0 q.2
      (not_dvd_prod_affine_finset (hH_red q hq) q.2 (T := H.erase q) (f := id)
        (fun r hr ↦ hH_red r (Finset.erase_subset q H hr))
        (fun r hr heq ↦ Finset.notMem_erase q H ((by simpa using heq : r = q) ▸ hr)))).mp hreg_F
  have hQ_dvd_P' : Q ∣ P' := by
    simpa [Q] using finset_prod_pow_dvd_of_pairwise (s := H)
      (g := fun q ↦ affineLinearForm q.1 q.2) (e := fun _ ↦ 1)
      (fun q hq ↦ prime_affineLinearForm
        (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots (hH_red q hq))) q.2)
      (fun q₁ hq₁ q₂ hq₂ hne ↦
        not_associated_affineLinearForm_of_mem_reducedPosRoots (hH_red q₁ hq₁) (hH_red q₂ hq₂) hne)
      (fun q hq ↦ by simpa using hdvd_P' q hq)
  have hP'0 : P' = 0 := by
    by_contra hne; obtain ⟨K, hK⟩ := hQ_dvd_P'
    have hK0 : K ≠ 0 := fun h0 ↦ hne (by rw [hK, h0, mul_zero])
    have hdeg_le : Q.totalDegree ≤ P'.totalDegree := by
      rw [hK, MvPolynomial.totalDegree_mul_of_isDomain hQ_ne hK0]; omega
    rw [show ∑ τ ∈ S, a τ - (algebraMap ℂ (RatFuncn n)) κ = F from rfl,
      hF_eq, ratFuncDeg_div hne hQ_ne] at hdeg
    have hdeg' : ((P'.totalDegree : ℤ) - (Q.totalDegree : ℤ)) ≤ -1 := WithBot.coe_le_coe.mp hdeg
    omega
  exact sub_eq_zero.mp (by change F = 0; rw [hF_eq, hP'0, map_zero, zero_div])

private lemma eval_list_map_prod_n {n : ℕ} {α : Type*} (z : Fin n → ℂ) (L : List α)
    (F : α → MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (L.map F).prod = (L.map fun x ↦ MvPolynomial.eval z (F x)).prod := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

/-- Negation linear equivalence `z ↦ -z` on `Fin n → ℂ`. -/
noncomputable def negLinearEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun z := -z; map_add' := neg_add; map_smul' c x := by dsimp; rw [smul_neg]
  invFun z := -z; left_inv := neg_neg; right_inv := neg_neg

@[simp] theorem negLinearEquiv_apply {n : ℕ} (z : Fin n → ℂ) : negLinearEquiv n z = -z := by rfl

theorem bilinPair_negLinearEquiv {n : ℕ} (u v : Fin n → ℂ) :
    bilinPair (negLinearEquiv n u) (negLinearEquiv n v) = bilinPair u v := by
  simp [negLinearEquiv_apply]

theorem ratLinFactor_neg_rat_n {n : ℕ} (γ : Fin n → ℂ) (a b : ℚ) :
    ratLinFactor (-γ) (((b - a : ℚ) : ℂ) * bilinPair (-γ) (-γ)) ((a : ℂ) * bilinPair (-γ) (-γ)) =
      ratLinFactor γ (((-b - -a : ℚ) : ℂ) * bilinPair γ γ) (((-a : ℚ) : ℂ) * bilinPair γ γ) := by
  rw [bilinPair_neg_left, bilinPair_neg_right, ratLinFactor_neg_root_n]
  congr 1 <;> · push_cast; ring

theorem ratMapLinearEquiv_ratListProd {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (L : List ((Fin n → ℂ) × ℚ × ℚ)) :
    ratMapLinearEquiv w (ratListProd L) = ratListProd (L.map fun x ↦ (w x.1, x.2.1, x.2.2)) := by
  simp only [ratListProd, map_list_prod, List.map_map]
  congr 1; refine List.map_congr_left fun x _ ↦ ?_
  dsimp only [Function.comp_def]; rw [ratMapLinearEquiv_ratLinFactor hw, hw]

theorem ratMapLinearEquiv_negLinearEquiv_ratListProd {n : ℕ} (L : List ((Fin n → ℂ) × ℚ × ℚ)) :
    ratMapLinearEquiv (negLinearEquiv n) (ratListProd L) =
      ratListProd (L.map fun x ↦ (x.1, -x.2.1, -x.2.2)) := by
  rw [ratMapLinearEquiv_ratListProd (bilinPair_negLinearEquiv (n := n))]
  simp only [ratListProd, List.map_map]; congr 1; refine List.map_congr_left fun x _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [negLinearEquiv_apply, bilinPair_neg_left, bilinPair_neg_right, ratLinFactor_neg_root_n]
  congr 1 <;> · push_cast; ring

theorem singleShift_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (τ : Fin n → ℂ)
    (f : ι → RatFuncn n) : (∑ i ∈ s, singleShift τ (f i)) = singleShift τ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, singleShift_add]

theorem bilinPair_partnerShift_self {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (τ : Fin n → ℂ) (c : ℂ) :
    bilinPair (partnerShift α τ c) (partnerShift α τ c) =
      bilinPair τ τ + 4 * c * bilinPair τ α + 4 * c ^ 2 * bilinPair α α := by
  rw [partnerShift_def, bilinPair_sub_left, bilinPair_sub_right, bilinPair_sub_right,
    bilinPair_orthoReflect hα, bilinPair_smul_left, bilinPair_smul_right,
    bilinPair_smul_left, bilinPair_smul_right]
  simp only [bilinPair_comm _ α, bilinPair_orthoReflect_self_left hα]; rw [bilinPair_comm α τ]; ring

/-- Degree `ratFuncDeg (ratListProd L) = 0` when every root in `L` is non-zero. -/
theorem ratFuncDeg_ratListProd {n : ℕ} (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (hL : ∀ x ∈ L, x.1 ≠ 0) : ratFuncDeg (ratListProd L) = 0 := by
  induction L with
  | nil => simp [ratListProd]
  | cons x tl ih =>
    simp only [ratListProd, List.map_cons, List.prod_cons, ratFuncDeg_mul,
      ratFuncDeg_ratLinFactor (hL x List.mem_cons_self), zero_add]
    exact ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)

/-- Degree bound `ratFuncDeg (ratListProd L - 1) ≤ -1` when every root in `L` is non-zero. -/
theorem ratFuncDeg_ratListProd_sub_one_le {n : ℕ} (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (hL : ∀ x ∈ L, x.1 ≠ 0) :
    ratFuncDeg (ratListProd L - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  induction L with
  | nil => simp [ratListProd]
  | cons x tl ih =>
    simp only [ratListProd, List.map_cons, List.prod_cons]
    exact ratFuncDeg_mul_sub_one_le
      (ratFuncDeg_ratLinFactor_sub_one_le (hL x List.mem_cons_self) _ _)
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

/-- Degree bound `ratFuncDeg (κ * ratListProd L - κ) ≤ -1` when every root in `L` is non-zero. -/
theorem ratFuncDeg_const_mul_ratListProd_sub {n : ℕ} (κ : ℂ) (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (hL : ∀ x ∈ L, x.1 ≠ 0) :
    ratFuncDeg (algebraMap ℂ (RatFuncn n) κ * ratListProd L - algebraMap ℂ (RatFuncn n) κ) ≤
      ((-1 : ℤ) : WithBot ℤ) := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · rw [show algebraMap ℂ (RatFuncn n) κ * ratListProd L - algebraMap ℂ (RatFuncn n) κ =
        algebraMap ℂ (RatFuncn n) κ * (ratListProd L - 1) by ring,
      ratFuncDeg_mul, ratFuncDeg_algebraMap_C_of_ne_zero hκ, zero_add]
    exact ratFuncDeg_ratListProd_sub_one_le L hL

private lemma ratListProd_eq_div_n {n : ℕ} {cfg : RootConfig n} {α : Fin n → ℂ}
    (hα : α ∈ cfg.reducedPosRoots) (t : ℚ) {κ : ℂ} {f : RatFuncn n}
    (L : List ((Fin n → ℂ) × ℚ × ℚ)) (hf : f = algebraMap ℂ (RatFuncn n) κ * ratListProd L)
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots) (hne : ∀ x ∈ L, x.1 = α → x.2.1 ≠ t) :
    ¬ (affineLinearForm α ((t : ℂ) * bilinPair α α) ∣
        (L.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod) ∧
      f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C κ *
        (L.map fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1)).prod) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
          (L.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod :=
  have hQ := not_dvd_ratList_affine_n hα t L (fun x ↦ x.2.1) hred hne
  ⟨hQ, (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (ne_zero_of_not_affineLinearForm_dvd hQ))).mpr (ratListProd_mul_const_clear_n L hf hred)⟩

/-- Normalized rational-list residue cancellation helper in dimension `n`. -/
theorem hyperplaneResidue_add_of_ratLists_n {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) {c b₁ b₂ : ℚ} {κ₁ κ₂ : ℂ}
    {f g : RatFuncn n} (T₁ T₂ : List ((Fin n → ℂ) × ℚ × ℚ))
    (hf : f = algebraMap ℂ (RatFuncn n) κ₁ * ratListProd ((α, c, b₁) :: T₁))
    (hg : g = algebraMap ℂ (RatFuncn n) κ₂ * ratListProd ((α, c, b₂) :: T₂))
    (hred₁ : ∀ x ∈ T₁, x.1 ∈ cfg.reducedPosRoots)
    (hred₂ : ∀ x ∈ T₂, x.1 ∈ cfg.reducedPosRoots)
    (hne₁ : ∀ x ∈ T₁, x.1 = α → x.2.1 ≠ c) (hne₂ : ∀ x ∈ T₂, x.1 = α → x.2.1 ≠ c)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = (c : ℂ) * bilinPair α α →
      κ₁ * (bilinPair α z - (b₁ : ℂ) * bilinPair α α) *
          ((T₁.map fun x ↦ bilinPair x.1 z - (x.2.2 : ℂ) * bilinPair x.1 x.1).prod *
            (T₂.map fun x ↦ bilinPair x.1 z - (x.2.1 : ℂ) * bilinPair x.1 x.1).prod) +
        κ₂ * (bilinPair α z - (b₂ : ℂ) * bilinPair α α) *
          ((T₂.map fun x ↦ bilinPair x.1 z - (x.2.2 : ℂ) * bilinPair x.1 x.1).prod *
            (T₁.map fun x ↦ bilinPair x.1 z - (x.2.1 : ℂ) * bilinPair x.1 x.1).prod) = 0) :
    hyperplaneResidue α ((c : ℂ) * bilinPair α α) (f + g) = 0 := by
  have hα_ni :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  let a₀ : ℂ := (c : ℂ) * bilinPair α α
  let Q₁ := (T₁.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod
  let Q₂ := (T₂.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod
  let N₁ := MvPolynomial.C κ₁ * affineLinearForm α ((b₁ : ℂ) * bilinPair α α) *
    (T₁.map fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1)).prod
  let N₂ := MvPolynomial.C κ₂ * affineLinearForm α ((b₂ : ℂ) * bilinPair α α) *
    (T₂.map fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1)).prod
  have hndvd := (prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα_ni) a₀).not_dvd_mul
    (not_dvd_ratList_affine_n hα c T₁ (fun x ↦ x.2.1) hred₁ hne₁)
    (not_dvd_ratList_affine_n hα c T₂ (fun x ↦ x.2.1) hred₂ hne₂)
  have hcl : ∀ (b : ℚ) (κ : ℂ) (u : RatFuncn n) (T : List ((Fin n → ℂ) × ℚ × ℚ)),
      u = algebraMap ℂ (RatFuncn n) κ * ratListProd ((α, c, b) :: T) →
      (∀ x ∈ T, x.1 ∈ cfg.reducedPosRoots) →
      u * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a₀ *
        (T.map fun x ↦ affineLinearForm x.1 ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
          (MvPolynomial.C κ * affineLinearForm α ((b : ℂ) * bilinPair α α) *
            (T.map fun x ↦ affineLinearForm x.1 ((x.2.2 : ℂ) * bilinPair x.1 x.1)).prod) :=
    fun b κ u T hu hT ↦ by
      simpa [List.map_cons, List.prod_cons, mul_assoc, a₀] using
        ratListProd_mul_const_clear_n ((α, c, b) :: T) hu fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hyT <;> [exact hα; exact hT y hyT]
  have hclear : (f + g) * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (affineLinearForm α a₀ * (Q₁ * Q₂)) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (N₁ * Q₂ + N₂ * Q₁) := by
    have hcl₁ := hcl b₁ κ₁ f T₁ hf hred₁; have hcl₂ := hcl b₂ κ₂ g T₂ hg hred₂
    dsimp only [N₁, N₂, Q₁, Q₂] at hcl₁ hcl₂ ⊢; simp only [map_add, map_mul] at hcl₁ hcl₂ ⊢
    linear_combination algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₂ * hcl₁ +
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁ * hcl₂
  rw [hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero hα_ni a₀ hndvd hclear]
  intro z hz; have hev := hvan z hz
  simp only [N₁, N₂, Q₁, Q₂, map_add, map_mul, MvPolynomial.eval_C, eval_list_map_prod_n,
    eval_affineLinearForm]
  linear_combination hev

/-- Normalized rational-list hyperplane restriction equality in dimension `n`. -/
theorem restrHyperplane_eq_of_ratLists_n {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (t : ℚ) {κ₁ κ₂ : ℂ}
    {f g : RatFuncn n} (L₁ L₂ : List ((Fin n → ℂ) × ℚ × ℚ))
    (hf : f = algebraMap ℂ (RatFuncn n) κ₁ * ratListProd L₁)
    (hg : g = algebraMap ℂ (RatFuncn n) κ₂ * ratListProd L₂)
    (hred₁ : ∀ x ∈ L₁, x.1 ∈ cfg.reducedPosRoots)
    (hred₂ : ∀ x ∈ L₂, x.1 ∈ cfg.reducedPosRoots)
    (hne₁ : ∀ x ∈ L₁, x.1 = α → x.2.1 ≠ t) (hne₂ : ∀ x ∈ L₂, x.1 = α → x.2.1 ≠ t)
    (heval : ∀ z : Fin n → ℂ, bilinPair α z = (t : ℂ) * bilinPair α α →
      κ₁ * (L₁.map fun x ↦ bilinPair x.1 z - (x.2.2 : ℂ) * bilinPair x.1 x.1).prod *
          (L₂.map fun x ↦ bilinPair x.1 z - (x.2.1 : ℂ) * bilinPair x.1 x.1).prod =
        κ₂ * (L₂.map fun x ↦ bilinPair x.1 z - (x.2.2 : ℂ) * bilinPair x.1 x.1).prod *
          (L₁.map fun x ↦ bilinPair x.1 z - (x.2.1 : ℂ) * bilinPair x.1 x.1).prod) :
    restrHyperplane α ((t : ℂ) * bilinPair α α) f =
      restrHyperplane α ((t : ℂ) * bilinPair α α) g := by
  have hα_ni :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  obtain ⟨hQ₁, hf_div⟩ := ratListProd_eq_div_n hα t L₁ hf hred₁ hne₁
  obtain ⟨hQ₂, hg_div⟩ := ratListProd_eq_div_n hα t L₂ hg hred₂ hne₂
  refine restrHyperplane_eq_of_eval_sub_eq_zero hα_ni _ hf_div hg_div hQ₁ hQ₂ fun z hz ↦ ?_
  have hev := heval z hz
  simp only [map_mul, MvPolynomial.eval_C, eval_list_map_prod_n, eval_affineLinearForm]
  linear_combination hev

/-- Normalized rational-list hyperplane vanishing helper in dimension `n`. -/
theorem restrHyperplane_eq_zero_of_ratList_n {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (t : ℚ) {κ : ℂ}
    {f : RatFuncn n} (L : List ((Fin n → ℂ) × ℚ × ℚ))
    (hf : f = algebraMap ℂ (RatFuncn n) κ * ratListProd L)
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots) (hne : ∀ x ∈ L, x.1 = α → x.2.1 ≠ t)
    (hzero : (α, t) ∈ L.map fun x ↦ (x.1, x.2.2)) :
    restrHyperplane α ((t : ℂ) * bilinPair α α) f = 0 := by
  have h0 := restrHyperplane_eq_of_ratLists_n hα t (κ₁ := κ) (κ₂ := 0) (g := 0) L [] hf
    (by simp [ratListProd]) hred (by simp) hne (by simp) fun z hz ↦ by
      obtain ⟨x, hxL, hxt⟩ := List.mem_map.mp hzero
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hxt
      have hprod0 : (L.map fun y ↦ bilinPair y.1 z - (y.2.2 : ℂ) * bilinPair y.1 y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hxL, by rw [hx1, hx2, hz, sub_self]⟩)
      simp [hprod0]
  rwa [restrHyperplane_zero] at h0

end GeneralHelpers

end Papers.arxiv_2204_03677
